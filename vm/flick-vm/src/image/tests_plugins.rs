use flick_core::ir::memory::Name;

use super::format::sha256_bytes;
use super::tests::adder_module_program;
use super::{ImageError, ImagePlugin, VmImage, build_static_image, format_hash};
use crate::reference::{Heap, HostMode};
use crate::runner::StdioConsoleSink;
use crate::sandbox::SandboxConfig;
use crate::session::VmSession;

fn plugin(package: &str, component: &[u8]) -> ImagePlugin {
    let sha256 = format_hash(&sha256_bytes(component));
    ImagePlugin {
        package: package.to_owned(),
        pin: format!(r#"{{"identity":{{"id":"p"}},"sha256":"{sha256}"}}"#),
        component: component.to_vec(),
    }
}

fn entry() -> Name {
    Name::new("App", "make_adder")
}

fn image() -> VmImage {
    build_static_image(adder_module_program("App"), vec![], Some(entry()), None).expect("image")
}

fn encoded(plugins: Vec<ImagePlugin>) -> Vec<u8> {
    let image = image().with_plugins(plugins).expect("plugins");
    image.encode().expect("encode")
}

fn corrupt(result: Result<VmImage, ImageError>, reason: &str) {
    match result {
        Err(ImageError::Corrupt(detail)) => assert!(detail.contains(reason), "{detail}"),
        other => panic!("expected a corrupt image, got {other:?}"),
    }
}

/// The offset of the directory entry of the section `tag`.
fn section(bytes: &[u8], tag: u32) -> usize {
    let count = u32::from_le_bytes(bytes[72..76].try_into().expect("count")) as usize;
    (0..count)
        .map(|i| 80 + i * 20)
        .find(|&at| bytes[at..at + 4] == tag.to_le_bytes())
        .expect("the section")
}

#[test]
fn an_image_keeps_its_plugins_byte_for_byte() {
    // more bytes than a CBOR array of the budget's items could hold
    let plugins = vec![plugin("a", &vec![7; 2_100_000]), plugin("b", b"b")];
    let image = VmImage::decode(&encoded(plugins.clone())).expect("decode");
    assert_eq!(image.plugins(), plugins);
    assert_eq!(image.plugins()[0].id().as_deref(), Ok("p"));
}

#[test]
fn a_changed_component_a_bad_pin_and_a_second_plugin_are_refused() {
    let mut bytes = encoded(vec![plugin("a", b"component")]);
    // the first is the field's key
    let last = (bytes.windows(9))
        .rposition(|w| w == b"component")
        .expect("the bytes");
    bytes[last] ^= 1;
    let reason = "the VM plugin of package `a` does not match its pin";
    corrupt(VmImage::decode(&bytes), reason);

    let unpinned = ImagePlugin {
        pin: "{}".to_owned(),
        ..plugin("a", b"component")
    };
    corrupt(
        image().with_plugins(vec![unpinned]),
        "package `a` has no readable pin",
    );
    corrupt(
        image().with_plugins(vec![plugin("a", b"1"), plugin("a", b"2")]),
        "two VM plugins of package `a`",
    );
}

#[test]
fn a_plugin_section_of_another_length_is_refused() {
    let bytes = encoded(vec![plugin("a", b"component")]);
    let at = section(&bytes, 9) + 12;
    let length = u64::from_le_bytes(bytes[at..at + 8].try_into().expect("length"));
    for wrong in [0, length - 1, u64::MAX] {
        let mut bad = bytes.clone();
        bad[at..at + 8].copy_from_slice(&wrong.to_le_bytes());
        assert!(VmImage::decode(&bad).is_err(), "length {wrong}");
    }
}

#[test]
fn a_host_without_plugins_refuses_the_image_naming_the_package() {
    let image = image()
        .with_plugins(vec![plugin("a", b"component")])
        .expect("plugins");
    let mut heap = Heap::new();
    let run = super::execute_image_program(
        &mut heap,
        &image,
        &entry(),
        vec![],
        1_000,
        HostMode::Deterministic,
    );
    let engine = super::execute_sandboxed_image_main_engine_with_sink(
        &mut heap,
        &image,
        &entry(),
        HostMode::Deterministic,
        vec![],
        &mut StdioConsoleSink,
        &SandboxConfig::unrestricted(),
    );
    let loaded = super::load_image_into_session(&mut VmSession::new(), &image);
    let errors = [run.err(), engine.err(), loaded.err()];
    for error in errors {
        let message = error.expect("refused").to_string();
        assert!(
            message.contains("package `a` ships a VM plugin"),
            "{message}"
        );
    }
}
