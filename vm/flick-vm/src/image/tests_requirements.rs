use flick_core::ir::memory::{
    HostServiceIntrinsic, Instruction, Intrinsic, Name, Operation, Program,
};

use super::format::{cbor_encode, encode_around};
use super::tests::adder_module_program;
use super::{VmImage, build_static_image};
use crate::runtime::Service;
use crate::session::VmSession;

fn image_with_listener(entry: &str) -> VmImage {
    image_with_service(entry, HostServiceIntrinsic::HttpClose)
}

pub(super) fn image_with_service(entry: &str, host: HostServiceIntrinsic) -> VmImage {
    let mut program = adder_module_program("App");
    let closure = program.functions.get_mut(&1).expect("closure");
    if host.arity() == 2 {
        closure.body.instructions = vec![Instruction::Let {
            binding: 2,
            value: Operation::Intrinsic {
                kind: Intrinsic::HostService(host),
                args: vec![0, 1],
            },
        }];
    } else {
        closure.body.instructions[1] = Instruction::Let {
            binding: 2,
            value: Operation::Intrinsic {
                kind: Intrinsic::HostService(host),
                args: vec![1],
            },
        };
    }
    build_static_image(program, vec![], Some(Name::new("App", entry)), None).expect("static image")
}

fn read_u32(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().expect("four bytes"))
}

fn last_section(bytes: &[u8]) -> usize {
    80 + (read_u32(bytes, 72) as usize - 1) * 20
}

#[test]
fn section_directory_checks_tags_and_ranges_before_reading_sections() {
    let bytes = image_with_listener("make_adder").encode().expect("encode");
    let last = last_section(&bytes);
    for (tag, reason) in [(0_u32, "unknown"), (u32::MAX, "unknown"), (1, "duplicate")] {
        let mut bad = bytes.clone();
        bad[last..last + 4].copy_from_slice(&tag.to_le_bytes());
        let err = VmImage::decode(&bad).expect_err("invalid directory tag");
        assert!(err.to_string().contains(reason), "{err}");
    }
    let mut overlap = bytes.clone();
    overlap[last + 4..last + 12].copy_from_slice(&bytes[84..92]);
    let err = VmImage::decode(&overlap).expect_err("overlapping sections");
    assert!(err.to_string().contains("overlaps"), "{err}");

    // Directory entries are keyed by tag and may be in any order.
    let mut reordered = bytes.clone();
    reordered[80..100].copy_from_slice(&bytes[last..last + 20]);
    reordered[last..last + 20].copy_from_slice(&bytes[80..100]);
    VmImage::decode(&reordered).expect("reordered directory");
}

#[test]
fn a_read_image_requires_the_services_its_entry_reaches() {
    let read = |entry| {
        let bytes = image_with_listener(entry).encode().expect("encode");
        assert_eq!(read_u32(&bytes, 4), 3);
        VmImage::decode(&bytes).expect("verified image")
    };
    let services: Vec<_> = (read("make_adder").requirements().iter())
        .map(|required| required.service)
        .collect();
    assert_eq!(services, [Service::HttpListener]);
    assert!(read("tag").requirements().is_empty());
}

#[test]
fn an_image_reads_the_programs_of_its_parts_as_one() {
    let image = image_with_listener("tag");
    let other = adder_module_program("Other");
    let mut parts = cbor_encode(image.program(), "memory-ir").expect("encode");
    let interfaces = (image.interfaces().iter())
        .flat_map(|record| cbor_encode(record, "interfaces").expect("encode"))
        .collect();
    parts.append(&mut cbor_encode(&other, "memory-ir").expect("encode"));
    let bytes = encode_around(&image, interfaces, parts).expect("encode");
    let read = VmImage::decode(&bytes).expect("decode");
    let codes = |program: &Program| program.functions.len();
    assert_eq!(
        codes(read.program()),
        codes(image.program()) + codes(&other)
    );
    let names: Vec<_> = (read.program().globals.iter())
        .map(|global| (global.name.module.as_str(), global.name.name.as_str()))
        .collect();
    let adder = [("App", "make_adder"), ("App", "tag")];
    assert!(adder.iter().all(|name| names.contains(name)), "{names:?}");
    assert!(names.contains(&("Other", "tag")), "{names:?}");
    assert_eq!(read.globals.len(), names.len());
}

#[test]
fn legacy_images_require_rebuild_without_replacing_live_state() {
    let mut session = VmSession::new();
    session.program.load(&adder_module_program("Existing"));
    let before = session
        .save_image(None)
        .expect("snapshot")
        .encode()
        .expect("encode before");
    let mut bytes = image_with_listener("tag").encode().expect("encode");
    bytes[4..8].copy_from_slice(&1_u32.to_le_bytes());
    let err = session.load_image_bytes(&bytes).expect_err("legacy v1");
    assert!(
        err.to_string().contains("version 1") && err.to_string().contains("Rebuild"),
        "{err}"
    );
    assert_eq!(
        before,
        session
            .save_image(None)
            .expect("retained")
            .encode()
            .expect("encode after")
    );
    session.shutdown().expect("shutdown");
}

#[test]
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
fn entry_override_and_partial_link_cannot_bypass_client_admission() {
    use super::{SaveSelection, tests::partial_consumer_program};
    use crate::runtime::{Distribution, Runtime};

    let client = Runtime::select(Distribution::Client).expect("client");
    let image = image_with_listener("tag");
    image
        .check_runtime(client, &Name::new("App", "tag"))
        .expect("unreachable listener");
    let err = image
        .check_runtime(client, &Name::new("App", "make_adder"))
        .expect_err("override");
    assert!(err.to_string().contains("http-listener"), "{err}");

    // Attaching uses the selected entry as well, even when the image
    // declares a different default that this runtime cannot provide.
    let mut attached = VmSession::new();
    attached.set_runtime(client);
    let server = image_with_listener("make_adder");
    attached.load_image(&server).expect_err("server default");
    attached
        .load_image_for_entry(&server, &Name::new("App", "tag"))
        .expect("pure override");
    attached.shutdown().expect("shutdown attached session");
    // Several entries admit the closure of each, not only the first one's.
    let mut several = VmSession::new();
    several.set_runtime(client);
    let both = [Name::new("App", "tag"), Name::new("App", "make_adder")];
    let err = (several.load_image_for_entries(&server, &both)).expect_err("listener");
    assert!(err.to_string().contains("http-listener"), "{err}");
    let unknown = [Name::new("App", "tag"), Name::new("App", "nope")];
    let err = (several.load_image_for_entries(&server, &unknown)).expect_err("unknown");
    assert!(err.to_string().contains("unknown image entry"), "{err}");
    several.shutdown().expect("shutdown several");

    // The consumer slice is pure in isolation. Its external dependency resolves
    // to the library's listener only when linked against the live session.
    let mut producer = VmSession::new();
    producer.program.load(image.program());
    producer
        .program
        .load(&partial_consumer_program("Consumer", "App"));
    let bytes = producer
        .save_modules(SaveSelection::Modules(&["Consumer"]), None)
        .expect("save partial")
        .encode()
        .expect("encode partial");
    let consumer = VmImage::decode(&bytes).expect("decode partial");
    assert!(consumer.requirements().is_empty());
    let mut session = VmSession::new();
    session.set_runtime(client);
    session.load_image(&image).expect("pure entry");
    let before = session
        .save_image(None)
        .expect("snapshot")
        .encode()
        .expect("encode before");
    let err = session
        .load_image(&consumer)
        .expect_err("cross-module listener");
    assert!(err.to_string().contains("http-listener"), "{err}");
    assert_eq!(
        before,
        session
            .save_image(None)
            .expect("retained")
            .encode()
            .expect("encode after")
    );
    session.shutdown().expect("shutdown");
    producer.shutdown().expect("shutdown producer");
}

#[test]
fn initialized_layers_and_snapshotted_closures_are_admission_roots() {
    use super::heap_types::{SnapNode, SnapObject, SnapValue};

    let mut image = image_with_listener("tag");
    assert!(image.requirements().is_empty());
    let expected = image_with_listener("make_adder").requirements();
    assert_eq!(expected.len(), 1);
    image.manifest.root_layer = Some(Name::new("App", "make_adder"));
    assert_eq!(image.requirements(), expected);

    image.manifest.root_layer = None;
    image.heap.objects.push(SnapNode {
        owner_module: Some("App".into()),
        data: SnapObject::Closure {
            code: 1,
            captures: vec![],
        },
    });
    let tag = image
        .globals
        .iter_mut()
        .find(|g| g.name.name == "tag")
        .expect("tag");
    tag.value = Some(SnapValue::Object(0));
    let warm = VmImage::decode(&image.encode().expect("warm image")).expect("warm decode");
    assert_eq!(warm.requirements(), expected);
}

#[test]
fn mobile_rejects_desktop_services_even_in_a_dev_build() {
    use crate::runtime::{Distribution, Runtime};
    use HostServiceIntrinsic as H;
    let mobile = Runtime::select(Distribution::Mobile).expect("mobile");
    for (host, service) in [
        (H::HttpClose, Service::HttpListener),
        (H::GraphicsClose, Service::Graphics),
        (H::WindowClose, Service::Window),
        (H::InputPoll, Service::Input),
    ] {
        let image = image_with_service("tag", host);
        image
            .check_runtime(mobile, &Name::new("App", "tag"))
            .expect("unreachable");
        let err = image
            .check_runtime(mobile, &Name::new("App", "make_adder"))
            .expect_err("missing service");
        assert_eq!(err.service, service);
        assert_eq!(err.distribution, Distribution::Mobile);
    }
}

#[test]
fn graphics_requirements_survive_image_roundtrip_and_server_rejects_before_main() {
    use crate::runtime::{Distribution, Runtime};
    use HostServiceIntrinsic as H;
    for (host, expected) in [
        (H::GraphicsClose, vec![Service::Graphics]),
        (H::GraphicsRenderPipelineDestroy, vec![Service::Graphics]),
        (H::GraphicsQueueSubmit, vec![Service::Graphics]),
        (H::GraphicsSubmissionPoll, vec![Service::Graphics]),
        (H::GraphicsQueueLastSubmission, vec![Service::Graphics]),
        (H::WindowReady, vec![Service::Graphics, Service::Window]),
        (
            H::WindowSurfaceFormat,
            vec![Service::Graphics, Service::Window],
        ),
        (H::WindowAcquire, vec![Service::Graphics, Service::Window]),
        (H::InputPoll, vec![Service::Input]),
    ] {
        let bytes = image_with_service("make_adder", host)
            .encode()
            .expect("encode");
        let image = VmImage::decode(&bytes).expect("decode");
        assert_eq!(
            image
                .requirements()
                .iter()
                .map(|r| r.service)
                .collect::<Vec<_>>(),
            expected
        );
        if let Ok(server) = Runtime::select(Distribution::Server) {
            let mut s = VmSession::new();
            s.set_runtime(server);
            let err = s.load_image(&image).expect_err("missing service");
            assert!(
                err.to_string().contains("does not provide service"),
                "{err}"
            );
            s.shutdown().expect("shutdown");
        }
    }
}
