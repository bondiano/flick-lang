//! Canonical D04 CBOR of rewrite tasks and claims.
//!
//! ```text
//! task = [semantics, mode, [profile, version], obligation, place, term,
//!         interfaces, registry, rules, policy, policy, budget, target]
//! mode = 0 | 1
//! obligation = null | contract
//! place = [code, [step, ...]]
//! term = [body, [code, ...]]
//! code = [code_group, member]
//! policy = [name, version, numbers]
//! target = [backend, component, environment, profile, options]
//! rules, numbers, budget, options = [[name, value], ...]  // sorted by name
//! claim = [task, term]
//! interfaces = [[module, private_interface], ...]  // sorted
//! ```

use std::collections::BTreeMap;

use super::{
    Obligation, REWRITE_CLAIM_DOMAIN, REWRITE_INTERFACES_DOMAIN, REWRITE_LIMITS, REWRITE_SCHEMA,
    REWRITE_TASK_DOMAIN, RewriteClaim, RewriteMode, RewritePlace, RewritePolicy, RewriteTarget,
    RewriteTask, RewriteTerm,
};
use crate::ir::identity::cbor::{CborValue, decode_frame, encode_frame};
use crate::ir::identity::closed::CodeRef;
use crate::ir::identity::manifest::ManifestError;
use crate::ir::identity::manifest::codec::{decode_list, ensure_sorted, items, reference, typed};
use crate::ir::identity::package::codec::{decode_semantics, encode_semantics};
use crate::ir::identity::sidecar::ModuleContracts;

fn invalid<T>(message: &'static str) -> Result<T, ManifestError> {
    Err(ManifestError::InvalidStructure(message))
}

/// A frame its own reader accepts.
fn framed(domain: &str, payload: &CborValue) -> Result<Vec<u8>, ManifestError> {
    let bytes = encode_frame(domain, REWRITE_SCHEMA, payload)?;
    decode_frame(&bytes, domain, REWRITE_SCHEMA, REWRITE_LIMITS)?;
    Ok(bytes)
}

pub(super) fn encode_task(task: &RewriteTask) -> Result<Vec<u8>, ManifestError> {
    let mode = match task.mode {
        RewriteMode::Optimize => 0,
        RewriteMode::Synthesize => 1,
    };
    let (profile, version) = &task.profile;
    let obligation = match task.obligation {
        Obligation::Equal => CborValue::Null,
        Obligation::Meets(contract) => reference(contract),
    };
    let steps = task.place.path.iter().map(|step| number(*step)).collect();
    let target = vec![
        name(&task.target.backend)?,
        reference(task.target.component),
        name(&task.target.environment)?,
        name(&task.target.profile)?,
        table(&task.target.options, |text| text.as_str().into())?,
    ];
    let payload = CborValue::Array(vec![
        encode_semantics(&task.semantics),
        number(mode),
        CborValue::Array(vec![name(profile)?, number(*version)]),
        obligation,
        CborValue::Array(vec![code(task.place.owner), CborValue::Array(steps)]),
        term(&task.region),
        reference(task.interfaces),
        number(task.registry),
        table(&task.rules, |version| number(*version))?,
        policy(&task.grammar)?,
        policy(&task.feasibility)?,
        table(&task.budget, |most| CborValue::Unsigned(*most))?,
        CborValue::Array(target),
    ]);
    framed(REWRITE_TASK_DOMAIN, &payload)
}

pub(super) fn decode_task(bytes: &[u8]) -> Result<RewriteTask, ManifestError> {
    let frame = decode_frame(bytes, REWRITE_TASK_DOMAIN, REWRITE_SCHEMA, REWRITE_LIMITS)?;
    let shape = "expected a thirteen-element rewrite task";
    let [
        semantics,
        mode,
        profile,
        obligation,
        place,
        region,
        interfaces,
        registry,
        rules,
        grammar,
        feasibility,
        budget,
        target,
    ] = items(&frame.payload, shape)?
    else {
        return invalid(shape);
    };
    Ok(RewriteTask {
        semantics: decode_semantics(semantics)?,
        mode: match mode.as_u64() {
            Some(0) => RewriteMode::Optimize,
            Some(1) => RewriteMode::Synthesize,
            _ => return invalid("unknown rewrite mode"),
        },
        profile: read_profile(profile)?,
        obligation: match obligation {
            CborValue::Null => Obligation::Equal,
            contract => Obligation::Meets(typed(contract)?),
        },
        place: read_place(place)?,
        region: read_term(region)?,
        interfaces: typed(interfaces)?,
        registry: read_number(registry)?,
        rules: read_table(rules, read_number)?,
        grammar: read_policy(grammar)?,
        feasibility: read_policy(feasibility)?,
        budget: read_table(budget, read_most)?,
        target: read_target(target)?,
    })
}

pub(super) fn encode_claim(claim: &RewriteClaim) -> Result<Vec<u8>, ManifestError> {
    let payload = CborValue::Array(vec![reference(claim.task), term(&claim.candidate)]);
    framed(REWRITE_CLAIM_DOMAIN, &payload)
}

pub(super) fn decode_claim(bytes: &[u8]) -> Result<RewriteClaim, ManifestError> {
    let frame = decode_frame(bytes, REWRITE_CLAIM_DOMAIN, REWRITE_SCHEMA, REWRITE_LIMITS)?;
    let shape = "expected [task, candidate]";
    let [task, candidate] = items(&frame.payload, shape)? else {
        return invalid(shape);
    };
    Ok(RewriteClaim {
        task: typed(task)?,
        candidate: read_term(candidate)?,
    })
}

pub(super) fn encode_interfaces<'a>(
    modules: impl IntoIterator<Item = &'a ModuleContracts>,
) -> Result<Vec<u8>, ManifestError> {
    let modules = modules
        .into_iter()
        .map(|module| (&module.module_identity, module.private_interface_hash))
        .collect::<BTreeMap<_, _>>()
        .into_iter()
        .map(|(module, interface)| {
            Ok(CborValue::Array(vec![
                module.to_cbor()?,
                reference(interface),
            ]))
        })
        .collect::<Result<_, ManifestError>>()?;
    let payload = CborValue::Array(modules);
    Ok(encode_frame(
        REWRITE_INTERFACES_DOMAIN,
        REWRITE_SCHEMA,
        &payload,
    )?)
}

fn number(n: u32) -> CborValue {
    CborValue::Unsigned(u64::from(n))
}

fn name(text: &str) -> Result<CborValue, ManifestError> {
    if text.is_empty() {
        return invalid("a name is not empty");
    }
    Ok(text.into())
}

fn code(code: CodeRef) -> CborValue {
    CborValue::Array(vec![reference(code.group), number(code.member)])
}

fn term(term: &RewriteTerm) -> CborValue {
    let uses = term.uses.iter().map(|used| code(*used)).collect();
    CborValue::Array(vec![reference(term.body), CborValue::Array(uses)])
}

fn policy(policy: &RewritePolicy) -> Result<CborValue, ManifestError> {
    Ok(CborValue::Array(vec![
        name(&policy.name)?,
        number(policy.version),
        table(&policy.bounds, |most| CborValue::Unsigned(*most))?,
    ]))
}

fn table<V>(
    entries: &BTreeMap<String, V>,
    value: impl Fn(&V) -> CborValue,
) -> Result<CborValue, ManifestError> {
    let entries = entries
        .iter()
        .map(|(key, entry)| Ok(CborValue::Array(vec![name(key)?, value(entry)])))
        .collect::<Result<_, ManifestError>>()?;
    Ok(CborValue::Array(entries))
}

fn read_number(value: &CborValue) -> Result<u32, ManifestError> {
    let number = value.as_u64().and_then(|n| u32::try_from(n).ok());
    number.ok_or(ManifestError::InvalidStructure("expected a 32-bit number"))
}

fn read_most(value: &CborValue) -> Result<u64, ManifestError> {
    let most = value.as_u64();
    most.ok_or(ManifestError::InvalidStructure("expected a number"))
}

fn read_text(value: &CborValue) -> Result<String, ManifestError> {
    let text = value.as_str().map(str::to_owned);
    text.ok_or(ManifestError::InvalidStructure("expected a text"))
}

fn read_name(value: &CborValue) -> Result<String, ManifestError> {
    let text = read_text(value)?;
    if text.is_empty() {
        return invalid("a name is not empty");
    }
    Ok(text)
}

fn read_code(value: &CborValue) -> Result<CodeRef, ManifestError> {
    let shape = "expected [code_group, member]";
    let [group, member] = items(value, shape)? else {
        return invalid(shape);
    };
    Ok(CodeRef {
        group: typed(group)?,
        member: read_number(member)?,
    })
}

fn read_term(value: &CborValue) -> Result<RewriteTerm, ManifestError> {
    let shape = "expected [body, uses]";
    let [body, uses] = items(value, shape)? else {
        return invalid(shape);
    };
    Ok(RewriteTerm {
        body: typed(body)?,
        uses: decode_list(uses, read_code)?,
    })
}

fn read_place(value: &CborValue) -> Result<RewritePlace, ManifestError> {
    let shape = "expected [owner, path]";
    let [owner, path] = items(value, shape)? else {
        return invalid(shape);
    };
    Ok(RewritePlace {
        owner: read_code(owner)?,
        path: decode_list(path, read_number)?,
    })
}

fn read_profile(value: &CborValue) -> Result<(String, u32), ManifestError> {
    let shape = "expected [profile, version]";
    let [name, version] = items(value, shape)? else {
        return invalid(shape);
    };
    Ok((read_name(name)?, read_number(version)?))
}

fn read_policy(value: &CborValue) -> Result<RewritePolicy, ManifestError> {
    let shape = "expected [name, version, bounds]";
    let [name, version, bounds] = items(value, shape)? else {
        return invalid(shape);
    };
    Ok(RewritePolicy {
        name: read_name(name)?,
        version: read_number(version)?,
        bounds: read_table(bounds, read_most)?,
    })
}

fn read_target(value: &CborValue) -> Result<RewriteTarget, ManifestError> {
    let shape = "expected [backend, component, environment, profile, options]";
    let [backend, component, environment, profile, options] = items(value, shape)? else {
        return invalid(shape);
    };
    Ok(RewriteTarget {
        backend: read_name(backend)?,
        component: typed(component)?,
        environment: read_name(environment)?,
        profile: read_name(profile)?,
        options: read_table(options, read_text)?,
    })
}

fn read_table<V>(
    value: &CborValue,
    read: impl Fn(&CborValue) -> Result<V, ManifestError>,
) -> Result<BTreeMap<String, V>, ManifestError> {
    let entries = decode_list(value, |entry| {
        let shape = "expected [name, value]";
        let [key, entry] = items(entry, shape)? else {
            return invalid(shape);
        };
        Ok((read_name(key)?, read(entry)?))
    })?;
    ensure_sorted(&entries, |a, b| a.0 < b.0, "a table of a rewrite")?;
    Ok(entries.into_iter().collect())
}
