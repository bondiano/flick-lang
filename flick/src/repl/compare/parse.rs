//! Flag and expression parser for `:compare [--backends a,b] [--pure] <expr>`.

/// Parsed arguments for the `:compare` REPL command.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompareArgs {
    /// Explicit backend names from `--backends`, or `None` for auto-discovery.
    pub backends: Option<Vec<String>>,
    /// Refuse effectful expressions before execution when `true`.
    pub pure: bool,
    /// Flick expression to compare across backends.
    pub expr: String,
}

const USAGE: &str = "usage: :compare [--backends vm,js,go,lua] [--pure] <expr>";

/// Parses arguments following `:compare`.
pub fn parse_compare_args(input: &str) -> Result<CompareArgs, String> {
    let mut rest = input.trim_start();
    let mut backends: Option<Vec<String>> = None;
    let mut pure = false;

    while rest.starts_with("--") {
        let (tok, after) = split_token(rest);
        match tok {
            "--" => {
                rest = after.trim_start();
                break;
            }
            "--pure" => {
                pure = true;
                rest = after.trim_start();
            }
            "--backends" => {
                let after = after.trim_start();
                if after.is_empty() {
                    return Err(format!("missing value for `--backends`\n{USAGE}"));
                }
                let (list_tok, next) = split_token(after);
                backends = Some(parse_backend_list(list_tok)?);
                rest = next.trim_start();
            }
            other if other.starts_with("--backends=") => {
                let list_tok = &other["--backends=".len()..];
                backends = Some(parse_backend_list(list_tok)?);
                rest = after.trim_start();
            }
            other => {
                return Err(format!("unknown option `{other}` for `:compare`\n{USAGE}"));
            }
        }
    }

    let expr = rest.trim();
    if expr.is_empty() {
        return Err(USAGE.to_owned());
    }

    Ok(CompareArgs {
        backends,
        pure,
        expr: expr.to_owned(),
    })
}

/// Returns the trailing `<expr>` slice after any leading `:compare` flags, for
/// multi-line validation and syntax highlighting.
pub fn expr_after_flags(input: &str) -> &str {
    let mut rest = input.trim_start();
    while rest.starts_with("--") {
        let (tok, after) = split_token(rest);
        match tok {
            "--" => return after.trim_start(),
            "--pure" => rest = after.trim_start(),
            "--backends" => {
                let after = after.trim_start();
                if after.is_empty() {
                    return "";
                }
                let (_, next) = split_token(after);
                rest = next.trim_start();
            }
            other if other.starts_with("--backends=") => rest = after.trim_start(),
            _ => return rest,
        }
    }
    rest
}

fn split_token(s: &str) -> (&str, &str) {
    match s.find(char::is_whitespace) {
        Some(idx) => (&s[..idx], &s[idx..]),
        None => (s, ""),
    }
}

fn parse_backend_list(raw: &str) -> Result<Vec<String>, String> {
    if raw.is_empty() {
        return Err(format!(
            "`--backends` requires a non-empty comma-separated list\n{USAGE}"
        ));
    }
    let mut list = Vec::new();
    for part in raw.split(',') {
        let name = part.trim();
        if name.is_empty() {
            return Err(format!("empty backend name in `--backends {raw}`\n{USAGE}"));
        }
        if !list.iter().any(|existing| existing == name) {
            list.push(name.to_owned());
        }
    }
    if list.is_empty() {
        return Err(format!(
            "`--backends` requires at least one backend\n{USAGE}"
        ));
    }
    Ok(list)
}
