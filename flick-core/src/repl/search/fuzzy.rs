//! Fuzzy identifier and qualified-name matching for `:search <name>`.

/// Fuzzy match score ordered best-first (`(tier, penalty)`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct FuzzyScore {
    /// 0 = exact, 1 = prefix, 2 = substring, 3 = subsequence, 4 = edit distance.
    pub tier: u8,
    /// Smaller is better (gap/span or edit distance).
    pub penalty: u16,
    /// Prefer matching the short symbol name over only the qualified path.
    pub qualified_only: u8,
}

/// Scores `query` against a candidate's short name and qualified name.
pub(super) fn fuzzy_match(
    query: &str,
    name_lower: &str,
    qualified_lower: &str,
) -> Option<FuzzyScore> {
    let q_raw = query
        .trim()
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .map_or(query.trim(), str::trim);
    let q = q_raw.to_ascii_lowercase();
    if q.is_empty() {
        return None;
    }

    let wants_qualified = q.contains('.');

    // Tier 0: exact match.
    if !wants_qualified && name_lower == q {
        return Some(FuzzyScore {
            tier: 0,
            penalty: 0,
            qualified_only: 0,
        });
    }
    if qualified_lower == q {
        return Some(FuzzyScore {
            tier: 0,
            penalty: 0,
            qualified_only: u8::from(!wants_qualified),
        });
    }

    // Tier 1: prefix match.
    if !wants_qualified && name_lower.starts_with(&q) {
        let extra = u16::try_from(name_lower.len().saturating_sub(q.len())).unwrap_or(u16::MAX);
        return Some(FuzzyScore {
            tier: 1,
            penalty: extra,
            qualified_only: 0,
        });
    }
    if qualified_lower.starts_with(&q) {
        let extra =
            u16::try_from(qualified_lower.len().saturating_sub(q.len())).unwrap_or(u16::MAX);
        return Some(FuzzyScore {
            tier: 1,
            penalty: extra,
            qualified_only: u8::from(!wants_qualified),
        });
    }

    // Tier 2: contiguous substring match.
    if !wants_qualified && let Some(pos) = name_lower.find(&q) {
        let penalty =
            u16::try_from(pos + name_lower.len().saturating_sub(q.len())).unwrap_or(u16::MAX);
        return Some(FuzzyScore {
            tier: 2,
            penalty,
            qualified_only: 0,
        });
    }
    if let Some(pos) = qualified_lower.find(&q) {
        let penalty =
            u16::try_from(pos + qualified_lower.len().saturating_sub(q.len())).unwrap_or(u16::MAX);
        return Some(FuzzyScore {
            tier: 2,
            penalty,
            qualified_only: 1,
        });
    }

    // Tier 3: ordered subsequence match (`fltrmp` -> `filter_map`, `lstmp` -> `list.map`).
    if !wants_qualified && let Some(gap) = subsequence_gap(&q, name_lower) {
        return Some(FuzzyScore {
            tier: 3,
            penalty: gap,
            qualified_only: 0,
        });
    }
    if let Some(gap) = subsequence_gap(&q, qualified_lower) {
        return Some(FuzzyScore {
            tier: 3,
            penalty: gap,
            qualified_only: 1,
        });
    }

    // Tier 4: typo-tolerant Damerau-Levenshtein edit distance.
    let target = if wants_qualified {
        qualified_lower
    } else {
        name_lower
    };
    let max_edits = match q.chars().count() {
        0..=2 => 0,
        3..=5 => 1,
        6..=9 => 2,
        _ => 3,
    };
    if max_edits > 0 {
        let dist = damerau_levenshtein(&q, target);
        if dist <= max_edits {
            return Some(FuzzyScore {
                tier: 4,
                penalty: u16::try_from(dist).unwrap_or(u16::MAX),
                qualified_only: u8::from(wants_qualified),
            });
        }
    }

    None
}

fn subsequence_gap(needle: &str, haystack: &str) -> Option<u16> {
    let mut h_iter = haystack.char_indices();
    let mut first_pos = None;
    let mut last_pos = 0usize;
    let mut matched = 0usize;
    for nc in needle.chars() {
        let mut found = None;
        for (idx, hc) in h_iter.by_ref() {
            if hc == nc {
                found = Some(idx);
                break;
            }
        }
        let pos = found?;
        if first_pos.is_none() {
            first_pos = Some(pos);
        }
        last_pos = pos;
        matched += 1;
    }
    let start = first_pos.unwrap_or(0);
    let span = last_pos.saturating_sub(start).saturating_add(1);
    let gaps = span.saturating_sub(matched);
    u16::try_from(gaps.saturating_add(start)).ok()
}

fn damerau_levenshtein(a: &str, b: &str) -> usize {
    let a_chars: Vec<char> = a.chars().collect();
    let b_chars: Vec<char> = b.chars().collect();
    let (m, n) = (a_chars.len(), b_chars.len());
    if m.abs_diff(n) > 3 {
        return m.abs_diff(n);
    }
    let mut dp = vec![vec![0usize; n + 1]; m + 1];
    for (i, row) in dp.iter_mut().enumerate().take(m + 1) {
        row[0] = i;
    }
    for (j, cell) in dp[0].iter_mut().enumerate().take(n + 1) {
        *cell = j;
    }
    for i in 1..=m {
        for j in 1..=n {
            let cost = usize::from(a_chars[i - 1] != b_chars[j - 1]);
            let mut best = (dp[i - 1][j] + 1)
                .min(dp[i][j - 1] + 1)
                .min(dp[i - 1][j - 1] + cost);
            if i > 1
                && j > 1
                && a_chars[i - 1] == b_chars[j - 2]
                && a_chars[i - 2] == b_chars[j - 1]
            {
                best = best.min(dp[i - 2][j - 2] + 1);
            }
            dp[i][j] = best;
        }
    }
    dp[m][n]
}
