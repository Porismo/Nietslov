//! Guided native replay for finite questions: compare recorded strategy plans
//! against unguided replay across line orders, block cuts, case splits, share
//! bounds, factored product sums, optimizers, probabilities, and orbit counts.
use crate::{
    goal::{
        discover_with_resources, Answer, Certificate, FinitePlan, FiniteStep, LinePart, Resources,
    },
    Result,
};
use serde_json::{json, Value};
use std::collections::BTreeSet;

fn min_replay_work(cert: &Certificate, upper: usize) -> Result<usize> {
    if !cert.verify_with_resources(Resources::with_work(upper))? {
        return Err("certificate rejected during replay measurement".into());
    }
    let (mut lo, mut hi) = (0usize, upper);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        match cert.verify_with_resources(Resources::with_work(mid)) {
            Ok(true) => hi = mid,
            Ok(false) => return Err("certificate rejected under tighter work limit".into()),
            Err(_) => lo = mid + 1,
        }
    }
    Ok(lo)
}

fn latin_square(n: usize) -> String {
    let vars: Vec<String> = (0..n * n).map(|i| format!("x{i}")).collect();
    let mut rules = Vec::new();
    for b in 0..n * n {
        for a in 0..b {
            if a / n == b / n || a % n == b % n {
                rules.push(format!("x{a}!=x{b}"));
            }
        }
    }
    format!(
        "Space {} in 1..{n}; where {}; count",
        vars.join(","),
        rules.join(" & ")
    )
}

fn no_rectangles(n: usize, goal: &str) -> String {
    let vars: Vec<String> = (0..n * n).map(|i| format!("v{i}")).collect();
    let mut rules = Vec::new();
    for b in 0..n {
        for a in 0..b {
            for d in 0..n {
                for c in 0..d {
                    rules.push(format!(
                        "v{}+v{}+v{}+v{}<4",
                        n * a + c,
                        n * a + d,
                        n * b + c,
                        n * b + d
                    ));
                }
            }
        }
    }
    format!(
        "Space {} in 0..1; where {}; {goal} {}",
        vars.join(","),
        rules.join(" & "),
        vars.join("+")
    )
}

fn alternating_permutations(n: usize) -> String {
    let vars: Vec<String> = (0..n).map(|i| format!("p{i}")).collect();
    let rules: Vec<String> = (1..n)
        .map(|i| {
            format!(
                "p{}{}{}",
                i - 1,
                if i % 2 == 1 { "<" } else { ">" },
                vars[i]
            )
        })
        .collect();
    format!(
        "Space draw {} from 1..{n}; where {}; count",
        vars.join(","),
        rules.join(" & ")
    )
}

fn weighted_matching_minimizer() -> String {
    let mut vars = Vec::new();
    let mut rules = Vec::new();
    let mut terms = Vec::new();
    let weights = [[9, 2, 7, 8], [6, 4, 3, 7], [5, 8, 1, 8], [7, 6, 9, 4]];
    for (r, row_weights) in weights.iter().enumerate() {
        let row: Vec<String> = (0..4).map(|c| format!("x{r}{c}")).collect();
        rules.push(format!("{}=1", row.join("+")));
        for (c, &w) in row_weights.iter().enumerate() {
            vars.push(format!("x{r}{c}"));
            terms.push(format!("{w}*x{r}{c}"));
        }
    }
    for c in 0..4 {
        let col: Vec<String> = (0..4).map(|r| format!("x{r}{c}")).collect();
        rules.push(format!("{}=1", col.join("+")));
    }
    format!(
        "Space {} in 0..1; where {}; minimizer {}",
        vars.join(","),
        rules.join(" & "),
        terms.join("+")
    )
}

fn step_tags(plan: &FinitePlan) -> Vec<&'static str> {
    let mut tags = Vec::new();
    for step in &plan.steps {
        match step {
            FiniteStep::Direct => tags.push("direct"),
            FiniteStep::Cases => tags.push("cases"),
            FiniteStep::Share => tags.push("share"),
            FiniteStep::Added { apart: true } => tags.push("added_apart"),
            FiniteStep::Added { apart: false } => tags.push("added_whole"),
            FiniteStep::Line { parts } => {
                tags.push("line");
                for part in parts {
                    match part {
                        LinePart::Order { .. } => tags.push("line_order"),
                        LinePart::Blocks { .. } => tags.push("line_blocks"),
                    }
                }
            }
        }
    }
    tags
}

fn alternating_count(n: usize) -> u128 {
    // Entringer triangle for alternating permutations starting with p0 < p1.
    let mut row = vec![1u128];
    for k in 1..n {
        let mut next = vec![0u128; k + 1];
        for j in 1..=k {
            next[j] = next[j - 1] + row[k - j];
        }
        row = next;
    }
    row.into_iter().sum()
}

fn product_sum_control(vars: usize, max_val: usize, target_sum: usize) -> u128 {
    let mut dp = vec![0u128; target_sum + 1];
    dp[0] = 1;
    for _ in 0..vars {
        let mut next = vec![0u128; target_sum + 1];
        for (s, &ways) in dp.iter().enumerate() {
            if ways == 0 {
                continue;
            }
            for x in 1..=max_val {
                if s + x <= target_sum {
                    next[s + x] += ways * x as u128;
                }
            }
        }
        dp = next;
    }
    dp[target_sum]
}

fn whole_sum_control() -> u64 {
    let mut total = 0u64;
    for a in 0..=4 {
        for b in 0..=4 {
            for c in 0..=4 {
                for d in 0..=4 {
                    let s = a + b + c + d;
                    if s <= 10 && 10 - s <= 4 {
                        let e = 10 - s;
                        total += (a.max(b) + c.max(d) + e) as u64;
                    }
                }
            }
        }
    }
    total
}

fn dice_prob_control() -> String {
    let (mut all, mut hit) = (0u64, 0u64);
    for a in 1..=6 {
        for b in 1..=6 {
            for c in 1..=6 {
                for d in 1..=6 {
                    for e in 1..=6 {
                        let f = 21i32 - (a + b + c + d + e);
                        if (1..=6).contains(&f) {
                            all += 1;
                            if a == b {
                                hit += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    let (mut x, mut y) = (hit, all);
    while y != 0 {
        (x, y) = (y, x % y);
    }
    format!("{}/{}", hit / x, all / x)
}

fn dihedral_c6_colorings() -> usize {
    let mut orbits: BTreeSet<[u8; 6]> = BTreeSet::new();
    for code in 0..3usize.pow(6) {
        let mut c = [0u8; 6];
        let mut t = code;
        for slot in &mut c {
            *slot = (t % 3) as u8;
            t /= 3;
        }
        if (0..6).any(|i| c[i] == c[(i + 1) % 6]) {
            continue;
        }
        let mut best = c;
        for rev in [false, true] {
            for shift in 0..6 {
                let mut img = [0u8; 6];
                for (i, slot) in img.iter_mut().enumerate() {
                    let j = if rev {
                        (6 + shift - i) % 6
                    } else {
                        (i + shift) % 6
                    };
                    *slot = c[j];
                }
                best = best.min(img);
            }
        }
        orbits.insert(best);
    }
    orbits.len()
}

pub fn study() -> Result<Value> {
    let limits = Resources::with_work(2_000_000);
    let suite: Vec<(&str, String, String)> = vec![
        (
            "alternating-line",
            alternating_permutations(16),
            alternating_count(16).to_string(),
        ),
        ("latin-blocks", latin_square(6), "812851200".into()),
        ("no-rect-share-max", no_rectangles(6, "maximum"), "16".into()),
        (
            "no-rect-share-maximizer",
            no_rectangles(5, "maximizer"),
            "12".into(),
        ),
        (
            "assignment-minimizer",
            weighted_matching_minimizer(),
            "13".into(),
        ),
        (
            "factored-product-sum",
            "Space x0,x1,x2,x3,x4,x5,x6,x7 in 0..4; where x0+x1+x2+x3+x4+x5+x6+x7=12; sum x0*x1*x2*x3*x4*x5*x6*x7".into(),
            product_sum_control(8, 4, 12).to_string(),
        ),
        (
            "whole-target-sum",
            "Space x0,x1,x2,x3,x4 in 0..4; where x0+x1+x2+x3+x4=10; sum max(x0,x1)+max(x2,x3)+x4".into(),
            whole_sum_control().to_string(),
        ),
        (
            "conditional-probability",
            "Space a,b,c,d,e,f in 1..6; where a+b+c+d+e+f=21; probability a=b".into(),
            dice_prob_control(),
        ),
        (
            "orbit-alike-count",
            "Space a,b,c,d,e,f in 1..3; where a!=b & b!=c & c!=d & d!=e & e!=f & f!=a; alike (a,b,c,d,e,f),(a,f)(b,e)(c,d); count".into(),
            dihedral_c6_colorings().to_string(),
        ),
        (
            "same-value-find",
            "Space a,b,c,d in 0..4; where a+b=4 & c+d=4; find a+b+c+d".into(),
            "8".into(),
        ),
        (
            "empty-direct-minimizer",
            "Space a,b,c,d in 0..2; where a+b+c+d=5 & a+b<=2 & c+d<=2; minimizer a+b+c+d".into(),
            "empty".into(),
        ),
    ];

    let mut cases = Vec::new();
    let mut seen_tags: BTreeSet<&'static str> = BTreeSet::new();
    let mut total_discovery = 0usize;
    let mut total_unguided = 0usize;
    let mut total_guided = 0usize;
    let mut saved_cases = 0usize;

    for (name, problem, expected) in &suite {
        let d = discover_with_resources(problem, limits);
        let cert = d
            .certificate
            .ok_or_else(|| format!("{name}: missing certificate ({:?})", d.reason))?;
        let actual = match &cert.answer {
            Answer::Count { count } => count.as_str(),
            Answer::Value { value } => value.as_str(),
            Answer::Extremum { value, .. } => value.as_str(),
            Answer::Empty => "empty",
            other => return Err(format!("{name}: unexpected answer {other:?}")),
        };
        if actual != expected.as_str() {
            return Err(format!("{name}: expected {expected}, got {actual}"));
        }
        let plan = cert
            .finite
            .as_ref()
            .ok_or_else(|| format!("{name}: missing finite replay plan"))?;
        let tags = step_tags(plan);
        seen_tags.extend(tags.iter().copied());

        let guided = min_replay_work(&cert, d.work)?;
        let mut legacy = cert.clone();
        legacy.finite = None;
        let unguided = min_replay_work(&legacy, d.work)?;

        if guided > unguided || guided > d.work {
            return Err(format!(
                "{name}: guided replay work ({guided}) exceeded unguided ({unguided}) or discovery ({})",
                d.work
            ));
        }
        if guided < unguided {
            saved_cases += 1;
        }
        total_discovery += d.work;
        total_unguided += unguided;
        total_guided += guided;

        // Adversarial checks on every certificate.
        let mut wrong = cert.clone();
        wrong.answer = Answer::Count {
            count: "999999999999999999999".into(),
        };
        if wrong.verify_with_resources(limits)? {
            return Err(format!("{name}: wrong answer accepted"));
        }
        let mut extra = cert.clone();
        if let Some(p) = &mut extra.finite {
            p.steps.push(FiniteStep::Direct);
        }
        if extra.verify_with_resources(limits)? {
            return Err(format!("{name}: trailing step accepted"));
        }
        let mut truncated = cert.clone();
        if let Some(p) = &mut truncated.finite {
            p.steps.pop();
        }
        if truncated.verify_with_resources(limits)? {
            return Err(format!("{name}: truncated plan accepted"));
        }

        cases.push(json!({
            "name": name,
            "answer": actual,
            "steps": plan.steps.len(),
            "tags": tags,
            "discovery_work": d.work,
            "unguided_work": unguided,
            "guided_work": guided,
            "saved_work": unguided - guided,
        }));
    }

    // Verify all key strategy variants appeared and meaningful savings occurred.
    for required in [
        "direct",
        "cases",
        "share",
        "line_order",
        "line_blocks",
        "added_apart",
        "added_whole",
    ] {
        if !seen_tags.contains(required) {
            return Err(format!(
                "missing strategy coverage for {required} (saw {seen_tags:?})"
            ));
        }
    }
    if total_guided >= total_unguided || saved_cases < 5 {
        return Err(format!(
            "expected guided replay savings (guided={total_guided}, unguided={total_unguided}, saved_cases={saved_cases})"
        ));
    }

    // Reject forged finite plan on a non-finite algebraic certificate.
    let mut algebraic = discover_with_resources("Determine (r+s)^2 given r+s=13", limits)
        .certificate
        .ok_or("missing algebraic certificate")?;
    algebraic.finite = Some(FinitePlan {
        steps: vec![FiniteStep::Direct],
    });
    if algebraic.verify_with_resources(limits)? {
        return Err("finite plan accepted on non-finite certificate".into());
    }

    // Reject duplicate and out-of-range variable indices in a line order.
    let line_cert = discover_with_resources(&alternating_permutations(14), limits)
        .certificate
        .ok_or("missing line certificate")?;
    for bad_vars in [
        vec![0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
        vec![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 999],
    ] {
        let mut tampered = line_cert.clone();
        tampered.finite = Some(FinitePlan {
            steps: vec![FiniteStep::Line {
                parts: vec![LinePart::Order { vars: bad_vars }],
            }],
        });
        if tampered.verify_with_resources(limits)? {
            return Err("tampered line order accepted".into());
        }
    }

    Ok(json!({
        "cases": cases,
        "total_discovery_work": total_discovery,
        "total_unguided_work": total_unguided,
        "total_guided_work": total_guided,
        "saved_cases": saved_cases,
        "covered_tags": seen_tags,
    }))
}
