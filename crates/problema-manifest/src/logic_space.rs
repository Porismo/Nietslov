use crate::*;
mod declaration;
mod graph_count;

// Reuse the primary circuit, before diagram construction or search. Each
// conditional has exactly one value for each input assignment.
pub fn manifest_space(p: &V) -> Result<manifest::Space> {
    let pr = logic::Program::new(p)?;
    let mut s = if matches!(
        p["ask"].as_str(),
        Some("count" | "classify" | "min" | "max")
    ) && let Some(layout) = logic::layout(p)?
        && let Some(space) = declaration::LayoutDeclExt::declaration_space(&layout, p)
    {
        space
    } else {
        selector_space(&pr)?
    };
    if has(p, "cost") {
        s.cost = manifest::sum(
            logic::weights(p)?
                .iter()
                .enumerate()
                .map(|(i, w)| format!("({w})*b{i}"))
                .collect(),
        );
    }
    Ok(s)
}
fn selector_space(pr: &logic::Program) -> Result<manifest::Space> {
    let mut s = manifest::Space::default();
    for i in 0..pr.names.len() {
        s.range(&format!("b{i}"), 0, 1)
    }
    let mut gates = vec![];
    let mut shared = Map::new();
    let mut nodes: Vec<String> = vec![];
    for (i, g) in pr.gates.iter().enumerate() {
        let node = match g {
            logic::Gate::Literal(b) | logic::Gate::Guard(_, Some(b)) => u8::from(*b).to_string(),
            logic::Gate::Bit(k) => format!("b{}", pr.names.len() - 1 - k),
            logic::Gate::Guard(_, None) => bail!("unbound Boolean guard"),
            logic::Gate::If(x, y, z) => {
                let (x, y, z) = (&nodes[*x], &nodes[*y], &nodes[*z]);
                match (x.as_str(), y.as_str(), z.as_str()) {
                    ("0", _, _) => z.clone(),
                    ("1", _, _) => y.clone(),
                    (_, "1", "0") => x.clone(),
                    _ if y == z => y.clone(),
                    _ => shared
                        .entry((x.clone(), y.clone(), z.clone()))
                        .or_insert_with_key(|args| {
                            let name = format!("g{i}");
                            gates.push((name.clone(), args.clone()));
                            name
                        })
                        .clone(),
                }
            }
        };
        nodes.push(node);
    }
    // Always retain free input bits, even when the query does not use them.
    // Only the functional auxiliaries can disappear without changing counts.
    let output = &nodes[pr.violation.unwrap_or(pr.root)];
    let mut live = Set::from([output.clone()]);
    for (name, (x, y, z)) in gates.into_iter().rev() {
        if live.remove(&name) {
            s.gates.push((name, format!("{z}+{x}*({y}-{z})")));
            live.extend([x, y, z]);
        }
    }
    s.gates.reverse();
    s.tests.push(format!("{output}=1"));
    Ok(s)
}
