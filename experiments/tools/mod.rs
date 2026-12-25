//! Searches that only the studies use. The solver's own build has none of
//! them. Their operations work where the studies do.
pub mod construction;
pub mod reduction;
pub mod successors;

use crate::{lean, sweep::Objective, wire, Nat, Result};
use serde_json::{json, Value};
use wire::{array, list, number, numbers, optional, parse, size};

const FAMILY: &str = "nietslov/family/v1";
const REDUCTION: &str = "nietslov/reduction/v1";

pub fn family_certificate(c: &construction::Certificate) -> Value {
    json!({"schema":FAMILY,"problem":c.problem,
        "witness":{"rows":c.rows,"step":c.step,"modulus":c.modulus,"measure":c.measure}})
}

pub fn parse_family(v: &Value) -> Result<construction::Certificate> {
    let w = &v["witness"];
    let c = construction::Certificate {
        problem: parse(&v["problem"])?,
        rows: parse(&w["rows"])?,
        step: parse(&w["step"])?,
        modulus: size(&w["modulus"])?,
        measure: parse(&w["measure"])?,
    };
    if &family_certificate(&c) != v {
        return Err("invalid family certificate".into());
    }
    Ok(c)
}

pub fn reduction_certificate(c: &reduction::Certificate) -> Value {
    let rules: Vec<_> = c
        .rules
        .iter()
        .map(|r| json!({"steps":r.steps,"bases":r.bases,"strides":numbers(&r.strides)}))
        .collect();
    json!({"schema":REDUCTION,"problem":{"branches":c.branches},"witness":{"rules":rules}})
}

pub fn parse_reduction(v: &Value) -> Result<reduction::Certificate> {
    let branches = parse(&v["problem"]["branches"])?;
    let rules = list(&v["witness"]["rules"], |row| {
        let strides = wire::naturals(&row["strides"])?
            .try_into()
            .map_err(|_| "expected two strides")?;
        Ok(reduction::Rule {
            steps: parse(&row["steps"])?,
            bases: parse(&row["bases"])?,
            strides,
        })
    })?;
    let c = reduction::Certificate { branches, rules };
    if &reduction_certificate(&c) != v {
        return Err("invalid reduction certificate".into());
    }
    Ok(c)
}

pub fn verify_family(c: &construction::Certificate) -> Result<bool> {
    lean::verify_source(&c.lean_source()?, "family")
}

pub fn verify_reduction(c: &reduction::Certificate) -> Result<bool> {
    lean::verify_source(&c.lean_source()?, "reduction")
}

/// The answer to a request for one of these searches or None for any other.
pub(crate) fn execute(op: &str, args: &Value) -> Option<Result<Value>> {
    let schema = &args["certificate"]["schema"];
    let problem = &args["problem"];
    Some(match op {
        "construct" if problem.is_object() && problem.get("operator").is_none() => construct(args),
        "reduce" => reduce(args),
        "successor_sweep" => successor_sweep(args),
        "verify" | "lean_source" if schema == FAMILY || schema == REDUCTION => check(op, args),
        _ => return None,
    })
}

fn construct(args: &Value) -> Result<Value> {
    let problem = parse(&args["problem"])?;
    let budget = optional(args, "budget", size)?.unwrap_or(construction::DEFAULT_BUDGET);
    let strategy = optional(args, "strategy", parse)?.unwrap_or_default();
    let d = construction::discover_with(&problem, budget, strategy)?;
    let certificate = d.certificate.as_ref().map(family_certificate);
    let mut answer = json!({"status":if certificate.is_some() {"found"} else {"unknown"},
        "certificate":certificate,"work":d.work,"rounds":d.rounds,"anchors":d.anchors});
    if let Some(trace) = d.auxiliary {
        answer["auxiliary"] = json!(trace);
    }
    Ok(answer)
}

fn reduce(args: &Value) -> Result<Value> {
    let given = |key: &&str| args.get(*key).is_some();
    if ["certificate", "starts"].iter().any(given) {
        if ["branches", "through", "depth", "extra", "budget"]
            .iter()
            .any(given)
        {
            return Err("supply certificate and starts separately from discovery inputs".into());
        }
        let c = parse_reduction(&args["certificate"])?;
        return Ok(json!(c.apply(&parse::<Vec<u64>>(&args["starts"])?)?));
    }
    let branches: Vec<[u64; 2]> = parse(&args["branches"])?;
    let through = parse(&args["through"])?;
    let d = reduction::discover(
        &branches,
        through,
        size(&args["depth"])?,
        optional(args, "extra", size)?.unwrap_or(0),
        optional(args, "budget", size)?.unwrap_or(reduction::DEFAULT_BUDGET),
    )?;
    let certificate = d.certificate.as_ref().map(reduction_certificate);
    Ok(
        json!({"status":if certificate.is_some() {"found"} else {"unknown"},
        "certificate":certificate, "finished":d.through==through, "through":d.through,
        "work":d.work, "drops":d.drops, "reduced":d.reduced, "unresolved":d.unresolved}),
    )
}

fn check(op: &str, args: &Value) -> Result<Value> {
    if args.get("manifest").is_some() {
        return Err("expected a manifest certificate".into());
    }
    if args.get("budget").is_some() {
        return Err("replay budgets require a goal certificate".into());
    }
    let input = &args["certificate"];
    let (valid, source, kind) = if input["schema"] == FAMILY {
        let c = parse_family(input)?;
        (c.verify(), c.lean_source(), "family")
    } else {
        let c = parse_reduction(input)?;
        (c.verify(), c.lean_source(), "reduction")
    };
    if op == "lean_source" {
        return Ok(json!(source?));
    }
    let verifier = args.get("verifier").map_or(Some("native"), Value::as_str);
    let valid = match verifier {
        Some("native") => valid,
        Some("lean") => lean::verify_source(&source?, kind)?,
        _ => return Err("expected verifier native or lean".into()),
    };
    Ok(json!({"problem":input["problem"],"verifier":verifier,"valid":valid}))
}

fn successor_sweep(args: &Value) -> Result<Value> {
    let site_mask = |x: &Value| {
        usize::try_from(wire::mask(x)?).map_err(|_| "site outside successor domain".to_string())
    };
    let objective: Objective = wire::objective(args)?;
    let observations = wire::observations(args)?
        .iter()
        .map(|p| {
            let [a, b] = array(p)? else {
                return Err("expected [seed, response]".into());
            };
            Ok((site_mask(a)?, site_mask(b)?))
        })
        .collect::<Result<Vec<_>>>()?;
    let probes = optional(args, "probes", |v| list(v, site_mask))?;
    let found = successors::successor_sweep(
        size(&args["sites"])?,
        &observations,
        probes.as_deref(),
        objective,
    )?;
    let sites = |set: usize| wire::indices(set as u64);
    let remaining = Nat::from(found.remaining);
    let probe = match found.split {
        None => json!({"status":"complete"}),
        Some(s) => json!({"status":if s.worst == remaining {"unresolved"} else {"ask"},
            "worst":number(s.worst),"sum_squares":number(s.sum_squares),"seed":sites(s.probe)}),
    };
    let mut result =
        json!({"remaining":number(&remaining),"behaviors":number(&remaining),"probe":probe});
    if let Some(rows) = found.resolved {
        result["resolved"] = rows.into_iter().map(sites).collect();
    }
    Ok(result)
}
