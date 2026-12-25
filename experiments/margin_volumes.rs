//! Two-column transportation sections are capped simplices. The last
//! difference of the number of whole tables in their multiples is their
//! lattice volume. Compare it with inclusion-exclusion in the first column.
use crate::{
    goal::{Answer, Resources},
    manifest::Manifest,
    Result,
};
use serde_json::{json, Value};

pub fn study() -> Result<Value> {
    let mut cases = vec![];
    for n in 3usize..=9 {
        let mut v = 0i64;
        for mask in 0..1u32 << n {
            let j = mask.count_ones() as i64;
            v += (-1i64).pow(j as u32) * (n as i64 - 2 * j).max(0).pow(n as u32 - 1);
        }
        // A(j,i,s) counts i rows of sum 2j whose first column sums to s.
        let d = n - 1;
        let input = Manifest::from_value(
            &json!({"version":1,"tables":{"A":{"indices":["j","i","s"],"rules":[
            {"where":"i=0&s=0","value":1},{"where":"i=0","value":0},
            {"value":"sum(x in 0..min(s,2*j): A(j,i-1,s-x))"}]}},
            "goal":{"evaluate":format!("sum(j in 0..{d}: (-1)^({d}-j)*choose({d},j)*A(j,{n},{n}*j))")}}),
        )?;
        let limits = Resources::with_work(20_000_000);
        let r = input.discover_with_resources(limits)?;
        let mut proof = r.certificate().ok_or("volume proof missing")?;
        if !matches!(&proof.proof.answer,Answer::Value{value} if value==&v.to_string())
            || !proof.verify_against(&input, Some(limits))?
        {
            return Err("slice volume disagreement".into());
        }
        cases.push(json!({"direct":v,"proof":proof,"work":r.result.work}));
        proof.proof.answer = Answer::Value {
            value: (v + 1).to_string(),
        };
        if proof.verify_against(&input, Some(limits))? {
            return Err("changed volume accepted".into());
        }
    }
    Ok(json!({"cases":cases}))
}
