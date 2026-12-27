//! Questions that once needed a method for their own shape, asked of the
//! general rules that replaced those methods.
//!
//! Every line of the data holds a question as it was recorded from the tests
//! and studies of this repository, and the answer of the last revision with
//! such methods (4c90d09). Where the words for it are gone, `ask` holds the
//! same question in the words of today. A published theorem that such a method
//! relied on is now an assumption that the question states. Ten answers with a
//! root in the denominator are written in the form of today, `3 + 1/4*sqrt(2)`.
use super::examples::{all, same};
use crate::{execute, goal::DEFAULT_BUDGET, Result};
use serde::Deserialize;
use serde_json::{json, Value};

const DATA: &str = include_str!("declarations/replaced-methods.jsonl");

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Question {
    was: String,
    answer: String,
    /// The same question in other words.
    #[serde(default)]
    ask: Value,
    /// The budget for the search and for the replay, where the default is too small.
    work: Option<usize>,
    /// Why no rule answers it.
    open: Option<String>,
}

impl Question {
    fn request(&self) -> Value {
        let mut r = match &self.ask {
            Value::Null => json!({"problem": self.was}),
            own => own.clone(),
        };
        let op = if r["manifest"].is_null() {
            "construct"
        } else {
            "manifest"
        };
        r["operation"] = json!(op);
        r["budget"] = json!({"work": self.work.unwrap_or(DEFAULT_BUDGET)});
        r
    }

    /// Ask, compare with the old answer and replay.
    fn ask(&self) -> Result<Value> {
        let found = execute(&self.request())?;
        let certificate = &found["certificate"];
        match (certificate.is_null(), &self.open) {
            (true, Some(_)) => return Ok(found["work"].clone()),
            (true, None) => return Err(format!("no answer: {}", found["reason"])),
            (false, Some(_)) => return Err("answered, so it is no longer open".into()),
            (false, None) => {}
        }
        if !same(&found["answer"], &json!(self.answer)) {
            let answer = &found["answer"];
            return Err(format!("the answer is {answer}, not {}", self.answer));
        }
        let mut check = json!({"operation": "verify", "certificate": certificate});
        if let Some(work) = self.work {
            check["budget"] = json!({ "work": work });
        }
        let replay = execute(&check)?;
        if replay["valid"] != true {
            return Err("the certificate does not replay".into());
        }
        Ok(found["work"].clone())
    }
}

pub fn study() -> Result<Value> {
    let lines = DATA.lines().map(serde_json::from_str::<Question>);
    let list = lines
        .collect::<std::result::Result<Vec<_>, _>>()
        .map_err(|e| e.to_string())?;
    let mut work = 0;
    let mut wrong = vec![];
    for (q, r) in list.iter().zip(all(&list, Question::ask)) {
        match r {
            Ok(w) => work += w.as_u64().unwrap_or(0),
            Err(e) => wrong.push(format!("{}\n    {e}", q.was)),
        }
    }
    if !wrong.is_empty() {
        let (n, of) = (wrong.len(), list.len());
        return Err(format!("{n} of {of} questions fail:\n{}", wrong.join("\n")));
    }
    let count = |f: &dyn Fn(&Question) -> bool| list.iter().filter(|q| f(q)).count();
    let assumes = |q: &Question| {
        q.ask["problem"]
            .as_str()
            .is_some_and(|p| p.contains("; assume "))
    };
    let own = |q: &Question| q.ask.is_null();
    let open: Vec<_> = list
        .iter()
        .filter_map(|q| Some(json!({"question": q.was, "why": q.open.as_ref()?})))
        .collect();
    Ok(json!({
        "questions": list.len(),
        "in_the_same_words": count(&|q| own(q) && q.open.is_none()),
        "in_other_words": count(&|q| !own(q) && !assumes(q) && q.open.is_none()),
        "with_a_stated_theorem": count(&|q| assumes(q) && q.open.is_none()),
        "open": open,
        "work": work,
    }))
}
