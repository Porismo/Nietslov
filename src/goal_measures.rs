//! Closed optimization over points on a sphere.
use super::{Answer, Certificate, Discovery, Goal, ResourceUsage, Resources, SCHEMA};
use crate::{Int, Result};

#[path = "goal_design.rs"]
pub(crate) mod design;

const INVALID: &str = "unsupported domain, predicate or action";

struct Meter<'a> {
    usage: &'a mut ResourceUsage,
    work: usize,
    live: usize,
}
impl Meter<'_> {
    fn spend(&mut self, n: usize) -> Result<()> {
        if n > self.usage.limits.work - self.work {
            return Err("budget exhausted".into());
        }
        self.work += n;
        Ok(())
    }
    fn reserve(&mut self, n: usize) -> Result<()> {
        self.live = self.live.checked_add(n).ok_or("table size overflow")?;
        self.usage.table(self.live)
    }
}

pub(super) fn request(problem: &str) -> Option<(Goal, &str)> {
    if let Some(p) = problem.strip_prefix(design::MIN) {
        return Some((Goal::Minimum, p));
    }
    Some((Goal::Maximum, problem.strip_prefix(design::MAX)?))
}

fn evaluate((task, text): (Goal, &str), meter: &mut Meter) -> Result<Answer> {
    if text.len() > 2_097_152 {
        return Err("measure size limit".into());
    }
    let s: design::Sphere = serde_json::from_str(text).map_err(|e| e.to_string())?;
    s.evaluate(task, meter)
}

pub(super) fn discover(problem: &str, usage: &mut ResourceUsage) -> Option<Discovery> {
    let text = request(problem)?;
    let mut meter = Meter {
        usage,
        work: 0,
        live: 0,
    };
    let mut d = Discovery {
        goal: Some(text.0),
        ..Default::default()
    };
    match evaluate(text, &mut meter) {
        Ok(answer) => {
            d.certificate = Some(Certificate {
                schema: SCHEMA.into(),
                problem: problem.into(),
                answer,
                depth: 0,
                projection: None,
                composition: None,
                assumptions: vec![],
            })
        }
        Err(e) => d.reason = Some(e),
    }
    d.work = meter.work;
    Some(d)
}

// Rebuild from the complete declaration. The supplied result never
// participates in generating the terms of the calculation.
pub(super) fn replay(c: &Certificate, limits: Resources) -> Option<Result<()>> {
    let text = request(&c.problem)?;
    if c.schema != SCHEMA || c.depth != 0 || c.composition.is_some() || c.projection.is_some() {
        return Some(Err("invalid measure proof".into()));
    }
    let mut usage = ResourceUsage::new(limits);
    Some(
        evaluate(
            text,
            &mut Meter {
                usage: &mut usage,
                work: 0,
                live: 0,
            },
        )
        .and_then(|a| {
            if a == c.answer {
                Ok(())
            } else {
                Err("different measure".into())
            }
        }),
    )
}
