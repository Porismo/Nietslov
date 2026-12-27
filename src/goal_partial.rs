//! What a search had ruled out when its budget ended. A bound alone never
//! supplies a witness or an exact answer.
use super::space;
use crate::{
    goal::{
        assume, discover, input,
        squares::{self, Squares},
        Answer, Goal, Problem,
    },
    Rational, Result,
};
use serde::{Deserialize, Serialize};

pub const SCHEMA: &str = "nietslov/bound/v2";

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Bound {
    pub schema: String,
    pub problem: String,
    pub direction: Direction,
    pub value: String,
    /// The difference is a sum of squares, times the given rows. Without
    /// this proof the same search has to find the bound again.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub squares: Option<Box<Squares>>,
}
#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Direction {
    Lower,
    Upper,
}

impl Direction {
    /// The side on which a question about a best value can be bounded.
    fn of(p: &Problem) -> Option<Self> {
        let goal = match &p.space {
            Some(space::Plan::Axes(s)) => s.best()?,
            _ => p.task,
        };
        match goal {
            Goal::Minimum => Some(Self::Lower),
            Goal::Maximum => Some(Self::Upper),
            _ => None,
        }
    }
}

impl Bound {
    pub(in crate::goal) fn new(problem: &str, (direction, value): (Direction, Rational)) -> Self {
        Self {
            schema: SCHEMA.into(),
            problem: problem.into(),
            direction,
            value: value.to_string(),
            squares: None,
        }
    }

    /// A bound for a best value over the reals that no known point reaches.
    pub(in crate::goal) fn squares(
        problem: &str,
        task: Goal,
        value: String,
        proof: Squares,
    ) -> Self {
        let direction = match task {
            Goal::Maximum => Direction::Upper,
            _ => Direction::Lower,
        };
        Self {
            schema: SCHEMA.into(),
            problem: problem.into(),
            direction,
            value,
            squares: Some(Box::new(proof)),
        }
    }

    /// Check the proof, or search again. What this much work finds or rules
    /// out has to reach the bound. An error means that it did not suffice.
    pub fn verify(&self, work: usize) -> Result<bool> {
        if let Some(proof) = self.squares.as_ref().filter(|_| self.schema == SCHEMA) {
            let task = match self.direction {
                Direction::Lower => Goal::Minimum,
                Direction::Upper => Goal::Maximum,
            };
            let (plain, _) = assume::split(&self.problem)?;
            return squares::bounds(&plain, task, &self.value, proof, work);
        }
        // The sense comes from the conditions, assumed or not.
        let sense = assume::split(&self.problem)
            .and_then(|(plain, _)| input::parse(&plain))
            .ok()
            .as_ref()
            .and_then(Direction::of);
        let Ok(value) = self.value.parse::<Rational>() else {
            return Ok(false);
        };
        if self.schema != SCHEMA || sense != Some(self.direction) {
            return Ok(false);
        }
        let reached = |v: &str| {
            v.parse::<Rational>().is_ok_and(|v| match self.direction {
                Direction::Lower => value <= v,
                Direction::Upper => value >= v,
            })
        };
        let d = discover(&self.problem, work);
        match (d.certificate.map(|c| c.answer), d.partial) {
            (Some(Answer::Value { value } | Answer::Extremum { value, .. }), _) => {
                Ok(reached(&value))
            }
            (Some(_), _) => Ok(false),
            (None, Some(b)) if reached(&b.value) => Ok(true),
            _ => Err("budget exhausted".into()),
        }
    }
}
