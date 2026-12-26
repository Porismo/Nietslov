//! Bounds on a larger domain, and exact points of the unmodified
//! expression DAG that attain them.
use super::{Domain, Graph, Id, Node, EXHAUSTED};
use crate::{
    goal::{Answer, BoundIdentity as Identity, Goal, Problem},
    Int, Rational as Q, Result,
};
use num_traits::Zero;
#[path = "goal_affine_program.rs"]
mod affine_program;
pub(in crate::goal) use affine_program::cheapest;
#[path = "goal_multipliers.rs"]
mod multipliers;

pub(super) fn spend(left: &mut usize, n: usize) -> Result<()> {
    *left = left.checked_sub(n).ok_or(EXHAUSTED)?;
    Ok(())
}
fn integer(n: impl Into<Int>) -> Q {
    Q::from_integer(n.into())
}

impl Graph {
    pub(super) fn variable(&self, id: usize) -> Option<usize> {
        if let Node::Var(v) = self.nodes[id] {
            Some(v)
        } else {
            None
        }
    }

    fn signed_literal(&self, u: Id) -> Option<Q> {
        match self.nodes[u] {
            Node::Num(q) => Some(integer(q)),
            Node::Binary('-', a, b) if matches!(self.nodes[a], Node::Num(0)) => match self.nodes[b]
            {
                Node::Num(q) => Some(-integer(q)),
                _ => None,
            },
            _ => None,
        }
    }

    fn product_axes(&self, id: usize) -> Option<(usize, usize)> {
        match self.nodes[id] {
            Node::Binary('*', a, b) => Some((self.variable(a)?, self.variable(b)?)),
            Node::Power(x, 2) => Some((self.variable(x)?, self.variable(x)?)),
            _ => None,
        }
    }

    // Split only associative operations. Count repeated references with
    // multiplicity and charge them before expanding shared subexpressions.
    pub(super) fn split(&self, root: Id, op: char, left: &mut usize) -> Result<Vec<Id>> {
        let mut todo = vec![root];
        let mut parts = vec![];
        while let Some(i) = todo.pop() {
            spend(left, 1)?;
            match self.nodes[i] {
                Node::Binary(a, j, k) if a == op => todo.extend([k, j]),
                _ => parts.push(i),
            }
        }
        Ok(parts)
    }
    fn attained(&self, x: &[Q], value: &Q, left: &mut usize) -> Result<bool> {
        spend(left, self.nodes.len())?;
        if !self.distinct.is_empty()
            || x.len() != self.domains.len()
            || !self.domains.iter().zip(x).all(|(d, a)| match d {
                Domain::Real => true,
                Domain::Nonnegative => a >= &Q::zero(),
                Domain::Positive => a > &Q::zero(),
                _ => false,
            })
        {
            return Ok(false);
        }
        let mut v: Vec<Q> = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let z = match *node {
                Node::Var(i) => x[i].clone(),
                Node::Num(n) => integer(n),
                Node::Binary('+', a, b) => &v[a] + &v[b],
                Node::Binary('-', a, b) => &v[a] - &v[b],
                Node::Binary('*', a, b) => &v[a] * &v[b],
                Node::Power(a, k) => v[a].pow(k as i32),
                _ => return Ok(false),
            };
            if z.numer().bits() > 1024 || z.denom().bits() > 1024 {
                return Ok(false);
            }
            v.push(z);
        }
        Ok(v[self.target] == *value
            && self.rows.iter().all(|&(i, op, j)| match op {
                "=" => v[i] == v[j],
                "<" => v[i] < v[j],
                "<=" => v[i] <= v[j],
                ">" => v[i] > v[j],
                ">=" => v[i] >= v[j],
                "!=" => v[i] != v[j],
                _ => false,
            }))
    }

    pub(in crate::goal) fn search_sharp(
        &self,
        p: &Problem,
        left: &mut usize,
    ) -> Result<Option<Answer>> {
        // Leave most of the work for the other methods if this one fails.
        let share = *left / 4;
        let mut own = share;
        let found = self.multipliers(p, &mut own);
        spend(left, share - own)?;
        match found {
            Err(e) if e == EXHAUSTED => Ok(None),
            found => found,
        }
    }
}
