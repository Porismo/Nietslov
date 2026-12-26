//! Equations that hold at every point although no row states them, such as
//! x = 1 where x^2 + y^2 = 1 and x >= 1. Numerical points show them. A bound
//! on the sum of their squares proves them.
use super::{
    number::Field,
    polynomial::{float, simplest, Monomial, Poly},
    solve::{Climb, Effort},
    steps::{echelon, Stage, Step},
    view::View,
    SquareBlock,
};
use crate::{Rational as Q, Result};
use num_traits::One;

/// Where rows only touch, numerical points are this far off.
const NOISE: f64 = 1e-3;

/// Each coordinate that is an affine function of the ones chosen before it.
fn relations(samples: &[Vec<f64>], live: &[usize]) -> Vec<Poly> {
    let count = samples.len() as f64;
    let mean = |i: usize| samples.iter().map(|x| x[i]).sum::<f64>() / count;
    // Deviations from the mean, one line for each unknown.
    let mut lines: Vec<(usize, Vec<f64>)> = live
        .iter()
        .map(|&i| (i, samples.iter().map(|x| x[i] - mean(i)).collect()))
        .collect();
    let size = |v: &[f64]| (v.iter().map(|x| x * x).sum::<f64>() / count).sqrt();
    let near = |i: usize| NOISE * mean(i).abs().max(1.0);
    let mut chosen: Vec<(usize, Vec<f64>)> = vec![];
    while let Some(at) = (0..lines.len())
        .filter(|&k| size(&lines[k].1) > near(lines[k].0))
        .max_by(|&a, &b| size(&lines[a].1).total_cmp(&size(&lines[b].1)))
    {
        let (i, own) = lines.swap_remove(at);
        let norm: f64 = own.iter().map(|x| x * x).sum();
        for (_, line) in &mut lines {
            let by = line.iter().zip(&own).map(|(a, b)| a * b).sum::<f64>() / norm;
            line.iter_mut().zip(&own).for_each(|(a, b)| *a -= by * b);
        }
        chosen.push((i, own));
    }
    // Few points lie on many planes.
    if lines.is_empty() || samples.len() < chosen.len() + 3 {
        return vec![];
    }
    let form = |i: usize| -> Option<Poly> {
        // Solve for the multiples of the chosen coordinates from the last.
        let mut p = Poly::unknown(i);
        let mut rest: Vec<f64> = samples.iter().map(|x| x[i]).collect();
        for (k, own) in chosen.iter().rev() {
            let norm: f64 = own.iter().map(|x| x * x).sum();
            let by = rest.iter().zip(own).map(|(a, b)| a * b).sum::<f64>() / norm;
            let slack = NOISE / size(own).max(NOISE);
            let q = simplest(by - slack, by + slack)?;
            for (r, x) in rest.iter_mut().zip(samples) {
                *r -= float(&q) * x[*k];
            }
            p.add(Monomial::power(*k, 1), -q);
        }
        let c = rest.iter().sum::<f64>() / count;
        let slack = NOISE * c.abs().max(1.0);
        p.add(Monomial::ONE, -simplest(c - slack, c + slack)?);
        Some(p)
    };
    lines.iter().filter_map(|(i, _)| form(*i)).collect()
}

impl Stage {
    /// Add linear equations that all points meet and that no linear equations
    /// imply. Whether there were any.
    pub fn tighten(&mut self, samples: &[Vec<f64>], left: &mut usize) -> Result<bool> {
        let mut forms = relations(samples, &self.s.live());
        if forms.is_empty() {
            return Ok(false);
        }
        let line = |p: &Poly| p.0.iter().map(|(m, c)| (*m, c.clone())).collect();
        let given = self.s.equal.iter().filter(|p| p.degree() == 1);
        let mut given = echelon(given.map(line), usize::MAX, left)?;
        let mut new = vec![];
        for p in forms {
            let count = given.len();
            let rows = given.into_values().chain([line(&p)]);
            given = echelon(rows, usize::MAX, left)?;
            if given.len() > count {
                new.push(p);
            }
        }
        forms = new;
        if forms.is_empty() {
            return Ok(false);
        }
        let mut question = self.s.clone();
        question.objective = Poly::default();
        for p in &forms {
            let square = p.product(p, left)?;
            question.objective.combine(&square, &-Q::one());
        }
        let live = question.live();
        let size: Vec<f64> = (0..question.names.len())
            .map(|i| samples.iter().map(|x| x[i].abs()).fold(0.1, f64::max))
            .collect();
        let stage = Stage::new(question.clone(), Field::default());
        let view = View::shifted(stage, vec![live], vec![], size, left)?;
        let mut climb = Climb::new(&question);
        let share = *left / 4;
        let mut own = share;
        let mut found = None;
        for reach in view.reaches().into_iter().take(6) {
            match climb.attempt(&view, reach, Effort::Even, samples, &mut own) {
                Ok((Some(f), _)) if f.value.is_zero() => {
                    found = Some(f.proof);
                    break;
                }
                Ok(_) => {}
                Err(_) => break,
            }
        }
        *left -= share - own;
        let Some(proof) = found.filter(|p| p.steps.is_empty() && p.power == 0) else {
            return Ok(false);
        };
        let mut squares = proof.squares;
        let line = |i: usize| (0..=i).map(|k| u8::from(i == k).to_string()).collect();
        squares.push(SquareBlock {
            rows: vec![],
            basis: forms.iter().map(|p| p.write(&self.s.names)).collect(),
            gram: (0..forms.len()).map(line).collect(),
        });
        let equations = proof.equations;
        self.apply(Step::Vanish { squares, equations }, left)?;
        Ok(true)
    }
}
