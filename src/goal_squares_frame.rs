//! Exact coordinates behind computed ones. Dot products do not change when
//! all points turn together, so they are read first, and the points are then
//! put into the frame that the longest of them span.
use super::{long, number::Field, place, polynomial::Poly, spend};
use crate::Result;

/// A number that is zero, a short fraction or a root of a short equation.
pub(in crate::goal) fn recognise(field: &mut Field, v: f64) -> Option<Poly> {
    place::read(field, v)
}

/// An exact point with the dot products of a computed one. The question only
/// tells which unknowns are coordinates. Callers check the rows.
pub(in crate::goal) fn settle(
    text: &str,
    x: &[f64],
    left: &mut usize,
) -> Result<Option<(Field, Vec<Poly>)>> {
    let Some((_, s)) = long(text, left)? else {
        return Ok(None);
    };
    let Some(points) = s.points(left)? else {
        return Ok(None);
    };
    let list = points.0;
    let (n, d) = (list.len(), list[0].len());
    let mut field = Field::default();
    let mut out: Vec<Option<Poly>> = vec![None; x.len()];
    let mut table = vec![vec![Poly::default(); n]; n];
    spend(left, n * n * d)?;
    for (a, b) in (0..n).flat_map(|a| (0..=a).map(move |b| (a, b))) {
        let dot = (0..d).map(|k| x[list[a][k]] * x[list[b][k]]).sum();
        let Some(p) = recognise(&mut field, dot) else {
            return Ok(None);
        };
        table[a][b] = p.clone();
        table[b][a] = p;
    }
    for k in 0..d {
        spend(left, 16 * n * n)?;
        let sizes: Vec<f64> = (0..n).map(|a| field.float(&table[a][a])).collect();
        let Some(a) = (0..n).max_by(|a, b| sizes[*a].total_cmp(&sizes[*b])) else {
            return Ok(None);
        };
        let long = table[a][a].clone();
        let mut column = vec![Poly::default(); n];
        if !long.is_zero() {
            // One over the root is the root over the square.
            let Some((root, by)) = field.sqrt(&long).zip(field.inverse(&long)) else {
                return Ok(None);
            };
            let by = field.times(&root, &by);
            column = table.iter().map(|r| field.times(&r[a], &by)).collect();
        }
        for (i, row) in table.iter_mut().enumerate() {
            for (x, c) in row.iter_mut().zip(&column) {
                *x = field.reduce(x.minus(&field.times(&column[i], c)));
            }
        }
        column
            .into_iter()
            .zip(&list)
            .for_each(|(c, p)| out[p[k]] = Some(c));
    }
    if table.iter().flatten().any(|p| !p.is_zero()) {
        return Ok(None);
    }
    let all = out
        .into_iter()
        .zip(x)
        .map(|(p, x)| p.or_else(|| recognise(&mut field, *x)));
    let all: Option<Vec<Poly>> = all.collect();
    Ok(all.map(|all| (field, all)))
}
