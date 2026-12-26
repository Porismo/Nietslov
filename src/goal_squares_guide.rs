//! Every square in a tight bound vanishes at every optimal point. The
//! numerical solution shows which polynomials these are. They lead to the
//! points, even where the rows alone leave many wrong ways open.
use super::{
    numeric::spectrum,
    point::Part,
    polynomial::{float, Monomial, Poly},
    search::{Numeric, Relaxation},
};

/// Some polynomials, and a factor that they share.
struct Group {
    factor: Part,
    basis: Vec<Monomial>,
    rows: Vec<Vec<f64>>,
}

pub(super) struct Guide {
    /// The unknowns of the bound in terms of the point.
    places: Vec<Part>,
    groups: Vec<Group>,
    pub price: usize,
}

impl Guide {
    /// `places` are written in `width` unknowns.
    pub fn new(width: usize, places: &[Poly], r: &Relaxation, n: &Numeric, size: &[f64]) -> Self {
        let mut groups = vec![];
        for ((b, z), scale) in r.blocks.iter().zip(&n.outcome.z).zip(&n.scale) {
            let m = b.basis.len();
            let typical = b
                .factor
                .0
                .iter()
                .map(|(k, c)| float(c).abs() * k.at(size))
                .sum::<f64>()
                .max(1e-300);
            let top = (0..m).map(|i| z[i * m + i]).fold(0.0, f64::max);
            let rows: Vec<Vec<f64>> = if top < 1e-6 * typical {
                // The factor vanishes by itself.
                let one = b.basis.iter().position(|k| *k == Monomial::ONE);
                one.map(|k| (0..m).map(|i| f64::from(u8::from(i == k))).collect())
                    .into_iter()
                    .collect()
            } else {
                let all = spectrum(z, m).into_iter().filter(|x| x.0 < 1e-6 * top);
                all.map(|(_, v)| v.iter().zip(scale).map(|(v, s)| v / s).collect())
                    .collect()
            };
            if rows.is_empty() || b.factor.degree() == 0 && b.basis == [Monomial::ONE] {
                continue;
            }
            let rows = rows
                .into_iter()
                .map(|r| r.into_iter().map(|v| v / typical).collect())
                .collect();
            groups.push(Group {
                factor: Part::new(places.len(), &b.factor),
                basis: b.basis.clone(),
                rows,
            });
        }
        let price = |g: &Group| 2 * g.basis.len() * (g.rows.len() + 8) + g.rows.len() * width;
        Self {
            price: groups.iter().map(price).sum::<usize>() + places.len() * width,
            places: places.iter().map(|p| Part::new(width, p)).collect(),
            groups,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.groups.is_empty()
    }

    pub fn at(&self, x: &[f64]) -> Vec<f64> {
        let y: Vec<f64> = self.places.iter().map(|p| p.at(x)).collect();
        let mut out = vec![];
        for g in &self.groups {
            let f = g.factor.at(&y);
            let m: Vec<f64> = g.basis.iter().map(|m| m.at(&y)).collect();
            out.extend(
                g.rows
                    .iter()
                    .map(|r| f * r.iter().zip(&m).map(|(a, b)| a * b).sum::<f64>()),
            );
        }
        out
    }

    pub fn slope(&self, x: &[f64]) -> Vec<Vec<f64>> {
        let y: Vec<f64> = self.places.iter().map(|p| p.at(x)).collect();
        let inner: Vec<Vec<(usize, f64)>> = self.places.iter().map(|p| p.slope(x)).collect();
        let mut out = vec![];
        for g in &self.groups {
            let f = g.factor.at(&y);
            let slope = g.factor.slope(&y);
            let values: Vec<f64> = g.basis.iter().map(|m| m.at(&y)).collect();
            let slopes: Vec<Vec<(usize, f64)>> = (g.basis.iter())
                .map(|m| {
                    let one = |(i, k): (usize, u32)| {
                        let rest = m.over(Monomial::power(i, 1));
                        (i, f64::from(k) * rest.at(&y))
                    };
                    m.powers().map(one).collect()
                })
                .collect();
            for r in &g.rows {
                let mut own = vec![0.0; y.len()];
                let sum: f64 = r.iter().zip(&values).map(|(a, b)| a * b).sum();
                slope.iter().for_each(|(i, d)| own[*i] += d * sum);
                for (c, s) in r.iter().zip(&slopes) {
                    s.iter().for_each(|(i, d)| own[*i] += f * c * d);
                }
                let mut line = vec![0.0; x.len()];
                for (d, s) in own.iter().zip(&inner) {
                    s.iter().for_each(|(i, e)| line[*i] += d * e);
                }
                out.push(line);
            }
        }
        out
    }
}
