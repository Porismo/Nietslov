//! Rewrite polynomials with the equations, up to a fixed degree, and remember
//! how every rewriting rule follows from the equations themselves.
use super::{
    polynomial::{price, Monomial, Poly},
    spend,
};
use crate::{Rational as Q, Result};
use num_traits::{One, Zero};
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BinaryHeap, HashMap},
};

const RULES: usize = 400;

/// Operations for adding a multiple of a polynomial.
fn toll(p: &Poly, by: &Q) -> usize {
    3 * (p.0.len() + 1) + price(p.0.values(), std::iter::once(by))
}

fn merge(sum: &mut BTreeMap<usize, Q>, o: &BTreeMap<usize, Q>, by: &Q) {
    for (i, c) in o {
        *sum.entry(*i).or_insert_with(Q::zero) += c * by;
    }
    sum.retain(|_, c| !c.is_zero());
}

enum Source {
    Row(usize),
    Pair(usize, Monomial, usize, Monomial),
}

/// `lead - tail` is `scale` times the source without its used rules.
struct Rule {
    lead: Monomial,
    tail: Poly,
    source: Source,
    used: BTreeMap<usize, Poly>,
    scale: Q,
}

pub(in crate::goal) struct Ideal {
    rules: Vec<Rule>,
    // Rules whose leading monomial is not a multiple of another one.
    active: Vec<usize>,
    forms: HashMap<Monomial, Poly>,
    // Rows that only count with constant multipliers. Each polynomial is the
    // sum of these multiples of rows, in normal form, and its leading
    // monomial occurs in no other one.
    linear: BTreeMap<Monomial, (Poly, BTreeMap<usize, Q>)>,
    rows: Vec<Poly>,
}

impl Ideal {
    /// `free` rows get polynomial multipliers, all others only constants.
    pub fn new(
        rows: &[Poly],
        free: impl Fn(usize) -> bool,
        degree: u32,
        left: &mut usize,
    ) -> Result<Self> {
        let mut s = Self {
            rules: vec![],
            active: vec![],
            forms: HashMap::new(),
            linear: BTreeMap::new(),
            rows: rows.to_vec(),
        };
        let used = |i: &usize| !rows[*i].is_zero() && free(*i);
        let mut order: Vec<usize> = (0..rows.len()).filter(used).collect();
        order.sort_by_key(|&i| (rows[i].degree(), i));
        let mut order = order.into_iter();
        let mut pairs = BinaryHeap::new();
        loop {
            let (p, source) = if let Some(i) = order.next() {
                (rows[i].clone(), Source::Row(i))
            } else if let Some(Reverse((_, i, j))) = pairs.pop() {
                let (f, g): (&Rule, &Rule) = (&s.rules[i], &s.rules[j]);
                let l = f.lead.join(g.lead);
                let (a, b) = (l.over(f.lead), l.over(g.lead));
                spend(left, 4 * (f.tail.0.len() + g.tail.0.len()))?;
                let mut p = Poly::default();
                p.shifted(&g.tail, b, &Q::one());
                p.shifted(&f.tail, a, &-Q::one());
                (p, Source::Pair(i, a, j, b))
            } else {
                break;
            };
            let (rest, used) = s.divide(p, left)?;
            let Some((&lead, c)) = rest.0.last_key_value() else {
                continue;
            };
            let scale = c.recip();
            let mut tail = rest.scaled(&-&scale);
            tail.0.pop_last();
            let new = s.rules.len();
            // Gebauer-Moller (1988) product + chain criteria over active rules only.
            let mut candidates: Vec<(usize, Monomial)> = Vec::new();
            for &i in &s.active {
                let ri = s.rules[i].lead;
                let l = ri.join(lead);
                if l.degree() <= degree {
                    candidates.push((i, l));
                }
            }
            for (pos, &(i, l)) in candidates.iter().enumerate() {
                let ri = s.rules[i].lead;
                // Product criterion: coprime leading monomials reduce to zero.
                if l.degree() >= ri.degree() + lead.degree() {
                    continue;
                }
                // Chain criterion: discard (i, new) if another active rule k has
                // lcm(lead_k, lead) dividing l with strictly smaller lcm (or earlier index).
                let redundant = candidates.iter().enumerate().any(|(other_pos, &(_, lk))| {
                    other_pos != pos && lk.divides(l) && (lk != l || other_pos < pos)
                });
                if !redundant {
                    pairs.push(Reverse((l.degree(), i, new)));
                }
            }
            s.active.retain(|&i| !lead.divides(s.rules[i].lead));
            s.active.push(new);
            s.rules.push(Rule {
                lead,
                tail,
                source,
                used,
                scale,
            });
            if s.rules.len() > RULES {
                break;
            }
        }
        for i in (0..rows.len()).filter(|&i| !free(i)) {
            s.constant(i, left)?;
        }
        s.forms.clear();
        Ok(s)
    }

    /// More rows that only count with constant multipliers.
    pub fn link(&mut self, rows: Vec<Poly>, left: &mut usize) -> Result<()> {
        for p in rows {
            self.rows.push(p);
            self.constant(self.rows.len() - 1, left)?;
        }
        self.forms.clear();
        Ok(())
    }

    fn constant(&mut self, i: usize, left: &mut usize) -> Result<()> {
        // These normal forms do not use the rows for constants.
        let known = std::mem::take(&mut self.linear);
        let p = self.reduce(&self.rows[i].clone(), left);
        self.linear = known;
        let mut p = p?;
        let mut by = BTreeMap::from([(i, Q::one())]);
        let hits: Vec<Monomial> =
            p.0.keys()
                .filter(|m| self.linear.contains_key(m))
                .copied()
                .collect();
        for m in hits {
            let (q, own) = &self.linear[&m];
            let c = -p.get(m);
            spend(left, own.len() + toll(q, &c))?;
            p.combine(q, &c);
            merge(&mut by, own, &c);
        }
        let Some((&lead, c)) = p.0.last_key_value() else {
            return Ok(());
        };
        let scale = c.recip();
        p = p.scaled(&scale);
        by.values_mut().for_each(|v| *v *= &scale);
        spend(left, self.linear.len())?;
        for (q, own) in self.linear.values_mut() {
            let c = -q.get(lead);
            if !c.is_zero() {
                q.combine(&p, &c);
                merge(own, &by, &c);
            }
        }
        self.linear.insert(lead, (p, by));
        Ok(())
    }

    fn rule(&self, m: Monomial) -> Option<usize> {
        let hit = |i: &&usize| self.rules[**i].lead.divides(m);
        self.active.iter().find(hit).copied()
    }

    /// Whether a rule rewrites `base` times some power of a monomial.
    pub fn limits(&self, m: Monomial, base: Monomial) -> bool {
        let fits = |(i, k)| m.get(i) > 0 || k <= base.get(i);
        let within = |i: &usize| self.rules[*i].lead.powers().all(fits);
        self.active.iter().any(within)
    }

    fn divide(&self, mut p: Poly, left: &mut usize) -> Result<(Poly, BTreeMap<usize, Poly>)> {
        let (mut rest, mut used) = (Poly::default(), BTreeMap::<usize, Poly>::new());
        while let Some((m, c)) = p.0.pop_last() {
            let Some(i) = self.rule(m) else {
                rest.0.insert(m, c);
                continue;
            };
            let r = &self.rules[i];
            spend(left, toll(&r.tail, &c))?;
            let t = m.over(r.lead);
            p.shifted(&r.tail, t, &c);
            used.entry(i).or_default().add(t, c);
        }
        Ok((rest, used))
    }

    /// Multipliers of the rows that add up to p, if p is in reach.
    pub fn multipliers(&self, p: &Poly, left: &mut usize) -> Result<Option<BTreeMap<usize, Poly>>> {
        let mut p = p.clone();
        let (rest, _) = self.divide(p.clone(), left)?;
        let mut constant = BTreeMap::new();
        for (m, (_, own)) in &self.linear {
            merge(&mut constant, own, &rest.get(*m));
        }
        let mut out = BTreeMap::<usize, Poly>::new();
        for (i, c) in constant {
            p.combine(&self.rows[i], &-&c);
            out.insert(i, Poly::constant(c));
        }
        let (rest, mut open) = self.divide(p, left)?;
        if !rest.is_zero() {
            return Ok(None);
        }
        while let Some((i, w)) = open.pop_last() {
            let r = &self.rules[i];
            let w = w.scaled(&r.scale);
            for (j, u) in &r.used {
                spend(left, price(w.0.values(), u.0.values()))?;
                let part = w.times(u);
                open.entry(*j).or_default().combine(&part, &-Q::one());
            }
            match r.source {
                Source::Row(k) => out.entry(k).or_default().combine(&w, &Q::one()),
                Source::Pair(i, a, j, b) => {
                    open.entry(i).or_default().shifted(&w, a, &Q::one());
                    open.entry(j).or_default().shifted(&w, b, &-Q::one());
                }
            }
        }
        out.retain(|_, w| !w.is_zero());
        Ok(Some(out))
    }

    /// The normal form of one monomial.
    pub fn form(&mut self, m: Monomial, left: &mut usize) -> Result<&Poly> {
        let mut todo = vec![m];
        while let Some(&m) = todo.last() {
            if self.forms.contains_key(&m) {
                todo.pop();
                continue;
            }
            let p = match self.rule(m) {
                None => {
                    let mut p = Poly::term(m, Q::one());
                    if let Some((q, _)) = self.linear.get(&m) {
                        p.combine(q, &-Q::one());
                    }
                    p
                }
                Some(i) => {
                    let r = &self.rules[i];
                    let t = m.over(r.lead);
                    let parts = || r.tail.0.iter().map(|(k, c)| (k.times(t), c));
                    let missing: Vec<_> = parts()
                        .map(|x| x.0)
                        .filter(|k| !self.forms.contains_key(k))
                        .collect();
                    if !missing.is_empty() {
                        todo.extend(missing);
                        continue;
                    }
                    let mut p = Poly::default();
                    for (k, c) in parts() {
                        spend(left, toll(&self.forms[&k], c))?;
                        p.combine(&self.forms[&k], c);
                    }
                    p
                }
            };
            self.forms.insert(m, p);
            todo.pop();
        }
        Ok(&self.forms[&m])
    }

    pub fn reduce(&mut self, p: &Poly, left: &mut usize) -> Result<Poly> {
        let mut out = Poly::default();
        for (m, c) in &p.0 {
            let f = self.form(*m, left)?;
            let cost = toll(f, c);
            out.combine(f, c);
            spend(left, cost)?;
        }
        Ok(out)
    }

    /// All monomials up to a degree that no rule rewrites, in ascending order.
    pub fn standard(&self, live: &[usize], degree: u32, cap: usize) -> Option<Vec<Monomial>> {
        let mut all = vec![(Monomial::ONE, 0)];
        if self.rule(Monomial::ONE).is_some() {
            return Some(vec![]);
        }
        let mut at = 0;
        while at < all.len() {
            let (m, first) = all[at];
            at += 1;
            if m.degree() == degree {
                continue;
            }
            for (k, i) in live.iter().enumerate().skip(first) {
                let next = m.times(Monomial::power(*i, 1));
                if self.rule(next).is_none() {
                    all.push((next, k));
                }
            }
            if all.len() > cap {
                return None;
            }
        }
        let mut out: Vec<_> = all.into_iter().map(|x| x.0).collect();
        out.sort();
        Some(out)
    }
}
