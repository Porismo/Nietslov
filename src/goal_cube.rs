//! Count bijections of a cycle onto binary words, with unit Hamming
//! distance along each edge. Every input comparison must be accounted for.
use super::{attainment::spend, Answer, Graph, Node, ResourceUsage, Result, EXHAUSTED};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Cycle {
    dim: usize,
    free: usize,
    work: usize,
}

impl Cycle {
    pub(super) fn compile(g: &Graph) -> Option<Self> {
        // Each bit in the search mask denotes one whole word.
        let d = (2..=5).find(|&d| d << d == g.domains.len())?;
        let n = 1 << d;
        if !g.distinct.is_empty() || g.rows.len() < n * (n - 1) / 2 || !g.binary_axes() {
            return None;
        }
        const LIMIT: usize = 262_144;
        let mut left = LIMIT;
        let mut rows = vec![];
        let mut unit = vec![];
        let mut pins = BTreeMap::new();
        for &(a, op, b) in &g.rows {
            let (id, rel, k) = match (&g.nodes[a], op, &g.nodes[b]) {
                (_, op, Node::Num(k)) => (a, op, *k),
                (Node::Num(k), op, _) => (
                    b,
                    match op {
                        "<" => ">",
                        "<=" => ">=",
                        "=" | "!=" => op,
                        _ => return None,
                    },
                    *k,
                ),
                _ => return None,
            };
            if let Node::Var(x) = g.nodes[id] {
                if rel != "="
                    || !(0..=1).contains(&k)
                    || pins.insert(x, k).is_some_and(|prev| prev != k)
                {
                    return None;
                }
                continue;
            }
            unit.push(match (rel, k) {
                ("=", 1) => true,
                (">" | "!=", 0) | (">=", 1) => false,
                _ => return None,
            });
            rows.push(
                g.split(id, '+', &mut left)
                    .ok()?
                    .into_iter()
                    .map(|t| g.difference_pair(t))
                    .collect::<Option<Vec<_>>>()?,
            );
        }
        let (owner, pairs) = Graph::align_distances(n, d, &rows, &mut left).ok()??;
        if pins
            .keys()
            .map(|&x| owner[x])
            .collect::<BTreeSet<_>>()
            .len()
            > 1
        {
            return None;
        }
        let mut seen = BTreeSet::new();
        let mut edges = vec![0u32; n];
        for (pair, step) in pairs.into_iter().zip(unit) {
            seen.insert(pair);
            if step {
                let (i, j) = pair;
                edges[i] |= 1 << j;
                edges[j] |= 1 << i;
            }
        }
        if seen.len() != n * (n - 1) / 2 || edges.iter().any(|e| e.count_ones() != 2) {
            return None;
        }
        // Two-regular is insufficient. All positions must lie on one cycle.
        let mut visited = 0u32;
        let mut open = 1u32;
        while open != 0 {
            visited |= open;
            open = edges[open.trailing_zeros() as usize] & !visited;
            open &= open.wrapping_neg();
        }
        if visited.count_ones() as usize != n {
            return None;
        }
        Some(Self {
            dim: d,
            free: d - pins.len(),
            work: LIMIT - left + g.rows.len() + n * d,
        })
    }

    pub(super) fn count(&self, left: &mut usize, usage: &mut ResourceUsage) -> Result<Answer> {
        let n = 1 << self.dim;
        usage.table(n * size_of::<u32>())?;
        *left = left.checked_sub(self.work).ok_or(EXHAUSTED)?;
        let adj: Vec<u32> = (0..n)
            .map(|i| (0..self.dim).fold(0, |m, k| m | (1 << (i ^ (1 << k)))))
            .collect();
        // XOR translates the pinned position to zero. Permute axes
        // so its two neighbors are 1 and 2, then introduce the others
        // in order. All axes occur, so every orbit has exactly d! orders.
        let rest = (u32::MAX >> (32 - n)) & !7;
        let ways = walk(&adj, 1, rest, 4, left)?;
        // At most 32! labeled assignments, including translations.
        let count = (ways * (1..=self.dim as u128).product::<u128>()) << self.free;
        Ok(Answer::Count {
            count: count.to_string(),
        })
    }
}

// Word 2 is reserved as the last vertex.
fn walk(adj: &[u32], at: usize, rest: u32, axis: usize, left: &mut usize) -> Result<u128> {
    let mut next = adj[at] & rest;
    *left = left
        .checked_sub(1 + next.count_ones() as usize)
        .ok_or(EXHAUSTED)?;
    if rest == 0 {
        return Ok(((adj[at] >> 2) & 1) as u128);
    }
    if adj[2] & rest == 0 {
        return Ok(0);
    }
    // A neighbor with only one other available edge requires the
    // current edge as well. Going straight to the end would close early.
    let mut scan = next;
    while scan != 0 {
        let i = scan.trailing_zeros() as usize;
        let available = adj[i] & (rest | 4);
        if available.count_ones() <= 1 {
            if available == 0 || (available == 4 && rest != 1 << i) {
                return Ok(0);
            }
            next = 1 << i;
            break;
        }
        scan &= scan - 1;
    }
    let mut count = 0;
    while next != 0 {
        let i = next.trailing_zeros() as usize;
        let bit = at ^ i;
        if bit <= axis {
            count += walk(
                adj,
                i,
                rest ^ (1 << i),
                axis << usize::from(bit == axis),
                left,
            )?;
        }
        next &= next - 1;
    }
    Ok(count)
}

type Aligned = (Vec<usize>, Vec<(usize, usize)>);
struct Coordinates {
    owner: Vec<usize>,
    axis: Vec<usize>,
    dim: usize,
}
impl Coordinates {
    fn new(owner: Vec<usize>, dim: usize) -> Self {
        Self {
            axis: (0..owner.len()).collect(),
            owner,
            dim,
        }
    }
    fn pair(
        &mut self,
        terms: &[(usize, usize)],
        left: &mut usize,
    ) -> Result<Option<(usize, usize)>> {
        if terms.len() != self.dim {
            return Ok(None);
        }
        let mut edge = None;
        let mut seen = BTreeSet::new();
        for &(x, y) in terms {
            let (i, j) = (self.owner[x], self.owner[y]);
            let p = (i.min(j), i.max(j));
            if (i == j && x != y)
                || edge.replace(p).is_some_and(|e| e != p)
                || !seen.insert(x)
                || (x != y && !seen.insert(y))
            {
                return Ok(None);
            }
            let (a, b) = (self.root(x, left)?, self.root(y, left)?);
            self.axis[a.max(b)] = a.min(b);
        }
        Ok(edge)
    }
    fn root(&mut self, mut x: usize, left: &mut usize) -> Result<usize> {
        while self.axis[x] != x {
            spend(left, 1)?;
            self.axis[x] = self.axis[self.axis[x]];
            x = self.axis[x];
        }
        Ok(x)
    }
    fn coherent(&mut self, left: &mut usize) -> Result<bool> {
        let mut pairs = BTreeSet::new();
        for x in 0..self.owner.len() {
            let axis = self.root(x, left)?;
            if !pairs.insert((self.owner[x], axis)) {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
impl Graph {
    // Coordinates of one point occur in precisely the same rows.
    // Require a coherent matching of all axes for every pair.
    fn align_distances(
        n: usize,
        d: usize,
        edges: &[Vec<(usize, usize)>],
        left: &mut usize,
    ) -> Result<Option<Aligned>> {
        let mut incident = vec![vec![]; n * d];
        for (i, row) in edges.iter().enumerate() {
            for &(x, y) in row {
                incident[x].push(i);
                incident[y].push(i);
            }
        }
        let mut labels = BTreeMap::new();
        let owner = incident
            .into_iter()
            .map(|list| {
                let next = labels.len();
                *labels.entry(list).or_insert(next)
            })
            .collect();
        if labels.len() != n {
            return Ok(None);
        }
        let mut c = Coordinates::new(owner, d);
        let mut pairs = Vec::with_capacity(edges.len());
        for row in edges {
            let Some((i, j)) = c.pair(row, left)? else {
                return Ok(None);
            };
            if i == j {
                return Ok(None);
            }
            pairs.push((i, j));
        }
        Ok(c.coherent(left)?.then_some((c.owner, pairs)))
    }
    fn difference_pair(
        &self,
        id: usize,
    ) -> Option<(usize, usize)> {
        let Node::Power(delta, 2) = self.nodes[id] else {
            return None;
        };
        let Node::Binary('-', a, b) = self.nodes[delta] else {
            return None;
        };
        let (x, y) = (self.variable(a)?, self.variable(b)?);
        (x != y).then_some((x.min(y), x.max(y)))
    }
}
