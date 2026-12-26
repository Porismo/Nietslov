//! Things in a row that take different labels, where only the order of the
//! labels counts. Then the labels that are left get new numbers after each
//! choice, and many choices leave the same.
use super::{
    super::{bits, map::Map, Con, Mask, Rc, Weight},
    fact, parts, wide, Fact, Left, Line, Walk, ALL, MOST, NONE,
};
use crate::goal::rules::{may, Rule};

/// There are few lists here, so they can be longer.
const RANKED: usize = 1 << 20;

/// The unknowns take different labels, and of these only the order counts.
/// Then the labels that are left get new numbers after each choice.
#[derive(Default)]
pub(super) struct Ranks {
    /// All of the first so many labels.
    pub all: Vec<u32>,
    /// What a condition is by the order of the labels, if it is only that.
    known: Map<u32, Option<u32>>,
    /// The conditions that begin at each unknown, by the number of labels.
    begin: Vec<Map<usize, Rc<[Fact]>>>,
    /// A condition when so many labels are left.
    fewer: Map<(u32, usize), u32>,
    /// The labels of the choice at hand that stay.
    pub stay: u32,
    /// Give new numbers now?
    pub on: bool,
}

impl Ranks {
    /// The conditions have new numbers.
    pub fn renumber(&mut self, to: &[u32]) {
        self.all[1..].iter_mut().for_each(|c| *c = to[*c as usize]);
        (self.known, self.fewer) = Default::default();
        self.begin.iter_mut().for_each(Map::clear);
    }
}

/// The labels of a set that stay, by their new numbers.
fn closer(m: Mask, stay: Mask) -> Mask {
    bits(stay)
        .enumerate()
        .filter(|&(_, p)| m >> p & 1 == 1)
        .fold(0, |new, (k, _)| new | 1 << k)
}

impl Line {
    /// A line for conditions that only ask in which order the labels are.
    fn ranked(n: usize, size: usize) -> Self {
        let mut l = Self::new(vec![Mask::MAX >> (128 - size); n], RANKED);
        let mut all = vec![NONE];
        for k in 1..=size {
            let m = Mask::MAX >> (128 - k);
            all.push(l.domain(m, m));
        }
        l.ranks = Some(Ranks {
            all,
            begin: vec![Map::default(); n],
            ..Ranks::default()
        });
        l
    }

    /// A condition by the order of the labels alone. None if there is more
    /// to it.
    pub(super) fn order_of(&mut self, c: u32) -> Option<u32> {
        let r = self.ranks.as_ref().unwrap();
        if let Some(&new) = r.known.get(&c) {
            return new;
        }
        let new = self.by_order(c, wide(self.base[0]));
        self.ranks.as_mut().unwrap().known.insert(c, new);
        new
    }

    /// The same condition with all combinations that take a label twice,
    /// if it is the same for all labels in the same order.
    fn by_order(&mut self, c: u32, size: usize) -> Option<u32> {
        let left = self.left[c as usize].clone();
        let Left::List(sizes, ok) = &*left else {
            return None;
        };
        if sizes.len() < 2 || sizes.iter().any(|&s| s as usize != size) {
            return None;
        }
        let met = |at: &[usize]| {
            let i = at.iter().fold(0, |i, p| i * size + p);
            ok[i / 64] >> (i % 64) & 1 == 1
        };
        let mut sound = true;
        let mut least = vec![0; sizes.len()];
        let base = vec![Mask::MAX >> (128 - size); sizes.len()];
        let new = self.list(&base, |at| {
            for (k, p) in at.iter().enumerate() {
                if at[..k].contains(p) {
                    return true;
                }
                least[k] = at.iter().filter(|q| *q < p).count();
            }
            let is = met(at);
            sound &= is == met(&least);
            is
        });
        sound.then_some(new)
    }

    /// The conditions that begin at an unknown when so many labels are left.
    pub(super) fn beginning(&mut self, t: usize, size: usize) -> Rc<[Fact]> {
        let known = self.ranks.as_ref().and_then(|r| r.begin[t].get(&size));
        if let Some(known) = known {
            return known.clone();
        }
        let first = Mask::MAX >> (128 - size);
        let mut new = vec![];
        for f in self.begin[t].clone() {
            let (s, c) = parts(f);
            let known = self.ranks.as_ref().unwrap().fewer.get(&(c, size));
            let less = known.copied().unwrap_or_else(|| {
                let left = self.left[c as usize].clone();
                let Left::List(sizes, ok) = &*left else {
                    unreachable!()
                };
                let less = self.anew(sizes, ok, &vec![first; sizes.len()], first);
                let r = self.ranks.as_mut().unwrap();
                r.fewer.insert((c, size), less);
                less
            });
            if less != ALL {
                new.push(fact(s, less));
            }
        }
        let new: Rc<[Fact]> = new.into();
        let r = self.ranks.as_mut().unwrap();
        r.begin[t].insert(size, new.clone());
        new
    }

    /// The part of a list for these domains, and for the labels that stay.
    pub(super) fn anew(&mut self, sizes: &[u8], ok: &[u64], doms: &[Mask], stay: Mask) -> u32 {
        let size = stay.count_ones() as usize;
        let mut number = [0usize; 128];
        bits(stay).enumerate().for_each(|(k, p)| number[p] = k);
        let all: usize = sizes.iter().map(|_| size).product();
        let mut new = vec![0u64; all.div_ceil(64)];
        let mut met = 0usize;
        for (k, &w) in ok.iter().enumerate() {
            let mut w = w;
            while w != 0 {
                let mut rest = 64 * k + w.trailing_zeros() as usize;
                w &= w - 1;
                let (mut i, mut stride) = (0, 1);
                let inside = sizes.iter().zip(doms).rev().all(|(&s, d)| {
                    let p = rest % s as usize;
                    rest /= s as usize;
                    i += number[p] * stride;
                    stride *= size;
                    d >> p & 1 == 1
                });
                if inside {
                    new[i / 64] |= 1 << (i % 64);
                    met += 1;
                }
            }
        }
        self.toil += 16 + ok.len() + 2 * met;
        let whole: usize = doms.iter().map(|d| d.count_ones() as usize).product();
        if met == 0 {
            NONE
        } else if met == whole {
            ALL
        } else {
            let sizes: Box<[u8]> = sizes.iter().map(|_| size as u8).collect();
            self.put(Left::List(sizes, new.into()), size)
        }
    }

    /// Give new numbers to the labels that later unknowns can still take.
    pub(super) fn count_anew(&mut self, t: usize) {
        let later = &self.now[t + 1..];
        let Some(&one) = later.first() else {
            self.key.push(0);
            return;
        };
        let size = wide(self.mask[self.full[t] as usize]);
        let (mut id, mut stay) = (one, self.mask[one as usize]);
        if later.iter().any(|&c| c != one) {
            stay = later.iter().fold(0, |m, &c| m | self.mask[c as usize]);
            id = self.domain(stay, Mask::MAX >> (128 - size));
        }
        let left = stay.count_ones() as usize;
        self.key.push(left as u64);
        for u in t + 1..self.base.len() {
            let c = self.now[u];
            if c != id {
                let m = closer(self.mask[c as usize], stay);
                let c = self.domain(m, Mask::MAX >> (128 - left));
                self.key.push(fact(u as u32, c));
            }
        }
        self.ranks.as_mut().unwrap().stay = id;
    }

    /// Set out from a state with so many labels.
    pub(super) fn labels(&mut self, t: usize, size: usize) {
        let all = self.ranks.as_ref().unwrap().all[size];
        self.now[t..].fill(all);
        self.full[t..].fill(all);
    }

    /// As `open`, where only the order of the labels counts.
    pub(super) fn open_anew(&mut self, t: usize, p: usize, size: usize) -> Option<Vec<Fact>> {
        let m = Mask::MAX >> (128 - size);
        let mut more = vec![];
        if t + 1 < self.base.len() {
            match self.unary(m & !(1 << p), m) {
                NONE => return None,
                c => more.extend((t as u32 + 1..self.base.len() as u32).map(|u| fact(u, c))),
            }
        }
        let begin = self.beginning(t, size);
        self.ranks.as_mut().unwrap().on = false;
        let sound = self.step(t, p, &begin, &[], &more);
        self.ranks.as_mut().unwrap().on = true;
        sound.then(|| self.key.clone())
    }
}

impl<W: Weight> Walk<W> {
    /// If all unknowns take different labels and only the order of these
    /// counts.
    pub(super) fn by_rank(cons: &[Con], dom: &[Mask], toil: &mut usize) -> Option<Self> {
        let n = dom.len();
        let (mut groups, mut size) = (0, 0);
        for c in cons {
            match c {
                Con::Group(g) => {
                    let own = |t: &(u32, Rc<[u16]>)| (0..t.1.len()).all(|i| t.1[i] as usize == i);
                    if g.terms.len() != n || !g.terms.iter().all(own) {
                        return None;
                    }
                    size = g.terms.iter().map(|t| t.1.len()).min()?;
                    groups += 1;
                }
                Con::Links(_) => return None,
                _ => {}
            }
        }
        if groups != 1 || dom.iter().any(|&m| wide(m) > size) || !may(Rule::Ranks) {
            return None;
        }
        let mut l = Line::ranked(n, size);
        for c in cons {
            let sound = l.start(c).unwrap_or(false);
            if !sound || l.toil > MOST {
                *toil = l.toil;
                return None;
            }
        }
        l.begin.iter_mut().for_each(|b| b.sort_unstable());
        l.ranks.as_mut().unwrap().on = true;
        let mut key = vec![size as u64];
        for (u, &m) in dom.iter().enumerate() {
            match l.unary(m, Mask::MAX >> (128 - size)) {
                NONE => return None,
                ALL => {}
                c => key.push(fact(u as u32, c)),
            }
        }
        Some(Self::new(l, vec![None; n], vec![0; n + 1], key.into()))
    }
}
