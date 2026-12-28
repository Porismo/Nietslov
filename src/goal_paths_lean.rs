//! Joined points and loops for Lean. `lean/Paths.lean` proves that a table
//! may keep of the chosen pairs only which points they join, and that a
//! point leaves once no open pair touches it. The same steps are taken here
//! with numbers, so that the size of the table is known.
use super::{super::paths::Paths, Graph, Id, Node, Rc, Result, Step, Term, Test};
use crate::Nat;

const CHOSEN: &str = "pairs chosen in this way have no Lean export";

/// When a pair of points is chosen.
pub(super) enum Event {
    Known(bool),
    Test(Test),
    All(Box<[Event; 2]>),
    Any(Box<[Event; 2]>),
}

/// The points and pairs of one condition.
pub(super) struct Net {
    joined: bool,
    directed: bool,
    needed: Vec<usize>,
    pairs: Vec<(usize, usize, Event)>,
    /// What the question calls the points if they have other numbers here.
    names: Vec<i64>,
}

/// A set of points or of pairs of them, given or carried from a choice.
#[derive(Clone)]
pub(super) enum Set {
    Given(Nat),
    Saved(usize),
}

/// What the choices so far leave of a condition.
pub(super) struct Open {
    width: usize,
    joined: bool,
    directed: bool,
    live: Vec<usize>,
    pairs: Vec<(usize, usize, Term)>,
    /// One digit for each pair of points, set if the first leads to the second.
    reach: Set,
    /// The points that have to be joined.
    need: Set,
}

/// `Nietslov.Table.Links.step` in parts.
pub(super) enum Link {
    /// Add a pair if the number is not zero.
    Tie {
        joined: bool,
        directed: bool,
        width: usize,
        pair: (usize, usize),
        chosen: Term,
        reach: Set,
    },
    /// No open pair touches this point any more.
    Leave {
        directed: bool,
        width: usize,
        point: usize,
        stay: Vec<usize>,
        reach: Set,
        need: Set,
    },
    Clear {
        width: usize,
        point: usize,
        reach: Set,
    },
    Settled {
        width: usize,
        reach: Set,
        need: Set,
    },
}

fn bits(points: impl IntoIterator<Item = usize>) -> Nat {
    let mut out = Nat::ZERO;
    points.into_iter().for_each(|p| out.set_bit(p as u64, true));
    out
}

/// Each of these points with all of them.
fn whole(width: usize, points: &[usize]) -> Nat {
    bits(points.iter().map(|p| p * width)) * bits(points.iter().copied())
}

fn others(width: usize, point: usize) -> Vec<usize> {
    (0..width).filter(|&p| p != point).collect()
}

impl Event {
    /// Read the number that is one where a condition holds and else zero.
    pub(super) fn read(
        graph: &Graph,
        id: Id,
        test: &mut impl FnMut(Id, &'static str, Id) -> Result<Test>,
    ) -> Result<Self> {
        let at = |id: Id| &graph.nodes[id];
        let is = |id: Id, z: i128| *at(id) == Node::Num(z);
        // a and b if the node is a - b.
        let less = |id: Id| match *at(id) {
            Node::Binary('-', a, b) => Some((a, b)),
            _ => None,
        };
        let apart = |id: Id| match *at(id) {
            Node::Binary('>', x, y) => {
                less(x).filter(|&(a, b)| less(y).is_some_and(|other| other == (b, a)))
            }
            _ => None,
        };
        let (op, a, b) = match *at(id) {
            Node::Binary(op @ ('<' | '>'), a, b) => (op, a, b),
            _ => return Err(CHOSEN.into()),
        };
        let found = match *at(b) {
            Node::Binary('-', one, x) if op == '>' && is(a, 0) && is(one, 1) => {
                apart(x).map(|(a, b)| (a, "=", b))
            }
            Node::Binary('<', one, x) if op == '>' && is(a, 0) && is(one, 1) => match *at(x) {
                Node::Binary('+', x, one) if is(one, 1) => less(x).map(|(b, a)| (a, "<=", b)),
                _ => less(x).map(|(b, a)| (a, "<", b)),
            },
            _ if op == '<' && is(a, 1) => apart(b).map(|(a, b)| (a, "!=", b)),
            _ => None,
        };
        if let Some((a, op, b)) = found {
            return Ok(match test(a, op, b)? {
                t if t.left.known() && t.right.known() => {
                    let row = t.row().filter(|r| r.rest.is_empty());
                    let row = row.ok_or(CHOSEN)?;
                    Self::Known(row.rel.holds(row.sum.value(0, &[]).ok_or(CHOSEN)?))
                }
                t => Self::Test(t),
            });
        }
        let last = Self::read(graph, b, test)?;
        // The first of several parts stands next to a constant.
        if is(a, if op == '<' { 1 } else { 0 }) {
            return Ok(last);
        }
        let both = Box::new([Self::read(graph, a, test)?, last]);
        Ok(match op {
            '<' => Self::All(both),
            _ => Self::Any(both),
        })
    }

    fn written(&self, level: u8) -> String {
        let (own, [a, b], op) = match self {
            Self::Known(b) => return b.to_string(),
            Self::Test(t) => return t.written(),
            Self::All(both) => (1, &**both, "&&"),
            Self::Any(both) => (0, &**both, "||"),
        };
        let text = format!("{} {op} {}", a.written(own), b.written(own + 1));
        if own < level {
            format!("({text})")
        } else {
            text
        }
    }

    fn data(&self) -> String {
        match self {
            Self::Known(b) => format!("(.known {b})"),
            Self::Test(t) => format!("(.test {})", t.data()),
            Self::All(both) => format!("(.and {} {})", both[0].data(), both[1].data()),
            Self::Any(both) => format!("(.or {} {})", both[0].data(), both[1].data()),
        }
    }

    /// `Nietslov.Table.Event.term`
    fn term(&self) -> Term {
        let bin = |op, a: Term, b: Term| Term::Binary(op, Rc::new(a), Rc::new(b));
        let less = |a: &Term, b: &Term| bin('-', a.clone(), b.clone());
        let clip = |t| bin('>', Term::Num(0), bin('<', Term::Num(1), t));
        match self {
            Self::Known(b) => Term::Num((*b).into()),
            Self::Test(Test {
                left: a,
                op,
                right: b,
            }) => match *op {
                "=" => {
                    let apart = bin('>', less(a, b), less(b, a));
                    bin('>', Term::Num(0), bin('-', Term::Num(1), apart))
                }
                "!=" => bin('<', Term::Num(1), bin('>', less(a, b), less(b, a))),
                "<" => clip(less(b, a)),
                "<=" => clip(bin('+', less(b, a), Term::Num(1))),
                ">" => clip(less(a, b)),
                _ => clip(bin('+', less(a, b), Term::Num(1))),
            },
            Self::All(both) => bin('<', both[0].term(), both[1].term()),
            Self::Any(both) => bin('>', both[0].term(), both[1].term()),
        }
    }
}

impl Net {
    pub(super) fn read(
        graph: &Graph,
        paths: &Paths,
        test: &mut impl FnMut(Id, &'static str, Id) -> Result<Test>,
    ) -> Result<Self> {
        // A set of points is a number, so large names would be slow.
        let names = &paths.names;
        let own = names.iter().all(|&name| name < 2 * names.len() as i64 + 8);
        let point = |p: usize| if own { names[p] as usize } else { p };
        let pair = |&(a, b, when): &(u32, u32, Option<Id>)| {
            let event = match when {
                Some(id) => Event::read(graph, id, test)?,
                None => Event::Known(true),
            };
            Ok::<_, String>((point(a as usize), point(b as usize), event))
        };
        let needed = (0..names.len()).filter(|&p| paths.needed[p]);
        Ok(Self {
            joined: paths.joined,
            directed: paths.directed,
            needed: needed.map(point).collect(),
            pairs: paths.pairs.iter().map(pair).collect::<Result<_>>()?,
            names: if own { vec![] } else { names.clone() },
        })
    }

    /// `Nietslov.Table.above`
    fn width(&self) -> usize {
        let ends = self.pairs.iter().flat_map(|&(a, b, _)| [a, b]);
        let last = ends.chain(self.needed.iter().copied()).max();
        last.map_or(0, |p| p + 1)
    }

    /// `Nietslov.Table.Net.start`
    pub(super) fn start(&self) -> Open {
        let width = self.width();
        let pair = |(a, b, event): &(usize, usize, Event)| (*a, *b, event.term());
        Open {
            width,
            joined: self.joined,
            directed: self.directed,
            live: (0..width).collect(),
            pairs: self.pairs.iter().map(pair).collect(),
            reach: Set::Given(bits((0..width).map(|p| p * width + p))),
            need: Set::Given(bits(self.needed.iter().copied())),
        }
    }

    /// The choices that decide about the pairs at each point.
    pub(super) fn touching(&self) -> Vec<Vec<usize>> {
        let mut out = vec![vec![]; self.width()];
        for (a, b, event) in &self.pairs {
            let mut ids = vec![];
            event.term().reads(&mut ids);
            out[*a].extend(&ids);
            out[*b].extend(ids);
        }
        out
    }

    pub(super) fn reads(&self, out: &mut Vec<usize>) {
        self.pairs.iter().for_each(|(_, _, e)| e.term().reads(out));
    }

    /// The question as a reader writes it.
    pub(super) fn written(&self) -> String {
        let pair = |(a, b, e): &(usize, usize, Event)| format!("({a}, {b}, {})", e.written(0));
        let pairs = self.pairs.iter().map(pair).collect::<Vec<_>>().join(", ");
        let note = match self.names.is_empty() {
            true => String::new(),
            false => format!("  -- The points 0, 1, … are {:?}.\n", self.names),
        };
        let (d, needed) = (self.directed, &self.needed);
        match self.joined {
            true => format!("{note}  only (Joined {d} {needed:?} (chosen [{pairs}])) <|\n"),
            false => format!("{note}  only (LoopFree {d} (chosen [{pairs}])) <|\n"),
        }
    }

    /// The same condition as data for the general theorem.
    pub(super) fn data(&self) -> String {
        let pair = |(a, b, e): &(usize, usize, Event)| format!("({a}, {b}, {})", e.data());
        let pairs = self.pairs.iter().map(pair).collect::<Vec<_>>().join(", ");
        match self.joined {
            true => format!(".joined {} {:?} [{pairs}]", self.directed, self.needed),
            false => format!(".loopFree {} [{pairs}]", self.directed),
        }
    }
}

impl Open {
    pub(super) fn size(&self) -> usize {
        self.live.len()
            + self
                .pairs
                .iter()
                .map(|(_, _, t)| 1 + t.size())
                .sum::<usize>()
    }

    /// Number what later choices need in the order in which it is stored.
    pub(super) fn keep(&mut self, number: &mut impl FnMut(&Term) -> Term, kept: &mut Vec<usize>) {
        for set in [&mut self.reach, &mut self.need] {
            if let Set::Saved(i) = set {
                kept.push(*i);
                *i = kept.len() - 1;
            }
        }
        self.pairs.iter_mut().for_each(|(_, _, t)| *t = number(t));
    }

    /// Make the choice j. None: the condition is met.
    pub(super) fn choose(
        mut self,
        j: usize,
        saved: &mut usize,
        sets: &mut usize,
        steps: &mut Vec<Step>,
    ) -> Option<Self> {
        let mut new = || {
            *sets += 1;
            Set::Saved(*sets - 1)
        };
        let mut open = vec![];
        for (a, b, t) in std::mem::take(&mut self.pairs) {
            let t = if t.has(j) {
                t.choose(j).hold(saved, steps)
            } else {
                t
            };
            if !t.known() {
                open.push((a, b, t));
                continue;
            }
            steps.push(Step::Link(Link::Tie {
                joined: self.joined,
                directed: self.directed,
                width: self.width,
                pair: (a, b),
                chosen: t,
                reach: std::mem::replace(&mut self.reach, new()),
            }));
        }
        self.pairs = open;
        if self.pairs.is_empty() {
            if self.joined {
                steps.push(Step::Link(Link::Settled {
                    width: self.width,
                    reach: self.reach,
                    need: self.need,
                }));
            }
            return None;
        }
        let touched = |p: &usize| self.pairs.iter().any(|&(a, b, _)| a == *p || b == *p);
        let (stay, gone): (Vec<_>, Vec<_>) = self.live.iter().partition(|p| touched(p));
        for point in gone {
            let reach = std::mem::replace(&mut self.reach, new());
            steps.push(Step::Link(match self.joined {
                true => Link::Leave {
                    directed: self.directed,
                    width: self.width,
                    point,
                    stay: stay.clone(),
                    reach,
                    need: std::mem::replace(&mut self.need, new()),
                },
                false => Link::Clear {
                    width: self.width,
                    point,
                    reach,
                },
            }));
        }
        self.live = stay;
        Some(self)
    }
}

impl Set {
    fn value<'a>(&'a self, sets: &'a [Nat]) -> &'a Nat {
        match self {
            Self::Given(set) => set,
            Self::Saved(i) => &sets[*i],
        }
    }

    fn code(&self) -> String {
        match self {
            Self::Given(set) => set.to_string(),
            Self::Saved(i) => format!("u{i}"),
        }
    }
}

/// `Nietslov.Table.onto`
fn onto(width: usize, a: usize, b: usize, reach: &Nat) -> Nat {
    let to = (reach >> a) & bits((0..width).map(|p| p * width));
    let from = (reach >> (b * width)) & bits(0..width);
    reach | (to * from)
}

impl Link {
    /// How many tens of microseconds the kernel needs for it.
    pub(super) fn cost(&self) -> usize {
        match self {
            Self::Tie { .. } => 6,
            Self::Leave {
                directed, width, ..
            } => 8 + if *directed { 4 * width } else { 0 },
            Self::Clear { .. } => 1,
            Self::Settled { width, .. } => 4 * width,
        }
    }

    /// Take the step with these numbers. False: no choice can go on.
    pub(super) fn run(&self, saved: &[i128], sets: &mut Vec<Nat>) -> Option<bool> {
        match self {
            Self::Tie {
                joined,
                directed,
                width,
                pair: (a, b),
                chosen,
                reach,
            } => {
                let mut reach = reach.value(sets).clone();
                if chosen.value(0, saved)? != 0 {
                    if !joined && reach.bit((b * width + a) as u64) {
                        return Some(false);
                    }
                    reach = onto(*width, *a, *b, &reach);
                    if !directed {
                        reach = onto(*width, *b, *a, &reach);
                    }
                }
                sets.push(reach);
            }
            Self::Clear {
                width,
                point,
                reach,
            } => {
                let reach = reach.value(sets) & whole(*width, &others(*width, *point));
                sets.push(reach);
            }
            Self::Leave {
                directed,
                width,
                point,
                stay,
                reach,
                need,
            } => {
                let (w, p) = (*width, *point);
                let (reach, need) = (reach.value(sets).clone(), need.value(sets).clone());
                let far = others(w, p);
                let clear = &reach & whole(w, &far);
                let (reach, need) = if !need.bit(p as u64) {
                    (clear, need)
                } else {
                    let rest = &need & bits(far.iter().copied());
                    let to = far.into_iter().filter(|&q| reach.bit((p * w + q) as u64));
                    let to = to.collect::<Vec<_>>();
                    let back = |q: &usize| !directed || reach.bit((q * w + p) as u64);
                    let both = bits(to.iter().copied().filter(back));
                    match () {
                        () if &rest & &both == rest => (whole(w, stay), Nat::ZERO),
                        () if both != Nat::ZERO => (clear, rest | both),
                        () if to.is_empty() => return Some(false),
                        () => (reach, need),
                    }
                };
                sets.extend([reach, need]);
            }
            Self::Settled { width, reach, need } => {
                let (reach, need) = (reach.value(sets), need.value(sets));
                let all = |p: usize| need & (reach >> (p * width)) == *need;
                return Some((0..*width).all(|p| !need.bit(p as u64) || all(p)));
            }
        }
        Some(true)
    }

    /// The step for the kernel. New sets get the next numbers.
    pub(super) fn code(&self, sets: &mut usize) -> String {
        let mut new = |n: usize| {
            let names = (0..n)
                .map(|i| format!(" u{}", *sets + i))
                .collect::<String>();
            *sets += n;
            names
        };
        match self {
            Self::Tie {
                joined,
                directed,
                width: w,
                pair: (a, b),
                chosen,
                reach,
            } => format!(
                "tie s.none {joined} {directed} {w} {} {} {a} {b} {} {} fun{} =>",
                bits((0..*w).map(|p| p * w)),
                bits(0..*w),
                chosen.code(),
                reach.code(),
                new(1)
            ),
            Self::Clear {
                width: w,
                point,
                reach,
            } => format!(
                "clear {} {} fun{} =>",
                whole(*w, &others(*w, *point)),
                reach.code(),
                new(1)
            ),
            Self::Leave {
                directed,
                width: w,
                point: p,
                stay,
                reach,
                need,
            } => format!(
                "leave s.none {directed} {w} {} {} {} {p} {} {} fun{} =>",
                bits(others(*w, *p)),
                whole(*w, &others(*w, *p)),
                whole(*w, stay),
                reach.code(),
                need.code(),
                new(2)
            ),
            Self::Settled {
                width: w,
                reach,
                need,
            } => {
                format!("check s.none {w} {} {} <|", reach.code(), need.code())
            }
        }
    }
}
