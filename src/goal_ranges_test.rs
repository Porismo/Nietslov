//! Ranges that are cut into very short lists against the search that takes them
//! as one list.
use super::super::{read, space::Plan};
use super::*;
use crate::goal::Resources;

struct Dice(u64);

impl Dice {
    fn roll(&mut self, n: usize) -> usize {
        let next = self.0.wrapping_mul(6_364_136_223_846_793_005);
        self.0 = next.wrapping_add(1);
        (self.0 >> 33) as usize % n
    }
    fn of<'a>(&mut self, xs: &[&'a str]) -> &'a str {
        xs[self.roll(xs.len())]
    }

    fn term(&mut self, names: &[&str], depth: usize) -> String {
        if depth == 0 || self.roll(4) == 0 {
            return match self.roll(4) {
                0 => self.roll(12).to_string(),
                _ => self.of(names).into(),
            };
        }
        let part = |dice: &mut Self| dice.term(names, depth - 1);
        let (a, b) = (part(self), part(self));
        let n = 1 + self.roll(9);
        match self.roll(24) {
            0..=2 => format!("({a}+{b})"),
            3 => format!("({a}-{b})"),
            4 => format!("({a}*{b})"),
            5 => format!("({n}*{a})"),
            6 => format!("({a})^2"),
            7..=9 => format!("mod({a},{n})"),
            10 => format!("floor(({a})/{n})"),
            11 => format!("max({a},{b})"),
            12 => format!("min({a},{b})"),
            13 => format!("gcd({a},{n})"),
            14 => format!("abs({a}-{b})"),
            15 => format!("gcd({a},{b})"),
            16 => format!("mod({a},{b}+1)"),
            17 => format!("({a})/{n}"),
            18 => format!("({a})/({b}+1)"),
            19 => format!("floor(({a})/({b}+1))"),
            20 => format!("lcm({a},{n})"),
            21 => format!("floor(({a})/({n}+{}))", self.of(names)),
            22 => format!("ceil(({a})^2/{n})"),
            _ => format!("({a})^3"),
        }
    }

    fn test(&mut self, names: &[&str]) -> String {
        let one = |dice: &mut Self| {
            let op = dice.of(&["=", "!=", "<", "<=", ">", ">="]);
            let left = dice.term(names, 2);
            let right = match dice.roll(3) {
                0 => dice.term(names, 1),
                _ => dice.roll(60).to_string(),
            };
            format!("{left}{op}{right}")
        };
        let (a, b) = (one(self), one(self));
        match self.roll(4) {
            0 => format!("({a} | {b})"),
            _ => a,
        }
    }
}

/// Both answers, if the question can be asked at all.
fn both(text: &str, list: usize) -> Option<[Result<Answer>; 2]> {
    let p = read(text).ok()?;
    let Some(Plan::Factored(g)) = &p.space else {
        return None;
    };
    let (mut left, mut usage) = (1 << 30, ResourceUsage::new(Resources::with_work(1 << 30)));
    let plain = g.choices(&p, &mut left, &mut usage);
    let mut cut = Graph {
        nodes: g.nodes.clone(),
        domains: g.domains.clone(),
        rows: g.rows.clone(),
        distinct: g.distinct.clone(),
        paths: g.paths.clone(),
        measure: g.measure,
        target: g.target,
        witness: g.witness,
        ..Graph::default()
    };
    for d in &mut cut.domains {
        if let Domain::Finite(xs) = d {
            if xs.len() > list && xs.windows(2).all(|w| w[1] == w[0] + 1) {
                *d = Domain::Long(xs[0], *xs.last().unwrap());
            }
        }
    }
    assert!(cut.is_long());
    let long = cut.lists(&p, list, &mut left, &mut usage).map(|a| a.0);
    if let Ok(a) = &long {
        g.check_example(&p, a).unwrap();
        cut.check_example(&p, a).unwrap();
    }
    Some([plain, long])
}

#[test]
fn cut_ranges_give_the_answer_of_the_whole_list() {
    let mut dice = Dice(3);
    let mut kinds = [0; 3];
    for round in 0..2500 {
        let names = &["a", "b", "c"][..1 + dice.roll(3)];
        let lists = names.iter().enumerate().map(|(i, x)| {
            let from = dice.roll(9);
            // The first range is the longest one.
            let size = if i == 0 {
                40 + dice.roll(100)
            } else {
                2 + dice.roll(6)
            };
            format!("{x} in {from}..{}", from + size)
        });
        let mut parts: Vec<String> = lists.collect();
        for _ in 0..dice.roll(4) {
            parts.push(format!("where {}", dice.test(names)));
        }
        if names.len() > 1 && dice.roll(6) == 0 {
            parts.push("where loop_free(1->2 if mod(a,3)=1, 2->1 if b>4)".into());
        }
        let target = dice.term(names, 2);
        let ask = match dice.roll(9) {
            0..=2 => "count".into(),
            3 => format!("sum {target}"),
            4 => format!("expectation {target}"),
            5 => format!("probability {}", dice.test(names)),
            6 => format!("find {target}"),
            7 => format!("{} {target}", dice.of(&["minimum", "maximum"])),
            _ => format!("{} {target}", dice.of(&["minimizer", "maximizer"])),
        };
        let text = format!("Space {}; {ask}", parts.join("; "));
        let list = 5 + dice.roll(7);
        let Some([plain, long]) = both(&text, list) else {
            kinds[2] += 1;
            continue;
        };
        match (&plain, &long) {
            (Ok(a), Ok(b)) => {
                // Of several best choices either one is right.
                let value = |a: &Answer| match a {
                    Answer::Extremum { value, .. } => value.clone(),
                    a => format!("{a:?}"),
                };
                assert_eq!(value(a), value(b), "{round}: {text} {list}");
                kinds[0] += 1;
            }
            (Err(_), Err(_)) => kinds[1] += 1,
            _ => panic!("{round}: {text} {list}\n{plain:?}\n{long:?}"),
        }
    }
    assert!(kinds[0] > 1000, "{kinds:?}");
}

#[test]
fn the_first_blocks_stand_for_all() {
    let sum = |n: i128, f: &dyn Fn(i128) -> i128| (0..n).map(f).sum::<i128>();
    for (degree, f) in [
        (0, &(|_| 7i128) as &dyn Fn(i128) -> i128),
        (1, &|x| 3 * x - 5),
        (2, &|x| x * x + x),
        (4, &|x| 2 * x.pow(4) - 9 * x.pow(3) + 1),
    ] {
        for blocks in i128::from(degree) + 1..30 {
            let shares = shares(blocks, degree);
            let parts = (0..).zip(&shares);
            let all: Q = parts.map(|(x, s)| Q::from_integer(f(x).into()) * s).sum();
            assert_eq!(all, Q::from_integer(sum(blocks, f).into()));
        }
    }
}
