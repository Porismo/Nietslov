//! One method for finite questions of many kinds. The small questions of each
//! kind are checked by listing all choices, the large ones by a calculation
//! made for that kind. Changed versions of a question have to work as well.
use crate::{
    goal::{discover_with_resources, Answer, Resources},
    manifest::Manifest,
    Nat, Rational, Result,
};
use serde_json::{json, Value};

type Check = Box<dyn Fn(&[i64]) -> bool>;
type Measure = Box<dyn Fn(&[i64]) -> i64>;

/// A question about `size` unknowns x0, x1, … with the same list of values.
struct Case {
    kind: &'static str,
    draw: bool,
    size: usize,
    values: Vec<i64>,
    conditions: Vec<String>,
    /// Declared changes that make no difference.
    alike: Option<String>,
    goal: String,
    holds: Check,
    /// What the goal measures. For a share it is one or zero.
    measure: Measure,
}

fn case(kind: &'static str, size: usize, values: Vec<i64>, goal: impl Into<String>) -> Case {
    Case {
        kind,
        draw: false,
        size,
        values,
        conditions: vec![],
        alike: None,
        goal: goal.into(),
        holds: Box::new(|_| true),
        measure: Box::new(|_| 1),
    }
}

fn total(names: impl IntoIterator<Item = usize>) -> String {
    let names: Vec<_> = names.into_iter().map(|i| format!("x{i}")).collect();
    names.join("+")
}

/// A fixed sequence of numbers that decides the order of changed versions.
struct Mix(u64);

impl Mix {
    fn shuffle<T>(&mut self, xs: &mut [T]) {
        for i in (1..xs.len()).rev() {
            self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005);
            self.0 = self.0.wrapping_add(1);
            xs.swap(i, (self.0 >> 33) as usize % (i + 1));
        }
    }
}

/// The same text with every name x1 replaced by y and another number.
fn renamed(text: &str, to: &[usize]) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find('x') {
        let digits = rest[i + 1..].bytes().take_while(u8::is_ascii_digit).count();
        out += &rest[..i];
        match rest[i + 1..i + 1 + digits].parse::<usize>() {
            Ok(n) => out += &format!("y{}", to[n]),
            Err(_) => out.push('x'),
        }
        rest = &rest[i + 1 + digits..];
    }
    out + rest
}

impl Case {
    fn text(&self, order: &[usize], conditions: &[String]) -> String {
        let names: Vec<_> = order.iter().map(|i| format!("x{i}")).collect();
        let (names, list) = (names.join(","), &self.values);
        let mut out = match self.draw {
            true => format!("Space draw {names} from {list:?}"),
            false => format!("Space {names} in {list:?}"),
        };
        if !conditions.is_empty() {
            out += &format!("; where {}", conditions.join(" & "));
        }
        if let Some(changes) = &self.alike {
            out += &format!("; alike {changes}");
        }
        format!("{out}; {}", self.goal)
    }

    /// The answer from a list of all choices, with one value fixed if wanted.
    fn listed(&self, fixed: Option<(usize, i64)>) -> Option<String> {
        let k = self.values.len();
        let (mut met, mut sum) = (0i64, 0i64);
        let mut best: Option<i64> = None;
        let least = self.goal.starts_with("minimum");
        let mut at = vec![0; self.size];
        let mut v = vec![self.values[0]; self.size];
        'choices: loop {
            let free = !self.draw || (0..self.size).all(|i| !at[..i].contains(&at[i]));
            if free && fixed.is_none_or(|(i, x)| v[i] == x) && (self.holds)(&v) {
                let m = (self.measure)(&v);
                (met, sum) = (met + 1, sum + m);
                best = Some(match best {
                    Some(b) if (m < b) != least => b,
                    _ => m,
                });
            }
            for i in 0..self.size {
                at[i] = (at[i] + 1) % k;
                v[i] = self.values[at[i]];
                if at[i] > 0 {
                    continue 'choices;
                }
            }
            break;
        }
        match self.goal.split(' ').next() {
            Some("count") => Some(met.to_string()),
            Some("sum") => Some(sum.to_string()),
            Some("probability" | "expectation") => {
                (met > 0).then(|| Rational::new(sum.into(), met.into()).to_string())
            }
            _ => best.map(|b| b.to_string()),
        }
    }

    fn choices(&self) -> Nat {
        let k = self.values.len();
        let ways = |i| if self.draw { k - i } else { k };
        (0..self.size).map(|i| Nat::from(ways(i))).product()
    }
}

fn answer(a: &Answer) -> Option<&str> {
    match a {
        Answer::Count { count: v } | Answer::Value { value: v } => Some(v),
        _ => None,
    }
}

/// Ask for the answer, replay it with exactly its work and refuse another one.
fn prove(text: &str, expected: &str) -> Result<usize> {
    let limits = Resources::with_work(1_000_000);
    let found = discover_with_resources(text, limits);
    let failed = |what: &str| format!("{what}: {text}");
    let mut c = (found.certificate).ok_or_else(|| failed(&format!("{:?}", found.reason)))?;
    if answer(&c.answer) != Some(expected) {
        return Err(failed(&format!("{:?} is not {expected}", c.answer)));
    }
    if !c.verify_with_resources(Resources::with_work(found.work))? {
        return Err(failed("replay"));
    }
    let short = Resources::with_work(found.work - 1);
    if discover_with_resources(text, short).certificate.is_some() {
        return Err(failed("an interrupted search answered"));
    }
    let right: Rational = expected.parse().map_err(|_| failed("a number"))?;
    c.answer = Answer::Value {
        value: (right + Rational::from_integer(1.into())).to_string(),
    };
    if c.verify_with_resources(limits)? {
        return Err(failed("a changed answer passed"));
    }
    Ok(found.work)
}

/// Neighbours on a ring have different colors.
fn ring(n: usize, k: i64) -> Case {
    let mut c = case("colors of a ring", n, (0..k).collect(), "count");
    c.conditions = (0..n).map(|i| format!("x{i}!=x{}", (i + 1) % n)).collect();
    c.holds = Box::new(move |v| (0..n).all(|i| v[i] != v[(i + 1) % n]));
    c
}

/// No two neighbours on a ring are chosen.
fn separate(n: usize, goal: &str) -> Case {
    let goal = goal.replace("size", &total(0..n));
    let mut c = case("separate points of a ring", n, vec![0, 1], goal);
    c.conditions = (0..n).map(|i| format!("x{i}*x{}=0", (i + 1) % n)).collect();
    c.holds = Box::new(move |v| (0..n).all(|i| v[i] * v[(i + 1) % n] == 0));
    c.measure = Box::new(|v| v.iter().sum());
    c
}

/// The squares of the products of all sets of numbers from 1 to n without
/// two neighbours. Their total is the factorial of n + 1.
fn squares(n: usize) -> Case {
    let worth = |i: usize| (i as i64 + 1).pow(2);
    let factors: Vec<_> = (0..n)
        .map(|i| format!("(1+{}*x{i})", worth(i) - 1))
        .collect();
    let goal = format!("sum {}", factors.join("*"));
    let mut c = case("products of a set", n, vec![0, 1], goal);
    c.conditions = (1..n).map(|i| format!("x{}+x{i}<=1", i - 1)).collect();
    c.holds = Box::new(move |v| v.windows(2).all(|w| w[0] + w[1] <= 1));
    c.measure = Box::new(move |v| (0..v.len()).filter(|&i| v[i] == 1).map(worth).product());
    c
}

/// The numbers from 1 to n in random order around a ring. On average all
/// products of neighbours have the same value.
fn mixed(n: usize) -> Case {
    let next = move |i: usize| (i + 1) % n;
    let terms: Vec<_> = (0..n).map(|i| format!("x{i}*x{}", next(i))).collect();
    let goal = format!("expectation {}", terms.join("+"));
    let mut c = case("products of neighbours", n, (1..=n as i64).collect(), goal);
    c.draw = true;
    c.measure = Box::new(move |v| (0..n).map(|i| v[i] * v[next(i)]).sum());
    c
}

/// Pairs of neighbouring cells of a board, numbered row by row.
fn sides(h: usize, w: usize) -> Vec<(usize, usize)> {
    let cells = (0..h).flat_map(|i| (0..w).map(move |j| (i, j)));
    let both = |(i, j)| {
        let right = (j + 1 < w).then_some((i * w + j, i * w + j + 1));
        let down = (i + 1 < h).then_some((i * w + j, i * w + j + w));
        [right, down].into_iter().flatten()
    };
    cells.flat_map(both).collect()
}

fn touching(sides: &[(usize, usize)], p: usize) -> Vec<usize> {
    let at = |&i: &usize| sides[i].0 == p || sides[i].1 == p;
    (0..sides.len()).filter(at).collect()
}

/// Pieces of two cells cover a board.
fn dominoes(h: usize, w: usize) -> Case {
    let s = sides(h, w);
    let mut c = case("dominoes on a board", s.len(), vec![0, 1], "count");
    let at: Vec<_> = (0..h * w).map(|p| touching(&s, p)).collect();
    let one = |i: &Vec<usize>| format!("{}=1", total(i.iter().copied()));
    c.conditions = at.iter().map(one).collect();
    c.holds = Box::new(move |v| at.iter().all(|i| i.iter().map(|&i| v[i]).sum::<i64>() == 1));
    c
}

/// How many ways fill the board from its first free cell on.
fn fillings(h: usize, w: usize) -> u64 {
    // Bit j says that column j of the current or next row is already full.
    let mut ways = std::collections::BTreeMap::from([(0usize, 1u64)]);
    for cell in 0..h * w {
        let (j, mut next) = (cell % w, std::collections::BTreeMap::new());
        for (full, n) in ways {
            let mut add = |full| *next.entry(full).or_default() += n;
            if full >> j & 1 == 1 {
                add(full ^ (1 << j));
                continue;
            }
            add(full | 1 << j);
            if j + 1 < w && full >> (j + 1) & 1 == 0 {
                add(full | 1 << (j + 1));
            }
        }
        ways = next;
    }
    ways.get(&0).copied().unwrap_or(0)
}

/// Follow chosen sides from one point to another or to all.
fn reached(sides: &[(usize, usize)], v: &[i64], from: usize) -> Vec<bool> {
    let most = sides.iter().map(|s| s.0.max(s.1)).max().unwrap_or(0);
    let mut seen = vec![false; most + 1];
    seen[from] = true;
    for _ in 0..=most {
        for (&(a, b), &on) in sides.iter().zip(v) {
            if on == 1 && seen[a] != seen[b] {
                (seen[a], seen[b]) = (true, true);
            }
        }
    }
    seen
}

fn pairs(sides: &[(usize, usize)]) -> String {
    let one = |(i, (a, b)): (usize, &(usize, usize))| format!("{a}-{b} if x{i}=1");
    let all: Vec<_> = sides.iter().enumerate().map(one).collect();
    all.join(",")
}

/// Chosen sides join all points and close no loop.
fn trees(kind: &'static str, points: usize, s: Vec<(usize, usize)>) -> Case {
    let mut c = case(kind, s.len(), vec![0, 1], "count");
    let all: Vec<_> = (0..points).collect();
    c.conditions = vec![
        format!("joined({all:?},{})", pairs(&s)),
        format!("loop_free({})", pairs(&s)),
    ];
    c.holds = Box::new(move |v| {
        v.iter().sum::<i64>() + 1 == points as i64 && reached(&s, v, 0).iter().all(|r| *r)
    });
    c
}

fn all_pairs(n: usize) -> Vec<(usize, usize)> {
    (0..n)
        .flat_map(|a| (a + 1..n).map(move |b| (a, b)))
        .collect()
}

/// A closed tour visits every cell of a board once.
fn tours(h: usize, w: usize) -> Case {
    let s = sides(h, w);
    let mut c = case("closed tours of a board", s.len(), vec![0, 1], "count");
    let at: Vec<_> = (0..h * w).map(|p| touching(&s, p)).collect();
    let all: Vec<_> = (0..h * w).collect();
    let two = |i: &Vec<usize>| format!("{}=2", total(i.iter().copied()));
    c.conditions = at.iter().map(two).collect();
    c.conditions.push(format!("joined({all:?},{})", pairs(&s)));
    c.holds = Box::new(move |v| {
        let two = |i: &Vec<usize>| i.iter().map(|&i| v[i]).sum::<i64>() == 2;
        at.iter().all(two) && reached(&s, v, 0).iter().all(|r| *r)
    });
    c
}

/// Walk from the first cell in all ways. Each tour is found in both senses.
fn walked(h: usize, w: usize) -> u64 {
    fn walk(near: &[Vec<usize>], p: usize, seen: &mut Vec<bool>, left: usize) -> u64 {
        if left == 0 {
            return near[p].contains(&0) as u64;
        }
        let mut n = 0;
        for &q in &near[p] {
            if !seen[q] {
                seen[q] = true;
                n += walk(near, q, seen, left - 1);
                seen[q] = false;
            }
        }
        n
    }
    let s = sides(h, w);
    let other = |p, i: usize| s[i].0 + s[i].1 - p;
    let near: Vec<Vec<_>> = (0..h * w)
        .map(|p| touching(&s, p).into_iter().map(|i| other(p, i)).collect())
        .collect();
    let mut seen = vec![false; h * w];
    seen[0] = true;
    walk(&near, 0, &mut seen, h * w - 1) / 2
}

/// Each side holds with probability one half. Are two corners joined?
fn joined(kind: &'static str, points: [usize; 2], s: Vec<(usize, usize)>) -> Case {
    let goal = format!("probability joined({points:?},{})", pairs(&s));
    let mut c = case(kind, s.len(), vec![0, 1], goal);
    c.measure = Box::new(move |v| i64::from(reached(&s, v, points[0])[points[1]]));
    c
}

/// Orders of 1 to n in which exactly k numbers are followed by a smaller one.
fn descents(n: usize, k: i64) -> Case {
    let mut c = case(
        "orders with given descents",
        n,
        (1..=n as i64).collect(),
        "count",
    );
    c.draw = true;
    let falls: Vec<_> = (1..n)
        .map(|i| format!("min(1,max(0,x{}-x{i}))", i - 1))
        .collect();
    c.conditions = vec![format!("{}={k}", falls.join("+"))];
    c.holds = Box::new(move |v| v.windows(2).filter(|w| w[0] > w[1]).count() as i64 == k);
    c
}

/// Put the largest number into each order of the others.
fn falling(n: usize, k: usize) -> u64 {
    match (n, k) {
        (1, 0) => 1,
        (1, _) => 0,
        _ => {
            let more = if k > 0 { falling(n - 1, k - 1) } else { 0 };
            (k as u64 + 1) * falling(n - 1, k) + (n - k) as u64 * more
        }
    }
}

fn bag(n: usize) -> (Vec<i64>, Vec<i64>) {
    let weight = |i: i64| 3 + (7 * i + 5 * i * i) % 17;
    let gain = |i: i64| 4 + (11 * i + 3 * i * i) % 19;
    let of = |f: &dyn Fn(i64) -> i64| (0..n as i64).map(f).collect();
    (of(&weight), of(&gain))
}

/// The most valuable things that fit into a bag.
fn packed(n: usize, room: i64) -> Case {
    let (weight, gain) = bag(n);
    let sum = |by: &[i64]| {
        let one = |(i, a): (usize, &i64)| format!("{a}*x{i}");
        let all: Vec<_> = by.iter().enumerate().map(one).collect();
        all.join("+")
    };
    let goal = format!("maximum {}", sum(&gain));
    let mut c = case("the best full bag", n, vec![0, 1], goal);
    c.conditions = vec![format!("{}<={room}", sum(&weight))];
    let of = |v: &[i64], by: &[i64]| v.iter().zip(by).map(|(a, b)| a * b).sum::<i64>();
    c.holds = Box::new(move |v| of(v, &weight) <= room);
    c.measure = Box::new(move |v| of(v, &gain));
    c
}

fn best_by_weight(n: usize, room: usize) -> i64 {
    let (weight, gain) = bag(n);
    let mut best = vec![0; room + 1];
    for (w, g) in weight.iter().zip(gain) {
        for r in (*w as usize..=room).rev() {
            best[r] = best[r].max(best[r - *w as usize] + g);
        }
    }
    best[room]
}

/// The probability that dice show a given total.
fn dice(n: usize, sum: i64) -> Case {
    let goal = format!("probability {}={sum}", total(0..n));
    let mut c = case("the total of dice", n, (1..=6).collect(), goal);
    c.measure = Box::new(move |v| i64::from(v.iter().sum::<i64>() == sum));
    c
}

fn rolled(n: usize, sum: usize) -> Rational {
    let mut ways = vec![Nat::from(1u8)];
    for _ in 0..n {
        let mut next = vec![Nat::default(); ways.len() + 6];
        for (i, w) in ways.iter().enumerate() {
            for d in 1..=6 {
                next[i + d] += w;
            }
        }
        ways = next;
    }
    let all = Nat::from(6u8).pow(n as u32);
    Rational::new(ways[sum].clone().into(), all.into())
}

/// One queen in each column, none of which can take another.
fn queens(n: usize) -> Case {
    let mut c = case("queens on a board", n, (1..=n as i64).collect(), "count");
    let free = |(i, j): (usize, usize)| {
        let d = j - i;
        [
            format!("x{i}!=x{j}"),
            format!("x{i}!=x{j}+{d}"),
            format!("x{j}!=x{i}+{d}"),
        ]
    };
    c.conditions = all_pairs(n).into_iter().flat_map(free).collect();
    let pairs = all_pairs(n);
    c.holds = Box::new(move |v| {
        let free = |&(i, j): &(usize, usize)| {
            let d = (v[i] - v[j]).abs();
            d != 0 && d != (j - i) as i64
        };
        pairs.iter().all(free)
    });
    c
}

fn placed(n: i64, before: &mut Vec<i64>) -> u64 {
    if before.len() == n as usize {
        return 1;
    }
    let mut ways = 0;
    for x in 1..=n {
        let k = before.len();
        let free = |(i, y): (usize, &i64)| *y != x && (x - y).abs() != (k - i) as i64;
        if before.iter().enumerate().all(free) {
            before.push(x);
            ways += placed(n, before);
            before.pop();
        }
    }
    ways
}

fn price(i: i64, x: i64) -> i64 {
    (3 * i * i + 5 * i * x + 2 * x * x) % 53
}

/// The cheapest way to give each person a different task.
fn tasks(n: usize) -> Case {
    let one = |i| format!("mod({}+{}*x{i}+2*x{i}^2,53)", 3 * i * i, 5 * i);
    let all: Vec<_> = (0..n).map(one).collect();
    let goal = format!("minimum {}", all.join("+"));
    let mut c = case("the cheapest assignment", n, (0..n as i64).collect(), goal);
    c.draw = true;
    c.measure = Box::new(|v| (0..).zip(v).map(|(i, x)| price(i, *x)).sum());
    c
}

fn cheapest(n: usize) -> i64 {
    // The least price for the first people and each set of used tasks.
    let mut best = vec![i64::MAX; 1 << n];
    best[0] = 0;
    for used in 0usize..1 << n {
        let i = used.count_ones() as i64;
        for x in (0..n).filter(|x| used >> x & 1 == 0) {
            let sum = best[used] + price(i, x as i64);
            let next = &mut best[used | 1 << x];
            *next = sum.min(*next);
        }
    }
    best[(1 << n) - 1]
}

/// The largest determinant with entries from a list.
fn determinants(n: usize, values: Vec<i64>) -> Case {
    let row = |i| {
        let row: Vec<_> = (0..n).map(|j| format!("x{}", i * n + j)).collect();
        format!("[{}]", row.join(","))
    };
    let rows: Vec<_> = (0..n).map(row).collect();
    let goal = format!("maximum det([{}])", rows.join(","));
    let mut c = case("the largest determinant", n * n, values, goal);
    fn det(v: &[i64], n: usize, i: usize, free: usize) -> i64 {
        if i == n {
            return 1;
        }
        let (mut sum, mut sign) = (0, 1);
        for j in (0..n).filter(|j| free >> j & 1 == 1) {
            if v[i * n + j] != 0 {
                sum += sign * v[i * n + j] * det(v, n, i + 1, free ^ 1 << j);
            }
            sign = -sign;
        }
        sum
    }
    c.measure = Box::new(move |v| det(v, n, 0, (1 << n) - 1));
    c
}

/// Relations on n points that are partial orders.
fn orders(n: usize) -> Case {
    let ordered = (0..n).flat_map(|a| (0..n).map(move |b| (a, b)));
    let list: Vec<_> = ordered.filter(|(a, b)| a != b).collect();
    let at = move |a: usize, b: usize| a * (n - 1) + b - usize::from(b > a);
    let mut c = case("partial orders", list.len(), vec![0, 1], "count");
    let mut triples = vec![];
    for &(a, b) in &list {
        if a < b {
            c.conditions.push(format!("x{}+x{}<=1", at(a, b), at(b, a)));
        }
        for d in (0..n).filter(|d| *d != a && *d != b) {
            triples.push([at(a, b), at(b, d), at(a, d)]);
        }
    }
    let step = |[a, b, d]: &[usize; 3]| format!("x{a}*x{b}<=x{d}");
    c.conditions.extend(triples.iter().map(step));
    c.holds = Box::new(move |v| {
        list.iter().all(|&(a, b)| v[at(a, b)] + v[at(b, a)] <= 1)
            && triples.iter().all(|[a, b, d]| v[*a] * v[*b] <= v[*d])
    });
    c
}

/// Equal rows, columns and diagonals of nine different numbers.
fn square(step: i64) -> Case {
    let values = (0..9).map(|i| 1 + step * i + i / 3).collect();
    let mut c = case("squares with equal sums", 9, values, "count");
    c.draw = true;
    let lines = [
        [3, 4, 5],
        [6, 7, 8],
        [0, 3, 6],
        [1, 4, 7],
        [2, 5, 8],
        [0, 4, 8],
        [2, 4, 6],
    ];
    let same = |l: &[usize; 3]| format!("{}={}", total(*l), total(0..3));
    c.conditions = lines.iter().map(same).collect();
    c.holds = Box::new(move |v| {
        let sum = |l: &[usize; 3]| l.iter().map(|&i| v[i]).sum::<i64>();
        lines.iter().all(|l| sum(l) == sum(&[0, 1, 2]))
    });
    c
}

/// Two sums of two squares agree.
fn equal_squares(n: i64) -> Case {
    let mut c = case("equal sums of squares", 4, (1..=n).collect(), "count");
    c.conditions = vec!["x0^2+x1^2=x2^2+x3^2".into()];
    c.holds = Box::new(|v| v[0].pow(2) + v[1].pow(2) == v[2].pow(2) + v[3].pow(2));
    c
}

fn by_total(n: usize) -> u64 {
    let mut ways = vec![0u64; 2 * n * n + 1];
    for a in 1..=n {
        for b in 1..=n {
            ways[a * a + b * b] += 1;
        }
    }
    ways.iter().map(|w| w * w).sum()
}

/// Rings of beads that count once however they are turned.
fn beads(n: usize, k: i64) -> Case {
    let mut c = case("rings of beads", n, (0..k).collect(), "count");
    let names: Vec<_> = (0..n).map(|i| format!("x{i}")).collect();
    c.alike = Some(format!("({})", names.join(",")));
    // The first of all turned copies stands for the ring.
    c.holds = Box::new(move |v| {
        let turned = |s| (0..n).map(move |i| v[(i + s) % n]);
        (1..n).all(|s| v.iter().copied().le(turned(s)))
    });
    c
}

fn turned(n: usize, k: u64) -> u64 {
    fn gcd(a: usize, b: usize) -> usize {
        if b == 0 {
            a
        } else {
            gcd(b, a % b)
        }
    }
    let left_alone = |s| k.pow(gcd(n, s) as u32);
    (0..n).map(left_alone).sum::<u64>() / n as u64
}

/// Cells of an array that share a row, a column or a box.
fn close(n: usize, boxes: Option<(usize, usize)>) -> Vec<(usize, usize)> {
    let share = |&(a, b): &(usize, usize)| {
        let (r, s, c, d) = (a / n, b / n, a % n, b % n);
        r == s || c == d || boxes.is_some_and(|(h, w)| r / h == s / h && c / w == d / w)
    };
    all_pairs(n * n).into_iter().filter(share).collect()
}

/// Such cells have different labels.
fn array(n: usize, boxes: Option<(usize, usize)>) -> Case {
    let labels = (1..=n as i64).collect();
    let mut c = case("arrays of different labels", n * n, labels, "count");
    let near = close(n, boxes);
    let differ = |(a, b): &(usize, usize)| format!("x{a}!=x{b}");
    c.conditions = near.iter().map(differ).collect();
    c.holds = Box::new(move |v| near.iter().all(|&(a, b)| v[a] != v[b]));
    c
}

/// Fill one cell after the other. One first row stands for all of them.
fn filled(n: usize, boxes: Option<(usize, usize)>) -> u64 {
    fn fill(near: &[Vec<usize>], n: usize, v: &mut Vec<usize>) -> u64 {
        let Some(before) = near.get(v.len()) else {
            return 1;
        };
        let mut ways = 0;
        for x in 0..n {
            if before.iter().all(|&i| v[i] != x) {
                v.push(x);
                ways += fill(near, n, v);
                v.pop();
            }
        }
        ways
    }
    let mut near = vec![vec![]; n * n];
    for (a, b) in close(n, boxes) {
        near[b].push(a);
    }
    (1..=n as u64).product::<u64>() * fill(&near, n, &mut (0..n).collect())
}

/// Orders of 1 to n in which no four numbers are ordered like 1, 3, 2, 4.
fn without_pattern(n: usize) -> Case {
    let mut c = case(
        "orders without a pattern",
        n,
        (1..=n as i64).collect(),
        "count",
    );
    c.draw = true;
    let mut fours = vec![];
    for (i, j) in all_pairs(n) {
        fours.extend((j + 1..n).flat_map(|k| (k + 1..n).map(move |l| [i, j, k, l])));
    }
    let free = |[i, j, k, l]: &[usize; 4]| format!("(x{i}>x{k} | x{k}>x{j} | x{j}>x{l})");
    c.conditions = fours.iter().map(free).collect();
    c.holds = Box::new(move |v| {
        let like = |&[i, j, k, l]: &[usize; 4]| v[i] < v[k] && v[k] < v[j] && v[j] < v[l];
        !fours.iter().any(like)
    });
    c
}

/// Put the largest number into each order of the others. It is the last of
/// four, so no three before it are ordered like 1, 3, 2.
fn grown(n: usize) -> u64 {
    fn grow(v: &mut Vec<usize>, n: usize) -> u64 {
        let k = v.len();
        if k == n {
            return 1;
        }
        let mut ways = 0;
        for at in 0..=k {
            let last = at.wrapping_sub(1);
            let like = |(i, j): (usize, usize)| v[i] < v[last] && v[last] < v[j];
            if at > 2 && all_pairs(last).into_iter().any(like) {
                break;
            }
            v.insert(at, k);
            ways += grow(v, n);
            v.remove(at);
        }
        ways
    }
    grow(&mut vec![], n)
}

/// Orders of 1 to n in which no number has the mean of an earlier and a
/// later one.
fn without_mean(n: usize) -> Case {
    let mut c = case(
        "orders without a mean between",
        n,
        (1..=n as i64).collect(),
        "count",
    );
    c.draw = true;
    let rows = all_pairs(n).into_iter();
    let rows: Vec<_> = rows
        .flat_map(|(i, j)| (j + 1..n).map(move |k| [i, j, k]))
        .collect();
    let free = |[i, j, k]: &[usize; 3]| format!("x{i}+x{k}!=2*x{j}");
    c.conditions = rows.iter().map(free).collect();
    c.holds = Box::new(move |v| rows.iter().all(|&[i, j, k]| v[i] + v[k] != 2 * v[j]));
    c
}

fn put(n: usize, before: &mut Vec<usize>) -> u64 {
    if before.len() == n {
        return 1;
    }
    let mut ways = 0;
    for x in 1..=n {
        let mean = |(i, j): (usize, usize)| before[i] + x == 2 * before[j];
        if !before.contains(&x) && !all_pairs(before.len()).into_iter().any(mean) {
            before.push(x);
            ways += put(n, before);
            before.pop();
        }
    }
    ways
}

/// Maps of n points that a rule describes, with the unknown as an index.
fn maps(out: &mut Vec<Value>) -> Result<()> {
    type Rule = (&'static str, fn(&[usize], usize) -> bool);
    let rules: [Rule; 3] = [
        ("f(f(i))=f(i)", |f, i| f[f[i]] == f[i]),
        ("f(f(f(i)))=i", |f, i| f[f[f[i]]] == i),
        ("f(mod(f(i)+1,n))!=i", |f, i| f[(f[i] + 1) % f.len()] != i),
    ];
    for n in [3usize, 4, 5] {
        for (text, holds) in &rules {
            let digit = |code: usize, i| code / n.pow(i as u32) % n;
            let all = (0..n.pow(n as u32)).map(|c| (0..n).map(|i| digit(c, i)).collect::<Vec<_>>());
            let direct = all.filter(|f| (0..n).all(|i| holds(f, i))).count();
            let rule = text.replace('n', &n.to_string());
            let points = format!("0..{}", n - 1);
            let body = json!({"version":1,"goal":{"count":"f"},
                "unknowns":{"f":{"type":"function","from":points,"to":points}},
                "constraints":[{"forall":{"i":points},"require":rule}]});
            let declared = Manifest::from_value(&body)?;
            let found = declared.discover(1_000_000)?;
            let work = found.result.work;
            let c = found.certificate().ok_or("no answer for a map")?;
            if answer(&c.proof.answer) != Some(&direct.to_string())
                || !c.verify_against(&declared, Some(Resources::with_work(work)))?
            {
                return Err(format!("{body}: {:?} is not {direct}", c.proof.answer));
            }
            out.push(
                json!({"kind":"maps by a rule","version":"stated","problem":body,
                "choices":n.pow(n as u32).to_string(),"answer":direct.to_string(),"work":work}),
            );
        }
    }
    Ok(())
}

pub fn study() -> Result<Value> {
    let ladder = |k: usize| (0..2 * k).map(|i| (i / 2, i / 2 + 1)).collect::<Vec<_>>();
    let small = [
        ring(5, 3),
        ring(6, 4),
        separate(10, "count"),
        separate(11, "maximum size"),
        squares(8),
        squares(11),
        mixed(5),
        mixed(6),
        dominoes(3, 4),
        dominoes(4, 3),
        trees("trees on named points", 4, all_pairs(4)),
        trees("trees on named points", 5, all_pairs(5)),
        trees("trees inside a board", 6, sides(2, 3)),
        trees("trees inside a board", 9, sides(3, 3)),
        tours(2, 4),
        tours(3, 4),
        joined("two joined points", [0, 5], sides(2, 3)),
        joined("two joined points", [0, 8], sides(3, 3)),
        descents(5, 2),
        descents(6, 1),
        packed(9, 40),
        packed(12, 55),
        dice(4, 14),
        dice(6, 20),
        queens(5),
        queens(6),
        tasks(5),
        tasks(6),
        determinants(2, vec![-2, 0, 3]),
        determinants(3, vec![0, 1, 2]),
        orders(3),
        orders(4),
        square(1),
        square(2),
        equal_squares(6),
        equal_squares(9),
        beads(5, 3),
        beads(6, 2),
        array(3, None),
        without_pattern(5),
        without_pattern(6),
        without_mean(5),
        without_mean(6),
    ];
    let power = |a: u32, n: u32| Nat::from(a).pow(n);
    let lucas = (0..80).fold((2u64, 1), |(a, b), _| (b, a + b)).0;
    let share = |a: Nat, b: Nat| Rational::new(a.into(), b.into()).to_string();
    let large = [
        (ring(60, 7), (power(6, 60) + 6u8).to_string()),
        (separate(80, "count"), lucas.to_string()),
        (separate(81, "maximum size"), "40".into()),
        (
            squares(60),
            (1..=61u8).map(Nat::from).product::<Nat>().to_string(),
        ),
        // Both (1+…+14)² and 1²+…+14² are known, and a number has 13 others.
        (mixed(14), ((105 * 105 - 1015) / 13).to_string()),
        (dominoes(8, 8), fillings(8, 8).to_string()),
        (dominoes(6, 11), fillings(6, 11).to_string()),
        // Cayley: n^(n-2) trees on n named points.
        (
            trees("trees on named points", 7, all_pairs(7)),
            power(7, 5).to_string(),
        ),
        (tours(6, 6), walked(6, 6).to_string()),
        // Every step of the chain needs one of its two sides.
        (
            joined("two joined points", [0, 20], ladder(20)),
            share(power(3, 20), power(4, 20)),
        ),
        (descents(12, 5), falling(12, 5).to_string()),
        (packed(30, 130), best_by_weight(30, 130).to_string()),
        (dice(40, 140), rolled(40, 140).to_string()),
        (queens(8), placed(8, &mut vec![]).to_string()),
        (tasks(12), cheapest(12).to_string()),
        (orders(5), "listed".into()),
        (equal_squares(60), by_total(60).to_string()),
        (beads(12, 4), turned(12, 4).to_string()),
        (array(5, None), filled(5, None).to_string()),
        (array(6, Some((2, 3))), filled(6, Some((2, 3))).to_string()),
        // Published by Felgenhauer and Jarvis.
        (array(9, Some((3, 3))), "6670903752021072936960".into()),
        (without_pattern(10), grown(10).to_string()),
        (without_mean(12), put(12, &mut vec![]).to_string()),
    ];
    let mut mix = Mix(1);
    let mut out = vec![];
    let mut ask = |c: &Case, version: &str, fixed: Option<(usize, i64)>, expected: &str| {
        let mut order: Vec<_> = (0..c.size).collect();
        let mut conditions = c.conditions.clone();
        conditions.extend(fixed.map(|(i, v)| format!("x{i}={v}")));
        let mut text = c.text(&order, &conditions);
        if version == "rearranged" {
            mix.shuffle(&mut order);
            conditions.push("x0^2>=0".into());
            mix.shuffle(&mut conditions);
            let mut to: Vec<_> = (0..c.size).collect();
            mix.shuffle(&mut to);
            text = renamed(&c.text(&order, &conditions), &to);
        }
        let work = prove(&text, expected)?;
        out.push(json!({"kind":c.kind,"version":version,"problem":text,
            "choices":c.choices().to_string(),"answer":expected,"work":work}));
        Ok::<_, String>(())
    };
    for c in &small {
        let direct = c.listed(None).ok_or("an empty question")?;
        ask(c, "stated", None, &direct)?;
        ask(c, "rearranged", None, &direct)?;
        // A fixed bead is no longer the same after a turn.
        if c.alike.is_some() {
            continue;
        }
        let fixed = (c.size / 2, c.values[c.values.len() / 2]);
        if let Some(direct) = c.listed(Some(fixed)) {
            ask(c, "one value fixed", Some(fixed), &direct)?;
        }
    }
    for (c, direct) in &large {
        let direct = match direct.as_str() {
            "listed" => c.listed(None).ok_or("an empty question")?,
            direct => direct.into(),
        };
        ask(c, "stated", None, &direct)?;
        ask(c, "rearranged", None, &direct)?;
    }
    maps(&mut out)?;
    let work: u64 = out.iter().filter_map(|c| c["work"].as_u64()).sum();
    Ok(json!({"questions":out.len(),"work":work,"cases":out}))
}
