//! Random finite questions against a plain listing of all choices.
use nietslov::{
    goal::{discover_with_resources, Answer, Resources},
    manifest::Manifest,
};
use serde_json::{json, Value};
use std::collections::BTreeSet;

struct Dice(u64);

impl Dice {
    fn roll(&mut self, n: usize) -> usize {
        let next = self.0.wrapping_mul(6_364_136_223_846_793_005);
        self.0 = next.wrapping_add(1);
        (self.0 >> 33) as usize % n
    }

    fn between(&mut self, low: i64, high: i64) -> i64 {
        low + self.roll((high - low + 1) as usize) as i64
    }

    fn of<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.roll(xs.len())]
    }

    fn shuffle<T>(&mut self, xs: &mut [T]) {
        for i in (1..xs.len()).rev() {
            xs.swap(i, self.roll(i + 1));
        }
    }
}

#[derive(Clone)]
enum Term {
    Num(i64),
    Var(usize),
    Call(&'static str, Vec<Term>),
}

impl Term {
    fn random(dice: &mut Dice, vars: usize, depth: usize) -> Term {
        if depth == 0 || dice.roll(4) == 0 {
            return match dice.roll(5) {
                0 => Term::Num(dice.between(0, 5)),
                _ => Term::Var(dice.roll(vars)),
            };
        }
        let kinds = [
            "+", "+", "+", "-", "*", "max", "min", "abs", "square", "det",
        ];
        let kind = dice.of(&kinds);
        let size = match kind {
            "+" => 2 + dice.roll(3),
            "abs" | "square" => 1,
            "det" => 4,
            _ => 2,
        };
        let part = |_| Term::random(dice, vars, depth - 1);
        Term::Call(kind, (0..size).map(part).collect())
    }

    fn text(&self, names: &[String]) -> String {
        match self {
            Term::Num(n) => n.to_string(),
            Term::Var(i) => names[*i].clone(),
            Term::Call(kind, parts) => {
                let all: Vec<_> = parts.iter().map(|p| p.text(names)).collect();
                match *kind {
                    "max" | "min" | "abs" => format!("{kind}({})", all.join(",")),
                    "square" => format!("({})^2", all[0]),
                    "det" => format!("det([[{},{}],[{},{}]])", all[0], all[1], all[2], all[3]),
                    _ => format!("({})", all.join(&format!("){kind}("))),
                }
            }
        }
    }

    fn at(&self, v: &[i64]) -> i64 {
        match self {
            Term::Num(n) => *n,
            Term::Var(i) => v[*i],
            Term::Call(kind, parts) => {
                let a: Vec<_> = parts.iter().map(|p| p.at(v)).collect();
                match *kind {
                    "+" => a.iter().sum(),
                    "-" => a[0] - a[1],
                    "*" => a[0] * a[1],
                    "max" => a[0].max(a[1]),
                    "min" => a[0].min(a[1]),
                    "abs" => a[0].abs(),
                    "square" => a[0] * a[0],
                    _ => a[0] * a[3] - a[1] * a[2],
                }
            }
        }
    }
}

type Pair = (usize, usize, bool, Option<Test>);

enum Test {
    Is(Term, &'static str, Term),
    Several(&'static str, Vec<Test>),
    Joined(Vec<usize>, Vec<Pair>),
    LoopFree(Vec<Pair>),
}

impl Test {
    fn simple(dice: &mut Dice, vars: usize) -> Test {
        let op = dice.of(&["=", "!=", "!=", "<", "<=", ">", ">="]);
        let left = match dice.roll(2) {
            0 => {
                let some = (0..1 + dice.roll(4)).map(|_| Term::Var(dice.roll(vars)));
                Term::Call("+", some.collect())
            }
            _ => Term::random(dice, vars, 2),
        };
        Test::Is(left, op, Term::random(dice, vars, 1))
    }

    fn random(dice: &mut Dice, vars: usize) -> Test {
        match dice.roll(6) {
            0 => {
                let some = (0..2 + dice.roll(2)).map(|_| Test::simple(dice, vars));
                let some = some.collect();
                Test::Several(dice.of(&["|", "|", "&"]), some)
            }
            // A few terms that all differ. One unknown can give several.
            1 => {
                let count = 2 + dice.roll(3);
                let few = vars.min(1 + dice.roll(3));
                let terms: Vec<_> = (0..count).map(|_| Term::random(dice, few, 1)).collect();
                let pairs = (0..count).flat_map(|b| (0..b).map(move |a| (a, b)));
                let differ =
                    |(a, b): (usize, usize)| Test::Is(terms[a].clone(), "!=", terms[b].clone());
                Test::Several("&", pairs.map(differ).collect())
            }
            _ => Test::simple(dice, vars),
        }
    }

    fn linked(dice: &mut Dice, vars: usize) -> Test {
        let points = 2 + dice.roll(4);
        let (join, one_way) = (dice.roll(2) == 0, dice.roll(2) == 0);
        let pairs = (0..1 + dice.roll(8)).map(|_| {
            let a = dice.roll(points);
            let b = (a + 1 + dice.roll(points - 1)) % points;
            let arrow = one_way && !(join && dice.roll(5) == 0);
            let when = (dice.roll(8) > 0).then(|| Test::random(dice, vars));
            (a + 1, b + 1, arrow, when)
        });
        let pairs = pairs.collect();
        match join {
            true => {
                let mut listed: Vec<_> = (1..=points).collect();
                dice.shuffle(&mut listed);
                listed.truncate(1 + dice.roll(points));
                Test::Joined(listed, pairs)
            }
            false => Test::LoopFree(pairs),
        }
    }

    fn text(&self, names: &[String]) -> String {
        let written = |pairs: &[Pair]| {
            let one = |(a, b, arrow, when): &Pair| {
                let link = if *arrow { "->" } else { "-" };
                let when = when.as_ref().map(|t| format!(" if {}", t.text(names)));
                format!("{a}{link}{b}{}", when.unwrap_or_default())
            };
            pairs.iter().map(one).collect::<Vec<_>>().join(", ")
        };
        match self {
            Test::Is(a, op, b) => format!("{}{op}{}", a.text(names), b.text(names)),
            Test::Several(op, all) => {
                let all: Vec<_> = all.iter().map(|t| t.text(names)).collect();
                format!("({})", all.join(&format!(" {op} ")))
            }
            Test::Joined(points, pairs) => format!("joined({points:?}, {})", written(pairs)),
            Test::LoopFree(pairs) => format!("loop_free({})", written(pairs)),
        }
    }

    fn at(&self, v: &[i64]) -> bool {
        let there = |pairs: &[Pair]| -> Vec<(usize, usize, bool)> {
            let on = pairs
                .iter()
                .filter(|p| p.3.as_ref().is_none_or(|t| t.at(v)));
            on.map(|p| (p.0, p.1, p.2)).collect()
        };
        match self {
            Test::Is(a, op, b) => {
                let (a, b) = (a.at(v), b.at(v));
                match *op {
                    "=" => a == b,
                    "!=" => a != b,
                    "<" => a < b,
                    "<=" => a <= b,
                    ">" => a > b,
                    _ => a >= b,
                }
            }
            Test::Several("|", all) => all.iter().any(|t| t.at(v)),
            Test::Several(_, all) => all.iter().all(|t| t.at(v)),
            Test::Joined(points, pairs) => {
                let pairs = there(pairs);
                let reached = |back: bool| {
                    let mut seen = BTreeSet::from([points[0]]);
                    for _ in 0..pairs.len() {
                        for &(a, b, arrow) in &pairs {
                            let (from, to) = if back { (b, a) } else { (a, b) };
                            if seen.contains(&from) || !arrow && seen.contains(&to) {
                                seen.insert(to);
                                if !arrow {
                                    seen.insert(from);
                                }
                            }
                        }
                    }
                    points.iter().all(|p| seen.contains(p))
                };
                reached(false) && reached(true)
            }
            Test::LoopFree(pairs) => {
                let mut left = there(pairs);
                // Points at the end of one pair, or at the start of none, are
                // on no loop.
                loop {
                    let on_loop = |&(a, b, arrow): &(usize, usize, bool)| {
                        let ends = |p| left.iter().filter(|q| q.0 == p || q.1 == p).count();
                        match arrow {
                            true => left.iter().any(|q| q.1 == a) && left.iter().any(|q| q.0 == b),
                            false => ends(a) > 1 && ends(b) > 1,
                        }
                    };
                    let next: Vec<_> = left.iter().copied().filter(on_loop).collect();
                    if next.len() == left.len() {
                        return left.is_empty();
                    }
                    left = next;
                }
            }
        }
    }
}

struct Axis {
    kind: &'static str,
    vars: Vec<usize>,
    list: Vec<i64>,
}

struct Question {
    axes: Vec<Axis>,
    tests: Vec<Test>,
    goal: &'static str,
    term: Term,
    event: Test,
}

const GOALS: [&str; 10] = [
    "count",
    "count",
    "sum",
    "expectation",
    "probability",
    "minimum",
    "maximum",
    "minimizer",
    "maximizer",
    "find",
];

impl Question {
    fn random(dice: &mut Dice) -> Question {
        let (mut axes, mut size, mut n) = (vec![], 1, 0);
        for _ in 0..2 + dice.roll(5) {
            let low = dice.between(-2, 1);
            let mut list: Vec<_> = (low..=low + dice.between(0, 4)).collect();
            match dice.roll(6) {
                0 => list.push(list[0]),
                1 => list.retain(|_| dice.roll(3) > 0),
                _ => {}
            }
            let kind = dice.of(&["in", "in", "in", "in", "draw", "pick"]);
            let most = if kind == "in" { 1 } else { list.len().min(3) };
            let vars = 1 + dice.roll(most.max(1));
            size *= list.len().pow(vars as u32);
            if list.is_empty() || size > 5000 {
                break;
            }
            let vars: Vec<_> = (n..n + vars).collect();
            n += vars.len();
            axes.push(Axis { kind, vars, list });
        }
        if n == 0 {
            return Question::random(dice);
        }
        let mut tests: Vec<_> = (0..dice.roll(4)).map(|_| Test::random(dice, n)).collect();
        if dice.roll(3) == 0 {
            tests.push(Test::linked(dice, n));
        }
        let event = match dice.roll(3) {
            0 => Test::linked(dice, n),
            _ => Test::random(dice, n),
        };
        Question {
            axes,
            tests,
            goal: dice.of(&GOALS),
            term: Term::random(dice, n, 2),
            event,
        }
    }

    fn size(&self) -> usize {
        self.axes.iter().map(|a| a.vars.len()).sum()
    }

    fn text(&self, names: &[String], axes: &[usize], tests: &[String]) -> String {
        let mut parts = vec![];
        for &i in axes {
            let a = &self.axes[i];
            let vars: Vec<_> = a.vars.iter().map(|&v| names[v].clone()).collect();
            let (kind, link) = match a.kind {
                "in" => ("", "in"),
                kind => (kind, "from"),
            };
            parts.push(format!("{kind} {} {link} {:?}", vars.join(","), a.list));
        }
        parts.extend(tests.iter().map(|t| format!("where {t}")));
        parts.push(match self.goal {
            "count" => "count".into(),
            "probability" => format!("probability {}", self.event.text(names)),
            goal => format!("{goal} {}", self.term.text(names)),
        });
        format!("Space {}", parts.join("; "))
    }

    /// Every allowed choice, as places and as values.
    fn listed(&self) -> Vec<(Vec<usize>, Vec<i64>)> {
        fn extend(
            axes: &[Axis],
            k: usize,
            at: &mut Vec<usize>,
            v: &mut Vec<i64>,
            out: &mut Vec<(Vec<usize>, Vec<i64>)>,
        ) {
            let Some(axis) = axes.first() else {
                return out.push((at.clone(), v.clone()));
            };
            if k == axis.vars.len() {
                return extend(&axes[1..], 0, at, v, out);
            }
            for (i, x) in axis.list.iter().enumerate() {
                let used = &at[at.len() - k..];
                let free = match axis.kind {
                    "draw" => !used.contains(&i),
                    "pick" => used.last().is_none_or(|&u| u < i),
                    _ => true,
                };
                if free {
                    at.push(i);
                    v.push(*x);
                    extend(axes, k + 1, at, v, out);
                    at.pop();
                    v.pop();
                }
            }
        }
        let mut out = vec![];
        extend(&self.axes, 0, &mut vec![], &mut vec![], &mut out);
        out.retain(|(_, v)| self.tests.iter().all(|t| t.at(v)));
        out
    }

    /// The answer, and for an optimizer the choice that has to come with it.
    fn answer(&self) -> Option<(String, Option<Vec<i64>>)> {
        let all = self.listed();
        let values: Vec<_> = all.iter().map(|(_, v)| self.term.at(v)).collect();
        let whole = |n: i64| Some((n.to_string(), None));
        match self.goal {
            "count" => whole(all.len() as i64),
            "sum" => whole(values.iter().sum()),
            _ if all.is_empty() => None,
            "expectation" => Some((share(values.iter().sum(), all.len()), None)),
            "probability" => {
                let met = all.iter().filter(|(_, v)| self.event.at(v)).count();
                Some((share(met as i64, all.len()), None))
            }
            "minimum" => whole(*values.iter().min()?),
            "maximum" => whole(*values.iter().max()?),
            "find" => (values.iter().all(|v| *v == values[0])).then(|| whole(values[0]))?,
            goal => {
                let sign = if goal == "minimizer" { 1 } else { -1 };
                let key = |i: &usize| {
                    let places = all[*i].0.iter().rev().copied().collect::<Vec<_>>();
                    (sign * values[*i], places)
                };
                let best = (0..all.len()).min_by_key(key)?;
                Some((values[best].to_string(), Some(all[best].1.clone())))
            }
        }
    }
}

fn share(a: i64, b: usize) -> String {
    let b = b as i64;
    let (mut g, mut r) = (b, a.rem_euclid(b));
    while r != 0 {
        (g, r) = (r, g % r);
    }
    match b / g {
        1 => (a / g).to_string(),
        d => format!("{}/{d}", a / g),
    }
}

fn limits() -> Resources {
    Resources::with_work(10_000_000)
}

/// The answer, if there is one, and the choice that comes with it.
fn asked(text: &str, names: &[String]) -> Option<(String, Option<Vec<i64>>)> {
    let found = discover_with_resources(text, limits());
    let Some(mut c) = found.certificate else {
        let reason = found.reason.unwrap();
        let open = ["empty conditioning space", "quantity varies"];
        assert!(open.contains(&reason.as_str()), "{text}: {reason}");
        return None;
    };
    // The certificate needs the work that the answer took and no unit less.
    let exact = Resources::with_work(found.work);
    assert_eq!(c.verify_with_resources(exact), Ok(true), "{text}");
    let short = Resources::with_work(found.work - 1);
    assert!(discover_with_resources(text, short).certificate.is_none());
    // Memory only saves time.
    let bare = Resources {
        table_bytes: 0,
        ..limits()
    };
    if let Some(other) = discover_with_resources(text, bare).certificate {
        assert_eq!(other.answer, c.answer, "{text}");
    }
    let answer = match &c.answer {
        Answer::Count { count } => Some((count.clone(), None)),
        Answer::Value { value } => Some((value.clone(), None)),
        Answer::Extremum { value, example, .. } => {
            let at = names.iter().map(|n| example[n].parse().unwrap());
            Some((value.clone(), Some(at.collect())))
        }
        Answer::Empty => None,
        other => panic!("{text}: {other:?}"),
    };
    c.answer = Answer::Value {
        value: "1/7919".into(),
    };
    assert_eq!(c.verify_with_resources(limits()), Ok(false), "{text}");
    answer
}

fn named(letter: &str, n: usize) -> Vec<String> {
    (0..n).map(|i| format!("{letter}{i}")).collect()
}

#[test]
fn random_questions_agree_with_a_listing_of_all_choices() {
    let mut dice = Dice(1);
    let (mut empty, mut kinds) = (0, BTreeSet::new());
    for _ in 0..600 {
        let q = Question::random(&mut dice);
        let names = named("x", q.size());
        let axes: Vec<_> = (0..q.axes.len()).collect();
        let tests: Vec<_> = q.tests.iter().map(|t| t.text(&names)).collect();
        let text = q.text(&names, &axes, &tests);
        let answer = q.answer();
        assert_eq!(asked(&text, &names), answer, "{text}");
        match answer {
            None => empty += 1,
            Some(_) => {
                kinds.insert(q.goal);
            }
        }
    }
    assert!(empty < 200 && kinds.len() == 9, "{empty} {kinds:?}");
}

#[test]
fn renaming_reordering_and_empty_conditions_change_no_answer() {
    let mut dice = Dice(2);
    for _ in 0..200 {
        let mut q = Question::random(&mut dice);
        // Another order of the unknowns changes which best choice comes first.
        q.goal = match q.goal {
            "minimizer" => "minimum",
            "maximizer" => "maximum",
            goal => goal,
        };
        let mut names = named("y", q.size());
        dice.shuffle(&mut names);
        let mut axes: Vec<_> = (0..q.axes.len()).collect();
        dice.shuffle(&mut axes);
        let mut tests: Vec<_> = q.tests.iter().map(|t| t.text(&names)).collect();
        let first = Term::Var(dice.roll(q.size())).text(&names);
        tests.push(format!("{first}*{first}>=0"));
        tests.push(format!("{first}<99 | {first}=1"));
        dice.shuffle(&mut tests);
        let text = q.text(&names, &axes, &tests);
        assert_eq!(asked(&text, &names), q.answer(), "{text}");
    }
}

/// Take as many of `n` things as possible, but no set as a whole. The
/// numbers are the greatest total alone, with one thing taken, without it and
/// where it counts twice.
fn four_ways(n: usize, sets: &[Vec<usize>], one: usize, dice: &mut Dice) -> [String; 4] {
    let mut names = named("v", n);
    dice.shuffle(&mut names);
    let sum = |s: &[usize]| s.iter().map(|&i| &*names[i]).collect::<Vec<_>>().join("+");
    let all = sum(&(0..n).collect::<Vec<_>>());
    let ask = |more: Option<u8>, goal: &str| {
        let mut rules: Vec<_> = (sets.iter())
            .map(|s| format!("{}<{}", sum(s), s.len()))
            .collect();
        rules.extend(more.map(|x| format!("{}={x}", names[one])));
        let names = named("v", n).join(",");
        let rules = rules.join(" & ");
        let text = format!("Space {names} in 0..1; where {rules}; maximum {goal}");
        let found = discover_with_resources(&text, limits());
        let mut c = found.certificate.unwrap();
        let exact = Resources::with_work(found.work);
        assert_eq!(c.verify_with_resources(exact), Ok(true));
        let short = Resources::with_work(found.work - 1);
        assert!(discover_with_resources(&text, short).certificate.is_none());
        let Answer::Value { value } = c.answer.clone() else {
            panic!("{:?}", c.answer)
        };
        c.answer = Answer::Value {
            value: (value.parse::<i64>().unwrap() + 1).to_string(),
        };
        assert_eq!(c.verify_with_resources(limits()), Ok(false));
        value
    };
    let double = format!("{all}+{}", names[one]);
    [
        ask(None, &all),
        ask(Some(1), &all),
        ask(Some(0), &all),
        ask(None, &double),
    ]
}

#[test]
fn trades_of_the_unknowns_tell_how_the_best_values_belong_together() {
    // Every thing can trade places with every other one. So some best choice
    // takes a given thing, some best choice leaves it, and a thing that
    // counts twice adds one.
    let mut dice = Dice(4);
    let mut check = |n: usize, sets: &[Vec<usize>], most: usize| {
        let one = dice.roll(n);
        let found = four_ways(n, sets, one, &mut dice);
        let most = most.to_string();
        let more = (most.parse::<usize>().unwrap() + 1).to_string();
        assert_eq!(found, [most.clone(), most.clone(), most, more]);
    };
    // Cells of a square, but no four corners of a rectangle.
    let mut corners = vec![];
    for (a, b) in (0..6).flat_map(|b| (0..b).map(move |a| (a, b))) {
        for (c, d) in (0..6).flat_map(|d| (0..d).map(move |c| (c, d))) {
            corners.push(vec![6 * a + c, 6 * a + d, 6 * b + c, 6 * b + d]);
        }
    }
    check(36, &corners, 16);
    // Pairs of eight points, but no closed loop of four pairs.
    let pair = |a: usize, b: usize| a.max(b) * (a.max(b) - 1) / 2 + a.min(b);
    let mut loops = vec![];
    for k in 0..8usize.pow(4) {
        let p = [k % 8, k / 8 % 8, k / 64 % 8, k / 512];
        if p[0] < p[1].min(p[2]).min(p[3]) && p[1] < p[3] && p[2] != p[1] && p[2] != p[3] {
            loops.push((0..4).map(|i| pair(p[i], p[(i + 1) % 4])).collect());
        }
    }
    assert_eq!(loops.len(), 210);
    check(28, &loops, 11);
}

#[test]
fn an_unknown_can_choose_the_entry() {
    let table = json!({"indices":["n"],"rules":[
        {"where":"n=0","value":1},{"where":"n>0","value":"2*P(n-1)"}]});
    let ask = |body: Value| {
        let mut body = body;
        body["version"] = json!(1);
        body["tables"] = json!({"P":table.clone()});
        let declared = Manifest::from_value(&body)?;
        let found = declared.discover_with_resources(limits())?;
        let c = found.certificate().ok_or("no answer")?;
        assert_eq!(c.verify_against(&declared, Some(limits())), Ok(true));
        Ok::<_, String>(match c.proof.answer {
            Answer::Count { count } => count,
            Answer::Value { value } => value,
            other => panic!("{other:?}"),
        })
    };
    let maps = |free: bool, holds: &dyn Fn(&[usize]) -> bool, n: usize| {
        let all = (0..n.pow(n as u32)).map(|k| {
            let f: Vec<_> = (0..n).map(|i| k / n.pow(i as u32) % n).collect();
            let distinct = f.iter().collect::<BTreeSet<_>>().len() == n;
            (free || distinct) && holds(&f)
        });
        all.filter(|h| *h).count().to_string()
    };
    let map = json!({"type":"function","from":"0..3","to":"0..3"});
    let rule = |require: &str| {
        json!({"unknowns":{"f":map},"goal":{"count":"f"},
            "constraints":[{"forall":{"i":"0..3","j":"0..3"},"require":require}]})
    };
    // Functions, also inside each other and through a calculated index.
    let twice = |f: &[usize]| (0..4).all(|i| f[f[i]] == f[i]);
    assert_eq!(ask(rule("f(f(i))=f(i)")), Ok(maps(true, &twice, 4)));
    let shift = |f: &[usize]| (0..4).all(|i| (0..4).all(|j| f[(i + f[j]) % 4] == (f[i] + j) % 4));
    let text = "f(mod(i+f(j),4))=mod(f(i)+j,4)";
    assert_eq!(ask(rule(text)), Ok(maps(true, &shift, 4)));
    let body = json!({"unknowns":{"f":{"type":"function","from":"0..4","to":"0..4",
            "sampling":"draw"}},"goal":{"count":"f"},
        "constraints":[{"forall":{"i":"0..4"},"require":"f(mod(f(i)+1,5))!=i"}]});
    let apart = |f: &[usize]| (0..5).all(|i| f[(f[i] + 1) % 5] != i);
    assert_eq!(ask(body), Ok(maps(false, &apart, 5)));
    // Matrices, tables given by rules and named expressions.
    let body = json!({"given":{"M":{"entries":[[1,2],[3,4]]}},
        "unknowns":{"x":"1..2","y":"1..2"},"goal":{"sum":"M(x,y)*x"}});
    assert_eq!(ask(body), Ok("17".into()));
    let body = json!({"unknowns":{"x":"0..5","y":"0..5"},"goal":{"sum":"P(x+y)"}});
    assert_eq!(ask(body), Ok((63 * 63).to_string()));
    let body = json!({"unknowns":{"x":"1..3"},"goal":{"sum":"g(x+1)"},
        "definitions":{"g":{"indices":{"n":"1..5"},"value":"n^2+x"}}});
    assert_eq!(ask(body), Ok((4 + 1 + 9 + 2 + 16 + 3).to_string()));
    // Every value of the index needs an entry.
    let body = json!({"unknowns":{"x":"-1..5"},"goal":{"sum":"P(x)"}});
    assert!(ask(body).unwrap_err().contains("P(-1): no rule applies"));
    let error = ask(rule("f(i+f(j))=0")).unwrap_err();
    assert!(error.contains("can leave its domain at"), "{error}");
    let body = json!({"unknowns":{"x":"real"},"goal":{"maximum":"P(x)"}});
    assert!(ask(body).is_err());
}

/// How many choices meet all the rules, with the names and the rules in
/// another order. The certificate needs the same work.
fn count(
    dice: &mut Dice,
    names: &[String],
    unknowns: &str,
    rules: &[String],
    work: usize,
) -> String {
    let (mut names, mut rules) = (names.to_vec(), rules.to_vec());
    dice.shuffle(&mut names);
    rules.push(format!("({0}<99 | {0}=1)", names[0]));
    dice.shuffle(&mut rules);
    let unknowns = unknowns.replace('#', &names.join(","));
    let text = format!("Space {unknowns}; where {}; count", rules.join(" & "));
    let found = discover_with_resources(&text, Resources::with_work(work));
    let reason = found.reason;
    let c = found.certificate.unwrap_or_else(|| panic!("{reason:?}"));
    let exact = Resources::with_work(found.work);
    assert_eq!(c.verify_with_resources(exact), Ok(true));
    match c.answer {
        Answer::Count { count } => count,
        other => panic!("{other:?}"),
    }
}

#[test]
fn labels_of_which_only_the_order_counts() {
    let mut dice = Dice(5);
    let n = 12;
    let mut p = named("p", n);
    dice.shuffle(&mut p);
    // No four things in a row whose labels are ordered as 1, 3, 2, 4.
    let mut rules = vec![];
    for (a, b) in (0..n).flat_map(|b| (0..b).map(move |a| (a, b))) {
        for (c, d) in (b + 1..n).flat_map(|d| (b + 1..d).map(move |c| (c, d))) {
            rules.push(format!(
                "({}>{} | {}>{} | {}>{})",
                p[a], p[c], p[c], p[b], p[b], p[d]
            ));
        }
    }
    let labels = "draw # from 1..12";
    assert_eq!(count(&mut dice, &p, labels, &rules, 50_000), "25431452");
    // After the least label the others only avoid 213.
    rules.push(format!("{}=1", p[0]));
    assert_eq!(count(&mut dice, &p, labels, &rules, 50_000), "58786");
    // Up and down in turns.
    let mut p = named("p", 24);
    dice.shuffle(&mut p);
    let rules: Vec<_> = (1..24)
        .map(|i| format!("{}{}{}", p[i - 1], [">", "<"][i % 2], p[i]))
        .collect();
    let found = count(&mut dice, &p, "draw # from 1..24", &rules, 50_000);
    assert_eq!(found, "15514534163557086905");
}

#[test]
fn arrays_of_different_labels() {
    let mut dice = Dice(6);
    let mut array = |n: usize, box_: Option<(usize, usize)>| {
        let mut x = named("x", n * n);
        dice.shuffle(&mut x);
        let mut rules = vec![];
        for (a, b) in (0..n * n).flat_map(|b| (0..b).map(move |a| (a, b))) {
            let (r, s, c, d) = (a / n, b / n, a % n, b % n);
            let near = box_.is_some_and(|(h, w)| r / h == s / h && c / w == d / w);
            if r == s || c == d || near {
                rules.push(format!("{}!={}", x[a], x[b]));
            }
        }
        (x, rules)
    };
    let (x, mut rules) = array(7, None);
    let (y, whole) = array(9, Some((3, 3)));
    let labels = "# in 1..7";
    assert_eq!(
        count(&mut dice, &x, labels, &rules, 100_000),
        "61479419904000"
    );
    // Two cells of a row can only be alike if some label is missing.
    let gone = rules.swap_remove(dice.roll(rules.len()));
    assert_eq!(
        count(&mut dice, &x, labels, &rules, 100_000),
        "61479419904000",
        "{gone}"
    );
    rules.push(format!("{}=3", x[dice.roll(49)]));
    rules.push(gone);
    assert_eq!(
        count(&mut dice, &x, labels, &rules, 100_000),
        "8782774272000"
    );
    let labels = "# in 1..9";
    let all = "6670903752021072936960";
    assert_eq!(count(&mut dice, &y, labels, &whole, 60_000), all);
    // What the other conditions imply is no reason for more work.
    let sum = |cells: &[usize]| {
        let names: Vec<_> = cells.iter().map(|&i| y[i].as_str()).collect();
        names.join("+")
    };
    let row: Vec<_> = (0..9).map(|i| 9 * 4 + i).collect();
    rules = whole.clone();
    rules.extend([
        whole[dice.roll(whole.len())].clone(),
        format!("{}>=6", sum(&[0, 9, 18])),
        format!("{}<=24", sum(&[10, 13, 16])),
        format!("{}=45", sum(&row)),
        format!("{}*{}>=2", y[3], y[5]),
        format!("{}<=9", y[80]),
    ]);
    assert_eq!(count(&mut dice, &y, labels, &rules, 60_000), all);
}

#[test]
fn labels_in_a_row_without_some_sums() {
    /// The same by trying one after the other.
    fn tried(n: i64, k: [i64; 3], sum: i64, row: &mut Vec<i64>) -> u64 {
        if row.len() == n as usize {
            return 1;
        }
        let mut count = 0;
        for x in (1..=n).filter(|x| !row.contains(x)).collect::<Vec<_>>() {
            let first = |i: usize| k[0] * row[i];
            let bad =
                (1..row.len()).any(|j| (0..j).any(|i| first(i) + k[1] * row[j] + k[2] * x == sum));
            if !bad {
                row.push(x);
                count += tried(n, k, sum, row);
                row.pop();
            }
        }
        count
    }
    let mut dice = Dice(7);
    for (n, k, sum) in [
        (11, [1, -1, -1], 0),
        (10, [2, 3, -4], 5),
        (11, [1, 1, 1], 18),
    ] {
        let mut v = named("v", n);
        dice.shuffle(&mut v);
        let mut rules = vec![];
        for (a, b) in (0..n).flat_map(|b| (0..b).map(move |a| (a, b))) {
            rules.push(format!("{}!={}", v[a], v[b]));
            for c in b + 1..n {
                let part = |i: usize, j: usize| format!("{}*{}", k[i], v[j]);
                rules.push(format!(
                    "{}+{}+{}!={sum}",
                    part(0, a),
                    part(1, b),
                    part(2, c)
                ));
            }
        }
        let found = count(&mut dice, &v, &format!("# in 1..{n}"), &rules, 100_000);
        assert_eq!(
            found,
            tried(n as i64, k, sum, &mut vec![]).to_string(),
            "{k:?}"
        );
    }
}
