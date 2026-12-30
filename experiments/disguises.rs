//! The same question in other words: other names, another order, and one more
//! condition that changes nothing. Only the declaration is read. A disguise
//! that changes the answer or loses it shows a rule that looks at the wording.
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;

/// Every seed gives one fixed disguise.
pub(crate) struct Dice(u64);

impl Dice {
    pub fn new(seed: u64) -> Self {
        Self(seed ^ 0x9e37_79b9_7f4a_7c15)
    }

    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((x ^ (x >> 31)) % n as u64) as usize
    }

    fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            items.swap(i, self.below(i + 1));
        }
    }
}

const TYPES: [&str; 6] = [
    "real",
    "positive",
    "nonnegative",
    "integer",
    "natural",
    "poly",
];

const ASSUMED: &str = "assume ";

/// The parts between a sign outside all brackets.
fn cut(s: &str, by: char) -> Vec<&str> {
    let (mut out, mut from, mut depth) = (vec![], 0, 0i32);
    for (i, c) in s.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            _ if c == by && depth == 0 => {
                out.push(s[from..i].trim());
                from = i + c.len_utf8();
            }
            _ => {}
        }
    }
    out.push(s[from..].trim());
    out
}

fn letter(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// The names in a text, each with what follows it up to the next one.
fn words(s: &str) -> Vec<(&str, &str)> {
    let mut out = vec![];
    let mut rest = s;
    while !rest.is_empty() {
        let word = rest.find(|c| !letter(c)).unwrap_or(rest.len());
        let gap = rest[word..].find(letter).unwrap_or(rest.len() - word);
        out.push((&rest[..word], &rest[word..word + gap]));
        rest = &rest[word + gap..];
    }
    out
}

/// New names for old ones.
#[derive(Default)]
pub(crate) struct Names(BTreeMap<String, String>);

impl Names {
    fn fresh(own: Vec<String>, dice: &mut Dice) -> Self {
        let mut new: Vec<String> = (0..own.len()).map(|i| format!("w{i}k")).collect();
        dice.shuffle(&mut new);
        Self(own.into_iter().zip(new).collect())
    }

    fn write(&self, s: &str) -> String {
        let word = |(w, gap): (&str, &str)| match self.0.get(w) {
            Some(new) => format!("{new}{gap}"),
            None => format!("{w}{gap}"),
        };
        words(s).into_iter().map(word).collect()
    }

    /// The source of an assumed statement keeps its own name.
    fn part(&self, s: &str) -> String {
        match s.split_once(':') {
            Some((source, row)) if s.starts_with(ASSUMED) => {
                format!("{source}:{}", self.write(row))
            }
            _ => self.write(s),
        }
    }

    /// The names in every text of a value, also where they are keys.
    fn inside(&self, v: &Value) -> Value {
        match v {
            Value::String(s) => Value::String(self.write(s)),
            Value::Array(list) => list.iter().map(|x| self.inside(x)).collect(),
            Value::Object(map) => map
                .iter()
                .map(|(k, x)| (self.write(k), self.inside(x)))
                .collect::<Map<_, _>>()
                .into(),
            other => other.clone(),
        }
    }

    /// An answer in the names of the question.
    pub fn back(&self, answer: &Value) -> Value {
        let back = self.0.iter().map(|(a, b)| (b.clone(), a.clone()));
        Self(back.collect()).inside(answer)
    }
}

/// A condition that holds for every number.
fn always(name: &str, dice: &mut Dice) -> String {
    match dice.below(2) {
        0 => format!("{name}^2>=0"),
        _ => format!("({name}-1)^2>=0"),
    }
}

/// A limit with room to spare.
fn weaker(row: &str) -> Option<String> {
    let outside = |op: &str| cut(row, '=').windows(2).any(|w| w[0].ends_with(op));
    match (outside("<"), outside(">")) {
        (true, false) => Some(format!("{row}+1")),
        (false, true) => Some(format!("{row}-1")),
        _ => None,
    }
}

/// One of the conditions again, or a weaker one.
fn again(rows: &[&str], dice: &mut Dice) -> Option<String> {
    let plain = |r: &&&str| {
        !r.starts_with("let ")
            && !r.starts_with(ASSUMED)
            && !r.starts_with("forall ")
            && !r.starts_with("exists ")
    };
    let rows: Vec<_> = rows.iter().filter(plain).collect();
    if rows.is_empty() || dice.below(2) == 0 {
        return None;
    }
    let row = rows[dice.below(rows.len())];
    match dice.below(2) {
        0 => Some((*row).to_owned()),
        _ => weaker(row),
    }
}

/// `keep` leaves the order of the names, where the answer lists them.
pub(crate) fn text(question: &str, keep: bool, dice: &mut Dice) -> (String, Names) {
    if let Some(body) = question.strip_prefix("Model ") {
        return model(body, keep, dice);
    }
    if let Some(body) = question.strip_prefix("Space ") {
        return space(body, dice);
    }
    for head in ["Theory ", "Measure "] {
        if let Some(body) = question.strip_prefix(head) {
            let (text, names) = objects(body, dice);
            return (format!("{head}{text}"), names);
        }
    }
    short(question, dice)
}

fn listed(names: &str) -> impl Iterator<Item = String> + '_ {
    names.split(',').map(|n| n.trim().to_owned())
}

fn defined(part: &str) -> Option<String> {
    let (name, _) = part.strip_prefix("let ")?.split_once('=')?;
    Some(name.trim().to_owned())
}

fn model(body: &str, keep: bool, dice: &mut Dice) -> (String, Names) {
    let mut parts = cut(body, ';');
    let goal = parts.pop().unwrap_or_default();
    let declared = |p: &&str| {
        let head = p.split_once(' ').map_or("", |s| s.0);
        TYPES.contains(&head)
    };
    let (kinds, mut rows): (Vec<_>, Vec<_>) = parts.into_iter().partition(declared);
    let (mut own, mut numbers, mut lists) = (vec![], vec![], vec![]);
    for part in kinds {
        let (kind, list) = part.split_once(' ').unwrap_or_default();
        if kind == "poly" {
            own.extend(list.split_whitespace().next().map(str::to_owned));
            lists.push(part.to_owned());
        } else {
            let mut names: Vec<_> = listed(list).collect();
            numbers.extend(names.iter().cloned());
            if !keep {
                dice.shuffle(&mut names);
            }
            lists.push(format!("{kind} {}", names.join(",")));
        }
    }
    own.extend(numbers.iter().cloned());
    own.extend(rows.iter().filter_map(|r| defined(r)));
    let extra = again(&rows, dice).or_else(|| {
        let at = (!numbers.is_empty()).then(|| dice.below(numbers.len()))?;
        Some(always(&numbers[at], dice))
    });
    rows.extend(extra.as_deref());
    // A definition has to come before its use.
    if !rows.iter().any(|r| r.starts_with("let ")) {
        dice.shuffle(&mut rows);
    }
    if !keep {
        dice.shuffle(&mut lists);
    }
    let names = Names::fresh(own, dice);
    let all = lists.iter().map(String::as_str).chain(rows).chain([goal]);
    let text: Vec<_> = all.map(|p| names.part(p)).collect();
    (format!("Model {}", text.join("; ")), names)
}

fn space(body: &str, dice: &mut Dice) -> (String, Names) {
    let mut parts: Vec<String> = cut(body, ';').into_iter().map(str::to_owned).collect();
    let goal = parts.pop().unwrap_or_default();
    let (mut own, mut numbers) = (vec![], vec![]);
    for part in &parts {
        if let Some(name) = defined(part) {
            own.push(name);
        } else if !part.starts_with("where ") && !part.starts_with(ASSUMED) {
            let list = ["draw ", "pick "]
                .iter()
                .fold(part.as_str(), |p, head| p.strip_prefix(head).unwrap_or(p));
            let end = list.find(" in ").or_else(|| list.find(" from "));
            numbers.extend(listed(&list[..end.unwrap_or(0)]));
        }
    }
    own.extend(numbers.iter().cloned());
    let at = dice.below(numbers.len());
    let extra = always(&numbers[at], dice);
    match parts.iter_mut().find(|p| p.starts_with("where ")) {
        Some(row) => {
            let body = row["where ".len()..].to_owned();
            let mut rows: Vec<String> = match &cut(&body, '|')[..] {
                [_] => cut(&body, '&').into_iter().map(str::to_owned).collect(),
                _ => vec![format!("({body})")],
            };
            let own: Vec<_> = rows.iter().map(String::as_str).collect();
            let more = again(&own, dice);
            rows.push(more.unwrap_or(extra));
            dice.shuffle(&mut rows);
            *row = format!("where {}", rows.join(" & "));
        }
        None => parts.push(format!("where {extra}")),
    }
    parts.push(goal);
    let names = Names::fresh(own, dice);
    let text: Vec<_> = parts.iter().map(|p| names.part(p)).collect();
    (format!("Space {}", text.join("; ")), names)
}

/// Units and the parts of a type keep their names.
fn objects(body: &str, dice: &mut Dice) -> (String, Names) {
    let mut parts = cut(body, ';');
    let goal = parts.pop().unwrap_or_default();
    let is_object = |p: &&str| {
        p.split_once(':')
            .is_some_and(|(n, _)| n.chars().all(letter))
    };
    let last = parts.iter().rposition(is_object);
    let mut rows = parts.split_off(last.map_or(0, |i| i + 1));
    let own = parts.iter().filter(|p| is_object(p));
    let own = own.filter_map(|p| Some(p.split_once(':')?.0.to_owned()));
    let names = Names::fresh(own.collect(), dice);
    dice.shuffle(&mut rows);
    let all = parts.into_iter().chain(rows).chain([goal]);
    let text: Vec<_> = all.map(|p| names.write(p)).collect();
    (text.join("; "), names)
}

/// The short forms read each letter as a name of its own.
fn short(question: &str, dice: &mut Dice) -> (String, Names) {
    let mut own: Vec<String> = vec![];
    for (word, _) in words(question) {
        if word.len() == 1 && word.chars().all(char::is_alphabetic) {
            let word = word.to_owned();
            if !own.contains(&word) {
                own.push(word);
            }
        }
    }
    let mut new: Vec<char> = "abcghjkmnpqrsuvwyz".chars().collect();
    dice.shuffle(&mut new);
    let new = new.into_iter().map(String::from);
    let names = Names(own.into_iter().zip(new).collect());
    let mut text = question.to_owned();
    if let Some((head, tail)) = question.split_once(" given ") {
        let end = tail.find(" over the ").unwrap_or(tail.len());
        let mut rows = cut(&tail[..end], ';');
        dice.shuffle(&mut rows);
        text = format!("{head} given {}{}", rows.join("; "), &tail[end..]);
    }
    (names.write(&text), names)
}

/// The words before each `in` that binds an index.
fn bound(s: &str, own: &mut Vec<String>) {
    let list = words(s);
    for pair in list.windows(2) {
        if pair[1].0 == "in" && !pair[0].0.is_empty() {
            own.push(pair[0].0.to_owned());
        }
    }
}

fn collect(v: &Value, own: &mut Vec<String>) {
    match v {
        Value::String(s) => bound(s, own),
        Value::Array(list) => list.iter().for_each(|x| collect(x, own)),
        Value::Object(map) => {
            for (k, x) in map {
                match k.as_str() {
                    "given" | "unknowns" | "forall" | "exists" | "permute" | "tables" => {
                        own.extend(x.as_object().into_iter().flat_map(|m| m.keys().cloned()));
                    }
                    "indices" => {
                        let names = x.as_array().into_iter().flatten();
                        own.extend(names.filter_map(|n| n.as_str().map(str::to_owned)));
                    }
                    // The pattern on the left names its indices.
                    "map" => {
                        for key in x.as_object().into_iter().flat_map(|m| m.keys()) {
                            let names = words(key).into_iter().skip(1);
                            own.extend(names.filter(|w| !w.0.is_empty()).map(|w| w.0.to_owned()));
                        }
                    }
                    _ => {}
                }
                collect(x, own);
            }
        }
        _ => {}
    }
}

/// A condition on every entry of the first unknown.
fn everywhere(unknowns: &Map<String, Value>, dice: &mut Dice) -> Option<Value> {
    let (name, unknown) = unknowns.iter().next()?;
    let Some(from) = unknown.get("from") else {
        return unknown.is_string().then(|| json!(always(name, dice)));
    };
    let axes: Vec<String> = match from {
        Value::Array(list) => list
            .iter()
            .map(|a| a.as_str().map(str::to_owned))
            .collect::<Option<_>>()?,
        _ => vec![from.as_str()?.to_owned()],
    };
    let id = |i: usize| format!("z{i}z");
    let subset = |s: &str| {
        let inner = s.trim().strip_prefix("subsets(")?.strip_suffix(')')?;
        let (set, size) = inner.rsplit_once(',')?;
        Some((set.to_owned(), size.trim().parse::<usize>().ok()?))
    };
    let (axes, filter) = match axes.first().and_then(|a| subset(a)) {
        Some((set, size)) => {
            let rising: Vec<_> = (1..size)
                .map(|i| format!("{}<{}", id(i - 1), id(i)))
                .collect();
            (vec![set; size], rising.join(" & "))
        }
        None => (axes, String::new()),
    };
    let ids: Vec<_> = (0..axes.len()).map(id).collect();
    let forall: Map<_, _> = ids
        .iter()
        .cloned()
        .zip(axes.into_iter().map(Value::from))
        .collect();
    let entry = format!("{name}({})", ids.join(","));
    let mut out = json!({"forall": forall, "require": always(&entry, dice)});
    if !filter.is_empty() {
        out["where"] = filter.into();
    }
    Some(out)
}

pub(crate) fn declaration(question: &Value, dice: &mut Dice) -> (Value, Names) {
    let mut q = question.clone();
    let mut own = vec![];
    if let Some(unknowns) = q["unknowns"].as_object() {
        let extra = everywhere(unknowns, dice);
        if !q["constraints"].is_array() {
            q["constraints"] = json!([]);
        }
        let rows = q["constraints"].as_array_mut().unwrap();
        let own: Vec<_> = rows.iter().filter_map(Value::as_str).collect();
        let more = again(&own, dice).map(Value::from);
        rows.extend(more.or(extra));
        dice.shuffle(rows);
    }
    collect(&q, &mut own);
    own.sort();
    own.dedup();
    let names = Names::fresh(own, dice);
    let mut out = names.inside(&q);
    if let Some(unknowns) = out["unknowns"].as_object_mut() {
        let mut list: Vec<_> = std::mem::take(unknowns).into_iter().collect();
        dice.shuffle(&mut list);
        unknowns.extend(list);
    }
    (out, names)
}

/// An equation between shifts and derivatives has no names.
pub(crate) fn operator(question: &Value, dice: &mut Dice) -> Value {
    let mut q = question.clone();
    for key in ["operator", "given"] {
        if let Some(list) = q[key].as_array_mut() {
            dice.shuffle(list);
        }
    }
    q
}
