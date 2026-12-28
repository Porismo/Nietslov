//! A Lean proof that tables given by rules lead to a number. The file states
//! the rules, lists every entry that was worked out, and lets the kernel find
//! each of them again from entries that came before it.
use super::*;

const THEORY: &str = include_str!("../lean/Rules.lean");
/// The kernel needs about fifteen seconds for this many steps or entries.
const STEPS: usize = 1 << 19;
const ENTRIES: usize = 1 << 13;
const TEXT: usize = 1 << 21;
const LARGE: &str = "Lean table limit";
const ORDER: &str = "missing order of entries";

/// One part of a rule as it is meant, as the kernel works it out, and the
/// reason that both agree.
struct Part {
    meant: String,
    /// How tightly the meant text binds, on Lean's scale.
    level: u16,
    /// Whether the meant text shows its type.
    typed: bool,
    quick: String,
    holds: String,
}
const CALL: u16 = 1023;
const ATOM: u16 = 1024;

impl Part {
    fn new(meant: String, level: u16, quick: String, holds: String) -> Self {
        Self {
            meant,
            level,
            typed: true,
            quick,
            holds,
        }
    }
    /// The meant text at a place that binds with `level`.
    fn at(&self, level: u16) -> String {
        match self.level < level {
            true => format!("({})", self.meant),
            false => self.meant.clone(),
        }
    }
}

/// Outcomes of a total, as a list and as a step from one state to the next.
struct Outcomes {
    fold: Fold,
    list: String,
    step: String,
    holds: String,
}

/// Names in a declaration have no prime, and one letter with digits is never
/// a word of Lean or of the theory.
fn own(id: &str) -> String {
    match id[1..].bytes().all(|b| b.is_ascii_digit()) {
        true => id.into(),
        false => format!("{id}'"),
    }
}

fn exact(v: &Num) -> String {
    let q = v.clone().exact();
    let n = match q.is_negative() {
        true => format!("({})", q.numer()),
        false => q.numer().to_string(),
    };
    match q.is_integer() {
        true => format!("(.int {n})"),
        false => format!("(.frac {n} {})", q.denom()),
    }
}

fn number(v: &Num) -> Part {
    let q = v.clone().exact();
    let (meant, level, holds) = match (q.is_integer(), q.is_negative()) {
        (true, false) => (q.to_string(), ATOM, "(num_is rfl)"),
        (true, true) => (q.to_string(), 75, "(num_is rfl)"),
        _ => (
            format!("{} / {}", q.numer(), q.denom()),
            70,
            "(frac_is rfl rfl rfl)",
        ),
    };
    Part {
        typed: false,
        ..Part::new(meant, level, exact(v), holds.into())
    }
}

fn call(name: &str, quick: &str, holds: &str, args: &[&Part]) -> Part {
    let all = |f: fn(&Part) -> String| {
        let texts = args.iter().map(|a| format!(" {}", f(a)));
        texts.collect::<String>()
    };
    Part::new(
        format!("{name}{}", all(|a| a.at(ATOM))),
        CALL,
        format!("({quick}{})", all(|a| a.quick.clone())),
        format!("({holds}{})", all(|a| a.holds.clone())),
    )
}

fn entry(table: &str, args: &[Part]) -> Part {
    let all = |f: fn(&Part) -> &str| args.iter().map(f).collect::<Vec<_>>().join(", ");
    let holds = args.iter().rev().fold(".nil".to_owned(), |rest, a| {
        format!("(.cons {} {rest})", a.holds)
    });
    Part::new(
        format!("table .{table} [{}]", all(|a| &a.meant)),
        CALL,
        format!("(entry (look .{table}) [{}])", all(|a| &a.quick)),
        format!("(entry_is (fits .{table}) {holds})"),
    )
}

fn arithmetic(sign: char, a: &Part, b: &Part) -> Part {
    let (name, level) = match sign {
        '+' => ("add", 65),
        '-' => ("sub", 65),
        '*' => ("mul", 70),
        '/' => ("div", 70),
        _ => return call("rem", "vrem", "rem_is", &[a, b]),
    };
    Part {
        typed: a.typed || b.typed,
        ..Part::new(
            format!("{} {sign} {}", a.at(level), b.at(level + 1)),
            level,
            format!("({name} {} {})", a.quick, b.quick),
            format!("({name}_is {} {})", a.holds, b.holds),
        )
    }
}

fn negated(a: &Part) -> Part {
    Part {
        typed: a.typed,
        ..Part::new(
            format!("-{}", a.at(76)),
            75,
            format!("(neg {})", a.quick),
            format!("(neg_is {})", a.holds),
        )
    }
}

fn function(f: Function, args: &[Part]) -> Part {
    let (name, quick, holds) = match f {
        Function::Abs => ("abs", "vabs", "abs_is"),
        Function::Floor => ("floor", "vfloor", "floor_is"),
        Function::Ceil => ("ceil", "vceil", "ceil_is"),
        Function::Factorial => ("factorial", "vfactorial", "factorial_is"),
        Function::Choose => ("choose", "vchoose", "choose_is"),
        Function::Gcd => ("gcd", "vgcd", "gcd_is"),
        Function::Lcm => ("lcm", "vlcm", "lcm_is"),
        Function::Min | Function::Max => {
            let names = match f {
                Function::Min => ("min", "vmin", "min_is"),
                _ => ("max", "vmax", "max_is"),
            };
            let mut args = args.iter();
            let first = args.next().expect("a value");
            let copy = Part {
                meant: first.meant.clone(),
                quick: first.quick.clone(),
                holds: first.holds.clone(),
                ..*first
            };
            return args.fold(copy, |a, b| Part {
                typed: a.typed || b.typed,
                ..call(names.0, names.1, names.2, &[&a, b])
            });
        }
    };
    call(name, quick, holds, &args.iter().collect::<Vec<_>>())
}

fn compare(sign: &str, mut a: Part, mut b: Part) -> Part {
    if matches!(sign, ">" | ">=") {
        std::mem::swap(&mut a, &mut b);
    }
    if !a.typed && !b.typed {
        a.meant = format!("({} : Rat)", a.meant);
        a.level = ATOM;
    }
    let (sign, name) = match sign {
        "=" => ("=", "eq"),
        "!=" => ("≠", "ne"),
        "<=" | ">=" => ("≤", "le"),
        _ => ("<", "lt"),
    };
    let quick = match name {
        "ne" => format!("(not (eq {} {}))", a.quick, b.quick),
        "lt" => format!("(not (le {} {}))", b.quick, a.quick),
        _ => format!("({name} {} {})", a.quick, b.quick),
    };
    Part::new(
        format!("{} {sign} {}", a.at(51), b.at(51)),
        50,
        quick,
        format!("({name}_says {} {})", a.holds, b.holds),
    )
}

fn joined(all: bool, a: &Part, b: &Part) -> Part {
    let (sign, level, name) = match all {
        true => ("∧", 35, "and"),
        false => ("∨", 30, "or"),
    };
    Part::new(
        format!("{} {sign} {}", a.at(level + 1), b.at(level)),
        level,
        format!("({name} {} {})", a.quick, b.quick),
        format!("({name}_says {} {})", a.holds, b.holds),
    )
}

impl Fold {
    fn way(self) -> &'static str {
        match self {
            Fold::Sum => "adding",
            Fold::Product => "multiplying",
            Fold::Min => "(seeking least)",
            Fold::Max => "(seeking largest)",
        }
    }
}

impl Outcomes {
    fn closed(self) -> Part {
        let Self {
            fold,
            list,
            step,
            holds,
        } = self;
        let (name, quick, reason) = match fold {
            Fold::Sum => ("total", format!("({step} (.int 0))"), "total_is"),
            Fold::Product => ("product", format!("({step} (.int 1))"), "product_is"),
            Fold::Min => ("least", format!("({step} .empty).value"), "best_is"),
            Fold::Max => ("largest", format!("({step} .empty).value"), "best_is"),
        };
        Part::new(
            format!("{name} ({list})"),
            CALL,
            quick,
            format!("({reason} {holds})"),
        )
    }
}

/// Reads the steps of one rule back into its parts.
struct Writer<'a> {
    tables: &'a Tables,
    code: &'a Code,
    at: usize,
    /// The indices that are open, and how many were opened so far.
    open: Vec<String>,
    opened: usize,
}

impl<'a> Writer<'a> {
    fn new(tables: &'a Tables, code: &'a Code) -> Self {
        Self {
            tables,
            code,
            at: 0,
            open: code.names[..code.takes].iter().map(|s| own(s)).collect(),
            opened: code.takes,
        }
    }

    /// The parts up to `end`, or up to a step that belongs to a total or rule.
    fn parts(&mut self, end: usize) -> Vec<Part> {
        let mut out: Vec<Part> = vec![];
        while self.at < end {
            let last = |n: usize| out.len() - n;
            let part = match &self.code.ops[self.at] {
                Op::Number(n) => number(n),
                Op::Index(slot) => {
                    let id = self.open[*slot].clone();
                    let quick = format!("(.int {id})");
                    Part::new(id, ATOM, quick, "(num_is rfl)".into())
                }
                Op::Entry(table) => {
                    let code = &self.tables.codes[*table];
                    let args = out.split_off(last(code.takes));
                    entry(&own(&code.name), &args)
                }
                Op::Cell(grid) => {
                    let id = own(self.tables.scope.grids.get_index(*grid).unwrap().0);
                    let args = out.split_off(last(2));
                    let (meant, quick) = (format!("cell grid_{id}"), format!("vcell grid_{id}"));
                    call(&meant, &quick, "cell_is", &[&args[0], &args[1]])
                }
                Op::Apply(sign) => {
                    let args = out.split_off(last(2));
                    arithmetic(*sign, &args[0], &args[1])
                }
                Op::Power => {
                    let args = out.split_off(last(2));
                    let plain = args[1].meant.parse::<u32>();
                    match plain {
                        Ok(n) => Part {
                            typed: args[0].typed,
                            ..Part::new(
                                format!("{} ^ {n}", args[0].at(76)),
                                75,
                                format!("(powNat {} {n})", args[0].quick),
                                format!("(powNat_is {} {n})", args[0].holds),
                            )
                        },
                        Err(_) => call("power", "vpower", "power_is", &[&args[0], &args[1]]),
                    }
                }
                Op::Negate => negated(&out.pop().unwrap()),
                Op::Call(f, count) => {
                    let args = out.split_off(last(*count));
                    function(*f, &args)
                }
                Op::Compare(sign) => {
                    let (b, a) = (out.pop().unwrap(), out.pop().unwrap());
                    compare(sign, a, b)
                }
                op @ (Op::All(to) | Op::Any(to)) => {
                    let a = out.pop().unwrap();
                    self.at += 1;
                    let b = self.parts(*to).pop().unwrap();
                    out.push(joined(matches!(op, Op::All(_)), &a, &b));
                    continue;
                }
                Op::Start(_) => {
                    self.at += 1;
                    let total = self.outcomes();
                    // Leave out the step that closes the total.
                    self.at += 1;
                    out.push(total.closed());
                    continue;
                }
                _ => break,
            };
            out.push(part);
            self.at += 1;
        }
        out
    }

    fn outcomes(&mut self) -> Outcomes {
        let code = self.code;
        let mut parts = self.parts(code.ops.len());
        let op = &code.ops[self.at];
        self.at += 1;
        match op {
            Op::Open(slot, among, exit) => {
                let id = own(&code.names[self.opened]);
                self.opened += 1;
                self.open.truncate(*slot);
                self.open.push(id.clone());
                let inner = self.outcomes();
                self.at = *exit;
                let (way, list, step, holds) =
                    (inner.fold.way(), inner.list, inner.step, inner.holds);
                let (list, step, holds) = match among {
                    Some(xs) => (
                        format!("(cast {xs:?}).flatMap fun {id} => {list}"),
                        format!("(among {way} {xs:?} fun {id} => {step})"),
                        format!("(among_step (fun {id} => {holds}) {xs:?})"),
                    ),
                    None => {
                        let (b, a) = (parts.pop().unwrap(), parts.pop().unwrap());
                        let range = format!("upto {} {}", a.at(ATOM), b.at(ATOM));
                        (
                            format!("({range}).flatMap fun {id} => {list}"),
                            format!("(over {way} {} {} fun {id} => {step})", a.quick, b.quick),
                            format!("(over_step {} {} fun {id} => {holds})", a.holds, b.holds),
                        )
                    }
                };
                Outcomes {
                    fold: inner.fold,
                    list,
                    step,
                    holds,
                }
            }
            Op::Unless(to) => {
                let c = parts.pop().unwrap();
                let inner = self.outcomes();
                self.at = *to;
                Outcomes {
                    fold: inner.fold,
                    list: format!("if {} then {} else []", c.meant, inner.list),
                    step: format!("(when {} {} {})", inner.fold.way(), c.quick, inner.step),
                    holds: format!("(when_step {} {})", c.holds, inner.holds),
                }
            }
            Op::Fold(fold) => {
                let v = parts.pop().unwrap();
                let name = match fold {
                    Fold::Sum => "plus",
                    Fold::Product => "times",
                    Fold::Min => "lower",
                    Fold::Max => "higher",
                };
                Outcomes {
                    fold: *fold,
                    list: format!("[{}]", v.meant),
                    step: format!("({name} {})", v.quick),
                    holds: format!("({name}_step {})", v.holds),
                }
            }
            _ => unreachable!("a total has an index and a value"),
        }
    }

    /// All rules in one part. The first one that applies gives the value.
    fn rules(&mut self) -> Part {
        let code = self.code;
        let end = code.ops.len();
        let mut arms = vec![];
        let mut last = loop {
            let mut parts = self.parts(end);
            match code.ops[self.at] {
                Op::Unless(next) => {
                    let c = parts.pop().unwrap();
                    self.at += 1;
                    arms.push((c, self.parts(end).pop().unwrap()));
                    self.at = next;
                }
                Op::Return => break parts.pop().unwrap(),
                // Without a rule nothing is said about the entry.
                _ => {
                    let ids = self.open[..code.takes].join(", ");
                    let meant = format!("table .{} [{ids}]", own(&code.name));
                    break Part::new(meant, CALL, ".bad".into(), "unknown_is".into());
                }
            }
        };
        for (c, v) in arms.into_iter().rev() {
            last = Part::new(
                format!("if {} then {}\n  else {}", c.meant, v.meant, last.meant),
                0,
                format!("(iff {} {}\n    {})", c.quick, v.quick, last.quick),
                format!("(iff_is {} {}\n    {})", c.holds, v.holds, last.holds),
            );
        }
        last
    }
}

/// Entries in the order of their keys, as a balanced tree for each index.
fn tree(entries: &[(&[i64], String)], depth: usize) -> String {
    let Some((first, leaf)) = entries.first() else {
        return ".none".into();
    };
    if depth == first.len() {
        return leaf.clone();
    }
    let k = entries[entries.len() / 2].0[depth];
    let a = entries.partition_point(|e| e.0[depth] < k);
    let b = entries.partition_point(|e| e.0[depth] <= k);
    format!(
        "(.node {} ({k}) {}\n{})",
        tree(&entries[..a], depth),
        tree(&entries[a..b], depth + 1),
        tree(&entries[b..], depth)
    )
}

impl Tables {
    /// The proof in Lean that every table that follows the rules gives this
    /// value to an expression. `None`: it does not only use the tables.
    pub(in super::super) fn lean(&self, text: &str, value: &str) -> Result<Option<String>> {
        let mut r = Reader::new(&self.scope, vec![]);
        let (Ok(()), Ok(value)) = (r.read(text, Kind::Number), value.parse::<Q>()) else {
            return Ok(None);
        };
        r.ops.push(Op::Return);
        let goal = Writer::new(self, &r.code("goal".into(), 0)).rules();
        let (mut out, works, levels) = self.stated()?;
        let value = number(&value.into());
        out += &format!(
            "\ndef goal (table : Name → List Rat → Rat) : Rat :=\n  {}\n\
             noncomputable def quick_goal (look : Name → List Int → V) : V :=\n  {}\n\
             theorem holds_goal {{table : Name → List Rat → Rat}} {{look : Name → List Int → V}} \
             (fits : Fits table look) :\n    Is (goal table) (quick_goal look) :=\n  {}\n\n\
             end Nietslov.Rules.Declared\n\nopen Nietslov.Rules Nietslov.Rules.Declared in\n\
             /-- Some table follows the rules, and each one that does gives the goal this value. -/\n\
             theorem certified : (∃ table, Follows rule known table) ∧\n    \
             ∀ table, Follows rule known table → goal table = {} :=\n  \
             certify (fun _ _ fits => holds fits) (fun\n{works}  ) (fun _ _ fits => holds_goal fits) {levels} {}\n    \
             (by decide +kernel)\n#print axioms certified\n",
            goal.meant, goal.quick, goal.holds, value.meant, value.quick
        );
        within(out).map(Some)
    }

    /// The same for the entries that a question uses. `question` proves the
    /// question with these numbers.
    pub(in super::super) fn lean_with(&self, question: &str) -> Result<String> {
        let (mut out, works, levels) = self.stated()?;
        let order = self.order.as_ref().ok_or(ORDER)?;
        let mut used = order.asked.iter().collect::<Vec<_>>();
        used.sort();
        used.dedup();
        let used = used.into_iter().map(|(table, key)| {
            let v = self.memo[*table][key].as_ref().ok_or(ORDER)?;
            let id = own(&self.codes[*table].name);
            Ok(format!("(.{id}, {key:?}, {})", exact(v)))
        });
        out += &format!(
            "\n/-- The entries in the question below, with their values. -/\n\
             def used : List (Name × List Int × V) := [\n  {}]\n\n\
             end Nietslov.Rules.Declared\n\nopen Nietslov.Rules Nietslov.Rules.Declared in\n\
             /-- Some table follows the rules, and each one that does has these entries. -/\n\
             theorem entries : (∃ table, Follows rule known table) ∧\n    \
             ∀ table, Follows rule known table → Uses used table :=\n  \
             certify_used (fun _ _ fits => holds fits) (fun\n{works}  ) {levels} (by decide +kernel)\n\n",
            used.collect::<Result<Vec<_>>>()?.join(",\n  ")
        );
        let (theorem, axioms) = ("theorem certified", "#print axioms certified\n");
        // Imports stand before all else.
        let lines = question.split_inclusive('\n');
        let imports = lines.take_while(|l| l.starts_with("import "));
        let (imports, body) = question.split_at(imports.map(str::len).sum());
        let body = body
            .strip_suffix(axioms)
            .filter(|s| s.matches(theorem).count() == 1)
            .ok_or("this question with tables given by rules has no Lean export")?;
        out += &body.replace(theorem, "theorem question");
        out +=
            "\ntheorem certified : type_of% @entries ∧ type_of% @question := ⟨entries, question⟩\n";
        within(imports.replace("import Std\n", "") + &out + axioms)
    }

    /// The rules and the entries, the proof for each table, and their levels.
    fn stated(&self) -> Result<(String, String, usize)> {
        let order = &self.order.as_ref().ok_or(ORDER)?.done;
        if self.used().0 > STEPS || order.len() > ENTRIES {
            return Err(LARGE.into());
        }
        let names = self.codes.iter().map(|c| own(&c.name)).collect::<Vec<_>>();
        let mut out = format!(
            "import Std\n\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 100000\n\
             set_option linter.unusedVariables false\n\n\
             {THEORY}\nnamespace Nietslov.Rules.Declared\n\n"
        );
        for (id, rows) in &self.scope.grids {
            let rows = rows.iter().map(|r| {
                let r = r.iter().map(exact).collect::<Vec<_>>();
                format!("[{}]", r.join(", "))
            });
            let rows = rows.collect::<Vec<_>>().join(", ");
            out += &format!("def grid_{} : List (List V) := [{rows}]\n", own(id));
        }
        out += &format!(
            "/-- The tables. -/\ninductive Name where\n  | {}\n\n",
            names.join("\n  | ")
        );
        let mut found = vec![vec![]; self.codes.len()];
        for (level, (table, key)) in order.iter().enumerate() {
            let v = self.memo[*table][key].as_ref().ok_or(ORDER)?;
            found[*table].push((&key[..], format!("(.entry {level} {})", exact(v))));
        }
        let (mut meant, mut quick, mut holds) = (String::new(), String::new(), String::new());
        let (mut known, mut works) = (String::new(), String::new());
        for ((code, id), entries) in self.codes.iter().zip(&names).zip(&mut found) {
            let part = Writer::new(self, code).rules();
            let ids = code.names[..code.takes].iter().map(|s| own(s));
            let ids = ids.collect::<Vec<_>>();
            let of = |t: &str| match ids.is_empty() {
                true => String::new(),
                false => format!(" ({} : {t})", ids.join(" ")),
            };
            let (args, key) = (ids.join(" "), ids.join(", "));
            out += &format!(
                "/-- The rules of `{}`. The first one that applies gives the entry. -/\n\
                 def rule_{id} (table : Name → List Rat → Rat){} : Rat :=\n  {}\n",
                code.name,
                of("Rat"),
                part.meant
            );
            out += &format!(
                "noncomputable def quick_{id} (look : Name → List Int → V){} : V :=\n  {}\n",
                of("Int"),
                part.quick
            );
            out += &format!(
                "theorem holds_{id} {{table : Name → List Rat → Rat}} {{look : Name → List Int → V}}\n    \
                 (fits : Fits table look){} : Is (rule_{id} table {args}) (quick_{id} look {args}) :=\n  {}\n\n",
                of("Int"),
                part.holds
            );
            meant += &format!("  | .{id}, [{key}] => rule_{id} table {args}\n");
            quick += &format!("  | .{id}, [{key}] => quick_{id} look {args}\n");
            // A key of another length belongs to no table.
            for n in 0..code.takes {
                let blank = vec!["_"; n].join(", ");
                holds += &format!("  | .{id}, [{blank}] => unknown_is\n");
            }
            let more = "_ :: ".repeat(code.takes + 1);
            holds += &format!(
                "  | .{id}, [{key}] => holds_{id} fits {args}\n  | .{id}, {more}_ => unknown_is\n"
            );
            entries.sort();
            out += &format!(
                "noncomputable def known_{id} : Tree := {}\n",
                tree(entries, 0)
            );
            known += &format!("  | .{id} => known_{id}\n");
            works += &format!("  | .{id} => works_{id}\n");
        }
        out += &format!(
            "\ndef rule (table : Name → List Rat → Rat) : Name → List Rat → Rat\n{meant}  \
             | name, key => table name key\n\
             noncomputable def quick (look : Name → List Int → V) : Name → List Int → V\n{quick}  \
             | _, _ => .bad\n\
             theorem holds {{table : Name → List Rat → Rat}} {{look : Name → List Int → V}} (fits : Fits table look) :\n    \
             ∀ name key, Is (rule table name (cast key)) (quick look name key)\n{holds}\n\
             /-- The entries that the goal leads to. The rules matter nowhere else. -/\n\
             noncomputable def known : Name → Tree\n{known}"
        );
        for id in &names {
            out += &format!(
                "theorem works_{id} : works quick known .{id} = true := by decide +kernel\n"
            );
        }
        Ok((out, works, order.len()))
    }
}

fn within(text: String) -> Result<String> {
    match text.len() > TEXT {
        true => Err(LARGE.into()),
        false => Ok(text),
    }
}
