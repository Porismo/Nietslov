//! The theorem that an answer stands for: the question, an example with the
//! best value, and the proof that no other value is better.
use super::{
    example, inner, levels, moves, pieces, points, rank, refused, value, Bounded, Goal, Part,
    Question, Side, BAD, CHECKER, LIMIT, OPTIONS, ORDERED, ROOTS, WIDTH,
};
use crate::{
    goal::{
        input::Parts,
        squares::{
            alike,
            crowd::Crowd,
            draft, example_point, fit,
            levels::{CaseBound, Sums},
            long,
            number::Field,
            polynomial::Poly,
            powers::lean as powers,
            rank::Fit,
            sign,
            steps::Step,
            wide::Wide,
            Balance, Squares, Statement, GRAIN,
        },
        Certificate, PointTable, Problem,
    },
    Result,
};
use num_traits::Signed;
use std::collections::{BTreeMap, BTreeSet};

/// A best value and its proof.
#[derive(Clone, Copy)]
pub(in crate::goal) struct Claimed<'a> {
    pub text: &'a str,
    pub value: &'a str,
    pub example: &'a BTreeMap<String, String>,
    pub points: &'a [PointTable],
    pub proof: By<'a>,
}

#[derive(Clone, Copy)]
pub(in crate::goal) enum By<'a> {
    Squares(&'a [Squares]),
    Refutation(&'a Squares),
    Powers(&'a Balance),
    Split(&'a [(usize, String)]),
    Inner(&'a [Vec<String>], &'a [Certificate]),
    Rank(&'a str),
    Levels(&'a [CaseBound]),
}

/// The same as polynomials, with all numbers in one field.
pub(super) struct Asked<'a> {
    pub problem: Problem,
    /// The unknowns that have to be whole numbers or fractions.
    pub exact: Vec<(usize, bool)>,
    pub best: Poly,
    /// The example. Inverses of divisors may be missing at its end.
    pub x: Vec<Poly>,
    pub how: How<'a>,
}

pub(super) enum How<'a> {
    Squares(Statement, &'a [Squares]),
    Refutation(Statement, &'a Squares),
    Averages(Box<Crowd>, &'a Squares),
    Powers(Statement<Wide>, &'a Balance),
    /// The last part is the square root that the numbers share.
    Pieces(Statement, Box<Parts>, Poly),
    Inner(inner::Inner<'a>),
    Rank(Box<Fit>, Poly),
    Levels(Sums),
}

/// The proof of a bound for the question that it answers.
pub(super) struct Proof {
    pub question: Question,
    pub bound: Part,
    /// Checkers that follow the common one.
    pub checkers: Vec<&'static str>,
    /// Whether it needs roots of polynomials, and small steps that reach every
    /// distance.
    pub roots: bool,
    pub limit: bool,
}

/// What a theorem says for all values of the unknowns.
struct Stated {
    /// The rows and the best value as data.
    data: String,
    given: String,
    says: String,
}

impl<'a> Claimed<'a> {
    /// The roots that proofs name come before all others, in their order. The
    /// others would else be products of these.
    fn roots(&self, field: &mut Field) -> Result<()> {
        match self.proof {
            By::Squares(proofs) => {
                for step in proofs.iter().flat_map(|p| &p.steps) {
                    if let Step::Root { number } = step {
                        let x = field.read(number)?;
                        let own = field.index(&x);
                        own.ok_or_else(|| refused("a bound with such roots"))?;
                    }
                }
            }
            By::Inner(_, bounds) => {
                for c in bounds {
                    c.claimed()?.ok_or(BAD)?.roots(field)?;
                }
            }
            By::Refutation(proof) => {
                for step in &proof.steps {
                    if let Step::Root { number } = step {
                        let x = field.read(number)?;
                        let own = field.index(&x);
                        own.ok_or_else(|| refused("a bound with such roots"))?;
                    }
                }
            }
            By::Powers(_) | By::Split(_) | By::Rank(_) | By::Levels(_) => {}
        }
        Ok(())
    }

    fn drafted(&self, left: &mut usize) -> Result<(Problem, Statement)> {
        match draft(self.text, left) {
            Ok(Some(own)) => Ok(own),
            _ => Err(refused("a bound with so many unknowns")),
        }
    }

    pub(super) fn read(self, field: &mut Field, left: &mut usize) -> Result<Asked<'a>> {
        match self.proof {
            By::Squares(proofs) => {
                if let Some(proof) = proofs.iter().find(|p| p.averages.is_some()) {
                    return points::read(self, proof, field, left);
                }
                let (problem, s) = self.drafted(left)?;
                if proofs.iter().any(|p| p.power > 0) {
                    return Err(refused("a bound with a common multiplier"));
                }
                if !s.lifted.is_empty() {
                    return Err(refused("algebraic lifting"));
                }
                let best = field.read(self.value)?;
                let hidden = proofs.first().map_or(&[][..], |p| &p.hidden);
                Ok(Asked {
                    exact: s.exact.clone(),
                    best,
                    x: example_point(&problem, self.example, hidden, field)?,
                    problem,
                    how: How::Squares(s, proofs),
                })
            }
            By::Refutation(proof) => {
                let (problem, s) = self.drafted(left)?;
                if proof.power > 0 {
                    return Err(refused("a bound with a common multiplier"));
                }
                if !s.lifted.is_empty() {
                    return Err(refused("algebraic lifting"));
                }
                Ok(Asked {
                    exact: s.exact.clone(),
                    best: field.read("1")?,
                    x: vec![],
                    problem,
                    how: How::Refutation(s, proof),
                })
            }
            By::Powers(proof) => {
                let (problem, s) = long(self.text, left)?.ok_or(BAD)?;
                let x = example_point(&problem, self.example, &proof.hidden, field)?;
                Ok(Asked {
                    exact: s.exact.clone(),
                    best: field.read(self.value)?,
                    x,
                    problem,
                    how: How::Powers(s, proof),
                })
            }
            By::Split(weights) => {
                let (problem, s) = self.drafted(left)?;
                let (parts, root) = pieces::read(&problem, self.value, weights, field, left)?;
                Ok(Asked {
                    exact: s.exact.clone(),
                    best: field.read(self.value)?,
                    x: points::values(&s.names, self.example, self.points, field, left)?,
                    problem,
                    how: How::Pieces(s, Box::new(parts), root),
                })
            }
            By::Inner(weights, bounds) => inner::read(self, (weights, bounds), field, left),
            By::Rank(cut) => {
                let (problem, own) = fit(self.text, left)?.ok_or(BAD)?;
                Ok(Asked {
                    exact: vec![],
                    best: field.read(self.value)?,
                    x: example_point(&problem, self.example, &[], field)?,
                    problem,
                    how: How::Rank(Box::new(own), field.read(cut)?),
                })
            }
            By::Levels(cases) => {
                let (problem, _, own) = alike(self.text, left)?.ok_or(BAD)?;
                if problem.vars.len() > WIDTH {
                    return Err(refused("a bound with so many unknowns"));
                }
                if !cases.is_empty() {
                    return Err(refused("a bound for alike unknowns with open cases"));
                }
                Ok(Asked {
                    exact: vec![],
                    best: field.read(self.value)?,
                    x: example_point(&problem, self.example, &[], field)?,
                    problem,
                    how: How::Levels(own.sums(left)?),
                })
            }
        }
    }
}

impl Asked<'_> {
    pub fn question(&self, field: &Field, left: &mut usize) -> Result<Question> {
        let kept = match &self.how {
            // The first proof holds the divisors.
            How::Squares(s, proofs) => s.kept(proofs.first().map_or(&[], |p| &p.divisors))?,
            How::Refutation(s, proof) => s.kept(&proof.divisors)?,
            _ => vec![],
        };
        let worth = (field, self.best.clone());
        Question::new(&self.problem, &self.exact, worth, &kept, left)
    }

    pub fn proof(&self, field: &Field, left: &mut usize) -> Result<Proof> {
        let roots = field.len() > 0;
        let new = |question, bound, checkers| Proof {
            question,
            bound,
            checkers,
            roots,
            limit: false,
        };
        let out = match &self.how {
            How::Squares(s, proofs) => {
                let own = Bounded::stated(self, s, field, left)?;
                let part = own.part(s.clone(), proofs, left)?;
                let limit = moves::turns(proofs) && !own.question.exact;
                Proof {
                    limit,
                    ..new(own.question, part, moves::checkers(proofs))
                }
            }
            How::Refutation(s, proof) => {
                let own = Bounded::stated(self, s, field, left)?;
                let part = own.refute(s.clone(), proof, left)?;
                let proofs = std::slice::from_ref(*proof);
                let limit = moves::turns(proofs) && !own.question.exact;
                Proof {
                    limit,
                    ..new(own.question, part, moves::checkers(proofs))
                }
            }
            How::Averages(crowd, proof) => {
                let question = self.question(field, left)?;
                let part = points::bound(crowd, &question, proof, left)?;
                new(question, part, vec![points::CHECKER])
            }
            How::Powers(s, balance) => {
                let question = self.question(field, left)?;
                if question.names.len() != self.x.len() || s.names.len() != self.x.len() {
                    return Err(refused("a bound with hidden unknowns"));
                }
                let large = sign(self.problem.task).is_negative();
                let own = (&mut field.clone(), self.x.clone());
                let part = powers::bound(&question, large, s.clone(), own, balance, left)?;
                new(question, part, vec![powers::CHECKER])
            }
            How::Pieces(s, parts, root) => {
                let own = Bounded::stated(self, s, field, left)?;
                let part = own.pieces(s.clone(), parts, root, left)?;
                let scale = parts.scale.map(|_| moves::SCALE);
                new(own.question, part, scale.into_iter().collect())
            }
            How::Inner(own) => own.proof(self, field, left)?,
            How::Rank(fit, cut) => {
                let question = self.question(field, left)?;
                let weights = fit.weights(field, &self.x, cut, left)?;
                let part = rank::bound(&question, fit, weights, left)?;
                new(question, part, vec![rank::CHECKER])
            }
            How::Levels(sums) => {
                let question = self.question(field, left)?;
                let part = levels::bound(&question, sums, left)?;
                new(question, part, vec![levels::CHECKER])
            }
        };
        if roots && out.question.exact {
            // Fractions do not have the roots that the theorem would assume.
            return Err(refused("a bound for fractions with roots in its proof"));
        }
        Ok(out)
    }
}

pub(in crate::goal) fn lean(claimed: Claimed, work: usize) -> Result<String> {
    let left = &mut work.saturating_mul(GRAIN);
    let mut field = Field::default();
    claimed.roots(&mut field)?;
    let mut asked = claimed.read(&mut field, left)?;
    if matches!(asked.how, How::Inner(_)) {
        // Every question in this one has to know the numbers of all others.
        let count = field.len();
        asked = claimed.read(&mut field, left)?;
        if field.len() != count {
            return Err(BAD.into());
        }
    }
    let proof = asked.proof(&field, left)?;
    if matches!(asked.how, How::Refutation(..)) {
        return proof.refutation_theorem();
    }
    let mut x = std::mem::take(&mut asked.x);
    for f in proof.question.divisors(x.len()) {
        let by = field.inverted(&value(&f, &x, left)?, left)?;
        x.push(by.ok_or(BAD)?);
    }
    if x.len() != proof.question.names.len() {
        return Err(refused("a bound with hidden unknowns"));
    }
    let shown = example(&proof.question, &x, left)?;
    proof.theorem(&shown, left)
}

impl Proof {
    fn premises(&self) -> String {
        let all = [(self.roots, ROOTS), (self.limit, LIMIT)];
        all.iter().filter(|p| p.0).map(|p| p.1).collect()
    }

    fn stated(&self) -> Result<Stated> {
        let question = &self.question;
        let mut data = format!(
            "def objective : Tree := {}\ndef best : Tree := {}\n",
            question.target.data(),
            question.best.data()
        );
        let claims = question.claims.iter().chain(&question.inverses);
        for (k, c) in claims.enumerate() {
            data += &format!("def row{k} : Tree := {}\n", c.tree.data());
        }
        let mut given = format!("({})", question.given());
        if let Some(whole) = question.integral() {
            given = format!("({whole}) → {given}");
        }
        let bounded = if question.task == Goal::Impossible {
            "False".to_string()
        } else {
            question.says(match question.task {
                Goal::Maximum => Side::Most,
                Goal::Minimum => Side::Least,
                _ => Side::Equal,
            })?
        };
        let mut says = question.listed(false);
        says.push(&bounded);
        Ok(Stated {
            says: says.join(" ∧ "),
            data,
            given,
        })
    }

    /// The bound as a theorem of its own in this namespace, and the last thing
    /// that it says for `h`. It takes the roots of the best value as premises.
    pub fn held(&self, name: &str) -> Result<(String, String)> {
        let (question, own) = (&self.question, self.stated()?);
        let numbers = &question.numbers;
        let any = if question.exact { "" } else { ORDERED };
        let whole = question.integral().map_or("", |_| " whole");
        let all = question.all();
        let text = format!(
            "namespace {name}
{}{}{}theorem holds {any}{}{} : ∀ {all} : K, {} → {} := by
    intro {all}{whole} h
{}end {name}
",
            numbers.data,
            own.data,
            self.bound.data,
            self.premises(),
            numbers.premises,
            own.given,
            own.says,
            self.bound.script
        );
        let limits = [(self.roots, " roots"), (self.limit, " archimedean")];
        let limits: String = limits.iter().filter(|p| p.0).map(|p| p.1).collect();
        let last = ".2".repeat(question.listed(false).len());
        let shown = format!(
            "({name}.holds{limits}{} {all}{whole} h){last}",
            numbers.given
        );
        Ok((text, shown))
    }

    fn refutation_theorem(&self) -> Result<String> {
        let (question, bound, own) = (&self.question, &self.bound, self.stated()?);
        let names = if question.integral().is_some() {
            "whole h"
        } else {
            "h"
        };
        let (kind, any) = if question.exact {
            ("abbrev K := Rat\n", "")
        } else {
            ("", ORDERED)
        };
        let all = question.all();
        let mut checkers = vec![];
        for c in &self.checkers {
            if !checkers.contains(c) {
                checkers.push(c);
            }
        }
        Ok(format!(
            "{CHECKER}{}{OPTIONS}{kind}{}{}{}{}theorem certified{any}{} :
    ∀ {all} : K, {} → False := by
    intro {all} {names}
{}#print axioms certified\n",
            checkers.concat(),
            question.divs,
            question.numbers.data,
            own.data,
            bound.data,
            self.premises(),
            own.given,
            bound.script
        ))
    }

    fn theorem(&self, example: &Part, left: &mut usize) -> Result<String> {
        let (question, bound, own) = (&self.question, &self.bound, self.stated()?);
        let mut every: Vec<_> = question.claims.iter().map(|c| c.text.clone()).collect();
        every.push(question.says(Side::Equal)?);
        let mut every = every.join(" ∧ ");
        let mut names = "h";
        if let Some(whole) = question.integral() {
            every = format!("({whole}) ∧ {every}");
            names = "whole h";
        }
        let (kind, any) = if question.exact {
            ("abbrev K := Rat\n", "")
        } else {
            ("", ORDERED)
        };
        let all = question.all();
        // An irrational best value is named first.
        let numbers = &question.numbers;
        let (mut value, mut first) = (String::new(), "  constructor\n".to_string());
        if !numbers.given.is_empty() {
            let (texts, shown) = numbers.facts(left)?;
            let roots = numbers.known.names.iter().map(|n| n.1.as_str());
            let roots = roots.collect::<Vec<_>>();
            value = format!("\n    ∃ {} : K, ({}) ∧", roots.join(" "), texts.join(" ∧ "));
            first = format!(
                "{}  refine ⟨{}, ⟨{}⟩, ?_, ?_⟩\n",
                numbers.script.replace("    ", "  "),
                roots.join(", "),
                shown.join(", ")
            );
        }
        // Several proofs may use one checker.
        let mut checkers = vec![];
        for c in &self.checkers {
            if !checkers.contains(c) {
                checkers.push(c);
            }
        }
        Ok(format!(
            "{CHECKER}{}{OPTIONS}{kind}{}{}{}{}{}theorem certified{any}{} :{value}
    (∃ {all} : K, {every}) ∧
    (∀ {all} : K, {} → {}) := by
{first}  · skip\n{}  · intro {all} {names}\n{}#print axioms certified\n",
            checkers.concat(),
            question.divs,
            numbers.data,
            own.data,
            example.data,
            unlike(&bound.data, &example.data),
            self.premises(),
            own.given,
            own.says,
            example.script,
            bound.script
        ))
    }
}

/// The first definitions without those of roots that the others have as well.
fn unlike(data: &str, others: &str) -> String {
    let others: BTreeSet<_> = others.split_inclusive('\n').collect();
    let new = |l: &&str| !(l.starts_with("def root") && others.contains(l));
    data.split_inclusive('\n').filter(new).collect()
}
