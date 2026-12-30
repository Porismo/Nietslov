//! The general rules of the search. Each one has a name, so a caller can see
//! which ones a search asked and can ask again without some of them.
use serde::{de::Error, Deserialize, Deserializer, Serialize, Serializer};
use std::{
    cell::RefCell,
    sync::{
        atomic::{AtomicU64, Ordering::Relaxed},
        Arc,
    },
};

macro_rules! rules {
    ($($id:ident $name:literal $about:literal;)*) => {
        /// One general rule of the search.
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        #[non_exhaustive]
        pub enum Rule {
            $(#[doc = $about] $id,)*
        }
        /// Every rule with its name and what it does.
        pub const RULES: &[(Rule, &str, &str)] = &[$((Rule::$id, $name, $about),)*];
    };
}

rules! {
    Squares "squares" "Write the distance from the best value as a sum of squares times given rows.";
    Rows "rows" "Add given rows up to the answer.";
    FewValues "few-values" "In a sum over alike unknowns, try points with few different values.";
    Rank "rank" "Read a distance between matrices from the singular values.";
    Crowd "crowd" "Bound a sum over alike elements by the average over typical ones.";
    Split "split" "Bound a sum part by part, with multipliers for the rows that join the parts.";
    Powers "powers" "Balance a sum of powers against the powers in its rows.";
    Inner "inner" "Ask about one inner expression first, then about the rest.";
    Relaxation "relaxation" "Prove a bound for all real numbers, and reach it with whole ones or fractions.";
    TurningPoint "turning-point" "Compare the values where every derivative is zero.";
    Sublevel "sublevel" "Bound the best value over whole numbers more and more loosely until a point meets the bound.";
    Join "join" "List whole solutions row by row, and join rows by the unknowns they share.";
    OtherRoot "other-root" "Step from one whole solution to the next by the other root of one unknown.";
    FractionSums "fraction-sums" "Take the terms of a sum of fractions that reach the average, then ask about the others.";
    Relations "relations" "Divide by factors that are never zero before anything is eliminated.";
    RealRoots "real-roots" "Cut the line at the real roots of all conditions on one unknown.";
    Cofinite "cofinite" "Solve every row for an unknown of its own, and list the values where that fails.";
    PowerSums "power-sums" "Recover a set of numbers from its first power sums.";
    Composition "composition" "Ask about the parts of an expression, then combine the answers.";
    Residues "residues" "Look for a number whose remainders leave no whole solution.";
    Memory "memory" "Remember what is known about a part of a finite question, whatever its labels are.";
    Prices "prices" "Put a price on every condition to see what a choice costs at least.";
    Raise "raise" "Raise the allowed cost little by little.";
    Share "share" "Let some unknowns spend at most the average share.";
    Line "line" "Settle finite unknowns in one order and join equal states on the way.";
    Ranks "ranks" "Keep only the order of the labels that are left.";
    Blocks "blocks" "Count arrangements of different labels block by block.";
    Matching "matching" "Drop labels that fit no complete assignment.";
    Twins "twins" "Try only one of several unknowns that can trade places.";
    Gather "gather" "Sum out an unknown that only one condition speaks of.";
    ShortRows "short-rows" "Combine equations over lists until each has few unknowns.";
    Halves "halves" "List the sums of both halves of an equation and let them meet.";
    Spare "spare" "Set aside conditions that others imply.";
    Volume "volume" "Choose a determinant row by row, within the volume that is still possible.";
    Products "products" "Take a sum over choices apart into products, and give each factor to its own unknown.";
    Repeat "repeat" "Cut a long range into pieces that repeat themselves.";
    Cases "cases" "Take an unknown divisor of a long range value by value.";
    Factors "factors" "Split a polynomial modulo a prime, lift the pieces and put them together again.";
    Refutation "refutation" "Show that no real point meets all rows by a sum of squares equal to minus one.";
    Lift "lift" "Replace square roots, absolute values, extrema, and pure trigonometric or exponential terms with polynomial relations.";
    Grobner "grobner" "Compute a graded reverse lexicographic Gröbner basis with cofactors and rational univariate representation.";
    IntegerProgram "integer-program" "Solve an unbounded mixed-integer linear system with exact dual, cutting-plane, and branch-and-bound certificates.";
    BinaryQuadratic "binary-quadratic" "Decide a binary quadratic integer equation by the continued fraction of its discriminant.";
    LocalObstruction "local-obstruction" "Refute an integer polynomial system by prime-power Hensel lifting or quadratic-reciprocity factor obstructions.";
    CellProjection "cell-projection" "Eliminate a real quantifier by exact two-dimensional cylindrical algebraic decomposition.";
    Telescoping "telescoping" "Find an exact hypergeometric antidifference or C-finite linear recurrence closed form.";
}

/// A set of rules, written as a list of names.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Rules(u64);

impl Rules {
    pub const NONE: Self = Self(0);

    pub const fn with(self, rule: Rule) -> Self {
        Self(self.0 | 1 << rule as u64)
    }

    pub fn contains(self, rule: Rule) -> bool {
        self.0 >> rule as u64 & 1 == 1
    }

    pub fn is_empty(&self) -> bool {
        self.0 == 0
    }

    pub fn names(self) -> impl Iterator<Item = &'static str> {
        let own = RULES.iter().filter(move |r| self.contains(r.0));
        own.map(|r| r.1)
    }
}

impl Serialize for Rules {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_seq(self.names())
    }
}

impl<'de> Deserialize<'de> for Rules {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let names = Vec::<String>::deserialize(d)?;
        names.iter().try_fold(Self::NONE, |all, name| {
            let rule = RULES.iter().find(|r| r.1 == name);
            let rule = rule.ok_or_else(|| D::Error::custom(format!("unknown rule {name}")))?;
            Ok(all.with(rule.0))
        })
    }
}

/// The rules that one search may not use, and those that it asked.
#[derive(Debug, Default)]
struct Search {
    off: Rules,
    asked: AtomicU64,
}

thread_local! {
    static SEARCH: RefCell<Option<Arc<Search>>> = const { RefCell::new(None) };
}

/// Whether this search may use a rule. From then on it counts as asked.
pub(crate) fn may(rule: Rule) -> bool {
    SEARCH.with_borrow(|s| {
        let Some(s) = s else { return true };
        if s.off.contains(rule) {
            return false;
        }
        let one = Rules::NONE.with(rule).0;
        if s.asked.load(Relaxed) & one == 0 {
            s.asked.fetch_or(one, Relaxed);
        }
        true
    })
}

/// The search of this thread, for the threads that help it.
#[derive(Clone, Default)]
pub(crate) struct Helper(Option<Arc<Search>>);

pub(crate) fn helper() -> Helper {
    Helper(SEARCH.with_borrow(Clone::clone))
}

impl Helper {
    pub(crate) fn run<T>(self, work: impl FnOnce() -> T) -> T {
        let _here = Here(SEARCH.replace(self.0));
        work()
    }
}

struct Here(Option<Arc<Search>>);

impl Drop for Here {
    fn drop(&mut self) {
        SEARCH.set(self.0.take());
    }
}

/// Search without some rules. Returns the rules that it asked as well.
pub(crate) fn search<T>(without: Rules, work: impl FnOnce() -> T) -> (T, Rules) {
    let own = Arc::new(Search {
        off: without,
        ..Search::default()
    });
    let out = Helper(Some(own.clone())).run(work);
    (out, Rules(own.asked.load(Relaxed)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_are_different_and_fit_the_set() {
        assert!(RULES.len() <= 64);
        for (k, r) in RULES.iter().enumerate() {
            assert_eq!(r.0 as usize, k);
            assert!(RULES[..k].iter().all(|o| o.1 != r.1), "{}", r.1);
            assert!(r.2.ends_with('.'), "{}", r.1);
        }
    }

    #[test]
    fn a_search_reports_what_it_asked() {
        let off = Rules::NONE.with(Rule::Split);
        let (seen, asked) = search(off, || {
            let helper = helper();
            let own = may(Rule::Squares) && !may(Rule::Split);
            let other =
                std::thread::spawn(move || helper.run(|| (may(Rule::Rank), may(Rule::Split))));
            (own, other.join().unwrap())
        });
        assert_eq!(seen, (true, (true, false)));
        assert_eq!(asked.names().collect::<Vec<_>>(), ["squares", "rank"]);
        assert!(may(Rule::Split));
        let text = serde_json::to_string(&asked).unwrap();
        assert_eq!(serde_json::from_str::<Rules>(&text).unwrap(), asked);
        assert!(serde_json::from_str::<Rules>(r#"["luck"]"#).is_err());
    }
}
