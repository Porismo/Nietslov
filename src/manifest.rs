//! A versioned problem statement. Only the engine introduces coordinates,
//! expands binders and chooses a search. Both transports use this compiler.
use crate::{goal, Result};
use indexmap::IndexMap;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use serde_json::Value;

#[path = "manifest_compile.rs"]
mod compile;
pub const SCHEMA: &str = "nietslov/manifest/v1";
const MAX_BYTES: usize = 2_097_152;
type Names<T> = IndexMap<String, T>;

// Enumerate permutations of a small number of columns or vertices.
fn permutations(n: usize, mut visit: impl FnMut(&[usize])) {
    fn walk(p: &mut [usize], i: usize, visit: &mut impl FnMut(&[usize])) {
        if i == p.len() {
            visit(p);
            return;
        }
        for j in i..p.len() {
            p.swap(i, j);
            walk(p, i + 1, visit);
            p.swap(i, j);
        }
    }
    walk(&mut (0..n).collect::<Vec<_>>(), 0, &mut visit);
}

// Iterate increasing k-tuples without expanding any powerset.
fn subsets(n: usize, k: usize, mut visit: impl FnMut(&[usize]) -> Option<()>) -> Option<()> {
    if k == 0 || k > n {
        return None;
    }
    let mut set = (0..k).collect::<Vec<_>>();
    loop {
        visit(&set)?;
        let Some(i) = (0..k).rev().find(|&i| set[i] < n - k + i) else {
            return Some(());
        };
        set[i] += 1;
        for j in i + 1..k {
            set[j] = set[j - 1] + 1;
        }
    }
}

/// A complete formal problem supplied by the caller.
pub type Manifest = Declaration;

#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Declaration {
    #[schemars(range(min = 1, max = 1))]
    pub version: u8,
    #[serde(default, skip_serializing_if = "IndexMap::is_empty")]
    pub given: Names<Given>,
    #[serde(default, skip_serializing_if = "IndexMap::is_empty")]
    pub unknowns: Names<Unknown>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub constraints: Vec<Constraint>,
    #[serde(default, skip_serializing_if = "IndexMap::is_empty")]
    pub definitions: Names<Definition>,
    #[serde(default, skip_serializing_if = "IndexMap::is_empty")]
    pub tables: Names<Table>,
    /// Count choices once if these changes turn them into each other.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub alike: Vec<Change>,
    /// Statements taken as true without proof, such as published theorems,
    /// each with its source as the name. They work like constraints, and the
    /// answer and its certificate list them.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub assume: Vec<goal::Assumption>,
    pub goal: Goal,
}

/// A change of the unknowns that does not make a different choice. Every
/// combination of changes counts, in any order.
#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Change {
    /// Names for arrangements of finite domains, such as p: 1..4. Every
    /// arrangement is a change.
    #[serde(default, skip_serializing_if = "IndexMap::is_empty")]
    pub permute: Names<String>,
    /// New coordinates from old ones, for all indices: "x(i,j)": "x(p(i),p(j))"
    /// renames labels, "x(i)": "p(x(i))" renames values.
    pub map: Names<String>,
}

/// Exact numbers given by rules, such as a recursion with its first values.
/// An entry is worked out when it is needed. It can use other entries of any
/// table, but never itself.
#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Table {
    pub indices: Vec<String>,
    /// The first rule whose condition holds gives the entry.
    pub rules: Vec<Rule>,
}

/// A value for the indices that satisfy the condition. Both can use the
/// indices, given numbers and matrices, entries, + - * / % ^, abs, floor, ceil,
/// factorial, choose, gcd, lcm, mod, min, max and totals over whole-number
/// ranges such as sum(k in 0..n-1 where k%2=0: T(k)). A product stops at a
/// factor 0.
#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Rule {
    #[serde(default, rename = "where", skip_serializing_if = "Option::is_none")]
    pub filter: Option<String>,
    pub value: Entry,
}

/// A named expression, possibly indexed over a finite domain. It
/// introduces no unknowns, equations or independent choices.
#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Definition {
    #[serde(default, skip_serializing_if = "IndexMap::is_empty")]
    pub indices: Names<String>,
    #[serde(default, rename = "where", skip_serializing_if = "Option::is_none")]
    pub filter: Option<String>,
    pub value: String,
}

#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(untagged, deny_unknown_fields)]
pub enum Entry {
    Integer(i64),
    Symbol(String),
}

#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(untagged, deny_unknown_fields)]
pub enum Given {
    Matrix { entries: Vec<Vec<Entry>> },
    Map { parameter: String, formula: String },
    Integer(i64),
    Exact(String),
    Values(Vec<i64>),
}

#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(untagged)]
pub enum Domain {
    Named(String),
    Values(Vec<i64>),
    /// Finite values paired with positive exact rational weights.
    Weighted {
        values: Vec<i64>,
        weights: Vec<Entry>,
    },
    Random(Law),
}

/// How an independent random unknown is spread. Each coordinate of an indexed
/// unknown is independent too. Average a polynomial with the goal expectation
/// or with expectation(...) in evaluate.
#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(rename_all = "lowercase", deny_unknown_fields)]
pub enum Law {
    Normal {
        mean: Entry,
        variance: Entry,
    },
    /// Evenly spread between two endpoints.
    Uniform([Entry; 2]),
    /// A table with one index k. Its entries are the averages of x^k.
    Moments(String),
    /// Exact rational values paired with positive rational weights.
    Discrete(Vec<[Entry; 2]>),
}

#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(untagged)]
pub enum Axes {
    One(String),
    Several(Vec<String>),
}

#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(rename_all = "lowercase")]
pub enum Sampling {
    Draw,
    Pick,
}

#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(rename_all = "lowercase")]
pub enum Field {
    Real,
    Rational,
}

#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Sequence {
    pub domain: String,
    pub initial: Vec<i64>,
    pub index: String,
    pub rule: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub through: Option<usize>,
}

#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(tag = "type", rename_all = "lowercase", deny_unknown_fields)]
pub enum Object {
    Sequence(Sequence),
    Series {
        variable: String,
    },
    Matrix {
        rows: usize,
        columns: usize,
        domain: Domain,
        #[serde(default)]
        symmetric: bool,
    },
    Vectors {
        count: usize,
        dimension: usize,
    },
    Polynomial {
        field: Field,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        degree: Option<u8>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        max_degree: Option<u8>,
    },
    Function {
        from: Axes,
        to: Domain,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        sampling: Option<Sampling>,
    },
    /// A finite-state discrete-time Markov chain with exact rational row-stochastic
    /// transition probabilities.
    Markov {
        states: Vec<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        transitions: Option<Vec<Vec<Entry>>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        matrix: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        start: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        rewards: Option<Vec<Entry>>,
    },
}

#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(untagged)]
pub enum Unknown {
    Scalar(Domain),
    Object(Object),
}

#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(untagged, deny_unknown_fields)]
pub enum Constraint {
    Formula(String),
    Each {
        forall: Names<String>,
        #[serde(default, rename = "where", skip_serializing_if = "Option::is_none")]
        filter: Option<String>,
        require: String,
    },
    Exists {
        exists: Names<String>,
        #[serde(default, rename = "where", skip_serializing_if = "Option::is_none")]
        filter: Option<String>,
        require: String,
    },
}

#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema, PartialEq)]
#[serde(rename_all = "lowercase")]
pub enum Goal {
    Evaluate(String),
    Find(String),
    /// All attained values, or a cofinite image with sorted exclusions
    /// for independent linear auxiliary equations over a coordinate.
    /// Rational witness width depends on degree. Image equations can reuse closed exact
    /// expressions, including named definitions with no unknowns.
    /// With one rational coordinate, include an equation and optional
    /// polynomial comparisons (<, <=, >, >=, !=) before mapping its finite roots.
    Image(String),
    Solve(String),
    /// Ask whether the constraints have no satisfying assignment.
    Impossible(#[schemars(extend("const" = true))] bool),
    Minimum(String),
    /// An attaining assignment, or empty for a proved infeasible finite space.
    Minimizer(String),
    /// An attaining assignment, or empty for a proved infeasible finite space.
    Maximizer(String),
    Maximum(String),
    /// Greatest lower bound over a real domain (attained or unattained).
    Infimum(String),
    /// Least upper bound over a real domain (attained or unattained).
    Supremum(String),
    Count(String),
    Sum(String),
    Expectation(String),
    Probability(String),
}

/// One original coordinate and the symbol used for it by the compiler.
#[derive(Clone, Debug, Serialize)]
pub struct Coordinate {
    pub object: String,
    pub indices: Vec<i64>,
    pub symbol: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct Compilation {
    pub compiled: String,
    pub coordinates: Vec<Coordinate>,
}

/// The compiled problem remains visible even when discovery stops early.
pub struct Discovery {
    pub compiled: String,
    pub result: goal::Discovery,
    manifest: Manifest,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub schema: String,
    pub manifest: Manifest,
    pub proof: goal::Certificate,
}

pub fn schema() -> Value {
    serde_json::json!(schemars::schema_for!(Manifest))
}

impl Manifest {
    /// Accept a single data document. Resolve no files, tags or includes.
    pub fn parse(text: &str) -> Result<Self> {
        if text.len() > MAX_BYTES {
            return Err("manifest input limit".into());
        }
        let value: serde_yaml_ng::Value =
            serde_yaml_ng::from_str(text).map_err(|e| e.to_string())?;
        if !value.is_mapping() {
            return Err("expected a manifest mapping".into());
        }
        fn keys(data: &serde_yaml_ng::Value) -> bool {
            use serde_yaml_ng::Value::*;
            match data {
                Tagged(_) => false,
                Mapping(m) => m.iter().all(|(k, v)| k.is_string() && keys(v)),
                Sequence(s) => s.iter().all(keys),
                _ => true,
            }
        }
        if !keys(&value) {
            return Err("expected plain data with string keys".into());
        }
        Self::from_value(&serde_json::to_value(value).map_err(|e| e.to_string())?)
    }

    pub fn from_value(value: &Value) -> Result<Self> {
        if let Some(text) = value.as_str() {
            return Self::parse(text);
        }
        fn plain(v: &Value, depth: usize) -> bool {
            depth < 32
                && match v {
                    Value::Null => false,
                    Value::Object(o) => o.values().all(|v| plain(v, depth + 1)),
                    Value::Array(a) => a.iter().all(|v| plain(v, depth + 1)),
                    _ => true,
                }
        }
        if !plain(value, 0)
            || serde_json::to_vec(value).map_err(|e| e.to_string())?.len() > MAX_BYTES
        {
            return Err("expected bounded manifest data without nulls".into());
        }
        if value["version"] != 1 {
            return Err("expected manifest version 1".into());
        }
        Self::deserialize(value).map_err(|e| e.to_string())
    }

    /// Validate and lower the declaration without running search.
    pub fn compile(&self) -> Result<String> {
        Ok(self.lower(None, COMPILING)?.0)
    }

    /// Collect coordinate provenance only when requested by the caller.
    pub fn inspect(&self) -> Result<Compilation> {
        self.inspect_with_resources(COMPILING)
    }

    /// Entries of tables given by rules are worked out within the limits.
    pub fn inspect_with_resources(&self, limits: goal::Resources) -> Result<Compilation> {
        let mut coordinates = vec![];
        let (compiled, _) = self.lower(Some(&mut coordinates), limits)?;
        Ok(Compilation {
            compiled,
            coordinates,
        })
    }

    // Also return the steps and bytes that the entries took.
    fn lower(
        &self,
        coordinates: Option<&mut Vec<Coordinate>>,
        limits: goal::Resources,
    ) -> Result<(String, (usize, usize))> {
        if self.version != 1 {
            return Err("expected manifest version 1".into());
        }
        compile::declaration(self, coordinates, limits)
    }

    pub fn discover(&self, budget: usize) -> Result<Discovery> {
        let mut found = self.discover_with_resources(goal::Resources::with_work(budget))?;
        found.result.resources = None;
        Ok(found)
    }

    /// The entries and the search share the limits. The search starts with
    /// what the entries leave.
    pub fn discover_with_resources(&self, limits: goal::Resources) -> Result<Discovery> {
        let mut found = Discovery {
            compiled: String::new(),
            result: goal::Discovery::default(),
            manifest: self.clone(),
        };
        let (work, bytes) = match self.lower(None, limits) {
            Ok((compiled, used)) => {
                found.compiled = compiled;
                used
            }
            Err(e) if exhausted(&e) => {
                found.result.reason = Some(e);
                found.result.work = limits.work;
                return Ok(found);
            }
            Err(e) => return Err(e),
        };
        let left = goal::Resources {
            work: limits.work - work,
            ..limits
        };
        found.result = goal::discover_with_resources(&found.compiled, left);
        found.result.work += work;
        if let Some(usage) = &mut found.result.resources {
            usage.limits = limits;
            usage.peak_table_bytes = usage.peak_table_bytes.max(bytes);
        }
        Ok(found)
    }
}

/// Limits for reading a declaration on its own.
const COMPILING: goal::Resources = goal::Resources {
    work: 1 << 16,
    table_bytes: 1 << 28,
    workers: None,
    without: goal::Rules::NONE,
};

// Out of budget is no fault of the declaration, wherever it happens in it.
fn exhausted(e: &str) -> bool {
    e.ends_with("budget exhausted")
}

impl Discovery {
    /// Only a certified empty set or a checked counterexample decides the question.
    pub fn impossible(&self) -> Option<bool> {
        if self.manifest.goal != Goal::Impossible(true) {
            return None;
        }
        match &self.result.certificate.as_ref()?.answer {
            goal::Answer::Empty => Some(true),
            goal::Answer::Witness { .. } => Some(false),
            goal::Answer::Count { count } => Some(count == "0"),
            _ => None,
        }
    }

    pub fn certificate(&self) -> Option<Certificate> {
        Some(Certificate {
            schema: SCHEMA.into(),
            manifest: self.manifest.clone(),
            proof: self.result.certificate.clone()?,
        })
    }
}

impl Certificate {
    /// Compile the declaration again and compare. This also works out every
    /// entry again that the problem takes from a rule. The proof gets what
    /// that leaves of the limits.
    pub(crate) fn bound(
        &self,
        expected: Option<&Manifest>,
        limits: Option<goal::Resources>,
    ) -> Result<(bool, Option<goal::Resources>)> {
        let all = limits.unwrap_or(COMPILING);
        if self.schema != SCHEMA
            || self.proof.schema != goal::SCHEMA
            || expected.is_some_and(|m| m != &self.manifest)
        {
            return Ok((false, limits));
        }
        let (compiled, (work, _)) = self.manifest.lower(None, all)?;
        // Map equality ignores order. Recheck the supplied declaration when
        // present, since variable order can affect the compiled coordinates.
        let same = compiled == self.proof.problem
            && match expected {
                Some(m) => m.lower(None, all)?.0 == compiled,
                None => true,
            };
        let left = |l: goal::Resources| goal::Resources {
            work: l.work - work,
            ..l
        };
        Ok((same, limits.map(left)))
    }

    /// A file for Lean that states the compiled problem and proves the answer.
    /// For tables given by rules it states the rules, and for random unknowns
    /// their laws.
    pub fn lean_source(&self) -> Result<String> {
        self.formal(self.bound(None, None)?, None)
    }

    pub fn lean_source_with_resources(&self, limits: goal::Resources) -> Result<String> {
        self.formal(self.bound(None, Some(limits))?, Some(limits))
    }

    pub(crate) fn formal(
        &self,
        (bound, left): (bool, Option<goal::Resources>),
        limits: Option<goal::Resources>,
    ) -> Result<String> {
        if !bound {
            return Err("manifest proof mismatch".into());
        }
        let rules = self.manifest.tables.values().any(|t| !t.rules.is_empty());
        let random = |u: &Unknown| {
            let domain = match u {
                Unknown::Scalar(d) => d,
                Unknown::Object(Object::Function { to, .. }) => to,
                Unknown::Object(Object::Matrix { domain, .. }) => domain,
                Unknown::Object(_) => return false,
            };
            matches!(domain, Domain::Random(_))
        };
        let random = self.manifest.unknowns.values().any(random);
        let large_markov = self
            .manifest
            .unknowns
            .values()
            .any(|u| matches!(u, Unknown::Object(Object::Markov { .. })))
            && self.proof.problem.starts_with("Evaluate (");
        if large_markov {
            return Err("large Markov chain has no Lean export".into());
        }
        let compiled = || match left {
            Some(limits) => self.proof.lean_source_with_resources(limits),
            None => self.proof.lean_source(),
        };
        if !rules && !random {
            return compiled();
        }
        if !self.proof.verify_native(left)? {
            return Err("answer does not follow".into());
        }
        compile::lean(
            &self.manifest,
            limits.unwrap_or(COMPILING),
            &self.proof.answer,
            compiled,
        )
    }

    /// Check the submitted input as well as the compiled mathematical proof.
    pub fn verify_against(
        &self,
        expected: &Manifest,
        limits: Option<goal::Resources>,
    ) -> Result<bool> {
        let (bound, left) = self.bound(Some(expected), limits)?;
        Ok(bound && self.proof.verify_native(left)?)
    }
}
