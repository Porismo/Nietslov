//! Compile Problema questions into the formal Nietslov v1 manifest grammar and
//! decode verified Nietslov answers back into Problema's coordinates.
#![forbid(unsafe_code)]

use anyhow::{Context, Result, bail, ensure};
use num_bigint::BigInt as Z;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde_json::{Value as V, json as j};
use std::collections::{BTreeMap as Map, BTreeSet as Set};

use problema::exact;
use problema::fractions;
use problema::fragments;
use problema::generate;
use problema::limits;
use problema::linear;
use problema::logic;
use problema::model;
use problema::packs::algebra::{
    divisors, equations, extensions, factors, fieldsolve, finitegroups, nonlinear, polynomial,
    polyroots, polysys, radicals, ringpoly, rings, spectrum, subspaces, trigpoly,
};
use problema::packs::analysis::{
    continuity, convergence, evolution, generating, ode, projections, recurrence, regions, signs,
};
use problema::packs::combinatorics::{counting, quantified};
use problema::packs::geometry::{coordinate, plane, rotations, solids, triangles};
use problema::packs::probability::{
    distribution, estimation, inference, moments, probabilities, regression,
};
use problema::packs::templates::{induction, runs, walks};
use problema::packs::topology::{compactness, components, homeomorphism, measure, topology};
use problema::ratios;
use problema::unions;
use problema::wire::*;

mod logic_space;
mod manifest;

pub use manifest::{manifest, manifest_answer, manifest_parts, manifest_parts_answer};
pub use problema::{Value, parse_json, read};

/// Produce one independent Nietslov declaration per concrete question in a
/// Problema family template, in grid order.
pub fn family_manifests(f: &V) -> Result<Vec<V>> {
    problema::family::grid(f, |p, m| {
        m.plain()?;
        manifest::declaration(&p)
    })
}

/// Declare the problem constructed from a Problema counting formula, before
/// planning or proof.
pub fn formula_manifest(formula: &V) -> Result<V> {
    manifest(&problema::reformulation::design(formula)?)
}
