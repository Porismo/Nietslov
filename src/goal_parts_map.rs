//! Tables whose keys are hashed word by word. A full comparison always
//! follows, so a hash that is less careful than the usual one is enough.
use std::{
    collections::{hash_map::RandomState, HashMap, HashSet},
    hash::{BuildHasher, Hasher},
};

pub(super) type Map<K, V> = HashMap<K, V, Seed>;
pub(super) type Set<K> = HashSet<K, Seed>;

/// Differs from run to run, so that nobody can prepare keys that collide.
#[derive(Clone)]
pub(super) struct Seed(u64);

impl Default for Seed {
    fn default() -> Self {
        Self(RandomState::new().hash_one(0))
    }
}

impl BuildHasher for Seed {
    type Hasher = Quick;
    fn build_hasher(&self) -> Quick {
        Quick(self.0)
    }
}

pub(super) struct Quick(u64);

const ODD: u64 = 0x9E37_79B9_7F4A_7C15;

/// Both halves of the product.
fn fold(a: u64, b: u64) -> u64 {
    let all = u128::from(a) * u128::from(b);
    all as u64 ^ (all >> 64) as u64
}

impl Hasher for Quick {
    fn finish(&self) -> u64 {
        fold(self.0, ODD)
    }
    fn write(&mut self, bytes: &[u8]) {
        let mut pairs = bytes.chunks_exact(16);
        for w in &mut pairs {
            let w = u128::from_le_bytes(w.try_into().unwrap());
            self.0 = fold(self.0 ^ w as u64, (w >> 64) as u64 ^ ODD);
        }
        for w in pairs.remainder().chunks(8) {
            let mut word = [0; 8];
            word[..w.len()].copy_from_slice(w);
            self.write_u64(u64::from_le_bytes(word));
        }
    }
    fn write_u8(&mut self, x: u8) {
        self.write_u64(x.into());
    }
    fn write_u16(&mut self, x: u16) {
        self.write_u64(x.into());
    }
    fn write_u32(&mut self, x: u32) {
        self.write_u64(x.into());
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = fold(self.0 ^ x, ODD);
    }
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64);
    }
    fn write_u128(&mut self, x: u128) {
        self.write_u64(x as u64);
        self.write_u64((x >> 64) as u64);
    }
}
