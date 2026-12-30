//! Caller-owned limits for one goal search or certificate replay.
use super::{BoundDirection, Rules, DEFAULT_BUDGET};
use crate::{Rational, Result};
use serde::{Deserialize, Serialize};
use std::num::NonZeroUsize;
use std::sync::{Condvar, Mutex};

/// Small steps, such as one operation on two numbers, in one unit of work.
pub(crate) const GRAIN: usize = 1 << 10;

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Resources {
    /// Total search units across attempts and workers.
    pub work: usize,
    /// Retained entries in the memory of finite searches, in sum and join
    /// indexes and in affine program cells. Excludes allocator overhead, spare
    /// capacity, variable-size rational payloads, worker scratch space and
    /// other process memory.
    pub table_bytes: usize,
    /// Upper bound for parallel counts of fraction sums. None selects automatically.
    pub workers: Option<NonZeroUsize>,
    /// Rules that the search may not use. A replay needs none of them.
    #[serde(skip_serializing_if = "Rules::is_empty")]
    pub without: Rules,
}

impl Default for Resources {
    fn default() -> Self {
        Self {
            work: DEFAULT_BUDGET,
            table_bytes: 32 * 1024 * 1024,
            workers: None,
            without: Rules::NONE,
        }
    }
}

impl Resources {
    pub(super) fn parallelism(&self, work: usize) -> usize {
        if self.workers.is_none() && work < 1 << 16 {
            return 1;
        }
        std::thread::available_parallelism()
            .map_or(1, |v| v.get())
            .min(self.workers.map_or(usize::MAX, |v| v.get()))
    }
    pub fn with_work(work: usize) -> Self {
        Self {
            work,
            ..Self::default()
        }
    }
}

#[derive(Debug, Serialize)]
pub struct ResourceUsage {
    pub limits: Resources,
    pub peak_table_bytes: usize,
    pub workers_used: usize,
    /// Rules that the search asked.
    #[serde(skip_serializing_if = "Rules::is_empty")]
    pub rules: Rules,
    /// First allocation that would exceed the limit, including retained entries.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub required_table_bytes: Option<usize>,
    /// Last target through which an entire minimum-search box was excluded.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub excluded_through: Option<String>,
    /// What an interrupted search for a best value has ruled out.
    #[serde(skip)]
    pub(super) proved: Option<(BoundDirection, Rational)>,
    /// Strategy steps recorded during finite discovery.
    #[serde(skip)]
    pub(super) record: Option<Vec<super::FiniteStep>>,
    /// Guided strategy steps consumed during finite certificate replay.
    #[serde(skip)]
    pub(super) replay: Option<super::parts::FiniteReplay>,
}

impl ResourceUsage {
    pub(super) fn new(limits: Resources) -> Self {
        Self {
            limits,
            peak_table_bytes: 0,
            workers_used: 1,
            rules: Rules::NONE,
            required_table_bytes: None,
            excluded_through: None,
            proved: None,
            record: None,
            replay: None,
        }
    }

    pub(super) fn table(&mut self, bytes: usize) -> Result<()> {
        if bytes > self.limits.table_bytes {
            self.required_table_bytes = Some(bytes);
            return Err("table budget exhausted".into());
        }
        self.peak_table_bytes = self.peak_table_bytes.max(bytes);
        Ok(())
    }

    /// The indexes for successive search boxes are never live together.
    pub(super) fn tables(&mut self) -> Tables<'_> {
        Tables {
            usage: self,
            live: 0,
        }
    }
}

pub(super) struct Tables<'a> {
    usage: &'a mut ResourceUsage,
    live: usize,
}

impl Tables<'_> {
    pub(super) fn reserve(&mut self, bytes: usize) -> Result<()> {
        self.live = self.live.checked_add(bytes).ok_or("table size overflow")?;
        self.usage.table(self.live)
    }
}

// Reserve work in batches. A worker waiting for the last few units must
// let its peers return unused credit before concluding that search failed.
pub(super) struct Pool {
    // Unallocated units and workers with an outstanding allocation.
    state: Mutex<(usize, usize)>,
    changed: Condvar,
}
pub(super) struct Credit<'a> {
    pool: &'a Pool,
    units: usize,
    active: bool,
}
impl Credit<'_> {
    #[inline]
    pub(super) fn spend(&mut self, n: usize) -> Result<()> {
        if self.units < n {
            self.refill(n)?;
        }
        self.units -= n;
        Ok(())
    }
    #[cold]
    fn refill(&mut self, n: usize) -> Result<()> {
        let mut state = self.pool.state.lock().unwrap();
        state.0 += self.units;
        self.units = 0;
        if self.active {
            state.1 -= 1;
            self.active = false;
        }
        self.pool.changed.notify_all();
        if n == 0 {
            return Ok(());
        }
        while state.0 < n {
            if state.1 == 0 {
                return Err("budget exhausted".into());
            }
            state = self.pool.changed.wait(state).unwrap();
        }
        self.units = state.0.min(n.max(65536));
        state.0 -= self.units;
        state.1 += 1;
        self.active = true;
        Ok(())
    }
}
impl Drop for Credit<'_> {
    fn drop(&mut self) {
        let _ = self.refill(0);
    }
}

impl Pool {
    pub(super) fn new(work: usize) -> Self {
        Self {
            state: Mutex::new((work, 0)),
            changed: Condvar::new(),
        }
    }
    pub(super) fn credit(&self) -> Credit<'_> {
        Credit {
            pool: self,
            units: 0,
            active: false,
        }
    }
    pub(super) fn run(
        workers: usize,
        left: &mut usize,
        worker: impl Fn(usize, &mut Credit) -> Result<u128> + Sync,
    ) -> Result<u128> {
        let pool = Self::new(*left);
        let run = |id| worker(id, &mut pool.credit());
        let result = if workers == 1 {
            run(0)
        } else {
            let helper = super::rules::helper();
            std::thread::scope(|scope| {
                let jobs: Vec<_> = (0..workers)
                    .map(|id| (id, helper.clone()))
                    .map(|(id, helper)| scope.spawn(move || helper.run(|| run(id))))
                    .collect();
                jobs.into_iter()
                    .map(|j| j.join().unwrap())
                    .try_fold(0u128, |a, b| {
                        a.checked_add(b?)
                            .ok_or_else(|| String::from("count overflow"))
                    })
            })
        };
        *left = if result.as_ref().err().map(String::as_str) == Some("budget exhausted") {
            0
        } else {
            pool.state.into_inner().unwrap().0
        };
        result
    }
}
