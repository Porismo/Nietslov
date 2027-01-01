//! Optional external checker. Only exact numbers enter the bundled Lean proof.
use crate::{exclusion::Certificate, Rational, Result};
use std::collections::HashMap;
use std::ffi::OsString;
use std::fs;
use std::io::{ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::{Duration, Instant};

const CHECKER: &str = include_str!("../lean/Limit.lean");
pub const TOOLCHAIN: &str = include_str!("../lean/lean-toolchain");
/// Upper bound on a single Lean invocation so a pathological file cannot hang
/// `verify` or an `agent --jsonl` session indefinitely.
const TIMEOUT: Duration = Duration::from_secs(600);

/// All static bundled Lean libraries that have zero `private` declarations
/// referenced by generated tails (excludes `ForcedAxes.lean`, whose `private`
/// lemmas are called directly by generated proofs).
const STATIC_LIBS: &[&str] = &[
    include_str!("../lean/Calculus.lean"),
    include_str!("../lean/Classes.lean"),
    include_str!("../lean/Colours.lean"),
    include_str!("../lean/Determinant.lean"),
    include_str!("../lean/Fractions.lean"),
    include_str!("../lean/Integers.lean"),
    include_str!("../lean/Kinds.lean"),
    include_str!("../lean/Levels.lean"),
    include_str!("../lean/Limit.lean"),
    include_str!("../lean/Means.lean"),
    include_str!("../lean/Operator.lean"),
    include_str!("../lean/Paths.lean"),
    include_str!("../lean/Periodic.lean"),
    include_str!("../lean/Points.lean"),
    include_str!("../lean/Powers.lean"),
    include_str!("../lean/Range.lean"),
    include_str!("../lean/Ranges.lean"),
    include_str!("../lean/Rank.lean"),
    include_str!("../lean/Reduction.lean"),
    include_str!("../lean/Rules.lean"),
    include_str!("../lean/Scale.lean"),
    include_str!("../lean/Signs.lean"),
    include_str!("../lean/Sort.lean"),
    include_str!("../lean/Squares.lean"),
    include_str!("../lean/Table.lean"),
    include_str!("../lean/Turn.lean"),
    include_str!("../lean/Values.lean"),
    include_str!("../lean/Zeros.lean"),
];

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// Pure safe-Rust SHA-256 digest (FIPS 180-4) for content-addressed `.olean` keys.
fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut block = [0u8; 64];
    let mut len = 0usize;
    let mut total_bits = 0u64;
    let compress = |h: &mut [u32; 8], blk: &[u8; 64]| {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([blk[4 * i], blk[4 * i + 1], blk[4 * i + 2], blk[4 * i + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (dst, add) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *dst = dst.wrapping_add(add);
        }
    };
    for &part in parts {
        total_bits = total_bits.wrapping_add((part.len() as u64) * 8);
        let mut rest = part;
        while !rest.is_empty() {
            let take = (64 - len).min(rest.len());
            block[len..len + take].copy_from_slice(&rest[..take]);
            len += take;
            rest = &rest[take..];
            if len == 64 {
                compress(&mut h, &block);
                len = 0;
            }
        }
    }
    block[len] = 0x80;
    len += 1;
    if len > 56 {
        block[len..64].fill(0);
        compress(&mut h, &block);
        len = 0;
    }
    block[len..56].fill(0);
    block[56..64].copy_from_slice(&total_bits.to_be_bytes());
    compress(&mut h, &block);
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

fn sha256_hex24(parts: &[&[u8]]) -> String {
    let digest = sha256(parts);
    let mut out = String::with_capacity(24);
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for &b in &digest[..12] {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0xf) as usize] as char);
    }
    out
}

fn is_truthy_env(name: &str) -> bool {
    std::env::var(name).is_ok_and(|v| {
        let s = v.trim();
        !s.is_empty()
            && !matches!(
                s.to_ascii_lowercase().as_str(),
                "0" | "false" | "no" | "off"
            )
    })
}

fn cache_disabled() -> bool {
    is_truthy_env("NIETSLOV_NO_CACHE") || is_truthy_env("NO_CACHE")
}

fn cache_dir() -> PathBuf {
    if let Ok(dir) = std::env::var("NIETSLOV_CACHE_DIR") {
        let trimmed = dir.trim();
        if !trimmed.is_empty() {
            return PathBuf::from(trimmed);
        }
    }
    if let Ok(xdg) = std::env::var("XDG_CACHE_HOME") {
        let trimmed = xdg.trim();
        if !trimmed.is_empty() {
            return PathBuf::from(trimmed).join("nietslov").join("oleans");
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let trimmed = home.trim();
        if !trimmed.is_empty() {
            return PathBuf::from(trimmed)
                .join(".cache")
                .join("nietslov")
                .join("oleans");
        }
    }
    std::env::temp_dir().join("nietslov-oleans")
}

fn has_keyword(line: &str, kw: &str) -> bool {
    line.strip_prefix(kw)
        .is_some_and(|rest| rest.is_empty() || rest.starts_with(|c: char| c.is_ascii_whitespace()))
}

/// Collect top-level (outside any `namespace`/`section` and outside comments)
/// `set_option` and `open` directives from a prefix so an imported `.olean`
/// leaves the tail in the exact same option/namespace scope.
fn top_level_directives(prefix: &str) -> String {
    let mut out = String::new();
    let mut scope_depth = 0usize;
    let mut comment_depth = 0usize;
    for raw in prefix.lines() {
        let bytes = raw.as_bytes();
        let mut code = String::with_capacity(raw.len());
        let mut i = 0;
        while i < bytes.len() {
            if comment_depth == 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-'
            {
                break;
            }
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                comment_depth += 1;
                i += 2;
                continue;
            }
            if comment_depth > 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/'
            {
                comment_depth -= 1;
                i += 2;
                continue;
            }
            if comment_depth == 0 {
                code.push(bytes[i] as char);
            }
            i += 1;
        }
        let s = code.trim();
        if s.is_empty() {
            continue;
        }
        if has_keyword(s, "namespace") || has_keyword(s, "section") {
            scope_depth += 1;
        } else if has_keyword(s, "end") {
            scope_depth = scope_depth.saturating_sub(1);
        } else if scope_depth == 0
            && (has_keyword(s, "set_option") || (has_keyword(s, "open") && !s.ends_with(" in")))
        {
            out.push_str(s);
            out.push('\n');
        }
    }
    out
}

fn match_lib(s: &str) -> Option<&str> {
    for &lib in STATIC_LIBS {
        if let Some(rest) = s.strip_prefix(lib) {
            return Some(rest);
        }
        let trimmed = lib.trim_start_matches('\n');
        if trimmed.len() != lib.len() {
            if let Some(rest) = s.strip_prefix(trimmed) {
                return Some(rest);
            }
        }
        if let Some(stripped) = lib
            .strip_prefix("import Std\n")
            .or_else(|| lib.strip_prefix("import Lean.Elab.Tactic.ElabTerm\n"))
        {
            let trimmed = stripped.trim_start_matches('\n');
            if let Some(rest) = s.strip_prefix(trimmed) {
                return Some(rest);
            }
        }
    }
    None
}

/// Split a self-contained Lean file into `(static_prefix, top_level_directives, tail)`
/// whenever it begins with optional header directives followed by one or more
/// bundled `STATIC_LIBS` modules and the remaining tail has no `import` lines.
fn split_static_prefix(source: &str) -> Option<(&str, String, &str)> {
    let mut pos = 0usize;
    let bytes = source.as_bytes();
    let mut matched = 0usize;
    // Allow leading whitespace / comments / `import` / `set_option` / `open` lines
    // before the first embedded library (e.g. `Rules.lean`, `Zeros.lean`, `Signs.lean`).
    loop {
        if let Some(rest) = match_lib(&source[pos..]) {
            pos = source.len() - rest.len();
            matched += 1;
            break;
        }
        let line_end = source[pos..]
            .find('\n')
            .map_or(source.len(), |off| pos + off + 1);
        let trimmed = source[pos..line_end].trim();
        if trimmed.is_empty()
            || trimmed.starts_with("--")
            || has_keyword(trimmed, "import")
            || has_keyword(trimmed, "set_option")
            || has_keyword(trimmed, "open")
        {
            if line_end == pos {
                break;
            }
            pos = line_end;
        } else {
            return None;
        }
    }
    if matched == 0 {
        return None;
    }
    // Greedily consume any additional concatenated static libraries (e.g. `Squares` + `Turn` + `Scale`,
    // or `Table` + `Paths` + `Ranges` + `Values`).
    loop {
        if let Some(rest) = match_lib(&source[pos..]) {
            pos = source.len() - rest.len();
            continue;
        }
        let mut ws = pos;
        while ws < bytes.len() && bytes[ws].is_ascii_whitespace() {
            ws += 1;
        }
        if ws > pos {
            if let Some(rest) = match_lib(&source[ws..]) {
                pos = source.len() - rest.len();
                continue;
            }
        }
        break;
    }
    let prefix = &source[..pos];
    let tail = &source[pos..];
    // Never move `prefix` into an `import` if `tail` still contains `import` lines.
    if tail
        .lines()
        .any(|line| has_keyword(line.trim_start(), "import"))
    {
        return None;
    }
    let directives = top_level_directives(prefix);
    Some((prefix, directives, tail))
}

fn compile_lock(module_name: &str) -> Arc<Mutex<()>> {
    static LOCKS: OnceLock<Mutex<HashMap<String, Arc<Mutex<()>>>>> = OnceLock::new();
    let map = LOCKS.get_or_init(|| Mutex::new(HashMap::new()));
    let mut guard = map.lock().unwrap_or_else(|e| e.into_inner());
    Arc::clone(
        guard
            .entry(module_name.to_owned())
            .or_insert_with(|| Arc::new(Mutex::new(()))),
    )
}

fn lean_path_with(dir: &Path) -> Option<OsString> {
    let mut paths = vec![dir.to_path_buf()];
    if let Some(existing) = std::env::var_os("LEAN_PATH") {
        paths.extend(std::env::split_paths(&existing));
    }
    std::env::join_paths(paths).ok()
}

fn ensure_olean(prefix: &str) -> Option<(PathBuf, String)> {
    if cache_disabled() {
        return None;
    }
    let hash = sha256_hex24(&[TOOLCHAIN.trim().as_bytes(), b"\0", prefix.as_bytes()]);
    let module_name = format!("NietslovLib_{hash}");
    let dir = cache_dir();
    let olean_path = dir.join(format!("{module_name}.olean"));
    if olean_path.is_file() {
        return Some((dir, module_name));
    }
    let lock = compile_lock(&module_name);
    let _guard = lock.lock().unwrap_or_else(|e| e.into_inner());
    if olean_path.is_file() {
        return Some((dir, module_name));
    }
    if fs::create_dir_all(&dir).is_err() {
        return None;
    }
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let build_dir = dir.join(format!(".tmp_{}_{}", std::process::id(), seq));
    if fs::create_dir_all(&build_dir).is_err() {
        return None;
    }
    let lean_file = build_dir.join(format!("{module_name}.lean"));
    let tmp_olean = build_dir.join(format!("{module_name}.olean"));
    let compiled = fs::write(&lean_file, prefix).is_ok() && {
        let mut cmd = lean();
        cmd.arg("-DwarningAsError=true")
            .arg("-R")
            .arg(&build_dir)
            .arg("-o")
            .arg(&tmp_olean)
            .arg(&lean_file);
        run_with_stdin(cmd, "", TIMEOUT).is_ok_and(|out| out.status.success())
    };
    let ok = compiled
        && tmp_olean.is_file()
        && (fs::rename(&tmp_olean, &olean_path).is_ok() || olean_path.is_file());
    let _ = fs::remove_dir_all(&build_dir);
    ok.then_some((dir, module_name))
}

fn rationals(xs: &[Rational]) -> String {
    xs.iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ")
}

fn instance(c: &Certificate) -> String {
    let updates = c
        .updates
        .iter()
        .map(|(a, b)| format!("({a}, {b})"))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "{CHECKER}\nopen Nietslov\n\
        def problem : Problem := ⟨[{}], [{updates}], {}⟩\n\
        def witness : Witness := ⟨{}, {}, [{}], {:?}, {:?}⟩\n",
        rationals(&c.seeds),
        c.target,
        c.interval[0],
        c.interval[1],
        rationals(&c.points),
        c.cycle,
        c.suffix
    )
}

/// Self-contained Lean file. The theorem concerns the problem, not the checker.
pub fn source(c: &Certificate) -> String {
    instance(c) + "theorem certified : Limit problem := sound problem witness (by decide +kernel)\n#print axioms certified\n"
}

fn lean() -> Command {
    let mut cmd = Command::new("lean");
    cmd.env("ELAN_TOOLCHAIN", TOOLCHAIN.trim());
    cmd
}

fn run_with_stdin(mut cmd: Command, source: &str, timeout: Duration) -> Result<Output> {
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot start Lean ({e})"))?;
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = child.stdout.take().unwrap();
    let mut stderr = child.stderr.take().unwrap();
    let bytes = source.as_bytes();
    std::thread::scope(|scope| {
        let writer = scope.spawn(move || {
            let result = stdin.write_all(bytes);
            drop(stdin);
            result
        });
        let out_reader = scope.spawn(move || {
            let mut buf = Vec::new();
            let result = stdout.read_to_end(&mut buf);
            result.map(|_| buf)
        });
        let err_reader = scope.spawn(move || {
            let mut buf = Vec::new();
            let result = stderr.read_to_end(&mut buf);
            result.map(|_| buf)
        });
        let started = Instant::now();
        let mut delay = Duration::from_millis(1);
        let status = loop {
            match child.try_wait().map_err(|e| e.to_string())? {
                Some(status) => break status,
                None if started.elapsed() >= timeout => {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = writer.join();
                    let _ = out_reader.join();
                    let _ = err_reader.join();
                    return Err(format!("Lean timed out after {}s", timeout.as_secs()));
                }
                None => {
                    std::thread::sleep(delay);
                    delay = (delay * 2).min(Duration::from_millis(50));
                }
            }
        };
        let sent = writer.join().map_err(|_| "Lean stdin writer panicked")?;
        let stdout = out_reader
            .join()
            .map_err(|_| "Lean stdout reader panicked")?
            .map_err(|e| e.to_string())?;
        let stderr = err_reader
            .join()
            .map_err(|_| "Lean stderr reader panicked")?
            .map_err(|e| e.to_string())?;
        if let Err(e) = sent {
            if status.success() || e.kind() != ErrorKind::BrokenPipe {
                return Err(e.to_string());
            }
        }
        Ok(Output {
            status,
            stdout,
            stderr,
        })
    })
}

fn check_inline(source: &str) -> Result<Output> {
    let mut cmd = lean();
    cmd.args(["-DwarningAsError=true", "--stdin"]);
    run_with_stdin(cmd, source, TIMEOUT)
}

fn check(source: &str) -> Result<Output> {
    if let Some((prefix, directives, tail)) = split_static_prefix(source) {
        if let Some((dir, module_name)) = ensure_olean(prefix) {
            if let Some(lean_path) = lean_path_with(&dir) {
                let mut cached_source =
                    String::with_capacity(module_name.len() + directives.len() + tail.len() + 16);
                cached_source.push_str("import ");
                cached_source.push_str(&module_name);
                cached_source.push('\n');
                cached_source.push_str(&directives);
                cached_source.push_str(tail);
                let mut cmd = lean();
                cmd.env("LEAN_PATH", lean_path);
                cmd.args(["-DwarningAsError=true", "--stdin"]);
                let out = run_with_stdin(cmd, &cached_source, TIMEOUT)?;
                if out.status.success() {
                    return Ok(out);
                }
                let err = String::from_utf8_lossy(&out.stderr);
                if !err.contains("unknown module")
                    && !err.contains("invalid object file")
                    && !err.contains("incompatible")
                {
                    return Ok(out);
                }
            }
        }
    }
    check_inline(source)
}

fn proved(output: &Output, name: &str) -> bool {
    let text = String::from_utf8_lossy(&output.stdout);
    output.status.success()
        && (text.trim() == format!("'{name}' does not depend on any axioms")
            || text.trim()
                == format!("'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"))
}

fn require_toolchain() -> Result<()> {
    static VERIFIED_PATH: OnceLock<Mutex<Option<Option<OsString>>>> = OnceLock::new();
    let current_path = std::env::var_os("PATH");
    let cell = VERIFIED_PATH.get_or_init(|| Mutex::new(None));
    if cell
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .as_ref()
        .is_some_and(|cached| cached == &current_path)
    {
        return Ok(());
    }
    let pin = TOOLCHAIN.trim();
    let version = pin.split_once(":v").unwrap().1;
    let out = lean()
        .arg("--version")
        .output()
        .map_err(|e| format!("requires {pin} on PATH ({e})"))?;
    if !out.status.success()
        || !String::from_utf8_lossy(&out.stdout).starts_with(&format!("Lean (version {version},"))
    {
        return Err(format!("requires {pin} on PATH"));
    }
    *cell.lock().unwrap_or_else(|e| e.into_inner()) = Some(current_path);
    Ok(())
}

/// Check a generated proof independently. Failure to compile is an error.
pub(crate) fn verify_source(source: &str, kind: &str) -> Result<bool> {
    require_toolchain()?;
    verify_generated(source, kind)
}

pub fn verify_questions(c: &crate::questions::Certificate) -> Result<bool> {
    verify_source(&c.lean_source()?, "questions")
}

pub fn verify_operator(c: &crate::operator::Certificate) -> Result<bool> {
    verify_source(&c.lean_source()?, "polynomial operator")
}

/// Build the proof before looking for Lean. A certificate without an export
/// then gives the same error whether or not Lean is installed.
pub fn verify_goal(c: &crate::goal::Certificate) -> Result<bool> {
    let source = c.lean_source()?;
    require_toolchain()?;
    verify_generated(&source, "goal")
}

pub fn verify_goal_with_resources(
    c: &crate::goal::Certificate,
    limits: crate::goal::Resources,
) -> Result<bool> {
    let source = c.lean_source_with_resources(limits)?;
    require_toolchain()?;
    verify_generated(&source, "goal")
}

fn verify_generated(source: &str, kind: &str) -> Result<bool> {
    let output = check(source)?;
    if proved(&output, "certified") {
        return Ok(true);
    }
    Err(format!(
        "Lean could not verify {kind}: {}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    ))
}

/// Require a kernel proof for either verdict. An unavailable or inconclusive
/// checker is an error, never a rejection or a fallback to native verification.
pub fn verify(c: &Certificate) -> Result<bool> {
    require_toolchain()?;
    let output = check(&source(c))?;
    if proved(&output, "certified") {
        return Ok(true);
    }
    let negative = instance(c) + "theorem rejected : ¬ Accept problem witness := by decide +kernel\n#print axioms rejected\n";
    if proved(&check(&negative)?, "rejected") {
        return Ok(false);
    }
    Err(format!(
        "Lean could not verify certificate: {}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn large_stdin_does_not_deadlock_and_preserves_stderr_on_early_exit() {
        let big = "x".repeat(256 * 1024);
        let mut cmd = Command::new("sh");
        cmd.args(["-c", "echo early-diagnostic >&2; exit 2"]);
        let out = run_with_stdin(cmd, &big, Duration::from_secs(5)).unwrap();
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("early-diagnostic"));

        let mut slow = Command::new("sh");
        slow.args(["-c", "sleep 5"]);
        let err = run_with_stdin(slow, "", Duration::from_millis(50)).unwrap_err();
        assert!(err.contains("timed out"), "{err}");
    }

    #[test]
    fn sha256_matches_nist_abc_vector() {
        let full = sha256(&[b"abc"]);
        let hex: String = full.iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(
            hex,
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(sha256_hex24(&[b"a", b"bc"]), "ba7816bf8f01cfea414140de");
    }

    #[test]
    fn static_prefix_splitter_handles_single_multi_header_and_private_libs() {
        // Single library: Limit.lean
        let limit_src = format!("{CHECKER}\nopen Nietslov\ntheorem certified : True := trivial\n");
        let (pref, dirs, tail) = split_static_prefix(&limit_src).expect("Limit.lean split");
        assert_eq!(pref, CHECKER);
        assert!(dirs.is_empty(), "unexpected directives: {dirs:?}");
        assert!(tail.contains("theorem certified"));

        // Single library with top-level open directives: Calculus.lean
        let calc = include_str!("../lean/Calculus.lean");
        let calc_src = format!("{calc}\ntheorem certified : True := trivial\n");
        let (pref, dirs, tail) = split_static_prefix(&calc_src).expect("Calculus.lean split");
        assert_eq!(pref, calc);
        assert!(dirs.contains("open Std Lean.Grind"));
        assert!(dirs.contains("open Nietslov"));
        assert!(tail.contains("theorem certified"));

        // Multi-library concatenation: Squares + Turn + Scale
        let sq = include_str!("../lean/Squares.lean");
        let turn = include_str!("../lean/Turn.lean");
        let scale = include_str!("../lean/Scale.lean");
        let multi = format!(
            "{sq}{turn}{scale}open Nietslov.Squares\ntheorem certified : True := trivial\n"
        );
        let (pref, dirs, tail) = split_static_prefix(&multi).expect("Squares+Turn+Scale split");
        assert_eq!(pref.len(), sq.len() + turn.len() + scale.len());
        assert!(dirs.contains("set_option linter.unusedSectionVars false"));
        assert!(tail.starts_with("open Nietslov.Squares"));

        // Header + library: Rules.lean
        let rules = include_str!("../lean/Rules.lean");
        let header = "import Std\n\nset_option maxHeartbeats 4000000\n\n";
        let rules_src = format!("{header}{rules}\nnamespace Nietslov.Rules.Declared\n");
        let (pref, dirs, tail) = split_static_prefix(&rules_src).expect("Header+Rules split");
        assert_eq!(pref.len(), header.len() + rules.len());
        assert!(dirs.contains("set_option maxHeartbeats 4000000"));
        assert!(tail.contains("namespace Nietslov.Rules.Declared"));

        // ForcedAxes.lean has private lemmas used by tail -> must NOT split.
        let forced = format!(
            "{}\ntheorem certified : True := trivial\n",
            include_str!("../lean/ForcedAxes.lean")
        );
        assert!(split_static_prefix(&forced).is_none());

        // Tail with an `import` line -> must NOT split.
        let bad_tail = format!("{CHECKER}\nimport Std\ntheorem certified : True := trivial\n");
        assert!(split_static_prefix(&bad_tail).is_none());
    }
}
