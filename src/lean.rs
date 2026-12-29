//! Optional external checker. Only exact numbers enter the bundled Lean proof.
use crate::{exclusion::Certificate, Rational, Result};
use std::io::{ErrorKind, Read, Write};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const CHECKER: &str = include_str!("../lean/Limit.lean");
pub const TOOLCHAIN: &str = include_str!("../lean/lean-toolchain");
/// Upper bound on a single Lean invocation so a pathological file cannot hang
/// `verify` or an `agent --jsonl` session indefinitely.
const TIMEOUT: Duration = Duration::from_secs(600);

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

fn check(source: &str) -> Result<Output> {
    let mut cmd = lean();
    cmd.args(["-DwarningAsError=true", "--stdin"]);
    run_with_stdin(cmd, source, TIMEOUT)
}

fn proved(output: &Output, name: &str) -> bool {
    let text = String::from_utf8_lossy(&output.stdout);
    output.status.success()
        && (text.trim() == format!("'{name}' does not depend on any axioms")
            || text.trim()
                == format!("'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"))
}

fn require_toolchain() -> Result<()> {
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
}
