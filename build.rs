use std::{fs, path::Path, process::Command};

fn git(args: &[&str]) -> Option<String> {
    let output = Command::new("git").args(args).output().ok()?;
    output
        .status
        .success()
        .then(|| String::from_utf8_lossy(&output.stdout).trim().to_owned())
}

// Do not attribute an unpacked distribution to an enclosing checkout.
fn revision() -> Option<String> {
    if Path::new(".git").exists() {
        for path in [
            "src",
            "experiments",
            "examples",
            "bindings",
            "lean",
            "library",
            "Cargo.toml",
            "Cargo.lock",
        ] {
            println!("cargo:rerun-if-changed={path}");
        }
        let branch = git(&["symbolic-ref", "-q", "HEAD"]);
        for name in ["HEAD", "index"].into_iter().chain(branch.as_deref()) {
            println!(
                "cargo:rerun-if-changed={}",
                git(&["rev-parse", "--git-path", name])?
            );
        }
        return git(&[
            "describe",
            "--always",
            "--abbrev=40",
            "--dirty",
            "--exclude",
            "*",
        ]);
    }
    if let Ok(revision) = fs::read_to_string("REVISION") {
        return Some(revision.trim().into());
    }
    let info: serde_json::Value =
        serde_json::from_slice(&fs::read(".cargo_vcs_info.json").ok()?).ok()?;
    let hash = info["git"]["sha1"].as_str()?;
    let dirty = if info["git"]["dirty"] == true {
        "-dirty"
    } else {
        ""
    };
    Some(format!("{hash}{dirty}"))
}

// Keep the worked examples, the study inputs and the operations that only the
// studies use out of standalone binaries.
// Removing them at runtime would still embed them in the executable.
fn catalog() {
    println!("cargo:rerun-if-changed=src/operations.json");
    let mut source = fs::read("src/operations.json").unwrap();
    if std::env::var_os("CARGO_FEATURE_RESEARCH").is_none() {
        let mut operations: serde_json::Value = serde_json::from_slice(&source).unwrap();
        let map = operations.as_object_mut().unwrap();
        map.retain(|_, spec| spec.get("research").is_none());
        for spec in map.values_mut() {
            spec.as_object_mut()
                .unwrap()
                .retain(|k, _| !k.ends_with("example") && !k.starts_with("research"));
        }
        source = serde_json::to_vec(&operations).unwrap();
    }
    let out = std::env::var_os("OUT_DIR").unwrap();
    fs::write(Path::new(&out).join("operations.json"), source).unwrap();
}

// One file per worked example becomes one map, for the study that asks them.
fn examples() {
    println!("cargo:rerun-if-changed=examples");
    if std::env::var_os("CARGO_FEATURE_RESEARCH").is_none() {
        return;
    }
    let mut files: Vec<_> = fs::read_dir("examples")
        .unwrap()
        .map(|f| f.unwrap().path())
        .filter(|f| f.extension().is_some_and(|e| e == "json"))
        .collect();
    files.sort();
    let mut all = serde_json::Map::new();
    for file in files {
        let name = file.file_stem().unwrap().to_str().unwrap().to_owned();
        let example = serde_json::from_slice(&fs::read(&file).unwrap());
        all.insert(name, example.unwrap_or_else(|e| panic!("{file:?}: {e}")));
    }
    let out = std::env::var_os("OUT_DIR").unwrap();
    let text = serde_json::to_vec(&all).unwrap();
    fs::write(Path::new(&out).join("examples.json"), text).unwrap();
}

fn main() {
    catalog();
    examples();
    let revision = revision()
        .filter(|s| {
            let hash = s.trim_end_matches("-dirty");
            hash.len() == 40 && hash.bytes().all(|c| c.is_ascii_hexdigit())
        })
        .unwrap_or_else(|| "unknown".into());
    println!("cargo:rustc-env=NIETSLOV_REVISION={revision}");
}
