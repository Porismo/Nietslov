#![forbid(unsafe_code)]
use anyhow::Result;
use clap::Parser;
use problema::{family, read};
use problema_manifest::{
    family_manifests, formula_manifest, manifest, manifest_answer, manifest_parts,
    manifest_parts_answer,
};
use std::path::PathBuf;
use std::process::ExitCode;

#[derive(Parser)]
#[command(
    version,
    about = "Export Problema mathematical declarations in the Nietslov v1 manifest grammar"
)]
struct Cli {
    /// Path to a JSON problem, family template, or counting formula (or `-` for stdin).
    file: PathBuf,
    /// Expand a family into one standalone JSON document per line.
    #[arg(long)]
    family: bool,
    /// Select a single question (such as all) and vary the family's only parameter.
    #[arg(long, requires = "count", conflicts_with_all = ["family", "formula", "answer"])]
    series: Option<String>,
    /// Number of consecutive parameter values to stream.
    #[arg(long, requires = "series")]
    count: Option<u64>,
    /// First parameter value in a series (default 1).
    #[arg(long, requires = "series", allow_negative_numbers = true)]
    start: Option<i128>,
    /// Declare the problem constructed from a counting formula.
    #[arg(long, conflicts_with = "family")]
    formula: bool,
    /// Emit exhaustive parts as JSONL. With --answer, decode ordered JSONL
    /// records containing each manifest and its verified answer.
    #[arg(long, conflicts_with_all = ["family", "formula", "series"])]
    parts: bool,
    /// Decode a verified Nietslov answer field for this concrete question.
    #[arg(long, conflicts_with_all = ["family", "formula"])]
    answer: Option<PathBuf>,
}

fn run(cli: Cli) -> Result<()> {
    let input = read(&cli.file)?;
    if cli.parts {
        if let Some(path) = cli.answer {
            let text = std::fs::read_to_string(path)?;
            let records = text
                .lines()
                .filter(|l| !l.trim().is_empty())
                .map(problema::parse_json)
                .collect::<Result<Vec<_>>>()?;
            println!("{}", manifest_parts_answer(&input, &records)?);
        } else {
            for doc in manifest_parts(&input)? {
                println!("{doc}");
            }
        }
    } else if let Some(path) = cli.answer {
        println!("{}", manifest_answer(&input, &read(path)?)?);
    } else if let (Some(ask), Some(n)) = (cli.series, cli.count) {
        for grid in family::series(&input, &ask, cli.start.unwrap_or(1), n)? {
            for document in family_manifests(&grid)? {
                println!("{document}");
            }
        }
    } else if cli.family {
        for document in family_manifests(&input)? {
            println!("{document}");
        }
    } else if cli.formula {
        println!("{}", formula_manifest(&input)?);
    } else {
        println!("{}", manifest(&input)?);
    }
    Ok(())
}

fn main() -> ExitCode {
    let cli = match Cli::try_parse() {
        Ok(c) => c,
        Err(e) => {
            let _ = e.print();
            return if e.use_stderr() {
                ExitCode::FAILURE
            } else {
                ExitCode::SUCCESS
            };
        }
    };
    match run(cli) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("manifest export failed: {e:#}");
            ExitCode::FAILURE
        }
    }
}
