# `problema-manifest`

Nietslov v1 manifest declaration exporter and verified-answer decoder for [Problema](https://github.com/Porismo/Problema) questions.

Moved out of `Porismo/Problema` so the `problema` crate stays solver-agnostic while Nietslov owns its v1 declaration bridge.

## Usage

```sh
# Export one Problema question as a Nietslov v1 manifest
cargo run --manifest-path crates/problema-manifest/Cargo.toml -- examples/sum.json

# Export every concrete question in a Problema family template
cargo run --manifest-path crates/problema-manifest/Cargo.toml -- --family examples/split.json

# Run the manifest test suite
cargo test --manifest-path crates/problema-manifest/Cargo.toml
```
