//! The worked examples that the tests look at more closely.
use nietslov::execute;
use serde_json::{json, Value};

/// The request of an example as it is.
#[allow(dead_code)]
pub fn request(name: &str) -> Value {
    let found = execute(&json!({"operation": "examples", "name": name}));
    found.unwrap()["request"].take()
}

/// The question of an example in text form.
#[allow(dead_code)]
pub fn question(name: &str) -> String {
    request(name)["problem"].as_str().unwrap().into()
}
