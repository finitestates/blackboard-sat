use blackboard_sat::pilot::harness::{run, CountingAllocator, Spec};
#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let (mut spec, mut out, mut overrides) = (String::new(), None, String::new());
    while let Some(key) = args.next() {
        let key = key.strip_prefix("--").ok_or("expected --option")?;
        let value = args.next().ok_or("missing option value")?;
        match key {
            "spec" => spec = std::fs::read_to_string(value)?,
            "out" => out = Some(value),
            _ => overrides.push_str(&format!("\n{} = {value}", key.replace('-', "_"))),
        }
    }
    run(
        &Spec::parse(&(spec + &overrides))?,
        std::path::Path::new(&out.ok_or("missing --out")?),
    )?;
    Ok(())
}
