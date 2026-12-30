//! Experimental companion to the stateful precondition proof. No state or grade verdict.
//! Keep the typed outcome and ordered IR names together with the raw graph that was lowered.
use anyhow::{Context, Result, ensure};
use serde_json::json;
use spock_engine::{Options, Outcome};
use spock_types::{Constants, Disk, Entry, FileIdentity, FileIdentityError, Files, SourceRoot};
use std::cell::RefCell;
use std::collections::HashMap;

// Lowering and exporting imports must see the same files, including failed module lookups.
#[derive(Default)]
struct Snapshot(RefCell<HashMap<String, Result<String, String>>>);

impl Files for Snapshot {
    fn read(&self, path: &str) -> Result<String, String> {
        self.0.borrow_mut().entry(path.into()).or_insert_with(|| Disk.read(path)).clone()
    }

    fn identity(&self, path: &str) -> Result<FileIdentity, FileIdentityError> {
        Disk.identity(path)
    }
}

fn main() -> Result<()> {
    ensure!(cfg!(feature = "experimental-source-certificate"), "experimental build required");
    let mut args = std::env::args().skip(1);
    let path = args.next().context("missing path")?;
    let model = args.next().context("missing model")?;
    ensure!(args.next().is_none(), "unexpected argument");
    let snapshot = Snapshot::default();
    let source = snapshot.read(&path).map_err(anyhow::Error::msg)?;
    let root = SourceRoot::infer_on_disk(&path)?;
    let input = Entry { path: &path, source: &source, root: &root, files: &snapshot };
    let ast = spock_syntax::parse(&source).map_err(|e| anyhow::anyhow!("{}", e.message))?;
    let loaded = spock_types::load_parsed(&ast, input, Some(&model), Constants::Bound)
        .map_err(|_| anyhow::anyhow!("model did not lower"))?;
    let program = loaded.program;
    ensure!(program.model.name == model, "selection drift");
    let mut files = vec![json!({"path": path, "module": root.module_of(&path), "ast": ast})];
    let used = spock_types::used_files(&ast, &path, &root, &snapshot)
        .map_err(|e| anyhow::anyhow!("{}", e.message))?;
    for (p, imported) in used {
        files.push(json!({"path": p, "module": root.module_of(&p), "ast": imported}));
    }
    let graph = json!({"entry": path, "root": root.dir_path(), "files": files,
        "models": spock_types::models(&ast), "lowered": {}});
    let names = program
        .model
        .assumptions
        .iter()
        .map(|id| program.fns.get(id.index()).map(|f| &f.name).context("unknown predicate"))
        .collect::<Result<Vec<_>>>()?;
    let options =
        Options { workers: 1, progress: false, max_distinct: Some(1), ..Options::default() };
    let failure = if program.model.assumptions_only {
        None
    } else {
        match spock_engine::check(&program, &options).outcome {
            Outcome::AssumptionViolated { name } => Some(name),
            _ => None,
        }
    };
    println!("{}", json!({"graph": graph, "model": model, "names": names, "failure": failure}));
    Ok(())
}
