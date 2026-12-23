//! Parent-owned input. Rebuild this independently of the child and the staged bytes.
use crate::certified_strict::search::{checker::Checker, decode, failure, invoke, observe::events};
use crate::certified_strict::{FLAG, Local, Selection, request_keys, sha256};
use anyhow::{Context, Result, anyhow, bail, ensure};
use serde_json::{Value, json};
use spock_ir::Program;
use spock_report::evidence::{Digest, Mandatory, Request, RequestInventory, Resolution};
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    process::Command,
};
use tempfile::TempDir;

pub(super) struct Call {
    file: PathBuf,
    root: Option<PathBuf>,
    model: String,
    pub options: Vec<(String, String)>,
}

impl Call {
    // Preserve the original option order. Clap has already validated the CLI, but
    // its defaulted values alone cannot reconstruct Scope.Invocation.options.
    pub fn read(
        args: &[OsString],
        paths: &[PathBuf],
        model: Option<&str>,
        root: Option<&Path>,
    ) -> Result<Self> {
        let mut tokens = args.iter().map(|s| s.to_str().context("non-UTF-8 argument"));
        ensure!(tokens.next().transpose()? == Some("check"), "expected explicit check");
        let mut seen = BTreeSet::new();
        let mut options = Vec::new();
        let mut path = None;
        while let Some(token) = tokens.next() {
            let arg = token?;
            let Some(option) = arg.strip_prefix("--") else {
                ensure!(
                    !arg.starts_with('-') && path.replace(PathBuf::from(arg)).is_none(),
                    "expected one entry"
                );
                continue;
            };
            let (name, inline) =
                option.split_once('=').map_or((option, None), |(n, v)| (n, Some(v)));
            ensure!(seen.insert(name), "repeated option {name}");
            let value = match name {
                "experimental-certified-run" | "experimental-require-certification"
                    if inline.is_none() =>
                {
                    ""
                }
                "model" | "root" => {
                    let value = match inline {
                        Some(value) => value,
                        None => tokens.next().context("missing option value")??,
                    };
                    ensure!(
                        !value.is_empty() && !value.starts_with("--"),
                        "invalid value for {name}"
                    );
                    if name == "model" {
                        ensure!(Some(value) == model, "model differs from parsed selection");
                    } else {
                        ensure!(
                            root.map(Path::as_os_str) == Some(std::ffi::OsStr::new(value)),
                            "root differs from parsed selection"
                        );
                    }
                    value
                }
                _ => bail!("unsupported engine-linked option {arg}"),
            };
            options.push((name.to_owned(), value.to_owned()));
        }
        ensure!(
            seen.contains("experimental-certified-run")
                && seen.contains(FLAG.trim_start_matches('-'))
                && seen.contains("model")
                && seen.contains("root") == root.is_some(),
            "missing strict flags, model or root"
        );
        let file = path.context("missing entry")?;
        ensure!(
            paths.len() == 1 && paths.first().map(|p| p.as_os_str()) == Some(file.as_os_str()),
            "entry differs from parsed selection"
        );
        Ok(Self {
            file,
            root: root.map(Path::to_path_buf),
            model: model.context("missing model")?.to_owned(),
            options,
        })
    }

    pub fn selection(&self) -> Result<Selection> {
        ensure!(
            self.file.is_file() && self.root.as_ref().is_none_or(|p| p.is_dir()),
            "invalid entry or root spelling"
        );
        let s = Selection::of(
            std::slice::from_ref(&self.file),
            Some(&self.model),
            self.root.as_deref(),
        )
        .map_err(failure)?;
        ensure!(
            self.file.canonicalize()? == s.path && s.root.to_str().is_some(),
            "entry resolution changed"
        );
        Ok(s)
    }
}

type Pins = BTreeMap<String, Digest>;

fn pins(directory: &Path, checker: Option<&Checker>) -> Result<Pins> {
    let mut pins = Pins::new();
    for name in ["spock", "surface_ast_dump", "build.txt"] {
        let path = directory.join(name);
        ensure!(path.symlink_metadata()?.is_file(), "invalid installed tool {name}");
        pins.insert(name.into(), sha256(&fs::read(path)?).map_err(failure)?);
    }
    if let Some(checker) = checker {
        pins.insert("checker".into(), checker.seal.clone());
    }
    Ok(pins)
}

#[derive(PartialEq)]
pub(super) struct Inputs {
    pub files: BTreeMap<String, String>,
    pub edges: Vec<Value>,
    // For a refinement the loaded program lacks the VM's initial predicate.
    // Retain it separately so both child events are compared in full.
    pub before_properties: Option<Program>,
    pub program: Program,
    pub graph: Value,
    pub inventory: RequestInventory,
}

impl Inputs {
    fn load(directory: &Path, env: &BTreeMap<String, String>, s: &Selection) -> Result<Self> {
        let local = Local::load(s).map_err(failure)?;
        let mut program = local.program;
        program.files = local.names.files.clone();
        // Reproduce the selected lowering on both snapshot and original at every recheck.
        #[cfg(feature = "experimental-p2-capture")]
        if let Some(mode) = env.get("VRAI_P2_TERMINAL") {
            program = crate::certified_strict::search::terminal_program(&program, mode)?;
        }
        program.validate()?;
        ensure!(program.total_actions == program.compute_total_actions(), "derived actions differ");
        let m = &program.model;
        // One refinement generates one step and one initial-state property.
        // Capture this shape only to report #608 against the actual VM input.
        // request_keys checks their source sites and the mapping below.
        let refinement_only = matches!(m.refinements.as_slice(), [r] if r.fairness.is_empty())
            && !m.deadlock
            && m.invariants.is_empty()
            && m.step_properties.len() == 1
            && m.properties.len() == 1;
        let invariant_only = !m.invariants.is_empty()
            && m.step_properties.is_empty()
            && m.properties.is_empty()
            && m.refinements.is_empty();
        ensure!(
            m.name == s.model
                && !local.expect_is_set
                && (invariant_only || refinement_only)
                && !m.assumptions_only
                && m.assumptions.is_empty()
                && m.constraints.is_empty()
                && m.step_constraints.is_empty()
                && m.inductive.is_empty()
                && m.fairness.is_empty()
                && m.rankings.is_empty()
                && m.closure.is_empty()
                && m.covers.is_empty()
                && m.symmetry.is_empty()
                && m.view.is_none()
                && m.terminal.is_none(),
            "outside the explicit invariant capture slice"
        );
        let key = s.model_key().map_err(failure)?;
        let requests = request_keys(&key, &program, &local.names)
            .map_err(failure)?
            .into_iter()
            .map(|key| Request { key, resolution: Resolution::Resolved })
            .collect();
        let mut mandatory = BTreeSet::from([Mandatory::Initialization, Mandatory::TypeChecks]);
        if m.deadlock {
            mandatory.insert(Mandatory::Deadlock);
        }
        let inventory = RequestInventory::new(key, requests, mandatory)
            .map_err(|e| anyhow!("request inventory: {e:?}"))?;
        let files = local.files;
        ensure!(program.files.len() == files.len(), "duplicate program files");
        for name in files.keys() {
            let path = s.root.join(name);
            ensure!(
                path.canonicalize()? == path && path.starts_with(&s.root),
                "invalid source path"
            );
        }
        let source = files.get(&s.entry).context("entry absent from lowering")?;
        let edges = Local::edges(s, source).map_err(failure)?;
        let output = invoke(
            Command::new(directory.join("surface_ast_dump"))
                .current_dir(&s.root)
                .env_clear()
                .envs(env)
                .args(["--inventory", &s.entry]),
        )?;
        ensure!(output.status.success(), "inventory exporter failed");
        let graph = decode(&output.stdout)?;
        let selected = |value: &Value| value.as_str() == Some(s.model.as_str());
        ensure!(
            graph["entry"] == s.entry
                && graph["root"] == "."
                && graph["models"]
                    .as_array()
                    .context("models")?
                    .iter()
                    .filter(|v| selected(v))
                    .count()
                    == 1
                && graph["lowered"].get(&s.model) == Some(&Value::Null),
            "export selection"
        );
        let paths = graph["files"]
            .as_array()
            .context("graph files")?
            .iter()
            .map(|item| item["path"].as_str())
            .collect::<Vec<_>>();
        ensure!(
            paths.len() == files.len() && files.keys().all(|k| paths.contains(&Some(k.as_str()))),
            "export file set"
        );
        let entries = graph["inventory"]
            .as_array()
            .context("inventory")?
            .iter()
            .filter(|item| selected(&item["model"]))
            .collect::<Vec<_>>();
        let expected = if refinement_only {
            let refinement = &m.refinements[0].name;
            json!({
                "model": s.model, "invariant": [], "step_property": [refinement],
                "temporal": [m.properties[0].name], "refinement": [refinement], "fairness": 0
            })
        } else {
            let names = inventory
                .requests()
                .iter()
                .map(|r| r.key.name.qualified())
                .collect::<Option<Vec<_>>>()
                .context("expected named invariants")?;
            json!({
                "model": s.model, "invariant": names, "step_property": [], "temporal": [],
                "refinement": [], "fairness": 0
            })
        };
        ensure!(
            matches!(entries.as_slice(), [item] if **item == expected),
            "export request order or scope"
        );
        let exports = events(&output.stderr, &files, &edges, &s.entry, true)?;
        let bindings = exports.iter().filter(|(_, value)| selected(&value[0])).collect::<Vec<_>>();
        ensure!(
            matches!(bindings.as_slice(), [event] if event.1 == json!([s.model, program.consts, program.types])),
            "export bindings"
        );
        let before_properties = if refinement_only {
            let executed = spock_engine::cert::enabled_refusal_program(&program)
                .context("outside the explicit invariant capture slice")?;
            Some(std::mem::replace(&mut program, executed))
        } else {
            None
        };
        Ok(Self { files, edges, before_properties, program, graph, inventory })
    }
}

pub(super) struct Frozen {
    pub directory: PathBuf,
    pub call: Call,
    pub selection: Selection,
    pub inputs: Inputs,
    pub snapshot: TempDir,
    pub run: String,
    pub env: BTreeMap<String, String>,
    pub argv: Vec<String>,
    pub pins: Pins,
    pub checker: Option<Checker>,
    pub provider: Option<super::checker::Contract>,
}

impl Frozen {
    #[cfg(feature = "experimental-quantified-installed")]
    pub(super) fn reviewed_tcommit(&self) -> Result<bool> {
        Ok(self.selection.entry == "tcommit.spock"
            && self.selection.model == "three_rms"
            && self.graph_digest(&self.selection.entry)?.as_str()
                == "49bdc2f8876f9ad784aefeae79dec51afaf32e825cf4b2f372488c120ec14bff")
    }

    pub fn new(directory: &Path, call: Call, selection: Selection, run: String) -> Result<Self> {
        let checker = Checker::load(directory)?;
        let pins = pins(directory, checker.as_ref())?;
        let env = BTreeMap::from([
            ("VRAI_CAPTURE".into(), run.clone()),
            ("SPOCK_VM".into(), "1".into()),
            ("SPOCK_PACK".into(), "0".into()),
            ("SPOCK_SROA".into(), "0".into()),
            ("SPOCK_FLAT".into(), "0".into()),
        ]);
        let argv = [
            "check",
            &selection.entry,
            "--root",
            ".",
            "--model",
            &selection.model,
            "--workers",
            "1",
            "--local",
            "--no-config",
            "--no-cache",
            "--no-gpu",
            "--ignore-expect",
            "--json",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect();
        let inputs = Inputs::load(directory, &env, &selection)?;
        let snapshot = tempfile::tempdir()?;
        for (name, text) in &inputs.files {
            ensure!(
                Path::new(name).components().all(|c| matches!(c, std::path::Component::Normal(_))),
                "unsafe snapshot name"
            );
            let path = snapshot.path().join(name);
            fs::create_dir_all(path.parent().context("snapshot path")?)?;
            fs::write(path, text)?;
        }
        let mut frozen = Self {
            directory: directory.to_owned(),
            call,
            selection,
            inputs,
            snapshot,
            run,
            env,
            argv,
            pins,
            checker,
            provider: None,
        };
        frozen.check_snapshot()?;
        if let Some(checker) = &frozen.checker {
            frozen.provider = checker.select(&frozen)?;
        }
        // Preflight selects the provider before lowering. Neither the mode nor the
        // source identity is inherited from the caller. Failure has no second route.
        #[cfg(feature = "experimental-p2-installed")]
        {
            use crate::certified_strict::search::checker::Contract;
            #[cfg(feature = "experimental-handshake-installed")]
            let handshake = Contract::Handshake;
            #[cfg(not(feature = "experimental-handshake-installed"))]
            let handshake = Contract::Recording;
            let graph = frozen.graph_digest(&frozen.selection.entry)?;
            let mode = match (frozen.inputs.program.model.deadlock, frozen.selection.model.as_str())
            {
                (true, name)
                    if frozen.provider == Some(handshake)
                        && crate::certified_strict::search::reviewed_closure(
                            name,
                            graph.as_str(),
                        ) =>
                {
                    Some("1")
                }
                #[cfg(feature = "experimental-multi-issuer")]
                (false, _) if frozen.provider == Some(Contract::TCommit) => Some("quantified"),
                #[cfg(all(
                    feature = "experimental-quantified-installed",
                    not(feature = "experimental-multi-issuer")
                ))]
                (false, _)
                    if frozen.provider == Some(Contract::Recording)
                        && frozen.reviewed_tcommit()? =>
                {
                    Some("quantified")
                }
                _ => None,
            };
            if let Some(mode) = mode {
                frozen.inputs.program = crate::certified_strict::search::terminal_program(
                    &frozen.inputs.program,
                    mode,
                )?;
                frozen.env.insert("VRAI_P2_TERMINAL".into(), mode.into());
                frozen.check_snapshot()?;
            }
        }
        Ok(frozen)
    }

    fn check_snapshot(&self) -> Result<()> {
        let root = self.snapshot.path().canonicalize()?;
        let s = Selection {
            path: root.join(&self.selection.entry),
            root,
            entry: self.selection.entry.clone(),
            model: self.selection.model.clone(),
        };
        ensure!(Inputs::load(&self.directory, &self.env, &s)? == self.inputs, "snapshot changed");
        ensure!(
            pins(&self.directory, Checker::load(&self.directory)?.as_ref())? == self.pins,
            "installation changed"
        );
        Ok(())
    }

    pub fn recheck(&self) -> Result<()> {
        let original = self.call.selection()?;
        ensure!(
            original.root == self.selection.root
                && original.path == self.selection.path
                && Inputs::load(&self.directory, &self.env, &original)? == self.inputs,
            "original inputs changed"
        );
        self.check_snapshot()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strict_parent_requires_one_matching_model_and_preserves_written_order() {
        let parse = |opts: &[&str]| {
            let args = ["check", "case.spock"]
                .into_iter()
                .chain(opts.iter().copied())
                .map(OsString::from)
                .collect::<Vec<_>>();
            Call::read(&args, &[PathBuf::from("case.spock")], Some("m"), None)
        };
        let run = "--experimental-certified-run";
        let call = parse(&[FLAG, "--model=m", run]).unwrap();
        assert_eq!(
            call.options,
            [
                ("experimental-require-certification".to_owned(), String::new()),
                ("model".to_owned(), "m".to_owned()),
                ("experimental-certified-run".to_owned(), String::new()),
            ]
        );
        for args in [
            vec![run, FLAG],
            vec![run, FLAG, "--model", "other"],
            vec![run, FLAG, "--model=m", "--model=m"],
            vec![run, FLAG, "--model=m", "--experimental-certify"],
            vec![run, FLAG, "--model=m", "--no-cache"],
            vec![run, "--model=m"],
        ] {
            assert!(parse(&args).is_err(), "accepted {args:?}");
        }
    }
}
