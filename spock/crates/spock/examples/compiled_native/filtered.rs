//! Experimental v10. Compare the pinned child's full confined answer to
//! the frozen source. No result of the untrusted search crosses this API.
use crate::joint::{expand, merged, method, prefix_len};
use crate::plan::{Instance, Label, Occurrence};
use crate::{
    Constructor, Delivery, Duty, Envelope, Outcome, Request, Safe, Scope, Selection, Snapshot,
    WireValue, event, fields, route, session,
};
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use spock_ir::{Seen, Temporal};
use spock_syntax::ast::{ExprKind, Item, ModelEntry};
use std::time::Duration;

#[path = "filtered_imports.rs"]
mod imports;

pub(crate) const VERSION: u8 = 10;

pub(crate) fn select(s: &Snapshot) -> bool {
    let m = &s.program.model;
    !m.properties.is_empty() && (!m.constraints.is_empty() || !m.step_constraints.is_empty())
}

pub(crate) fn request<'a>(s: &'a Snapshot, entry: &str, model: &str) -> Result<Request<'a>> {
    let plan = Plan::bind(s).context("unsupported route: filtered properties")?;
    s.prepare(entry, model, Selection::Filtered(Box::new(plan)))
}

pub(crate) struct Plan {
    filters: route::Scope,
    keys: Vec<Occurrence>,
    properties: Vec<String>,
    labels: Vec<Label>,
    fairness: Vec<Instance>,
    duties: Vec<route::Duty>,
    conditional: bool,
}

// Reserve the whole guard shape. Only Recurrence.readRule and the pinned
// checker may judge the action guard or establish premise exclusion.
fn conditional(t: &Temporal) -> bool {
    let Temporal::Implies(lhs, rhs) = t else { return false };
    let Temporal::All(_, _, mut_inner) = lhs.as_ref() else { return false };
    let mut term = mut_inner.as_ref();
    while let Temporal::All(_, _, inner) = term {
        term = inner;
    }
    matches!(term, Temporal::Eventually(f) if matches!(f.as_ref(), Temporal::Always(_)))
        && matches!(rhs.as_ref(), Temporal::Always(f) if matches!(f.as_ref(), Temporal::Eventually(_)))
}

impl Plan {
    fn bind(s: &Snapshot) -> Result<Self> {
        let p = &s.program;
        let m = &p.model;
        ensure!(select(s) && m.properties.len() <= 32, "property count");
        ensure!(!p.probability_model().map_err(anyhow::Error::msg)?, "random choice");
        ensure!(m.step_properties.is_empty() && m.refinements.is_empty(), "other duties");
        ensure!(m.fairness.iter().all(|f| f.changes.is_none()), "fairness views");
        let [(_, file)] = s.trees.as_slice() else { return imports::bind(s) };
        Self::listing(s, file, prefix_len(&s.trees), merged(file, &m.name)?.into_iter(), None)
    }

    fn listing<'a>(
        s: &Snapshot,
        file: &spock_syntax::ast::File,
        offset: usize,
        entries: impl Iterator<Item = &'a ModelEntry>,
        linked_owner: Option<u32>,
    ) -> Result<Self> {
        let p = &s.program;
        let m = &p.model;
        // Keep the original positions. The v2 projection below validates
        // declarations and lowered arrays, never supplies the positions.
        let mut labels = Vec::new();
        let mut filters = Vec::new();
        let mut keys = Vec::new();
        let mut properties = Vec::new();
        let mut fairness = Vec::new();
        for (i, entry) in entries.enumerate() {
            let ModelEntry::Set { key, value, .. } = entry else { continue };
            let position = offset + i;
            let xs = match &value.kind {
                ExprKind::Seq(xs) => xs.as_slice(),
                _ => std::slice::from_ref(value),
            };
            match key.text.as_str() {
                "constraints" | "step_constraints" => {
                    let kind = if key.text == "constraints" {
                        route::Listing::Constraints
                    } else {
                        route::Listing::StepConstraints
                    };
                    for x in xs {
                        let ExprKind::Path(path) = &x.kind else { bail!("filter path") };
                        let [_, name] = path.segments.as_slice() else { bail!("filter method") };
                        filters.push(route::Label {
                            key: kind,
                            position,
                            method: name.text.clone(),
                        });
                    }
                }
                "properties" => {
                    ensure!(xs.len() == m.properties.len(), "lowered property count");
                    for (index, (x, q)) in xs.iter().zip(&m.properties).enumerate() {
                        ensure!(
                            q.span.file == 0 && q.span.lo == x.span.lo && q.span.hi == x.span.hi,
                            "property position"
                        );
                        let name = method(x);
                        // The imported case compared the written IR name before
                        // replacing import aliases with the linked reply spelling.
                        if linked_owner.is_none() && matches!(&x.kind, ExprKind::Path(_)) {
                            ensure!(name == q.name, "property method");
                        }
                        keys.push(Occurrence { position, index });
                        properties.push(name);
                    }
                }
                _ => {
                    if key.text == "fairness" {
                        fairness = expand(p, &m.fairness, position)?;
                        ensure!(xs.is_empty() == m.fairness.is_empty(), "empty fairness");
                    }
                    labels.push(Label {
                        key: key.text.clone(),
                        position,
                        methods: xs.iter().map(method).collect(),
                    });
                }
            }
        }
        ensure!(!keys.is_empty() && !filters.is_empty(), "missing listing");
        ensure!(fairness.is_empty() == m.fairness.is_empty(), "missing fairness");
        let conditional = m.properties.iter().any(|q| conditional(&q.formula));
        ensure!(!conditional || keys.len() == 1, "conditional siblings");

        let mut ordinary = file.clone();
        for item in &mut ordinary.items {
            let entries = match item {
                Item::Model(x) => &mut x.entries,
                Item::Spec(x) => &mut x.entries,
                _ => continue,
            };
            entries.retain(|e| {
                !matches!(e, ModelEntry::Set { key, .. }
                if matches!(key.text.as_str(), "properties" | "fairness"))
            });
        }
        let mut projection = p.clone();
        projection.model.properties.clear();
        projection.model.fairness.clear();
        let base = route::select(&ordinary, &m.name)
            .and_then(|r| r.bind_in(&projection, linked_owner))
            .map_err(|why| anyhow::anyhow!("filtered base {why:?}"))?;
        let route::Scope::FullConstrained(bound) = base.scope() else { bail!("no filters") };
        ensure!(
            bound.iter().map(|l| (l.key, &l.method)).eq(filters.iter().map(|l| (l.key, &l.method))),
            "lowered filters"
        );
        Ok(Self {
            filters: route::Scope::FullConstrained(filters),
            keys,
            properties,
            labels,
            fairness,
            conditional,
            duties: base.duties().to_vec(),
        })
    }
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Premise {
    Impossible,
    Witnessed,
    Unknown,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Safety {
    UnprovedByRefutation,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum Finding {
    Holds,
    ConditionalRecurrence { place: Occurrence, premise: Premise },
    Loop { place: Occurrence, path: Vec<Constructor>, back: usize, base_safety: Safety },
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Reply {
    schema_version: u8,
    request_id: String,
    model: String,
    statement: String,
    scope: Scope,
    keys: Vec<Occurrence>,
    properties: Vec<String>,
    labels: Vec<Label>,
    fairness: Vec<Instance>,
    duties: Vec<Duty>,
    search_reported_states: usize,
    finding: Finding,
}

impl Plan {
    pub(crate) fn check(&self, r: &Request<'_>, d: &Delivery) -> Result<(Box<RawValue>, u8)> {
        ensure!(r.schema_version == VERSION && r.request_id == r.id()?, "filtered identity");
        if d.status == 15 {
            let e: Envelope = serde_json::from_slice::<WireValue>(&d.body)?.object()?;
            ensure!(
                e.schema_version == VERSION
                    && e.model == r.model
                    && e.request_id == r.request_id
                    && e.statement == "NativeFiltered",
                "filtered refusal identity"
            );
            let Outcome::Refused(why) = e.outcome else { bail!("wrong filtered exit") };
            bail!("filtered refusal {:?}: {}", why.kind, why.reason);
        }
        let a: Reply = serde_json::from_slice(&d.body).context("filtered schema")?;
        // Also disallow positional arrays for records and object-encoded unit tags.
        ensure!(
            serde_json::to_value(&a)? == serde_json::from_slice::<serde_json::Value>(&d.body)?,
            "filtered shape"
        );
        ensure!(
            a.schema_version == VERSION && a.model == r.model && a.request_id == r.request_id,
            "filtered identity"
        );
        ensure!(a.scope.projection() == self.filters, "filtered scope");
        ensure!(a.keys == self.keys && a.properties == self.properties, "filtered properties");
        ensure!(a.labels == self.labels, "filtered labels");
        ensure!(a.fairness == self.fairness, "filtered fairness");
        ensure!(
            a.duties.iter().map(route::Duty::from).eq(self.duties.iter().copied()),
            "filtered duties"
        );
        let states = a.search_reported_states;
        ensure!((1..=8192.min(r.limits.max_states)).contains(&states), "filtered cover");
        let recurrence = matches!(a.finding, Finding::ConditionalRecurrence { .. });
        let statement =
            if recurrence { "RecurrenceStatementV11.Claim" } else { "ConfinedStatementV11.Claim" };
        ensure!(recurrence == self.conditional && a.statement == statement, "filtered statement");
        let code = u8::from(matches!(a.finding, Finding::Loop { .. }));
        ensure!(d.status == i32::from(code), "wrong filtered exit");
        match &a.finding {
            Finding::Loop { place, path, back, .. } => {
                ensure!(self.keys.as_slice() == [*place], "filtered loop slot");
                replay(r, path, *back)?;
            }
            finding => {
                if let Finding::ConditionalRecurrence { place, .. } = finding {
                    ensure!(self.keys.as_slice() == [*place], "recurrence slot");
                }
                Safe { scope: a.scope, duties: a.duties, states }.validate(r)?;
            }
        }
        let raw = serde_json::from_slice(&d.body)?;
        ensure!(
            r.snapshot.started.elapsed() < Duration::from_millis(r.limits.timeout_ms),
            "filtered timeout"
        );
        Ok((raw, code))
    }
}

// The VM can match raw observations through a filter. Independently
// enumerate admitted starts and changing steps, including the return.
// Implicit stutters need no Next edge. Lean decides fairness and the goal.
fn replay(r: &Request<'_>, path: &[Constructor], back: usize) -> Result<()> {
    ensure!(path.len() <= r.limits.max_states.min(r.limits.max_steps), "loop length");
    let target = path.get(back).context("loop return index")?;
    let p = &r.snapshot.program;
    let mut vm = session(r)?;
    let mut previous = None;
    for (i, state) in path.iter().chain(std::iter::once(target)).enumerate() {
        ensure!(state.k == 0, "state constructor");
        let args = fields(p, &state.a, p.state_fields())?;
        if previous.as_ref() == Some(&args) {
            continue;
        }
        if i == 0 {
            let starts = vm
                .initial_states(r.limits.max_states)
                .map_err(|_| anyhow::anyhow!("admitted starts"))?;
            ensure!(starts.iter().any(|s| s.fields == args), "excluded start");
        } else {
            let steps = vm
                .enabled_steps(r.limits.max_states)
                .map_err(|_| anyhow::anyhow!("admitted successors"))?;
            ensure!(steps.iter().any(|s| s.next_state.fields == args), "excluded or missing step");
        }
        let observation = event(i, Seen::Fields(args.iter().cloned().map(Seen::Is).collect()))?;
        ensure!(matches!(vm.push(&observation), Ok(1)), "filtered trace mismatch");
        previous = Some(args);
    }
    Ok(())
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::process::Command;
    use std::{env, fs};

    const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../");
    const NATIVE: &str = "formal/experimental/f0/frontend/compiled/native/filtered.spock";
    const RINGS: &str = "formal/experimental/f0/frontend/compiled/filtered_holds/rings.spock";
    const RULE: &str = "formal/experimental/f0/frontend/v11_recurrence/controls.spock";

    #[test]
    fn selected_and_bound_before_launch() -> Result<()> {
        let file = format!("{ROOT}{NATIVE}");
        let s = Snapshot::read(&file, "repeated")?;
        let r = request(&s, &file, "repeated")?;
        assert_eq!(r.schema_version, VERSION);
        assert_eq!(r.limits.max_states, 10000);
        assert_eq!(r.limits.max_steps, 10000);
        assert_eq!(r.limits.timeout_ms, 30000);
        let Selection::Filtered(plan) = &r.selection else { bail!("expected constrained plan") };
        let route::Scope::FullConstrained(fs) = &plan.filters else { bail!("wrong scope") };
        assert_eq!(
            fs.iter().map(|f| (f.position, f.method.as_str())).collect::<Vec<_>>(),
            [(0, "changes"), (0, "changes"), (6, "small"), (6, "valid"), (6, "small")]
        );
        assert_eq!(
            plan.keys,
            (0..3).map(|index| Occurrence { position: 1, index }).collect::<Vec<_>>()
        );
        assert_eq!(plan.properties, ["State::returns", "State::visits", "State::returns"]);
        assert_eq!(plan.fairness.len(), 2);
        let legacy = s.request(&file, "repeated").err().context("legacy unexpectedly accepted")?;
        assert!(legacy.to_string().contains("multiple properties"));
        let mut s = Snapshot::read(&file, "repeated")?;
        s.program.model.constraints.swap(0, 1);
        assert!(Plan::bind(&s).err().unwrap().to_string().contains("Lowered(Constraints)"));
        let mut s = Snapshot::read(&file, "repeated")?;
        s.program.model.properties.swap(0, 2);
        assert_eq!(Plan::bind(&s).err().unwrap().to_string(), "property position");
        let mut s = Snapshot::read(&file, "wide")?;
        assert!(s.request(&file, "wide").err().unwrap().to_string().contains("mixed duties"));
        s.program.model.properties.clear();
        assert!(!select(&s));
        let mut s = Snapshot::read(&file, "wide")?;
        s.program.model.constraints.clear();
        s.program.model.step_constraints.clear();
        assert!(!select(&s));
        Ok(())
    }

    fn changed(r: &Request<'_>, body: &[u8], code: i32, why: &str, edit: impl FnOnce(&mut Reply)) {
        let mut actual: Reply = serde_json::from_slice(body).unwrap();
        edit(&mut actual);
        let bad = Delivery { body: serde_json::to_vec(&actual).unwrap(), status: code };
        let err = bad.check(r).err().expect("published a changed reply");
        assert_eq!(err.to_string(), why);
        println!("REJECT {why}");
    }

    fn cuts(a: &mut Reply) -> &mut Vec<crate::Label> {
        let Scope::Filtered(f) = &mut a.scope else { panic!("unconstrained") };
        &mut f.filters
    }

    fn controls(entry: &str, model: &str, body: &[u8], code: i32) -> Result<()> {
        let s = Snapshot::read(entry, model)?;
        let r = request(&s, entry, model)?;
        let checked = Delivery { body: body.to_vec(), status: code }.check(&r)?;
        assert_eq!(checked.json()?, std::str::from_utf8(body)?);
        changed(&r, body, code, "filtered identity", |a| a.request_id.clear());
        changed(&r, body, code, "filtered scope", |a| a.scope = Scope::Full);
        changed(&r, body, code, "filtered scope", |a| {
            cuts(a).pop();
        });
        changed(&r, body, code, "filtered scope", |a| {
            cuts(a)[0].position += 1;
        });
        changed(&r, body, code, "filtered properties", |a| {
            a.keys[0].position += 1;
        });
        changed(&r, body, code, "filtered properties", |a| {
            a.keys.pop();
            a.properties.pop();
        });
        changed(&r, body, code, "filtered labels", |a| {
            a.labels.pop();
        });
        changed(&r, body, code, "filtered duties", |a| {
            a.duties.pop();
        });
        changed(&r, body, 1 - code, "wrong filtered exit", |_| {});
        if model == "repeated" {
            changed(&r, body, code, "filtered scope", |a| cuts(a).swap(2, 3));
            changed(&r, body, code, "filtered scope", |a| cuts(a).swap(0, 2));
            changed(&r, body, code, "filtered scope", |a| cuts(a)[3].method = "small".into());
            changed(&r, body, code, "filtered properties", |a| a.keys.swap(0, 2));
            changed(&r, body, code, "filtered properties", |a| a.properties.swap(1, 2));
            changed(&r, body, code, "filtered properties", |a| a.keys[1] = a.keys[0]);
            changed(&r, body, code, "filtered fairness", |a| a.fairness.swap(0, 1));
        }
        if model == "wide" {
            changed(&r, body, code, "filtered loop slot", |a| {
                let Finding::Loop { place, .. } = &mut a.finding else { panic!() };
                place.index += 1;
            });
            changed(&r, body, code, "loop return index", |a| {
                let Finding::Loop { back, path, .. } = &mut a.finding else { panic!() };
                *back = path.len();
            });
            changed(&r, body, code, "excluded or missing step", |a| {
                let Finding::Loop { back, path, .. } = &mut a.finding else { panic!() };
                // 0 -> 1 -> 2 is legal, but 2 cannot return to 1.
                *path = [0, 1, 2]
                    .map(|n| Constructor {
                        k: 0,
                        a: vec![WireValue(serde_json::value::to_raw_value(&n).unwrap())],
                    })
                    .into();
                *back = 1;
            });
        }
        if model == "separate" {
            changed(&r, body, code, "filtered statement", |a| {
                a.statement = "ConfinedStatementV11.Claim".into();
                a.finding = Finding::Holds;
            });
            changed(&r, body, code, "recurrence slot", |a| {
                let Finding::ConditionalRecurrence { place, .. } = &mut a.finding else { panic!() };
                place.position += 1;
            });
        }
        Ok(())
    }

    fn compare(
        digest: &str,
        file: &str,
        model: &str,
        ordinary: &str,
        expected: &str,
    ) -> Result<Delivery> {
        println!("EXPECT {file} {model} ordinary={ordinary} v10={expected}");
        let entry = std::path::Path::new(ROOT).join(file);
        let entry = entry.to_str().context("entry encoding")?;
        let stock = Command::new(env::var("ORDINARY")?)
            .args([
                "check",
                entry,
                "--model",
                model,
                "--json",
                "--no-cache",
                "--workers",
                "1",
                "--local",
                "--no-config",
            ])
            .output()?;
        let report: serde_json::Value = serde_json::from_slice(&stock.stdout)
            .with_context(|| format!("ordinary {model} {:?}", stock.status))?;
        println!("ORDINARY {model} {} {}", stock.status, report["outcome"]);
        ensure!(
            report["model"] == model && report["outcome"]["kind"] == ordinary,
            "ordinary outcome"
        );
        if ordinary == "error" {
            ensure!(
                report["outcome"]["message"].as_str().unwrap_or("").contains("not machine closed"),
                "fairness error"
            );
        }
        let native = env::var("NATIVE")?;
        let output =
            Command::new(env::var("CALLER")?).args([&native, digest, entry, model]).output()?;
        let err = String::from_utf8(output.stderr)?;
        let status = output.status.code().context("no status")?;
        println!("NATIVE {model} {status} {err}{}", String::from_utf8_lossy(&output.stdout));
        if status == 15 {
            ensure!(output.stdout.is_empty(), "refusal with verdict");
            let reason = expected.strip_prefix("refuse ").context("unexpected refusal")?;
            ensure!(err.contains(reason), "wrong refusal");
            return Ok(Delivery { body: output.stdout, status });
        }
        let a: Reply = serde_json::from_slice(&output.stdout)?;
        ensure!(
            a.schema_version == VERSION && a.model == model && err.contains(&a.request_id),
            "identity"
        );
        let Scope::Filtered(scope) = a.scope else { bail!("widened scope") };
        ensure!(!scope.filters.is_empty(), "lost filters");
        let seen = match a.finding {
            Finding::Holds => "holds",
            Finding::Loop { .. } => "loop",
            Finding::ConditionalRecurrence { premise: Premise::Impossible, .. } => "impossible",
            Finding::ConditionalRecurrence { premise: Premise::Unknown, .. } => "unknown",
            Finding::ConditionalRecurrence { premise: Premise::Witnessed, .. } => "witnessed",
        };
        ensure!(
            expected == seen && status == i32::from(seen == "loop"),
            "unexpected outcome {seen}"
        );
        if matches!(model, "repeated" | "wide" | "separate") {
            let raw = std::str::from_utf8(&output.stdout)?.trim_end();
            controls(entry, model, raw.as_bytes(), status)?;
        }
        Ok(Delivery { body: output.stdout, status })
    }

    const IMPORTS: &str =
        concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/compiled/filtered_imports");
    const IMPORTED: &str =
        concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/compiled/filtered_imports/main.spock");

    #[test]
    fn imports_bind_declarations_and_effective_slots() -> Result<()> {
        let mut s = Snapshot::read(IMPORTED, "inherited")?;
        let plan = Plan::bind(&s)?;
        let route::Scope::FullConstrained(filters) = &plan.filters else { bail!("lost scope") };
        // One valued declaration in the shared dependency, then three
        // settings from the renamed spec between the two filter lists.
        assert_eq!(
            filters.iter().map(|l| (l.position, l.method.as_str())).collect::<Vec<_>>(),
            [(1, "valid"), (1, "left"), (1, "valid"), (5, "changes")]
        );
        assert_eq!(plan.keys, [Occurrence { position: 6, index: 0 }]);
        assert_eq!(plan.properties, [format!("{IMPORTS}/goals.spock#visits")]);
        assert_eq!(plan.fairness[0].at_, Occurrence { position: 3, index: 0 });
        assert!(!plan.fairness[0].strong);
        let next = plan.labels.iter().find(|l| l.key == "next").context("spec next")?;
        assert_eq!(next.methods, [format!("{IMPORTS}/machine.spock#State::next")]);
        // Changing a file ID must fail even if a name and all offsets survive.
        let original = s.program.model.constraints[0];
        let id = original.index();
        let owner = s.program.fns[id].span.file;
        let goals = s.program.model.fairness[0].span.file;
        assert_ne!(owner, goals);
        s.program.fns[id].span.file = goals;
        assert_eq!(Plan::bind(&s).err().unwrap().to_string(), "filtered base Owner");
        s.program.fns[id].span.file = owner;
        s.program.model.fairness[0].span.file = owner;
        assert_eq!(Plan::bind(&s).err().unwrap().to_string(), "fairness occurrence");
        s.program.model.fairness[0].span.file = goals;
        s.program.files.swap(owner as usize, goals as usize);
        assert_eq!(Plan::bind(&s).err().unwrap().to_string(), "source file");
        s.program.files.swap(owner as usize, goals as usize);
        s.program.model.constraints.swap(0, 1);
        assert_eq!(Plan::bind(&s).err().unwrap().to_string(), "filtered base Lowered(Constraints)");
        s.program.model.constraints.swap(0, 1);
        s.program.model.constraints.pop();
        assert_eq!(Plan::bind(&s).err().unwrap().to_string(), "filtered base Lowered(Constraints)");
        let mut repeated = Snapshot::read(IMPORTED, "repeated_import")?;
        repeated.program.model.properties.swap(0, 1);
        assert_eq!(Plan::bind(&repeated).err().unwrap().to_string(), "property position");
        Ok(())
    }

    #[test]
    #[ignore = "requires the pinned Linux executable and ordinary Spock"]
    fn imported_properties_under_filters() -> Result<()> {
        let digest = crate::sha(&fs::read(env::var("NATIVE")?)?);
        for (model, stock, expected) in [
            ("inherited", "ok", "holds"),
            ("replaced", "property", "loop"),
            ("left_other", "property", "loop"),
            ("right_other", "ok", "holds"),
            ("explicit", "ok", "holds"),
            ("explicit_bad", "property", "loop"),
            ("repeated_import", "ok", "holds"),
        ] {
            let reply = compare(&digest, IMPORTED, model, stock, expected)?;
            let s = Snapshot::read(IMPORTED, model)?;
            let r = request(&s, IMPORTED, model)?;
            changed(&r, &reply.body, reply.status, "filtered scope", |a| {
                cuts(a).remove(0);
            });
            changed(&r, &reply.body, reply.status, "filtered properties", |a| {
                a.properties[0] = if a.properties[0].ends_with("/goals.spock#visits") {
                    format!("{IMPORTS}/machine.spock#visits")
                } else {
                    format!("{IMPORTS}/goals.spock#visits")
                };
            });
            changed(&r, &reply.body, reply.status, "filtered labels", |a| {
                let f = a.labels.iter_mut().find(|l| l.key == "fairness").unwrap();
                f.methods[0] = format!("{IMPORTS}/machine.spock#progress");
            });
            if model == "repeated_import" {
                changed(&r, &reply.body, reply.status, "filtered properties", |a| {
                    a.keys.swap(0, 1)
                });
                changed(&r, &reply.body, reply.status, "filtered scope", |a| cuts(a).swap(0, 1));
            }
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires the pinned Linux executable and ordinary Spock"]
    fn changing_only_the_import_reverses_the_answer() -> Result<()> {
        let digest = crate::sha(&fs::read(env::var("NATIVE")?)?);
        let dir = tempfile::tempdir()?;
        for file in ["machine.spock", "goals.spock", "main.spock"] {
            fs::copy(std::path::Path::new(IMPORTS).join(file), dir.path().join(file))?;
        }
        let path = dir.path().join("main.spock");
        let entry = path.to_str().context("entry")?;
        let goal = dir.path().join("goals.spock");
        let original = fs::read_to_string(&goal)?;
        let modified = original.replace("State::one", "State::two");
        assert_ne!(original, modified);
        assert_eq!(original.len(), modified.len());
        let before = Snapshot::read(entry, "inherited")?;
        let first = compare(&digest, entry, "inherited", "ok", "holds")?;
        let other = compare(&digest, entry, "replaced", "property", "loop")?;
        fs::write(&goal, modified)?;
        let after = Snapshot::read(entry, "inherited")?;
        let changed_request = request(&after, entry, "inherited")?;
        let old_request = request(&before, entry, "inherited")?;
        assert_ne!(old_request.request_id, changed_request.request_id);
        assert_eq!(first.check(&changed_request).err().unwrap().to_string(), "filtered identity");
        let replaced = Snapshot::read(entry, "replaced")?;
        assert_eq!(
            other.check(&request(&replaced, entry, "replaced")?).err().unwrap().to_string(),
            "filtered identity"
        );
        let second = compare(&digest, entry, "inherited", "property", "loop")?;
        assert_eq!(second.check(&old_request).err().unwrap().to_string(), "filtered identity");
        compare(&digest, entry, "replaced", "ok", "holds")?;
        Ok(())
    }

    #[test]
    #[ignore = "requires the pinned Linux executable and ordinary Spock"]
    fn native_properties_under_filters() -> Result<()> {
        let digest = crate::sha(&fs::read(env::var("NATIVE")?)?);
        let mut failures = Vec::new();
        let log = "spock/specs/replicated_log.spock";
        let exhausted = "refuse filtered refusal Exhausted: steps";
        for (file, model, stock, expected) in [
            (NATIVE, "narrow", "ok", "holds"),
            (NATIVE, "wide", "property", "loop"),
            (NATIVE, "strong", "ok", "holds"),
            (NATIVE, "waiting", "property", "loop"),
            // Ordinary Spock finds the fair stutter at zero first. V10
            // additionally requires a fair continuation from one.
            (NATIVE, "trapped", "property", "refuse no fair continuation"),
            (NATIVE, "repeated", "ok", "holds"),
            (NATIVE, "siblings", "property", "refuse unjudged siblings"),
            (RINGS, "short_ring", "ok", "holds"),
            (RINGS, "long_ring", "ok", "holds"),
            (RINGS, "first_bad", "property", "refuse unjudged siblings"),
            (RINGS, "last_bad", "property", "refuse unjudged siblings"),
            (RULE, "separate", "ok", "impossible"),
            (RULE, "finished", "ok", "unknown"),
            (RULE, "raw", "error", "refuse no fair continuation"),
            (RULE, "trapped", "error", "refuse no fair continuation"),
            (log, "mc", "ok", exhausted),
            (log, "exec_fair", "ok", exhausted),
            (log, "stuttering", "property", exhausted),
            (log, "insufficiently_fair_a", "property", exhausted),
            (log, "insufficiently_fair_b", "property", exhausted),
            (log, "insufficiently_fair_c", "property", exhausted),
            (log, "effectively_false_a", "ok", exhausted),
            (log, "effectively_false_b", "ok", exhausted),
            ("spock/specs/tcp.spock", "two_peers", "ok", "holds"),
            ("spock/specs/inner_sequential.spock", "mc", "ok", exhausted),
            ("spock/specs/async_termination_detection.spock", "four", "ok", exhausted),
        ] {
            if let Err(e) = compare(&digest, file, model, stock, expected) {
                eprintln!("MISMATCH {model} {e:#}");
                failures.push(model);
            }
        }
        ensure!(failures.is_empty(), "mismatches {failures:?}");
        Ok(())
    }
}
