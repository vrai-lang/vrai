//! Independent comparison of declared ranking proofs with the request
//! graph and the engine's lowering. Unsupported shapes keep the old routes.
use crate::source_certificate::{Disposition, Engine, Invariants, Model, Place, Reply, last};
use serde::{Deserialize, Serialize};
use serde_json::Value;

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(super) struct Proof {
    digest: String,
    request: Place,
    spec: Vec<String>,
    map: Vec<String>,
    fairness: usize,
    goal: Place,
    rankings: usize,
    index: usize,
    rank: String,
    helper: String,
    property: Option<(usize, (usize, String))>,
}

pub(super) struct Expected {
    proof: Proof,
    constraints: Vec<(String, usize)>,
    inductive: usize,
}

fn path(value: &Value) -> Option<Vec<String>> {
    value["segments"].as_array()?.iter().map(|v| Some(v["text"].as_str()?.to_owned())).collect()
}

fn expr(value: &Value) -> Option<Vec<String>> {
    path(&value["kind"]["Path"])
}

/// Settings read by the state checker itself. Each statement must account
/// for the rest, even when lowering erases a declaration such as expect = ok.
pub(super) fn state_entry(entry: &Value) -> bool {
    matches!(
        entry_key(entry),
        Some(
            ("Const" | "Atoms" | "Type", _)
                | ("Set", "init" | "next" | "assumptions" | "invariants" | "deadlock" | "terminal")
        )
    )
}

pub(super) fn constraints(slots: &[&Value], m: &spock_ir::Model) -> Option<Vec<(String, usize)>> {
    let setting = |key: &str| slots.iter().position(|e| e["Set"]["key"]["text"] == key);
    let value = |i: usize| Some(&slots.get(i)?["Set"]["value"]);
    let mut constraints = Vec::new();
    for (key, count) in
        [("constraints", m.constraints.len()), ("step_constraints", m.step_constraints.len())]
    {
        let Some(i) = setting(key) else {
            if count != 0 {
                return None;
            }
            continue;
        };
        // V11Constrain.listed accepts a bare path as a singleton, never an empty list.
        let v = value(i)?;
        let len = match sequence(v) {
            Some(xs) => xs.len(),
            None if expr(v).is_some() => 1,
            None => return None,
        };
        if len == 0 || len != count {
            return None;
        }
        constraints.extend(std::iter::repeat_n((key.to_owned(), i), count));
    }
    constraints.sort_by_key(|s| s.1);
    Some(constraints)
}

fn sequence(value: &Value) -> Option<&[Value]> {
    Some(value["kind"]["Seq"].as_array()?.as_slice())
}

fn entries<'a>(file: &'a Value, kind: &str, name: &str) -> Option<&'a Value> {
    file["ast"]["items"].as_array()?.iter().find_map(|item| {
        let item = item.get(kind)?;
        (item["name"]["text"] == name).then_some(item)
    })
}

fn spec<'a>(files: &'a [Value], name: &[String]) -> Option<&'a [Value]> {
    let (id, module) = name.split_last()?;
    let file = if module.is_empty() {
        files.first()?
    } else {
        files.iter().find(|f| f["module"] == module.join("::"))?
    };
    Some(entries(file, "Spec", id)?["entries"].as_array()?.as_slice())
}

// Match F0.Modules.key before opening any included spec.
fn entry_key(entry: &Value) -> Option<(&str, &str)> {
    let (kind, body) = entry.as_object()?.iter().next()?;
    let name = match kind.as_str() {
        "Set" => body["key"]["text"].as_str()?,
        "Const" => body["name"]["text"].as_str()?,
        "Atoms" => body["ty"]["text"].as_str()?,
        "Spec" | "Refines" | "Type" => "",
        _ => return None,
    };
    Some((kind, name))
}

// Keep inherited positions separate from the linker's prepended constants.
pub(super) fn slots<'a>(files: &'a [Value], name: &str) -> Option<Vec<&'a Value>> {
    let file = files.first()?;
    let mut chain = Vec::new();
    let mut current = entries(file, "Model", name)?;
    loop {
        if chain.len() >= file["ast"]["items"].as_array()?.len() {
            return None;
        }
        chain.push(current);
        if current["base"].is_null() {
            break;
        }
        current = entries(file, "Model", current["base"]["text"].as_str()?)?;
    }
    let mut result = Vec::new();
    // Frontend.Integrated.modules bypasses linking for an ordinary single unit.
    // A local spec also invokes ModuleResolve, which prepends its bindings.
    let items = file["ast"]["items"].as_array()?;
    if files.len() > 1 || items.iter().any(|i| i.get("Spec").is_some() || i.get("Use").is_some()) {
        for f in files {
            for item in f["ast"]["items"].as_array()? {
                if !item["Const"]["value"].is_null() {
                    result.push(item);
                }
                if let Some(givens) = item["Use"]["givens"].as_array() {
                    result.extend(givens.iter().filter(|g| g.get("Const").is_some()));
                }
            }
        }
    }
    let mut inherited = Vec::new();
    for model in chain.into_iter().rev() {
        let own = model["entries"].as_array()?;
        if own.iter().any(|e| e.get("Spec").is_some()) {
            // Explicit init/next/fairness alongside spec is a conflicting declaration.
            inherited.retain(|(key, _)| !matches!(key, ("Set", "init" | "next" | "fairness")));
        }
        for entry in own {
            let key = entry_key(entry)?;
            if let Some((_, old)) = inherited.iter_mut().find(|(k, _)| *k == key) {
                *old = entry;
            } else {
                inherited.push((key, entry));
            }
        }
    }
    for (_, entry) in inherited {
        if let Some(include) = entry.get("Spec") {
            result.extend(spec(files, &path(&include["spec"])?)?);
        } else {
            result.push(entry);
        }
    }
    Some(result)
}

fn level(value: &Value) -> Option<(Vec<String>, Vec<String>, Vec<String>)> {
    let [target, case] = value["kind"]["Call"]["args"].as_array()?.as_slice() else { return None };
    let [pair] = sequence(&case["value"])? else { return None };
    let [rank, helper] = pair["kind"]["Tuple"].as_array()?.as_slice() else { return None };
    Some((expr(&target["value"])?, expr(rank)?, expr(helper)?))
}

/// A companion to projected state safety, never the symbolic leads-to result.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(super) struct Selection {
    model: String,
    fairness: usize,
    properties: usize,
    property_index: usize,
    position: usize,
    index: usize,
    property: String,
    eventuality: String,
    rank: String,
    helper: String,
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
enum Outcome {
    #[serde(rename = "RankingStatementV11.Eventually.Certified")]
    Certified,
    #[serde(rename = "RankingStatementV11.Eventually.Failed")]
    Failed,
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub(super) struct Projected {
    request: String,
    selection: Selection,
    statement: Outcome,
}

pub(super) struct Projection {
    pub selection: Selection,
    omitted: Vec<(String, usize)>,
    constraints: Vec<(String, usize)>,
}

fn listed(value: &Value) -> &[Value] {
    sequence(value).unwrap_or_else(|| std::slice::from_ref(value))
}

/// The first single-level ranking of a unique named eventuality with the
/// model's sole weak helper. Use inherited slots, not lowered list offsets.
pub(super) fn projection(graph: &Value, read: &Model) -> Option<Projection> {
    let m = &read.program.model;
    let [fair] = m.fairness.as_slice() else { return None };
    if m.rankings.is_empty() || fair.strong || !fair.binders.is_empty() || fair.changes.is_some() {
        return None;
    }
    let slots = slots(graph["files"].as_array()?, &m.name)?;
    let mut omitted = Vec::new();
    for (i, slot) in slots.iter().enumerate() {
        if state_entry(slot) {
            continue;
        }
        match entry_key(slot)? {
            ("Set", key @ ("fairness" | "properties" | "rankings")) => {
                omitted.push((key.to_owned(), i))
            }
            ("Set", "constraints" | "step_constraints") => {}
            _ => return None,
        }
    }
    let at = |key: &str| omitted.iter().find(|(k, _)| k == key).map(|(_, i)| *i);
    let value = |i: usize| Some(&slots.get(i)?["Set"]["value"]);
    let fairness = at("fairness")?;
    let properties = at("properties")?;
    let position = at("rankings")?;
    let [condition] = listed(value(fairness)?) else { return None };
    let [arg] = condition["kind"]["Call"]["args"].as_array()?.as_slice() else { return None };
    let action = expr(&arg["value"])?;
    let helper = &read.program.actions.get(fair.action.index())?.name;
    let ranks = listed(value(position)?);
    let names = listed(value(properties)?).iter().map(expr).collect::<Option<Vec<_>>>()?;
    if omitted.len() != 3
        || action.join("::") != *helper
        || ranks.len() != m.rankings.len()
        || names.len() != m.properties.len()
        || names.iter().zip(&m.properties).any(|(n, p)| n.join("::") != p.name)
    {
        return None;
    }
    let candidate = |(index, entry): (usize, &Value)| {
        let (target, rank, help) = level(entry)?;
        let [owner, property] = target.as_slice() else { return None };
        let [who, function] = rank.as_slice() else { return None };
        let property_index = names.iter().position(|n| n == &target)?;
        let prop = m.properties.get(property_index)?;
        let spock_ir::Temporal::Eventually(body) = &prop.formula else { return None };
        let spock_ir::Temporal::State(goal, args) = body.as_ref() else { return None };
        let goal = &read.program.fns.get(goal.index())?.name;
        let qualified = rank.join("::");
        if !args.is_empty()
            || owner != who
            || help != action
            || action.first()? != owner
            || !read.program.fns.iter().any(|f| f.name == qualified)
            || m.rankings.get(index)?.property != prop.name
            || names.iter().filter(|n| **n == target).count() != 1
            || m.rankings.iter().filter(|r| r.property == prop.name).count() != 1
        {
            return None;
        }
        Some(Selection {
            model: m.name.clone(),
            fairness,
            properties,
            property_index,
            position,
            index,
            property: property.clone(),
            eventuality: goal.strip_prefix(&format!("{owner}::"))?.to_owned(),
            rank: function.clone(),
            helper: last(helper).to_owned(),
        })
    };
    let selection = ranks.iter().enumerate().find_map(candidate)?;
    Some(Projection { selection, omitted, constraints: constraints(&slots, m)? })
}

pub(super) fn check_projection(reply: &Reply, expected: Option<&Projection>) -> anyhow::Result<()> {
    let Some(proof) = &reply.attested.projected_rank else {
        anyhow::ensure!(
            expected.is_none()
                || !matches!(reply.result, Disposition::VerifiedProjected { .. })
                || reply.statement()? != Some(crate::source_certificate::Statement::Source),
            "missing projected ranking"
        );
        return Ok(());
    };
    let Some(expected) = expected else { anyhow::bail!("unexpected projected ranking") };
    let Disposition::VerifiedProjected { engine: Engine::Finite, scope, .. } = &reply.result else {
        anyhow::bail!("projected ranking strategy drift")
    };
    anyhow::ensure!(
        proof.selection == expected.selection
            && proof.request == reply.sent
            && scope.omitted == expected.omitted
            && scope.constraints == expected.constraints
            && scope.pending.is_empty(),
        "projected ranking drift"
    );
    Ok(())
}

pub(super) fn expected(graph: &Value, name: &str, read: &Model) -> Option<Expected> {
    let m = &read.program.model;
    if m.rankings.is_empty()
        || !read.constrained()
        || m.inductive.is_empty()
        || read.reduced()
        || !read.listed().is_empty()
        || read.declares_hidden
        || m.view.is_some()
        || !m.covers.is_empty()
        || m.terminal.is_some()
        || m.inputs.is_some()
        || m.log.is_some()
    {
        return None;
    }
    let [request] = read.requests.as_slice() else { return None };
    let [refinement] = m.refinements.as_slice() else { return None };
    let [goal] = refinement.fairness.as_slice() else { return None };
    let [fair] = m.fairness.as_slice() else { return None };
    if [goal, fair].iter().any(|c| c.strong || !c.binders.is_empty() || c.changes.is_some()) {
        return None;
    }
    let files = graph["files"].as_array()?;
    let slots = slots(files, name)?;
    let setting = |key: &str| slots.iter().position(|e| e["Set"]["key"]["text"] == key);
    if setting("expect").is_some() {
        return None;
    }
    let value = |i: usize| Some(&slots.get(i)?["Set"]["value"]);
    let position = slots.iter().position(|e| e.get("Refines").is_some())?;
    let [entry] = slots.get(position)?["Refines"]["refinements"].as_array()?.as_slice() else {
        return None;
    };
    let target = path(&entry["spec"])?;
    let map = path(&entry["map"])?;
    if target.last()? != last(&request.target) || map.last()? != last(read.name(request.map)) {
        return None;
    }
    let goal_pos =
        spec(files, &target)?.iter().position(|e| e["Set"]["key"]["text"] == "fairness")?;
    let rankings = setting("rankings")?;
    let levels = sequence(value(rankings)?)?.iter().map(level).collect::<Option<Vec<_>>>()?;
    let index = levels.iter().position(|l| l.0 == target)?;
    let (_, rank, helper) = levels.get(index)?;
    let action = read.program.actions.get(fair.action.index())?;
    if levels.len() != m.rankings.len()
        || levels.len() != read.properties().len() + 1
        || helper.last()? != last(&action.name)
        || levels.iter().any(|l| &l.1 != rank || &l.2 != helper)
        || m.rankings.get(index)?.property
            != m.properties.get(request.init_property.checked_add(1)?)?.name
    {
        return None;
    }
    let property = match read.properties().as_slice() {
        [] if setting("properties").is_none() => None,
        [only] => {
            let pos = setting("properties")?;
            let [decl] = sequence(value(pos)?)? else { return None };
            let named = expr(decl)?;
            let at = levels.iter().position(|l| l.0 == named)?;
            let property = &m.properties.get(*only)?.name;
            if at == index
                || last(property) != named.last()?
                || m.rankings.get(at)?.property != *property
            {
                return None;
            }
            Some((pos, (at, named.last()?.clone())))
        }
        _ => return None,
    };
    let constraints = constraints(&slots, m)?;
    let proof = Proof {
        digest: String::new(),
        request: Place { position, index: request.occurrence },
        spec: target,
        map,
        fairness: setting("fairness")?,
        goal: Place { position: goal_pos, index: 0 },
        rankings,
        index,
        rank: rank.last()?.clone(),
        helper: helper.last()?.clone(),
        property,
    };
    Some(Expected { proof, constraints, inductive: setting("inductive")? })
}

pub(super) fn agrees(reply: &Reply, mut expected: Expected) -> anyhow::Result<()> {
    let a = &reply.attested;
    let Disposition::VerifiedFullConstrained { engine: Engine::Induction, scope, .. } =
        &reply.result
    else {
        anyhow::bail!("spec ranking strategy drift")
    };
    expected.proof.digest.clone_from(&reply.sent);
    anyhow::ensure!(
        a.spec_rank.as_ref() == Some(&expected.proof)
            && matches!(a.receipt.as_ref().and_then(|r| r.invariants), Some(Invariants::Declared))
            && a.inductive.as_ref().is_some_and(|i| i.position == expected.inductive)
            && a.hidden.is_none()
            && a.continuation.is_none()
            && a.omissions.is_none()
            && scope.constraints == expected.constraints
            && scope.pending.is_empty()
            && scope.omitted.is_empty(),
        "spec ranking obligation drift"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_certificate::{
        Attested, Disk, Entry, Receipt, Scope, Semantics, SourceRoot, Statement, Steps, complete,
        graph, load,
    };

    fn countdown(extra: &str) -> Option<Expected> {
        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../formal/experimental/f0/frontend/v11_ranked_map/controls/countdown.spock"
        );
        let text = std::fs::read_to_string(path).unwrap() + extra;
        let root = SourceRoot::infer_on_disk(path).unwrap();
        let input = Entry { path, source: &text, root: &root, files: &Disk };
        let read = load(input, "child").unwrap();
        expected(&graph(input, "child").unwrap(), "child", &read)
    }

    #[test]
    fn a_local_spec_still_runs_the_module_linker() {
        let child = countdown("const TOP: Int = 3; model child { ..countdown; }").unwrap();
        assert_eq!(child.constraints, [("constraints".into(), 6)]);
        assert_eq!(child.proof.request.position, 7);
    }

    #[test]
    fn spec_rank_inherits_the_slot_of_an_overridden_refinement() {
        let child = countdown(
            "spec other { init = Counter::start; next = Counter::tick;
                fairness = [weakly_fair(Counter::tick)]; }
             model child { ..countdown;
                refines = [other via Counter::image];
                rankings = [ranking(other, [(Counter::remaining, Counter::tick)])]; }",
        )
        .expect("the new target should occupy the inherited request slot");
        assert_eq!(child.proof.spec, ["other"]);
        assert_eq!(child.proof.request.position, 6);
        assert_eq!(child.proof.rankings, 7);
    }

    #[test]
    fn projected_receipt_binds_the_inherited_rank_and_all_omissions() {
        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../formal/experimental/f0/frontend/v11/controls/ranking_eventually.spock"
        );
        let text = std::fs::read_to_string(path).unwrap();
        let root = SourceRoot::infer_on_disk(path).unwrap();
        let input = Entry { path, source: &text, root: &root, files: &Disk };
        let read = load(input, "constant").unwrap();
        let expected = projection(&graph(input, "constant").unwrap(), &read).unwrap();
        let sent = "ab".repeat(32);
        let proof = Projected {
            request: sent.clone(),
            statement: Outcome::Failed,
            selection: Selection {
                model: "constant".into(),
                fairness: 3,
                properties: 4,
                property_index: 0,
                position: 5,
                index: 0,
                property: "finishes".into(),
                eventuality: "done".into(),
                rank: "flat".into(),
                helper: "advance".into(),
            },
        };
        let reply = Reply {
            grade: None,
            engine_unanswered: false,
            sent: sent.clone(),
            result: Disposition::VerifiedProjected {
                engine: Engine::Finite,
                semantics: Semantics::Current,
                scope: Scope {
                    constraints: vec![],
                    pending: vec![],
                    omitted: vec![
                        ("fairness".into(), 3),
                        ("properties".into(), 4),
                        ("rankings".into(), 5),
                    ],
                },
                temporal: None,
                past: None,
                branching: None,
                chances: None,
                confined: None,
                fair: None,
                behavior: None,
                step_properties: None,
                handlers: None,
                generics: None,
                refinements: None,
            },
            attested: Attested {
                projected_rank: Some(proof.clone()),
                receipt: Some(Receipt {
                    trace: None,
                    excluded_successor: None,
                    request: sent.clone(),
                    statement: Statement::Source.claim().into(),
                    conditional_recurrence: None,
                    fair_reach: None,
                    invariants: None,
                    continuation: None,
                }),
                ..Attested::default()
            },
        };
        let accept = |wire: &Value| -> anyhow::Result<()> {
            let decoded = Reply::read(&serde_json::to_vec(wire)?, sent.clone())?;
            decoded.attests()?;
            check_projection(&decoded, Some(&expected))?;
            complete(&decoded.result, &decoded.attested, &read)
        };
        accept(&reply.reported()).unwrap();
        assert!(check_projection(&reply, None).is_err());
        for change in [
            (|p: &mut Projected| p.request.clear()) as fn(&mut Projected),
            |p| p.selection.model = "decreasing".into(),
            |p| p.selection.property = "other".into(),
            |p| p.selection.eventuality = "other".into(),
            |p| p.selection.rank = "distance".into(),
            |p| p.selection.helper = "next".into(),
            |p| p.selection.position += 1,
            |p| p.selection.index += 1,
            |p| p.selection.property_index += 1,
            |p| p.selection.properties += 1,
            |p| p.selection.fairness += 1,
        ] {
            let mut changed = proof.clone();
            change(&mut changed);
            let mut wire = reply.reported();
            wire["projected_rank"] = serde_json::json!(changed);
            wire["receipt"]["projected_rank"] = serde_json::json!(changed);
            assert!(accept(&wire).is_err(), "{changed:?}");
        }
        let mut wire = reply.reported();
        wire["receipt"].as_object_mut().unwrap().remove("projected_rank");
        assert!(accept(&wire).is_err());
        wire.as_object_mut().unwrap().remove("projected_rank");
        assert!(accept(&wire).is_err());
        for field in ["rank", "eventuality", "index", "position", "extra"] {
            let mut wire = reply.reported();
            let selection = wire["projected_rank"]["selection"].as_object_mut().unwrap();
            if selection.remove(field).is_none() {
                selection.insert(field.into(), Value::Bool(true));
            }
            wire["receipt"]["projected_rank"] = wire["projected_rank"].clone();
            assert!(accept(&wire).is_err(), "{field}");
        }
        let mut shifted = reply.reported();
        shifted["scope"]["omitted"][2][1] = Value::from(6);
        assert!(accept(&shifted).is_err());
    }

    #[test]
    fn spec_rank_declines_even_an_empty_hidden_declaration() {
        assert!(countdown("model child { ..countdown; }").is_some());
        assert!(countdown("model child { ..countdown; hidden = []; }").is_none());
        assert!(countdown("model mid { ..countdown; } model child { ..mid; }").is_some());
        let inherited = "model mid { ..countdown; hidden = []; } model child { ..mid; }";
        assert!(countdown(inherited).is_none());
    }

    #[test]
    fn spec_rank_declines_an_unrelated_expectation_before_replay() {
        assert!(countdown("model child { ..countdown; }").is_some());
        assert!(countdown("model child { ..countdown; expect = ok; }").is_none());
    }

    #[test]
    fn spec_rank_receipt_requires_every_occurrence_and_declared_invariant() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../spock/specs/ewd998.spock");
        let text = std::fs::read_to_string(path).unwrap();
        let root = SourceRoot::infer_on_disk(path).unwrap();
        let input = Entry { path, source: &text, root: &root, files: &Disk };
        let model = "small_live";
        let read = load(input, model).unwrap();
        let source = graph(input, model).unwrap();
        let asked =
            || expected(&source, model, &read).expect("the two source levels should resolve");
        let sent = String::from("sent");
        let proof = Proof {
            digest: sent.clone(),
            request: Place { position: 12, index: 0 },
            spec: vec!["async_termination_detection".into(), "main".into()],
            map: vec!["State".into(), "as_td".into()],
            fairness: 5,
            goal: Place { position: 2, index: 0 },
            rankings: 13,
            index: 0,
            rank: "rank".into(),
            helper: "system".into(),
            property: Some((11, (1, "liveness".into()))),
        };
        let mut reply = Reply {
            grade: None,
            result: Disposition::VerifiedFullConstrained {
                engine: Engine::Induction,
                semantics: Semantics::Current,
                scope: Scope {
                    constraints: vec![("constraints".into(), 9)],
                    omitted: vec![],
                    pending: vec![],
                },
                step_properties: None,
                handlers: None,
                generics: None,
                refinements: None,
                confined: None,
            },
            attested: Attested {
                receipt: Some(Receipt {
                    trace: None,
                    excluded_successor: None,
                    request: sent.clone(),
                    statement: Statement::SpecRank.claim().into(),
                    conditional_recurrence: None,
                    fair_reach: None,
                    invariants: Some(Invariants::Declared),
                    continuation: None,
                }),
                inductive: Some(Steps {
                    position: 8,
                    names: vec!["type_ok".into(), "inv".into(), "qb".into()],
                }),
                spec_rank: Some(proof.clone()),
                ..Attested::default()
            },
            sent,
            engine_unanswered: false,
        };
        reply.attests().unwrap();
        agrees(&reply, asked()).unwrap();
        complete(&reply.result, &reply.attested, &read).unwrap();
        for change in [
            |p: &mut Proof| p.digest.clear(),
            |p: &mut Proof| p.map.clear(),
            |p: &mut Proof| p.spec.clear(),
            |p: &mut Proof| p.goal.index += 1,
            |p: &mut Proof| p.request.position += 1,
            |p: &mut Proof| p.fairness += 1,
            |p: &mut Proof| p.helper.clear(),
            |p: &mut Proof| p.rank = "round".into(),
            |p: &mut Proof| p.index = 1,
            |p: &mut Proof| p.property = None,
        ] {
            let mut bad = proof.clone();
            change(&mut bad);
            reply.attested.spec_rank = Some(bad);
            assert!(agrees(&reply, asked()).is_err());
        }
        reply.attested.spec_rank = Some(proof);
        if let Disposition::VerifiedFullConstrained { scope, .. } = &mut reply.result {
            scope.constraints.clear();
        }
        assert!(agrees(&reply, asked()).is_err());
    }
}
