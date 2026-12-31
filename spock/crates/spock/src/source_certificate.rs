//! Checkout-local experiment. Independent source proof and optional post-hoc test grade.
use crate::{CheckArgs, Cli};
use clap::{CommandFactory, parser::ValueSource};
use serde::{Deserialize, Serialize};
use serde_json::json;
use sha2::{Digest as _, Sha256};
use spock_engine::{Ending, ErrorKind, Options, Outcome, StateEvidence};
use spock_ir::{ActionId, BranchFormula, BranchOp, Giver, TypeDefKind, Value, positional};
use spock_types::{Constants, Disk, Entry, Expect, RefinementRequest, SourceRoot};
use std::process::{Command, ExitCode, Stdio};

mod excluded;
mod fair_deadline;
mod fair_past;
mod fair_reach;
mod grade;
pub(crate) mod prove;
mod run_limits;
mod spec_rank;
use run_limits::{Limits, Run};

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
enum Engine {
    Induction,
    Finite,
}

/// The position and names of step properties, inductive predicates or hidden actions.
#[derive(Clone, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Steps {
    position: usize,
    names: Vec<String>,
}

#[derive(Clone, Deserialize, Serialize, PartialEq, Eq)]
enum TraceEvidence {
    #[serde(rename = "declaration only")]
    DeclarationOnly,
}

/// Ordered settings and the effective ownership of every action called under next.
/// The log entry names just the decoder. Nothing here witnesses a replay.
#[derive(Clone, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct TraceDeclarations {
    evidence: TraceEvidence,
    hidden: Option<Steps>,
    inputs: Option<Steps>,
    environment: Option<Steps>,
    log: Option<Steps>,
    owners: Vec<(String, Giver)>,
}

/// One entry of `refines`, by its occurrence: the position of the setting in the model, and its place in
/// the list from 0. Equal entries differ in nothing else.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Refinement {
    position: usize,
    index: usize,
    spec: Vec<String>,
    map: Vec<String>,
    standing: Standing,
    /// The outcome does not decide this one, so the scope lists it as pending.
    open: bool,
}

/// What the proof makes of an entry. Only a selected one is judged.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
enum Standing {
    Selected,
    /// The spec has a fairness condition. [`Fair`] says whether the claim decides it.
    Fair,
    /// Lean has no meaning for something that the map or the spec reaches.
    Unsupported(String),
    /// A symbolic proof that was not asked for them judges none.
    Unasked,
}

/// What a claim says of `properties`: every entry with what became of it, and the behavior on which one of
/// them fails. A receipt without this decides none of them, and lists the setting as omitted.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Temporal {
    /// The digest of the request that the claim answers.
    request: String,
    properties: Vec<Property>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    lasso: Option<Lasso>,
}

/// One entry of `properties`, by its occurrence. A selected one stays open too if no proof was found, or if
/// another one fails.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Property {
    position: usize,
    index: usize,
    standing: Judging,
    open: bool,
}

/// What the proof makes of an entry. Only a selected one is judged.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
enum Judging {
    Selected,
    /// The model has constraints.
    Constrained,
    /// The model has a symmetry.
    Reduced,
    /// Lean has no meaning for the fairness of the model, which every property is about.
    Unfair(String),
    /// Lean has no meaning for the property.
    Unsupported(String),
}

/// What a claim says of `properties` if it decides one about the past or a deadline: every entry, the older kinds too.
/// It takes the place of [`Temporal`]. Deadlines and refutations still require finite evidence.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Past {
    /// The digest of the request that the claim answers.
    request: String,
    properties: Vec<Recalled>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    lasso: Option<Lasso>,
}

/// The same if it decides one of branching time. The proof lists the states of the model also if one fails, so then the
/// model is safe and every refinement that is judged holds. A claim that decides one about chances says the same, of entries
/// that are all about chances, and a start shows a failure.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Branching {
    request: String,
    properties: Vec<Recalled>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    failing: Option<Failing>,
}

/// What shows that such a property fails, by the states ([`named_state`]).
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
enum Failing {
    /// A start where the formula is false. No single behavior shows that no path does something.
    Start(serde_json::Value),
    /// For `always_branch(p)`: from a start to a state where `p` is false, first state first.
    Path(Vec<serde_json::Value>),
    /// For `inevitably(p)`: a behavior with `p` nowhere on it.
    Run(Lasso),
}

/// One entry of those. With `asks` it is judged by the reader of the past and of deadlines or by the one of branching
/// time, and `standing` has why the oldest one leaves it alone.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Recalled {
    position: usize,
    index: usize,
    standing: Judging,
    asks: Option<Asks>,
    open: bool,
}

/// What a property asks that no older statement judges.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
enum Asks {
    Past,
    /// At most how many steps that change the state.
    Within(u32),
    /// Operators of branching time, one inside another too, with or without a bound. None asks for a fair path.
    Branching,
    /// What the chance to reach a state is, for all positive weights and every scheduler, or some.
    AlmostSurely,
    PositivelyAll,
    PositivelyExists,
}

/// Which statement judges a property that the oldest reader has no meaning for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reader {
    Past,
    Branching,
    Chances,
}

impl Reader {
    /// Whether a claim by this one may decide what `other` judges. A model with a property about chances has no other kind.
    fn takes(self, other: Self) -> bool {
        self == other || self == Self::Branching && other == Self::Past
    }

    fn about(self) -> &'static str {
        match self {
            Self::Past => "the past",
            Self::Branching => "branching time",
            Self::Chances => "chances",
        }
    }
}

impl Asks {
    fn reader(self) -> Reader {
        match self {
            Self::Past | Self::Within(_) => Reader::Past,
            Self::Branching => Reader::Branching,
            Self::AlmostSurely | Self::PositivelyAll | Self::PositivelyExists => Reader::Chances,
        }
    }

    /// Whether Lean may say this of a property of which the engine's formula says `self`. A deadline over plain
    /// predicates is the same formula there whether the source writes `leads_to` or the operators of branching time.
    fn reads_as(self, said: Self) -> bool {
        self == said || matches!((self, said), (Self::Within(_), Self::Branching))
    }
}

/// What a claim says of `properties` if it decides one within the constraints of the model: every entry, and what one of
/// them fails on, a behavior or a trace. It is there instead of [`Temporal`], and the result is always finite.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Confined {
    /// The digest of the request that the claim answers.
    request: String,
    properties: Vec<Bounded>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    lasso: Option<Lasso>,
    /// The states to the one at which a start, a state or a step breaks the property, which the constraints may exclude.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    trace: Option<Vec<serde_json::Value>>,
}

/// One entry of those.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Bounded {
    position: usize,
    index: usize,
    standing: Within,
    open: bool,
}

/// What the proof makes of an entry within constraints. Only a selected one is judged, by its parts.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
enum Within {
    Selected(Vec<Matter>),
    /// The model has no constraints.
    Free,
    /// The model has a symmetry.
    Reduced,
    /// Lean has no meaning for the fairness of the model.
    Unfair(String),
    /// These clauses of the fairness watch a part of the state.
    Viewed(Vec<Place>),
    /// These stand for nothing, because a binder has no value.
    Vacant(Vec<Place>),
    /// Lean has no meaning for the property.
    Unsupported(String),
}

/// What a part of a property is about.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
enum Matter {
    Initial,
    Invariant,
    Step,
    Live,
}

/// A behavior that ends in a loop: its states ([`named_state`]), first state first, and the place of the one
/// that the last steps back to. Without a place the last one stutters forever.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq)]
#[serde(deny_unknown_fields)]
struct Lasso {
    states: Vec<serde_json::Value>,
    back: Option<usize>,
}

impl Lasso {
    /// Whether it has a state, and goes back to one before its last if it goes back at all.
    fn closes(&self) -> bool {
        !self.states.is_empty()
            && self
                .back
                .is_none_or(|to| to.checked_add(1).is_some_and(|next| next < self.states.len()))
    }
}

/// What a claim says of the entries of `refines` whose specs state a fairness, and the behavior on which one
/// of them fails. A receipt without this decides none of them, and leaves them pending.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Fair {
    /// The digest of the request that the claim answers.
    request: String,
    /// Every entry of `refines`, those without a fairness too.
    requests: Vec<Asked>,
    /// The clauses of the fairness of the model.
    fairness: Vec<Clause>,
    /// Those of them that stand for nothing, because a binder has no value.
    vacant: Vec<Place>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    lasso: Option<Lasso>,
}

/// One entry of `refines`, by its occurrence, with what the proof makes of the fairness of its spec.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Asked {
    position: usize,
    index: usize,
    standing: Owed,
    open: bool,
}

/// Only a selected one is judged, and then by these clauses.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq)]
#[serde(rename_all = "kebab-case")]
enum Owed {
    /// The spec states no fairness.
    Plain,
    Selected(Vec<Clause>),
    /// Clauses of the spec that stand for nothing.
    Vacant(Vec<Place>),
    Constrained,
    Reduced,
    /// Lean has no meaning for the fairness of the model.
    Unfair(String),
    Unsupported(String),
}

/// A clause of a fairness, for one choice of values of its binders.
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq)]
#[serde(deny_unknown_fields)]
struct Clause {
    position: usize,
    index: usize,
    strong: bool,
    names: Vec<String>,
    values: Vec<serde_json::Value>,
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Place {
    position: usize,
    index: usize,
}

/// A binding of an effect in the model, by its position there. The claim is about the model with this
/// handler in place.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Handler {
    position: usize,
    effect: String,
    handler: String,
}

/// What stands for the generic functions of the source: a copy for each list of types that a call asks
/// for. Nothing calls the idle ones, and the claim says nothing about them.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Generics {
    copies: Vec<Copied>,
    idle: Vec<String>,
    /// For callbacks alone, the generated variants, application functions and folds.
    #[serde(skip_serializing_if = "Option::is_none")]
    generated: Option<Vec<String>>,
}

/// A copy, by a name that has the types in it.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Copied {
    function: String,
    name: String,
}

/// One entry of `assumptions`: the position of the setting in the model, the place in the list from 0,
/// and the function.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Assumption {
    position: usize,
    index: usize,
    name: String,
}

/// The first assumption that is not true, by its place in the list.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
enum Unmet {
    False(usize),
    Undefined(usize),
}

/// What a claim says of `properties` and of the entries of `refines` whose specs state a fairness, by one reading
/// of the fairness of the model that has binders and views. It is there instead of [`Temporal`] and [`Fair`].
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Behavior {
    /// The digest of the request that the claim answers.
    request: String,
    properties: Vec<Property>,
    requests: Vec<Asked>,
    fairness: Vec<Clause>,
    vacant: Vec<Place>,
    /// The clauses of the fairness of the model that watch a part of the state.
    views: Vec<Place>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    lasso: Option<Lasso>,
}

/// One implication, never an unconditional recurrence. Absence of a
/// premise proof is explicit and cannot be promoted to an exclusion.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Premise {
    Unknown,
    Witnessed,
    Impossible,
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
enum Condition {
    EachGuardEventuallyAlways,
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct ConditionalRecurrence {
    position: usize,
    index: usize,
    condition: Condition,
    premise: Premise,
}

/// What a conclusion is an answer to: the digest of the request, and the one statement in Lean that is proved.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Receipt {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    trace: Option<TraceDeclarations>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    excluded_successor: Option<excluded::Proof>,
    request: String,
    statement: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    conditional_recurrence: Option<ConditionalRecurrence>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    fair_reach: Option<fair_reach::Proof>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    invariants: Option<Invariants>,
    /// Only the driver can supply the binding, after matching the reply to its request.
    #[serde(skip_deserializing, skip_serializing_if = "Option::is_none")]
    continuation: Option<ContinuationBinding>,
}

#[derive(Clone, Serialize)]
struct ContinuationBinding {
    files: Vec<String>,
    digest: String,
}

/// Whose invariants a proof by induction stands on.
#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
enum Invariants {
    /// Those that the automatic proposer found from the source.
    Proposed,
    /// Those that the model declares.
    Declared,
}

/// A declaration of the source: the file, and its place there.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Declared {
    file: String,
    index: usize,
}

/// Where an entry of the one flat model of a source with imports comes from.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
enum Origin {
    /// An entry of a model, by its position there.
    Entry { file: String, model: String, position: usize },
    /// The value of a constant.
    Value(Declared),
    /// What a `use` gives, by its place in the list of that `use`.
    Given { file: String, index: usize, position: usize },
}

/// A handler that the flat file has once for each effect that it stands for.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Shared {
    effect: String,
    handler: String,
    name: String,
}

/// The one file that a claim about a source with imports is about. Every position in the claim is one of its
/// model, and `origins` has the source of each.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Imports {
    items: Vec<Declared>,
    origins: Vec<Origin>,
    copies: Vec<Shared>,
}

/// The symmetry that the claim covers. Without a counterexample `states` is a bound on the reachable states,
/// each renaming counted.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Symmetric {
    position: usize,
    #[serde(rename = "type")]
    of: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    states: Option<usize>,
}

/// The entry of `rankings` that the claim proves, from 0, and the property that it is about. `fairness` and
/// `properties` are the positions of those settings.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Ranked {
    position: usize,
    index: usize,
    property: String,
    helper: String,
    fairness: usize,
    properties: usize,
}

/// A setting that the claim drops unjudged: the name and position in the source, and why it is no part of the check.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
struct Omission {
    setting: (String, usize),
    reason: Reason,
}

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
enum Reason {
    /// The setting only says what a test run should find.
    TestExpectation(Expectation),
}

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
enum Expectation {
    Ok,
    Deadlock,
    EmptyInit,
}

/// An induction deciding every property under every source clause, in source order.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Progress {
    request: String,
    properties: usize,
    strong: Vec<bool>,
}

/// What a conclusion has beside its disposition. An answer without a conclusion has none of it.
#[derive(Clone, Default, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Attested {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    trace: Option<TraceDeclarations>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    receipt: Option<Receipt>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    imports: Option<Imports>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    symmetry: Option<Symmetric>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    ranking: Option<Ranked>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    projected_rank: Option<spec_rank::Projected>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    progress: Option<Progress>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    spec_rank: Option<spec_rank::Proof>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    conditional_recurrence: Option<ConditionalRecurrence>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    fair_reach: Option<fair_reach::Proof>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    omissions: Option<Vec<Omission>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    inductive: Option<Steps>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    hidden: Option<Steps>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    continuation: Option<Vec<Clause>>,
}

impl Attested {
    const FIELDS: [&str; 14] = [
        "projected_rank",
        "trace",
        "fair_reach",
        "spec_rank",
        "conditional_recurrence",
        "progress",
        "receipt",
        "imports",
        "symmetry",
        "ranking",
        "omissions",
        "inductive",
        "hidden",
        "continuation",
    ];

    fn is_empty(&self) -> bool {
        self.receipt.is_none()
            && self.imports.is_none()
            && self.symmetry.is_none()
            && self.ranking.is_none()
            && self.projected_rank.is_none()
            && self.progress.is_none()
            && self.spec_rank.is_none()
            && self.conditional_recurrence.is_none()
            && self.fair_reach.is_none()
            && self.omissions.is_none()
            && self.inductive.is_none()
            && self.hidden.is_none()
            && self.trace.is_none()
            && self.continuation.is_none()
    }
}

/// A part of a conclusion that says what the claim is about beside its states.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Part {
    Steps,
    Refinements,
    Temporal,
    Past,
    Branching,
    Chances,
    Confined,
    Fair,
    Behavior,
    Handlers,
    Generics,
    Imports,
    Symmetry,
    Ranking,
    Progress,
    SpecRank,
    Recurrence,
    FairReach,
    Excluded,
}

/// The parts of a conclusion by one statement: at least one of each list in `needs`, and any in `may`. It has no others.
struct Shape {
    needs: &'static [&'static [Part]],
    may: &'static [Part],
}

impl Shape {
    fn fits(&self, parts: &[Part]) -> bool {
        self.needs.iter().all(|any| any.iter().any(|part| parts.contains(part)))
            && parts.iter().all(|part| {
                self.may.contains(part) || self.needs.iter().any(|any| any.contains(part))
            })
    }
}

/// The statements that a conclusion can be by, as `Report.Statement` has them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Statement {
    Assumptions,
    Source,
    Step,
    Refine,
    Temporal,
    Past,
    Branch,
    Prob,
    Confined,
    FairRefine,
    Behavior,
    Compose,
    Imports,
    PlacedBehavior,
    Orbit,
    Ranking,
    Progress,
    SpecRank,
    Recurrence,
    FairReach,
    Excluded,
}

impl Statement {
    const ALL: [Self; 21] = [
        Self::Assumptions,
        Self::Source,
        Self::Step,
        Self::Refine,
        Self::Temporal,
        Self::Past,
        Self::Branch,
        Self::Prob,
        Self::Confined,
        Self::FairRefine,
        Self::Behavior,
        Self::Compose,
        Self::Imports,
        Self::PlacedBehavior,
        Self::Orbit,
        Self::Ranking,
        Self::Progress,
        Self::SpecRank,
        Self::Recurrence,
        Self::FairReach,
        Self::Excluded,
    ];

    /// Its name in Lean.
    fn claim(self) -> &'static str {
        match self {
            Self::Assumptions => "AssumeStatementV11.Claim",
            Self::Source => "SourceStatementV11.Claim",
            Self::Step => "StepStatementV11.Claim",
            Self::Refine => "RefineStatementV11.Claim",
            Self::Temporal => "TemporalStatementV11.Claim",
            Self::Past => "PastStatementV11.Claim",
            Self::Branch => "BranchStatementV11.Claim",
            Self::Prob => "ProbStatementV11.Claim",
            Self::Confined => "ConfinedStatementV11.Claim",
            Self::FairRefine => "FairRefineStatementV11.Claim",
            Self::Behavior => "BehaviorStatementV11.Claim",
            Self::Compose => "ComposeStatementV11.Claim",
            Self::Imports => "ComposeStatementV11.ImportClaim",
            Self::PlacedBehavior => "PlacedBehaviorStatementV11.Claim",
            Self::Orbit => "OrbitStatementV11.Claim",
            Self::Ranking => "RankingStatementV11.Claim",
            Self::SpecRank => "SpecRankStatementV11.Claim",
            Self::FairReach => "FairReachStatementV11.Claim",
            Self::Excluded => "ExcludedStatementV11.Claim",
            Self::Recurrence => "RecurrenceStatementV11.Claim",
            Self::Progress => "ProgressStatementV11.Claim",
        }
    }

    /// What a conclusion by it has. This is `Report.Statement.shape`, and the dispatch contract has a copy that a test
    /// compares. No two statements about states have a set of parts in common. A part that is not listed is refused:
    /// the statement does not prove what it says.
    fn shape(self) -> Shape {
        use Part::*;
        let (needs, may): (&[&[Part]], &[Part]) = match self {
            Self::Assumptions | Self::Source => (&[], &[]),
            Self::Step => (&[&[Steps]], &[]),
            Self::Refine => (&[&[Refinements]], &[Steps]),
            Self::Temporal => (&[&[Temporal]], &[Steps, Refinements]),
            Self::Past => (&[&[Past]], &[Steps, Refinements]),
            Self::Branch => (&[&[Branching]], &[Steps, Refinements]),
            Self::Prob => (&[&[Chances]], &[Steps, Refinements]),
            Self::Confined => (&[&[Confined]], &[Steps, Refinements]),
            Self::FairRefine => (&[&[Fair], &[Refinements]], &[Steps, Temporal]),
            Self::Behavior => (&[&[Behavior]], &[Steps, Refinements]),
            Self::Compose => (&[&[Handlers, Generics]], &[Steps, Refinements]),
            Self::Imports => (&[&[Imports]], &[Handlers, Generics, Steps, Refinements]),
            Self::PlacedBehavior => {
                (&[&[Behavior], &[Handlers, Generics, Imports]], &[Steps, Refinements])
            }
            Self::Orbit => (&[&[Symmetry]], &[]),
            Self::Ranking => (&[&[Ranking]], &[]),
            Self::SpecRank => (&[&[SpecRank]], &[]),
            Self::FairReach => (&[&[FairReach]], &[]),
            Self::Excluded => (&[&[Excluded]], &[]),
            Self::Recurrence => (&[&[Recurrence], &[Confined]], &[]),
            Self::Progress => (&[&[Progress]], &[Steps]),
        };
        Shape { needs, may }
    }
}

/// Lean's answer to a request.
struct Reply {
    result: Disposition,
    attested: Attested,
    /// The digest of what was sent.
    sent: String,
    /// Set only by the CLI, outside the checker's reply and proof receipt.
    engine_unanswered: bool,
    grade: Option<grade::Proof>,
}

impl Reply {
    fn read(output: &[u8], sent: String) -> anyhow::Result<Self> {
        let mut said: serde_json::Map<String, serde_json::Value> = serde_json::from_slice(output)?;
        // Keep one typed copy after comparing the audit and both wire copies.
        let nested = said
            .get_mut("receipt")
            .and_then(serde_json::Value::as_object_mut)
            .and_then(|receipt| receipt.remove("projected_rank"));
        anyhow::ensure!(
            nested.as_ref() == said.get("projected_rank") && !nested.is_some_and(|v| v.is_null()),
            "swapped projected ranking"
        );
        let beside = Attested::FIELDS
            .into_iter()
            .filter_map(|name| Some((name.to_owned(), said.remove(name)?)))
            .collect();
        Ok(Self {
            attested: serde_json::from_value(serde_json::Value::Object(beside))?,
            result: serde_json::from_value(serde_json::Value::Object(said))?,
            sent,
            engine_unanswered: false,
            grade: None,
        })
    }

    /// Use the same search for the disagreement check and the notice, including any narrower retry.
    fn with_comparison(mut self, answer: &Answer) -> anyhow::Result<Self> {
        if let Some(why) = contradiction(&self.result, answer) {
            anyhow::bail!("engine disagrees: {why}");
        }
        self.engine_unanswered = self.result.claimed().is_some()
            && matches!(answer, Answer::Unknown | Answer::Large { safe: false });
        Ok(self)
    }

    fn reported(&self) -> serde_json::Value {
        let mut result = json!(self.result);
        if let (Some(result), serde_json::Value::Object(beside)) =
            (result.as_object_mut(), json!(self.attested))
        {
            result.extend(beside);
        }
        if let Some(rank) = &self.attested.projected_rank {
            result["receipt"]["projected_rank"] = json!(rank);
        }
        if self.engine_unanswered {
            result["engine_comparison"] = json!("not-compared");
        }
        result
    }

    /// The statement that makes a conclusion with just these parts. None for no conclusion. It is worked out here
    /// again, so a proof of another statement cannot stand for this one. A conclusion with parts that no one statement
    /// has together is by none, and is refused whatever its receipt names.
    fn statement(&self) -> anyhow::Result<Option<Statement>> {
        let stateless = match &self.result {
            Disposition::Unverified { .. } => return Ok(None),
            Disposition::AssumptionsChecked { .. } | Disposition::AssumptionsRefuted { .. } => true,
            Disposition::VerifiedFull { .. }
            | Disposition::VerifiedFullConstrained { .. }
            | Disposition::VerifiedProjected { .. }
            | Disposition::RefutedAtExcludedSuccessor { .. }
            | Disposition::Refuted { .. } => false,
        };
        let parts = self.parts();
        Statement::ALL
            .into_iter()
            .filter(|statement| (*statement == Statement::Assumptions) == stateless)
            .find(|statement| statement.shape().fits(&parts))
            .map(Some)
            .ok_or_else(|| anyhow::anyhow!("parts that no statement has together"))
    }

    /// Every part that this conclusion has. Both patterns are complete, so a new field has to be placed here.
    fn parts(&self) -> Vec<Part> {
        let Attested {
            receipt: _,
            imports,
            symmetry,
            ranking,
            projected_rank: _,
            progress,
            spec_rank,
            conditional_recurrence,
            fair_reach,
            omissions: _,
            inductive: _,
            hidden: _,
            trace: _,
            continuation: _,
        } = &self.attested;
        let mut there = vec![
            (Part::Imports, imports.is_some()),
            (Part::Symmetry, symmetry.is_some()),
            (Part::Ranking, ranking.is_some()),
            (Part::Progress, progress.is_some()),
            (Part::SpecRank, spec_rank.is_some()),
            (Part::FairReach, fair_reach.is_some()),
            (Part::Excluded, matches!(self.result, Disposition::RefutedAtExcludedSuccessor { .. })),
            (Part::Recurrence, conditional_recurrence.is_some()),
        ];
        if let Some(claimed) = self.result.claimed() {
            let Claimed {
                steps,
                refinements,
                temporal,
                past,
                branching,
                chances,
                confined,
                fair,
                behavior,
                handlers,
                generics,
                scope: _,
            } = claimed;
            there.extend([
                (Part::Steps, steps.is_some()),
                (Part::Refinements, refinements.is_some()),
                (Part::Temporal, temporal.is_some()),
                (Part::Past, past.is_some()),
                (Part::Branching, branching.is_some()),
                (Part::Chances, chances.is_some()),
                (Part::Confined, confined.is_some()),
                (Part::Fair, fair.is_some()),
                (Part::Behavior, behavior.is_some()),
                (Part::Handlers, handlers),
                (Part::Generics, generics),
            ]);
        }
        there.into_iter().filter(|(_, is_there)| *is_there).map(|(part, _)| part).collect()
    }

    /// The receipt is for this very request, and for the statement that the parts of the conclusion belong to.
    fn attests(&self) -> anyhow::Result<()> {
        let Some(statement) = self.statement()? else {
            anyhow::ensure!(self.attested.is_empty(), "a receipt without a conclusion");
            return Ok(());
        };
        let Some(receipt) = &self.attested.receipt else { anyhow::bail!("no receipt") };
        anyhow::ensure!(receipt.request == self.sent, "stale receipt");
        anyhow::ensure!(
            receipt.trace == self.attested.trace
                && receipt.trace.as_ref().and_then(|d| d.hidden.as_ref())
                    == self.attested.hidden.as_ref(),
            "swapped trace declarations"
        );
        if receipt.trace.is_some() {
            anyhow::ensure!(
                self.result.claimed().is_some_and(|c| !c.handlers && !c.generics)
                    && receipt.excluded_successor.is_none()
                    && self.attested.inductive.is_none()
                    && self.attested.continuation.is_none()
                    && self.attested.progress.is_none()
                    && self.attested.spec_rank.is_none()
                    && self.attested.conditional_recurrence.is_none()
                    && self.attested.fair_reach.is_none()
                    && self.attested.imports.is_none(),
                "unexpected trace declarations"
            );
        }
        if self.attested.projected_rank.is_some() {
            anyhow::ensure!(
                statement == Statement::Source
                    && matches!(
                        self.result,
                        Disposition::VerifiedProjected { engine: Engine::Finite, .. }
                    )
                    && receipt.invariants.is_none()
                    && self.attested.trace.is_none()
                    && self.attested.inductive.is_none()
                    && self.attested.continuation.is_none()
                    && self.attested.omissions.is_none(),
                "unexpected projected ranking"
            );
        }
        anyhow::ensure!(receipt.statement == statement.claim(), "swapped statement");
        anyhow::ensure!(
            receipt.conditional_recurrence == self.attested.conditional_recurrence,
            "swapped conditional recurrence"
        );
        anyhow::ensure!(
            receipt.fair_reach == self.attested.fair_reach,
            "swapped fair reachability"
        );
        if let Some(proof) = &receipt.fair_reach {
            proof.attests(self, receipt)?;
        }
        excluded::attests(self, receipt)?;
        if let Some(proof) = receipt.conditional_recurrence {
            let Some(confined) = self.result.claimed().and_then(|claim| claim.confined) else {
                anyhow::bail!("missing constrained property");
            };
            let mut closed = confined.properties.iter().filter(|entry| !entry.open);
            let one = closed.next().is_some_and(|entry| {
                entry.position == proof.position
                    && entry.index == proof.index
                    && matches!(&entry.standing, Within::Selected(parts) if parts == &[Matter::Live])
            });
            anyhow::ensure!(
                one && closed.next().is_none()
                    && confined.request == self.sent
                    && receipt.invariants.is_none()
                    && self.attested.inductive.is_none()
                    && self.attested.hidden.is_none()
                    && self.attested.continuation.is_none()
                    && self.attested.omissions.is_none()
                    && matches!(
                        self.result,
                        Disposition::VerifiedFullConstrained { engine: Engine::Finite, .. }
                            | Disposition::VerifiedProjected { engine: Engine::Finite, .. }
                    ),
                "conditional recurrence occurrence drift"
            );
        }
        Ok(())
    }
}

/// `step_properties` is there if the claim covers them. Then the scope does not list them as omitted.
/// `refinements` is there if the claim says what became of each entry of `refines`. Without it all of
/// them are pending. `temporal` is there if the claim decides an entry of `properties`, and `fair` if it
/// decides one of `refines` whose spec states a fairness. `behavior` is there instead of both if one reading of the
/// fairness decides them, and `past` instead of `temporal` if an entry about the past or a deadline is decided.
/// `branching` is there instead of either if one of branching time is, and `chances` if one about chances is. A model with
/// constraints has none of the six, and `confined` if one of its properties is decided.
#[derive(Deserialize, Serialize)]
#[serde(tag = "status", rename_all = "kebab-case", deny_unknown_fields)]
enum Disposition {
    VerifiedFull {
        engine: Engine,
        semantics: Semantics,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        step_properties: Option<Steps>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        handlers: Option<Vec<Handler>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        generics: Option<Generics>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        refinements: Option<Vec<Refinement>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        temporal: Option<Temporal>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        past: Option<Past>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        branching: Option<Branching>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        chances: Option<Branching>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        fair: Option<Fair>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        behavior: Option<Behavior>,
    },
    /// Nothing is omitted, but the claim holds only within the listed state constraints.
    VerifiedFullConstrained {
        engine: Engine,
        semantics: Semantics,
        scope: Scope,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        step_properties: Option<Steps>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        handlers: Option<Vec<Handler>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        generics: Option<Generics>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        refinements: Option<Vec<Refinement>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        confined: Option<Confined>,
    },
    VerifiedProjected {
        engine: Engine,
        semantics: Semantics,
        scope: Scope,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        step_properties: Option<Steps>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        handlers: Option<Vec<Handler>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        generics: Option<Generics>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        refinements: Option<Vec<Refinement>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        temporal: Option<Temporal>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        past: Option<Past>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        branching: Option<Branching>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        chances: Option<Branching>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        confined: Option<Confined>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        fair: Option<Fair>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        behavior: Option<Behavior>,
    },
    RefutedAtExcludedSuccessor {
        engine: Engine,
        semantics: Semantics,
        scope: Scope,
        failure: serde_json::Value,
        states: usize,
        excluded_successor: excluded::Proof,
    },
    Refuted {
        engine: Engine,
        semantics: Semantics,
        scope: Scope,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        step_properties: Option<Steps>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        handlers: Option<Vec<Handler>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        generics: Option<Generics>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        refinements: Option<Vec<Refinement>>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        temporal: Option<Temporal>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        past: Option<Past>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        branching: Option<Branching>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        chances: Option<Branching>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        confined: Option<Confined>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        fair: Option<Fair>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        behavior: Option<Behavior>,
        failure: serde_json::Value,
        states: usize,
    },
    /// A model without states, all of whose assumptions are true. It is about no state, so it is neither
    /// safe nor full. `omitted` has the settings that the claim does not cover.
    AssumptionsChecked {
        semantics: Semantics,
        assumptions: Vec<Assumption>,
        omitted: Vec<(String, usize)>,
    },
    /// The same, where those before one are true and that one is not.
    AssumptionsRefuted {
        semantics: Semantics,
        assumptions: Vec<Assumption>,
        omitted: Vec<(String, usize)>,
        failure: Unmet,
    },
    Unverified {
        reason: String,
        scope: Option<Scope>,
    },
}

/// What a conclusion says beside its outcome.
struct Claimed<'a> {
    steps: Option<&'a Steps>,
    refinements: Option<&'a [Refinement]>,
    temporal: Option<&'a Temporal>,
    past: Option<&'a Past>,
    branching: Option<&'a Branching>,
    chances: Option<&'a Branching>,
    confined: Option<&'a Confined>,
    fair: Option<&'a Fair>,
    behavior: Option<&'a Behavior>,
    /// The claim is about a normal form of the source with handlers in place.
    handlers: bool,
    /// The same with generic functions copied.
    generics: bool,
    scope: Option<&'a Scope>,
}

impl Disposition {
    fn finite_replay(&self) -> bool {
        matches!(
            self,
            Self::VerifiedFull { engine: Engine::Finite, .. }
                | Self::VerifiedProjected { engine: Engine::Finite, .. }
                | Self::RefutedAtExcludedSuccessor { engine: Engine::Finite, .. }
                | Self::Refuted { engine: Engine::Finite, .. }
        )
    }

    /// None for no conclusion about states.
    fn claimed(&self) -> Option<Claimed<'_>> {
        let (steps, refinements, decided, confined, normal, scope) = match self {
            Self::RefutedAtExcludedSuccessor { scope, .. } => (
                &None,
                &None,
                (None, None, None, None, None, None),
                None,
                (&None, &None),
                Some(scope),
            ),
            Self::VerifiedFull {
                step_properties,
                refinements,
                temporal,
                past,
                branching,
                chances,
                fair,
                behavior,
                handlers,
                generics,
                ..
            } => (
                step_properties,
                refinements,
                (
                    temporal.as_ref(),
                    past.as_ref(),
                    branching.as_ref(),
                    chances.as_ref(),
                    fair.as_ref(),
                    behavior.as_ref(),
                ),
                None,
                (handlers, generics),
                None,
            ),
            Self::VerifiedFullConstrained {
                step_properties,
                refinements,
                confined,
                scope,
                handlers,
                generics,
                ..
            } => (
                step_properties,
                refinements,
                (None, None, None, None, None, None),
                confined.as_ref(),
                (handlers, generics),
                Some(scope),
            ),
            Self::VerifiedProjected {
                step_properties,
                refinements,
                temporal,
                past,
                branching,
                chances,
                confined,
                fair,
                behavior,
                scope,
                handlers,
                generics,
                ..
            }
            | Self::Refuted {
                step_properties,
                refinements,
                temporal,
                past,
                branching,
                chances,
                confined,
                fair,
                behavior,
                scope,
                handlers,
                generics,
                ..
            } => (
                step_properties,
                refinements,
                (
                    temporal.as_ref(),
                    past.as_ref(),
                    branching.as_ref(),
                    chances.as_ref(),
                    fair.as_ref(),
                    behavior.as_ref(),
                ),
                confined.as_ref(),
                (handlers, generics),
                Some(scope),
            ),
            Self::AssumptionsChecked { .. }
            | Self::AssumptionsRefuted { .. }
            | Self::Unverified { .. } => return None,
        };
        let (temporal, past, branching, chances, fair, behavior) = decided;
        Some(Claimed {
            steps: steps.as_ref(),
            refinements: refinements.as_deref(),
            temporal,
            past,
            branching,
            chances,
            confined,
            fair,
            behavior,
            handlers: normal.0.is_some(),
            generics: normal.1.is_some(),
            scope,
        })
    }

    /// The property that a refutation is about, if it is about one.
    fn failing_property(&self) -> Option<&serde_json::Value> {
        match self {
            Self::Refuted { failure, .. } => failure.get("propertyFalse"),
            _ => None,
        }
    }

    /// Whether a refutation is about something that the engine was asked by itself: a property, or a
    /// refinement whose spec states a fairness.
    fn apart(&self) -> bool {
        self.failing_property().is_some()
            || matches!(
                self,
                Self::Refuted { fair: Some(_), .. } | Self::Refuted { behavior: Some(_), .. }
            )
    }

    /// The refinements that the proof judges, by their place in the list. None if the conclusion says
    /// nothing about them, or if there is none.
    fn selected(&self) -> Option<Vec<usize>> {
        let selected = self
            .claimed()?
            .refinements?
            .iter()
            .filter(|entry| entry.standing == Standing::Selected);
        Some(selected.map(|entry| entry.index).collect())
    }
}

impl Claimed<'_> {
    fn omits(&self, setting: &str) -> bool {
        self.scope.is_some_and(|scope| scope.omitted.iter().any(|(name, _)| name == setting))
    }

    /// What becomes of the fairness of each entry of `refines`, if the claim says so.
    fn asked(&self) -> Option<&[Asked]> {
        self.fair.map(|fair| &fair.requests[..]).or(self.behavior.map(|all| &all.requests[..]))
    }
}

/// The Lean definitions that the theorem is stated in.
#[derive(Deserialize, Serialize)]
enum Semantics {
    #[serde(rename = "v1.1")]
    Current,
}

/// Keep looking for counterexamples even when replay is limited to a smaller closure.
const HUNT: u64 = 1 << 17;
/// The default number of states to replay.
const LIMIT: usize = 10_000;

/// Leave room to see the first state outside the requested closure, even at the old search limit.
/// At the largest representable count there is no further state to count.
fn hunt_budget(limit: usize) -> u64 {
    HUNT.max((limit as u64).saturating_add(1))
}

/// What the engine says about the states, the step properties and the refinements that it was asked
/// about. It never decides a verdict, but it can withhold one.
enum Answer {
    Safe,
    /// The states of a counterexample ([`named_state`]). If a step is wrong the last one is the target
    /// of the step. If a check of it faults the last one is the source. The index is present
    /// only for a failing invariant on a clean edge out of the admitted graph.
    Unsafe(serde_json::Value, Option<usize>),
    /// Safe, with every state that the search kept ([`spock_engine::StateSet`], [`tagged`]). Under constraints
    /// those are the states that they admit.
    Closed(serde_json::Value),
    /// More states than a replay may hold. Safe as far as the search went, or in full.
    Large {
        safe: bool,
    },
    /// The budget ran out, or something else ended the search.
    Unknown,
}

/// A float on both wires to Lean: its width and its canonical bits. A JSON number would lose the width,
/// the sign of a zero and some of the bits, and `spock check --json` writes those.
fn float_wire(value: spock_ir::float::FloatVal) -> serde_json::Value {
    json!([value.ty.bits(), value.bits])
}

/// A state of a trace, with names as `spock check --json` writes them, and [`float_wire`].
fn named_state(program: &spock_ir::Program, state: &spock_engine::State) -> serde_json::Value {
    named_fields(program, program.state_fields(), &state.fields)
}

fn named_fields(
    program: &spock_ir::Program,
    fields: &[spock_ir::Field],
    values: &[Value],
) -> serde_json::Value {
    fields.iter().zip(values).map(|(f, v)| (f.name.clone(), named(program, v))).collect()
}

fn named(program: &spock_ir::Program, value: &Value) -> serde_json::Value {
    let all = |values: &[Value]| values.iter().map(|v| named(program, v)).collect();
    match value {
        Value::Float(f) => float_wire(*f),
        Value::Tuple(vs) | Value::Set(vs) | Value::Seq(vs) => all(vs),
        Value::Map(pairs) => {
            pairs.iter().map(|(k, v)| json!([named(program, k), named(program, v)])).collect()
        }
        Value::Struct(ty, vs) => match &program.def(*ty).kind {
            TypeDefKind::Struct(fields) => named_fields(program, fields, vs),
            _ => all(vs),
        },
        Value::Ctor(ty, index, vs) if !vs.is_empty() => match &program.def(*ty).kind {
            TypeDefKind::Variant(ctors) => match ctors.get(*index as usize) {
                Some(ctor) => {
                    let payload = match vs.as_slice() {
                        [one] if positional(&ctor.fields) => named(program, one),
                        _ if positional(&ctor.fields) => all(vs),
                        _ => named_fields(program, &ctor.fields, vs),
                    };
                    json!({ctor.name.as_str():payload})
                }
                // Lean has no reading of this and searches instead.
                None => serde_json::Value::Null,
            },
            _ => all(vs),
        },
        other => spock_report::json::value_json(program, other),
    }
}

/// A state of the engine's set, by the constructors of [`Value`], with [`float_wire`].
fn tagged(value: &Value) -> serde_json::Value {
    let all = |values: &[Value]| values.iter().map(tagged).collect::<Vec<_>>();
    match value {
        Value::Float(f) => json!({"Float":float_wire(*f)}),
        Value::Struct(ty, vs) => json!({"Struct":[ty, all(vs)]}),
        Value::Ctor(ty, index, vs) => json!({"Ctor":[ty, index, all(vs)]}),
        Value::Tuple(vs) => json!({"Tuple":all(vs)}),
        Value::Set(vs) => json!({"Set":all(vs)}),
        Value::Seq(vs) => json!({"Seq":all(vs)}),
        Value::Map(pairs) => {
            json!({"Map":pairs.iter().map(|(k, v)| (tagged(k), tagged(v))).collect::<Vec<_>>()})
        }
        Value::Bool(_)
        | Value::Int(_)
        | Value::Atom(..)
        | Value::BitVec(_)
        | Value::Rational(_)
        | Value::Char(_)
        | Value::String(_) => json!(value),
    }
}

/// A model as the engine reads it, with the entries of its `refines` and the checks made for each.
struct Model {
    program: spock_ir::Program,
    /// The IR stores both an absent list and an explicit empty list as an empty vector.
    declares_hidden: bool,
    requests: Vec<RefinementRequest>,
    /// What the source expects of a test run. It is no part of the program, and a source without `expect` has
    /// [`Expect::Ok`].
    expect: Expect,
}

impl Model {
    /// The step properties that the source lists. The front end adds one for every refinement.
    fn listed(&self) -> Vec<spock_ir::FnId> {
        let made = |f: &spock_ir::FnId| self.requests.iter().any(|r| r.step == *f);
        self.program.model.step_properties.iter().copied().filter(|f| !made(f)).collect()
    }

    fn name(&self, f: spock_ir::FnId) -> &str {
        &self.program.fns[f.index()].name
    }

    fn names(&self) -> Vec<&str> {
        self.listed().into_iter().map(|f| self.name(f)).collect()
    }

    /// The entries of `refines`, in the order of the list.
    fn entries(&self) -> Vec<Expected<'_>> {
        self.requests
            .iter()
            .map(|r| Expected { spec: &r.target, map: self.name(r.map), fair: self.fair(r) })
            .collect()
    }

    fn fair(&self, request: &RefinementRequest) -> bool {
        !self.program.model.refinements[request.occurrence].fairness.is_empty()
    }

    /// The refinements that a proof may cover beside the states, by occurrence. The others are asked one by
    /// one ([`attend`]).
    fn coverable(&self) -> Vec<usize> {
        self.requests.iter().filter(|r| !self.fair(r)).map(|r| r.occurrence).collect()
    }

    /// The model with the listed step properties and these refinements. Everything else that it asks
    /// for is dropped, so it can't hide a failure that a claim is about. A refinement is checked on the
    /// starts by a property, on the steps by a step property, and at each image by its entry.
    fn asking(&self, covered: &[usize]) -> spock_ir::Program {
        let mut program = self.program.clone();
        let kept: Vec<&RefinementRequest> =
            self.requests.iter().filter(|r| covered.contains(&r.occurrence)).collect();
        let m = &mut program.model;
        m.step_properties = self.listed();
        m.step_properties.extend(kept.iter().map(|r| r.step));
        m.properties =
            kept.iter().map(|r| self.program.model.properties[r.init_property].clone()).collect();
        m.refinements =
            kept.iter().map(|r| self.program.model.refinements[r.occurrence].clone()).collect();
        m.fairness.clear();
        for r in &mut m.refinements {
            r.fairness.clear();
        }
        program
    }

    /// The entries of `properties` as the source lists them, by their places in the lowered model. For every
    /// refinement the front end adds one about its starts, and after it one for each fairness of the spec.
    fn properties(&self) -> Vec<usize> {
        let refinements = &self.program.model.refinements;
        let made = |k: &usize| {
            self.requests.iter().any(|r| {
                let fair = refinements.get(r.occurrence).map_or(0, |r| r.fairness.len());
                (r.init_property..=r.init_property + fair).contains(k)
            })
        };
        (0..self.program.model.properties.len()).filter(|k| !made(k)).collect()
    }

    /// What an entry of `properties` asks of the past, or by when, if it is of the forms that Lean reads so.
    fn asks(&self, property: usize) -> Option<Asks> {
        asks(&self.program.model.properties[property].formula)
    }

    /// Whether the reader of the older properties can say this of one. It decides only those it selects, and it has no
    /// meaning for the past or a deadline.
    fn older(&self, property: usize, standing: &Judging, open: bool) -> bool {
        open || *standing == Judging::Selected && self.asks(property).is_none()
    }

    /// [`Model::asking`] with one property besides, under the fairness of the model.
    fn asking_property(&self, covered: &[usize], property: usize) -> spock_ir::Program {
        let mut program = self.asking(covered);
        program.model.properties.push(self.program.model.properties[property].clone());
        program.model.fairness.clone_from(&self.program.model.fairness);
        program
    }

    /// [`Model::asking`] with one refinement besides whose spec states a fairness: its starts, its steps, and
    /// every clause of the spec, under the fairness of the model.
    fn asking_fair(&self, covered: &[usize], request: &RefinementRequest) -> spock_ir::Program {
        let mut program = self.asking(covered);
        let (whole, m) = (&self.program.model, &mut program.model);
        let refinement = whole.refinements[request.occurrence].clone();
        let made = request.init_property..=request.init_property + refinement.fairness.len();
        m.step_properties.push(request.step);
        m.properties.extend(whole.properties.get(made).unwrap_or_default().iter().cloned());
        m.refinements.push(refinement);
        m.fairness.clone_from(&whole.fairness);
        program
    }

    fn constrained(&self) -> bool {
        let m = &self.program.model;
        !(m.constraints.is_empty() && m.step_constraints.is_empty())
    }

    fn reduced(&self) -> bool {
        !self.program.model.symmetry.is_empty()
    }

    /// Standalone fairness can use the closure from the counterexample hunt. Reserve
    /// one state to detect overflow, so the hunt itself keeps the same bound.
    fn replay_limit(&self) -> usize {
        let m = &self.program.model;
        if !m.fairness.is_empty()
            && m.properties.is_empty()
            && m.step_properties.is_empty()
            && m.refinements.is_empty()
            && m.inductive.is_empty()
            && m.hidden.is_empty()
            && m.view.is_none()
            && !self.reduced()
            && !self.constrained()
        {
            HUNT as usize - 1
        } else {
            LIMIT
        }
    }

    /// The source obligations to compare with an automatic progress proof. No helper or measure is an input.
    fn progress(&self) -> bool {
        let m = &self.program.model;
        self.requests.is_empty()
            && !self.reduced()
            && !m.properties.is_empty()
            && !m.fairness.is_empty()
            && !self.constrained()
            && m.fairness.iter().all(|f| f.binders.is_empty() && f.changes.is_none())
            && self.properties().iter().all(|p| self.asks(*p).is_none())
    }

    fn strengths(&self) -> Vec<bool> {
        self.program.model.fairness.iter().map(|f| f.strong).collect()
    }
}

/// What the engine says of one property of a model whose states, steps and refinements are safe.
#[derive(Clone, Copy, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
enum Word {
    Holds,
    Fails,
    /// No fair behavior goes on from some state, so that it holds would say nothing. A behavior that breaks
    /// it is found before that, and then it fails.
    Unclosed,
    /// The search ended otherwise: a predicate without a value, a form that the engine refuses, a budget.
    Unknown,
}

/// The engine's word on each property in the order of the source. Like [`Answer`] it is no evidence: it
/// chooses what Lean attempts, and withholds what Lean says against it.
struct Heard {
    words: Vec<Word>,
    /// The behavior on which the first of those that fail does, with its place. A part about a single
    /// state has no such behavior here, only the way to that state.
    lasso: Option<(usize, Lasso)>,
}

impl Heard {
    /// A missing comparison can leave the proof to Lean. A counterexample or a state
    /// without a fair continuation rules out a progress proof.
    fn conflicts_with_progress(&self) -> bool {
        self.lasso.is_some()
            || self.words.iter().any(|word| matches!(word, Word::Fails | Word::Unclosed))
    }

    /// What Lean gets for finite replay. A failure can be shown without a closure.
    fn proposal(&self, closed: bool) -> Option<serde_json::Value> {
        let worth = |word: &Word| match word {
            Word::Holds => closed,
            Word::Fails => closed || self.lasso.is_some(),
            Word::Unclosed | Word::Unknown => false,
        };
        self.words.iter().any(worth).then(|| {
            let mut said = json!({"answers":self.words});
            if let Some((index, lasso)) = &self.lasso {
                said["lasso"] = json!({"index":index,"states":lasso.states,"back":lasso.back});
            }
            said
        })
    }
}

/// Suggest history induction only when the engine independently confirmed every property.
/// No states, predicates or monitor values from the search go into the symbolic proof.
fn history(answer: &Answer, model: &Model, heard: Option<&Heard>) -> bool {
    let Some(heard) = heard else { return false };
    matches!(answer, Answer::Large { safe: true })
        && !model.constrained()
        && !model.reduced()
        && model.program.model.fairness.is_empty()
        && model.requests.is_empty()
        && model.listed().is_empty()
        && heard.lasso.is_none()
        && !heard.words.is_empty()
        && heard.words.len() == model.program.model.properties.len()
        && heard.words.iter().all(|w| *w == Word::Holds)
        && model.properties().into_iter().all(|p| model.asks(p) == Some(Asks::Past))
}

/// Asks the engine about each property alone, so one that fails hides no other. Constraints stay in force. None if the
/// model has none, or if Lean has no meaning for them there. `covered` must be safe already: whatever fails is the property.
fn listen(model: &Model, covered: &[usize]) -> Option<Heard> {
    let properties = model.properties();
    if properties.is_empty() || model.reduced() {
        return None;
    }
    let options =
        Options { workers: 4, progress: false, max_distinct: Some(HUNT), ..Options::default() };
    let mut heard = Heard { words: Vec::new(), lasso: None };
    for (index, property) in properties.into_iter().enumerate() {
        let mut program = model.asking_property(covered, property);
        // Only the root existential asks for a fair continuation through
        // the hit. A fair future elsewhere cannot discharge this question.
        if model.program.model.properties.len() == 1
            && fair_reach::bound(&model.program.model.properties[property].formula).is_some()
        {
            heard.words.push(bare_word(&spock_engine::check(&program, &options).outcome));
            continue;
        }
        let (mut word, lasso) = match program.model.properties.last() {
            Some(asked) if linear(&asked.formula) => {
                word(&program, &spock_engine::check(&program, &options).outcome)
            }
            // The engine shows only a prefix, or a path that may end anywhere. Lean finds the behavior itself.
            Some(asked) if asks(&asked.formula).is_some() => {
                (bare_word(&spock_engine::check(&program, &options).outcome), None)
            }
            _ => (Word::Unknown, None),
        };
        if word == Word::Holds {
            word = goes_on(&mut program, &options);
        }
        if heard.lasso.is_none() && !heard.words.contains(&Word::Fails) {
            heard.lasso = lasso.map(|lasso| (index, lasso));
        }
        heard.words.push(word);
    }
    Some(heard)
}

/// What becomes of a word that something holds once each state must have a fair behavior from it. The engine
/// asks for one only if the last property needs a loop to fail. Whether there is one has nothing to do with the
/// property, and "true again and again" needs a loop. The property itself within such a formula can make a
/// product that takes forever.
fn goes_on(program: &mut spock_ir::Program, options: &Options) -> Word {
    if program.model.fairness.is_empty() {
        return Word::Holds;
    }
    let Some(asked) = program.model.properties.last_mut() else { return Word::Unknown };
    {
        use spock_ir::Temporal::{Always, And, Eventually};
        asked.formula = Always(Box::new(Eventually(Box::new(And(vec![])))));
    }
    match spock_engine::check(program, options).outcome {
        Outcome::Ok => Word::Holds,
        Outcome::Error { kind: ErrorKind::Fairness, .. } => Word::Unclosed,
        _ => Word::Unknown,
    }
}

/// The engine's word on one refinement whose spec states a fairness, by its occurrence. `safety` says that a
/// start or a step is none of the spec. Otherwise one that fails does so on a behavior.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Attended {
    occurrence: usize,
    word: Word,
    safety: bool,
}

/// Asks the engine about each of those alone, in the order of the source. None if there is none, or if Lean has
/// no meaning for them there. As for [`listen`], `covered` must be safe already.
fn attend(model: &Model, covered: &[usize]) -> Option<Vec<Attended>> {
    let fair: Vec<_> = model.requests.iter().filter(|r| model.fair(r)).collect();
    if fair.is_empty() || model.constrained() || model.reduced() {
        return None;
    }
    let options =
        Options { workers: 4, progress: false, max_distinct: Some(HUNT), ..Options::default() };
    let ask = |request: &&RefinementRequest| {
        let mut program = model.asking_fair(covered, request);
        let outcome = spock_engine::check(&program, &options).outcome;
        let mut word = word(&program, &outcome).0;
        if word == Word::Holds {
            word = goes_on(&mut program, &options);
        }
        let safety = matches!(
            outcome,
            Outcome::PropertyViolated { .. }
                | Outcome::TemporalViolated { ending: Ending::Prefix, .. }
        );
        Attended { occurrence: request.occurrence, word, safety }
    };
    Some(fair.iter().map(ask).collect())
}

/// What a formula asks that the oldest reader has no meaning for: of the past, by when, of branching time, or of chances. The front
/// end lowers `always(p)` with a past in `p` and `within(k) { leads_to(p, q) }` so. None for every other form.
fn asks(formula: &spock_ir::Temporal) -> Option<Asks> {
    use spock_ir::ProbabilityOp::{AlmostSurely, PositivelyAll, PositivelyExists};
    use spock_ir::Temporal::{Always, Branch, Past, Probability};
    match formula {
        Probability(AlmostSurely, _) => Some(Asks::AlmostSurely),
        Probability(PositivelyAll, _) => Some(Asks::PositivelyAll),
        Probability(PositivelyExists, _) => Some(Asks::PositivelyExists),
        Always(p) if matches!(**p, Past(_)) => Some(Asks::Past),
        Branch(p) => {
            if p.path_ops().any(|op| matches!(op, BranchOp::PossiblyFair(_))) {
                return None;
            }
            Some(deadline(p).map_or(Asks::Branching, Asks::Within))
        }
        _ => None,
    }
}

/// The bound of a deadline over predicates of one state, as `within(k) { leads_to(p, q) }` is lowered.
fn deadline(formula: &BranchFormula) -> Option<u32> {
    let BranchFormula::Paths(BranchOp::Always(None), body) = formula else { return None };
    let BranchFormula::Implies(p, q) = &**body else { return None };
    let BranchFormula::Paths(BranchOp::Inevitably(Some(k)), goal) = &**q else { return None };
    let still = |f: &BranchFormula| f.path_ops().next().is_none();
    (still(p) && still(goal)).then_some(*k)
}

/// What an outcome says of such a property that was added to a safe model.
fn bare_word(outcome: &Outcome) -> Word {
    match outcome {
        Outcome::Ok => Word::Holds,
        Outcome::TemporalViolated { .. } => Word::Fails,
        _ => Word::Unknown,
    }
}

/// Whether a formula is about one behavior at a time and its future. [`asks`] has forms of the others.
fn linear(formula: &spock_ir::Temporal) -> bool {
    use spock_ir::Temporal::{Branch, Probability};
    !matches!(formula, Branch(_) | Probability(..)) && !formula.contains_past()
}

/// What an outcome says of the one property that was added to a safe model. An ending is told by its kind and
/// never by the length of its trace: a prefix and a branch are no behavior that ends in a loop.
fn word(program: &spock_ir::Program, outcome: &Outcome) -> (Word, Option<Lasso>) {
    match outcome {
        Outcome::Ok => (Word::Holds, None),
        Outcome::InvariantViolated { .. }
        | Outcome::PropertyViolated { .. }
        | Outcome::TemporalViolated { ending: Ending::Prefix, .. } => (Word::Fails, None),
        Outcome::TemporalViolated { trace, ending, .. } => match lasso(program, trace, ending) {
            Some(lasso) => (Word::Fails, Some(lasso)),
            None => (Word::Unknown, None),
        },
        Outcome::Error { kind: ErrorKind::Fairness, .. } => (Word::Unclosed, None),
        _ => (Word::Unknown, None),
    }
}

/// The trace of the engine and its ending as they go to Lean. The step that closes the loop must end where
/// the ending says.
fn lasso(
    program: &spock_ir::Program,
    trace: &[spock_engine::State],
    ending: &Ending,
) -> Option<Lasso> {
    let back = match ending {
        Ending::Stutters => None,
        Ending::Back { to, step } => {
            let closes = trace.get(*to).is_some_and(|state| state.fields == step.fields);
            if !closes || *to + 1 >= trace.len() {
                return None;
            }
            Some(*to)
        }
        Ending::Prefix | Ending::Branch | Ending::Probability => return None,
    };
    let states: Vec<_> = trace.iter().map(|state| named_state(program, state)).collect();
    (!states.is_empty()).then_some(Lasso { states, back })
}

/// The initial search, its reduced retry and any recheck of a narrower claim share these limits.
#[derive(Clone, Copy)]
struct FiniteBudget {
    limit: usize,
    memory: u64,
}

impl FiniteBudget {
    fn new(limit: usize, memory: u64) -> Self {
        // An explicit engine budget overrides SPOCK_MAX_MEMORY. Preserve a tighter setting.
        let memory = spock_engine::memory::env_max_memory().map_or(memory, |max| max.min(memory));
        Self { limit, memory }
    }

    /// Memory exhaustion ends the run. It cannot authorize a retry or a fresh search in Lean.
    fn check_memory(self, outcome: &Outcome) -> anyhow::Result<()> {
        anyhow::ensure!(
            !outcome.is_out_of_memory(),
            "not proven: insufficient memory for finite search ({} MB of memory allowed)",
            self.memory.div_ceil(1 << 20)
        );
        Ok(())
    }
}

/// Asks the engine for a counterexample to the invariants, the listed step properties or the
/// `covered` refinements, and for the states it kept if there is none. One search answers both, unless
/// a reduction is needed to finish it.
fn hunt(model: &Model, covered: &[usize], budget: FiniteBudget) -> anyhow::Result<Answer> {
    let FiniteBudget { limit, memory } = budget;
    let program = model.asking(covered);
    let options = Options {
        workers: 4,
        progress: false,
        max_distinct: Some(hunt_budget(limit)),
        max_memory_bytes: Some(memory),
        ..Options::default()
    };
    // Lean replays every state, so the engine may not skip those that a symmetry or a view
    // makes equal.
    let mut whole = program.clone();
    whole.model.symmetry.clear();
    whole.model.view = None;
    let (report, evidence) = spock_engine::check_state_evidence(&whole, &options, limit);
    budget.check_memory(&report.outcome)?;
    Ok(match verdict(&whole, &report.outcome, evidence) {
        Answer::Safe if report.distinct > limit as u64 => Answer::Large { safe: true },
        Answer::Unknown => {
            let large = matches!(report.outcome, Outcome::Error { kind: ErrorKind::Budget, .. });
            if large && whole.model == program.model {
                return Ok(Answer::Large { safe: false });
            }
            // A symmetry or a view may finish the search. So may the ordinary check, which
            // flattens fields, where this one stopped for another reason.
            let retry = spock_engine::check(&program, &options);
            budget.check_memory(&retry.outcome)?;
            match verdict(&program, &retry.outcome, None) {
                Answer::Safe if large => Answer::Large { safe: true },
                Answer::Unknown if large => Answer::Large { safe: false },
                other => other,
            }
        }
        other => other,
    })
}

/// What an outcome says about a program that asks only for what a claim covers ([`Model::asking`]). A
/// start that maps to no start of the spec is a prefix that no behavior mends. Every other ending is
/// about whole behaviors, which no claim here is.
fn verdict(
    program: &spock_ir::Program,
    outcome: &Outcome,
    evidence: Option<StateEvidence>,
) -> Answer {
    match outcome {
        Outcome::Ok => match evidence {
            Some(StateEvidence::Closed(set)) => {
                Answer::Closed(json!({"constrained":set.constrained,
                "nodes":set.nodes.iter().map(tagged).collect::<Vec<_>>()}))
            }
            _ => Answer::Safe,
        },
        Outcome::InvariantViolated { trace, .. }
        | Outcome::Deadlock { trace }
        | Outcome::PropertyViolated { trace, .. }
        | Outcome::TemporalViolated { trace, ending: Ending::Prefix, .. }
        | Outcome::Error { trace, kind: ErrorKind::Undefined, .. } => Answer::Unsafe(
            trace.iter().map(|state| json!({"state":named_state(program, state)})).collect(),
            match (outcome, evidence) {
                (
                    Outcome::InvariantViolated { .. },
                    Some(StateEvidence::ExcludedInvariant(index)),
                ) => Some(index),
                _ => None,
            },
        ),
        _ => Answer::Unknown,
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Scope {
    omitted: Vec<(String, usize)>,
    constraints: Vec<(String, usize)>,
    pending: Vec<(usize, Vec<String>, Vec<String>)>,
}

/// The source reader, in this checkout.
const FRONTEND: &str =
    concat!(env!("CARGO_MANIFEST_DIR"), "/../../../formal/experimental/f0/frontend");

/// Loads the model as `spock check` does and gives what it says when it won't check it. Lean
/// accepts some programs that the engine refuses, and those must not get a verdict.
fn load(entry: Entry<'_>, model: &str) -> anyhow::Result<Model> {
    load_with(entry, model, Constants::Bound)
}

/// Lowering has checked the inheritance chain. A child can replace a hidden
/// list, even with [], but cannot remove the declaration. Specs supply only
/// init, next and fairness.
fn declares_hidden(file: &spock_syntax::ast::File, model: &str) -> anyhow::Result<bool> {
    use spock_syntax::ast::{Item, ModelEntry};

    // Lowering resolves generated law models after trait expansion. Keep Lean's graph raw.
    let expanded = spock_types::lift_effect_traits(file);
    let file = expanded.as_ref().unwrap_or(file);

    // Expanded trait bindings follow the source model name in brackets.
    let mut name = model.split_once('[').map_or(model, |(base, _)| base);
    for _ in &file.items {
        let Some(item) = file.items.iter().find_map(|item| match item {
            Item::Model(m) if m.name.text == name => Some(m),
            _ => None,
        }) else {
            anyhow::bail!("cannot resolve model inheritance");
        };
        if item
            .entries
            .iter()
            .any(|e| matches!(e, ModelEntry::Set { key, .. } if key.text == "hidden"))
        {
            return Ok(true);
        }
        let Some(base) = &item.base else { return Ok(false) };
        name = &base.text;
    }
    anyhow::bail!("cannot resolve model inheritance")
}

fn load_with(entry: Entry<'_>, model: &str, constants: Constants) -> anyhow::Result<Model> {
    let file = spock_syntax::parse(entry.source)
        .map_err(|e| anyhow::anyhow!("engine refused: {}", e.message))?;
    let loaded = spock_types::load_parsed(&file, entry, Some(model), constants).map_err(|all| {
        let why = all.first().map_or("the model didn't load", |d| d.message.as_str());
        anyhow::anyhow!("engine refused: {why}")
    })?;
    if let Some(why) = crate::suite::run::setting_refusal(&loaded.program) {
        anyhow::bail!("engine refused: {why}");
    }
    let (program, requests, expect) = (loaded.program, loaded.refinement_requests, loaded.expect);
    // Each request is found by its indices from here on, so they must fit the lowered model.
    let fits = |(i, r): (usize, &RefinementRequest)| {
        let m = &program.model;
        r.occurrence == i
            && m.step_properties.contains(&r.step)
            && m.refinements[i].map == r.map
            && m.refinements[i].images == Some(r.images)
            && m.properties.get(r.init_property).is_some_and(|p| p.span == r.span)
    };
    anyhow::ensure!(
        requests.len() == program.model.refinements.len() && requests.iter().enumerate().all(fits),
        "refinement inventory drift"
    );
    Ok(Model { program, declares_hidden: declares_hidden(&file, model)?, requests, expect })
}

/// Retain the typed cause of a refusal without changing its public diagnostic.
#[derive(Debug)]
struct AdmissionRefusal {
    kind: ErrorKind,
    message: String,
}

impl std::fmt::Display for AdmissionRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "engine refused: {}", self.message)
    }
}

/// Compiles the model and finds what the engine doesn't support. One state is enough for that,
/// but `init` runs in full. Any answer about the model itself is ignored here.
fn admit(program: &spock_ir::Program, budget: FiniteBudget) -> anyhow::Result<()> {
    let options = Options {
        workers: 1,
        progress: false,
        max_distinct: Some(1),
        max_memory_bytes: Some(budget.memory),
        ..Options::default()
    };
    let outcome = spock_engine::check(program, &options).outcome;
    budget.check_memory(&outcome)?;
    if let Outcome::Error { message, kind, .. } = outcome
        && matches!(kind, ErrorKind::Internal | ErrorKind::Limit | ErrorKind::EmptyInit)
    {
        return Err(anyhow::Error::msg(AdmissionRefusal { kind, message }));
    }
    Ok(())
}

/// What the engine says of a model that has only assumptions: the first that is not true, if there is one.
/// Each is checked alone, because the engine doesn't say which is undefined. A constant without a value
/// is no answer about an assumption, and neither is anything else that ends a check.
fn assume(program: &spock_ir::Program) -> anyhow::Result<Option<Unmet>> {
    let options = Options { workers: 1, progress: false, ..Options::default() };
    let mut asked = program.clone();
    let mut outcome = |assumptions| {
        asked.model.assumptions = assumptions;
        spock_engine::check(&asked, &options).outcome
    };
    match outcome(vec![]) {
        Outcome::Ok => {}
        Outcome::Error { message, .. } => anyhow::bail!("engine refused: {message}"),
        _ => anyhow::bail!("engine refused: the model has states"),
    }
    for (index, assumption) in program.model.assumptions.iter().enumerate() {
        match outcome(vec![*assumption]) {
            Outcome::Ok => {}
            Outcome::AssumptionViolated { .. } => return Ok(Some(Unmet::False(index))),
            Outcome::Error { kind: ErrorKind::Undefined, trace, .. } if trace.is_empty() => {
                return Ok(Some(Unmet::Undefined(index)));
            }
            Outcome::Error { message, .. } => anyhow::bail!("engine refused: {message}"),
            _ => anyhow::bail!("engine refused: the model has states"),
        }
    }
    Ok(None)
}

/// Whether Lean's result for a model without states may be given out: it lists every assumption that the
/// engine reads, in order, it omits nothing without consent, and both say the same of the same entry.
fn agreed(
    result: &Disposition,
    expected: &[&str],
    found: Option<Unmet>,
    consent: bool,
) -> anyhow::Result<()> {
    let (assumptions, omitted, failure) = match result {
        Disposition::Unverified { .. } => return Ok(()),
        Disposition::AssumptionsChecked { assumptions, omitted, .. } => {
            (assumptions, omitted, None)
        }
        Disposition::AssumptionsRefuted { assumptions, omitted, failure, .. } => {
            (assumptions, omitted, Some(*failure))
        }
        _ => anyhow::bail!("a claim about states for a model without any"),
    };
    let listed = !assumptions.is_empty()
        && assumptions.len() == expected.len()
        && assumptions.iter().zip(expected).enumerate().all(|(i, (entry, name))| {
            entry.index == i
                && entry.position == assumptions[0].position
                && last(&entry.name) == last(name)
        });
    anyhow::ensure!(listed, "assumption drift");
    anyhow::ensure!(omitted.is_empty() || consent, "projection drift");
    anyhow::ensure!(
        failure == found,
        "engine disagrees: {}",
        match found {
            None => "it found every assumption true".to_owned(),
            Some(Unmet::False(i)) => format!("it found assumption {i} false"),
            Some(Unmet::Undefined(i)) => format!("it found assumption {i} undefined"),
        }
    );
    Ok(())
}

/// Lean's answer to a request, with the digest of what was sent. A receipt has to name it.
fn ask(run: &Run, request: &serde_json::Value, grade: bool) -> anyhow::Result<Reply> {
    let (bytes, digest) = invoke(run, request, "check.py", grade)?;
    Reply::read(&bytes, digest)
}

fn invoke(
    run: &Run,
    request: &serde_json::Value,
    script: &str,
    grade: bool,
) -> anyhow::Result<(Vec<u8>, String)> {
    let projected = request.get("projected_rank").is_some();
    let request = serde_json::to_vec(request)?;
    let mut checker = Command::new("python3");
    checker
        .args(["-I", "-B", &format!("{FRONTEND}/cli/{script}")])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped());
    if grade || projected {
        checker.arg("--keep-audit");
    }
    let output = run.output(&mut checker, &request)?;
    anyhow::ensure!(output.status.success(), "checker failed");
    if projected {
        // Run::output assigns a fresh private TMPDIR to the supervised job.
        // Bind stdout to Lean's own audit even if both JSON copies were changed.
        let dir = checker
            .get_envs()
            .find_map(|(key, value)| (key == "TMPDIR").then_some(value).flatten())
            .ok_or_else(|| anyhow::anyhow!("missing audit directory"))?;
        let path = std::path::Path::new(dir).join("settled/projected.json");
        let response: serde_json::Value = serde_json::from_slice(&output.stdout)?;
        if response.get("projected_rank").is_some() || path.try_exists()? {
            let audited: spec_rank::Projected = serde_json::from_slice(&std::fs::read(path)?)?;
            anyhow::ensure!(
                response.get("projected_rank") == Some(&json!(audited)),
                "projected rank audit drift"
            );
        }
    }
    Ok((output.stdout, format!("{:x}", Sha256::digest(&request))))
}

fn check_options(fair_past: bool) -> anyhow::Result<()> {
    allowed_options(|id| {
        fair_past && matches!(id, "experimental_fair_past" | "json")
            || matches!(
                id,
                "experimental_expectation_grade"
                    | "experimental_allow_projection"
                    | "experimental_source_hint"
            )
    })
}

fn allowed_options(extra: impl Fn(&str) -> bool) -> anyhow::Result<()> {
    // Reject any other explicitly requested behavior, including future CLI options.
    let mut schema = Cli::command();
    let parsed = schema.try_get_matches_from_mut(std::env::args_os())?;
    let command = parsed.subcommand_matches("check").unwrap_or(&parsed);
    let options =
        schema.find_subcommand("check").ok_or_else(|| anyhow::anyhow!("missing check command"))?;
    for arg in options.get_arguments() {
        let id = arg.get_id();
        if command.value_source(id.as_str()) == Some(ValueSource::CommandLine)
            && !extra(id.as_str())
            && !matches!(
                id.as_str(),
                "paths"
                    | "model"
                    | "experimental_source_certificate"
                    | "experimental_source_limit"
                    | "experimental_source_seconds"
                    | "experimental_source_memory"
            )
        {
            anyhow::bail!("incompatible option {id}");
        }
    }
    Ok(())
}

fn check(args: &CheckArgs, run: &Run, raw: &grade::Fallback) -> anyhow::Result<Reply> {
    check_options(false)?;
    let [path] = args.suite.paths.as_slice() else {
        anyhow::bail!("one source file required");
    };
    let Some(model) = &args.suite.model else { anyhow::bail!("--model required") };
    let Some(entry) = path.to_str() else { anyhow::bail!("expected UTF-8 path") };
    let hint = match &args.experimental_source_hint {
        Some(file) => serde_json::from_slice(&std::fs::read(file)?)
            .map_err(|e| anyhow::anyhow!("hint rejected: {e}"))?,
        None => serde_json::Value::Null,
    };
    anyhow::ensure!(
        args.experimental_source_hint.is_none() || hint.is_object(),
        "hint rejected: not an object"
    );
    let source = std::fs::read_to_string(path)?;
    let root = SourceRoot::infer_on_disk(entry)?;
    let imports = grade::Imports::default();
    let files: &dyn spock_types::Files =
        if args.experimental_expectation_grade { &imports } else { &Disk };
    let input = Entry { path: entry, source: &source, root: &root, files };
    let read = load(input, model)?;
    let limit = match args.experimental_source_limit {
        Some(limit) => limit.get(),
        None if hint.is_null() => read.replay_limit(),
        None => LIMIT,
    };
    let budget = FiniteBudget::new(limit, args.experimental_source_memory);
    selected(
        run,
        input,
        read,
        budget,
        hint,
        args.experimental_allow_projection,
        args.experimental_expectation_grade.then_some(raw),
    )
    .map(|(reply, _)| reply)
}

fn graph(input: Entry<'_>, model: &str) -> anyhow::Result<serde_json::Value> {
    let Entry { path: entry, source, root, files: reader } = input;
    let ast = spock_syntax::parse(source).map_err(|e| anyhow::anyhow!("{}", e.message))?;
    let used = spock_types::used_files(&ast, entry, root, reader)
        .map_err(|e| anyhow::anyhow!("{}", e.message))?;
    let mut files = vec![json!({"path":entry,"module":root.module_of(entry),"ast":ast})];
    for (path, imported) in used {
        files.push(json!({"path":path,"module":root.module_of(&path),"ast":imported}));
    }
    let models = spock_types::models(&ast);
    anyhow::ensure!(models.iter().any(|name| name == model), "unknown model");
    // No translation results are supplied to the source reader.
    let graph =
        json!({"entry":entry,"root":root.dir_path(),"files":&files,"models":models,"lowered":{}});
    Ok(graph)
}

fn selected(
    run: &Run,
    input: Entry<'_>,
    read: Model,
    budget: FiniteBudget,
    hint: serde_json::Value,
    consent: bool,
    grade: Option<&grade::Fallback>,
) -> anyhow::Result<(Reply, Option<serde_json::Value>)> {
    let model = &read.program.model.name;
    let limit = budget.limit;
    // A model without states has nothing to search, and no answer about its assumptions is a refusal.
    let stateless = read.program.model.assumptions_only;
    anyhow::ensure!(!stateless || hint.is_null(), "hint rejected: a model without states");
    let unmet = if stateless { assume(&read.program)? } else { None };
    if !stateless && let Err(error) = admit(&read.program, budget) {
        // This is still an admission failure, even if the optional initializer
        // comparison succeeds. Never enter the state proof path on a refusal.
        let Some(raw) = grade.filter(|_| {
            consent
                && hint.is_null()
                && read.expect == Expect::EmptyInit
                && error
                    .downcast_ref::<AdmissionRefusal>()
                    .is_some_and(|e| e.kind == ErrorKind::EmptyInit)
        }) else {
            return Err(error);
        };
        let mut reply = unverified(error.to_string());
        if raw.set(record(Some(model), &reply)).is_ok()
            && !run.overdue()
            && let Ok(graph) = graph(input, model)
        {
            let request = json!({"graph":graph, "model":model, "consent":consent,
                "limit":limit, "hint":hint});
            reply.grade = grade::initializer(run, &request, &read, budget);
        }
        return Ok((reply, None));
    }
    let graph = graph(input, model)?;
    if stateless {
        let said = match unmet {
            None => json!({"assumptions":"checked"}),
            Some(Unmet::False(index)) => json!({"assumptions":"false","index":index}),
            Some(Unmet::Undefined(index)) => json!({"assumptions":"undefined","index":index}),
        };
        let mut reply = ask(
            run,
            &json!({"graph":graph,"model":model,"consent":consent,"limit":LIMIT,
            "hint":null,"engine":said,"stateless":true}),
            grade.is_some(),
        )?;
        let expected: Vec<&str> =
            read.program.model.assumptions.iter().map(|f| read.name(*f)).collect();
        agreed(&reply.result, &expected, unmet, consent)?;
        // A claim about assumptions lists every setting that it drops as omitted, and gives no reasons.
        anyhow::ensure!(reply.attested.omissions.is_none(), "omission drift");
        anyhow::ensure!(reply.attested.inductive.is_none(), "inductive scope drift");
        anyhow::ensure!(reply.attested.hidden.is_none(), "hidden scope drift");
        anyhow::ensure!(reply.attested.continuation.is_none(), "continuation drift");
        reply.attests()?;
        if let Some(raw) = grade {
            grade::finish(run, raw, &mut reply, &read, &graph, budget);
        }
        return Ok((reply, None));
    }
    // Without a violation from this search, the checker attempts a proof by induction from this source alone.
    let answer = hunt(&read, &read.coverable(), budget)?;
    // A property is judged only where nothing else fails, and so is a fairness. A hint proposes a claim about
    // something else.
    let (heard, attended) = match &answer {
        Answer::Safe | Answer::Closed(_) | Answer::Large { safe: true } if hint.is_null() => {
            (listen(&read, &read.coverable()), attend(&read, &read.coverable()))
        }
        _ => (None, None),
    };
    let mut found = match &answer {
        Answer::Unsafe(trace, _) => json!({"trace":trace}),
        Answer::Closed(set) => json!({"certificate":set}),
        Answer::Large { .. } => json!({"large":true}),
        Answer::Safe | Answer::Unknown => serde_json::Value::Null,
    };
    if let Answer::Unsafe(_, Some(index)) = &answer
        && hint.is_null()
        && read.constrained()
        && !read.reduced()
        && read.requests.is_empty()
        && read.listed().is_empty()
        && read.program.model.properties.is_empty()
        && read.program.model.fairness.is_empty()
    {
        found["excluded_invariant"] = json!(index);
    }
    let closed = matches!(answer, Answer::Closed(_));
    let history = history(&answer, &read, heard.as_ref());
    if history {
        found["history"] = json!(true);
    }
    if let Some(said) = heard.as_ref().and_then(|heard| heard.proposal(closed)) {
        found["temporal"] = said;
        // Lean needs the states for these, and it looks for a behavior itself.
        let told = heard.as_ref().map(|heard| &heard.words[..]).unwrap_or_default();
        for (property, word) in read.properties().into_iter().zip(told) {
            if let Some(asks) = read.asks(property)
                && closed
                && !read.constrained()
                && matches!(word, Word::Holds | Word::Fails)
            {
                if asks.reader() == Reader::Chances {
                    found["chances"] = json!(true);
                    continue;
                }
                // A deadline can be written with the operators of branching time as well. Lean tells them apart.
                if asks != Asks::Past {
                    found["branching"] = json!(true);
                }
                if asks != Asks::Branching {
                    found["past"] = json!(true);
                }
            }
        }
    }
    if let Some(all) = &attended {
        // Lean needs the states for these, and it looks for a behavior itself.
        if closed && all.iter().any(|a| matches!(a.word, Word::Holds | Word::Fails)) {
            found["fair"] = json!(all.iter().map(|a| a.word).collect::<Vec<_>>());
        }
    }
    let mut request = json!({"graph":graph,"model":model,"consent":consent,
        "limit":limit,"hint":hint,"engine":found});
    let reach = fair_reach::expected(&graph, model, &read, heard.as_ref());
    if let Some(proof) = &reach {
        request["fair_reach"] = json!(proof);
    }
    let progress = hint.is_null()
        && read.progress()
        && !matches!(answer, Answer::Unsafe(..))
        && !heard.as_ref().is_some_and(Heard::conflicts_with_progress);
    if progress {
        request["progress"] = json!({"constrained":read.constrained(),
            "properties":read.properties().len(),"strong":read.strengths()});
    }
    let spec = if hint.is_null()
        && !matches!(answer, Answer::Unsafe(..))
        && !heard.as_ref().is_some_and(Heard::conflicts_with_progress)
        && !attended.iter().flatten().any(|a| matches!(a.word, Word::Fails | Word::Unclosed))
    {
        spec_rank::expected(&graph, model, &read)
    } else {
        None
    };
    if spec.is_some() {
        request["spec_rank"] = json!(true);
    }
    let projection = if consent
        && closed
        && hint.is_null()
        && !heard.as_ref().is_some_and(Heard::conflicts_with_progress)
    {
        spec_rank::projection(&graph, &read)
    } else {
        None
    };
    if let Some(expected) = &projection {
        request["projected_rank"] = json!(expected.selection);
    }
    let reply = ask(run, &request, grade.is_some())?;
    let (result, sent) = (&reply.result, &reply.sent);
    reply.attests()?;
    spec_rank::check_projection(&reply, projection.as_ref())?;
    if let Disposition::RefutedAtExcludedSuccessor { excluded_successor, .. } = result {
        excluded_successor.agrees(&found, &graph, &read)?;
    }
    // The engine's own reading of the model says whether it is constrained.
    let constrained = read.constrained();
    anyhow::ensure!(accounted(result, &read.names()), "step property drift");
    let proved_spec = reply.attested.spec_rank.is_some();
    if proved_spec {
        spec_rank::agrees(&reply, spec.ok_or_else(|| anyhow::anyhow!("unexpected spec ranking"))?)?;
    } else {
        anyhow::ensure!(inventoried(result, &read.entries()), "refinement drift");
    }
    complete(result, &reply.attested, &read)?;
    anyhow::ensure!(
        explained(result, reply.attested.omissions.as_deref(), &read.expect),
        "omission drift"
    );
    let proved_progress = reply.attested.progress.is_some();
    if let Some(proof) = &reply.attested.fair_reach {
        anyhow::ensure!(Some(proof) == reach.as_ref(), "fair reachability drift");
    } else if proved_progress {
        anyhow::ensure!(progress, "unexpected progress proof");
        progress_agrees(&reply, &read)?;
    } else if !proved_spec && reply.attested.ranking.is_none() {
        judged(result, &read, heard.as_ref(), sent)?;
        recalled(result, &read, heard.as_ref(), sent)?;
        if let Disposition::VerifiedFull { engine, past: Some(_), .. } = result {
            anyhow::ensure!(
                history == matches!(engine, Engine::Induction),
                "history strategy drift"
            );
        }
        forked(result, &read, heard.as_ref(), sent)?;
        chanced(result, &read, heard.as_ref(), sent)?;
        confines(result, &read, heard.as_ref(), sent)?;
        fairly(result, &read, attended.as_deref(), sent)?;
        behaves(result, &read, heard.as_ref(), attended.as_deref(), sent)?;
    }
    if let Some(imports) = &reply.attested.imports {
        let paths: Vec<&str> = graph["files"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|file| file["path"].as_str())
            .collect();
        anyhow::ensure!(sourced(result, imports, &paths), "import drift");
    }
    match result {
        Disposition::VerifiedFull { .. } => {
            anyhow::ensure!(!constrained, "constraint drift");
        }
        Disposition::VerifiedFullConstrained { scope, .. } => {
            anyhow::ensure!(
                scope.omitted.is_empty() && scope.pending.is_empty(),
                "projection drift"
            );
            anyhow::ensure!(constrained && !scope.constraints.is_empty(), "constraint drift");
        }
        Disposition::VerifiedProjected { scope, .. } => {
            anyhow::ensure!(constrained != scope.constraints.is_empty(), "constraint drift");
            anyhow::ensure!(consent && !scope.omitted.is_empty(), "projection drift");
        }
        Disposition::RefutedAtExcludedSuccessor { scope, failure, states, .. }
        | Disposition::Refuted { scope, failure, states, .. } => {
            anyhow::ensure!(constrained != scope.constraints.is_empty(), "constraint drift");
            anyhow::ensure!(
                consent || (scope.omitted.is_empty() && scope.pending.is_empty()),
                "projection drift"
            );
            anyhow::ensure!(!failure.is_null() && *states > 0, "empty counterexample");
        }
        Disposition::AssumptionsChecked { .. } | Disposition::AssumptionsRefuted { .. } => {
            anyhow::bail!("a claim about no state for a model with states");
        }
        Disposition::Unverified { .. } => {}
    }
    let answer = same_scope(result, answer, &read, budget)?;
    let mut reply = reply.with_comparison(&answer)?;
    if proved_spec {
        // Fair map comparison is unavailable on constrained systems.
        reply.engine_unanswered = true;
    }
    if proved_progress {
        reply.engine_unanswered |= !heard.is_some_and(|h| {
            h.words.len() == read.properties().len() && h.words.iter().all(|w| *w == Word::Holds)
        });
    }
    if let Some(clauses) = &reply.attested.continuation {
        let Some(receipt) = &mut reply.attested.receipt else { anyhow::bail!("no receipt") };
        receipt.continuation = Some(bind_continuation(input, &graph, model, receipt, clauses)?);
    }
    let trace = if let Answer::Unsafe(trace, _) = answer { Some(trace) } else { None };
    if let Some(raw) = grade.filter(|_| reply.attested.projected_rank.is_none()) {
        grade::finish(run, raw, &mut reply, &read, &graph, budget);
    }
    Ok((reply, trace))
}

/// An ordinary proof covers all source properties with the original fairness strengths.
fn progress_agrees(reply: &Reply, model: &Model) -> anyhow::Result<()> {
    let a = &reply.attested;
    let origin = a.receipt.as_ref().and_then(|r| r.invariants);
    anyhow::ensure!(
        a.inductive.is_none() && a.hidden.is_none() && a.omissions.is_none(),
        "progress scope drift"
    );
    let proof = match (&reply.result, &a.progress) {
        (Disposition::VerifiedFull { engine: Engine::Induction, .. }, Some(p))
            if !model.constrained() && origin.is_some() =>
        {
            p
        }
        _ => anyhow::bail!("progress strategy drift"),
    };
    anyhow::ensure!(proof.request == reply.sent, "stale progress receipt");
    anyhow::ensure!(
        proof.properties == model.properties().len() && proof.strong == model.strengths(),
        "progress obligation drift"
    );
    Ok(())
}

/// A saved claim can be checked without running the binary again. Bind the ordered
/// instances to the request and the bytes of every file in the graph sent to Lean.
/// An import re-read after replay must still give the exact parser tree in that graph.
fn bind_continuation(
    input: Entry<'_>,
    graph: &serde_json::Value,
    model: &str,
    receipt: &Receipt,
    clauses: &[Clause],
) -> anyhow::Result<ContinuationBinding> {
    let Some(files) = graph["files"].as_array() else { anyhow::bail!("missing graph") };
    let mut sources = Vec::new();
    for file in files {
        let Some(path) = file["path"].as_str() else { anyhow::bail!("missing path") };
        let imported;
        let source = if path == input.path {
            input.source
        } else {
            imported = input.files.read(path).map_err(anyhow::Error::msg)?;
            let ast =
                spock_syntax::parse(&imported).map_err(|e| anyhow::anyhow!("{}", e.message))?;
            anyhow::ensure!(json!(ast) == file["ast"], "import drift");
            &imported
        };
        sources.push((path, format!("{:x}", Sha256::digest(source.as_bytes()))));
    }
    // Compact UTF-8 JSON, sorted object keys, as in cli/corpus.py.
    let mut evidence = json!([receipt.request, receipt.statement, model, sources, clauses]);
    evidence.sort_all_objects();
    Ok(ContinuationBinding {
        files: sources.into_iter().map(|(path, _)| path.to_owned()).collect(),
        digest: format!("{:x}", Sha256::digest(serde_json::to_vec(&evidence)?)),
    })
}

/// Whether a conclusion says why each test expectation that it drops unjudged is no part of the check, and says it of
/// no other setting. The reason has to be what the engine read in the source.
fn explained(result: &Disposition, omissions: Option<&[Omission]>, expect: &Expect) -> bool {
    let Some(claimed) = result.claimed() else { return omissions.is_none() };
    let read = match expect {
        Expect::Ok => Some(Expectation::Ok),
        Expect::Deadlock => Some(Expectation::Deadlock),
        Expect::EmptyInit => Some(Expectation::EmptyInit),
        Expect::Assumption(_)
        | Expect::Invariant(_)
        | Expect::StepProperty(_)
        | Expect::Property(_) => None,
    };
    let listed =
        |setting| claimed.scope.is_some_and(|scope| scope.omitted.iter().any(|s| s == setting));
    match omissions {
        Some([one]) => {
            let Reason::TestExpectation(said) = one.reason;
            one.setting.0 == "expect" && listed(&one.setting) && read == Some(said)
        }
        Some(_) => false,
        // `ok` is also what a source without `expect` has, so then it must not be listed at all.
        None => match read {
            Some(Expectation::Ok) => !claimed.omits("expect"),
            Some(Expectation::Deadlock | Expectation::EmptyInit) => false,
            None => true,
        },
    }
}

/// Lean checks binder values, action definedness and a common fair continuation.
/// Compare the ordered nonempty groups of instances with the engine's declarations.
fn standalone(clauses: &[Clause], model: &Model) -> bool {
    let Some(first) = clauses.first() else { return false };
    let m = &model.program.model;
    let mut groups = clauses.chunk_by(|a, b| a.index == b.index);
    m.properties.is_empty()
        && m.refinements.iter().all(|r| r.fairness.is_empty())
        && m.symmetry.is_empty()
        && !model.constrained()
        && m.fairness.iter().enumerate().all(|(index, f)| {
            groups.next().is_some_and(|group| {
                (!f.binders.is_empty() || group.len() == 1)
                    && group.iter().all(|c| {
                        c.position == first.position
                            && c.index == index
                            && c.strong == f.strong
                            && c.names.len() == f.binders.len()
                            && c.values.len() == f.binders.len()
                    })
            })
        })
        && groups.next().is_none()
}

impl TraceDeclarations {
    /// Follow the same action-position edges as lowering. An enabledness test is
    /// not a step. Ask the engine for each giver, including the implicit defaults.
    fn owners_agree(&self, program: &spock_ir::Program) -> bool {
        let m = &program.model;
        let mut todo = vec![m.next];
        let mut reached = std::collections::HashSet::new();
        while let Some(id) = todo.pop() {
            if reached.insert(id) {
                let Some(action) = program.actions.get(id.index()) else { return false };
                action.body.visit(&mut |_| {}, &mut |callee| todo.push(callee));
            }
        }
        reached.remove(&m.next);
        reached.remove(&m.init);
        let owners: std::collections::HashMap<_, _> =
            self.owners.iter().map(|(name, giver)| (name.as_str(), *giver)).collect();
        owners.len() == self.owners.len()
            && owners.len() == reached.len()
            && reached.into_iter().all(|id| {
                program.actions.get(id.index()).is_some_and(|action| {
                    // Lowering already uses module::type::action for imported methods.
                    // Keep the whole identity and reject file-qualified linker names.
                    !action.name.contains(['/', '\\', '#'])
                        && owners.get(action.name.as_str()) == Some(&m.role(id).giver)
                })
            })
    }
}

/// Whether a conclusion accounts for the settings that no older check here looks at. Each that the engine reads is
/// listed as omitted, or a part of the conclusion is about it. So a claim that calls itself full, and is not, gets no
/// further than this.
fn complete(result: &Disposition, attested: &Attested, model: &Model) -> anyhow::Result<()> {
    let trace = attested.trace.as_ref();
    anyhow::ensure!(
        attested.hidden.as_ref() == trace.and_then(|d| d.hidden.as_ref()),
        "hidden scope drift"
    );
    let Some(claimed) = result.claimed() else { return Ok(()) };
    let m = &model.program.model;
    let left = |setting: &str| claimed.omits(setting);
    let matches = |steps: &Steps, ids: &[ActionId]| {
        steps.names.len() == ids.len()
            && steps.names.iter().zip(ids).all(|(name, id)| {
                model.program.actions.get(id.index()).is_some_and(|a| name == last(&a.name))
            })
    };
    for (key, expected, listed) in [
        ("hidden", model.declares_hidden.then_some(m.hidden.as_slice()), attested.hidden.as_ref()),
        ("log", m.log.as_ref().map(std::slice::from_ref), trace.and_then(|d| d.log.as_ref())),
        ("inputs", m.inputs.as_deref(), trace.and_then(|d| d.inputs.as_ref())),
        ("environment", m.environment.as_deref(), trace.and_then(|d| d.environment.as_ref())),
    ] {
        let accounted = match (expected, listed) {
            (Some(ids), Some(xs)) => !left(key) && matches(xs, ids),
            (Some(_), None) => trace.is_none() && left(key),
            (None, None) => !left(key),
            (None, Some(_)) => false,
        };
        anyhow::ensure!(accounted, "{key} scope drift");
    }
    if let Some(d) = trace {
        anyhow::ensure!(
            (d.hidden.is_some() || d.inputs.is_some() || d.log.is_some())
                && d.owners_agree(&model.program),
            "trace ownership drift"
        );
    }
    // A wrapped proof lists every declared predicate, even ones also in invariants.
    // The kernel checks its linked position and the combined invariant slots.
    let covered = match &attested.inductive {
        None => m.inductive.is_empty() || left("inductive"),
        Some(list) => {
            !left("inductive")
                && !list.names.is_empty()
                && list.names.len() == m.inductive.len()
                && list
                    .names
                    .iter()
                    .zip(&m.inductive)
                    .all(|(name, id)| name == last(model.name(*id)))
        }
    };
    anyhow::ensure!(covered, "inductive scope drift");
    // Its inventory, strategy and entire scope were compared in spec_rank::agrees.
    if attested.spec_rank.is_some() {
        return Ok(());
    }
    let judged = attested.fair_reach.is_some()
        || claimed.temporal.is_some()
        || claimed.past.is_some()
        || claimed.branching.is_some()
        || claimed.chances.is_some()
        || claimed.confined.is_some()
        || claimed.fair.is_some()
        || claimed.behavior.is_some();
    if let Some(clauses) = &attested.continuation {
        let finite = matches!(
            result,
            Disposition::VerifiedFull { engine: Engine::Finite, .. }
                | Disposition::VerifiedProjected { engine: Engine::Finite, .. }
        );
        anyhow::ensure!(
            finite
                && !judged
                && !left("fairness")
                && attested.inductive.is_none()
                && attested.hidden.is_none()
                && attested.imports.is_none()
                && attested.ranking.is_none()
                && attested.progress.is_none()
                && standalone(clauses, model),
            "continuation drift"
        );
    } else {
        anyhow::ensure!(
            m.fairness.is_empty()
                || left("fairness")
                || judged
                || attested.ranking.is_some()
                || attested.progress.is_some(),
            "fairness scope drift"
        );
    }
    match &attested.symmetry {
        None => anyhow::ensure!(m.symmetry.is_empty() || left("symmetry"), "symmetry scope drift"),
        Some(symmetry) => {
            let [of] = m.symmetry[..] else { anyhow::bail!("symmetry drift") };
            let counted = match result {
                Disposition::Refuted { .. } => symmetry.states.is_none(),
                Disposition::VerifiedFull { .. } | Disposition::VerifiedProjected { .. } => {
                    symmetry.states.is_some_and(|states| states > 0)
                }
                _ => false,
            };
            let named = last(&model.program.types[of.index()].name) == last(&symmetry.of);
            // The statement is about the states, so what is about the steps is open.
            let bare = claimed.steps.is_none()
                && claimed.refinements.is_none()
                && !judged
                && !claimed.handlers
                && !claimed.generics
                && attested.imports.is_none()
                && attested.ranking.is_none();
            anyhow::ensure!(counted && named && bare && !left("symmetry"), "symmetry drift");
        }
    }
    let Some(ranking) = &attested.ranking else {
        anyhow::ensure!(m.rankings.is_empty() || left("rankings"), "ranking scope drift");
        return Ok(());
    };
    let entry = m.rankings.get(ranking.index);
    let known = entry.is_some_and(|entry| last(&entry.property) == last(&ranking.property));
    let listed = model.properties();
    let alone = matches!(listed[..], [only]
        if last(&m.properties[only].name) == last(&ranking.property));
    let bare = claimed.steps.is_none()
        && claimed.refinements.is_none()
        && !judged
        && !claimed.handlers
        && !claimed.generics
        && attested.imports.is_none();
    let symbolic =
        matches!(result, Disposition::VerifiedProjected { engine: Engine::Induction, .. });
    anyhow::ensure!(known && bare && symbolic, "ranking drift");
    // It covers the fairness that it uses, and the one property. Every other ranking stays open.
    anyhow::ensure!(
        !left("fairness")
            && left("properties") != alone
            && left("rankings") != (m.rankings.len() == 1),
        "ranking scope drift"
    );
    Ok(())
}

/// Whether every place that a claim about a source with imports names has an origin, in a file that was sent.
fn sourced(result: &Disposition, imports: &Imports, files: &[&str]) -> bool {
    let Some(claimed) = result.claimed() else { return false };
    let within = |position: usize| position < imports.origins.len();
    let known = |file: &str| files.contains(&file);
    let scope = claimed.scope.is_none_or(|scope| {
        scope.omitted.iter().chain(&scope.constraints).all(|(_, at)| within(*at))
            && scope.pending.iter().all(|(at, _, _)| within(*at))
    });
    let entries =
        claimed.refinements.unwrap_or_default().iter().all(|entry| within(entry.position));
    let clauses = claimed.behavior.is_none_or(|all| {
        all.properties.iter().all(|x| within(x.position))
            && all.requests.iter().all(|x| within(x.position))
            && all.fairness.iter().all(|x| within(x.position))
            && all.vacant.iter().chain(&all.views).all(|x| within(x.position))
    });
    !imports.origins.is_empty()
        && scope
        && entries
        && clauses
        && claimed.steps.is_none_or(|steps| within(steps.position))
        && imports.items.iter().all(|item| known(&item.file))
        && imports.origins.iter().all(|origin| match origin {
            Origin::Entry { file, .. } | Origin::Given { file, .. } => known(file),
            Origin::Value(at) => known(&at.file),
        })
}

/// The engine's answer about the refinements that the proof judges. Lean may have no meaning for one that
/// the engine checked first, and then the engine is asked again without it. A claim that says nothing about
/// the refinements gets the first answer, so a failure of one still withholds it.
fn same_scope(
    result: &Disposition,
    answer: Answer,
    model: &Model,
    budget: FiniteBudget,
) -> anyhow::Result<Answer> {
    match result.selected() {
        Some(judged) if judged != model.coverable() => hunt(model, &judged, budget),
        _ => Ok(answer),
    }
}

/// Whether a conclusion names the step properties that the engine reads, or lists them as omitted. Lean
/// names a function without its type. An empty setting is one that the engine does not see.
fn accounted(result: &Disposition, expected: &[&str]) -> bool {
    let Some(claimed) = result.claimed() else { return true };
    let (covered, omitted) = (claimed.steps, claimed.omits("step_properties"));
    // A step can only fail in a listed place of a covered setting.
    let failing = match result {
        Disposition::Refuted { failure, .. } => {
            failure.get("stepPropertyFalse").or_else(|| failure.get("stepPropertyFault"))
        }
        _ => None,
    };
    let placed = failing.is_none_or(|step| {
        let slot = step["slot"].as_u64().and_then(|slot| usize::try_from(slot).ok());
        covered.zip(slot).is_some_and(|(steps, slot)| slot < steps.names.len())
    });
    if !placed {
        return false;
    }
    match covered {
        Some(steps) => {
            !omitted
                && steps.names.len() == expected.len()
                && steps
                    .names
                    .iter()
                    .zip(expected)
                    .all(|(name, full)| full.rsplit("::").next() == name.rsplit("::").next())
        }
        None => omitted || expected.is_empty(),
    }
}

/// An entry of `refines` as the engine reads it: its spec, its map, and whether the spec is fair.
struct Expected<'a> {
    spec: &'a str,
    map: &'a str,
    fair: bool,
}

/// The last name of a path. Lean writes the module of a spec before a `#`.
fn last(path: &str) -> &str {
    path.rsplit(['#', ':']).next().unwrap_or(path)
}

/// Whether a conclusion says what became of every entry of `refines`, in the order of the list, and
/// its scope lists as pending the ones that it does not decide and no others.
fn inventoried(result: &Disposition, expected: &[Expected<'_>]) -> bool {
    let Some(claimed) = result.claimed() else { return true };
    let omitted = claimed.omits("refines");
    let pending = claimed.scope.map_or(&[][..], |scope| scope.pending.as_slice());
    let failing = match result {
        Disposition::Refuted { failure, .. } => {
            failure.get("refinementStart").or_else(|| failure.get("refinementStep"))
        }
        _ => None,
    };
    let Some(entries) = claimed.refinements else {
        // An older statement judges none, and says so.
        return failing.is_none()
            && pending.len() == expected.len()
            && omitted != expected.is_empty();
    };
    let named =
        |path: &[String], name: &str| path.last().is_some_and(|found| last(found) == last(name));
    let known = entries.len() == expected.len()
        && entries.iter().zip(expected).enumerate().all(|(i, (entry, read))| {
            entry.index == i
                && entry.position == entries[0].position
                && named(&entry.spec, read.spec)
                && named(&entry.map, read.map)
                && match entry.standing {
                    Standing::Selected => !read.fair,
                    Standing::Fair => read.fair,
                    Standing::Unsupported(_) => true,
                    // Only a symbolic proof asks for none, and it has the older statement.
                    Standing::Unasked => false,
                }
        });
    // A safe model decides all that were selected. A counterexample decides at most the one that fails. What
    // becomes of a fair one is what [`fairly`] checks.
    let settled = |entry: &Refinement| {
        claimed
            .asked()
            .and_then(|requests| requests.get(entry.index))
            .is_some_and(|asked| !asked.open)
    };
    let decided = |entry: &Refinement| {
        (entry.standing == Standing::Selected || entry.standing == Standing::Fair && settled(entry))
            && match (result, failing) {
                // The model is safe if a property of branching time or about chances fails, and so is each of them.
                (
                    Disposition::Refuted { branching: Some(_), .. }
                    | Disposition::Refuted { chances: Some(_), .. },
                    None,
                ) => true,
                (Disposition::Refuted { .. }, None) if entry.standing == Standing::Fair => true,
                (Disposition::Refuted { .. }, None) => false,
                (_, None) => true,
                (_, Some(at)) => *at == json!({"position":entry.position,"index":entry.index}),
            }
    };
    let open: Vec<&Refinement> = entries.iter().filter(|entry| entry.open).collect();
    known
        && entries.iter().all(|entry| entry.open != decided(entry))
        && (failing.is_none() || open.len() + 1 == entries.len())
        && omitted != open.is_empty()
        && pending.len() == open.len()
        && open.iter().zip(pending).all(|(e, (position, spec, map))| {
            (e.position, &e.spec, &e.map) == (*position, spec, map)
        })
}

/// Whether what a conclusion says of the properties may be given out. It is about this very request, it lists
/// every entry of the source in order, and its scope omits `properties` and `fairness` exactly as long as
/// something about them is open. Then the engine's word on each decided one has to be the same, and so has
/// the behavior on which one fails, if the engine has shown one.
fn judged(
    result: &Disposition,
    model: &Model,
    heard: Option<&Heard>,
    sent: &str,
) -> anyhow::Result<()> {
    let Some(claimed) = result.claimed() else { return Ok(()) };
    let failing = result.failing_property();
    let omitted = claimed.omits("properties");
    let Some(temporal) = claimed.temporal else {
        // An older statement judges none, and says so.
        let silent = failing.is_none() && (omitted || model.properties().is_empty());
        // [`recalled`], [`forked`], [`chanced`], [`confines`] and [`behaves`] have the newer ones.
        let newer = claimed.past.is_some()
            || claimed.branching.is_some()
            || claimed.chances.is_some()
            || claimed.confined.is_some()
            || claimed.behavior.is_some();
        anyhow::ensure!(silent || newer, "property drift");
        return Ok(());
    };
    anyhow::ensure!(temporal.request == sent, "stale temporal receipt");
    anyhow::ensure!(result.finite_replay(), "temporal replay requires finite evidence");
    let Some(heard) = heard else { anyhow::bail!("property drift") };
    let (entries, properties) = (&temporal.properties, model.properties());
    let listed = entries.len() == properties.len()
        && entries.len() == heard.words.len()
        && entries.iter().zip(&properties).enumerate().all(|(i, (entry, property))| {
            entry.index == i
                && entry.position == entries[0].position
                && model.older(*property, &entry.standing, entry.open)
        });
    let decided: Vec<&Property> = entries.iter().filter(|entry| !entry.open).collect();
    anyhow::ensure!(listed && !decided.is_empty(), "property drift");
    let open = decided.len() < entries.len();
    let pending = claimed.scope.is_some_and(|scope| !scope.pending.is_empty());
    let unfair = claimed.omits("fairness");
    let fair = !model.program.model.fairness.is_empty();
    anyhow::ensure!(
        omitted == open && if open || pending { unfair || !fair } else { !unfair },
        "property scope drift"
    );
    let Disposition::Refuted { states, .. } = result else {
        anyhow::ensure!(temporal.lasso.is_none(), "lasso drift");
        for entry in decided {
            anyhow::ensure!(
                heard.words[entry.index] == Word::Holds,
                "engine disagrees: it does not find that property {} holds",
                entry.index
            );
        }
        return Ok(());
    };
    let [entry] = decided[..] else { anyhow::bail!("property drift") };
    let named = json!({"position":entry.position,"index":entry.index});
    anyhow::ensure!(failing == Some(&named), "property drift");
    anyhow::ensure!(
        heard.words[entry.index] == Word::Fails,
        "engine disagrees: it does not find that property {} fails",
        entry.index
    );
    let Some(lasso) = &temporal.lasso else { anyhow::bail!("lasso drift") };
    let shaped = lasso.states.len() == *states
        && lasso.back.is_none_or(|to| to.checked_add(1).is_some_and(|next| next < *states));
    let same = match &heard.lasso {
        Some((index, shown)) if *index == entry.index => shown == lasso,
        _ => true,
    };
    anyhow::ensure!(shaped && same, "lasso drift");
    Ok(())
}

/// The same as [`judged`] for a conclusion that decides a property of a newer reader. What each entry asks is read from the
/// engine's own model. Only a full proof of past properties may use induction. It decides one that `reader` judges, and
/// none that is for a later one. Gives the entry that fails, if the conclusion is a refutation.
fn newer<'a>(
    result: &Disposition,
    model: &Model,
    heard: Option<&Heard>,
    entries: &'a [Recalled],
    reader: Reader,
) -> anyhow::Result<Option<&'a Recalled>> {
    let induction = reader == Reader::Past
        && matches!(result, Disposition::VerifiedFull { engine: Engine::Induction, .. })
        && entries.iter().all(|entry| !entry.open && entry.asks == Some(Asks::Past));
    anyhow::ensure!(
        result.finite_replay() || induction,
        "a claim about {} that is not finite",
        reader.about()
    );
    let (Some(claimed), Some(heard)) = (result.claimed(), heard) else {
        anyhow::bail!("property drift")
    };
    let listed = model.properties();
    let same = entries.len() == listed.len()
        && entries.len() == heard.words.len()
        && entries.iter().zip(&listed).enumerate().all(|(i, (entry, property))| {
            // A newer reader takes only what the older ones have no meaning for.
            let read = match entry.asks {
                Some(asks) => {
                    model.asks(*property).is_some_and(|asked| asked.reads_as(asks))
                        && reader.takes(asks.reader())
                        && matches!(entry.standing, Judging::Unsupported(_))
                }
                // Every property is about chances if one is.
                None => {
                    reader != Reader::Chances && model.older(*property, &entry.standing, entry.open)
                }
            };
            entry.index == i && entry.position == entries[0].position && read
        });
    let decided: Vec<&Recalled> = entries.iter().filter(|entry| !entry.open).collect();
    let own = |asks: Asks| asks.reader() == reader;
    anyhow::ensure!(
        same && decided.iter().any(|entry| entry.asks.is_some_and(own)),
        "property drift"
    );
    let open = decided.len() < entries.len();
    // Lean reads none of these under a fairness, so there is none to leave out.
    anyhow::ensure!(
        claimed.omits("properties") == open && model.program.model.fairness.is_empty(),
        "property scope drift"
    );
    let Disposition::Refuted { failure, .. } = result else {
        for entry in decided {
            anyhow::ensure!(
                heard.words[entry.index] == Word::Holds,
                "engine disagrees: it does not find that property {} holds",
                entry.index
            );
        }
        return Ok(None);
    };
    let [entry] = decided[..] else { anyhow::bail!("property drift") };
    let named = json!({"propertyFalse":{"position":entry.position,"index":entry.index}});
    anyhow::ensure!(*failure == named, "property drift");
    anyhow::ensure!(
        heard.words[entry.index] == Word::Fails,
        "engine disagrees: it does not find that property {} fails",
        entry.index
    );
    Ok(Some(entry))
}

/// What a conclusion says that decides a property about the past or a deadline.
fn recalled(
    result: &Disposition,
    model: &Model,
    heard: Option<&Heard>,
    sent: &str,
) -> anyhow::Result<()> {
    let Some(past) = result.claimed().and_then(|claimed| claimed.past) else { return Ok(()) };
    anyhow::ensure!(past.request == sent, "stale temporal receipt");
    let failing = newer(result, model, heard, &past.properties, Reader::Past)?;
    let shaped = match (failing, &past.lasso, result) {
        (None, None, _) => true,
        (Some(_), Some(lasso), Disposition::Refuted { states, .. }) => {
            lasso.states.len() == *states && lasso.closes()
        }
        _ => false,
    };
    anyhow::ensure!(shaped, "lasso drift");
    Ok(())
}

/// The same as [`judged`] for a conclusion that decides a property within the constraints of the model, which the scope
/// lists. The result has to be one by a list of states, and what fails is shown by a behavior or by a trace.
fn confines(
    result: &Disposition,
    model: &Model,
    heard: Option<&Heard>,
    sent: &str,
) -> anyhow::Result<()> {
    let Some(claimed) = result.claimed() else { return Ok(()) };
    let Some(confined) = claimed.confined else { return Ok(()) };
    anyhow::ensure!(confined.request == sent, "stale temporal receipt");
    let finite = matches!(
        result,
        Disposition::VerifiedFullConstrained { engine: Engine::Finite, .. }
            | Disposition::VerifiedProjected { engine: Engine::Finite, .. }
            | Disposition::Refuted { engine: Engine::Finite, .. }
    );
    anyhow::ensure!(finite, "a claim within constraints that is not finite");
    let limited = claimed.scope.is_some_and(|scope| !scope.constraints.is_empty());
    anyhow::ensure!(limited && model.constrained() && !model.reduced(), "constraint drift");
    let Some(heard) = heard else { anyhow::bail!("property drift") };
    let (entries, listed) = (&confined.properties, model.properties());
    let same = entries.len() == listed.len()
        && entries.len() == heard.words.len()
        && entries.iter().enumerate().all(|(i, entry)| {
            let read = match &entry.standing {
                Within::Selected(parts) => !parts.is_empty(),
                // The engine reads constraints and no symmetry.
                Within::Free | Within::Reduced => false,
                Within::Unfair(_)
                | Within::Viewed(_)
                | Within::Vacant(_)
                | Within::Unsupported(_) => entry.open,
            };
            entry.index == i && entry.position == entries[0].position && read
        });
    let decided: Vec<&Bounded> = entries.iter().filter(|entry| !entry.open).collect();
    anyhow::ensure!(same && !decided.is_empty(), "property drift");
    let open = decided.len() < entries.len();
    let pending = claimed.scope.is_some_and(|scope| !scope.pending.is_empty());
    let unfair = claimed.omits("fairness");
    let fair = !model.program.model.fairness.is_empty();
    anyhow::ensure!(
        claimed.omits("properties") == open
            && if open || pending { unfair || !fair } else { !unfair },
        "property scope drift"
    );
    let Disposition::Refuted { states, failure, .. } = result else {
        anyhow::ensure!(confined.lasso.is_none() && confined.trace.is_none(), "lasso drift");
        for entry in decided {
            anyhow::ensure!(
                heard.words[entry.index] == Word::Holds,
                "engine disagrees: it does not find that property {} holds",
                entry.index
            );
        }
        return Ok(());
    };
    let [entry] = decided[..] else { anyhow::bail!("property drift") };
    let named = json!({"propertyFalse":{"position":entry.position,"index":entry.index}});
    anyhow::ensure!(*failure == named, "property drift");
    anyhow::ensure!(
        heard.words[entry.index] == Word::Fails,
        "engine disagrees: it does not find that property {} fails",
        entry.index
    );
    let shown =
        heard.lasso.as_ref().filter(|(index, _)| *index == entry.index).map(|(_, lasso)| lasso);
    let shaped = match (&confined.lasso, &confined.trace) {
        (Some(lasso), None) => {
            lasso.states.len() == *states
                && lasso.back.is_none_or(|to| to.checked_add(1).is_some_and(|next| next < *states))
                && shown.is_none_or(|shown| shown == lasso)
        }
        (None, Some(trace)) => {
            // A part about the whole behavior has no end that breaks it.
            let ends = matches!(&entry.standing, Within::Selected(parts)
                if parts.iter().any(|part| *part != Matter::Live));
            trace.len() == *states && ends && shown.is_none()
        }
        _ => false,
    };
    anyhow::ensure!(shaped, "lasso drift");
    Ok(())
}

/// What a conclusion says that decides one of branching time. A failure is shown in the form that its formula has.
fn forked(
    result: &Disposition,
    model: &Model,
    heard: Option<&Heard>,
    sent: &str,
) -> anyhow::Result<()> {
    let Some(all) = result.claimed().and_then(|claimed| claimed.branching) else { return Ok(()) };
    anyhow::ensure!(all.request == sent, "stale temporal receipt");
    let failing = newer(result, model, heard, &all.properties, Reader::Branching)?;
    let operator = failing.and_then(|entry| {
        let property = *model.properties().get(entry.index)?;
        match &model.program.model.properties.get(property)?.formula {
            spock_ir::Temporal::Branch(formula) => match &**formula {
                BranchFormula::Paths(op, _) => Some(*op),
                _ => None,
            },
            _ => None,
        }
    });
    let shaped = match (failing, &all.failing) {
        (None, None) | (Some(_), Some(Failing::Start(_))) => true,
        (Some(_), Some(Failing::Path(states))) => {
            let steps = states.len().checked_sub(1).and_then(|n| u32::try_from(n).ok());
            steps.is_some_and(|steps| match operator {
                Some(BranchOp::Always(k)) => k.is_none_or(|k| steps <= k),
                // The state changes at each step, as often as the bound allows.
                Some(BranchOp::Inevitably(Some(k))) => steps >= k,
                _ => false,
            })
        }
        (Some(_), Some(Failing::Run(lasso))) => {
            lasso.closes() && matches!(operator, Some(BranchOp::Inevitably(_)))
        }
        _ => false,
    };
    anyhow::ensure!(shaped, "failure drift");
    Ok(())
}

/// The same for one about chances. No single behavior shows such a failure, only the start.
fn chanced(
    result: &Disposition,
    model: &Model,
    heard: Option<&Heard>,
    sent: &str,
) -> anyhow::Result<()> {
    let Some(all) = result.claimed().and_then(|claimed| claimed.chances) else { return Ok(()) };
    anyhow::ensure!(all.request == sent, "stale temporal receipt");
    let failing = newer(result, model, heard, &all.properties, Reader::Chances)?;
    let shaped =
        matches!((failing, &all.failing), (None, None) | (Some(_), Some(Failing::Start(_))));
    anyhow::ensure!(shaped, "failure drift");
    Ok(())
}

/// Whether what a conclusion says of the refinements whose specs state a fairness may be given out. It is about
/// this very request, it lists every entry of `refines` in order, and the engine's word on each decided one has to
/// be the same: that it holds, that a start or a step is none of the spec, or that a clause fails on a behavior. The
/// scope omits `fairness` as long as something that is about it is open.
fn fairly(
    result: &Disposition,
    model: &Model,
    attended: Option<&[Attended]>,
    sent: &str,
) -> anyhow::Result<()> {
    let Some(claimed) = result.claimed() else { return Ok(()) };
    let failure = match result {
        Disposition::Refuted { failure, states, .. } => Some((failure, *states)),
        _ => None,
    };
    let clause = failure.and_then(|(failure, _)| failure.get("fairnessFalse"));
    let Some(fair) = claimed.fair else {
        // An older statement judges none. [`inventoried`] finds them pending.
        anyhow::ensure!(clause.is_none() || claimed.behavior.is_some(), "fairness drift");
        return Ok(());
    };
    anyhow::ensure!(fair.request == sent, "stale fairness receipt");
    let (Some(attended), Some(entries)) = (attended, claimed.refinements) else {
        anyhow::bail!("fairness drift")
    };
    let listed = fair.requests.len() == model.requests.len()
        && fair.requests.len() == entries.len()
        && fair.requests.iter().zip(entries).zip(&model.requests).enumerate().all(
            |(i, ((asked, entry), request))| {
                let selected =
                    matches!(&asked.standing, Owed::Selected(goals) if !goals.is_empty());
                asked.index == i
                    && (asked.position, asked.open) == (entry.position, entry.open)
                    && (asked.standing == Owed::Plain) != model.fair(request)
                    && (asked.open || asked.standing == Owed::Plain || selected)
            },
        );
    let decided: Vec<(&Asked, &Attended)> = attended
        .iter()
        .filter_map(|a| Some((fair.requests.get(a.occurrence)?, a)))
        .filter(|(asked, _)| !asked.open)
        .collect();
    anyhow::ensure!(listed && !decided.is_empty(), "fairness drift");
    let pending = claimed.scope.is_some_and(|scope| !scope.pending.is_empty());
    let covered = (failure.is_none() || clause.is_some())
        && !pending
        && !claimed.omits("properties")
        && fair.vacant.is_empty();
    let unfair = claimed.omits("fairness");
    anyhow::ensure!(
        if covered { !unfair } else { unfair || model.program.model.fairness.is_empty() },
        "fairness scope drift"
    );
    let Some((failure, states)) = failure else {
        anyhow::ensure!(fair.lasso.is_none(), "lasso drift");
        for (asked, said) in decided {
            anyhow::ensure!(
                said.word == Word::Holds,
                "engine disagrees: it does not find that refinement {} holds",
                asked.index
            );
        }
        return Ok(());
    };
    let [(asked, said)] = decided[..] else { anyhow::bail!("fairness drift") };
    let place = json!({"position":asked.position,"index":asked.index});
    let named = match clause {
        Some(clause) => {
            let Owed::Selected(goals) = &asked.standing else { anyhow::bail!("fairness drift") };
            let at = clause["clause"].as_u64().and_then(|at| usize::try_from(at).ok());
            at.is_some_and(|at| at < goals.len())
                && *clause
                    == json!({"position":asked.position,"index":asked.index,"clause":clause["clause"]})
        }
        None => [failure.get("refinementStart"), failure.get("refinementStep")]
            .into_iter()
            .flatten()
            .any(|at| *at == place),
    };
    anyhow::ensure!(named, "fairness drift");
    anyhow::ensure!(
        said.word == Word::Fails && said.safety == clause.is_none(),
        "engine disagrees: it does not find that refinement {} fails so",
        asked.index
    );
    let shaped = match (&fair.lasso, clause) {
        (Some(lasso), Some(_)) => {
            lasso.states.len() == states
                && lasso.back.is_none_or(|to| to.checked_add(1).is_some_and(|next| next < states))
        }
        (None, None) => true,
        _ => false,
    };
    anyhow::ensure!(shaped, "lasso drift");
    Ok(())
}

/// The same as [`judged`] and [`fairly`] for a conclusion by the one reading of the fairness, which has an entry for
/// every property and for every request. Nothing holds beside something that fails, and the engine has the same word
/// on whatever is decided.
fn behaves(
    result: &Disposition,
    model: &Model,
    heard: Option<&Heard>,
    attended: Option<&[Attended]>,
    sent: &str,
) -> anyhow::Result<()> {
    let Some(claimed) = result.claimed() else { return Ok(()) };
    let Some(all) = claimed.behavior else { return Ok(()) };
    anyhow::ensure!(all.request == sent, "stale fairness receipt");
    anyhow::ensure!(claimed.temporal.is_none() && claimed.fair.is_none(), "fairness drift");
    // Without any request there is no list of them. The lengths below notice one that is missing.
    let entries = claimed.refinements.unwrap_or_default();
    let listed = model.properties();
    let properties = all.properties.len() == listed.len()
        && all.properties.iter().zip(&listed).enumerate().all(|(i, (entry, property))| {
            entry.index == i
                && entry.position == all.properties[0].position
                && model.older(*property, &entry.standing, entry.open)
        });
    let requests = all.requests.len() == model.requests.len()
        && all.requests.len() == entries.len()
        && all.requests.iter().zip(entries).zip(&model.requests).enumerate().all(
            |(i, ((asked, entry), request))| {
                let selected =
                    matches!(&asked.standing, Owed::Selected(goals) if !goals.is_empty());
                asked.index == i
                    && (asked.position, asked.open) == (entry.position, entry.open)
                    && (asked.standing == Owed::Plain) != model.fair(request)
                    && (asked.open || asked.standing == Owed::Plain || selected)
            },
        );
    anyhow::ensure!(properties, "property drift");
    anyhow::ensure!(requests, "fairness drift");
    let words = heard.map(|heard| &heard.words[..]).unwrap_or_default();
    let held: Vec<(&Property, Word)> = all
        .properties
        .iter()
        .filter(|entry| !entry.open)
        .map(|entry| (entry, words.get(entry.index).copied().unwrap_or(Word::Unknown)))
        .collect();
    let kept: Vec<(&Asked, Option<&Attended>)> = all
        .requests
        .iter()
        .filter(|asked| !asked.open && asked.standing != Owed::Plain)
        .map(|asked| {
            (asked, attended.unwrap_or_default().iter().find(|a| a.occurrence == asked.index))
        })
        .collect();
    anyhow::ensure!(!held.is_empty() || !kept.is_empty(), "fairness drift");
    let failure = match result {
        Disposition::Refuted { failure, states, .. } => Some((failure, *states)),
        _ => None,
    };
    let clause = failure.and_then(|(failure, _)| failure.get("fairnessFalse"));
    let failing = result.failing_property();
    let open = held.len() < all.properties.len();
    let pending = claimed.scope.is_some_and(|scope| !scope.pending.is_empty());
    let about = failure.is_none() || clause.is_some() || failing.is_some();
    let covered = about && !open && !pending && all.vacant.is_empty();
    let fair = !model.program.model.fairness.is_empty();
    let unfair = claimed.omits("fairness");
    anyhow::ensure!(
        claimed.omits("properties") == open && if covered { !unfair } else { unfair || !fair },
        "fairness scope drift"
    );
    let Some((failure, states)) = failure else {
        anyhow::ensure!(all.lasso.is_none(), "lasso drift");
        for (entry, word) in held {
            anyhow::ensure!(
                word == Word::Holds,
                "engine disagrees: it does not find that property {} holds",
                entry.index
            );
        }
        for (asked, said) in kept {
            anyhow::ensure!(
                said.is_some_and(|said| said.word == Word::Holds),
                "engine disagrees: it does not find that refinement {} holds",
                asked.index
            );
        }
        return Ok(());
    };
    let looped = match (&held[..], &kept[..]) {
        ([(entry, word)], []) => {
            let place = json!({"position":entry.position,"index":entry.index});
            anyhow::ensure!(failing == Some(&place), "property drift");
            anyhow::ensure!(
                *word == Word::Fails,
                "engine disagrees: it does not find that property {} fails",
                entry.index
            );
            true
        }
        ([], [(asked, said)]) => {
            let place = json!({"position":asked.position,"index":asked.index});
            let named = match clause {
                Some(clause) => {
                    let Owed::Selected(goals) = &asked.standing else {
                        anyhow::bail!("fairness drift")
                    };
                    let at = clause["clause"].as_u64().and_then(|at| usize::try_from(at).ok());
                    at.is_some_and(|at| at < goals.len())
                        && *clause
                            == json!({"position":asked.position,"index":asked.index,"clause":clause["clause"]})
                }
                None => [failure.get("refinementStart"), failure.get("refinementStep")]
                    .into_iter()
                    .flatten()
                    .any(|at| *at == place),
            };
            anyhow::ensure!(named, "fairness drift");
            anyhow::ensure!(
                said.is_some_and(|said| said.word == Word::Fails && said.safety == clause.is_none()),
                "engine disagrees: it does not find that refinement {} fails so",
                asked.index
            );
            clause.is_some()
        }
        _ => anyhow::bail!("fairness drift"),
    };
    let shaped = match (&all.lasso, looped) {
        (Some(lasso), true) => {
            lasso.states.len() == states
                && lasso.back.is_none_or(|to| to.checked_add(1).is_some_and(|next| next < states))
        }
        (None, false) => true,
        _ => false,
    };
    anyhow::ensure!(shaped, "lasso drift");
    Ok(())
}

/// Two readings of one model that contradict each other support no verdict. That includes a claim that
/// leaves the step properties out when the engine finds a step that breaks one.
fn contradiction(result: &Disposition, answer: &Answer) -> Option<&'static str> {
    match (result, answer) {
        (Disposition::RefutedAtExcludedSuccessor { .. }, Answer::Unsafe(_, Some(_))) => None,
        (Disposition::RefutedAtExcludedSuccessor { .. }, _) => Some("no excluded successor"),
        // The caller withholds a claim about assumptions here, whatever the engine says.
        (
            Disposition::Unverified { .. }
            | Disposition::AssumptionsChecked { .. }
            | Disposition::AssumptionsRefuted { .. },
            _,
        )
        | (_, Answer::Unknown | Answer::Large { safe: false }) => None,
        // Unlike the others, one of branching time or about chances that fails says so of a safe model.
        (
            Disposition::Refuted { branching: Some(_), .. }
            | Disposition::Refuted { chances: Some(_), .. },
            Answer::Unsafe(..),
        ) => Some("it found a violation"),
        // [`judged`] and [`fairly`] compare these. That the states are safe says nothing against them.
        (Disposition::Refuted { .. }, _) if result.apart() => None,
        (
            Disposition::Refuted { .. },
            Answer::Safe | Answer::Closed(_) | Answer::Large { safe: true },
        ) => Some("it found no violation"),
        (Disposition::Refuted { .. }, Answer::Unsafe(..)) => None,
        (_, Answer::Unsafe(..)) => Some("it found a violation"),
        (_, Answer::Safe | Answer::Closed(_) | Answer::Large { safe: true }) => None,
    }
}

/// The exit code of a run without a conclusion.
const UNVERIFIED: u8 = 15;

fn unverified(reason: String) -> Reply {
    Reply {
        result: Disposition::Unverified { reason, scope: None },
        attested: Attested::default(),
        sent: String::new(),
        engine_unanswered: false,
        grade: None,
    }
}

pub(super) fn run(args: &CheckArgs) -> ExitCode {
    let limits =
        Limits::for_check(args.experimental_source_seconds, args.experimental_source_memory);
    if args.experimental_fair_deadline {
        return fair_deadline::run(args, limits);
    }
    if args.experimental_fair_past {
        return fair_past::run(args, limits);
    }
    let model = args.suite.model.clone();
    let raw = std::sync::Arc::new(grade::Fallback::new());
    let completed = raw.clone();
    let refuse = move |why| {
        i32::from(emit(
            completed.get().cloned().unwrap_or_else(|| record(model.as_deref(), &unverified(why))),
        ))
    };
    let model = args.suite.model.as_deref();
    let output = match Run::begin(limits, refuse) {
        Ok(run) => {
            let reply = check(args, &run, &raw).unwrap_or_else(|err| unverified(err.to_string()));
            match run.finish() {
                Ok(()) => record(model, &reply),
                Err(why) => raw.get().cloned().unwrap_or_else(|| record(model, &unverified(why))),
            }
        }
        Err(err) => record(model, &unverified(err.to_string())),
    };
    ExitCode::from(emit(output))
}

fn emit((record, code): (serde_json::Value, u8)) -> u8 {
    println!("{record}");
    code
}

fn record(model: Option<&str>, reply: &Reply) -> (serde_json::Value, u8) {
    let code = match &reply.result {
        Disposition::VerifiedFull { .. }
        | Disposition::VerifiedFullConstrained { .. }
        | Disposition::VerifiedProjected { .. }
        | Disposition::AssumptionsChecked { .. } => 0,
        Disposition::RefutedAtExcludedSuccessor { .. }
        | Disposition::Refuted { .. }
        | Disposition::AssumptionsRefuted { .. } => 1,
        Disposition::Unverified { .. } => UNVERIFIED,
    };
    let result = reply.reported();
    let mut record = json!({"experimental":true,"unsigned":true,"profile":profile(),"model":model,"result":result});
    if let Some(proof) = &reply.grade {
        record["test_grade"] = json!(proof);
    }
    (record, code)
}

/// The language features that this build reads beyond the default ones. They are the same for every request.
fn profile() -> Vec<&'static str> {
    [
        ("experimental-ghost-carriers", true),
        ("experimental-generic-functions", cfg!(feature = "experimental-generic-functions")),
        ("experimental-struct-lets", cfg!(feature = "experimental-struct-lets")),
        ("experimental-predicate-patterns", cfg!(feature = "experimental-predicate-patterns")),
    ]
    .into_iter()
    .filter_map(|(name, on)| on.then_some(name))
    .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scope() -> Scope {
        Scope { omitted: vec![], constraints: vec![], pending: vec![] }
    }

    fn program(source: &str, model: &str) -> Model {
        at(&format!("spock/specs/{source}"), model)
    }

    /// A model of the Lean controls.
    fn control(source: &str, model: &str) -> Model {
        at(&format!("formal/experimental/f0/frontend/{source}"), model)
    }

    /// A model of a file, named from the repository root.
    fn at(source: &str, model: &str) -> Model {
        let path = format!("{}/../../../{source}.spock", env!("CARGO_MANIFEST_DIR"));
        let text = std::fs::read_to_string(&path).unwrap();
        let root = SourceRoot::infer_on_disk(&path).unwrap();
        ready(Entry { path: &path, source: &text, root: &root, files: &Disk }, model)
    }

    fn ready(entry: Entry<'_>, model: &str) -> Model {
        let program = load(entry, model).unwrap();
        admit(&program.program, FiniteBudget::new(LIMIT, u64::MAX)).unwrap();
        program
    }

    /// Everything that a proof may cover, as `check` asks for it.
    fn search(model: &Model, limit: usize) -> Answer {
        hunt(model, &model.coverable(), FiniteBudget::new(limit, u64::MAX)).unwrap()
    }

    fn search_subset(model: &Model, covered: &[usize]) -> Answer {
        hunt(model, covered, FiniteBudget::new(usize::MAX, u64::MAX)).unwrap()
    }

    /// One field of every state of a counterexample.
    fn trace(answer: Answer, field: &str) -> Vec<serde_json::Value> {
        match answer {
            Answer::Unsafe(states, _) => {
                states.as_array().unwrap().iter().map(|s| s["state"][field].clone()).collect()
            }
            _ => panic!("expected a counterexample"),
        }
    }

    fn states(answer: Answer) -> usize {
        match answer {
            Answer::Closed(set) => set["nodes"].as_array().unwrap().len(),
            _ => panic!("expected every state"),
        }
    }

    fn constrained(answer: &Answer) -> bool {
        match answer {
            Answer::Closed(set) => set["constrained"].as_bool().unwrap(),
            _ => panic!("expected every state"),
        }
    }

    /// The example destructures its state, which the CLI build admits by `experimental-struct-lets`.
    #[cfg(feature = "experimental-struct-lets")]
    #[test]
    fn ghost_fields_are_in_the_states_and_traces_that_lean_is_given() {
        let safe = at("spock/examples/escrow_ghost", "conserved_escrow");
        let options = Options { workers: 1, progress: false, ..Options::default() };
        let distinct = spock_engine::check(&safe.program, &options).distinct;
        let Answer::Closed(set) = search(&safe, LIMIT) else { panic!("expected every state") };
        let nodes = set["nodes"].as_array().unwrap();
        assert_eq!(nodes.len() as u64, distinct);
        // `held` and the two ghost totals.
        assert!(nodes.iter().all(|node| node["Struct"][1].as_array().unwrap().len() == 3));

        let leak = at("spock/examples/escrow_ghost", "leaked_fee");
        for (field, values) in
            [("held", [0, 1, -1]), ("#total_deposited", [0, 1, 1]), ("#total_released", [0, 0, 1])]
        {
            assert_eq!(trace(search(&leak, LIMIT), field), values.map(|v| json!(v)));
        }
    }

    /// The ghost carriers of this build also make the loader take `covers`, whose goals nothing here searches.
    #[test]
    fn covers_goals_are_refused() {
        let source = "effect Reads { action new() -> Self; spec fn pending(&self) -> Bool; }
            struct Book { #count: Int }
            impl Reads for Book {
                action new() -> Book { Book { #count: 0 } }
                spec fn pending(&self) -> Bool { self.#count > 0 }
            }
            struct State { n: 0..=1, #reads: any Reads }
            impl State {
                action init() -> State {
                    let h = Reads::new();
                    State { n: 0, #reads: h }
                }
                action step(self) -> State { State { ..self, n: 1 } }
            }
            model m {
                type Reads = Book;
                init = State::init;
                next = State::step;
                covers = [Reads::pending];
            }";
        let file = tempfile::Builder::new().suffix(".spock").tempfile().unwrap();
        std::fs::write(file.path(), source).unwrap();
        let path = file.path().to_str().unwrap();
        let root = SourceRoot::infer_on_disk(path).unwrap();
        let entry = Entry { path, source, root: &root, files: &Disk };
        let why = load(entry, "m").err().unwrap().to_string();
        assert_eq!(why, "engine refused: this command does not check covers goals");
    }

    #[test]
    fn the_exported_set_is_the_whole_reachable_set() {
        let plain = program("two_phase", "three_rms");
        let options = Options { workers: 1, progress: false, ..Options::default() };
        let distinct = spock_engine::check(&plain.program, &options).distinct;
        assert_eq!(states(search(&plain, LIMIT)) as u64, distinct);

        // Under a symmetry the check keeps one state of each class. The export keeps them all.
        let reduced = program("voting", "three_acceptors");
        assert!(!reduced.program.model.symmetry.is_empty());
        let classes = spock_engine::check(&reduced.program, &options).distinct;
        assert_eq!(states(search(&reduced, LIMIT)), 599);
        assert!(classes < 599, "{classes}");
    }

    #[test]
    fn a_set_says_whether_it_is_constrained_and_none_is_exported_past_the_limit() {
        let options = Options { workers: 1, progress: false, ..Options::default() };
        for (source, model, bounded) in
            [("two_phase", "three_rms", false), ("find_highest", "mc", true)]
        {
            let program = program(source, model);
            assert_eq!(!program.program.model.constraints.is_empty(), bounded, "{source}");
            let answer = search(&program, LIMIT);
            assert_eq!(constrained(&answer), bounded, "{source}");
            let all = states(answer);
            assert_eq!(
                all as u64,
                spock_engine::check(&program.program, &options).distinct,
                "{source}"
            );
            assert_eq!(states(search(&program, all)), all, "{source}");
            assert!(matches!(search(&program, all - 1), Answer::Large { safe: true }), "{source}");
        }
    }

    #[test]
    fn a_step_that_breaks_a_listed_property_is_a_counterexample() {
        for (source, model, length) in [
            ("spock/examples/seat_reservations", "booking_overwritten", 3),
            ("spock/specs/history_idioms", "ship_held_step", 5),
        ] {
            let program = at(source, model);
            assert!(!program.listed().is_empty(), "{model}");
            let Answer::Unsafe(found, _) = search(&program, LIMIT) else {
                panic!("{model}: expected a counterexample");
            };
            assert_eq!(found.as_array().unwrap().len(), length, "{model}");
        }
        // The same machine without the bad step hands over its states.
        assert_eq!(
            states(search(
                &at("spock/examples/seat_reservations", "first_booking_wins"),
                usize::MAX
            )),
            9
        );
        // An empty setting asks for nothing, and an invariant that fails comes first.
        assert_eq!(states(search(&control("v11/controls/step_props", "empty"), usize::MAX)), 5);
        let broken = control("v11/controls/step_props", "bad_source");
        assert_eq!(trace(search(&broken, usize::MAX), "x"), [0, 1]);
    }

    #[test]
    fn a_false_property_gives_the_whole_step_and_a_faulting_one_only_its_source() {
        for (model, states) in
            [("false_first", vec![0, 3, 4]), ("faulting", vec![0, 3]), ("fault_first", vec![0, 3])]
        {
            let program = control("v11/controls/step_props", model);
            assert_eq!(trace(search(&program, usize::MAX), "x"), states, "{model}");
        }
    }

    /// A control of the refinement maps. The states are 0 to 4.
    fn refining(model: &str) -> Model {
        control("v11/controls/refine/low", model)
    }

    #[test]
    fn a_request_is_known_by_its_occurrence_and_not_by_its_label() {
        for (model, count) in [("none", 0), ("capped", 1), ("twice", 2), ("renamed", 2)] {
            let read = refining(model);
            assert_eq!(read.requests.len(), count, "{model}");
            assert!(read.names().is_empty(), "{model}");
            assert_eq!(read.coverable(), (0..count).collect::<Vec<_>>(), "{model}");
            // Each has a property, a step property and an image check of its own, equal entries too.
            let all: Vec<usize> = (0..count).collect();
            let asked = read.asking(&all);
            let m = &asked.model;
            assert_eq!(
                [m.properties.len(), m.step_properties.len(), m.refinements.len()],
                [count; 3],
                "{model}"
            );
        }
        // A listed property stays when no request does.
        let read = refining("property_holds");
        assert_eq!(read.names(), ["State::rises"]);
        let asked = read.asking(&[]);
        let m = &asked.model;
        assert_eq!(m.step_properties, read.listed());
        assert!(m.properties.is_empty() && m.refinements.is_empty());
    }

    #[test]
    fn a_step_that_a_spec_does_not_have_is_a_counterexample() {
        for (model, states) in [
            ("illegal", vec![0, 1, 2, 3, 4]),
            ("second", vec![0, 1, 2, 3, 4]),
            ("twice_illegal", vec![0, 1, 2, 3, 4]),
            ("shared", vec![0, 2, 4]),
            ("excluded_step", vec![0, 1, 2, 3, 4]),
            ("excluded_step_by_step", vec![0, 1, 2, 3, 4]),
            ("early", vec![0, 1, 2]),
        ] {
            assert_eq!(trace(search(&refining(model), usize::MAX), "x"), states, "{model}");
        }
        for model in ["capped", "stutters", "twice", "renamed", "no_fairness", "property_holds"] {
            let read = refining(model);
            let answer = search_subset(&read, if model == "property_holds" { &[] } else { &[0] });
            assert_eq!(states(answer), 5, "{model}");
        }
    }

    #[test]
    fn a_start_that_is_none_of_the_spec_is_a_counterexample() {
        assert_eq!(trace(search(&refining("bad_start"), usize::MAX), "x"), [1]);
        // A constraint excludes this one, which the spec says nothing about.
        assert_eq!(trace(search(&refining("excluded_start"), usize::MAX), "x"), [9]);
        assert_eq!(states(search_subset(&refining("bad_start"), &[])), 4);
    }

    #[test]
    fn only_a_prefix_is_a_counterexample_to_a_temporal_check() {
        let read = refining("bad_start");
        let options = Options { workers: 1, progress: false, ..Options::default() };
        let Outcome::TemporalViolated { name, trace, ending } =
            spock_engine::check(&read.program, &options).outcome
        else {
            panic!("expected a temporal violation");
        };
        assert!(matches!(ending, Ending::Prefix));
        let ends =
            |ending| Outcome::TemporalViolated { name: name.clone(), trace: trace.clone(), ending };
        assert!(matches!(verdict(&read.program, &ends(Ending::Prefix), None), Answer::Unsafe(..)));
        for other in [Ending::Stutters, Ending::Back { to: 0, step: trace[0].clone() }] {
            assert!(matches!(verdict(&read.program, &ends(other), None), Answer::Unknown));
        }
    }

    #[test]
    fn a_map_or_a_spec_without_a_value_is_no_safe_answer() {
        for model in ["undefined", "undefined_outside", "faulting_outside", "faulting_start"] {
            let read = refining(model);
            assert!(matches!(search(&read, usize::MAX), Answer::Unsafe(..)), "{model}");
            assert!(matches!(search_subset(&read, &[]), Answer::Closed(_)), "{model}");
        }
    }

    #[test]
    fn a_fair_sibling_is_left_out_with_its_fairness() {
        let safe = refining("one_fair");
        assert_eq!(safe.coverable(), [0]);
        assert_eq!(states(search(&safe, usize::MAX)), 5);
        let broken = refining("one_fair_illegal");
        assert_eq!(broken.coverable(), [1]);
        assert_eq!(trace(search(&broken, usize::MAX), "x"), [0, 1, 2, 3, 4]);
        // The fair one holds on every step. Asked for by mistake, it brings no fairness with it.
        assert!(broken.asking(&[0]).model.refinements[0].fairness.is_empty());
        assert_eq!(states(search_subset(&broken, &[0])), 5);
    }

    #[test]
    fn only_the_refinements_of_a_claim_are_compared_with_it() {
        let read = refining("second");
        assert_eq!(states(search_subset(&read, &[0])), 5);
        assert_eq!(trace(search_subset(&read, &[1]), "x"), [0, 1, 2, 3, 4]);
        // The refinement and the listed property fail on one step, or only the refinement does.
        for (model, covered) in
            [("both", &[][..]), ("both", &[0]), ("unlisted", &[0]), ("unrefined", &[0])]
        {
            let read = control("cli/refining", model);
            assert_eq!(trace(search_subset(&read, covered), "n"), [0, 1, 2, 0], "{model}");
        }
        for (model, listed) in [("unrefined", vec!["State::turns"]), ("unlisted", vec![])] {
            let read = control("cli/refining", model);
            assert_eq!(read.names(), listed, "{model}");
            assert_eq!(states(search_subset(&read, &[])), 3, "{model}");
        }
    }

    #[test]
    fn a_failure_withholds_a_claim_unless_the_claim_leaves_that_refinement_open() {
        // The first of the two holds and the second does not.
        let read = refining("second");
        let claim = |standings: Option<[Standing; 2]>| Disposition::VerifiedProjected {
            temporal: None,
            past: None,
            branching: None,
            chances: None,
            confined: None,
            fair: None,
            behavior: None,
            engine: Engine::Finite,
            semantics: Semantics::Current,
            scope: scope(),
            step_properties: None,
            handlers: None,
            generics: None,
            refinements: standings.map(|all| {
                let entry = |(index, standing): (usize, Standing)| Refinement {
                    position: 3,
                    index,
                    spec: vec![],
                    map: vec![],
                    open: standing != Standing::Selected,
                    standing,
                };
                all.into_iter().enumerate().map(entry).collect()
            }),
        };
        let withheld = |claim: &Disposition| {
            let answer = search(&read, usize::MAX);
            let budget = FiniteBudget::new(usize::MAX, u64::MAX);
            contradiction(claim, &same_scope(claim, answer, &read, budget).unwrap()).is_some()
        };
        let unsupported = || Standing::Unsupported("binder budget".into());
        assert!(withheld(&claim(Some([Standing::Selected, Standing::Selected]))));
        assert!(withheld(&claim(Some([unsupported(), Standing::Selected]))));
        let narrower = claim(Some([Standing::Selected, unsupported()]));
        assert!(!withheld(&narrower));
        // A claim cannot survive an exhausted recheck, even with a prior safe answer.
        let exhausted =
            same_scope(&narrower, Answer::Safe, &read, FiniteBudget::new(usize::MAX, 1));
        assert!(exhausted.is_err_and(|e| e.to_string().contains("memory")));
        // This one does not say why it leaves them out.
        assert!(withheld(&claim(None)));
    }

    #[test]
    fn a_conclusion_accounts_for_every_refinement() {
        let expected = |fair: [bool; 2]| {
            fair.map(|fair| Expected { spec: "high::count", map: "State::same", fair })
        };
        let entry = |index, standing, open| Refinement {
            position: 3,
            index,
            spec: vec!["controls/refine/high.spock#count".into()],
            map: vec!["State".into(), "same".into()],
            standing,
            open,
        };
        let scope_of = |entries: &[Refinement]| {
            let open: Vec<&Refinement> = entries.iter().filter(|e| e.open).collect();
            Scope {
                omitted: open
                    .first()
                    .map(|e| ("refines".to_string(), e.position))
                    .into_iter()
                    .collect(),
                pending: open.iter().map(|e| (e.position, e.spec.clone(), e.map.clone())).collect(),
                ..scope()
            }
        };
        let safe = |entries: Vec<Refinement>, scope| Disposition::VerifiedProjected {
            temporal: None,
            past: None,
            branching: None,
            chances: None,
            confined: None,
            fair: None,
            behavior: None,
            engine: Engine::Finite,
            semantics: Semantics::Current,
            scope,
            step_properties: None,
            handlers: None,
            generics: None,
            refinements: Some(entries),
        };
        let refuted = |entries: Vec<Refinement>, failure| Disposition::Refuted {
            temporal: None,
            past: None,
            branching: None,
            chances: None,
            confined: None,
            fair: None,
            behavior: None,
            engine: Engine::Finite,
            semantics: Semantics::Current,
            scope: scope_of(&entries),
            step_properties: None,
            handlers: None,
            generics: None,
            refinements: Some(entries),
            failure,
            states: 2,
        };
        use Standing::{Fair, Selected, Unasked, Unsupported};
        let good = |entries: Vec<Refinement>, fair| {
            let scope = scope_of(&entries);
            inventoried(&safe(entries, scope), &expected(fair))
        };
        let both = [false; 2];
        assert!(good(vec![entry(0, Selected, false), entry(1, Selected, false)], both));
        assert!(good(vec![entry(0, Selected, false), entry(1, Fair, true)], [false, true]));
        assert!(good(
            vec![entry(0, Unsupported("why".into()), true), entry(1, Selected, false)],
            both
        ));
        // Missing, doubled, reordered, of the wrong standing, open and judged, and closed without a proof.
        assert!(!good(vec![entry(0, Selected, false)], both));
        assert!(!good(vec![entry(0, Selected, false), entry(0, Selected, false)], both));
        assert!(!good(vec![entry(1, Selected, false), entry(0, Selected, false)], both));
        assert!(!good(vec![entry(0, Selected, false), entry(1, Selected, false)], [false, true]));
        assert!(!good(vec![entry(0, Selected, false), entry(1, Fair, true)], both));
        assert!(!good(vec![entry(0, Selected, false), entry(1, Unasked, true)], both));
        assert!(!good(vec![entry(0, Selected, false), entry(1, Selected, true)], both));
        assert!(!good(vec![entry(0, Selected, false), entry(1, Fair, false)], [false, true]));
        // A map or a spec of another name, and a scope that hides what is open.
        let mut renamed = entry(1, Selected, false);
        renamed.map = vec!["State".into(), "capped".into()];
        assert!(!good(vec![entry(0, Selected, false), renamed], both));
        let fair = vec![entry(0, Selected, false), entry(1, Fair, true)];
        assert!(!inventoried(&safe(fair, scope()), &expected([false, true])));
        // No word on the refinements is only right if there are none, or if all are pending.
        let silent = Disposition::VerifiedFull {
            temporal: None,
            past: None,
            branching: None,
            chances: None,
            fair: None,
            behavior: None,
            engine: Engine::Finite,
            semantics: Semantics::Current,
            step_properties: None,
            handlers: None,
            generics: None,
            refinements: None,
        };
        assert!(inventoried(&silent, &[]) && !inventoried(&silent, &expected(both)));

        // The one that fails is decided. The other stays open, and so do both when something else fails.
        let at = |index| json!({"refinementStep":{"position":3,"index":index}});
        let failing = || vec![entry(0, Selected, true), entry(1, Selected, false)];
        assert!(inventoried(&refuted(failing(), at(1)), &expected(both)));
        assert!(!inventoried(&refuted(failing(), at(0)), &expected(both)));
        assert!(!inventoried(&refuted(failing(), at(2)), &expected(both)));
        assert!(!inventoried(&refuted(failing(), json!("deadlock")), &expected(both)));
        let open = vec![entry(0, Selected, true), entry(1, Selected, true)];
        assert!(!inventoried(&refuted(open, at(1)), &expected(both)));
        let open = vec![entry(0, Selected, true), entry(1, Selected, true)];
        assert!(inventoried(&refuted(open, json!("deadlock")), &expected(both)));
    }

    #[test]
    fn a_conclusion_accounts_for_every_step_property() {
        let steps = |names: &[&str]| {
            Some(Steps { position: 5, names: names.iter().map(|n| n.to_string()).collect() })
        };
        let full = |step_properties| Disposition::VerifiedFull {
            temporal: None,
            past: None,
            branching: None,
            chances: None,
            fair: None,
            behavior: None,
            engine: Engine::Finite,
            semantics: Semantics::Current,
            step_properties,
            handlers: None,
            generics: None,
            refinements: None,
        };
        let projected = |step_properties, omitted: &[&str]| Disposition::VerifiedProjected {
            temporal: None,
            past: None,
            branching: None,
            chances: None,
            confined: None,
            fair: None,
            behavior: None,
            engine: Engine::Finite,
            semantics: Semantics::Current,
            scope: Scope {
                omitted: omitted.iter().map(|name| (name.to_string(), 5)).collect(),
                ..scope()
            },
            step_properties,
            handlers: None,
            generics: None,
            refinements: None,
        };
        let refuted = |step_properties, omitted: &[&str], failure| Disposition::Refuted {
            temporal: None,
            past: None,
            branching: None,
            chances: None,
            confined: None,
            fair: None,
            behavior: None,
            engine: Engine::Finite,
            semantics: Semantics::Current,
            scope: Scope {
                omitted: omitted.iter().map(|name| (name.to_string(), 5)).collect(),
                ..scope()
            },
            step_properties,
            handlers: None,
            generics: None,
            refinements: None,
            failure,
            states: 3,
        };
        let expected = ["State::kept", "State::turns"];
        // A failing step has its place in the setting. A failing state needs none.
        for (kind, slot, placed) in [
            ("stepPropertyFalse", 1, true),
            ("stepPropertyFault", 0, true),
            ("stepPropertyFalse", 2, false),
            ("stepPropertyFault", 7, false),
            ("predicateFalse", 7, true),
        ] {
            let failure = json!({ kind: { "slot": slot } });
            let result = refuted(steps(&["kept", "turns"]), &[], failure.clone());
            assert_eq!(accounted(&result, &expected), placed, "{kind} {slot}");
            let left_out = refuted(None, &["step_properties"], failure);
            assert_eq!(accounted(&left_out, &expected), kind == "predicateFalse", "{kind} {slot}");
        }
        assert!(accounted(&full(steps(&["kept", "turns"])), &expected));
        assert!(accounted(&full(None), &[]) && accounted(&full(steps(&[])), &[]));
        assert!(accounted(&projected(None, &["step_properties"]), &expected));
        assert!(accounted(&projected(steps(&["kept", "turns"]), &["expect"]), &expected));
        // Left out silently, listed otherwise, and covered and omitted at once.
        assert!(!accounted(&full(None), &expected));
        assert!(!accounted(&projected(None, &["expect"]), &expected));
        for names in [&["kept"][..], &["turns", "kept"], &["kept", "turns", "kept"], &[]] {
            assert!(!accounted(&full(steps(names)), &expected), "{names:?}");
        }
        assert!(!accounted(&full(steps(&["kept"])), &[]));
        assert!(!accounted(&projected(steps(&["kept", "turns"]), &["step_properties"]), &expected));
    }

    /// A model that counts through `states` states and starts again.
    fn counter(states: u32) -> Model {
        let source = format!(
            "struct State {{ n: Int }}
impl State {{
    action init() -> State {{ State {{ n: 0 }} }}
    action next(self) -> State {{ State {{ n: (self.n + 1) % {states} }} }}
    fn small(self) -> Bool {{ self.n < {states} }}
}}
model counter {{
    init = State::init;
    next = State::next;
    invariants = [State::small];
}}
"
        );
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/counter.spock");
        let root = SourceRoot::infer_on_disk(path).unwrap();
        ready(Entry { path, source: &source, root: &root, files: &Disk }, "counter")
    }

    #[test]
    fn an_absent_answer_withholds_nothing_and_a_known_one_still_does() {
        let safe = Disposition::VerifiedFull {
            temporal: None,
            past: None,
            branching: None,
            chances: None,
            fair: None,
            behavior: None,
            engine: Engine::Induction,
            semantics: Semantics::Current,
            step_properties: None,
            handlers: None,
            generics: None,
            refinements: None,
        };
        assert!(contradiction(&safe, &Answer::Unknown).is_none());
        assert!(contradiction(&safe, &Answer::Unsafe(json!([]), None)).is_some());
    }

    /// What the engine says of a control without states.
    fn assumed(model: &str) -> anyhow::Result<Option<Unmet>> {
        let path = format!("{FRONTEND}/v11/controls/assume/assume.spock");
        let source = std::fs::read_to_string(&path).unwrap();
        let root = SourceRoot::infer_on_disk(&path).unwrap();
        let read = load(Entry { path: &path, source: &source, root: &root, files: &Disk }, model)?;
        assert!(read.program.model.assumptions_only, "{model}");
        assume(&read.program)
    }

    #[test]
    fn the_first_unmet_assumption_is_found_by_its_place() {
        use Unmet::{False, Undefined};
        for (model, unmet) in [
            ("checked", None),
            ("repeated", None),
            ("false_first", Some(False(0))),
            ("false_third", Some(False(2))),
            ("false_twice", Some(False(1))),
            ("fault_first", Some(Undefined(0))),
            ("fault_second", Some(Undefined(1))),
            ("fault_choose", Some(Undefined(2))),
        ] {
            assert_eq!(assumed(model).unwrap(), unmet, "{model}");
        }
    }

    #[test]
    fn an_undefined_constant_is_no_answer_about_an_assumption() {
        let source = "const N: Int;
fn yes() -> Bool { true }
model undefined { const N = 1 / 0; assumptions = [yes]; }
";
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/constant.spock");
        let root = SourceRoot::infer_on_disk(path).unwrap();
        let read = load(Entry { path, source, root: &root, files: &Disk }, "undefined");
        let refused = read.and_then(|read| assume(&read.program)).unwrap_err().to_string();
        assert!(refused.starts_with("engine refused: "), "{refused}");
    }

    #[test]
    fn a_result_without_states_agrees_with_the_engine_or_is_withheld() {
        use Unmet::{False, Undefined};
        let entry =
            |(index, name): (usize, &str)| Assumption { position: 3, index, name: name.into() };
        let result = |names: &[&str], omitted: &[&str], failure: Option<Unmet>| {
            let assumptions = names.iter().copied().enumerate().map(entry).collect();
            let omitted = omitted.iter().map(|name| (name.to_string(), 4)).collect();
            let semantics = Semantics::Current;
            match failure {
                None => Disposition::AssumptionsChecked { semantics, assumptions, omitted },
                Some(failure) => {
                    Disposition::AssumptionsRefuted { semantics, assumptions, omitted, failure }
                }
            }
        };
        let names = ["yes", "facts::low"];
        let outcomes =
            [None, Some(False(0)), Some(False(1)), Some(Undefined(0)), Some(Undefined(1))];
        for said in outcomes {
            for found in outcomes {
                let given = agreed(&result(&["yes", "low"], &[], said), &names, found, false);
                assert_eq!(given.is_ok(), said == found, "{said:?} {found:?}");
            }
        }
        // Missing, renamed, reordered, and nothing at all.
        for listed in [&["yes"][..], &["yes", "high"], &["low", "yes"], &[]] {
            assert!(agreed(&result(listed, &[], None), &names, None, false).is_err(), "{listed:?}");
        }
        let projected = result(&["yes", "low"], &["expect"], None);
        assert!(agreed(&projected, &names, None, false).is_err());
        assert!(agreed(&projected, &names, None, true).is_ok());
        // A claim about states is none about assumptions, also if both say that all is well.
        let full = Disposition::VerifiedFull {
            temporal: None,
            past: None,
            branching: None,
            chances: None,
            fair: None,
            behavior: None,
            engine: Engine::Finite,
            semantics: Semantics::Current,
            step_properties: None,
            handlers: None,
            generics: None,
            refinements: None,
        };
        assert!(agreed(&full, &names, None, true).is_err());
        let unverified = Disposition::Unverified { reason: "limit".into(), scope: None };
        assert!(agreed(&unverified, &names, Some(False(0)), false).is_ok());
    }

    #[test]
    fn floats_cross_both_wires_by_their_bits() {
        let drift = |model| at("spock/examples/fp_drift_vs_rational", model);
        let sums = trace(search(&drift("f32_accumulation_drift"), 100), "fp_sum");
        assert_eq!((sums.len(), &sums[10]), (11, &json!([32, 0x3F80_0001])));
        let gains = trace(search(&drift("f16_overflow_nan"), 100), "gain_f16");
        assert_eq!(
            (gains.len(), &gains[0], &gains[12]),
            (13, &json!([16, 0x4C00]), &json!([16, 0x7C00]))
        );

        let floats = |model| search(&control("v11/controls/floats", model), 100);
        assert_eq!(trace(floats("nan_bad"), "a"), [json!([32, 0]), json!([32, 0x7FC0_0000])]);
        // The two zeros are two states.
        let Answer::Closed(set) = floats("zeros") else { panic!("expected every state") };
        let mut found: Vec<_> =
            set["nodes"].as_array().unwrap().iter().map(|n| n["Struct"][1][0].clone()).collect();
        found.sort_by_key(|value| value["Float"][1].as_u64());
        assert_eq!(found, [json!({"Float":[32, 0]}), json!({"Float":[32, 0x8000_0000_u32]})]);

        use spock_ir::float::{FloatType, FloatVal};
        let wide = |x: f64| float_wire(FloatVal::from_f64(FloatType::F64, x));
        assert_eq!(wide(-0.0), json!([64, 1_u64 << 63]));
        assert_eq!(wide(-f64::NAN), json!([64, 0x7FF8_0000_0000_0000_u64]));
    }

    #[test]
    fn a_value_without_floats_is_on_the_wires_as_the_report_and_serde_write_it() {
        let options = Options { workers: 1, progress: false, ..Options::default() };
        let mut seen = String::new();
        for (source, model) in [
            ("spock/specs/lost_update", "two_procs"),
            ("spock/specs/die_hardest", "five_three_three"),
            ("spock/examples/seat_reservations", "booking_overwritten"),
        ] {
            let program = at(source, model).program;
            let report = spock_engine::check(&program, &options);
            let trace = report.outcome.trace();
            assert!(!trace.is_empty(), "{source} {model}");
            let written = spock_report::json::trace_json(&program, trace);
            for (state, step) in trace.iter().zip(written.as_array().unwrap()) {
                assert_eq!(named_state(&program, state), step["state"], "{source} {model}");
                let state = Value::Struct(program.state, state.fields.clone());
                assert_eq!(tagged(&state), json!(state), "{source} {model}");
                seen += &tagged(&state).to_string();
            }
        }
        assert!(["Struct", "Ctor", "Map"].iter().all(|tag| seen.contains(tag)), "{seen}");
    }

    #[test]
    fn a_generic_function_needs_its_own_feature() {
        let path = format!("{}/../../examples/generic_pipeline.spock", env!("CARGO_MANIFEST_DIR"));
        let source = std::fs::read_to_string(&path).unwrap();
        let root = SourceRoot::infer_on_disk(&path).unwrap();
        for model in ["calibrated_batch", "unclipped_gain"] {
            let read =
                load(Entry { path: &path, source: &source, root: &root, files: &Disk }, model);
            assert_eq!(read.is_ok(), cfg!(feature = "experimental-generic-functions"), "{model}");
        }
    }

    #[test]
    fn finite_limit_keeps_the_default_hunt_and_does_not_wrap() {
        assert_eq!(LIMIT, 10_000);
        assert_eq!(hunt_budget(LIMIT), 131_072);
        assert_eq!(hunt_budget(131_072), 131_073);
        assert_eq!(hunt_budget(usize::MAX), (usize::MAX as u64).saturating_add(1));
        assert_eq!(states(search(&counter(2), usize::MAX)), 2);
    }

    #[test]
    fn finite_limit_accepts_positive_machine_counts() {
        let asked = |limit: &str| {
            Cli::command().try_get_matches_from([
                "spock",
                "check",
                "m.spock",
                "--experimental-source-certificate",
                "--experimental-source-limit",
                limit,
            ])
        };
        for limit in [1, 10_000, 100_001, 131_073, usize::MAX] {
            assert!(asked(&limit.to_string()).is_ok(), "{limit}");
        }
        for limit in ["0", "-1", "18446744073709551616"] {
            assert!(asked(limit).is_err(), "{limit}");
        }
    }

    #[test]
    fn finite_limit_exports_the_exact_closure_and_never_a_prefix() {
        for limit in [10_000, 100_001, 131_073] {
            let asked = limit as usize;
            assert_eq!(states(search(&counter(limit), asked)), asked);
            assert!(matches!(search(&counter(limit + 1), asked), Answer::Large { safe: true }));
        }
        assert!(matches!(search(&counter(131_075), 131_073), Answer::Large { safe: false }));
    }

    #[test]
    fn a_verdict_never_contradicts_the_engine() {
        let (engine, semantics) = (|| Engine::Finite, || Semantics::Current);
        let safe = [
            Disposition::VerifiedFull {
                temporal: None,
                past: None,
                branching: None,
                chances: None,
                fair: None,
                behavior: None,
                engine: engine(),
                semantics: semantics(),
                step_properties: None,
                handlers: None,
                generics: None,
                refinements: None,
            },
            Disposition::VerifiedFullConstrained {
                engine: engine(),
                semantics: semantics(),
                scope: scope(),
                step_properties: None,
                handlers: None,
                generics: None,
                refinements: None,
                confined: None,
            },
            Disposition::VerifiedProjected {
                temporal: None,
                past: None,
                branching: None,
                chances: None,
                confined: None,
                fair: None,
                behavior: None,
                engine: engine(),
                semantics: semantics(),
                scope: scope(),
                step_properties: None,
                handlers: None,
                generics: None,
                refinements: None,
            },
        ];
        let refuted = Disposition::Refuted {
            temporal: None,
            past: None,
            branching: None,
            chances: None,
            confined: None,
            fair: None,
            behavior: None,
            engine: engine(),
            semantics: semantics(),
            scope: scope(),
            step_properties: None,
            handlers: None,
            generics: None,
            refinements: None,
            failure: json!("deadlock"),
            states: 1,
        };
        let unverified = Disposition::Unverified { reason: "limit".into(), scope: None };
        let unsafe_ = Answer::Unsafe(json!([]), None);
        // What says that every state is safe, and what leaves some states out.
        let decided = [Answer::Safe, Answer::Closed(json!([])), Answer::Large { safe: true }];
        let open = [Answer::Unknown, Answer::Large { safe: false }];
        let reported = |result: &Disposition, answer: &Answer| {
            reply(&json!(result)).with_comparison(answer).map(|reply| reply.reported())
        };
        for result in safe.iter().chain([&refuted]) {
            let mut labelled = json!(result);
            labelled["engine_comparison"] = json!("not-compared");
            for answer in &open {
                assert_eq!(reported(result, answer).unwrap(), labelled);
            }
            // A checker cannot supply the CLI's comparison notice.
            assert!(Reply::read(&serde_json::to_vec(&labelled).unwrap(), String::new()).is_err());
        }
        for result in &safe {
            assert_eq!(
                reported(result, &unsafe_).unwrap_err().to_string(),
                "engine disagrees: it found a violation"
            );
            for answer in &decided {
                assert_eq!(reported(result, answer).unwrap(), json!(result));
            }
        }
        for answer in &decided {
            assert_eq!(
                reported(&refuted, answer).unwrap_err().to_string(),
                "engine disagrees: it found no violation"
            );
        }
        assert_eq!(reported(&refuted, &unsafe_).unwrap(), json!(refuted));
        for answer in decided.iter().chain(&open).chain([&unsafe_]) {
            assert_eq!(reported(&unverified, answer).unwrap(), json!(unverified));
        }
    }

    /// A model of the controls of the temporal properties.
    fn judging(model: &str) -> Model {
        control("v11/controls/temporal/cases", model)
    }

    fn branching(model: &str) -> Model {
        control("v11_branch/controls/mixed", model)
    }

    fn hear(model: &Model) -> Option<Heard> {
        listen(model, &model.coverable())
    }

    #[test]
    fn each_property_is_asked_alone_under_the_fairness_of_the_model() {
        use Word::{Fails, Holds, Unclosed, Unknown};
        let ferry = "spock/examples/tide_ferry";
        for (read, words, lasso) in [
            (at(ferry, "recurring_windows"), vec![Holds], None),
            (at(ferry, "windows_missed"), vec![Fails], Some((0, 2, Some(0)))),
            (program("consensus", "live"), vec![Holds], None),
            // The first that fails hides neither the one before it nor the one after it.
            (judging("twice"), vec![Holds, Fails, Fails], Some((1, 2, Some(0)))),
            (judging("trapped_fails"), vec![Fails], Some((0, 1, None))),
            // No fair behavior goes on from a state, so that none breaks the property says nothing.
            (judging("trapped"), vec![Unclosed], None),
            // The engine asks for no such behavior here by itself, since no loop is needed to break it.
            (judging("trapped_invariant"), vec![Unclosed], None),
            (judging("initial"), vec![Holds], None),
            (judging("connected"), vec![Holds], None),
            // Twelve formulas at once.
            (program("hour_clock", "live"), vec![Holds, Holds], None),
            (at("spock/specs/fair_recovery", "fair"), vec![Holds], None),
            (at("spock/specs/fair_recovery", "unfair_parking"), vec![Fails], None),
            (at("spock/specs/history_idioms", "skip_native"), vec![Fails], None),
            (at("spock/specs/history_idioms", "clean_native"), vec![Holds; 4], None),
            // A deadline is a formula of branching time there, and no loop comes with its failure.
            (at("spock/examples/lease_deadline", "two_changes"), vec![Holds], None),
            (at("spock/examples/lease_deadline", "one_change"), vec![Fails], None),
            // The rest of branching time has a word too, with a bound too, but not a fair path.
            (at("spock/examples/recovery_routes", "can_wait_forever"), vec![Holds], None),
            (at("spock/examples/recovery_routes", "recovery_not_inevitable"), vec![Fails], None),
            (at("spock/examples/recovery_routes", "every_site_recoverable"), vec![Holds], None),
            (at("spock/specs/recovery_choices", "recoverable"), vec![Holds, Holds], None),
            (at("spock/specs/recovery_choices", "no_rollback"), vec![Fails, Holds], None),
            (at("spock/examples/snapshot_order", "both_orders_reachable"), vec![Holds], None),
            (branching("one_open"), vec![Holds, Holds, Unknown], None),
            (judging("faulty"), vec![Unknown], None),
            // The engine shows only the way to a state that is enough.
            (judging("invariant_fails"), vec![Fails], None),
            // The spec of a refinement has a fairness, which is no property of the source.
            (judging("refines_fair"), vec![Holds], None),
            (judging("refines"), vec![Holds], None),
        ] {
            let name = read.program.model.name.clone();
            let heard = hear(&read).unwrap();
            assert_eq!(heard.words, words, "{name}");
            let shape = heard.lasso.map(|(index, lasso)| (index, lasso.states.len(), lasso.back));
            assert_eq!(shape, lasso, "{name}");
        }
        assert!(hear(&judging("unasked")).is_none());
    }

    fn confining(model: &str) -> Model {
        control("v11_confined/controls/confined", model)
    }

    /// Constraints stay in force for the engine, and a symmetry leaves the properties of a constrained model unasked.
    #[test]
    fn a_constrained_model_has_a_word_for_each_property() {
        use Word::{Fails, Holds, Unclosed, Unknown};
        for (model, words, lasso) in [
            // The step out of the constraints ends in a state that breaks it, and no loop comes with that.
            ("exits", vec![Fails], None),
            ("stutters", vec![Fails], Some((0, 1, None))),
            ("unfair", vec![Unclosed], None),
            // The check alone says that this one holds: it asks for a fair behavior only where a property needs one.
            ("unfair_state", vec![Unclosed], None),
            ("undefined", vec![Unknown], None),
            ("starts", vec![Fails, Fails], None),
        ] {
            let heard = hear(&confining(model)).unwrap();
            assert_eq!(heard.words, words, "{model}");
            let shape = heard.lasso.map(|(index, lasso)| (index, lasso.states.len(), lasso.back));
            assert_eq!(shape, lasso, "{model}");
        }
        for model in ["known", "circles", "starts_live"] {
            let heard = hear(&confining(model)).unwrap();
            assert!(heard.words.iter().all(|word| *word == Holds), "{model}: {:?}", heard.words);
        }
        let mut reduced = confining("known");
        reduced.program.model.symmetry =
            program("voting", "three_acceptors").program.model.symmetry.clone();
        assert!(hear(&reduced).is_none());
    }

    /// Why the binary withholds a conclusion about properties within constraints.
    fn unbound(said: &serde_json::Value, read: &Model, heard: &Heard) -> Option<String> {
        let result: Disposition = serde_json::from_value(said.clone()).unwrap();
        judged(&result, read, Some(heard), "sent")
            .and_then(|()| confines(&result, read, Some(heard), "sent"))
            .err()
            .map(|error| error.to_string())
    }

    fn within(status: &str, parts: &[&[&str]], open: bool) -> serde_json::Value {
        let entries: Vec<_> = parts
            .iter()
            .enumerate()
            .map(|(i, parts)| json!({"position":3,"index":i,"standing":{"selected":parts},"open":open}))
            .collect();
        json!({"status":status,"engine":"finite","semantics":"v1.1",
            "scope":{"omitted":[],"constraints":[["constraints",2]],"pending":[]},
            "confined":{"request":"sent","properties":entries}})
    }

    #[test]
    fn conditional_recurrence_binds_the_receipt_and_one_closed_property() {
        let mut claim = reply(&within("verified-full-constrained", &[&["live"]], false));
        let proof = ConditionalRecurrence {
            position: 3,
            index: 0,
            condition: Condition::EachGuardEventuallyAlways,
            premise: Premise::Unknown,
        };
        claim.attested.conditional_recurrence = Some(proof);
        claim.attested.receipt = Some(Receipt {
            trace: None,
            excluded_successor: None,
            request: claim.sent.clone(),
            statement: Statement::Recurrence.claim().into(),
            conditional_recurrence: Some(proof),
            fair_reach: None,
            invariants: None,
            continuation: None,
        });
        claim.attests().unwrap();
        for wrong in [
            ConditionalRecurrence { premise: Premise::Witnessed, ..proof },
            ConditionalRecurrence { index: 1, ..proof },
            ConditionalRecurrence { position: 2, ..proof },
        ] {
            claim.attested.conditional_recurrence = Some(wrong);
            assert!(claim.attests().is_err());
        }
        claim.attested.receipt.as_mut().unwrap().conditional_recurrence =
            claim.attested.conditional_recurrence;
        assert!(claim.attests().is_err());
        claim.attested.receipt.as_mut().unwrap().statement = Statement::Confined.claim().into();
        assert!(claim.attests().is_err());
    }

    #[test]
    fn a_tampered_claim_within_constraints_is_withheld() {
        let read = confining("known");
        let heard = hear(&read).unwrap();
        let parts: Vec<&[&str]> = vec![&["live"]; heard.words.len()];
        let mut good = within("verified-full-constrained", &parts, false);
        assert_eq!(unbound(&good, &read, &heard), None);
        for (at, why, value) in [
            ("/engine", "a claim within constraints that is not finite", json!("induction")),
            ("/scope/constraints", "constraint drift", json!([])),
            ("/scope/omitted", "property scope drift", json!([["properties", 3]])),
            ("/confined/request", "stale temporal receipt", json!("another")),
            ("/confined/properties", "property drift", json!([])),
            ("/confined/properties/0/index", "property drift", json!(1)),
            ("/confined/properties/0/standing", "property drift", json!({"selected":[]})),
            ("/confined/properties/0/standing", "property drift", json!({"unsupported":"past"})),
            ("/confined/properties/0/standing", "property drift", json!({"unfair":"view"})),
            ("/confined/properties/0/standing", "property drift", json!("free")),
            ("/confined/properties/0/standing", "property drift", json!("reduced")),
            // One that is open has to be in the scope.
            ("/confined/properties/0/open", "property scope drift", json!(true)),
        ] {
            let mut bad = good.clone();
            *bad.pointer_mut(at).unwrap() = value;
            assert_eq!(unbound(&bad, &read, &heard).as_deref(), Some(why), "{at}");
        }
        for word in [Word::Fails, Word::Unclosed, Word::Unknown] {
            let other = Heard { words: vec![word; heard.words.len()], lasso: None };
            assert!(unbound(&good, &read, &other).unwrap().starts_with("engine disagrees"));
        }
        // The model without the constraints, and a claim that is full without that word.
        let free = Heard { words: heard.words.clone(), lasso: None };
        assert_eq!(unbound(&good, &confining("free"), &free).as_deref(), Some("constraint drift"));
        good["status"] = json!("verified-full");
        assert!(serde_json::from_value::<Disposition>(good).is_err());
    }

    #[test]
    fn a_failure_within_constraints_shows_a_trace_or_the_behavior_of_the_engine() {
        let refuted = |part: &str, shown: (&str, serde_json::Value), states: usize| {
            let mut said = within("refuted", &[&[part]], false);
            said["failure"] = json!({"propertyFalse":{"position":3,"index":0}});
            said["states"] = json!(states);
            said["confined"][shown.0] = shown.1;
            said
        };
        let read = confining("exits");
        let heard = hear(&read).unwrap();
        let good = refuted("invariant", ("trace", json!([{"x":0},{"x":1}])), 2);
        assert_eq!(unbound(&good, &read, &heard), None);
        for (at, why, value) in [
            ("/states", "lasso drift", json!(3)),
            ("/confined/trace", "lasso drift", json!(null)),
            ("/confined/properties/0/standing", "lasso drift", json!({"selected":["live"]})),
            ("/failure", "property drift", json!("deadlock")),
            ("/failure/propertyFalse/index", "property drift", json!(1)),
        ] {
            let mut bad = good.clone();
            *bad.pointer_mut(at).unwrap() = value;
            assert_eq!(unbound(&bad, &read, &heard).as_deref(), Some(why), "{at}");
        }
        let holds = Heard { words: vec![Word::Holds], lasso: None };
        assert!(unbound(&good, &read, &holds).unwrap().starts_with("engine disagrees"));

        let read = confining("stutters");
        let heard = hear(&read).unwrap();
        let lasso = json!(heard.lasso.as_ref().unwrap().1);
        let good = refuted("live", ("lasso", lasso.clone()), 1);
        assert_eq!(unbound(&good, &read, &heard), None);
        for (at, value) in [
            ("/confined/lasso/back", json!(0)),
            ("/confined/lasso/states", json!([{"x":1}])),
            ("/confined/lasso", json!(null)),
        ] {
            let mut bad = good.clone();
            *bad.pointer_mut(at).unwrap() = value;
            assert_eq!(unbound(&bad, &read, &heard).as_deref(), Some("lasso drift"), "{at}");
        }
        let mut both = good;
        both["confined"]["trace"] = lasso["states"].clone();
        assert_eq!(unbound(&both, &read, &heard).as_deref(), Some("lasso drift"));
    }

    #[test]
    fn a_proposal_needs_a_closed_set_or_a_behavior() {
        let lasso = || Some((0, Lasso { states: vec![json!({"x":0})], back: None }));
        let heard = |word, lasso| Heard { words: vec![word], lasso };
        for word in [Word::Unclosed, Word::Unknown] {
            assert!(heard(word, None).proposal(true).is_none(), "{word:?}");
        }
        assert!(heard(Word::Holds, None).proposal(false).is_none());
        assert!(heard(Word::Fails, None).proposal(false).is_none());
        assert_eq!(heard(Word::Holds, None).proposal(true), Some(json!({"answers":["holds"]})));
        assert_eq!(
            heard(Word::Fails, lasso()).proposal(false),
            Some(json!({"answers":["fails"],"lasso":{"index":0,"states":[{"x":0}],"back":null}}))
        );
    }

    #[test]
    fn a_loop_closes_at_the_state_that_its_ending_names() {
        let read = at("spock/examples/tide_ferry", "windows_missed");
        let options = Options { workers: 1, progress: false, ..Options::default() };
        let Outcome::TemporalViolated { trace, ending: Ending::Back { to, step }, .. } =
            spock_engine::check(&read.program, &options).outcome
        else {
            panic!("expected a loop");
        };
        assert_eq!((trace.len(), to), (2, 0));
        let shown = |to, step: &spock_engine::State| {
            lasso(&read.program, &trace, &Ending::Back { to, step: step.clone() })
        };
        assert_eq!(shown(0, &step).unwrap().back, Some(0));
        // Another state, a loop of the last state only, and a place past the end.
        assert!(shown(0, &trace[1]).is_none());
        assert!(shown(1, &trace[1]).is_none());
        assert!(shown(2, &step).is_none());
        assert!(lasso(&read.program, &[], &Ending::Stutters).is_none());
        for other in [Ending::Prefix, Ending::Branch] {
            assert!(lasso(&read.program, &trace, &other).is_none());
        }
    }

    /// A receipt as Lean gives it out, as JSON to be tampered with. `decided` are the entries that it decides.
    fn receipt(
        status: &str,
        heard: &Heard,
        decided: &[usize],
        omitted: &[&str],
    ) -> serde_json::Value {
        let entry = |i: usize| json!({"position":3,"index":i,"standing":"selected","open":!decided.contains(&i)});
        let entries: Vec<_> = (0..heard.words.len()).map(entry).collect();
        let mut result = json!({"status":status,"engine":"finite","semantics":"v1.1",
            "temporal":{"request":"sent","properties":entries}});
        if status != "verified-full" {
            let omitted: Vec<_> = omitted.iter().map(|name| json!([name, 2])).collect();
            result["scope"] = json!({"omitted":omitted,"constraints":[],"pending":[]});
        }
        if let ("refuted", Some((index, lasso))) = (status, &heard.lasso) {
            result["temporal"]["lasso"] = json!(lasso);
            result["failure"] = json!({"propertyFalse":{"position":3,"index":index}});
            result["states"] = json!(lasso.states.len());
        }
        result
    }

    /// Why the receipt is withheld, if it is.
    fn withheld(
        receipt: &serde_json::Value,
        read: &Model,
        heard: Option<&Heard>,
    ) -> Option<String> {
        let result: Disposition = serde_json::from_value(receipt.clone()).unwrap();
        judged(&result, read, heard, "sent").err().map(|error| error.to_string())
    }

    #[test]
    fn a_tampered_refutation_of_a_property_is_withheld() {
        let read = at("spock/examples/tide_ferry", "windows_missed");
        let heard = hear(&read).unwrap();
        let good = receipt("refuted", &heard, &[0], &["expect"]);
        assert_eq!(withheld(&good, &read, Some(&heard)), None);
        let edits: [(&str, &str, serde_json::Value); 12] = [
            ("/temporal/request", "stale temporal receipt", json!("another")),
            ("/temporal/lasso/back", "lasso drift", json!(null)),
            ("/temporal/lasso/back", "lasso drift", json!(1)),
            ("/temporal/lasso/back", "lasso drift", json!(usize::MAX)),
            ("/temporal/lasso/states/1", "lasso drift", json!({"phase":"Across"})),
            ("/temporal/lasso/states", "lasso drift", json!([{"phase":"Closed"}])),
            ("/temporal/lasso", "lasso drift", json!(null)),
            ("/states", "lasso drift", json!(3)),
            ("/failure/propertyFalse/index", "property drift", json!(1)),
            ("/failure", "property drift", json!("deadlock")),
            ("/temporal/properties/0/open", "property drift", json!(true)),
            ("/scope/omitted", "property scope drift", json!([["properties", 3], ["fairness", 2]])),
        ];
        for (at, why, value) in edits {
            let mut bad = good.clone();
            *bad.pointer_mut(at).unwrap() = value;
            assert_eq!(withheld(&bad, &read, Some(&heard)).as_deref(), Some(why), "{at}");
        }
        // The failure names a property, so a receipt without its behavior is none.
        let mut bare = good.clone();
        bare.as_object_mut().unwrap().remove("temporal");
        assert_eq!(withheld(&bare, &read, Some(&heard)).as_deref(), Some("property drift"));
        // The engine finds that it holds, or gave no word.
        let holds = Heard { words: vec![Word::Holds], lasso: None };
        assert!(withheld(&good, &read, Some(&holds)).unwrap().starts_with("engine disagrees"));
        assert_eq!(withheld(&good, &read, None).as_deref(), Some("property drift"));
        // A word that the contract does not have.
        let mut more = good;
        more["temporal"]["lasso"]["closes"] = json!(true);
        assert!(serde_json::from_value::<Disposition>(more).is_err());
    }

    #[test]
    fn a_property_holds_only_with_the_word_of_the_engine() {
        let read = at("spock/examples/tide_ferry", "recurring_windows");
        let heard = |word| Heard { words: vec![word], lasso: None };
        let good = receipt("verified-full", &heard(Word::Holds), &[0], &[]);
        assert_eq!(withheld(&good, &read, Some(&heard(Word::Holds))), None);
        for word in [Word::Fails, Word::Unclosed, Word::Unknown] {
            let why = withheld(&good, &read, Some(&heard(word))).unwrap();
            assert!(why.starts_with("engine disagrees"), "{word:?}: {why}");
        }
        for (at, why, value) in [
            ("/engine", "temporal replay requires finite evidence", json!("induction")),
            ("/temporal/request", "stale temporal receipt", json!("")),
            ("/temporal/properties", "property drift", json!([])),
            ("/temporal/properties/0/index", "property drift", json!(1)),
            ("/temporal/properties/0/standing", "property drift", json!("constrained")),
            ("/temporal/properties/0/standing", "property drift", json!({"unsupported":"past"})),
        ] {
            let mut bad = good.clone();
            *bad.pointer_mut(at).unwrap() = value;
            assert_eq!(
                withheld(&bad, &read, Some(&heard(Word::Holds))).as_deref(),
                Some(why),
                "{at}"
            );
        }
        // A closure alone leaves the setting open, and has to say so.
        let mut silent = good;
        silent.as_object_mut().unwrap().remove("temporal");
        assert_eq!(withheld(&silent, &read, None).as_deref(), Some("property drift"));
        silent["status"] = json!("verified-projected");
        silent["scope"] =
            json!({"omitted":[["fairness",2],["properties",3]],"constraints":[],"pending":[]});
        assert_eq!(withheld(&silent, &read, None), None);
    }

    /// Why the binary withholds a conclusion about the past or a deadline.
    fn forgotten(said: &serde_json::Value, read: &Model, heard: &Heard) -> Option<String> {
        let result: Disposition = serde_json::from_value(said.clone()).unwrap();
        judged(&result, read, Some(heard), "sent")
            .and_then(|()| recalled(&result, read, Some(heard), "sent"))
            .err()
            .map(|error| error.to_string())
    }

    #[test]
    fn history_induction_needs_agreement_on_every_past_property_above_the_cap() {
        let read = at("spock/specs/history_idioms", "clean_native");
        let heard = hear(&read).unwrap();
        assert_eq!(heard.words, [Word::Holds; 4]);
        let large = search(&read, 1);
        assert!(history(&large, &read, Some(&heard)));
        assert!(!history(&search(&read, LIMIT), &read, Some(&heard)));
        assert!(!history(&Answer::Large { safe: false }, &read, Some(&heard)));
        assert!(!history(&large, &read, None));
        for word in [Word::Fails, Word::Unknown, Word::Unclosed] {
            let mut missing = Heard { words: heard.words.clone(), lasso: None };
            missing.words[2] = word;
            assert!(!history(&large, &read, Some(&missing)));
        }
        for (source, model) in [
            ("spock/examples/lease_deadline", "two_changes"),
            ("formal/experimental/f0/frontend/v11_past/controls/mixed", "kept"),
            ("spock/specs/history_idioms", "skip_native"),
        ] {
            let read = at(source, model);
            assert!(!history(&large, &read, hear(&read).as_ref()), "{model}");
        }
    }

    #[test]
    fn a_deadline_is_the_one_of_the_source_and_its_result_is_finite() {
        let read = at("spock/examples/lease_deadline", "two_changes");
        let heard = hear(&read).unwrap();
        let entry = json!({"position":2,"index":0,"standing":{"unsupported":"within"},"asks":{"within":2},"open":false});
        let good = json!({"status":"verified-full","engine":"finite","semantics":"v1.1",
            "past":{"request":"sent","properties":[entry]}});
        assert_eq!(forgotten(&good, &read, &heard), None);
        for (at, why, value) in [
            ("/engine", "a claim about the past that is not finite", json!("induction")),
            ("/past/request", "stale temporal receipt", json!("another")),
            ("/past/properties/0/asks", "property drift", json!({"within":3})),
            ("/past/properties/0/asks", "property drift", json!("past")),
            ("/past/properties/0/asks", "property drift", json!(null)),
            ("/past/properties/0/standing", "property drift", json!("selected")),
            ("/past/properties/0/open", "property drift", json!(true)),
            ("/past/properties", "property drift", json!([])),
        ] {
            let mut bad = good.clone();
            *bad.pointer_mut(at).unwrap() = value;
            assert_eq!(forgotten(&bad, &read, &heard).as_deref(), Some(why), "{at}");
        }
        let fails = Heard { words: vec![Word::Fails], lasso: None };
        assert!(forgotten(&good, &read, &fails).unwrap().starts_with("engine disagrees"));
        // The same claim for the model with the shorter deadline.
        let read = at("spock/examples/lease_deadline", "one_change");
        assert_eq!(forgotten(&good, &read, &heard).as_deref(), Some("property drift"));
    }

    /// `kept` has an older property, one of the past and a deadline, and all three hold.
    #[test]
    fn no_older_reader_decides_the_past_or_a_deadline() {
        let read = at("formal/experimental/f0/frontend/v11_past/controls/mixed", "kept");
        let heard = hear(&read).unwrap();
        assert_eq!(heard.words, [Word::Holds; 3]);
        let older = |index: usize, open: bool| json!({"position":5,"index":index,"standing":"selected","open":open});
        let why = |part: &str, entries: serde_json::Value| {
            let whole = entries.as_array().unwrap().iter().all(|entry| entry["open"] == false);
            let mut said = json!({"status":"verified-full","engine":"finite","semantics":"v1.1"});
            if !whole {
                said["status"] = json!("verified-projected");
                said["scope"] = json!({"omitted":[["properties",5]],"constraints":[],"pending":[]});
            }
            said[part] = json!({"request":"sent","properties":entries});
            if part == "behavior" {
                for list in ["requests", "fairness", "vacant", "views"] {
                    said[part][list] = json!([]);
                }
            }
            let result: Disposition = serde_json::from_value(said.clone()).unwrap();
            forgotten(&said, &read, &heard).or_else(|| {
                behaves(&result, &read, Some(&heard), None, "sent").err().map(|e| e.to_string())
            })
        };
        let with = |mut entry: serde_json::Value, asks: serde_json::Value| {
            entry["standing"] = json!({"unsupported":"temporal"});
            entry["asks"] = asks;
            entry
        };
        let past = with(older(1, false), json!("past"));
        let deadline = with(older(2, false), json!({"within":2}));
        assert_eq!(why("past", json!([older(0, false), past, deadline])), None);
        // One of them as an older property beside the other, which is decided as it should be.
        let drift = Some("property drift".to_string());
        assert_eq!(why("past", json!([older(0, false), older(1, false), deadline])), drift);
        assert_eq!(why("past", json!([older(0, false), past, older(2, false)])), drift);
        // An older claim decides the first alone.
        for part in ["temporal", "behavior"] {
            assert_eq!(
                why(part, json!([older(0, false), older(1, true), older(2, true)])),
                None,
                "{part}"
            );
            assert_eq!(
                why(part, json!([older(0, false), older(1, false), older(2, true)])),
                drift,
                "{part}"
            );
            assert_eq!(
                why(part, json!([older(0, false), older(1, true), older(2, false)])),
                drift,
                "{part}"
            );
        }
    }

    #[test]
    fn a_failure_of_the_past_names_its_property_and_its_behavior() {
        let read = at("spock/specs/history_idioms", "skip_native");
        let heard = hear(&read).unwrap();
        let good = json!({"status":"refuted","engine":"finite","semantics":"v1.1","states":1,
            "scope":{"omitted":[["expect",12]],"constraints":[],"pending":[]},
            "failure":{"propertyFalse":{"position":11,"index":0}},
            "past":{"request":"sent","lasso":{"states":[{}],"back":null},"properties":[
                {"position":11,"index":0,"standing":{"unsupported":"since"},"asks":"past","open":false}]}});
        assert_eq!(forgotten(&good, &read, &heard), None);
        for (at, why, value) in [
            ("/failure/propertyFalse/index", "property drift", json!(1)),
            ("/failure", "property drift", json!("deadlock")),
            ("/states", "lasso drift", json!(2)),
            ("/past/lasso", "lasso drift", json!(null)),
            ("/past/lasso/back", "lasso drift", json!(0)),
            ("/scope/omitted", "property scope drift", json!([["properties", 11]])),
        ] {
            let mut bad = good.clone();
            *bad.pointer_mut(at).unwrap() = value;
            assert_eq!(forgotten(&bad, &read, &heard).as_deref(), Some(why), "{at}");
        }
        let holds = Heard { words: vec![Word::Holds], lasso: None };
        assert!(forgotten(&good, &read, &holds).unwrap().starts_with("engine disagrees"));
    }

    /// Why the binary withholds a conclusion about branching time.
    fn unbranched(said: &serde_json::Value, read: &Model, heard: &Heard) -> Option<String> {
        let result: Disposition = serde_json::from_value(said.clone()).unwrap();
        judged(&result, read, Some(heard), "sent")
            .and_then(|()| recalled(&result, read, Some(heard), "sent"))
            .and_then(|()| forked(&result, read, Some(heard), "sent"))
            .err()
            .map(|error| error.to_string())
    }

    #[test]
    fn a_formula_asks_of_branching_time_what_lean_reads_so() {
        use BranchFormula::{And, Implies, Not, Or, Paths, State};
        let state = || Box::new(State(spock_ir::FnId(0)));
        let paths = |op| Paths(op, state());
        let on = |op, p| Paths(op, Box::new(p));
        let asked = |formula| asks(&spock_ir::Temporal::Branch(Box::new(formula)));
        for op in [
            BranchOp::Possibly(None),
            BranchOp::Always(None),
            BranchOp::Inevitably(None),
            BranchOp::PotentiallyAlways,
            BranchOp::PossiblyNext,
            BranchOp::Possibly(Some(1)),
            BranchOp::Always(Some(1)),
            BranchOp::Inevitably(Some(1)),
        ] {
            assert_eq!(asked(paths(op)), Some(Asks::Branching), "{op:?}");
            assert_eq!(asked(Not(Box::new(paths(op)))), Some(Asks::Branching), "{op:?}");
            assert_eq!(asked(on(op, And(state(), state()))), Some(Asks::Branching), "{op:?}");
            for two in [And, Or, Implies] {
                let both = two(Box::new(paths(op)), state());
                assert_eq!(asked(both), Some(Asks::Branching), "{op:?}");
            }
            // Inside another one, also below a connective.
            let around = on(BranchOp::Always(None), paths(op));
            assert_eq!(asked(around), Some(Asks::Branching), "{op:?}");
            let below = Not(Box::new(Or(state(), Box::new(paths(op)))));
            assert_eq!(asked(on(op, below)), Some(Asks::Branching), "{op:?}");
        }
        for op in [BranchOp::PossiblyFair(None), BranchOp::PossiblyFair(Some(1))] {
            assert_eq!(asked(paths(op)), None, "{op:?}");
            assert_eq!(asked(And(Box::new(paths(op)), state())), None, "{op:?}");
            // Around a plain one, inside it, and two deep.
            assert_eq!(asked(on(op, paths(BranchOp::Possibly(None)))), None, "{op:?}");
            let inside = on(BranchOp::Possibly(None), Not(Box::new(paths(op))));
            assert_eq!(asked(on(BranchOp::Always(None), inside.clone())), None, "{op:?}");
            assert_eq!(asked(inside), None, "{op:?}");
        }
        // A deadline over predicates is the front end's form of `leads_to`, and a source can write that form too.
        let due = |p, q| Implies(Box::new(p), Box::new(on(BranchOp::Inevitably(Some(2)), q)));
        let always = |body| asked(on(BranchOp::Always(None), body));
        assert_eq!(always(due(*state(), *state())), Some(Asks::Within(2)));
        let kinds = [Asks::Past, Asks::Within(2), Asks::Within(3), Asks::Branching];
        for (a, b) in kinds.iter().flat_map(|a| kinds.map(|b| (*a, b))) {
            let written = matches!((a, b), (Asks::Within(_), Asks::Branching));
            assert_eq!(a.reads_as(b), a == b || written, "{a:?} {b:?}");
        }
        // With an operator on either side `leads_to` is no deadline of the older reader.
        assert_eq!(always(due(paths(BranchOp::PossiblyNext), *state())), Some(Asks::Branching));
        let near = paths(BranchOp::Possibly(Some(2)));
        assert_eq!(always(due(*state(), near)), Some(Asks::Branching));
        assert_eq!(always(due(*state(), paths(BranchOp::PossiblyFair(None)))), None);
    }

    #[test]
    fn a_property_of_branching_time_holds_only_as_the_source_and_the_engine_have_it() {
        let read = branching("all_three");
        let heard = hear(&read).unwrap();
        assert_eq!(heard.words, [Word::Holds; 3]);
        let older = json!({"position":3,"index":0,"standing":"selected","asks":null,"open":false});
        let newer = |index: usize, asks: &str| json!({"position":3,"index":index,"standing":{"unsupported":"temporal"},"asks":asks,"open":false});
        let good = json!({"status":"verified-full","engine":"finite","semantics":"v1.1",
            "branching":{"request":"sent","properties":[older, newer(1, "past"), newer(2, "branching")]}});
        assert_eq!(unbranched(&good, &read, &heard), None);
        for (at, why, value) in [
            ("/engine", "a claim about branching time that is not finite", json!("induction")),
            ("/branching/request", "stale temporal receipt", json!("another")),
            ("/branching/properties", "property drift", json!([])),
            ("/branching/properties/0/asks", "property drift", json!("branching")),
            ("/branching/properties/1/asks", "property drift", json!("branching")),
            ("/branching/properties/2/asks", "property drift", json!("past")),
            ("/branching/properties/2/asks", "property drift", json!({"within":1})),
            ("/branching/properties/2/asks", "property drift", json!(null)),
            ("/branching/properties/2/standing", "property drift", json!("selected")),
            ("/branching/properties/2/index", "property drift", json!(1)),
            ("/branching/properties/2/open", "property drift", json!(true)),
            ("/branching/properties/1/open", "property scope drift", json!(true)),
        ] {
            let mut bad = good.clone();
            *bad.pointer_mut(at).unwrap() = value;
            assert_eq!(unbranched(&bad, &read, &heard).as_deref(), Some(why), "{at}");
        }
        // What shows a failure has no place beside properties that hold.
        let mut shown = good.clone();
        shown["branching"]["failing"] = json!({"start":{}});
        assert_eq!(unbranched(&shown, &read, &heard).as_deref(), Some("failure drift"));
        // The claim about the past is another one. It leaves the third property open and has no word for it.
        let mut past = good.clone();
        past["past"] = past["branching"].take();
        past.as_object_mut().unwrap().remove("branching");
        assert_eq!(unbranched(&past, &read, &heard).as_deref(), Some("property drift"));
        past["past"]["properties"][2]["open"] = json!(true);
        past["status"] = json!("verified-projected");
        past["scope"] = json!({"omitted":[["properties",3]],"constraints":[],"pending":[]});
        assert_eq!(unbranched(&past, &read, &heard).as_deref(), Some("property drift"));
        past["past"]["properties"][2]["asks"] = json!(null);
        assert_eq!(unbranched(&past, &read, &heard), None);
        for word in [Word::Fails, Word::Unclosed, Word::Unknown] {
            let other = Heard { words: vec![Word::Holds, Word::Holds, word], lasso: None };
            let why = unbranched(&good, &read, &other).unwrap();
            assert!(why.starts_with("engine disagrees"), "{word:?}: {why}");
        }
    }

    #[test]
    fn a_failure_of_branching_time_is_shown_as_its_formula_has_it() {
        let (start, path) = (json!({"start":{}}), json!({"path":[{},{}]}));
        let run = json!({"run":{"states":[{},{}],"back":0}});
        let plain = |model: &str| control("v11_branch/controls/plain", model);
        let bounded = |model: &str| control("v11_branch/controls/bounded", model);
        for (read, position, right) in [
            (plain("not_possible"), 5, vec![&start]),
            (plain("not_always"), 5, vec![&start, &path]),
            (plain("not_inevitable"), 5, vec![&start, &run]),
            (plain("not_both"), 5, vec![&start]),
            (bounded("too_soon"), 3, vec![&start]),
            (bounded("not_away_for_two"), 3, vec![&start, &path]),
            // One change, where the bound has five and then one.
            (bounded("round_for_five"), 3, vec![&start, &run]),
            (bounded("too_slow"), 3, vec![&start, &path, &run]),
        ] {
            let name = read.program.model.name.clone();
            let heard = hear(&read).unwrap();
            assert_eq!(heard.words, [Word::Fails], "{name}");
            let said = |failing: &serde_json::Value| {
                json!({"status":"refuted","engine":"finite","semantics":"v1.1","states":4,
                    "scope":{"omitted":[["expect",position + 1]],"constraints":[],"pending":[]},
                    "failure":{"propertyFalse":{"position":position,"index":0}},
                    "branching":{"request":"sent","failing":failing,"properties":[{"position":position,"index":0,
                        "standing":{"unsupported":"temporal"},"asks":"branching","open":false}]}})
            };
            for failing in [&start, &path, &run] {
                let expected = (!right.contains(&failing)).then_some("failure drift");
                let why = unbranched(&said(failing), &read, &heard);
                assert_eq!(why.as_deref(), expected, "{name}: {failing}");
            }
            for bad in [
                json!(null),
                json!({"path":[]}),
                json!({"run":{"states":[],"back":null}}),
                json!({"run":{"states":[{},{}],"back":1}}),
                json!({"run":{"states":[{},{}],"back":usize::MAX}}),
            ] {
                let why = unbranched(&said(&bad), &read, &heard);
                assert_eq!(why.as_deref(), Some("failure drift"), "{name}: {bad}");
            }
            let good = said(&start);
            // Every refinement holds beside it, so no other part of the failure is about one.
            let result: Disposition = serde_json::from_value(good.clone()).unwrap();
            assert!(inventoried(&result, &[]), "{name}");
            let safe = Answer::Closed(json!({}));
            assert_eq!(contradiction(&result, &safe), None, "{name}");
            let bad = Answer::Unsafe(json!([]), None);
            assert_eq!(contradiction(&result, &bad), Some("it found a violation"), "{name}");
            for (at, why, value) in [
                ("/failure/propertyFalse/index", "property drift", json!(1)),
                ("/failure", "property drift", json!("deadlock")),
                ("/branching/properties/0/open", "property drift", json!(true)),
                ("/scope/omitted", "property scope drift", json!([["properties", 5]])),
            ] {
                let mut bad = good.clone();
                *bad.pointer_mut(at).unwrap() = value;
                assert_eq!(unbranched(&bad, &read, &heard).as_deref(), Some(why), "{name}: {at}");
            }
            let holds = Heard { words: vec![Word::Holds], lasso: None };
            assert!(unbranched(&good, &read, &holds).unwrap().starts_with("engine disagrees"));
        }
        assert!(serde_json::from_value::<Failing>(json!({"start":{},"path":[{}]})).is_err());
    }

    /// Why the binary withholds a conclusion about chances.
    fn unlikely(said: &serde_json::Value, read: &Model, heard: &Heard) -> Option<String> {
        let result: Disposition = serde_json::from_value(said.clone()).unwrap();
        judged(&result, read, Some(heard), "sent")
            .and_then(|()| forked(&result, read, Some(heard), "sent"))
            .and_then(|()| chanced(&result, read, Some(heard), "sent"))
            .err()
            .map(|error| error.to_string())
    }

    #[test]
    fn a_property_about_chances_is_decided_only_as_the_source_and_the_engine_have_it() {
        let entry = |index: usize, asks: &str, open: bool| json!({"position":4,"index":index,"standing":{"unsupported":"temporal"},"asks":asks,"open":open});
        let read = at("spock/specs/retrying_delivery", "retry");
        let heard = hear(&read).unwrap();
        assert_eq!(heard.words, [Word::Holds; 2]);
        let good = json!({"status":"verified-full","engine":"finite","semantics":"v1.1","chances":{"request":"sent",
            "properties":[entry(0, "almost-surely", false), entry(1, "positively-all", false)]}});
        assert_eq!(unlikely(&good, &read, &heard), None);
        for (at, why, value) in [
            ("/engine", "a claim about chances that is not finite", json!("induction")),
            ("/chances/request", "stale temporal receipt", json!("another")),
            ("/chances/properties", "property drift", json!([])),
            // One question is not another, and none is about branching time.
            ("/chances/properties/0/asks", "property drift", json!("positively-all")),
            ("/chances/properties/1/asks", "property drift", json!("almost-surely")),
            ("/chances/properties/1/asks", "property drift", json!("positively-exists")),
            ("/chances/properties/1/asks", "property drift", json!("branching")),
            ("/chances/properties/1/asks", "property drift", json!(null)),
            ("/chances/properties/1/standing", "property drift", json!("selected")),
            ("/chances/properties/1/index", "property drift", json!(0)),
            ("/chances/properties/1/open", "property scope drift", json!(true)),
        ] {
            let mut bad = good.clone();
            *bad.pointer_mut(at).unwrap() = value;
            assert_eq!(unlikely(&bad, &read, &heard).as_deref(), Some(why), "{at}");
        }
        let mut other = good.clone();
        other["branching"] = other["chances"].take();
        other.as_object_mut().unwrap().remove("chances");
        assert_eq!(unlikely(&other, &read, &heard).as_deref(), Some("property drift"));
        let mut shown = good.clone();
        shown["chances"]["failing"] = json!({"start":{}});
        assert_eq!(unlikely(&shown, &read, &heard).as_deref(), Some("failure drift"));
        let fails = Heard { words: vec![Word::Holds, Word::Fails], lasso: None };
        let why = unlikely(&good, &read, &fails).unwrap();
        assert!(why.starts_with("engine disagrees"), "{why}");

        // One fails, and leaves the other open although it holds.
        let read = at("spock/specs/retrying_delivery", "may_park");
        let heard = hear(&read).unwrap();
        assert_eq!(heard.words, [Word::Holds, Word::Fails]);
        let bad = json!({"status":"refuted","engine":"finite","semantics":"v1.1","states":4,
            "scope":{"omitted":[["properties",4],["expect",5]],"constraints":[],"pending":[]},
            "failure":{"propertyFalse":{"position":4,"index":1}},
            "chances":{"request":"sent","failing":{"start":{}},"properties":
                [entry(0, "positively-exists", true), entry(1, "positively-all", false)]}});
        assert_eq!(unlikely(&bad, &read, &heard), None);
        for failing in
            [json!(null), json!({"path":[{},{}]}), json!({"run":{"states":[{},{}],"back":0}})]
        {
            let mut other = bad.clone();
            other["chances"]["failing"] = failing;
            assert_eq!(unlikely(&other, &read, &heard).as_deref(), Some("failure drift"));
        }
        let mut both = bad.clone();
        both["chances"]["properties"][0]["open"] = json!(false);
        assert_eq!(unlikely(&both, &read, &heard).as_deref(), Some("property scope drift"));
        // Even with a matching scope, a refutation can decide only the failing property.
        both["scope"]["omitted"] = json!([["expect", 5]]);
        assert_eq!(unlikely(&both, &read, &heard).as_deref(), Some("property drift"));
        let result: Disposition = serde_json::from_value(bad).unwrap();
        assert_eq!(contradiction(&result, &Answer::Closed(json!({}))), None);
        assert_eq!(
            contradiction(&result, &Answer::Unsafe(json!([]), None)),
            Some("it found a violation")
        );
    }

    /// Unlike every other refutation of a property, one of branching time says that each refinement holds.
    #[test]
    fn a_failure_of_branching_time_decides_every_refinement() {
        let entry = |open: bool| {
            json!({"position":4,"index":0,"spec":["main"],"map":["State","as_main"],
                "standing":"selected","open":open})
        };
        let said = |part: &str, open: bool| {
            let mut said = json!({"status":"refuted","engine":"finite","semantics":"v1.1","states":2,
                "scope":{"omitted":[],"constraints":[],"pending":[]},
                "failure":{"propertyFalse":{"position":3,"index":0}},"refinements":[entry(open)]});
            if open {
                said["scope"]["omitted"] = json!([["refines", 4]]);
                said["scope"]["pending"] = json!([[4, ["main"], ["State", "as_main"]]]);
            }
            said[part] = json!({"request":"sent","properties":[]});
            serde_json::from_value::<Disposition>(said).unwrap()
        };
        let expected = || [Expected { spec: "main", map: "State::as_main", fair: false }];
        for (part, decided) in
            [("branching", true), ("chances", true), ("temporal", false), ("past", false)]
        {
            assert_eq!(inventoried(&said(part, false), &expected()), decided, "{part}");
            assert_eq!(inventoried(&said(part, true), &expected()), !decided, "{part}");
        }
    }

    #[test]
    fn a_claim_about_some_properties_leaves_the_setting_open() {
        let read = judging("twice");
        let heard = hear(&read).unwrap();
        let open = ["fairness", "properties"];
        let good = receipt("verified-projected", &heard, &[0], &open);
        assert_eq!(withheld(&good, &read, Some(&heard)), None);
        for omitted in [&open[..1], &open[1..], &[]] {
            let bad = receipt("verified-projected", &heard, &[0], omitted);
            let why = withheld(&bad, &read, Some(&heard));
            assert_eq!(why.as_deref(), Some("property scope drift"), "{omitted:?}");
        }
        // The second one fails.
        let bad = receipt("verified-projected", &heard, &[0, 1], &open);
        assert!(withheld(&bad, &read, Some(&heard)).unwrap().starts_with("engine disagrees"));
        // A failure decides one of them.
        assert_eq!(withheld(&receipt("refuted", &heard, &[1], &open), &read, Some(&heard)), None);
        let bad = receipt("refuted", &heard, &[0, 1], &open);
        assert_eq!(withheld(&bad, &read, Some(&heard)).as_deref(), Some("property drift"));
    }

    /// The word of the engine, and whether a start or a step decides it.
    type Decided = (Word, bool);

    /// A source, a model, and what is decided of each fair refinement by its place.
    type Case = (&'static str, &'static str, &'static [(usize, Decided)]);

    /// What the engine says of the fair refinements of a model, beside what a proof covers anyway.
    fn attending(model: &Model) -> Option<Vec<(usize, Decided)>> {
        let said = attend(model, &model.coverable())?;
        Some(said.iter().map(|a| (a.occurrence, (a.word, a.safety))).collect())
    }

    #[test]
    fn a_fair_refinement_fails_on_a_step_or_on_a_behavior() {
        const HOLDS: Decided = (Word::Holds, false);
        const LOOPS: Decided = (Word::Fails, false);
        const STOPS: Decided = (Word::Fails, true);
        let cases = "v11/controls/fair_refine/cases";
        let procs = "v11/controls/fair_refine/procs";
        let models: [Case; 11] = [
            (cases, "arrives", &[(0, HOLDS)]),
            (cases, "cycle", &[(0, LOOPS)]),
            // No fairness of the model asks for a step.
            (cases, "idle", &[(0, LOOPS)]),
            // The second entry has a spec without a fairness.
            (cases, "several", &[(0, LOOPS), (2, HOLDS)]),
            (cases, "wrong_step", &[(0, STOPS)]),
            (cases, "wrong_start", &[(0, STOPS)]),
            // A state from which no fair behavior goes on.
            (cases, "trapped", &[(0, (Word::Unclosed, false))]),
            (cases, "asked", &[(0, HOLDS)]),
            (procs, "every", &[(0, HOLDS), (1, HOLDS)]),
            (procs, "some_process", &[(0, HOLDS), (1, HOLDS)]),
            (procs, "one", &[(0, LOOPS), (1, LOOPS)]),
        ];
        for (source, model, expected) in models {
            assert_eq!(attending(&control(source, model)).unwrap(), expected, "{model}");
        }
        // Lean judges no fairness under constraints, so the engine is not asked. The other has no fair spec.
        assert!(attending(&control(cases, "constrained")).is_none());
        assert!(attending(&at("spock/examples/tide_ferry", "windows_missed")).is_none());
    }

    /// The receipt of `cases::several` or of `cases::arrives`, as Lean gives it out.
    fn fair_receipt(status: &str, decided: &[usize], fair: &[bool]) -> serde_json::Value {
        let clause = json!({"position":2,"index":0,"strong":false,"names":[],"values":[]});
        let open = |i: &usize| !decided.contains(i);
        let entry = |i: usize| {
            json!({"position":3,"index":i,"spec":["rises"],"map":["low"],
            "standing":if fair[i] { "fair" } else { "selected" },"open":open(&i)})
        };
        let asked = |i: usize| {
            let standing = if fair[i] { json!({"selected":[clause]}) } else { json!("plain") };
            json!({"position":3,"index":i,"standing":standing,"open":open(&i)})
        };
        let all = 0..fair.len();
        let mut result = json!({"status":status,"engine":"finite","semantics":"v1.1",
            "refinements":all.clone().map(entry).collect::<Vec<_>>(),
            "fair":{"request":"sent","requests":all.clone().map(asked).collect::<Vec<_>>(),
                "fairness":[clause],"vacant":[]}});
        if status != "verified-full" {
            let pending: Vec<_> =
                all.filter(open).map(|_| json!([3, ["rises"], ["low"]])).collect();
            let omitted = if pending.is_empty() {
                json!([])
            } else {
                json!([["fairness", 2], ["refines", 3]])
            };
            result["scope"] = json!({"omitted":omitted,"constraints":[],"pending":pending});
        }
        if status == "refuted" {
            result["fair"]["lasso"] = json!({"states":[{"x":0},{"x":1}],"back":0});
            result["failure"] =
                json!({"fairnessFalse":{"position":3,"index":decided[0],"clause":0}});
            result["states"] = json!(2);
        }
        result
    }

    /// Why such a receipt is withheld, if it is.
    fn unfair(
        receipt: &serde_json::Value,
        read: &Model,
        attended: Option<&[Attended]>,
    ) -> Option<String> {
        let result: Disposition = serde_json::from_value(receipt.clone()).unwrap();
        if !inventoried(&result, &read.entries()) {
            return Some("refinement drift".to_owned());
        }
        fairly(&result, read, attended, "sent").err().map(|error| error.to_string())
    }

    /// The entries of the receipt have the names of the source.
    fn named_as(mut receipt: serde_json::Value, read: &Model) -> serde_json::Value {
        let entries = receipt["refinements"].as_array_mut().unwrap();
        for (entry, expected) in entries.iter_mut().zip(read.entries()) {
            entry["spec"] = json!([last(expected.spec)]);
            entry["map"] = json!([last(expected.map)]);
        }
        let open = |e: &&serde_json::Value| e["open"] == json!(true);
        let pending: Vec<_> =
            entries.iter().filter(open).map(|e| json!([3, e["spec"], e["map"]])).collect();
        if let Some(scope) = receipt.get_mut("scope") {
            scope["pending"] = json!(pending);
        }
        receipt
    }

    #[test]
    fn a_tampered_refutation_of_a_fairness_is_withheld() {
        let read = control("v11/controls/fair_refine/cases", "several");
        let said = attend(&read, &read.coverable()).unwrap();
        let good = named_as(fair_receipt("refuted", &[0], &[true, false, true]), &read);
        assert_eq!(unfair(&good, &read, Some(&said)), None);
        let edits: [(&str, &str, serde_json::Value); 15] = [
            ("/fair/request", "stale fairness receipt", json!("another")),
            ("/fair/lasso/back", "lasso drift", json!(1)),
            ("/fair/lasso/back", "lasso drift", json!(usize::MAX)),
            ("/fair/lasso/states", "lasso drift", json!([{"x":0}])),
            ("/fair/lasso", "lasso drift", json!(null)),
            ("/states", "lasso drift", json!(3)),
            ("/failure/fairnessFalse/index", "fairness drift", json!(2)),
            ("/failure/fairnessFalse/clause", "fairness drift", json!(1)),
            ("/failure", "fairness drift", json!("deadlock")),
            ("/fair/requests/0/standing", "fairness drift", json!("plain")),
            ("/fair/requests/0/standing", "fairness drift", json!({"selected":[]})),
            ("/fair/requests/1/standing", "fairness drift", json!("constrained")),
            ("/fair/requests/0/open", "refinement drift", json!(true)),
            ("/fair/requests/2/open", "refinement drift", json!(false)),
            ("/scope/omitted", "fairness scope drift", json!([["refines", 3]])),
        ];
        for (at, why, value) in edits {
            let mut bad = good.clone();
            *bad.pointer_mut(at).unwrap() = value;
            assert_eq!(unfair(&bad, &read, Some(&said)).as_deref(), Some(why), "{at}");
        }
        // A start or a step that fails is another failure than a behavior.
        let mut step = good.clone();
        step["failure"] = json!({"refinementStep":{"position":3,"index":0}});
        step["fair"].as_object_mut().unwrap().remove("lasso");
        assert!(unfair(&step, &read, Some(&said)).unwrap().starts_with("engine disagrees"));
        // Without the receipt of the fairness nothing may be decided.
        let mut bare = good.clone();
        bare.as_object_mut().unwrap().remove("fair");
        assert_eq!(unfair(&bare, &read, Some(&said)).as_deref(), Some("refinement drift"));
        assert_eq!(unfair(&good, &read, None).as_deref(), Some("fairness drift"));
        // The entry that holds, as one that fails.
        let other = named_as(fair_receipt("refuted", &[2], &[true, false, true]), &read);
        assert!(unfair(&other, &read, Some(&said)).unwrap().starts_with("engine disagrees"));
        // The states of the model are safe, which says nothing against it.
        let result: Disposition = serde_json::from_value(good).unwrap();
        assert!(contradiction(&result, &Answer::Safe).is_none());
    }

    #[test]
    fn a_fair_refinement_holds_only_with_the_word_of_the_engine() {
        let read = control("v11/controls/fair_refine/cases", "arrives");
        let said = |word| [Attended { occurrence: 0, word, safety: false }];
        let good = named_as(fair_receipt("verified-full", &[0], &[true]), &read);
        assert_eq!(unfair(&good, &read, Some(&said(Word::Holds))), None);
        for word in [Word::Fails, Word::Unclosed, Word::Unknown] {
            let why = unfair(&good, &read, Some(&said(word))).unwrap();
            assert!(why.starts_with("engine disagrees"), "{word:?}: {why}");
        }
        for (at, why, value) in [
            ("/fair/request", "stale fairness receipt", json!("")),
            ("/fair/requests", "refinement drift", json!([])),
            ("/fair/requests/0/index", "fairness drift", json!(1)),
            ("/fair/requests/0/position", "fairness drift", json!(4)),
            ("/fair/requests/0/standing", "fairness drift", json!({"unfair":"a view"})),
            // A clause without an instance leaves the setting open, and a full claim does not.
            ("/fair/vacant", "fairness scope drift", json!([{"position":2,"index":1}])),
        ] {
            let mut bad = good.clone();
            *bad.pointer_mut(at).unwrap() = value;
            assert_eq!(unfair(&bad, &read, Some(&said(Word::Holds))).as_deref(), Some(why), "{at}");
        }
        let mut more = good.clone();
        more["fair"]["proof"] = json!(true);
        assert!(serde_json::from_value::<Disposition>(more).is_err());
        // A closure alone leaves the request pending.
        let mut silent = good;
        silent.as_object_mut().unwrap().remove("fair");
        assert_eq!(unfair(&silent, &read, None).as_deref(), Some("refinement drift"));
    }

    /// An answer as `check.py` prints it, to the request with the digest `sent`.
    fn reply(said: &serde_json::Value) -> Reply {
        Reply::read(said.to_string().as_bytes(), "sent".into()).unwrap()
    }

    /// A conclusion with these parts, and the statement that its receipt names.
    fn attested(
        status: &str,
        parts: &[(&str, serde_json::Value)],
        named: &str,
    ) -> serde_json::Value {
        let mut said = json!({"status":status,"engine":"finite","semantics":"v1.1",
            "receipt":{"request":"sent","statement":named}});
        for (name, part) in parts {
            said[name] = part.clone();
        }
        said
    }

    #[test]
    fn a_dropped_expectation_is_the_one_that_the_engine_read() {
        let scope =
            |omitted: serde_json::Value| json!({"omitted":omitted,"constraints":[],"pending":[]});
        let why = |name: &str, position: usize, expected: &str| json!([{"setting":[name, position],"reason":{"test-expectation":expected}}]);
        let explains =
            |omitted: serde_json::Value, omissions: serde_json::Value, expect: &Expect| {
                let mut said = attested("verified-projected", &[("scope", scope(omitted))], "any");
                if !omissions.is_null() {
                    said["omissions"] = omissions;
                }
                let reply = reply(&said);
                explained(&reply.result, reply.attested.omissions.as_deref(), expect)
            };
        let listed = json!([["expect", 3]]);
        for (expect, word) in
            [(Expect::Ok, "ok"), (Expect::Deadlock, "deadlock"), (Expect::EmptyInit, "empty_init")]
        {
            assert!(explains(listed.clone(), why("expect", 3, word), &expect), "{word}");
            // Unexplained, another place, another setting, a place that the scope does not list, twice.
            assert!(!explains(listed.clone(), serde_json::Value::Null, &expect), "{word}");
            assert!(!explains(listed.clone(), why("expect", 2, word), &expect), "{word}");
            assert!(!explains(json!([["view", 3]]), why("view", 3, word), &expect), "{word}");
            assert!(!explains(json!([["hidden", 1]]), why("expect", 3, word), &expect), "{word}");
            let twice = json!([why("expect", 3, word)[0], why("expect", 3, word)[0]]);
            assert!(!explains(listed.clone(), twice, &expect), "{word}");
        }
        assert!(!explains(listed.clone(), why("expect", 3, "ok"), &Expect::Deadlock));
        let property = Expect::Invariant(None);
        assert!(explains(listed.clone(), serde_json::Value::Null, &property));
        assert!(!explains(listed.clone(), why("expect", 3, "ok"), &property));
        // A source without `expect` has nothing to explain.
        assert!(explains(json!([["hidden", 1]]), serde_json::Value::Null, &Expect::Ok));
    }

    #[test]
    fn the_engine_reading_keeps_what_the_source_expects_of_a_test_run() {
        let model = program("lost_update", "one_proc");
        assert_eq!(model.expect, Expect::Ok);
        let source = "struct State { n: 0..=1 }
            impl State {
                action init() -> State { State { n: 0 } }
                action step(self) -> State { require self.n < 1; State { n: self.n + 1 } }
            }
            model plain { init = State::init; next = State::step; }
            model halts { init = State::init; next = State::step; expect = deadlock; }";
        let file = tempfile::Builder::new().suffix(".spock").tempfile().unwrap();
        std::fs::write(file.path(), source).unwrap();
        let path = file.path().to_str().unwrap();
        let root = SourceRoot::infer_on_disk(path).unwrap();
        let read = |name| load(Entry { path, source, root: &root, files: &Disk }, name).unwrap();
        let (plain, halts) = (read("plain"), read("halts"));
        assert_eq!((&plain.expect, &halts.expect), (&Expect::Ok, &Expect::Deadlock));
        // The expectation is no part of the program that the engine checks.
        let found = |model: &Model| match search(model, LIMIT) {
            Answer::Unsafe(trace, _) => trace,
            _ => panic!("expected a deadlock"),
        };
        assert_eq!(found(&plain), found(&halts));
    }

    #[test]
    fn a_receipt_is_for_one_request_and_one_statement() {
        let steps = json!({"position":5,"names":["State::rises"]});
        let temporal = json!({"request":"sent","properties":[]});
        let fair = json!({"request":"sent","requests":[],"fairness":[],"vacant":[]});
        let behavior = json!({"request":"sent","properties":[],"requests":[],"fairness":[],"vacant":[],"views":[]});
        let imports =
            json!({"items":[],"origins":[{"value":{"file":"a.spock","index":0}}],"copies":[]});
        let scope = json!({"omitted":[["rankings",6]],"constraints":[],"pending":[]});
        let ranking = json!({"position":6,"index":1,"property":"liveness","helper":"system",
            "fairness":2,"properties":4});
        let limited = json!({"omitted":[],"constraints":[["constraints",2]],"pending":[]});
        let full = "verified-full";
        let routes = [
            (full, vec![], "SourceStatementV11.Claim"),
            (full, vec![("step_properties", steps.clone())], "StepStatementV11.Claim"),
            (full, vec![("refinements", json!([]))], "RefineStatementV11.Claim"),
            (
                full,
                vec![("refinements", json!([])), ("temporal", temporal.clone())],
                "TemporalStatementV11.Claim",
            ),
            (full, vec![("past", temporal.clone())], "PastStatementV11.Claim"),
            (full, vec![("branching", temporal.clone())], "BranchStatementV11.Claim"),
            (full, vec![("chances", temporal.clone())], "ProbStatementV11.Claim"),
            (
                "verified-full-constrained",
                vec![("scope", limited), ("confined", temporal.clone())],
                "ConfinedStatementV11.Claim",
            ),
            (
                full,
                vec![("refinements", json!([])), ("temporal", temporal), ("fair", fair)],
                "FairRefineStatementV11.Claim",
            ),
            (full, vec![("behavior", behavior.clone())], "BehaviorStatementV11.Claim"),
            (full, vec![("handlers", json!([]))], "ComposeStatementV11.Claim"),
            (full, vec![("imports", imports.clone())], "ComposeStatementV11.ImportClaim"),
            (
                full,
                vec![("imports", imports), ("behavior", behavior)],
                "PlacedBehaviorStatementV11.Claim",
            ),
            (
                full,
                vec![("symmetry", json!({"position":3,"type":"Visitor","states":7}))],
                "OrbitStatementV11.Claim",
            ),
            (
                "verified-projected",
                vec![("scope", scope), ("ranking", ranking)],
                "RankingStatementV11.Claim",
            ),
        ];
        for (status, parts, right) in &routes {
            for (_, _, named) in &routes {
                let why =
                    reply(&attested(status, parts, named)).attests().err().map(|e| e.to_string());
                let expected = (named != right).then_some("swapped statement");
                assert_eq!(why.as_deref(), expected, "{named} for {right}");
            }
            let mut stale = attested(status, parts, right);
            stale["receipt"]["request"] = json!("another");
            assert_eq!(
                reply(&stale).attests().unwrap_err().to_string(),
                "stale receipt",
                "{right}"
            );
            stale.as_object_mut().unwrap().remove("receipt");
            assert_eq!(reply(&stale).attests().unwrap_err().to_string(), "no receipt", "{right}");
        }
        // Nothing is concluded here, so there is nothing to attest.
        let open = json!({"status":"unverified","reason":"why","scope":null});
        assert!(reply(&open).attests().is_ok());
        let mut forged = open;
        forged["receipt"] = json!({"request":"sent","statement":"SourceStatementV11.Claim"});
        assert!(reply(&forged).attests().is_err());
        // A field that nobody reads is no part of an answer.
        let more = attested(full, &[("signed", json!(true))], "SourceStatementV11.Claim");
        assert!(Reply::read(more.to_string().as_bytes(), String::new()).is_err());
    }

    const STEPS: &str = "step_properties";
    const PARTS: [&str; 15] = [
        STEPS,
        "refinements",
        "temporal",
        "past",
        "branching",
        "chances",
        "confined",
        "fair",
        "behavior",
        "handlers",
        "generics",
        "imports",
        "symmetry",
        "ranking",
        // No statement has this one. A result with a part that nobody knows is no result.
        "signed",
    ];

    /// A statement, the least that a conclusion by it can have, and what else it may have.
    type Row = (&'static str, &'static [&'static [&'static str]], &'static [&'static str]);

    /// The parts of a conclusion by each statement about states, written out apart from the table that is tested: any
    /// one of the lists in the middle, with whatever there is of the last one. Nothing else is a conclusion.
    const ACCEPTED: [Row; 15] = [
        ("SourceStatementV11.Claim", &[&[]], &[]),
        ("StepStatementV11.Claim", &[&[STEPS]], &[]),
        ("RefineStatementV11.Claim", &[&["refinements"]], &[STEPS]),
        ("TemporalStatementV11.Claim", &[&["temporal"]], &[STEPS, "refinements"]),
        ("PastStatementV11.Claim", &[&["past"]], &[STEPS, "refinements"]),
        ("BranchStatementV11.Claim", &[&["branching"]], &[STEPS, "refinements"]),
        ("ProbStatementV11.Claim", &[&["chances"]], &[STEPS, "refinements"]),
        ("ConfinedStatementV11.Claim", &[&["confined"]], &[STEPS, "refinements"]),
        ("FairRefineStatementV11.Claim", &[&["fair", "refinements"]], &[STEPS, "temporal"]),
        ("BehaviorStatementV11.Claim", &[&["behavior"]], &[STEPS, "refinements"]),
        (
            "ComposeStatementV11.Claim",
            &[&["handlers"], &["generics"], &["handlers", "generics"]],
            &[STEPS, "refinements"],
        ),
        (
            "ComposeStatementV11.ImportClaim",
            &[&["imports"]],
            &["handlers", "generics", STEPS, "refinements"],
        ),
        (
            "PlacedBehaviorStatementV11.Claim",
            &[&["behavior", "handlers"], &["behavior", "generics"], &["behavior", "imports"]],
            &["handlers", "generics", "imports", STEPS, "refinements"],
        ),
        ("OrbitStatementV11.Claim", &[&["symmetry"]], &[]),
        ("RankingStatementV11.Claim", &[&["ranking"]], &[]),
    ];

    fn part(name: &str) -> serde_json::Value {
        match name {
            STEPS => json!({"position":5,"names":["State::rises"]}),
            "refinements" | "handlers" => json!([]),
            "temporal" | "past" | "branching" | "chances" | "confined" => {
                json!({"request":"sent","properties":[]})
            }
            "fair" => json!({"request":"sent","requests":[],"fairness":[],"vacant":[]}),
            "behavior" => {
                json!({"request":"sent","properties":[],"requests":[],"fairness":[],"vacant":[],"views":[]})
            }
            "generics" => json!({"copies":[],"idle":[]}),
            "imports" => {
                json!({"items":[],"origins":[{"value":{"file":"a.spock","index":0}}],"copies":[]})
            }
            "symmetry" => json!({"position":3,"type":"Visitor","states":7}),
            "ranking" => json!({"position":6,"index":1,"property":"liveness","helper":"system",
                "fairness":2,"properties":4}),
            _ => json!(true),
        }
    }

    /// Why the binary does not take a conclusion with these parts for one by the statement that it names.
    fn refusal(mut said: serde_json::Value, parts: &[&str]) -> Option<String> {
        for name in parts {
            said[*name] = part(name);
        }
        Reply::read(said.to_string().as_bytes(), "sent".into())
            .and_then(|reply| reply.attests())
            .err()
            .map(|error| error.to_string())
    }

    #[test]
    fn a_conclusion_has_the_parts_of_its_statement_and_no_others() {
        let stateless = "AssumeStatementV11.Claim";
        let mut wrong: std::collections::BTreeMap<&str, Vec<Vec<&str>>> = Default::default();
        let mut seen = std::collections::BTreeSet::new();
        for set in 0..1_u32 << PARTS.len() {
            let parts: Vec<&str> =
                (0..PARTS.len()).filter(|i| set >> i & 1 == 1).map(|i| PARTS[i]).collect();
            for named in ACCEPTED.iter().map(|row| row.0).chain([stateless]) {
                let listed = ACCEPTED.iter().any(|(statement, cores, more)| {
                    *statement == named
                        && cores.iter().any(|core| {
                            core.iter().all(|part| parts.contains(part))
                                && parts
                                    .iter()
                                    .all(|part| core.contains(part) || more.contains(part))
                        })
                });
                let scope = json!({"omitted":[["rankings",6]],"constraints":[],"pending":[]});
                // Within constraints nothing is full without saying so.
                let limited = parts.contains(&"confined");
                for (said, listed) in [
                    (attested("verified-full", &[], named), listed && !limited),
                    (attested("verified-projected", &[("scope", scope)], named), listed),
                ] {
                    if refusal(said, &parts).is_none() != listed {
                        wrong.entry(named).or_default().push(parts.clone());
                    }
                }
                let assumed = json!({"status":"assumptions-checked","semantics":"v1.1","assumptions":[],"omitted":[],
                    "receipt":{"request":"sent","statement":named}});
                if refusal(assumed, &parts).is_none() != (named == stateless && parts.is_empty()) {
                    wrong.entry("a claim about assumptions").or_default().push(parts.clone());
                }
                if listed {
                    seen.insert(named);
                }
            }
        }
        assert_eq!(seen.len(), ACCEPTED.len(), "a statement that no case reaches");
        let first: Vec<_> = wrong.iter().map(|(name, all)| (name, all.len(), &all[0])).collect();
        assert!(first.is_empty(), "judged wrongly, by statement with the first: {first:#?}");
    }

    /// A forged part is refused as such, whichever of the statements around it the receipt names.
    #[test]
    fn a_part_of_another_statement_is_refused_under_every_name() {
        for parts in [
            &["temporal", "handlers"][..],
            &["temporal", "generics"],
            &["temporal", "imports"],
            &["fair", "refinements", "handlers"],
            &["fair", "refinements", "generics"],
            &["fair", "refinements", "imports"],
            &["temporal", "behavior"],
            &["temporal", "past"],
            &["past", "behavior"],
            &["fair", "refinements", "past"],
            &["confined", "temporal"],
            &["confined", "past"],
            &["confined", "behavior"],
            &["confined", "handlers"],
            &["past", "handlers"],
            &["past", "imports"],
            &["branching", "temporal"],
            &["branching", "past"],
            &["branching", "behavior"],
            &["fair", "refinements", "branching"],
            &["branching", "handlers"],
            &["branching", "imports"],
            &["chances", "temporal"],
            &["chances", "past"],
            &["chances", "branching"],
            &["chances", "behavior"],
            &["fair", "refinements", "chances"],
            &["chances", "handlers"],
            &["chances", "imports"],
            &["fair", "refinements", "behavior", "imports"],
            &["symmetry", "ranking"],
            &["symmetry", "handlers"],
            &["ranking", "imports"],
        ] {
            for statement in Statement::ALL {
                let scope = json!({"omitted":[["expect",6]],"constraints":[],"pending":[]});
                let said = attested("verified-projected", &[("scope", scope)], statement.claim());
                assert_eq!(
                    refusal(said, parts).as_deref(),
                    Some("parts that no statement has together"),
                    "{parts:?} as {statement:?}"
                );
            }
        }
        for beside in ["imports", "symmetry", "ranking"] {
            for status in ["assumptions-checked", "assumptions-refuted"] {
                let mut said = json!({"status":status,"semantics":"v1.1","assumptions":[],"omitted":[],
                    "receipt":{"request":"sent","statement":"AssumeStatementV11.Claim"}});
                if status == "assumptions-refuted" {
                    said["failure"] = json!({"false":0});
                }
                assert_eq!(refusal(said.clone(), &[]), None);
                assert_eq!(
                    refusal(said, &[beside]).as_deref(),
                    Some("parts that no statement has together"),
                    "{beside}"
                );
            }
        }
    }

    #[test]
    fn progress_requires_the_source_obligations_and_the_right_scope() {
        for word in [Word::Holds, Word::Unknown, Word::Fails, Word::Unclosed] {
            let heard = Heard { words: vec![Word::Holds, word], lasso: None };
            assert_eq!(
                heard.conflicts_with_progress(),
                matches!(word, Word::Fails | Word::Unclosed)
            );
        }
        let service =
            at("formal/experimental/f0/frontend/v11_progress/auto/controls/service", "holds");
        let signal =
            at("formal/experimental/f0/frontend/v11_progress/auto/controls/signal", "weak");
        assert!(service.progress());
        assert!(!signal.progress(), "a constrained request cannot use ordinary progress");
        let mut claim = Reply {
            sent: "sent".into(),
            engine_unanswered: false,
            grade: None,
            result: Disposition::VerifiedFull {
                engine: Engine::Induction,
                semantics: Semantics::Current,
                step_properties: None,
                handlers: None,
                generics: None,
                refinements: None,
                temporal: None,
                past: None,
                branching: None,
                chances: None,
                fair: None,
                behavior: None,
            },
            attested: Attested {
                receipt: Some(Receipt {
                    trace: None,
                    excluded_successor: None,
                    request: "sent".into(),
                    statement: Statement::Progress.claim().into(),
                    conditional_recurrence: None,
                    fair_reach: None,
                    invariants: Some(Invariants::Declared),
                    continuation: None,
                }),
                progress: Some(Progress {
                    request: "sent".into(),
                    properties: 1,
                    strong: vec![true, false, false],
                }),
                ..Attested::default()
            },
        };
        claim.attests().unwrap();
        progress_agrees(&claim, &service).unwrap();
        assert!(progress_agrees(&claim, &signal).is_err());
        claim.attested.progress.as_mut().unwrap().strong[0] = false;
        assert!(progress_agrees(&claim, &service).is_err());
        claim.attested.progress.as_mut().unwrap().strong[0] = true;
        claim.attested.progress.as_mut().unwrap().properties = 0;
        assert!(progress_agrees(&claim, &service).is_err());
        claim.attested.progress.as_mut().unwrap().properties = 1;
        claim.attested.progress.as_mut().unwrap().request = "other".into();
        assert!(progress_agrees(&claim, &service).is_err());
    }

    /// CI compares the same contract with the compiled Lean gate.
    #[test]
    fn the_contract_has_the_same_parts_for_every_statement() {
        let contract: serde_json::Value = serde_json::from_str(include_str!(
            "../../../../formal/experimental/f0/frontend/review_v11/contract.json"
        ))
        .unwrap();
        let named = |parts: &[Part]| -> Vec<&str> {
            parts
                .iter()
                .map(|part| match part {
                    Part::Steps => STEPS,
                    Part::Refinements => "refinements",
                    Part::Temporal => "temporal",
                    Part::Past => "past",
                    Part::Branching => "branching",
                    Part::Chances => "chances",
                    Part::Confined => "confined",
                    Part::Fair => "fair",
                    Part::Behavior => "behavior",
                    Part::Handlers => "handlers",
                    Part::Generics => "generics",
                    Part::Imports => "imports",
                    Part::Symmetry => "symmetry",
                    Part::Ranking => "ranking",
                    Part::Progress => "progress",
                    Part::SpecRank => "spec_rank",
                    Part::FairReach => "fair_reach",
                    Part::Excluded => "excluded_successor",
                    Part::Recurrence => "conditional_recurrence",
                })
                .collect()
        };
        let listed = contract["statements"].as_object().unwrap();
        assert_eq!(listed.len(), Statement::ALL.len());
        for statement in Statement::ALL {
            let Shape { needs, may } = statement.shape();
            let needs: Vec<_> = needs.iter().map(|any| named(any)).collect();
            assert_eq!(
                listed[statement.claim()]["parts"],
                json!({"needs":needs,"may":named(may)}),
                "{statement:?}"
            );
        }
    }

    /// Why such an answer is not complete, if it is not.
    fn incomplete(said: &serde_json::Value, read: &Model) -> Option<String> {
        let reply = reply(said);
        complete(&reply.result, &reply.attested, read).err().map(|error| error.to_string())
    }

    #[test]
    fn projection_must_list_each_trace_setting_even_an_empty_environment() {
        let source = "struct State { n: Int }
            impl State {
                action init() -> State { State { n: 0 } }
                action step(self) -> State { self }
                action next(self) -> State { self.step() }
                action decode(self, line: Int) -> State { self.step() }
            }
            model m { init = State::init; next = State::next;
                log = State::decode; inputs = [State::step]; environment = []; }";
        let file = tempfile::Builder::new().suffix(".spock").tempfile().unwrap();
        let path = file.path().to_str().unwrap();
        let root = SourceRoot::infer_on_disk(path).unwrap();
        let model = ready(Entry { path, source, root: &root, files: &Disk }, "m");
        let mut scope = scope();
        for (i, key) in ["log", "inputs", "environment"].into_iter().enumerate() {
            scope.omitted.push((key.into(), i + 2));
        }
        let check = |scope: &Scope| {
            let said = attested(
                "verified-projected",
                &[("scope", json!(scope))],
                "SourceStatementV11.Claim",
            );
            incomplete(&said, &model)
        };
        assert_eq!(check(&scope), None);
        while let Some((key, _)) = scope.omitted.pop() {
            assert_eq!(check(&scope), Some(format!("{key} scope drift")));
        }
    }

    #[test]
    fn trace_receipt_binds_the_decoder_and_ordered_inputs_even_on_full_success() {
        let source = "struct State { n: Int }
            impl State {
                action init() -> State { State { n: 0 } }
                action first(self) -> State { self }
                action second(self) -> State { self }
                action next(self) -> State { any { self.first(), self.second() } }
                action decode(self, line: Int) -> State { self.first() }
                action alternative(self, line: Int) -> State { self.second() }
            }
            model m { init = State::init; next = State::next;
                log = State::decode; inputs = [State::second, State::first]; environment = []; }";
        let file = tempfile::Builder::new().suffix(".spock").tempfile().unwrap();
        let path = file.path().to_str().unwrap();
        let root = SourceRoot::infer_on_disk(path).unwrap();
        let read = |source| ready(Entry { path, source, root: &root, files: &Disk }, "m");
        let model = read(source);
        let swapped = read(&source.replace("log = State::decode", "log = State::alternative"));
        let declarations = TraceDeclarations {
            evidence: TraceEvidence::DeclarationOnly,
            hidden: None,
            log: Some(Steps { position: 2, names: vec!["decode".into()] }),
            inputs: Some(Steps { position: 3, names: vec!["second".into(), "first".into()] }),
            environment: Some(Steps { position: 4, names: vec![] }),
            owners: vec![
                ("State::first".into(), Giver::Test),
                ("State::second".into(), Giver::Test),
            ],
        };
        let mut proof = reply(&attested("verified-full", &[], "SourceStatementV11.Claim"));
        proof.attested.trace = Some(declarations.clone());
        assert!(proof.attests().is_err());
        proof.attested.receipt.as_mut().unwrap().trace = Some(declarations.clone());
        proof.attests().unwrap();
        complete(&proof.result, &proof.attested, &model).unwrap();
        assert_eq!(
            complete(&proof.result, &proof.attested, &swapped).unwrap_err().to_string(),
            "log scope drift"
        );
        let (record, code) = record(Some("m"), &proof);
        assert_eq!(code, 0);
        let printed = reply(&record["result"]);
        printed.attests().unwrap();
        complete(&printed.result, &printed.attested, &model).unwrap();
        let mut check = |changed: TraceDeclarations| {
            proof.attested.trace = Some(changed);
            assert!(proof.attests().is_err());
            assert!(complete(&proof.result, &proof.attested, &model).is_err());
        };
        let mut reordered = declarations.clone();
        reordered.inputs.as_mut().unwrap().names.reverse();
        check(reordered);
        let mut duplicate = declarations.clone();
        duplicate.inputs.as_mut().unwrap().names[1] = "second".into();
        check(duplicate);
        check(TraceDeclarations { environment: None, ..declarations.clone() });
        check(TraceDeclarations { owners: vec![], ..declarations.clone() });
        let mut changed = declarations;
        changed.owners[0].1 = Giver::System;
        check(changed);
    }

    #[test]
    fn checked_inductive_names_match_the_engine_in_source_order() {
        let stock = at("spock/examples/stock_ledger", "conserved");
        let bare = attested("verified-full", &[], "SourceStatementV11.Claim");
        let mut proof = reply(&bare);
        proof.attested.inductive =
            Some(Steps { position: 6, names: vec!["conservation".into(), "nonnegative".into()] });
        complete(&proof.result, &proof.attested, &stock).unwrap();
        for names in [
            vec![],
            vec!["conservation"],
            vec!["nonnegative", "conservation"],
            vec!["conservation", "within_stock"],
        ] {
            proof.attested.inductive =
                Some(Steps { position: 6, names: names.into_iter().map(String::from).collect() });
            assert!(complete(&proof.result, &proof.attested, &stock).is_err());
        }
        assert_eq!(incomplete(&bare, &stock).as_deref(), Some("inductive scope drift"));
    }

    #[test]
    fn standalone_binding_uses_the_imports_of_the_checked_graph() {
        let tmp = tempfile::tempdir().unwrap();
        let path = tmp.path().join("entry.spock");
        let import = tmp.path().join("other.spock");
        let source = "use other; model both {}";
        std::fs::write(&path, source).unwrap();
        std::fs::write(&import, "type Index = 0..=1;").unwrap();
        let path = path.to_str().unwrap();
        let root = SourceRoot::infer_on_disk(path).unwrap();
        let input = Entry { path, source, root: &root, files: &Disk };
        let checked = graph(input, "both").unwrap();
        let mut receipt = Receipt {
            trace: None,
            excluded_successor: None,
            request: "sent".into(),
            statement: "SourceStatementV11.Claim".into(),
            conditional_recurrence: None,
            fair_reach: None,
            invariants: None,
            continuation: None,
        };
        let clauses =
            [Clause { position: 2, index: 0, strong: false, names: vec![], values: vec![] }];
        let bound = bind_continuation(input, &checked, "both", &receipt, &clauses).unwrap();
        assert_eq!(bound.files, [path, import.to_str().unwrap()]);
        std::fs::write(&import, "type Index = 0..=2;").unwrap();
        assert!(bind_continuation(input, &checked, "both", &receipt, &clauses).is_err());
        // The driver supplies this field. A reply cannot inject its own binding.
        receipt.continuation = Some(bound);
        assert!(serde_json::from_value::<Receipt>(json!(receipt)).is_err());
    }

    #[test]
    fn standalone_fairness_requires_each_declared_clause_in_order() {
        let model = at("formal/experimental/f0/frontend/cli/continuation", "both");
        let bare = attested("verified-full", &[], "SourceStatementV11.Claim");
        assert_eq!(incomplete(&bare, &model).as_deref(), Some("fairness scope drift"));
        let mut proof = reply(&bare);
        let clause =
            |index, strong| Clause { position: 2, index, strong, names: vec![], values: vec![] };
        let first = clause(0, false);
        let last = clause(1, true);
        proof.attested.continuation = Some(vec![first.clone(), last.clone()]);
        complete(&proof.result, &proof.attested, &model).unwrap();
        for changed in [
            vec![],
            vec![first.clone()],
            vec![last.clone(), first.clone()],
            vec![first.clone(), clause(1, false)],
            vec![first.clone(), first, last],
        ] {
            proof.attested.continuation = Some(changed);
            assert!(complete(&proof.result, &proof.attested, &model).is_err());
        }
    }

    const LAW_SOURCE: &str = "const FLIP: Bool;
        trait Join {
            fn join(self, x: Self) -> Self;
            law idem(a: Self) { a.join(a) == a }
        }
        impl Join for Bool {
            fn join(self, x: Bool) -> Bool { (self || x) != FLIP }
        }
        model law_ok { const FLIP = false; }
        model law_bad { const FLIP = true; }
        model parent { ..law_ok; hidden = []; }
        model child { ..parent; }";

    #[test]
    fn generated_law_ok_checks_both_inputs_without_hidden() {
        let model = inline_model(LAW_SOURCE, "law_ok_laws");
        assert!(!model.declares_hidden);
        assert_eq!(states(search(&model, LIMIT)), 2);
    }

    #[test]
    fn generated_law_bad_finds_a_counterexample_without_hidden() {
        let model = inline_model(LAW_SOURCE, "law_bad_laws");
        assert!(!model.declares_hidden);
        assert!(matches!(search(&model, LIMIT), Answer::Unsafe(..)));
    }

    #[test]
    fn generated_law_models_do_not_inherit_hidden_settings() {
        let file = spock_syntax::parse(LAW_SOURCE).unwrap();
        assert!(declares_hidden(&file, "parent").unwrap());
        assert!(declares_hidden(&file, "child").unwrap());
        assert!(!declares_hidden(&file, "child_laws").unwrap());
    }

    #[test]
    fn hidden_lookup_rejects_missing_models_and_bases() {
        let file = spock_syntax::parse("model child { ..missing; }").unwrap();
        for name in ["missing_laws", "child"] {
            let err = declares_hidden(&file, name).unwrap_err();
            assert_eq!(err.to_string(), "cannot resolve model inheritance");
        }
    }

    fn hidden_model(model: &str) -> Model {
        let source = "struct State { n: Int }
            impl State {
                action init() -> State { State { n: 0 } }
                action send(self) -> State { self }
                action deliver(self) -> State { self }
                action next(self) -> State { any { self.send(), self.deliver() } }
            }
            model bare { init = State::init; next = State::next; }
            model empty { ..bare; hidden = []; }
            model inherited { ..empty; }
            model driven { ..bare; inputs = [State::send]; hidden = [State::deliver]; }";
        inline_model(source, model)
    }

    fn inline_model(source: &str, model: &str) -> Model {
        let file = tempfile::Builder::new().suffix(".spock").tempfile().unwrap();
        let path = file.path().to_str().unwrap();
        let root = SourceRoot::infer_on_disk(path).unwrap();
        ready(Entry { path, source, root: &root, files: &Disk }, model)
    }

    fn trace_reply(trace: Option<TraceDeclarations>, omitted: Vec<(String, usize)>) -> Reply {
        let mut proof = if omitted.is_empty() {
            reply(&attested("verified-full", &[], "SourceStatementV11.Claim"))
        } else {
            let scope = Scope { omitted, ..scope() };
            reply(&attested(
                "verified-projected",
                &[("scope", json!(scope))],
                "SourceStatementV11.Claim",
            ))
        };
        proof.attested.hidden = trace.as_ref().and_then(|d| d.hidden.clone());
        proof.attested.trace = trace.clone();
        proof.attested.receipt.as_mut().unwrap().trace = trace;
        proof.attests().unwrap();
        proof
    }

    fn empty_hidden() -> TraceDeclarations {
        TraceDeclarations {
            evidence: TraceEvidence::DeclarationOnly,
            hidden: Some(Steps { position: 2, names: vec![] }),
            inputs: None,
            environment: None,
            log: None,
            owners: vec![
                ("State::send".into(), Giver::Test),
                ("State::deliver".into(), Giver::Test),
            ],
        }
    }

    #[test]
    fn hidden_receipt_rejects_fabricated_empty_list() {
        let proof = trace_reply(Some(empty_hidden()), vec![]);
        let err = complete(&proof.result, &proof.attested, &hidden_model("bare")).unwrap_err();
        assert_eq!(err.to_string(), "hidden scope drift");
    }

    #[test]
    fn hidden_receipt_rejects_dropped_empty_list() {
        let proof = trace_reply(None, vec![]);
        for name in ["empty", "inherited"] {
            let model = hidden_model(name);
            assert!(model.declares_hidden);
            let err = complete(&proof.result, &proof.attested, &model).unwrap_err();
            assert_eq!(err.to_string(), "hidden scope drift");
        }
    }

    #[test]
    fn hidden_receipt_accounts_for_explicit_and_inherited_empty_lists() {
        for name in ["empty", "inherited"] {
            let model = hidden_model(name);
            let full = trace_reply(Some(empty_hidden()), vec![]);
            complete(&full.result, &full.attested, &model).unwrap();
            let projected = trace_reply(None, vec![("hidden".into(), 2)]);
            complete(&projected.result, &projected.attested, &model).unwrap();
        }
    }

    #[test]
    fn hidden_receipt_rejects_partial_binding_beside_omitted_hidden() {
        let trace = TraceDeclarations {
            evidence: TraceEvidence::DeclarationOnly,
            hidden: None,
            inputs: Some(Steps { position: 2, names: vec!["send".into()] }),
            environment: None,
            log: None,
            owners: vec![
                ("State::send".into(), Giver::Test),
                ("State::deliver".into(), Giver::Environment),
            ],
        };
        let proof = trace_reply(Some(trace), vec![("hidden".into(), 3)]);
        let err = complete(&proof.result, &proof.attested, &hidden_model("driven")).unwrap_err();
        assert_eq!(err.to_string(), "hidden scope drift");
    }

    #[test]
    fn full_state_check_accounts_for_the_hidden_action() {
        let sensor = at("spock/examples/sensor_trace", "hidden_samples");
        let bare = attested("verified-full", &[], "SourceStatementV11.Claim");
        assert_eq!(incomplete(&bare, &sensor).as_deref(), Some("hidden scope drift"));
        for (name, accepted) in [("sample", true), ("publish", false), ("next", false)] {
            let trace = TraceDeclarations {
                evidence: TraceEvidence::DeclarationOnly,
                hidden: Some(Steps { position: 3, names: vec![name.into()] }),
                inputs: None,
                environment: None,
                log: None,
                owners: vec![
                    ("State::sample".into(), Giver::Environment),
                    ("State::publish".into(), Giver::Test),
                ],
            };
            let mut proof = trace_reply(Some(trace), vec![]);
            assert_eq!(complete(&proof.result, &proof.attested, &sensor).is_ok(), accepted);
            proof.attested.trace = None;
            assert!(complete(&proof.result, &proof.attested, &sensor).is_err());
        }
    }

    #[test]
    fn a_forged_full_claim_is_withheld() {
        let museum = at("spock/examples/museum_capacity", "ticketed_entry");
        let named = "SourceStatementV11.Claim";
        let bare = attested("verified-full", &[], named);
        assert_eq!(incomplete(&bare, &museum).as_deref(), Some("symmetry scope drift"));
        let of = museum.program.types[museum.program.model.symmetry[0].index()].name.clone();
        let symmetry = |of: &str, states| json!({"position":3,"type":last(of),"states":states});
        let claim =
            |part| attested("verified-full", &[("symmetry", part)], "OrbitStatementV11.Claim");
        assert_eq!(incomplete(&claim(symmetry(&of, json!(7))), &museum), None);
        for bad in
            [symmetry(&of, json!(0)), symmetry(&of, json!(null)), symmetry("Guard", json!(7))]
        {
            assert_eq!(incomplete(&claim(bad), &museum).as_deref(), Some("symmetry drift"));
        }
        // No proof about a symmetry is one about the steps.
        let mut more = claim(symmetry(&of, json!(7)));
        more["step_properties"] = json!({"position":5,"names":[]});
        assert_eq!(incomplete(&more, &museum).as_deref(), Some("symmetry drift"));
        // A fairness that no part of the claim is about.
        let fair = control("v11/controls/fair_refine/cases", "arrives");
        assert_eq!(incomplete(&bare, &fair).as_deref(), Some("fairness scope drift"));
        // A bare claim has no evidence for the inductive setting.
        let ring = at("spock/specs/ewd998", "small_live");
        assert_eq!(incomplete(&bare, &ring).as_deref(), Some("inductive scope drift"));
    }

    #[test]
    fn a_ranking_proves_one_property_and_leaves_the_others_open() {
        let ring = at("spock/specs/ewd998", "small_live");
        let good = json!({"status":"verified-projected","engine":"induction","semantics":"v1.1",
            "receipt":{"request":"sent","statement":"RankingStatementV11.Claim"},
            "scope":{"omitted":[["inductive",8],["refines",12],["rankings",13]],"constraints":[["constraints",9]],
                "pending":[[12, ["main"], ["State","as_td"]]]},
            "ranking":{"position":13,"index":1,"property":"liveness","helper":"system","fairness":5,"properties":11}});
        assert_eq!(incomplete(&good, &ring), None);
        for (at, why, value) in [
            ("/ranking/index", "ranking drift", json!(0)),
            ("/ranking/index", "ranking drift", json!(2)),
            ("/ranking/property", "ranking drift", json!("safety")),
            ("/engine", "ranking drift", json!("finite")),
            ("/scope/omitted/2/0", "ranking scope drift", json!("expect")),
            ("/scope/omitted/1/0", "ranking scope drift", json!("fairness")),
            ("/scope/omitted/1/0", "ranking scope drift", json!("properties")),
            ("/scope/omitted/0/0", "inductive scope drift", json!("expect")),
        ] {
            let mut bad = good.clone();
            *bad.pointer_mut(at).unwrap() = value;
            assert_eq!(incomplete(&bad, &ring).as_deref(), Some(why), "{at}");
        }
        // It is never full, whatever it says of itself.
        let mut full = good;
        full["status"] = json!("verified-full");
        full.as_object_mut().unwrap().remove("scope");
        assert!(incomplete(&full, &ring).is_some());
    }

    #[test]
    fn every_place_of_an_import_claim_has_an_origin_in_a_file_that_was_sent() {
        let good = json!({"status":"verified-projected","engine":"finite","semantics":"v1.1","handlers":[],
            "scope":{"omitted":[["fairness",1]],"constraints":[],"pending":[]},
            "imports":{"items":[{"file":"bag.spock","index":0}],"copies":[],
                "origins":[{"entry":{"file":"ring.spock","model":"bag","position":0}},
                    {"given":{"file":"ring.spock","index":2,"position":0}}]}});
        let kept = |said: &serde_json::Value, files: &[&str]| {
            let reply = reply(said);
            sourced(&reply.result, reply.attested.imports.as_ref().unwrap(), files)
        };
        let files = ["ring.spock", "bag.spock"];
        assert!(kept(&good, &files));
        assert!(!kept(&good, &files[..1]) && !kept(&good, &files[1..]));
        let mut outside = good.clone();
        outside["scope"]["omitted"][0][1] = json!(2);
        assert!(!kept(&outside, &files));
        let mut none = good;
        none["imports"]["origins"] = json!([]);
        assert!(!kept(&none, &files));
    }
}
