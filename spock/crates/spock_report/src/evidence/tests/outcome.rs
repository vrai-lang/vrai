use std::collections::BTreeSet;

use serde_json::{Value, json};

use super::super::outcome::{
    EffectiveLimits, Exhaustion, Incomplete, LoadFailure, Mode, Phase, Stage, Status, Stop,
};
use super::*;

const ALL: [Status; 6] = [
    Status::Safe,
    Status::Violation,
    Status::RequiredViolation,
    Status::Unsupported,
    Status::LoadFailure,
    Status::Inconclusive,
];

fn limits() -> EffectiveLimits {
    EffectiveLimits {
        states: Some(1024),
        depth: Some(64),
        memory_bytes: Some(16384 << 20),
        wall_ms: Some(30_000),
    }
}

fn successor_cap() -> Exhaustion {
    Exhaustion::States {
        phase: Phase::Search,
        stage: Stage::Successor,
        limit: 1024,
        observed: 1024,
    }
}

/// One instance of each exit-15 class: refusal, each load failure and each resource stop.
fn incomplete_cases() -> Vec<Incomplete> {
    let mut cases = vec![Incomplete::Unsupported { reason: text("fairness"), affected: vec![] }];
    cases.extend(
        [
            LoadFailure::ConstantFault { key: text("N") },
            LoadFailure::AssumptionFault { index: 0 },
            LoadFailure::AssumptionRejected { index: 1 },
            LoadFailure::InitFault {},
            LoadFailure::NoInitialState {},
        ]
        .map(|failure| Incomplete::LoadFailure { failure }),
    );
    cases.extend(
        [
            successor_cap(),
            Exhaustion::Depth { phase: Phase::Translation, limit: 64, observed: Some(65) },
            Exhaustion::Memory {
                phase: Phase::Search,
                limit_bytes: 16384 << 20,
                observed_bytes: None,
            },
            Exhaustion::Time { phase: Phase::Search, limit_ms: 30_000, observed_ms: 30_001 },
        ]
        .map(|e| Incomplete::Inconclusive {
            obligation: text("stopped"),
            stop: Stop::Exhausted(e),
        }),
    );
    cases
}

fn wire_status(status: Status) -> String {
    serde_json::to_value(status).unwrap().as_str().unwrap().to_owned()
}

#[test]
fn each_outcome_class_has_its_own_exit_and_status() {
    let pairs: BTreeSet<(i32, String)> =
        ALL.iter().map(|&s| (s.exit_code(), wire_status(s))).collect();
    assert_eq!(pairs.len(), ALL.len(), "two outcome classes share an exit and status: {pairs:?}");
    assert_eq!(Status::Safe.exit_code(), EXIT_CERTIFIED);
    assert_eq!(Status::Violation.exit_code(), EXIT_VIOLATION);
    assert_eq!(Status::RequiredViolation.exit_code(), EXIT_VIOLATION);
    for status in [Status::Unsupported, Status::LoadFailure, Status::Inconclusive] {
        assert_eq!(status.exit_code(), EXIT_INCOMPLETE, "{status:?} must keep exit 15");
    }
    // No outcome class reuses the evidence-failure exit.
    assert!(ALL.iter().all(|s| s.exit_code() != EXIT_EVIDENCE));
}

#[test]
fn the_exit_15_classes_serialize_to_distinct_statuses() {
    let cases = incomplete_cases();
    for case in &cases {
        let value = serde_json::to_value(case).unwrap();
        assert_eq!(value["status"], wire_status(case.status()), "{case:?}");
        assert_eq!(case.exit_code(), EXIT_INCOMPLETE);
        assert!(value.get("receipt").is_none(), "an incomplete outcome carries a receipt");
    }
    let statuses: BTreeSet<Status> = cases.iter().map(Incomplete::status).collect();
    assert_eq!(
        statuses,
        BTreeSet::from([Status::Unsupported, Status::LoadFailure, Status::Inconclusive])
    );
}

#[test]
fn only_decisive_outcomes_carry_a_receipt() {
    let with: Vec<Status> = ALL.into_iter().filter(|s| s.carries_receipt()).collect();
    assert_eq!(with, [Status::Safe, Status::Violation, Status::RequiredViolation]);
    assert!(incomplete_cases().iter().all(|c| !c.status().carries_receipt()));
}

#[test]
fn incomplete_outcomes_round_trip_through_their_wire_shape() {
    for case in incomplete_cases() {
        let bytes = serde_json::to_vec(&case).unwrap();
        assert_eq!(serde_json::from_slice::<Incomplete>(&bytes).unwrap(), case);
    }
    let cap = serde_json::to_value(Incomplete::Inconclusive {
        obligation: text("more than 1024 states"),
        stop: Stop::Exhausted(successor_cap()),
    })
    .unwrap();
    assert_eq!(
        cap,
        json!({"status": "inconclusive", "obligation": "more than 1024 states",
               "stop": {"kind": "exhausted", "resource": "states", "phase": "search",
                        "stage": "successor", "limit": 1024, "observed": 1024}})
    );
    let load = serde_json::to_value(Incomplete::LoadFailure {
        failure: LoadFailure::ConstantFault { key: text("N") },
    })
    .unwrap();
    assert_eq!(
        load,
        json!({"status": "load_failure", "failure": {"kind": "constant_fault", "key": "N"}})
    );
    let empty =
        serde_json::to_value(Incomplete::LoadFailure { failure: LoadFailure::NoInitialState {} })
            .unwrap();
    assert_eq!(empty, json!({"status": "load_failure", "failure": {"kind": "no_initial_state"}}));
}

fn decode(value: Value) -> Result<Incomplete, serde_json::Error> {
    serde_json::from_value(value)
}

#[test]
fn a_verifier_stop_cannot_decode_as_exhaustion() {
    let stops = [
        json!({"kind": "exhausted", "resource": "time", "limit_ms": 30_000, "observed_ms": 30_001}),
        json!({"kind": "exhausted", "resource": "memory", "limit_bytes": 16384u64 << 20}),
        json!({"kind": "exhausted", "resource": "depth", "limit": 64}),
        json!({"kind": "exhausted", "resource": "states", "stage": "successor",
               "limit": 1024, "observed": 1024}),
    ];
    for stop in stops {
        let with = |phase: &str| {
            let mut stop = stop.clone();
            stop["phase"] = json!(phase);
            json!({"status": "inconclusive", "obligation": "stopped", "stop": stop})
        };
        // Only the phase differs, so the decode decides on the phase alone.
        assert!(decode(with("search")).is_ok(), "{stop} does not decode in search");
        assert!(decode(with("verification")).is_err(), "{stop} decoded in verification");
    }
}

#[test]
fn malformed_outcome_wire_is_rejected() {
    // Exhaustion text alone is not a typed stop.
    assert!(
        decode(json!({"status": "inconclusive", "obligation": "more than 1024 states"})).is_err()
    );
    // A load failure is not an inconclusive with load text, and needs its typed failure.
    assert!(decode(json!({"status": "load_failure", "obligation": "load: rejected 1"})).is_err());
    // A time stop always reports what it observed.
    assert!(
        decode(json!({"status": "inconclusive", "obligation": "stopped",
                      "stop": {"kind": "exhausted", "resource": "time", "phase": "search",
                               "limit_ms": 30_000}}))
        .is_err()
    );
    // Unknown resources and stray fields are refused.
    assert!(
        decode(json!({"status": "inconclusive", "obligation": "x",
            "stop": {"kind": "exhausted", "resource": "fuel", "phase": "search", "limit": 1}}))
        .is_err()
    );
    assert!(
        decode(json!({"status": "load_failure",
            "failure": {"kind": "init_fault", "index": 0}}))
        .is_err()
    );
    assert!(
        decode(json!({"status": "inconclusive", "obligation": "x",
            "stop": {"kind": "open_goal", "resource": "states"}}))
        .is_err()
    );
}

#[test]
fn every_exhaustion_case_validates_against_the_effective_limits() {
    for case in incomplete_cases() {
        case.validate(&limits(), Mode::FiniteOnly).unwrap();
    }
}

#[test]
fn exhaustion_that_disagrees_with_the_effective_limits_is_malformed() {
    let bad = [
        // Wrong limit, wrong admitted count, wrong phase.
        Exhaustion::States {
            phase: Phase::Search,
            stage: Stage::Initial,
            limit: 512,
            observed: 512,
        },
        Exhaustion::States {
            phase: Phase::Search,
            stage: Stage::Successor,
            limit: 1024,
            observed: 7,
        },
        Exhaustion::States {
            phase: Phase::Translation,
            stage: Stage::Initial,
            limit: 1024,
            observed: 1024,
        },
        Exhaustion::Depth { phase: Phase::Translation, limit: 64, observed: Some(64) },
        Exhaustion::Depth { phase: Phase::Search, limit: 64, observed: None },
        Exhaustion::Memory { phase: Phase::Search, limit_bytes: 1, observed_bytes: None },
        Exhaustion::Memory {
            phase: Phase::Search,
            limit_bytes: 16384 << 20,
            observed_bytes: Some(1),
        },
        Exhaustion::Time { phase: Phase::Search, limit_ms: 30_000, observed_ms: 29_999 },
        Exhaustion::Time { phase: Phase::Search, limit_ms: 1, observed_ms: 1 },
        // The search is the only time producer, as the report reader requires.
        Exhaustion::Time { phase: Phase::Translation, limit_ms: 30_000, observed_ms: 30_001 },
    ];
    for exhaustion in bad {
        let result = exhaustion.validate(&limits());
        assert!(matches!(result, Err(EvidenceError::Malformed(_))), "{exhaustion:?} accepted");
    }
    // A stop for a resource the invocation does not limit is malformed too.
    let unlimited =
        EffectiveLimits { states: None, depth: None, memory_bytes: None, wall_ms: None };
    assert!(successor_cap().validate(&unlimited).is_err());
}

#[test]
fn finite_only_mode_has_no_open_goals() {
    let open = Incomplete::Inconclusive {
        obligation: text("InductionSafety: goal"),
        stop: Stop::OpenGoal {},
    };
    assert!(matches!(open.validate(&limits(), Mode::FiniteOnly), Err(EvidenceError::Malformed(_))));
    open.validate(&limits(), Mode::Experimental).unwrap();
}

fn unresolved_inventory() -> (RequestInventory, Incomplete) {
    let unresolved = key("one_proc", ClaimKind::Invariant, "lost_update::State::ghost", 1, 400);
    let requests = vec![
        resolved(keys()[0].clone()),
        Request {
            key: unresolved.clone(),
            resolution: Resolution::Unresolved { reason: text("unknown name") },
        },
    ];
    let open = RequestInventory::new(model("one_proc"), requests, mandatory()).unwrap();
    let expected =
        Incomplete::Unsupported { reason: text("unknown name"), affected: vec![unresolved] };
    (open, expected)
}

#[test]
fn an_unresolved_request_prevails_over_load_failure_and_stops() {
    let (open, expected) = unresolved_inventory();
    let summary = |case: Incomplete, inventory: &RequestInventory| {
        case.summarize(inventory, &limits(), Mode::FiniteOnly).unwrap()
    };
    for case in incomplete_cases().into_iter().skip(1) {
        assert_eq!(summary(case, &open), expected);
    }
    // A refusal keeps its own reason, and a fully resolved inventory changes nothing.
    let refusal = Incomplete::Unsupported { reason: text("fairness"), affected: vec![] };
    assert_eq!(summary(refusal.clone(), &open), refusal);
    let all = inventory(&keys()[..1]);
    for case in incomplete_cases() {
        assert_eq!(summary(case.clone(), &all), case);
    }
}

#[test]
fn an_unresolved_request_cannot_hide_a_malformed_stop() {
    let (open, _) = unresolved_inventory();
    let open_goal = Incomplete::Inconclusive {
        obligation: text("InductionSafety: goal"),
        stop: Stop::OpenGoal {},
    };
    let wrong_cap = Incomplete::Inconclusive {
        obligation: text("more than 512 states"),
        stop: Stop::Exhausted(Exhaustion::States {
            phase: Phase::Search,
            stage: Stage::Successor,
            limit: 512,
            observed: 512,
        }),
    };
    for case in [open_goal, wrong_cap] {
        let result = case.clone().summarize(&open, &limits(), Mode::FiniteOnly);
        assert!(matches!(result, Err(EvidenceError::Malformed(_))), "{case:?} became {result:?}");
    }
}
