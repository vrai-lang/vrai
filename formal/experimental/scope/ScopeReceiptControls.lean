import ScopeControls
import ScopeReceipt

/-!
# Source binding controls (#581)

Each control presents a receipt binding to the verifier's own graph and invocation. The
fixture has two models, three invariants of which two are the same request
`State::bounded`, two generated bounds sharing slot 0, and repeated assumptions. A
binding is accepted only when it is the one the classifier admitted, and a failure only
when its physical slot reads as the claimed source occurrence.
-/

namespace Scope.ReceiptControls
open Surface Scope Scope.Controls Scope.Fixtures

def g : Option Graph := graph joint

def bindingOf (m : String) (opts : List (String × String) := []) : Option Binding :=
  g.bind fun g => admitted lim g (call m opts)

def bound (m : String) (b : Option Binding) (opts : List (String × String) := []) : Bool :=
  match g, b with
  | some g, some b => decide (Bound lim g (call m opts) b)
  | _, _ => false

def accepts (m : String) (b : Option Binding) (f : Physical) (why : SourceFailure) : Bool :=
  match g, b with
  | some g, some b =>
    Receipt.accepts (σ := Unit) lim g (call m) (fun _ => true) ⟨b, .failure f why []⟩
  | _, _ => false

def occ (b : Option Binding) (i : Nat) : Option OccId := b.bind (·.invariants[i]?)

def joint₀ := bindingOf "joint"

-- The admitted binding: three invariant occurrences, the duplicate kept, and slot 0 for
-- the two generated checks.
#guard bound "joint" joint₀
#guard joint₀.map (·.invariants.map (·.key)) =
  some [["State", "bounded"], ["State", "counted"], ["State", "bounded"]]
#guard joint₀.map (·.assumptions.length) = some 2
#guard joint₀.map (·.generated.length) = some 2
#guard joint₀.map (·.slots) = some [.generated, .request 0, .request 1, .request 2]
#guard joint₀.map (·.deadlock) = some .absent

-- Substituted model: the other model's binding, as is or renamed, does not bind.
#guard (bindingOf "faulty").isSome
#guard !bound "joint" (bindingOf "faulty")
#guard !bound "joint" ((bindingOf "faulty").map fun b => { b with model := "joint" })
#guard !bound "faulty" joint₀

-- Reordered requests with duplicates. Exchanging the two `State::bounded` occurrences
-- keeps the written keys in order, and still does not bind.
def swapped : Option Binding := joint₀.bind fun b => match b.invariants with
  | [x, y, z] => some { b with invariants := [z, y, x] }
  | _ => none
#guard swapped.map (·.invariants.map (·.key)) = joint₀.map (·.invariants.map (·.key))
#guard swapped != joint₀ && !bound "joint" swapped
#guard !bound "joint" (joint₀.map fun b => { b with invariants := b.invariants.take 2 })
#guard !bound "joint" (joint₀.map fun b => { b with assumptions := b.assumptions.reverse })

-- Settings are bound exactly: an added setting or a dropped generated check does not bind.
#guard !bound "joint" joint₀ [("no-cache", "")]
#guard bound "joint" (bindingOf "joint" [("no-cache", "")]) [("no-cache", "")]
#guard !bound "joint" (joint₀.map fun b => { b with generated := b.generated.drop 1 })
#guard !bound "joint" (joint₀.map fun b => { b with deadlock := .explicit 6 false 0 0 })

-- Slots. Physical slot 0 is the generated checks; slot 1 the first `State::bounded`.
#guard (occ joint₀ 0).isSome && (occ joint₀ 2).isSome
#guard accepts "joint" joint₀ (.predicateFalse 0) .generated
#guard match occ joint₀ 0 with
  | some o => accepts "joint" joint₀ (.predicateFalse 1) (.invariant o)
  | none => false
-- Wrong slot: the same request at another index, the neighbouring slot, or slot 0.
#guard match occ joint₀ 2 with
  | some o => !accepts "joint" joint₀ (.predicateFalse 1) (.invariant o)
  | none => false
#guard match occ joint₀ 0 with
  | some o => !accepts "joint" joint₀ (.predicateFalse 3) (.invariant o) &&
      !accepts "joint" joint₀ (.predicateFalse 0) (.invariant o)
  | none => false
#guard !accepts "joint" joint₀ (.predicateFalse 4) .generated
-- A fault is never read as a false invariant, and the absent policy enables deadlock.
#guard match occ joint₀ 0 with
  | some o => !accepts "joint" joint₀ (.predicateFault 1) (.invariant o) &&
      accepts "joint" joint₀ (.predicateFault 1) (.fault (some (.request 0)))
  | none => false
#guard accepts "joint" joint₀ .deadlock .deadlock && accepts "joint" joint₀ .stepFault (.fault none)


/-! ## The engine-linked run

`spock check --experimental-certified-run --experimental-require-certification FILE
--model M [--root R]`. The collector parses exactly these, so any further option is
refused, and a proof-only invocation never stands in for it. -/

def engine (m : String) (extra : List (String × String) := []) : Invocation :=
  ⟨m, [("experimental-certified-run", ""), ("experimental-require-certification", ""), ("model", m)] ++ extra⟩

def lu : Option Graph := graph lostUpdate

def engineOut (c : Invocation) : Option Outcome := lu.map fun g => classifyInput lim g c

def engineRefuses (c : Invocation) (name : String) : Bool :=
  refused (engineOut c) fun | .setting n => n = name | _ => false

#guard inScope (engineOut (engine "two_procs"))
#guard inScope (engineOut (engine "two_procs" [("root", "spock/specs")]))
#guard (lu.bind fun g => admitted lim g (engine "two_procs")).map (·.mode) = some .engineLinked
#guard (lu.bind fun g => admitted lim g (call "two_procs")).map (·.mode) = some .proofOnly

-- A proof-only binding never binds an engine-linked run, with its own settings or with
-- the engine's, and an engine-linked binding never binds the proof-only run.
#guard match lu, lu.bind fun g => admitted lim g (call "two_procs"),
    lu.bind fun g => admitted lim g (engine "two_procs") with
  | some g, some b, some e =>
    !decide (Bound lim g (engine "two_procs") b) &&
    !decide (Bound lim g (engine "two_procs") { b with options := (engine "two_procs").options }) &&
    !decide (Bound lim g (call "two_procs") e) &&
    !decide (Bound lim g (call "two_procs") { e with options := (call "two_procs").options })
  | _, _, _ => false

-- Each refusal of the engine-linked run.
#guard engineRefuses (engine "two_procs" [("witness", "w.json")]) "witness"
#guard engineRefuses (engine "two_procs" [("family", "Proc")]) "family"
#guard engineRefuses (engine "two_procs" [("json", "")]) "json"
#guard engineRefuses (engine "two_procs" [("no-cache", "")]) "no-cache"
#guard engineRefuses (engine "two_procs" [("max-distinct", "512")]) "max-distinct"
#guard engineRefuses ⟨"two_procs", [("experimental-certified-run", "x"),
  ("experimental-require-certification", ""), ("model", "two_procs")]⟩ "experimental-certified-run"
#guard engineRefuses ⟨"two_procs", [("experimental-certified-run", ""),
  ("experimental-require-certification", ""), ("model", "one_proc")]⟩ "model"
-- The legacy run without the strict flag, the two modes mixed, and a repeated option
-- select no mode, so the options are read as proof-only ones and the engine flag is the
-- first refusal.
#guard modeOf (engine "two_procs" [("model", "two_procs")]).options = none
-- A missing `model`: the collector requires it, so no mode is selected.
#guard modeOf [("experimental-certified-run", ""), ("experimental-require-certification", "")] = none
#guard engineRefuses ⟨"two_procs", [("experimental-certified-run", ""),
  ("experimental-require-certification", "")]⟩ "experimental-certified-run"
#guard engineRefuses ⟨"two_procs", [("experimental-certified-run", ""),
  ("experimental-require-certification", ""), ("root", "spock/specs")]⟩ "experimental-certified-run"
#guard modeOf (engine "two_procs" [("experimental-certify", "finite")]).options = none
#guard engineRefuses ⟨"two_procs", [("experimental-certified-run", ""), ("model", "two_procs")]⟩
  "experimental-certified-run"
#guard engineRefuses (engine "two_procs" [("experimental-certify", "finite")]) "experimental-certified-run"
#guard engineRefuses (engine "two_procs" [("model", "two_procs")]) "experimental-certified-run"
#guard engineRefuses ⟨"two_procs", [("experimental-require-certification", ""), ("model", "two_procs")]⟩
  "experimental-require-certification"
-- Proof-only admission is unchanged, and rejects the engine flags.
#guard inScope (run lim lu "two_procs" [("json", "")])
#guard refused (run lim lu "two_procs" [("experimental-require-certification", "")]) fun
  | .setting "experimental-require-certification" => true
  | _ => false

end Scope.ReceiptControls
