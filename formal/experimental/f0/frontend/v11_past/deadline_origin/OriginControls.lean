import DueOrigin
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.DueOrigin.Controls
open Surface

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def s : Span := ⟨0, 1⟩
def site : Span := ⟨10, 90⟩
def place : Occurrence := ⟨3, 0⟩

def path (names : List String) : Path := ⟨names.map fun n => ⟨n, s⟩, s⟩
def ty (name : String) : TypeExpr := .mk (.path (path [name]) []) s
def ref (name : String) : Expr := .mk (.path (path ["State", name])) s
def call (name : String) (args : List Expr) : Expr :=
  .mk (.call (.mk (.path (path [name])) s) (args.map fun a => .mk none a)) s
def box (e : Expr) : Expr := .mk (.block (.mk [] e s)) s
def due (k : Nat) (e : Expr) (span : Span := site) : Expr :=
  .mk (.within k (.mk [] e s)) span

def start := ref "start"
def donePred := ref "done"
def pair := call "leads_to" [start, donePred]
def quick : Query := ⟨place, ref "quick"⟩

def testN (v : Expr) (n : Int) : Expr :=
  .mk (.binary .eq (.mk (.field v ⟨"n", s⟩) s) (.mk (.int n) s)) s

def method (name : String) (n : Int) : Callable :=
  ⟨"State", {
    isSpec := false, kind := .fn, name := ⟨name, s⟩, selfParam := some ⟨.move, s⟩,
    params := [], ret := ty "Bool", body := .mk [] (testN (.mk .selfValue s) n) s, span := s }⟩

def temporal (name : String) (body : Expr) : Callable :=
  ⟨"State", {
    isSpec := false, kind := .fn, name := ⟨name, s⟩, selfParam := none,
    params := [], ret := ty "Temporal", body := .mk [] body s, span := s }⟩

def fixture (fs : List Callable) : Env :=
  { decls := [("State", .struct [⟨⟨"n", s⟩, ty "Int", s⟩])], aliases := [],
    funcs := [method "start" 0, method "done" 2] ++ fs, acts := [] }

def named (body : Expr) := fixture [temporal "quick" body]
def model := named (due 1 pair)

/-- Observe the old judgment independently of the source restriction. -/
def judge (env : Env) (q : Query) : Option JudgedP := do
  let defs ← (defsOf env).toOption
  (judgedOfP env defs 0 q).toOption

def lowered (env : Env) (q : Query) (k : Nat) : Bool :=
  match judge env q with
  | some j => decide (j.form = .within k (.atom 0) (.atom 1))
  | none => false

/-- Compare a proposed occurrence, wrapper location and ordered form.
Only the current environment and query supply the judgment and its table. -/
def binds (env : Env) (q : Query) (at_ : Occurrence) (k a b : Nat) (span : Span := site) : Bool :=
  match origin env q, judge env q with
  | some x, some j =>
    decide (j.at_ = at_) && x.wrapper == span && x.limit.val == k &&
    decide (j.form = .within k (.atom a) (.atom b))
  | _, _ => false

theorem named_quick : binds model quick place 1 0 1 = true := by decide +kernel

theorem transparent :
    binds (named (box (due 1 (box pair)))) ⟨place, box quick.written⟩ place 1 0 1 = true ∧
    binds model ⟨place, box (due 1 (box pair))⟩ place 1 0 1 = true := by decide +kernel

/-- No named functions here. The second closure must follow the first
in the table. Resetting the extra list would give the pair (0, 0). -/
def closure (n : Int) : Expr :=
  .mk (.closure [.mk ⟨"v", s⟩ (ty "State") s] (testN (.mk (.path (path ["v"])) s) n)) s

theorem inline_response :
    let env : Env := { fixture [] with funcs := [] }
    let q : Query := ⟨place, due 0 (call "leads_to" [closure 7, closure 9])⟩
    binds env q place 0 0 1 = true ∧ binds env q place 0 0 0 = false := by decide +kernel

theorem literal_edge :
    binds model ⟨place, due 4294967295 pair⟩ place 4294967295 0 1 = true ∧
    lowered model ⟨place, due 4294967296 pair⟩ 4294967296 = true ∧
    (origin model ⟨place, due 4294967296 pair⟩).isNone = true := by decide +kernel

theorem shadowed :
    let same := named (due 1 (due 1 pair))
    let changed := named (due 1 (box (due 2 pair)))
    lowered same quick 1 = true ∧ (origin same quick).isNone = true ∧
    lowered changed quick 2 = true ∧ (origin changed quick).isNone = true := by decide +kernel

theorem branching :
    let mimic := call "always" [.mk (.binary .implies start (due 1 (call "inevitably" [donePred]))) s]
    (origin (named mimic) quick).isNone = true ∧
    (origin model ⟨place, mimic⟩).isNone = true := by decide +kernel

theorem missing_or_ambiguous :
    let twice := fixture [temporal "quick" (due 1 pair), temporal "quick" (due 2 pair)]
    (origin (fixture []) quick).isNone = true ∧
    (origin (named (ref "absent")) quick).isNone = true ∧
    lowered twice quick 1 = true ∧ (origin twice quick).isNone = true ∧
    (origin (fixture [method "start" 1]) ⟨place, due 1 pair⟩).isNone = true ∧
    (origin model ⟨place, due 1 (call "leads_to" [start, ref "absent"])⟩).isNone = true := by decide +kernel

theorem two_hops :
    let env := fixture [temporal "quick" (box (ref "later")), temporal "later" (due 1 pair)]
    lowered env quick 1 = true ∧ (origin env quick).isNone = true := by decide +kernel

def boxes : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => box (boxes n e)

theorem depth_limit :
    (origin model ⟨place, boxes 30 (due 1 pair)⟩).isSome = true ∧
    (origin model ⟨place, boxes 31 (due 1 pair)⟩).isNone = true := by decide +kernel

theorem wrong_syntax :
    let stmt := Expr.mk (.block (.mk [.require (.mk (.bool true) s) s] pair s)) s
    (origin model ⟨place, pair⟩).isNone = true ∧
    (origin model ⟨place, due 1 stmt⟩).isNone = true ∧
    (origin model ⟨place, due 1 quick.written⟩).isNone = true ∧
    (origin model ⟨place, due 1 (call "leads_to" [start])⟩).isNone = true := by decide +kernel

/- These edits are valid. Reject the stale binding separately. -/
theorem swapped :
    let q : Query := ⟨place, due 1 (call "leads_to" [donePred, start])⟩
    binds model q place 1 1 0 = true ∧ binds model q place 1 0 1 = false := by decide +kernel

theorem replaced_body :
    let env := named (due 2 (call "leads_to" [start, start]))
    binds env quick place 2 0 0 = true ∧ binds env quick place 1 0 1 = false ∧
    binds env quick place 2 0 1 = false ∧ binds env quick place 1 0 0 = false := by decide +kernel

theorem moved_wrapper :
    let env := named (due 1 pair ⟨20, 100⟩)
    binds env quick place 1 0 1 ⟨20, 100⟩ = true ∧
    binds env quick place 1 0 1 = false := by decide +kernel

theorem stale_occurrence :
    let q : Query := ⟨⟨3, 1⟩, quick.written⟩
    binds model q ⟨3, 1⟩ 1 0 1 = true ∧ binds model q place 1 0 1 = false := by decide +kernel

open Lean in
run_cmd do
  for root in [``Spine.reads, ``origin_reads, ``named_quick, ``transparent, ``inline_response,
      ``literal_edge, ``shadowed, ``branching, ``missing_or_ambiguous, ``two_hops, ``depth_limit,
      ``wrong_syntax, ``swapped, ``replaced_body, ``moved_wrapper, ``stale_occurrence] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.DueOrigin.Controls
