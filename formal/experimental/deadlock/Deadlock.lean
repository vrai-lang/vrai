import RustSearchQuote

/- Diagnostic only. Nothing here constructs an Established result or issues a claim. -/
namespace Deadlock
open F0029 F0029.RustSearch Pipeline Pipeline.Surface
open Lean (Json)

def call (model : String) : _root_.Scope.Invocation :=
  ⟨model,[("experimental-certified-run",""),("experimental-require-certification",""),
    ("model",model),("root",".")]⟩

def probe (raw : Json) : Except String String := do
  let g ← _root_.Surface.decodeGraph (← raw.getObjVal? "graph")
  let m ← raw.getObjValAs? String "model"
  let code ← raw.getObjValAs? Nat "historicalExit"
  let plain := (_root_.Surface.Check.checkModel g m false).toOption.isSome
  let scope := match _root_.Scope.classifyInput limits g (call m) with
    | .inScope _ => "in"
    | .refused r => (reprStr r).replace "\n" " "
  let passes := g.entry == "specs/two_phase_handshake.spock" || g.entry == "specs/two_phase.spock"
  unless (scope == "in") == passes do throw s!"unexpected Scope result for {g.entry} {m}"
  let core := (Machine.produce g m).any (fun c => Finite.ready c && c.model.deadlock)
  let lowered : String := match SpockIR.decodeProgram (← raw.getObjVal? "program") with
    | .error e => e
    | .ok prog => match SpockIR.Ctx.load prog, Tr.accept g m with
      | .ok c, .ok t => toString (Lowering.checkLowering c t.model.M)
      | .error _, _ => "IR load"
      | _, .error _ => "translation"
  if passes && !(plain && core && lowered == "true") then throw s!"front-end regression: {m}"
  return s!"{g.entry} {m} exit={code} plain={plain} scope={scope} core={core} lowering={lowered}"

def inventory (path : System.FilePath) : IO Unit := do
  let rows ← IO.ofExcept ((Lean.Json.parse (← IO.FS.readFile path)) >>= Json.getArr?)
  unless rows.size == 16 do throw (IO.userError "wrong inventory size")
  for row in rows do
    IO.println (← IO.ofExcept (probe row))

section Replay
open SpockIR Pipeline.Lowering

/-- Empty successful expansion is distinct from an evaluation error. -/
def emptyNext (c : Ctx) (x : Val) : Bool :=
  match c.successors x with
  | .ok [] => true
  | _ => false

def trail (c : Ctx) : Val → List Val → Bool
  | x, [] => CertifiedRun.good c x && emptyNext c x
  | x, y :: ys =>
    CertifiedRun.row c x && containsRow (c.successors x) y &&
      holds (c.inModel x y) && trail c y ys

def dead (c : Ctx) : List Val → Bool
  | [] => false
  | x :: xs =>
    c.prog.model.deadlock && c.prog.model.terminal.isNone && CertifiedRun.initial c &&
      containsRow c.initStates x && holds (c.stateIn x) && trail c x xs

variable {c : Ctx}

inductive CleanPath (c : Ctx) : Val → List Val → Prop
  | last {x} : IRHolds c x → c.successors x = .ok [] → CleanPath c x []
  | step {x y ys} : (∃ l, c.successors x = .ok l ∧ IRLocal c x l) →
      Certificate273.Next c x y → CleanPath c y ys → CleanPath c x (y :: ys)

theorem trail_ok : ∀ {x xs}, trail c x xs = true → CleanPath c x xs
  | x, [], h => by
    simp only [trail, Bool.and_eq_true] at h
    refine .last (CertifiedRun.good_sound h.1) ?_
    have e := h.2
    unfold emptyNext at e
    split at e <;> first | assumption | contradiction
  | x, y :: ys, h => by
    simp only [trail, Bool.and_eq_true, holds_iff] at h
    obtain ⟨l,expand,mem⟩ := containsRow_ok h.1.1.2
    exact .step (CertifiedRun.row_sound h.1.1.1) ⟨l,expand,mem,h.1.2⟩ (trail_ok h.2)

theorem dead_sound {x xs} (h : dead c (x :: xs) = true) :
    Certificate273.Init c x ∧ CleanPath c x xs ∧ ¬ IRSafe c := by
  simp only [dead, Bool.and_eq_true, holds_iff, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨on,noTerminal⟩,init⟩,start⟩,allowed⟩,path⟩ := h
  obtain ⟨l,expand,mem⟩ := containsRow_ok start
  have hp := trail_ok path
  refine ⟨⟨l,expand,mem,allowed⟩,hp,?_⟩
  have reached : IRReach c x := .init expand mem allowed
  clear start path expand mem allowed
  intro safe
  induction hp with
  | @last v _ next =>
    obtain ⟨_,result,checks⟩ := safe.local_ v reached
    obtain ⟨_,terminal,_⟩ := checks.quiet on (Except.ok.inj (result.symm.trans next))
    rw [noTerminal] at terminal
    contradiction
  | step _ edge _ ih =>
    obtain ⟨_,next,member,admit⟩ := edge
    exact ih (.step reached next member admit)

end Replay

def translated (M : Model) (tr : List TypedTLA.Val) : Bool :=
  M.plain && Witness.clean M tr && tr.tail.all (fun s => !badAt M s) &&
    tr.head?.any (fun s => M.invs.all (fun f => isTrue (M.ev (Model.env s) f))) &&
    replayDead M tr

theorem translated_sound {M tr} (h : translated M tr = true) : ¬ SafeC M := by
  simp only [translated, Bool.and_eq_true] at h
  intro safe
  exact replay_refutes (tr := tr) (.inr (.inr h.2)) ((safeC_iff_safe h.1.1.1.1).mp safe)

#print axioms dead_sound
#print axioms translated_sound


-- The quotation boundary is the same as RustSearchKernel. The proposed
-- production model is checked for lowering here, not proved to be Tr.accept.
section
open TypedTLA
deriving instance Lean.ToExpr for ArithMode
deriving instance Lean.ToExpr for BvArithOp
deriving instance Lean.ToExpr for BvBitOp
deriving instance Lean.ToExpr for TypedTLA.Expr
deriving instance Lean.ToExpr for Action
deriving instance Lean.ToExpr for Fair
deriving instance Lean.ToExpr for IntMode
deriving instance Lean.ToExpr for Cfg
deriving instance Lean.ToExpr for Model
end

structure Sample where
  graph : _root_.Surface.Graph
  model : String
  opts : List (String × String)
  prog : SpockIR.Program
  rows : List SpockIR.Val
  code : Nat
  count : Nat
  proposed : Model
  deriving Lean.ToExpr

def read (j : Json) : Except String Sample := do
  let g ← _root_.Surface.decodeGraph (← j.getObjVal? "graph")
  let m ← j.getObjValAs? String "model"
  let opts ← j.getObjValAs? (List (String × String)) "options"
  let p ← SpockIR.decodeProgram (← j.getObjVal? "program")
  let xs ← CertifiedRun.readRows p j "rows"
  let code ← j.getObjValAs? Nat "exit"
  let ⟨_,_⟩ ← checkedOk "plain" (_root_.Surface.Check.checkModel g m false)
  let ⟨st,_⟩ ← checkedOk "record" (Front.run g m)
  let ⟨t,_⟩ ← checkedOk "translation" (Tr.accept g m)
  unless (← Tr.deadlockOf st) == t.model.M.deadlock do throw "recorded policy"
  return ⟨g,m,opts,p,xs,code,← j.getObjValAs? Nat "distinct",t.model.M⟩

elab "sample%" key:str : term => do
  let raw ← IO.FS.readFile "cases.json"
  let j ← IO.ofExcept (Lean.Json.parse raw >>= (·.getObjVal? key.getString))
  return Lean.toExpr (← IO.ofExcept (read j))

/-- Diagnostic use of the actual model and row checkers, independent of
    the production packet schema. Never a substitute for RustSearch.align. -/
def test (sample : Sample) : Except String String := do
  let ⟨g,m,opts,p,xs,code,count,M⟩ := sample
  let invoke : _root_.Scope.Invocation := ⟨m,opts⟩
  unless strict m opts do throw "options"
  unless p.model.name == m && p.model.terminal.isNone do throw "model"
  let some ss := sourceRows p xs | throw "source rows"
  let back := coreRows p xs
  let tr := back.reverse
  let some b := _root_.Scope.admitted limits g invoke | throw "scope"
  unless b.mode == .engineLinked do throw "mode"
  let some core := Machine.produce g m | throw "F0029"
  unless b.deadlock.enabled && M.deadlock &&
      p.model.deadlock && core.model.deadlock do throw "policy"
  unless M.plain && Finite.ready core && SourceSem.Outcome.agrees g m b do throw "domain"
  let ⟨ir,_⟩ ← checkedOk "IR load" (SpockIR.Ctx.load p)
  unless Lowering.checkLowering ir M do throw "F0020"
  let accept := fun (claim : _root_.Scope.Claim SourceSem.Val) =>
    (_root_.Scope.Receipt.mk b claim).accepts limits g invoke (SourceSem.Outcome.evidence g m b)
  match code with
  | 0 =>
    unless xs.length == count && !xs.isEmpty && decide xs.Nodup do throw "cover shape"
    CertifiedRun.cover ir xs
    let tree := Tree.ofList (ordered back)
    unless tree.toList == ordered back && Finite.accepts core (.closure tree) do throw "tree"
    unless accept (.closure ss) do throw "source closure"
    return s!"closure {count}"
  | 11 =>
    unless dead ir xs do throw "IR deadlock"
    unless translated M tr do throw "translated deadlock"
    unless Finite.accepts core (.failure .deadlock tr) do throw "core deadlock"
    unless accept (.failure .deadlock .deadlock ss) do throw "source deadlock"
    return s!"deadlock {xs.length}"
  | 150 =>
    unless !dead ir xs && !translated M tr && !Finite.accepts core (.failure .deadlock tr) &&
      !accept (.failure .deadlock .deadlock ss) do throw "fault mistaken for deadlock"
    unless xs.getLast?.any (fun x => (ir.successors x).toOption.isNone) &&
      replayErr M tr && Finite.accepts core (.failure .stepFault tr) &&
      accept (.failure .stepFault (.fault none) ss) do throw "missing step fault"
    return "step fault"
  | _ => throw "unexpected exit"

def casesFrom (path : System.FilePath) : IO Unit := do
  let cases ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let mut failed := false
  for (key,expected) in [("safe","closure 4"),("dead","deadlock 3"),("fault","step fault"),
      ("sets","reject source rows"),("wrongGraph","reject policy"),("wrongIR","reject policy"),("disabled","reject policy")] do
    let row ← IO.ofExcept (cases.getObjVal? key)
    let actual := match read row >>= test with
      | .ok text => text
      | .error e => "reject " ++ e
    IO.println s!"{key}: {actual}"
    if actual != expected then failed := true
  if failed then throw (IO.userError "deadlock diagnostic mismatch")

def observed (s : Sample) (expected : String) : Bool :=
  (test s).toOption == some expected

end Deadlock
