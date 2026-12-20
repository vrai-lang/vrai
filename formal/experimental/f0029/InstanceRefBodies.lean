import InstanceRefCompare
import InstanceScheduleOutput

/- Execute the first real bodyLoop step. The production continuation sees
the old declarations and both the constant and comparison annotations. -/
namespace F0029.Instance.Ref
open _root_.Surface _root_.Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (Schema Header headerKey RecordScope checkBody leaveBody bodyLoop)
open Schedule (output Notes)
set_option maxHeartbeats 1600000
set_option Elab.async false

def parse : Block → Option Test
  | .mk [] (.mk (.binary op (.mk (.path ⟨[x],p⟩) l) (.mk (.path ⟨[y],q⟩) r)) sp) b =>
    some ⟨⟨x,p,l⟩,⟨y,q,r⟩,op,sp,b⟩
  | _ => none

variable {s : St} {ws : Notes} {a : Test} {k v : Ty} {ns : Family.Decl.Names}
  {id : Nat} {h : Header} {spec : Schema}

private theorem runBlock {env : Env} {l u : Log} {d : Nat}
    (checked : Save s ([]::env) l u d a.tail (some .bool) .bool) :
    (blockAt (d+1) a.syntaxTree (some .bool)).run (atEnv s env l) =
      .ok ({ty := .bool},atEnv s env u) := by
  unfold Save at checked
  rw [blockAt.eq_def]
  dsimp only [Test.syntaxTree]
  rw [scope_run,StateT.run_bind,List.forIn_nil,StateT.run_pure,pure_bind]
  erw [StateT.run_bind,checked]
  rfl

theorem inside (root : Root s) (empty : s.tyAt = {}) (ordinary : lawCopy h.1 h.2 = false)
    (kind : h.2.kind = .fn) (plain : (context ns id h).scopes = [[]])
    (body : h.2.body = a.syntaxTree) (ready : Ready s [[],[]] ws a (.map k v)) :
    (checkBody id h.2).run (enterBody ns id h (output s ws)) =
      .ok ((),enterBody ns id h (output s (a.after (.map k v) ws))) := by
  let active := enterBody ns id h s
  have here : Root active := ⟨root.cur,root.root,root.uses,root.record,root.mono,ordinary,root.dispatch⟩
  have input : Ready active [[],[]] ws a (.map k v) :=
    ⟨⟨ready.left.free,ready.left.hit,ready.left.type,ready.left.plain⟩,
     ⟨ready.right.free,ready.right.hit,ready.right.type,ready.right.plain⟩,
     ready.eq,ready.same,ready.lhs,ready.rhs,ready.outer⟩
  have checked := input.test here empty 99988
  unfold Save at checked
  have logs (xs : Notes) : Schedule.record active xs = Schedule.record s xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [Schedule.record,ih]; rfl
  rw [logs,logs] at checked
  have blockRun := runBlock (a := a) (s := active) (env := [[]]) (d := 99999) checked
  have eq (xs : Notes) : enterBody ns id h (output s xs) =
      atEnv active [[]] (Schedule.record s xs) := by
    rw [← plain]
    rfl
  rw [checkBody,kind,body,eq,eq]
  dsimp only
  erw [StateT.run_bind,blockRun]
  rfl

theorem advance (scope : RecordScope spec id (output s ws))
    (root : Root s) (empty : s.tyAt = {}) (outside : s.within = none)
    (valid : Methods.valid spec ns h = true) (args : argumentsOK h.2 = true)
    (sig : s.callables.get? (headerKey h) = some (Methods.callable ns id h.2))
    (ordinary : lawCopy h.1 h.2 = false) (kind : h.2.kind = .fn)
    (plain : (context ns id h).scopes = [[]]) (body : h.2.body = a.syntaxTree)
    (ready : Ready s [[],[]] ws a (.map k v)) (hs : List Header) :
    (Check.defineCallable h.1 none h.2).run (output s ws) =
      .ok ((),output s (a.after (.map k v) ws)) ∧
    (bodyLoop (h :: hs) []).run (output s ws) =
      (bodyLoop hs []).run (output s (a.after (.map k v) ws)) := by
  have done := inside root empty ordinary kind plain body ready
  constructor
  · rw [callable_body scope valid args sig,done]
    simp only [Except.map,leaveBody,enterBody,output,putLog,outside,root.synthetic]
  rw [body_cons scope valid args sig done]
  congr 1
  simp only [leaveBody,enterBody,output,putLog,root.cur,outside,root.synthetic]

run_cmd Induction.audit ``advance
end F0029.Instance.Ref
