import InstanceScheduleData

namespace F0029.Instance.Schedule
open _root_.Surface Family.Decl
open Pipeline.Surface.Tr (Cx)
set_option maxHeartbeats 1600000
set_option Elab.async false

structure Clear (s : Check.St) : Prop where
  ty : s.tyAt = {}
  res : s.resAt = {}
  monoTy : s.monoTy = {}
  monoRes : s.monoRes = {}
  want : s.wantAt = {}
  monoWant : s.monoWant = {}

theorem Clear.read {s : Check.St} (a : Clear s) (ws : Notes) {cx : Cx}
    (same : cx.st = output s ws) (p : Span) :
    cx.tyAtRec 0 p = (types ws).lookup (slot p) ∧
    cx.resAtRec 0 p = (names ws).lookup (slot p) ∧ cx.wantAtRec 0 p = none := by
  have ty := recordedTypes a.ty ws (slot p)
  have res := recordedNames a.res ws (slot p)
  simp [Cx.tyAtRec,Cx.resAtRec,Cx.wantAtRec,same,output,putLog,a.monoTy,a.monoRes,
    a.want,a.monoWant,slot]
  exact ⟨ty,res⟩

def dropName (s : Check.St) (p : Span) := {s with resAt := s.resAt.erase (slot p)}

theorem loss {s t : Check.St} {p : Span} {r : Check.Res}
    (run : Check.defineConsts.run s = .ok ([],t)) (hit : t.resAt.get? (slot p) = some r) :
    Check.defineConsts.run s ≠ .ok ([],dropName t p) := by
  intro h
  have eq := congrArg (fun x => x.2.resAt.get? (slot p)) (Except.ok.inj (run.symm.trans h))
  have missing : t.resAt.get? (slot p) = none := eq.trans (by simp [dropName])
  rw [hit] at missing
  contradiction

run_cmd Induction.audit ``Clear.read
run_cmd Induction.audit ``loss
end F0029.Instance.Schedule
