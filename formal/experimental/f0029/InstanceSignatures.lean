import InstanceColumns
import FamilyMethods

/- Production parameter reads with the temporary receiver in scope.
An ordinary function may return any column type. Formulas retain their
declaration and source unit. -/
namespace F0029.Instance.Calls
open _root_.Surface _root_.Surface.Check
open Family.Decl (Names)
open Pipeline.Surface.Tr.Fragment (Schema Header headerKey formulaResult SimpleItem)
set_option maxHeartbeats 1500000

def simple (s : Schema) : Item → Bool
  | .const _ | .spec _ => true
  | i => Family.Decl.Methods.simple s i

theorem single {s i} (ok : simple s i = true) : SimpleItem s i := by
  cases i <;> simp [simple, Family.Decl.Methods.simple, SimpleItem] at *
  · exact ok
  · exact ⟨ok.1.1.1.1.1,ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,ok.1.2⟩

def returnsState (id : Nat) : Ty → Bool
  | .def_ j => j == id
  | _ => false

theorem stateType {id t} (ok : returnsState id t = true) : t = .def_ id := by
  cases t <;> simp [returnsState] at * <;> assumption

def param (ns : Names) : Param → Option Ty
  | .mk _ te _ => Columns.read ns 8 te

def read (s : Schema) (ns : Names) (id : Nat) (h : Header) : Option Check.Callable :=
  let f := h.2
  if f.typeParams.isEmpty && (match h.1 with
    | some o => o.text == s.state
    | none => f.selfParam.isNone) then
    match formulaResult f.ret with
    | some fair =>
      if f.kind == .action || f.selfParam.isSome || !f.params.isEmpty then none
      else some (.formula f fair 0)
    | none => do
      let args ← f.params.mapM (param ns)
      let ret ← Columns.read ns 8 f.ret
      let ps := (if f.selfParam.isSome then [Ty.def_ id] else []) ++ args
      match f.kind with
      | .fn => return .fn ps ret
      | .action => if returnsState id ret then return .action ps ret else none
  else none

def put (st : St) (h : Header) (c : Check.Callable) : St :=
  {st with fnDefs := st.fnDefs.insert (headerKey h) (h.2,0)
           callables := st.callables.insert (headerKey h) c}

def install (s : Schema) (ns : Names) (id : Nat) (st : St) (h : Header) :=
  match read s ns id h with
  | some c => put st h c
  | none => st

theorem withColumn {ns st te t} (a : Family.Decl.Scope ns st) (o : Option Ty)
    (ok : Columns.read ns 8 te = some t) :
    (withSelfTy o (Check.ty te)).run st = .ok (t,st) := by
  let inner := {st with selfTy? := o}
  have run : (Check.ty te).run inner = .ok (t,inner) := by
    -- Match the fuel before Lean attempts to reduce the recursive checker.
    rw [Check.ty,show checkDepth = 99989 + 8 + 3 from rfl]
    exact Columns.checked (s := inner) ⟨⟨a.cur,a.root,a.subs,a.structs,a.types⟩,a.names⟩ 99989 ok
  have caught (k : Check.Diag → Check.M Check.Ty) :
      (tryCatch (Check.ty te) k).run inner = pure (t,inner) := by
    change tryCatch ((Check.ty te).run inner) (fun d => (k d).run inner) = _
    rw [run]
    rfl
  simp only [withSelfTy, StateT.run_bind, StateT.run_get, StateT.run_modify,
    StateT.run_pure, pure_bind]
  rw [caught]
  rfl

theorem arguments {ns st ps ts} (a : Family.Decl.Scope ns st) (o : Option Ty)
    (ok : List.mapM (param ns) ps = some ts) (out : List Ty) :
    (forIn ps out (fun (.mk _ pt _) types => do
      return .yield (types ++ [← withSelfTy o (ty pt)]) :
      Param → List Ty → Check.M (ForInStep (List Ty)))).run st = .ok (out ++ ts,st) := by
  induction ps generalizing ts out with
  | nil => cases ok; simp; rfl
  | cons p ps ih =>
    rw [List.mapM_cons] at ok
    cases h : param ns p <;> simp [h] at ok
    rename_i t
    cases tail : ps.mapM (param ns) <;> simp [tail] at ok
    subst ts
    cases p
    rw [List.forIn_cons, StateT.run_bind]
    dsimp only
    rw [StateT.run_bind, withColumn a o h]
    have more := ih tail (out ++ [t])
    rw [List.append_assoc,List.singleton_append] at more
    exact more

end F0029.Instance.Calls
