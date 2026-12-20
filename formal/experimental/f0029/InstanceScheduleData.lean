import InstanceScheduleNotes

namespace F0029.Instance.Schedule
open _root_.Surface _root_.Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (run_root)
set_option maxHeartbeats 1800000
set_option Elab.async false

structure Input where
  key : String
  value : Expr
  type : Ty

-- Quote only the proposed inputs. The equalities below check them
-- against both tables and the declaration order inside the kernel.
def inputs (rs : List Constants.Row) (ts : Types) : List Input :=
  rs.filterMap fun (k,d) => do
    unless d.fromModel && d.valueUnit == 0 do none
    return ⟨k,← d.value,← ts.reverse.lookup k⟩

structure Table (s : St) (gs : List Group) (rs : List Constants.Row) (ts : Types) : Prop
    extends Ready s gs rs where
  entries : ∀ k, s.constTys.get? k = ts.reverse.lookup k

def query (rs : List Constants.Row) (ts : Types) (i : Input) : Option (Expr × Ty) := do
  let d ← rs.reverse.lookup i.key
  unless d.fromModel && d.valueUnit == 0 do none
  return (← d.value,← ts.reverse.lookup i.key)

def listed (rs : List Constants.Row) (ts : Types) (xs : List Input) :=
  xs.map (query rs ts) = xs.map fun i => some (i.value,i.type)

variable {s : St} {gs : List Group} {rs : List Constants.Row} {ts : Types}
  {xs : List Input} {ws : Notes} {i : Input}

def output (s : St) (ws : Notes) := putLog s (record s ws)

theorem read (a : Table s gs rs ts) (hit : query rs ts i = some (i.value,i.type))
    (v : Value s ws checkDepth i.value i.type) :
    readValue i.key (output s ws) (output s v.after) := by
  unfold query at hit
  cases lookup : rs.reverse.lookup i.key <;> simp [lookup] at hit
  rename_i d
  have found := bang ((a.lookup i.key).trans lookup)
  by_cases given : d.fromModel && d.valueUnit == 0
  · obtain ⟨src,unit⟩ := Bool.and_eq_true_iff.mp given
    have origin := eq_of_beq unit
    simp [src,origin] at hit
    cases value : d.value <;> simp [value] at hit
    cases type : ts.reverse.lookup i.key <;> simp [type] at hit
    obtain ⟨rfl,rfl⟩ := hit
    have actual := bang ((a.entries i.key).trans type)
    unfold readValue
    dsimp only
    change ∃ e, (s.consts.get! i.key).value = some e ∧ _
    rw [found]
    refine ⟨_,value,?_⟩
    have exactTy : (output s ws).constTys.get! i.key = i.type := actual
    have source : (output s ws).consts.get! i.key = d := found
    simp only [source,exactTy,src,origin]
    refine run_root _ _ _ _ a.root.cur a.root.cur ?_
    have success (handler : Check.Diag → Check.M V) :
        (tryCatch (expr i.value (some i.type)) handler).run (startAt s ws) =
          pure (v.result,startAt s v.after) := by
      change tryCatch ((exprAt checkDepth i.value (some i.type)).run (startAt s ws))
        (fun error => (handler error).run (startAt s ws)) = _
      rw [v.run]
      rfl
    simp only [withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind]
    unfold startAt at success
    erw [success]
    rfl
  · cases src : d.fromModel <;> simp [src] at given hit
    simp [given] at hit

structure Checked (s : St) (gs : List Group) (rs : List Constants.Row) (ts : Types)
    (ws : Notes) (xs : List Input) where
  after : Notes
  run : listed rs ts xs →
    Walk readValue (xs.map Input.key) (output s ws) (output s after)

def nil : Checked s gs rs ts ws [] := ⟨ws,fun _ => .nil _⟩

def cons (a : Table s gs rs ts) (v : Value s ws checkDepth i.value i.type)
    (tail : Checked s gs rs ts v.after xs) : Checked s gs rs ts ws (i::xs) where
  after := tail.after
  run := by
    intro ok
    obtain ⟨one,more⟩ := List.cons.inj ok
    exact .cons (read a one v) (tail.run more)

run_cmd Induction.audit ``cons
end F0029.Instance.Schedule
