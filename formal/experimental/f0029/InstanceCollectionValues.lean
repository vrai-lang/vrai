import InstanceCollectionTerms
import InstanceValues

/- A proposed layout is usable only after checking Front.lay at the
declared type. The proof runs the production trDest in any root context. -/
namespace F0029.Instance.Collection
open _root_.Surface Pipeline.Surface.Tr
open TypedTLA (Val EvalRes evalM)
open Schedule (Input Notes)
open Pipeline.Surface.Front (lay layDepth)
set_option maxHeartbeats 1600000
set_option Elab.async false

def shape : Check.Ty → Ty
  | .int => .int
  | .def_ _ => .atom
  | .set t => .set (shape t)
  | .map k v => .map (shape k) (shape v)
  | _ => .bool

structure Row (s : Check.St) (d : Nat) where
  input : Input
  layout : lay s layDepth input.type = some (shape input.type)
  code : Code (shape input.type)
  run : ∀ {cx : Cx}, cx.st = s → cx.unit = 0 → ∀ f Φ Γ,
    trDest (f+d+1) Φ Γ cx input.type (shape input.type) input.value = .ok (code Φ Γ)

structure Batch (s : Check.St) (d : Nat) (xs : List Input) where
  rows : List (Row s d)
  exact : rows.map Row.input = xs

variable {s : Check.St} {ws : Notes} {d : Nat} {i : Input} {xs : List Input}

def empty : Batch s d [] := ⟨[],rfl⟩

def append (a : View s ws) (layOK : lay s layDepth i.type = some (shape i.type))
    (outer : natDest i.type = .ok false) (inner : natNested i.type = false)
    (b : Built s d i.value (shape i.type)) (tail : Batch s d xs) : Batch s d (i :: xs) where
  rows := ⟨i,layOK,b.code,by
    intro cx same root f Φ Γ
    have plain : cx.wantAtRec cx.unit i.value.sp = none := by rw [root,(a.reads same _).2.2]
    rw [trDest,plain,inner,outer,b.run same root]
    rfl⟩ :: tail.rows
  exact := by rw [List.map_cons,tail.exact]

def eval (e : TypedTLA.Expr) := evalM machineCfg .empty (fun _ => none) e

def Row.expr (r : Row s d) := (r.code .empty (fun _ => none)).e

def success : EvalRes → Bool
  | .ok _ => true
  | .err => false

variable {g : Graph} {name : String} {w : Witness g name}

def Agrees (w : Witness g name) (s : Check.St) (d : Nat) (i : Input) : Prop :=
  lay s layDepth i.type = some (shape i.type) ∧
  ∃ v : Val, w.sourceValues.lookup i.key = some (.ok v) ∧ w.coreValues.lookup i.key = some (.ok v) ∧
    ∀ {cx : Cx}, cx.st = s → cx.unit = 0 → ∀ f,
      (trDest (f+d+1) .empty (fun _ => none) cx i.type (shape i.type) i.value).map
        (fun term => eval term.e) = .ok (.ok v)

theorem Batch.agrees (b : Batch s d xs)
    (safe : b.rows.all (fun r => success (eval r.expr)) = true)
    (values : b.rows.map (fun r => w.sourceValues.lookup r.input.key) =
      b.rows.map (fun r => some (eval r.expr))) : ∀ i ∈ xs, Agrees w s d i := by
  intro i hi
  rw [← b.exact] at hi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  have hit : w.sourceValues.lookup r.input.key = some (eval r.expr) :=
    List.map_inj_left.mp values r hr
  have ok : success (eval r.expr) = true := List.all_eq_true.mp safe r hr
  cases result : eval r.expr with
  | err => rw [result] at ok; contradiction
  | ok v =>
    rw [result] at hit
    refine ⟨r.layout,v,hit,by rw [w.values,hit],?_⟩
    intro cx same root f
    rw [r.run same root]
    exact congrArg Except.ok result

run_cmd Induction.audit ``append
run_cmd Induction.audit ``Batch.agrees
end F0029.Instance.Collection
