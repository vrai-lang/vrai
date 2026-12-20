import InstanceLiteral
import ModelLoad

namespace F0029.Instance
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr (trDest)
set_option maxHeartbeats 1600000
set_option Elab.async false

variable {g : Graph} {name : String}

def Witness.sourceValues : Witness g name → List (String × TypedTLA.EvalRes)
  | .ordinary x => x.source.constants
  | .constrained x => x.source.base.constants

def Witness.coreValues : Witness g name → List (String × TypedTLA.EvalRes)
  | .ordinary x => x.constants
  | .constrained x => x.base.constants

theorem Witness.values (w : Witness g name) : w.coreValues = w.sourceValues := by
  cases w with
  | ordinary x => exact Machine.constantValues x.proof.constants
  | constrained x => exact Machine.constantValues x.baseProof.constants

namespace Literal

structure Entry where
  key : String
  decl : ConstDef
  n : Int
  pos : Span

def read (row : Constants.Row) : Option Entry := do
  let (k,d) := row
  if d.unit != 0 || d.valueUnit != 0 then none else
  match d.item.ty, d.value with
  | .mk (.path ⟨[⟨"Int",_⟩],_⟩ []) _, some (.mk (.int n) p) => some ⟨k,d,n,p⟩
  | _, _ => none

def slots (rs : List Constants.Row) := rs.filterMap read

def state (g : Graph) (f : SourceFile) (m : ModelItem) (us : Array SrcUnit)
    (b : Names.Book) (rs : List Constants.Row) :=
  Constants.view (b.view (start g f m us)) rs

/-- Each literal is checked separately with the actual declared constants.
These are the two subcomputations of defineConsts. The complete interleaving
of reads and writes, and the intervening passes, remain separate goals. -/
structure Agrees (w : Witness g name) (s : St) (v : Entry) : Prop where
  lookup : s.consts.get? v.key = some v.decl
  units : v.decl.unit = 0 ∧ v.decl.valueUnit = 0
  input : v.decl.value = some (.mk (.int v.n) v.pos)
  type : (constTy v.key v.decl.item.name.span).run s = .ok (.int,typed s v.key)
  body : (inUnit v.decl.valueUnit (withBody (freshBody (.const v.decl.fromModel))
    (expr (.mk (.int v.n) v.pos) (some .int)))).run (typed s v.key) =
      .ok ({ty := .int,lit := some v.n}, recorded (typed s v.key) v.pos)
  sites : (context s v.key v.pos).tyAtRec 0 v.pos = some .int ∧
    (context s v.key v.pos).wantAtRec 0 v.pos = none
  eval : ∀ fuel, (trDest (fuel+3) .empty (fun _ => none) (context s v.key v.pos)
    .int .int (.mk (.int v.n) v.pos)).map
      (fun t => TypedTLA.evalM machineCfg .empty (fun _ => none) t.e) = .ok (Raw.literal v.n)
  source : w.sourceValues.lookup v.key = some (Raw.literal v.n)
  core : w.coreValues.lookup v.key = some (Raw.literal v.n)

variable {w : Witness g name} {f : SourceFile} {m : ModelItem}
  {us : Array SrcUnit} {b : Names.Book} {rs : List Constants.Row}

/-- Evaluate a supplied Int in the actual checking state. Prior declarations
may already have recorded other spans. Check this occurrence explicitly. -/
theorem agreeAt {s : St} {v : Entry} (hv : v ∈ slots rs) (fresh : Fresh s v.key v.pos)
    (hit : s.consts.get? v.key = some v.decl)
    (source : w.sourceValues.lookup v.key = some (Raw.literal v.n)) : Agrees w s v := by
  have core := (congrArg (fun t => t.lookup v.key) w.values).trans source
  obtain ⟨⟨k,d⟩,_,readOk⟩ := List.mem_filterMap.mp hv
  unfold read at readOk
  dsimp only at readOk
  split at readOk <;> try contradiction
  rename_i both
  simp at both
  split at readOk <;> try contradiction
  rename_i i r t n p ht he
  cases Option.some.inj readOk
  exact ⟨hit,both,he,declared fresh hit both.1 ht,
    by rw [both.2]; exact value fresh _ _,sites fresh,evaluate fresh _,source,core⟩

theorem agree (bound : Constants.Bound w f m us b rs) (root : us[0]!.pre = "")
    (lookups : (slots rs).map (fun v => rs.reverse.lookup v.key) =
      (slots rs).map (fun v => some v.decl))
    (values : (slots rs).map (fun v => w.sourceValues.lookup v.key) =
      (slots rs).map (fun v => some (Raw.literal v.n))) :
    ∀ v ∈ slots rs, Agrees w (state g f m us b rs) v := by
  intro v hv
  let s := state g f m us b rs
  have fresh : Fresh s v.key v.pos := by
    refine ⟨rfl,root,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
    all_goals simp [s,state,Constants.view,Names.Book.view,start,Family.start]
  have hit : s.consts.get? v.key = some v.decl :=
    (bound.exact v.key).trans (List.map_inj_left.mp lookups v hv)
  have source : w.sourceValues.lookup v.key = some (Raw.literal v.n) :=
    List.map_inj_left.mp values v hv
  exact agreeAt hv fresh hit source

run_cmd Induction.audit ``agree
end Literal
end F0029.Instance
