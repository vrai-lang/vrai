import FamilyReaders
import FamilyLinks
import Pipeline.Surface.Tr.Accept

/- Production translation after the single-domain checker passes.
Keep the original behavior, including every failing subcomputation. -/
namespace F0029.Instance.Assembly
open _root_.Surface Pipeline.Surface.Tr
open Pipeline.Surface (typesName elabCfg)
open Family.Decl (linked key site)
set_option maxHeartbeats 600000
set_option Elab.async false

variable {h : Frame.Input} {st : Check.St}

def names (h : Frame.Input) := h.invs.map fun p => p.member.text

-- Look up every occurrence separately, including repeated requests.
theorem readNames (read : Family.Reads st h)
    (hit : ∀ p ∈ h.invs, refName st p.expr = .ok p.member.text) :
    (Family.requests st).mapM (refName st) = .ok (names h) := by
  rw [read.ordered]
  unfold names
  generalize h.invs = ps at *
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.mapM_cons,hit p (.head _),
      ih (fun q m => hit q (.tail _ m))]
    rfl

theorem actions (read : Family.Reads st h)
    (first : linked st h.init) (step : linked st h.next) (empty : st.effects = []) :
    ∃ a b, behaviorOf st = .ok ⟨0,h.init.owner.text,(a,0,key h.init),(b,0,key h.next)⟩ := by
  obtain ⟨i,a,f⟩ := first
  obtain ⟨n,b,g⟩ := step
  refine ⟨a,b,?_⟩
  have init := read.init
  have next := read.next
  simp only [setting,entriesOf,read.expanded,Except.toOption,Option.map,Option.getD] at init next
  unfold site at i n
  simp only [behaviorOf,read.expanded,init,next,read.initialPath,read.stepPath,
    Family.path,bind,Except.bind,i,n,f,g,pure,Except.pure,empty]
  rfl

/-- The remaining production computations. Every field in the result is
fixed once the layout and the typed bodies are known. -/
structure Terms where
  S : TypedTLA.Ty
  initial : Ta .empty (fun _ => none) S
  step : Ta .empty (Pipeline.Model.selfTy S) S
  generated : Option (Tm .empty (Pipeline.Model.selfTy S) .bool)
  user : List (Tm .empty (Pipeline.Model.selfTy S) .bool)

def bodies (st : Check.St) (h : Frame.Input) (a b : FnItem) : E Terms := do
  let (c,S) ← stateOf st
  let i ← stepActOf st S (a,0,key h.init) (fun _ => none) false
  let n ← stepActOf st S (b,0,key h.next) (Pipeline.Model.selfTy S) true
  let generated ← typeOkOf st c S 0
  let user ← (h.invs.map Frame.Ref.expr).mapM (statePred st S)
  return ⟨S,i,n,generated,user⟩

def Terms.model (v : Terms) (h : Frame.Input) : TModel :=
  ⟨{init := v.initial.a, next := v.step.a, deadlock := h.deadlock,
    invs := (v.generated.toList ++ v.user).map (·.e), cfg := elabCfg},v.S,{
    init := v.initial.ok
    next := v.step.ok
    invs := mem_map_e _
    fairness := by simp
    constraints := by simp
    stepConstraints := by simp
    stepProps := by simp
    terminal := by simp
    assumes := by simp }⟩

def finish (h : Frame.Input) (v : Terms) : TFull :=
  { model := v.model h, state := h.init.owner.text
    invNames := (v.generated.map fun _ => typesName).toList ++ names h
    stabs := [], props := [], propErrs := [], ignored := [], leads := []
    constraintNames := [], stepConstraintNames := [], stepPropNames := [], terminalName := none
    inductiveInv := some v.generated.toList }

structure Defaults (st : Check.St) : Prop where
  assumptions : setting st "assumptions" = none
  constraints : setting st "constraints" = none
  steps : setting st "step_constraints" = none
  props : setting st "step_properties" = none
  terminal : setting st "terminal" = none
  fair : setting st "fairness" = none
  temporal : setting st "properties" = none
  strengthening : setting st "inductive" = none
  rankings : setting st "rankings" = none
  ignored : ignoredOf st true [] = []

theorem defaults {d} (read : Family.Reads st h)
    (one : h.domains = [d]) (free : h.given = []) (closed : h.assumptions = .absent) :
    Defaults st := by
  have es : entriesOf st = h.entries := by rw [entriesOf,read.expanded]; rfl
  cases h with
  | mk ds bs i init n next a tail =>
    change ds = [d] at one
    change bs = [] at free
    change a = .absent at closed
    subst ds bs a
    constructor <;> simp only [setting,ignoredOf,es] <;> cases tail <;> rfl

variable {a b : FnItem}

private theorem sameModel {v w : TModel} (m : v.M = w.M) (s : v.S = w.S) : v = w := by
  cases v
  cases w
  cases m
  cases s
  rfl

theorem model (read : Family.Reads st h) (d : Defaults st)
    (bh : behaviorOf st = .ok ⟨0,h.init.owner.text,(a,0,key h.init),(b,0,key h.next)⟩) :
    trModel st = (bodies st h a b).map (·.model h) := by
  have inv := read.ordered
  unfold Family.requests at inv
  have fair (S : TypedTLA.Ty) : fairOf st S 0 = [] := by rw [fairOf,d.fair]
  simp only [trModel,read.stateful,Bool.false_eq_true,↓reduceIte,bh,inv,d.assumptions,d.constraints,
    d.steps,d.props,d.terminal,read.policy,bodies,Option.map_none,Option.getD_none,List.mapM_nil,
    bind,Except.bind,pure,Except.pure,Except.map]
  cases stateOf st with
  | error => rfl
  | ok cs =>
    obtain ⟨c,S⟩ := cs
    dsimp only
    cases stepActOf st S (a,0,key h.init) (fun _ => none) false with
    | error => rfl
    | ok init =>
      cases stepActOf st S (b,0,key h.next) (Pipeline.Model.selfTy S) true with
      | error => rfl
      | ok step =>
        cases typeOkOf st c S 0 with
        | error => rfl
        | ok g =>
          cases (h.invs.map Frame.Ref.expr).mapM (statePred st S) with
          | error => rfl
          | ok vs =>
            simp only [Option.mapM]
            apply congrArg Except.ok
            refine sameModel ?_ ?_
            case refine_2 => rfl
            dsimp only
            rw [fair]
            rfl

theorem layout {v} (hit : bodies st h a b = .ok v) :
    ∃ c, stateOf st = .ok (c,v.S) ∧ typeOkOf st c v.S 0 = .ok v.generated := by
  simp only [bodies,bind,Except.bind,pure,Except.pure] at hit
  repeat' first | contradiction | split at hit
  cases Except.ok.inj hit
  exact ⟨_,by assumption,by assumption⟩

theorem full (read : Family.Reads st h) (d : Defaults st)
    (bh : behaviorOf st = .ok ⟨0,h.init.owner.text,(a,0,key h.init),(b,0,key h.next)⟩)
    (keys : (Family.requests st).mapM (refName st) = .ok (names h)) :
    trFull st = (bodies st h a b).map (finish h) := by
  have metadata (S : TypedTLA.Ty) : propsOf st S = ([], []) := by rw [propsOf,d.temporal]; rfl
  have rank (S : TypedTLA.Ty) : trRankings st S = .ok [] := by rw [trRankings,d.rankings]; rfl
  unfold Family.requests at keys
  rw [trFull,model read d bh]
  cases eq : bodies st h a b with
  | error => rfl
  | ok v =>
    obtain ⟨c,stTy,gen⟩ := layout eq
    simp only [Except.map,bind,Except.bind,read.stateful,Bool.false_eq_true,↓reduceIte,
      bh,stTy,keys,d.fair,d.temporal,d.constraints,d.steps,d.props,d.terminal,d.strengthening]
    erw [gen,metadata,rank,d.ignored]
    simp only [Option.map_none,Option.getD_none,List.mapM_nil,Option.mapM,
      pure,Except.pure,Except.toOption,Option.map_some,List.append_nil]
    rfl

theorem accept_eq {g : Graph} {selector : String} {file : SourceFile}
    (entry : g.files.head? = some file)
    (front : Pipeline.Surface.Front.run g selector = .ok st) (empty : st.effects = []) :
    accept g selector = trFull st := by
  have clear : boundOf st = .ok [] := by rw [boundOf,empty]; rfl
  have discipline : disciplineOf st (SurfaceErase.file file.ast) selector = .ok () := by
    simp only [disciplineOf,clear,bind,Except.bind]
    rfl
  simp only [accept,entry,front,bind,Except.bind,discipline]
  cases trFull st <;> rfl

run_cmd Induction.audit ``model
run_cmd Induction.audit ``full
run_cmd Induction.audit ``accept_eq

private theorem atIndex {α β : Type} {f : α → E β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = .ok ys) : ys.length = xs.length ∧
    ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys with
  | nil =>
    change Except.ok [] = _ at ok
    cases Except.ok.inj ok
    simp
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Except.bind,pure,Except.pure] at ok
    repeat' first | contradiction | split at ok
    cases Except.ok.inj ok
    obtain ⟨len,atI⟩ := ih (by assumption)
    refine ⟨by simp [len],?_⟩
    rintro (_ | i) item hit
    · cases Option.some.inj hit
      exact ⟨_,rfl,by assumption⟩
    · exact atI i item hit

/-- A generated test shifts both lists by the same amount. At each
remaining slot the function is the one translated at this occurrence. -/
theorem positions {v} (hit : bodies st h a b = .ok v) :
    (finish h v).model.M.invs.length = v.generated.toList.length + h.invs.length ∧
    ∀ (i : Nat) r, h.invs[i]? = some r → ∃ t,
      statePred st v.S r.expr = .ok t ∧
      (finish h v).model.M.invs[v.generated.toList.length + i]? = some t.e ∧
      (finish h v).invNames[v.generated.toList.length + i]? = some r.member.text := by
  have users : (h.invs.map Frame.Ref.expr).mapM (statePred st v.S) = .ok v.user := by
    simp only [bodies,bind,Except.bind,pure,Except.pure] at hit
    repeat' first | contradiction | split at hit
    cases Except.ok.inj hit
    assumption
  obtain ⟨len,atI⟩ := atIndex users
  simp only [List.length_map] at len
  refine ⟨by simp [finish,Terms.model,len],?_⟩
  intro i r slot
  obtain ⟨t,atT,eq⟩ := atI i r.expr (by simp [slot])
  refine ⟨t,eq,?_,?_⟩
  · simp [finish,Terms.model,List.getElem?_append_right,atT]
  · cases q : v.generated <;> simp [finish,names,q,Nat.add_comm 1 i,slot]

run_cmd Induction.audit ``positions

end F0029.Instance.Assembly
