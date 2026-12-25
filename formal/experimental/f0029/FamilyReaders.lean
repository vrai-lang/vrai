import Pipeline.Surface.Tr.Model
import ParametricGenerator
import FamilyResolution

/- G4. The entry selected by the production checker before declaration
checking, and the translator's request readers on that resolved model.
No success of type checking, table lookup or translation is assumed. -/
namespace F0029.Family
open _root_.Surface
open Pipeline.Surface

def requests (st : Check.St) : List Expr :=
  ((Tr.setting st "invariants").map Tr.listOf).getD []

def path (r : Frame.Ref) : Path := ⟨[r.owner,r.member],r.pathSpan⟩

structure Reads (st : Check.St) (h : Frame.Input) : Prop where
  expanded : Tr.entriesIn st = .ok (h.entries, 0)
  stateful : Tr.stateless st = false
  init : Tr.setting st "init" = some h.init.expr
  next : Tr.setting st "next" = some h.next.expr
  initialPath : Tr.refPath h.init.expr = .ok (path h.init)
  stepPath : Tr.refPath h.next.expr = .ok (path h.next)
  ordered : requests st = h.invs.map Frame.Ref.expr
  policy : Tr.deadlockOf st = .ok h.deadlock

theorem Reads.occurrence {st h} (read : Reads st h) (i : Nat) :
    (requests st)[i]? = h.invs[i]?.map Frame.Ref.expr ∧
    (requests st)[i]?.map Tr.refPath = h.invs[i]?.map (fun r => .ok (path r)) := by
  rw [read.ordered, List.getElem?_map]
  cases h.invs[i]? <;> exact ⟨rfl,rfl⟩

-- On success, the translator must have looked up exactly these two
-- occurrences. Correctness of the checker's resolution tables is separate.
def actionAt (st : Check.St) (r : Frame.Ref) (a : Tr.ResolvedFn) : Prop :=
  st.resAt.get? (0,r.pathSpan.lo,r.pathSpan.hi) = some (.fn a.2.2) ∧
    st.fnDefs.get? a.2.2 = some (a.1,a.2.1)

theorem Reads.behavior {st h b} (read : Reads st h)
    (ok : Tr.behaviorOf st = .ok b) :
    b.unit = 0 ∧ actionAt st h.init b.init ∧ actionAt st h.next b.next := by
  have i := read.init
  have n := read.next
  simp only [Tr.setting, Tr.entriesOf, read.expanded, Except.toOption, Option.map,
    Option.getD] at i n
  unfold Tr.behaviorOf at ok
  simp only [read.expanded, bind, Except.bind, i, n, read.initialPath, read.stepPath,
    path, pure, Except.pure] at ok
  simp only [Frame.Ref.expr] at ok
  repeat' first | contradiction | split at ok
  all_goals
    cases Except.ok.inj ok
    rename_i _ _ init _ _ _ next
    refine ⟨rfl,?_,?_⟩
    · split at init <;> try contradiction
      split at init <;> try contradiction
      cases Except.ok.inj init
      exact ⟨by assumption,by assumption⟩
    · split at next <;> try contradiction
      split at next <;> try contradiction
      cases Except.ok.inj next
      exact ⟨by assumption,by assumption⟩

-- The production reader expands specs and searches from the right.
-- A single-domain frame admits neither a spec nor duplicate setting keys.
theorem readFrame (st : Check.St) (h : Frame.Input) (d : Frame.Domain)
    (one : h.domains = [d]) (free : h.given = []) (closed : h.assumptions = .absent)
    (entries : st.model.entries = h.entries) : Reads st h := by
  have reset : st = {st with model := {st.model with entries := h.entries}} := by
    rw [← entries]
  rw [reset]
  cases h with
  | mk ds bs initSlot init stepSlot step assumptions tail =>
    change ds = [d] at one
    change bs = [] at free
    change assumptions = .absent at closed
    subst ds bs assumptions
    cases tail <;> constructor <;> rfl

def start (g : Graph) (f : SourceFile) (m : ModelItem) : Check.St :=
  { units := #[⟨f.ast,g.entry,"",none,[]⟩], record := true,
    model := ⟨m.name,m.span,m.entries⟩ }

-- This is the continuation of checkModelInfo for a plain single-file
-- selector. The checker may still refuse in any of its passes.
def finish (s : Check.St) : Except Check.Diag (Check.ModelInfo × Check.St) := do
  let (info, st) ← (Check.run false).run s
  return (info, {st with effects := []})

structure Plain (g : Graph) (name : String) (f : SourceFile) (m : ModelItem) : Prop where
  unique : ((Effects.models f.ast).map (·.name.text)).Nodup
  pureFile : Pure.read f.ast = .ok f.ast
  bound : Effects.resolve f.ast (some name) = .ok f.ast
  plain : Effects.resolvePlain f.ast name [] = .ok (f.ast, [])
  slots : (m.entries.map Check.modelKey).Nodup
  units : Check.mkUnits f.ast g = .ok (start g f m).units
  noHandlers : Effects.bindings ((Effects.lift f.ast).getD f.ast) (some name) = []

theorem Plain.checker {g name f m} (p : Plain g name f m) (files : g.files = [f])
    (selector : (Effects.models f.ast).any (·.name.text == name) = true)
    (resolved : Check.resolveModel f.ast name = .ok (start g f m).model) :
    Check.checkModelInfo g name true false = finish (start g f m) := by
  unfold Check.checkModelInfo
  simp only [files, List.head?_cons, p.pureFile, Except.mapError, Except.bind, bind]
  -- A literal model wins even if its spelling would parse as a selector.
  rcases name.splitOn "[" with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
    simp only [selector, ↓reduceIte, p.bound, p.plain, resolved, p.units,
      p.noHandlers] <;> rfl

def Ready (g : Graph) (name : String) : Prop :=
  match g.files with
  | [f] => match Frame.named f.ast.items name with
    | [m] => Plain g name f m
    | _ => False
  | _ => False

structure Agreement (g : Graph) (name family : String) (n : Nat) (h : Frame.Input) : Prop where
  selected : Frame.selectInput g name = some h
  positive : 0 < n
  labels : h.labels.length = n
  distinct : Machine.distinct (h.labels.map Ident.text) = true
  fresh : ∀ x ∈ h.labels, x.text ∉ Induction.Parametric.declarationsIn g
  production : ∃ f m, g.files = [f] ∧ f.path = g.entry ∧
    Frame.named f.ast.items name = [m] ∧ m.base = none ∧ m.name.text = name ∧
    Check.resolveModel f.ast name = .ok (start g f m).model ∧
    Check.checkModelInfo g name true false = finish (start g f m) ∧
    (start g f m).model.entries = h.entries ∧
    (∃ (a : Ident) (span : Span), a.text = family ∧ h.domains = [⟨a,h.labels,span⟩] ∧
      (start g f m).model.entries.head? = some (.atoms a h.labels span)) ∧
    ∀ st : Check.St, st.model = (start g f m).model → Reads st h

theorem named_head (items : List Item) (name : String) :
    (Effects.models ⟨items⟩).find? (·.name.text == name) = (Frame.named items name).head? := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    unfold Effects.models Frame.named at *
    cases x <;> simp only [List.filterMap_cons, List.find?_cons, ih] <;> try rfl
    split <;> simp_all

theorem agree {g name family n} (sel : Frame.Selected g name) (ready : Ready g name)
    (single : g.files.length = 1) (d : Frame.Domain)
    (one : sel.header.domains = [d]) (carrier : d.name.text = family)
    (free : sel.header.given = []) (closed : sel.header.assumptions = .absent)
    (pos : 0 < n) (size : d.labels.length = n)
    (names : Machine.distinct (d.labels.map Ident.text) = true)
    (fresh : ∀ x ∈ d.labels, x.text ∉ Induction.Parametric.declarationsIn g) :
    Agreement g name family n sel.header := by
  obtain ⟨f,m,files,entry,named,base,entries⟩ := sel.single single
  simp only [Ready, files, named] at ready
  have found : (Effects.models f.ast).find? (·.name.text == name) = some m :=
    (named_head f.ast.items name).trans (by rw [named]; rfl)
  have hit := List.find?_some found
  have same : m.name.text = name := beq_iff_eq.mp hit
  have selector : (Effects.models f.ast).any (·.name.text == name) = true :=
    List.any_eq_true.mpr ⟨m,List.mem_of_find?_eq_some found,hit⟩
  have resolved := resolve ready.unique found base ready.slots
  have labels : sel.header.labels = d.labels := by simp [Frame.Input.labels, one]
  refine ⟨sel.origin,pos,labels.symm ▸ size,?_,?_,f,m,files,entry,named,base,same,
    resolved,ready.checker files selector resolved,entries,?_,?_⟩
  · rwa [labels]
  · rwa [labels]
  · refine ⟨d.name,d.span,carrier,?_,?_⟩
    · rw [labels,one]
    · change m.entries.head? = _
      rw [entries,Frame.Input.entries,one,labels]
      rfl
  · intro st model
    exact readFrame st sel.header d one free closed (by rw [model]; exact entries)

-- The installed claim uses production paths in their original order.
def key? (e : Expr) : Option (String × String) := do
  let p ← (Tr.refPath e).toOption
  let [owner,member] := p.segments | none
  return (owner.text,member.text)

def keys (g : Graph) (name : String) : Option (List (String × String)) := do
  let f ← g.files.head?
  let model ← (Check.resolveModel f.ast name).toOption
  let es := ((Tr.settingIn model.entries "invariants").map Tr.listOf).getD []
  es.mapM key?

theorem keys_map (rs : List Frame.Ref) :
    (rs.map Frame.Ref.expr).mapM key? = some (rs.map Frame.Ref.key) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,List.mapM_cons,ih]
    rfl

theorem Agreement.keys_eq {g name family n h} (a : Agreement g name family n h) :
    keys g name = some (h.invs.map Frame.Ref.key) := by
  obtain ⟨f,m,files,_,_,_,_,resolved,_,entries,_,read⟩ := a.production
  have r := read (start g f m) rfl
  have refs := r.ordered
  simp only [requests, Tr.setting, Tr.entriesOf, r.expanded, Except.toOption,
    Option.map, Option.getD] at refs
  unfold keys
  simp only [files,List.head?_cons,bind,Option.bind,resolved,
    Except.toOption,entries,Option.map,Option.getD,refs,keys_map]

-- Both the probe and the reporting phase compare against the production
-- list. A permutation or a replacement at even one position suffices to fail.
def matchesKeys (g : Graph) (name : String) (claimed : List (String × String)) : Bool :=
  keys g name == some claimed

theorem Agreement.matches_iff {g name family n h} (a : Agreement g name family n h)
    (claimed : List (String × String)) :
    matchesKeys g name claimed = true ↔ h.invs.map Frame.Ref.key = claimed := by
  simp [matchesKeys, a.keys_eq]

run_cmd Induction.audit ``Agreement.matches_iff
run_cmd Induction.audit ``Reads.behavior
run_cmd Induction.audit ``Reads.occurrence
run_cmd Induction.audit ``Agreement.keys_eq
run_cmd Induction.audit ``agree
end F0029.Family
