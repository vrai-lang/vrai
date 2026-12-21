import ModelCheck
import ScopeInventory

/- Experimental #586. A local spec owns the two action references. The
   selected model still owns every request, domain and policy occurrence.
   No source graph is rewritten and this reader does not establish Scope.Bound. -/

namespace F0029.NamedFrame
open Surface

structure Written where
  domains : List Frame.Domain
  target : Ident
  path : Span
  site : Span
  tail : Frame.Tail

def Written.entries (w : Written) : List ModelEntry :=
  w.domains.map Frame.Domain.entry ++
    .spec ⟨[w.target], w.path⟩ w.site :: w.tail.entries

def readModel (es : List ModelEntry) : Option Written := do
  let (ds, .spec ⟨[name], path⟩ site :: rest) := Frame.domains es | none
  let tail ← (Frame.readTail ds.length rest).toOption
  return ⟨ds, name, path, site, tail⟩

theorem readModel_exact (h : readModel es = some w) : es = w.entries := by
  have eq := Frame.domains_exact es
  unfold readModel at h
  split at h <;> try contradiction
  rename_i ds name path site rest hd
  rw [hd] at eq
  obtain ⟨tail,ht,h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  have hr : rest = tail.entries := by
    apply (Frame.tail_iff ds.length).mp
    cases e : Frame.readTail ds.length rest <;> simp [e, Except.toOption] at ht
    rw [ht]
  exact eq.trans (by simp [Written.entries, hr])

structure Actions where
  initial : Frame.Slot
  init : Frame.Ref
  step : Frame.Slot
  next : Frame.Ref

def Actions.entries (a : Actions) : List ModelEntry :=
  [a.initial.entry "init" a.init.expr, a.step.entry "next" a.next.expr]

def readSpec : List ModelEntry → Option Actions
  | [.set i x p, .set n y q] => do
    guard (i.text == "init" && n.text == "next")
    return ⟨⟨i.span,p⟩, ← Frame.ref? x, ⟨n.span,q⟩, ← Frame.ref? y⟩
  | _ => none

theorem readSpec_exact (h : readSpec es = some a) : es = a.entries := by
  unfold readSpec at h
  split at h <;> try contradiction
  obtain ⟨_,keys,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hi,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,hn,h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  simp [guard] at keys
  rw [Frame.ref_iff.mp hi, Frame.ref_iff.mp hn]
  simp [Actions.entries, Frame.Slot.entry, ← keys.1, ← keys.2]

def specs (items : List Item) (name : String) : List SpecItem :=
  items.filterMap fun
    | .spec s => if s.name.text = name then some s else none
    | _ => none

structure Selected (g : Graph) (name : String) where
  file : SourceFile
  model : ModelItem
  spec : SpecItem
  written : Written
  actions : Actions
  units : g.files = [file]
  entry : file.path = g.entry
  uniqueModel : Frame.named file.ast.items name = [model]
  localModel : model.base = none
  modelOrigin : model.entries = written.entries
  uniqueSpec : specs file.ast.items written.target.text = [spec]
  specOrigin : spec.entries = actions.entries

private def singleton (xs : List α) (reason : String) : Except String {x // xs = [x]} :=
  match xs with
  | [x] => .ok ⟨x,rfl⟩
  | _ => .error reason

private def found (x : Option α) (reason : String) : Except String {a // x = some a} :=
  match x with
  | some a => .ok ⟨a,rfl⟩
  | none => .error reason

def select (g : Graph) (name : String) : Except String (Selected g name) := do
  let ⟨f,hf⟩ ← singleton g.files "expected one source file"
  if hp : f.path = g.entry then
    let ⟨m,hm⟩ ← singleton (Frame.named f.ast.items name) "missing or ambiguous model"
    if hb : m.base = none then
      let ⟨w,hw⟩ ← found (readModel m.entries) "unsupported model entries"
      let ⟨s,hs⟩ ← singleton (specs f.ast.items w.target.text) "missing or ambiguous spec"
      let ⟨a,ha⟩ ← found (readSpec s.entries) "unsupported spec entries"
      return ⟨f,m,s,w,a,hf,hp,hm,hb,readModel_exact hw,hs,readSpec_exact ha⟩
    else throw "inherited model"
  else throw "wrong entry"

/-- Link the use in the model to the declaration in this very file. -/
theorem Selected.target (s : Selected g name) :
    Item.spec s.spec ∈ s.file.ast.items ∧ s.spec.name.text = s.written.target.text := by
  have hm : s.spec ∈ specs s.file.ast.items s.written.target.text := by
    rw [s.uniqueSpec]
    exact List.mem_singleton_self _
  obtain ⟨item, hi, h⟩ := List.mem_filterMap.mp hm
  cases item <;> simp at h
  obtain ⟨equal,rfl⟩ := h
  exact ⟨hi,equal⟩

def Selected.input (s : Selected g name) : Frame.Input :=
  ⟨s.written.domains, [], s.actions.initial, s.actions.init,
   s.actions.step, s.actions.next, .absent, s.written.tail⟩

/-- The original list index counts one spec use, never two implicit settings. -/
def Selected.requestEntry (s : Selected g name) := s.written.domains.length + 1

/-- Read the original written occurrences, including duplicates, directly
    from the scope inventory. The spec reference occupies exactly one entry. -/
theorem Selected.occurrences (s : Selected g name) (depth : Nat) :
    (Scope.inventory depth s.file.ast.items s.model).invariants =
    Scope.elemsOf .invariants s.requestEntry (s.input.invs.map Frame.Ref.expr) := by
  let collect := fun (j : Nat) (es : List ModelEntry) =>
    ((Scope.indexed j es).map Scope.inventoryEntry).flatMap fun e => match e with
      | .requests r => if r.list = .invariants then r.elems else []
      | _ => []
  have skip (ds : List Frame.Domain) (j : Nat) (es : List ModelEntry) :
      collect j (ds.map Frame.Domain.entry ++ es) = collect (j + ds.length) es := by
    induction ds generalizing j with
    | nil => simp
    | cons d ds ih =>
      change collect (j+1) (ds.map Frame.Domain.entry ++ es) = _
      rw [ih, List.length_cons, Nat.add_right_comm j 1, Nat.add_assoc]
  change collect 0 s.model.entries = _
  rw [s.modelOrigin, Written.entries, skip, Nat.zero_add]
  change collect s.requestEntry s.written.tail.entries = _
  unfold Selected.input Frame.Input.invs
  cases s.written.tail with
  | plain => rfl
  | named _ rs _ | explicit _ rs _ _ _ _ =>
    exact List.append_nil (Scope.elemsOf .invariants s.requestEntry (rs.map Frame.Ref.expr))

structure Resolved (g : Graph) (name : String) where
  selection : Selected g name
  program : Machine.Program
  checks : List Machine.Term
  actions : Machine.resolveInline selection.file.ast.items selection.input = .ok program
  origins : program.requests selection.input.invs = some checks

def resolve (g : Graph) (name : String) : Except String (Resolved g name) := do
  let s ← select g name
  match hp : Machine.resolveInline s.file.ast.items s.input with
  | .error e => throw (reprStr e)
  | .ok p =>
    let ⟨es,he⟩ ← found (p.requests s.input.invs) "unknown predicate"
    return ⟨s,p,es,hp,he⟩

theorem Resolved.position (r : Resolved g name) (i : Nat) :
    r.checks[i]? = r.selection.input.invs[i]?.bind r.program.lookup ∧
    r.checks[i]?.isSome = r.selection.input.invs[i]?.isSome :=
  Machine.Program.position r.origins i

end F0029.NamedFrame
