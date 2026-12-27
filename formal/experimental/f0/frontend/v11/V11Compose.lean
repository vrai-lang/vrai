import V11HandleRead
import V11SpecializeRead
import V11Refine

/-!
# One normal form

A model may have generic functions, handlers and refinement maps at once. `compose` is the only way from its
source to a graph that `readR` reads:

1. `Specialize.specialize` takes out generic functions and callbacks. It leaves effects as they are, and a graph
   without either as it is;
2. `Handle.normalize` puts the handlers in, if there is anything that only it can read. The check of the
   discipline sees the copies and the callbacks that the first pass made;
3. `readR` reads the graph, with `readS` and `readC` below it.

A pass that refuses ends this. No other order is tried, and no reader that asks for less.

The first pass keeps every entry of the model at its place. The second takes out the bindings, so later entries
move. `Normal.kept` has the place in the source of each entry that is left, and every place in a verdict here is
one of the source. `conserved` is the account of the entries, and `declared` the one of the declarations.

This file is a part of the statement. What checks a certificate is in `V11ComposeCert`, and nothing here may
import it.
-/

namespace F0.V11.Compose
open Surface
open F0.Canonical (Coverage)
open F0.V11.Handle (Binding Binds isBinding Selected modelsOf)

abbrev Check := Except String

/-! ## The passes -/

/-- A declaration that only the pass for handlers can read. -/
def effectful : Item → Bool
  | .trait _ | .interface _ => true
  | .impl i => i.traitPath.isSome
  | .model x => x.entries.any isBinding
  | _ => false

def handlerFree (g : Graph) : Bool := g.files.all fun f => !f.ast.items.any effectful

/-- What each pass gave. Without handlers the second did not run. -/
structure Normal where
  generic : Specialize.Normal
  handled : Option Handle.Normal

/-- The graph that is read. -/
def Normal.graph (n : Normal) : Graph := match n.handled with
  | some h => h.graph
  | none => n.generic.graph

def Normal.bindings (n : Normal) : List Binding := match n.handled with
  | some h => h.bindings
  | none => []

def compose (g : Graph) (m : String) : Check Normal :=
  match Specialize.specialize g m with
  | .error e => .error ("generics: " ++ e)
  | .ok s => if handlerFree s.graph then .ok ⟨s, none⟩ else
    match Handle.normalize s.graph m with
    | .error e => .error ("handlers: " ++ e)
    | .ok h => .ok ⟨s, some h⟩

/-- The passes ran in this order, and the second one exactly if it was needed. -/
theorem compose_iff {g m n} : compose g m = .ok n ↔ Specialize.specialize g m = .ok n.generic ∧
    match n.handled with
    | none => handlerFree n.generic.graph = true
    | some h => handlerFree n.generic.graph = false ∧ Handle.normalize n.generic.graph m = .ok h := by
  obtain ⟨s', h'⟩ := n
  unfold compose
  constructor
  · intro h
    split at h <;> try contradiction
    rename_i s first
    split at h
    · rename_i free
      cases h
      exact ⟨first, free⟩
    · rename_i bound
      split at h <;> try contradiction
      rename_i h' second
      cases h
      exact ⟨first, by simpa using bound, second⟩
  · rintro ⟨first, second⟩
    simp only at first second
    rw [first]
    cases h' with
    | none => simp only [show handlerFree s'.graph = true from second, ite_true]
    | some h' =>
      obtain ⟨bound, second⟩ := second
      simp only [bound, Bool.false_eq_true, ite_false, second]

/-- With nothing to do, the graph is that of the source. -/
theorem compose_plain {g m} (first : g.files.all Specialize.plainFile = true) (free : handlerFree g = true) :
    ∃ n, compose g m = .ok n ∧ n.graph = g ∧ n.handled = none := by
  obtain ⟨s, e, same⟩ := Specialize.specialize_plain (m := m) first
  exact ⟨⟨s, none⟩, compose_iff.mpr ⟨e, by rw [← same] at free; exact free⟩, same, rfl⟩

/-- **No weaker reader.** What the first pass refuses is refused, and so is what the second does. -/
theorem compose_generics {g m why} (h : Specialize.specialize g m = .error why) :
    compose g m = .error ("generics: " ++ why) := by simp only [compose, h]

theorem compose_handlers {g m s why} (first : Specialize.specialize g m = .ok s)
    (bound : handlerFree s.graph = false) (h : Handle.normalize s.graph m = .error why) :
    compose g m = .error ("handlers: " ++ why) := by
  simp only [compose, first, bound, Bool.false_eq_true, ite_false, h]

/-- **The verdicts of the passes carry over.** With handlers and no generic function, what is read is what
`Handle.normalize` gives. -/
theorem compose_handled {g m h} (first : g.files.all Specialize.plainFile = true) (bound : handlerFree g = false)
    (e : Handle.normalize g m = .ok h) : ∃ n, compose g m = .ok n ∧ n.graph = h.graph ∧ n.handled = some h := by
  obtain ⟨s, one, same⟩ := Specialize.specialize_plain (m := m) first
  exact ⟨⟨s, some h⟩, compose_iff.mpr ⟨one, by rw [same]; exact bound, by rw [same]; exact e⟩, rfl, rfl⟩

/-- With generic functions and no effect, it is what `Specialize.specialize` gives. -/
theorem compose_specialized {g m s} (e : Specialize.specialize g m = .ok s) (free : handlerFree s.graph = true) :
    ∃ n, compose g m = .ok n ∧ n.graph = s.graph ∧ n.handled = none :=
  ⟨⟨s, none⟩, compose_iff.mpr ⟨e, free⟩, rfl, rfl⟩

/-- A source that a pass changes has one file, with one model of the name. -/
theorem selected_busy {g m n} (h : compose g m = .ok n)
    (busy : g.files.all Specialize.plainFile = false ∨ n.handled.isSome = true) : ∃ f x, Selected g m f x := by
  obtain ⟨first, second⟩ := compose_iff.mp h
  rcases Specialize.specializes_iff.mp first with ⟨plain, e⟩ | ⟨f, x, _, _, _, k⟩
  · obtain ⟨s, h'⟩ := n
    cases h' with
    | none => rcases busy with b | b
              · rw [plain] at b; cases b
              · cases b
    | some h' =>
      obtain ⟨f, x, w, k⟩ := Handle.normalizes_iff.mp second.2
      have same : s.graph = g := by rw [show s = _ from e]
      exact ⟨f, x, same ▸ k.selected⟩
  · exact ⟨f, x, k.selected.file, k.selected.model⟩

/-! ## Places in the source -/

/-- The place in the source of each entry that is read, in order. The model has `size` entries there. -/
def Normal.kept (n : Normal) (size : Nat) : List Nat := match n.handled with
  | some h => h.kept
  | none => List.range size

def Normal.position (n : Normal) (j : Nat) : Option Nat := match n.handled with
  | some h => (h.retained j).bind (h.kept[·]?)
  | none => some j

/-- A setting by its key and place. It has to be a setting of that key in the model that is read. -/
def Normal.setting (n : Normal) (s : String × Nat) : Option (String × Nat) := match n.handled with
  | some h => h.locate s
  | none => some s

/-- A request keeps its place in the list. Its setting has to be a list of requests that has this place. -/
def Normal.request (n : Normal) (k : Occurrence) : Option Occurrence := match n.handled with
  | none => some k
  | some h => (h.retained k.position).bind fun j => match h.entries[j]?, h.kept[j]? with
    | some (.refines rs _), some i => if Nat.blt k.index rs.length then some ⟨i, k.index⟩ else none
    | _, _ => none

def Normal.failure (n : Normal) : RefineFailure → Option RefineFailure
  | .start k => (n.request k).map .start
  | .step k => (n.request k).map .step

/-- The scope in the places of the source, with the requests that the states leave pending. -/
def Normal.scope (n : Normal) : Coverage → Option Coverage
  | .full => some .full
  | .projected excluded pending => do
    let xs ← excluded.mapM n.setting
    let ps ← pending.mapM fun (i, spec, map) => (n.position i).map (·, spec, map)
    return .projected xs ps

/-- Every constraint, the setting of the step properties and every request has a place in the source. -/
def Normal.places (n : Normal) (c : RefineContext) : Bool :=
  c.steps.context.constraints.all (fun k => (n.setting k.source.setting).isSome) &&
  c.steps.setting.all (fun l => (n.setting ("step_properties", l.position)).isSome) &&
  c.standings.all fun (k, _) => (n.request k).isSome

/-- Nothing that follows an operation can disable the step. Without handlers there are no operations. -/
def Normal.commits (n : Normal) (m : String) (c : Context) : Bool := match n.handled with
  | some h => h.commits m c
  | none => true

/-! ## Every entry of the model -/

/-- The only file of the first graph, and its model, are those of the source: the first pass changes neither the
entries nor their places. -/
theorem first_model {g m s f x} (h : Specialize.specialize g m = .ok s) (one : Selected g m f x) :
    ∃ f', Selected s.graph m f' x := by
  rcases Specialize.specializes_iff.mp h with ⟨_, rfl⟩ | ⟨f', x', stay, made, gen, k⟩
  · exact ⟨f, one⟩
  · obtain ⟨f'', file, model⟩ := Specialize.settings k
    cases one.file.symm.trans k.selected.file
    cases one.model.symm.trans (show modelsOf m f.ast.items = [x'] from k.selected.model)
    exact ⟨f'', file, model⟩

theorem free_entries {g m f x} (free : handlerFree g = true) (one : Selected g m f x) :
    ∀ e ∈ x.entries, isBinding e = false := by
  intro e me
  have clean : f.ast.items.any effectful = false := by simpa [handlerFree, one.file] using free
  have mx : x ∈ modelsOf m f.ast.items := by rw [one.model]; exact List.mem_singleton_self _
  obtain ⟨i, mi, k⟩ := List.mem_filterMap.mp mx
  cases i <;> try contradiction
  rename_i y
  dsimp only at k
  split at k <;> cases k
  have := List.any_eq_false.mp clean _ mi
  simp only [effectful, Bool.not_eq_true, List.any_eq_false] at this
  exact this e me

/-- What becomes of the entries of model `x` of the source. `y` is the model that is read. -/
structure Conserved (n : Normal) (x y : ModelItem) : Prop where
  same : y.name = x.name ∧ y.base = x.base ∧ y.span = x.span
  /-- The entries that are read are those at the places in `kept`, unchanged and in their order. -/
  size : y.entries.length = (n.kept x.entries.length).length
  entry : ∀ j : Nat, y.entries[j]? = ((n.kept x.entries.length)[j]?).bind (x.entries[·]?)
  order : (n.kept x.entries.length).Pairwise (· < ·)
  /-- An entry of the source is a binding that was used, at its place, or it is read at exactly one place. -/
  account : ∀ (i : Nat) e, x.entries[i]? = some e →
    (isBinding e = true ∧ i ∉ n.kept x.entries.length ∧ ∃ b ∈ n.bindings, b.position = i ∧ Binds e b) ∨
    (isBinding e = false ∧ (∀ b ∈ n.bindings, b.position ≠ i) ∧ ∃ j : Nat, y.entries[j]? = some e ∧
      ∀ j' : Nat, (n.kept x.entries.length)[j']? = some i ↔ j' = j)
  /-- And every binding that was used is an entry of the source. -/
  used : ∀ b ∈ n.bindings, ∃ e, x.entries[b.position]? = some e ∧ isBinding e = true ∧ Binds e b

theorem ordered_once {xs : List Nat} (h : xs.Pairwise (· < ·)) {j j' i : Nat} (a : xs[j]? = some i)
    (b : xs[j']? = some i) : j' = j := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨lt', e'⟩ := List.getElem?_eq_some_iff.mp b
  rcases Nat.lt_trichotomy j j' with k | k | k
  · have := List.pairwise_iff_getElem.mp h j j' lt lt' k
    omega
  · exact k.symm
  · have := List.pairwise_iff_getElem.mp h j' j lt' lt k
    omega

/-- **Conservation of the entries.** Whatever ran, the graph that is read has one model of the name, and each
entry of the source is one of its entries or a binding that was used, never both and never neither. -/
theorem conserved {g m n f x} (h : compose g m = .ok n) (one : Selected g m f x) :
    ∃ f' y, Selected n.graph m f' y ∧ Conserved n x y := by
  obtain ⟨first, second⟩ := compose_iff.mp h
  obtain ⟨f₁, mid⟩ := first_model first one
  obtain ⟨s, h'⟩ := n
  cases h' with
  | none =>
    have plain := free_entries second mid
    refine ⟨f₁, x, mid, ⟨rfl, rfl, rfl⟩, by simp [Normal.kept], fun j => ?_, ?_, fun i e at_ => ?_, ?_⟩
    · by_cases lt : j < x.entries.length
      · simp [Normal.kept, List.getElem?_range lt]
      · have : x.entries.length ≤ j := Nat.le_of_not_lt lt
        simp [Normal.kept, this]
    · simp only [Normal.kept]
      exact List.pairwise_lt_range
    · obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp at_
      refine .inr ⟨plain e (List.mem_of_getElem? at_), by simp [Normal.bindings], i, at_, fun j' => ?_⟩
      constructor
      · intro k
        obtain ⟨_, e'⟩ := List.getElem?_eq_some_iff.mp k
        simpa [Normal.kept] using e'
      · rintro rfl
        simp [Normal.kept, List.getElem?_range lt]
    · simp [Normal.bindings]
  | some h' =>
    obtain ⟨_, second⟩ := second
    obtain ⟨f₂, x₂, w, k⟩ := Handle.normalizes_iff.mp second
    cases mid.file.symm.trans k.selected.file
    cases mid.model.symm.trans k.selected.model
    obtain ⟨⟨f', there⟩, entries, len, each, order⟩ := Handle.settings k
    refine ⟨f', Handle.normalModel x, there, ⟨rfl, rfl, rfl⟩, by rw [← entries]; exact len,
      fun j => by rw [← entries]; exact each j, order, fun i e at_ => ?_, Handle.binding_source k⟩
    rcases Handle.accounted k at_ with ⟨no, j, place, read⟩ | ⟨yes, out, b⟩
    · refine .inr ⟨no, fun b mb e' => ?_, j, by rw [← entries]; exact read, fun j' => ?_⟩
      · obtain ⟨e₂, at₂, is, _⟩ := Handle.binding_source k b mb
        rw [e', at_] at at₂
        cases at₂
        rw [no] at is
        cases is
      · exact ⟨fun p => ordered_once order place p, fun p => p ▸ place⟩
    · exact .inl ⟨yes, out, b⟩

/-! ## Every declaration -/

/-- The place in the source of each declaration that the first pass keeps, in order. -/
def Normal.items (n : Normal) (g : Graph) (size : Nat) : List Nat :=
  if g.files.all Specialize.plainFile then List.range size else n.generic.kept

/-- What becomes of declaration `i` at place `k` of the source, where `first` has the declarations that the first
pass gives. -/
inductive Stays (n : Normal) (g : Graph) (items first : List Item) (k : Nat) (i : Item) : Prop where
  /-- A generic function has copies, or no call asks for it and it is listed. -/
  | generic (d : FnItem) (is : i = .fn d) (many : d.typeParams.isEmpty = false)
      (copies : d.name.text ∈ n.generic.idle ∨ ∃ c ∈ n.generic.instances, c.function = d.name.text)
  /-- Any other is there at one place, and only bodies of functions may differ. -/
  | kept (j : Nat) (i' : Item) (place : (n.items g items.length)[j]? = some k) (at_ : first[j]? = some i')
      (image : Specialize.Image (Specialize.freeOf items) i i')

theorem image_refl {w : Specialize.Free} (i : Item) : Specialize.Image w i i := by
  have one : ∀ f, Specialize.FnImage w f f := fun _ => ⟨rfl, fun _ => rfl⟩
  have all : ∀ fs, Specialize.Each (Specialize.FnImage w) fs fs := by
    intro fs
    induction fs with
    | nil => trivial
    | cons f fs ih => exact ⟨one f, ih⟩
  cases i with
  | fn f => exact ⟨f, rfl, one f⟩
  | impl b => exact ⟨b, rfl, rfl, all _⟩
  | _ => rfl

/-- **Conservation of the declarations.** The first pass keeps each one at a place that `items` gives, or it is a
generic function that is accounted for. The second takes out the declarations of effects and nothing else. -/
theorem declared {g m n f x} (h : compose g m = .ok n) (one : Selected g m f x) :
    ∃ f₁, n.generic.graph.files = [f₁] ∧ (n.items g f.ast.items.length).Pairwise (· < ·) ∧
      (∀ (k : Nat) i, f.ast.items[k]? = some i → Stays n g f.ast.items f₁.ast.items k i) ∧
      match n.handled with
      | none => n.graph.files = [f₁]
      | some _ => ∃ w : Handle.World,
          n.graph.files = [{ f₁ with ast := ⟨f₁.ast.items.filterMap (w.image m)⟩ }] ∧
            ∀ i, w.image m i = none ↔ ∃ t, i = .trait t := by
  obtain ⟨first, second⟩ := compose_iff.mp h
  have last : ∀ f₁, n.generic.graph.files = [f₁] → match n.handled with
      | none => n.graph.files = [f₁]
      | some _ => ∃ w : Handle.World,
          n.graph.files = [{ f₁ with ast := ⟨f₁.ast.items.filterMap (w.image m)⟩ }] ∧
            ∀ i, w.image m i = none ↔ ∃ t, i = .trait t := by
    intro f₁ file
    obtain ⟨s, h'⟩ := n
    cases h' with
    | none => exact file
    | some h' =>
      obtain ⟨f₂, _, w, k⟩ := Handle.normalizes_iff.mp second.2
      cases file.symm.trans k.selected.file
      exact ⟨w, Handle.declared k⟩
  rcases Specialize.specializes_iff.mp first with ⟨plain, e⟩ | ⟨f', x', stay, made, gen, k⟩
  · have file : n.generic.graph.files = [f] := by rw [e]; exact one.file
    refine ⟨f, file, ?_, fun k i at_ => ?_, last f file⟩
    · simp only [Normal.items, plain, ite_true]
      exact List.pairwise_lt_range
    · obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp at_
      exact .kept k i (by simp [Normal.items, plain, List.getElem?_range lt]) at_ (image_refl i)
  · cases one.file.symm.trans k.selected.file
    obtain ⟨file, _, _, len, order, each⟩ := Specialize.declared k
    have items : ∀ size, n.items g size = n.generic.kept := fun size => by simp [Normal.items, k.mixed]
    refine ⟨_, file, by rw [items]; exact order, fun p i at_ => ?_, last _ file⟩
    rcases Specialize.accounted k at_ with ⟨_, j, place⟩ | ⟨d, is, many, copies⟩
    · obtain ⟨i₁, i', there, stays, image⟩ := each j p place
      cases at_.symm.trans there
      refine .kept j i' (by rw [items]; exact place) ?_ image
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp stays
      rw [List.getElem?_append_left lt]
      exact stays
    · exact .generic d is many copies

/-- **The first pass leaves effects alone.** The declaration of an effect, the state with its `any I`, a model with
its `type I = H;` and a spec are equal to those of the source. An `impl I for H` is still one, and only bodies of
its functions may differ. -/
theorem effects_kept {w : Specialize.Free} {i i'} (h : Specialize.Image w i i') :
    (∀ t, i = .trait t → i' = .trait t) ∧ (∀ s, i = .struct s → i' = .struct s) ∧
      (∀ x, i = .model x → i' = .model x) ∧ (∀ s, i = .spec s → i' = .spec s) ∧
      ∀ a, i = .impl a → ∃ b, i' = .impl b ∧ b.traitPath = a.traitPath ∧ b.ty = a.ty ∧
        { b with items := a.items } = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro t rfl; exact h
  · rintro t rfl; exact h
  · rintro t rfl; exact h
  · rintro t rfl; exact h
  · rintro a rfl
    obtain ⟨b, rfl, same, _⟩ := h
    exact ⟨b, rfl, by rw [← same], by rw [← same], same⟩

/-! ## Every setting that a verdict names -/

/-- No two places of the graph that is read have the same place in the source. -/
theorem position_inj {g m n} (h : compose g m = .ok n) {j j' i} (a : n.position j = some i)
    (b : n.position j' = some i) : j = j' := by
  obtain ⟨_, second⟩ := compose_iff.mp h
  obtain ⟨s, h'⟩ := n
  cases h' with
  | none => exact (Option.some.inj a).trans (Option.some.inj b).symm
  | some h' =>
    obtain ⟨_, _, _, k⟩ := Handle.normalizes_iff.mp second.2
    simp only [Normal.position, Option.bind_eq_some_iff] at a b
    obtain ⟨t, ha, a⟩ := a
    obtain ⟨u, hb, b⟩ := b
    have same := ordered_once (Handle.settings k).2.2.2.2 b a
    simp only [Handle.Normal.retained] at ha hb
    split at ha <;> try contradiction
    split at hb <;> try contradiction
    cases ha
    cases hb
    split at same <;> split at same <;> omega

theorem request_position {n : Normal} {k k'} (h : n.request k = some k') :
    n.position k.position = some k'.position ∧ k'.index = k.index := by
  obtain ⟨s, h'⟩ := n
  cases h' with
  | none =>
    cases h
    exact ⟨rfl, rfl⟩
  | some h' =>
    simp only [Normal.request] at h
    obtain ⟨j, index, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    rename_i place
    split at h <;> cases h
    exact ⟨Option.bind_eq_some_iff.mpr ⟨j, index, place⟩, rfl⟩

/-- Two requests stay two, also if they are written alike. -/
theorem request_inj {g m n} (h : compose g m = .ok n) {a b k}
    (ha : n.request a = some k) (hb : n.request b = some k) : a = b := by
  obtain ⟨pa, ia⟩ := request_position ha
  obtain ⟨pb, ib⟩ := request_position hb
  cases a
  cases b
  simp only [Occurrence.mk.injEq]
  exact ⟨position_inj h pa pb, ia.symm.trans ib⟩

/-- With handlers, a place that `setting` gives has the setting of that key in the source. Without them no entry
has moved. -/
theorem setting_source {g m n f x} (h : compose g m = .ok n) (one : Selected g m f x) {s k i}
    (at_ : n.setting s = some (k, i)) : k = s.1 ∧ n.position s.2 = some i ∧ (n.handled = none ∨
      ∃ key v span, x.entries[i]? = some (.set key v span) ∧ key.text = k) := by
  obtain ⟨first, second⟩ := compose_iff.mp h
  obtain ⟨f₁, mid⟩ := first_model first one
  obtain ⟨g', h'⟩ := n
  cases h' with
  | none =>
    cases at_
    exact ⟨rfl, rfl, .inl rfl⟩
  | some h' =>
    obtain ⟨f₂, x₂, w, k⟩ := Handle.normalizes_iff.mp second.2
    cases mid.file.symm.trans k.selected.file
    cases mid.model.symm.trans k.selected.model
    obtain ⟨a, b, d⟩ := Handle.located k at_
    exact ⟨a, b, .inr d⟩

/-! ## Every request -/

/-- The requests are those that `ws` has, from place `k` on and at one position. -/
theorem requestsFrom_written {items r owner i} : ∀ {k ws xs qs}, requestsFrom items r owner i k ws xs = .ok qs →
    qs.map (·.written) = ws ∧ ∀ (j : Nat) q, qs[j]? = some q → q.at_ = ⟨i, k + j⟩
  | _, [], [], qs, h => by cases h; simp
  | _, [], _ :: _, _, h => by cases h
  | _, _ :: _, [], _, h => by cases h
  | k, w :: ws, x :: xs, qs, h => by
    simp only [requestsFrom, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h <;> try contradiction
    rename_i q one
    split at h <;> try contradiction
    rename_i rest more
    cases h
    obtain ⟨names, places⟩ := requestsFrom_written more
    have head : q.written = w ∧ q.at_ = ⟨i, k⟩ := by
      unfold request at one
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at one
      repeat' first | contradiction | (cases one; exact ⟨rfl, rfl⟩) | split at one
    refine ⟨by simp [names, head.1], fun j p at_ => ?_⟩
    cases j with
    | zero =>
      cases at_
      simpa using head.2
    | succ j =>
      rw [places j p at_, Nat.add_right_comm]
      rfl

theorem requests_written {g m qs} (h : requests g m = .ok qs) : qs = [] ∨
    ∃ ws i, writtenRequests g m = .ok ws ∧ qs.map (·.written) = ws ∧
      ∀ (j : Nat) q, qs[j]? = some q → q.at_ = ⟨i, j⟩ := by
  unfold requests at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  split at h
  · cases h
    exact .inl rfl
  · rename_i i _
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i ws written
    obtain ⟨names, places⟩ := requestsFrom_written h
    exact .inr ⟨ws, i, written, names, fun j q at_ => by simpa using places j q at_⟩
  · cases h

def asked : ModelEntry → Option (List Refinement)
  | .refines rs _ => some rs
  | _ => none

/-- Without a base, the requests are those of the only `refines` among the entries of the model. -/
theorem written_entry {g m f y ws} (one : Selected g m f y) (alone : y.base = none)
    (h : writtenRequests g m = .ok ws) :
    (∃ s, ModelEntry.refines ws s ∈ y.entries) ∧ ∀ rs s, ModelEntry.refines rs s ∈ y.entries → rs = ws := by
  unfold writtenRequests at h
  simp only [one.file, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  rename_i f' found
  have : f' = f := by simpa using List.mem_of_find?_eq_some found
  subst this
  split at h <;> try contradiction
  rename_i y' named
  have same : y' = y := by
    have mem := List.mem_of_find?_eq_some named
    have name := List.find?_some named
    obtain ⟨i, mi, k⟩ := List.mem_filterMap.mp mem
    have : y' ∈ modelsOf m f'.ast.items := List.mem_filterMap.mpr ⟨i, mi, by
      cases i <;> cases k
      simp only [name, ite_true]⟩
    rw [one.model] at this
    simpa using this
  subst same
  split at h <;> try contradiction
  rename_i es inherits
  have entries : es = y'.entries := by
    unfold F0.Modules.inherited at inherits
    simp only [alone, Bind.bind, Except.bind, Pure.pure, Except.pure] at inherits
    repeat' first | contradiction | (cases inherits; rfl) | split at inherits
  subst entries
  split at h <;> try contradiction
  rename_i rs only
  cases h
  have only : y'.entries.filterMap asked = [ws] := only
  constructor
  · have mem : ws ∈ y'.entries.filterMap asked := by rw [only]; exact List.mem_singleton_self _
    obtain ⟨e, me, k⟩ := List.mem_filterMap.mp mem
    cases e <;> cases k
    exact ⟨_, me⟩
  · intro rs s me
    have mem : rs ∈ y'.entries.filterMap asked := List.mem_filterMap.mpr ⟨_, me, rfl⟩
    rw [only] at mem
    simpa using mem

/-- **Round trip of the requests.** With handlers, a request that is read is the one that the source writes at the
place that `request` gives: the same setting, the same place in its list, and the same spec, map and span. -/
theorem request_source {g m n f x qs} (h : compose g m = .ok n) (one : Selected g m f x)
    (handled : n.handled.isSome = true) (read : requests n.graph m = .ok qs) {q k} (mq : q ∈ qs)
    (at_ : n.request q.at_ = some k) :
    ∃ rs span, x.entries[k.position]? = some (.refines rs span) ∧ rs[k.index]? = some q.written := by
  obtain ⟨first, second⟩ := compose_iff.mp h
  obtain ⟨f₁, mid⟩ := first_model first one
  obtain ⟨s, h'⟩ := n
  cases h' with
  | none => cases handled
  | some h' =>
    obtain ⟨f₂, x₂, w, k'⟩ := Handle.normalizes_iff.mp second.2
    cases mid.file.symm.trans k'.selected.file
    cases mid.model.symm.trans k'.selected.model
    obtain ⟨⟨f', there⟩, entries, _, each, _⟩ := Handle.settings k'
    have alone : (Handle.normalModel x).base = none := show x.base = none from Handle.world_base k'.world
    rcases requests_written read with rfl | ⟨ws, i, written, names, places⟩
    · cases mq
    obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem mq
    have place := places j _ (List.getElem?_eq_getElem lt)
    simp only [Normal.request, place] at at_
    obtain ⟨t, _, at_⟩ := Option.bind_eq_some_iff.mp at_
    split at at_ <;> try contradiction
    rename_i rs span i' e position
    split at at_ <;> cases at_
    have same : rs = ws := (written_entry there alone written).2 rs span (entries ▸ List.mem_of_getElem? e)
    refine ⟨rs, span, ?_, ?_⟩
    · have := each t
      rw [e, position] at this
      exact this.symm
    · rw [same, ← names, List.getElem?_map, List.getElem?_eq_getElem lt]
      rfl

/-- `refines = []` asks for nothing, and it is no reason to refuse the model. -/
theorem requests_empty {g m f y s qs} (one : Selected g m f y) (alone : y.base = none)
    (empty : ModelEntry.refines [] s ∈ y.entries) (read : requests g m = .ok qs) : qs = [] := by
  rcases requests_written read with rfl | ⟨ws, _, written, names, _⟩
  · rfl
  · rw [← (written_entry one alone written).2 [] s empty] at names
    exact List.map_eq_nil_iff.mp names

/-! ## The verdicts -/

/-- Model `m` of `g` reads as `c`, by the one normal form `n`. The scope is that of the source. -/
structure BoundQ (g : Graph) (m : String) (route : Route) (scope : Coverage) (n : Normal) (c : RefineContext) :
    Prop where
  normal : compose g m = .ok n
  read : readR n.graph m route = .ok c
  scope : n.scope c.steps.context.base.scope = some scope
  places : n.places c = true
  commits : n.commits m c.steps.context = true

/-- The model is safe with its handlers in place, its steps satisfy the step properties, and every selected
request holds. -/
def SafeQ (g : Graph) (m : String) (route : Route) (scope : Coverage) : Prop :=
  ∃ n c, BoundQ g m route scope n c ∧ c.Safe

/-- What fails at the end of a trace. A request is named by its place in the source. -/
inductive Failed where
  | state (f : SourceSem.Failure)
  | step (f : StepFailure)
  | refinement (f : RefineFailure)
  deriving DecidableEq

def Normal.fails (n : Normal) (c : RefineContext) (tr : List V) : Failed → Prop
  | .state f => c.steps.context.Violation tr f
  | .step f => c.steps.Violation tr f
  | .refinement f => ∃ k, n.failure k = some f ∧ c.Violation tr k

def ViolationQ (g : Graph) (m : String) (route : Route) (scope : Coverage) (tr : List V) (f : Failed) : Prop :=
  ∃ n c, BoundQ g m route scope n c ∧ n.fails c tr f

/-- The source fixes the normal form, what it reads as and the scope. -/
theorem BoundQ.unique {g m route scope scope' n n' c c'} (a : BoundQ g m route scope n c)
    (b : BoundQ g m route scope' n' c') : n = n' ∧ c = c' ∧ scope = scope' := by
  cases Except.ok.inj (a.normal.symm.trans b.normal)
  cases Except.ok.inj (a.read.symm.trans b.read)
  exact ⟨rfl, rfl, Option.some.inj (a.scope.symm.trans b.scope)⟩

theorem BoundQ.boundR {g m route scope n c} (h : BoundQ g m route scope n c) :
    BoundR n.graph m route c.steps.context.base.scope c := ⟨h.read, rfl⟩

/-- **The verdicts are those of `readR` on the normal form**, and of nothing else. -/
theorem safeQ_normal {g m route scope n c} (h : BoundQ g m route scope n c) :
    SafeQ g m route scope ↔ SafeR n.graph m route c.steps.context.base.scope := by
  constructor
  · rintro ⟨n', c', b, s⟩
    obtain ⟨rfl, rfl, _⟩ := b.unique h
    exact ⟨_, h.boundR, s⟩
  · exact fun s => ⟨n, c, h, (safeR_iff h.boundR).mp s⟩

theorem violationQ_normal {g m route scope n c tr f} (h : BoundQ g m route scope n c) :
    ViolationQ g m route scope tr f ↔ n.fails c tr f := by
  constructor
  · rintro ⟨n', c', b, s⟩
    obtain ⟨rfl, rfl, _⟩ := b.unique h
    exact s
  · exact fun s => ⟨n, c, h, s⟩

/-- No model has both verdicts by one route, in whatever scope. -/
theorem exclusiveQ {g m route scope scope' tr f} (s : SafeQ g m route scope) :
    ¬ ViolationQ g m route scope' tr f := by
  rintro ⟨n', c', b', v⟩
  obtain ⟨n, c, b, s⟩ := s
  obtain ⟨rfl, rfl, _⟩ := b.unique b'
  have safe : SafeR n.graph m route c.steps.context.base.scope := ⟨c, b.boundR, s⟩
  have steps := boundS_of_boundR b.boundR
  cases f with
  | state f => exact exclusiveR_state safe ⟨_, boundC_of_boundS steps, v⟩
  | step f => exact exclusiveR_step safe ⟨_, steps, v⟩
  | refinement f =>
    obtain ⟨k, _, v⟩ := v
    exact exclusiveR safe ⟨c, b.boundR, v⟩

theorem mapM_same {α} {f : α → Option α} : ∀ {xs : List α}, (∀ x ∈ xs, f x = some x) → xs.mapM f = some xs
  | [], _ => rfl
  | x :: xs, h => by
    simp [List.mapM_cons, h x List.mem_cons_self, mapM_same fun y m => h y (List.mem_cons_of_mem _ m)]

/-- Without handlers nothing moves. -/
theorem bound_plain {g m n route c} (normal : compose g m = .ok n) (none : n.handled = none)
    (read : readR n.graph m route = .ok c) : BoundQ g m route c.steps.context.base.scope n c := by
  refine ⟨normal, read, ?_, by simp [Normal.places, Normal.setting, Normal.request, none],
    by simp [Normal.commits, none]⟩
  cases c.steps.context.base.scope with
  | full => rfl
  | projected ex ps =>
    have a : ex.mapM n.setting = some ex := mapM_same fun _ _ => by simp [Normal.setting, none]
    have b : (ps.mapM fun (i, spec, map) => (n.position i).map (·, spec, map)) = some ps :=
      mapM_same fun _ _ => by simp [Normal.position, none]
    simp [Normal.scope, a, b]

/-- Where no pass has anything to do, the verdict is the one that `readR` has on the source. -/
theorem safeQ_plain {g m route scope} (first : g.files.all Specialize.plainFile = true)
    (free : handlerFree g = true) : SafeQ g m route scope ↔ SafeR g m route scope := by
  obtain ⟨n, normal, same, none⟩ := compose_plain (m := m) first free
  constructor
  · rintro ⟨n', c, b, s⟩
    cases Except.ok.inj (normal.symm.trans b.normal)
    obtain ⟨_, _, rfl⟩ := b.unique (bound_plain normal none b.read)
    exact ⟨c, ⟨same ▸ b.read, rfl⟩, s⟩
  · rintro ⟨c, ⟨read, rfl⟩, s⟩
    exact ⟨n, c, bound_plain normal none (same.symm ▸ read), s⟩

/-! ## What a verdict says of the source -/

/-- A verdict that omits nothing is about a program that omits nothing. -/
theorem scope_full {n : Normal} {s} (h : n.scope s = some .full) : s = .full := by
  unfold Normal.scope at h
  split at h
  · rfl
  · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    cases h

/-- Every omission is a setting of the source at its place, or the place of a request. -/
theorem scope_source {g m route scope n c f x} (h : BoundQ g m route scope n c) (one : Selected g m f x)
    (handled : n.handled.isSome = true) {ex ps} (is : scope = .projected ex ps) :
    (∀ k i, (k, i) ∈ ex → ∃ key v span, x.entries[i]? = some (.set key v span) ∧ key.text = k) ∧
      ∀ p ∈ ps, ∃ j, n.position j = some p.1 := by
  have at_ := h.scope
  rw [is] at at_
  unfold Normal.scope at at_
  split at at_
  · cases at_
  · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at at_
    obtain ⟨xs, a, qs, b, e⟩ := at_
    cases e
    refine ⟨fun k i mem => ?_, fun p mem => ?_⟩
    · obtain ⟨s, _, e⟩ := Handle.mapM_some a _ mem
      rcases (setting_source h.normal one e).2.2 with none | there
      · rw [none] at handled
        cases handled
      · exact there
    · obtain ⟨⟨j, spec, map⟩, _, e⟩ := Handle.mapM_some b _ mem
      obtain ⟨i, place, rfl⟩ := Option.map_eq_some_iff.mp e
      exact ⟨j, place⟩

/-- **Nothing is lost.** Every constraint, the step properties and every request that is judged or left open has a
place in the source, and no two requests share one. -/
theorem BoundQ.settings {g m route scope n c} (h : BoundQ g m route scope n c) :
    (∀ k ∈ c.steps.context.constraints, ∃ s, n.setting k.source.setting = some s) ∧
      (∀ l, c.steps.setting = some l → ∃ s, n.setting ("step_properties", l.position) = some s) ∧
      (∀ k s, (k, s) ∈ c.standings → ∃ k', n.request k = some k') ∧
      ∀ a b k, n.request a = some k → n.request b = some k → a = b := by
  have places := h.places
  simp only [Normal.places, Bool.and_eq_true, List.all_eq_true] at places
  obtain ⟨⟨a, b⟩, d⟩ := places
  refine ⟨fun k mk => Option.isSome_iff_exists.mp (a k mk), fun l e => ?_, fun k s mk =>
    Option.isSome_iff_exists.mp (d (k, s) mk), fun _ _ _ => request_inj h.normal⟩
  rw [e] at b
  exact Option.isSome_iff_exists.mp b

/-- **An operation is never taken back**, as `Handle.BoundH.committed` says it. -/
theorem BoundQ.committed {g m route scope n c h} (b : BoundQ g m route scope n c) (handled : n.handled = some h) :
    ∃ plan fs, prepare n.graph m = .ok (plan, fs) ∧ ∀ f args k,
      Handle.Follows c.steps.context.base.prog (h.operations plan.view.graph) (.call f args) k →
        ∀ fuel env, Handle.Progress (run c.steps.context.base.prog fuel env k) := by
  have ok := b.commits
  have same : n.graph = h.graph := by simp only [Normal.graph, handled]
  simp only [Normal.commits, handled, Handle.Normal.commits] at ok
  rw [same]
  cases p : prepare h.graph m with
  | error => simp [p] at ok
  | ok r =>
    obtain ⟨plan, fs⟩ := r
    simp only [p] at ok
    exact ⟨plan, fs, rfl, fun f args k follows => Handle.follows_progress ok follows⟩

/-! ## No verdict -/

def SilentQ (g : Graph) (m : String) : Prop :=
  ∀ route scope, ¬ SafeQ g m route scope ∧ ∀ tr f, ¬ ViolationQ g m route scope tr f

theorem silentQ_of_unbound {g m} (h : ∀ route scope n c, ¬ BoundQ g m route scope n c) : SilentQ g m :=
  fun _ _ => ⟨fun ⟨_, _, b, _⟩ => h _ _ _ _ b, fun _ _ ⟨_, _, b, _⟩ => h _ _ _ _ b⟩

/-- A source that a pass refuses has no verdict. -/
theorem silentQ_of_refused {g m why} (h : compose g m = .error why) : SilentQ g m :=
  silentQ_of_unbound fun _ _ _ _ b => by cases h.symm.trans b.normal

/-- Neither has one whose normal form `readR` refuses. -/
theorem silentQ_of_unread {g m n} (h : compose g m = .ok n)
    (no : ∀ route, (readR n.graph m route).toOption.isNone = true) : SilentQ g m :=
  silentQ_of_unbound fun route _ _ _ b => by
    cases Except.ok.inj (h.symm.trans b.normal)
    have := no route
    rw [b.read] at this
    cases this

/-- Nor one whose program may take an operation back. -/
theorem silentQ_of_uncommitted {g m n c} (h : compose g m = .ok n) (read : readC n.graph m = .ok c)
    (no : n.commits m c = false) : SilentQ g m := silentQ_of_unbound fun _ _ _ _ b => by
  cases Except.ok.inj (h.symm.trans b.normal)
  cases Except.ok.inj (read.symm.trans (readS_context (readR_steps b.read)))
  exact absurd b.commits (by simp [no])

end F0.V11.Compose
