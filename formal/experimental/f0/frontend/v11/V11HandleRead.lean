import V11HandleCommit

/-!
# Models with handlers

The entry point for a model that binds its effects. `normalize` gives an ordinary graph, `readC` reads it,
and the program that comes out is checked once more. `SafeH` and `ViolationH` are about the source as
written: they are the verdicts of `readC` on the normal form, with every setting at the place it has in the
source.

`Normalizes` says what the normal form is. From it follow

- `settings` and `accounted`: an entry of the model is an entry of the normal model, or a binding that was
  used, and never both or neither;
- `declared`, `handler_kept` and `elsewhere`: only effects go, and code that the substitution has no
  business with stays as it is;
- `bound_once`: every effect has exactly one handler;
- `operations_named` and `compiled_act`: what the check of the program takes for the operations is what the
  source declares as such, compiled into the table that the program runs.

This file is a part of the statement. What checks a certificate is in `V11HandleCert`, and nothing here may
import it.
-/

namespace F0.V11.Handle
open Surface
open F0.Canonical (Coverage)

/-! ## The relation -/

/-- The only file of the graph, and the only model of the name in it. -/
structure Selected (g : Graph) (m : String) (f : SourceFile) (x : ModelItem) : Prop where
  file : g.files = [f]
  model : modelsOf m f.ast.items = [x]

/-- `n` is the normal form of model `m` of `g`, which obeys the discipline. -/
structure Normalizes (g : Graph) (m : String) (n : Normal) (f : SourceFile) (x : ModelItem) (w : World) :
    Prop where
  selected : Selected g m f x
  world : worldOf f.ast.items x = .ok w
  /-- Every declaration keeps the rules, whether a step reaches it or not. -/
  disciplined : ∀ i ∈ f.ast.items, w.item (traitsOf f.ast.items) i = .ok ()
  normal : n = {
    path := f.path, owner := w.owner, init := w.init, bindings := w.bindings, effects := w.effects
    entries := x.entries.filter (!isBinding ·), kept := keptOf x.entries
    graph := { g with files := [{ f with ast := ⟨f.ast.items.filterMap (w.image m)⟩ }] } }

theorem checkAll_ok {α} {f : α → Check Unit} : ∀ {xs : List α},
    checkAll f xs = .ok () ↔ ∀ x ∈ xs, f x = .ok ()
  | [] => by simp [checkAll]
  | x :: xs => by
    simp only [checkAll, List.mem_cons, forall_eq_or_imp]
    cases h : f x with
    | error e => simp
    | ok u => simp only [true_and]; exact checkAll_ok

/-- `normalize` computes the relation and nothing else. -/
theorem normalizes_iff {g m n} : normalize g m = .ok n ↔ ∃ f x w, Normalizes g m n f x w := by
  constructor
  · intro h
    unfold normalize at h
    split at h <;> try contradiction
    rename_i f file
    split at h <;> try contradiction
    rename_i x model
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h <;> try contradiction
    rename_i w world
    split at h <;> try contradiction
    rename_i u all
    cases h
    exact ⟨f, x, w, ⟨file, model⟩, world, checkAll_ok.mp all, rfl⟩
  · rintro ⟨f, x, w, ⟨file, model⟩, world, all, rfl⟩
    unfold normalize
    simp only [file, model, world, Bind.bind, Except.bind, Pure.pure, Except.pure, checkAll_ok.mpr all]

/-- The normal form belongs to the same entry, root and list of models, and to the same file. -/
theorem identity {g m n f x w} (h : Normalizes g m n f x w) :
    n.graph.entry = g.entry ∧ n.graph.root = g.root ∧ n.graph.models = g.models ∧
      n.graph.lowered = g.lowered ∧ n.graph.files.map (·.path) = g.files.map (·.path) ∧
      n.graph.files.map (·.module) = g.files.map (·.module) ∧ n.path = f.path := by
  simp [h.normal, h.selected.file]

/-! ## Every entry of the model -/

def normalModel (x : ModelItem) : ModelItem := { x with entries := x.entries.filter (!isBinding ·) }

theorem modelsOf_image {w : World} {m} : ∀ items : List Item,
    modelsOf m (items.filterMap (w.image m)) = (modelsOf m items).map normalModel
  | [] => rfl
  | i :: items => by
    have ih := modelsOf_image (w := w) (m := m) items
    have step : ∀ (j : Item) js, modelsOf m (j :: js) = modelsOf m [j] ++ modelsOf m js := fun j js => by
      simp only [modelsOf, ← List.filterMap_append, List.cons_append, List.nil_append]
    rw [step, List.map_append, ← ih, List.filterMap_cons]
    cases i with
    | model x =>
      simp only [World.image]
      rw [step]
      congr 1
      by_cases e : x.name.text = m <;> simp [modelsOf, e, normalModel]
    | trait => rfl
    | _ =>
      simp only [World.image]
      rw [step]
      rfl

theorem kept_entries (es : List ModelEntry) :
    es.filter (!isBinding ·) = (es.zipIdx.filter (!isBinding ·.1)).map (·.1) := by
  conv => lhs; rw [← List.zipIdx_map_fst 0 es]
  rw [List.filter_map]
  rfl

theorem kept_at (es : List ModelEntry) (j : Nat) :
    (es.filter (!isBinding ·))[j]? = ((keptOf es)[j]?).bind (es[·]?) := by
  rw [kept_entries, keptOf, List.getElem?_map, List.getElem?_map]
  cases h : (es.zipIdx.filter (!isBinding ·.1))[j]? with
  | none => rfl
  | some p =>
    have := (List.mem_filter.mp (List.mem_of_getElem? h)).1
    simp [List.mk_mem_zipIdx_iff_getElem?.mp this]

/-- The normal form has one model of the name, with the same name and span. Each of its entries is the entry
of the source at the place that `kept` gives, and `kept` is increasing. -/
theorem settings {g m n f x w} (h : Normalizes g m n f x w) :
    (∃ f', Selected n.graph m f' (normalModel x)) ∧ n.entries = (normalModel x).entries ∧
      n.entries.length = n.kept.length ∧
      (∀ j : Nat, n.entries[j]? = (n.kept[j]?).bind (x.entries[·]?)) ∧ n.kept.Pairwise (· < ·) := by
  refine ⟨⟨_, by rw [h.normal], ?_⟩, by rw [h.normal]; rfl, ?_, ?_, ?_⟩
  · dsimp only
    rw [modelsOf_image, h.selected.model]
    rfl
  · simp only [h.normal, kept_entries, keptOf, List.length_map]
  · intro j
    simp only [h.normal]
    exact kept_at _ _
  · simp only [h.normal, keptOf]
    have all : (x.entries.zipIdx.map (·.2)).Pairwise (· < ·) := by
      rw [List.zipIdx_map_snd]
      exact List.pairwise_lt_range'
    exact all.sublist (List.filter_sublist.map _)

theorem mapM_mem {α β} {f : α → Check β} : ∀ {xs : List α} {ys}, xs.mapM f = .ok ys →
    (∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], ys, h => by cases h; simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h <;> try contradiction
    rename_i y one
    split at h <;> try contradiction
    rename_i zs more
    cases h
    obtain ⟨a, b⟩ := mapM_mem more
    constructor
    · intro z m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨y, List.mem_cons_self, one⟩
      · obtain ⟨u, i, e⟩ := a z m
        exact ⟨u, List.mem_cons_of_mem _ i, e⟩
    · intro z m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨x, List.mem_cons_self, one⟩
      · obtain ⟨u, i, e⟩ := b z m
        exact ⟨u, List.mem_cons_of_mem _ i, e⟩

/-- The entry `type effect = handler;` as the source has it. -/
def Binds (e : ModelEntry) (b : Binding) : Prop :=
  ∃ i h, e.handler? = some (i, h) ∧ i.text = b.effect ∧ h.text = b.handler

theorem bindings_at {es bs} (h : bindingsOf es = .ok bs) :
    (∀ i e, es[i]? = some e → isBinding e = true → ∃ b ∈ bs, b.position = i ∧ Binds e b) ∧
      ∀ b ∈ bs, ∃ e, es[b.position]? = some e ∧ isBinding e = true ∧ Binds e b := by
  obtain ⟨a, b⟩ := mapM_mem h
  constructor
  · intro i e at_ is
    obtain ⟨y, m, k⟩ := a (e, i) (List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr at_, is⟩)
    dsimp only at k
    split at k <;> cases k
    rename_i x h e'
    exact ⟨_, m, rfl, x, h, e', rfl, rfl⟩
  · intro y m
    obtain ⟨⟨e, i⟩, k, r⟩ := b y m
    obtain ⟨at_, is⟩ := List.mem_filter.mp k
    dsimp only at r
    split at r <;> cases r
    rename_i x h e'
    exact ⟨e, List.mk_mem_zipIdx_iff_getElem?.mp at_, is, x, h, e', rfl, rfl⟩

theorem ensure_ok {b why} (h : ensure b why = .ok ()) : b = true := by
  unfold ensure at h
  split at h
  · assumption
  · cases h

theorem bind_ok {α β} {x : Check α} {f : α → Check β} {b} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | error => cases h

theorem ensure_bind {β} {b why} {f : Unit → Check β} {c} (h : (ensure b why >>= f) = .ok c) :
    b = true ∧ f () = .ok c := by
  obtain ⟨u, a, k⟩ := bind_ok h
  exact ⟨ensure_ok a, k⟩

/-- What `worldOf` says of the bindings. -/
theorem world_bindings {items x w} (h : worldOf items x = .ok w) :
    bindingsOf x.entries = .ok w.bindings ∧ (modelTraits items x).mapM effectOf = .ok w.effects ∧
      distinct (w.bindings.map (·.effect)) = true ∧ distinct (w.bindings.map (·.handler)) = true ∧
      (∀ e ∈ w.effects, ∃ b ∈ w.bindings, b.effect = e.name) ∧ w.bindings ≠ [] := by
  unfold worldOf at h
  obtain ⟨some_, h⟩ := ensure_bind h
  obtain ⟨_, h⟩ := ensure_bind h
  obtain ⟨es, effects, h⟩ := bind_ok h
  obtain ⟨_, h⟩ := ensure_bind h
  obtain ⟨_, h⟩ := ensure_bind h
  obtain ⟨_, h⟩ := ensure_bind h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
  obtain ⟨_, h⟩ := ensure_bind h
  obtain ⟨bs, bindings, h⟩ := bind_ok h
  obtain ⟨once, h⟩ := ensure_bind h
  obtain ⟨own, h⟩ := ensure_bind h
  obtain ⟨all, h⟩ := ensure_bind h
  obtain ⟨_, h⟩ := ensure_bind h
  obtain ⟨_, h⟩ := ensure_bind h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok h
  obtain ⟨_, h⟩ := ensure_bind h
  dsimp only at h
  split at h <;> try contradiction
  obtain ⟨_, h⟩ := ensure_bind h
  obtain ⟨_, h⟩ := ensure_bind h
  obtain ⟨_, h⟩ := ensure_bind h
  cases h
  have every : ∀ e ∈ es, ∃ b ∈ bs, b.effect = e.name := by
    intro e m
    obtain ⟨b, k, same⟩ := List.any_eq_true.mp (List.all_eq_true.mp all e m)
    exact ⟨b, k, eq_of_beq same⟩
  refine ⟨bindings, effects, once, own, every, ?_⟩
  intro none
  subst none
  cases t : modelTraits items x with
  | nil => rw [t] at some_; cases some_
  | cons d ds =>
    obtain ⟨e, m, _⟩ := (mapM_mem effects).1 d (by rw [t]; exact List.mem_cons_self)
    obtain ⟨_, k, _⟩ := every e m
    cases k

/-- A model with a base has no normal form, so its entries are all that it has. -/
theorem world_base {items x w} (h : worldOf items x = .ok w) : x.base = none := by
  unfold worldOf at h
  obtain ⟨_, h⟩ := ensure_bind h
  obtain ⟨_, h⟩ := ensure_bind h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, h⟩ := ensure_bind h
  obtain ⟨_, h⟩ := ensure_bind h
  obtain ⟨alone, h⟩ := ensure_bind h
  simpa using alone

/-- **Nothing vanishes.** An entry of the model is read as an entry of the normal model, or it is a binding
that the substitution used, with its place. `isBinding` decides which, so it is never both. -/
theorem accounted {g m n f x w} (h : Normalizes g m n f x w) {i : Nat} {e} (at_ : x.entries[i]? = some e) :
    (isBinding e = false ∧ ∃ j : Nat, n.kept[j]? = some i ∧ n.entries[j]? = some e) ∨
      (isBinding e = true ∧ i ∉ n.kept ∧ ∃ b ∈ n.bindings, b.position = i ∧ Binds e b) := by
  cases is : isBinding e with
  | false =>
    have m : (e, i) ∈ x.entries.zipIdx.filter (!isBinding ·.1) :=
      List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr at_, by simp [is]⟩
    obtain ⟨j, k⟩ := List.getElem?_of_mem m
    have place : n.kept[j]? = some i := by simp only [h.normal, keptOf, List.getElem?_map, k, Option.map_some]
    refine .inl ⟨rfl, j, place, ?_⟩
    rw [(settings h).2.2.2.1 j, place]
    exact at_
  | true =>
    refine .inr ⟨rfl, ?_, ?_⟩
    · simp only [h.normal, keptOf, List.mem_map, not_exists, not_and]
      rintro ⟨e', i'⟩ k rfl
      obtain ⟨k, no⟩ := List.mem_filter.mp k
      cases at_.symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp k)
      simp [is] at no
    · rw [show n.bindings = w.bindings by rw [h.normal]]
      exact (bindings_at (world_bindings h.world).1).1 i e at_ is

/-- And nothing appears: a binding of the normal form is an entry of the source, at its place. -/
theorem binding_source {g m n f x w} (h : Normalizes g m n f x w) :
    ∀ b ∈ n.bindings, ∃ e, x.entries[b.position]? = some e ∧ isBinding e = true ∧ Binds e b := by
  rw [show n.bindings = w.bindings by rw [h.normal]]
  exact (bindings_at (world_bindings h.world).1).2

theorem distinct_inj {α} {f : α → String} : ∀ {xs : List α}, distinct (xs.map f) = true →
    ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b
  | [], _, _, m, _, _, _ => by cases m
  | x :: xs, h, a, ma, b, mb, same => by
    simp only [List.map_cons, distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    rcases List.mem_cons.mp ma with rfl | ia <;> rcases List.mem_cons.mp mb with rfl | ib
    · rfl
    · exact absurd (same ▸ List.mem_map_of_mem ib) h.1
    · exact absurd (same ▸ List.mem_map_of_mem ia) h.1
    · exact distinct_inj h.2 a ia b ib same

/-- Every effect has exactly one binding, and no two effects share a handler. -/
theorem bound_once {g m n f x w} (h : Normalizes g m n f x w) :
    (∀ e ∈ n.effects, ∃ b ∈ n.bindings, b.effect = e.name ∧ ∀ b' ∈ n.bindings, b'.effect = e.name → b' = b) ∧
      ∀ b ∈ n.bindings, ∀ b' ∈ n.bindings, b.handler = b'.handler → b = b' := by
  obtain ⟨_, _, once, own, every, _⟩ := world_bindings h.world
  simp only [h.normal]
  refine ⟨fun e me => ?_, distinct_inj own⟩
  obtain ⟨b, mb, same⟩ := every e me
  exact ⟨b, mb, same, fun b' mb' same' => distinct_inj once b' mb' b mb (same'.trans same.symm)⟩

/-! ## Every declaration -/

/-- The declarations of the normal form are the images of those of the source, in order. Only the declaration
of an effect has none. -/
theorem declared {g m n f x w} (h : Normalizes g m n f x w) :
    n.graph.files = [{ f with ast := ⟨f.ast.items.filterMap (w.image m)⟩ }] ∧
      ∀ i, w.image m i = none ↔ ∃ t, i = .trait t := by
  refine ⟨by rw [h.normal], fun i => ?_⟩
  cases i <;> simp [World.image]

/-- The operations of a handler are those of the source, body and all. The block only stops being about an
effect. -/
theorem handler_kept {w : World} {m} {i : ImplItem} (handler : i.ty.text ≠ w.owner) :
    ∃ t, w.image m (.impl i) = some (.impl { i with traitPath := t }) := by
  simp only [World.image, beq_iff_eq, ite_eq_right handler]
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A state implementation always goes through the client substitution. -/
theorem client_image {w : World} {m} {i : ImplItem} (client : i.ty.text = w.owner) :
    w.image m (.impl i) = some (.impl { i with traitPath := none, items := i.items.map w.body }) := by
  simp [World.image, client]

/-- Outside the state, implementations and selected model, only a constant's
type can change. Its initializer is kept verbatim. -/
theorem elsewhere {w : World} {m} {i : Item} (h : match i with
    | .trait _ => False
    | .struct s => s.name.text ≠ w.owner
    | .impl i => i.traitPath = none ∧ i.ty.text ≠ w.owner
    | .model x => x.name.text ≠ m
    | _ => True) : w.image m i = some (match i with
      | .const c => .const { c with ty := w.fieldType deep c.ty }
      | _ => i) := by
  cases i <;> simp_all [World.image]

/-- In the state, a function that is no action does not change, and an action keeps its signature. -/
theorem body_kept {w : World} {f : FnItem} :
    (f.kind = .fn → w.body f = f) ∧ { w.body f with body := f.body } = f := by
  constructor
  · intro h
    simp only [World.body, h]
  · unfold World.body
    split <;> rfl

/-! ## The operations in the table -/

/-- Is this action an operation of a bound effect, in its handler? A constructor is none. -/
def Normal.operation (n : Normal) (c : Callable) : Bool :=
  n.bindings.any fun b => b.handler == c.owner && n.effects.any fun e =>
    e.name == b.effect && e.ops.any fun o => !o.ctor && o.name == c.item.name.text

/-- The actions of a graph, in the order of the loader. -/
def actionsOf (g : Graph) : List Callable :=
  match SourceSem.entryItems g with
  | .ok (_, all) => callablesOf true (all.filter (!isTest ·))
  | _ => []

/-- The places of the operations in the table of actions. -/
def Normal.operations (n : Normal) (g : Graph) : List Nat :=
  ((actionsOf g).zipIdx.filter (n.operation ·.1)).map (·.2)

theorem constPass_acts {env} : ∀ {gs later env' rest}, constPass env gs later = .ok (env', rest) →
    env'.acts = env.acts := by
  intro gs
  induction gs generalizing env with
  | nil => intro later env' rest h; cases h; rfl
  | cons g gs ih =>
    intro later env' rest h
    unfold constPass at h
    split at h
    · split at h <;> first | exact ih h | contradiction
    dsimp only at h
    split at h <;> try contradiction
    · exact (ih h :)
    · split at h
      · exact (ih h :)
      · cases h

theorem constants_acts : ∀ {n env gs env'}, constants n env gs = .ok env' → env'.acts = env.acts
  | n, env, [], env', h => by cases n <;> (cases h; rfl)
  | 0, _, _ :: _, _, h => by cases h
  | n + 1, env, g :: gs, env', h => by
    obtain ⟨⟨mid, rest⟩, pass, h⟩ := Load.bind_ok (show (constPass env (g :: gs) [] >>= _) = _ from h)
    exact (constants_acts h).trans (constPass_acts pass)

/-- The table has the actions of the source, in its order. -/
theorem environment_acts {items es gs env} (h : environment items es = .ok (gs, env)) :
    env.acts = callablesOf true items := by
  unfold environment at h
  obtain ⟨gs', _, h⟩ := Load.bind_ok h
  obtain ⟨ds, _, h⟩ := Load.bind_ok h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨env₁, un, h⟩ := Load.bind_ok h
  obtain ⟨env₂, cs, h⟩ := Load.bind_ok h
  cases h
  have first : env₁.acts = callablesOf true items := by
    have un := Load.of_ok un
    unfold unreserved at un
    dsimp only at un
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at un
    repeat' first | contradiction | (cases un; rfl) | split at un
  rw [constants_acts cs]
  split <;> exact first

theorem reads_acts {plan m env owner} (h : Reads plan m env owner) :
    env.acts = actionsOf plan.view.graph := by
  obtain ⟨_, all, items, _, _, _, _, _, _, unit, rfl, _, scope, _⟩ := h
  rw [environment_acts scope]
  simp only [actionsOf, unit]

theorem nth_get {α} : ∀ (xs : List α) (i : Nat), nth xs i = xs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => nth_get xs i

/-- The places are those of the operations, all of them and nothing else. -/
theorem operations_named {n : Normal} {plan m env owner} (h : Reads plan m env owner) (i : Nat) :
    i ∈ n.operations plan.view.graph ↔ ∃ c, nth env.acts i = some c ∧ n.operation c = true := by
  rw [reads_acts h]
  simp only [Normal.operations, List.mem_map, List.mem_filter, nth_get]
  constructor
  · rintro ⟨⟨c, j⟩, ⟨k, is⟩, rfl⟩
    exact ⟨c, List.mk_mem_zipIdx_iff_getElem?.mp k, is⟩
  · rintro ⟨c, k, is⟩
    exact ⟨(c, i), ⟨List.mk_mem_zipIdx_iff_getElem?.mpr k, is⟩, rfl⟩

/-- An entry of the table of actions is compiled from the action at its place. -/
def FromSource (env : Env) : Entry × (Core ⊕ Act) → Prop
  | ((_, i), .inr a) => ∃ c, nth env.acts i = some c ∧ compileAct env c = .ok a
  | _ => True

theorem reached_source {env} : ∀ {n es done out}, reached env n es done = .ok out →
    (∀ x ∈ done, FromSource env x) → ∀ x ∈ out, FromSource env x := by
  intro n
  induction n with
  | zero =>
    intro es done out h
    cases es with
    | nil => cases h; exact id
    | cons => cases h
  | succ n ih =>
    intro es done out h all
    cases es with
    | nil => cases h; exact all
    | cons e es =>
      unfold reached at h
      simp only [Bind.bind, Except.bind] at h
      split at h
      · exact ih h all
      split at h
      · split at h <;> try contradiction
        rename_i c at_
        split at h <;> try contradiction
        rename_i a compiled
        refine ih h fun x m => ?_
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨c, at_, compiled⟩
        · exact all x m
      · split at h <;> try contradiction
        split at h <;> try contradiction
        refine ih h fun x m => ?_
        rcases List.mem_cons.mp m with rfl | m
        · trivial
        · exact all x m

theorem link_source {env roots linked} (h : V11.link env roots = .ok linked) {i a}
    (at_ : nth linked.acts i = some a) :
    a = .unused ∨ ∃ c, nth env.acts i = some c ∧ compileAct env c = .ok a := by
  unfold V11.link at h
  obtain ⟨done, r, h⟩ := bind_link h
  cases h
  have all := reached_source r (by simp)
  simp only [nth_get, List.getElem?_map, Option.map_eq_some_iff] at at_
  obtain ⟨j, k, e⟩ := at_
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp k
  simp only [List.getElem_range] at e
  split at e
  · rename_i b found
    subst e
    simp only [Option.map_eq_some_iff] at found
    obtain ⟨⟨⟨t, j⟩, y⟩, found, rfl⟩ := found
    have same := List.find?_some found
    simp only [sameEntry, Bool.and_eq_true] at same
    have := all _ (List.mem_of_find?_eq_some found)
    rw [← Nat.eq_of_beq_eq_true same.2] at this
    exact .inr this
  · exact .inl e.symm
where
  bind_link {α β} {x : M α} {f : α → M β} {b} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
    cases x with
    | ok a => exact ⟨a, rfl, h⟩
    | error => cases h

theorem loadWith_table {plan m extra p is} (h : loadWith plan m extra = .ok (p, is)) :
    ∃ env owner, Reads plan m env owner ∧ ∃ roots linked, V11.link env roots = .ok linked ∧
      p.prog.acts = linked.acts := by
  obtain ⟨env, owner, reads, _⟩ := loadWith_reads h
  refine ⟨env, owner, reads, ?_⟩
  obtain ⟨_, all, items, model, _, _, _, _, _, unit, rfl, chosen, scope, _⟩ := reads
  unfold loadWith at h
  obtain ⟨⟨_, all'⟩, unit', h⟩ := Load.bind_ok h
  cases unit.symm.trans (ofRes_ok unit')
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨model', chosen', h⟩ := Load.bind_ok h
  cases chosen.symm.trans (ofRes_ok chosen')
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨⟨_, env'⟩, scope', h⟩ := Load.bind_ok h
  cases scope.symm.trans scope'
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  split at h <;> try contradiction
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  split at h <;> try contradiction
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨linked, table, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  split at h <;> try contradiction
  cases h
  exact ⟨_, linked, linkModel_link (Load.of_ok table), rfl⟩

/-- **The table runs the source.** An action of the program at the place of a callable is what that callable
compiles to, or no step reaches it. With `operations_named` that says which bodies are the operations. -/
theorem compiled_act {plan m extra p is} (h : loadWith plan m extra = .ok (p, is)) :
    ∃ env owner, Reads plan m env owner ∧ ∀ i a, nth p.prog.acts i = some a →
      a = .unused ∨ ∃ c, nth env.acts i = some c ∧ compileAct env c = .ok a := by
  obtain ⟨env, owner, reads, roots, linked, table, same⟩ := loadWith_table h
  exact ⟨env, owner, reads, fun i a at_ => link_source table (same ▸ at_)⟩

/-! ## The places of the settings -/

/-- `behaviorOf` admits at most one local spec, with just init and next. The linker
splices both in its place. The extra slot has no entry of its own in the model. -/
def Normal.retained (n : Normal) (j : Nat) : Option Nat :=
  let p := n.entries.findIdx fun | .spec .. => true | _ => false
  if j = p + 1 then none else some (if p < j then j - 1 else j)

/-- A setting of the normal model, by its key and place, at the place that it has in the source. -/
def Normal.locate (n : Normal) : String × Nat → Option (String × Nat)
  | (k, j) => (n.retained j).bind fun t => match n.entries[t]?, n.kept[t]? with
    | some (.set k' _ _), some i => if k'.text == k then some (k, i) else none
    | _, _ => none

/-- The scope in the terms of the source. A pending refinement has no reading here. -/
def Normal.scope (n : Normal) : Coverage → Option Coverage
  | .full => some .full
  | .projected excluded [] => (excluded.mapM n.locate).map (.projected · [])
  | .projected _ (_ :: _) => none

/-- The settings that constrain the search, in the terms of the source. -/
def Normal.limits (n : Normal) (c : Context) : Option (List (String × Nat)) :=
  c.constraints.mapM fun k => n.locate k.source.setting

/-- A place that `locate` gives has the setting of that key in the source. -/
theorem located {g m n f x w} (h : Normalizes g m n f x w) {s k i} (at_ : n.locate s = some (k, i)) :
    k = s.1 ∧ (n.retained s.2).bind (n.kept[·]?) = some i ∧
      ∃ key v span, x.entries[i]? = some (.set key v span) ∧ key.text = k := by
  obtain ⟨k', j⟩ := s
  unfold Normal.locate at at_
  obtain ⟨t, index, at_⟩ := Option.bind_eq_some_iff.mp at_
  split at at_ <;> try contradiction
  rename_i key v span i' e place
  split at at_ <;> try contradiction
  rename_i same
  cases at_
  refine ⟨rfl, Option.bind_eq_some_iff.mpr ⟨t, index, place⟩, key, v, span, ?_, eq_of_beq same⟩
  rw [(settings h).2.2.2.1 t, place] at e
  exact e

/-- What a claim leaves out is a setting of the source at that place, and a claim that leaves nothing out is
about a program that leaves nothing out. -/
theorem scope_full {n : Normal} {s} (h : n.scope s = some .full) : s = .full := by
  unfold Normal.scope at h
  split at h
  · rfl
  · cases e : (List.mapM n.locate _ : Option _) with
    | none => rw [e] at h; cases h
    | some => rw [e] at h; cases h
  · cases h

theorem mapM_some {α β} {f : α → Option β} : ∀ {xs : List α} {ys}, xs.mapM f = some ys →
    ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h => by cases h; simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, one, zs, more, rfl⟩ := h
    intro z m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨x, List.mem_cons_self, one⟩
    · obtain ⟨u, i, e⟩ := mapM_some more z m
      exact ⟨u, List.mem_cons_of_mem _ i, e⟩

theorem scope_settings {g m n f x w} (h : Normalizes g m n f x w) {s ex pending}
    (at_ : n.scope s = some (.projected ex pending)) : pending = [] ∧ ∀ k i, (k, i) ∈ ex →
      ∃ key v span, x.entries[i]? = some (.set key v span) ∧ key.text = k := by
  unfold Normal.scope at at_
  split at at_
  · cases at_
  · simp only [Option.map_eq_some_iff, Coverage.projected.injEq] at at_
    obtain ⟨ys, e, rfl, rfl⟩ := at_
    refine ⟨rfl, fun k i m => ?_⟩
    obtain ⟨_, _, e⟩ := mapM_some e _ m
    exact (located h e).2.2
  · cases at_

/-! ## The verdicts -/

/-- Nothing that follows an operation can disable the step, in the program that runs. -/
def Normal.commits (n : Normal) (m : String) (c : Context) : Bool :=
  match prepare n.graph m with
  | .ok (plan, _) => committed c.base.prog (n.operations plan.view.graph)
  | .error _ => false

/-- Model `m` of `g` reads as the program `c` of its normal form `n`. The scope is that of the source. -/
structure BoundH (g : Graph) (m : String) (scope : Coverage) (n : Normal) (c : Context) : Prop where
  normal : normalize g m = .ok n
  read : readC n.graph m = .ok c
  scope : n.scope c.base.scope = some scope
  limits : (n.limits c).isSome = true
  commits : n.commits m c = true

/-- The model is safe with its handlers in place, within its constraints and the stated scope. -/
def SafeH (g : Graph) (m : String) (scope : Coverage) : Prop :=
  ∃ n c, BoundH g m scope n c ∧ c.Safe

def ViolationH (g : Graph) (m : String) (scope : Coverage) (tr : List V) (f : SourceSem.Failure) : Prop :=
  ∃ n c, BoundH g m scope n c ∧ c.Violation tr f

/-- The source fixes the normal form, the program and the scope. -/
theorem BoundH.unique {g m scope scope' n n' c c'} (a : BoundH g m scope n c) (b : BoundH g m scope' n' c') :
    n = n' ∧ c = c' ∧ scope = scope' := by
  cases Except.ok.inj (a.normal.symm.trans b.normal)
  cases Except.ok.inj (a.read.symm.trans b.read)
  exact ⟨rfl, rfl, Option.some.inj (a.scope.symm.trans b.scope)⟩

theorem safeH_iff {g m scope n c} (h : BoundH g m scope n c) : SafeH g m scope ↔ c.Safe := by
  constructor
  · rintro ⟨n', c', b, s⟩
    obtain ⟨_, rfl, _⟩ := b.unique h
    exact s
  · exact fun s => ⟨n, c, h, s⟩

theorem violationH_iff {g m scope n c tr f} (h : BoundH g m scope n c) :
    ViolationH g m scope tr f ↔ c.Violation tr f := by
  constructor
  · rintro ⟨n', c', b, s⟩
    obtain ⟨_, rfl, _⟩ := b.unique h
    exact s
  · exact fun s => ⟨n, c, h, s⟩

theorem BoundH.boundC {g m scope n c} (h : BoundH g m scope n c) : BoundC n.graph m c.base.scope c :=
  ⟨h.read, rfl⟩

/-- **The verdicts are those of `readC` on the normal form**, and of nothing else. -/
theorem safeH_normal {g m scope n c} (h : BoundH g m scope n c) :
    SafeH g m scope ↔ SafeC n.graph m c.base.scope :=
  (safeH_iff h).trans (safeC_iff h.boundC).symm

theorem violationH_normal {g m scope n c tr f} (h : BoundH g m scope n c) :
    ViolationH g m scope tr f ↔ ViolationC n.graph m c.base.scope tr f := by
  rw [violationH_iff h]
  constructor
  · exact fun v => ⟨c, h.boundC, v⟩
  · rintro ⟨d, b, v⟩
    cases Except.ok.inj (b.1.symm.trans h.read)
    exact v

/-- No model has both verdicts, in whatever scope. -/
theorem exclusiveH {g m scope scope' tr f} (s : SafeH g m scope) : ¬ ViolationH g m scope' tr f := by
  rintro ⟨n', c', b', v⟩
  obtain ⟨n, c, b, s⟩ := s
  obtain ⟨rfl, rfl, _⟩ := b.unique b'
  exact exclusiveC ⟨c, b.boundC, s⟩ ⟨c, b.boundC, v⟩

/-- A claim that omits nothing is about the whole model: what the program was read from leaves nothing out,
and every entry of the source is one of the normal model or a binding that was used. -/
theorem recover_full {g m n c} (h : BoundH g m .full n c) : c.base.scope = .full ∧
    ∃ f x w, Normalizes g m n f x w ∧ ∀ (i : Nat) e, x.entries[i]? = some e →
      (∃ j : Nat, n.kept[j]? = some i ∧ n.entries[j]? = some e) ∨ ∃ b ∈ n.bindings, b.position = i ∧ Binds e b := by
  obtain ⟨f, x, w, k⟩ := normalizes_iff.mp h.normal
  refine ⟨scope_full h.scope, f, x, w, k, fun i e at_ => ?_⟩
  rcases accounted k at_ with ⟨_, a⟩ | ⟨_, _, a⟩
  · exact .inl a
  · exact .inr a

/-- **An operation is never taken back.** Its places are those of `operations_named`. Whatever follows one, in
a step or in `init` and at any depth of calls, gives a state, a fault or a gap. -/
theorem BoundH.committed {g m scope n c} (h : BoundH g m scope n c) :
    ∃ plan fs, prepare n.graph m = .ok (plan, fs) ∧ ∀ f args k,
      Follows c.base.prog (n.operations plan.view.graph) (.call f args) k →
        ∀ fuel env, Progress (run c.base.prog fuel env k) := by
  have := h.commits
  unfold Normal.commits at this
  split at this
  · rename_i plan fs p
    exact ⟨plan, fs, p, fun f args k follows => follows_progress this follows⟩
  · cases this

/-! ## No verdict -/

def SilentH (g : Graph) (m : String) : Prop :=
  ∀ scope, ¬ SafeH g m scope ∧ ∀ tr f, ¬ ViolationH g m scope tr f

theorem silentH_of_unbound {g m} (h : ∀ scope n c, ¬ BoundH g m scope n c) : SilentH g m :=
  fun _ => ⟨fun ⟨_, _, b, _⟩ => h _ _ _ b, fun _ _ ⟨_, _, b, _⟩ => h _ _ _ b⟩

/-- A source that breaks the discipline has no verdict. -/
theorem silentH_of_refused {g m why} (h : normalize g m = .error why) : SilentH g m :=
  silentH_of_unbound fun _ _ _ b => by cases h.symm.trans b.normal

/-- Neither has one whose normal form `readC` refuses. -/
theorem silentH_of_unread {g m n} (h : normalize g m = .ok n) (no : (readC n.graph m).toOption.isNone = true) :
    SilentH g m := silentH_of_unbound fun _ _ _ b => by
  cases Except.ok.inj (h.symm.trans b.normal)
  rw [b.read] at no
  cases no

/-- Nor one whose program may take an operation back. -/
theorem silentH_of_uncommitted {g m n c} (h : normalize g m = .ok n) (read : readC n.graph m = .ok c)
    (no : n.commits m c = false) : SilentH g m := silentH_of_unbound fun _ _ _ b => by
  cases Except.ok.inj (h.symm.trans b.normal)
  cases Except.ok.inj (read.symm.trans b.read)
  exact absurd b.commits (by simp [no])

/-- Nor one whose first states are all gaps or not admitted. -/
theorem silentH_of_silent {g m n} (h : normalize g m = .ok n)
    (no : ∀ scope, ¬ SafeC n.graph m scope ∧ ∀ tr f, ¬ ViolationC n.graph m scope tr f) : SilentH g m := by
  refine fun scope => ⟨?_, ?_⟩
  · rintro ⟨n', c, b, s⟩
    cases Except.ok.inj (h.symm.trans b.normal)
    exact (no _).1 ⟨c, b.boundC, s⟩
  · rintro tr f ⟨n', c, b, v⟩
    cases Except.ok.inj (h.symm.trans b.normal)
    exact (no _).2 tr f ⟨c, b.boundC, v⟩

end F0.V11.Handle
