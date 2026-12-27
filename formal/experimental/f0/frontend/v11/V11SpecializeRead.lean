import V11Specialize

/-!
# Models with generic functions and closures

The entry point for a model whose file has generic functions or closures. `specialize` gives an ordinary graph, and
`readC` reads it. `SafeG` and `ViolationG` are the verdicts of `readC` on that graph.

`Specializes` says what the graph is. From it follow

- `settings`: the model is the model of the source, with every entry at its place. So a scope and a constraint name
  the same places as in the source, `expect` among them;
- `declared`: the declarations of the source come first, in their order. Types, constants and models do not change,
  a function changes in its body only, and one without a generic call or a callback not at all;
- `accounted`: a generic function is the only declaration that goes, and it has copies or is listed as idle;
- `made_apart`: whatever is new has a name that no source can have.

This file is a part of the statement. What checks a certificate is in `V11SpecializeCert`, and nothing here may
import it.
-/

namespace F0.V11.Specialize
open Surface
open F0.Canonical (Coverage)

/-! ## The relation -/

/-- The only file of the graph, and the only model of the name in it. -/
structure Selected (g : Graph) (m : String) (f : SourceFile) (x : ModelItem) : Prop where
  file : g.files = [f]
  model : modelsOf m f.ast.items = [x]

/-- `n` is the first-order form of model `m` of `g`: `stay` stands for the declarations of the source, and `made`
follows them. -/
structure Specializes (g : Graph) (m : String) (n : Normal) (f : SourceFile) (x : ModelItem)
    (stay made : List Item) (gen : Gen) : Prop where
  mixed : g.files.all plainFile = false
  selected : Selected g m f x
  once : distinct ((freeOf f.ast.items).generics.map (·.name.text) ++ (freeOf f.ast.items).plain) = true
  /-- Every declaration keeps the rules, whether a step reaches it or not. -/
  admitted : ∀ i ∈ f.ast.items, (freeOf f.ast.items).admits (typeNames f.ast.items) i = .ok ()
  walked : ∃ env, start f.ast.items x = .ok env ∧
    (freeOf f.ast.items).run f.ast.items { env } = .ok ((stay, made), gen)
  normal : n = {
    path := f.path, kept := keptOf f.ast.items, made := made.length, instances := gen.instances
    idle := ((freeOf f.ast.items).generics.map (·.name.text)).filter fun x =>
      !gen.instances.any (·.function == x)
    graph := { g with files := [{ f with ast := ⟨stay ++ made⟩ }] } }

/-- A graph in which there is nothing to do is its own first-order form. -/
def Plain (g : Graph) (n : Normal) : Prop := g.files.all plainFile = true ∧ n = ⟨g.entry, [], 0, [], [], g⟩

theorem checkAll_ok {α} {f : α → Check Unit} : ∀ {xs : List α},
    checkAll f xs = .ok () ↔ ∀ x ∈ xs, f x = .ok ()
  | [] => by simp [checkAll]
  | x :: xs => by
    simp only [checkAll, List.mem_cons, forall_eq_or_imp]
    cases h : f x with
    | error e => simp
    | ok u => simp only [true_and]; exact checkAll_ok

theorem ensure_ok {b why} : ensure b why = .ok () ↔ b = true := by
  unfold ensure
  split <;> simp_all

/-- `specialize` computes the relation and nothing else. -/
theorem specializes_iff {g m n} : specialize g m = .ok n ↔
    Plain g n ∨ ∃ f x stay made gen, Specializes g m n f x stay made gen := by
  constructor
  · intro h
    unfold specialize at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h
    · rename_i plain
      cases h
      exact .inl ⟨plain, rfl⟩
    rename_i mixed
    split at h <;> try contradiction
    rename_i f file
    split at h <;> try contradiction
    rename_i x model
    split at h <;> try contradiction
    rename_i u once
    split at h <;> try contradiction
    rename_i v all
    split at h <;> try contradiction
    rename_i env begin_
    split at h <;> try contradiction
    rename_i r walked
    obtain ⟨⟨stay, made⟩, gen⟩ := r
    cases h
    exact .inr ⟨f, x, stay, made, gen, by simpa using mixed, ⟨file, model⟩, ensure_ok.mp once,
      checkAll_ok.mp all, ⟨env, begin_, walked⟩, rfl⟩
  · rintro (⟨plain, rfl⟩ | ⟨f, x, stay, made, gen, mixed, ⟨file, model⟩, once, all, ⟨env, begin_, walked⟩, rfl⟩)
    · unfold specialize
      simp only [plain, ite_true, Pure.pure, Except.pure]
    · have all := checkAll_ok.mpr all
      have walked' : StateT.run ((freeOf f.ast.items).run f.ast.items) { env } = _ := walked
      unfold specialize
      simp only [mixed, Bool.false_eq_true, ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure]
      simp only [file, model, ensure_ok.mpr once, all, begin_, walked']

/-! ## The walk, step by step -/

theorem run_bind {α β} {x : T α} {f : α → T β} {g r} (h : (x >>= f) g = .ok r) :
    ∃ a g', x g = .ok (a, g') ∧ f a g' = .ok r := by
  simp only [Bind.bind, StateT.bind, Except.bind] at h
  cases e : x g with
  | error => rw [e] at h; cases h
  | ok p => obtain ⟨a, g'⟩ := p; rw [e] at h; exact ⟨a, g', rfl, h⟩

theorem run_pure {α} {a b : α} {g g' : Gen} (h : (pure a : T α) g = .ok (b, g')) : b = a ∧ g' = g := by
  cases h
  exact ⟨rfl, rfl⟩

theorem run_need {ok why} {g : Gen} {u g'} (h : need ok why g = .ok (u, g')) : ok = true ∧ g' = g := by
  unfold need at h
  split at h
  · cases h
    exact ⟨by assumption, rfl⟩
  · cases h

theorem run_check {α} {x : Check α} {a} {g g' : Gen} (h : check x g = .ok (a, g')) : x = .ok a ∧ g' = g := by
  cases x with
  | ok => obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨rfl, rfl⟩
  | error => cases h

/-- The lists have one length, and the relation holds place by place. -/
def Each {α β} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Each R as bs
  | _, _ => False

theorem Each.at {α β} {R : α → β → Prop} : ∀ {as bs}, Each R as bs →
    as.length = bs.length ∧ ∀ (j : Nat) a, as[j]? = some a → ∃ b, bs[j]? = some b ∧ R a b
  | [], [], _ => by simp
  | a :: as, b :: bs, ⟨r, h⟩ => by
    obtain ⟨len, all⟩ := h.at
    refine ⟨by simp [len], fun j c at_ => ?_⟩
    cases j with
    | zero => cases at_; exact ⟨b, rfl, r⟩
    | succ j => exact all j c at_
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- What becomes of a function: only its body may change, and not without a reason. -/
def FnImage (w : Free) (f f' : FnItem) : Prop := { f' with body := f.body } = f ∧ (w.plainFn f = true → f' = f)

/-- What becomes of a declaration that stays. -/
def Image (w : Free) : Item → Item → Prop
  | .fn f, i => ∃ f', i = .fn f' ∧ FnImage w f f'
  | .impl b, i => ∃ b', i = .impl b' ∧ { b' with items := b.items } = b ∧ Each (FnImage w) b.items b'.items
  | i, i' => i' = i

theorem inside_ok {x t} {g : Gen} {r} (h : inside x t g = .ok r) : t g = .ok r := by
  unfold inside at h
  split at h <;> first | (cases h; assumption) | cases h

theorem fn_image {w : Free} {owner f} {g : Gen} {f' g'} (h : w.fn owner f g = .ok (f', g')) : FnImage w f f' := by
  unfold Free.fn at h
  split at h
  · obtain ⟨rfl, _⟩ := run_pure h
    exact ⟨rfl, fun _ => rfl⟩
  · rename_i no
    refine ⟨?_, fun yes => (no (by simp [yes])).elim⟩
    have h := inside_ok h
    unfold Ctx.fn at h
    obtain ⟨_, _, _, h⟩ := run_bind h
    obtain ⟨_, _, _, h⟩ := run_bind h
    obtain ⟨_, _, _, h⟩ := run_bind h
    obtain ⟨_, _, _, h⟩ := run_bind h
    obtain ⟨rfl, _⟩ := run_pure h
    rfl

theorem mapM_each {α β} {R : α → β → Prop} {f : α → T β} (one : ∀ a g b g', f a g = .ok (b, g') → R a b) :
    ∀ {as g bs g'}, as.mapM f g = .ok (bs, g') → Each R as bs
  | [], g, bs, g', h => by
    rw [List.mapM_nil] at h
    obtain ⟨rfl, _⟩ := run_pure h
    trivial
  | a :: as, g, bs, g', h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, _, first, h⟩ := run_bind h
    obtain ⟨cs, _, more, h⟩ := run_bind h
    obtain ⟨rfl, _⟩ := run_pure h
    exact ⟨one _ _ _ _ first, mapM_each one more⟩

theorem item_image {w : Free} {i} {g : Gen} {o g'} (h : w.item i g = .ok (o, g')) :
    (isGeneric i = true ∧ o = none) ∨ (isGeneric i = false ∧ ∃ i', o = some i' ∧ Image w i i') := by
  unfold Free.item at h
  split at h
  · rename_i f
    split at h
    · rename_i many
      obtain ⟨rfl, _⟩ := run_pure h
      exact .inl ⟨many, rfl⟩
    · rename_i none
      obtain ⟨f', _, one, h⟩ := run_bind h
      obtain ⟨rfl, _⟩ := run_pure h
      exact .inr ⟨by simpa [isGeneric] using none, _, rfl, f', rfl, fn_image one⟩
  · rename_i b
    obtain ⟨fs, _, all, h⟩ := run_bind h
    obtain ⟨rfl, _⟩ := run_pure h
    exact .inr ⟨rfl, _, rfl, _, rfl, rfl, mapM_each (R := FnImage w) (fun _ _ _ _ => fn_image) all⟩
  · rename_i no no'
    obtain ⟨rfl, _⟩ := run_pure h
    refine .inr ⟨?_, i, rfl, ?_⟩
    · cases i <;> first | rfl | exact absurd rfl (no _)
    · cases i <;> first | rfl | exact absurd rfl (no _) | exact absurd rfl (no' _)

theorem items_image {w : Free} : ∀ {is} {g : Gen} {out g'}, w.items is g = .ok (out, g') →
    Each (Image w) (is.filter (!isGeneric ·)) out
  | [], g, out, g', h => by
    obtain ⟨rfl, _⟩ := run_pure h
    trivial
  | i :: is, g, out, g', h => by
    unfold Free.items at h
    obtain ⟨o, _, one, h⟩ := run_bind h
    obtain ⟨more, _, rest, h⟩ := run_bind h
    obtain ⟨rfl, _⟩ := run_pure h
    have rest := items_image rest
    rcases item_image one with ⟨is, rfl⟩ | ⟨is, i', rfl, image⟩
    · simpa [is] using rest
    · simpa [is] using ⟨image, rest⟩

/-- What the end of the walk has checked. -/
theorem run_made {w : Free} {is} {g : Gen} {stay made gen} (h : w.run is g = .ok ((stay, made), gen)) :
    Each (Image w) (is.filter (!isGeneric ·)) stay ∧
      (∀ i ∈ made, ∃ x, madeName i = some x ∧ written x = false) ∧
      (∃ before copies, made = before ++ copies ∧ copies.filterMap madeName = gen.instances.map (·.name)) ∧
      ∀ f ∈ w.generics, gen.instances.countP (·.function == f.name.text) ≤ maxInstances := by
  unfold Free.run at h
  obtain ⟨stay', _, items, h₁⟩ := run_bind h
  obtain ⟨copies, g₁, _, h₂⟩ := run_bind h₁
  obtain ⟨g₂, g₃, got, h₃⟩ := run_bind h₂
  cases got
  obtain ⟨before, g₄, makes, h₄⟩ := run_bind h₃
  obtain ⟨_, rfl⟩ := run_check makes
  obtain ⟨_, _, n₁, h₅⟩ := run_bind h₄
  obtain ⟨names, rfl⟩ := run_need n₁
  obtain ⟨_, _, n₂, h₆⟩ := run_bind h₅
  obtain ⟨match_, rfl⟩ := run_need n₂
  obtain ⟨_, _, n₃, h₇⟩ := run_bind h₆
  obtain ⟨few, rfl⟩ := run_need n₃
  obtain ⟨e, rfl⟩ := run_pure h₇
  cases e
  refine ⟨items_image items, fun i m => ?_, ⟨before, copies, rfl, eq_of_beq match_⟩, fun f m => ?_⟩
  · have := List.all_eq_true.mp names i m
    cases e : madeName i with
    | none => rw [e] at this; cases this
    | some x => rw [e] at this; exact ⟨x, rfl, by simpa using this⟩
  · exact Nat.le_of_ble_eq_true (List.all_eq_true.mp few f m)

theorem Specializes.made_ok {g m n f x stay made gen} (h : Specializes g m n f x stay made gen) :
    Each (Image (freeOf f.ast.items)) (f.ast.items.filter (!isGeneric ·)) stay ∧
      (∀ i ∈ made, ∃ x, madeName i = some x ∧ written x = false) ∧
      (∃ before copies, made = before ++ copies ∧ copies.filterMap madeName = gen.instances.map (·.name)) ∧
      ∀ f' ∈ (freeOf f.ast.items).generics,
        gen.instances.countP (·.function == f'.name.text) ≤ maxInstances := by
  obtain ⟨_, _, walked⟩ := h.walked
  exact run_made walked

/-! ## What is kept -/

/-- The form belongs to the same entry, root and list of models, and to the same file. -/
theorem identity {g m n} (h : specialize g m = .ok n) :
    n.graph.entry = g.entry ∧ n.graph.root = g.root ∧ n.graph.models = g.models ∧
      n.graph.lowered = g.lowered ∧ n.graph.files.map (·.path) = g.files.map (·.path) ∧
      n.graph.files.map (·.module) = g.files.map (·.module) := by
  rcases specializes_iff.mp h with ⟨_, rfl⟩ | ⟨f, x, stay, made, gen, k⟩
  · simp
  · simp [k.normal, k.selected.file]

/-- Where there is nothing to do, the graph stays as it is. -/
theorem specialize_plain {g m} (h : g.files.all plainFile = true) :
    ∃ n, specialize g m = .ok n ∧ n.graph = g := ⟨_, specializes_iff.mpr (.inl ⟨h, rfl⟩), rfl⟩

theorem modelsOf_append (m : String) (xs ys : List Item) :
    modelsOf m (xs ++ ys) = modelsOf m xs ++ modelsOf m ys := List.filterMap_append

theorem modelsOf_image {w : Free} {m} : ∀ {is out}, Each (Image w) is out → modelsOf m out = modelsOf m is
  | [], [], _ => rfl
  | i :: is, o :: out, ⟨one, rest⟩ => by
    rw [← List.singleton_append (l := out), ← List.singleton_append (l := is), modelsOf_append, modelsOf_append,
      modelsOf_image rest]
    congr 1
    cases i with
    | fn f => obtain ⟨_, rfl, _⟩ := one; rfl
    | impl b => obtain ⟨_, rfl, _⟩ := one; rfl
    | _ => cases one; rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem modelsOf_stays (m : String) : ∀ is : List Item, modelsOf m (is.filter (!isGeneric ·)) = modelsOf m is
  | [] => rfl
  | i :: is => by
    have ih := modelsOf_stays m is
    cases e : isGeneric i with
    | false =>
      simp only [List.filter_cons, e, Bool.not_false, ite_true]
      rw [← List.singleton_append, ← List.singleton_append (l := is), modelsOf_append, modelsOf_append, ih]
    | true =>
      simp only [List.filter_cons, e, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [ih, ← List.singleton_append (l := is), modelsOf_append]
      cases i with
      | fn f => rfl
      | _ => cases e

theorem modelsOf_made {m} : ∀ {is : List Item}, (∀ i ∈ is, ∃ x, madeName i = some x ∧ written x = false) →
    modelsOf m is = []
  | [], _ => rfl
  | i :: is, h => by
    rw [← List.singleton_append, modelsOf_append, modelsOf_made fun i m => h i (List.mem_cons_of_mem _ m)]
    obtain ⟨_, e, _⟩ := h i List.mem_cons_self
    cases i <;> first | rfl | cases e

/-- **The model does not change.** The form has one model of the name, and it is the model of the source: every
entry, read or left out, is at its place. -/
theorem settings {g m n f x stay made gen} (h : Specializes g m n f x stay made gen) :
    ∃ f', Selected n.graph m f' x := by
  obtain ⟨image, fresh, _⟩ := h.made_ok
  refine ⟨{ f with ast := ⟨stay ++ made⟩ }, by rw [h.normal], ?_⟩
  dsimp only
  rw [modelsOf_append, modelsOf_image image, modelsOf_stays, modelsOf_made fresh, List.append_nil]
  exact h.selected.model

theorem kept_items (is : List Item) :
    is.filter (!isGeneric ·) = (is.zipIdx.filter (!isGeneric ·.1)).map (·.1) := by
  conv => lhs; rw [← List.zipIdx_map_fst 0 is]
  rw [List.filter_map]
  rfl

theorem kept_at (is : List Item) (j : Nat) :
    (is.filter (!isGeneric ·))[j]? = ((keptOf is)[j]?).bind (is[·]?) := by
  rw [kept_items, keptOf, List.getElem?_map, List.getElem?_map]
  cases h : (is.zipIdx.filter (!isGeneric ·.1))[j]? with
  | none => rfl
  | some p =>
    have := (List.mem_filter.mp (List.mem_of_getElem? h)).1
    simp [List.mk_mem_zipIdx_iff_getElem?.mp this]

/-- The declarations of the form are those that stay, each the image of the one at the place that `kept` gives, and
then the made ones. `kept` is increasing. -/
theorem declared {g m n f x stay made gen} (h : Specializes g m n f x stay made gen) :
    n.graph.files = [{ f with ast := ⟨stay ++ made⟩ }] ∧ n.path = f.path ∧ n.made = made.length ∧
      stay.length = n.kept.length ∧ n.kept.Pairwise (· < ·) ∧
      ∀ (j : Nat) k, n.kept[j]? = some k → ∃ i i', f.ast.items[k]? = some i ∧ stay[j]? = some i' ∧
        Image (freeOf f.ast.items) i i' := by
  obtain ⟨len, all⟩ := h.made_ok.1.at
  have kept : n.kept = keptOf f.ast.items := by rw [h.normal]
  refine ⟨by rw [h.normal], by rw [h.normal], by rw [h.normal], ?_, ?_, fun j k at_ => ?_⟩
  · rw [← len, kept, kept_items, keptOf, List.length_map, List.length_map]
  · rw [kept, keptOf]
    have all : (f.ast.items.zipIdx.map (·.2)).Pairwise (· < ·) := by
      rw [List.zipIdx_map_snd]
      exact List.pairwise_lt_range'
    exact all.sublist (List.filter_sublist.map _)
  · have same := kept_at f.ast.items j
    rw [← kept, at_] at same
    have lt : j < (f.ast.items.filter (!isGeneric ·)).length := by
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp at_
      rwa [kept, keptOf, List.length_map, ← List.length_map (f := (·.1)), ← kept_items] at lt
    have some_ := List.getElem?_eq_getElem lt
    obtain ⟨i', e, r⟩ := all j _ some_
    exact ⟨_, i', by rw [some_] at same; exact same.symm, e, r⟩

/-- **Nothing vanishes.** A declaration of the source stays, or it is a generic function, and then it has a copy or
is listed as idle. -/
theorem accounted {g m n f x stay made gen} (h : Specializes g m n f x stay made gen) {k : Nat} {i}
    (at_ : f.ast.items[k]? = some i) :
    (isGeneric i = false ∧ ∃ j : Nat, n.kept[j]? = some k) ∨
      ∃ d, i = .fn d ∧ d.typeParams.isEmpty = false ∧
        (d.name.text ∈ n.idle ∨ ∃ c ∈ n.instances, c.function = d.name.text) := by
  cases is : isGeneric i with
  | false =>
    have m : (i, k) ∈ f.ast.items.zipIdx.filter (!isGeneric ·.1) :=
      List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr at_, by simp [is]⟩
    obtain ⟨j, e⟩ := List.getElem?_of_mem m
    exact .inl ⟨rfl, j, by simp only [h.normal, keptOf, List.getElem?_map, e, Option.map_some]⟩
  | true =>
    cases i with
    | fn d =>
      have many : d.typeParams.isEmpty = false := by simpa [isGeneric] using is
      refine .inr ⟨d, rfl, many, ?_⟩
      by_cases c : ∃ c ∈ n.instances, c.function = d.name.text
      · exact .inr c
      · refine .inl ?_
        simp only [h.normal] at c ⊢
        have at_ := List.mem_of_getElem? at_
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d, ?_, rfl⟩, ?_⟩
        · simp only [freeOf, List.mem_filter, List.mem_filterMap]
          exact ⟨⟨_, at_, rfl⟩, by simp [many]⟩
        · simpa using c
    | _ => cases is

/-- **Nothing is confused.** What is made is a type or a function, with a name that `admits` lets no source have. -/
theorem made_apart {g m n f x stay made gen} (h : Specializes g m n f x stay made gen) :
    ∀ i ∈ made, ∃ x, madeName i = some x ∧ written x = false := h.made_ok.2.1

/-- The last declarations are the copies, one for each instance and in their order. -/
theorem copies {g m n f x stay made gen} (h : Specializes g m n f x stay made gen) :
    ∃ before copies, made = before ++ copies ∧ copies.filterMap madeName = n.instances.map (·.name) := by
  rw [h.normal]
  exact h.made_ok.2.2.1

/-- No generic function has more copies than Rust allows. -/
theorem limited {g m n f x stay made gen} (h : Specializes g m n f x stay made gen) :
    ∀ d ∈ (freeOf f.ast.items).generics, n.instances.countP (·.function == d.name.text) ≤ 128 := by
  rw [h.normal]
  exact h.made_ok.2.2.2

/-- A new copy is within both limits, exactly as `check_mono_limits` has them. -/
theorem withinLimits_iff {env copies args} : withinLimits env copies args = true ↔
    copies < 128 ∧ args.foldl (spend env 256) 256 ≠ 0 := by
  have b : ∀ a b : Nat, Nat.beq a b = false ↔ a ≠ b := fun a b => by
    rw [← Bool.not_eq_true]
    exact not_congr ⟨Nat.eq_of_beq_eq_true, fun e => e ▸ Nat.beq_refl a⟩
  simp only [withinLimits, maxInstances, maxNodes, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', b]

/-! ## The entry point -/

/-- Model `m` of `g` reads as the program `c` of its first-order form `n`. By `settings` the places in the scope are
those of the source. -/
structure BoundG (g : Graph) (m : String) (scope : Coverage) (n : Normal) (c : Context) : Prop where
  normal : specialize g m = .ok n
  read : readC n.graph m = .ok c
  scope : c.base.scope = scope

/-- The model is safe within its constraints and the stated scope. -/
def SafeG (g : Graph) (m : String) (scope : Coverage) : Prop := ∃ n c, BoundG g m scope n c ∧ c.Safe

def ViolationG (g : Graph) (m : String) (scope : Coverage) (tr : List V) (f : SourceSem.Failure) : Prop :=
  ∃ n c, BoundG g m scope n c ∧ c.Violation tr f

/-- The source fixes the first-order form, the program and the scope. -/
theorem BoundG.unique {g m scope scope' n n' c c'} (a : BoundG g m scope n c) (b : BoundG g m scope' n' c') :
    n = n' ∧ c = c' ∧ scope = scope' := by
  cases Except.ok.inj (a.normal.symm.trans b.normal)
  cases Except.ok.inj (a.read.symm.trans b.read)
  exact ⟨rfl, rfl, a.scope.symm.trans b.scope⟩

theorem BoundG.boundC {g m scope n c} (h : BoundG g m scope n c) : BoundC n.graph m scope c := ⟨h.read, h.scope⟩

theorem safeG_iff {g m scope n c} (h : BoundG g m scope n c) : SafeG g m scope ↔ c.Safe := by
  constructor
  · rintro ⟨n', c', b, s⟩
    obtain ⟨_, rfl, _⟩ := b.unique h
    exact s
  · exact fun s => ⟨n, c, h, s⟩

theorem violationG_iff {g m scope n c tr f} (h : BoundG g m scope n c) :
    ViolationG g m scope tr f ↔ c.Violation tr f := by
  constructor
  · rintro ⟨n', c', b, s⟩
    obtain ⟨_, rfl, _⟩ := b.unique h
    exact s
  · exact fun s => ⟨n, c, h, s⟩

/-- **The verdicts are those of `readC` on the first-order form**, and of nothing else. -/
theorem safeG_normal {g m scope n} (h : specialize g m = .ok n) : SafeG g m scope ↔ SafeC n.graph m scope := by
  constructor
  · rintro ⟨n', c, b, s⟩
    cases Except.ok.inj (h.symm.trans b.normal)
    exact ⟨c, b.boundC, s⟩
  · rintro ⟨c, b, s⟩
    exact ⟨n, c, ⟨h, b.1, b.2⟩, s⟩

theorem violationG_normal {g m scope n tr f} (h : specialize g m = .ok n) :
    ViolationG g m scope tr f ↔ ViolationC n.graph m scope tr f := by
  constructor
  · rintro ⟨n', c, b, s⟩
    cases Except.ok.inj (h.symm.trans b.normal)
    exact ⟨c, b.boundC, s⟩
  · rintro ⟨c, b, s⟩
    exact ⟨n, c, ⟨h, b.1, b.2⟩, s⟩

/-- Where `readC` has a verdict on the source itself, this is the same one. -/
theorem safeG_plain {g m scope} (h : g.files.all plainFile = true) : SafeG g m scope ↔ SafeC g m scope := by
  obtain ⟨n, e, same⟩ := specialize_plain (m := m) h
  rw [safeG_normal e, same]

theorem violationG_plain {g m scope tr f} (h : g.files.all plainFile = true) :
    ViolationG g m scope tr f ↔ ViolationC g m scope tr f := by
  obtain ⟨n, e, same⟩ := specialize_plain (m := m) h
  rw [violationG_normal e, same]

/-- No model has both verdicts, in whatever scope. -/
theorem exclusiveG {g m scope scope' tr f} (s : SafeG g m scope) : ¬ ViolationG g m scope' tr f := by
  obtain ⟨n, _, b, _⟩ := id s
  rw [violationG_normal b.normal]
  exact exclusiveC ((safeG_normal b.normal).mp s)

/-! ## No verdict -/

def SilentG (g : Graph) (m : String) : Prop :=
  ∀ scope, ¬ SafeG g m scope ∧ ∀ tr f, ¬ ViolationG g m scope tr f

theorem silentG_of_unbound {g m} (h : ∀ scope n c, ¬ BoundG g m scope n c) : SilentG g m :=
  fun _ => ⟨fun ⟨_, _, b, _⟩ => h _ _ _ b, fun _ _ ⟨_, _, b, _⟩ => h _ _ _ b⟩

/-- A source that this file refuses has no verdict. -/
theorem silentG_of_refused {g m why} (h : specialize g m = .error why) : SilentG g m :=
  silentG_of_unbound fun _ _ _ b => by cases h.symm.trans b.normal

/-- Neither has one whose first-order form `readC` refuses. -/
theorem silentG_of_unread {g m n} (h : specialize g m = .ok n) (no : (readC n.graph m).toOption.isNone = true) :
    SilentG g m := silentG_of_unbound fun _ _ _ b => by
  cases Except.ok.inj (h.symm.trans b.normal)
  rw [b.read] at no
  cases no

/-- Nor one whose first states are all gaps or not admitted. -/
theorem silentG_of_silent {g m n} (h : specialize g m = .ok n)
    (no : ∀ scope, ¬ SafeC n.graph m scope ∧ ∀ tr f, ¬ ViolationC n.graph m scope tr f) : SilentG g m :=
  fun scope => ⟨fun s => (no scope).1 ((safeG_normal h).mp s),
    fun tr f v => (no scope).2 tr f ((violationG_normal h).mp v)⟩

end F0.V11.Specialize