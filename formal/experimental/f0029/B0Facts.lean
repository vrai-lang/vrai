import B0Projection

namespace F0029.B0
open Surface Rules

instance : LawfulMonad Rules := LawfulMonad.mk' Rules
  (by
    intro α x
    change thenDo (fun a => done (id a)) x = x
    induction x with
    | done | stop => rfl
    | check _ _ ih => exact congrArg (check _) ih)
  (by intros; rfl)
  (by
    intro α β γ x f g
    change thenDo g (thenDo f x) = thenDo (fun a => thenDo g (f a)) x
    induction x with
    | done | stop => rfl
    | check _ _ ih => exact congrArg (check _) ih)

theorem pure_iff {a b : α} : (pure a : Rules α).Yields b ↔ a = b := by
  change Yields (.done a) b ↔ _
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .done

theorem stop_iff {r} {b : α} : Yields (.stop r) b ↔ False := by
  constructor <;> intro h <;> cases h

theorem ensure_bind {b r} {f : Unit → Rules α} :
    (ensure b r >>= f).Yields a ↔ b = true ∧ (f ()).Yields a := by
  change Yields (.check ⟨b,r⟩ (f ())) a ↔ _
  constructor
  · intro h; cases h with | check e t => exact ⟨e,t⟩
  · rintro ⟨e,t⟩; exact .check e t

theorem ensured {b r u} : (ensure b r).Yields u → b = true := by
  intro h
  cases h with | check e => exact e

theorem demanded {a : Option α} {r x} : (demand a r).Yields x → a = some x := by
  cases a <;> intro h <;> cases h; rfl

inductive Across (p : α → β → Prop) : List α → List β → Prop where
  | nil : Across p [] []
  | cons : p x y → Across p xs ys → Across p (x :: xs) (y :: ys)

theorem mapped {xs : List α} {f : α → Rules β} {ys}
    (h : (xs.mapM f).Yields ys) : Across (fun x y => (f x).Yields y) xs ys := by
  induction xs generalizing ys with
  | nil => rw [List.mapM_nil,pure_iff] at h; subst ys; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons, bind_iff] at h
    obtain ⟨a,ha,h⟩ := h
    obtain ⟨as,has,h⟩ := bind_iff.mp h
    cases pure_iff.mp h
    exact .cons ha (ih has)

theorem Across.all {p : α → β → Prop} (h : Across p xs ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, p x y := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨_,List.mem_cons_self ..,head⟩
    obtain ⟨y,hy,h⟩ := ih x m
    exact ⟨y,List.mem_cons_of_mem _ hy,h⟩

theorem legal {x} (h : identifier x = true) :
    x.isEmpty = false ∧ x ≠ "self" ∧ x.startsWith "#" = false := by
  refine ⟨?_,?_,?_⟩
  · rw [← Bool.not_eq_true]
    intro e
    have : x = "" := by simpa using e
    subst x; contradiction
  · rintro rfl; contradiction
  · rw [String.startsWith_string_eq_false_iff]
    rintro ⟨t,eq⟩
    unfold identifier at h
    rw [← eq,show "#".toList = ['#'] from rfl] at h
    contradiction

theorem names_ok {xs : List Ident} {seen}
    (h : (distinctNames xs seen).Yields ()) :
    Machine.distinct (xs.map Ident.text) = true ∧
    ∀ x ∈ xs, identifier x.text = true ∧ x.text ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [Machine.distinct]
  | cons x xs ih =>
    rw [distinctNames,ensure_bind] at h
    obtain ⟨valid,h⟩ := h
    obtain ⟨fresh,t⟩ := ensure_bind.mp h
    obtain ⟨nd,ids⟩ := ih t
    simp at fresh
    simp [Machine.distinct] at nd
    have absent : x.text ∉ xs.map Ident.text := by
      rintro mem
      obtain ⟨y,hy,e⟩ := List.mem_map.mp mem
      exact (ids y hy).2 (List.mem_cons.mpr (.inl e))
    constructor
    · simp only [Machine.distinct,List.map_cons,List.all_cons,Bool.and_eq_true,
        Bool.not_eq_true',decide_eq_true_eq,List.nodup_cons]
      exact ⟨⟨(legal valid).1,by simpa using nd.1⟩, absent,nd.2⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | m
      · exact ⟨valid,fresh⟩
      exact ⟨(ids y m).1, fun mem => (ids y m).2 (List.mem_cons_of_mem _ mem)⟩

end F0029.B0
