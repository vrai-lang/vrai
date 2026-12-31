import V11System

/-!
# Binding a history predicate to a V11 function (F0027)

The reader must supply an environment that passed `V11System.environment`
including `unambiguous env`. This check looks up the first owner declaration
and checks uniqueness only in `env.funcs`. It misses duplicate owner declarations,
an owner also declared as an alias and an action with the same owner and name.
The reader must also establish that the handler is a struct. Neither this
check nor `unambiguous` rules out other declaration kinds.

The reader must resolve the effect and its carrier to the concrete handler
(owner and data index) and method before this check. It must still link
the actual program from this environment with that function reached and
use the checked index in the call. No program or function body is certified here.
-/

namespace F0.V11.HitBinding
open Surface

def hasName (owner method : String) : Callable × Nat → Bool :=
  fun (c, _) => c.owner == owner && c.item.name.text == method

/-- Unlike a general state predicate, a cover requires exactly `&self`. -/
def eligible (env : Env) (owner : String) (f : FnItem) : Bool :=
  match f.kind, f.selfParam, result env owner f with
  | .fn, some ⟨.borrow, _⟩, .ok .bool =>
    f.isSpec && f.typeParams.isEmpty && f.params.isEmpty
  | _, _, _ => false

/-- Count all matches before inspecting the signature. Even an ineligible
second declaration makes the name ambiguous. -/
def check (env : Env) (owner : String) (handler : Nat) (method : String) (index : Nat) : Bool :=
  match env.funcs.zipIdx.filter (hasName owner method) with
  | (c, i) :: rest =>
    rest.isEmpty && i == index && owner != "" && declAt env owner == some handler &&
      eligible env owner c.item
  | [] => false

theorem eligible_sound {env owner f} (h : eligible env owner f = true) :
    f.kind = .fn ∧ f.isSpec = true ∧ f.typeParams = [] ∧
    (∃ s, f.selfParam = some ⟨.borrow, s⟩) ∧ f.params = [] ∧
    result env owner f = .ok .bool := by
  unfold eligible at h
  split at h
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨by assumption, h.1.1, h.1.2, ⟨_, by assumption⟩, h.2, by assumption⟩
  · cases h

theorem check_sound {env owner handler method index}
    (h : check env owner handler method index = true) :
    owner ≠ "" ∧ declAt env owner = some handler ∧
    (∃ c, env.funcs[index]? = some c ∧ c.owner = owner ∧ c.item.name.text = method ∧
      (∀ (j : Nat) (other : Callable), env.funcs[j]? = some other → other.owner = owner →
        other.item.name.text = method → j = index ∧ other = c) ∧
      callable env.funcs owner method = some (index, c.item) ∧
      c.item.kind = .fn ∧ c.item.isSpec = true ∧ c.item.typeParams = [] ∧
      (∃ s, c.item.selfParam = some ⟨.borrow, s⟩) ∧ c.item.params = [] ∧
      result env owner c.item = .ok .bool) ∧
    functionNamed env owner method = .ok index := by
  unfold check at h
  cases rows : env.funcs.zipIdx.filter (hasName owner method) with
  | nil => rw [rows] at h; cases h
  | cons row rest =>
    obtain ⟨c, i⟩ := row
    rw [rows] at h
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨empty, slotEq⟩, nonempty⟩, declared⟩, valid⟩ := h
    subst rest
    subst index
    have member : (c, i) ∈ env.funcs.zipIdx.filter (hasName owner method) := by
      rw [rows]
      exact List.mem_singleton_self _
    obtain ⟨atIndex, key⟩ := List.mem_filter.mp member
    simp only [hasName, Bool.and_eq_true, beq_iff_eq] at key
    have found : callable env.funcs owner method = some (i, c.item) := by
      have first := congrArg List.head? rows
      rw [List.head?_filter] at first
      exact congrArg (fun opt : Option (Callable × Nat) =>
        opt.map fun (entry, j) => (j, entry.item)) first
    have sig := eligible_sound valid
    refine ⟨nonempty, declared, ⟨c, List.mk_mem_zipIdx_iff_getElem?.mp atIndex,
      key.1, key.2, ?_, found, sig⟩, ?_⟩
    · intro j other slot own name
      have also : (other, j) ∈ env.funcs.zipIdx.filter (hasName owner method) :=
        List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr slot, by simp [hasName, own, name]⟩
      rw [rows] at also
      have eq := List.mem_singleton.mp also
      exact ⟨congrArg Prod.snd eq, congrArg Prod.fst eq⟩
    · obtain ⟨_, _, _, ⟨_, recv⟩, params, ret⟩ := sig
      have named : (owner != "") = true := bne_iff_ne.mpr nonempty
      simp only [functionNamed, found, params, recv, named, ret]
      all_goals rfl

end F0.V11.HitBinding
