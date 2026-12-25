import SpecializationChainRegression

/-! Non-vacuity at every admitted length, including checkDepth - 1.
The Bool/Int witness assigns distinct expression spans to guards (4i),
then-expressions (4i+1), conditionals (4i+2), and the final else (3).
Its local proofs allow any order of the indices. -/
namespace Independence.Chain.Lengths
open Surface Body Cases
open F0029.Raw.Provider.Controls (atPos refAt)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option pp.maxSteps 320

def arm (i : Nat) : Arm :=
  ⟨.mk (.bool (i % 2 == 0)) (atPos (4*i)),refAt "n" (4*i+1),atPos (4*i+7),atPos (4*i+2)⟩

def expr (is : List Nat) := chain (is.map arm) (refAt "n" 3)

def tree (t : Check.Ty) (g : Ground t) : (is : List Nat) → Sites (expr is)
  | [] => .path "n" t none .keep
  | _ :: is => .branch t g .flag (.path "n" t none .keep) (tree t g is)

def events (t : Check.Ty) (is : List Nat) : List Event :=
  is.flatMap fun i => [.value (atPos (4*i)) .bool none,
    .read (atPos (4*i+1+100)) "n", .value (atPos (4*i+1)) t none]

def writes (t : Check.Ty) (i : Nat) (is : List Nat) :=
  events t (i :: is) ++ [.read (atPos 103) "n",.value (atPos 3) t none] ++
    suffixes ((is.map arm).map Arm.span) t ++ [.value (arm i).span t none]

private theorem first {α : Type} {f : Event → Option α} {xs : List Event} {a : α}
    (hit : ∃ x ∈ xs, f x = some a) (agree : ∀ x ∈ xs, ∀ b, f x = some b → b = a) :
    xs.findSome? f = some a := by
  cases h : xs.findSome? f with
  | none =>
    obtain ⟨x,m,eq⟩ := hit
    rw [List.findSome?_eq_none_iff.mp h x m] at eq
    contradiction
  | some b =>
    obtain ⟨x,m,eq⟩ := List.exists_of_findSome?_eq_some h
    rw [agree x m b eq]

variable {t : Check.Ty} {i : Nat} {is : List Nat}

private theorem classify {x : Event} (m : x ∈ writes t i is) :
    (∃ k, x = .value (atPos (4*k)) .bool none) ∨
    (∃ sp, x = .read sp "n") ∨ (∃ sp, x = .value sp t none) ∨ (∃ sp, x = .suffix sp t) := by
  simp only [writes,events,suffixes,List.mem_append,List.mem_flatMap,List.mem_map,
    List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with ((⟨k,_,rfl|rfl|rfl⟩|rfl|rfl)|⟨_,_,rfl⟩)|rfl
  · exact .inl ⟨_,rfl⟩
  all_goals simp

private theorem stampAt (j : Nat) (clear : ∀ k, 4*k ≠ j)
    (hit : Event.value (atPos j) t none ∈ writes t i is ∨
      Event.suffix (atPos j) t ∈ writes t i is) :
    (writes t i is).findSome? (typeAt (atPos j)) = some t := by
  apply first
  · rcases hit with v|v <;> exact ⟨_,v,by simp [typeAt,here]⟩
  intro x m b h
  rcases classify m with ⟨k,rfl⟩|⟨sp,rfl⟩|⟨sp,rfl⟩|⟨sp,rfl⟩
  · have diff : ¬here (atPos (4*k)) (atPos j) := fun eq => clear k eq.1
    simp [typeAt,diff] at h
  · simp [typeAt] at h
  all_goals
    simp only [typeAt] at h
    split at h <;> cases h <;> rfl

private theorem noWant (sp : Span) :
    (writes t i is).findSome? (wantAt sp) = none := by
  rw [List.findSome?_eq_none_iff]
  intro x m
  rcases classify m with ⟨k,rfl⟩|⟨sp,rfl⟩|⟨sp,rfl⟩|⟨sp,rfl⟩ <;> simp [wantAt]

private theorem localAt (j : Nat) (hit : Event.read (atPos (j+100)) "n" ∈ writes t i is) :
    (writes t i is).findSome? (pathAt (atPos (j+100))) = some (.local_ "n") := by
  apply first
  · exact ⟨_,hit,by simp [pathAt,here]⟩
  intro x m b h
  rcases classify m with ⟨k,rfl⟩|⟨sp,rfl⟩|⟨sp,rfl⟩|⟨sp,rfl⟩ <;>
    simp [pathAt] at h <;> simp_all

private theorem allSites (g : Ground t) {js : List Nat} (sub : js ⊆ i :: is) :
    covers (writes t i is) (tree t g js) := by
  induction js with
  | nil =>
    exact ⟨localAt 3 (by simp [writes]),stampAt 3 (by omega) (.inl (by simp [writes])),noWant _⟩
  | cons j js ih =>
    have m := sub (List.mem_cons_self (a := j) (l := js))
    have stamped : Event.value (atPos (4*j+2)) t none ∈ writes t i is ∨
        Event.suffix (atPos (4*j+2)) t ∈ writes t i is := by
      rcases List.mem_cons.mp m with rfl | tail
      · left; simp [writes,arm]
      · right
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨(arm j).span,List.mem_map.mpr
          ⟨arm j,List.mem_map.mpr ⟨j,tail,rfl⟩,rfl⟩,rfl⟩
    have visited (x : Event) (hx : x ∈ [.value (atPos (4*j)) .bool none,
        .read (atPos (4*j+1+100)) "n",.value (atPos (4*j+1)) t none]) :
        x ∈ writes t i is :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨j,m,hx⟩)))
    exact ⟨stampAt _ (by omega) stamped,noWant _,noWant _,
      ⟨localAt (4*j+1) (visited _ (by simp)),
       stampAt (4*j+1) (by omega) (.inl (visited _ (by simp))),noWant _⟩,
      ih (fun _ m => sub (.tail _ m))⟩

private theorem typedArms (r : Row) (same : r.n = r.ret) (js : List Nat) :
    Branches ([] :: scopes r) (checkDepth-6) r.ret (js.map arm)
      (js.map fun _ => r.ret) (events r.ret js) := by
  induction js with
  | nil => exact .nil
  | cons j js ih =>
    apply Branches.cons (a := arm j) (.base (.flag _ _)) _ ih
    exact .base (.path _ _ _ (by rw [← same]; rfl) (.same r.gr))

private theorem sameJoin (g : Ground t) (js : List Nat) :
    joined t (js.map fun _ => t) t = t := by
  have self : promote t (value t) = t := by cases g <;> rfl
  unfold joined
  simp only [List.map_cons,List.cons_append,List.foldl_cons,self]
  induction js with
  | nil => exact self
  | cons j js ih =>
    simp only [List.map_cons,List.cons_append,List.foldl_cons,self]
    exact ih

private theorem allTyped (r : Row) (same : r.n = r.ret) (room : is.length + 2 ≤ checkDepth) :
    Typed r (expr (i :: is)) (tree r.ret r.gr (i :: is)) := by
  refine ⟨r.ret,writes r.ret i is,?_,allSites r.gr (List.Subset.refl _)⟩
  refine Types.group (d := checkDepth-6) (a := arm i) (rest := is.map arm)
    (last := refAt "n" 3) .path (by simpa using room) .path
    (typedArms r same (i :: is)) ?_ r.gr (sameJoin r.gr is)
  exact .base (.path _ _ _ (by rw [← same]; rfl) (.same r.gr))

def arg := Selector.args .layouts

private theorem inferred (a : Bool) (js : List Nat) (d : Nat) (room : js.length < d) :
    Selector.sites ((declaration .layouts (expr js)).env (arg a)) d (arg a) (expr js) =
      some (tree (arg a).type (arg a).ground js) := by
  induction js generalizing d with
  | nil =>
    cases d with
    | zero => omega
    | succ n => cases a <;> rfl
  | cons j js ih =>
    cases d with
    | zero => omega
    | succ n =>
      have inner := ih n (by simpa using room)
      cases n with
      | zero => simp at room
      | succ n =>
        let add (tail : Option (Sites (expr js))) : Option (Sites (expr (j :: js))) := do
          return .branch (arg a).type (arg a).ground .flag
            (.path "n" (arg a).type none .keep) (← tail)
        have step := congrArg add inner
        cases a <;> exact step

/-- A constructive witness for every nonempty admissible number of guards.
There are n additional guards after the first and one final else poll. -/
theorem everyLength (n : Nat) (room : n + 2 ≤ checkDepth) :
    Well .layouts (expr (n :: List.range n)) := by
  refine ⟨fun a => tree (arg a).type (arg a).ground _,?_,?_⟩
  · intro a
    exact inferred a _ _ (by simp; omega)
  · intro a
    cases a <;> exact allTyped _ rfl (by simpa using room)

/-- In particular, the final successful scan length still admits production
recording in both orders and with any number of repeated requests. -/
theorem atLimit :
    let n := checkDepth - 2
    Selector.Recorded (declaration .layouts (expr (n :: List.range n))) arg :=
  (everyLength (checkDepth - 2) (by decide)).recorded

end Independence.Chain.Lengths
