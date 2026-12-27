import NumberPair

/-!
# Safety for every number of a domain

One invariant over pairs, checked once, is safety for each number from `lo` to `hi`. The number is one unknown integer with
two bounds, so the size of the domain costs nothing and no value is listed.
-/

namespace F0.V11.Number
open SourceSem (Res Gap)
open F0.V11.Sym

/-- The number and what is known of it. -/
def domain (lo hi : Int) : Cube := ⟨[.int], [⟨lo, [(-1, 0)]⟩, ⟨-hi, [(1, 0)]⟩]⟩

theorem domain_sat {lo hi n : Int} (low : lo ≤ n) (high : n ≤ hi) : (domain lo hi).Sat fun _ => .int n := by
  refine ⟨fun i d e => ?_, fun a m => ?_⟩
  · cases i with
    | zero => cases e; exact ⟨n, rfl⟩
    | succ => cases e
  · simp only [domain, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp only [Atom.Holds, Atom.eval, tsum, num] <;> omega

theorem domain_valid {T : Tables} {lo hi n : Int} (low : lo ≤ n) (high : n ≤ hi) :
    (Ctx.mk (domain lo hi) []).Valid T fun _ => .int n :=
  ⟨domain_sat low high, fun _ m => by cases m⟩

/-! ## The assumptions -/

/-- Each assumption holds of the whole domain. -/
def Lifted.assumed (l : Lifted) (lo hi : Int) : Bool := l.asms.all fun f =>
  isTrue ((sev l.wrapped.base.prog (domain lo hi) budget [.cell 0] (.call f [.var 0])).bind (Sv.truth (domain lo hi)))

theorem call_number {q : Prog} {m f n} :
    eval q (m + 2) [.int n] (.call f [.var 0]) = eval q (m + 2) [] (.call f [.lit (.int n)]) := rfl

theorem assumptions_hold {p : Prog} : ∀ {fs i}, (∀ f ∈ fs, eval p budget [] (.call f []) = .ok (.bool true)) →
    assumptions p i fs = .ok ()
  | [], _, _ => rfl
  | f :: fs, i, h => by
    unfold assumptions
    rw [h f List.mem_cons_self]
    exact assumptions_hold fun g m => h g (List.mem_cons_of_mem _ m)

theorem assumed_sound {l : Lifted} {lo hi n p} (ok : l.assumed lo hi = true) (shaped : l.shaped = true)
    (d : l.at n = some p) (low : lo ≤ n) (high : n ≤ hi) : assumptions p.prog 0 l.asms = .ok () := by
  obtain ⟨q, rfl, h⟩ := at_drops d
  simp only [Lifted.shaped, Bool.and_eq_true, List.all_eq_true] at shaped
  obtain ⟨_, _, _, _, none_, _⟩ := shaped
  refine assumptions_hold fun f m => ?_
  have one := List.all_eq_true.mp ok f m
  have sat := domain_sat low high
  have holds := truth_cases sat
    (sev_agrees (p := l.wrapped.base.prog) (n := budget) (env := [.cell 0]) (e := .call f [.var 0]) sat)
  rw [isTrue_iff.mp one] at holds
  exact call_drops (m := budget - 2) (vs := []) h (takes_iff (none_ f m)) ((call_number (m := budget - 2)).symm.trans holds) nofun

/-! ## The starts -/

/-- On a singleton interval the input is also a known value. This lets the
ordinary map rule read a range even when it was bound by a preceding let. -/
def startDomain (lo hi : Int) : Cube :=
  if lo = hi then { domain lo hi with doms := [.fin [.int lo]] } else domain lo hi

theorem start_valid {T : Tables} {lo hi n : Int} (low : lo ≤ n) (high : n ≤ hi) :
    (Ctx.mk (startDomain lo hi) []).Valid T fun _ => .int n := by
  unfold startDomain
  split
  · have eq : n = lo := by omega
    refine ⟨⟨fun i d e => ?_, (domain_sat low high).2⟩, fun _ m => by cases m⟩
    cases i with
    | zero => cases e; exact List.mem_singleton.mpr (congrArg V.int eq)
    | succ => cases e
  · exact domain_valid low high

/-- Every state that `init` gives, paired with the number, is in the invariant. -/
def startRun (l : Lifted) (h : Hint) (lo hi : Int) (frames : List Frame) (cert : Cert Landing) (subs : Subs Landing) : Bool :=
  let c := l.wrapped
  let T := tables c.base.prog h
  check T (Sym.lands c h frames) (filled T (Sym.lands c h frames) subs 0 subs.length 0 (longest subs)) deep ⟨startDomain lo hi, []⟩ []
    budget [.cell 0] (.call l.start [.var 0]) cert

/-- And one path through `init` reaches a state, whatever the number is. -/
def startCheck (l : Lifted) (h : Hint) (lo hi : Int) (frames : List Frame) (cert : Cert Landing) (subs : Subs Landing)
    (pick : List Pick) : Bool :=
  (follow l.wrapped.base.prog (startDomain lo hi) deep [] budget [.cell 0] (.call l.start [.var 0]) pick).isSome &&
    (decided (tables l.wrapped.base.prog h) frames 0 frames.length && (frames.all (Frame.placed h) &&
      startRun l h lo hi frames cert subs))

/-- The upper endpoint, a witness and the proof about *all* starts on this interval.
The first lower endpoint comes from the request. Each following one is forced. -/
abbrev StartPiece := Int × List Pick × Cert Landing × Subs Landing

def startChecks (l : Lifted) (h : Hint) (hi : Int) (frames : List Frame) : Int → List StartPiece → Bool
  | lo, [] => decide (hi < lo)
  | lo, (last, pick, cert, subs) :: rest =>
    decide (lo ≤ last ∧ last ≤ hi) && (startCheck l h lo last frames cert subs pick &&
      startChecks l h hi frames (last + 1) rest)

/-- For each requested number we can apply the original start theorem on a checked interval containing it. -/
theorem starts_cover {l h hi frames n} (high : n ≤ hi) : ∀ {lo pieces}, lo ≤ n →
    startChecks l h hi frames lo pieces = true →
    ∃ a b cert subs pick, a ≤ n ∧ n ≤ b ∧ startCheck l h a b frames cert subs pick = true
  | _, [], low, ok => by
    simp only [startChecks, decide_eq_true_eq] at ok
    omega
  | lo, (last, pick, cert, subs) :: _, low, ok => by
    simp only [startChecks, Bool.and_eq_true] at ok
    by_cases atMost : n ≤ last
    · exact ⟨lo, last, cert, subs, pick, low, atMost, ok.2.1⟩
    · exact starts_cover high (by omega : last + 1 ≤ n) ok.2.2

/-- The program starts, and nothing that it reaches fails. -/
def SafeFrom (p : Program) (init : Nat) : Prop :=
  ∃ vs, run p.prog budget [] (.call init []) = .done vs false ∧ vs ≠ [] ∧
    Context.Safe ⟨{ p with starts := compact vs }, []⟩

theorem kept {l : Lifted} {I : V → Prop} {f w} (h : Enters l.wrapped I f w) : I w := by
  have free : l.wrapped.lets f w = .ok true := by cases f <;> rfl
  rcases h with h | h
  · exact h.2
  · rw [free] at h; cases h.1

/-- The program for a number of the domain starts, and each of its starts is in the invariant with that number. -/
theorem begins_at {l : Lifted} {h : Hint} {lo hi frames cert subs pick} (shaped : l.shaped = true)
    (starts : startCheck l h lo hi frames cert subs pick = true) {n p} (low : lo ≤ n) (high : n ≤ hi) (d : l.at n = some p) :
    ∃ v vs, run p.prog budget [] (.call l.init []) = .done (v :: vs) false ∧
      ∀ u ∈ v :: vs, h.Inv (tables l.wrapped.base.prog h) (pair n u) := by
  obtain ⟨q, e, drops⟩ := at_drops d
  have none_ : takes l.ar.acts 0 l.init = true := by
    simp only [Lifted.shaped, Bool.and_eq_true] at shaped
    exact shaped.2.1
  simp only [startCheck, Bool.and_eq_true] at starts
  obtain ⟨path, all, within, cover⟩ := starts
  have valid := start_valid (T := tables l.wrapped.base.prog h) low high
  obtain ⟨raw, ran, each⟩ := filled_sound (Q := Enters l.wrapped (h.Inv (tables l.wrapped.base.prog h)) none)
    (Sym.lands_sound (fun _ => Context.lets_none) (framed_all all within)) valid cover
  obtain ⟨vs, ran', rfl⟩ := begins_drops drops none_ ran
  obtain ⟨r, f⟩ := Option.isSome_iff_exists.mp path
  obtain ⟨w, m, _⟩ := follow_sound (p := l.wrapped.base.prog) valid.sat f _ false ran
  have some_ : vs ≠ [] := by rintro rfl; cases m
  obtain ⟨v, vs', rfl⟩ := List.exists_cons_of_ne_nil some_
  exact ⟨v, vs', by rw [e]; exact ran', fun u m => kept (each _ (List.mem_map_of_mem m))⟩

/-- An invariant over pairs is safety at each number of the domain, and it holds of all that is reached. -/
theorem inside_at {l : Lifted} {h : Hint} {lo hi frames cert subs pick t} (shaped : l.shaped = true)
    (starts : startCheck l h lo hi frames cert subs pick = true) (body : stepCheck l.wrapped h t = true)
    {n p} (low : lo ≤ n) (high : n ≤ hi) (d : l.at n = some p) (ty : l.typed n) :
    ∃ v vs, run p.prog budget [] (.call l.init []) = .done (v :: vs) false ∧
      let c : Context := ⟨{ p with starts := compact (v :: vs) }, []⟩
      c.Safe ∧ ∀ u, c.Within u → h.Inv (tables l.wrapped.base.prog h) (pair n u) := by
  obtain ⟨v, vs, ran, first⟩ := begins_at shaped starts low high d
  let c : Context := ⟨{ p with starts := compact (v :: vs) }, []⟩
  have initial : ∀ u ∈ c.base.starts, Enters c (fun u => h.Inv (tables l.wrapped.base.prog h) (pair n u)) none u :=
    fun u m => .inl ⟨rfl, first u (mem_compact.mp m)⟩
  have step : ∀ u, c.lets none u = .ok true → h.Inv (tables l.wrapped.base.prog h) (pair n u) →
      ∃ ws, c.base.look u = .ok (ws, none) ∧
        ∀ w ∈ ws, Enters c (fun u => h.Inv (tables l.wrapped.base.prog h) (pair n u)) (some u) w := by
    intro u _ inv
    obtain ⟨ws, look, on⟩ := step_sound body (v := pair n u) rfl inv
    obtain ⟨us, look', rfl⟩ := look_drops d shaped ty look
    exact ⟨us, look', fun w m => .inl ⟨rfl, kept (on _ (List.mem_map_of_mem m))⟩⟩
  exact ⟨v, vs, ran, inductionC _ ⟨v, mem_compact.mpr List.mem_cons_self, rfl⟩ initial step, insideI _ initial step⟩

theorem safe_at {l : Lifted} {h : Hint} {lo hi frames cert subs pick t} (shaped : l.shaped = true)
    (starts : startCheck l h lo hi frames cert subs pick = true) (body : stepCheck l.wrapped h t = true)
    {n p} (low : lo ≤ n) (high : n ≤ hi) (d : l.at n = some p) (ty : l.typed n) : SafeFrom p l.init :=
  let ⟨_, _, ran, safe, _⟩ := inside_at shaped starts body low high d ty
  ⟨_, ran, List.cons_ne_nil _ _, safe⟩

end F0.V11.Number
