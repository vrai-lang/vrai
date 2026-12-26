import NumberSafe

/-!
# One failure for every number of a domain

A trace is a list of terms over the number, last state first. `traced` follows it on the whole domain at once: a start gives its first
state, each step gives the next one, no state before the last has a failure, and the last has the stated one. Where that
depends on the number, the certificate splits the domain into cases.
-/

namespace F0.V11.Number
open SourceSem (Res Gap Failure Pred)
open F0.V11.Sym

/-! ## One state -/

def sPred (c : Cube) (r : Sr) : Option Pred := match r.bind (Sv.truth c) with
  | .ok true => some (.verdict .holds)
  | .ok false => some (.verdict .fails)
  | .fault => some (.verdict .faults)
  | .need _ => none

theorem sPred_sound {c : Cube} {ρ r s q} (sat : c.Sat ρ) (h : Sym.Agrees (Sv.inst ρ) r s) (e : sPred c s = some q) :
    predOf r = q := by
  have one := truth_cases sat h
  unfold sPred at e
  split at e <;> rename_i k <;> rw [k] at one <;> cases e <;> rw [one] <;> rfl

/-- The range check, if there is one. -/
def sRange (p : Program) (c : Cube) (s : Sv) : Option (List Pred) :=
  if p.bounded then match sWithin p.prog.defs c typeDepth p.state s with
    | .ok true => some [.verdict .holds]
    | .ok false => some [.verdict .fails]
    | _ => none
  else some []

def sPreds (p : Program) (c : Cube) (s : Sv) : List Nat → Option (List Pred)
  | [] => some []
  | f :: fs => match sPred c (sev p.prog c budget [.val (.list []), s] (.call f [.var 1])), sPreds p c s fs with
    | some q, some qs => some (q :: qs)
    | _, _ => none

/-- The first failure, as `Program.look` has it. A model with `terminal` is not read where that would be asked. -/
def verdictOf (p : Program) (ps : List Pred) (fault empty : Bool) : Option (Option Failure) :=
  if fault then some (some .stepFault) else
  match SourceSem.firstIndex (· == .verdict .faults) 0 ps with
  | some i => some (some (.predicateFault i))
  | none => match SourceSem.firstIndex (· == .verdict .fails) 0 ps with
    | some i => some (some (.predicateFalse i))
    | none => if p.deadlock && empty then match p.terminal with
        | none => some (some .deadlock)
        | some _ => none
      else some none

/-- What a state shows on the whole cube. -/
def sLook (p : Program) (c : Cube) (s : Sv) : Option (List Sv × Option Failure) :=
  match (sinterp p.prog c budget).rn [s] (.call p.next [.var 0]), sRange p c s, sPreds p c s p.invariants with
  | .done ss fault, some rs, some qs => (verdictOf p (rs ++ qs) fault ss.isEmpty).map (ss, ·)
  | _, _, _ => none

theorem call_second {q : Prog} {m f u v} :
    eval q (m + 2) [u, v] (.call f [.var 1]) = eval q (m + 2) [] (.call f [.lit v]) := rfl

theorem sPreds_sound {p : Program} {c : Cube} {ρ s} (sat : c.Sat ρ) : ∀ {fs qs}, sPreds p c s fs = some qs →
    fs.map (fun f => predOf (eval p.prog budget [] (.call f [.lit (s.inst ρ)]))) = qs ∧ ∀ q ∈ qs, SourceSem.isGap q = false
  | [], qs, h => by cases h; exact ⟨rfl, fun _ m => by cases m⟩
  | f :: fs, qs, h => by
    simp only [sPreds] at h
    split at h <;> cases h
    rename_i a b
    obtain ⟨same, clean⟩ := sPreds_sound sat b
    have one := sPred_sound sat (sev_agrees (p := p.prog) (n := budget) (env := [.val (.list []), s])
      (e := .call f [.var 1]) sat) a
    rw [show budget = budget - 2 + 2 from rfl, show List.map (Sv.inst ρ) [.val (.list []), s] = [.list [], s.inst ρ] from rfl,
      call_second] at one
    refine ⟨by rw [List.map_cons, same]; exact congrArg (· :: _) one, fun q m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · unfold sPred at a
      split at a <;> cases a <;> rfl
    · exact clean q m

theorem sLook_sound {p : Program} {c : Cube} {ρ s ss f} (sat : c.Sat ρ) (h : sLook p c s = some (ss, f)) :
    p.look (s.inst ρ) = .ok (ss.map (Sv.inst ρ), f) := by
  unfold sLook at h
  split at h <;> try contradiction
  rename_i us fault rs qs ran range preds
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨g, verdict, rfl, rfl⟩ := h
  have step := (mirror (p := p.prog) sat budget).rn [s] (.call p.next [.var 0])
  rw [ran] at step
  have step : p.transition (s.inst ρ) = .done (us.map (Sv.inst ρ)) fault := by
    rw [transition_var, ← insts_map]; exact step
  obtain ⟨same, clean⟩ := sPreds_sound sat preds
  have ranged : (if p.bounded then [predOf ((within p.prog.defs typeDepth p.state (s.inst ρ)).bind fun b => .ok (.bool b))]
      else []) = rs ∧ ∀ q ∈ rs, SourceSem.isGap q = false := by
    unfold sRange at range
    split at range
    · rename_i b
      have one := within_agrees (defs := p.prog.defs) (n := typeDepth) (t := p.state) (s := s) sat
      split at range <;> cases range <;> rename_i k <;> rw [k] at one <;>
        rw [show within _ _ _ _ = _ from one] <;> exact ⟨by simp only [b]; rfl, by simp [SourceSem.isGap]⟩
    · rename_i b
      cases range
      exact ⟨by simp only [b]; rfl, fun _ m => by cases m⟩
  have slots : p.slots (s.inst ρ) = rs ++ qs := by
    unfold Program.slots
    rw [same]
    exact congrArg (· ++ qs) ranged.1
  have gaps : (rs ++ qs).find? SourceSem.isGap = none := List.find?_eq_none.mpr fun q m => by
    rcases List.mem_append.mp m with m | m
    · simp [ranged.2 q m]
    · simp [clean q m]
  have empty : (us.map (Sv.inst ρ)).isEmpty = us.isEmpty := by cases us <;> rfl
  unfold Program.look
  rw [step, slots]
  simp only [gaps, empty]
  unfold verdictOf at verdict
  cases fault with
  | true => cases verdict; rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false] at verdict ⊢
    cases a : SourceSem.firstIndex (· == .verdict .faults) 0 (rs ++ qs) with
    | some i => simp only [a] at verdict ⊢; cases verdict; rfl
    | none =>
      cases b : SourceSem.firstIndex (· == .verdict .fails) 0 (rs ++ qs) with
      | some i => simp only [a, b] at verdict ⊢; cases verdict; rfl
      | none =>
        simp only [a, b] at verdict ⊢
        cases d : p.deadlock && us.isEmpty with
        | true =>
          simp only [d, ite_true] at verdict
          cases t : p.terminal with
          | none => simp only [t] at verdict ⊢; cases verdict; simp
          | some _ => simp only [t] at verdict; cases verdict
        | false =>
          simp only [d, Bool.false_eq_true, ite_false] at verdict
          cases verdict
          cases t : p.terminal <;> simp

/-! ## The trace -/

/-- A state with its number. -/
def numbered_ (s : Sv) : Sv := .con 0 [.cell 0, s]

def among (c : Cube) (s : Sv) (ss : List Sv) : Bool := ss.any fun t => c.equal t s

theorem among_sound {c : Cube} {ρ s ss} (sat : c.Sat ρ) (h : among c s ss = true) : s.inst ρ ∈ ss.map (Sv.inst ρ) := by
  obtain ⟨t, m, e⟩ := List.any_eq_true.mp h
  exact List.mem_map.mpr ⟨t, m, equal_sound sat e⟩

/-- This state shows `f`, and `to` is among its successors. -/
def shows (p : Program) (c : Cube) (s : Sv) (f : Option Failure) (to : Option Sv) : Bool :=
  match sLook p c (numbered_ s) with
  | some (ss, g) => decide (g = f) && to.all fun t => among c (numbered_ t) ss
  | none => false

/-- The states before the one that `to` is, last first. -/
def leadsTo (l : Lifted) (c : Cube) : Sv → List Sv → Bool
  | s, [] => match (sinterp l.wrapped.base.prog c budget).rn [.cell 0] (.call l.start [.var 0]) with
    | .done ss false => among c (numbered_ s) ss
    | _ => false
  | s, t :: ts => shows l.wrapped.base c t none (some s) && leadsTo l c t ts

def traced (l : Lifted) (c : Cube) (f : Failure) : List Sv → Bool
  | [] => false
  | s :: ts => shows l.wrapped.base c s (some f) none && leadsTo l c s ts

/-- The same in cases of the domain. -/
def lossCheck (l : Lifted) (lo hi : Int) (tr : List Sv) (f : Failure) (t : Case Unit) : Bool :=
  Case.check (fun _ => l.wrapped.base.prog) (fun x _ => traced l x.cube f tr) deep ⟨domain lo hi, []⟩ t

/-- The states of a trace, for one number. -/
def statesAt (tr : List Sv) (n : Int) : List V := tr.map (Sv.inst fun _ => .int n)

/-- The program starts, and this trace of it is clean up to its last state, which fails so. -/
def FailsFrom (p : Program) (init : Nat) (tr : List V) (f : Failure) : Prop :=
  ∃ vs, run p.prog budget [] (.call init []) = .done vs false ∧ vs ≠ [] ∧
    Context.Violation ⟨{ p with starts := compact vs }, []⟩ tr f

section
variable {l : Lifted} {n : Int} {p : Program} {c : Cube}

theorem pair_inj {u v} (h : pair n u = pair n v) : u = v := by
  injection h with _ h
  injection h with _ h
  injection h

theorem shows_sound {s f to} (d : l.at n = some p) (shaped : l.shaped = true) (ty : l.typed n) (sat : c.Sat fun _ => .int n)
    (h : shows l.wrapped.base c s f to = true) : ∃ us, p.look (s.inst fun _ => .int n) = .ok (us, f) ∧
      ∀ t, to = some t → t.inst (fun _ => .int n) ∈ us := by
  unfold shows at h
  split at h <;> try contradiction
  rename_i ss g look
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, next⟩ := h
  obtain ⟨us, look', same⟩ := look_drops (v := s.inst fun _ => .int n) d shaped ty (sLook_sound sat look)
  refine ⟨us, look', fun t e => ?_⟩
  subst e
  have m := among_sound sat next
  rw [same] at m
  obtain ⟨u, m, e⟩ := List.mem_map.mp m
  exact pair_inj (n := n) e ▸ m

theorem leadsTo_sound {vs} (d : l.at n = some p) (shaped : l.shaped = true) (ty : l.typed n) (sat : c.Sat fun _ => .int n)
    (starts : ∀ s, leadsTo l c s [] = true → s.inst (fun _ => .int n) ∈ vs) : ∀ {ts s}, leadsTo l c s ts = true →
      let q : Program := { p with starts := compact vs }
      q.path (statesAt (s :: ts) n) ∧ (∀ v ∈ statesAt ts n, q.diagnostic v = .ok none) ∧
        Context.passes ⟨q, []⟩ (statesAt (s :: ts) n) = true
  | [], s, h => ⟨mem_compact.mpr (starts s h), (fun _ m => nomatch m), rfl⟩
  | t :: ts, s, h => by
    simp only [leadsTo, Bool.and_eq_true] at h
    obtain ⟨path, clean, passes⟩ := leadsTo_sound d shaped ty sat starts h.2
    obtain ⟨us, look, next⟩ := shows_sound d shaped ty sat h.1
    have look : ({ p with starts := compact vs } : Program).look (t.inst fun _ => .int n) = .ok (us, none) := look
    refine ⟨⟨path, ?_⟩, fun v m => ?_, ?_⟩
    · simp only [Program.edges, look, mem_dedup]; exact next s rfl
    · rcases List.mem_cons.mp m with rfl | m
      · simp only [Program.diagnostic, look]
      · exact clean v m
    · change (_ && _) = true
      rw [Bool.and_eq_true]
      exact ⟨rfl, passes⟩

/-- The run of the start, at a fuel that the kernel does not unfold here. -/
theorem begins_agrees {c : Cube} (sat : c.Sat fun _ => .int n) (k : Nat) : AgreesRun (fun _ => .int n)
    (run (pairedProg l.base.prog l.base.next l.init l.more) k [.int n] (.call (l.base.prog.acts.length + 1) [.var 0]))
    ((sinterp l.wrapped.base.prog c k).rn [.cell 0] (.call l.start [.var 0])) :=
  (mirror (p := l.wrapped.base.prog) sat k).rn [.cell 0] (.call l.start [.var 0])

/-- A trace that is followed on the whole domain is a failure at each of its numbers. -/
theorem fails_at {lo hi tr f t} (shaped : l.shaped = true) (h : lossCheck l lo hi tr f t = true) (low : lo ≤ n)
    (high : n ≤ hi) (d : l.at n = some p) (ty : l.typed n) : FailsFrom p l.init (statesAt tr n) f := by
  refine case_sound (T := fun _ => l.wrapped.base.prog) (ρ := fun _ => .int n) (P := FailsFrom p l.init (statesAt tr n) f)
    (fun x _ valid ok => ?_) (domain_valid low high) h
  obtain ⟨q, e, drops⟩ := at_drops d
  have none_ : takes l.ar.acts 0 l.init = true := by
    simp only [Lifted.shaped, Bool.and_eq_true] at shaped
    exact shaped.2.1
  cases tr with
  | nil => cases ok
  | cons s ts =>
    simp only [traced, Bool.and_eq_true] at ok
    obtain ⟨last, before⟩ := ok
    -- The first state says that the run of the start goes through.
    have first : ∀ {ts s}, leadsTo l x.cube s ts = true → ∃ r, leadsTo l x.cube r [] = true := by
      intro ts
      induction ts with
      | nil => exact fun {s} h => ⟨s, h⟩
      | cons t ts ih => intro s h; simp only [leadsTo, Bool.and_eq_true] at h; exact ih h.2
    obtain ⟨r, begun⟩ := first before
    unfold leadsTo at begun
    split at begun <;> try contradiction
    rename_i ss ran
    have run_ := begins_agrees (l := l) (n := n) valid.sat budget
    rw [ran] at run_
    obtain ⟨vs, start, same⟩ := begins_drops (n := n) drops none_ run_
    have starts : ∀ s, leadsTo l x.cube s [] = true → s.inst (fun _ => .int n) ∈ vs := by
      intro s h
      simp only [leadsTo, ran] at h
      have m := among_sound valid.sat h
      rw [← insts_map, same] at m
      obtain ⟨u, m, e⟩ := List.mem_map.mp m
      exact pair_inj (n := n) e ▸ m
    have start : run p.prog budget [] (.call l.init []) = .done vs false := by rw [e]; exact start
    obtain ⟨path, clean, passes⟩ := leadsTo_sound d shaped ty valid.sat starts before
    obtain ⟨us, look, _⟩ := shows_sound d shaped ty valid.sat last
    have look : ({ p with starts := compact vs } : Program).look (s.inst fun _ => .int n) = .ok (us, some f) := look
    refine ⟨vs, start, List.ne_nil_of_mem (starts r (by unfold leadsTo; rw [ran]; exact begun)), ⟨path, clean, ?_⟩, passes⟩
    simp only [Program.diagnostic, look]

end

end F0.V11.Number
