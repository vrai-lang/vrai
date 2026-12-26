import Boundary

/-! Inductive proof of diagnostics, atom totality and source step properties.
Only the declared domains of individual fields are materialized. There is
no product of fields or worklist of reachable states. -/
namespace F0.V11.RecordSteps
open Sym BranchInduct

def record (g : Surface.Graph) (m : String) (v : V) : Fam := Id.run do
  let f := BranchInduct.pattern v
  let .ok (plan, _) := prepare g m | return f
  let .ok (env, _, owner) := scene plan m | return f
  let some d := declAt env owner | return f
  let .ok [fields] := signature env d | return f
  let ds := fields.zipWith (fun field old =>
    match field.2 with
    | .data _ | .range .. => match domainOf env field.2 with
      | .ok (.lit (.list vs)) => Dom.fin vs
      | _ => old
    | _ => old) f.cube.doms
  return { f with cube := ⟨ds, []⟩ }

def pair (p : Program) (c : Cube) (s t : Sv) (k : StepProperty) : Sx Bool :=
  (sev p.prog c budget [s, t] (.call k.pred [.var 0, .var 1])).bind (Sv.truth c)

theorem pair_sound {p c s t ρ k} (sat : Cube.Sat c ρ) (ok : pair p c s t k = .ok true) :
    p.holds k.pred [s.inst ρ, t.inst ρ] = .ok true := by
  unfold pair Sx.bind at ok
  split at ok <;> try contradiction
  rename_i value e
  have agree := sev_ok sat e
  rw [truth_sound sat ok] at agree
  exact holds_pair agree

theorem scan_sound {p c s t ρ} (sat : Cube.Sat c ρ) : ∀ {ks},
    allS (pair p c s t) ks = .ok true →
      p.scan ⟨s.inst ρ, t.inst ρ⟩ ks = .ok none
  | [], _ => rfl
  | k :: ks, ok => by
    have first := allS_mem ok k List.mem_cons_self
    have head := pair_sound sat first
    simp only [allS, first] at ok
    have tail := scan_sound sat (ks := ks) (p := p) (s := s) (t := t) ok
    simp only [Program.scan, tail, head]

def target (ctx : StepContext) (f : Fam) (c : Cube) (s t : Sv) : Sx Bool :=
  if fits f c t then
    if c.equal s t then .ok true else allS (pair ctx.table c s t) ctx.properties
  else undecided c [t]

theorem target_sound {ctx f c s t ρ} (sat : Cube.Sat c ρ) (ok : target ctx f c s t = .ok true) :
    f.Has (t.inst ρ) ∧ ctx.judge ⟨s.inst ρ, t.inst ρ⟩ = .ok none := by
  unfold target at ok
  split at ok
  · refine ⟨fits_sound sat (by assumption), ?_⟩
    unfold StepContext.judge
    dsimp only
    split
    · rfl
    · rename_i change
      split at ok
      · exact False.elim (change (same_iff.mpr (equal_sound sat (by assumption))))
      · exact scan_sound sat ok
  · unfold undecided at ok
    split at ok <;> cases ok

def covers (ctx : StepContext) (js : List JudgedW) (f : Fam) : Bool :=
  let p := ctx.context.base
  p.starts.all (fun v => fits f nothing.cube (.val v)) &&
    BranchInduct.check p.prog (fun c =>
      Boundary.visit p js f.term c (target ctx f c f.term)) deep ⟨f.cube, []⟩

theorem covers_sound {ctx js f} (ok : covers ctx js f = true) :
    ctx.context.base.Safe ∧ ctx.Holds ∧
    ∀ j ∈ js, ∀ v, Reached ctx.context.base v → j.Answers v := by
  obtain ⟨starts, test⟩ := (Bool.and_eq_true _ _).mp ok
  let p := ctx.context.base
  have each {v} (inside : f.Has v) : Boundary.Clean p js v ∧
      ∀ w ∈ p.edges v, f.Has w ∧ ctx.judge ⟨v, w⟩ = .ok none := by
    obtain ⟨ρ, c, rfl, sat, good⟩ := on_shape test inside
    obtain ⟨clean, exits⟩ := Boundary.visit_sound sat good
    refine ⟨clean, fun w m => ?_⟩
    obtain ⟨t, rfl, h⟩ := exits _ m
    exact target_sound sat h
  have all {v} (r : Reached p v) : f.Has v := by
    induction r with
    | start m =>
      rename_i v
      exact fits_sound (ρ := fun _ => default) (s := .val v)
        (nothing_valid (T := fun _ => p.prog)).sat (List.all_eq_true.mp starts v m)
    | step _ m ih => exact ((each ih).2 _ m).1
  refine ⟨fun _ r => (each (all r)).1.1, ?_, fun j hj _ r => (each (all r)).1.2 j hj⟩
  intro e take
  have raw {v} (h : ctx.context.Within v) : Reached p v := by
    induction h with
    | start m _ => exact .start m
    | step _ m _ ih => exact .step ih m
  exact ((each (all (raw take.inside))).2 _ take.raw).2

end F0.V11.RecordSteps
