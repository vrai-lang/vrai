import BranchRegion

/-! Experimental, opt-in check for one branching property. Bind every verdict to
the existing branching reader, SafeW and ViolationW. -/

namespace F0.V11.BranchRegion
open Sym BranchInduct

/-- Preserve symbolic integers. A field of a nullary variant can also split on
its declared constructors. Membership and preservation are checked independently. -/
def shape (g : Surface.Graph) (m : String) (v : V) : Fam := Id.run do
  let base := BranchInduct.pattern v
  let .ok (plan, _) := prepare g m | return base
  let .ok (env, _, owner) := scene plan m | return base
  let some d := declAt env owner | return base
  let .ok [fields] := signature env d | return base
  let doms := fields.zipWith (fun field old =>
    match field.2 with
    | .data t => match signature env t with
      | .ok cs => if cs.all List.isEmpty then Dom.fin ((List.range cs.length).map fun i => .con i [])
        else old
      | _ => old
    | _ => old) base.cube.doms
  return { base with cube := ⟨doms, []⟩ }

def plain (c : BranchContext) : Bool :=
  let r := c.older.older.refined
  r.refined.isEmpty && r.steps.properties.isEmpty && r.steps.context.constraints.isEmpty

theorem older {g m c scope} (bound : BoundW g m scope c)
    (empty : plain c = true) (safe : c.base.Safe) : SafeP g m scope [] [] := by
  simp only [plain, Bool.and_eq_true, List.isEmpty_iff] at empty
  have past := boundP_of_boundW bound
  refine ⟨_, past, ⟨_, boundT_of_boundP past, ?_, by simp⟩, by simp⟩
  apply (RefineContext.safe_nil empty.1.1).mpr
  apply (StepContext.safe_nil empty.1.2).mpr
  unfold Context.Safe
  rw [empty.2]
  exact safe

def reads (j : JudgedW) (i : Nat) (want : Bool) (v : V) : Bool :=
  match j.truth i v with
  | .ok b => b == want
  | _ => false

theorem reads_sound {j i want v} (ok : reads j i want v = true) : j.truth i v = .ok want := by
  unfold reads at ok
  split at ok <;> try contradiction
  rename_i b eq
  rw [eq, beq_iff_eq.mp ok]

def regional (p : Program) (j : JudgedW) (f : Fam) (i : Nat) (want : Bool) : Bool :=
  BranchInduct.check p.prog (stays p j i want f.term) deep ⟨f.cube, []⟩ &&
    if want then p.starts.all (reads j i true) else p.starts.any (reads j i false)

/-- `none` means no verdict, including when the symbolic check declines a region. -/
def decideRegion (p : Program) (j : JudgedW) (f : Fam) : Option Bool :=
  match j.form with
  | .potentiallyAlways (.atom i) => if regional p j f i true then some true else none
  | .inevitably (.atom i) | .inevitablyWithin _ (.atom i) =>
    if regional p j f i false then some false else none
  | _ => none

theorem decideRegion_sound {c : BranchContext} {j f b} (cover : BranchInduct.covers c.base f = true)
    (ok : decideRegion c.base j f = some b) : if b then c.Holds j else ∃ v, c.Fails j (.start v) := by
  have avoid {i} (form : j.form = .inevitably (.atom i) ∨ ∃ k, j.form = .inevitablyWithin k (.atom i))
      (h : regional c.base j f i false = true) : ∃ v, c.Fails j (.start v) := by
    obtain ⟨check, one⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨v, m, no⟩ := List.any_eq_true.mp one
    exact ⟨v, avoids form (region_sound cover check) m (reads_sound no)⟩
  unfold decideRegion at ok
  split at ok <;> try contradiction
  · rename_i i form
    split at ok <;> cases ok
    rename_i h
    obtain ⟨check, all⟩ := (Bool.and_eq_true _ _).mp h
    exact persists form (region_sound cover check) fun v m => reads_sound (List.all_eq_true.mp all v m)
  · rename_i i form
    split at ok <;> cases ok
    exact avoid (.inl form) (by assumption)
  · rename_i k i form
    split at ok <;> cases ok
    exact avoid (.inr ⟨k, form⟩) (by assumption)

def decideSource (g : Surface.Graph) (m : String) : Option (Occurrence × Bool) :=
  match readW g m with
  | .ok c => match c.base.starts, c.judged with
    | v :: _, [j] =>
      let f := shape g m v
      if plain c && BranchInduct.covers c.base f then
        (decideRegion c.base j f).map (j.at_, ·)
      else none
    | _, _ => none
  | _ => none

theorem certified {g m k b} (ok : decideSource g m = some (k, b)) :
    if b then ∃ scope, SafeW g m scope [] [] [k]
    else ∃ scope v, ViolationW g m scope k (.start v) := by
  unfold decideSource at ok
  split at ok <;> try contradiction
  rename_i c read
  split at ok <;> try contradiction
  rename_i v rest j _ js
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i h
  obtain ⟨empty, cover⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨answer, decided, eq⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  have bound : BoundW g m c.base.scope c := ⟨read, rfl⟩
  have safe := older bound empty (BranchInduct.covers_sound cover).1
  have result := decideRegion_sound (c := c) cover decided
  have mem : j ∈ c.judged := by simp [js]
  cases answer
  · obtain ⟨v, bad⟩ := result
    exact ⟨_, v, c, bound, safe, j, mem, rfl, bad⟩
  · refine ⟨_, c, bound, safe, fun k hk => ?_⟩
    exact ⟨j, mem, (List.mem_singleton.mp hk).symm, result⟩

end F0.V11.BranchRegion
