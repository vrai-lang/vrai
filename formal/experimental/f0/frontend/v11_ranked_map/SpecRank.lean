import RankedMap

namespace F0.V11.SpecRank
open Surface SourceSem Frontend Loading

/-- The optional property is only a way to prove the spec obligations. Without
one, use the region rank > 0. In both cases Bridge must cover enabledness. -/
structure Reading where
  position : Nat
  fairness : Nat
  index : Nat
  entry : RankEntry
  property : Option Nat
  witness : Ranked

def read (g : Graph) (m : String) : Option Reading := do
  let (plan, _) ← (prepare g m).toOption
  let (_, owner) ← (ownerOf plan m).toOption
  let [req] := plan.pending | none
  let some (f, fi) ← (leftOutK plan "fairness").toOption | none
  let helper ← (fairAction owner f).toOption
  let some (.mk (.seq xs) _, pos) ← (leftOutK plan "rankings").toOption | none
  let es ← (xs.mapM (rankEntry owner)).toOption
  let [(e, k)] := es.zipIdx.filter (fun x => x.1.target == [req.target.name.text]) | none
  let some (rank, action) := e.level | none
  guard (action == helper)
  let .ok (env, defs, state) := scene plan m | none
  guard (state == owner)
  let .ok n := rankNamed env owner rank | none
  let .ok h := helperNamed env owner helper | none
  match ← (leftOutK plan "properties").toOption with
  | some _ =>
    guard (es.length == 2)
    let j := 1 - k
    let .ok (rs, r) := rankedOf g m j | none
    guard (rs.listed == [r.source.property] && r.source.rank == rank &&
      r.source.helper == helper && r.rank == n && r.helper == h)
    return ⟨pos, fi, k, e, some j, r⟩
  | none =>
    guard (es.length == 1)
    let .ok t := link env [(false, n)] | none
    let i := t.funcs.length
    let done : Core := .op (.rel .le) [.call n [.var 0], .lit (.int 0)]
    let table := { t with defs, funcs := t.funcs ++ [.lit (.bool true), done] }
    return ⟨pos, fi, k, e, none, ⟨⟨k, "", "", "", rank, helper⟩, table, i, i+1, n, h⟩⟩

def Enabled (f : FairRefined) (k : Clause) (v : V) : Prop :=
  ∃ a ws, f.refined.imageOf v = .ok a ∧ f.goals.fairness.changes k a = .ok ws ∧ ws ≠ []

def Taken (f : FairRefined) (k : Clause) (v w : V) : Prop :=
  ∃ a b, f.refined.imageOf v = .ok a ∧ f.refined.imageOf w = .ok b ∧ f.goals.fairness.Takes k a b

structure Obligations (c : Context) (r : Ranked) (f : FairRefined) (k : Clause) : Prop where
  weak : k.strong = false
  node : ∀ v, c.Within v → Enabled f k v → (∃ z, r.rankAt v = .ok z ∧ 0 ≤ z) ∧ r.Enabled c v
  edge : ∀ v w, c.Within v → c.Goes v w → Enabled f k v → Enabled f k w → ¬ Taken f k v w →
    ∃ x y, r.rankAt v = .ok x ∧ r.rankAt w = .ok y ∧ y ≤ x ∧ (r.Helps c v w → y < x)

theorem transfer {c : Context} {r : Ranked} {f : FairRefined} (o : r.Owes c)
    (b : ∀ v, c.Within v → RankedMap.Bridge r f v) {k} (hk : k ∈ f.goals.fairness.clauses)
    (start : ∃ v, c.Within v) : Obligations c r f k := by
  have wait : ∀ v, c.Within v → Enabled f k v → r.Waits v := by
    rintro v i ⟨a, ws, im, changes, on⟩
    obtain ⟨a', im', all⟩ := b v i
    cases im.symm.trans im'
    obtain ⟨_, us, ans, cases'⟩ := all k hk
    cases changes.symm.trans ans
    exact cases'.resolve_left on
  obtain ⟨v, i⟩ := start
  obtain ⟨_, _, all⟩ := b v i
  exact ⟨(all k hk).1, fun w j e => ⟨o.natural w j (wait w j e), o.node w j (wait w j e)⟩,
    fun a d j step p q _ => o.edge a d j step (wait a j p) (wait d (.step j step.1 step.2) q)⟩

end F0.V11.SpecRank

namespace F0.V11.SpecRank

def Proved (g : Surface.Graph) (m : String) (d : Reading) (a : FairContext) : Prop :=
  read g m = some d ∧ WithinRank.read g m = some a ∧ a.whole.Safe ∧
  d.witness.Holds a.base.steps.context ∧ ∀ f ∈ a.judged,
    RankedMap.Holds a.base.steps.context d.witness f ∧
    ∀ k ∈ f.goals.fairness.clauses, Obligations a.base.steps.context d.witness f k

end F0.V11.SpecRank
