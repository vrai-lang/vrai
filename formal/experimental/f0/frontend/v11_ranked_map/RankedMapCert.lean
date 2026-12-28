import SpecRank
import RankedMap
import RankSym
import SymRefine

namespace F0.V11.Sym.RankedMap
open SourceSem
open F0.V11.RankedMap (Bridge)

/-- Put the run under the starts field so projecting the context cannot
force it. The start certificate rules out the unsuccessful branch. -/
def loaded (c : Context) (i : Nat) : Context :=
  Loads.startAt c (match Loads.initial c.base.prog i with
    | .done raw false => raw
    | _ => [])

theorem loaded_read {g m i c h frames cert pick subs}
    (around : Loads.AroundC g m c i)
    (starts : startCheck c h i frames cert pick subs = true) :
    readC g m = .ok (loaded c i) := by
  obtain ⟨raw, ran, some, _⟩ := init_sound starts
  simp only [loaded, ran]
  exact (Loads.boundC around ran some rfl).1

def waiting (r : Ranked) (c : Cube) (s : Sv) : Sx Bool :=
  (sev r.table c budget [s] (fromAt r 0)).bind fun p =>
    (p.truth c).bind fun yes =>
      if yes then
        (sev r.table c budget [s] (toAt r 0)).bind fun q =>
          (q.truth c).bind fun done => .ok (!done)
      else .ok false

theorem waiting_sound {r : Ranked} {c : Cube} {s : Sv} {ρ} (sat : c.Sat ρ) (h : waiting r c s = .ok true) :
    r.Waits (s.inst ρ) := by
  unfold waiting at h
  cases p : sev r.table c budget [s] (fromAt r 0) <;> rw [p] at h <;> try cases h
  rename_i a
  simp only [Sx.bind] at h
  cases y : a.truth c <;> rw [y] at h <;> try cases h
  rename_i b
  cases b
  · cases h
  simp only [ite_true] at h
  cases q : sev r.table c budget [s] (toAt r 0) <;> rw [q] at h <;> try cases h
  rename_i d
  simp only at h
  cases z : d.truth c <;> rw [z] at h <;> try cases h
  rename_i e
  cases e
  · exact ⟨says_from (r := r) (i := 0) (Nat.le_refl _) (env := [s.inst ρ]) rfl
      ((sev_ok sat p).trans (congrArg Res.ok (truth_sound sat y))),
      says_to (r := r) (i := 0) (Nat.le_refl _) (env := [s.inst ρ]) rfl
      ((sev_ok sat q).trans (congrArg Res.ok (truth_sound sat z)))⟩
  · cases h

/-- Decide the whole action first. Neither a fault nor an incomplete result counts
as disabled. Output states equal to the input do not enable a fairness action. -/
def goal (r : Ranked) (f : Fairness) (c : Cube) (s a : Sv) (k : Clause) : Sx Bool :=
  if k.strong then .fault else
  match (sinterp f.table c budget).rn [a] (.call k.act [.var 0]) with
  | .done ws false => if ws.all (c.equal a) then .ok true else waiting r c s
  | .done _ true => .fault
  | .need w => .need w

theorem unchanged {c : Cube} {ρ} {a : Sv} (sat : c.Sat ρ) :
    ∀ {ws : List Sv}, ws.all (c.equal a) = true →
      (insts ρ ws).filter (!(a.inst ρ).same ·) = []
  | [], _ => rfl
  | w :: ws, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨head, tail⟩ := h
    have eq := same_iff.mpr (equal_sound sat head)
    simp [insts, eq, unchanged sat tail]

theorem goal_sound {r : Ranked} {f : Fairness} {c : Cube} {s a k ρ}
    (sat : c.Sat ρ) (h : goal r f c s a k = .ok true) :
    k.strong = false ∧ ∃ ws, f.changes k (a.inst ρ) = .ok ws ∧
      (ws = [] ∨ r.Waits (s.inst ρ)) := by
  unfold goal at h
  cases strong : k.strong <;> simp only [strong, Bool.false_eq_true, ite_false, ite_true] at h
  · have match_ := (mirror (p := f.table) sat budget).rn [a] (.call k.act [.var 0])
    cases ran : (sinterp f.table c budget).rn [a] (.call k.act [.var 0]) <;>
      rw [ran] at match_ h
    · rename_i ws fault
      cases fault
      · have run_ : run f.table budget [] (.call k.act [.lit (a.inst ρ)]) = .done (insts ρ ws) false := by
          have same : run f.table budget [] (.call k.act [.lit (a.inst ρ)]) =
              run f.table budget [a.inst ρ] (.call k.act [.var 0]) := by
            rw [show budget = budget - 2 + 2 from rfl]
            rfl
          exact same.trans match_
        simp only [Fairness.changes, run_, Run.whole]
        refine ⟨True.intro, _, rfl, ?_⟩
        change (if ws.all (c.equal a) then Sx.ok true else waiting r c s) = .ok true at h
        split at h
        · exact .inl (unchanged sat ‹_›)
        · exact .inr (waiting_sound sat h)
      · cases h
    · cases h
  · cases h

def bridge (r : Ranked) (f : FairRefined) (s : Sv) (x : Ctx) (_ : Unit) : Bool :=
  match sev f.refined.table x.cube budget [s] (.call f.refined.map [.var 0]) with
  | .ok a => f.goals.fairness.clauses.all fun k => isTrue (goal r f.goals.fairness x.cube s a k)
  | _ => false

theorem bridge_sound {r f s T ρ} {x : Ctx} {u} (v : x.Valid T ρ)
    (h : bridge r f s x u = true) : Bridge r f (s.inst ρ) := by
  unfold bridge at h
  split at h
  · rename_i a e
    refine ⟨a.inst ρ, imageOf_env.trans (sev_ok v.sat e), fun k hk => ?_⟩
    exact goal_sound v.sat (isTrue_iff.mp (List.all_eq_true.mp h k hk))
  · cases h

def check (c : Context) (h : Hint) (r : Ranked) (f : FairRefined) (t : Case Unit) : Bool :=
  Case.check (tables c.base.prog h) (bridge r f h.shape) deep (source c h) t

theorem check_sound {c : Context} {h : Hint} {r f v t}
    (ok : check c h r f t = true) (admitted : c.lets none v = .ok true)
    (inv : h.Inv (tables c.base.prog h) v) : Bridge r f v := by
  obtain ⟨⟨_, sat, rfl⟩, preds⟩ := inv
  obtain ⟨ρ, sat, same⟩ := room_sat sat
  rw [← same] at admitted preds ⊢
  exact case_sound (fun _ _ v => bridge_sound v) (source_valid sat admitted preds) ok

/-- The arity and order are checked against the fair requests of this source. -/
def links (c : Context) (h : Hint) (r : Ranked) : List FairRefined → List (Case Unit) → Bool
  | [], [] => true
  | f :: fs, t :: ts => check c h r f t && links c h r fs ts
  | _, _ => false

theorem links_sound {c h r} : ∀ {fs ts}, links c h r fs ts = true →
    ∀ f ∈ fs, ∃ t, check c h r f t = true
  | [], [], _, f, m => by cases m
  | _ :: _, _ :: _, ok, f, m => by
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, first⟩
    exact links_sound rest f m

/-- Check the same reading as the ranking theorem. In particular the invariant
covers every admitted state, and we check the maps on every raw exit. -/
theorem claim {g m k scope i rs r} {c : Context} (h : Hint) {frames cert pick subs t}
    {a : FairContext} {requests ts}
    (around : Loads.AroundC g m c i) (same : c.base.scope = scope)
    (starts : startCheck c h i frames cert pick subs = true) (body : stepCheck c h t = true)
    (read : rankedOf g m k = .ok (rs, r)) (rank : LiveK g m k scope)
    (source : WithinRank.read g m = some a)
    (asked : a.all.map (·.at_) = requests)
    (base : readC g m = .ok a.base.steps.context) (free : a.base.steps.properties = [])
    (maps : Mapped c h i a.all) (goals : links c h r a.judged ts = true) :
    V11.RankedMap.Claim g m k requests := by
  obtain ⟨raw, ran, _, bound, _, inside⟩ := covers h around same starts body
  have agree := Except.ok.inj (base.symm.trans bound.1)
  obtain ⟨safe, ranked⟩ := (liveK_iff ⟨base, agree.symm ▸ bound.2⟩ read).mp rank
  refine ⟨a, rs, r, source, asked, read, ⟨⟨safe, ?_⟩, ?_⟩, ranked, ?_⟩
  · intro e _
    change a.base.steps.judge e = _
    simp [StepContext.judge, free, Program.scan]
  · intro q m
    obtain ⟨_, ok⟩ := maps.each q m
    exact ok.holds agree ran inside
  · intro f m
    obtain ⟨_, ok⟩ := links_sound goals f m
    refine V11.RankedMap.holds ranked fun v w => ?_
    rw [agree] at w
    exact check_sound ok (lets_starts.symm.trans (within_lets w)) (inside v w)

end F0.V11.Sym.RankedMap

namespace F0.V11.Sym.RankedMap
open SourceSem

theorem spec {g m scope i} {c : Context} (h : Hint) {frames cert pick subs t}
    (quots : List (Int × Atom)) {u : RankCert} {d : SpecRank.Reading} {a : FairContext} {ts}
    (around : Loads.AroundC g m c i) (same : c.base.scope = scope)
    (starts : startCheck c h i frames cert pick subs = true) (body : stepCheck c h t = true)
    (decl : SpecRank.read g m = some d) (linked : h.steps = d.witness.table)
    (ok : RankCheck c { h with quots } d.witness u)
    (source : WithinRank.read g m = some a)
    (base : readC g m = .ok a.base.steps.context) (free : a.base.steps.properties = [])
    (maps : Mapped c h i a.all) (goals : links c h d.witness a.judged ts = true) :
    SpecRank.Proved g m d a := by
  obtain ⟨raw, ran, _, bound, safe, inside⟩ := covers h around same starts body
  have agree := Except.ok.inj (base.symm.trans bound.1)
  have o := owes (h := { h with quots }) linked ok (fun v within inv => by
    obtain ⟨ws, look, _⟩ := step_sound body within inv
    exact ⟨ws, look⟩) inside
  obtain ⟨σ, b, _⟩ := o.holds.inhabited bound safe
  have live : d.witness.Holds a.base.steps.context := agree.symm ▸ o.holds
  refine ⟨decl, source, ⟨⟨agree.symm ▸ safe, ?_⟩, ?_⟩, live, ?_⟩
  · intro e _
    change a.base.steps.judge e = _
    simp [StepContext.judge, free, Program.scan]
  · intro q m
    obtain ⟨_, checked⟩ := maps.each q m
    exact checked.holds agree ran inside
  · intro f m
    obtain ⟨_, checked⟩ := links_sound goals f m
    have bridge : ∀ v, a.base.steps.context.Within v → V11.RankedMap.Bridge d.witness f v := by
      intro v w
      rw [agree] at w
      exact check_sound checked (lets_starts.symm.trans (within_lets w)) (inside v w)
    exact ⟨V11.RankedMap.holds live bridge, fun _ hk =>
      SpecRank.transfer (agree.symm ▸ o) bridge hk ⟨σ 0, agree.symm ▸ b.within 0⟩⟩

end F0.V11.Sym.RankedMap
