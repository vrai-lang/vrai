import QBranches

/-!
The set of bodies linked for fairness can differ from that linked for next.
Check a job once in the common part. Transfer it only after checking equality
of the common tables, the two action bodies and their symbolic environments.
A fair job with no corresponding next job still has to prove legality directly.
-/
namespace F0.V11.QInd
open Sym

def clip {α} (unused : α) (skip : α → Bool) (xs ys : List α) : List α :=
  List.zipWith (fun a b => if skip b then unused else a) xs ys

theorem clipped {α} {u : α} {skip : α → Bool} : ∀ {xs ys i},
    nth (clip u skip xs ys) i = none ∨ nth (clip u skip xs ys) i = some u ∨
    nth (clip u skip xs ys) i = nth xs i
  | [], _, _ | _ :: _, [], _ => .inl rfl
  | _ :: _, b :: _, 0 => by cases h : skip b <;> simp [clip, nth, h]
  | _ :: xs, _ :: ys, i+1 => clipped (xs:=xs) (ys:=ys) (i:=i)

def common (p q : Prog) : Prog :=
  ⟨clip .unused (fun | .unused => true | _ => false) p.funcs q.funcs,
   clip .unused (fun | .unused => true | _ => false) p.acts q.acts,p.defs⟩

theorem common_extends (p q : Prog) : Extends (common p q) p :=
  ⟨rfl, fun _ => clipped, fun _ => clipped⟩

/-- A guard before a dynamic choice can force case splits on cells
unrelated to the choice. Establish its totality once, before any splits.
Keep guards whose outcome is already known, including disabled actions. -/
def peel (q : Prog) (c : Cube) : Job → Option Job
  | ⟨n+1, env, .require e (.any d body)⟩ =>
    match (sev q c n env e).bind (Sv.truth c) with
    | .need _ => if Typed.check q c n env .boolean e then some ⟨n,env,.any d body⟩ else none
    | _ => none
  | _ => none

theorem peel_sound {q c ρ t u Q} (sat : Cube.Sat c ρ) (h : peel q c t = some u)
    (good : Good (Job.exec q ρ u) Q) : Good (t.exec q ρ) Q := by
  unfold peel at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i test
  cases h
  obtain ⟨b,eq⟩ := Typed.bool_gives (Typed.sound sat test)
  simp only [Job.exec,run,interp,runStep,insts_map,eval] at eq good ⊢
  rw [eq]
  cases b
  · exact good_none
  · exact good

def Box.shared (b : Box) (p : Program) (f : Fairness) (j : JudgedTwo) (t : Job) : Bool :=
  let q := common p.prog f.table
  match peel q b.dom t with
  | some u => b.forall fun c => branches q c (b.landing j direct c) u.fuel u.env u.act
  | none => b.forall fun c => after q t c (b.landing j direct c)

variable {b : Box} {p : Program} {f : Fairness} {j : JudgedTwo}

theorem shared_done (ok : (b.next p).all (b.shared p f j) = true) :
    Completed b p j direct (common p.prog f.table) := by
  intro ρ sat t m
  have h := List.all_eq_true.mp ok _ m
  dsimp only [Box.shared] at h
  split at h
  · rename_i u eq
    obtain ⟨c, sc, pass⟩ := verified sat h
    exact peel_sound sat eq (branches_sound sc (fun w yes => ⟨c,w,sc,yes,rfl⟩) pass)
  · obtain ⟨c, sc, pass⟩ := verified sat h
    exact after_sound sc pass fun w yes => ⟨c,w,sc,yes,rfl⟩

theorem transferred {q r : Prog} {ρ u v ws} (ext : Extends q r)
    (same : Job.env u = Job.env v ∧ u.act = v.act ∧ u.fuel ≤ v.fuel)
    (h : u.exec q ρ = .done ws false) : v.exec r ρ = .done ws false := by
  unfold Job.exec at *
  rw [← same.1, ← same.2.1]
  rcases (interp_extends ext same.2.2).2 (insts ρ u.env) u.act with ⟨g, gap⟩ | eq
  · cases h.symm.trans gap
  · exact eq.symm.trans h

def Copies (b : Box) (p : Program) (f : Fairness) : List (Clause × Job) → List (Option Nat) → Prop
  | [], [] => True
  | x :: xs, none :: is => b.legal p f direct x = true ∧ Copies b p f xs is
  | x :: xs, some i :: is =>
    (match nth (b.next p) i with
     | some u => u.env = x.2.env ∧ u.act = x.2.act ∧ Nat.ble u.fuel x.2.fuel = true
     | none => False) ∧ Copies b p f xs is
  | _, _ => False

theorem copies_legal (tables : common p.prog f.table = common f.table p.prog)
    (done_ : Completed b p j direct (common p.prog f.table)) :
    ∀ {xs links}, Copies b p f xs links → ∀ x ∈ xs, Legal b p f x.2 := by
  intro xs
  induction xs with
  | nil => intro links h x m; cases m
  | cons y ys ih =>
    intro links h x m
    cases links with
    | nil => cases h
    | cons i links =>
      have tail : Copies b p f ys links := by cases i <;> exact h.2
      rcases List.mem_cons.mp m with rfl | m
      · cases i with
        | none => exact legal_of_check h.1
        | some i =>
          have bind := (show Copies b p f (_ :: ys) (some i :: links) from h).1
          split at bind <;> try contradiction
          rename_i u eq
          intro ρ sat ws ran
          have mem := nth_mem eq
          obtain ⟨vs, hu, _⟩ := done_ ρ sat u mem
          have a := transferred (common_extends p.prog f.table) (v := u)
            ⟨rfl,rfl,Nat.le_refl _⟩ hu
          rw [tables] at hu
          refine ⟨vs,transferred (common_extends f.table p.prog)
            ⟨bind.1,bind.2.1,Nat.ble_eq.mp bind.2.2⟩ hu,?_⟩
          exact fun _ m => .inr (member_of_runs a m ran mem)
      · exact ih tail _ m

theorem shared_holds {t : TemporalContext} {links}
    (setup : b.setup t.base t.fairness j = true)
    (tables : common t.base.prog t.fairness.table = common t.fairness.table t.base.prog)
    (ok : (b.next t.base).all (b.shared t.base t.fairness j) = true)
    (fair : Copies b t.base t.fairness (b.fairJobs t.fairness) links) :
    (TwoContext.mk t [j]).Holds j := by
  have done_ := shared_done ok
  apply holds_of_jobs setup _ (copies_legal tables done_ fair)
  intro ρ sat u m
  obtain ⟨vs,h,each⟩ := done_ ρ sat u m
  exact ⟨vs,transferred (common_extends _ _) ⟨rfl,rfl,Nat.le_refl _⟩ h,each⟩

end F0.V11.QInd
