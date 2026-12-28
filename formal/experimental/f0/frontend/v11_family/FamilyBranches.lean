import FamilyCarry

/-!
# Independent case splits for action alternatives

A guard for one alternative need not multiply the cases for another.
Check all alternatives. A nonempty run can be established by one of them,
provided that it has a successor for every assignment in its own split.
-/

namespace F0.V11.Family

/-- Target number of steps per kernel theorem. Also bounds the number
of assignments considered locally for one alternative. -/
def steps : Nat := 24

namespace Cells
open Sym

def checkAll {α : Type} (test : α → Sx Bool) : List α → Sx Bool
  | [] => .ok true
  | x :: xs => (test x).bind fun b => if b then checkAll test xs else .ok false

theorem checkAll_ok {α : Type} {test : α → Sx Bool} {f : α → Bool}
    (ok : ∀ x b, test x = .ok b → f x = b) :
    ∀ {xs b}, checkAll test xs = .ok b → xs.all f = b
  | [], _, h => by cases h; rfl
  | x :: xs, b, h => by
    rw [checkAll] at h
    cases e : test x with
    | ok a =>
      rw [e] at h
      rw [List.all_cons, ok x _ e]
      cases a with
      | false => cases h; rfl
      | true => exact checkAll_ok ok h
    | fault | need => rw [e] at h; cases h

def holdsAll (p : Prog) (c : Cube) (s : Sv) (is : List Nat) : Sx Bool :=
  checkAll (fun i => (sev p c budget [s] (.call i [.var 0])).bind (Sv.truth c)) is

theorem holdsAll_ok {p c s is ρ b} (sat : c.Sat ρ) (h : holdsAll p c s is = .ok b) :
    nice p is (s.inst ρ) = b := by
  unfold holdsAll at h
  unfold nice
  refine checkAll_ok ?_ h
  intro i a e
  cases r : sev p c budget [s] (.call i [.var 0]) with
  | ok t =>
    rw [r] at e
    have v : eval p budget [] (.call i [.lit (s.inst ρ)]) = .ok (V.bool a) :=
      (sev_ok sat r).trans (congrArg _ (truth_sound sat (s := t) e))
    rw [v]
    cases a <;> rfl
  | fault | need => rw [r] at e; cases e

/-- A request about membership in a finite domain or a linear comparison
can be resolved by splitting one of its inputs. The evaluator still has
to decide the question on each branch. -/
def refineRequest (c : Cube) : Want → Want
  | .mark i _ => .split i
  | .ask a =>
    let i := a.ts.findSome? fun (_, i) => match nth c.doms i with
      | some (.fin (_ :: _ :: _)) => some i
      | _ => none
    (i.map Want.split).getD (.ask a)
  | w => w

theorem bind_ok {α β} {s : Sx α} {f : α → Sx β} {b} (h : s.bind f = .ok b) :
    ∃ a, s = .ok a ∧ f a = .ok b := by
  cases s with
  | ok a => exact ⟨a, rfl, h⟩
  | fault | need => cases h

/-- Every check must succeed, even after the answer to the Boolean
question is known. The bit records a guarantee of a successor. -/
def combine {α} (op : Bool → Bool → Bool) (unit : Bool) (f : α → Sx Bool) : List α → Sx Bool
  | [] => .ok unit
  | x :: xs => (f x).bind fun b => (combine op unit f xs).bind fun bs => .ok (op b bs)

def Passed (p : Program) (r : Run) (live : Bool) : Prop :=
  ∃ ws, r = .done ws false ∧ ws.all (nice p.prog p.invariants) = true ∧
    (live = true → ws.isEmpty = false)

theorem Passed.join {p r t b d} (one : Passed p r b) (more : Passed p t d) :
    Passed p (r.join t) (b || d) := by
  obtain ⟨ws, e, a, l⟩ := one
  obtain ⟨ts, h, z, k⟩ := more
  refine ⟨ws ++ ts, by rw [e, h]; rfl, by simp [List.all_append, a, z], ?_⟩
  intro live
  rcases Bool.or_eq_true_iff.mp live with v | v
  · have hv := l v
    simp at hv
    simp [hv]
  · have hv := k v
    simp at hv
    simp [hv]

theorem Passed.all {α p} {f : α → Run} {b : Bool} :
    ∀ {xs}, (∀ v ∈ xs, Passed p (f v) b) →
      Passed p (runs f xs) (!xs.isEmpty && b)
  | [], _ => ⟨[], rfl, rfl, by simp⟩
  | v :: vs, h => by
    have tail := Passed.all (xs := vs) fun x m => h x (List.mem_cons_of_mem _ m)
    have both := (h v List.mem_cons_self).join tail
    cases b <;> simpa [runs] using both

theorem alternatives_ok {α β} {p : Program} {i : α → β} {f : β → Run} {g : α → Sx Bool}
    (ok : ∀ a b, g a = .ok b → Passed p (f (i a)) b) :
    ∀ {xs live}, combine (· || ·) false g xs = .ok live → Passed p (runs f (xs.map i)) live
  | [], _, h => by cases h; exact ⟨[], rfl, rfl, by simp⟩
  | x :: xs, _, h => by
    rw [combine] at h
    obtain ⟨b, hx, h⟩ := bind_ok h
    obtain ⟨bs, hxs, h⟩ := bind_ok h
    cases h
    exact (ok _ _ hx).join (alternatives_ok ok hxs)

theorem cases_ok {α} {g : α → Sx Bool} {live : Bool} :
    ∀ {xs : List α} {x}, combine (· && ·) true g xs = .ok live → x ∈ xs →
      ∃ b, g x = .ok b ∧ (live = true → b = true)
  | [], _, _, m => by cases m
  | _ :: _, _, h, m => by
    rw [combine] at h
    obtain ⟨b, hx, h⟩ := bind_ok h
    obtain ⟨bs, hxs, h⟩ := bind_ok h
    cases h
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨b, hx, fun h => (Bool.and_eq_true_iff.mp h).1⟩
    · obtain ⟨v, e, k⟩ := cases_ok hxs m
      exact ⟨v, e, fun h => k (Bool.and_eq_true_iff.mp h).2⟩

/-- Divide the allowance among all children. If a question needs
more room, leave it for the outer split over the whole group. -/
def focus (f : Cube → Sx Bool) : Nat → Nat → Cube → Sx Bool
  | 0, _, c => f c
  | n + 1, room, c => match f c with
    | .need w => match refineRequest c w with
      | .split i => match c.casesOf i with
        | some ds =>
          if 1 < ds.length && ds.length ≤ room then
            combine (· && ·) true (fun d => focus f n (room / ds.length) d.2) ds
          else .need w
        | none => .need w
      | _ => .need w
    | result => result

theorem focus_ok {p : Program} {ρ} {r : Run} {f : Cube → Sx Bool}
    (ok : ∀ d b, d.Sat ρ → f d = .ok b → Passed p r b) :
    ∀ {n room c live}, Cube.Sat c ρ → focus f n room c = .ok live → Passed p r live := by
  intro n
  induction n with
  | zero => exact fun sat h => ok _ _ sat h
  | succ n ih =>
    intro room c live sat h
    rw [focus] at h
    split at h
    · split at h <;> try cases h
      split at h <;> try cases h
      rename_i ds e
      split at h <;> try cases h
      obtain ⟨d, m⟩ := casesOf_has sat e
      obtain ⟨b, a, k⟩ := cases_ok h m
      obtain ⟨ws, u, z, l⟩ := ih (casesOf_sat sat e m) a
      exact ⟨ws, u, z, l ∘ k⟩
    · exact ok c _ sat h

def preserved (p : Program) (c : Cube) (s t : Sv) : Sx Bool :=
  match holdsAll p.prog c t p.invariants with
  | .need w => if carries p.prog c s t p.invariants then .ok true else .need w
  | r => r

theorem preserved_ok {p : Program} {c s t ρ b} (sat : c.Sat ρ)
    (pre : nice p.prog p.invariants (s.inst ρ) = true) (h : preserved p c s t = .ok b) :
    nice p.prog p.invariants (t.inst ρ) = b := by
  unfold preserved at h
  split at h
  · split at h <;> cases h
    exact carries_ok sat (by assumption) pre
  · exact holdsAll_ok sat h

def runPart (p : Program) (s : Sv) (c : Cube) (n : Nat) (env : List Sv) (a : Act) : Sx Bool :=
  match (sinterp p.prog c n).rn env a with
  | .need w => .need w
  | .done xs false =>
    (checkAll (preserved p c s) xs).bind fun good =>
      if good then .ok (!xs.isEmpty) else .fault
  | .done _ true => .fault

theorem runPart_ok {p : Program} {s c n env a ρ live} (sat : c.Sat ρ)
    (pre : nice p.prog p.invariants (s.inst ρ) = true)
    (h : runPart p s c n env a = .ok live) :
    Passed p (run p.prog n (insts ρ env) a) live := by
  have r := (mirror (p := p.prog) sat n).rn env a
  unfold runPart at h
  split at h <;> try cases h
  rename_i xs e
  rw [e] at r
  obtain ⟨good, checked, h⟩ := bind_ok h
  cases good <;> cases h
  have post := checkAll_ok (f := fun t => nice p.prog p.invariants (Sv.inst ρ t))
    (fun _ _ => preserved_ok sat pre) checked
  exact ⟨insts ρ xs, r, by simp [insts_map, List.all_map, Function.comp_def, post], by simp [insts_map]⟩

private def bodyRequest (c : Cube) (fallback w : Want) : Want :=
  match refineRequest c fallback, refineRequest c w with
  | .split i, .split j => match nth c.doms i, nth c.doms j with
    | some (.fin xs), some (.fin ys) =>
      if 1 < ys.length && ys.length < xs.length && ys.length ≤ steps then .split j else fallback
    | _, _ => fallback
  | _, _ => fallback

/-- A Boolean guard can disable an alternative whose body is safe even
without the guard. Such an alternative promises no successor. If the
body asks for a smaller finite split, try it before deciding the guard. The
children must still check the entire action, including the guard. -/
def guarded (p : Program) (s : Sv) (c : Cube) (fallback : Want) :
    Nat → List Sv → Act → Sx Unit
  | n + 1, env, .require g a => match answer p.prog c env n g with
    | .both => match runPart p s c n env a with
      | .ok _ => .ok ()
      | .need w => .need (bodyRequest c fallback w)
      | .fault => .need fallback
    | _ => .need fallback
  | n + 1, env, .call f es =>
    match nth p.prog.acts f, sEvals (sev p.prog c n env) es with
    | some a, .ok args => guarded p s c fallback n (sFrame args []) a
    | _, _ => .need fallback
  | _, _, _ => .need fallback

theorem guarded_ok {p : Program} {s c ρ fallback} (sat : c.Sat ρ)
    (pre : nice p.prog p.invariants (s.inst ρ) = true) :
    ∀ {n env a}, guarded p s c fallback n env a = .ok () →
      Passed p (run p.prog n (insts ρ env) a) false := by
  intro n
  induction n with
  | zero => intro env a h; cases h
  | succ n ih =>
    intro env a h
    cases a <;> try cases h
    case require g a =>
      rw [guarded] at h
      split at h <;> try cases h
      rename_i e
      have ok := answer_ok (p := p.prog) (env := env) sat n g
      rw [e] at ok
      obtain ⟨b, eb⟩ := ok
      split at h <;> try cases h
      rename_i live part
      change Passed p (onBool (eval p.prog n (insts ρ env) g)
        (fun _ => run p.prog n (insts ρ env) a) (fun _ => .done [] false) (.done [] true) .gap) false
      rw [eb]
      cases b
      · exact ⟨[], rfl, rfl, by simp⟩
      · obtain ⟨ws, good, safe, _⟩ := runPart_ok sat pre part
        exact ⟨ws, good, safe, by simp⟩
    case call f es =>
      rw [guarded] at h
      split at h <;> try cases h
      rename_i a args ea ev
      have m := evals_agrees (es := es) ((mirror (p := p.prog) sat n).ev env)
      change sEvals ((sinterp p.prog c n).ev env) es = _ at ev
      rw [ev] at m
      change Passed p (Run.after (evals (eval p.prog n (insts ρ env)) es) fun vs =>
        match nth p.prog.acts f with
        | some b => run p.prog n (frame vs []) b
        | none => .gap (.frame "action")) false
      rw [show evals (eval p.prog n (insts ρ env)) es = .ok (insts ρ args) from m, ea]
      change Passed p (run p.prog n (frame (insts ρ args) []) a) false
      rw [show ([] : List V) = insts ρ [] from rfl, frame_insts]
      exact ih h

/-- An unsuccessful alternative can only be dismissed if the input is
outside the author's invariant. An unresolved precondition still needs
a split. Even the nonempty-run guarantee is then conditional on admission. -/
def admittedPart (p : Program) (s : Sv) (c : Cube) (n : Nat) (env : List Sv) (a : Act) : Sx Bool :=
  match runPart p s c n env a with
  | .fault => (holdsAll p.prog c s p.invariants).bind fun b =>
    if b then .fault else .ok true
  | .need w => (guarded p s c w n env a).bind fun _ => .ok false
  | r => r

theorem admittedPart_ok {p : Program} {s c n env a ρ live} (sat : c.Sat ρ)
    (pre : nice p.prog p.invariants (s.inst ρ) = true)
    (h : admittedPart p s c n env a = .ok live) :
    Passed p (run p.prog n (insts ρ env) a) live := by
  unfold admittedPart at h
  split at h
  · obtain ⟨b, e, h⟩ := bind_ok h
    rw [(holdsAll_ok sat e).symm.trans pre] at h
    cases h
  · obtain ⟨⟨⟩, part, h⟩ := bind_ok h
    cases h
    exact guarded_ok sat pre part
  · exact runPart_ok sat pre h

/-- Check a choice of literals with one fresh cell. If the body needs
a concrete value, fall back to the original list of alternatives. -/
def shared (p : Program) (s : Sv) (c : Cube) : Nat → List Sv → Core → Act → Option Bool
  | n+1, env, .lit (.list (x :: y :: vs)), a =>
    if c.wf && s.wf c && wfs c env then
      match admittedPart p s (c.add [.fin (x :: y :: vs)]) (n+1) (.cell c.doms.length :: env) a with
      | .ok live => some live
      | _ => none
    else none
  | _, _, _, _ => none

theorem shared_ok {p : Program} {s c ρ} (sat : c.Sat ρ)
    (pre : nice p.prog p.invariants (s.inst ρ) = true) {n env d a live}
    (h : shared p s c n env d a = some live) :
    Passed p (run p.prog (n+1) (insts ρ env) (.any d a)) live := by
  unfold shared at h
  split at h <;> try cases h
  rename_i n x y vs
  split at h <;> try cases h
  rename_i wf
  simp only [Bool.and_eq_true] at wf
  split at h <;> try cases h
  rename_i part
  change Passed p (runs (fun v => run p.prog (n+1) (v :: insts ρ env) a) (x :: y :: vs)) _
  refine Passed.all ?_
  intro v mem
  have same := same_extend (c := c) (ρ := ρ) (ws := [v])
  have ext := sat_add sat wf.1.1 (.cons mem .nil)
  have prev := same_inst same wf.1.2
  have done := admittedPart_ok ext (by rwa [prev]) part
  rw [insts, Sv.inst, same_insts same wf.2,
    show extend ρ c.doms.length [v] c.doms.length = v by simp [extend, nth]] at done
  exact done

/-- A split requested inside a local case can depend on earlier choices.
When the local allowance runs out, try the first input requested by
the action on the full group. All children check the entire step. -/
private def localCases (p : Program) (s : Sv) (c : Cube) (n : Nat) (env : List Sv) (a : Act) : Sx Bool :=
  match focus (fun d => admittedPart p s d n env a) steps steps c with
  | .need w => match (sinterp p.prog c n).rn env a with
    | .need first => match refineRequest c first with
      | .split i => match nth c.doms i with
        | some (.fin (_ :: _ :: _)) => .need (.split i)
        | _ => .need w
      | _ => .need w
    | _ => .need w
  | r => r

private theorem localCases_ok {p : Program} {s c n env a ρ live} (sat : c.Sat ρ)
    (pre : nice p.prog p.invariants (s.inst ρ) = true)
    (h : localCases p s c n env a = .ok live) :
    Passed p (run p.prog n (insts ρ env) a) live := by
  apply focus_ok (f := fun d => admittedPart p s d n env a)
    (n := steps) (room := steps) (fun _ _ d => admittedPart_ok d pre) sat
  unfold localCases at h
  split at h
  · split at h <;> try cases h
    split at h <;> try cases h
    split at h <;> cases h
  · exact h

def branches (p : Program) (s : Sv) (c : Cube) : Nat → List Sv → Act → Sx Bool
  -- A helper can contain a choice whose alternatives need different cells.
  | n + 1, env, .call f es =>
    match nth p.prog.acts f, sEvals (sev p.prog c n env) es with
    | some body, .ok args => branches p s c n (sFrame args []) body
    | _, _ => localCases p s c (n+1) env (.call f es)
  | n + 1, env, .arms alts => combine (· || ·) false (branches p s c n env) alts
  | n + 1, env, .any d a => match shared p s c n env d a with
    | some live => .ok live
    | none => (sElements c (sev p.prog c n env d)).bind fun xs =>
      combine (· || ·) false (fun x => branches p s c n (x :: env) a) xs
  | n, env, a => localCases p s c n env a

theorem branches_ok {p : Program} {s c ρ} (sat : c.Sat ρ)
    (pre : nice p.prog p.invariants (s.inst ρ) = true) :
    ∀ {n env a live}, branches p s c n env a = .ok live →
      Passed p (run p.prog n (insts ρ env) a) live := by
  intro n
  induction n with
  | zero =>
    intro env a live h
    exact localCases_ok sat pre h
  | succ n ih =>
    intro env a live h
    cases a <;>
      try exact localCases_ok sat pre h
    case call f es =>
      rw [branches] at h
      split at h
      · rename_i body args ea ev
        have m := evals_agrees (es := es) ((mirror (p := p.prog) sat n).ev env)
        change sEvals ((sinterp p.prog c n).ev env) es = _ at ev
        rw [ev] at m
        change Passed p (Run.after (evals (eval p.prog n (insts ρ env)) es) fun vs =>
          match nth p.prog.acts f with
          | some b => run p.prog n (frame vs []) b
          | none => .gap (.frame "action")) live
        rw [show evals (eval p.prog n (insts ρ env)) es = .ok (insts ρ args) from m, ea]
        change Passed p (run p.prog n (frame (insts ρ args) []) body) live
        rw [show ([] : List V) = insts ρ [] from rfl, frame_insts]
        exact ih h
      · exact localCases_ok sat pre h
    case arms alts =>
      rw [branches] at h
      change Passed p (runs (run p.prog n (insts ρ env)) alts) live
      simpa only [List.map_id] using alternatives_ok (i := id)
        (f := run p.prog n (insts ρ env)) (p := p) (fun _ _ => ih) h
    case any d a =>
      rw [branches] at h
      split at h
      · cases h
        exact shared_ok sat pre (by assumption)
      obtain ⟨xs, e, k⟩ := bind_ok h
      have m := elements_agrees sat ((mirror (p := p.prog) sat n).ev env d)
      change sElements c ((sinterp p.prog c n).ev env d) = _ at e
      rw [e] at m
      change Passed p (Run.after (elements (eval p.prog n (insts ρ env) d))
        (runs fun x => run p.prog n (x :: insts ρ env) a)) live
      rw [show elements (eval p.prog n (insts ρ env) d) = .ok (insts ρ xs) from m, insts_map (xs := xs)]
      exact alternatives_ok (i := Sv.inst ρ) (f := fun x => run p.prog n (x :: insts ρ env) a)
        (fun x _ => ih (env := x :: env)) k

/-- If the alternatives are safe but none guarantees a successor on
every input, try splitting an input the joint run needs. A successful
child must still discharge both safety and progress. -/
def separate (p : Program) (c : Cube) (s : Sv) : Sx Bool :=
  match nth p.prog.acts p.next with
  | some a => (branches p s c (budget - 1) [s] a).bind fun live =>
    if !p.deadlock || live then .ok true
    else match (sinterp p.prog c (budget - 1)).rn [s] a with
      | .need w => .need w
      | .done _ _ => .ok false
  | none => .fault

theorem separate_ok {limit : Limits} {size : Nat} {p : Program} {c s ρ} (sat : c.Sat ρ) (h : separate p c s = .ok true)
    (pre : nice p.prog p.invariants (s.inst ρ) = true) :
    stepsWell p (nice p.prog p.invariants) limit size (s.inst ρ) = true := by
  unfold separate at h
  split at h <;> try cases h
  rename_i a e
  obtain ⟨b, k, h⟩ := bind_ok h
  split at h
  case isFalse => split at h <;> cases h
  rename_i good
  obtain ⟨ws, u, post, l⟩ := branches_ok sat pre k
  unfold stepsWell movesWell Program.transition
  rw [enterA e, show run p.prog (budget - 1) [s.inst ρ] a = .done ws false from u]
  rcases Bool.or_eq_true_iff.mp good with d | d
  · simp [post, pre, Bool.not_eq_true' _ |>.mp d]
  · have ne := l d
    simp at ne
    simp [post, pre, ne]

end Cells
end F0.V11.Family
