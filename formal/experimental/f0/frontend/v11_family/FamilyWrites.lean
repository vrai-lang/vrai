import FamilyAct
import FamilyPoint

/-!
# A worker whose writes vanish when it leaves the view

For a step that only updates the acting worker's entries, a view omitting
that worker already has the projected successor as its current state. It
can therefore witness a failed successor check without adding the actor.
The ordinary argument still handles faults, gaps and state shape.
-/

namespace F0.V11.Family
namespace Writes

open SourceSem (Res)
set_option linter.unusedSectionVars false
variable [Elems]

/-- Follow the original record and the chosen worker through action calls.
A new binder shadows them without becoming an alias. -/
inductive Slot where
  | state | actor | other

def slot (Γ : List Slot) : Core → Slot
  | .var i => (nth Γ i).getD .other
  | _ => .other

def pass (Γ : List Slot) : List Core → List Slot → List Slot
  | [], Δ => Δ
  | e :: es, Δ => pass Γ es (slot Γ e :: Δ)

/-- Fields tested for emptiness by earlier guards on this same input. -/
private def emptyField : Core → Option Nat
  | .op .isEmpty [.op (.proj j) [.var 0]]
  | .op (.rel .le) [.op .len [.op (.proj j) [.var 0]], .lit (.int (.ofNat 0))]
  | .op (.rel .lt) [.op .len [.op (.proj j) [.var 0]], .lit (.int (.ofNat 1))] => some j
  | _ => none

private def remember (js : List Nat) (c : Core) : List Nat :=
  match emptyField c with
  | some j => j :: js
  | none => js

private def EmptyAt (v : V) (js : List Nat) : Prop :=
  ∀ {j fields xs}, j ∈ js → v = .con 0 fields → nth fields j = some (.list xs) → xs = []

private theorem empty_of_test {c k N p j fields xs} (test : emptyField c = some j)
    (yes : eval p k [.con 0 fields] (fill N c) = .ok (.bool true))
    (at_ : nth fields j = some (.list xs)) : xs = [] := by
  have proj (n : Nat) : eval p (n+2) [.con 0 fields] (fill N (.op (.proj j) [.var 0])) = .ok (.list xs) := by
    change opProj j [.con 0 fields] = _
    simp only [opProj, at_]
  have len (n : Nat) : eval p (n+3) [.con 0 fields] (fill N (.op .len [.op (.proj j) [.var 0]])) =
      .ok (.int (.ofNat xs.length)) := by
    change (evals (eval p (n+2) [.con 0 fields])
      [fill N (.op (.proj j) [.var 0])]).bind (apply .len) = _
    rw [evals_cons, proj]
    rfl
  unfold emptyField at test
  split at test <;> cases test
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := by
      match k with
      | 0 | 1 | 2 => cases yes
      | _+3 => exact ⟨_, rfl⟩
    change (evals (eval p (n+2) [.con 0 fields])
      [fill N (.op (.proj j) [.var 0])]).bind (apply .isEmpty) = _ at yes
    rw [evals_cons, proj] at yes
    cases xs <;> first | rfl | cases yes
  all_goals
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := by
      match k with
      | 0 | 1 | 2 | 3 => cases yes
      | _+4 => exact ⟨_, rfl⟩
    change (evals (eval p (n+3) [.con 0 fields])
      [fill N (.op .len [.op (.proj j) [.var 0]]), _]).bind _ = _ at yes
    rw [evals_cons, len] at yes
  · cases xs <;> first | rfl | cases yes
  · change Res.ok (V.bool (ilt (.ofNat xs.length) (.ofNat 1))) = .ok (.bool true) at yes
    simp only [ilt, icmp] at yes
    cases h : ncmp xs.length 1 <;> rw [h] at yes <;> try cases yes
    have := ncmp_lt.mp h
    exact List.length_eq_zero_iff.mp (by omega)

private theorem remembers {js c k N p v} (h : EmptyAt v js)
    (yes : eval p k [v] (fill N c) = .ok (.bool true)) : EmptyAt v (remember js c) := by
  intro j fields xs member src at_
  unfold remember at member
  split at member
  · rcases List.mem_cons.mp member with rfl | tail
    · subst v
      exact empty_of_test (by assumption) yes at_
    · exact h tail src at_
  · exact h member src at_

/-- Both operations affect only the members of their right operand. -/
private def setEdit : Op → Bool
  | .union | .diff => true
  | _ => false

/-- A direct worker, or a constructor with the worker in an atom field.
Other fields need not be constant. The tag selects the field shapes. -/
private def actorField (Γ : List Slot) : Sh → Core → Bool
  | .atom, e => match slot Γ e with
    | .actor => true
    | _ => false
  | _, _ => false

private def actorFields (Γ : List Slot) : List Sh → List Core → Bool
  | s :: ss, e :: es => actorField Γ s e || actorFields Γ ss es
  | _, _ => false

private def carries (Γ : List Slot) : Sh → Core → Bool
  | .data rows, .con tag es => match nth rows tag with
    | some row => actorFields Γ row es
    | none => false
  | s, e => actorField Γ s e

/-- A field comes from the same position in the original record, optionally
with a write to the chosen key. The stored value can be arbitrary. -/
def localField (js : List Nat) (Γ : List Slot) (j : Nat) : Sh → Core → Bool
  | _, .op (.proj l) [e] => match slot Γ e with
    | .state => j == l
    | _ => false
  | .table _, .op .put [.op (.proj l) [e], key, _] => match slot Γ e, slot Γ key with
    | .state, .actor => j == l
    | _, _ => false
  | .set s, .op .toSet [.list [key]] => js.contains j && carries Γ s key
  | .set s, .op op [.op (.proj l) [e], .op .toSet [.list [key]]] => match slot Γ e with
    | .state => j == l && setEdit op && carries Γ s key
    | _ => false
  | _, _ => false

abbrev FieldCheck := List Slot → Nat → Sh → Core → Bool

def checkFields (check : FieldCheck) (Γ : List Slot) : Nat → List Sh → List Core → Bool
  | _, [], [] => true
  | j, s :: ss, e :: es => check Γ j s e && checkFields check Γ (j+1) ss es
  | _, _, _ => false

def checkReturn (check : FieldCheck) (Γ : List Slot) (ss : List Sh) : Core → Bool
  | .con 0 es => checkFields check Γ 0 ss es
  | e => match slot Γ e with
    | .state => true
    | _ => false

def writes (check : FieldCheck) (ts : List Act) (ss : List Sh) : Nat → List Slot → Act → Bool
  | 0, _, _ => false
  | n + 1, Γ, a => match a with
    | .ret e => checkReturn check Γ ss e
    | .require _ a => writes check ts ss n Γ a
    | .let_ _ a | .any _ a => writes check ts ss n (.other :: Γ) a
    | .ite _ a b => writes check ts ss n Γ a && writes check ts ss n Γ b
    | .arms bs => bs.all (writes check ts ss n Γ)
    | .call f es => match nth ts f with
      | some b => writes check ts ss n (pass Γ es []) b
      | _ => false
    | _ => false

variable {N i : Nat} {is : List Nat} {v w : V} {Γ : List Slot} {env : List V} {p : Prog}

private def Represents (v : V) (i : Nat) : Slot → V → Prop
  | .state, u => u = v
  | .actor, u => u = atomV i
  | .other, _ => True

private inductive Tracks (v : V) (i : Nat) : List Slot → List V → Prop where
  | nil : Tracks v i [] []
  | cons {s u Γ env} : Represents v i s u → Tracks v i Γ env → Tracks v i (s :: Γ) (u :: env)

private theorem Tracks.lookup (t : Tracks v i Γ env) {j u} (e : nth env j = some u) :
    Represents v i ((nth Γ j).getD .other) u := by
  induction t generalizing j with
  | nil => cases e
  | cons h t ih =>
    cases j with
    | zero => cases e; exact h
    | succ j => exact ih (j := j) e

private theorem Tracks.read (t : Tracks v i Γ env) {k e u}
    (h : eval p k env (fill N e) = .ok u) : Represents v i (slot Γ e) u := by
  cases k with
  | zero => cases h
  | succ k =>
    unfold slot
    split
    · rename_i j
      simp only [fill, evalAt, evalStep, evLocal] at h
      split at h <;> cases h
      exact t.lookup (by assumption)
    · trivial

private theorem Tracks.pass (t : Tracks v i Γ env) {k} :
    ∀ {es vs Δ us}, evals (eval p k env) (fills N es) = .ok vs →
      Tracks v i Δ us → Tracks v i (Writes.pass Γ es Δ) (frame vs us)
  | [], _, _, _, e, r => by cases e; exact r
  | a :: es, _, _, _, e, r => by
    rw [fills, evals_cons] at e
    generalize hx : eval p k env (fill N a) = x at e
    generalize hy : evals (eval p k env) (fills N es) = y at e
    cases x <;> cases y <;> cases e
    have rest := Tracks.pass t hy (.cons (t.read hx) r)
    exact rest

private theorem projected {k j e fields x z}
    (t : Tracks (.con 0 fields) i Γ env) (a : nth fields j = some x)
    (src : slot Γ e = .state) (eq : eval p k env (fill N (.op (.proj j) [e])) = .ok z) : z = x := by
  cases k with
  | zero => cases eq
  | succ k =>
    change (evals (eval p k env) [fill N e]).bind (apply (.proj j)) = _ at eq
    rw [evals_cons] at eq
    generalize hb : eval p k env (fill N e) = b at eq
    cases b <;> try cases eq
    have value := t.read hb
    rw [src] at value
    change _ = V.con 0 fields at value
    subst value
    change opProj j [.con 0 fields] = _ at eq
    simp only [opProj, a, Res.ok.injEq] at eq
    exact eq.symm

private theorem actor_absent {s k e x y} (miss : i ∉ is) (t : Tracks v i Γ env)
    (h : actorField Γ s e = true) (ev : eval p k env (fill N e) = .ok x) (r : Rel N is s x y) : False := by
  unfold actorField at h
  split at h <;> try cases h
  split at h <;> try cases h
  rename_i actor
  have who := t.read ev
  rw [actor] at who
  change _ = atomV i at who
  subst who
  obtain ⟨j, l, at_, same, _⟩ := r
  cases atomV_inj.mp same
  exact miss (List.mem_of_getElem? at_)

private theorem fields_absent {k} (miss : i ∉ is) (t : Tracks v i Γ env) :
    ∀ {ss es xs ys}, actorFields Γ ss es = true → evals (eval p k env) (fills N es) = .ok xs →
      RelAll N is ss xs ys → False
  | [], _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => by cases h
  | _ :: ss, a :: es, _, _, h, e, r => by
    rw [fills, evals_cons] at e
    generalize hx : eval p k env (fill N a) = x at e
    generalize ht : evals (eval p k env) (fills N es) = us at e
    cases x <;> cases us <;> cases e
    obtain ⟨_, _, _, _, l, rfl, first, tail⟩ := r
    cases l
    rcases Bool.or_eq_true_iff.mp h with head | rest
    · exact actor_absent miss t head hx first
    · exact fields_absent miss t rest ht tail

private theorem at_row {xs ys} : ∀ {rows tag row}, nth rows tag = some row →
    RelAt N is rows tag xs ys → RelAll N is row xs ys
  | [], _, _, h, _ => by cases h
  | _ :: _, 0, _, h, r => by cases h; exact r
  | _ :: rs, t+1, _, h, r => at_row (rows := rs) (tag := t) h r

private theorem absent {k s key x y} (miss : i ∉ is) (t : Tracks v i Γ env)
    (h : carries Γ s key = true) (ev : eval p k env (fill N key) = .ok x) (r : Rel N is s x y) : False := by
  unfold carries at h
  split at h
  · rename_i rows tag es
    split at h <;> try cases h
    rename_i row found
    cases k with
    | zero => cases ev
    | succ k =>
      change (evals (eval p k env) (fills N es)).bind (fun vs => .ok (V.con tag vs)) = _ at ev
      generalize eq : evals (eval p k env) (fills N es) = result at ev
      cases result <;> cases ev
      obtain ⟨_, _, _, l, _, r⟩ := r
      cases l
      exact fields_absent miss t h eq (at_row found r)
  · exact actor_absent miss t h ev r

/-- No element of the edit can appear in this view. Shape validity is
checked separately on the whole successor, including all payloads. -/
private def Invisible (N : Nat) (is : List Nat) (s : Sh) (u : V) : Prop :=
  ∃ zs, u = .list zs ∧ ∀ x y, Rel N is s x y → x ∉ zs

private theorem singleton_invisible {s k key u} (miss : i ∉ is)
    (t : Tracks v i Γ env) (actor : carries Γ s key = true)
    (eq : eval p (k+1) env (fill N (.op .toSet [.list [key]])) = .ok u) :
    Invisible N is s u := by
  cases k with
  | zero => cases eq
  | succ k =>
    change (evals (eval p (k+1) env) [.list [fill N key]]).bind (apply .toSet) = _ at eq
    rw [evals_cons] at eq
    change (((evals (eval p k env) [fill N key]).bind (fun vs => .ok (V.list vs))).bind _).bind _ = _ at eq
    rw [evals_cons] at eq
    generalize ev : eval p k env (fill N key) = q at eq
    cases q <;> cases eq
    rename_i x
    refine ⟨toSet [x], rfl, fun z y r m => ?_⟩
    rw [List.mem_singleton.mp (mem_toSet.mp m)] at r
    exact absent miss t actor ev r

private theorem change_rel {s op xs ys v u}
    (edit : setEdit op = true)
    (r : Rel N is (.set s) (.list xs) (.list ys))
    (one : Invisible N is s v)
    (eq : apply op [.list xs, v] = .ok u) (fit : Fits N (.set s) u) :
    Rel N is (.set s) u (.list ys) := by
  obtain ⟨zs, rfl, none⟩ := one
  obtain ⟨_, _, e, e', _, vy, same⟩ := r
  cases e
  cases e'
  obtain ⟨_, _, rfl, _, valid, _⟩ := fit
  unfold setEdit at edit
  split at edit
  · cases eq
    refine ⟨_, _, rfl, rfl, valid, vy, fun x y rel => ?_⟩
    simp only [mem_toSet, List.mem_append, same x y rel, none x y rel, or_false]
  · cases eq
    refine ⟨_, _, rfl, rfl, valid, vy, fun x y rel => ?_⟩
    have missing : mem x zs = false := Bool.eq_false_iff.mpr fun h => none x y rel (mem_iff.mp h)
    simp only [List.mem_filter, missing, Bool.not_false, and_true, same x y rel]
  · cases edit

private theorem set_write {s k j e key op fields x y u}
    (miss : i ∉ is) (t : Tracks (.con 0 fields) i Γ env)
    (a : nth fields j = some x) (r : Rel N is (.set s) x y)
    (src : slot Γ e = .state) (actor : carries Γ s key = true) (edit : setEdit op = true)
    (eq : eval p (k+1) env (fill N (.op op [.op (.proj j) [e], .op .toSet [.list [key]]])) = .ok u) (fit : Fits N (.set s) u) :
    Rel N is (.set s) u y := by
  cases k with
  | zero => cases eq
  | succ k =>
    change (evals (eval p (k+1) env)
      [fill N (.op (.proj j) [e]), fill N (.op .toSet [.list [key]])]).bind (apply op) = _ at eq
    rw [evals_cons, evals_cons] at eq
    generalize hp : eval p (k+1) env (fill N (.op (.proj j) [e])) = orig at eq
    cases orig <;> try cases eq
    generalize hk : eval p (k+1) env (fill N (.op .toSet [.list [key]])) = val at eq
    cases val <;> try cases eq
    have old := projected t a src hp
    subst old
    obtain ⟨_, _, rfl, rfl, _⟩ := id r
    exact change_rel edit r (singleton_invisible miss t actor hk) eq fit

private theorem field_rel {js k j s e fields x y u} (empty : EmptyAt (.con 0 fields) js) (hi : i < N) (miss : i ∉ is)
    (t : Tracks (.con 0 fields) i Γ env) (a : nth fields j = some x)
    (r : Rel N is s x y) (h : localField js Γ j s e = true)
    (eq : eval p k env (fill N e) = .ok u) (fit : Fits N s u) : Rel N is s u y := by
  obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := by cases k with
    | zero => cases eq
    | succ n => exact ⟨_, rfl⟩
  unfold localField at h
  split at h
  · split at h <;> try cases h
    rename_i src
    cases beq_iff_eq.mp h
    rw [projected t a src eq]
    exact r
  · split at h <;> try cases h
    cases beq_iff_eq.mp h
    rename_i s e key b _ _ src act
    change (evals (eval p k env) [fill N (.op (.proj j) [e]), fill N key, fill N b]).bind (apply .put) = _ at eq
    rw [evals_cons, evals_cons, evals_cons] at eq
    generalize hq : eval p k env (fill N (.op (.proj j) [e])) = q at eq
    cases q <;> try cases eq
    generalize hl : eval p k env (fill N key) = l at eq
    cases l <;> try cases eq
    generalize eval p k env (fill N b) = z at eq
    cases z <;> try cases eq
    have val := projected t a src hq
    have who := t.read hl
    rw [act] at who
    change _ = atomV i at who
    subst val
    subst who
    obtain ⟨f, g, rfl, rfl, rel⟩ := r
    change opPut [.list (tab N f), atomV i, _] = _ at eq
    simp only [opPut, tab_from, put_tab (Nat.zero_le i) (by omega : i < 0 + N), Res.ok.injEq] at eq
    subst u
    refine ⟨_, g, by rw [tab_from], rfl, fun l m at_ => ?_⟩
    have ne : m ≠ i := fun c => miss (c ▸ List.mem_of_getElem? at_)
    rw [upd, ite_eq_right ne]
    exact rel l m at_
  · obtain ⟨test, actor⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨xs, _, rfl, rfl, _, valid, old⟩ := r
    have e := empty (List.contains_iff_mem.mp test) rfl a
    subst xs
    obtain ⟨_, rfl, none⟩ := singleton_invisible miss t actor eq
    obtain ⟨_, _, l, _, fresh, _⟩ := fit
    cases l
    refine ⟨_, _, rfl, rfl, fresh, valid, fun x y rel => ?_⟩
    simp only [← old x y rel, none x y rel, List.not_mem_nil]
  · split at h <;> try cases h
    rename_i src
    obtain ⟨h, actor⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨same, edit⟩ := Bool.and_eq_true_iff.mp h
    cases beq_iff_eq.mp same
    exact set_write miss t a r src actor edit eq fit
  · cases h

private theorem fields_rel {js fields k} (empty : EmptyAt (.con 0 fields) js) (hi : i < N) (miss : i ∉ is) (t : Tracks (.con 0 fields) i Γ env) :
    ∀ {j ss es xs ys us}, (∀ l, nth fields (j + l) = nth xs l) → RelAll N is ss xs ys →
      checkFields (localField js) Γ j ss es = true → evals (eval p k env) (fills N es) = .ok us →
      RelAll N (List.range N) ss us us → RelAll N is ss us ys
  | _, [], [], _, _, _, _, r, _, e, _ => by cases e; exact ⟨rfl, r.2⟩
  | _, [], _ :: _, _, _, _, _, _, h, _, _ | _, _ :: _, [], _, _, _, _, _, h, _, _ => by cases h
  | j, s :: ss, a :: es, _, _, _, off, r, h, e, fit => by
    obtain ⟨x, y, xs, ys, rfl, rfl, r, tail⟩ := r
    obtain ⟨head, rest⟩ := Bool.and_eq_true_iff.mp h
    rw [fills, evals_cons] at e
    generalize hx : eval p k env (fill N a) = x' at e
    generalize ht : evals (eval p k env) (fills N es) = us at e
    cases x' <;> cases us <;> cases e
    obtain ⟨_, _, _, _, l, l', good, restGood⟩ := fit
    cases l
    cases l'
    refine ⟨_, _, _, _, rfl, rfl, field_rel empty hi miss t (off 0) r head hx good,
      fields_rel empty hi miss t (fun l => ?_) tail rest ht restGood⟩
    rw [show j + 1 + l = j + (l + 1) by omega, off]
    rfl

private theorem returned {js ss k e u} (empty : EmptyAt v js) (hi : i < N) (miss : i ∉ is)
    (r : Rel N is (.data [ss]) v w) (t : Tracks v i Γ env)
    (h : checkReturn (localField js) Γ ss e = true) (eq : eval p k env (fill N e) = .ok u) :
    Fits N (.data [ss]) u → Rel N is (.data [ss]) u w := by
  intro fit
  unfold checkReturn at h
  split at h
  · rename_i es
    obtain ⟨tag, xs, ys, rfl, rfl, r⟩ := r
    cases tag with
    | succ n => exact False.elim r
    | zero =>
      cases k with
      | zero => cases eq
      | succ k =>
        change (evals (eval p k env) (fills N es)).bind (fun vs => .ok (V.con 0 vs)) = _ at eq
        generalize ev : evals (eval p k env) (fills N es) = result at eq
        cases result <;> cases eq
        obtain ⟨_, _, _, l, l', good⟩ := fit
        cases l
        cases l'
        exact ⟨_, _, _, rfl, rfl, fields_rel empty hi miss t (fun l => by rw [Nat.zero_add]) r h ev good⟩
  · split at h <;> cases h
    rename_i src
    have val := t.read eq
    rw [src] at val
    change u = v at val
    exact val.symm ▸ r

/-- A shared-field action may compute any new values for other fields.
Every table must be projected from the same position of the tracked input. -/
private def copies (Γ : List Slot) (j : Nat) : Sh → Core → Bool
  | .table _, .op (.proj l) [e] => match slot Γ e with
    | .state => j == l
    | _ => false
  | .table _, _ => false
  | _, _ => true

def sameTables (S : Sh) (v u : V) : Prop :=
  ∀ i, tableKey S (point i S v) = tableKey S (point i S u)

private theorem copy_fields {fields k} (t : Tracks (.con 0 fields) i Γ env) :
    ∀ {j ss es xs ys us}, (∀ l, nth fields (j+l) = nth xs l) → RelAll N is ss xs ys →
      checkFields copies Γ j ss es = true → evals (eval p k env) (fills N es) = .ok us →
      ∀ a, tableEntries ss (points a ss xs) = tableEntries ss (points a ss us)
  | _, [], [], _, _, _, _, _, _, _, _ => by simp [points]
  | _, [], _ :: _, _, _, _, _, _, h, _, _ | _, _ :: _, [], _, _, _, _, _, h, _, _ => by cases h
  | j, s :: ss, b :: es, _, _, _, off, r, h, e, a => by
    obtain ⟨x, y, xs, ys, rfl, rfl, r, tail⟩ := r
    obtain ⟨head, rest⟩ := Bool.and_eq_true_iff.mp h
    rw [fills, evals_cons] at e
    generalize hx : eval p k env (fill N b) = x' at e
    generalize ht : evals (eval p k env) (fills N es) = us at e
    cases x' <;> cases us <;> cases e
    have ih := copy_fields t (j := j+1) (fun l => by
      rw [show j + 1 + l = j + (l + 1) by omega, off]
      rfl) tail rest ht a
    simp only [points, tableEntries, ih]
    unfold copies at head
    split at head
    · split at head <;> try cases head
      rename_i src
      cases beq_iff_eq.mp head
      rw [projected t (off 0) src hx]
    · cases head
    · rename_i noTable _
      cases s <;> try rfl
      exact (noTable _ rfl).elim

private theorem tables_returned {ss k e u}
    (fits : Fits N (.data [ss]) v) (t : Tracks v i Γ env)
    (h : checkReturn copies Γ ss e = true) (eq : eval p k env (fill N e) = .ok u) :
    sameTables (.data [ss]) v u := by
  unfold checkReturn at h
  split at h
  · rename_i es
    obtain ⟨tag, xs, ys, rfl, _, r⟩ := fits
    cases tag with
    | succ n => exact False.elim r
    | zero =>
      cases k with
      | zero => cases eq
      | succ k =>
        change (evals (eval p k env) (fills N es)).bind (fun vs => .ok (V.con 0 vs)) = _ at eq
        generalize ev : evals (eval p k env) (fills N es) = result at eq
        cases result <;> cases eq
        exact fun j => congrArg V.list (copy_fields t (fun l => by rw [Nat.zero_add]) r h ev j)
  · split at h <;> cases h
    rename_i src
    have val := t.read eq
    rw [src] at val
    change u = v at val
    subst u
    exact fun _ => rfl

private theorem after {α} {a : Res α} {f : α → Run} {u} (e : Has (Run.after a f) (.to u)) :
    ∃ x, a = .ok x ∧ Has (f x) (.to u) := by
  cases a with
  | ok x => exact ⟨_, rfl, e⟩
  | _ => cases e

private theorem guard_to {a : Res V} {yes no : Unit → Run} {u}
    (e : Has (onBool a yes no (.done [] true) .gap) (.to u)) :
    Has (yes ()) (.to u) ∨ Has (no ()) (.to u) := by
  cases a with
  | ok x =>
    cases x <;> try cases e
    rename_i b
    cases b
    · exact .inr e
    · exact .inl e
  | _ => cases e

private theorem writes_sound {ts ss check} {Q : V → Prop} (ta : p.acts = fillAs N ts)
    (ok : ∀ {Γ env k e u}, Tracks v i Γ env → checkReturn check Γ ss e = true →
      eval p k env (fill N e) = .ok u → Q u) :
    ∀ {n Γ a k env u}, writes check ts ss n Γ a = true → Tracks v i Γ env →
      Has (run p k env (fillA N a)) (.to u) → Q u
  | 0, _, _, _, _, _, h, _, _ => by cases h
  | _+1, _, _, 0, _, _, _, _, e => by cases e
  | n+1, Γ, a, k+1, env, u, h, t, e => by
    unfold writes at h
    split at h
    · rename_i b
      change Has (Run.after (eval p k env (fill N b)) fun x => .done [x] false) (.to u) at e
      obtain ⟨x, ev, mem⟩ := after e
      cases List.mem_singleton.mp mem
      exact ok t h ev
    · rename_i b a
      change Has (onBool (eval p k env (fill N b)) (fun _ => run p k env (fillA N a))
        (fun _ => .done [] false) (.done [] true) .gap) (.to u) at e
      rcases guard_to e with e | e
      · exact writes_sound ta ok h t e
      · cases e
    · rename_i b a
      change Has (Run.after (eval p k env (fill N b)) fun x => run p k (x :: env) (fillA N a)) (.to u) at e
      obtain ⟨x, _, run⟩ := after e
      exact writes_sound ta ok h (.cons trivial t) run
    · rename_i d a
      change Has (Run.after (elements (eval p k env (fill N d)))
        (runs fun x => run p k (x :: env) (fillA N a))) (.to u) at e
      obtain ⟨_, _, run⟩ := after e
      obtain ⟨_, _, H⟩ := has_runs run
      exact writes_sound ta ok h (.cons trivial t) H
    · rename_i c a b
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      change Has (onBool (eval p k env (fill N c)) (fun _ => run p k env (fillA N a))
        (fun _ => run p k env (fillA N b)) (.done [] true) .gap) (.to u) at e
      rcases guard_to e with e | e
      · exact writes_sound ta ok ha t e
      · exact writes_sound ta ok hb t e
    · rename_i bs
      change Has (runs (run p k env) (fillAs N bs)) (.to u) at e
      obtain ⟨_, m, H⟩ := has_runs e
      obtain ⟨b, mb, rfl⟩ := mem_fillAs m
      exact writes_sound ta ok (List.all_eq_true.mp h b mb) t H
    · rename_i f es
      split at h <;> try cases h
      rename_i b src
      simp only [fillA, runAt, runStep, rnCall, ta, nth_fillAs src] at e
      change Has (Run.after (evals (eval p k env) (fills N es)) fun vs =>
        run p k (frame vs []) (fillA N b)) (.to u) at e
      obtain ⟨_, ev, H⟩ := after e
      exact writes_sound ta ok h (t.pass ev .nil) H
    · cases h

/-- Only the tracked input state can certify an unchanged return. -/
private def stutters (slots : List Slot) : Act → Bool
  | .ret e => match slot slots e with
    | .state => true
    | _ => false
  | _ => false

/-- A state-changing return can only take a non-stuttering path. Require
zero additional witnesses for each guard along such a path. -/
private def changesLocal (fs : List Core) (ts : List Act) (S : Sh) :
    Nat → List Sh → List Slot → Act → Bool
  | 0, _, _, _ => false
  | n+1, Γ, slots, a => match a with
    | .require c a => match wid fs n Γ c with
      | some w => w.t.getD 0 == 0 && changesLocal fs ts S n Γ slots a
      | _ => false
    | .ite c a b => match wid fs n Γ c with
      | some w =>
        (stutters slots a || (w.t.getD 0 == 0 && changesLocal fs ts S n Γ slots a)) &&
        (stutters slots b || (w.f.getD 0 == 0 && changesLocal fs ts S n Γ slots b))
      | _ => false
    | .arms bs => bs.all (changesLocal fs ts S n Γ slots)
    | .call f es => match infs (inf n Γ) es, nth ts f with
      | some ss, some b => changesLocal fs ts S n ss.reverse (pass slots es []) b
      | _, _ => false
    | a => match widA fs ts S (n+1) Γ a with
      | some w => w.to == 0
      | _ => false

private theorem changed {a k u slots} (t : Tracks v i slots env) (diff : u ≠ v)
    (step : Has (run p k env (fillA N a)) (.to u)) : stutters slots a = false := by
  cases k with
  | zero => cases step
  | succ k =>
    unfold stutters
    split <;> try rfl
    rename_i e
    split <;> try rfl
    rename_i src
    change Has (Run.after (eval p k env (fill N e)) fun x => .done [x] false) (.to u) at step
    obtain ⟨x, ev, mem⟩ := after step
    cases List.mem_singleton.mp mem
    have same := t.read ev
    rw [src] at same
    exact (diff same).elim

private theorem changes_seen {P : Nat → Prog} {fs ts S u}
    (T : Text P fs) (ta : ∀ n, (P n).acts = fillAs n ts) (diff : u ≠ v) :
    ∀ {n Γ slots a k env}, changesLocal fs ts S n Γ slots a = true → n ≤ k →
      Tracks v i slots env → Has (run (P N) k env (fillA N a)) (.to u) →
      Seen N Γ env (some 0) fun is vs =>
        Shown N is S (run (P is.length) k vs (fillA is.length a)) (.to u)
  | 0, _, _, _, _, _, h, _, _, _ => by cases h
  | n+1, Γ, slots, a, k, env, h, le, t, step => by
    obtain ⟨k, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    have le := Nat.le_of_succ_le_succ le
    unfold changesLocal at h
    split at h
    · rename_i c a
      split at h <;> try cases h
      rename_i wc hc
      obtain ⟨zero, body⟩ := Bool.and_eq_true_iff.mp h
      change Has (onBool (eval (P N) k env (fill N c)) (fun _ => run (P N) k env (fillA N a))
        (fun _ => .done [] false) (.done [] true) .gap) (.to u) at step
      refine branch_seen (S := S) (wid_seen T hc) le
        (f' := fun is vs _ => run (P is.length) k vs (fillA is.length a))
        (g' := fun _ _ _ => .done [] false) step (fun _ => rfl)
        (fun H => ⟨0, changes_seen T ta diff body le t H, ?_⟩)
        (fun H => by cases H) (fun ne => (ne u rfl).elim)
      exact Nat.le_of_eq (beq_iff_eq.mp zero)
    · rename_i c a b
      split at h <;> try cases h
      rename_i wc hc
      obtain ⟨yes, no⟩ := Bool.and_eq_true_iff.mp h
      change Has (onBool (eval (P N) k env (fill N c)) (fun _ => run (P N) k env (fillA N a))
        (fun _ => run (P N) k env (fillA N b)) (.done [] true) .gap) (.to u) at step
      refine branch_seen (S := S) (wid_seen T hc) le
        (f' := fun is vs _ => run (P is.length) k vs (fillA is.length a))
        (g' := fun is vs _ => run (P is.length) k vs (fillA is.length b))
        step (fun _ => rfl) ?_ ?_ (fun ne => (ne u rfl).elim)
      · intro H
        rw [changed t diff H, Bool.false_or] at yes
        obtain ⟨zero, body⟩ := Bool.and_eq_true_iff.mp yes
        exact ⟨0, changes_seen T ta diff body le t H, Nat.le_of_eq (beq_iff_eq.mp zero)⟩
      · intro H
        rw [changed t diff H, Bool.false_or] at no
        obtain ⟨zero, body⟩ := Bool.and_eq_true_iff.mp no
        exact ⟨0, changes_seen T ta diff body le t H, Nat.le_of_eq (beq_iff_eq.mp zero)⟩
    · rename_i bs
      change Has (runs (run (P N) k env) (fillAs N bs)) (.to u) at step
      obtain ⟨_, m, H⟩ := has_runs step
      obtain ⟨b, mb, rfl⟩ := mem_fillAs m
      refine (changes_seen T ta diff (List.all_eq_true.mp h b mb) le t H).mono (.refl _) ?_
      exact fun is vs _ _ s => shown_runs (f := run (P is.length) k vs) (fillAs_mem mb) s
    · rename_i f es
      split at h <;> try cases h
      rename_i ss b args src
      simp only [run_filled_call ta src k es] at step ⊢
      obtain ⟨xs, ev, H⟩ := after step
      have tracks := t.pass ev .nil
      rw [frame_eq, List.append_nil] at tracks
      obtain ⟨m, W, eq, len, see⟩ := changes_seen T ta diff h le tracks H
      refine ⟨m, W, eq, len, fun is win sub vs R => ?_⟩
      have rel := infs_rel (p := P N) (q := P is.length) win le R args
      rw [ev] at rel
      dsimp only
      generalize evals (eval (P is.length) k vs) (fills is.length es) = r at rel ⊢
      cases r <;> try exact rel.elim
      exact see is win sub _ (relAll_reverse rel)
    · split at h <;> try cases h
      rename_i w hw
      rw [← beq_iff_eq.mp h]
      exact widA_seen T ta hw (k+1) (Nat.succ_le_succ le) env (.to u) step

private def changeCost (fs : List Core) (ts : List Act) (S : Sh) (n : Nat) (a : Act) (w : Nat) :=
  if changesLocal fs ts S n [.atom, S] [.actor, .state] a then 0 else w

/-- Only a successful successor may omit the acting worker. -/
private def singleCost (js : List Nat) (fs : List Core) (n : Nat) (ts : List Act) (S : Sh) (a : Act) (w : Wa) : Nat :=
  match a, S with
  | .any everyAtom b, .data [ss] =>
    if writes (localField js) ts ss n [.actor, .state] b then changeCost fs ts S n b (w.to - 1) else w.to
  | _, _ => w.to

/-- A retained actor gives the usual transition. An omitted actor gives
the very same projection as the input, which already passed the filter. -/
private theorem single {js : List Nat} {n : Nat} {P : Nat → Prog} {fs ts S a w k u} {Γ : List Sh}
    (T : Text P fs) (ta : ∀ n, (P n).acts = fillAs n ts)
    (hw : widA fs ts S (n+2) Γ a = some w) (le : n+2 ≤ k)
    (input : (∃ e, a = .ret e) ∨ ∃ v, Γ = [S] ∧ env = [v] ∧ EmptyAt v js)
    (step : Has (run (P N) k env (fillA N a)) (.to u)) :
    Seen N Γ env (some (singleCost js fs (n+1) ts S a w)) fun is vs =>
      Shown N is S (run (P is.length) k vs (fillA is.length a)) (.to u) ∨
      ∃ y ∈ vs, Fits N S u → Rel N is S u y := by
  have plain := (widA_seen T ta hw k le env (.to u) step).mono (.refl _) (Q := fun is vs =>
    Shown N is S (run (P is.length) k vs (fillA is.length a)) (.to u) ∨
      ∃ y ∈ vs, Fits N S u → Rel N is S u y) fun _ _ _ _ h => .inl h
  unfold singleCost
  split <;> try exact plain
  rename_i b ss
  split <;> try exact plain
  rename_i writes
  rcases input with ⟨_, e⟩ | ⟨v, rfl, rfl, empty⟩
  · cases e
  change (widA fs ts (.data [ss]) (n+1) [.atom, .data [ss]] b).map (fun w => Wa.mk (w.to + 1) (w.x + 1)) = some w at hw
  obtain ⟨width, body, rfl⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  change Has (runs (fun x => run (P N) (k+1) (x :: [v]) (fillA N b)) (atoms N)) (.to u) at step
  obtain ⟨_, m, H⟩ := has_runs step
  obtain ⟨i, mi, rfl⟩ := List.mem_map.mp m
  have hi := List.mem_range.mp mi
  by_cases diff : u = v
  · refine .always fun is vs _ R => ?_
    obtain ⟨_, y, _, _, e, rfl, r, _, rfl⟩ := R
    cases e
    exact .inr ⟨y, List.mem_cons_self, fun _ => diff.symm ▸ r⟩
  have seen : Seen N [.atom, .data [ss]] [atomV i, v]
      (some (changeCost fs ts (.data [ss]) (n+1) b width.to)) fun is vs =>
        Shown N is (.data [ss]) (run (P is.length) (k+1) vs (fillA is.length b)) (.to u) := by
    unfold changeCost
    split
    · rename_i ok
      exact changes_seen (i := i) T ta diff ok (by omega) (.cons rfl (.cons rfl .nil)) H
    · exact widA_seen T ta body (k+1) (by omega) [atomV i, v] (.to u) H
  obtain ⟨_, W, eq, len, showIt⟩ := seen
  cases eq
  refine ⟨_, W, rfl, len, fun is win kept vs R => ?_⟩
  by_cases has : i ∈ is
  · obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp has
    have see := showIt is win kept (atomV j :: vs) ⟨_, _, _, _, rfl, rfl, ⟨j, i, at_, rfl, rfl⟩, R⟩
    left
    change Shown N is _ (runs (fun x => run (P is.length) (k+1) (x :: vs) (fillA is.length b))
      (atoms is.length)) _
    exact shown_runs (List.mem_map.mpr ⟨j, List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1, rfl⟩) see
  · obtain ⟨_, y, _, _, e, rfl, r, _, rfl⟩ := R
    cases e
    exact .inr ⟨y, List.mem_cons_self, writes_sound (Q := fun u => Fits N (.data [ss]) u → Rel N is (.data [ss]) u y)
      (ta N) (fun t h e => returned empty hi has r t h e) writes (.cons rfl (.cons rfl .nil)) H⟩

/-- A guard before the choice has its own positive witnesses. Keep
them even when the chosen worker's write is invisible in a view. -/
private def guardedCost (fs : List Core) (ts : List Act) (S : Sh) : Nat → List Nat → Act → Wa → Nat
  | n + 1, js, .require c a, w =>
    match wid fs (n+2) [S] c, widA fs ts S (n+2) [S] a with
    | some wc, some wa => wc.t.getD 0 + guardedCost fs ts S n (remember js c) a wa
    | _, _ => w.to
  | n, js, a, w => singleCost js fs (n+1) ts S a w

private theorem guarded {js : List Nat} {n : Nat} {P : Nat → Prog} {fs ts S a w k u} {Γ : List Sh}
    (T : Text P fs) (ta : ∀ n, (P n).acts = fillAs n ts)
    (hw : widA fs ts S (n+2) Γ a = some w) (le : n+2 ≤ k)
    (input : (∃ e, a = .ret e) ∨ ∃ v, Γ = [S] ∧ env = [v] ∧ EmptyAt v js)
    (step : Has (run (P N) k env (fillA N a)) (.to u)) :
    Seen N Γ env (some (guardedCost fs ts S n js a w)) fun is vs =>
      Shown N is S (run (P is.length) k vs (fillA is.length a)) (.to u) ∨
      ∃ y ∈ vs, Fits N S u → Rel N is S u y := by
  induction n generalizing js a w k with
  | zero => exact single (n := 0) T ta hw le input step
  | succ n ih =>
    cases a <;> try exact single (n := n+1) T ta hw le input step
    rename_i c a
    rcases input with ⟨_, h⟩ | ⟨v, rfl, rfl, empty⟩
    · cases h
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have le : n + 2 ≤ k := by omega
    rw [widA] at hw
    split at hw <;> try cases hw
    rename_i wc wa hc ha
    rw [guardedCost, hc, ha]
    change Has (onBool (eval (P N) k [v] (fill N c))
      (fun _ => run (P N) k [v] (fillA N a)) (fun _ => .done [] false)
      (.done [] true) .gap) (.to u) at step
    generalize yes : eval (P N) k [v] (fill N c) = r at step
    cases r <;> try cases step
    rename_i x
    cases x <;> try cases step
    rename_i b
    cases b <;> try cases step
    have guard := wid_seen (N := N) T hc k le [v]
    rw [yes] at guard
    have body := ih ha le (.inr ⟨v, rfl, rfl, remembers empty yes⟩) step
    have cost : Most (lplus wc.t (some (guardedCost fs ts S n (remember js c) a wa)))
        (some (wc.t.getD 0 + guardedCost fs ts S n (remember js c) a wa)) := by
      cases wc.t <;> intro m eq <;> cases eq
      exact ⟨_, rfl, Nat.le_refl _⟩
    refine (guard.both body (R := fun is vs =>
      Shown N is S (run (P is.length) (k+1) vs (fillA is.length (.require c a))) (.to u) ∨
      ∃ y ∈ vs, Fits N S u → Rel N is S u y) ?_).mono cost (fun _ _ _ _ h => h)
    intro is vs _ _ good seen
    change Shown N is S (onBool (eval (P is.length) k vs (fill is.length c))
      (fun _ => run (P is.length) k vs (fillA is.length a)) (fun _ => .done [] false)
      (.done [] true) .gap) (.to u) ∨ _
    rw [same_bool good]
    exact seen

/-- A failure of a check on table entries alone cannot have come from
an alternative that copies all those tables. Other checks still pay
for this alternative, including any changes to shared fields. -/
private def preservesTables (ts : List Act) (a : Act) : Sh → Bool
  | .data [ss] => writes copies ts ss 999 [.state] a
  | _ => false

private theorem preserved {ts a S k u}
    (ta : p.acts = fillAs N ts) (fits : Fits N S v) (h : preservesTables ts a S = true)
    (step : Has (run p k [v] (fillA N a)) (.to u)) : sameTables S v u := by
  unfold preservesTables at h
  split at h <;> try cases h
  exact writes_sound (i := 0) ta (fun t hr eq => tables_returned fits t hr eq) h (.cons rfl .nil) step

/-- Each alternative has its own actor and write check. Other
alternatives still pay their full cost for a successor. -/
private def alternative (tables : Bool) (fs : List Core) (ts : List Act) (S : Sh) (a : Act) : Option Wa :=
  (widA fs ts S 999 [S] a).map fun w => { w with
    to := if tables && preservesTables ts a S then 0 else guardedCost fs ts S 997 [] a w }

def cost (tables : Bool) (fs : List Core) (ts : List Act) (S : Sh) (a : Act) (w : Wa) : Nat :=
  match a with
  | .arms bs => match widArms (alternative tables fs ts S) bs with
    | some u => u.to
    | none => w.to
  | a => guardedCost fs ts S 998 [] a w

theorem successor {tables : Bool} {P : Nat → Prog} {fs ts S a w k u} {Γ : List Sh}
    (T : Text P fs) (ta : ∀ n, (P n).acts = fillAs n ts)
    (hw : widA fs ts S 1000 Γ a = some w) (le : 1000 ≤ k)
    (input : (∃ e, a = .ret e) ∨ ∃ v, Γ = [S] ∧ env = [v])
    (different : tables = true → ∀ v ∈ env, Fits N S v → ¬ sameTables S v u)
    (own : RelAll N (List.range N) Γ env env)
    (step : Has (run (P N) k env (fillA N a)) (.to u)) :
    Seen N Γ env (some (cost tables fs ts S a w)) fun is vs =>
      Shown N is S (run (P is.length) k vs (fillA is.length a)) (.to u) ∨
      ∃ y ∈ vs, Fits N S u → Rel N is S u y := by
  unfold cost
  split
  · rename_i bs
    split
    · rename_i width h
      rcases input with ⟨_, impossible⟩ | ⟨v, rfl, rfl⟩
      · cases impossible
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      change Has (runs (run (P N) k [v]) (fillAs N bs)) (.to u) at step
      obtain ⟨_, m, act⟩ := has_runs step
      obtain ⟨a, ma, rfl⟩ := mem_fillAs m
      obtain ⟨_, wa, lim⟩ := widArms_mem h ma
      obtain ⟨w', body, rfl⟩ := Option.map_eq_some_iff.mp wa
      have off : (tables && preservesTables ts a S) = false := by
        apply Bool.eq_false_iff.mpr
        intro both
        obtain ⟨h, copies⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨_, _, _, _, left, right, r, _⟩ := own
        cases left
        cases right
        exact different h v List.mem_cons_self r (preserved (ta N) r copies act)
      simp only [off, Bool.false_eq_true, ite_false] at lim
      have seen := guarded (js := []) (n := 997) T ta body (by omega) (.inr ⟨v, rfl, rfl, by simp [EmptyAt]⟩) act
      refine seen.mono (.nat (lim (.to u))) fun is vs _ _ result => ?_
      exact result.imp_left (shown_runs (f := run (P is.length) k vs) (fillAs_mem ma))
    · exact guarded (js := []) (n := 998) T ta hw le (by simpa [EmptyAt] using input) step
  · exact guarded (js := []) (n := 998) T ta hw le (by simpa [EmptyAt] using input) step

end Writes
end F0.V11.Family
