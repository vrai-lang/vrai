import ReceiverAddition
import FlatSource

namespace B1.V1.Receiver
open Surface F0029 Strict

open Machine (Shape visit operandHint)

-- An actual is read in one caller prefix and full source context.
-- Runtime environments and reader requests remain universally quantified.
def ReadAt (mode : Mode) (ctx : SourceSem.Ctx) (l : Machine.Layout) (env : Lex.Env)
    (table : Table) (n m : Nat) (flat : Bool) (e : Expr) : Prop :=
  ∀ {s ρ} {v q},
    mode.accepts env.fields env.receiver →
    Lex.resolve n env false e = some v → measure table m false flat e = some q →
    Runtime mode env.vars ctx l s ρ →
    Hint v.kind (Machine.hint l e) ∧
    ∀ d, q.height ≤ d → ∀ w, w ≠ some Shape.nat →
      ∃ t, visit d l mode.recv (Flat.names env.vars) w e = some t ∧
        Result mode env.vars ctx l s ρ e v.kind q t

-- The old context-independent fragment specializes at any prefix.
def Derives (e : Expr) : Prop :=
  ∀ {mode ctx l env table n m flat}, ReadAt mode ctx l env table n m flat e

variable {mode : Mode} {l : Machine.Layout} {e a b : Expr}

private theorem position {cs : Columns} {x b} (pick : Lex.lookup (cs.map Column.binder) x = some b) :
    ∃ i : Fin cs.length, b = (cs.get i).binder ∧ x = (cs.get i).key := by
  have key : b.name = x := eq_of_beq (List.find?_some
    (p := fun a : Lex.Binder => a.name == x) pick)
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some pick)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  exact ⟨i,rfl,key.symm⟩

private theorem ints {a b k op} (choice : op = BinaryOp.add ∨ op = .sub)
    (ok : Lex.binary op a b = some k) :
    a = .int ∧ b = .int ∧ k = .int := by
  rcases choice with rfl | rfl <;> cases a <;> cases b <;> first | contradiction | cases ok; exact ⟨rfl,rfl,rfl⟩

-- No reimplementation of paths, arithmetic, blocks or conditional routes.
-- Deterministic visit identifies the emitted term after any hidden prefix.
theorem Derives.flat (part : Flat.Slice e) : Derives e := by
  intro mode ctx l env table n m flat s ρ v q _ lex cost h
  have r := Flat.derive (ctx := ctx) part lex cost h.locals
  refine ⟨r.hint,?_⟩
  intro d hd w nw
  obtain ⟨t,hit,proof,ev⟩ := r.read d hd mode.recv w nw
  refine ⟨t,hit,r.known,?_,r.hint,fun a Φ => proof a.locals Φ,?_⟩
  · intro j hj
    have ok := ev (j+1) hj 0 (fun _ => none)
    cases e
    rw [SourceSem.eval] at ok
    split at ok
    · exact False.elim (no_gap ok)
    · assumption
  · intro xs
    have s' := Flat.derive (ctx := ctx) part lex cost (h.staged xs).locals
    obtain ⟨_,hit',_,ev'⟩ := s'.read d hd mode.recv w nw
    cases Option.some.inj (hit.symm.trans hit')
    exact ev'

theorem Derives.project (x p sp) : Derives (field x p sp) := by
  intro mode ctx l env table n m flat s ρ v q fields lex cost h
  cases n <;> first | contradiction | cases m <;> first | contradiction | skip
  cases mode with
  | free =>
    change env.receiver = false at fields
    simp [field,Lex.resolve,fields,guard] at lex
    contradiction
  | method cs =>
    change env.fields = cs.map Column.binder at fields
    obtain ⟨_,h⟩ := h
    simp only [field,Lex.resolve,Lex.read,fields,bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at lex
    obtain ⟨_,_,_,pick,rfl⟩ := lex
    obtain ⟨i,rfl,name⟩ := position pick
    cases cost
    have r := h.derive i name p sp
    exact ⟨r.hint,fun d hd w nw => ⟨_,h.readField i name p sp d hd w nw,r⟩⟩

private theorem operand (h : Hint .int (Machine.hint l a)) :
    operandHint l a ≠ some Shape.nat := by
  rw [operandHint]
  split
  · decide
  · exact h.safe.1

theorem ReadAt.arithmetic {ctx env table n m flat sp op}
    (choice : op = BinaryOp.add ∨ op = .sub)
    (ihA : ReadAt mode ctx l env table n m flat a)
    (ihB : ReadAt mode ctx l env table n m flat b) :
    ReadAt mode ctx l env table (n+1) (m+1) flat (.mk (.binary op a b) sp) := by
  intro s ρ v q fields lex cost h
  simp only [Lex.resolve,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at lex
  obtain ⟨x,hx,y,hy,k,hit,rfl⟩ := lex
  obtain ⟨ka,kb,rfl⟩ := ints choice hit
  simp only [measure,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at cost
  obtain ⟨_,_,_,ca,_,cb,rfl⟩ := cost
  have left := ihA fields hx ca h
  have right := ihB fields hy cb h
  rw [ka] at left
  rw [kb] at right
  refine ⟨?_,?_⟩
  · rcases choice with rfl | rfl
    · exact .inl rfl
    · rw [Machine.hint]; exact left.1
  intro d hd w nw
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd
  obtain ⟨j,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
  obtain ⟨_,ra,u⟩ := left.2 j (by omega) _ (operand right.1)
  obtain ⟨_,rb,v⟩ := right.2 j (by omega) _ (operand left.1)
  rcases choice with rfl | rfl
  · refine ⟨_,?_,u.add v sp⟩
    rw [visit]
    simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,ra,rb] <;> rfl
  · have scalar : ∀ ys p, b ≠ .mk (.set ys) p := by
      intro ys p eq
      subst b
      cases m <;> contradiction
    refine ⟨_,?_,u.sub v sp⟩
    rw [visit]
    simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,ra,rb,
      bind,Option.bind_some,Option.pure_def]
    rcases left.1 with eq | eq <;> rw [eq] <;> simp only [shapeOf] <;>
      split <;> first | rfl | exact False.elim (scalar _ _ rfl)

private theorem arithmetic {sp op} (choice : op = BinaryOp.add ∨ op = .sub)
    (ihA : Derives a) (ihB : Derives b) : Derives (.mk (.binary op a b) sp) := by
  intro mode ctx l env table n m flat s ρ v q fields lex cost h
  cases n <;> first | contradiction | cases m <;> first | contradiction | skip
  exact ReadAt.arithmetic choice (@ihA _ _ _ _ _ _ _ _) (@ihB _ _ _ _ _ _ _ _) fields lex cost h

theorem Derives.add {sp} (ihA : Derives a) (ihB : Derives b) :
    Derives (.mk (.binary .add a b) sp) :=
  arithmetic (.inl rfl) ihA ihB

theorem Derives.sub {sp} (ihA : Derives a) (ihB : Derives b) :
    Derives (.mk (.binary .sub a b) sp) :=
  arithmetic (.inr rfl) ihA ihB

end B1.V1.Receiver
