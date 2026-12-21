import NestedAutomatic

namespace B1.V1.Receiver.Nested
open Surface F0029 Strict

set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option pp.maxSteps 80

def write (i : Nat) (ok : (writes[i]?).isSome := by decide +kernel) :=
  (writes[i]?).get ok

def beforeEarly := (globals d.h.items).takeWhile (·.name.text != "early")
def narrow := {env with helpers := (beforeEarly.reverse.mapM signature).getD []}
def innerArg : Expr → Option Expr
  | .mk (.call _ [.mk none a]) _ => some a
  | _ => none

-- Drop exactly the later declarations. Even keeping the caller's local x,
-- later(x) is no longer a legal argument in the prefix before early.
theorem wrongPrefix :
    beforeEarly.map (·.name.text) = ["f"] ∧
    (SourceSem.function? d.ctx "later").isSome = true ∧
    (innerArg (write 1).2).isSome = true ∧
    ((innerArg (write 1).2).bind (Lex.resolve 125 env false)).isSome = true ∧
    (innerArg (write 1).2).bind (Lex.resolve 125 narrow false) = none ∧
    ((innerArg (write 1).2).bind (measure table 239 false true)).isSome = true ∧
    (do let t ← chargeHelpers beforeEarly []
        measure t 239 false true (← innerArg (write 1).2)) = none := by
  exact ⟨by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl'⟩

def uses (a : Write) : List Lex.Use :=
  match Lex.lookup env.fields a.1.text with
  | some field => ⟨.field,a.1.span,field⟩ :: refs [x] 126 a.2
  | none => []

-- All sites retain the token and declaration spans of the scheduled pass.
theorem identity :
    (q.reading.uses.drop 13).take 31 = refs [] 127 init ++ writes.flatMap uses ∧
    (refs [x] 126 (write 0).2).map (·.target.name) = ["f","f","x"] ∧
    (refs [x] 126 (write 1).2).map (·.target.name) = ["early","later","x"] ∧
    (refs [x] 126 (write 2).2).map (·.target.name) = ["later","early","x"] ∧
    (refs [x] 126 (write 3).2).map (fun u => (u.space,u.token.lo,u.target.declared.lo)) =
      [(.helper,420,706),(.helper,430,672),(.lexical,436,272),
       (.helper,441,607),(.lexical,443,272),(.field,453,15)] := by
  exact ⟨by rfl',by rfl',by rfl',by rfl',by rfl'⟩

def state (live : Bool) : State d.cs := fun i =>
  if i.val = 0 then (.int 8,.int 8) else
  if i.val = 5 then (.bool live,.bool live) else (.int 0,.int 0)

theorem valid (live) : Matches (state live) :=
  Fin.cases (.int 8) (Fin.cases (.int 0) (Fin.cases (.int 0) (Fin.cases (.int 0)
    (Fin.cases (.int 0) (Fin.cases (.flag live) (fun i => Fin.elim0 i))))))

def Observes (a : Write) (live : Bool) (src : SourceSem.Res SourceSem.Val)
    (tgt : TypedTLA.EvalRes) : Prop :=
  compute (state live) a = src ∧
  ∃ last, Pass.first d.l (globals d.h.items) = .ok (last,[]) ∧
    ∀ methods, let l := actionLayout last methods
      ∃ t u, Machine.expression l true [] none init = some t ∧
        Machine.expression (inner l) true [x.name] ((inner l).columns.lookup a.1.text)
          a.2 = some u ∧
        ∀ xs depth δ, (Machine.Term.bind x.name t u).evalIn depth δ
          (stage (ambient (state live)) xs) = tgt

private theorem specialize {i ok live src tgt}
    (value : compute (state live) (write i ok) = src)
    (unique : ∀ v, Related (kind (write i ok)) src v → v = tgt) :
    Observes (write i ok) live src tgt := by
  have mem : write i ok ∈ writes :=
    List.mem_of_getElem? (i := i) (Option.some_get ok).symm
  obtain ⟨_,last,_,done,all⟩ := automatic
  refine ⟨value,last,done.firstPass,?_⟩
  intro methods
  obtain ⟨t,g⟩ := all methods
  obtain ⟨u,hit,run⟩ := g.project mem
  refine ⟨t,u,g.introTerm.read,hit,?_⟩
  intro xs depth δ
  have proof := run _ (valid live) xs depth δ
  rw [value] at proof
  exact unique _ proof

private theorem number {i ok n} (value : compute (state false) (write i ok) = .ok (.int n)) :
    Observes (write i ok) false (.ok (.int n)) (.ok (.int n)) := by
  apply specialize value
  intro v proof
  generalize kind (write i ok) = k at proof
  cases proof with | ok same => cases same; rfl

theorem order :
    Observes (write 0) false (.ok (.int 5)) (.ok (.int 5)) ∧
    Observes (write 1) false (.ok (.int 6)) (.ok (.int 6)) ∧
    Observes (write 2) false (.ok (.int 0)) (.ok (.int 0)) :=
  ⟨number (by rfl'),number (by rfl'),number (by rfl')⟩

-- x = 7, self.x = 8. Capturing the first formal x = 0 would give -12.
theorem staged : Observes (write 3) false (.ok (.int 2)) (.ok (.int 2)) :=
  number (by rfl')

theorem masked : Observes (write 4) false (.ok (.int 7)) (.ok (.int 7)) :=
  number (by rfl')

theorem reached : Observes (write 4) true .fault .err := by
  apply specialize (by rfl')
  intro v proof
  cases proof; rfl

theorem comparison : Observes (write 5) false (.ok (.bool true)) (.ok (.bool true)) := by
  apply specialize (by rfl')
  intro v proof
  cases proof with | ok same => cases same; rfl

-- Mutate just the compiled prefix. Keep local names, receiver,
-- expected shape, depth and the actual subexpression unchanged.
def depthCheck (last : Machine.Layout) : Bool :=
  let l := inner (actionLayout last [])
  let narrowed := {l with functions := last.functions.take beforeEarly.length}
  let read := fun n => Machine.visit n l true [x.name] (slot (write 1)) (write 1).2
  let arg := fun r => (innerArg (write 1).2).bind (Machine.visit 2 r true [x.name] (some .int))
  (narrowed.functions.map Machine.Function.key == ["f"]) &&
  (read 2).isNone && (read 3).isSome && (arg l).isSome && (arg narrowed).isNone

-- One less than the written height loses the inner path. The gap cannot
-- witness the fault on the same source expression with sufficient fuel.
def boundState (live : Bool) := (initial d.ctx (state live)).bind x.name (.int 7)
  (SourceSem.tyOf d.ctx 511 [] init)

theorem budgets :
    (charge (write 1).2).height = 3 ∧
    Lex.resolve 2 env false (write 1).2 = none ∧
    measure table 2 false true (write 1).2 = none ∧
    (Lex.resolve 3 env false (write 1).2).isSome = true ∧
    measure table 3 false true (write 1).2 = some (charge (write 1).2) ∧
    2 * (charge (write 4).2).expanded = 16 ∧
    SourceSem.eval 16 d.ctx (boundState true) (write 4).2 = .fault ∧
    SourceSem.eval 2 d.ctx (boundState true) (write 4).2 = .gap .fuel ∧
    ¬ Related .int (SourceSem.eval 2 d.ctx (boundState true) (write 4).2) .err ∧
    ∃ last, Pass.first d.l (globals d.h.items) = .ok (last,[]) ∧ depthCheck last = true := by
  obtain ⟨_,last,done,_⟩ := reached
  have ok : (match Pass.first d.l (globals d.h.items) with
      | .ok (l,[]) => depthCheck l | _ => false) = true := by rfl'
  rw [done] at ok
  exact ⟨by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',no_gap,last,done,ok⟩

end B1.V1.Receiver.Nested
