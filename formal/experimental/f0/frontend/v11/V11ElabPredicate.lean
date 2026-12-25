import V11Specialize

/-!
# Predicates of formulas as functions

A formula takes a predicate as `fn(s: State) { .. }`, or as `fn(State { a, .. }, t: State) { .. }` with a pattern in
the place of a parameter. `V11Elab` reads functions with plain parameters. `predicate` gives the function that such a
closure is, as `lift_fn` of the Rust lowering does:

- it has one state, or two for a step, in the order of the closure, and then the locals that the body takes from
  the formula, but for those that a pattern binds again;
- a pattern becomes a `let` in front of the body, for the first state first. So it has to match every state: the
  reader refuses a `let` that does not, and nothing here decides that;
- the body is unchanged, so what faults in it still does.

No verdict uses this file. It is for a reader of formulas.
-/

namespace F0.V11
open Surface

/-- The parameter that a pattern reads. No source can write this name. -/
def stateName (i : Nat) (at_ : Span) : Ident := ⟨"state?" ++ toString i, at_⟩

structure Predicate where
  states : List Param
  /-- One for each pattern, in order. -/
  lets : List Stmt
  /-- The names that the parameters and the patterns bind. -/
  bound : List String
  body : Expr
  span : Span

/-- Parameter `i` of a closure. One without a type has that of the state. -/
def stateOf (state : TypeExpr) (i : Nat) : ClosureParam → Param × List Stmt
  | .mk (.mk (.path ⟨[x], _⟩) _) t a => (.mk x (t.getD state) a, [])
  | .mk p t a =>
    let x := stateName i a
    (.mk x (t.getD state) a, [.let_ p none (.mk (.path ⟨[x], a⟩) a) a])

def statesOf (state : TypeExpr) : Nat → List ClosureParam → List (Param × List Stmt)
  | _, [] => []
  | i, p :: ps => stateOf state i p :: statesOf state (i + 1) ps

def boundBy : ClosureParam → List String
  | .mk p _ _ => Specialize.allNames Specialize.deep (.pattern p)

/-- The parameters of a closure that a formula takes as a predicate, and its body. -/
def lambdaOf : ExprKind → Except String (List ClosureParam × Expr)
  | .closure ps body => .ok (ps.map fun | .mk x t b => .mk (.mk (.path ⟨[x], x.span⟩) x.span) (some t) b, body)
  | .lambda .fn ps none body => .ok (ps, body)
  | .lambda .fn ps (some (.mk (.path ⟨[b], _⟩ []) _)) body =>
    if b.text == "Bool" then .ok (ps, body) else .error "a predicate gives a Bool"
  | .lambda .fn .. => .error "a predicate gives a Bool"
  | .lambda .pipe .. => .error "a closure between bars"
  | _ => .error "no predicate"

/-- That closure as a predicate over `state`. -/
def predicate (state : TypeExpr) : Expr → Except String Predicate
  | .mk k a => match lambdaOf k with
    | .error e => .error e
    | .ok (ps, body) =>
      if ps.length = 1 ∨ ps.length = 2 then
        .ok ⟨(statesOf state 0 ps).map (·.1), (statesOf state 0 ps).flatMap (·.2), ps.flatMap boundBy, body, a⟩
      else .error "a predicate takes one state, or two for a step"

/-- The function, with the locals of the formula that it takes along. The caller gives those in scope, with their
types, and passes their values after the states in the order of `Predicate.taken`. -/
def Predicate.taken (p : Predicate) (locals : List Param) : List Param :=
  let used := Specialize.allNames Specialize.deep (.expr p.body)
  locals.filter fun | .mk x _ _ => used.contains x.text && !p.bound.contains x.text

def Predicate.fn (p : Predicate) (name : Ident) (locals : List Param) : FnItem where
  isSpec := false
  kind := .fn
  name
  selfParam := none
  params := p.states ++ p.taken locals
  ret := .mk (.path ⟨[⟨"Bool", p.span⟩], p.span⟩ []) p.span
  body := .mk p.lets p.body p.span
  span := p.span

/-! ## What the function is -/

theorem statesOf_length {state} : ∀ {i ps}, (statesOf state i ps).length = ps.length
  | _, [] => rfl
  | _, _ :: ps => by simp only [statesOf, List.length_cons, statesOf_length (ps := ps)]

/-- **The states come first**, one or two, and then what is taken along. -/
theorem predicate_order {state e p} (h : predicate state e = .ok p) (name locals) :
    (p.states.length = 1 ∨ p.states.length = 2) ∧ (p.fn name locals).params = p.states ++ p.taken locals ∧
      (p.fn name locals).body = .mk p.lets p.body p.span := by
  refine ⟨?_, rfl, rfl⟩
  obtain ⟨k, a⟩ := e
  simp only [predicate] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i size
  cases h
  simpa only [List.length_map, statesOf_length] using size

/-- A name that a pattern binds is not taken from around the formula. -/
theorem taken_fresh {p : Predicate} {locals x t a} (h : .mk x t a ∈ p.taken locals) : x.text ∉ p.bound := by
  have k := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at k
  exact k.2

end F0.V11
