import V11Cert

/-!
# Loading in pieces

`Bound` asks the kernel for the initial states of a model, as one computation. Where `init` tries
many choices and keeps few, that runs out of memory. Here the kernel does it in pieces.

`loadR` is the loader with a variable in place of its run of `init`. It is made from the term of
`loadWith`, not from a copy of the text, and `load_run` holds by definition. So the kernel can
load everything else first. `focus` then follows `init` to its first choice and lists what the
choice ranges over. A `Piece` is the initial states that some of those values give. Pieces join
only end to end and only in order, so together they are what the loader computes. `V11Hint`
proposes where to cut.

`AroundC` says the same of `readC`, with the scope and the constraints in force. It holds for every
run of `init`, so its proof lists no initial state. `boundC` then takes the states of the real run,
as a literal or as an unknown list.
-/

namespace F0.V11.Loads
open Lean Elab
open SourceSem (Res)

/-! ## The loader around the run of `init` -/

abbrev Runs := Prog → Nat → Run

/-- What the loader does: run action `i` of the program without arguments. -/
def initial : Runs := fun p i => run p budget [] (.call i [])

open Meta in
/-- The term of `loadWith` as a function of what it takes for its one call of `run`. -/
elab "loadWithoutRun%" : term => do
  let some value := (← getConstInfo ``loadWith).value? | throwError "loadWith has no value"
  withLocalDeclD `runs (mkConst ``Runs) fun r => do
    let calls ← IO.mkRef 0
    let body ← Core.transform value (post := fun e => do
      if e.isAppOfArity ``F0.V11.run 4 then
        let #[p, _, _, act] := e.getAppArgs | throwError "run"
        unless act.isAppOfArity ``Act.call 2 do throwError "not a call"
        calls.modify (· + 1)
        return .done (mkApp2 r p act.appFn!.appArg!)
      return .continue)
    unless (← calls.get) == 1 do throwError "expected one run"
    mkLambdaFVars #[r] body

def loadR : Runs → F0.Loading.Plan → String → List (FilterKind × String) → Load (Program × List Nat) :=
  loadWithoutRun%

theorem load_run : loadWith = loadR initial := rfl

def wrap : Load (Program × List Nat) → Except Refusal Program
  | .ok (q, _) => .ok q
  | .gap w => .error (.gap w)
  | .stop w => .error (.stop w)

/-- `read` with a variable run. -/
def readR (r : Runs) (g : Surface.Graph) (m : String) : Except Refusal Program :=
  let paths := g.files.map (·.path)
  if !(paths.contains g.entry && distinct paths && g.models.contains m && distinct g.models) then
    .error (.admission "graph identity") else
  match admit g m with
  | .error e => .error (.admission e)
  | .ok p => wrap (loadR r p m [])

theorem read_run {g m} : read g m = readR initial g m := by
  unfold read readR
  dsimp only
  split
  · rfl
  · cases admit g m with
    | error e => rfl
    | ok p =>
      simp only [load, load_run, Bind.bind, Pure.pure]
      cases loadR initial p m [] <;> rfl

/-- What the loader makes of a run of `init`. `more` are the predicates it was asked for. -/
def finish (p : Program) (more : List Nat) : Run → Load (Program × List Nat)
  | .gap g => .gap g
  | .done _ true => .stop .initFault
  | .done [] false => .stop .emptyStart
  | .done vs false => .ok ({ p with starts := compact vs }, more)

/-- The model loads as `p` does, whatever the run of its action `i` gives. -/
def Around (g : Surface.Graph) (m : String) (p : Program) (i : Nat) : Prop :=
  ∀ r, readR r g m = wrap (finish p [] (r p.prog i))

/-- The parts of a load, put together. `raw` is what `init` gives, in order. -/
theorem bound {g m scope i raw} {p : Program} (around : Around g m p i)
    (ran : initial p.prog i = .done raw false) (some : raw.isEmpty = false)
    (starts : compact raw = p.starts) (same : p.scope = scope) : Bound g m scope p := by
  refine ⟨?_, same⟩
  rw [read_run, around, ran]
  cases raw with
  | nil => cases some
  | cons v vs => simp only [finish, wrap, starts]

/-! ## The same for `readC` -/

/-- What `readC` makes of a load: each constraint with its function. -/
def wrapC (fs : List Filter) : Load (Program × List Nat) → Except Refusal Context
  | .ok (q, is) => match attach fs is with
    | some ks => .ok ⟨q, ks⟩
    | none => .error (.gap (.frame "constraint"))
  | .gap w => .error (.gap w)
  | .stop w => .error (.stop w)

/-- `readC` with a variable run. -/
def readCR (r : Runs) (g : Surface.Graph) (m : String) : Except Refusal Context :=
  let paths := g.files.map (·.path)
  if !(paths.contains g.entry && distinct paths && g.models.contains m && distinct g.models) then
    .error (.admission "graph identity") else
  match prepare g m with
  | .error e => .error (.admission e)
  | .ok (p, fs) => wrapC fs (loadR r p m (fs.map fun f => (f.kind, f.name)))

theorem readC_run {g m} : readC g m = readCR initial g m := by
  unfold readC readCR
  dsimp only
  split
  · rfl
  · cases prepare g m with
    | error e => rfl
    | ok x =>
      obtain ⟨p, fs⟩ := x
      simp only [load_run]
      cases loadR initial p m (fs.map fun f => (f.kind, f.name)) <;> rfl

/-- `c` with the starts that a run gives. The starts already in `c` are a placeholder. -/
def startAt (c : Context) (raw : List V) : Context :=
  { c with base := { c.base with starts := compact raw } }

/-- What the constrained loader makes of any run of `init`. -/
def finishC (c : Context) : Run → Except Refusal Context
  | .gap w => .error (.gap w)
  | .done _ true => .error (.stop .initFault)
  | .done [] false => .error (.stop .emptyStart)
  | .done vs false => .ok (startAt c vs)

/-- `readC` loads the model as `c`, whatever the run of its action `i` gives. -/
def AroundC (g : Surface.Graph) (m : String) (c : Context) (i : Nat) : Prop :=
  ∀ r, readCR r g m = finishC c (r c.base.prog i)

/-- `AroundC` from what the kernel can compute. With `r` a variable, both sides of `loads` stop
at the same match on its run. `fs` are the constraints as the source names them. -/
theorem aroundC {g m i} {c : Context} (fs : List Filter)
    (kept : attach fs (c.constraints.map (·.pred)) = some c.constraints)
    (loads : ∀ r, readCR r g m =
      wrapC fs (finish c.base (c.constraints.map (·.pred)) (r c.base.prog i))) :
    AroundC g m c i := by
  intro r
  rw [loads]
  cases r c.base.prog i with
  | gap w => rfl
  | done vs f => cases f <;> cases vs <;> simp only [finish, wrapC, finishC, startAt, kept]

/-- The parts of a constrained load, put together. This never evaluates `compact raw`;
`mem_compact` moves facts about `raw` to the starts. -/
theorem boundC {g m scope i raw} {c : Context} (around : AroundC g m c i)
    (ran : initial c.base.prog i = .done raw false) (some : raw ≠ [])
    (same : c.base.scope = scope) : BoundC g m scope (startAt c raw) := by
  refine ⟨?_, same⟩
  rw [readC_run, around, ran]
  cases raw with
  | nil => exact absurd rfl some
  | cons v vs => rfl

/-! ## Following `init` to its first choice -/

/-- What is still to do with the states that a run gives: an action for each, innermost first. -/
abbrev Stack := List (Nat × List V × Act)

def resume (p : Prog) : Stack → Run → Run
  | [], r => r
  | (n, env, b) :: s, r => resume p s (rnBind (interp p n).rn env b r)

/-- A choice met on the way: the values, and the action that takes one of them. -/
structure Choice where
  stack : Stack
  fuel : Nat
  env : List V
  values : List V
  body : Act

def Choice.run (p : Prog) (c : Choice) (vs : List V) : Run :=
  resume p c.stack (runs (fun v => (interp p c.fuel).rn (v :: c.env) c.body) vs)

def focus (p : Prog) : Nat → Stack → List V → Act → Option Choice
  | 0, _, _, _ => none
  | n + 1, s, env, a => match a with
    | .call f args => match evals ((interp p n).ev env) args, nth p.acts f with
      | .ok vs, some b => focus p n s (frame vs []) b
      | _, _ => none
    | .bind a b => focus p n ((n, env, b) :: s) env a
    | .let_ e a => match (interp p n).ev env e with
      | .ok v => focus p n s (v :: env) a
      | _ => none
    | .any d a => match elements ((interp p n).ev env d) with
      | .ok vs => some ⟨s, n, env, vs, a⟩
      | _ => none
    | _ => none

theorem focus_run {p c} : ∀ {n s env a}, focus p n s env a = some c →
    resume p s ((interp p n).rn env a) = c.run p c.values
  | 0, _, _, _, h => by cases h
  | n + 1, s, env, a, h => by
    unfold focus at h
    split at h
    · split at h <;> try contradiction
      rename_i e f
      have := focus_run h
      rw [← this]
      simp only [interp, runStep, rnCall, e, Run.after, f]
    · have := focus_run h
      rw [← this]
      rfl
    · split at h <;> try contradiction
      rename_i e
      have := focus_run h
      rw [← this]
      simp only [interp, runStep, e, Run.after]
    · split at h <;> try contradiction
      rename_i e
      cases h
      simp only [interp, runStep, e, Run.after, Choice.run]
    · cases h

/-! ## Pieces -/

theorem join_done {a b : Run} {vs ws f g} (ha : a = .done vs f) (hb : b = .done ws g) :
    a.join b = .done (vs ++ ws) (f || g) := by rw [ha, hb]; rfl

theorem runs_append {α} {f : α → Run} : ∀ {xs ys}, runs f (xs ++ ys) = (runs f xs).join (runs f ys)
  | [], ys => by cases h : runs f ys <;> simp [runs, Run.join, h]
  | x :: xs, ys => by
    simp only [List.cons_append, runs, runs_append (xs := xs)]
    cases f x <;> cases runs f xs <;> cases runs f ys <;> simp [Run.join, Bool.or_assoc]

theorem resume_gap {p g} : ∀ {s}, resume p s (.gap g) = .gap g
  | [] => rfl
  | _ :: s => resume_gap (s := s)

/-- Two runs that go through can go through as one. -/
theorem resume_join {p} : ∀ {s a b vs ws}, resume p s a = .done vs false →
    resume p s b = .done ws false → resume p s (a.join b) = .done (vs ++ ws) false
  | [], _, _, _, _, ha, hb => join_done ha hb
  | (n, env, c) :: s, a, b, vs, ws, ha, hb => by
    simp only [resume] at ha hb ⊢
    cases a with
    | gap => rw [rnBind, resume_gap] at ha; cases ha
    | done as f =>
      cases b with
      | gap => rw [rnBind, resume_gap] at hb; cases hb
      | done bs g =>
        rw [← resume_join ha hb]
        congr 1
        simp only [Run.join, rnBind, runs_append]
        cases runs (fun w => (interp p n).rn (w :: env) c) as with
        | gap => rfl
        | done => cases runs (fun w => (interp p n).rn (w :: env) c) bs with
          | gap =>
            -- The second run would be a gap.
            simp only [rnBind] at hb
            simp
          | done => simp [Bool.or_assoc, Bool.or_left_comm]

/-- Values `i` to `i + n` of the choice give states `a` to `a + k` of the list, and no fault. -/
def Piece (p : Prog) (c : Choice) (all : List V) (i n a k : Nat) : Prop :=
  c.run p ((c.values.drop i).take n) = .done ((all.drop a).take k) false

theorem piece {p c all i n a k}
    (h : c.run p ((c.values.drop i).take n) = .done ((all.drop a).take k) false) :
    Piece p c all i n a k := h

theorem Piece.join {p c all i n a k n' k'} (x : Piece p c all i n a k)
    (y : Piece p c all (i + n) n' (a + k) k') : Piece p c all i (n + n') a (k + k') := by
  have cut : ∀ (xs : List V) i n n', (xs.drop i).take (n + n') =
      (xs.drop i).take n ++ (xs.drop (i + n)).take n' := by
    intro xs i n n'
    rw [List.take_add, List.drop_drop]
  unfold Piece Choice.run at *
  rw [cut, cut, runs_append]
  exact resume_join x y

/-- Pieces from the first value to the last, and from the first state to the last. -/
theorem ran {p c i} {all : List V} {n k : Nat} (at_ : focus p budget [] [] (.call i []) = some c)
    (whole : Piece p c all 0 n 0 k) (values : Nat.beq c.values.length n = true)
    (states : Nat.beq all.length k = true) : initial p i = .done all false := by
  have hn := Nat.eq_of_beq_eq_true values
  have hk := Nat.eq_of_beq_eq_true states
  have := focus_run at_
  simp only [resume] at this
  unfold Piece at whole
  rw [List.drop_zero, List.drop_zero, ← hn, ← hk, List.take_length, List.take_length] at whole
  exact this.trans whole

/-! ## A failure at a start, without a literal of all the starts -/

/-- This piece runs without fault or gap. It must produce every requested witness. -/
def Starts (p : Prog) (c : Choice) (i n : Nat) (want : List V) : Prop :=
  ∃ vs, c.run p ((c.values.drop i).take n) = .done vs false ∧ ∀ v ∈ want, v ∈ vs

def found (want : List V) : Run → Bool
  | .done vs false => want.all fun v => mem v vs
  | _ => false

theorem starts {p c i n want}
    (h : found want (Choice.run p c ((c.values.drop i).take n)) = true) : Starts p c i n want := by
  unfold found at h
  split at h
  · rename_i vs e
    exact ⟨vs, e, fun v hv => mem_iff.mp (List.all_eq_true.mp h v hv)⟩
  · cases h

theorem Starts.join {p c i n k a b} (x : Starts p c i n a) (y : Starts p c (i + n) k b) :
    Starts p c i (n + k) (a ++ b) := by
  obtain ⟨vs, left, hv⟩ := x
  obtain ⟨ws, right, hw⟩ := y
  refine ⟨vs ++ ws, ?_, ?_⟩
  · unfold Choice.run
    rw [List.take_add, List.drop_drop, runs_append]
    exact resume_join left right
  · intro v h
    exact List.mem_append.mpr ((List.mem_append.mp h).imp (hv v) (hw v))

/-- The slices must cover the entire first choice in order. Even a failure at the
first start needs a successful load, including the choices after that start. -/
theorem initialViolation {g m scope i c n tr f} {p : Program}
    (around : Around g m p i) (same : p.scope = scope)
    (at_ : focus p.prog budget [] [] (.call i []) = some c)
    (whole : Starts p.prog c 0 n tr) (all : Nat.beq c.values.length n = true)
    (one : tr.length = 1) (bad : broken {p with starts := tr} tr f = true) :
    Violation g m scope tr f := by
  obtain ⟨vs, run, includes⟩ := whole
  rw [List.drop_zero, ← Nat.eq_of_beq_eq_true all, List.take_length] at run
  have ran : initial p.prog i = .done vs false := (focus_run at_).trans run
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp one
  have hv := includes v (by simp)
  have nonempty : vs.isEmpty = false := by simpa using List.ne_nil_of_mem hv
  refine violation (p := {p with starts := compact vs}) (bound around ran nonempty rfl same) ?_
  simp only [broken, Bool.and_eq_true] at bad ⊢
  exact ⟨bad.1, mem_iff.mpr (mem_compact.mpr hv)⟩

/-! ## Terms for proof files -/

deriving instance ToExpr for Choice

/-- The place of `init` among the actions. `Around` and `AroundC` check it. -/
def initOf (g : Surface.Graph) (m : String) : Option Nat :=
  -- The loader passes the place to its run, so a run can give it back.
  match readCR (fun _ i => .gap (.frame (toString i))) g m with
  | .error (.gap (.frame s)) => s.toNat?
  | _ => none

def choiceOf (g : Surface.Graph) (m : String) (p : Program) : Except String (Nat × Choice) := do
  let some i := initOf g m | throw "no init"
  let some c := focus p.prog budget [] [] (.call i []) | throw "init has no first choice"
  pure (i, c)

elab "initPlace% " path:str model:str : term => do
  match initOf (← graphFile path.getString) model.getString with
  | some i => pure (toExpr i)
  | none => throwError "no init"

/-- The first choice of `init`. `focus` checks it against the actual program.
Quoting the choice only needs the action table. As in `contextStub%`, let
the loader finish without enumerating the starts that the pieces check. -/
elab "choice% " path:str model:str : term => do
  let g ← graphFile path.getString
  let .ok ctx := readCR (fun _ _ => .done [.bool false] false) g model.getString
    | throwError "the model does not load"
  match choiceOf g model.getString ctx.base with
  | .ok (_, c) => pure (toExpr c)
  | .error e => throwError e

/-- The states that `init` gives, in its order and with duplicates. -/
elab "raw% " path:str model:str : term => do
  let g ← graphFile path.getString
  let p := (← contextFile path.getString model.getString).base
  let some i := initOf g model.getString | throwError "no init"
  match initial p.prog i with
  | .done vs false => pure (toExpr vs)
  | _ => throwError "init does not run through"

/-- The constraints of the model as the source names them. `aroundC` checks them. -/
elab "asked% " path:str model:str : term => do
  match prepare (← graphFile path.getString) model.getString with
  | .ok (_, fs) => pure (toExpr fs)
  | .error e => throwError e

end F0.V11.Loads
