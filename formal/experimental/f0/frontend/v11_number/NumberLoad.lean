import NumberSafe
import NumberStatementV11

/-!
# Reading a model for every number

The kernel can run the reader on a graph with a variable for the number, except in two places, which compare the number
with others. One is the check that a literal fits, in `environment`. `constants_known` answers it from the domain. The other is the
assumptions. `load_parts` takes them out of the loader, and `Lifted.assumed` decides them for the whole domain at once.

What comes between them, `front`, is a copy of the text of `loadWith`. `load_parts` says that the parts are the whole.
-/

namespace F0.V11.Number
open Surface
open SourceSem (Gap Res)

/-! ## The constant -/

theorem fits {n : Int} (low : lowest true 64 ≤ n) (high : n ≤ highest true 64) : fit true 64 n = .ok (.int n) := by
  unfold fit
  rw [Sym.ile_iff.mpr low, Sym.ile_iff.mpr high]
  rfl

/-- A literal that fits is its own value, where an integer is declared. -/
theorem closed_number {env : Env} {t : Ty} {n : Int} {s} (is : t = .int ∨ (t = .nat ∧ 0 ≤ n)) (low : lowest true 64 ≤ n)
    (high : n ≤ highest true 64) : closed env t (.mk (.int n) s) = .ok (.ok (.int n)) := by
  have neg (nonneg : 0 ≤ n) : isNeg n = false := by
    unfold isNeg
    cases e : ilt n 0 with
    | false => rfl
    | true => exact absurd (Sym.ilt_iff.mp e) (by omega)
  have written : writtenNegative depth (.mk (.int n) s) = .ok (isNeg n) := by
    rw [show depth = 11999 + 1 from rfl]
    rfl
  have lit : ∀ h, h = some .int ∨ (h = some .nat ∧ 0 ≤ n) →
      (elaborator elabFuel env).inf [] h (.mk (.int n) s) = .ok (.lit (.int n), .int) := by
    intro h k
    rw [show elabFuel = 11999 + 1 from rfl]
    change Rec.expr (elaborator 11999 env) env [] h (.mk (.int n) s) = _
    unfold Rec.expr
    rcases k with rfl | ⟨rfl, nonneg⟩
    · simp only [fits low high]; rfl
    · simp only [written, neg nonneg, fits low high]; rfl
  have checked : (elaborator elabFuel env).check [] t (.mk (.int n) s) = .ok (.lit (.int n)) := by
    unfold Rec.check
    rcases is with rfl | ⟨rfl, nonneg⟩
    · rw [lit _ (.inl rfl)]; rfl
    · rw [lit _ (.inr ⟨rfl, nonneg⟩)]
      change (if isNeg n then _ else _) = _
      rw [neg nonneg]; rfl
  unfold closed
  rw [checked]
  rfl

-- The parser folds the minimum into a literal. As in Spock, a negative literal for a Nat is an error of the source.
example (env : Env) (s) :
    closed env .int (.mk (.int (-9223372036854775808)) s) = .ok (.ok (.int (-9223372036854775808))) :=
  closed_number (.inl rfl) (by decide) (by decide)

example (env : Env) (s) : closed env .nat (.mk (.int (-1)) s) = no "a negative Nat" s := by rfl

-- Only a written literal is. Another negative value faults.
example (env : Env) (s) :
    closed env .nat (.mk (.binary .sub (.mk (.int 0) s) (.mk (.int 1) s)) s) = .ok .fault := by rfl

-- Ordinary negative source expressions use unary negation. Negating the minimum must still fault.
example (env : Env) (s) :
    closed env .int (.mk (.unary .neg (.mk (.int 1) s)) s) = .ok (.ok (.int (-1))) := by rfl

example (env : Env) (s) :
    closed env .int (.mk (.unary .neg (.mk (.int (-9223372036854775808)) s)) s) = .ok .fault := by rfl

example : arith .add true 64 (-9223372036854775808) 1 = .ok (.int (-9223372036854775807)) := by rfl
example : arith .add true 64 9223372036854775807 1 = .fault := by rfl

/-- The pass over the constants, where the value of `x` is known to be `n`. -/
def constPassK (x : String) (n : Int) (env : Env) : List Given → List Given → Load (Env × List Given)
  | [], later => pure (env, later.reverse)
  | g :: rest, later =>
    if g.function?.isSome then
      match checkFunctionConstant env g with
      | .ok _ => constPassK x n env rest later
      | .error (.name _) => constPassK x n env rest (g :: later)
      | .error why => .gap why
    else
    let step : M (Ty × Res V) := do
      let t ← typeOf env depth g.type
      if g.name == x then match t with
        | .int => pure (.int, .ok (.int n))
        | .nat => pure (.nat, .ok (.int n))
        | t => pure (t, ← closed { env with modelValue := g.fromModel } t g.value)
      else pure (t, ← closed { env with modelValue := g.fromModel } t g.value)
    match step with
    | .ok (t, .ok v) =>
      constPassK x n { env with
        consts := env.consts ++ [(g.name, t, v)]
        waiting := env.waiting.filter (· != g.name) } rest later
    | .ok (_, .fault) => .stop (.binding g.name g.entry)
    | .ok (_, .gap w) => .gap w
    | .error (.name y) =>
      if env.waiting.contains y then constPassK x n env rest (g :: later) else .gap (.name y)
    | .error w => .gap w

def constantsK (x : String) (n : Int) : Nat → Env → List Given → Load Env
  | _, env, [] => pure (withBoundCalls env)
  | 0, _, g :: _ => .gap (.name g.name)
  | k + 1, env, gs => do
    let (env, rest) ← constPassK x n env gs []
    constantsK x n k env rest

theorem Load.assoc {α β γ} (x : Load α) (f : α → Load β) (g : β → Load γ) :
    ((x >>= f) >>= g) = x >>= fun a => f a >>= g := by cases x <;> rfl

theorem Load.branch {α β} {c : Prop} [Decidable c] {a b : Load β} {x y : Load α} {f : α → Load β} (h : a = x >>= f)
    (k : b = y >>= f) : (if c then a else b) = (if c then x else y) >>= f := by split <;> assumption

theorem Load.congr {α β} {x : Load α} {f g : α → Load β} (h : ∀ a, f a = g a) : (x >>= f) = x >>= g := by
  rw [funext h]

/-- Whatever gives `x` a value gives it the literal `n`. -/
def Gives (x : String) (n : Int) (gs : List Given) : Prop :=
  ∀ g ∈ gs, (g.name == x) = true → ∃ s, g.value = .mk (.int n) s

theorem constPass_known {x n} (low : 0 ≤ n) (high : n ≤ highest true 64) : ∀ {gs env later}, Gives x n gs →
    Gives x n later → constPassK x n env gs later = constPass env gs later ∧
      ∀ env' rest, constPass env gs later = .ok (env', rest) → Gives x n rest
  | [], env, later, _, k => ⟨rfl, fun _ _ e => by cases e; exact fun g m => k g (List.mem_reverse.mp m)⟩
  | g :: gs, env, later, h, k => by
    have here := h g List.mem_cons_self
    have next : Gives x n gs := fun g m => h g (List.mem_cons_of_mem _ m)
    have wait : Gives x n (g :: later) := fun g' m => (List.mem_cons.mp m).elim (fun e => e ▸ here) (k g')
    have step : (do
        let t ← typeOf env depth g.type
        if g.name == x then match t with
          | .int => pure (.int, .ok (.int n))
          | .nat => pure (.nat, .ok (.int n))
          | t => pure (t, ← closed { env with modelValue := g.fromModel } t g.value)
        else pure (t, ← closed { env with modelValue := g.fromModel } t g.value) : M (Ty × Res V)) = (do
        let t ← typeOf env depth g.type
        pure (t, ← closed { env with modelValue := g.fromModel } t g.value)) := by
      cases typeOf env depth g.type with
      | error => rfl
      | ok t =>
        simp only [Bind.bind, Except.bind]
        split
        · rename_i named
          obtain ⟨s, e⟩ := here named
          rw [e]
          have bottom : lowest true 64 ≤ n := Int.le_trans (by decide) low
          split
          · rw [closed_number (.inl rfl) bottom high]
          · rw [closed_number (.inr ⟨rfl, low⟩) bottom high]
          · rfl
        · rfl
    unfold constPassK constPass
    split
    · cases checkFunctionConstant env g with
      | ok => exact constPass_known low high next k
      | error w => cases w with
        | name => exact constPass_known low high next wait
        | _ => exact ⟨rfl, fun _ _ e => by cases e⟩
    rw [step]
    generalize (do
        let t ← typeOf env depth g.type
        pure (t, ← closed { env with modelValue := g.fromModel } t g.value) : M (Ty × Res V)) = r
    dsimp only
    cases r with
    | error w => cases w with
      | name y =>
        dsimp only
        split
        · exact constPass_known low high next wait
        · exact ⟨rfl, fun _ _ e => by cases e⟩
      | _ => exact ⟨rfl, fun _ _ e => by cases e⟩
    | ok p =>
      obtain ⟨t, r⟩ := p
      cases r with
      | ok v => exact constPass_known low high next k
      | _ => exact ⟨rfl, fun _ _ e => by cases e⟩

theorem constants_known {x n} (low : 0 ≤ n) (high : n ≤ highest true 64) : ∀ {k env gs}, Gives x n gs →
    constantsK x n k env gs = constants k env gs
  | k, env, [], _ => by cases k <;> rfl
  | 0, _, _ :: _, _ => rfl
  | k + 1, env, g :: gs, h => by
    obtain ⟨same, rest⟩ := constPass_known low high (env := env) (later := []) h (fun _ m => by cases m)
    unfold constantsK constants
    rw [same]
    cases e : constPass env (g :: gs) [] with
    | ok r => exact constants_known low high (rest _ _ e)
    | gap => rfl
    | stop => rfl

/-- `environment` without its constants, and with the value of `x` known. -/
def environmentK (x : String) (n : Int) (items : List Item) (es : List ModelEntry) : Load (List Given × Env) := do
  let gs ← Load.of (givens items es)
  let env := initialEnv items gs (← Load.of (declsOf items es))
  if !unambiguous env then .gap (.frame "ambiguous declaration") else
  let env ← Load.of (unreserved env (gs.map (·.name)))
  let env := match disorderedDecls env with | [] => env | is => { env with disordered := is }
  let env ← constantsK x n gs.length env gs
  pure (gs, env)

theorem environment_known {x n items es gs} (low : 0 ≤ n) (high : n ≤ highest true 64)
    (given_ : givens items es = .ok gs) (h : Gives x n gs) : environmentK x n items es = environment items es := by
  unfold environmentK environment
  rw [given_]
  change (Load.of (declsOf items es) >>= _) = (Load.of (declsOf items es) >>= _)
  refine Load.congr fun ds => ?_
  dsimp only
  split
  · rfl
  · exact Load.congr fun env => congrArg (· >>= fun env => pure (gs, env)) (constants_known low high h)

/-- One entry of the list has the name, and its value is the literal. -/
theorem gives_one {x n s} {g : Given} {before after : List Given} (value : g.value = .mk (.int n) s)
    (others : (before ++ after).all (fun g => !(g.name == x)) = true) : Gives x n (before ++ g :: after) := by
  intro g' m named
  simp only [List.mem_append, List.mem_cons] at m
  have no : g' ∈ before ++ after → False := fun m => by
    have := List.all_eq_true.mp others g' m
    rw [named] at this
    cases this
  rcases m with m | rfl | m
  · exact (no (List.mem_append_left _ m)).elim
  · exact ⟨s, value⟩
  · exact (no (List.mem_append_right _ m)).elim

/-! ## The loader in parts -/

/-- The text of `loadWith` between the table of constructors and the assumptions. -/
def front (plan : Loading.Plan) (extra : List (FilterKind × String)) (es : List ModelEntry) (env : Env) (defs : Defs) :
    Load (Program × Nat × List Nat × List Nat) := do
  let (owner, init, false) ← stateAction env es "init" | .gap (.frame "init signature")
  let (owner', next, true) ← stateAction env es "next" | .gap (.frame "next signature")
  if owner != owner' then .gap (.frame "init and next owners") else
  let some d := declAt env owner | .gap (.name owner)
  let .struct _ ← Load.of (decl env d) | .gap (.frame "state type")
  for (acts, i) in [(env.acts, init), (env.acts, next)] do
    let some c := nth acts i | .gap (.frame "state type")
    let t ← Load.of (result env owner c.item)
    if !sameTy depth t (.data d) then .gap (.frame "state type")
  let asms ← Load.of <| do
    (← listAt es "assumptions").mapM fun e => match SourceSem.bare e with
      | some f => functionNamed env "" f.text
      | none => throw (.frame "assumption name")
  let invs ← Load.of <| do
    (← listAt es "invariants").mapM fun e => match SourceSem.pair e with
      | some (o, f) => if o.text == owner then functionNamed env owner f.text
        else throw (.frame "invariant owner")
      | none => throw (.frame "invariant path")
  let deadlock ← Load.of <| match SourceSem.settingAt es "deadlock" with
    | none => pure Scope.DeadlockPolicy.absent
    | some (j, .mk (.bool b) s, _) => pure (.explicit j b s)
    | some (_, .mk _ s, _) => no "deadlock" s
  let terminal ← Load.of <| match SourceSem.settingAt es "terminal" with
    | none => pure none
    | some (_, e, s) => do
      unless deadlock.enabled do no "terminal without deadlock" s
      let some (o, f) := SourceSem.pair e | no "terminal path" s
      unless o.text == owner do no "terminal owner" s
      some <$> functionNamed env owner f.text
  -- A pending refinement is not proved here, but its map must still have a meaning.
  let maps ← Load.of <| plan.pending.mapM fun r => match r.request.map.segments with
    | [o, f] => match callable env.funcs o.text f.text with
      | some (i, _) => pure i
      | none => throw (.name f.text)
    | _ => throw (.frame "refinement map")
  let more ← Load.of (extra.mapM fun (kind, name) => predicateNamed env owner name kind)
  let linked ← Load.of <|
    linkModel env ([(true, init), (true, next)] ++
      (asms ++ invs ++ terminal.toList ++ maps ++ more).map (false, ·))
  pure ({
      scope := coverageOf plan, prog := { linked with defs }, next, invariants := invs
      state := erase defs depth (.data d), bounded := holdsRange defs typeDepth [] (.data d)
      deadlock := deadlock.enabled, terminal, starts := [] }, init, asms, more)

/-- Check the assumptions, run `init` and give the program its starts. -/
def launch (p : Program) (init : Nat) (asms more : List Nat) : Load (Program × List Nat) := do
  assumptions p.prog 0 asms
  match run p.prog budget [] (.call init []) with
  | .gap g => .gap g
  | .done _ true => .stop .initFault
  | .done [] false => .stop .emptyStart
  | .done vs false => .ok ({ p with starts := compact vs }, more)

theorem load_parts {plan m extra x all model gs env defs}
    (h1 : SourceSem.entryItems plan.view.graph = .ok (x, all))
    (sorted : orderedFiles plan.source = .ok ())
    (h2 : SourceSem.itemsRead (all.filter (!isTest ·)) = .ok ())
    (h3 : SourceSem.selectModel m (all.filter (!isTest ·)) = .ok model)
    (h4 : SourceSem.entriesRead ((entriesOf model).filter (!isTerminal ·)) = .ok ())
    (h5 : environment (all.filter (!isTest ·)) (entriesOf model) = .ok (gs, env))
    (h6 : defsOf env = .ok defs)
    (h7 : constBounds defs gs env.consts = .ok ()) :
    loadWith plan m extra =
      (front plan extra (entriesOf model) env defs >>= fun (p, init, asms, more) => launch p init asms more) := by
  have pre : ∀ {α} (a : α) (f : α → Load (Program × List Nat)), (Load.ok a >>= f) = f a := fun _ _ => rfl
  have e1 : Load.of (ofRes (SourceSem.entryItems plan.view.graph)) = .ok (x, all) := by rw [h1]; rfl
  have e2 : Load.of (readableItems plan.source (all.filter (!isTest ·))) = .ok () := by
    unfold readableItems
    rw [sorted, h2]
    rfl
  have e3 : Load.of (ofRes (SourceSem.selectModel m (all.filter (!isTest ·)))) = .ok model := by rw [h3]; rfl
  have e4 : Load.of (ofRes (SourceSem.entriesRead ((entriesOf model).filter (!isTerminal ·)))) = .ok () := by rw [h4]; rfl
  have e6 : Load.of (defsOf env) = .ok defs := by rw [h6]; rfl
  delta loadWith
  simp only [e1, e2, e3, e4, h5, e6, h7, pre]
  clear h1 h2 h3 h4 h5 h6 h7 e1 e2 e3 e4 e6 pre
  delta front
  dsimp only
  rw [Load.assoc]
  refine Load.congr fun ⟨owner, init, b⟩ => ?_
  cases b
  case true => rfl
  dsimp only
  rw [Load.assoc]
  refine Load.congr fun ⟨owner', next, b⟩ => ?_
  cases b
  case false => rfl
  refine Load.branch rfl ?_
  generalize declAt env owner = place
  cases place
  case none => rfl
  dsimp only
  rw [Load.assoc]
  refine Load.congr fun d => ?_
  cases d
  case atoms => rfl
  case variant => rfl
  dsimp only
  iterate 8 (rw [Load.assoc]; refine Load.congr fun _ => ?_)
  rfl

end F0.V11.Number
