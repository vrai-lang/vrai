import V11Cert

/-!
# Reading the Rust engine's states

Two untrusted readers. `engineStates` reads the tagged values of `spock check --certificate`.
`rustTrace%` reads a counterexample of `spock check --json`, whose values carry no tags, under
the state type of the model. Both only propose values of `V`. A trace becomes a violation
only when the kernel has recomputed every step, every earlier check and the failure at the end.
Nothing here searches.
-/

namespace F0.V11
open Lean Elab Term
open SourceSem (Failure Res)

/-! ## The check

A trace is listed last state first, as in `V11Replay`. Each step comes with a place: the
position of the next state among the successors. It is a hint, and it lets the kernel leave the
other successors unevaluated. A long trace is checked in spans of consecutive steps. Spans
join only end to end, so a gap leaves the whole trace without a proof. -/

/-- `v` has no failure and `w` is its successor number `n`. -/
def advances (p : Program) (v w : V) (n : Nat) : Bool :=
  match p.look v with
  | .ok (ws, none) => match nth ws n with | some u => w.same u | none => false
  | _ => false

/-- The first steps of a list of states, one for each place. -/
def follows (p : Program) : List V → List Nat → Bool
  | _, [] => true
  | w :: v :: vs, n :: ns => advances p v w n && follows p (v :: vs) ns
  | _, _ => false

/-- State `k` of the trace is a successor of state `k + 1`, which has no failure. -/
def StepAt (p : Program) (tr : List V) (k : Nat) : Prop :=
  ∃ w v, tr[k]? = some w ∧ tr[k + 1]? = some v ∧ p.diagnostic v = .ok none ∧ w ∈ p.edges v

/-- The `n` steps from position `i` hold. -/
def Span (p : Program) (tr : List V) (i n : Nat) : Prop := ∀ k, k < n → StepAt p tr (i + k)

theorem Span.join {p tr i n k} (a : Span p tr i n) (b : Span p tr (i + n) k) :
    Span p tr i (n + k) := by
  intro j hj
  by_cases h : j < n
  · exact a j h
  · have := b (j - n) (by omega)
    rwa [show i + n + (j - n) = i + j by omega] at this

theorem mem_nth {α} {x : α} : ∀ {xs : List α} {n}, nth xs n = some x → x ∈ xs
  | [], _, h => by cases h
  | _ :: _, 0, h => by cases h; exact List.mem_cons_self
  | _ :: _, _ + 1, h => List.mem_cons_of_mem _ (mem_nth h)

theorem advances_sound {p : Program} {v w n} (h : advances p v w n = true) :
    p.diagnostic v = .ok none ∧ w ∈ p.edges v := by
  unfold advances at h
  split at h
  · rename_i ws e
    split at h
    · rename_i u hu
      cases same_iff.mp h
      simp only [Program.diagnostic, Program.edges, e, mem_dedup, true_and]
      exact mem_nth hu
    · cases h
  · cases h

theorem follows_at {p : Program} : ∀ {tr ns}, follows p tr ns = true →
    ∀ k, k < ns.length → StepAt p tr k
  | _, [], _, k, hk => by cases hk
  | [], _ :: _, h, _, _ => by cases h
  | [_], _ :: _, h, _, _ => by cases h
  | w :: v :: vs, n :: ns, h, k, hk => by
    simp only [follows, Bool.and_eq_true] at h
    cases k with
    | zero => exact ⟨w, v, rfl, rfl, advances_sound h.1⟩
    | succ k => exact follows_at (tr := v :: vs) h.2 k (by simpa using hk)

theorem span {p : Program} {tr i ns} (h : follows p (tr.drop i) ns = true) :
    Span p tr i ns.length := by
  intro k hk
  obtain ⟨w, v, a, b, c⟩ := follows_at h k hk
  rw [List.getElem?_drop] at a b
  exact ⟨w, v, a, b, c⟩

theorem spans_path {p : Program} : ∀ {tr : List V}, (∀ k, k + 1 < tr.length → StepAt p tr k) →
    (∃ s, tr.getLast? = some s ∧ s ∈ p.starts) →
    p.path tr ∧ ∀ x ∈ tr.tail, p.diagnostic x = .ok none
  | [], _, ⟨_, e, _⟩ => by cases e
  | [v], _, ⟨s, e, m⟩ => by cases e; exact ⟨m, by simp⟩
  | w :: v :: vs, h, ⟨s, e, m⟩ => by
    have ih := spans_path (tr := v :: vs)
      (fun k hk => h (k + 1) (by simpa using hk)) ⟨s, by simpa using e, m⟩
    obtain ⟨_, _, a, b, c, d⟩ := h 0 (by simp)
    cases a; cases b
    refine ⟨⟨ih.1, d⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact c
    · exact ih.2 x hx

/-- The trace begins at an initial state and its last state has this failure. -/
def ends (p : Program) (tr : List V) (f : Failure) : Bool :=
  (match tr.getLast? with | some s => mem s p.starts | none => false) &&
  match tr with
  | w :: _ => (match p.look w with | .ok (_, some g) => decide (g = f) | _ => false)
  | [] => false

/-- Every step of the trace, a start and a failure at its two ends: a violation. -/
theorem replayed {g m scope p f} {tr : List V} {n : Nat} (bound : Bound g m scope p)
    (steps : Span p tr 0 n) (all : Nat.beq tr.length (n + 1) = true) (h : ends p tr f = true) :
    Violation g m scope tr f := by
  have len := Nat.eq_of_beq_eq_true all
  simp only [ends, Bool.and_eq_true] at h
  have path := spans_path (p := p) (tr := tr)
    (fun k hk => by simpa using steps k (by omega)) (by
      have k := h.1
      split at k
      · rename_i s e; exact ⟨s, e, mem_iff.mp k⟩
      · cases k)
  refine ⟨p, bound, ?_⟩
  cases tr with
  | nil => cases len
  | cons w rest =>
    refine ⟨path.1, path.2, ?_⟩
    have k := h.2
    simp only at k
    unfold Program.diagnostic
    split at k
    · rename_i e; rw [e, of_decide_eq_true k]
    · cases k

/-! ## Tagged values -/

partial def V.ofEngine (j : Json) : Except String V := do
  let .obj fields := j | throw "engine value"
  let [(tag, x)] := fields.toList | throw "engine value"
  let all := fun (j : Json) => do (← j.getArr?).toList.mapM V.ofEngine
  match tag, x with
  | "Bool", .bool b => pure (.bool b)
  | "Int", .num ⟨z, 0⟩ => pure (.int z)
  | "Atom", .arr #[_, i] => pure (.con (← fromJson? i) [])
  | "Ctor", .arr #[_, i, vs] => pure (.con (← fromJson? i) (← all vs))
  | "Struct", .arr #[_, vs] => pure (.con 0 (← all vs))
  | "Tuple", vs => pure (.con 0 (← all vs))
  | "Set", vs => pure (.list (← all vs))
  | "Seq", vs => pure (.list (← all vs))
  | "Map", .arr rows => .list <$> rows.toList.mapM fun
    | .arr #[k, v] => do pure (.con 0 [← V.ofEngine k, ← V.ofEngine v])
    | _ => throw "map entry"
  | _, _ => throw s!"engine value {tag}"

def engineStates (j : Json) : Except String (List V) := do
  (← (← (← j.getObjVal? "certificate").getObjVal? "nodes").getArr?).toList.mapM V.ofEngine

/-! ## Untagged values -/

private def ofRes' {α} : SourceSem.Res α → Except String α
  | .ok a => pure a
  | _ => throw "source items"

private def ofM {α} : M α → Except String α
  | .ok a => pure a
  | .error _ => throw "types"

/-- The declarations of a model with its constants, as the loader sees them, and the name of the
state type. A wrong answer here gives a wrong trace, which the kernel rejects. -/
def stateEnv (g : Surface.Graph) (m : String) : Except String (Env × String × List Surface.ModelEntry) := do
  let plan ← Loading.prepare g m
  let (_, items) ← ofRes' (SourceSem.entryItems plan.view.graph)
  let model ← ofRes' (SourceSem.selectModel m items)
  let es := model.entries.filter fun | .refines .. => false | _ => true
  let gs ← ofM (givens items es)
  let env : Env := {
    decls := ← ofM (declsOf items es)
    aliases := aliasesOf items
    waiting := gs.map (·.name)
    funcs := callablesOf false items
    acts := callablesOf true items }
  let .ok env := constants gs.length { env with disordered := disorderedDecls env } gs | throw "constants"
  let some (e, _) := SourceSem.setting es "init" | throw "init"
  let some (o, _) := SourceSem.pair e | throw "init"
  pure (env, o.text, es)

/-- Read a value under its type, by the names the engine prints: a struct is an object, a
constructor is its name or an object from its name to its payload, a map is a list of pairs. -/
partial def V.ofTrace (env : Env) (t : Ty) (j : Json) : Except String V := do
  let sorted := fun (vs : List V) => (vs.toArray.qsort fun v w => v.cmp w == .lt).toList
  let fields := fun (fs : List (String × Ty)) (j : Json) => fs.mapM fun (x, t) => do
    V.ofTrace env t (← j.getObjVal? x)
  match t, j with
  | .bool, .bool b => pure (.bool b)
  | .int, .num ⟨z, 0⟩ | .nat, .num ⟨z, 0⟩ | .range _ _, .num ⟨z, 0⟩ | .bits _ _, .num ⟨z, 0⟩ =>
    pure (.int z)
  | .tuple ts, .arr vs => do
    unless ts.length == vs.size do throw "tuple"
    .con 0 <$> (ts.zip vs.toList).mapM fun (t, v) => V.ofTrace env t v
  | .set t, .arr vs => do pure (.list (sorted (← vs.toList.mapM (V.ofTrace env t))))
  | .seq t, .arr vs => do pure (.list (← vs.toList.mapM (V.ofTrace env t)))
  | .map k v, .arr rows => do
    pure (.list (sorted (← rows.toList.mapM (V.ofTrace env (.tuple [k, v])))))
  | .opt _, .str "None" => pure (.con 0 [])
  | .opt t, j => do pure (.con 1 [← V.ofTrace env t (← j.getObjVal? "Some")])
  | .data i, j =>
    let some (_, d) := nth env.decls i | throw "declaration"
    let .ok sig := signature env i | throw "signature"
    match d with
    | .struct _ => .con 0 <$> fields (sig.headD []) j
    | .atoms xs => named_ xs sig j
    | .variant cs => named_ (cs.map (·.name.text)) sig j
  | _, _ => throw s!"value {j.compress}"
where
  named_ (names : List String) (sig : List (List (String × Ty))) (j : Json) : Except String V := do
    let (name, body) ← match j with
      | .str x => pure (x, Json.null)
      | .obj o => match o.toList with | [(x, b)] => pure (x, b) | _ => throw "constructor"
      | _ => throw "constructor"
    let some i := names.idxOf? name | throw s!"constructor {name}"
    match sig[i]?.getD [] with
    | [] => pure (.con i [])
    | [("", t)] => pure (.con i [← V.ofTrace env t body])
    | fs =>
      if fs.all (·.1 == "") then
        match ← V.ofTrace env (.tuple (fs.map (·.2))) body with
        | .con _ vs => pure (.con i vs)
        | _ => throw "payload"
      else
        .con i <$> fs.mapM fun (x, t) => do V.ofTrace env t (← body.getObjVal? x)

/-- The engine names the invariant that fails. The slot is its place in the model, after the
range check if there is one. -/
def failureNamed (p : Program) (es : List Surface.ModelEntry) (j : Json) : Except String Failure := do
  match ← j.getObjValAs? String "kind" with
  | "deadlock" => pure .deadlock
  | "invariant" => do
    let name ← j.getObjValAs? String "name"
    let .ok xs := listAt es "invariants" | throw "invariants"
    let names := xs.filterMap fun e => (SourceSem.pair e).map fun (o, f) => s!"{o.text}::{f.text}"
    let some i := names.idxOf? name | throw s!"invariant {name}"
    pure (.predicateFalse (i + if p.bounded then 1 else 0))
  | k => throw s!"outcome {k} is not a safety violation"

/-- A trace as the engine reports it, first state first, and the failure it reports. -/
def rustReport (graph model report : String) : IO (List V × Failure) := do
  let g ← graphFile graph
  let read : Except String (List V × Failure) := do
    let .ok p := F0.V11.read g model | throw "the model does not load"
    let (env, owner, es) ← stateEnv g model
    let some d := declAt env owner | throw "state type"
    let j ← Json.parse (← (pure report : Except String String))
    let rows ← (← j.getObjVal? "trace").getArr?
    let states ← rows.toList.mapM fun r => do V.ofTrace env (.data d) (← r.getObjVal? "state")
    pure (states.reverse, ← failureNamed p es (← j.getObjVal? "outcome"))
  match read with
  | .ok r => pure r
  | .error e => throw (.userError s!"trace: {e}")

/-- `rustTrace% "graph.json" "model" "report.json"`: the states, last first. -/
elab "rustTrace% " graph:str model:str report:str : term => do
  return toExpr (← rustReport graph.getString model.getString (← IO.FS.readFile report.getString)).1

elab "rustFailure% " graph:str model:str report:str : term => do
  return toExpr (← rustReport graph.getString model.getString (← IO.FS.readFile report.getString)).2

/-- `places% "graph.json" "model" "report.json" i n`: where each of the `n` steps from position
`i` goes. A step that the model does not allow gets a place that the kernel will refuse. -/
elab "places% " graph:str model:str report:str i:num n:num : term => do
  let p := (← contextFile graph.getString model.getString).base
  let (tr, _) ← rustReport graph.getString model.getString (← IO.FS.readFile report.getString)
  let tr := (tr.drop i.getNat).take (n.getNat + 1)
  return toExpr <| (tr.zip tr.tail).map fun (w, v) => match p.look v with
    | .ok (ws, _) => (ws.findIdx? (w.same ·)).getD ws.length
    | _ => 0

end F0.V11
