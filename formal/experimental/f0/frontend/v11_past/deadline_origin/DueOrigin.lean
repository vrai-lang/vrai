import V11Past

/-!
# Source of a bounded response (F0019)

Local to a supplied resolved query and environment. No graph, setting selection,
fairness or Rust lowering follows from this check. Keep the written operator,
wrapper span and argument expressions, even when elaboration erases distinctions.
-/

namespace F0.V11.DueOrigin
open Surface

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- `callable` chooses the first match. Require exactly one function and no
competing action at this path, even in a hand-built environment. -/
def uniquePath (env : Env) (p : Path) : Bool :=
  match pathTo p with
  | none => false
  | some (o, name) =>
    let same := fun (c : Callable) => c.owner == o && c.item.name.text == name
    (env.funcs.filter same).length == 1 && !env.acts.any same

/-- No further Temporal aliases in either argument. Permit equal predicates,
Boolean combinations and inline predicates. Type and body checking remain
with `formula` and `link`. A resolved path alone does not certify file origin. -/
def operand (env : Env) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, .mk k _ => match k with
    | .path p => uniquePath env p && (formulaAt env "Temporal" p).isNone
    | .block (.mk [] e _) | .unary .not e => operand env n e
    | .binary .and a b | .binary .or a b | .binary .implies a b =>
      operand env n a && operand env n b
    | .closure [_] _ | .lambda .fn [_] _ _ => true
    | _ => false

/-- A path at the root is opened by `timedProperty`. Under a block it
is opened by `timed` and counts towards the formula's named depth. -/
inductive Scope where
  | inlineBody
  | named (owner : String)
  | nested (owner : String)

def Scope.owner : Scope → String
  | .inlineBody => ""
  | .named o | .nested o => o

def Scope.level : Scope → Nat
  | .nested _ => 1
  | _ => 0

abbrev Literal := Fin 4294967296

structure Site where
  scope : Scope
  fuel : Nat
  limit : Literal
  wrapper : Span
  call : Span
  left : Expr
  right : Expr

def Site.read (x : Site) (env : Env) (state : Nat) :=
  formula env state x.fuel x.scope.level x.scope.owner

inductive Phase where
  | root
  | outer (scope : Scope)
  | inner (scope : Scope) (limit : Literal) (wrapper : Span)

def Phase.below : Phase → Phase
  | .root => .outer .inlineBody
  | m => m

def Phase.remaining (m : Phase) (n : Nat) : Nat :=
  match m with
  | .root => elabFuel - 1
  | _ => n

def Phase.opened (m : Phase) (o : String) (n : Nat) : Scope × Nat :=
  match m with
  | .root => (.named o, elabFuel)
  | _ => (.nested o, n)

/-- The only paths through the syntax. A name is possible only before
the wrapper, in inline scope. Only a direct call can finish the inner phase. -/
inductive Spine (env : Env) : Phase → Nat → Expr → Site → Prop where
  | block {m : Phase} {n e b s x} (rest : Spine env m.below (m.remaining n) e x) :
      Spine env m (n + 1) (.mk (.block (.mk [] e b)) s) x
  | named {m : Phase} {n p s o body x}
      (first : m.below = .outer .inlineBody)
      (unique : uniquePath env p = true)
      (found : formulaAt env "Temporal" p = some (o, body))
      (rest : Spine env (.outer (m.opened o n).1) (m.opened o n).2 body x) :
      Spine env m (n + 1) (.mk (.path p) s) x
  | wrap {m : Phase} {n e b s x sc k} (before : m.below = .outer sc)
      (small : k < 4294967296)
      (rest : Spine env (.inner sc ⟨k, small⟩ s) (m.remaining n) e x) :
      Spine env m (n + 1) (.mk (.within k (.mk [] e b)) s) x
  | leads {sc k w n a b s f i p name}
      (op : name = "leads_to")
      (args : (operand env namedDepth a && operand env namedDepth b) = true) :
      Spine env (.inner sc k w) (n + 1)
        (.mk (.call (.mk (.path ⟨[⟨name, i⟩], p⟩) f) [.mk none a, .mk none b]) s)
        ⟨sc, n, k, w, s, a, b⟩

/-- The small structural budget is separate from the actual elaborator fuel.
Keep a derivation on success so callers need no assumptions about the scan. -/
def scan (env : Env) : Nat → (m : Phase) → (gas : Nat) → (e : Expr) →
    Option { x : Site // Spine env m gas e x }
  | 0, _, _, _ | _, _, 0, _ => none
  | r + 1, m, n + 1, .mk (.block (.mk [] e _)) _ =>
    (scan env r m.below (m.remaining n) e).map fun x => ⟨x.val, .block x.property⟩
  | r + 1, m, n + 1, .mk (.path p) _ =>
    match first : m.below with
    | .outer .inlineBody =>
      if unique : uniquePath env p = true then
        match found : formulaAt env "Temporal" p with
        | some (o, body) =>
          (scan env r (.outer (m.opened o n).1) (m.opened o n).2 body).map fun x =>
            ⟨x.val, .named first unique found x.property⟩
        | none => none
      else none
    | _ => none
  | r + 1, m, n + 1, .mk (.within k (.mk [] e _)) s =>
    match before : m.below with
    | .outer sc =>
      if small : k < 4294967296 then
        (scan env r (.inner sc ⟨k, small⟩ s) (m.remaining n) e).map fun x =>
          ⟨x.val, .wrap before small x.property⟩
      else none
    | _ => none
  | _ + 1, .inner sc k w, n + 1,
      .mk (.call (.mk (.path ⟨[⟨name, _⟩], _⟩) _) [.mk none a, .mk none b]) s =>
    if op : name = "leads_to" then
      if args : (operand env namedDepth a && operand env namedDepth b) = true then
        some ⟨⟨sc, n, k, w, s, a, b⟩, .leads op args⟩
      else none
    else none
  | _, _, _, _ => none

def origin (env : Env) (q : Query) : Option Site :=
  (scan env namedDepth .root elabFuel q.written).map Subtype.val

def Phase.run (env : Env) (state : Nat) (m : Phase) (gas : Nat) (e : Expr) :=
  match m with
  | .root => timedProperty env state e
  | .outer sc => timed env state gas sc.level none sc.owner e
  | .inner sc k _ => timed env state gas sc.level (some k.val) sc.owner e

variable {env : Env} {state : Nat} {q : Query} {x : Site}

/-- No second elaborator. Each allowed step reduces to the corresponding
equation of the existing one, including its remaining fuel and owner. -/
theorem Spine.reads {m n e} (h : Spine env m n e x) (state : Nat) :
    Phase.run env state m n e =
      timed.deadline x.limit.val (x.read env state) x.left x.right x.call := by
  induction h with
  | @block m _ _ _ _ _ _ ih =>
    cases m with
    | root => exact ih
    | outer sc => cases sc <;> exact ih
    | inner sc _ _ => cases sc <;> exact ih
  | @named m n p s _ _ _ first _ found _ ih =>
    cases m with
    | root =>
      simp only [Phase.run, timedProperty, found]
      exact ih
    | outer sc =>
      cases first
      change (match formulaAt env "Temporal" p with
        | some (owner, e) => timed env state n 1 none owner e
        | none => no "temporal formula" s) = _
      rw [found]
      exact ih
    | inner => cases first
  | @wrap m _ _ _ _ _ _ _ before _ _ ih =>
    cases m with
    | root => cases before; exact ih
    | outer outerScope => cases outerScope <;> cases before <;> exact ih
    | inner => cases before
  | @leads sc _ _ _ _ _ _ _ _ _ name op _ =>
    subst name
    cases sc <;> rfl

/-- Reading a successful scan binds the original occurrence and both
operands, in order, to the exact table used by the judgment. -/
theorem origin_reads {defs j}
    (ok : origin env q = some x) (types : defsOf env = .ok defs)
    (judged : judgedOfP env defs state q = .ok j) :
    Spine env .root elabFuel q.written x ∧ j.at_ = q.at_ ∧ x.limit.val < 4294967296 ∧
    ∃ p r first extra linked,
      x.read env state [] x.left = .ok (p, first) ∧
      x.read env state first x.right = .ok (r, extra) ∧
      (p.still && r.still) = true ∧
      j.form = .within x.limit.val p r ∧
      link { env with funcs := env.funcs ++ extra } ((p.atoms ++ r.atoms).map (false, ·)) = .ok linked ∧
      j.table = { linked with defs } := by
  have shape : Spine env .root elabFuel q.written x := by
    simp only [origin, Option.map_eq_some_iff] at ok
    obtain ⟨hit, _, rfl⟩ := ok
    exact hit.property
  obtain ⟨place, extra, read, other, linked, types', table, same⟩ := judgedOfP_reads types judged
  rw [types] at types'
  cases types'
  refine ⟨shape, place, x.limit.isLt, ?_⟩
  change Phase.run env state .root elabFuel q.written = _ at read
  rw [shape.reads] at read
  simp only [timed.deadline, Bind.bind, Except.bind, Pure.pure, Except.pure] at read
  split at read <;> try contradiction
  rename_i a left
  obtain ⟨p, first⟩ := a
  dsimp only at read
  split at read <;> try contradiction
  rename_i b right
  obtain ⟨r, last⟩ := b
  dsimp only at read
  cases still : (p.still && r.still) with
  | false =>
    rw [still] at read
    change (Except.error (.construct "a deadline of one state" x.call) : M (Timed Nat × List Callable)) =
      .ok (j.form, extra) at read
    cases read
  | true =>
    rw [still] at read
    change (Except.ok (.within x.limit.val p r, last) : M (Timed Nat × List Callable)) =
      .ok (j.form, extra) at read
    obtain ⟨form, tail⟩ := Prod.mk.inj (Except.ok.inj read)
    rw [← form] at table
    subst last
    exact ⟨p, r, first, extra, linked, left, right, still, form.symm, table, same⟩

end F0.V11.DueOrigin
