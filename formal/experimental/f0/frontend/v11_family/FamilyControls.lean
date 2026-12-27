import FamilySafe
import FamilyPath

/-!
# Symbolic preservation for finite controls and arbitrary data

Each control case fixes ranged integers and concrete flags, tags, set membership or key presence, copying
remaining payloads from an arbitrary state. Each choice over the open domain
binds a new variable. No cardinality is sampled.
The cases need not exhaust the state type: initialization must enter their union
and every step must stay in it, with all checks made on the actual program.
-/

namespace F0.V11.Family.Control

abbrev Cases := List (V → V)
def Covers (cs : Cases) (v : V) := ∃ f ∈ cs, ∃ x, v = f x

theorem here (f : V → V) (fs : Cases) (x : V) : Covers (f :: fs) (f x) :=
  ⟨f, .head _, x, rfl⟩

theorem there (f : V → V) (fs : Cases) (v : V) (h : Covers fs v) : Covers (f :: fs) v := by
  obtain ⟨g, m, x, e⟩ := h
  exact ⟨g, .tail _ m, x, e⟩

/-- The branch is clean and stays inside the cases. A live branch also moves. -/
def Closed (cs : Cases) (live : Bool) (r : Run) : Prop :=
  ∃ ws, r = .done ws false ∧ (live && ws.isEmpty) = false ∧ ∀ w ∈ ws, Covers cs w

theorem empty (cs : Cases) : Closed cs false (.done [] false) :=
  ⟨[], rfl, rfl, fun _ m => by cases m⟩

theorem singleton (cs : Cases) (v : V) (h : Covers cs v) : Closed cs true (.done [v] false) :=
  ⟨[v], rfl, rfl, fun _ m => List.mem_singleton.mp m ▸ h⟩

theorem combine (cs : Cases) (a b : Bool) (r s : Run) (h : Closed cs a r) (k : Closed cs b s) :
    Closed cs (a || b) (r.join s) := by
  obtain ⟨xs, rfl, x, p⟩ := h
  obtain ⟨ys, rfl, y, q⟩ := k
  refine ⟨xs ++ ys, rfl, ?_, fun v m => (List.mem_append.mp m).elim (p v) (q v)⟩
  cases xs <;> cases ys <;> simp_all

/-- Both branches must be safe. Only a move on both sides guarantees progress. -/
theorem guarded (cs : Cases) (a b c : Bool) (yes no : Unit → Run)
    (h : Closed cs a (yes ())) (k : Closed cs b (no ())) :
    Closed cs (a && b) (onBool (.ok (.bool c)) yes no (.done [] true) .gap) := by
  obtain ⟨xs, e, d, i⟩ := h
  obtain ⟨ys, f, l, j⟩ := k
  cases c
  · exact ⟨ys, f, by cases a <;> simp_all, j⟩
  · exact ⟨xs, e, by cases b <;> simp_all, i⟩

theorem choose (cs : Cases) (live : Bool) (N : Nat) (pos : 0 < N) (f : V → Run)
    (h : ∀ x, Closed cs live (f x)) : Closed cs live (runs f (atoms N)) := by
  have ok : Runs True (Covers cs) (runs f (atoms N)) := runs_runs fun x _ => by
    obtain ⟨ws, e, _, k⟩ := h x
    rw [e]
    exact ⟨k, by simp⟩
  cases e : runs f (atoms N) with
  | gap => rw [e] at ok; exact (ok trivial).elim
  | done ws fault =>
    rw [e] at ok
    have no : fault = false := Bool.eq_false_iff.mpr fun t => ok.2 t trivial
    subst fault
    refine ⟨ws, rfl, ?_, ok.1⟩
    cases ws with
    | cons => simp
    | nil =>
      obtain ⟨_, eq, l, _⟩ := h (atomV 0)
      rw [runs_none e _ (List.mem_map.mpr ⟨0, List.mem_range.mpr pos, rfl⟩)] at eq
      cases eq
      exact l

def Step (p : Program) (cs : Cases) (v : V) :=
  Ranged p v ∧ nice p.prog p.invariants v = true ∧ Closed cs p.deadlock (p.transition v)

def Steps (p : Program) (cs todo : Cases) := ∀ f ∈ todo, ∀ x, Step p cs (f x)

theorem nil (p : Program) (cs : Cases) : Steps p cs [] := fun _ m => by cases m

theorem cons (p : Program) (cs : Cases) (f : V → V) (fs : Cases)
    (h : ∀ x, Step p cs (f x)) (k : Steps p cs fs) : Steps p cs (f :: fs) := by
  intro g m
  cases m with
  | head => exact h
  | tail _ t => exact k _ t

theorem step (p : Program) (cs : Cases) (v : V) (a : Bool)
    (b : within p.prog.defs typeDepth p.state v = .ok true)
    (i : nice p.prog p.invariants v = true) (l : (p.deadlock && !a) = false)
    (h : Closed cs a (p.transition v)) : Step p cs v := by
  obtain ⟨ws, e, d, k⟩ := h
  exact ⟨fun _ => b, i, ws, e, by cases a <;> simp_all, k⟩

theorem safe (P : Nat → Program) (K : Nat → List Constraint) (init : Nat) (cs : Cases)
    (N : Nat) (free : K N = []) (z : (P N).terminal = none)
    (first : Closed cs true (run (P N).prog budget [] (.call init [])))
    (all : Steps (P N) cs cs) : SafeAt P K init N := by
  obtain ⟨vs, e, live, h⟩ := first
  refine ⟨vs, e, live, ?_⟩
  unfold Context.Safe
  simp only [free]
  refine inductionSafe (Covers cs) (fun v m => h v (mem_compact.mp m)) ?_
  rintro _ ⟨f, m, x, rfl⟩
  obtain ⟨b, i, ws, t, d, k⟩ := all f m x
  exact ⟨ws, look_nice b z d i t, k⟩

/-- Only used to parameterize cases. A malformed argument still produces
a case for which all obligations must hold. -/
private def payload (i : Nat) : V → V
  | .con _ vs | .list vs => (nth vs i).getD (.bool false)
  | _ => .bool false

open Lean Meta

private def entryAt (key : V) : V → V
  | .list vs => (find key vs).getD (.bool false)
  | _ => .bool false

/-- Keep the outer constructor visible to the evaluator. The contents can be
any list, even one with duplicates. Coverage still checks each returned value. -/
private def contents : V → List V
  | .list xs => xs
  | _ => []

private def listCase (x : Expr) : Expr :=
  mkApp (mkConst ``V.list) (mkApp (mkConst ``contents) x)

structure Layout where
  env : Env
  rows : Defs
  varying : Nat
  state : Ty
  integers : List V

/-- Check the raw declaration graph before erasure, including nested records. -/
def Layout.depends (l : Layout) (test : Ty → Bool) : Nat → Ty → Bool
  | 0, _ => true
  | n + 1, t => test t || match t with
    | .data i => ((nth l.rows i).getD []).any (·.any (l.depends test n))
    | .opt a | .seq a | .set a => l.depends test n a
    | .tuple ts => ts.any (l.depends test n)
    | .map a b | .res a b => l.depends test n a || l.depends test n b
    | _ => false

def Layout.fixed (l : Layout) (k : Ty) : Bool :=
  !l.depends (fun | .data i => i == l.varying | _ => false) depth k

def Layout.hasFixedCollection (l : Layout) : Bool :=
  l.depends (fun | .map k _ | .set k => l.fixed k | _ => false) depth l.state

/-- Keep varying keys symbolic. For fixed keys, take each subset in key
order, including the empty and total maps. Each entry has its own arbitrary
value. Closure checks the actual key order,
presence guards, reads and writes, including insertions into partial maps. -/
private def mapCases (l : Layout) (x : Expr) (k : Ty) : MetaM (List Expr) := do
  unless l.fixed k do return [listCase x]
  let keys ← match k with
    | .int | .nat => pure l.integers
    | _ => do
      let .lit (.list keys) ← ofM "fixed map keys" (domainOf l.env k)
        | throwError "no finite key domain"
      pure keys
  let mut maps := [[]]
  for key in (toSet keys).reverse do
    let v := mkApp2 (mkConst ``entryAt) (toExpr key) x
    let pair := mkApp2 (mkConst ``pairOf) (toExpr key) v
    let mut more := []
    for rest in maps do
      Core.checkSystem "map cases"
      more := (pair :: rest) :: more
    maps := maps ++ more
  maps.mapM fun pairs => do return mkApp (mkConst ``V.list) (← mkListLit (mkConst ``V) pairs)

/-- Visit one combination at a time. With several powersets, materializing
the Cartesian product of field lists before quoting even one record can
exhaust memory. Choices are in reverse field order. -/
private def records (tag : Nat) : List (List Expr) → List Expr → List Expr → MetaM (List Expr)
  | [], fields, acc => do
    Core.checkSystem "control cases"
    let args ← mkListLit (mkConst ``V) fields
    return mkApp2 (mkConst ``V.con) (mkRawNatLit tag) args :: acc
  | choices :: rest, fields, acc => do
    let mut out := acc
    for v in choices do
      out ← records tag rest (v :: fields) out
    return out

/-- Enumerate only the declared controls, checking the normal heartbeat
budget while constructing the product. Erased fields carry arbitrary data. -/
private def valuesOf (l : Layout) (x : Expr) : Nat → Ty → MetaM (List Expr)
  | 0, _ => throwError "the control type is recursive or too deep"
  | _ + 1, .never => pure [x]
  | _ + 1, .range lo hi => do
    let mut vs := []
    for i in [0:(hi - lo + 1).toNat] do
      Core.checkSystem "control cases"
      vs := toExpr (V.int (lo + i)) :: vs
    return vs
  | n + 1, t => do
    match t with
    | .data d => if d == l.varying then return [x]
    | .tuple _ => pure ()
    | .map k _ => return ← mapCases l x k
    | .bool => return [toExpr (V.bool false), toExpr (V.bool true)]
    | .set elem =>
      -- The marked reader has a concrete list even for the open type.
      -- Only enumerate a powerset independent of that list.
      unless l.fixed elem do return [listCase x]
      let .lit (.list sets) ← ofM "fixed set" (domainOf l.env t)
        | throwError "no finite set domain"
      return sets.map toExpr
    | _ => return [x]
    let rows ← match t with
      | .data d => match nth l.rows d with
        | some rows => pure rows
        | none => throwError "no constructors for the control type"
      | .tuple ts => pure [ts]
      | _ => throwError "bounded state is not a product of scalar controls"
    let mut vs := []
    for (row, tag) in rows.zipIdx do
      let mut choices := []
      for (field, i) in row.zipIdx do
        let arg := mkApp2 (mkConst ``payload) (mkRawNatLit i) x
        choices := (← valuesOf l arg n field) :: choices
      vs ← records tag choices [] vs
    return vs

private partial def elementsOf (xs : Expr) : MetaM (List Expr) := do
  Core.checkSystem "control elements"
  let xs ← head xs
  if xs.isAppOf ``List.nil then return []
  unless xs.isAppOfArity ``List.cons 3 do throwError "symbolic container spine"
  return xs.appFn!.appArg! :: (← elementsOf xs.appArg!)

/-- Read a single control case from a returned value, including controls
inside map entries and sequence elements. -/
private def caseOf (defs : Defs) : Nat → Ty → Expr → Expr → MetaM Expr
  | 0, _, _, _ => throwError "the control type is recursive or too deep"
  | _ + 1, .range lo hi, v, _ => do
    let v ← head v
    unless v.isAppOfArity ``V.int 1 do throwError "expected a ranged integer"
    let z ← head v.appArg!
    unless z.isAppOfArity ``Int.ofNat 1 || z.isAppOfArity ``Int.negSucc 1 do
      throwError "symbolic control integer"
    let some k := (← head z.appArg!).rawNatLit? | throwError "symbolic control magnitude"
    let i := if z.isAppOf ``Int.ofNat then Int.ofNat k else Int.negSucc k
    unless lo ≤ i && i ≤ hi do throwError "a returned state is outside the declared control cases"
    return toExpr (V.int i)
  | n + 1, t, v, x => do
    let v ← head v
    let fields (ts : List Ty) (vs : List Expr) : MetaM Expr := do
      unless ts.length == vs.length do throwError "control arity"
      let args ← (ts.zip vs).zipIdx.mapM fun ((field, value), i) =>
        caseOf defs n field value (mkApp2 (mkConst ``payload) (mkRawNatLit i) x)
      mkListLit (mkConst ``V) args
    -- Range checking erases fields that guards and pattern matches still
    -- inspect. Keep concrete flags and constructor shapes. Rebuild payloads
    -- independently so an open-domain choice never becomes a sampled tag.
    if let .never := t then
      if v.isAppOfArity ``V.bool 1 then
        let b ← head v.appArg!
        if b.isConstOf ``Bool.true then return toExpr (V.bool true)
        if b.isConstOf ``Bool.false then return toExpr (V.bool false)
      if v.isAppOfArity ``V.con 2 then
        if let some tag := (← head v.appFn!.appArg!).rawNatLit? then
          let vs ← elementsOf v.appArg!
          return mkApp2 (mkConst ``V.con) (mkRawNatLit tag) (← fields (List.replicate vs.length .never) vs)
      return x
    if v.isAppOfArity ``V.list 1 then
      let elem ← match t with
        | .set a | .seq a => pure a
        | .map k a => pure (Ty.tuple [k, a])
        | _ => throwError "unexpected control list"
      let vs ← elementsOf v.appArg!
      return mkApp (mkConst ``V.list) (← fields (List.replicate vs.length elem) vs)
    unless v.isAppOfArity ``V.con 2 do throwError "symbolic control constructor"
    let some tag := (← head v.appFn!.appArg!).rawNatLit? | throwError "symbolic control tag"
    let rows ← match t with
      | .data d => match nth defs d with
        | some rows => pure rows
        | none => throwError "no constructors for the control type"
      | .tuple ts => pure [ts]
      | .opt a => pure [[], [a]]
      | .res a b => pure [[a], [b]]
      | _ => throwError "unexpected control constructor"
    let some row := nth rows tag | throwError "unknown control constructor"
    return mkApp2 (mkConst ``V.con) (mkRawNatLit tag) (← fields row (← elementsOf v.appArg!))

private def matchesValue (v w : Expr) : MetaM Bool := do
  match Kernel.isDefEq (← getEnv) (← getLCtx) v w with
  | .ok eq => return eq
  | .error e => throwError "comparing control cases: {e.toMessageData (← getOptions)}"

private partial def cover (cs : Expr) (v : Expr) : MetaM Expr := do
  let #[_, f, fs] := cs.getAppArgs | throwError "a returned state is outside the declared control cases"
  -- A returned state witnesses its own payload. Definitional equality
  -- still checks every constructor and control field against this case.
  if ← matchesValue v (mkApp f v) then
    return mkApp3 (mkConst ``here) f fs v
  return mkApp4 (mkConst ``there) f fs v (← cover fs v)

/-- Split only when the guard evaluates to a Boolean whose value is
still symbolic. A fault or a gap cannot justify either branch. -/
private def guard? (r : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  unless r.isAppOf ``onBool do return none
  let #[_, test, yes, no, _, _] := r.getAppArgs | return none
  let result ← head test
  unless result.isAppOfArity ``SourceSem.Res.ok 2 do return none
  let v ← head result.appArg!
  unless v.isAppOfArity ``V.bool 1 do return none
  let c ← head v.appArg!
  if c.isConstOf ``Bool.true || c.isConstOf ``Bool.false then return none
  return some (c, yes, no)

/-- Split choices before reducing the joins. In particular an unknown list
of atoms is never evaluated at a concrete length. -/
private inductive Branch where
  | join (a b : Expr)
  | choose (f : Expr)
  | guard (c yes no : Expr)
  | empty
  | singleton (v : Expr)
  deriving Inhabited

private partial def branch (N r : Expr) (onStuck : MetaM Unit) : MetaM Branch := do
  let r ← plain r
  if r.isAppOfArity ``Run.join 2 then return .join r.appFn!.appArg! r.appArg!
  if r.isAppOfArity ``runs 3 then
    let f := r.appFn!.appArg!
    let domain := r.appArg!
    if ← matchesValue domain (mkApp2 (mkConst ``atoms) (mkConst ``atomElems) N) then
      return .choose f
    let ds ← head domain
    if ds.isAppOfArity ``List.cons 3 then
      return .join (mkApp f ds.appFn!.appArg!) (mkApp r.appFn! ds.appArg!)
  if let some (c, yes, no) ← guard? r then return .guard c yes no
  let t ← head r
  if t.isAppOfArity ``Run.done 2 then
    unless (← head t.appArg!).isConstOf ``Bool.false do throwError "a control branch may fault"
    let vs ← head t.appFn!.appArg!
    if vs.isAppOf ``List.nil then return .empty
    if vs.isAppOfArity ``List.cons 3 && (← head vs.appArg!).isAppOf ``List.nil then
      let v := vs.appFn!.appArg!
      return .singleton v
  if t.isAppOf ``Run.gap then throwError "a control branch has a gap"
  if let some (x, put) ← stuckOn r then
    let y ← head x
    if ← isValue y then return ← branch N (put y) onStuck
  if let some next ← delta? r then return ← branch N next onStuck
  onStuck
  throwError "cannot split the control branch at {r.getAppFn}"

/-- Traverse the same branches as the certificate, recording only the control
cases encountered. A container can change length. No size cutoff is assumed. -/
private partial def collect (program : Program) (onStuck : MetaM Unit) (N r : Expr) (cases : Array Expr) : MetaM (Array Expr) := do
  Core.checkSystem "control branches"
  match ← branch N r onStuck with
  | .empty => return cases
  | .guard _ yes no =>
    let cases ← collect program onStuck N (mkApp yes (mkConst ``Unit.unit)) cases
    collect program onStuck N (mkApp no (mkConst ``Unit.unit)) cases
  | .join a b => collect program onStuck N b (← collect program onStuck N a cases)
  | .choose f => withLocalDeclD `x (mkConst ``V) fun x => collect program onStuck N (mkApp f x) cases
  | .singleton v =>
    let f ← withLocalDeclD `x (mkConst ``V) fun x => do
      mkLambdaFVars #[x] (← caseOf program.prog.defs depth program.state v x)
    return if cases.contains f then cases else cases.push f

private partial def close (cs N pos r : Expr) : MetaM (Bool × Expr) := do
  match ← branch N r (pure ()) with
  | .empty => return (false, mkApp (mkConst ``empty) cs)
  | .singleton v => return (true, mkApp3 (mkConst ``singleton) cs v (← cover cs v))
  | .guard c yes no =>
    let (i, h) ← close cs N pos (mkApp yes (mkConst ``Unit.unit))
    let (j, k) ← close cs N pos (mkApp no (mkConst ``Unit.unit))
    return (i && j, mkAppN (mkConst ``guarded) #[cs, toExpr i, toExpr j, c, yes, no, h, k])
  | .join a b =>
    let (i, h) ← close cs N pos a
    let (j, k) ← close cs N pos b
    return (i || j, mkAppN (mkConst ``combine) #[cs, toExpr i, toExpr j, a, b, h, k])
  | .choose f => withLocalDeclD `x (mkConst ``V) fun x => do
    let (b, h) ← close cs N pos (mkApp f x)
    return (b, mkAppN (mkConst ``choose) #[cs, toExpr b, N, pos, f, ← mkLambdaFVars #[x] h])

/-- An arbitrary backing list. No key is assumed present, even after an update. -/
private def entries : V → List V
  | .con 0 [.list xs] => xs
  | _ => []

private def collection (x : V) : V := .con 0 [.list (entries x)]

def prove (ns : Name) (program : Program) (onBlockedInit : MetaM Unit)
    (layout : Option Layout := none) (mapCase : Bool := false) : MetaM Unit := do
  let (P, K, init) := (mkConst (ns ++ `program), mkConst (ns ++ `constraints), mkConst (ns ++ `start))
  let ty := mkConst ``V
  let fn ← mkArrow ty ty
  let (proof, count) ← withLocalDeclD `N (mkConst ``Nat) fun N => do
    withLocalDeclD `pos (← mkAppM ``LT.lt #[mkNatLit 0, N]) fun pos => do
      let p := mkApp P N
      let start ← mkAppM ``Act.call #[init, toExpr ([] : List Core)]
      let runInit ← mkAppM ``run #[mkApp (mkConst ``Program.prog) p, mkConst ``budget, toExpr ([] : List V), start]
      let cases ← match layout with
        | some l => withLocalDeclD `x ty fun x => do
          let vs ← valuesOf l x depth l.state
          vs.toArray.mapM fun v => mkLambdaFVars #[x] v
        | none => if mapCase then pure #[mkConst ``collection] else do
          let mut cases ← collect program onBlockedInit N runInit #[]
          let mut i := 0
          while h : i < cases.size do
            Core.checkSystem "control cases"
            let f := cases[i]
            cases ← withLocalDeclD `x ty fun x =>
              collect program (pure ()) N (mkApp2 (mkConst ``Program.transition) p (mkApp f x)) cases
            i := i + 1
          pure cases
      let cs ← mkListLit fn cases.toList
      let (live, first) ← close cs N pos runInit
      unless live do throwError "no initial state for every size"
      let mut all := mkApp2 (mkConst ``nil) p cs
      let mut tail ← mkListLit fn []
      for f in cases.reverse do
        let h ← withLocalDeclD `x ty fun x => do
          let v := mkApp f x
          let holds ← mkAppM ``nice #[mkApp (mkConst ``Program.prog) p, mkApp (mkConst ``Program.invariants) p, v]
          unless (← head holds).isConstOf ``Bool.true do throwError "invariants not established for a control case"
          let (b, h) ← close cs N pos (mkApp2 (mkConst ``Program.transition) p v)
          if program.deadlock && !b then throwError "a control case may deadlock"
          let withinOk := mkApp2 (mkConst ``SourceSem.Res.ok) (mkConst ``Bool) (toExpr true)
          mkLambdaFVars #[x] (mkAppN (mkConst ``step) #[p, cs, v, toExpr b,
            ← mkEqRefl withinOk, ← mkEqRefl (toExpr true), ← mkEqRefl (toExpr false), h])
        all := mkAppN (mkConst ``cons) #[p, cs, f, tail, h, all]
        tail := mkApp3 (mkConst ``List.cons [0]) fn f tail
      let proof ← mkLambdaFVars #[N, pos] (mkAppN (mkConst ``safe) #[P, K, init, cs, N,
        ← mkEqRefl (toExpr ([] : List Constraint)), ← mkEqRefl (toExpr (none : Option Nat)), first, all])
      return (proof, cases.size)
  declare (ns ++ `safe) (← safeGoal P K init) proof true
  logInfo m!"symbolic-preservation (control cases={count})"

end F0.V11.Family.Control
