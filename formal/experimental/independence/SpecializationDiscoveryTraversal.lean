import SpecializationDiscoveryOccurrence

/-! Traversal is about occurrences, before allocation. A direct call in an
action let or step is first probed by actionCallAt. A function then goes
through callExprAt as well. Record both visits but only one source site. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

inductive Mode where
  | value | step | probe
  deriving BEq

structure Visit where
  site : Site
  probe : Bool
  enclosing : String

def Visit.requests (v : Visit) := if v.probe then [v.site,v.site] else [v.site]

inductive Stop where
  | source | declarations | unsupported | resolution | outsideSelector
  | depth
  | exhausted (first second : Nat)
  deriving Repr, BEq

abbrev Scan := Except Stop (List Visit)

def allSites {α : Type} (xs : List α) (k : α → Scan) : Scan := do
  return (← xs.mapM k).flatten

/-- Some operands are typed out of order. We admit those positions only
when neither side requests a specialization. -/
def withoutSites (xs : Scan) : Scan := do
  unless (← xs).isEmpty do throw .unsupported
  return []

def statement (scan : Mode → Expr → Scan) (step : Bool) : Stmt → Scan
  | .let_ (.mk (.path ⟨[_],_⟩) _) ann v _ => do
    unless ann.all groundSyntax do throw .unsupported
    scan (if step then .probe else .value) v
  | .require e _ => if step then scan .value e else throw .unsupported
  | _ => throw .unsupported

def blockSites (scan : Mode → Expr → Scan) (step : Bool) : Block → Scan
  | .mk ss e _ => do
    let pre ← allSites ss (statement scan step)
    return pre ++ (← scan (if step then .step else .value) e)

def scanExpr (s : St) (u : Nat) : Nat → Mode → Expr → Scan
  | 0,_,_ => throw .depth
  | n+1,mode,.mk k sp => do
    let scan := scanExpr s u n
    let value := scan .value
    let step := mode == .step
    match k with
    | .bool _ | .int _ | .selfValue | .path _ => return []
    | .field e _ | .unary _ e => withoutSites (value e)
    | .binary _ l r => withoutSites (allSites [l,r] value)
    | .seq xs | .set xs => withoutSites (allSites xs value)
    | .block b => blockSites scan step b
    | .struct p [] fields none =>
      let .ok (key,_) := (qualify p).run {s with cur := u} | throw .resolution
      if s.genericStructs.contains key then throw .unsupported
      allSites fields fun (_,e) => match e with
        | some v => value v
        | none => pure []
    | .if_ c b@(.mk _ t _) (some e) =>
      -- No context search may move a later arm before the condition.
      let .ok (false,_) := (needsContext t).run {s with cur := u} | throw .unsupported
      let guardSites ← value c
      let left ← blockSites scan step b
      let right ← scan (if step then .step else .value) e
      return guardSites ++ left ++ right
    | .call (.mk (.genericPath p ts (some m)) csp) args =>
      let v : Visit := ⟨⟨u,p,m,ts,args,csp,sp⟩,mode != .value,""⟩
      let nested ← allSites args fun | .mk _ e => value e
      unless nested.isEmpty do throw .unsupported
      return [v]
    | _ => throw .unsupported

def callableSites (s : St) (u : Nat) (f : FnItem) : Scan :=
  blockSites (scanExpr s u checkDepth) (f.kind == .action) f.body

def namedSites (s : St) (u : Nat) (item : Option Ident × Option Path × FnItem) : Scan := do
  let (owner,iface,f) := item
  let .ok (k,_) := (inUnit u (callableKey owner f iface)).run s | throw .declarations
  return (← callableSites s u f).map fun v => {v with enclosing := k}

/-- Exactly the list reader used by defineCallables. Generic declarations
are registered, not traversed as ordinary bodies. Includes uncalled bodies. -/
def unitSites (s : St) (u : Nat) : Scan := do
  let .ok (fs,_) := (inUnit u fnItems).run s | throw .declarations
  allSites fs (namedSites s u)

def visits (s : St) : Scan := allSites (List.range s.units.size) (unitSites s)

theorem call_first {s u n mode p ts m csp args sp vs}
    (ok : scanExpr s u (n+1) mode
      (.mk (.call (.mk (.genericPath p ts (some m)) csp) args) sp) = .ok vs) :
    vs = [⟨⟨u,p,m,ts,args,csp,sp⟩,mode != .value,""⟩] ∧
      allSites args (fun | .mk _ e => scanExpr s u n .value e) = .ok [] := by
  rw [scanExpr] at ok
  cases h : allSites args (fun | .mk _ e => scanExpr s u n .value e) with
  | error => simp [h,Bind.bind,Except.bind] at ok
  | ok l =>
    cases l <;> simp [h,Bind.bind,Except.bind,pure,Except.pure] at ok
    exact ⟨ok.symm,rfl⟩

theorem visit_nonempty (v : Visit) : v.requests ≠ [] := by
  unfold Visit.requests
  split <;> simp

theorem unit_origin {s u vs} (ok : unitSites s u = .ok vs) :
    ∃ fs t, (inUnit u fnItems).run s = .ok (fs,t) ∧
      allSites fs (namedSites s u) = .ok vs := by
  unfold unitSites at ok
  split at ok <;> try contradiction
  exact ⟨_,_,by assumption,ok⟩

end Independence.Discovery
