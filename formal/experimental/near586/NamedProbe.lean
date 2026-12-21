import NamedFrame
import ScopeReceipt
import CertifiedRun.Driver

/- #586 research diagnostic. This module is outside the verifier's import graph.
   Neither resolution nor an F0020 comparison authorizes a receipt. -/
namespace F0029.Near
open Lean (Json)
open Surface

/-- The common request comparison also applies to inline imported models.
    Keep their original reader. Do not convert an unsupported frame to another one. -/
structure Reading where
  input : Frame.Input
  entry : Nat
  generated : Bool

def read (g : Graph) (name : String) (named : Bool) : Except String Reading := do
  if named then
    let r ← NamedFrame.resolve g name
    return ⟨r.selection.input, r.selection.requestEntry, r.program.generated.isSome⟩
  let some h := Frame.selectInput g name | throw "unsupported direct frame"
  let p ← (Machine.resolveInput g name h).mapError (fun e => reprStr e)
  unless (p.requests h.invs).isSome && (Machine.produce g name).isSome do
    throw "unresolved direct requests"
  return ⟨h,h.domains.length + h.given.length + 2 + h.assumptions.entries.length,
    p.generated.isSome⟩

private def key (r : Frame.Ref) := r.owner.text ++ "::" ++ r.member.text

private def action (st : Surface.Check.St) (ir : SpockIR.Program)
    (sites : Array CertifiedRun.Site) (ref : Frame.Ref) (id : Nat)
    (actual : Pipeline.Surface.Tr.ResolvedFn) : Except String Unit := do
  let decl ← CertifiedRun.resolve st ref.expr
  unless decl.2.2 == key ref && actual.2.2 == key ref &&
    CertifiedRun.site decl == CertifiedRun.site actual &&
    sites[id]? == some (CertifiedRun.site decl) &&
    (ir.actions[id]?.map (·.name)) == some (key ref) do
    throw "action declaration mismatch"

structure Occurrence where
  key : String
  entry : Nat
  index : Nat
  slot : Nat
  written : Nat × Nat
  path : Nat × Nat
  declaration : Nat × Nat × Nat
  deriving Lean.ToJson

structure Diagnostic where
  model : String
  init : String
  next : String
  policy : Bool
  continuationFree : Bool
  occurrences : List Occurrence
  deriving Lean.ToJson

def compare (g : Graph) (name : String) (named : Bool) (raw : Json) :
    Except String Diagnostic := do
  let some f := g.files.head? | throw "no entry"
  let [m] := Frame.named f.ast.items name | throw "missing or ambiguous model"
  let r ← read g name named
  let h := r.input
  let st ← Pipeline.Surface.Front.run g name
  let tr ← Pipeline.Surface.Tr.accept g name
  let ir ← SpockIR.decodeProgram raw
  let files : List String ← raw.getObjValAs? _ "files"
  unless files == g.files.map (·.path) && ir.model.name == name do throw "wrong selection"
  let beh ← Pipeline.Surface.Tr.behaviorOf st
  let actions ← CertifiedRun.declarations raw "actions"
  action st ir actions h.init ir.model.init beh.init
  action st ir actions h.next ir.model.next beh.next
  let inv := Scope.inventory 127 f.ast.items m
  unless h.deadlock == inv.deadlock.enabled && h.deadlock == ir.model.deadlock &&
    h.deadlock == tr.model.M.deadlock do throw "policy mismatch"
  -- Scope.stateName follows inline init. For named specs find the state
  -- in the checked spec instead, without changing the model entry list.
  let fields := Scope.structFields f.ast.items h.init.owner.text
  let bounds := (Scope.indexed 0 fields).flatMap fun (i,x) => Scope.boundsIn 127 f.ast.items i x
  let slots := Scope.slots bounds inv.invariants
  let gen ← CertifiedRun.generated st
  let cs ← CertifiedRun.claims st tr
  let n := h.invs.length
  unless n > 0 && [cs.length,inv.invariants.length,ir.model.invariants.length].all (· == n)
    && r.generated == !bounds.isEmpty && gen.length == (if r.generated then 1 else 0)
    && (gen ++ cs.map (·.pred)) == tr.model.M.invs do throw "inventory mismatch"
  let decls ← CertifiedRun.declarations raw "fns"
  let mut rows := []
  for (ref,i) in h.invs.zipIdx, c in cs do
    let some occ := inv.invariants[i]? | throw "missing occurrence"
    let some id := ir.model.invariants[i]? | throw "missing request"
    let decl ← CertifiedRun.resolve st ref.expr
    let site := CertifiedRun.site decl
    let slot := gen.length + i
    unless Scope.OccId.of occ == ⟨.invariants,r.entry,i,[ref.owner.text,ref.member.text],
        ref.span.lo,ref.span.hi⟩ && slots[slot]? == some (.request i) && c.slot == slot &&
        c.lo == ref.pathSpan.lo && c.hi == ref.pathSpan.hi && c.unit == site.file &&
        c.key == key ref && decl.2.2 == c.key && (ir.fns[id]?.map (·.name)) == some c.key &&
        decls[id]? == some site do throw "request declaration or slot mismatch"
    rows := ⟨c.key,r.entry,i,slot,(ref.span.lo,ref.span.hi),(c.lo,c.hi),
      (site.file,site.lo,site.hi)⟩ :: rows
  let .ok ctx := SpockIR.Ctx.load ir | throw "IR load"
  unless Pipeline.Lowering.checkLowering ctx tr.model.M do throw "F0020 mismatch"
  return ⟨name,key h.init,key h.next,h.deadlock,CertifiedRun.continuationFree ir,rows.reverse⟩

end F0029.Near
