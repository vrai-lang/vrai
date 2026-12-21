import ScopeReceipt

/- Scalar selection and inventory. No checker, lowering, executable IR,
   semantic evaluator, or receipt is an input to this traversal. -/
namespace B1
open Surface

structure Header where
  file : String
  items : List Item
  state : StructItem
  methods : List FnItem
  selected : ModelItem
  init : String
  next : String

def Header.inv (h : Header) := Scope.inventory 127 h.items h.selected

theorem Header.restore (h : Header) :
    h.inv.entries.map Scope.EntryOcc.restore = h.selected.entries :=
  Scope.restore_exact _ _ _

def keyPath : Expr → Option (Ident × Ident × Span)
  | .mk (.path ⟨[o,n],p⟩) _ => some (o,n,p)
  | _ => none

def actionKey (es : List ModelEntry) (key owner : String) : Option String := do
  let [e] := es.filterMap (fun
    | .set k e _ => if k.text == key then some e else none
    | _ => none) | none
  let (o,n,_) ← keyPath e
  guard (o.text == owner)
  return n.text

def ownerAllowed (name : String) : Bool :=
  !["Self","Bool","Int","Nat","Map","Set","Seq","Option"].contains name

def header (g : Graph) (call : Scope.Invocation) : Option Header := do
  guard (Scope.modeOf call.options == some .engineLinked &&
    call.options.all fun (k,v) => (Scope.optionTest call.model (some .engineLinked) k v).isNone)
  let [file] := g.files | none
  guard (file.path == g.entry)
  let items := file.ast.items
  guard (items.all fun | .struct _ | .impl _ | .fn _ | .model _ => true | _ => false)
  let [s] := items.filterMap (fun | .struct s => some s | _ => none) | none
  let [i] := items.filterMap (fun | .impl i => some i | _ => none) | none
  let [m] := items.filterMap (fun | .model m => some m | _ => none) | none
  guard (ownerAllowed s.name.text && s.typeParams.isEmpty && s.derived.isEmpty && !s.fields.isEmpty &&
    i.ty.text == s.name.text && i.typeParams.isEmpty && i.bounds.isEmpty &&
    i.traitPath.isNone && i.traitArgs.isEmpty && i.tyArgs.isEmpty &&
    m.name.text == call.model && m.base.isNone)
  let names ← m.entries.mapM fun
    | .set k e _ => do
      match k.text,e with
      | "init",_ | "next",_ | "invariants",.mk (.seq _) _ | "deadlock",.mk (.bool true) _ =>
        some k.text
      | _,_ => none
    | _ => none
  -- Preserve written positions. A reordered request cannot be repaired by sorting.
  guard (names == ["init","next","invariants"] ||
         names == ["init","next","invariants","deadlock"])
  let init ← actionKey m.entries "init" s.name.text
  let next ← actionKey m.entries "next" s.name.text
  guard (init != next)
  return ⟨file.path,items,s,i.items,m,init,next⟩

/-- Written occurrence, use path and resolved declaration are different sites.
    The ordinal is the position in the full list, even for repeated names. -/
structure Site where
  written : Scope.OccId
  path : Span
  owner : Span
  member : Span
  declaration : Span
  ident : Span
  physical : Nat
  deriving DecidableEq, Repr

structure Layout where
  file : String
  binding : Scope.Binding
  sites : List Site
  deriving DecidableEq, Repr

def site (bounded : Bool) (owner : String) (o : Scope.RequestOcc) (f : FnItem) :
    Option Site := do
  let (a,b,p) ← keyPath o.expr
  guard (a.text == owner && b.text == f.name.text)
  return ⟨Scope.OccId.of o,p,a.span,b.span,f.span,f.name.span,
    (Scope.Slot.request o.index).physical bounded⟩

def Header.layout (h : Header) (call : Scope.Invocation) : Option Layout := do
  let inv := h.inv
  guard (!inv.invariants.isEmpty)
  let rows ← inv.invariants.mapM fun o => do
    let (_,n,_) ← keyPath o.expr
    let [f] := h.methods.filter (·.name.text == n.text) | none
    site inv.bounded h.state.name.text o f
  return ⟨h.file,Scope.Binding.ofInventory .engineLinked call inv,rows⟩

def Layout.delta (l : Layout) : Nat := if l.binding.generated.isEmpty then 0 else 1

def atSlot (l : Layout) (i : Nat) (r : Site) : Prop :=
  r.written.index = i ∧ r.written.list = .invariants ∧
  r.physical = l.delta + i ∧ l.binding.invariants[i]? = some r.written ∧
  l.binding.slots[r.physical]? = some (.request i) ∧
  l.binding.reads (.predicateFalse r.physical) = some (.invariant r.written)

instance (l i r) : Decidable (atSlot l i r) := by unfold atSlot; infer_instance

def ordered (l : Layout) : Bool :=
  let b := l.binding
  decide (b.invariants = l.sites.map Site.written) &&
  decide (b.slots = (if b.generated.isEmpty then [] else [Scope.Slot.generated]) ++
    (List.range l.sites.length).map Scope.Slot.request) &&
  b.deadlock.enabled && (l.sites.zipIdx).all fun (r,i) => decide (atSlot l i r)

theorem ordered_at {l : Layout} (ok : ordered l = true) {i r} (hit : l.sites[i]? = some r) :
    atSlot l i r := by
  have rows := (Bool.and_eq_true_iff.mp ok).2
  have mem : (r,i) ∈ l.sites.zipIdx := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
    exact List.mem_iff_getElem.mpr ⟨i,by simpa,by simp [eq]⟩
  exact of_decide_eq_true (List.all_eq_true.mp rows (r,i) mem)

end B1
