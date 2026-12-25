import ScopeIdentity
import ScopeSyntax

/-!
# The source inventory of one model

Every entry of the selected model is inventoried before any scope test or translation,
in order, whatever its kind. Request lists keep every element, duplicates included, with
its zero-based index. The deadlock policy keeps its absent default. Entries outside the
fragment are kept as `other`, so a setting is never discarded. Generated range checks are
read from the bounded types written in the state struct's fields, followed through
variant payloads.

`restore_exact` proves that the inventory reconstructs the written entries exactly.
-/

namespace Scope
open Surface

def indexed {α} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, x :: xs => (i, x) :: indexed (i + 1) xs

theorem indexed_snd {α} (i : Nat) (xs : List α) : (indexed i xs).map Prod.snd = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [indexed, ih]

theorem indexed_length {α} (i : Nat) (xs : List α) : (indexed i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [indexed, ih]

theorem indexed_fst {α} (i : Nat) (xs : List α) :
    (indexed i xs).map Prod.fst = List.range' i xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [indexed, ih, List.range'_succ]

/-- How a request list was written. -/
inductive Shape where
  | seq (span : Span)
  | single

structure RequestEntry where
  list : RequestList
  entry : Nat
  key : Ident
  shape : Shape
  elems : List RequestOcc
  span : Span

/-- One inventoried entry. -/
inductive EntryOcc where
  | domain (d : DomainOcc)
  | binding (b : BindingOcc) (span : Span)
  | requests (r : RequestEntry)
  | deadlock (entry : Nat) (key : Ident) (value : Bool) (valueSpan span : Span)
  | other (o : OtherOcc)

def requestList (k : Ident) : Option RequestList :=
  if k.text = "invariants" then some .invariants
  else if k.text = "assumptions" then some .assumptions
  else none

def elemsOf (list : RequestList) (j : Nat) (xs : List Expr) : List RequestOcc :=
  (indexed 0 xs).map fun (i, x) => ⟨list, j, i, x⟩

def setEntry (j : Nat) (k : Ident) (v : Expr) (s : Span) : EntryOcc :=
  match requestList k, v with
  | some l, .mk (.seq xs) vs => .requests ⟨l, j, k, .seq vs, elemsOf l j xs, s⟩
  | some l, x => .requests ⟨l, j, k, .single, elemsOf l j [x], s⟩
  | none, .mk (.bool b) vs =>
    if k.text = "deadlock" then .deadlock j k b vs s else .other ⟨j, .set k (.mk (.bool b) vs) s⟩
  | none, x => .other ⟨j, .set k x s⟩

def inventoryEntry : Nat × ModelEntry → EntryOcc
  | (j, .atoms d ls s) => .domain ⟨j, d, ls, s⟩
  | (j, .const n v s) => .binding ⟨j, n, v⟩ s
  | (j, .set k v s) => setEntry j k v s
  | (j, e) => .other ⟨j, e⟩

def EntryOcc.restore : EntryOcc → ModelEntry
  | .domain d => .atoms d.name d.labels d.span
  | .binding b s => .const b.name b.value s
  | .requests r =>
    match r.shape with
    | .seq vs => .set r.key (.mk (.seq (r.elems.map (·.expr))) vs) r.span
    | .single => .set r.key ((r.elems.head?.map (·.expr)).getD default) r.span
  | .deadlock _ k b vs s => .set k (.mk (.bool b) vs) s
  | .other o => o.item

theorem elemsOf_expr (l : RequestList) (j : Nat) (xs : List Expr) :
    (elemsOf l j xs).map (·.expr) = xs := by
  have := indexed_snd 0 xs
  simp only [elemsOf, List.map_map]
  exact this

theorem elemsOf_index (l : RequestList) (j : Nat) (xs : List Expr) :
    (elemsOf l j xs).map (·.index) = List.range xs.length := by
  have := indexed_fst 0 xs
  simp only [elemsOf, List.map_map]
  rw [List.range_eq_range']
  exact this

theorem restore_set (j : Nat) (k : Ident) (v : Expr) (s : Span) :
    (setEntry j k v s).restore = .set k v s := by
  obtain ⟨kd, vs⟩ := v
  cases h : requestList k <;> cases kd <;> simp only [setEntry, h]
  all_goals first
    | (simp only [EntryOcc.restore, elemsOf_expr]; done)
    | (simp [EntryOcc.restore, elemsOf, indexed]; done)
    | (split <;> rfl)
    | rfl

theorem restore_entry (p : Nat × ModelEntry) : (inventoryEntry p).restore = p.2 := by
  obtain ⟨j, e⟩ := p
  cases e with
  | set k v s => exact restore_set j k v s
  | _ => rfl

structure Inventory where
  model : ModelItem
  entries : List EntryOcc
  generated : List GeneratedOcc

def Inventory.requests (inv : Inventory) (l : RequestList) : List RequestOcc :=
  inv.entries.flatMap fun
    | .requests r => if r.list = l then r.elems else []
    | _ => []

def Inventory.invariants (inv : Inventory) := inv.requests .invariants
def Inventory.assumptions (inv : Inventory) := inv.requests .assumptions

def Inventory.bindings (inv : Inventory) : List BindingOcc :=
  inv.entries.filterMap fun
    | .binding b _ => some b
    | _ => none

def Inventory.domains (inv : Inventory) : List DomainOcc :=
  inv.entries.filterMap fun
    | .domain d => some d
    | _ => none

/-- The first written policy, or the absent default. A repeated key is an order refusal. -/
def Inventory.deadlock (inv : Inventory) : DeadlockPolicy :=
  (inv.entries.findSome? fun
    | .deadlock j _ b vs _ => some (.explicit j b vs)
    | _ => none).getD .absent

def Inventory.others (inv : Inventory) : List OtherOcc :=
  inv.entries.filterMap fun
    | .other o => some o
    | _ => none

/-- The state struct: the owner of the written `init` path. -/
def stateName (m : ModelItem) : Option String :=
  m.entries.findSome? fun
    | .set k (.mk (.path ⟨[o, _], _⟩) _) _ => if k.text = "init" then some o.text else none
    | _ => none

def structFields (items : List Item) (name : String) : List FieldDecl :=
  (items.findSome? fun
    | .struct s => if s.name.text = name ∧ s.typeParams = [] then some s.fields else none
    | _ => none).getD []

/-- The payload types of a variant declaration. -/
def payloadTypes (items : List Item) (name : String) : List TypeExpr :=
  items.flatMap fun
    | .type ⟨n, _, .alias t, _⟩ => if n.text = name then [t] else []
    | .type ⟨n, _, .variant cs, _⟩ =>
      if n.text = name then cs.flatMap fun c => match c.payload with
        | .none => []
        | .positional ts => ts
        | .named fs => fs.map (·.ty)
      else []
    | _ => []

/-- Range types written in a type, in preorder within the depth budget, followed through
type aliases and the payloads of named variants, as the generated check reads them. -/
def boundsOf (depth : Nat) (items : List Item) : Nat → TypeExpr → List Span
  | 0, _ => []
  | k + 1, t => (preorder depth (.ty t)).flatMap fun
    | .node (.ty (.mk (.range _ _ _) s)) => [s]
    | .node (.ty (.mk (.path ⟨[v], _⟩ _) _)) => (payloadTypes items v.text).flatMap (boundsOf depth items k)
    | _ => []

def boundsIn (depth : Nat) (items : List Item) (field : Nat) (f : FieldDecl) : List GeneratedOcc :=
  (indexed 0 (boundsOf depth items (items.length + 1) f.ty)).map fun (site, s) => ⟨field, f.name, site, s⟩

def generatedChecks (depth : Nat) (items : List Item) (m : ModelItem) : List GeneratedOcc :=
  match stateName m with
  | some s => (indexed 0 (structFields items s)).flatMap fun (i, f) => boundsIn depth items i f
  | none => []

def inventory (depth : Nat) (items : List Item) (m : ModelItem) : Inventory :=
  ⟨m, (indexed 0 m.entries).map inventoryEntry, generatedChecks depth items m⟩

def Inventory.bounded (inv : Inventory) : Bool := !inv.generated.isEmpty

/-- The physical slots of the selection: slot 0 once for every generated check, then one
slot per invariant occurrence, duplicates included. -/
def Inventory.slots (inv : Inventory) : List Slot := Scope.slots inv.generated inv.invariants

/-- Exact retention: the inventory reconstructs every written entry, in order, with
duplicates, spans and shapes. -/
theorem restore_exact (depth : Nat) (items : List Item) (m : ModelItem) :
    (inventory depth items m).entries.map EntryOcc.restore = m.entries := by
  simp only [inventory, List.map_map]
  have : (EntryOcc.restore ∘ inventoryEntry) = Prod.snd := funext restore_entry
  rw [this]
  exact indexed_snd 0 m.entries

theorem set_requests {j k v s r} (eq : setEntry j k v s = .requests r) :
    ∃ xs, r.elems = elemsOf r.list j xs := by
  obtain ⟨kd, vs⟩ := v
  cases h : requestList k <;> cases kd <;> simp [setEntry, h] at eq <;>
    first
    | (split at eq <;> cases eq)
    | (cases eq; exact ⟨_, rfl⟩)

/-- Each request entry numbers its elements `0, 1, ...` and carries its own list tag. -/
theorem requests_exact {depth items m r} (h : EntryOcc.requests r ∈ (inventory depth items m).entries) :
    r.elems.map (·.index) = List.range r.elems.length ∧ ∀ o ∈ r.elems, o.list = r.list := by
  simp only [inventory, List.mem_map] at h
  obtain ⟨⟨j, e⟩, _, eq⟩ := h
  cases e with
  | set k v s =>
    obtain ⟨xs, hx⟩ := set_requests eq
    rw [hx, elemsOf_index]
    refine ⟨by simp [elemsOf, indexed_length], ?_⟩
    intro o m
    simp only [elemsOf, List.mem_map] at m
    obtain ⟨_, _, rfl⟩ := m
    rfl
  | _ => cases eq

/-- A drop-one control: removing any one element from a request entry breaks exact
retention, so a dropped duplicate cannot pass reconciliation. -/
def dropElem (r : RequestEntry) (i : Nat) : RequestEntry := { r with elems := r.elems.eraseIdx i }

theorem drop_breaks {r : RequestEntry} {vs : Span} {i : Nat} (hs : r.shape = .seq vs)
    (hi : i < r.elems.length) : (EntryOcc.requests (dropElem r i)).restore ≠ (EntryOcc.requests r).restore := by
  intro h
  simp only [EntryOcc.restore, dropElem, hs] at h
  have := congrArg (fun
    | ModelEntry.set _ (.mk (.seq xs) _) _ => xs.length
    | _ => 0) h
  simp [List.length_eraseIdx, hi] at this
  omega

end Scope
