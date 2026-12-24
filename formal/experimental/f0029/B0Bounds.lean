import B0Origin

/-! Frozen source costs. These count recursive edges, not nodes visited in
    total. No cost is inferred from the success of a consumer. -/
namespace F0029.B0
open Surface

/-- The optional finite packet bound does not limit language elaboration. -/
structure Limits where
  layout : Nat := 1000
  resolver : Nat := 256
  block : Nat := 128
  inspection : Nat := 256
  evaluation : Nat := 512
  translation : Nat := 1000
  typeCheck : Nat := 400
  packet : Option Nat := none

def language : Limits := {}
def installed : Limits := {packet := some 127}

def Limits.cap (l : Limits) : Budget → Option Nat
  | .layout => some l.layout
  | .resolver => some l.resolver
  | .block => some l.block
  | .inspection => some l.inspection
  | .evaluation => some l.evaluation
  | .translation => some l.translation
  | .typeCheck => some l.typeCheck
  | .packet => l.packet

/-- The resolver handles self.field in one visit. The source AST and
    execution also have to visit the receiver. -/
def Term.depth (readCost : Nat) : Term n → Nat
  | .lit _ => 1
  | .read _ => readCost
  | .neg x => x.depth readCost + 1
  | .conj x y => max (x.depth readCost) (y.depth readCost) + 1

/-- Budget at the entry to tr. Charge both calls for a negation, and
    trBinary and trAt as well as tr for each conjunction. -/
def Term.cost : Term n → Nat
  | .lit _ => 1
  | .read _ => 3
  | .neg x => x.cost + 2
  | .conj x y => max x.cost y.cost + 3

structure Charge where
  resource : Budget
  amount : Nat
  site : Span

/-- Both record actions start at trBlockA and predicates at trBlockAt.
    The record path additionally traverses the struct, trFields, trDest
    and trAt. The source evaluator enters run twice before eval on a record. -/
def charges (action : Bool) (s : Span) (x : Term n) : List Charge :=
  let sourceDepth := x.depth 2 + (if action then 2 else 1)
  [⟨.resolver, x.depth 1, s⟩,
   ⟨.inspection, sourceDepth, s⟩,
   ⟨.evaluation, sourceDepth + (if action then 1 else 0), s⟩,
   ⟨.translation, x.cost + (if action then 6 else 2), s⟩,
   ⟨.packet, sourceDepth, s⟩]

/-- A single literal accounts for all initializer values. Sibling
    assignments and methods have fresh budgets. Include unrequested bodies.
    Depth two covers the request sequence and its individual paths. -/
def costs (q : Reading) : List Charge :=
  let p := q.program
  let st := q.source.record.span
  [⟨.layout, p.fields.length + 2, st⟩, ⟨.typeCheck, 2, st⟩,
   ⟨.block, 1, q.source.initial.path⟩, ⟨.packet, 2, q.source.model.span⟩] ++
    charges true q.source.initial.path (Term.lit (n := 0) false) ++
    (List.finRange p.fields.length).flatMap (fun i =>
      charges true (p.fields.get i).span (p.next i)) ++
    p.predicates.flatMap (fun f => charges false f.decl.site f.body)

def Fits (l : Limits) (c : Charge) : Prop :=
  ∀ n, l.cap c.resource = some n → c.amount ≤ n

def Within (l : Limits) (q : Reading) : Prop :=
  ∀ c ∈ costs q, Fits l c

def enforce (l : Limits) : List Charge → Rules Unit
  | [] => .done ()
  | c :: cs =>
    match l.cap c.resource with
    | none => enforce l cs
    | some n =>
      .check ⟨decide (c.amount ≤ n),⟨.limit c.resource c.amount n,some c.site⟩⟩ (enforce l cs)

theorem enforce_iff {l : Limits} {cs} :
    (enforce l cs).Yields () ↔ ∀ c ∈ cs, Fits l c := by
  induction cs with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => .done⟩
  | cons c cs ih =>
    rw [List.forall_mem_cons, enforce]
    cases e : l.cap c.resource with
    | none => simp [Fits,e,ih]
    | some n =>
      rw [← ih]
      simp only [Fits, e, Option.some.injEq, forall_eq']
      constructor
      · intro h
        cases h with
        | check pass rest => exact ⟨of_decide_eq_true pass,rest⟩
      · rintro ⟨h,rest⟩
        exact .check (decide_eq_true h) rest

/-- A tight bound is inclusive. The very next charge returns its own
    category, requested amount, available fuel and original site. -/
theorem boundary {l : Limits} {b : Budget} {n} (cap : l.cap b = some n) (s : Span) :
    (enforce l [⟨b,n,s⟩]).run = .ok () ∧
    (enforce l [⟨b,n+1,s⟩]).run = .excluded ⟨.limit b (n+1) n,some s⟩ := by
  simp [enforce,cap,Rules.run]

theorem installed_language {q} (h : Within installed q) : Within language q := by
  intro c mem n cap
  apply h c mem n
  cases e : c.resource <;> simp_all [Limits.cap,installed,language]

end F0029.B0
