import B1Scope

/- Source syntax only. This pass charges written and expanded occurrences.
   Sorting, resolution and binding come from the existing lexical pass. -/
namespace B1.V1
open Surface

structure Size where
  height : Nat
  action : Nat
  expanded : Nat
  nodes : Nat
  deriving DecidableEq, Repr

def maxOf (xs : List Size) (f : Size → Nat) : Nat := (xs.map f).foldr max 0

def node (xs : List Size) (action : Bool := false) : Size :=
  ⟨1 + maxOf xs Size.height, action.toNat + maxOf xs Size.action,
   1 + maxOf xs Size.expanded, 1 + (xs.map Size.nodes).sum⟩

def leaf := node []

-- Each use pays for the actuals, a designator and the whole body. Body
-- size never contributes to written height. The table stores sizes only.
def callSize (callee : Size) (args : List Size) : Size :=
  let here := node (leaf :: args)
  {here with expanded := max here.expanded (callee.expanded + 1),
             nodes := here.nodes + callee.nodes}

abbrev Table := List (String × Size)

def op : BinaryOp → Bool
  | .add | .sub | .eq | .ne | .lt => true
  | _ => false

def width : TypeExpr → Option Nat
  | .mk (.range (.mk (.int a) _) (.mk (.int b) _) true) _ =>
    if 0 ≤ a ∧ a ≤ b ∧ b ≤ 9223372036854775807 then some ((b-a).toNat + 1) else none
  | ty => if (Lex.scalar ty).isSome then some 0 else none

abbrev Visit := Bool → Bool → Expr → Option Size

def block (visit : Visit) (act flat outer : Bool) : Block → Option Size
  | .mk ss tail _ => do
    guard (flat || ss.isEmpty)
    let children ← ss.mapM fun
      | .let_ _ none e _ => do return node [← visit false flat e]
      | .require e _ => do guard act; return node [← visit false flat e]
      | _ => none
    return node (children ++ [← visit act flat tail]) (act && !outer)

-- flat is permission to start one pure conditional. Its guard and arms
-- consume that permission. Only the parser's statement-free else block
-- wraps the second arm. No unary arithmetic rule, even on a literal.
def measure (table : Table) : Nat → Visit
  | 0, _, _, _ => none
  | n+1, act, flat, e => do
    let visit := measure table n
    let scalar := visit false flat
    match act,e with
    | _, .mk (.block b) _ => block visit act flat false b
    | true, .mk (.any [] (.arms xs)) _ => do
      guard (!xs.isEmpty)
      return node (← xs.mapM (visit true flat)) true
    | true, .mk (.struct _ [] fs base) _ => do
      let fields ← fs.mapM fun
        | (_,none) => some (node [leaf])
        | (_,some rhs) => do return node [← scalar rhs]
      return node (fields ++ base.toList.map (fun _ => leaf)) true
    | false, .mk (.int z) _ => if Lex.fits z then some leaf else none
    | false, .mk (.bool _) _ | false, .mk (.path ⟨[_],_⟩) _ => some leaf
    | false, .mk (.field (.mk .selfValue _) _) _ => some (node [leaf])
    | false, .mk (.unary .not a) _ => do return node [← scalar a]
    | false, .mk (.binary o a b) _ => do
      guard (op o)
      return node [← scalar a,← scalar b]
    | false, .mk (.if_ c (.mk [] a _) (some (.mk (.block (.mk [] b _)) _))) _ => do
      guard flat
      let part := visit false false
      return node [← part c,node [← part a],node [← part b]]
    | false, .mk (.call (.mk (.path ⟨[f],_⟩) _) args) _ => do
      let body ← table.lookup f.text
      let actuals ← args.mapM fun | .mk none a => scalar a | _ => none
      return callSize body actuals
    | _, _ => none

def globals (items : List Item) : List FnItem :=
  items.filterMap fun | .fn f => some f | _ => none

-- Schedule only the lexical traversal. Never reorder the graph, layout,
-- model entries or the header used for the semantic crossing.
def schedule (h : Header) : Header :=
  {h with items := (globals h.items).map Item.fn ++
    h.items.filter (fun | .fn _ => false | _ => true)}

def bodySize (t : Table) (f : FnItem) :=
  block (measure t 241) (f.kind == .action) true true f.body

def chargeHelpers : List FnItem → Table → Option Table
  | [], t => some t
  | f :: fs, t => do
    let s ← bodySize t f
    chargeHelpers fs ((f.name.text,s) :: t)

structure Cost where
  layout : Nat
  ranges : Nat
  height : Nat
  actions : Nat
  evaluation : Nat
  nodes : Nat
  deriving Repr, DecidableEq

def total (fields ranges : Nat) (roots : List Size) : Cost :=
  -- Model entries have height at most two. Admitted range endpoints are leaves.
  ⟨fields + 2,ranges,max 2 (maxOf roots Size.height),maxOf roots Size.action,
    2 * maxOf roots Size.expanded + 12,(roots.map Size.nodes).sum⟩

def costs (h : Header) : Option Cost := do
  let widths ← h.state.fields.mapM fun f => width f.ty
  let t ← chargeHelpers (globals h.items) []
  let methods ← h.methods.mapM (bodySize t)
  return total widths.length widths.sum (t.map Prod.snd ++ methods)

-- Independent language ceilings. No installed envelope is selected here.
def limits : Cost := ⟨1000,4096,240,128,512,65536⟩

def Within (s : Cost) : Prop :=
  s.layout ≤ limits.layout ∧ s.ranges ≤ limits.ranges ∧ s.height ≤ limits.height ∧
  s.actions ≤ limits.actions ∧ s.evaluation ≤ limits.evaluation ∧ s.nodes ≤ limits.nodes

def within (s : Cost) : Bool :=
  decide (s.layout ≤ limits.layout) && decide (s.ranges ≤ limits.ranges) &&
  decide (s.height ≤ limits.height) && decide (s.actions ≤ limits.actions) &&
  decide (s.evaluation ≤ limits.evaluation) && decide (s.nodes ≤ limits.nodes)

theorem within_iff {s} : within s = true ↔ Within s := by
  simp only [within,Within,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

end B1.V1
