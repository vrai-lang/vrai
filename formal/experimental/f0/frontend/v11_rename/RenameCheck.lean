import RenameRecursion
import RenameSequence
import RenameEnabled
import RenameSubset
import RenameInvariant
import RenameMap
import RenameTable
import RenameGuard

/-!
# Proof search from the program

The result at each node carries its proof. A literal's shape was erased by
lowering. Try invariant readings, including set domains and shapes present
in the state. A successful derivation of the whole action must return the
source's exact state shape. No guessed shape is trusted.
-/

namespace F0.V11.Rename

structure Derivation (P : Prop) : Type where
  down : P

abbrev Proof (P : Prop) := Option (Derivation P)
abbrev Choices (P : Shape → Prop) := List (Subtype P)

/-- Different derivations with the same result shape are interchangeable in
all later rules. Keep one to avoid multiplying the alternatives at calls. -/
def unique {P : Shape → Prop} (xs : Choices P) : Choices P :=
  xs.foldr (fun x rest => if rest.any (fun y => x.val.same y.val) then rest else x :: rest) []

def pick {P : Shape → Prop} (xs : Choices P) (s : Shape) : Proof (P s) :=
  xs.findSome? fun ⟨t, h⟩ =>
    if e : t.same s then some ⟨(same_shape e) ▸ h⟩ else none

def binary {n o s t u} (op : Operator n o [s, s] u) : Choices (Operator n o [s, t]) :=
  if e : s.same t then [⟨u, by cases same_shape e; exact op⟩] else []

def special (n : Nat) : (o : Op) → (ss : List Shape) → Choices (Operator n o ss)
  | .eq, [_, _] => binary equality.1
  | .ne, [_, _] => binary equality.2
  | .proj j, [.con [row]] => match e : nth row j with
    | some s => [⟨s, field e⟩]
    | none => []
  | .len, [.seq _] => [⟨.plain, seqSize⟩]
  | .at, [.seq s, .plain] => [⟨s, atIndex⟩]
  | .slice, [.seq s, .plain, .plain] => [⟨.seq s, seqSlice⟩]
  | .push, [.seq s, t] =>
    if e : s.same t then [⟨.seq s, by cases same_shape e; exact seqPush⟩] else []
  | .concat, [.seq s, .seq t] =>
    if e : s.same t then [⟨.seq s, by cases same_shape e; exact seqConcat⟩] else []
  | .setAt, [.seq s, .plain, t] =>
    if e : s.same t then [⟨.seq s, by cases same_shape e; exact seqUpdate⟩] else []
  | .len, [.set _] => [⟨.plain, size⟩]
  | .isEmpty, [.set _] => [⟨.plain, empty⟩]
  | .mem, [s, .set t] =>
    if e : s.same t then [⟨.plain, by cases same_shape e; exact member⟩] else []
  | .subset, [.set s, .set t] =>
    if e : s.same t then [⟨.plain, by cases same_shape e; exact subset⟩] else []
  | .diff, [.set s, .set t] =>
    if e : s.same t then [⟨.set s, by cases same_shape e; exact difference⟩] else []
  | .union, [.set s, .set t] =>
    if e : s.same t then [⟨.set s, by cases same_shape e; exact union⟩] else []
  | .toSet, [.seq s] => [⟨.set s, asSet⟩]
  | .hasKey, [.map k v, t] =>
    if e : k.same t then [⟨.plain, (same_shape e) ▸ containsKey (s := k)⟩] else []
  | .get, [.map k v, t] =>
    if e : k.same t then [⟨v, (same_shape e) ▸ lookup (s := k)⟩] else []
  | .put, [.map k v, t, u] =>
    if e : k.same t then
      if f : v.same u then [⟨.map k v, by cases same_shape e; cases same_shape f; exact update⟩]
      else []
    else []
  | _, _ => []

def operators (n : Nat) (o : Op) (ss : List Shape) : Choices (Operator n o ss) :=
  if e : ss.all Shape.isPlain then [⟨.plain, ordinary e⟩] else special n o ss

def domains {n p Γ d} (xs : Choices (Expr n p Γ d)) : Choices (Domain n p Γ d) :=
  xs.flatMap fun
    | ⟨.plain, h⟩ => [⟨.plain, plainDomain h⟩]
    | ⟨.seq s, h⟩ => [⟨s, seqDomain h⟩]
    | ⟨.set s, h⟩ => [⟨s, setDomain h⟩]
    | _ => []

abbrev Infer (n : Nat) (p : Prog) := (Γ : List Shape) → (e : Core) → Choices (Expr n p Γ e)

variable {n : Nat} {p : Prog}

def unordered (go : Infer n p) :
    Nat → (Γ : List Shape) → (a : Core) → Choices (Domain n p Γ a)
  | 0, _, _ => []
  | k+1, Γ, .collect d b => (domains (go Γ d)).flatMap fun ⟨s, a⟩ =>
    (unordered go k (s :: Γ) b).map fun ⟨t, x⟩ => ⟨t, collection a x⟩
  | _+1, Γ, .ite c b (.lit (.list [])) => match pick (go Γ c) .plain with
    | none => []
    | some guard => (domains (go Γ b)).map fun ⟨s, x⟩ => ⟨s, filtered guard.down x⟩
  | _+1, Γ, a => domains (go Γ a)

def patternFor (n : Nat) (s : Shape) (pat : Pat) : Option (Subtype (Pattern n s pat)) :=
  match pat with
  | .con j ps =>
    if all : binders ps then
      match s with
      | .plain => some ⟨_, plainPattern all⟩
      | .con rows => match e : nth rows j with
        | some ss => some ⟨ss, rowPattern e all⟩
        | none => none
      | _ => none
    else none
  | _ => none

def matchBranches (go : Infer n p) (Γ : List Shape) (s t : Shape) :
    (arms : Cases) → Proof (Branches n p Γ s arms t)
  | [] => some ⟨noBranches⟩
  | (pat, none, b) :: rest => (patternFor n s pat).bind fun ⟨ss, a⟩ =>
    (pick (go (ss.reverse ++ Γ) b) t).bind fun body =>
      (matchBranches go Γ s t rest).map fun tail => ⟨addBranch a body.down tail.down⟩
  | _ => none

def pinnedChoice (go : Infer n p) (Γ : List Shape) (d : Core) (j tag : Nat) (flip : Bool) :
    Choices (Expr n p Γ (.choose d (pin j tag flip))) :=
  let inputs := domains (go Γ d)
  match e : nth Γ j with
  | some .plain =>
    if (pick inputs .plain).isSome then [⟨.plain, pinned e plainPayload⟩] else []
  | some (.con rows) => match h : nth rows tag with
    | some [t] =>
      if (pick inputs t).isSome then [⟨t, pinned e (recover h)⟩] else []
    | _ => []
  | _ => []

def arguments (go : Infer n p) (Γ : List Shape) :
    (es : List Core) → List (Subtype (Terms n p Γ es))
  | [] => [⟨[], noArgs⟩]
  | e :: es =>
    let rest := arguments go Γ es
    (go Γ e).flatMap fun ⟨s, x⟩ => rest.map fun ⟨ss, xs⟩ => ⟨s :: ss, moreArgs x xs⟩

def constructors {Γ es ss} (choices : List Shape) (j : Nat) (a : Terms n p Γ es ss) : Choices (Expr n p Γ (.con j es)) :=
  let rows := List.replicate j [] ++ [ss]
  have index : ∀ i, nth (List.replicate i [] ++ [ss]) i = some ss := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ, List.cons_append]; exact ih
  let other : Choices (Expr n p Γ (.con j es)) := choices.filterMap fun
    | .con rs => match h : nth rs j with
      | some ts =>
        if e : sameArgs ts ss then some ⟨.con rs, record a (h.trans (congrArg some (same_args e)))⟩
        else none
      | none => none
    | _ => none
  let made := if other.isEmpty then [⟨.con rows, record a (index j)⟩] else other
  if h : ss.all Shape.isPlain then ⟨.plain, ordinaryRecord a h⟩ :: made else made

def every {α : Type} {P : α → Prop} (f : (x : α) → Proof (P x)) :
    (xs : List α) → Proof (∀ x ∈ xs, P x)
  | [] => some ⟨by simp⟩
  | x :: xs => (f x).bind fun h =>
    (every f xs).map fun t => ⟨List.forall_mem_cons.mpr ⟨h.down, t.down⟩⟩

def checkRows {t : Shape} (action : (Γ : List Shape) → (b : Act) → Proof (Action n p Γ b t))
    (Γ : List Shape) (s : Shape) : (rows : Rows) → Proof (Arms n p Γ s rows t)
  | [] => some ⟨noArms⟩
  | (pat, none, b) :: rest => (patternFor n s pat).bind fun ⟨ss, a⟩ =>
    (action (ss.reverse ++ Γ) b).bind fun body =>
      (checkRows action Γ s rest).map fun tail => ⟨addArm a body.down tail.down⟩
  | _ => none

def checkAction (go : Infer n p) (s : Shape) :
    Nat → (Γ : List Shape) → (a : Act) → Proof (Action n p Γ a s)
  | 0, _, _ => none
  | _+1, Γ, .ret e => (pick (go Γ e) s).map fun x => ⟨ret x.down⟩
  | k+1, Γ, .require c a => (pick (go Γ c) .plain).bind fun guard =>
    (checkAction go s k Γ a).map fun body => ⟨requireGuard guard.down body.down⟩
  | k+1, Γ, .ite c a b => (pick (go Γ c) .plain).bind fun guard =>
    (checkAction go s k Γ a).bind fun yes =>
      (checkAction go s k Γ b).map fun no =>
        ⟨conditionalAction guard.down yes.down no.down⟩
  | k+1, Γ, .let_ c a => (go Γ c).findSome? fun ⟨t, x⟩ => do
    let body ← checkAction go s k (t :: Γ) a
    return ⟨letAction x body.down⟩
  | k+1, Γ, .any c a => (domains (go Γ c)).findSome? fun ⟨t, d⟩ => do
    let body ← checkAction go s k (t :: Γ) a
    return ⟨anyOf d body.down⟩
  | k+1, Γ, .match_ part e rows => (go Γ e).findSome? fun ⟨t, x⟩ =>
    (checkRows (checkAction go s k) Γ t rows).map fun arms => ⟨matchAction (part := part) x arms.down⟩
  | k+1, Γ, .arms as =>
    (every (P := fun a => Action n p Γ a s) (checkAction go s k Γ) as).map fun all =>
      ⟨alternatives all.down⟩
  | k+1, Γ, .call j es => match h : nth p.acts j with
    | none => none
    | some b => (arguments go Γ es).findSome? fun ⟨ss, a⟩ => do
      let body ← checkAction go s k ss.reverse b
      return ⟨callAction a h body.down⟩
  | _, _, _ => none

/-- The syntactic call test only selects a rule. The proof of a self-call
still checks the actual callee and the complete vector of argument shapes. -/
def callsSelf (j : Nat) (e : Core) : Bool := (coreCalls depth e).contains (false, j)

def selfCalls (go : Infer n p) (r : Signature) (j : Nat) (e : nth p.funcs j = some r.body)
    (Γ : List Shape) (es : List Core) : Choices (Under n p r Γ (.call j es)) :=
  (arguments go Γ es).filterMap fun ⟨ss, a⟩ =>
    if args : sameArgs ss r.args then
      some ⟨r.result, recur ((same_args args) ▸ a) e⟩
    else none

def iterations (go : Infer n p) (r : Signature) (j : Nat) (e : nth p.funcs j = some r.body) :
    Nat → (Γ : List Shape) → (d : Core) → Choices (Iter n p r Γ d)
  | 0, _, _ => []
  | k+1, Γ, .collect d b =>
    (iterations go r j e k Γ d).flatMap fun ⟨s, a⟩ =>
      (iterations go r j e k (s :: Γ) b).map fun ⟨t, y⟩ => ⟨t, underCollect a y⟩
  | _+1, Γ, .call l es =>
    if same : j = l then
      (selfCalls go r l (same ▸ e) Γ es).filterMap fun
        | ⟨.set s, x⟩ => some ⟨s, iterateSet x⟩
        | _ => none
    else (domains (go Γ (.call l es))).map fun ⟨s, x⟩ => ⟨s, fixedDomain x⟩
  | _+1, Γ, d =>
    if callsSelf j d then [] else
    (domains (go Γ d)).map fun ⟨s, x⟩ => ⟨s, fixedDomain x⟩

def under (go : Infer n p) (r : Signature) (j : Nat) (e : nth p.funcs j = some r.body) :
    Nat → (Γ : List Shape) → (d : Core) → Choices (Under n p r Γ d)
  | 0, _, _ => []
  | k+1, Γ, .store ty a =>
    (under go r j e k Γ a).map fun ⟨s, x⟩ => ⟨s, underStore (ty := ty) x⟩
  | k+1, Γ, .ite c a b => match pick (go Γ c) .plain with
    | none => []
    | some x => (under go r j e k Γ a).filterMap fun ⟨s, y⟩ => do
      let z ← pick (under go r j e k Γ b) s
      return ⟨s, underCond x.down y z.down⟩
  | k+1, Γ, .op .toSet [.collect d b] =>
    (iterations go r j e k Γ (.collect d b)).map fun ⟨s, a⟩ => ⟨.set s, underSet a⟩
  | _+1, Γ, .call l es =>
    if same : j = l then selfCalls go r l (same ▸ e) Γ es
    else (go Γ (.call l es)).map fun ⟨s, x⟩ => ⟨s, fixedExpr x⟩
  | _+1, Γ, a =>
    if callsSelf j a then [] else
    (go Γ a).map fun ⟨s, x⟩ => ⟨s, fixedExpr x⟩

/-- Recursion can return a set of values with the shape of a state field,
including a set literal in the base case. Check each candidate on the
actual literal or the entire body. -/
def candidates (choices : List Shape) : List Shape :=
  choices ++ choices.map Shape.set

def functionBody (go : Infer n p) (choices : List Shape) (k j : Nat) {b}
    (e : nth p.funcs j = some b) (ss : List Shape) : Choices (Expr n p ss.reverse b) :=
  if !callsSelf j b then go ss.reverse b else
    (candidates choices).filterMap fun t =>
      let r : Signature := ⟨ss, b, t⟩
      (pick (under go r j e k ss.reverse b) t).map fun h => ⟨t, recursive (r := r) h.down⟩

/-- Extra sets are needed for recursive results. A program with no
direct self-call need not branch over those shapes at every literal. -/
def literals (choices : List Shape) (p : Prog) : List Shape :=
  if p.funcs.zipIdx.any (fun (body, j) => callsSelf j body) then candidates choices else choices

def infer (choices : List Shape) (n : Nat) (p : Prog) : Nat → Infer n p
  | 0 => fun _ _ => []
  | k+1 => fun Γ e =>
    let go := infer choices n p k
    unique <| match e with
    | .lit x => (literals choices p).filterMap fun s =>
      if s.isPlain then some ⟨.plain, literalPlain⟩ else
      if f : fixed n s x then some ⟨s, literal f⟩ else none
    | .var j => match h : nth Γ j with
      | some s => [⟨s, localVar h⟩]
      | none => []
    | .op .toMap [.collect d b] =>
      (unordered go k Γ (.collect d b)).flatMap fun
        | ⟨.con [[.plain, .plain]], a⟩ =>
          [⟨.plain, plainTable (builtMap a)⟩, ⟨.map .plain .plain, builtMap a⟩]
        | ⟨.con [[k, v]], a⟩ => [⟨.map k v, builtMap a⟩]
        | _ => []
    | .op .toSet [.collect d b] =>
      (unordered go k Γ (.collect d b)).flatMap fun
        | ⟨.plain, a⟩ => [⟨.plain, plainSet (builtSet a)⟩, ⟨.set .plain, builtSet a⟩]
        | ⟨s, a⟩ => [⟨.set s, builtSet a⟩]
    | .op o es => (arguments go Γ es).flatMap fun ⟨ss, a⟩ =>
      (operators n o ss).map fun ⟨s, r⟩ => ⟨s, op a r⟩
    | .con j es => (arguments go Γ es).flatMap fun ⟨_, a⟩ => constructors choices j a
    | .list es => (arguments go Γ es).flatMap fun ⟨ss, a⟩ =>
      if e : ss.all Shape.isPlain then [⟨.plain, ordinaryList a e⟩] else
      match ss.head? with
      | none => []
      | some s => if h : ss.all (Shape.same s) then [⟨.seq s, sequence a h⟩] else []
    | .store _ a => (go Γ a).map fun ⟨s, x⟩ => ⟨s, store x⟩
    | .let_ a b => (go Γ a).flatMap fun ⟨s, x⟩ =>
      (go (s :: Γ) b).map fun ⟨t, y⟩ => ⟨t, letExpr x y⟩
    | .ite c a b => match pick (go Γ c) .plain with
      | none => []
      | some x => (go Γ a).filterMap fun ⟨s, y⟩ => do
        let z ← pick (go Γ b) s
        return ⟨s, cond x.down y z.down⟩
    | .choose d (.op .eq [.var (j+1), .con tag [.var 0]]) => pinnedChoice go Γ d j tag false
    | .choose d (.op .eq [.con tag [.var 0], .var (j+1)]) => pinnedChoice go Γ d j tag true
    | .match_ a arms => (go Γ a).flatMap fun ⟨s, arg⟩ =>
      choices.filterMap fun t =>
        (matchBranches go Γ s t arms).map fun body => ⟨t, matchExpr arg body.down⟩
    | .call j es => match h : nth p.funcs j with
      | none => []
      | some _ => (arguments go Γ es).flatMap fun ⟨ss, a⟩ =>
        (functionBody go choices k j h ss).map fun ⟨s, r⟩ => ⟨s, call a h r⟩
    | .enabled a => choices.filterMap fun s =>
        (checkAction go s k Γ a).map fun rule => ⟨.plain, enabled rule.down⟩
    | .all d b => (domains (go Γ d)).filterMap fun ⟨s, a⟩ => do
      let y ← pick (go (s :: Γ) b) .plain
      return ⟨.plain, (quantifier a y.down).1⟩
    | .exists_ d b => (domains (go Γ d)).filterMap fun ⟨s, a⟩ => do
      let y ← pick (go (s :: Γ) b) .plain
      return ⟨.plain, (quantifier a y.down).2⟩
    | _ => []

end F0.V11.Rename
