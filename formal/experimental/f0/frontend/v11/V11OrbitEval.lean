import V11OrbitLaws

/-!
# An evaluator that every renaming respects

`V11Core.eval` walks a set in the order of its atoms, so a quantifier can meet a fault first, or
`choose` can take one of several matches, only because of how the atoms are named. This evaluator
follows the same rules on values that carry their `Shape`, and gives an answer only where the names
make no difference, as the symmetric evaluator of RFD0007 does:

- a quantifier over atoms visits all of them, and has no answer if some decide it and others fault;
- `choose` over atoms needs exactly one match;
- a comprehension over atoms must become a set or a table;
- a named atom has no answer where it meets an atom of a variable, unless the type has only one;
- an operator that depends on the order of atoms (`min`, `max`, `subsets`, …) has no answer.

No answer is a gap, and a gap promises nothing. `V11OrbitTransport` proves that every other answer is
the one `eval` gives, at this state and at each renaming of it.
-/

namespace F0.V11
open SourceSem (Res Gap)

/-! ## Shapes -/

def Shape.isPlain : Shape → Bool
  | .plain => true
  | _ => false

mutual
def Shape.same : Shape → Shape → Bool
  | .plain, .plain | .atom, .atom => true
  | .con a, .con b => sameRows a b
  | .seq a, .seq b | .set a, .set b => Shape.same a b
  | .map a b, .map c d => Shape.same a c && Shape.same b d
  | _, _ => false
def sameRows : List (List Shape) → List (List Shape) → Bool
  | [], [] => true
  | a :: as, b :: bs => sameArgs a b && sameRows as bs
  | _, _ => false
def sameArgs : List Shape → List Shape → Bool
  | [], [] => true
  | a :: as, b :: bs => Shape.same a b && sameArgs as bs
  | _, _ => false
end

mutual
/-- A shape that may do for values of both. Whether it does is checked by `castable`. -/
def Shape.merge : Shape → Shape → Shape
  | .plain, t => t
  | .con a, .con b => .con (mergeRows a b)
  | .seq a, .seq b => .seq (Shape.merge a b)
  | .set a, .set b => .set (Shape.merge a b)
  | .map a b, .map c d => .map (Shape.merge a c) (Shape.merge b d)
  | s, _ => s
def mergeRows : List (List Shape) → List (List Shape) → List (List Shape)
  | [], bs => bs
  | a :: as, bs => match bs with
    | [] => a :: as
    | b :: bs => mergeArgs a b :: mergeRows as bs
def mergeArgs : List Shape → List Shape → List Shape
  | [], bs => bs
  | a :: as, bs => match bs with
    | [] => a :: as
    | b :: bs => Shape.merge a b :: mergeArgs as bs
end

def mkSeq (s : Shape) : Shape := if s.isPlain then .plain else .seq s
def mkSet (s : Shape) : Shape := if s.isPlain then .plain else .set s

/-- A value with the places of its atoms. -/
abbrev SV := Shape × V

def SV.ren (f : Nat → Nat) (p : SV) : V := p.1.ren f p.2

/-- The renamings in force. A proof shows that `elems` is `perms size`. -/
structure Group where
  size : Nat
  elems : List (List Nat)

def Group.of (n : Nat) : Group := ⟨n, perms n⟩

/-- The value may be read at the shape `t`: each renaming does the same under both. A named atom may
not be read as an `atom`, but the set of all atoms may be read as a `set atom`. -/
def castable (G : Group) (s t : Shape) (v : V) : Bool :=
  s.same t || G.elems.all fun σ => (s.ren (act σ) v).same (t.ren (act σ) v)

/-- One shape for all the values. -/
def unite (G : Group) (ps : List SV) : Option Shape :=
  let u := ps.foldr (fun p u => p.1.merge u) .plain
  if ps.all fun p => castable G p.1 u p.2 then some u else none

/-! ## Operators -/

/-- Two values at one shape, which both fit. -/
def pairUp (G : Group) (a b : SV) : Res Shape :=
  match unite G [a, b] with
  | some u => if u.fits G.size a.2 && u.fits G.size b.2 then .ok u else bad "shape"
  | none => bad "named atom"

def eqO (G : Group) (neg : Bool) : List SV → Res SV
  | [a, b] => (pairUp G a b).bind fun _ =>
    .ok (.plain, .bool (if neg then !a.2.same b.2 else a.2.same b.2))
  | _ => bad "operand shape"

/-- `k` gets the shape of the elements. -/
def setsO (G : Group) (k : Shape → List V → List V → SV) : List SV → Res SV
  | [(s, .list xs), (t, .list ys)] => (pairUp G (s, .list xs) (t, .list ys)).bind fun
    | .set w => .ok (k w xs ys)
    | _ => bad "set of atoms"
  | _ => bad "operand shape"

/-- The singleton of the element, as a list of the same kind. -/
def single (t s : Shape) : Shape := match t with | .seq _ => .seq s | _ => .set s

def memO (G : Group) : List SV → Res SV
  | [(s, x), (t, .list xs)] => (pairUp G (single t s, .list [x]) (t, .list xs)).bind fun
    | .set _ | .seq _ => .ok (.plain, .bool (mem x xs))
    | _ => bad "membership"
  | _ => bad "operand shape"

def lenO (G : Group) : List SV → Res SV
  | [(.seq _, .list xs)] => .ok (.plain, .int (Int.ofNat xs.length))
  | [(.set w, .list xs)] =>
    if (Shape.set w).fits G.size (.list xs) then .ok (.plain, .int (Int.ofNat xs.length)) else bad "shape"
  | [(.map k v, .list xs)] =>
    if (Shape.map k v).fits G.size (.list xs) then .ok (.plain, .int (Int.ofNat xs.length)) else bad "shape"
  | _ => bad "operand shape"

def isEmptyO : List SV → Res SV
  | [(.seq _, .list xs)] | [(.set _, .list xs)] | [(.map _ _, .list xs)] => .ok (.plain, .bool xs.isEmpty)
  | _ => bad "operand shape"

def concatO (G : Group) : List SV → Res SV
  | [(s, .list xs), (t, .list ys)] => match unite G [(s, .list xs), (t, .list ys)] with
    | some (.seq w) => .ok (.seq w, .list (xs ++ ys))
    | _ => bad "sequence of atoms"
  | _ => bad "operand shape"

def pushO (G : Group) : List SV → Res SV
  | [(s, .list xs), (t, x)] => match unite G [(s, .list xs), (.seq t, .list [x])] with
    | some (.seq w) => .ok (.seq w, .list (xs ++ [x]))
    | _ => bad "sequence of atoms"
  | _ => bad "operand shape"

def orFaultO (s : Shape) : Option V → Res SV
  | some v => .ok (s, v)
  | none => .fault

def headO : List SV → Res SV
  | [(.seq w, .list xs)] => orFaultO w xs.head?
  | _ => bad "order of atoms"

def tailO : List SV → Res SV
  | [(.seq _, .list [])] => .fault
  | [(.seq w, .list (_ :: xs))] => .ok (.seq w, .list xs)
  | _ => bad "order of atoms"

def atO : List SV → Res SV
  | [(.seq w, .list xs), (_, .int i)] => if isNeg i then .fault else orFaultO w (nth xs i.toNat)
  | _ => bad "order of atoms"

/-- A table and a key at one shape: the shapes of its keys and values, and its entries. -/
def tableO (G : Group) (m key : SV) (w : Shape) : Res (Shape × Shape × List V) :=
  match m.1.merge (.map key.1 w), m.2 with
  | .map k v, .list ps =>
    if castable G m.1 (.map k v) m.2 && (castable G key.1 k key.2 &&
      ((Shape.map k v).fits G.size m.2 && k.fits G.size key.2)) then .ok (k, v, ps)
    else bad "table of atoms"
  | _, _ => bad "table of atoms"

def getO (G : Group) : List SV → Res SV
  | [m, key] => (tableO G m key .plain).bind fun (_, v, ps) => orFaultO v (find key.2 ps)
  | _ => bad "operand shape"

def hasKeyO (G : Group) : List SV → Res SV
  | [m, key] => (tableO G m key .plain).bind fun (_, _, ps) =>
    .ok (.plain, .bool (find key.2 ps).isSome)
  | _ => bad "operand shape"

def removeO (G : Group) : List SV → Res SV
  | [m, key] => (tableO G m key .plain).bind fun (k, v, ps) =>
    .ok (.map k v, .list (without ps key.2))
  | _ => bad "operand shape"

def putO (G : Group) : List SV → Res SV
  | [m, key, x] => (tableO G m key x.1).bind fun (k, v, ps) =>
    if castable G x.1 v x.2 && v.fits G.size x.2 then .ok (.map k v, .list (put key.2 x.2 ps))
    else bad "table of atoms"
  | _ => bad "operand shape"

def keysO (G : Group) : List SV → Res SV
  | [(.map k v, .list ps)] =>
    if (Shape.map k v).fits G.size (.list ps) then .ok (.set k, .list (keysOf ps)) else bad "shape"
  | _ => bad "operand shape"

/-- The arguments with their shapes. -/
def shaped : List Shape → List V → List SV
  | s :: ss, v :: vs => (s, v) :: shaped ss vs
  | _, vs => vs.map (.plain, ·)

def rowOf : List (List Shape) → Nat → List Shape
  | [], _ => []
  | r :: rs, i => match i with | 0 => r | j + 1 => rowOf rs j

def projO (i : Nat) : List SV → Res SV
  | [(.con rows, .con t vs)] => match nth (shaped (rowOf rows t) vs) i with
    | some p => .ok p
    | none => bad "field"
  | _ => bad "operand shape"

/-- Operators on values with atoms. -/
def applyShaped (G : Group) : Op → List SV → Res SV
  | .eq => eqO G false
  | .ne => eqO G true
  | .union => setsO G fun w xs ys => (.set w, .list (toSet (xs ++ ys)))
  | .inter => setsO G fun w xs ys => (.set w, .list (xs.filter (mem · ys)))
  | .diff => setsO G fun w xs ys => (.set w, .list (xs.filter fun x => !mem x ys))
  | .subset => setsO G fun _ xs ys => (.plain, .bool (xs.all (mem · ys)))
  | .mem => memO G
  | .len => lenO G
  | .isEmpty => isEmptyO
  | .concat => concatO G
  | .push => pushO G
  | .head => headO
  | .tail => tailO
  | .at => atO
  | .get => getO G
  | .hasKey => hasKeyO G
  | .remove => removeO G
  | .put => putO G
  | .keys => keysO G
  | .proj i => projO i
  | _ => fun _ => bad "operator on atoms"

def plains : List SV → Bool
  | [] => true
  | p :: ps => p.1.isPlain && plains ps

/-- Without atoms an operator is the ordinary one. -/
def applyO (G : Group) (o : Op) (ps : List SV) : Res SV :=
  if plains ps then (apply o (ps.map (·.2))).bind fun v => .ok (.plain, v) else applyShaped G o ps

/-- The other constructors of the type do not matter to this value. -/
def conO (i : Nat) (ps : List SV) : SV :=
  (if plains ps then .plain else .con (List.replicate i [] ++ [ps.map (·.1)]), .con i (ps.map (·.2)))

def listO (G : Group) (ps : List SV) : Res SV :=
  match unite G ps with
  | some u => .ok (mkSeq u, .list (ps.map (·.2)))
  | none => bad "named atom"

/-! ## Patterns -/

def fieldsO (f : Pat → SV → List SV → Res (Option (List SV))) :
    List Pat → List SV → List SV → Res (Option (List SV))
  | [], [], env => .ok (some env)
  | p :: ps, v :: vs, env => (f p v env).bind fun
    | some env => fieldsO f ps vs env
    | none => .ok none
  | _, _, _ => .ok none

def someO (f : Pat → Res (Option (List SV))) : List Pat → Res (Option (List SV))
  | [] => .ok none
  | p :: ps => (f p).bind fun
    | some env => .ok (some env)
    | none => someO f ps

/-- A pattern that names an atom has no answer. -/
def matchO (G : Group) : Nat → Pat → SV → List SV → Res (Option (List SV))
  | 0, _, _, _ => .gap .fuel
  | n + 1, p, v, env => match p with
    | .wild => .ok (some env)
    | .bind => .ok (some (v :: env))
    | .lit w => (eqO G false [(.plain, w), v]).bind fun
      | (_, .bool true) => .ok (some env)
      | _ => .ok none
    | .con i ps => match v with
      | (.plain, .con j vs) =>
        if Nat.beq i j then fieldsO (matchO G n) ps (vs.map (.plain, ·)) env else .ok none
      | (.con rows, .con j vs) =>
        if Nat.beq i j then fieldsO (matchO G n) ps (shaped (rowOf rows j) vs) env else .ok none
      | _ => bad "pattern on an atom"
    | .or ps => someO (fun p => matchO G n p v env) ps

/-! ## Domains -/

/-- What a binder ranges over. The elements of a `free` domain come in no order. -/
structure Dom where
  free : Bool
  items : List SV

def atomsOf (n : Nat) : List V := (List.range n).map fun i => .con i []

/-- The ways to read a domain. The atoms themselves are a literal in `Core`, which does not say that
they are atoms. A plain enumeration can have the same values, so both readings are tried. -/
def domsO (G : Group) : SV → List Dom
  | (.plain, .list xs) =>
    let plain := ⟨false, xs.map (.plain, ·)⟩
    if (V.list xs).same (.list (atomsOf G.size)) then [⟨true, xs.map (.atom, ·)⟩, plain] else [plain]
  | (.seq w, .list xs) => [⟨false, xs.map (w, ·)⟩]
  | (.set w, .list xs) =>
    if (Shape.set w).fits G.size (.list xs) then [⟨true, xs.map (w, ·)⟩] else []
  | _ => []

/-- The first reading with an answer. Every answer is right, so it does not matter which. Without one,
the reason is that of the first reading. -/
def attempt {α} (k : Dom → Res α) : List Dom → Res α
  | [] => bad "domain"
  | d :: ds => match k d with
    | .gap g => match attempt k ds with
      | .gap _ => .gap g
      | r => r
    | r => r

/-- The answer of a condition at each element, `none` for a fault. -/
def asksO (f : SV → Res SV) : List SV → Res (List (SV × Option Bool))
  | [] => .ok []
  | p :: ps => match f p with
    | .ok (_, .bool b) => (asksO f ps).bind fun rs => .ok ((p, some b) :: rs)
    | .ok _ => bad "condition"
    | .fault => (asksO f ps).bind fun rs => .ok ((p, none) :: rs)
    | .gap g => .gap g

def says (b : Bool) : SV × Option Bool → Bool
  | (_, some c) => b == c
  | (_, none) => false

def fails : SV × Option Bool → Bool
  | (_, none) => true
  | _ => false

def quantO (all : Bool) (f : SV → Res SV) (d : Dom) : Res SV :=
  if d.free then (asksO f d.items).bind fun rs =>
    if rs.all (says all) then .ok (.plain, .bool all)
    else if !rs.any fails then .ok (.plain, .bool !all)
    else if !rs.any (says !all) then .fault
    else bad "a fault that depends on the order of atoms"
  else go d.items
where
  go : List SV → Res SV
    | [] => .ok (.plain, .bool all)
    | p :: ps => match f p with
      | .ok (_, .bool b) => if b == all then go ps else .ok (.plain, .bool b)
      | .ok _ => bad "quantifier body"
      | .fault => .fault
      | .gap g => .gap g

def firstO (f : SV → Res SV) (d : Dom) : Res SV :=
  if d.free then (asksO f d.items).bind fun rs => match rs.filter (says true) with
    | [] => .fault
    | [(p, _)] => if rs.any fails then bad "a fault that depends on the order of atoms" else .ok p
    | _ => bad "choose has several matches"
  else go d.items
where
  go : List SV → Res SV
    | [] => .fault
    | p :: ps => match f p with
      | .ok (_, .bool true) => .ok p
      | .ok (_, .bool false) => go ps
      | .ok _ => bad "choose body"
      | .fault => .fault
      | .gap g => .gap g

/-! ## Lists whose order is free -/

/-- Some values with the shape of each. Whoever takes a `Bag` may not use the order. -/
abbrev Bag := Shape × List V

def bagOf (G : Group) : SV → Res Bag
  | (.plain, .list xs) => .ok (.plain, xs)
  | (.seq w, .list xs) => .ok (w, xs)
  | (.set w, .list xs) => if (Shape.set w).fits G.size (.list xs) then .ok (w, xs) else bad "shape"
  | _ => bad "collected value"

/-- The lists that the body gives. -/
def gathered (f : SV → Res SV) : List SV → Res (List SV)
  | [] => .ok []
  | p :: ps => match f p with
    | .ok (s, .list xs) => (gathered f ps).bind fun qs => .ok ((s, .list xs) :: qs)
    | .ok _ => bad "collected value"
    | .fault => .fault
    | .gap g => .gap g

def chain : List V → Option (List V)
  | [] => some []
  | .list xs :: vs => (chain vs).map (xs ++ ·)
  | _ => none

/-- Concatenate lists of one shape. The shape must be `plain` or a sequence, so that a renaming acts
on each element in place. -/
def concatAll (G : Group) (qs : List SV) : Res Bag :=
  match unite G qs, chain (qs.map (·.2)) with
  | some .plain, some xs => .ok (.plain, xs)
  | some (.seq w), some xs => .ok (w, xs)
  | _, _ => bad "collected value"

def gatherO (G : Group) (f : SV → Res SV) (d : Dom) : Res Bag :=
  match gathered f d.items with
  | .ok qs => concatAll G qs
  | .fault => if d.free then bad "a fault that depends on the order of atoms" else .fault
  | .gap g => .gap g

/-! ## Expressions and actions -/

inductive RunO where
  | gap (g : Gap)
  | done (states : List SV) (fault : Bool)

def RunO.join : RunO → RunO → RunO
  | .gap g, _ => .gap g
  | .done _ _, .gap g => .gap g
  | .done a f, .done b f' => .done (a ++ b) (f || f')

def runsO {α} (f : α → RunO) : List α → RunO
  | [] => .done [] false
  | x :: xs => (f x).join (runsO f xs)

def RunO.after {α} (r : Res α) (k : α → RunO) : RunO :=
  match r with
  | .ok v => k v
  | .fault => .done [] true
  | .gap g => .gap g

def attemptR (k : Dom → RunO) : List Dom → RunO
  | [] => .gap (.frame "domain")
  | d :: ds => match k d with
    | .gap g => match attemptR k ds with
      | .gap _ => .gap g
      | r => r
    | r => r

def evalsO (f : Core → Res SV) : List Core → Res (List SV)
  | [] => .ok []
  | e :: es => (f e).bind fun v => (evalsO f es).bind fun vs => .ok (v :: vs)

/-- The value without its shape. -/
def bare_ : Res SV → Res V
  | .ok p => .ok p.2
  | .fault => .fault
  | .gap g => .gap g

def selectO {β} (G : Group) (ev : List SV → Core → Res SV) (v : SV) (env : List SV) :
    List (Pat × Option Core × β) → Res (Option (List SV × β))
  | [] => .ok none
  | (p, g, b) :: rest => (matchO G patDepth p v env).bind fun
    | none => selectO G ev v env rest
    | some env' => match g with
      | none => .ok (some (env', b))
      | some c => onBool (bare_ (ev env' c)) (fun _ => .ok (some (env', b)))
        (fun _ => selectO G ev v env rest) .fault .gap

def frameO : List SV → List SV → List SV
  | [], env => env
  | v :: vs, env => frameO vs (v :: env)

/-- `bag` is `ev` for an operator that does not use the order of a list. -/
structure InterpO where
  ev : List SV → Core → Res SV
  bag : List SV → Core → Res Bag
  rn : List SV → Act → RunO

def isOkO {α} : Res α → Bool | .ok _ => true | _ => false
def isFault {α} : Res α → Bool | .fault => true | _ => false

/-- The `Nat` check must have one answer for all renamings. -/
def storeO (G : Group) (defs : Defs) (t : Ty) (p : SV) : Res SV :=
  if p.1.isPlain then (natural defs typeDepth t p.2).bind fun _ => .ok p else
  let rs := G.elems.map fun σ => natural defs typeDepth t (p.ren (act σ))
  if rs.all isOkO then .ok p else if rs.all isFault then .fault else bad "stored value"

/-- Are these pairs with different keys? -/
def entriesFit (f g : V → Bool) (xs : List V) : Bool :=
  xs.all (entryFits f g) && Nat.beq (toSet (keysOf xs)).length (keysOf xs).length

/-- The entries as a table. A repeated key is a fault of the ordinary evaluator, and no answer here. -/
def entriesO (G : Group) (w : Shape) (xs : List V) : Res SV :=
  match w with
  | .plain => if entriesFit (fun _ => true) (fun _ => true) xs then .ok (.plain, .list (toSet xs))
    else bad "table"
  | .con [[k, v]] => if entriesFit (k.fits G.size) (v.fits G.size) xs then
      .ok (.map k v, .list (toSet xs)) else bad "table"
  | _ => bad "table"

def opO (G : Group) (I : InterpO) (env : List SV) (o : Op) (args : List Core) : Res SV :=
  match o, args with
  | .toSet, [e] => (I.bag env e).bind fun (w, xs) => .ok (mkSet w, .list (toSet xs))
  | .toMap, [e] => (I.bag env e).bind fun (w, xs) => entriesO G w xs
  | o, args => (evalsO (I.ev env) args).bind (applyO G o)

def localO (env : List SV) (i : Nat) : Res SV :=
  match nth env i with | some v => .ok v | none => bad "local"

def callO (p : Prog) (I : InterpO) (env : List SV) (f : Nat) (args : List Core) : Res SV :=
  (evalsO (I.ev env) args).bind fun vs => match nth p.funcs f with
    | some b => I.ev (frameO vs []) b
    | none => bad "function"

def enabledO : RunO → Res SV
  | .done ws false => .ok (.plain, .bool !ws.isEmpty)
  | .done _ true => bad "enabled over a fault"
  | .gap g => .gap g

/-- A comprehension that stays a list may not range over atoms. -/
def orderedOnly (d : Dom) : Bool := !d.free

def evalStepO (G : Group) (p : Prog) (I : InterpO) (env : List SV) : Core → Res SV
  | .lit v => .ok (.plain, v)
  | .var i => localO env i
  | .op o args => opO G I env o args
  | .con i args => (evalsO (I.ev env) args).bind fun vs => .ok (conO i vs)
  | .list args => (evalsO (I.ev env) args).bind (listO G)
  | .ite c t e => onBool (bare_ (I.ev env c)) (fun _ => I.ev env t) (fun _ => I.ev env e) .fault .gap
  | .let_ a b => (I.ev env a).bind fun v => I.ev (v :: env) b
  | .call f args => callO p I env f args
  | .all d b => (I.ev env d).bind fun s => attempt (quantO true fun v => I.ev (v :: env) b) (domsO G s)
  | .exists_ d b =>
    (I.ev env d).bind fun s => attempt (quantO false fun v => I.ev (v :: env) b) (domsO G s)
  | .choose d b => (I.ev env d).bind fun s => attempt (firstO fun v => I.ev (v :: env) b) (domsO G s)
  | .collect d b => (I.ev env d).bind fun s =>
    (attempt (gatherO G fun v => I.ev (v :: env) b) ((domsO G s).filter orderedOnly)).bind fun (w, xs) =>
      .ok (mkSeq w, .list xs)
  | .match_ e arms => (I.ev env e).bind fun v => (selectO G I.ev v env arms).bind fun
    | some (env', b) => I.ev env' b
    | none => bad "match"
  | .store t e => (I.ev env e).bind (storeO G p.defs t)
  | .enabled a => enabledO (I.rn env a)
  | .unused => bad "unused function"

def bagStepO (G : Group) (p : Prog) (I : InterpO) (env : List SV) (e : Core) : Res Bag :=
  match e with
  | .collect d b =>
    (I.ev env d).bind fun s => attempt (gatherO G fun v => I.ev (v :: env) b) (domsO G s)
  | e => (evalStepO G p I env e).bind (bagOf G)

def callR (p : Prog) (I : InterpO) (env : List SV) (f : Nat) (args : List Core) : RunO :=
  .after (evalsO (I.ev env) args) fun vs => match nth p.acts f with
    | some b => I.rn (frameO vs []) b
    | none => .gap (.frame "action")

def bindR (rn : List SV → Act → RunO) (env : List SV) (b : Act) : RunO → RunO
  | .gap g => .gap g
  | .done ws f => .join (.done [] f) (runsO (fun w => rn (w :: env) b) ws)

def runStepO (G : Group) (p : Prog) (I : InterpO) (env : List SV) : Act → RunO
  | .ret e => .after (I.ev env e) fun v => .done [v] false
  | .require c a => onBool (bare_ (I.ev env c)) (fun _ => I.rn env a) (fun _ => .done [] false)
      (.done [] true) .gap
  | .let_ e a => .after (I.ev env e) fun v => I.rn (v :: env) a
  | .ite c t e => onBool (bare_ (I.ev env c)) (fun _ => I.rn env t) (fun _ => I.rn env e)
      (.done [] true) .gap
  | .any d a => .after (I.ev env d) fun s =>
      attemptR (fun d => runsO (fun v => I.rn (v :: env) a) d.items) (domsO G s)
  | .arms as => runsO (I.rn env) as
  | .call f args => callR p I env f args
  | .bind a b => bindR I.rn env b (I.rn env a)
  | .match_ part e arms => .after (I.ev env e) fun v => .after (selectO G I.ev v env arms) fun
    | some (env', b) => I.rn env' b
    | none => if part then .done [] false else .gap (.frame "match")
  | .unused => .gap (.frame "unused action")

def interpO (G : Group) (p : Prog) : Nat → InterpO
  | 0 => ⟨fun _ _ => .gap .fuel, fun _ _ => .gap .fuel, fun _ _ => .gap .fuel⟩
  -- Written out, so that compiled code makes a level only when it gets there.
  | n + 1 => ⟨fun env e => evalStepO G p (interpO G p n) env e, fun env e => bagStepO G p (interpO G p n) env e,
      fun env a => runStepO G p (interpO G p n) env a⟩

end F0.V11
