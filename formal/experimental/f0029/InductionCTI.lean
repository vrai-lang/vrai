import Induction
import FiniteFiles

/- A diagnostic for fixed induction. The core evaluator proposes an edge.
Only the independent source interpreter can admit it for display. -/
namespace F0029.Induction.CTI
open Machine TypedTLA Pipeline Lean

variable {g : _root_.Surface.Graph} {name : String}

structure Candidate where
  pre : Val
  post : Val
  occurrence : Nat

-- Both evA and the independent source check evaluate all alternatives.
-- Count enabled returns before either builds the list. Charge disabled
-- paths too, sharing the remaining budget across branches and draws.
private structure Budget where
  nodes : Nat := 128
  returns : Nat := 16

private def charge (n : Nat) (ρ : ValEnv) (left : Budget) (step : Machine.Step) :
    Option Budget := do
  guard (left.nodes > 0)
  let rest := {left with nodes := left.nodes - 1}
  match step with
  | .give _ =>
    guard (rest.returns > 0)
    return {rest with returns := rest.returns - 1}
  | .require e tail =>
    let .ok (.bool enabled) := e.eval n ρ | none
    if enabled then charge n ρ rest tail else return rest
  | .letVal x e tail | .call _ x _ e tail =>
    let .ok v := e.eval n ρ | none
    charge n (ρ.extend x v) rest tail
  | .either a b =>
    let remaining ← charge n ρ rest a
    charge n ρ remaining b
  | .over x d tail =>
    -- Avoid building a large draw domain just to count its branches.
    match d with
    | .primary => guard (n ≤ rest.nodes)
    | .carrier _ k => guard (k ≤ rest.nodes)
    | .power e =>
      let .ok (.set xs) := e.eval n ρ | none
      guard (xs.length ≤ 7 && 2 ^ xs.length ≤ rest.nodes)
    | .range lo hi =>
      let .ok (.int a) := lo.eval n ρ | none
      let .ok (.int b) := hi.eval n ρ | none
      guard ((b - a + 1).toNat ≤ rest.nodes)
    | .allMaps .. => none
    | _ => pure ()
    let .ok (.set vs) := d.eval n ρ | none
    guard (vs.length ≤ rest.nodes)
    vs.foldlM (fun budget v => charge n (ρ.extend x v) budget tail) rest

private def withinBudget (s : Source g name) (v : Val) : Bool :=
  (charge s.size (Source.bind v) {} s.plan.next).isSome

-- Change one scalar in a concrete row. Keep map keys, sum tags and
-- payloads intact. In particular, never turn a nullary payload into true.
def edits : Nat → Shape → Val → List Val
  | 0, _, _ => []
  | _, .int, .int z => ([0, 1, -1, 2] : List Int).filterMap fun i =>
      if i == z then none else some (.int i)
  | _, .nat, .int z => ([0, 1, 2] : List Int).filterMap fun i =>
      if i == z then none else some (.int i)
  | _, .bool, .bool b => [.bool (!b)]
  | n+1, .pair a b, .pair x y =>
    ((edits n a x).map (fun v => Val.pair v y) ++
     (edits n b y).map (fun v => Val.pair x v)).take 16
  | n+1, .map _ t, .map rows =>
    (((rows.take 16).zipIdx).flatMap fun ((k,v),i) =>
      (edits n t v).map (fun w => Val.map (rows.set i (k,w)))).take 16
  | _, _, _ => []

/-- Seed from a start and its immediate alternatives, without a frontier.
No path is inferred for a modified row. -/
def search (c : Checked g name) (limit : Nat) : Option Candidate := Id.run do
  if limit == 0 then return none
  let m := c.model
  let generated := c.source.index 0
  unless (charge c.source.size (fun _ => none) {} c.source.entry).isSome do return none
  let some first := (m.evA (fun _ => none) m.init).1.head? | return none
  let seeds := first :: (if withinBudget c.source first then
    (m.evA (Model.env first) m.next).1.take 3 else [])
  for v in (seeds ++ seeds.flatMap (edits 16 c.source.plan.state)).take limit do
    unless m.invs.all (fun e => Pipeline.isTrue (m.ev (Model.env v) e)) do continue
    unless withinBudget c.source v do continue
    let (ws,false) := m.evA (Model.env v) m.next | continue
    for w in ws do
      let tests := m.invs.map (m.ev (Model.env w))
      let some i := tests.findIdx? (!Pipeline.isTrue ·) | continue
      if i >= generated && tests.all (fun | .ok (.bool _) => true | _ => false) then
        return some ⟨v,w,i - generated⟩
  return none

def rawValue (v : Val) : Option Json := (Finite.encode v).toOption.map toJson

private def variants (graph : _root_.Surface.Graph) (key : String) :=
  graph.files.flatMap fun f => f.ast.items.filterMap fun
    | .type ⟨id,[],.variant cs,_⟩ => if id.text == key then some cs else none
    | _ => none

-- A guard can skip a field that the action overwrites. Check the full
-- representation separately, including the fixed table keys of the start.
-- A plain sum encodes Option. Named variants use right-nested injections.
private def represented (s : Source g name) (t : Shape) (v : Val) (start : Option Val)
    (ctors : List _root_.Surface.CtorDecl := []) : Bool :=
  match t, v with
  | .int, .int z => decide (Raw.literal z = .ok v)
  | .nat, .int z => z ≥ 0 && decide (Raw.literal z = .ok v)
  | .bool, .bool _ => true
  | .atom, .atom i => i < s.size
  | .named key .atom, .atom i =>
    s.frame.header.domains.any fun d => d.name.text == key && i < d.labels.length
  | .named key body@(.sum ..), _ =>
    match variants g key with
    | [cs] => represented s body v start cs
    | _ => false
  | .named _ body, _ => represented s body v start
  | .sum a _, .inl x =>
    match ctors with
    | [] => a == .bool && x == .bool false
    | c :: _ => match c.payload with
      | .none => x == .bool false
      | _ => represented s a x none
  | .sum _ b, .inr y =>
    match ctors with
    | [_,c] => match c.payload with
      | .none => y == .bool false
      | _ => represented s b y none
    | _ => represented s b y none ctors.tail
  | .pair a b, .pair x y =>
    let (l,r) := match start with
      | some (.pair u w) => (some u, some w)
      | _ => (none,none)
    represented s a x l && represented s b y r
  | .map k a, .map rows =>
    match start with
    | some (.map initial) =>
      rows.length == initial.length && (rows.zip initial).all fun ((key,x),(j,u)) =>
        key == j && represented s k key none && represented s a x (some u)
    | _ => false
  | .set a, .set xs => xs == canonSet xs && xs.all fun x => represented s a x none
  | .seq a, .seq xs => xs.all fun x => represented s a x none
  | _, _ => false

def nullary : List _root_.Surface.CtorDecl → Val → Option String
  | [c], .bool false | c :: _ :: _, .inl (.bool false) => do
    let .none := c.payload | none
    return c.name.text
  | _ :: b :: cs, .inr v => nullary (b :: cs) v
  | _, _ => none

-- Use declaration names where unambiguous. Keep the finite certificate
-- encoding for values whose source names cannot be recovered.
def display (s : Source g name) : Shape → Val → Option Json
  | .int, .int z | .nat, .int z => some (toJson z)
  | .bool, .bool b => some (toJson b)
  | .atom, .atom i => do return .str (← s.frame.header.labels[i]?).text
  | .named key .atom, .atom i => do
    let d ← s.frame.header.domains.find? (·.name.text == key)
    return .str (← d.labels[i]?).text
  | .named key (.sum ..), v =>
    match variants g key with
    | [cs] => (nullary cs v).map Json.str <|> rawValue v
    | _ => rawValue v
  | .map k t, .map rows => do
    let pairs ← rows.mapM fun (a,b) => do return (← display s k a, ← display s t b)
    return toJson pairs
  | _, v => rawValue v

def fields (s : Source g name) : List String → Shape → Val → Option (List (String × Json))
  | [key], t, v => do return [(key, ← display s t v)]
  | key :: k :: ks, .pair a b, .pair x y => do
    return (key, ← display s a x) :: (← fields s (k :: ks) b y)
  | _, _, _ => none

def state (s : Source g name) (v : Val) : Option Json :=
  let layouts := g.files.flatMap fun f => f.ast.items.filterMap fun
    | .struct r => if r.name.text == s.plan.owner then some (r.fields.map (·.name.text)) else none
    | _ => none
  match layouts with
  | [keys] => (fields s keys s.plan.state v).map Json.mkObj <|> rawValue v
  | _ => rawValue v

/-- Recover an enabled branch for this exact post-state. Never accept
an action label or argument from the proposer. -/
def path (s : Source g name) (post : Val) (ρ : ValEnv) : Machine.Step → Option (List Json)
  | .give e => do
    let .ok v := e.eval s.size ρ | none
    guard (v = post)
    return []
  | .require e tail => do
    let .ok (.bool true) := e.eval s.size ρ | none
    path s post ρ tail
  | .letVal x e tail => do
    let .ok v := e.eval s.size ρ | none
    path s post (ρ.extend x v) tail
  | .call method x t e tail => do
    let .ok v := e.eval s.size ρ | none
    let rest ← path s post (ρ.extend x v) tail
    if x.startsWith "#arg." then return rest
    return Json.mkObj [("method",.str method),("parameter",.str x),("value",← display s t v)] :: rest
  | .either a b => path s post ρ a <|> path s post ρ b
  | .over x d tail => do
    let .ok (.set vs) := d.eval s.size ρ | none
    (sortVals vs).findSome? fun v => do
      let rest ← path s post (ρ.extend x v) tail
      return Json.mkObj [("draw",.str x),("value",← rawValue v)] :: rest

def report (c : Checked g name) (subject : Json) (edge : Candidate) : Option Json := do
  let s := c.source
  guard (s.frame.header.invs[edge.occurrence]?.isSome)
  guard (charge s.size (fun _ => none) {} s.entry).isSome
  let first ← s.initial.1.head?
  guard (represented s s.plan.state edge.pre (some first))
  guard (represented s s.plan.state edge.post (some first))
  guard (withinBudget s edge.pre)
  guard (failsAt c edge.occurrence edge.pre edge.post)
  let steps ← path s edge.post (Source.bind edge.pre) s.plan.next
  let (owner,member) := s.frame.header.next.key
  return Json.mkObj [("subject",subject),("occurrence",toJson edge.occurrence),
    ("pre",← state s edge.pre),("action",toJson (Json.str (owner ++ "::" ++ member) :: steps)),
    ("post",← state s edge.post)]

end F0029.Induction.CTI
