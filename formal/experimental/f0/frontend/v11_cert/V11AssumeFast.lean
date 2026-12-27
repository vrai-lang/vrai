import V11AssumeQuote
import V11Load

/-!
# Assumptions in pieces, for any model

An assumption can take the kernel longer than one proof may, or list more elements than there is memory for. A `Plan` takes its
evaluation apart along the program: calls, branches, operands, the values of a domain and the entries of a table. Its
leaves are equations that the kernel evaluates, each a theorem of its own, so that several files can hold them. The rules
of `Piece` join them. All of them are about `evalU`, which has every value and every fault of the evaluator.

A plan is untrusted. `leaves` and `answered%` only write terms, and the kernel checks each. A plan that skips a value,
or says that one is true where it is not, gives a term that the kernel refuses.
-/

namespace F0.V11.Piece
open SourceSem (Res)

variable (p : Prog) (n : Nat) (env : List V)

/-! ## Rules -/

theorem args_nil : evals (evalU p n env) [] = .ok [] := rfl

theorem args_cons (e : Core) (es : List Core) (v : V) (vs : List V) (h : evalU p n env e = .ok v)
    (k : evals (evalU p n env) es = .ok vs) : evals (evalU p n env) (e :: es) = .ok (v :: vs) := by
  simp only [evals, h, k]

/-- The first operand that is undefined decides, whatever comes after it. -/
theorem args_stop (e : Core) (es : List Core) (h : evalU p n env e = .fault) :
    evals (evalU p n env) (e :: es) = .fault := by
  simp only [evals, h]

theorem args_later (e : Core) (es : List Core) (v : V) (h : evalU p n env e = .ok v)
    (k : evals (evalU p n env) es = .fault) : evals (evalU p n env) (e :: es) = .fault := by
  simp only [evals, h, k]

theorem op (o : Op) (es : List Core) (vs : List V) (r : Res V) (h : evals (evalU p n env) es = .ok vs)
    (k : applyU o vs = r) : evalU p (n + 1) env (.op o es) = r := by
  change (evals (evalU p n env) es).bind _ = _
  rw [h]
  exact k

theorem op_fault (o : Op) (es : List Core) (h : evals (evalU p n env) es = .fault) :
    evalU p (n + 1) env (.op o es) = .fault := by
  change (evals (evalU p n env) es).bind _ = _
  rw [h]
  rfl

theorem con (i : Nat) (es : List Core) (vs : List V) (h : evals (evalU p n env) es = .ok vs) :
    evalU p (n + 1) env (.con i es) = .ok (.con i vs) := by
  change (evals (evalU p n env) es).bind _ = _
  rw [h]
  rfl

theorem con_fault (i : Nat) (es : List Core) (h : evals (evalU p n env) es = .fault) :
    evalU p (n + 1) env (.con i es) = .fault := by
  change (evals (evalU p n env) es).bind _ = _
  rw [h]
  rfl

theorem list (es : List Core) (vs : List V) (h : evals (evalU p n env) es = .ok vs) :
    evalU p (n + 1) env (.list es) = .ok (.list vs) := by
  change (evals (evalU p n env) es).bind _ = _
  rw [h]
  rfl

theorem list_fault (es : List Core) (h : evals (evalU p n env) es = .fault) :
    evalU p (n + 1) env (.list es) = .fault := by
  change (evals (evalU p n env) es).bind _ = _
  rw [h]
  rfl

theorem ite_true (c t e : Core) (r : Res V) (h : evalU p n env c = .ok (.bool true)) (k : evalU p n env t = r) :
    evalU p (n + 1) env (.ite c t e) = r := by
  change onBool (evalU p n env c) (fun _ => evalU p n env t) (fun _ => evalU p n env e) .fault .gap = _
  rw [h]
  exact k

theorem ite_false (c t e : Core) (r : Res V) (h : evalU p n env c = .ok (.bool false)) (k : evalU p n env e = r) :
    evalU p (n + 1) env (.ite c t e) = r := by
  change onBool (evalU p n env c) (fun _ => evalU p n env t) (fun _ => evalU p n env e) .fault .gap = _
  rw [h]
  exact k

theorem ite_fault (c t e : Core) (h : evalU p n env c = .fault) : evalU p (n + 1) env (.ite c t e) = .fault := by
  change onBool (evalU p n env c) (fun _ => evalU p n env t) (fun _ => evalU p n env e) .fault .gap = _
  rw [h]
  rfl

theorem let_ (a b : Core) (v : V) (r : Res V) (h : evalU p n env a = .ok v) (k : evalU p n (v :: env) b = r) :
    evalU p (n + 1) env (.let_ a b) = r := by
  change (evalU p n env a).bind _ = _
  rw [h]
  exact k

theorem let_fault (a b : Core) (h : evalU p n env a = .fault) : evalU p (n + 1) env (.let_ a b) = .fault := by
  change (evalU p n env a).bind _ = _
  rw [h]
  rfl

theorem call (f : Nat) (es : List Core) (vs : List V) (b : Core) (r : Res V)
    (h : evals (evalU p n env) es = .ok vs) (body : nth p.funcs f = some b) (k : evalU p n (frame vs []) b = r) :
    evalU p (n + 1) env (.call f es) = r := by
  change evCall p _ env f es = _
  unfold evCall
  change (evals (evalU p n env) es).bind _ = _
  rw [h]
  simp only [Res.bind, body]
  exact k

theorem call_fault (f : Nat) (es : List Core) (h : evals (evalU p n env) es = .fault) :
    evalU p (n + 1) env (.call f es) = .fault := by
  change evCall p _ env f es = _
  unfold evCall
  change (evals (evalU p n env) es).bind _ = _
  rw [h]
  rfl

/-! ### The values of a domain -/

theorem all (d b : Core) (vs : List V) (r : Res V) (h : evalU p n env d = .ok (.list vs))
    (k : quant true (fun v => evalU p n (v :: env) b) vs = r) : evalU p (n + 1) env (.all d b) = r := by
  change (elements (evalU p n env d)).bind _ = _
  rw [h]
  exact k

theorem all_fault (d b : Core) (h : evalU p n env d = .fault) : evalU p (n + 1) env (.all d b) = .fault := by
  change (elements (evalU p n env d)).bind _ = _
  rw [h]
  rfl

theorem exists_ (d b : Core) (vs : List V) (r : Res V) (h : evalU p n env d = .ok (.list vs))
    (k : quant false (fun v => evalU p n (v :: env) b) vs = r) : evalU p (n + 1) env (.exists_ d b) = r := by
  change (elements (evalU p n env d)).bind _ = _
  rw [h]
  exact k

theorem exists_fault (d b : Core) (h : evalU p n env d = .fault) :
    evalU p (n + 1) env (.exists_ d b) = .fault := by
  change (elements (evalU p n env d)).bind _ = _
  rw [h]
  rfl

theorem quant_nil (all : Bool) (f : V → Res V) : quant all f [] = .ok (.bool all) := rfl

/-- Values that do not decide, and then the others. -/
theorem quant_more (all : Bool) (f : V → Res V) (xs ys zs : List V) (r : Res V)
    (h : quant all f xs = .ok (.bool all)) (k : quant all f ys = r) (e : xs ++ ys = zs) : quant all f zs = r := by
  rw [← e, quant_append h, k]

theorem quant_one (all : Bool) (f : V → Res V) (x : V) (xs : List V) (r : Res V) (h : f x = .ok (.bool all))
    (k : quant all f xs = r) : quant all f (x :: xs) = r := by
  cases all <;> simpa only [quant, h] using k

/-- The first value that decides, and no value after it counts. -/
theorem quant_stop (all : Bool) (f : V → Res V) (x : V) (xs : List V) (h : f x = .ok (.bool (!all))) :
    quant all f (x :: xs) = .ok (.bool (!all)) := by
  cases all <;> simp [quant, h]

theorem quant_fault (all : Bool) (f : V → Res V) (x : V) (xs : List V) (h : f x = .fault) :
    quant all f (x :: xs) = .fault := by
  simp only [quant, h]

theorem collect (d b : Core) (vs ys : List V) (h : evalU p n env d = .ok (.list vs))
    (k : gather (fun v => evalU p n (v :: env) b) vs = .ok ys) :
    evalU p (n + 1) env (.collect d b) = .ok (.list ys) := evalU_collect h k

theorem collect_fault (d b : Core) (h : evalU p n env d = .fault) :
    evalU p (n + 1) env (.collect d b) = .fault := evalU_collect_fault h

theorem collect_stop (d b : Core) (vs : List V) (h : evalU p n env d = .ok (.list vs))
    (k : gather (fun v => evalU p n (v :: env) b) vs = .fault) : evalU p (n + 1) env (.collect d b) = .fault := by
  change (elements (evalU p n env d)).bind _ = _
  rw [h]
  change (gather (fun v => evalU p n (v :: env) b) vs).bind _ = _
  rw [k]
  rfl

theorem gather_nil (f : V → Res V) : gather f [] = .ok [] := rfl

theorem gather_more (f : V → Res V) (xs ys zs a b c : List V) (h : gather f xs = .ok a) (k : gather f ys = .ok b)
    (e : xs ++ ys = zs) (e' : a ++ b = c) : gather f zs = .ok c := by
  rw [← e, ← e', gather_append, h]
  simp only [k]
  rfl

theorem gather_later (f : V → Res V) (xs ys zs a : List V) (h : gather f xs = .ok a) (k : gather f ys = .fault)
    (e : xs ++ ys = zs) : gather f zs = .fault := by
  rw [← e, gather_append, h]
  simp only [k]
  rfl

theorem gather_one (f : V → Res V) (x : V) (a : List V) (h : f x = .ok (.list a)) : gather f [x] = .ok a := by
  simp [gather, h]

theorem gather_stop (f : V → Res V) (x : V) (xs : List V) (h : f x = .fault) : gather f (x :: xs) = .fault := by
  simp only [gather, h]

/-! ### Ranges and tables past the budget -/

theorem range (inc : Bool) (lo hi b : Core) (a z : Int) (l : evalU p n env lo = .ok (.int a))
    (h : evalU p n env hi = .ok (.int z)) (t : affineTrue p a (lastOf z inc) (n + 1) env b = true) :
    evalU p (n + 2) env (.all (.op (.range inc) [lo, hi]) b) = .ok (.bool true) := all_range l h t

def inside (a x z : Int) : Bool := decide (a ≤ x) && decide (x ≤ z)

/-- The body is true before `x`, and at `x` it is false or undefined. -/
theorem range_stop (inc : Bool) (lo hi b : Core) (a z x : Int) (r : Res V) (l : evalU p n env lo = .ok (.int a))
    (h : evalU p n env hi = .ok (.int z)) (at_ : inside a x (lastOf z inc) = true)
    (before : affineTrue p a (x - 1) (n + 1) env b = true) (here : evalU p (n + 1) (.int x :: env) b = r)
    (stops : r = .ok (.bool false) ∨ r = .fault) :
    evalU p (n + 2) env (.all (.op (.range inc) [lo, hi]) b) = r := by
  simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at at_
  rcases stops with rfl | rfl
  · exact all_range_fails x l h at_ before here
  · exact all_range_faults x l h at_ before here

theorem tables (ks vs b : Core) (keys vals xs : List V) (columns : List (List V))
    (k : evalU p n env ks = .ok (.list keys)) (v : evalU p n env vs = .ok (.list vals))
    (all : columnsOf keys vals = columns)
    (kept : sift (fun t => evalU p (n + 1) (t :: env) b) columns [] = .ok xs) :
    evalU p (n + 2) env (.collect (.op .maps [ks, vs]) b) = .ok (.list xs) := collect_maps k v all kept

theorem tables_fault (ks vs b : Core) (keys vals : List V) (columns : List (List V))
    (k : evalU p n env ks = .ok (.list keys)) (v : evalU p n env vs = .ok (.list vals))
    (all : columnsOf keys vals = columns)
    (fault : sift (fun t => evalU p (n + 1) (t :: env) b) columns [] = .fault) :
    evalU p (n + 2) env (.collect (.op .maps [ks, vs]) b) = .fault := collect_maps_fault k v all fault

theorem sift_none (f : V → Res V) (rest : List (List V)) (done : List V) : sift f ([] :: rest) done = .ok [] := rfl

theorem sift_more (f : V → Res V) (entry : V) (column : List V) (rest : List (List V)) (done a b c : List V)
    (one : sift f rest (done ++ [entry]) = .ok a) (others : sift f (column :: rest) done = .ok b) (e : a ++ b = c) :
    sift f ((entry :: column) :: rest) done = .ok c := e ▸ sift_cons one others

theorem sift_stop (f : V → Res V) (entry : V) (column : List V) (rest : List (List V)) (done : List V)
    (one : sift f rest (done ++ [entry]) = .fault) : sift f ((entry :: column) :: rest) done = .fault := sift_fault one

theorem sift_past (f : V → Res V) (entry : V) (column : List V) (rest : List (List V)) (done a : List V)
    (one : sift f rest (done ++ [entry]) = .ok a) (others : sift f (column :: rest) done = .fault) :
    sift f ((entry :: column) :: rest) done = .fault := sift_later one others

/-! ## Plans -/

open Lean

instance : ToJson V := ⟨V.toJson⟩
instance : FromJson V := ⟨V.ofJson⟩

/-- How an evaluation is proved. It follows the term, which is not repeated here. A result is a value, or `none` for a
fault. In `steps` a leaf stands for the next `count` values, and anything else for the next one. -/
inductive Plan where
  /-- The kernel evaluates it. -/
  | leaf (id : Nat) (result : Option V)
  /-- An operator, a constructor or a list, from its operands up to the first fault. -/
  | operands (result : Option V) (args : List Plan)
  /-- `if`, `let` or a call: what comes first, and then the branch or the body unless there was a fault. -/
  | onward (first : List Plan) (body : Option Plan)
  /-- A quantifier up to the value that decides, or a comprehension. -/
  | values (result : Option V) (dom : Plan) (steps : List (Nat × Plan))
  /-- `all` over a range, without its numbers. `stop` is the first at which it is not true. -/
  | range (lo hi : Plan) (stop : Option (Int × Plan))
  /-- A comprehension over `maps`, one table at a time. -/
  | tables (result : Option V) (keys vals : Plan) (filled : Plan)
  /-- The entries of the next key, up to the first with a fault. -/
  | entries (result : Option V) (each : List Plan)
  deriving ToJson, FromJson, Inhabited

def Plan.result : Plan → Option V
  | .leaf _ r | .operands r _ | .values r .. | .tables r .. | .entries r _ => r
  | .onward _ (some b) => b.result
  | .onward _ none => none
  | .range _ _ none => some (.bool true)
  | .range _ _ (some (_, b)) => b.result

/-- The least and the greatest leaf, if there is one. -/
partial def Plan.span : Plan → Option (Nat × Nat)
  | .leaf id _ => some (id, id)
  | .operands _ ps | .entries _ ps => over ps
  | .onward ps b => over (ps ++ b.toList)
  | .values _ d steps => over (d :: steps.map (·.2))
  | .range l h stop => over ([l, h] ++ (stop.map (·.2)).toList)
  | .tables _ k v f => over [k, v, f]
where
  over (ps : List Plan) : Option (Nat × Nat) := ps.foldl (init := none) fun r p => match r, p.span with
    | some (a, b), some (c, d) => some (min a c, max b d)
    | none, r | r, none => r

/-! ## Terms -/

private def tV := mkConst ``V
private def tList := mkApp (mkConst ``List [0]) tV
private def nil (t : Expr) : Expr := mkApp (mkConst ``List.nil [0]) t
private def cons (t x xs : Expr) : Expr := mkApp3 (mkConst ``List.cons [0]) t x xs
private def okOf (t x : Expr) : Expr := mkApp2 (mkConst ``SourceSem.Res.ok) t x
private def faultOf (t : Expr) : Expr := mkApp (mkConst ``SourceSem.Res.fault) t
private def resOf (r : Option V) : Expr := match r with
  | some v => okOf tV (toExpr v)
  | none => faultOf tV
private def res (t : Expr) : Expr := mkApp (mkConst ``SourceSem.Res) t
private def rows (r : Option (List V)) : Expr := match r with
  | some vs => okOf tList (toExpr vs)
  | none => faultOf tList
private def equal (t a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) t a b
private def rfl_ (t a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) t a
/-- `Eq.refl` at an equation. The kernel alone decides whether it holds. -/
def byRfl (t a b : Expr) : Expr := mkApp2 (mkConst ``id [0]) (equal t a b) (rfl_ t a)

/-- The name of the theorem for a leaf, beside the constant `context`. -/
def leafName (context : Name) (id : Nat) : Name := context.getPrefix.str s!"leaf{id}"

structure Around where
  /-- The program as a constant, and as a value to look bodies up in. -/
  prog : Expr
  value : Prog
  context : Name
  /-- The leaves that are asked for. A part of a plan without any of them is left out, and then the term is no proof. -/
  first : Nat := 0
  last : Option Nat := none

private def Around.leaf (a : Around) (id : Nat) (t lhs rhs : Expr)
    (proof : Name → CoreM Expr := fun _ => pure (rfl_ t lhs)) : CoreM Expr := do
  let name := leafName a.context id
  if let some last := a.last then
    if a.first ≤ id && id < last then
      addDecl (.thmDecl { name, levelParams := [], type := equal t lhs rhs, value := ← proof name })
  return mkConst name

/-- Is a leaf of this part asked for? -/
private def Around.wants (a : Around) (plan : Plan) : Bool := match a.last with
  | none => true
  | some last => match plan.span with
    | some (x, y) => a.first ≤ y && x < last
    | none => false

/-- Stands for a proof that nobody reads. -/
private def skipped : Expr := mkConst ``True.intro

/-- The terms of the values, and those of the lists that start at each place, which share their ends. -/
private def shared (vs : List V) : Array Expr × Array Expr :=
  let xs := (vs.map toExpr).toArray
  let ends := xs.foldr (fun x (r : List Expr) => cons tV x (r.headD (nil tV)) :: r) [nil tV]
  (xs, ends.toArray)

private def listOf (xs : Array Expr) : Expr := xs.foldr (cons tV) (nil tV)

private def body (a : Around) (n : Nat) (env : List V) (b : Core) : Expr :=
  .lam `v tV (mkApp4 (mkConst ``evalU) a.prog (toExpr n) (cons tV (.bvar 0) (toExpr env)) (toExpr b)) .default

private def lists (r : Option V) : CoreM (Option (List V)) := match r with
  | some (.list vs) => return some vs
  | none => return none
  | _ => throwError "a comprehension that is no list"

private def core := mkConst ``Core
private def cores (es : List Core) : Expr := es.foldr (fun e r => cons core (toExpr e) r) (nil core)
private def columnsExpr (cs : List (List V)) : Expr := cs.foldr (fun c r => cons tList (toExpr c) r) (nil tList)
private def join (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) tList tList tList
    (mkApp2 (mkConst ``instHAppendOfAppend [0]) tList (mkApp (mkConst ``List.instAppend [0]) tV)) a b
private def joined (a b both : Expr) : Expr := byRfl tList (join a b) both

/-- Give the first half of a batch its own reduction. The leaf still states the
    equation for the whole list, including the exact join of the two parts. -/
private def quantProof (side f now result : Expr) (xs : Array Expr) (name : Name) : CoreM Expr := do
  let test := mkApp2 (mkConst ``quant) side f
  if xs.size < 2 then return rfl_ (res tV) (mkApp test now)
  let cut := xs.size / 2
  let left := listOf (xs.extract 0 cut)
  let right := listOf (xs.extract cut xs.size)
  let part := name.str "first"
  addDecl (.thmDecl {
    name := part, levelParams := []
    type := equal (res tV) (mkApp test left) result
    value := rfl_ (res tV) (mkApp test left) })
  return mkAppN (mkConst ``quant_more) #[side, f, left, right, now, result, mkConst part,
    byRfl (res tV) (mkApp test right) result, joined left right now]

mutual
/-- A proof that `e` comes to the result of the plan. -/
partial def Around.prove (a : Around) (n : Nat) (env : List V) (e : Core) (plan : Plan) : CoreM Expr := do
  unless a.wants plan do return skipped
  if let .leaf id r := plan then
    return ← a.leaf id (res tV) (mkApp4 (mkConst ``evalU) a.prog (toExpr n) (toExpr env) (toExpr e)) (resOf r)
  let k + 1 := n | throwError "fuel"
  let head := fun (rule : Name) (more : Array Expr) =>
    mkAppN (mkConst rule) (#[a.prog, toExpr k, toExpr env] ++ more)
  match e, plan with
  | .op o es, .operands r args =>
    let (h, vs) ← a.operands k env es args
    match vs with
    | some vs =>
      let applied := mkApp2 (mkConst ``applyU) (toExpr o) (toExpr vs)
      return head ``op #[toExpr o, cores es, toExpr vs, resOf r, h, byRfl (res tV) applied (resOf r)]
    | none => return head ``op_fault #[toExpr o, cores es, h]
  | .con i es, .operands _ args =>
    let (h, vs) ← a.operands k env es args
    match vs with
    | some vs => return head ``con #[toExpr i, cores es, toExpr vs, h]
    | none => return head ``con_fault #[toExpr i, cores es, h]
  | .list es, .operands _ args =>
    let (h, vs) ← a.operands k env es args
    match vs with
    | some vs => return head ``list #[cores es, toExpr vs, h]
    | none => return head ``list_fault #[cores es, h]
  | .ite c t e, .onward [first] rest =>
    let h ← a.prove k env c first
    let args := #[toExpr c, toExpr t, toExpr e]
    match first.result, rest with
    | some (.bool b), some rest =>
      let below ← a.prove k env (if b then t else e) rest
      return head (if b then ``ite_true else ``ite_false) (args ++ #[resOf rest.result, h, below])
    | _, _ => return head ``ite_fault (args.push h)
  | .let_ x b, .onward [first] rest =>
    let h ← a.prove k env x first
    match first.result, rest with
    | some v, some rest =>
      return head ``let_ #[toExpr x, toExpr b, toExpr v, resOf rest.result, h, ← a.prove k (v :: env) b rest]
    | _, _ => return head ``let_fault #[toExpr x, toExpr b, h]
  | .call f es, .onward args rest =>
    let (h, vs) ← a.operands k env es args
    match vs, rest with
    | some vs, some rest =>
      let some b := nth a.value.funcs f | throwError "no function {f}"
      let found := mkApp3 (mkConst ``nth [0]) core (mkApp (mkConst ``Prog.funcs) a.prog) (toExpr f)
      let is := byRfl (mkApp (mkConst ``Option [0]) core) found (mkApp2 (mkConst ``Option.some [0]) core (toExpr b))
      return head ``call #[toExpr f, cores es, toExpr vs, toExpr b, resOf rest.result, h, is,
        ← a.prove k (frame vs []) b rest]
    | _, _ => return head ``call_fault #[toExpr f, cores es, h]
  | .all d b, .values r dom steps => a.quantifier true k env d b r dom steps
  | .exists_ d b, .values r dom steps => a.quantifier false k env d b r dom steps
  | .collect d b, .values r dom steps =>
    let h ← a.prove k env d dom
    let args := #[toExpr d, toExpr b]
    match dom.result, ← lists r with
    | some (.list vs), some ys => return head ``collect (args ++ #[toExpr vs, toExpr ys, h, (← a.gathered k env b vs steps).1])
    | some (.list vs), none => return head ``collect_stop (args ++ #[toExpr vs, h, (← a.gathered k env b vs steps).1])
    | _, _ => return head ``collect_fault (args.push h)
  | .all (.op (.range inc) [lo, hi]) b, .range l h stop =>
    let j + 1 := k | throwError "fuel"
    let some (.int x) := l.result | throwError "range"
    let some (.int z) := h.result | throwError "range"
    let ends := #[a.prog, toExpr j, toExpr env, toExpr inc, toExpr lo, toExpr hi, toExpr b, toExpr x, toExpr z]
    let bounds := #[← a.prove j env lo l, ← a.prove j env hi h]
    let last := mkApp2 (mkConst ``lastOf) (toExpr z) (toExpr inc)
    let bool := mkConst ``Bool
    let truth := fun (t : Expr) => byRfl bool t (mkConst ``Bool.true)
    let linear := fun (upto : Expr) =>
      truth (mkAppN (mkConst ``affineTrue) #[a.prog, toExpr x, upto, toExpr k, toExpr env, toExpr b])
    match stop with
    | none => return mkAppN (mkConst ``range) (ends ++ bounds ++ #[linear last])
    | some (y, here) =>
      let r := resOf here.result
      let before := mkApp2 (mkConst ``Int.sub) (toExpr y) (toExpr (1 : Int))
      let isFalse := equal (res tV) r (resOf (some (.bool false)))
      let isFault := equal (res tV) r (resOf none)
      let stops := if here.result.isSome then mkApp3 (mkConst ``Or.inl) isFalse isFault (rfl_ (res tV) r)
        else mkApp3 (mkConst ``Or.inr) isFalse isFault (rfl_ (res tV) r)
      return mkAppN (mkConst ``range_stop) (ends ++ #[toExpr y, r] ++ bounds ++
        #[truth (mkApp3 (mkConst ``inside) (toExpr x) (toExpr y) last), linear before,
          ← a.prove k (.int y :: env) b here, stops])
  | .collect (.op .maps [ks, vs]) b, .tables r keys vals filled =>
    let j + 1 := k | throwError "fuel"
    let some (.list xs) := keys.result | throwError "keys"
    let some (.list ys) := vals.result | throwError "values"
    let columns := columnsOf xs ys
    let made := byRfl (mkApp (mkConst ``List [0]) tList) (mkApp2 (mkConst ``columnsOf) (toExpr xs) (toExpr ys))
      (columnsExpr columns)
    let start := #[a.prog, toExpr j, toExpr env, toExpr ks, toExpr vs, toExpr b, toExpr xs, toExpr ys]
    let more := #[columnsExpr columns, ← a.prove j env ks keys, ← a.prove j env vs vals, made,
      ← a.sifted (body a k env b) columns [] filled]
    match ← lists r with
    | some kept => return mkAppN (mkConst ``tables) (start.push (toExpr kept) ++ more)
    | none => return mkAppN (mkConst ``tables_fault) (start ++ more)
  | _, _ => throwError "a plan of another form"

/-- The operands up to the first fault. -/
partial def Around.operands (a : Around) (n : Nat) (env : List V) (es : List Core) (plans : List Plan) :
    CoreM (Expr × Option (List V)) := do
  let head := #[a.prog, toExpr n, toExpr env]
  match es, plans with
  | [], [] => return (mkAppN (mkConst ``args_nil) head, some [])
  | e :: es, plan :: plans =>
    let h ← a.prove n env e plan
    let some v := plan.result | return (mkAppN (mkConst ``args_stop) (head ++ #[toExpr e, cores es, h]), none)
    let (k, vs) ← a.operands n env es plans
    match vs with
    | some vs => return (mkAppN (mkConst ``args_cons) (head ++ #[toExpr e, cores es, toExpr v, toExpr vs, h, k]), some (v :: vs))
    | none => return (mkAppN (mkConst ``args_later) (head ++ #[toExpr e, cores es, toExpr v, h, k]), none)
  | _, _ => throwError "operands"

partial def Around.quantifier (a : Around) (all : Bool) (k : Nat) (env : List V) (d b : Core) (r : Option V)
    (dom : Plan) (steps : List (Nat × Plan)) : CoreM Expr := do
  let h ← a.prove k env d dom
  let start := #[a.prog, toExpr k, toExpr env, toExpr d, toExpr b]
  let some (.list vs) := dom.result
    | return mkAppN (mkConst (if all then ``all_fault else ``exists_fault)) (start.push h)
  let f := body a k env b
  let side := toExpr all
  let (xs, ends) := shared vs
  let from_ := fun (i : Nat) => ends.getD i (nil tV)
  let rec go (i : Nat) (vs : List V) (steps : List (Nat × Plan)) : CoreM Expr := do
    unless steps.isEmpty || steps.any (a.wants ·.2) do return skipped
    match steps with
    | [] =>
      unless vs.isEmpty do throwError "values are left out"
      return mkApp2 (mkConst ``quant_nil) side f
    | (count, plan) :: rest =>
      let x :: others := vs | throwError "more steps than values"
      let (one, after) := (xs.getD i skipped, from_ (i + 1))
      match plan.result, plan with
      | some (.bool found), .leaf id _ =>
        if found == all then
          let part := xs.extract i (i + count)
          let (now, later) := (listOf part, from_ (i + count))
          let result := resOf (some (.bool all))
          let this ← a.leaf id (res tV) (mkApp3 (mkConst ``quant) side f now) result
            (quantProof side f now result part)
          return mkAppN (mkConst ``quant_more) #[side, f, now, later, from_ i, resOf r, this,
            ← go (i + count) (vs.drop count) rest, joined now later (from_ i)]
        return mkAppN (mkConst ``quant_stop) #[side, f, one, after, ← a.prove k (x :: env) b plan]
      | some (.bool found), _ =>
        let this ← a.prove k (x :: env) b plan
        if found == all then
          return mkAppN (mkConst ``quant_one) #[side, f, one, after, resOf r, this, ← go (i + 1) others rest]
        return mkAppN (mkConst ``quant_stop) #[side, f, one, after, this]
      | none, _ => return mkAppN (mkConst ``quant_fault) #[side, f, one, after, ← a.prove k (x :: env) b plan]
      | _, _ => throwError "a condition that is no Bool"
  return mkAppN (mkConst (if all then ``all else ``exists_)) (start ++ #[from_ 0, resOf r, h, ← go 0 vs steps])

/-- What the body gives for the values, joined. It is a term for the list, or none for a fault. -/
partial def Around.gathered (a : Around) (k : Nat) (env : List V) (b : Core) (vs : List V) (steps : List (Nat × Plan)) :
    CoreM (Expr × Option Expr) := do
  let f := body a k env b
  let (xs, ends) := shared vs
  let from_ := fun (i : Nat) => ends.getD i (nil tV)
  let rec go (i : Nat) (vs : List V) (steps : List (Nat × Plan)) : CoreM (Expr × Option Expr) := do
    unless steps.isEmpty || steps.any (a.wants ·.2) do return (skipped, some skipped)
    match steps with
    | [] =>
      unless vs.isEmpty do throwError "values are left out"
      return (mkApp (mkConst ``gather_nil) f, some (nil tV))
    | (count, plan) :: rest =>
      let x :: others := vs | throwError "more steps than values"
      let (one, after) := (xs.getD i skipped, from_ (i + 1))
      let some ys ← lists plan.result
        | return (mkAppN (mkConst ``gather_stop) #[f, one, after, ← a.prove k (x :: env) b plan], none)
      let count := if plan matches .leaf .. then count else 1
      let (now, later) := (listOf (xs.extract i (i + count)), from_ (i + count))
      let this ← match plan with
        | .leaf id _ => a.leaf id (res tList) (mkApp2 (mkConst ``gather) f now) (rows (some ys))
        | _ => pure <| mkAppN (mkConst ``gather_one) #[f, one, toExpr ys, ← a.prove k (x :: env) b plan]
      let start := #[f, now, later, from_ i, toExpr ys]
      match ← go (i + count) (if count == 1 then others else vs.drop count) rest with
      | (more, some zs) =>
        let both := (ys.map toExpr).foldr (cons tV) zs
        return (mkAppN (mkConst ``gather_more) (start ++ #[zs, both, this, more, joined now later (from_ i),
          joined (toExpr ys) zs both]), some both)
      | (more, none) =>
        return (mkAppN (mkConst ``gather_later) (start ++ #[this, more, joined now later (from_ i)]), none)
  go 0 vs steps

/-- What the body gives for the tables that start with `done`. -/
partial def Around.sifted (a : Around) (f : Expr) (columns : List (List V)) (done : List V) (plan : Plan) :
    CoreM Expr := do
  unless a.wants plan do return skipped
  match columns, plan with
  | _, .leaf id r =>
    a.leaf id (res tList) (mkApp3 (mkConst ``sift) f (columnsExpr columns) (toExpr done)) (rows (← lists r))
  | column :: rest, .entries _ each => return (← go column rest each).1
  | _, _ => throwError "tables"
where
  go (column : List V) (rest : List (List V)) (each : List Plan) : CoreM (Expr × Option (List V)) := do
    match column, each with
    | [], [] => return (mkApp3 (mkConst ``sift_none) f (columnsExpr rest) (toExpr done), some [])
    | entry :: column, plan :: each =>
      let one ← a.sifted f rest (done ++ [entry]) plan
      let start := #[f, toExpr entry, toExpr column, columnsExpr rest, toExpr done]
      let some xs ← lists plan.result | return (mkAppN (mkConst ``sift_stop) (start.push one), none)
      match ← go column rest each with
      | (others, some ys) => return (mkAppN (mkConst ``sift_more)
          (start ++ #[toExpr xs, toExpr ys, toExpr (xs ++ ys), one, others,
            joined (toExpr xs) (toExpr ys) (toExpr (xs ++ ys))]), some (xs ++ ys))
      | (others, none) => return (mkAppN (mkConst ``sift_past) (start ++ #[toExpr xs, one, others]), none)
    | _, _ => throwError "entries are left out"
end

/-! ## Files -/

/-- What was found: the outcome, and how each assumption that was evaluated is proved, in list order. -/
structure Found where
  /-- The kind of the outcome, `checked`, `false` or `undefined`, and the place of the entry that decides. -/
  outcome : String
  index : Nat
  plans : List Plan
  deriving ToJson, FromJson

def Found.out (f : Found) : Except String AssumeOutcome :=
  match f.outcome with
  | "checked" => .ok .assumptionsChecked
  | "false" => .ok (.assumptionFalse f.index)
  | "undefined" => .ok (.assumptionFault f.index)
  | _ => .error "outcome"

def foundFile (path : String) : IO Found := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)

private def progOf (context : Name) : Expr := mkApp (mkConst ``AssumeContext.prog) (mkConst context)

/-- Theorems for the leaves from `first` up to and without `last`. `context` is the constant that holds `c`. -/
def leaves (context : Name) (c : AssumeContext) (found : Found) (first last : Nat) : CoreM Unit := do
  let a : Around := { prog := progOf context, value := c.prog, context, first, last := some last }
  for (x, plan) in c.assumptions.zip found.plans do
    discard <| a.prove budget [] (.call x.pred []) plan

/-- The assumption at place `i`, its plan, and the equation that the plan proves. -/
def asserted (context : Name) (c : AssumeContext) (found : Found) (i : Nat) : CoreM (Assumption × Plan × Expr) := do
  let some x := c.assumptions[i]? | throwError "no such assumption"
  let some plan := found.plans[i]? | throwError "no plan for assumption {i}"
  let call := mkApp4 (mkConst ``evalU) (progOf context) (mkConst ``budget) (nil tV) (toExpr (Core.call x.pred []))
  return (x, plan, equal (res tV) call (resOf plan.result))

/-- A proof of that equation from the theorems of the leaves. -/
def answered (context : Name) (c : AssumeContext) (found : Found) (i : Nat) : CoreM Expr := do
  let (x, plan, says) ← asserted context c found i
  let a : Around := { prog := progOf context, value := c.prog, context }
  return mkApp2 (mkConst ``id [0]) says (← a.prove budget [] (.call x.pred []) plan)

end F0.V11.Piece
