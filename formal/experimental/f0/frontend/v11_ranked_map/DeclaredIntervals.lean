import SymHint

/-!
# Expose interval consequences of the declared invariant

Untrusted, for the ranked map writer only. A sum may overflow before we can
even read the constraint on it. Keep the conditions under which a declared
predicate can finish and return true, including its checked arithmetic.
A failure to extract anything leaves the predicate in place. Every interval
added to the cube has to pass the usual start and step checks in the kernel.
-/

namespace F0.V11.Sym.Make

private def rejects : Sx Bool → Bool
  | .fault | .ok false => true
  | _ => false

/-- Follow only forced comparisons. If both branches are possible, stop. -/
private partial def forced (ev : Cube → Sx Bool) (c : Cube) : List Atom :=
  match ev c with
  | .need (.ask a) =>
    if rejects (ev (c.know a.neg)) then a :: forced ev (c.know a)
    else if rejects (ev (c.know a)) then a.neg :: forced ev (c.know a.neg)
    else []
  | _ => []

/-- From k + d x + rest ≤ 0 get d x ≤ max(-rest) - k. -/
private def isolate (c : Cube) (d : Int) (i : Nat) (a : Atom) : Option Int := do
  guard (a.ts.contains (d, i))
  let rest := a.ts.filter (·.2 != i)
  let top ← c.overTerms (scaleTerms (-1) rest)
  return top - a.k

/-- Fill only missing sides. In particular, a sum conserved across several
counters can supply a missing lower bound from the other upper bounds. -/
def declaredIntervals (h : Hint) : Hint := Id.run do
  let fs := h.cube.facts ++ h.preds.flatMap fun (t, f) =>
    match t with
    | .hint => forced (fun c => (sev h.q c budget [h.shape] (.call f [.var 0])).bind (Sv.truth c)) h.cube
    | _ => []
  let mut cube := h.cube
  for (dom, i) in h.cube.doms.zipIdx do
    let .int := dom | continue
    for d in [(-1 : Int), 1] do
      if (cube.overTerm d i).isSome then continue
      let some top := (fs.filterMap (isolate cube d i)).min? | continue
      cube := cube.know ⟨-top, [(d, i)]⟩
  -- Some sums could not even be evaluated on the original cube. With the
  -- missing sides in place, try the ordinary linear test once more. Keep
  -- the old predicates as well, so their indices still identify each clause.
  for (t, f) in h.preds do
    let .hint := t | continue
    let ev := fun c => (sev h.q c budget [h.shape] (.call f [.var 0])).bind (Sv.truth c)
    if let some facts := bounds cube ev then
      cube := { cube with facts := cube.facts ++ facts }
  return { h with cube }

end F0.V11.Sym.Make
