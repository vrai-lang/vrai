import Probe

open F0.V11 F0.V11.Sym F0.V11.Sym.Make

-- Each Boolean must be decided. One hypothesis can make the first child impossible.
private def decided (c : Cube) : Sx Bool :=
  if (c.value 0).isSome then .ok true else .need (.split 0)

-- Each split leaves one live child. Once the second split ties the first,
-- the rest of that split cannot improve the choice.
private def alternatives (j : Job) : IO Unit := do
  let cube : Cube := ⟨List.replicate 2 (.fin [.bool false, .bool true]), []⟩
  let cell := fun i b => Hyp.mk .model budget [.cell i] (.var 0) b
  let x : Ctx := ⟨cube, [cell 0 true, cell 1 false]⟩
  if (← (refute (← IO.mkRef 3) x).run j).isSome then
    throw (.userError "refuted a state with a live choice")
  -- A local assumption can refute the live child. Removing the assumption
  -- must invalidate that refutation.
  let blocked := x.assume (cell 0 false)
  let some t ← (refute (← IO.mkRef 1) blocked).run { j with phase := "own" }
    | throw (.userError "missed the contradiction under a local assumption")
  unless Case.check j.T (fun _ _ => false) deep blocked t do
    throw (.userError "the refutation did not replay under the local assumption")
  if Case.check j.T (fun _ _ => false) deep x t then
    throw (.userError "the refutation survived removing its assumption")

-- Of several upper bounds on x, only x ≤ 0 contradicts x ≥ 1.
-- Both copies work. The first one's position determines the certificate.
private def repeatedBounds (j : Job) : IO Unit := do
  let bounds := fun (k : Int) => (⟨k, [(1, 0)]⟩ : Atom)
  let x : Ctx := ⟨⟨[.int], [bounds (-1), bounds 0, bounds 0, bounds (-1), ⟨1, [(-1, 0)]⟩]⟩, []⟩
  let some t@(.move (.absurd ws) []) ← (refute (← IO.mkRef 0) x).run j
    | throw (.userError "missed the contradiction between repeated bounds")
  unless ws == [0, 1, 0, 0, 1] && Case.check j.T (fun _ _ => false) deep x t do
    throw (.userError "the first strongest bound did not supply the refutation")
  -- Both variables contradict their bounds. Strengthening x last puts
  -- it first on a cost tie. Equal copies of y must not displace it.
  let upperY : Atom := ⟨0, [(1, 1)]⟩
  let facts := [bounds (-1), ⟨1, [(-1, 0)]⟩, upperY, ⟨1, [(-1, 1)]⟩, bounds 0] ++
    List.replicate 128 upperY
  let y : Ctx := ⟨⟨[.int, .int], facts⟩, []⟩
  let some u@(.move (.absurd us) []) ← (refute (← IO.mkRef 0) y).run j
    | throw (.userError "missed a contradiction in a large system")
  unless us == [0, 1, 0, 0, 1] && Case.check j.T (fun _ _ => false) deep y u do
    throw (.userError "large-system tie changed the chosen refutation")

-- After its first child the wider split ties on live children, but it wins
-- if both remaining children close. Its certificate must include all three.
private def wider (j : Job) : IO Unit := do
  let cube : Cube := ⟨[.fin [.bool false, .bool true], .fin [.int 0, .int 1, .int 2]], []⟩
  let zero := Core.op .eq [.var 1, .lit (.int 0)]
  let claim := fun e b => Hyp.mk .model budget [.cell 0, .cell 1] e b
  let x : Ctx := ⟨cube, [claim (.var 0) true, claim zero true, claim (.ite (.var 0) zero no) false]⟩
  let some t@(.move (.split 1) _) ← (refute (← IO.mkRef 2) x).run j
    | throw (.userError "discarded a wider split on a tie")
  unless Case.check j.T (fun _ _ => false) deep x t do
    throw (.userError "the wider split did not replay")

-- The return uses x ≤ y before the landing splits x to fit the
-- constructor into its finite domain. Re-evaluating with x = 2 can
-- require another question about y, even though the landing is valid.
private def splitAfterReturn (j : Job) : IO Unit := do
  let sparse := Dom.fin [.int 0, .int 2]
  let x : Ctx := ⟨⟨[sparse, sparse], [⟨0, [(1, 0), (-1, 1)]⟩]⟩, []⟩
  let env := [Sv.cell 0, Sv.cell 1]
  let diff := Core.op (.arith .sub true 64) [.var 0, .var 1]
  let test := Core.op (.rel .le) [diff, .lit (.int 0)]
  let a := Act.ret (.ite test (.con 0 [.var 0]) (.con 1 []))
  let cube : Cube := ⟨[.fin [.con 0 [.int 0], .con 0 [.int 2]]], []⟩
  let j := { j with h := { j.h with cube }, piece := 1 }
  let t ← (acting entering x [] budget env a).run j
  unless check j.T (lands j.c j.h []) noHoles deep x [] budget env a t do
    throw (.userError "split after a conditional return did not replay")
  let free := { x with cube := { x.cube with facts := [] } }
  if check j.T (lands j.c j.h []) noHoles deep free [] budget env a t then
    throw (.userError "conditional return replayed without its ordering fact")

-- Four independent clauses of the form b || !b need four questions.
-- Flattening the conjunction asks all fifteen questions of a binary tree.
private def clauses (c : Context) (opts : Options) : IO Unit := do
  let fields := List.range 4
  let field := fun i => Core.op (.proj i) [.var 0]
  let both := fun b => Core.ite b yes (.op .not [b])
  let body := fields.foldr (fun i rest => Core.ite (both (field i)) rest no) yes
  let prog : Prog := ⟨[body, .ite body (field 0) no], [], []⟩
  let cube : Cube := ⟨fields.map fun _ => .fin [.bool false, .bool true], []⟩
  let shape := Sv.con 0 (fields.map Sv.cell)
  let h : Hint := { shape, cube, q := prog, preds := [] }
  let x : Ctx := ⟨cube, []⟩
  let j ← Probe.jobOf { c with base := { c.base with prog } } h {} opts "own"
  let some w ← (whyTrue x .model 0 shape none none).run j | throw (.userError "lost a tautology")
  unless w.check j.T [] x .model 0 true shape do throw (.userError "invalid conjunction proof")
  let questions := (Why.asks w).length
  if questions > fields.length then throw (.userError s!"asked {questions} questions for four clauses")
  if (← (whyTrue x .model 1 shape none none).run j).isSome then
    throw (.userError "proved that an unconstrained flag must be set")

-- The same cost bound applies to a source quantifier over independent rows.
private def rows (c : Context) : IO Unit := do
  let ids : List V := [.int 3, .int 5, .int 7, .int 9]
  let read := Core.op .get [.var 1, .var 0]
  let every := Core.all (.lit (.list ids))
  let prog : Prog := ⟨[every (.ite read yes (.op .not [read])), every read], [], []⟩
  let cube : Cube := ⟨ids.map fun _ => .fin [.bool false, .bool true], []⟩
  let shape := Sv.list (ids.zipIdx.map fun (key, i) => .con 0 [.val key, .cell i])
  let h : Hint := { shape, cube, q := prog, preds := [] }
  let x : Ctx := ⟨cube, []⟩
  let j ← Probe.jobOf { c with base := { c.base with prog } } h {} {} "own"
  let some w ← (whyTrue x .model 0 shape none none).run j | throw (.userError "lost a quantified tautology")
  unless w.check j.T [] x .model 0 true shape do throw (.userError "invalid quantified proof")
  let questions := (Why.asks w).length
  if questions > ids.length then throw (.userError s!"asked {questions} questions for four rows")
  let .parts t := w | throw (.userError "expected separate row proofs")
  let children := (Move.split 2).cases j.T x
  unless children.length == 2 do throw (.userError "missing a Boolean case")
  for (y, k) in children.zipIdx do
    let some child := reuseCase j 0 y 2 k t | throw (.userError "lost a row proof under a split")
    unless child.check j.T [] y .model 0 true shape && (Why.asks child).length < questions do
      throw (.userError "the child must prove every row without repeating the parent split")
    if child.check j.T [] x .model 0 true shape then
      throw (.userError "a selected row case escaped its branch")
    if (reuseCase j 1 y 2 k t).isSome then
      throw (.userError "reused a tautology to prove an unconstrained row")
  if (← (whyTrue x .model 1 shape none none).run j).isSome then
    throw (.userError "proved every unconstrained row true")

  -- A step turns on every lamp. Each previous value is independent.
  -- Reuse the source rows, taking three so the flat proof also fits.
  let old := Core.op .get [.var 2, .var 0]
  let rule := Core.all (.lit (.list (ids.take 3))) (.ite old read yes)
  let steps : Prog := ⟨[rule], [], []⟩
  let edge ← Probe.jobOf c { h with steps } {} {} "edges"
  let lights := fun (on_ : Bool) => Sv.list (ids.zipIdx.map fun (key, i) =>
    .con 0 [.val key, .val (.bool (i != 2 || on_))])
  let call := Core.call 0 [.var 0, .var 1]
  let env := [shape, lights true]
  let some proof ← (total .steps (some true) x budget env call).run edge
    | throw (.userError "lost the step property")
  unless proof.check edge.T .steps deep (some true) x budget env call do
    throw (.userError "the step property did not replay")
  if proof.check edge.T .steps deep (some true) x budget [shape, lights false] call then
    throw (.userError "missed the last lamp going out")
  let asks := (Total.asks proof).length
  if asks > 3 then throw (.userError s!"asked {asks} questions for three independent step rows")

-- The empty branch needs no element proof. The present branch needs a
-- Boolean split, so swapping the two children breaks replay.
private def optionalRow (c : Context) : IO Unit := do
  let every := Core.all (.var 0)
  let prog : Prog := ⟨[every (.ite (.var 0) yes (.op .not [.var 0])), every (.var 0)], [], []⟩
  let cube : Cube := ⟨List.replicate 2 (.fin [.bool false, .bool true]), []⟩
  let shape := Sv.pick [.cell 0] [.cell 1]
  let x : Ctx := ⟨cube, []⟩
  let h : Hint := { shape, cube, q := prog, preds := [] }
  let j ← Probe.jobOf { c with base := { c.base with prog } } h {} {} "own"
  let some w ← (whyTrue x .model 0 shape none none).run j | throw (.userError "lost an optional row")
  unless w.check j.T [] x .model 0 true shape do throw (.userError "misordered presence cases")
  if (← (whyTrue x .model 1 shape none none).run j).isSome then
    throw (.userError "ignored a present false row")

-- Make the traversal order observable without a timeout. A present row
-- immediately refutes the goal. The other branch would request a new
-- quotient cell and restart the search. Disable the flat fallback here.
private def presentFirst (c : Context) : IO Unit := do
  let cube : Cube := ⟨[.fin [.bool false, .bool true], .int], [⟨0, [(-1, 1)]⟩]⟩
  let h : Hint := { shape := .cell 0, cube, q := c.base.prog, preds := [] }
  let j ← Probe.jobOf c h {} { limit := 0 } "own"
  let divided := Core.op (.arith .div true 64) [.var 1, .lit (.int 2)]
  let expensive := Core.list [.op .eq [divided, .lit (.int 0)]]
  let search := fun a b =>
    (total .model (some true) ⟨cube, []⟩ budget [.cell 0, .cell 1] (.all (.ite (.var 0) a b) (.var 0))).run j
  if (← search (.list [no]) expensive).isSome then throw (.userError "proved a present false element")
  -- Swap the branches to establish that the quotient request is live.
  let .error _ ← (search expensive (.list [no])).toBaseIO
    | throw (.userError "did not inspect the present branch first")
  unless (← j.divided.get).isSome do throw (.userError "missing quotient request")

-- A failed speculative landing records a diagnosis. If ordinary
-- splitting then succeeds, the rejected branch must leave no failure.
private def retry (j : Job) (x : Ctx) (env : List Sv) (a : Act) : IO Unit := do
  let first ← IO.mkRef true
  let failed ← IO.mkRef none
  let g := { entering with land := fun y v => do
    if ← first.get then
      first.set false
      stop "reject first landing" y
    entering.land y v }
  let t ← (acting g x [] budget env a).run { j with failed }
  if (← first.get) || (← failed.get).isSome then
    throw (.userError "speculative landing was skipped or kept its failure")
  unless check j.T (lands j.c j.h []) noHoles deep x [] budget env a t do
    throw (.userError "retry did not replay")

-- A fresh subset is one finite cell. After taking that choice, reading
-- membership in the union can need just one bit of the old set.
private def unionChoice (j : Job) : IO Unit := do
  let keys := [V.int 1, .int 2, .int 3, .int 4]
  let cube : Cube := ⟨keys.map fun _ => .fin [.bool false, .bool true], []⟩
  let x : Ctx := ⟨cube, []⟩
  let old := Sv.pick ((List.range keys.length).map Bit.cell) (keys.map Sv.val)
  let domain := Core.lit (.list (F0.V11.subsets keys))
  let action := fun fallback => Act.any domain (.let_ (.op .union [.var 1, .var 0])
    (.ite (.op .mem [.lit (.int 1), .var 0]) (.ret yes) (.ret fallback)))
  let t ← (acting entering x [] budget [old] (action no)).run j
  retry j x [old] (action no)
  let replay := fun e => check j.T (lands j.c j.h []) noHoles deep x [] budget [old] (action e) t
  unless replay no do throw (.userError "the union choice did not replay")
  if replay (.op .head [.list []]) then throw (.userError "lost a choice with an absent member")
  let questions := (Cert.asks Land.asks t).length
  if questions > 9 then throw (.userError s!"asked {questions} questions for a single member of a union")

-- A later case on x moves ahead of the binding in replay. The fact x ≤ y
-- decides the guard on x - y, but need not decide it on 1 - y.
private def splitBeforeBinding (j : Job) : IO Unit := do
  let bits := Dom.fin [.int 0, .int 1]
  let x : Ctx := ⟨⟨[bits, bits], [⟨0, [(1, 0), (-1, 1)]⟩]⟩, []⟩
  let env := [Sv.cell 0, Sv.cell 1]
  let zero := Core.lit (.int 0)
  let diff := Core.op (.arith .sub true 64) [.var 0, .var 1]
  let split := fun i => Act.ite (.op .eq [.var i, zero]) (.ret yes) (.ret no)
  let body := Act.require (.op (.rel .le) [.var 0, zero]) (split 1)
  let prog := { j.c.base.prog with acts := [body] }
  let j := { j with c := { j.c with base := { j.c.base with prog } } }
  let actions := [("let", Act.let_ diff body), ("call", .call 0 [.var 0, diff]),
    ("continuation", .bind (.ret diff) body), ("match", .match_ false diff [(.bind, none, body)]),
    ("condition", .ite (.op (.rel .le) [.var 0, .var 1]) (split 0) (.ret no))]
  let mut failed := []
  for (name, a) in actions do
    let t ← (acting entering x [] budget env a).run j
    unless check j.T (lands j.c j.h []) noHoles deep x [] budget env a t do
      failed := name :: failed
  unless failed.isEmpty do
    throw (.userError s!"action after a split did not replay for {failed.reverse}")

-- Three enabled values all lead to the same return. The guard still has
-- to be defined on the fourth, even though it has no successor there.
private def sharedGuard (j : Job) : IO Unit := do
  let domain := Dom.fin [.int 0, .int 1, .int 2, .int 3]
  let x : Ctx := ⟨⟨[domain], []⟩, []⟩
  let env := [Sv.cell 0]
  let enabled := Core.op .mem [.var 0, .lit (.list [.int 0, .int 1, .int 2])]
  let a := Act.require enabled (.ret yes)
  let t ← (acting entering x [] budget env a).run j
  let accepts := check j.T (lands j.c j.h []) noHoles deep x [] budget env
  retry j x env a
  unless accepts a t do throw (.userError "shared guard did not replay")
  if t.splits 0 then throw (.userError "each enabled value repeated the same continuation")
  let broken := Core.ite enabled yes (.op .head [.list []])
  if accepts (.require broken (.ret yes)) t then throw (.userError "ignored a fault in the guard")
  let value := Core.op .eq [.var 0, .lit (.int 0)]
  let different := Act.require enabled (.ret value)
  let u ← (acting entering x [] budget env different).run j
  unless accepts different u do throw (.userError "lost a value-dependent continuation")

  -- Two local bindings can compute the same result for every enabled value.
  -- The second reads the first, and the return reads both.
  let bound := fun e => Act.require enabled
    (.let_ e (.let_ (.op .not [.var 0]) (.ret (.ite (.var 0) no (.var 1)))))
  let v ← (acting entering x [] budget env (bound yes)).run j
  unless accepts (bound yes) v do throw (.userError "guarded bindings did not replay")
  if accepts (bound (.op .head [.list []])) v then throw (.userError "ignored a fault in a binding")
  if v.splits 0 then throw (.userError "repeated the bound return for each enabled value")
  let w ← (acting entering x [] budget env (bound value)).run j
  unless accepts (bound value) w do throw (.userError "lost a value-dependent binding")

  -- A choice adds a local too. Keep its branches, but check them just once
  -- across the three old values that allow this step.
  let choose := fun vs => Act.require enabled (.any (.lit (.list vs))
    (.require (.var 0) (.let_ (.op .not [.var 0]) (.ret (.var 0)))))
  let picks := choose [.bool false, .bool true]
  let proof ← (acting entering x [] budget env picks).run j
  unless accepts picks proof do throw (.userError "guarded choice did not replay")
  if accepts (choose [.bool false]) proof then throw (.userError "accepted a different choice domain")
  if proof.splits 0 then throw (.userError "repeated the choice for each enabled value")

-- Matching selectors on a wide state must reduce without inspecting its domains.
example (c : Cube) : sameBits c [.cell 8, .cell 127] [.cell 8, .cell 127] = true := rfl

-- Only the selected element needs its membership bit reduced. The
-- disjunction guarding the other element can be arbitrarily large.
private def membership (n : Nat) : IO Nat := do
  let last := V.int (Int.ofNat (n - 1))
  let choices : Cube := ⟨.fin [.bool false, .bool true] :: .fin [.int (-1), last] ::
    (List.range n).map (fun i => .mark 1 [.int (Int.ofNat i)]), []⟩
  let c := choices.fix 1 (.int (-1))
  let flags := (List.range n).map (· + 2)
  let a := Sv.pick [.cell 0, .any flags] [.val (.int 4), .val (.int 9)]
  let before ← IO.getNumHeartbeats
  let .ok (.cell 0) := sMem c [.val (.int 4), a] | throw (.userError "lost the symbolic member")
  let cost := (← IO.getNumHeartbeats) - before
  let .ok (.val (.bool false)) := sMem c [.val (.int 9), a] | throw (.userError "missed an absent member")
  let .ok (.val (.bool true)) := sMem (choices.fix 1 last) [.val (.int 9), a]
    | throw (.userError "missed a membership mark")
  let .ok (.val (.bool false)) := sMem c [.val (.int 3), a] | throw (.userError "invented a key")
  -- A second occurrence could make the first answer wrong.
  let repeated := Sv.pick [.cell 0, .lit true] [.val (.int 4), .val (.int 4)]
  let .need _ := sMem c [.val (.int 4), repeated] | throw (.userError "ignored a duplicate key")
  return cost

-- Each flag is the next cell. Reading from the head for every flag
-- makes a single selection quadratic in the width of the state.
private def selections : IO Unit := do
  let n := 4096
  let wide : Cube := ⟨List.replicate n (.fin [.bool false]), []⟩
  let row := Sv.pick ((List.range n).map Bit.cell) (List.replicate n (.cell n))
  let some (.list []) := row.known wide
    | throw (.userError "read an unselected value in a wide row")
  -- Reuse the current cell, skip an absent payload, then move back.
  -- Both a mark and a disjunction need the original domain list.
  let c : Cube := ⟨[.fin [.bool true], .any, .fin [.bool false], .mark 0 [.bool true]], []⟩
  let s := Sv.pick [.cell 2, .cell 2, .cell 3, .any [0], .cell 0]
    [.cell 1, .cell 1, .val (.int 3), .val (.int 4), .val (.int 5)]
  let some (.list [.int 3, .int 4, .int 5]) := s.known c
    | throw (.userError "wrong values after moving the domain cursor")

def main : IO Unit := do
  selections
  let _ ← membership 1
  let short ← membership 2
  let long ← membership 512
  unless long < 2 * short do
    throw (.userError s!"an unrelated membership bit cost {long} vs {short} heartbeats")
  let c : Context := ⟨⟨.full, ⟨[], [], []⟩, 0, [], .bool, false, false, none, []⟩, []⟩
  let cube : Cube := ⟨[.fin [.bool false, .bool true]], []⟩
  let ev := fun n => sev c.base.prog cube n [.cell 0]
  for e in [Core.lit (.int 7), .var 0] do
    let .need .stuck := ev 0 e | throw (.userError "evaluated an expression without fuel")
  let .ok (.val (.int 7)) := ev 1 (.lit (.int 7)) | throw (.userError "lost a literal at fuel one")
  let .ok (.cell 0) := ev 1 (.var 0) | throw (.userError "lost a symbolic local at fuel one")
  let .need .stuck := ev 1 (.var 1) | throw (.userError "read past the local environment")
  -- Two occurrences of a key contribute one membership bit. Comparing
  -- that set with itself must not require choosing either occurrence.
  let bits : Cube := ⟨List.replicate 3 (.fin [.bool false, .bool true]), []⟩
  let slot := fun i => Sv.pick [(Bit.cell 0).join (.cell i)] [.val (.int 5)]
  unless bits.equal (slot 1) (slot 1) do throw (.userError "a shared membership test required a split")
  if bits.equal (slot 1) (slot 2) then throw (.userError "ignored the second membership bit")
  -- Different selectors can still agree once the first bit is true.
  let fixed := bits.fix 0 (.bool true)
  unless sameSlots fixed (fixed.same sameDepth) (slot 1) (slot 2) do
    throw (.userError "lost equality after fixing a bit")
  -- A set of records may have a fixed key universe but a symbolic id.
  -- The first flag rules out the first key. A positional match
  -- would stop there instead of asking about the second key's id.
  let key := fun flag id => Sv.val (.con 0 [.bool flag, .int id])
  let pat := Sv.pick [.cell 0, .cell 1] [key false 0, key true 2]
  let returned := Sv.list [.con 0 [.val (.bool true), .cell 0]]
  let fit := fun c => fitting c pat returned #[none, none]
  let .need (.ask _) := fit ⟨[.int], []⟩ | throw (.userError "unresolved record id")
  let .ok slots := fit ⟨[.fin [.int 2]], []⟩ | throw (.userError "lost fixed key")
  unless slots == #[some (bool false), some (bool true)] do throw (.userError "wrong membership")
  let .fault := fit ⟨[.fin [.int 1]], []⟩ | throw (.userError "accepted a gap between keys")
  let same := Core.op .eq [.lit (.int 7), .lit (.int 7)]
  let .need .stuck := ev 1 same | throw (.userError "an operator skipped its argument fuel")
  let .ok (.val (.bool true)) := ev 2 same | throw (.userError "lost a decided equality")
  let h : Hint := { shape := .cell 0, cube, q := c.base.prog, preds := [] }
  -- The first unresolved operand wins, even if a later one would fault.
  let operand := fun (e : Core) => match e with
    | .var 0 => (Sx.need (.split 0) : Sr)
    | .var _ => .fault
    | _ => .ok (bool true)
  let .need .stuck := sOperator cube operand .eq []
    | throw (.userError "accepted equality without operands")
  let .ok (.val (.bool true)) := sOperator cube operand .eq [yes, yes]
    | throw (.userError "lost a resolved binary equality")
  let .need (.split 0) := sOperator cube operand .eq [.var 0, .var 1]
    | throw (.userError "a later operand hid a split")
  let .fault := sOperator cube operand .eq [.var 1, .var 0]
    | throw (.userError "a later operand hid a fault")
  let .ok (.val (.bool false)) := sOperator cube operand .not [yes]
    | throw (.userError "lost a unary result")
  let put := Core.op .put [.lit (.list []), .lit (.int 1), no]
  let .ok (.list [.con 0 [.val (.int 1), .val (.bool false)]]) := sev c.base.prog cube budget [] put
    | throw (.userError "lost a three-argument map update")
  let j ← Probe.jobOf c h {} {} "step"
  sharedGuard j
  splitBeforeBinding j
  clauses c { own := 4096 }
  rows c
  optionalRow c
  presentFirst c
  clauses c {}
  alternatives j
  repeatedBounds j
  wider j
  splitAfterReturn j
  unionChoice j
  let both : Ctx := ⟨cube, []⟩
  let one := both.assume ⟨.model, budget, [.cell 0], .var 0, true⟩
  for (x, cost) in [(both, 3), (one, 2)] do
    for n in List.range (cost + 1) do
      match ← (casesUpTo n decided x).run j with
      | none => if n == cost then throw (.userError s!"refused at the exact budget {cost}")
      | some t =>
        if n < cost then throw (.userError s!"accepted at {n} instead of {cost}")
        unless Case.check j.T (fun y _ => (y.cube.value 0).isSome) deep x t do
          throw (.userError "the certificate does not decide every live leaf")
  let some t ← (casesUpTo 2 decided one (prune := true)).run j | throw (.userError "pruning failed")
  let [y] := leavesOf j.T one t | throw (.userError "expected exactly one possible value")
  let some (.bool true) := y.cube.value 0 | throw (.userError "kept the impossible value")
  -- A satisfied source clause still occupies a slot. Reusing the refutation
  -- with an extra local guard must still name the clause that excludes false.
  let trivial : Hyp := ⟨.model, budget, [], .lit (.bool true), true⟩
  let src := one.assume trivial
  let checks := SourceChecks.mk src.hyps.length (src.hyps.map (sourceTest j.T cube)) (← IO.mkRef {})
  -- Force a collision with the live child. The false child's refutation
  -- must not prune true, even if both keys have the same hash.
  let collision : SourceKey := ⟨hash (cube.fix 0 (.bool true)), cube.fix 0 (.bool false)⟩
  checks.saved.modify (·.insert collision (some (.vacuous 1)))
  for x in [src, src.assume trivial] do
    let some tree ← (casesUpTo 2 decided x (prune := true)).run { j with checks := some checks }
      | throw (.userError "source clause failed to prune at the exact budget")
    unless Case.check j.T (fun y _ => y.cube.value 0 matches some (.bool true)) deep x tree do
      throw (.userError "the source refutation did not replay with its local guards")
  -- The call and two bindings leave a symbolic cell, decided only in the
  -- children. With one less fuel the final variable cannot refute either child.
  let body := Core.let_ (.lit (.bool false)) (.let_ (.var 1) (.var 0))
  let j := { j with h := { h with q := { h.q with funcs := [body] } } }
  for (fuel, live) in [(4, 1), (3, 2)] do
    let x := both.assume ⟨.hint, fuel, [.cell 0], .call 0 [.var 0], true⟩
    let checks := SourceChecks.mk 1 (x.hyps.map (sourceTest j.T cube)) (← IO.mkRef {})
    let some tree ← (casesUpTo 3 decided x (prune := true)).run { j with checks := some checks }
      | throw (.userError "could not decide the wrapped cell")
    unless (leavesOf j.T x tree).length == live && Case.check j.T (fun _ _ => true) deep x tree do
      throw (.userError s!"wrong source refutation at fuel {fuel}")
  IO.println "case budgets and pruned values passed"
