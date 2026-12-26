import SymHint
import SymSpan

/-!
# Closing an impossible integer case in the progress writer

Rational elimination can leave a fractional solution for an integer, for instance when a
remainder fixes a quotient between two consecutive integers. Interval propagation suggests
where to split. Only the ordinary checked refutations of both children justify the split.
This module belongs to the untrusted writer.
-/

namespace F0.V11.Sym.Make

def integerSplit (x : Ctx) : Make (Option (Case Empty)) := do
  let bounds := General.spansOf x.cube
  unless General.empty x.cube bounds do return none
  for (dom, i) in x.cube.doms.zipIdx do
    let .int := dom | continue
    let (lo, hi) := bounds[i]?.getD (none, none)
    for top in hi.toList ++ lo.toList.map (· - 1) do
      let m := Move.ask ⟨-top, [(1, i)]⟩
      let some [a, b] := m.open (← job).T x | continue
      let some left ← dead a | continue
      let some right ← dead b | continue
      return some (.move m [.move left [], .move right []])
  return none

end F0.V11.Sym.Make
