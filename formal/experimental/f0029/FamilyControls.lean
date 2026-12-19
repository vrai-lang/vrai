import FamilyReaders

/- Reader-only controls. The graph needs no declarations or action bodies:
the production resolver and setting readers run before body checking. -/
namespace F0029.Family.Controls
open _root_.Surface

private def ref (member : String) (lo : Nat) : Expr :=
  let span : Span := ⟨lo,lo+4⟩
  .mk (.path ⟨[⟨"S",span⟩,⟨member,span⟩],span⟩) span

private def model (name : String) (rs : List Expr) : Item :=
  .model ⟨⟨name,default⟩,none,[
    .atoms ⟨"A",default⟩ [⟨"a1",default⟩] default,
    .set ⟨"init",default⟩ (ref "start" 1) default,
    .set ⟨"next",default⟩ (ref "step" 6) default,
    .set ⟨"invariants",default⟩ (.mk (.seq rs) default) default],default⟩

private def graph : Graph :=
  ⟨"sample", ".", ["other","selected"], [],
    [⟨"sample",none,⟨[model "other" [ref "x" 11],
      model "selected" [ref "x" 21,ref "y" 27,ref "x" 33]]⟩⟩]⟩

-- The second copy of x is a separate occurrence. Changing the middle
-- request, permuting the same multiset, or deduplicating must all fail.
theorem discrimination :
    matchesKeys graph "selected" [("S","x"),("S","y"),("S","x")] = true ∧
    matchesKeys graph "selected" [("S","x"),("S","z"),("S","x")] = false ∧
    matchesKeys graph "selected" [("S","y"),("S","x"),("S","x")] = false ∧
    matchesKeys graph "selected" [("S","x"),("S","y")] = false ∧
    matchesKeys graph "other" [("S","x"),("S","y"),("S","x")] = false := by
  decide +kernel

run_cmd Induction.audit ``discrimination
end F0029.Family.Controls
