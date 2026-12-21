import ChainGraphs

namespace B1.V1.Pass.Tests
open Surface F0029
open Example (invocation roots useSize)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 80

-- Supply constructor evidence for the written syntax only. Both
-- placements use the same proof and each graph retains its own spans.
local macro "lowerChain" h:term : tactic => `(tactic|
  (apply Static.apply $h
   · intro decl mem
     cases List.mem_singleton.mp mem
     exact .tail (.cond (.lt (.path _ _ _) (.path _ _ _)) (.path _ _ _) (.path _ _ _))
   · intro arg mem
     rcases List.mem_cons.mp mem with hit | later
     · cases hit
       exact .path _ _ _
     · cases List.mem_singleton.mp later
       exact .int _ _))

theorem implFirst : front.proven := by lowerChain frontInputs
theorem implLast : back.proven := by lowerChain backInputs

theorem faultChain : strict.proven := by
  apply Static.apply faultInputs
  · intro decl mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact .tail (.path _ _ _)
    · cases List.mem_singleton.mp later
      exact .tail (.path _ _ _)
  · intro arg mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact .int _ _
    · cases List.mem_singleton.mp later
      exact .cond (.path _ _ _) (.sub (.int _ _) (.sub (.int _ _) (.int _ _))) (.int _ _)

variable {g : Graph}

-- Compare the cost derived inside the chain theorem to the original
-- helper and method roots, keeping the position in the scheduled uses.
def Below (d : Data g) (size : Size) :=
  ∃ pre b a l prior qs, Prepared d.base l d.ctx pre b a d.site prior qs ∧
    b.fn = d.fn ∧ callSize a.size qs = size ∧ (roots d.h).isSome ∧ size ∉ (roots d.h).getD [] ∧
    ∃ more, d.q.reading.uses = pre.flatMap Entry.uses ++
      (⟨.helper,d.site.id.span,a.signature.1⟩ :: more)

theorem below {d : Data g} {size} (ok : d.proven)
    (measured : ((chargeHelpers d.previous []).bind fun table =>
      measure table 241 false true d.site.expr) = some size)
    (existsRoots : (roots d.h).isSome) (outside : size ∉ (roots d.h).getD []) : Below d size := by
  obtain ⟨_,_,pre,b,l,a,prior,qs,_,_,_,_,fn,prices,p,_,_,_,_,_,refs,_⟩ := ok
  rw [prices,Option.bind_some,p.use.measured,Option.some.injEq] at measured
  exact ⟨pre,b,a,l,prior,qs,p,fn,measured,existsRoots,outside,refs⟩

theorem frontBelow : Below front useSize := below implFirst (by rfl') (by rfl') (by decide +kernel)
theorem backBelow : Below back useSize := below implLast (by rfl') (by rfl') (by decide +kernel)
theorem strictBelow : Below strict ⟨6,0,6,15⟩ := below faultChain (by rfl') (by rfl') (by decide +kernel)

def placement (d : Data g) (first : Bool) (decl use : Nat) : Bool := Id.run do
  let [.struct _,x,_,z,.model _] := d.h.items | return false
  let .impl _ := (if first then x else z) | return false
  let [f] := d.previous | return false
  let l := d.q.reading.layout
  return f.name.text == "lower" && f.name.span.lo == decl && f.name.span.hi == decl + 5 &&
    d.fn.name.text == "cap" && d.site.id.text == "lower" &&
    d.site.id.span.lo == use && d.site.id.span.hi == use + 5 &&
    agrees g invocation.model l && cross g invocation l && accepts g invocation l == !first

theorem boundary : placement front true 193 288 ∧ placement back false 32 127 := by decide +kernel

end B1.V1.Pass.Tests
