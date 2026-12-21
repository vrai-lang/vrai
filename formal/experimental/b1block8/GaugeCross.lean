import GaugePrefix

namespace B1.V1.Receiver.Gauge
open Surface F0029

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 80

private def early := (globals d.h.items)[0]'(by decide +kernel)
private def later := (globals d.h.items)[2]'(by decide +kernel)
private def cheap := ((prices d.h).lookup "copy").get (by decide +kernel)

private def lookup (l : Machine.Layout) (k : String) := l.functions.find? (·.key == k)

-- A distinguishing observation on the actual compiled bodies. Evaluating
-- this control never supplies evidence to the compiler or the call proof.
private def adds : Block → Bool
  | .mk _ (.mk (.binary .add _ _) _) _ => true
  | _ => false

private def probe (t : Machine.Term) :=
  t.evalIn 0 (fun _ => none) (TypedTLA.ValEnv.extend (fun _ => none) "amount" (.int 7))

def contrast {l} (x y z : Machine.Function) :=
  lookup l "early" = some x ∧ lookup l "later" = some y ∧ lookup l "copy" = some z ∧
  x.params = y.params ∧ x.result = y.result ∧ x.params = z.params ∧ x.result = z.result ∧
  probe x.body = .ok (.int 14) ∧ probe y.body = .ok (.int 5)

private theorem actual {l} (first : Pass.first d.l (globals d.h.items) = .ok (l,[])) :
    ∃ x y z, contrast (l := l) x y z := by
  let out := (Pass.first d.l (globals d.h.items)).toOption.get (by decide +kernel)
  have eq : Pass.first d.l (globals d.h.items) = .ok out := by rfl'
  cases (Prod.mk.inj (Except.ok.inj (eq.symm.trans first))).1
  exact ⟨(lookup out.1 "early").get (by decide +kernel),
    (lookup out.1 "later").get (by decide +kernel),
    (lookup out.1 "copy").get (by decide +kernel),
    by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl'⟩

-- Restore the original key, parameters and result on a body swap.
-- Swapping an equal charge is invisible, so also try a shorter helper
-- of the very same signature, keeping the original code intact.
theorem crossed :
    ∃ xs last a prior code y z,
      Pass.Finished d.l xs (globals d.h.items) last ∧
      a.fn = early ∧ Pass.Listed d.ctx xs last a prior (a.code code) ∧
      contrast (l := last) (a.code code) y z ∧
      (Pass.table xs).lookup "later" = some a.size ∧
      (Pass.table xs).lookup "copy" = some cheap ∧ cheap ≠ a.size ∧
      ¬ Pass.Listed d.ctx xs last a prior (a.code y.body) ∧
      ¬ Pass.Listed d.ctx xs last {a with fn := {a.fn with body := later.body}} prior (a.code code) ∧
      ¬ Pass.Listed d.ctx xs last {a with size := cheap} prior (a.code code) := by
  obtain ⟨xs,last,src,done,_⟩ := call
  obtain ⟨_,load⟩ := input.ready
  have present : early ∈ xs.map Pass.Entry.fn := by
    rw [src.original]
    exact List.mem_of_getElem? (i := 0) (by rfl')
  obtain ⟨a,mem,fn⟩ := List.mem_map.mp present
  obtain ⟨_,_,prior,code,_,_,_,row⟩ :=
    Free.listed src load done (Free.entries src input.bound load d.l) mem
  have key : a.key = "early" := by rw [Pass.Entry.key,fn]; rfl'
  have found : lookup last "early" = some (a.code code) := by rw [← key]; exact row.found
  obtain ⟨x,y,z,obs⟩ := actual done.firstPass
  cases Option.some.inj (obs.1.symm.trans found)
  have tab : prices d.h = Pass.table xs := by rw [prices,src.charges]; rfl
  have cost := row.cost
  rw [key,← tab] at cost
  have equal : (prices d.h).lookup "later" = (prices d.h).lookup "early" := by rfl'
  have ne : cheap ≠ a.size := by
    have h : (prices d.h).lookup "early" ≠ some cheap := by decide +kernel
    exact fun eq => h (by rw [eq]; exact cost)
  refine ⟨xs,last,a,prior,code,y,z,done,fn,row,obs,by rw [← tab,equal,cost],
    by rw [← tab]; rfl',ne,?_,?_,?_⟩
  · intro bad
    have same := congrArg (fun f => probe f.body) (Option.some.inj (row.found.symm.trans bad.found))
    obtain ⟨_,_,_,_,_,_,_,one,two⟩ := obs
    change probe code = probe y.body at same
    change probe code = _ at one
    rw [one,two] at same
    contradiction
  · intro bad
    have hit : SourceSem.function? d.ctx a.key = some {a.fn with body := later.body} := bad.original
    have eq := congrArg FnItem.body (Option.some.inj (row.original.symm.trans hit))
    change a.fn.body = later.body at eq
    rw [fn] at eq
    have impossible : true = false := congrArg adds eq
    contradiction
  · intro bad
    exact ne (Option.some.inj (bad.cost.symm.trans row.cost))

end B1.V1.Receiver.Gauge
