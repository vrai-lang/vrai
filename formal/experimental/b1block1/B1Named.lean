import B1Fuel
import B1Cross

/- A necessary gate for an enabled named failure. Each representation
   supplies its own last-step check. All inputs to replay come from a
   single chronological IR trace, with no caller-provided second trace. -/
namespace B1.Named
open F0029 F0029.RustSearch Pipeline

private theorem raw_last {ir i} : ∀ {v ws}, Path ir i v ws →
    ∃ w ys, (v :: ws).getLast? = some w ∧ ir.successors w = .ok ys
  | v, [], h => by
    obtain ⟨ys,ok⟩ := (show FirstFalse ir v i from h).step
    exact ⟨v,ys,rfl,ok⟩
  | _, _ :: _, ⟨_,_,h⟩ => by
    obtain ⟨w,ys,last,ok⟩ := raw_last h
    exact ⟨w,ys,by simpa [List.getLast?_cons_cons] using last,ok⟩

def RawFault (ir : SpockIR.Ctx) (xs : List SpockIR.Val) : Prop :=
  ∃ v e, xs.getLast? = some v ∧ ir.successors v = .error e

theorem raw_refuses {ir xs} (bad : RawFault ir xs) (i : Nat) : replayB ir i xs = false := by
  obtain ⟨v,e,last,err⟩ := bad
  apply Bool.eq_false_iff.mpr
  intro h
  cases xs with
  | nil => cases last
  | cons _ _ =>
    obtain ⟨w,ys,atEnd,ok⟩ := raw_last (replay_ok h).1.2.2
    rw [last] at atEnd
    cases atEnd
    rw [err] at ok
    contradiction

abbrev Trace := List TypedTLA.Val

def CoreFault (m : Model) (tr : Trace) : Prop :=
  ∃ v, tr.head? = some v ∧ (m.evA (Model.env v) m.next).2 = true

-- The stock translated predicate replay alone can pass on a final fault.
def translated (m : Model) (tr : Trace) (j : Nat) : Bool :=
  Witness.replayNamedInvC m tr j &&
    tr.head?.any fun v => !(m.evA (Model.env v) m.next).2

theorem translated_refuses {m tr} (bad : CoreFault m tr) (j : Nat) :
    translated m tr j = false := by
  obtain ⟨v,last,err⟩ := bad
  simp [translated,last,err]

variable {g : _root_.Surface.Graph} {name : String} {c : Machine.Checked g name}

theorem finite_refuses {tr} (bad : CoreFault c.model tr) (i j : Nat) (a b : String) :
    Finite.accepts c (.failure (.invariant i j a b) tr) = false := by
  obtain ⟨v,last,err⟩ := bad
  have diag : Finite.diagnose c v = some .stepFault := by simp [Finite.diagnose,err]
  simp [Finite.accepts,last,diag]

-- For the producer's own machine semantics there is an actual step
-- correspondence. This equality says nothing about IR or SourceSem.
theorem machine_fault {tr : Trace} {v} (last : tr.head? = some v)
    (err : (c.source.successors v).2 = true) : CoreFault c.model tr :=
  ⟨v,last,by rw [c.successors,err]⟩

def SourceFault (g : _root_.Surface.Graph) (name : String) (ss : List SourceSem.Val) : Prop :=
  ∃ ctx starts v candidates, SourceSem.load g name = .ready ctx starts ∧
    ss.getLast? = some v ∧ SourceSem.step ctx v = .done candidates true

theorem source_refuses {ss} (bad : SourceFault g name ss) (j : Nat) :
    SourceSem.checkReported g name ss (.predicateFalse j) = false := by
  obtain ⟨ctx,starts,v,ys,loaded,last,err⟩ := bad
  apply Bool.eq_false_iff.mpr
  intro h
  have r := (SourceSem.checkReported_sound h).1
  unfold SourceSem.Replay at r
  rw [loaded] at r
  cases ss with
  | nil => cases last
  | cons _ _ =>
    obtain ⟨w,atEnd,diag⟩ := SourceSem.path_last r.2
    rw [last] at atEnd
    cases atEnd
    unfold SourceSem.diagnose at diag
    rw [err] at diag
    simp only [ite_true] at diag
    split at diag <;> cases diag

def trace (ir : SpockIR.Ctx) (xs : List SpockIR.Val) := (coreRows ir.prog xs).reverse

def four (c : Machine.Checked g name) (ir : SpockIR.Ctx) (xs : List SpockIR.Val)
    (i j : Nat) (a b : String) : Bool :=
  replayB ir i xs && translated c.model (trace ir xs) j &&
  Finite.accepts c (.failure (.invariant i j a b) (trace ir xs)) &&
  (sourceRows ir.prog xs).any fun ss => SourceSem.checkReported g name ss (.predicateFalse j)

variable {ir : SpockIR.Ctx} {xs : List SpockIR.Val} {i j : Nat} {a b : String}

theorem refuses (bad : RawFault ir xs ∨ CoreFault c.model (trace ir xs) ∨
    ∃ ss, sourceRows ir.prog xs = some ss ∧ SourceFault g name ss) :
    four c ir xs i j a b = false := by
  rcases bad with r | t | ⟨ss,h,s⟩
  · simp [four,raw_refuses r]
  · simp [four,translated_refuses t]
  · simp [four,h,source_refuses s]

-- No provider parameter to swap out. Keep both the independent scope
-- check and the outer order check in addition to the comparison.
def check {call : Scope.Invocation} (c : Machine.Checked g call.model)
    (l : Layout) (ir : SpockIR.Ctx) (xs : List SpockIR.Val) (i : Nat) : Bool :=
  accepts g call l && CertifiedRun.continuationFree ir.prog &&
  ir.prog.model.name == call.model && ir.prog.model.deadlock && c.model.deadlock &&
  Finite.ready c && Fuel.profile.test ir c.model &&
  (l.sites[i]?).any fun r =>
    match r.written.key with
    | [a,b] => four c ir xs i r.physical a b
    | _ => false

variable {call : Scope.Invocation} {d : Machine.Checked g call.model} {l : Layout}

theorem required (ok : check (call := call) d l ir xs i = true) :
    Agreement g call.model l ∧ B1Feas.Rows.Compared Fuel.profile ir d.model ∧
    ∃ r a b ss, l.sites[i]? = some r ∧ atSlot l i r ∧ r.written.key = [a,b] ∧
      replayB ir i xs = true ∧
      Witness.replayNamedInvC d.model (trace ir xs) r.physical = true ∧
      Finite.accepts d (.failure (.invariant i r.physical a b) (trace ir xs)) = true ∧
      sourceRows ir.prog xs = some ss ∧
      SourceSem.checkReported g call.model ss (.predicateFalse r.physical) = true := by
  simp only [check,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨ac,order⟩,_⟩,_⟩,_⟩,_⟩,test⟩,r,hit,pass⟩ := ok
  obtain ⟨⟨read,hr,eq⟩,_,ag⟩ := accepts_sound ac
  obtain ⟨_,_,_,_,ord⟩ := scope_header hr
  rw [eq] at ord
  refine ⟨ag,⟨order,test⟩,r,?_⟩
  split at pass
  · next a b key =>
      simp only [four,translated,Bool.and_eq_true,Option.any_eq_true] at pass
      obtain ⟨⟨⟨raw,trans,_⟩,fin⟩,ss,rows,src⟩ := pass
      exact ⟨a,b,ss,hit,ordered_at ord hit,key,raw,trans,fin,rows,src⟩
  · contradiction

theorem check_refuses (bad : RawFault ir xs ∨ CoreFault d.model (trace ir xs) ∨
    ∃ ss, sourceRows ir.prog xs = some ss ∧ SourceFault g call.model ss) :
    check (call := call) d l ir xs i = false := by
  unfold check
  cases l.sites[i]? with
  | none => simp
  | some r =>
    simp only [Option.any_some]
    split <;> simp [refuses bad]

end B1.Named
