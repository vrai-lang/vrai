import B1ViolationSite

namespace B1.V1.Violation
open Surface F0029 Receiver SetupProof Production Safety

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ row : State (columns h.state)}
  {p : Machine.Program} {ts : List Machine.Term} {k : Machine.Checked g c.model}

-- Core traces are newest first. A single sequence of rows determines
-- both views, including the position and multiplicity of every repeat.
def Projects (cs : Columns) (name : String) (tr : List TypedTLA.Val) (ss : List SourceSem.Val) : Prop :=
  ∃ rows : List (State cs), (∀ r ∈ rows, Receiver.Matches r) ∧
    rows.map value = tr ∧ (rows.map (record name)).reverse = ss

theorem Projects.unique {cs name tr ss tt} (a : Projects cs name tr ss)
    (b : Projects cs name tr tt) : ss = tt := by
  obtain ⟨xs,l,rfl,rfl⟩ := a
  obtain ⟨ys,r,eq,rfl⟩ := b
  suffices xs = ys by rw [this]
  induction xs generalizing ys with
  | nil => exact (List.map_eq_nil_iff.mp eq).symm
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj eq
      rw [Bridge.valueInj (r _ List.mem_cons_self) (l _ List.mem_cons_self) head,
        ih (fun _ m => l _ (List.mem_cons_of_mem _ m)) ys (fun _ m => r _ (List.mem_cons_of_mem _ m)) tail]

private theorem project {tr} (rel : Bridge.Correspondence fr σ k.model.Init k.model.Next)
    (trace : Pipeline.IsTrace k.model tr) :
    ∃ rows : List (State (columns h.state)), (∀ r ∈ rows, Receiver.Matches r) ∧
      rows.map value = tr := by
  have all := Pipeline.isTrace_reachable trace
  clear trace
  induction tr with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons x xs ih =>
    obtain ⟨r,valid,rfl,_⟩ := rel.backward _ (all _ List.mem_cons_self)
    obtain ⟨rs,rest,rfl⟩ := ih (fun _ m => all _ (List.mem_cons_of_mem _ m))
    exact ⟨r :: rs, List.forall_mem_cons.mpr ⟨valid,rest⟩,rfl⟩

private theorem clean {m v} (ok : Pipeline.badAt m v = false) : m.Local v := by
  simpa [Pipeline.badAt,Pipeline.Model.Local,Pipeline.Model.Holds,Pipeline.Model.NotDead,
    Pipeline.isTrue_iff,and_assoc] using ok

-- The accumulator is an already justified suffix, starting just
-- after row. Reachability is used only for finding encodings. The
-- trace itself must supply each Next, even for repeated rows.
private theorem rewind {rows : List (State (columns h.state))} {acc f}
    (d : Plan g c h q u fr σ p ts) (planEq : k.source.plan = p)
    (first : k.model.evA (fun _ => none) k.model.init = ([value σ],false))
    (rel : Bridge.Correspondence fr σ k.model.Init k.model.Next)
    (valid : Receiver.Matches row) (all : ∀ t ∈ rows, Receiver.Matches t)
    (trace : Pipeline.IsTrace k.model (value row :: rows.map value))
    (good : (rows.map value).all (fun w => !Pipeline.badAt k.model w) = true)
    (suffix : SourceSem.Path (PreLoad.ctx fr) f (record fr.state.name.text row) acc) :
    ∃ rest, (rows.map (record fr.state.name.text)).reverse ++ (record fr.state.name.text row :: acc) =
        PreLoad.start fr σ :: rest ∧
      SourceSem.Path (PreLoad.ctx fr) f (PreLoad.start fr σ) rest := by
  induction rows generalizing row acc with
  | nil =>
    rw [List.map_nil,Pipeline.IsTrace,Pipeline.Model.Init,first] at trace
    have eq := Bridge.valueInj valid d.load.same (List.mem_singleton.mp trace)
    subst row
    exact ⟨_,rfl,suffix⟩
  | cons t ts ih =>
    rw [List.map_cons,Pipeline.IsTrace] at trace
    simp only [List.map_cons,List.all_cons,Bool.and_eq_true,Bool.not_eq_true'] at good
    obtain ⟨same,more⟩ := List.forall_mem_cons.mp all
    have prefixOK := (localAgreement d planEq same).mpr (clean good.1)
    have actual := (rel.edge t row same valid).mpr trace.2
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (acc := record fr.state.name.text row :: acc) same more trace.1 good.2
      ⟨prefixOK,actual,suffix⟩

private theorem checkedPath {ctx f v ws} (path : SourceSem.Path ctx f v ws) :
    SourceSem.pathB ctx f v ws = true := by
  induction ws generalizing v with
  | nil => simpa [SourceSem.pathB,SourceSem.Path] using path
  | cons w ws ih =>
    rw [SourceSem.Path] at path
    simp only [SourceSem.pathB,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨path.1,path.2.1⟩,ih path.2.2⟩

variable {i j : Nat} {a b : String} {tr : List TypedTLA.Val}

theorem reconstruct (d : Plan g c h q u fr σ p ts) (planEq : k.source.plan = p)
    (first : k.model.evA (fun _ => none) k.model.init = ([value σ],false))
    (rel : Bridge.Correspondence fr σ k.model.Init k.model.Next)
    (ready : Finite.ready k = true)
    (accepted : Finite.accepts k (.failure (.invariant i j a b) tr) = true) :
    Site h q u fr k i j a b ∧
      ∃ ss, Projects (columns h.state) h.state.name.text tr ss ∧
        SourceSem.checkReplay g c.model ss (.predicateFalse j) = true := by
  have result := (Finite.certify k _ ready accepted).result
  unfold Finite.Meaning at result
  obtain ⟨trace,_,prefixOK,last,_⟩ := result
  obtain ⟨rs,all,rfl⟩ := project rel trace
  cases rs with
  | nil => cases last
  | cons r rs =>
    have valid := List.forall_mem_cons.mp all
    have endPoint := (named (i := i) (j := j) (a := a) (b := b) d planEq valid.1).mp last
    obtain ⟨rest,order,path⟩ := rewind (acc := []) (f := .predicateFalse j) d planEq first rel
      valid.1 valid.2 trace prefixOK endPoint.1
    refine ⟨endPoint.2,PreLoad.start fr σ :: rest,⟨r :: rs,all,rfl,?_⟩,?_⟩
    · rw [congrArg (fun x => x.name.text) d.load.selection.state.symm,List.map_cons,List.reverse_cons]
      exact order
    · unfold SourceSem.checkReplay
      rw [d.load.ready]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨List.mem_cons_self,checkedPath path⟩

#print axioms Projects.unique
#print axioms reconstruct
end B1.V1.Violation
