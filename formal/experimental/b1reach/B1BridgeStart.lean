import B1BridgeRows

namespace B1.V1.Bridge
open Surface F0029 Receiver SetupProof Actions

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {u : Frame.Input} {cs : Columns} {σ τ : State cs}

-- Endpoint validation can stop or defer to the initializer. In particular
-- it cannot itself have supplied the singleton in Loaded.ready.
private theorem noStart {ctx starts} (ts) :
    SourceSem.checkBounds ts ≠ some (.ready ctx starts) := by
  induction ts with
  | nil => simp [SourceSem.checkBounds]
  | cons t ts ih =>
    rcases t with ⟨kind,sp⟩
    cases kind <;> first | exact ih | rw [SourceSem.checkBounds]; split <;> first | exact ih | simp

-- Multiplicity comes from the independent pre-load proof, before dedup.
-- Determinism of loading only identifies the two already-singleton rows.
theorem singleton {row} (s : Formed g c h q) (room : Within q.cost)
    (ok : LoadProof.Loaded g c h q u fr row) :
    SourceSem.runBody (PreLoad.ctx fr) none fr.init =
      .done [record fr.state.name.text row] false := by
  obtain ⟨constants,r,same,run⟩ := PreLoad.beforeLoad s room ok.selection
  have ready := ok.ready
  have empty : SourceSem.constOrder fr.consts = [] := by rw [ok.selection.constants]; rfl
  simp only [SourceSem.load,ok.read,constants] at ready
  cases check : SourceSem.checkBounds (SourceSem.boundTypes fr) with
  | some result =>
    simp only [check,Option.orElse] at ready
    subst result
    exact absurd check (noStart _)
  | none =>
    simp only [check,empty,ok.matchesFrame.2.1,SourceSem.checkConstBounds,
      SourceSem.checkAssumptions,Option.orElse,run] at ready
    have eq : [PreLoad.start (h := h) fr r] = [PreLoad.start (h := h) fr row] :=
      (SourceSem.Loaded.ready.inj ready).2
    have sameRow := recordInj (owner := fr.state.name.text) same ok.same (List.cons.inj eq).1
    subst r
    exact run

structure Origin (g : Graph) (c : _root_.Scope.Invocation) (h : Header) (q : Candidate)
    (u : Frame.Input) (fr : SourceSem.Frame) (row : State (columns h.state))
    (xs : List Pass.Entry) (last : Machine.Layout) : Prop where
  loaded : LoadProof.Loaded g c h q u fr row
  raw : SourceSem.runBody (PreLoad.ctx fr) none fr.init =
    .done [record fr.state.name.text row] false
  source : Pass.Source g c h q xs
  finished : Pass.Finished (base h.state) xs (globals h.items) last
  remaining : Machine.resolveInline h.items u =
    Pass.remaining u h.methods last (packed (columns h.state)) (generated h.state)
  pair : Actions.Pair h (PreLoad.ctx fr) u last fr.init fr.next

theorem derive (s : Formed g c h q) (room : Within q.cost) :
    ∃ u fr row xs last, Origin g c h q u fr row xs last := by
  obtain ⟨u,fr,row,ok⟩ := LoadProof.close s room
  obtain ⟨i,n⟩ := ok.lookups
  obtain ⟨xs,last,src,done,cut,pair⟩ := Actions.fromFrame s room ok.ready
    ⟨ok.selection.selected,ok.aligned,ok.selection.state,ok.selection.methods,i,n⟩
  exact ⟨u,fr,row,xs,last,ok,singleton s room ok,src,done,cut,pair⟩

-- Common tables are parameters, not an assertion that the rest of
-- resolveInline or a checked machine model has already been constructed.
structure Pairing (fr : SourceSem.Frame) (row : State cs) (last : Machine.Layout)
    (ms : List Machine.Function) (hs : List Machine.Helper) (init next : Machine.Step) : Prop where
  same : Receiver.Matches row
  initial : Start cs (PreLoad.ctx fr) (unscoped last ms) hs fr.init init
  transition : Transition cs (PreLoad.ctx fr) (unscoped last ms) hs fr.next next
  first : ∀ depth, init.run depth (fun _ => none) = ([value row],false)

variable {last : Machine.Layout} {ms : List Machine.Function} {hs : List Machine.Helper}
  {init next : Machine.Step}

theorem Origin.plans {row xs} (o : Origin g c h q u fr row xs last)
    (ms : List Machine.Function) (hs : List Machine.Helper) :
    ∃ init next, Pairing fr row last ms hs init next := by
  obtain ⟨init,next,first,step⟩ := o.pair.2.2.2.2 ms hs
  refine ⟨init,next,o.loaded.same,first,step,?_⟩
  intro depth
  obtain ⟨rs,same,src,tgt⟩ := first.run depth
  rw [o.raw] at src
  obtain ⟨states,fault⟩ := SourceSem.Run.done.inj src
  cases rs with
  | nil => contradiction
  | cons r rs =>
    have eq := List.cons.inj states
    have empty := List.map_eq_nil_iff.mp eq.2.symm
    have atHead := recordInj (owner := fr.state.name.text) o.loaded.same
      (same r List.mem_cons_self) eq.1
    subst r rs
    exact Prod.ext tgt fault.symm

#print axioms singleton
#print axioms derive
#print axioms Origin.plans
end B1.V1.Bridge
