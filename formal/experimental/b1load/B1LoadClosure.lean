import B1LoadRequests

namespace B1.V1.LoadProof
open Surface F0029 SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {u : Frame.Input} {f : FnItem}
open Receiver

-- One witness, from the input selection down to the precise singleton.
-- None of the fields is a premise supplied by a client of close.
structure Loaded (g : Graph) (c : _root_.Scope.Invocation) (h : Header) (q : Candidate)
    (u : Frame.Input) (fr : SourceSem.Frame) (σ : State (columns h.state)) : Prop where
  selection : PreLoad.Selection g c h fr u
  entries : u.entries = h.selected.entries
  aligned : SetupProof.Aligned h u
  read : SourceSem.readFrame g c.model = .ok fr
  originals : fr.unit = h.file ∧ fr.methods = h.methods ∧ fr.functions = globals h.items
  next : fr.methods.find? (·.name.text = u.next.member.text) = some fr.next
  inventory : Requests h fr.requests
  paths : fr.requests.map (·.1.expr) = u.invs.map Frame.Ref.expr
  policy : fr.deadlock = h.inv.deadlock ∧
    (fr.deadlock = .absent ∨ ∃ sp, fr.deadlock = .explicit 3 true sp)
  matchesFrame : B1.Matches fr q.reading.layout
  same : Receiver.Matches σ
  ready : SourceSem.load g c.model =
    .ready (PreLoad.ctx fr) [PreLoad.start (h := h) fr σ]

-- Load first. Neither semantic readiness nor an agreement/acceptance
-- test is needed to solve any of the original graph equations.
theorem close (s : Formed g c h q) (room : Within q.cost) :
    ∃ u fr σ, Loaded g c h q u fr σ := by
  obtain ⟨w,u,i,n,p⟩ := selected s room
  obtain ⟨rows,read,exactRows,matchFrame⟩ := requests s room p
  have a := p.input.aligned
  have sel : PreLoad.Selection g c h (frame h w i n rows) u :=
    ⟨p.input.select,a.init.1,a.init.2,rfl,rfl,p.first,rfl⟩
  obtain ⟨σ,same,ready⟩ := PreLoad.load s room sel read rfl rfl rfl
  refine ⟨u,_,σ,sel,p.input.entries,a,read,⟨rfl,rfl,rfl⟩,p.step,exactRows,?_,
    ⟨p.input.order.deadlock.symm,?_⟩,matchFrame,same,ready⟩
  · have original := congrArg (List.map _root_.Scope.RequestOcc.expr) exactRows.order
    rw [List.map_map,p.input.order.invariants,_root_.Scope.elemsOf_expr] at original
    exact original.trans p.input.refs.symm
  · change policyId w.policy = .absent ∨ ∃ sp, policyId w.policy = .explicit 3 true sp
    cases w.policy
    · exact .inl rfl
    · exact .inr ⟨_,rfl⟩

-- Export the original lookups also in the Boolean form used by the
-- downstream method selector. Neither key is an invariant ordinal.
theorem Loaded.lookups {σ} (d : Loaded g c h q u fr σ) :
    h.methods.find? (·.name.text == h.init) = some fr.init ∧
    h.methods.find? (·.name.text == h.next) = some fr.next := by
  have a := d.selection.init
  have b := d.next
  have same (n : String) : (fun k : FnItem => decide (k.name.text = n)) =
      (fun k => k.name.text == n) := by funext k; apply Bool.eq_iff_iff.mpr; simp
  rw [d.selection.methods,d.aligned.init.2,same] at a
  rw [d.selection.methods,d.aligned.next.2,same] at b
  exact ⟨a,b⟩

-- The direction of dependence is explicit. Preparation and the offset
-- theorem both consume the row returned by the independent source reader.
theorem linked (s : Formed g c h q) (room : Within q.cost) :
    ∃ u fr σ, Loaded g c h q u fr σ ∧
      Prepared h (PreLoad.ctx fr) u ∧ Linked fr q.reading.layout h.state σ := by
  obtain ⟨u,fr,σ,ok⟩ := close s room
  have prepared := SetupProof.prepare s room ok.ready ok.selection.state ok.aligned
  exact ⟨u,fr,σ,ok,prepared,SetupProof.link s prepared ok.matchesFrame ok.same⟩

#print axioms close
#print axioms Loaded.lookups
#print axioms linked
end B1.V1.LoadProof
