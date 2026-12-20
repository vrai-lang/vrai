import B0Requests
import Induction

/-! Structural completeness for the existing F0029 producer. The only
    premises are the frozen source judgment and its language budgets. -/
namespace F0029.B0
open Surface Machine Rules
set_option Elab.async false

variable {g : Graph} {m : String} {s : Source} {rs : List Reference} {q : Reading}

structure OriginAgreement (q : Reading) (src : Machine.Source g m) : Prop where
  fields : q.program.fields = q.source.fs
  header : HeaderFor q.source (q.program.requests.map Request.written) src.frame.header
  closed : src.assumes = []
  resolved : ∃ ms a b, src.plan = plan q.source ms a b ∧
    Packed (fun i => .lit (q.program.initial i)) a ∧ Packed q.program.next b ∧
    Across HasMethod q.program.predicates ms

structure RequestAgreement (q : Reading) (src : Machine.Source g m) : Prop where
  refs : src.frame.header.invs = (inventory q.program).map (·.written.framed)
  ordered : Across (Requested q.program.predicates) q.program.requests src.invs
  count : src.invs.length = q.program.requests.length
  slot : ∀ i, src.index i = i
  body : ∀ i : Fin q.program.requests.length, ∃ t, src.checks[i.val]? = some t ∧
    Requested q.program.predicates (q.program.requests.get i) t

theorem Across.atIndex {P : α → β → Prop} {xs ys} (links : Across P xs ys)
    (i : Fin xs.length) : ∃ y, ys[i.val]? = some y ∧ P (xs.get i) y := by
  induction links with
  | nil => exact Fin.elim0 i
  | cons head _ ih =>
    exact Fin.cases ⟨_,rfl,head⟩ (fun j => ih j) i

theorem written_inventory (p : Program) :
    (inventory p).map (·.written.framed) = (p.requests.map Request.written).map Reference.framed := by
  simp only [inventory,List.map_map,Function.comp_def]
  suffices ∀ (xs : List (Request p.predicates.length)) (i : Nat),
      (xs.zipIdx i).map (fun r => r.1.written.framed) = xs.map (fun r => r.written.framed) from
    this _ _
  intro xs
  induction xs with
  | nil => intro; rfl
  | cons r rs ih => intro i; simp [List.zipIdx_cons,ih]

theorem build_checked (frame : Frame.Selected g m)
    (hdr : HeaderFor s rs frame.header)
    {bs : State s.fs.length} {xs : Fin s.fs.length → Term s.fs.length}
    {ps : List (Predicate s.fs.length)} {qs : List (Request ps.length)} {ms a b}
    (input : resolveInput g m frame.header = .ok (plan s ms a b))
    (init : Packed (fun i => .lit (bs i)) a) (step : Packed xs b)
    (methods : Across HasMethod ps ms) (nd : (ps.map (·.decl.name.text)).Nodup)
    (reqs : Across (fun r q => (request ps r).Yields q) rs qs) :
    ∃ c : Checked g m,
      OriginAgreement ⟨s,⟨s.fs,bs,xs,ps,qs⟩⟩ c.source ∧
      RequestAgreement ⟨s,⟨s.fs,bs,xs,ps,qs⟩⟩ c.source := by
  obtain ⟨same,ts,got,links⟩ := request_terms methods nd s a b hdr.owners reqs
  let src : Machine.Source g m := ⟨frame,plan s ms a b,ts,[],
    by rw [input]; rfl,by rw [hdr.invs]; exact got,by rw [hdr.closed]; rfl⟩
  obtain ⟨initial⟩ := init.closed
  obtain ⟨next⟩ := step.opened
  obtain ⟨⟨msEv⟩,⟨psEv⟩⟩ := method_evidence methods
  obtain ⟨⟨qsEv⟩,count⟩ := request_evidence links
  let deriv : Derivation src := ⟨.give initial,.give next,.nil,.nil,msEv,.nil,.nil,.nil,psEv,qsEv⟩
  refine ⟨⟨src,deriv⟩,⟨rfl,?_,rfl,ms,a,b,rfl,init,step,methods⟩,
    ⟨?_,links,count,fun i => Nat.zero_add i,fun i => links.atIndex i⟩⟩
  · rw [same] at hdr
    exact hdr
  · rw [written_inventory]
    exact hdr.invs.trans (congrArg (List.map Reference.framed) same)

theorem source_has_checked (spec : SpecB0 g m q) (bound : Within language q) :
    ∃ c : Checked g m, OriginAgreement q c.source ∧ RequestAgreement q c.source := by
  rcases q with ⟨s,p⟩
  obtain ⟨rs,decls,h⟩ := spec.1
  change (declarations g m).Yields (s,rs) at decls
  have d := declared decls
  obtain ⟨frame,hdr⟩ := d.frame
  change (program s rs).Yields p at h
  simp only [program] at h
  obtain ⟨rawInit,hi,h⟩ := bind_iff.mp h
  obtain ⟨bs,init,h⟩ := bind_iff.mp h
  obtain ⟨rawStep,hn,h⟩ := bind_iff.mp h
  obtain ⟨xs,step,h⟩ := bind_iff.mp h
  obtain ⟨ps,preds,h⟩ := bind_iff.mp h
  obtain ⟨qs,reqs,h⟩ := bind_iff.mp h
  cases pure_iff.mp h
  obtain ⟨stepRoom,predRoom⟩ := resolver_room bound
  have selected (f) (mem : f ∈ s.methods.items) (test : other s f = false) : f.kind = .action := by
    simp [other] at test
    by_cases eq : f.name.text = s.initial.member.text
    · exact action_kind d hi mem eq
    · exact action_kind d hn mem (test eq)
  obtain ⟨ms,pass,rel,helpers,keys⟩ := schedule d [] d.legalMethods selected (mapped preds) predRoom
  have nd : (ps.map (·.decl.name.text)).Nodup := by
    erw [keys]
    have unique := of_decide_eq_true (Bool.and_eq_true_iff.mp d.methods).2
    exact unique.sublist ((List.filter_sublist (p := other s)).map _)
  obtain ⟨a,ha,first⟩ := initial_action d ms hi init
  obtain ⟨b,hb,second⟩ := step_action d ms hn step stepRoom
  exact build_checked frame hdr (resolve_input d hdr pass helpers ha hb)
    first second rel nd (mapped reqs)

/-- No checker, recorder, translation, precomputed schedule or prior
    resolution success is needed for this producer theorem. -/
theorem produce_complete_of_source (spec : SpecB0 g m q) (bound : Within language q) :
    ∃ c : Checked g m, produce g m = some c ∧
      OriginAgreement q c.source ∧ RequestAgreement q c.source := by
  obtain ⟨c,origin,requests⟩ := source_has_checked spec bound
  exact ⟨c,produce_complete c,origin,requests⟩

run_cmd Induction.audit ``source_has_checked
run_cmd Induction.audit ``produce_complete_of_source
#print axioms source_has_checked
#print axioms produce_complete_of_source

end F0029.B0
