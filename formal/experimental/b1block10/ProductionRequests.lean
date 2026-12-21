import ProductionInput

namespace B1.V1.Production
open Surface F0029 Receiver SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ : State (columns h.state)}
  {p : Machine.Program} {last : Machine.Layout} {ts : List Machine.Term}

variable {o : _root_.Scope.RequestOcc} {f : FnItem} {r : Frame.Ref} {i : Nat}

theorem member (s : Formed g c h q) (hit : h.inv.invariants[i]? = some o)
    (res : LoadProof.Resolved h o r f) :
    f ∈ Methods.predicates h ∧ r.member.text = f.name.text := by
  have mem : f ∈ h.methods.filter (·.name.text == r.member.text) := by rw [res.unique]; simp
  obtain ⟨m,k⟩ := List.mem_filter.mp mem
  have key := beq_iff_eq.mp k
  rw [← Methods.byKind s]
  refine ⟨List.mem_filter.mpr ⟨m,?_⟩,key.symm⟩
  have pass := s.lexical
  unfold Lex.resolveAll at pass
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok] at pass
  obtain ⟨_,_,_,_,_,refs,_⟩ := pass
  -- Scheduling moves globals only. The occurrences are still those of
  -- the original model, independently of the generated range inventory.
  have same : (schedule h).inv.invariants = h.inv.invariants := by
    simp only [Header.inv,_root_.Scope.Inventory.invariants,_root_.Scope.Inventory.requests,
      _root_.Scope.inventory,schedule]
  rw [same] at refs
  have guard := List.all_eq_true.mp refs o (List.mem_of_getElem? hit)
  rw [_root_.Scope.RequestOcc.key,res.written] at guard
  unfold Methods.written
  rw [key]
  exact (Bool.and_eq_true_iff.mp guard).1

theorem requested (s : Formed g c h q) (d : LoadProof.Loaded g c h q u fr σ)
    (done : Methods.Resolved h (PreLoad.ctx fr) u last p) (hit : fr.requests[i]? = some (o,f)) :
    h.inv.invariants[i]? = some o ∧ ∃ r t, u.invs[i]? = some r ∧
      LoadProof.Resolved h o r f ∧ p.lookup r = some t ∧
      Methods.Meaning (columns h.state) (PreLoad.ctx fr) f t := by
  obtain ⟨occ,r,res⟩ := d.inventory.atIndex.mp hit
  obtain ⟨mem,key⟩ := member s occ res
  obtain ⟨_,_,t,_,direct,_,_,read⟩ := done.lookup mem
  refine ⟨occ,r,t,?_,res,read r res.owner key,direct.meaning⟩
  have paths := congrArg (fun xs : List Expr => xs[i]?) d.paths
  simp only [List.getElem?_map,hit,Option.map_some] at paths
  cases atR : u.invs[i]? with
  | none => rw [atR] at paths; contradiction
  | some x =>
    rw [atR,Option.map_some] at paths
    exact (Frame.ref_iff.mpr (Option.some.inj paths)).symm.trans (Frame.ref_iff.mpr res.written)

private theorem traverse (rs : List Frame.Ref)
    (all : ∀ (i : Nat) x, rs[i]? = some x → ∃ t, p.lookup x = some t) :
    ∃ ts, p.requests rs = some ts ∧ ts.length = rs.length := by
  induction rs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨t,read⟩ := all 0 x rfl
    obtain ⟨ts,rest,len⟩ := ih (fun i => all (i+1))
    exact ⟨t::ts,by simp [Machine.Program.requests,read,rest],by simp [len]⟩

theorem origins (s : Formed g c h q) (d : LoadProof.Loaded g c h q u fr σ)
    (done : Methods.Resolved h (PreLoad.ctx fr) u last p) :
    ∃ ts, p.requests u.invs = some ts ∧ ts.length = fr.requests.length := by
  have len := congrArg List.length d.paths
  simp only [List.length_map] at len
  suffices ∀ (j : Nat) x, u.invs[j]? = some x → ∃ t, p.lookup x = some t by
    rw [len]; exact traverse _ this
  intro j x hit
  have inner : j < fr.requests.length := len.symm ▸ (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨a,b,m⟩ : ∃ a b, fr.requests[j]? = some (a,b) := ⟨_,_,List.getElem?_eq_getElem inner⟩
  obtain ⟨_,r,t,pos,_,found,_⟩ := requested s d done m
  cases Option.some.inj (hit.symm.trans pos)
  exact ⟨_,found⟩

end B1.V1.Production
