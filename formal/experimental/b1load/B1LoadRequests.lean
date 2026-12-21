import B1LoadChecks

namespace B1.V1.LoadProof
open Surface F0029 SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {u : Frame.Input} {f : FnItem}

open _root_.Scope (RequestOcc)
variable {w : Written} {i n : FnItem} {rs : List Request}

def fromSite (h : Header) (p : Request) :=
  site h.inv.bounded h.state.name.text p.1 p.2

def occurrences (j : Nat) (es : List Expr) : List RequestOcc :=
  (_root_.Scope.indexed j es).map (fun (i,e) => ⟨.invariants,2,i,e⟩)

-- The indices advance even when every byte of the next path, including
-- its source span, agrees with the previous one.
private theorem enumerate (j : Nat) (es : List Expr) {sites}
    (hit : (occurrences j es).mapM (resolve h) = some sites) :
    ∃ rows : List Request,
      SourceSem.mapM' (request h) (SourceSem.indexed j es) = .ok rows ∧
      rows.map Prod.fst = occurrences j es ∧
      (∀ p ∈ rows, ∃ r, Resolved h p.1 r p.2) ∧
      rows.mapM (fromSite h) = some sites := by
  induction es generalizing j sites with
  | nil =>
    change some [] = some sites at hit
    cases hit
    exact ⟨[],rfl,rfl,by simp,rfl⟩
  | cons e es ih =>
    let a : RequestOcc := ⟨.invariants,2,j,e⟩
    change (a :: occurrences (j+1) es).mapM _ = _ at hit
    rw [List.mapM_cons] at hit
    obtain ⟨b,one,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨tail,more,last⟩ := Option.bind_eq_some_iff.mp hit
    cases Option.some.inj last
    obtain ⟨r,f,ok,row⟩ := resolved one
    obtain ⟨rows,read,order,each,rest⟩ := ih _ more
    have first : request h (j,e) = .ok (a,f) := by
      have pair : SourceSem.pair e = some (r.owner,r.member) := by
        change SourceSem.pair a.expr = _
        rw [ok.written]
        rfl
      have bindOk {α β} (x : α) (k : α → SourceSem.Res β) :
          (SourceSem.Res.ok x >>= k) = k x := rfl
      simp [request,pair,SourceSem.opt,bindOk,ok.owner,ok.lookup,a]
      rfl
    refine ⟨(a,f) :: rows,?_,?_,List.forall_mem_cons.mpr ⟨⟨r,ok⟩,each⟩,?_⟩
    · rw [SourceSem.indexed,SourceSem.mapM',first]
      change (do return (a,f) :: (← SourceSem.mapM' (request h)
        (SourceSem.indexed (j+1) es))) = _
      rw [read]
      rfl
    · rw [List.map_cons,order]; rfl
    · have head : fromSite h (a,f) = some b := row
      rw [List.mapM_cons,head]
      simp [rest]

structure Requests (h : Header) (rows : List Request) : Prop where
  order : rows.map Prod.fst = h.inv.invariants
  decl : ∀ p ∈ rows, ∃ r, Resolved h p.1 r p.2

theorem Requests.atIndex (aligned : Requests h rs) {j : Nat} {a : RequestOcc} :
    rs[j]? = some (a,f) ↔
    h.inv.invariants[j]? = some a ∧ ∃ r, Resolved h a r f := by
  rw [← aligned.order,List.getElem?_map]
  constructor
  · intro hit
    exact ⟨by rw [hit]; rfl,aligned.decl (a,f) (List.mem_of_getElem? hit)⟩
  rintro ⟨hit,r,matchF⟩
  obtain ⟨⟨_,k⟩,row,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨r',matchK⟩ := aligned.decl _ (List.mem_of_getElem? row)
  have same := Option.some.inj ((Frame.ref_iff.mpr matchF.written).symm.trans
    (Frame.ref_iff.mpr matchK.written))
  subst r'
  cases Option.some.inj (matchF.lookup.symm.trans matchK.lookup)
  exact row

theorem requests (s : Formed g c h q) (room : Within q.cost) (p : Selected g c h w u i n) :
    ∃ rows, SourceSem.readFrame g c.model = .ok (frame h w i n rows) ∧
      Requests h rows ∧ B1.Matches (frame h w i n rows) q.reading.layout := by
  have o := p.input.order
  obtain ⟨file,binding,read⟩ := layout s
  rw [o.invariants] at read
  obtain ⟨rows,run,order,decl,sites⟩ := enumerate 0 w.xs read
  have occ : rows.map Prod.fst = h.inv.invariants := order.trans o.invariants.symm
  have checks := generated (fr := frame h w i n rows) s room o rfl
  refine ⟨rows,p.read run,⟨occ,decl⟩,file.symm,rfl,?_,?_,?_,?_⟩
  · rw [binding]
    change rows.map _ = h.inv.invariants.map _
    rw [← occ,List.map_map]
    rfl
  · rw [binding]; exact checks.symm
  · rw [binding]
    exact congrArg _root_.Scope.DeadlockId.of o.deadlock.symm
  · unfold frameSites
    rw [← checks,List.isEmpty_map]
    exact sites

#print axioms Requests.atIndex
#print axioms requests

end B1.V1.LoadProof
