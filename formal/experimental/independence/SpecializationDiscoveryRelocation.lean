import SpecializationDiscoveryReadback

/-! A production unit need not be the projected catalog slot. The met marker must follow the unit of each side when translating a narrowing conversion. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Pipeline.Surface.Tr
open TypedTLA (FnTyEnv TyEnv)
variable {x : Cx} {s : Check.St} {u : Nat} {p : Path} {sp : Span} {name : String}
  {t : Check.Ty} {w : Option Check.Ty} {e : Expr}

private theorem converted {m : Option (Nat × Nat × Nat)} (conv : Conversion t w)
    (a : Leaf x p sp name t w) (b : Leaf {x with st := s,unit := u,met := m} p sp name t w)
    (Φ : FnTyEnv) (Γ : TyEnv)
    (same : (x.met != some (x.unit,sp.lo,sp.hi)) = (m != some (u,sp.lo,sp.hi))) (n : Nat) :
    tr n Φ Γ x (.mk (.path p) sp) =
      tr n Φ Γ {x with st := s,unit := u,met := m} (.mk (.path p) sp) := by
  induction n generalizing x m with
  | zero => rw [tr,tr]
  | succ n ih =>
    rw [tr,tr,a.want,b.want]
    have path : trPath n Φ Γ x p.span = trPath n Φ Γ {x with st := s,unit := u,met := m} p.span := by
      cases n with
      | zero => rw [trPath,trPath]
      | succ n =>
        rw [trPath,trPath]
        simp only [Cx.res,a.localName,b.localName,Bind.bind,Except.bind,Pure.pure,Except.pure]
    have again := ih (x := {x with met := some (x.unit,sp.lo,sp.hi)})
      (m := some (u,sp.lo,sp.hi)) ⟨a.localName,a.stamp,a.want⟩
      ⟨b.localName,b.stamp,b.want⟩ (by simp)
    cases conv with
    | keep => exact path
    | number | elements =>
      simp only [same]
      split
      · erw [a.stamp,b.stamp,again]
        rfl
      · exact path

private theorem tailBlock (h : ∀ n, tr n Φ Γ x e = tr n Φ Γ y e) (n : Nat) :
    trBlock n Φ Γ x [] e = trBlock n Φ Γ y [] e := by
  cases n with
  | zero => rw [trBlock,trBlock]
  | succ n => rw [trBlock,trBlock]; exact h n

private theorem atType (r : Reads x y e) (h : ∀ n, tr n Φ Γ x e = tr n Φ Γ y e)
    (n : Nat) (τ : TypedTLA.Ty) : trAt n Φ Γ x τ e = trAt n Φ Γ y τ e := by
  cases n with
  | zero => rw [trAt,trAt]
  | succ n =>
    have eq : (do let v ← tr n Φ Γ x e; v.at τ "an expression") =
        (do let v ← tr n Φ Γ y e; v.at τ "an expression") := by rw [h]
    rw [trAt.eq_def,trAt.eq_def]
    cases τ <;> try exact eq
    case set elem => cases elem <;> first | exact eq | cases r <;> exact eq
    case bv => cases r <;> exact eq

/-- Equality includes all translation errors, at *every* common fuel,
and the actual typed terms on success. -/
theorem relocated (fresh : x.met = none) (r : Reads x {x with st := s,unit := u} e) (Φ : FnTyEnv) (Γ : TyEnv) :
    ∀ n, tr n Φ Γ x e = tr n Φ Γ {x with st := s,unit := u} e := by
  induction r with
  | path conv a b => exact converted conv a b Φ Γ (by rw [fresh]; rfl)
  | flag a b =>
    intro n
    cases n with
    | zero => rw [tr,tr]
    | succ n => rw [tr,tr,a,b]
  | block a b _ ih =>
    intro n
    cases n with
    | zero => rw [tr,tr]
    | succ n => rw [tr,tr,a,b]; exact tailBlock ih n
  | @branch t sp c a b bs g left right wx wy rc _ rb ic ia ib =>
    intro n
    cases n with
    | zero => rw [tr,tr]
    | succ n =>
      have ty : x.tyAt sp = ({x with st := s,unit := u} : Cx).tyAt sp := by
        simp only [Cx.tyAt,Cx.checkTy,left,right,Bind.bind,Except.bind,Pure.pure,Except.pure]
        exact g.layout _ _
      rw [tr,tr,wx,wy]
      change (do
        let τ ← x.tyAt sp
        let test ← trAt n Φ Γ x .bool c
        let yes ← trBlockAt n Φ Γ x τ [] a
        let no ← trAt n Φ Γ x τ b
        pure (⟨τ,Tm.ite test yes no⟩ : STm Φ Γ)) = _
      simp only [ty,atType rc ic,blockAt ia,atType rb ib]


private theorem layouts (x y : Cx) (ps : List Check.Ty) (h : ∀ t ∈ ps, Ground t) :
    ps.mapM x.lay = ps.mapM y.lay := by
  induction ps with
  | nil => rfl
  | cons t ts ih =>
    rw [List.mapM_cons,List.mapM_cons,(h t (by simp)).layout x y,
      ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]

theorem Installed.translate_eq {p : Profile} {t f} (a : p.Present s)
    (b : Installed t p u f) (fuel : Nat) :
    translate t p.key fuel = translate s p.key fuel := by
  let x := context s p.key p.unit p.fn
  let y := context t p.key u f
  have eq : y = {x with st := t,unit := u} := by
    simp only [x,y,context,b.method,b.locals]
  have reads : Reads x y p.tail := p.sites.reads a.writes b.writes
  have code (Γ : TypedTLA.TyEnv) (τ : TypedTLA.Ty) :
      trBlockAt fuel .empty Γ x τ [] p.tail = trBlockAt fuel .empty Γ y τ [] p.tail := by
    rw [eq] at reads ⊢
    exact blockAt (relocated rfl reads .empty Γ) fuel τ
  have inputs := layouts x y p.params p.inputs
  have output := p.output.layout x y
  dsimp only [x,y] at code inputs output
  obtain ⟨_,body⟩ := b.body
  simp only [translate,a.source,b.source,a.signature,b.signature,p.body,body,inputs,output,code]
  erw [b.locals]

theorem RecordedJobs.translation {g name n i t}
    (h : Extracted g name n i) (jobs : RecordedJobs i t)
    {q : Call} (m : q ∈ i.calls) {f : Decl} (mem : f ∈ (i.c.spec q).owner.methods)
    {xs : List Call} (sub : xs ⊆ i.calls) (keep : q ∈ xs) (fuel : Nat) :
    translate t ((i.c.spec q).key f) fuel =
    i.c.batch.code xs ((i.c.spec q).key f) fuel := by
  obtain ⟨slot,job⟩ := h.accepted.selectors.job (xs := i.calls) (fun _ v => v) m f mem
  obtain ⟨_,tree,_,_,site,installed⟩ := jobs _ job
  obtain ⟨z,checked,all⟩ := h.accepted.records sub
  obtain ⟨other,derivation,present⟩ := (all q keep).2 f mem
  change sites (f.env (i.c.spec q).arg) checkDepth (i.c.spec q).arg f.tail = some tree at site
  rw [site] at derivation
  cases Option.some.inj derivation
  rw [Batch.code,checked]
  exact Installed.translate_eq present installed fuel

end Independence.Discovery
