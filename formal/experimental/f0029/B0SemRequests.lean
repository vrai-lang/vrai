import B0Inspect

namespace F0029.B0
open Surface Rules
open SourceSem (Res opt pair indexed mapM')
set_option Elab.async false

abbrev SemRequests := List (Scope.RequestOcc × FnItem)

def semMethod (fs : List FnItem) (n : String) :=
  opt ("method " ++ n) (fs.find? (·.name.text = n))

def semRequest (fs : List FnItem) (owner : String) (r : Nat × Expr) :
    Res (Scope.RequestOcc × FnItem) := do
  let (i,e) := r
  let (o,mem) ← opt "invariant path" (pair e)
  if o.text ≠ owner then .gap (.frame "invariant owner") else
  let fn ← semMethod fs mem.text
  pure (⟨.invariants,2,i,e⟩,fn)

def semRead (s : Source) (rs : List Reference) (start : Nat) :=
  mapM' (semRequest s.methods.items s.initial.owner.text)
    (indexed start (rs.map (·.ref.expr)))

theorem res_ok {x : α} {f : α → Res β} : Res.ok x >>= f = f x := rfl

theorem semMethod_hit {fs : List FnItem} {n f}
    (nd : (fs.map (·.name.text)).Nodup) (mem : f ∈ fs) (key : f.name.text = n) :
    semMethod fs n = .ok f := by
  unfold semMethod
  cases h : fs.find? (·.name.text = n) with
  | none => exact (List.find?_eq_none.mp h f mem (by simp [key])).elim
  | some a =>
    have hit := List.find?_some h
    have eq : a.name.text = n := of_decide_eq_true hit
    rw [unique_member nd (List.mem_of_find?_eq_some h) mem (eq.trans key.symm)]
    rfl

theorem semMethod_of_find {fs : List FnItem} {n f}
    (nd : (fs.map (·.name.text)).Nodup) (h : fs.find? (·.name.text == n) = some f) :
    semMethod fs n = .ok f := by
  have hit := List.find?_some h
  exact semMethod_hit nd (List.mem_of_find?_eq_some h) (eq_of_beq hit)

def linksBody (fs : List Ident) (ps : List (Predicate fs.length)) (r : Request ps.length)
    (a : Scope.RequestOcc × FnItem) := (predicate fs a.2).Yields (ps.get r.target)

variable {s : Source} {rs : List Reference} {ps : List (Predicate s.fs.length)}
  {qs : List (Request ps.length)}

def orderedSites (ps : List (Predicate n)) (qs : List (Request ps.length)) (i : Nat) :=
  (qs.zipIdx i).map fun (r,j) =>
    Occurrence.mk 2 j r.written (ps.get r.target).decl

structure SemLinks (s : Source) (ps : List (Predicate s.fs.length))
    (qs : List (Request ps.length)) (i : Nat) (pairs : SemRequests) : Prop where
  refs : pairs.map Prod.fst = (orderedSites ps qs i).map Occurrence.request
  decls : pairs.map (fun r => (r.2.name,r.2.span)) =
    (orderedSites ps qs i).map (fun o => (o.declaration.name,o.declaration.site))
  bodies : Across (linksBody s.fs ps) qs pairs

theorem sem_requests {g m}
    (d : Declared g m s rs)
    (preds : Across (fun f p => (predicate s.fs f).Yields p)
      (s.methods.items.filter (other s)) ps)
    (reqs : Across (fun r q => (request ps r).Yields q) rs qs) :
    ∃ pairs, semRead s rs 0 = .ok pairs ∧ SemLinks s ps qs 0 pairs := by
  obtain ⟨_,hdr⟩ := d.frame
  have owners : ∀ r ∈ rs, r.owner.text = s.initial.owner.text :=
    fun r mem => (hdr.owners r mem).trans hdr.initialOwner.symm
  have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp d.methods).2
  clear hdr d
  suffices ∀ i, ∃ pairs, semRead s rs i = .ok pairs ∧ SemLinks s ps qs i pairs from this 0
  induction reqs with
  | nil => intro; exact ⟨[],rfl,rfl,rfl,.nil⟩
  | @cons r q rs qs head tail ih =>
    intro i
    obtain ⟨owner,rest⟩ := List.forall_mem_cons.mp owners
    obtain ⟨pairs,ok,h⟩ := ih rest (i+1)
    obtain ⟨j,found,eq⟩ := bind_iff.mp head
    cases pure_iff.mp eq
    have hit := List.find?_some (demanded found)
    have key : (ps.get j).decl.name.text = r.member.text := eq_of_beq hit
    obtain ⟨f,mem,pr⟩ := preds.back _ (ps.get_mem j)
    have name := (predicate_read pr).1
    have site : f.span = (ps.get j).decl.site := by
      have p := pr
      obtain ⟨_,p⟩ := ensure_bind.mp p
      obtain ⟨_,_,p⟩ := bind_iff.mp p
      obtain ⟨_,_,p⟩ := bind_iff.mp p
      exact congrArg (fun p => p.decl.site) (pure_iff.mp p)
    have method := semMethod_hit nd (List.mem_filter.mp mem).1
      ((congrArg Ident.text name).trans key)
    have one : semRequest s.methods.items s.initial.owner.text (i,r.ref.expr) =
        .ok (⟨.invariants,2,i,r.ref.expr⟩,f) := by
      unfold semRequest
      change (Res.ok (r.owner,r.member) >>= _) = _
      simp only [res_ok,owner,ne_eq,not_true_eq_false,ite_false,method]
      rfl
    refine ⟨(⟨.invariants,2,i,r.ref.expr⟩,f) :: pairs,?_,?_,?_,.cons pr h.bodies⟩
    · unfold semRead at ok ⊢
      rw [List.map_cons,indexed,mapM',one,res_ok,ok,res_ok]
      rfl
    · rw [List.map_cons,h.refs,orderedSites,orderedSites,List.zipIdx_cons,List.map_cons,
        List.map_cons]
      rfl
    · rw [List.map_cons,h.decls,orderedSites,orderedSites,List.zipIdx_cons,List.map_cons,
        List.map_cons,name,site]

end F0029.B0
