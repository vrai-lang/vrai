import SpecializationGeneralExecute

/-! Recover every production read in the declaring unit. No fixed key,
slot, number of parameters, or supplied recording is needed. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

open Independence.Body

/-- A source condition, independent of any allocated slot. The depth,
join, lookups and span obligations are those of the flattened chain rules. -/
def Admits (r : Spec) (f : Decl) :=
  ∃ tree, sites (f.env r.arg) checkDepth r.arg f.tail = some tree ∧
    ∃ t xs, CheckedBody ⟨r,f,0⟩ t xs ∧ covers xs tree

structure Selectors (c : Catalog) (a : Call → Prop) : Prop extends Inputs c a where
  bodies : ∀ q, a q → ∀ f ∈ (c.spec q).owner.methods, Admits (c.spec q) f

def profile (r : Spec) (f : Decl) (tree : Sites f.tail) : Profile :=
  {key := r.key f,unit := r.unit,fn := f.fn,
   params := (f.env r.arg).map (fun p => p.2.type),result := r.arg.type,
   inputs := by
     intro t ht
     obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
     exact p.2.ground
   output := r.arg.ground,tail := f.tail,span := default,body := rfl,sites := tree}

def Recorded (r : Spec) (f : Decl) (s : St) :=
  ∃ tree, sites (f.env r.arg) checkDepth r.arg f.tail = some tree ∧ (profile r f tree).Present s

def Clean (j : Job) (s : St) :=
  ∀ sp : Span, observe s j.key j.spec.unit sp = (none,none,none) ∧
    s.wantAt.get? (j.spec.unit,sp.lo,sp.hi) = none

variable {s z : St} {j : Job} {r : Spec} {f : Decl}

theorem Clean.blank (h : Blank s) (j : Job) : Clean j s := by
  intro sp
  simp [observe,h.types,h.paths,h.wants,h.fallback]

theorem Clean.move (h : Clean j s) (eq : Same j.key z s) : Clean j z := by
  intro sp
  simpa only [observe,eq.types,eq.paths,eq.wants,eq.ordinary] using h sp

theorem Recorded.move (h : Recorded r f s) (eq : Same (r.key f) z s) : Recorded r f z := by
  obtain ⟨tree,sites,done⟩ := h
  exact ⟨tree,sites,Same.present (p := profile r f tree) eq.symm done⟩

theorem project {e : Expr} {tree : Sites e} {xs : List Event}
    (cover : covers xs tree) (s : St) (k : String) (u : Nat) (fn : FnItem)
    (actual : ∀ sp : Span, observe s k u sp = predict xs sp ∧
      s.wantAt.get? (u,sp.lo,sp.hi) = none) :
    tree.recorded (context s k u fn) := by
  have ty (sp) := congrArg Prod.fst (actual sp).1
  have path (sp) := congrArg (fun p => p.2.1) (actual sp).1
  have want (sp) := congrArg (fun p => p.2.2) (actual sp).1
  have plain (sp) := (actual sp).2
  simp only [observe,predict] at ty path want
  induction tree <;> simp_all only [Sites.recorded,typed,Independence.wants,context,
    and_true,covers]

theorem recordOne (ok : Admits j.spec j.decl) (listed : j.Listed s)
    (on_ : s.record = true) (fresh : Clean j s) :
    ∃ z, (Independence.Body.lower j.pending).run s = .ok (none,z) ∧
      Recorded j.spec j.decl z ∧ z.record = true ∧ z.pending = s.pending ∧
      (∀ b, BoundRead s b → BoundRead z b) ∧ ∀ k, j.key ≠ k → Same k z s := by
  obtain ⟨tree,site,t,xs,checked,cover⟩ := ok
  have proof : CheckedBody j t xs := checked
  refine ⟨_,proof.execute listed on_,⟨tree,site,⟨listed.2,listed.1,?_⟩⟩,on_,rfl,
    fun _ h => h,?_⟩
  · apply project cover
    intro sp
    refine ⟨?_,(fresh sp).2⟩
    have h := observe_run (j.active s) j.key xs sp
    have start : observe (j.active s) j.key (j.active s).cur sp = (none,none,none) :=
      (fresh sp).1
    rw [start] at h
    exact h
  · intro k ne
    have other := run_foreign ne (j.active s) xs
    exact ⟨rfl,rfl,other.types,other.paths,other.wants,rfl⟩

end Independence.General
