import FamilySegments
import Pipeline.Surface.Tr.FragmentBlocks

/- Reuse the production block proofs on the declaration and recording
state carried by the every-N checker passes. Each segment is parametric
in the preceding log. No compiled checker result enters these proofs. -/
namespace F0029.Instance
open _root_.Surface _root_.Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment
  (Header headerKey checkBody IntRecord FieldLt FreshType saveType StateLeaf)

private theorem fresh {s env l p k} (root : Root s) (inside : s.within = some k)
    (plain : s.monoTy = {}) (free : l.types.get? (slot p) = none) :
    FreshType (atEnv s env l) k p := by
  refine ⟨root.record,root.mono,inside,?_,?_⟩
  · change l.types.get? (s.cur,p.lo,p.hi) = none
    rw [root.cur]; exact free
  · change s.monoTy.get? _ = none
    simp [plain]

private theorem saved {s} (root : Root s) (env : Env) (l : Log) (k : String)
    (p : Span) (ty : Ty) :
    saveType (atEnv s env l) k p ty = atEnv s env (saves s l p ty) := by
  simp [saveType,atEnv,putLog,saves,slot,root.synthetic,root.cur]

private theorem quiet (s : St) (l : Log) (x : Site) (p : Span) (ty : Ty)
    (away : x ≠ slot p) : (saves s l p ty).types.get? x = l.types.get? x := by
  simp [saves,Std.HashMap.getElem?_insert,Ne.symm away]

structure Entry (s : St) (k : String) (id : Nat) (field : Ident) : Prop where
  root : Root s
  inside : s.within = some k
  plain : s.monoTy = {}
  scope : Pipeline.Surface.Tr.Fragment.PlainScope s
  layout : ∃ name, s.types[id]? = some ⟨name,.struct [⟨field.text,.int⟩]⟩

def record {s k id} (r : IntRecord) (b : Entry s k id r.field)
    (resolve : r.Resolves id s) (sep : r.outer.lo < r.inner.lo) (outer : Span) :
    Derivation s k s.body.scopes (stepBlockAt checkDepth (.mk [] r.term outer) (.def_ id)) where
  sites := [slot r.inner,slot r.outer]
  calls := []
  run := by
    intro l _ free
    obtain ⟨name,layout⟩ := b.layout
    let u := saves s (saves s l r.inner .int) r.outer (.def_ id)
    refine ⟨u,?_,?_,?_⟩
    · have body := r.step_block_ok 99991 outer (st := atEnv s s.body.scopes l)
        (id := id) (key := k) (name := name)
        ⟨b.scope.cur,b.scope.root,b.scope.subs,b.scope.structs,b.scope.types⟩
        resolve layout (fresh b.root b.inside b.plain (free _ (by simp)))
        (fresh b.root b.inside b.plain (free _ (by simp))) sep
      rw [IntRecord.written,saved b.root,saved b.root] at body
      exact body
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
      exact (quiet _ _ _ _ _ hx.2).trans (quiet _ _ _ _ _ hx.1)
    · intro x; simp [u,saves]

def comparison {s k id} (r : FieldLt) (b : Entry s k id r.field)
    (has : s.body.hasSelf = true) (selfTy : s.body.selfTy = .def_ id)
    (ordered : r.base.hi < r.proj.hi ∧ r.proj.hi < r.rhs.hi ∧
      r.proj.hi < r.root.hi ∧ r.root.lo < r.rhs.lo) (outer : Span) :
    Derivation s k s.body.scopes (do
      let _ ← Check.block (.mk [] (r.term .selfValue) outer) (some .bool)) where
  sites := [slot r.base,slot r.proj,slot r.rhs,slot r.root]
  calls := []
  run := by
    intro l _ free
    obtain ⟨name,layout⟩ := b.layout
    let u := saves s (saves s (saves s (saves s l r.base (.def_ id))
      r.proj .int) r.rhs .int) r.root .bool
    refine ⟨u,?_,?_,?_⟩
    · let st := atEnv s s.body.scopes l
      have body := r.block_ok 99986 outer (st := st) (id := id) (key := k)
        (name := name) (fs := [⟨r.field.text,.int⟩]) (.self has selfTy)
        layout (by simp) (by
          refine ⟨?_,?_,?_,?_,ordered.1,ordered.2.1,ordered.2.2.1,ordered.2.2.2⟩
          all_goals exact fresh b.root b.inside b.plain (free _ (by simp)))
      simp only [st,FieldLt.written,saved b.root] at body
      rw [StateT.run_bind]
      erw [body]
      rfl
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
      unfold u
      rw [quiet _ _ _ _ _ hx.2.2.2,
        quiet _ _ _ _ _ hx.2.2.1,quiet _ _ _ _ _ hx.2.1,quiet _ _ _ _ _ hx.1]
    · intro x; simp [u,saves]

run_cmd Induction.audit ``record
run_cmd Induction.audit ``comparison
end F0029.Instance
