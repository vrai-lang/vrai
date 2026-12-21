import B1ViolationRows

namespace B1.V1.RowAdapter
open Surface F0029 RustSearch Receiver SetupProof Pipeline.Lowering

variable {h : Header} {p : SpockIR.Program} {cs : Columns} {fs : List SpockIR.Field}
  {x : SpockIR.Val} {xs : List SpockIR.Val}

-- Type *shapes* only. The range parameters in the IR are constant IDs.
-- Satisfaction of the bound is a generated predicate, never a row filter.
def compatible (c : Column) (ty : Option SpockIR.Ty) : Bool :=
  match c.kind, ty with
  | .flag, some .bool => B0.namedType "Bool" c.decl.ty
  | .int, some .int => B0.namedType "Int" c.decl.ty
  | .int, some (.range ..) =>
    match c.decl.ty with
    | .mk (.range _ _ true) _ => (width c.decl.ty).isSome
    | _ => false
  | _, _ => false

def fields (p : SpockIR.Program) : Columns → List SpockIR.Field → Bool
  | [], [] => true
  | c :: cs, f :: fs =>
    c.key == f.name && compatible c p.tys[f.ty]? && fields p cs fs
  | _, _ => false

-- The index computed by stateTy can default to 0. Check the entry
-- at that index before accepting even a well-typed value of type 0.
def layout (h : Header) (p : SpockIR.Program) : Bool :=
  match p.tys[stateTy p]?, p.types[p.state]? with
  | some (.defn d), some ⟨owner,.struct fs⟩ =>
    d == p.state && owner == h.state.name.text && !fs.isEmpty &&
    decide (fs.map (·.name)).Nodup && fields p (columns h.state) fs
  | _, _ => false

theorem ordered (ok : fields p cs fs = true) :
    fs.map (·.name) = cs.map Column.key ∧ fs.length = cs.length := by
  induction cs generalizing fs with
  | nil => cases fs <;> simp_all [fields]
  | cons c cs ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      simp only [fields,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨names,len⟩ := ih ok.2
      simp only [List.map_cons,List.length_cons,ok.1.1,names,len,true_and]

structure Layout (h : Header) (p : SpockIR.Program) (fs : List SpockIR.Field) : Prop where
  state : p.tys[stateTy p]? = some (.defn p.state)
  owner : p.types[p.state]? = some ⟨h.state.name.text,.struct fs⟩
  nonempty : fs ≠ []
  unique : (fs.map (·.name)).Nodup
  checked : fields p (columns h.state) fs = true
  names : fs.map (·.name) = (columns h.state).map Column.key
  arity : fs.length = (columns h.state).length

theorem layout_ok (ok : layout h p = true) : ∃ fs, Layout h p fs := by
  unfold layout at ok
  split at ok <;> try contradiction
  next d owner fs ty st =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff,
      decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨rfl,rfl⟩,ne⟩,nd⟩,good⟩ := ok
    exact ⟨fs,ty,st,ne,nd,good,(ordered good).1,(ordered good).2⟩

#print axioms ordered
#print axioms layout_ok
end B1.V1.RowAdapter
