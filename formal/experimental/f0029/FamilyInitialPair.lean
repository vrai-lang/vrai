import FamilyInitialMap

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {d : Nat}
variable {u v : TypedTLA.Ty} {x : Tm Φ Γ u} {y : Tm Φ Γ v}

theorem initial_pair {id t a fs name p z given} {f g : Check.Field} {i j l b}
    (r : Recorded cx t a)
    (ty : a.ty (slot p) = some (.def_ id))
    (lay : Front.lay t Front.layDepth (.def_ id) = some (.pair u v))
    (fields : t.types[id]? = some ⟨name,.struct fs⟩)
    (layout : fs.mapM (fun fd => cx.lay fd.ty) = .ok [u,v])
    (two : fs = [f,g])
    (left : given.find? (·.1.text == f.name) = some (i,some l))
    (right : given.find? (·.1.text == g.name) = some (j,some b))
    (first : trDest d Φ Γ cx f.ty u l = .ok x)
    (second : trDest d Φ Γ cx g.ty v b = .ok y) :
    Term cx (d+2) (.mk (.struct z [] given none) p) (Tm.pair x y) := by
  have values : trFields (d+1) Φ Γ cx fs [u,v] given none = .ok [⟨u,x⟩,⟨v,y⟩] := by
    rw [trFields.eq_def,two]
    simp only [List.zip_cons_cons,List.zip_nil_right,List.zipIdx_cons,List.zipIdx_nil,
      List.mapM_cons,List.mapM_nil,left,right,first,second]
    rfl
  have pair : tupOf [u,v] [⟨u,x⟩,⟨v,y⟩] = .ok (Tm.pair x y) := by
    unfold tupOf
    simp only [List.map_cons,List.map_nil,↓reduceDIte]
    rfl
  unfold Term
  rw [tr.eq_def]
  simp only [r.no,r.check ty,Bind.bind,Except.bind,same_layout r.tables lay,r.tables.types,
    fields,layout,values,pair]
  simp [Tm.at?,Tm.cast,Front.tupTy]
  rfl

def initCx (s : Check.St) (k fn : String) : Cx :=
  {st := s,unit := 0,key := k,fn,stack := [fn]}

theorem init_return {s k path fields outer p} {S τ : TypedTLA.Ty} {v : Tm .empty (fun _ => none) τ}
    (f : _root_.Surface.FnItem) (eq : τ = S)
    (body : f.body = .mk [] (.mk (.struct path [] fields none) p) outer)
    (value : Term (initCx s k f.name.text) 998 (.mk (.struct path [] fields none) p) v) :
    stepActOf s S (f,0,k) (fun _ => none) false = .ok (Ta.ret (v.cast eq)) := by
  subst S
  unfold Term initCx at value
  simp only [stepActOf,stepIn,body,Bind.bind,Except.bind,pure,Except.pure]
  rw [trBlockA.eq_def]
  dsimp only
  rw [trA.eq_def]
  simp only [value,Bind.bind,Except.bind,Steps.act,Out.top,as_type]
  rfl

run_cmd Induction.audit ``initial_pair
run_cmd Induction.audit ``init_return
end F0029.Family.Decl
