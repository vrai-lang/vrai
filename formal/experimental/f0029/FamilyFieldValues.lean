import FamilyInitialPair

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
set_option Elab.async false

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {d : Nat} {ts : List TypedTLA.Ty}
variable {writes : List (Ident × Option SExpr)} {base : Option (Tm Φ Γ (Front.tupTy ts))}

/-- One proof per destination, in declaration order. The translator's
own name lookup decides whether to translate a write or project the base. -/
inductive Values (d : Nat) (cx : Cx) (ts : List TypedTLA.Ty)
    (writes : List (Ident × Option SExpr)) (base : Option (Tm Φ Γ (Front.tupTy ts))) :
    List ((Check.Field × TypedTLA.Ty) × Nat) → List (STm Φ Γ) → Prop where
  | nil : Values d cx ts writes base [] []
  | write {f : Check.Field} {i e u j rest vs} {v : Tm Φ Γ u}
      (hit : writes.find? (·.1.text == f.name) = some (i,some e))
      (value : trDest d Φ Γ cx f.ty u e = .ok v)
      (tail : Values d cx ts writes base rest vs) :
      Values d cx ts writes base (((f,u),j) :: rest) (⟨u,v⟩ :: vs)
  | keep {f : Check.Field} {u j b v rest vs}
      (miss : writes.find? (·.1.text == f.name) = none) (src : base = some b)
      (field : Tm.field ts j b = .ok v)
      (tail : Values d cx ts writes base rest vs) :
      Values d cx ts writes base (((f,u),j) :: rest) (v :: vs)

theorem Values.translate {fs : List Check.Field} {vs}
    (values : Values d cx ts writes base (fs.zip ts).zipIdx vs) :
    trFields (d+1) Φ Γ cx fs ts writes base = .ok vs := by
  rw [trFields.eq_def]
  dsimp only
  generalize (fs.zip ts).zipIdx = es at *
  induction values with
  | nil => rfl
  | write hit value _ ih =>
    rw [List.mapM_cons]
    simp only [hit,value,ih]
    rfl
  | keep miss src field _ ih =>
    rw [List.mapM_cons]
    rw [ih]
    simp only [miss,src,field]
    rfl

variable {id : Nat} {t : Check.St} {a : Notes} {fs : List Check.Field} {name : String}
variable {p : Span} {path : _root_.Surface.Path} {vs : List (STm Φ Γ)} {v : Tm Φ Γ (Front.tupTy ts)}

theorem record_start (r : Recorded cx t a)
    (ty : a.ty (slot p) = some (.def_ id))
    (lay : Front.lay t Front.layDepth (.def_ id) = some (Front.tupTy ts))
    (fields : t.types[id]? = some ⟨name,.struct fs⟩)
    (layout : fs.mapM (fun fd => cx.lay fd.ty) = .ok ts)
    (values : Values d cx ts writes none (fs.zip ts).zipIdx vs)
    (tuple : tupOf ts vs = .ok v) :
    Term cx (d+2) (.mk (.struct path [] writes none) p) v := by
  unfold Term
  rw [tr.eq_def]
  simp only [r.no,r.check ty,Bind.bind,Except.bind,same_layout r.tables lay,r.tables.types,
    fields,layout,values.translate,tuple]
  simp [Tm.at?,Tm.cast]
  rfl

theorem record_update {q var} (r : Recorded cx t a)
    (ty : a.ty (slot p) = some (.def_ id))
    (lay : Front.lay t Front.layDepth (.def_ id) = some (Front.tupTy ts))
    (fields : t.types[id]? = some ⟨name,.struct fs⟩)
    (layout : fs.mapM (fun fd => cx.lay fd.ty) = .ok ts)
    (nb : notBits (Front.tupTy ts) = true)
    (bound : Γ var = some (Front.tupTy ts)) (self : cx.self = some var)
    (values : Values (d+1) cx ts writes (some (variableAt bound)) (fs.zip ts).zipIdx vs)
    (tuple : tupOf ts vs = .ok v) :
    Term cx (d+3) (.mk (.struct path [] writes (some (.mk .selfValue q))) p) v := by
  have old := (self_term (Φ := Φ) (p := q) (d := d) r self bound).expect nb
  unfold Term
  rw [tr.eq_def]
  simp only [r.no,r.check ty,Bind.bind,Except.bind,same_layout r.tables lay,r.tables.types,
    fields,layout,old]
  have translated := values.translate
  simp only [variableAt] at translated ⊢
  erw [translated]
  simp only [tuple]
  simp [Tm.at?,Tm.cast]
  rfl

run_cmd Induction.audit ``Values.translate
run_cmd Induction.audit ``record_start
run_cmd Induction.audit ``record_update
end F0029.Family.Decl
