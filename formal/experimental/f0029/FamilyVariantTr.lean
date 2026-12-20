import FamilySingle

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 550000
set_option Elab.async false

variable {cx : Cx} {t : Check.St} {a : Notes}
variable {Φ : FnTyEnv} {Γ : TyEnv} {d : Nat} {p : Span}

theorem bool_value {b} (r : Recorded cx t a) :
    Term cx (d+1) (.mk (.bool b) p) (Tm.boolLit (Φ := Φ) (Γ := Γ) b) := by
  unfold Term
  rw [tr.eq_def]
  simp only [r.no]
  rfl

theorem tag_value {x : Ident} {i id q ts} {v : Tm Φ Γ (Front.sumTy ts)}
    (r : Recorded cx t a) (eq : a.res (slot q) = some (.ctor (.def_ id) i))
    (types : cx.payloadTys (.def_ id) = .ok ts) (inj : nullary ts i = .ok v) :
    Term cx (d+2) (localExpr x q p) v := by
  unfold Term localExpr
  rw [tr.eq_def]
  simp only [r.no]
  rw [trPath.eq_def]
  simp only [Cx.res,r.use eq,Bind.bind,Except.bind,pure,Except.pure,types,inj]

/-- One named payload field. Both its type and its injection index are
taken from the checker declaration, including for shorthand fields. -/
theorem payload_value {id name cs i given ts path}
    {k : Check.Ctor} {f : Check.Field} {τ : TypedTLA.Ty}
    {v : Tm Φ Γ τ} {w : Tm Φ Γ (Front.sumTy ts)}
    (r : Recorded cx t a)
    (ty : a.ty (slot p) = some (.def_ id))
    (lay : Front.lay t Front.layDepth (.def_ id) = some (Front.sumTy ts))
    (decl : t.types[id]? = some ⟨name,.variant cs⟩)
    (hit : cs.zipIdx.find? (·.1.name == ((path : _root_.Surface.Path).segments.getLast?.map (·.text)).getD "") =
      some (k,i))
    (one : k.fields = [f]) (field : cx.lay f.ty = .ok τ)
    (types : cx.payloadTys (.def_ id) = .ok ts)
    (arg : trFields (d+1) Φ Γ cx [f] [τ] given none = .ok [⟨τ,v⟩])
    (inj : Tm.inject ts i ⟨τ,v⟩ = .ok w) :
    Term cx (d+2) (.mk (.struct path [] given none) p) w := by
  have payload : payloadOf [τ] [⟨τ,v⟩] = .ok ⟨τ,v⟩ := by
    unfold payloadOf tupOf
    simp only [List.map_cons,List.map_nil,↓reduceDIte]
    rfl
  unfold Term
  rw [tr.eq_def]
  simp only [r.no,r.check ty,Bind.bind,Except.bind,same_layout r.tables lay,r.tables.types,
    decl,Option.isSome_none,Bool.false_eq_true,↓reduceIte,pure,Except.pure,hit,one,
    List.mapM_cons,List.mapM_nil,field,types,arg,payload,inj]
  simp [Tm.at?,Tm.cast]
  rfl

theorem shorthand_atom {x : Ident} {f : Check.Field} {var}
    (same : x.text = f.name) (ordinary : natNested f.ty = false) (plain : (f.ty == .nat) = false)
    (loc : cx.locals.lookup f.name = some var) (bound : Γ var = some .atom) :
    trFields (d+1) Φ Γ cx [f] [.atom] [(x,none)] none = .ok [⟨.atom,variableAt bound⟩] := by
  have hit : [(x,(none : Option SExpr))].find? (·.1.text == f.name) = some (x,none) := by
    simp [List.find?,same]
  rw [trFields.eq_def]
  simp only [List.zip_cons_cons,List.zip_nil_right,List.zipIdx_cons,List.zipIdx_nil,
    List.mapM_cons,List.mapM_nil,hit,loc,ordinary,Bool.false_eq_true,↓reduceIte,natDest,plain,
    pure,Except.pure,Bind.bind,Except.bind,varAt,var_ok Φ bound,as_type]

run_cmd Induction.audit ``shorthand_atom
run_cmd Induction.audit ``bool_value
run_cmd Induction.audit ``tag_value
run_cmd Induction.audit ``payload_value
end F0029.Family.Decl
