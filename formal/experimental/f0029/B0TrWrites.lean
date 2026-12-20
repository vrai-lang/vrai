import B0TrBool

namespace F0029.B0
open Surface Surface.Check
set_option Elab.async false

open Pipeline.Surface Pipeline.Surface.Tr
open TypedTLA (TyEnv ValEnv Val evalM evalActionM)

variable {Γ : TyEnv} {n : Nat} {fs : List Ident} {cx : Cx} {d : Nat} {e : Surface.Expr}

variable {r : Bool} {assign : Fields}

def evaluateTuple (ρ : ValEnv) (ts : List (STm .empty Γ)) :=
  evalM elabCfg .empty ρ (Pipeline.tup (ts.map (·.tm.e)))

theorem tuple_cons (ρ : ValEnv) (t : Tm .empty Γ .bool) (ts : List (STm .empty Γ))
    (len : ts.length = n) (σ : State (n+1))
    (head : evalM elabCfg .empty ρ t.e = .ok (.bool (σ 0)))
    (tail : evaluateTuple ρ ts = .ok (encode (n := n) (fun i => σ i.succ))) :
    evaluateTuple ρ (⟨.bool,t⟩ :: ts) = .ok (encode σ) := by
  cases n with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero len
    rw [nil,encode,List.ofFn_succ]
    exact head
  | succ n =>
    cases ts with
    | nil => contradiction
    | cons u us =>
      unfold evaluateTuple at *
      rw [List.map_cons,List.map_cons,Pipeline.tup,evalM,encode_pair] <;> try solve | simp
      rw [List.map_cons] at tail
      simp only [head,tail]

abbrev TranslationStep (Γ : TyEnv) :=
  (Check.Field × TypedTLA.Ty) × Nat → Tr.E (STm .empty Γ)

theorem collect_columns (step : TranslationStep Γ) (fs : List Ident)
    (xs : Fin fs.length → Term n)
    (each : ∀ i j, ∃ v, step ((⟨(fs.get i).text,.bool⟩,.bool),j) = .ok ⟨.bool,v⟩ ∧
      Evaluates r (xs i) v) (off : Nat) :
    ∃ ts, (((boolFields fs).zip (List.replicate fs.length .bool)).zipIdx off).mapM step = .ok ts ∧
      ts.map (·.ty) = List.replicate fs.length .bool ∧
      ∀ (σ : State n) (ρ : ValEnv), (r = true → ρ "self" = some (encode σ)) →
        evaluateTuple ρ ts = .ok (encode (n := fs.length) (fun i => eval σ (xs i))) := by
  induction fs generalizing off with
  | nil => exact ⟨[],rfl,rfl,fun _ _ _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨v,run,hv⟩ := each 0 off
    obtain ⟨ts,ok,tys,ev⟩ := ih (fun i => xs i.succ) (fun i => each i.succ) (off+1)
    refine ⟨⟨.bool,v⟩ :: ts,?_,by rw [List.map_cons,tys,List.length_cons,List.replicate_succ],?_⟩
    · change ((((⟨f.text,.bool⟩ : Check.Field) :: boolFields fs).zip _).zipIdx off).mapM step = _
      rw [List.length_cons,List.replicate_succ,List.zip_cons_cons,List.zipIdx_cons,
        List.mapM_cons,ok]
      change step ((⟨f.text,.bool⟩,.bool),off) = _ at run
      rw [run]; rfl
    · intro σ ρ env
      have len := congrArg List.length tys
      simp only [List.length_map,List.length_replicate] at len
      exact tuple_cons ρ v ts len (fun i => eval σ (xs i)) (hv σ ρ env) (ev σ ρ env)

theorem bool_dest (h : TranslationContext fs cx) {v : Tm .empty Γ .bool}
    (ok : tr d .empty Γ cx e = .ok ⟨.bool,v⟩) :
    trDest (d+2) .empty Γ cx .bool .bool e = .ok v := by
  rw [trDest]
  simp only [h.wants,as_bool ok]
  rfl

theorem Writes.translate {read xs} (w : Writes (α := α) fs assign read xs)
    (ys : Fin fs.length → Term fs.length) (h : TranslationContext fs cx)
    (has : r = true → HasInput Γ cx fs.length) (obs : TypesAt cx (rhsNeeds assign))
    (value : ∀ i e, (read e).Yields (xs i) → Reads fs .boolean e (ys i) ∧
      (receivers e ≠ [] → r = true) ∧ (ys i).cost ≤ d) :
    ∃ ts, trFields (d+3) .empty Γ cx (boolFields fs) (List.replicate fs.length .bool)
        assign none = .ok ts ∧ ts.map (·.ty) = List.replicate fs.length .bool ∧
      ∀ (σ : State fs.length) (ρ : ValEnv), (r = true → ρ "self" = some (encode σ)) →
        evaluateTuple ρ ts = .ok (encode (n := fs.length) (fun i => eval σ (ys i))) := by
  rw [trFields]
  generalize eq : (fun (x : (Check.Field × TypedTLA.Ty) × Nat) => _) = step
  apply collect_columns step fs ys _ 0
  intro i j
  obtain ⟨k,e,found,check⟩ := w.field i
  obtain ⟨read,live,fuel⟩ := value i e check
  have ty : TypesAt cx (receivers e) := by
    intro p mem
    apply obs
    exact List.mem_flatMap.mpr ⟨_,List.mem_of_find?_eq_some found,by simpa using mem⟩
  obtain ⟨v,ok,ev⟩ := read.translate h ty has live fuel
  refine ⟨v,?_,ev⟩
  rw [← eq]
  simp only [found,bool_dest h ok]
  rfl

theorem Writes.record_tr {read xs} (w : Writes (α := α) fs assign read xs)
    (ys : Fin fs.length → Term fs.length) (h : TranslationContext fs cx)
    (has : r = true → HasInput Γ cx fs.length) (id : Ident) (p sp : Span)
    (obs : TypesAt cx (sp :: rhsNeeds assign))
    (value : ∀ i e, (read e).Yields (xs i) → Reads fs .boolean e (ys i) ∧
      (receivers e ≠ [] → r = true) ∧ (ys i).cost ≤ d) :
    ∃ v : Tm .empty Γ (boolTuple fs.length),
      tr (d+4) .empty Γ cx (.mk (.struct ⟨[id],p⟩ [] assign none) sp) = .ok ⟨_,v⟩ ∧
      ∀ (σ : State fs.length) (ρ : ValEnv), (r = true → ρ "self" = some (encode σ)) →
        evalM elabCfg .empty ρ v.e = .ok (encode (n := fs.length) (fun i => eval σ (ys i))) := by
  obtain ⟨top,sub⟩ := List.forall_mem_cons.mp obs
  obtain ⟨ts,run,tys,ev⟩ := w.translate ys h has sub value
  refine ⟨Tm.tup _ ts tys,?_,?_⟩
  · obtain ⟨owner,defn⟩ := h.fields
    rw [tr]
    simp only [h.wants,top,h.layout,Bind.bind,Except.bind,defn,lay_fields,run,tupOf,
      dite_eq_left tys]
    change (do return (⟨_,← (Tm.tup _ ts tys).at? (boolTuple fs.length) "a struct"⟩ :
      STm .empty Γ)) = _
    unfold boolTuple
    rw [at_same]; rfl
  · rw [Tm.tup_e]; exact ev

run_cmd Induction.audit ``Writes.record_tr
#print axioms Writes.record_tr

end F0029.B0
