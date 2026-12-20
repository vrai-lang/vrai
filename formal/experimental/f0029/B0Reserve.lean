import B0Front

namespace F0029.B0
open Surface Surface.Check Family.Decl
set_option Elab.async false

variable {g : Graph} {m : String} {s : Source} {rs : List Reference}

def reservedState (g : Graph) (s : Source) (record : Bool) : St :=
  allocate (start g s record) s.record.name.text (.struct [])

def ownerError (s : Source) : Diag :=
  {span := s.record.name.span, msg := s!"{s.record.name.text} is a built-in type"}

private theorem pass {α β : Type} {x : α} {k : α → Except Diag β} :
    (pure x >>= k) = k x := rfl

private theorem success {α β : Type} {x : α} {k : α → Except Diag β} :
    (Except.ok x >>= k) = k x := rfl

private theorem failure {α β : Type} {e : Diag} {k : α → Except Diag β} :
    (Except.error e >>= k) = .error e := rfl

theorem Declared.reserve (d : Declared g m s rs) (record : Bool) :
    declareTypes.run (start g s record) =
      if builtinTypes.contains s.record.name.text then
        .error {ownerError s with file := some g.entry}
      else .ok ((),reservedState g s record) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,entries⟩ := d.settings
  have e : (start g s record).model.entries = s.model.entries := rfl
  have size : (start g s record).units.size = 1 := rfl
  have items : (start g s record).units[0]!.file.items = s.file.ast.items := rfl
  have hp := d.record
  simp at hp
  unfold declareTypes
  rw [StateT.run_bind, StateT.run_get, pass]
  dsimp only
  rw [e]
  generalize entryEq : (fun (e : ModelEntry) (g : Family.Decl.Given) => _) = read
  have collected : forIn s.model.entries ([] : Family.Decl.Given) read = pure [] := by
    rw [← entryEq,entries]; rfl
  rw [collected,StateT.run_bind,StateT.run_pure,pass,StateT.run_bind,StateT.run_get,pass]
  dsimp only
  rw [size,show List.range 1 = [0] by rfl,List.forIn_cons]
  generalize stepEq : (fun (i : Item) (g : Family.Decl.Given) => _) = step
  have loop : (forIn s.file.ast.items [] step).run (start g s record) =
      if builtinTypes.contains s.record.name.text then .error (ownerError s)
      else .ok ([],reservedState g s record) := by
    have act : (step (.struct s.record) []).run (start g s record) =
        if builtinTypes.contains s.record.name.text then .error (ownerError s)
        else .ok (.yield [],reservedState g s record) := by
      rw [← stepEq]
      simp only [hp.1.1,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      split
      · rename_i bad
        simp only [q,Check.unit,pushType,declareTypeName,bad,↓reduceIte,StateT.run_bind,
          StateT.run_get,StateT.run_modify,StateT.run_pure,pass]
        rfl
      · rename_i ok
        have a : Allocated [] (start g s record) :=
          ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun x => by simp [start,Family.start]⟩,rfl⟩
        exact (ordinary a _ (show add [] s.record.name.text = some [(s.record.name.text,0)]
          by simp [add]; simpa using ok) (.struct []) []).1
    have h := d.items
    have i : ∀ xs st, (step (.impl s.methods) xs).run st = .ok (.yield xs,st) := by
      rw [← stepEq]; intros; rfl
    have j : ∀ xs st, (step (.model s.model) xs).run st = .ok (.yield xs,st) := by
      rw [← stepEq]; intros; rfl
    generalize s.file.ast.items = xs at h ⊢
    cases h <;> cases hb : builtinTypes.contains s.record.name.text <;>
      simp only [hb,List.forIn_cons,List.forIn_nil,StateT.run_bind,i,j,act,success,failure,↓reduceIte,Bool.false_eq_true] <;> rfl
  rw [StateT.run_bind,StateT.run_bind,StateT.run_bind]
  generalize bodyEq : (Check.unit >>= fun u => forIn u.file.items [] step >>= fun x =>
    (pure x : Check.M Family.Decl.Given)) = body
  have bodyRun : body.run (start g s record) =
      if builtinTypes.contains s.record.name.text then .error (ownerError s)
      else .ok ([],reservedState g s record) := by
    have cur : (start g s record).cur = 0 := rfl
    rw [← bodyEq,StateT.run_bind,Check.unit,StateT.run_bind,StateT.run_get,pass,
      StateT.run_pure,pass,cur,items,StateT.run_bind,loop]
    split <;> rfl
  have root : (inUnit 0 body).run (start g s record) =
      if builtinTypes.contains s.record.name.text then
        .error {ownerError s with file := some g.entry}
      else .ok ([],reservedState g s record) := by
    split at bodyRun
    · rename_i bad
      simp only [bad,↓reduceIte]
      have catchBad (k : Diag → Check.M Family.Decl.Given) :
          (tryCatch body k).run (start g s record) = (k (ownerError s)).run (start g s record) := by
        change tryCatch (body.run (start g s record)) (fun d => (k d).run _) = _
        rw [bodyRun]; rfl
      simp only [inUnit,StateT.run_bind,StateT.run_get,StateT.run_modify,pass]
      erw [catchBad]
      rfl
    · rename_i ok
      simp only [ok]
      exact Pipeline.Surface.Tr.Fragment.run_root _ _ _ _ rfl rfl bodyRun
  rw [root]
  split <;> rfl

/-- Ordinary acceptance rules out the two additional reserved built-ins.
    This is a consequence of the ordinary check, not an eligibility test. -/
theorem Declared.ordinary_owner (d : Declared g m s rs) (plain : Plain g m) :
    builtinTypes.contains s.record.name.text = false := by
  obtain ⟨st,h⟩ := plain
  cases hb : builtinTypes.contains s.record.name.text with
  | false => rfl
  | true =>
    rw [d.checker] at h
    unfold finish Check.run at h
    rw [StateT.run_bind,d.reserve,hb] at h
    contradiction

theorem Declared.allocate_record (d : Declared g m s rs) (plain : Plain g m)
    (record : Bool) :
    declareTypes.run (start g s record) = .ok ((),reservedState g s record) ∧
    Allocated [(s.record.name.text,0)] (reservedState g s record) := by
  have owner := d.ordinary_owner plain
  have a : Allocated [] (start g s record) :=
    ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun x => by simp [start,Family.start]⟩,rfl⟩
  exact ⟨by rw [d.reserve,owner]; rfl,
    (extend a (show add [] s.record.name.text = some [(s.record.name.text,0)]
      by simp [add]; simpa using owner) (.struct [])).2.2⟩

run_cmd Induction.audit ``Declared.allocate_record
#print axioms Declared.allocate_record

end F0029.B0
