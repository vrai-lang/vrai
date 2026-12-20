import B0BodyForms

namespace F0029.B0
open Surface Surface.Check
set_option Elab.async false

variable {fs : List Ident} {k : String} {st : St} {a : Marks}
  {xs : Fields} {r : Bool} {id : Ident} {s : Source}

abbrev FieldStep := (Ident × Option Expr) → List String → Check.M (ForInStep (List String))

private theorem loop (step : FieldStep) (h : Room st k fs) (self : r = true → HasSelf st)
    (d : Nat) (fuel : 6 * 256 ≤ d)
    (run : ∀ (f : Ident) e (seen : List String) a b, f.text ∈ fs.map Ident.text → f.text ∉ seen →
      (exprAt (d+3) e (some .bool)).run (Marks.put a st) = .ok ({ty := .bool}, Marks.put b st) →
      (step (f,some e) seen).run (a.put st) = .ok (.yield (f.text :: seen), b.put st))
    (seen : List String) (nd : (xs.map (·.1.text) ++ seen).Nodup)
    (known : ∀ x ∈ xs, x.1.text ∈ fs.map Ident.text)
    (checked : ∀ x ∈ xs, ∃ e t, x.2 = some e ∧ Reads fs .boolean e t ∧
      t.depth 1 ≤ 256 ∧ (receivers e ≠ [] → r = true))
    (fr : Clear a (rhsSites xs)) :
    ∃ b, Saved k (rhsSites xs) (rhsNeeds xs) a b ∧
      (forIn xs seen step).run (a.put st) = .ok ((xs.map (·.1.text)).reverse ++ seen,b.put st) := by
  induction xs generalizing a seen with
  | nil => exact ⟨_,Saved.nil a k,rfl⟩
  | cons x xs ih =>
    obtain ⟨f,v⟩ := x
    obtain ⟨e,t,eq,read,room,need⟩ := checked _ (.head _)
    change v = some e at eq
    subst v
    simp only [rhsSites,rhsNeeds,List.flatMap_cons,Option.toList_some,List.flatMap_nil,
      List.append_nil] at fr ⊢
    simp only [List.map_cons,List.cons_append,List.nodup_cons,List.mem_append,not_or] at nd
    obtain ⟨mid,save,expr⟩ := (read.check h (fun ne => self (need ne))).1
      (d := d) fr.left (by omega) (.inr rfl)
    have head := run f e seen a mid (known _ (.head _)) nd.1.2 expr
    have next : (xs.map (·.1.text) ++ f.text :: seen).Nodup := by
      rw [List.nodup_append] at nd ⊢
      refine ⟨nd.2.1,List.nodup_cons.mpr ⟨nd.1.2,nd.2.2.1⟩,?_⟩
      intro x hx y hy eq
      subst y
      rcases List.mem_cons.mp hy with rfl | hy
      · exact nd.1.1 hx
      · exact nd.2.2.2 x hx x hy rfl
    obtain ⟨b,last,more⟩ := ih (f.text :: seen) next (List.forall_mem_cons.mp known).2
      (List.forall_mem_cons.mp checked).2 (save.after fr)
    refine ⟨b,save.seq last fr,?_⟩
    rw [List.forIn_cons,StateT.run_bind,head,List.map_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append]
    exact more

theorem Supplied.done (u : Supplied fs r xs) :
    (boolFields fs).find? (fun f => !(xs.map (·.1.text)).reverse.contains f.name) = none := by
  apply List.find?_eq_none.mpr
  intro a mem
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
  simp [u.total f hf]

structure InRecord (st : St) (k : String) (s : Source) extends Room st k s.fs where
  own : st.body.owner = some (.def_ 0)
  uses : st.units[0]!.uses = []
  root : st.units[0]!.pre = ""
  generic : st.genericStructs = {}
  name : st.names.get? s.record.name.text = some (.def_ 0)

private theorem ok_bind {α β : Type} {x : α} {f : α → Except Diag β} :
    (Except.ok x >>= f) = f x := rfl

set_option maxHeartbeats 1800000 in
theorem InRecord.struct_check (h : InRecord st k s) (self : r = true → HasSelf st)
    (owner : (id.text == s.record.name.text || id.text == "Self") = true)
    (u : Supplied s.fs r xs) (fr : Clear a (rhsSites xs)) (p sp : Span)
    (d : Nat) (fuel : 6 * 256 ≤ d) :
    ∃ b, Saved k (rhsSites xs) (rhsNeeds xs) a b ∧
      (structExprAt (d+4) ⟨[id],p⟩ [] xs none (some (.def_ 0)) sp).run (a.put st) =
        .ok ({ty := .def_ 0},b.put st) := by
  let t := a.put st
  have own : t.body.owner = some (.def_ 0) := h.own
  have scope : (scopedPath ⟨[id],p⟩).run t = .ok ((0,[id]),t) := by
    have cur : t.cur = 0 := h.cur
    have uses : t.units[0]!.uses = [] := h.uses
    simp [scopedPath,scopedPath.go,cur]
    rfl
  have ty : (defOf 0).run t = .ok (t.types[0]!,t) := rfl
  have fields : t.types[0]!.kind = .struct (boolFields s.fs) := h.fields
  have pre : t.units[0]!.pre = "" := h.root
  have gen : t.genericStructs.contains id.text = false := by
    rw [show t.genericStructs = _ from h.generic]; simp
  have name : (id.text == "Self") = false → t.names.get? id.text = some (.def_ 0) := by
    intro ne
    simp [ne] at owner
    rw [owner]; exact h.name
  change ∃ b : Marks, Saved k (rhsSites xs) (rhsNeeds xs) a b ∧
    (structExprAt (d+4) ⟨[id],p⟩ [] xs none (some (.def_ 0)) sp).run t = .ok ({ty := .def_ 0},b.put st)
  rw [structExprAt] <;> try solve | simp
  dsimp only
  cases eq : id.text == "Self"
  case' false =>
    simp only [↓reduceIte,Bool.false_eq_true,pure_bind,StateT.run_bind,
      StateT.run_get,scope,ok_bind,pre,String.empty_append,gen,List.isEmpty_nil,
      Bool.not_true,ty,fields,name eq]
  case' true =>
    simp only [↓reduceIte,pure_bind,StateT.run_bind,StateT.run_get,own,ok_bind,ty,fields]
  all_goals
    generalize stepEq : (fun (x : Ident × Option Expr) (_ : List String) => _) = step
    obtain ⟨b,saved,run⟩ := loop step h.toRoom self d fuel (by
      intro f e seen a b mem ne value
      rw [← stepEq]
      simp only [field_hit mem,show seen.contains f.text = false by simpa using ne,
        Bool.false_eq_true,↓reduceIte,StateT.run_bind,value,ok_bind]
      rfl) [] (by simpa using u.distinct) u.known u.checked fr
    refine ⟨b,saved,?_⟩
    rw [show t = a.put st from rfl,run,ok_bind]
    simp only [List.append_nil]
    rw [u.done]
    rfl

end F0029.B0
