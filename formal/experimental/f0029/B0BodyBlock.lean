import B0BodyWrites

namespace F0029.B0
open Surface Surface.Check
set_option Elab.async false

open Pipeline.Surface.Tr.Fragment (checkBody headerKey)
open Family.Decl (enterBody)
variable {k : String} {st : St} {a : Marks} {xs : Fields} {r : Bool} {id : Ident}
  {s : Source} {f : FnItem}

private theorem ok_bind {α β : Type} {x : α} {g : α → Except Diag β} :
    (Except.ok x >>= g) = g x := rfl

private def push (st : St) : St :=
  {st with body := {st.body with scopes := [] :: st.body.scopes}}

private def pop (st : St) : St :=
  {st with body := {st.body with scopes := st.body.scopes.tail}}

private theorem scope_run {α : Type} (st : St) (act : Check.M α) :
    (Check.scope act).run st = (act.run (push st)).map fun x => (x.1,pop x.2) := by
  have catch_run {a : Check.M α} {k : Diag → Check.M α} {t : St} :
      (tryCatch a k).run t = tryCatch (a.run t) (fun d => (k d).run t) := rfl
  simp only [Check.scope,enter,leave,StateT.run_bind,StateT.run_modify,
    pure_bind,catch_run]
  cases eq : act.run (push st) with
  | ok x => cases x; unfold push at eq; rw [eq]; rfl
  | error d => unfold push at eq; rw [eq]; rfl

private theorem act_expr (h : InRecord st k s) (self : r = true → HasSelf st)
    (owner : (id.text == s.record.name.text || id.text == "Self") = true)
    (u : Supplied s.fs r xs) (p sp : Span) (fr : Clear a (sp :: rhsSites xs))
    (d : Nat) (fuel : 6 * 256 ≤ d) :
    ∃ b, Saved k (sp :: rhsSites xs) (sp :: rhsNeeds xs) a b ∧
      (exprAt (d+7) (.mk (.struct ⟨[id],p⟩ [] xs none) sp) (some (.def_ 0))).run (a.put st) =
        .ok ({ty := .def_ 0}, b.put st) := by
  obtain ⟨b,save,run⟩ := h.struct_check self owner u fr.tail p sp d fuel
  let e := Expr.mk (.struct ⟨[id],p⟩ [] xs none) sp
  have inner : (exprBodyAt (d+5) e (some (.def_ 0))).run (a.put st) =
      .ok ({ty := .def_ 0}, b.put st) := by
    unfold e
    rw [exprBodyAt] <;> try solve | simp
    exact run
  refine ⟨_,save.record fr st,?_⟩
  have written := record_expr (e := e) h.toActive (save.root fr) inner
  unfold e at written
  rw [exprAt,StateT.run_bind,written,ok_bind]
  simp only [expectedV,Expr.k,expectTy,StateT.run_bind,StateT.run_get,
    pure_bind,Pipeline.Surface.Tr.Fragment.compatible_self,coerce,
    show needsCoerce (.def_ 0) (.def_ 0) = false by rfl,Bool.not_false,
    Bool.false_eq_true,↓reduceIte,V.negative,Option.map_none,Option.getD_none,Bool.and_false,ite_self]
  split <;> first | rfl | split <;> first | rfl | split <;> rfl

private theorem act_block (h : InRecord (push st) k s) (self : r = true → HasSelf (push st))
    (owner : (id.text == s.record.name.text || id.text == "Self") = true)
    (u : Supplied s.fs r xs) (p sp outer : Span) (fr : Clear a (sp :: rhsSites xs))
    (d : Nat) (fuel : 6 * 256 ≤ d) :
    ∃ b, Saved k (sp :: rhsSites xs) (sp :: rhsNeeds xs) a b ∧
      (stepBlockAt (d+9) (.mk [] (.mk (.struct ⟨[id],p⟩ [] xs none) sp) outer) (.def_ 0)).run
        (a.put st) = .ok ((),b.put st) := by
  obtain ⟨b,save,run⟩ := act_expr h self owner u p sp fr d fuel
  refine ⟨b,save,?_⟩
  rw [stepBlockAt,scope_run,List.forIn_nil,StateT.run_bind,StateT.run_pure,pure_bind]
  rw [stepAt] <;> simp only [Expr.k]
  rw [actionCallAt] <;> simp only [Expr.k,StateT.run_bind,StateT.run_pure,pure_bind,
    show push (a.put st) = a.put (push st) from rfl,run]
  rfl

private theorem pred_block {e x} (h : InRecord (push st) k s) (self : HasSelf (push st))
    (read : Reads s.fs .boolean e x) (room : x.depth 1 ≤ 256)
    (outer : Span) (fr : Clear a (liveSites e)) (d : Nat) (fuel : 6 * 256 ≤ d) :
    ∃ b, Saved k (liveSites e) (receivers e) a b ∧
      (blockAt (d+4) (.mk [] e outer) (some .bool)).run (a.put st) =
        .ok ({ty := .bool},b.put st) := by
  obtain ⟨b,save,run⟩ := (read.check h.toRoom (fun _ => self)).1
    (d := d) fr (by omega) (.inr rfl)
  refine ⟨b,save,?_⟩
  rw [blockAt,scope_run,List.forIn_nil,StateT.run_bind,StateT.run_pure,pure_bind,
    StateT.run_bind,show push (a.put st) = a.put (push st) from rfl,run]
  rfl

def methodKey (s : Source) (f : FnItem) := headerKey (header s f)
def inside (s : Source) (f : FnItem) := enterBody (namesOf s) 0 (header s f)

private theorem ready {g m rs} (d : Declared g m s rs) (plain : Plain g m) (f : FnItem) :
    InRecord (push (inside s f (tableState g s true))) (methodKey s f) s := by
  have n := (d.record_scope plain true).hit
  rw [table_frame]
  refine ⟨⟨⟨rfl,rfl,rfl,rfl⟩,?_,rfl⟩,rfl,rfl,rfl,rfl,n⟩
  rw [← bool_columns]; rfl

private theorem has (st : St) (s : Source) (f : FnItem) (recv : f.selfParam.isSome = true) :
    HasSelf (push (inside s f st)) := by
  simp [HasSelf,push,inside,enterBody,Family.Decl.context,header,recv]

theorem Method.check {g m rs} (d : Declared g m s rs) (plain : Plain g m)
    (h : Method s f) (fr : Clear a (bodySites f)) :
    ∃ b, Saved (methodKey s f) (bodySites f) (needed f) a b ∧
      (checkBody 0 f).run (a.put (inside s f (tableState g s true))) =
        .ok ((),b.put (inside s f (tableState g s true))) := by
  have ok := ready d plain f
  cases h with
  | pred body read fuel =>
    obtain ⟨sp,eq⟩ := body.tail
    obtain ⟨sites,needs⟩ := read.sites eq
    rw [sites] at fr
    obtain ⟨b,save,run⟩ := pred_block ok (has _ _ _ body.self) read fuel sp fr 99996 (by decide)
    refine ⟨b,by rw [sites,needs]; exact save,?_⟩
    rw [checkBody,body.kind,eq]
    simp only [StateT.run_bind,Check.block,show checkDepth = 99996 + 4 by rfl,run]
    rfl
  | act body owner fields =>
    obtain ⟨sp,eq⟩ := body.tail
    rw [bodySites,eq] at fr
    obtain ⟨b,save,run⟩ := act_block ok (fun hr => has _ _ _ (body.self.trans hr))
      owner fields _ _ sp fr 99991 (by decide)
    refine ⟨b,by rw [bodySites,needed,eq]; exact save,?_⟩
    rw [checkBody,body.kind,eq]
    exact run

run_cmd Induction.audit ``Method.check
#print axioms Method.check

end F0029.B0
