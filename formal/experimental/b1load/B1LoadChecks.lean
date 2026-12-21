import B1LoadFrame

namespace B1.V1.LoadProof
open Surface F0029 SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {u : Frame.Input} {f : FnItem}
open _root_.Scope (boundsIn boundsOf payloadTypes GeneratedOcc CheckId structFields)

private theorem fields (xs : List Item) (key : String) :
    structFields xs key = ((stateOf xs key).map StructItem.fields).getD [] := by
  suffices (xs.findSome? fun
      | .struct a => if a.name.text = key ∧ a.typeParams = [] then some a.fields else none
      | _ => none) = (stateOf xs key).map StructItem.fields by
    exact congrArg (fun o => o.getD []) this
  induction xs with
  | nil => rfl
  | cons it xs ih =>
    cases it <;> first | exact ih | skip
    rename_i a
    simp only [stateOf,List.findSome?_cons] at ih ⊢
    by_cases hit : a.name.text = key ∧ a.typeParams = []
    · simp only [ite_eq_left hit]; rfl
    · simp only [ite_eq_right hit]; exact ih

private def check : FieldDecl × Nat → Option CheckId
  | (f,i) => match f.ty with
    | .mk (.range ..) sp => some ⟨i,f.name.text,0,sp.lo,sp.hi⟩
    | _ => none

-- There are no aliases or variants in the admitted declarations.
-- Count direct range sites in *field* order, retaining range spans.
private theorem one {xs : List Item} {d : FieldDecl} {k} (ts : Tables xs)
    (ok : Direct d.ty k) (i : Nat) :
    (boundsIn 127 xs i d).map CheckId.of = (check (d,i)).toList := by
  obtain ⟨n,t,p⟩ := d
  cases ok with
  | range => rfl
  | flag =>
    change (List.map CheckId.of ((_root_.Scope.indexed 0
      ((payloadTypes xs "Bool").flatMap (boundsOf 127 xs xs.length) ++ [])).map
        (fun (j,sp) => GeneratedOcc.mk i n j sp))) = []
    rw [ts.payloads]
    rfl
  | int =>
    change (List.map CheckId.of ((_root_.Scope.indexed 0
      ((payloadTypes xs "Int").flatMap (boundsOf 127 xs xs.length) ++ [])).map
        (fun (j,sp) => GeneratedOcc.mk i n j sp))) = []
    rw [ts.payloads]
    rfl

private theorem checks {xs : List Item} (ts : Tables xs) (fs : List FieldDecl)
    (ds : ∀ a ∈ fs.map make, Direct a.decl.ty a.kind) (i : Nat) :
    ((_root_.Scope.indexed i fs).flatMap (fun (j,f) => boundsIn 127 xs j f)).map CheckId.of =
      (fs.zipIdx i).filterMap check := by
  induction fs generalizing i with
  | nil => rfl
  | cons d fs ih =>
    have head := one (d := d) ts (ds (make d) List.mem_cons_self) i
    have tail := ih (fun a mem => ds a (List.mem_cons_of_mem _ mem)) (i+1)
    simp only [_root_.Scope.indexed,List.flatMap_cons,List.map_append,List.zipIdx_cons,
      List.filterMap_cons,head,tail]
    cases check (d,i) <;> rfl

theorem generated (s : Formed g c h q) (room : Within q.cost)
    {w} (o : InOrder h w) (state : fr.state = h.state) :
    h.inv.generated.map CheckId.of = frameBounds fr := by
  have owner : _root_.Scope.stateName h.selected = some h.state.name.text := by
    unfold _root_.Scope.stateName
    rw [o.original,← o.init.1]
    rfl
  unfold Header.inv _root_.Scope.inventory frameBounds
  dsimp only
  rw [_root_.Scope.generatedChecks,owner]
  simp only [fields,(declarations s).1,state,Option.map_some,Option.getD_some]
  exact checks (tables s) h.state.fields (measuredFields s room).1 0

#print axioms generated
end B1.V1.LoadProof
