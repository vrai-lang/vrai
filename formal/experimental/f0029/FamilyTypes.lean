import FamilyAllocate
import FamilyReaders
import Pipeline.Surface.Tr.FragmentSpecs

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check

structure Plan where
  names : Names
  edits : List (St → St)

def plan (carrier : String) (xs : List Item) : Option Plan := do
  let (ns,false) ← xs.foldlM (index carrier) ([],true) | none
  return ⟨ns, ← xs.mapM (edit ns)⟩

def typePasses : Check.M Unit := do
  declareTypes
  declareConsts false
  checkGivens
  defineTypes

def Plan.result (p : Plan) (xs : List Item) (labels : List Ident) (s : St) : St :=
  applyEdits (xs.foldl (reserve labels) s) p.edits

structure Typed (ns : Names) (s last : St) : Prop where
  success : typePasses.run s = .ok ((),last)
  scope : Scope ns last
  frame : last = {s with
    types := last.types, typeUnits := last.typeUnits, names := last.names,
    atoms := last.atoms, ctors := last.ctors,
    typed := last.typed, tyAt := last.tyAt, boundNames := last.boundNames, boundExprs := last.boundExprs}

theorem type_passes {g : Graph} {f : SourceFile} {m : ModelItem} {p : Plan} (h : Frame.Header)
    (one : h.more = []) (entries : m.entries = h.entries)
    (empty : Check.constItems f.ast = [])
    (ok : plan h.carrier.text f.ast.items = some p) :
    Typed p.names (start g f m) (p.result f.ast.items h.labels (start g f m)) := by
  unfold plan at ok
  cases build : f.ast.items.foldlM (index h.carrier.text) ([],true) with
  | none => simp [build] at ok
  | some pair =>
    obtain ⟨ns,done⟩ := pair
    cases done <;> simp [build] at ok
    cases edits : f.ast.items.mapM (edit ns) <;> simp [edits] at ok
    rename_i es
    subst p
    let s := start g f m
    let t := f.ast.items.foldl (reserve h.labels) s
    have blank : Allocated [] s :=
      ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun x => by simp [s,start]⟩,rfl⟩
    obtain ⟨first,a⟩ := declare_types blank rfl h one entries build
    have keep : t = {s with
      types := t.types, typeUnits := t.typeUnits,
      names := t.names, atoms := t.atoms} := reserve_frame s _ _
    have units : t.units = s.units := by rw [keep]
    have consts : (declareConsts false).run t = .ok ((),t) := by
      apply no_constants (s := t) _ h one _ a.cur
      · rw [units]; exact empty
      · rw [units]; rfl
      · rw [keep]; exact entries
    have givens : checkGivens.run t = .ok ((),t) := by
      unfold checkGivens
      rw [StateT.run_bind,StateT.run_get,pure_bind]
      dsimp only
      rw [units]
      rfl
    have steps : t.units[0]!.file.items.mapM (edit ns) = some es := by
      rw [units]; exact edits
    have ready : BoundReady t := by
      rw [keep]
      exact ⟨rfl,rfl,rfl,rfl,fun _ => Or.inl (by simp [s,start])⟩
    obtain ⟨defined,changes⟩ := define_types (s := t) a.toScope ready (by rw [units]; rfl) steps
    refine ⟨?_,changes.scope a.toScope,?_⟩
    · unfold typePasses
      rw [StateT.run_bind,first]
      change (declareConsts false >>= fun _ => checkGivens >>= fun _ => defineTypes).run t = _
      rw [StateT.run_bind,consts]
      change (checkGivens >>= fun _ => defineTypes).run t = _
      rw [StateT.run_bind,givens]
      exact defined
    · change applyEdits t es = _
      unfold Changes at changes
      rw [changes]
      change _ = {s with
        types := (applyEdits t es).types, typeUnits := (applyEdits t es).typeUnits,
        names := (applyEdits t es).names, atoms := (applyEdits t es).atoms,
        ctors := (applyEdits t es).ctors, typed := (applyEdits t es).typed,
        tyAt := (applyEdits t es).tyAt, boundNames := (applyEdits t es).boundNames,
        boundExprs := (applyEdits t es).boundExprs}
      rw [changes,keep]

theorem Typed.same_names {s t u v ns} (a : Typed ns s t) (b : Typed ns u v) (x : String) :
    t.names.get? x = v.names.get? x := (a.scope.names x).trans (b.scope.names x).symm

run_cmd Induction.audit ``type_passes
run_cmd Induction.audit ``Typed.same_names

end F0029.Family.Decl
