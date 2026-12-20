import SpecializationDiscoveryInventory

/-! Unchanged F0029 provider. Distinguish shapes outside its unary scalar
interface from an applicable request for which no evidence is produced.
There is one reply per source occurrence, including repeats. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open F0029.Raw.Provider (Instance specialize provide scalar Origin specialization_origin)

def target (ds : List Definition) (o : Occurrence) : Option Instance := do
  let d ← ds[o.call.target]?
  let [t] := o.site.written | none
  guard (scalar t).isSome
  return {toLocation := d.location,owner := d.owner.name,member := o.member,
          name := o.site.member.text,argument := t}

inductive Reply where
  | outside
  | refused (q : Instance)
  | emitted (q : Instance) (t : F0029.Raw.Ty) (code : TypedTLA.Expr)

def evidence (g : Graph) (ds : List Definition) (o : Occurrence) : Reply :=
  match target ds o with
  | none => .outside
  | some q => match provide (specialize g) q with
    | none => .refused q
    | some (t,code) => .emitted q t code

def Inventory.replies (i : Inventory) (g : Graph) :=
  i.hits.map fun hit => evidence g i.defs hit.result

theorem replies_length (i : Inventory) (g : Graph) :
    (i.replies g).length = i.hits.length := List.length_map _

theorem target_origin {ds o q} (h : target ds o = some q) :
    ∃ d, ds[o.call.target]? = some d ∧ q.toLocation = d.location ∧
      q.owner = d.owner.name ∧ q.member = o.member ∧
      q.name = o.site.member.text ∧ o.site.written = [q.argument] := by
  obtain ⟨d,owner,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i t written
  obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj e
  exact ⟨d,owner,rfl,rfl,rfl,rfl,written⟩

theorem refusal {g ds o q} :
    evidence g ds o = .refused q ↔
      target ds o = some q ∧ ¬∃ t, F0029.Raw.Provider.Source (specialize g) q t := by
  simp only [← F0029.Raw.Provider.provide_iff]
  cases h : target ds o with
  | none => simp [evidence,h]
  | some p =>
    cases hp : provide (specialize g) p <;> simp [evidence,h,hp] <;>
      intro eq <;> subst p <;> simp [hp]
    exact ⟨_,_,rfl⟩

theorem emitted {g ds o q t code} (h : evidence g ds o = .emitted q t code) :
    target ds o = some q ∧ provide (specialize g) q = some (t,code) := by
  unfold evidence at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨by assumption,by assumption⟩

/-- The identity proved by the production readers and the original syntax
read by the provider refer to the same selected occurrence. -/
theorem Extracted.evidence {g name budget i} (h : Extracted g name budget i)
    {hit : Hit} (m : hit ∈ i.hits) {q t code}
    (answer : Discovery.evidence g i.defs hit.result = .emitted q t code) :
    ∃ s z d file impl f c sp,
      declare.run i.source.start = .ok ((),s) ∧
      hit.visit.site.resolve.run {s with cur := hit.visit.site.caller} =
        .ok ((hit.result.spec i.defs).id,z) ∧
      i.defs[hit.result.call.target]? = some d ∧ q.toLocation = d.location ∧
      d.owner.key = (hit.result.spec i.defs).id.1 ∧
      hit.visit.site.written = [q.argument] ∧
      g.files[q.unit]? = some file ∧ file.path = q.file ∧
      file.ast.items[q.item]? = some (.impl impl) ∧ impl.ty.text = d.owner.name ∧
      impl.items[hit.result.member]? = some f ∧ f.name.text = hit.visit.site.member.text ∧
      f.body = .mk [] c.body.value sp ∧ Origin (specialize g) q c ∧
      TypedTLA.HasType (F0029.liftScope F0029.layout (F0029.Raw.locals c.env))
        code (F0029.layout c.dst.kind) ∧
      ∀ ρ result,
        TypedTLA.evalM F0029.cfg .empty (F0029.liftScope F0029.encode ρ) code = result ↔
          ∃ r, F0029.Raw.Observes c.env (some (.scalar c.dst)) c.body.value t ρ r ∧
            F0029.Slice.outcome t.shape r = result := by
  obtain ⟨s,dec,_,each⟩ := h.each
  obtain ⟨z,resolve,sel,_⟩ := occurrence_origin (each hit m)
  obtain ⟨dst,prod⟩ := emitted answer
  obtain ⟨d,source,loc,owner,member,nm,ty⟩ := target_origin dst
  obtain ⟨c,orig,_,typed,meaning⟩ := F0029.Raw.Provider.provided prod
  obtain ⟨file,impl,_,f,sp,ix,path,item,head,_,_,pos,method,_,_,_,body⟩ :=
    specialization_origin orig
  rw [member] at pos
  rw [sel.site] at nm ty
  exact ⟨s,z,d,file,impl,f,c,sp,dec,resolve,source,loc,
    by simp only [Occurrence.spec,Spec.id,Catalog.spec,owner_at source],ty,
    ix,path,item,head.trans owner,pos,method.trans nm,body,orig,typed,meaning⟩

end Independence.Discovery
