import B0Schedule

namespace F0029.B0
open Surface Machine

def roots (ms : List Machine.Function) :=
  ms.filterMap fun f =>
    if f.params.isEmpty && f.result == .bool then some (f.key,f.body) else none

def plan (s : Source) (ms : List Machine.Function) (a b : Machine.Term) : Machine.Program :=
  ⟨s.record.name.text,shape s.fs.length,.give a,.give b,[],[],roots ms,none,[],ms,[]⟩

variable {g : Graph} {m : String} {s : Source} {rs : List Reference} {h : Frame.Input}

theorem Declared.inventory (d : Declared g m s rs) (hdr : HeaderFor s rs h) :
    s.file.ast.items.filterMap (fun
      | .struct r => if r.name.text == h.init.owner.text then some r else none
      | _ => none) = [s.record] ∧
    s.file.ast.items.filterMap (fun | .impl i => some i | _ => none) = [s.methods] ∧
    s.file.ast.items.filterMap (fun | .fn f => some f | _ => none) = [] := by
  have t := d.items
  generalize s.file.ast.items = items at t ⊢
  cases t <;> simp [hdr.init,Reference.framed,hdr.initialOwner]

theorem Declared.single (d : Declared g m s rs) (hdr : HeaderFor s rs h) :
    resolveInput g m h = resolveInline s.file.ast.items h := by
  have t := d.items
  have mono := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.record).1).1
  simp only [resolveInput,d.files,resolveSingle,hdr.domains,hdr.given,hdr.closed]
  generalize s.file.ast.items = items at t ⊢
  generalize s.record = st at t mono
  cases st with
  | mk id ps fields derived sp =>
    simp at mono
    subst ps
    cases t <;> rfl

private theorem ok_bind {a : α} {k : α → Except Stop β} :
    (Except.ok a >>= k) = k a := rfl

private theorem need_some {e x} : need (α := α) e (some x) = .ok x := rfl

set_option maxHeartbeats 1000000 in
theorem resolve_input (d : Declared g m s rs) (hdr : HeaderFor s rs h)
    {ms a b} (methods : forIn s.methods.items (layout s) methodStep = .ok (layout s ms))
    (helpers : ∀ l, forIn s.methods.items [] (helperStep s l) = .ok [])
    (init : readAction s ms s.initial.member.text false = some (.give a))
    (step : readAction s ms s.step.member.text true = some (.give b)) :
    resolveInput g m h = .ok (plan s ms a b) := by
  rw [d.single hdr]
  obtain ⟨st,impl,globals⟩ := d.inventory hdr
  have test : (s.record.typeParams.isEmpty && s.record.derived.isEmpty &&
      s.methods.ty.text == s.record.name.text && s.methods.tyArgs.isEmpty &&
      s.methods.typeParams.isEmpty && s.methods.traitPath.isNone &&
      s.methods.traitArgs.isEmpty && s.methods.bounds.isEmpty &&
      distinct (s.methods.items.map (·.name.text)) &&
      distinct ([] : List String) && h.init.owner.text == s.record.name.text &&
      h.next.owner.text == s.record.name.text && h.init.member.text != h.next.member.text) = true := by
    have r := d.record
    have i := d.impl
    simp only [Bool.and_eq_true] at r i
    simp [r.1.1,r.1.2,i.1.1.1.1.1,i.1.1.1.1.2,i.1.1.1.2,i.1.1.2,i.1.2,i.2,
      d.methods,hdr.init,hdr.next,Reference.framed,hdr.initialOwner,hdr.stepOwner,hdr.different,
      show distinct [] = true from rfl]
  have ty : pack Shape.pair ((layout s).columns.map Prod.snd) = some (shape s.fs.length) :=
    packed_shape d.positive
  unfold resolveInline
  erw [st,impl,globals]
  simp only [List.map_nil,test,ite_true,d.env hdr,ok_bind,ty,d.noBounds,
    need_some,List.forIn_nil,List.mapM_nil,pure_bind]
  erw [methods,ok_bind,hdr.init,hdr.next,helpers (layout s ms),ok_bind]
  unfold readAction at init step
  erw [init,step]
  simp only [need_some,ok_bind,hdr.nonempty,Bool.not_false,Bool.or_true,Bool.true_or,ite_true]
  rfl

end F0029.B0
