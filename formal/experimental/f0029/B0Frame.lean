import B0Declarations

namespace F0029.B0
open Surface Rules

/-- A reference in the F0029 producer keeps both source spans. -/
def Reference.framed (r : Reference) : Frame.Ref :=
  ⟨r.owner,r.member,r.path,r.expr⟩

theorem reference_ok {o e r} (h : (reference o e).Yields r) :
    e = r.framed.expr ∧ r.owner.text = o := by
  unfold reference at h
  split at h <;> try exact (stop_iff.mp h).elim
  rw [ensure_bind,pure_iff] at h
  obtain ⟨key,rfl⟩ := h
  exact ⟨rfl,eq_of_beq key⟩

theorem written {xs rs o} (h : Across (fun e r => (reference o e).Yields r) xs rs) :
    xs = (rs.map Reference.framed).map Frame.Ref.expr ∧ ∀ r ∈ rs, r.owner.text = o := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    exact ⟨by rw [List.map_cons,List.map_cons,(reference_ok h).1,ih.1],
      List.forall_mem_cons.mpr ⟨(reference_ok h).2,ih.2⟩⟩

structure HeaderFor (s : Source) (rs : List Reference) (a : Frame.Input) : Prop where
  domains : a.domains = []
  given : a.given = []
  closed : a.assumptions = .absent
  init : a.init = s.initial.framed
  next : a.next = s.step.framed
  invs : a.invs = rs.map Reference.framed
  nonempty : a.invs.isEmpty = false
  initialOwner : s.initial.owner.text = s.record.name.text
  stepOwner : s.step.owner.text = s.record.name.text
  different : s.initial.member.text ≠ s.step.member.text
  owners : ∀ r ∈ rs, r.owner.text = s.record.name.text

theorem Declared.frame {g m s rs} (d : Declared g m s rs) :
    ∃ a : Frame.Selected g m, HeaderFor s rs a.header := by
  have named : Frame.named s.file.ast.items m = [s.model] := by
    have t := d.items
    have e := d.selected
    generalize s.file.ast.items = items at t ⊢
    cases t <;> simp [Frame.named,e]
  have h := d.config
  unfold settings at h
  split at h <;> try exact (stop_iff.mp h).elim
  rename_i i a si n b sn q xs sq z flag sz es
  simp only [ensure_bind,beq_iff_eq] at h
  obtain ⟨ki,kn,kq,kz,h⟩ := h
  obtain ⟨u,hu,h₁⟩ := bind_iff.mp h
  obtain ⟨v,hv,h₂⟩ := bind_iff.mp h₁
  obtain ⟨ne,h₃⟩ := ensure_bind.mp h₂
  clear h h₁ h₂
  split at h₃ <;> try exact (stop_iff.mp h₃).elim
  rename_i args sa
  obtain ⟨pop,h₁⟩ := ensure_bind.mp h₃
  obtain ⟨refs,href,h₂⟩ := bind_iff.mp h₁
  clear h₃ h₁
  split at h₂ <;> try exact (stop_iff.mp h₂).elim
  rename_i sf
  obtain ⟨rfl,rfl,rsEq⟩ := Settings.mk.inj (pure_iff.mp h₂)
  subst refs
  obtain ⟨ea,oa⟩ := reference_ok hu
  obtain ⟨eb,ob⟩ := reference_ok hv
  obtain ⟨values,owners⟩ := written (mapped href)
  let hd : Frame.Input := ⟨[],[],⟨i.span,si⟩,s.initial.framed,⟨n.span,sn⟩,s.step.framed,
    .absent,.explicit ⟨q.span,sq⟩ (rs.map Reference.framed) sa ⟨z.span,sz⟩ false sf⟩
  have origin : Frame.selectInput g m = some hd := by
    have read := Frame.refs_iff.mpr values
    rw [Frame.selectInput,d.files]
    simp [d.path,named,d.unbased,guard,es,Frame.parseInput,Frame.domains,Frame.bindings,
      ki,kn,Frame.readClaims,kq,kz,Frame.readTail,Except.toOption,read,
      Frame.ref_iff.mpr ea,Frame.ref_iff.mpr eb,hd]
  refine ⟨⟨hd,origin⟩,rfl,rfl,rfl,rfl,rfl,rfl,?_,oa,ob,by simpa using ne,owners⟩
  change (rs.map Reference.framed).isEmpty = false
  rw [values] at pop
  simpa using pop

end F0029.B0
