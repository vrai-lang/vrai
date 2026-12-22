import B0Input

namespace F0029.B0
open Surface Machine Rules

variable {ps : List (Predicate n)} {ms : List Machine.Function}

theorem method_evidence (h : Across HasMethod ps ms) :
    Nonempty (Machine.Evidence (Method (shape n)) ms) ∧
    Nonempty (Machine.Evidence (Machine.Predicate (shape n)) ((roots ms).map Prod.snd)) := by
  induction h with
  | nil => exact ⟨⟨.nil⟩,⟨.nil⟩⟩
  | cons head _ ih =>
    cases head with
    | mk rel =>
      obtain ⟨v⟩ := rel.value
      obtain ⟨⟨methods⟩,⟨predicates⟩⟩ := ih
      exact ⟨⟨.cons v methods⟩,⟨.cons v predicates⟩⟩

theorem method_at (h : Across HasMethod ps ms) (nd : (ps.map (·.decl.name.text)).Nodup)
    (i : Fin ps.length) :
    ∃ t, (roots ms).lookup (ps.get i).decl.name.text = some t ∧ Represents (ps.get i).body t := by
  induction h with
  | nil => exact Fin.elim0 i
  | @cons p v ps ms head _ ih =>
    cases head with
    | @mk t rel =>
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨t,by simp [roots],rel⟩
      obtain ⟨x,hx,r⟩ := ih tail j
      have diff : (ps.get j).decl.name.text ≠ p.decl.name.text := by
        intro eq
        exact absent (List.mem_map.mpr ⟨_,ps.get_mem j,eq⟩)
      refine ⟨x,?_,r⟩
      change ((p.decl.name.text,t) :: roots ms).lookup (ps.get j).decl.name.text = some x
      rw [List.lookup,beq_eq_false_iff_ne.mpr diff]
      exact hx

/-- Each physical request uses its own written reference and the body at
    its independently selected declaration index. -/
def Requested (ps : List (Predicate n)) (r : Request ps.length) (t : Machine.Term) : Prop :=
  Represents (ps.get r.target).body t

theorem request_terms {rs : List Reference} {qs : List (Request ps.length)}
    (h : Across HasMethod ps ms) (nd : (ps.map (·.decl.name.text)).Nodup)
    (s : Source) (a b) (owners : ∀ r ∈ rs, r.owner.text = s.record.name.text)
    (spec : Across (fun r q => (request ps r).Yields q) rs qs) :
    rs = qs.map Request.written ∧ ∃ ts,
      (plan s ms a b).requests (rs.map Reference.framed) = some ts ∧
      Across (Requested ps) qs ts := by
  induction spec with
  | nil => exact ⟨rfl,[],rfl,.nil⟩
  | @cons r q rs qs head _ ih =>
    obtain ⟨owner,tail⟩ := List.forall_mem_cons.mp owners
    obtain ⟨same,ts,ht,links⟩ := ih tail
    obtain ⟨i,found,eq⟩ := bind_iff.mp head
    cases pure_iff.mp eq
    have hit := List.find?_some (demanded found)
    have key := eq_of_beq hit
    obtain ⟨x,lookup,rel⟩ := method_at h nd i
    rw [key] at lookup
    have get : (plan s ms a b).lookup r.framed = some x := by
      simp [Machine.Program.lookup,Reference.framed,plan,owner,lookup]
    exact ⟨congrArg (r :: ·) same,x :: ts,by
      rw [List.map_cons,Machine.Program.requests,get,ht]; rfl,.cons rel links⟩

theorem request_evidence {qs ts} (h : Across (Requested ps) qs ts) :
    Nonempty (Machine.Evidence (Machine.Predicate (shape n)) ts) ∧ ts.length = qs.length := by
  induction h with
  | nil => exact ⟨⟨.nil⟩,rfl⟩
  | cons head _ ih =>
    obtain ⟨⟨tail⟩,len⟩ := ih
    obtain ⟨v⟩ := Represents.value head
    exact ⟨⟨.cons v tail⟩,congrArg Nat.succ len⟩

end F0029.B0
