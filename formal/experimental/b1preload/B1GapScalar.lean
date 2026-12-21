import B1GapHeight

namespace B1.V1.PreLoad
open Surface F0029 Receiver SetupProof Assembly

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {f : FnItem} {env : Lex.Env}
open SourceSem (recordGap children blockExprs stmtExprs)

variable {t : Table} {m fuel : Nat} {z : Size} {e : Expr} {st : StructItem}
  {act flat outer : Bool} {ss : List Stmt} {sp : Span}

-- Written height pays for the field base, function designator and else
-- wrapper, even when the lexical recursion does not visit them.
theorem scalarScan (hit : measure t m false flat e = some z) (paid : z.height ≤ fuel) :
    recordGap st fuel e = none := by
  induction m generalizing flat e z fuel with
  | zero => contradiction
  | succ m ih =>
    rw [measure.eq_def] at hit
    dsimp only at hit
    split at hit <;> try contradiction
    · rename_i b pos
      cases b
      exact wrapped hit paid (fun _ _ a _ => ih a) (fun _ a _ => ih a) _
    · split at hit <;> try contradiction
      cases hit
      cases fuel <;> first | rfl | contradiction
    · cases hit
      cases fuel <;> first | rfl | contradiction
    · cases hit
      cases fuel <;> first | rfl | contradiction
    · cases hit
      match fuel with
      | 0 | 1 => contradiction
      | _+2 => rfl
    · simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨u,a,rfl⟩ := hit
      simp [node,maxOf] at paid
      cases fuel with
      | zero => omega
      | succ k =>
        have sub := ih (fuel := k) a (by omega)
        simp only [recordGap,children,Option.orElse,List.findSome?_cons,sub,List.findSome?_nil]
    · simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨_,_,u,a,v,b,rfl⟩ := hit
      simp [node,maxOf] at paid
      cases fuel with
      | zero => omega
      | succ k =>
        have left := ih (fuel := k) a (by omega)
        have right := ih (fuel := k) b (by omega)
        simp only [recordGap,children,Option.orElse,List.findSome?_cons,left,right,List.findSome?_nil]
    · simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨_,_,u,c,v,a,w,b,rfl⟩ := hit
      simp [node,maxOf] at paid
      match fuel with
      | 0 | 1 => omega
      | k+2 =>
        have test := ih (fuel := k+1) c (by omega)
        have left := ih (fuel := k+1) a (by omega)
        have right := ih (fuel := k) b (by omega)
        simp only [recordGap,children,blockExprs,List.flatMap_nil,List.nil_append,
          List.cons_append,Option.toList_some,Option.orElse,List.findSome?_cons,
          test,left,right,List.findSome?_nil]
    · simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨_,_,xs,args,rfl⟩ := hit
      change 1 + maxOf (leaf :: xs) Size.height ≤ fuel at paid
      have designator := below (xs := leaf :: xs) List.mem_cons_self
      change 1 ≤ _ at designator
      match fuel with
      | 0 | 1 => omega
      | k+2 =>
        rw [recordGap]
        case x_3 => intros; contradiction
        apply noHit
        intro x inside
        rcases List.mem_cons.mp inside with rfl | member
        · rfl
        obtain ⟨arg,mem,rfl⟩ := List.mem_map.mp member
        obtain ⟨u,mu,size⟩ := mapped args mem
        have room := below (List.mem_cons_of_mem leaf mu)
        split at size <;> try contradiction
        exact ih size (by omega)

end B1.V1.PreLoad
