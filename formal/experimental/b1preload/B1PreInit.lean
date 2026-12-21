import B1PreLayout

namespace B1.V1.PreLoad
open Surface F0029 Receiver SetupProof Assembly

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {f : FnItem} {env : Lex.Env}

theorem mapped {xs : List α} {fn : α → Option β} {ys}
    (ok : xs.mapM fn = some ys) {x} (mem : x ∈ xs) : ∃ y ∈ ys, fn x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨head,hit,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest,more,last⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj last
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,List.mem_cons_self,hit⟩
    obtain ⟨b,inList,eq⟩ := ih more later
    exact ⟨_,List.mem_cons_of_mem _ inList,eq⟩

theorem methodSize (s : Formed g c h q) (room : Within q.cost) (mem : f ∈ h.methods) :
    ∃ t root, bodySize t f = some root ∧ root.height ≤ 256 ∧
      2 * root.expanded + 12 ≤ SourceSem.budget := by
  have costs' := s.counted
  simp only [costs,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at costs'
  obtain ⟨ws,_,t,_,ms,ok,eq⟩ := costs'
  obtain ⟨root,inside,hit⟩ := mapped ok mem
  rw [← eq] at room
  exact ⟨_,root,hit,Strict.root_room room (List.mem_append_right _ inside)⟩

theorem initRead {refs} (read : Lex.method (schedule h) env f = some refs)
    (name : f.name.text = h.init) :
    f.kind = .action ∧ ∃ r : Literal, ∃ sp v, f.body = .mk [] r.expr sp ∧
      Lex.writes (Lex.resolve 127) env true r.expr = some v := by
  simp only [Lex.method,schedule,name,beq_self_eq_true,Bool.or_true,↓reduceIte,
    bind,Option.bind_eq_some_iff,guard_ok] at read
  obtain ⟨_,_,_,both,_,_,hit⟩ := read
  have act := (Bool.and_eq_true_iff.mp both).1
  split at hit <;> try contradiction
  next e sp eq =>
    obtain ⟨v,ok,_⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨r,rfl⟩ := shape ok
    refine ⟨?_,r,sp,v,eq,ok⟩
    generalize f.kind = k at act ⊢
    cases k <;> first | rfl | contradiction

structure Initial (h : Header) (fr : SourceSem.Frame) (r : Literal) (env : Lex.Env)
    (t : Table) (z : Size) : Prop where
  fixed : Fixed h env
  tail : ∃ sp, fr.init.body = .mk [] r.expr sp
  writes : ∃ v, Lex.writes (Lex.resolve 127) env true r.expr = some v
  size : measure t 241 true true r.expr = some z
  height : z.height ≤ 256
  budget : 2*z.expanded ≤ 510

theorem initialRead {u} (s : Formed g c h q) (room : Within q.cost)
    (sel : Selection g c h fr u) : ∃ r env t z, Initial h fr r env t z := by
  have pick := sel.init
  rw [sel.methods,sel.member] at pick
  have mem := List.mem_of_find?_eq_some pick
  have name : fr.init.name.text = h.init := of_decide_eq_true (List.find?_some
    (p := fun x : FnItem => decide (x.name.text = h.init)) pick)
  obtain ⟨env,_,fixed,lex⟩ := methodRead s mem
  obtain ⟨act,r,sp,v,tail,wr⟩ := initRead lex name
  obtain ⟨t,root,measured,ht,fuel⟩ := methodSize s room mem
  simp only [bodySize,act,tail,block,Bool.true_or,bind,
    Option.bind_eq_some_iff,Option.pure_def,List.mapM_nil,
    Option.some.injEq] at measured
  obtain ⟨_,_,_,rfl,z,hit,rfl⟩ := measured
  simp [node,maxOf,SourceSem.budget] at ht fuel
  exact ⟨r,env,t,z,fixed,⟨sp,tail⟩,⟨v,wr⟩,hit,by omega,by omega⟩

end B1.V1.PreLoad
