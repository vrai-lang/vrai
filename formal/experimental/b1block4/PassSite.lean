import PassLeaf

namespace B1.V1.Pass
open Surface F0029

private def readArg (env : Lex.Env) : Arg → Option Lex.Value
  | .mk none a => Lex.resolve 126 env false a
  | _ => none

private def priceArg (t : Table) : Arg → Option Size
  | .mk none a => measure t 240 false true a
  | _ => none

variable {b a : Entry} {pre : List Entry} {u : Leaf.Site} {sp : Span}

-- Invert the scheduled reading at the actual designator. The selected
-- signature contains the original declaration span, not the use span.
private theorem reference (r : Recorded b) (before : Before pre b)
    (tail : b.fn.body = .mk [] u.expr sp) :
    ∃ a ∈ pre, u.id.text = a.key ∧ b.kind = a.kind ∧
      ∃ vs, u.args.mapM (readArg b.locals) = some vs ∧
        vs.map Lex.Value.kind = a.params.map Lex.Binder.kind ∧
        b.uses = ⟨.helper,u.id.span,a.signature.1⟩ :: vs.flatMap Lex.Value.uses := by
  have body := r.body
  simp [tail,Lex.block] at body
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at body
  obtain ⟨v,hit,eq⟩ := body
  rw [Leaf.Site.expr,Lex.resolve] at hit
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok,Option.some.injEq] at hit
  obtain ⟨⟨name,params⟩,found,vs,args,_,kinds,rfl⟩ := hit
  change (b.env.helpers.find? (·.1.name == u.id.text)) = some (name,params) at found
  rw [before.scope] at found
  have same := List.find?_some found
  have key : name.name = u.id.text := eq_of_beq same
  obtain ⟨a,mem,matchSig⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
  cases matchSig
  obtain ⟨kind,refs⟩ := Lex.Value.mk.inj eq
  exact ⟨a,List.mem_reverse.mp mem,key.symm,kind.symm,vs,args,eq_of_beq kinds,refs.symm⟩

private theorem charge (r : Recorded b) (tail : b.fn.body = .mk [] u.expr sp)
    (hit : b.table.lookup u.id.text = some a.size) :
    ∃ qs, u.args.mapM (priceArg b.table) = some qs ∧ b.size = node [callSize a.size qs] := by
  have size := r.size
  rw [bodySize,r.fn,tail] at size
  change block (measure b.table 241) false true true (.mk [] u.expr sp) = some b.size at size
  simp [block,guard] at size
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at size
  obtain ⟨q,cost,eq⟩ := size
  rw [Leaf.Site.expr,measure] at cost
  simp only [hit,bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at cost
  obtain ⟨qs,args,rfl⟩ := cost
  exact ⟨qs,args,eq.symm⟩

private theorem inputs {env t ps es bs vs qs} (params : ps.mapM formal = some bs)
    (read : es.mapM (readArg env) = some vs)
    (cost : es.mapM (priceArg t) = some qs)
    (sorts : vs.map Lex.Value.kind = bs.map Lex.Binder.kind)
    (slice : ∀ arg ∈ es, Flat.Slice (SourceSem.argValue arg)) :
    Leaf.Inputs env t true 240 ps es qs := by
  induction es generalizing ps bs vs qs with
  | nil =>
    simp only [List.mapM_nil,Option.pure_def,Option.some.injEq] at read cost
    subst vs qs
    cases ps with
    | nil => exact .nil
    | cons p ps =>
      simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at params
      obtain ⟨_,_,_,_,rfl⟩ := params
      contradiction
  | cons arg es ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp slice
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at read cost
    obtain ⟨v,head,vs,more,rfl⟩ := read
    obtain ⟨q,charge,qs,tail,rfl⟩ := cost
    cases arg with
    | mk name e =>
      cases name with
      | some => contradiction
      | none =>
        cases ps with
        | nil =>
          simp only [List.mapM_nil,Option.pure_def,Option.some.injEq] at params
          subst bs
          contradiction
        | cons p ps =>
          cases p with
          | mk x ty sp =>
            simp only [List.mapM_cons,formal,bind,Option.bind_eq_some_iff,Option.pure_def,
              guard_ok,Option.some.injEq] at params
            obtain ⟨_,⟨_,legal,k,kind,rfl⟩,bs,again,rfl⟩ := params
            obtain ⟨eq,later⟩ := List.cons.inj sorts
            change v.kind = k at eq
            subst k
            exact .cons legal kind first (n := 126) head charge (ih again more tail later rest)

structure Use (b a : Entry) (u : Leaf.Site) (qs : List Size) : Prop where
  name : u.id.text = a.key
  result : b.kind = a.kind
  span : ∃ rest, b.uses = ⟨.helper,u.id.span,a.signature.1⟩ :: rest
  lookup : b.table.lookup u.id.text = some a.size
  actuals : Leaf.Inputs b.locals b.table true 240 a.fn.params u.args qs
  measured : measure b.table 241 false true u.expr = some (callSize a.size qs)
  body : b.size = node [callSize a.size qs]

theorem site (r : Recorded b) (before : Before pre b) (ord : Ordered [] pre)
    (nd : (pre.map Entry.key).Nodup)
    (tail : b.fn.body = .mk [] u.expr sp)
    (slice : ∀ arg ∈ u.args, Flat.Slice (SourceSem.argValue arg)) :
    ∃ a ∈ pre, ∃ qs, Use b a u qs := by
  obtain ⟨a,mem,key,kind,vs,read,sorts,span⟩ := reference r before tail
  have hit : b.table.lookup u.id.text = some a.size := by
    rw [key,before.prices]; exact prices nd mem
  obtain ⟨qs,charges,size⟩ := charge r tail hit
  have args := inputs (ord.mem mem).params read charges sorts slice
  refine ⟨a,mem,qs,key,kind,⟨_,span⟩,hit,args,?_,size⟩
  rw [Leaf.Site.expr,measure]
  simp only [hit,bind,Option.bind_some,Option.pure_def]
  erw [charges]
  rfl

end B1.V1.Pass
