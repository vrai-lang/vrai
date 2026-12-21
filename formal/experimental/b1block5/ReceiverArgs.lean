import ReceiverSum
import PassLeaf

namespace B1.V1.Receiver
open Surface F0029 Strict
open Machine (Shape ValueIn)

def readArg (env : Lex.Env) (n : Nat) : Arg → Option Lex.Value
  | .mk none e => Lex.resolve n env false e
  | _ => none

def priceArg (t : Table) (m : Nat) (flat : Bool) : Arg → Option Size
  | .mk none e => measure t m false flat e
  | _ => none

-- A single ordered entry supplies evidence in the caller scope, even
-- after earlier actuals. The run is quantified over all sufficient fuel.
structure Argument (mode : Mode) (bs : Lex.Names) (ctx : SourceSem.Ctx)
    (l : Machine.Layout) (s : SourceSem.Env) (ρ : TypedTLA.ValEnv)
    (d : Nat) (cost : Size) (a : Child) : Prop where
  ready : Ready ⟨d,l,mode.recv,Flat.names bs⟩ a
  evidence : ∀ {Γ}, ContextOK mode bs Γ → ∀ Φ, Nonempty (ValueIn Φ Γ a.term a.shape)
  run : ∀ xs n, 2 * cost.expanded ≤ n+1 → ∀ depth δ,
    Related a.kind (SourceSem.eval n ctx s a.arg) (a.term.evalIn depth δ (stage ρ xs))

variable {mode : Mode} {ctx : SourceSem.Ctx} {l : Machine.Layout} {s : SourceSem.Env}
  {ρ : TypedTLA.ValEnv} {env : Lex.Env} {table : Table}
  {d n m : Nat} {flat : Bool} {ps : List Param} {bs : Lex.Names} {es : List Arg}
  {vs : List Lex.Value} {qs : List Size} {cost : Size}

-- Zip the two source traversals against the actual parameter list.
-- No machine children, successful evaluations or binding order are inputs.
theorem arguments (fields : mode.accepts env.fields env.receiver)
    (h : Runtime mode env.vars ctx l s ρ) (params : ps.mapM Pass.formal = some bs)
    (read : es.mapM (readArg env n) = some vs)
    (prices : es.mapM (priceArg table m flat) = some qs)
    (sorts : vs.map Lex.Value.kind = bs.map Lex.Binder.kind)
    (parts : ∀ arg ∈ es, ReadAt mode ctx l env table n m flat (SourceSem.argValue arg))
    (room : ∀ q ∈ qs, q.height ≤ d ∧ ∀ j, 2 * cost.expanded ≤ j+1 → 2 * q.expanded ≤ j) :
    ∃ as : List Child, ps = as.map Child.param ∧ es = as.map Child.input ∧
      bs = as.map Child.binder ∧ formalHints bs = as.map Child.formal ∧
      ∀ a ∈ as, Argument mode env.vars ctx l s ρ d cost a := by
  induction es generalizing ps bs vs qs with
  | nil =>
    simp only [List.mapM_nil,Option.pure_def,Option.some.injEq] at read
    subst vs
    cases ps with
    | nil =>
      cases params
      exact ⟨[],rfl,rfl,rfl,rfl,by simp⟩
    | cons p ps =>
      simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at params
      obtain ⟨_,_,_,_,rfl⟩ := params
      contradiction
  | cons arg es ih =>
    obtain ⟨part,rest⟩ := List.forall_mem_cons.mp parts
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at read prices
    obtain ⟨v,lex,vs,more,rfl⟩ := read
    obtain ⟨q,charge,qs,fees,rfl⟩ := prices
    obtain ⟨⟨hd,hn⟩,later⟩ := List.forall_mem_cons.mp room
    obtain ⟨name,e⟩ := arg
    cases name with
    | some => contradiction
    | none =>
      cases ps with
      | nil =>
        cases params
        contradiction
      | cons p ps =>
        obtain ⟨x,t,sp⟩ := p
        simp only [List.mapM_cons,Pass.formal,bind,Option.bind_eq_some_iff,Option.pure_def,
          guard_ok,Option.some.injEq] at params
        obtain ⟨_,⟨_,legal,k,kind,rfl⟩,bs,again,rfl⟩ := params
        obtain ⟨eq,tail⟩ := List.cons.inj sorts
        change v.kind = k at eq
        subst k
        obtain ⟨as,rfl,rfl,names,hints,all⟩ := ih again more fees tail rest later
        have shape : ∃ t, shapeOf v.kind = some t := by
          unfold Lex.scalar at kind
          split at kind
          · rw [← Option.some.inj kind]; exact ⟨_,rfl⟩
          · split at kind
            · rw [← Option.some.inj kind]; exact ⟨_,rfl⟩
            · contradiction
        obtain ⟨ty,expected⟩ := shape
        have safe := (Hint.safe (k := v.kind) (.inr expected.symm)).1
        have child : ReadAt mode ctx l env table n m flat e := part
        obtain ⟨term,hit,r⟩ := (child fields lex charge h).2 d hd _ safe
        let a : Child := ⟨x,t,sp,v.kind,ty,e,term⟩
        refine ⟨a :: as,rfl,rfl,congrArg (a.binder :: ·) names,?_,
          List.forall_mem_cons.mpr ⟨⟨⟨legal,kind,expected,hit⟩,?_,?_⟩,all⟩⟩
        · change (x.text,(shapeOf v.kind).getD .bool) :: formalHints bs = a.formal :: _
          rw [hints,expected]
          rfl
        · intro Γ scope Φ
          obtain ⟨_,eq,proof⟩ := r.proof scope Φ
          cases Option.some.inj (expected.symm.trans eq)
          exact proof
        · exact fun xs j ok => r.run xs j (hn j ok)

end B1.V1.Receiver
