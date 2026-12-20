import SpecializationBody

/-! A source derivation specifies local bindings, the expected type at each
child, expression fuel and the resulting list of writes. The statement of
the induction has no assumptions about a checker run, other owners' stamps,
the diagnostic log or the contents of the allocation tables. -/
namespace Independence.Body
open Surface

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

inductive Event where
  | read (p : Span) (x : String)
  | value (sp : Span) (t : Check.Ty) (w : Option Check.Ty)
  | suffix (sp : Span) (t : Check.Ty)

def Event.apply (k : String) (s : Check.St) : Event → Check.St
  | .read p x => resolve k p x s
  | .value sp t w => adjust k sp w (visit k sp t s)
  | .suffix sp t => stamp k sp t s

def run (k : String) (s : Check.St) (events : List Event) := events.foldl (Event.apply k) s

/-- Index by the source expression. The block wrapping the final else
is transparent to ifExprAt, which checks its tail without a scope. -/
inductive Derives : Scopes → Nat → Expr → Check.Ty → Check.Ty → List Event → Prop
  | path {Γ d} (x : Ident) (p sp : Span)
      (lookup : bound Γ x.text = some (t,.none)) (accept : Accept t w u m) :
      Derives Γ (d+4) (.mk (.path ⟨[x],p⟩) sp) w u [.read p x.text,.value sp t m]
  | flag {Γ d} (b : Bool) (sp : Span) :
      Derives Γ (d+3) (.mk (.bool b) sp) .bool .bool [.value sp .bool none]
  | block {Γ d} (bs sp : Span) (ok : Accept t w t none)
      (child : Derives ([] :: Γ) d e w t xs) :
      Derives Γ (d+4) (.mk (.block (.mk [] e bs)) sp) w t (xs ++ [.value sp t none])
  -- Repeating the final type uses the same numeric join as a chain.
  | branch {Γ d} (gs ts : Span) (terminal : End last b)
      (join : Join l r r t)
      (cond : Derives Γ (d+1) g .bool .bool cs)
      (lhs : Derives ([] :: Γ) d a t l ls)
      (rhs : Derives Γ (d+1) b t r rs) :
      Derives Γ (d+5) (.mk (.if_ g (.mk [] a ts) (some last)) gs) t t
        (cs ++ ls ++ rs ++ [.value gs t none])

  | chain {Γ d} (outer first inner second : Span) (terminal : End last e)
      (join : Join u v y t)
      (guard₁ : Derives Γ (d+1) g .bool .bool gs)
      (left : Derives ([] :: Γ) d a t u as_)
      (guard₂ : Derives Γ (d+1) h .bool .bool hs)
      (middle : Derives ([] :: Γ) d b t v bs)
      (right : Derives Γ (d+1) e t y es) :
      Derives Γ (d+5) (.mk (.if_ g (.mk [] a first)
        (some (.mk (.if_ h (.mk [] b second) (some last)) inner))) outer) t t
        (gs ++ as_ ++ hs ++ bs ++ es ++ [.suffix inner t,.value outer t none])

variable {Γ : Scopes} {d : Nat} {e : Expr} {w t : Check.Ty} {xs : List Event}

private theorem End.probe {last : Expr} (h : End last e) {n} {s : Check.St}
    (short : ∃ r, Check.needsContextAt n e s = .ok (r,s))
    (long : ∃ r, Check.needsContextAt (n+1) e s = .ok (r,s)) :
    ∃ r, Check.needsContextAt (n+1) last s = .ok (r,s) := by
  cases h with
  | block =>
    rw [Check.needsContextAt]
    exact short
  | _ => exact long

/-- Even with a supplied destination the production if checker executes
a context probe. It is read-only on this grammar, even on a path called None. -/
theorem Derives.probe (h : Derives Γ d e w t xs) (s : Check.St) {n : Nat} (room : d ≤ n) :
    ∃ result, Check.needsContextAt n e s = .ok (result,s) := by
  induction h generalizing n with
  | path x p sp =>
    cases n with
    | zero => omega
    | succ n => exact ⟨_,rfl⟩
  | flag =>
    cases n with
    | zero => omega
    | succ n => exact ⟨_,rfl⟩
  | block bs sp ok child ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Check.needsContextAt]
      exact ih (by omega)
  | branch gs ts terminal join c a b ic ia ib =>
    match n with
    | 0 | 1 => omega
    | n+2 =>
      obtain ⟨l,hl⟩ := ia (n := n+1) (by omega)
      obtain ⟨r,hr⟩ := terminal.probe (ib (n := n) (by omega)) (ib (n := n+1) (by omega))
      refine ⟨l && r,?_⟩
      rw [Check.needsContextAt]
      simp only [Expr.k,Bind.bind,StateT.bind,hl,Except.bind,hr]
      rfl

  | chain outer first inner second terminal join c a h b r ic ia ih ib ir =>
    match n with
    | 0 | 1 | 2 => omega
    | n+3 =>
      obtain ⟨l,hl⟩ := ia (n := n+2) (by omega)
      obtain ⟨m,hm⟩ := ib (n := n+1) (by omega)
      have fin := terminal.probe (ir (n := n) (by omega)) (ir (n := n+1) (by omega))
      obtain ⟨last,hlast⟩ := fin
      refine ⟨l && (m && last),?_⟩
      rw [Check.needsContextAt]
      simp only [Expr.k,Bind.bind,StateT.bind,hl,Except.bind]
      rw [Check.needsContextAt]
      simp only [Expr.k,Bind.bind,StateT.bind,hm,Except.bind,hlast]
      rfl

/-- Exact production result for every initial recording state. The source
derivation also fixes the order and destination of every write. -/
theorem Derives.check (h : Derives Γ d e w t xs) (room : d ≤ checkDepth)
    (k : String) (s : Check.St) :
    (Check.exprAt d e (some w)).run (live k Γ s) =
    .ok ({ty := t},live k Γ (run k s xs)) := by
  induction h generalizing s with
  | path x p sp lookup accept =>
    apply expected .path accept
    rw [Cases.pathRule]
    exact localPath x p lookup
  | flag b sp =>
    apply expected .bool (.same .flag)
    rw [Cases.boolRule]
    rfl
  | block bs sp ok child ih =>
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,Event.apply]
    apply expected .block ok
    rw [Cases.blockRule]
    exact inBlock (ih (by omega) s) bs
  | branch gs ts terminal join c a b ic ia ib =>
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,Event.apply]
    apply expected .ite (.same join.ground)
    rw [Cases.branchRule]
    obtain ⟨test,probe⟩ := a.probe (live k _ s) (n := checkDepth) (by omega)
    exact Body.branch gs ts terminal join rfl test probe
      (ic (by omega) s) (inBlock (ia (by omega) _) ts) (ib (by omega) _)
  | chain outer first inner second terminal join c a h b r ic ia ih ib ir =>
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,Event.apply]
    apply expected .ite (.same join.ground)
    rw [Cases.branchRule]
    obtain ⟨test,probe⟩ := a.probe (live k _ s) (n := checkDepth) (by omega)
    exact flattened outer first inner second terminal join test probe
      (ic (by omega) s) (inBlock (ia (by omega) _) first) (ih (by omega) _)
      (inBlock (ib (by omega) _) second) (ir (by omega) _)

end Independence.Body
