import LocalBody

namespace B1.V1.Receiver.Locals
open Surface F0029 Strict

-- An induction hypothesis only for the actual RHSs and tail. No call
-- descends in helper count while visiting these expressions.
def children (ss : List Stmt) (b : Expr) :=
  ss.foldr (fun st es => match st with
    | .let_ _ _ a _ => a :: es
    | _ => es) [b]

def Children (mode : Mode) (ctx : SourceSem.Ctx) (table : Table) (pre : List Pass.Entry)
    (n m : Nat) (flat : Bool) (ss : List Stmt) (b : Expr) : Prop :=
  ∀ e ∈ children ss b, ∀ {l env}, Prefix ctx l env table pre → ReadAt mode ctx l env table n m flat e

variable {mode : Mode} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {pre : List Pass.Entry}
  {n m d fuel : Nat} {flat : Bool} {table : Table} {w : Option Machine.Shape}
  {ss : List Stmt} {b : Expr} {v : Lex.Value} {q : Size}

def Room (d fuel : Nat) (a : Size) := a.height ≤ d ∧ 2*a.expanded ≤ fuel

-- Consume the lexical loop in source order alongside the exact mapM
-- used by the charge pass. A local extends neither helper table.
private theorem build (lex : Reading n env ss b v)
    (lib : Prefix ctx l env table pre) (fields : mode.accepts env.fields env.receiver)
    (h : Runtime mode env.vars ctx l s ρ) (parts : Children mode ctx table pre n m flat ss b)
    (safe : w ≠ some .nat)
    {scan : Stmt → Option Size}
    (one : ∀ x i j k a, scan (localLet x i j k a) =
      (do return node [← measure table m false flat a]))
    {charges : List Size} (fees : ss.mapM scan = some charges)
    (tail : measure table m false flat b = some q)
    (bounds : ∀ a ∈ charges ++ [q], Room d fuel a) :
    ∃ t, Body mode ctx l env.vars ss b v.kind d fuel w t := by
  induction lex generalizing l s ρ charges with
  | tail hit =>
    cases fees
    obtain ⟨height,run⟩ := bounds q (by simp)
    obtain ⟨t,last⟩ := ReadAt.emit (parts _ (by simp [children]) lib) fields hit tail h height safe
    exact ⟨t,.tail h last run⟩
  | @cons env a u ss b v i j k x read step _ ih =>
    rw [List.mapM_cons,one] at fees
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at fees
    obtain ⟨_,⟨qa,fee,rfl⟩,rest,prices,rfl⟩ := fees
    have rb := bounds (node [qa]) (by simp)
    simp only [Room,node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at rb
    obtain ⟨t,first⟩ := ReadAt.emit (parts a (by simp [children,localLet]) lib)
      fields read fee h (d := d) (by omega) (w := none) (by decide)
    have value := first.uniform h
    obtain ⟨_,_,ext⟩ := h.seed step (value.known fuel (by omega)) value.hint
    obtain ⟨u,done⟩ := ih (lib.under _ _) fields ext
      (fun e mem => parts e (List.mem_cons_of_mem _ mem)) prices tail
      (fun e mem => bounds e (List.mem_cons_of_mem _ mem))
    exact ⟨_,Body.cons h step first (by omega) done⟩

private theorem rooms {qs : List Size} (hd : (node qs).height ≤ d+1) :
    ∀ a ∈ qs, Room d (2 * maxOf qs Size.expanded) a := by
  have under (f : Size → Nat) {a : Size} (hit : a ∈ qs) : f a ≤ maxOf qs f := by
    clear hd
    induction qs with
    | nil => contradiction
    | cons x xs ih =>
      change f a ≤ max (f x) (maxOf xs f)
      rcases List.mem_cons.mp hit with rfl | tail
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih tail) (Nat.le_max_right ..)
  intro a hit
  have := under Size.height hit
  have := under Size.expanded hit
  change 1 + maxOf qs Size.height ≤ d+1 at hd
  exact ⟨by omega,by omega⟩

-- No membership in a root list. The enclosing block pays one reader
-- step and two evaluator ticks, independently of the number of lets.
theorem ordered {p} (lib : Prefix ctx l env table pre)
    (parts : Children mode ctx table pre n m flat ss b)
    (fields : mode.accepts env.fields env.receiver) (h : Runtime mode env.vars ctx l s ρ)
    (lex : Lex.block (Lex.resolve n) env false (.mk ss b p) = some v)
    (fee : block (measure table m) false flat false (.mk ss b p) = some q)
    (hd : q.height ≤ d+1) (safe : w ≠ some .nat) :
    ∃ fuel t, fuel + 2 ≤ 2*q.expanded ∧ Body mode ctx l env.vars ss b v.kind d fuel w t := by
  unfold block at fee
  dsimp only at fee
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at fee
  obtain ⟨_,_,charges,fees,c,tail,eq⟩ := fee
  cases eq
  obtain ⟨t,done⟩ := build (reading lex) lib fields h parts safe
    (fun _ _ _ _ _ => rfl) fees tail (rooms hd)
  exact ⟨_,t,by simp only [node]; omega,done⟩

-- One induction step. The caller supplies the expression induction
-- hypothesis at depth n for each direct child, under any local extension.
theorem blockStep {p sp} (lib : Prefix ctx l env table pre)
    (parts : Children mode ctx table pre n m flat ss b) :
    ReadAt mode ctx l env table (n+1) (m+1) flat (blockExpr ss b p sp) := by
  intro s ρ v q fields lex fee h
  by_cases raw : Machine.shared l (Flat.names env.vars) (blockExpr ss b p sp) = true
  · exact ReadAt.shared raw fields lex fee h
  rw [blockExpr,Lex.resolve] at lex
  rw [blockExpr,measure] at fee
  refine ⟨.inl rfl,?_⟩
  intro d hd w safe
  cases d with
  | zero =>
    unfold block at fee
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at fee
    obtain ⟨_,_,_,_,_,_,rfl⟩ := fee
    simp [node] at hd
  | succ d =>
    obtain ⟨_,t,room,body⟩ := ordered lib parts fields h lex fee hd safe
    exact ⟨t,body.emit h room safe raw⟩

end B1.V1.Receiver.Locals
