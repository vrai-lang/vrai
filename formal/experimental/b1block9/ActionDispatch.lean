import ActionScope

namespace B1.V1.Actions
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {table : Table} {pre : List Pass.Entry} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
  {n m d fuel : Nat} {v : Lex.Value} {q : Size} {e : Expr}

-- The statement reader treats a direct one_of as a draw. The lexical
-- namespace excludes such a helper, including in an impl-first file.
def domain (e : Expr) : Option Expr := match e with
  | .mk (.call (.mk (.path ⟨[f],_⟩) _) [.mk none a]) _ =>
    if f.text == "one_of" then some a else none
  | _ => none

theorem noDraw (lib : Prefix ctx l env table pre)
    (lex : Lex.resolve n env false e = some v) : domain e = none := by
  unfold domain
  split <;> try rfl
  next f p h a sp =>
    cases n with
    | zero => contradiction
    | succ n =>
      let u : Leaf.Site := ⟨f,p,h,sp,[.mk none a]⟩
      obtain ⟨_,b,_,_,_,_,_,_,link⟩ := lib.select (u := u) lex
      have guard := link.recorded.lexical
      unfold Lex.helper at guard
      simp only [bind,Option.bind_eq_some_iff,guard_ok] at guard
      obtain ⟨_,ok,_⟩ := guard
      have ne : f.text ≠ "one_of" := by
        intro bad
        have eq : b.fn.name.text = "one_of" := link.name.symm.trans bad
        simp [eq] at ok
      simp [ne]

-- In particular, an admitted pure conditional cannot take the
-- record-valued branch of actionValue.
theorem scalar {flat} (l : Machine.Layout) (fee : measure table m false flat e = some q) :
    Machine.localRecord l e = false ∧ ∀ recv xs,
    Machine.actionValue l recv xs e = Machine.expression l recv xs none e := by
  induction m generalizing e q flat with
  | zero => contradiction
  | succ m ih =>
    unfold measure at fee
    dsimp only at fee
    split at fee <;> first | contradiction | exact ⟨rfl,fun _ _ => rfl⟩ | skip
    · simp only [bind,Option.bind_eq_some_iff,Option.pure_def] at fee
      obtain ⟨_,_,_,_,_,hit,_⟩ := fee
      have no := (ih hit).1
      simp [Machine.actionValue,Machine.localRecord,no]

theorem bindRead {x : Ident} {p r k recv t tail ss code}
    (lib : Prefix ctx l env table pre) (ok : Machine.variableName l x.text = true)
    (lex : Lex.resolve n env false e = some v) (fee : measure table m false true e = some q)
    (hit : Machine.expression l recv (Flat.names env.vars) none e = some t)
    (rest : Machine.statements recv tail ss (push l x.text (Machine.hint l e))
      (x.text :: Flat.names env.vars) = some code) :
    Machine.statements recv tail (localLet x p r k e :: ss) l (Flat.names env.vars) =
      some (.letVal x.text t code) := by
  obtain ⟨no,read⟩ := scalar l fee
  rw [localLet,Machine.statements.eq_def]
  have dom := noDraw lib lex
  simp only [ok,no,Bool.false_eq_true,ite_false,read,hit]
  change (do
    let next ← Machine.statements recv tail ss
      (push l x.text ((domain e).elim (Machine.hint l e) (fun d => Machine.element (Machine.hint l d))))
      (x.text :: Flat.names env.vars)
    if let some a := domain e then
      return Machine.Step.over x.text (← Machine.expression l recv (Flat.names env.vars) none a) next
    return Machine.Step.letVal x.text t next) = _
  rw [dom,Option.elim_none,rest]
  rfl

end B1.V1.Actions
