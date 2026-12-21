import ActionStatements

namespace B1.V1.Actions
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {table : Table} {pre : List Pass.Entry} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
  {n m d fuel : Nat} {v : Lex.Value} {q : Size} {e : Expr}

variable {hs : List Machine.Helper} {init : Bool}

-- walk does not call record. On a flat layout both readers use the same
-- assignments with root "self", even for a complete receiver-free literal.
theorem fallback {xs recv t}
    (flat : l.outer = none) (hit : Machine.record l recv xs e = some (.give t)) :
    Machine.walk hs recv (d+1) l xs e = some (.give t) ∧
    ∀ j, SourceSem.run (j+1) ctx s e = .ofRes (SourceSem.eval j ctx s e) := by
  unfold Machine.record at hit
  split at hit <;> try contradiction
  simp only [flat,Option.isNone_none,ite_true] at hit
  split at hit <;> try contradiction
  all_goals
    simp only [bind,Option.bind_eq_some_iff,guard_ok] at hit
    obtain ⟨_,ok,fields⟩ := hit
    constructor
    · simp [Machine.walk,Machine.stateValue,ok,fields]; rfl
    · intro j; rfl


def mode (cs : Columns) (init : Bool) : Mode := if init then .free else .method cs

-- Single open interface to the assembly pass. It concerns a single
-- literal and eval, without any statement reader or choice reasoning.
def Records (cs : Columns) (ctx : SourceSem.Ctx) (table : Table)
    (pre : List Pass.Entry) : Prop :=
  ∀ {l env init s ρ e n m v q}, World cs ctx l env table pre →
    env.receiver = !init → (init = true → env.vars = []) →
    Runtime (mode cs init) env.vars ctx l s ρ →
    Lex.writes (Lex.resolve n) env init e = some v →
    measure table (m+1) true true e = some q → q.height ≤ 256 →
    ∃ t, Machine.record l env.receiver (Flat.names env.vars) e = some (.give t) ∧
      (∀ {Γ}, ContextOK (mode cs init) env.vars Γ →
        Nonempty (Machine.Body Γ (.give t) (packed cs))) ∧
      ∀ j, 2*q.expanded ≤ j → ∀ depth,
        Agrees cs ctx (.ofRes (SourceSem.eval j ctx s e)) ((Machine.Step.give t).run depth ρ)

theorem literal (records : Records cs ctx table pre)
    (a : World cs ctx l env table pre) (recv : env.receiver = !init)
    (empty : init = true → env.vars = [])
    (h : Runtime (mode cs init) env.vars ctx l s ρ)
    (lex : Lex.writes (Lex.resolve n) env init e = some v)
    (fee : measure table (m+1) true true e = some q)
    (room : Room (d+1) fuel q) :
    Emits (mode cs init) cs ctx l env.vars fuel
      (Machine.walk hs env.receiver (d+1) l (Flat.names env.vars) e)
      (fun j s => SourceSem.run j ctx s e) := by
  obtain ⟨t,read,body,_⟩ := records a recv empty h lex fee room.read
  refine ⟨.give t,(fallback (ctx := ctx) (s := s) a.schema.outer read).1,body,?_⟩
  intro u δ r j enough depth
  obtain ⟨z,other,_,run⟩ := records a recv empty r lex fee room.read
  have same := Machine.Step.give.inj (Option.some.inj (other.symm.trans read))
  subst z
  have quota := room.run
  cases j with
  | zero => omega
  | succ j =>
    dsimp only
    rw [(fallback (hs := hs) (d := d) a.schema.outer read).2 j]
    exact run j (by omega) depth


end B1.V1.Actions
