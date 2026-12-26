import V11TwoQuote
import CanonicalQuote

/-!
# Controls of the hour clock and of predicates of a step

`run.py` compiles this beside the graphs of the changed clocks and of `controls/steps.spock`, and what the search proposes.

- `skip`: the clock goes from 5 to 7. `all_times` has a lasso, and no proof passes, the one of the real clock included.
- `double`: every step skips an hour. Both properties have a lasso.
- `unfair`: the clock without its fairness stops, and both properties fail on a stutter. A search that leaves the
  stutters out of the product finds a "proof" of them, and the kernel refuses it: a history proof has every stutter.
- `steps.spock`: what a stutter satisfies under each operator.
-/

namespace F0.V11.TwoControls
set_option Elab.async false
set_option maxRecDepth 65536

def live : TwoContext := two% "hour_clock.json" "live"
def liveHours : Tree := tree% "hour_clock_live.cert.json"
def tickProof : List Proof := proofs% "hour_clock_live.cert.json" "3.0"
def timesProof : List Proof := proofs% "hour_clock_live.cert.json" "3.1"

/-! ## A skipped time -/

def skip : TwoContext := two% "skip.json" "live"
def skipHours : Tree := tree% "skip_live.cert.json"

theorem skip_bound : BoundTwo (inputGraph% "skip.json") "live" skip.base.scope skip := ⟨kernel_rfl%, rfl⟩

theorem skip_times_broken : brokenTwo skip ⟨3, 1⟩ (lasso% "skip_live.cert.json" "3.1") = true := kernel_rfl%

theorem skip_times_fails : ViolationTwo (inputGraph% "skip.json") "live" skip.base.scope ⟨3, 1⟩
    (lasso% "skip_live.cert.json" "3.1") := violationTwo skip_bound skip_times_broken

/-- The proof of the clock that shows every hour is none for this one. -/
theorem skip_refuses_the_real_proof : provesTwo skip ⟨3, 1⟩ skipHours timesProof = false := kernel_rfl%

/-- A step still ticks again and again. -/
theorem skip_still_ticks :
    provesTwo skip ⟨3, 0⟩ skipHours (proofs% "skip_live.cert.json" "3.0") = true := kernel_rfl%

def double : TwoContext := two% "double.json" "live"

theorem double_tick_broken : brokenTwo double ⟨3, 0⟩ (lasso% "double_live.cert.json" "3.0") = true := kernel_rfl%
theorem double_times_broken : brokenTwo double ⟨3, 1⟩ (lasso% "double_live.cert.json" "3.1") = true := kernel_rfl%

/-! ## A proof that misses a stutter -/

def unfair : TwoContext := two% "unfair.json" "live"
def unfairHours : Tree := tree% "unfair_live.cert.json"

/-- The clock that stops fails `always_tick`, on a lasso of one state that stutters. -/
theorem unfair_tick_broken : brokenTwo unfair ⟨2, 0⟩ (lasso% "unfair_live.cert.json" "2.0") = true := kernel_rfl%

/-- What the search without stutters proposes for it is refused. -/
theorem stutterless_search_refused :
    provesTwo unfair ⟨2, 0⟩ unfairHours (proofs% "stutterless.cert.json" "2.0") = false := kernel_rfl%

/-- A proof of the fair clock without its arcs from a state to itself. -/
def stutterless (p : Proof) : Proof :=
  { p with arcs := p.arcs.filter fun a =>
      !(p.nodes.toList.any fun x => x.2.any (·.2 == a.src) && x.2.any (·.2 == a.dst)) }

theorem stutterless_has_fewer :
    ((tickProof.map fun p => (stutterless p).arcs.length).sum < (tickProof.map (·.arcs.length)).sum) := by
  decide +kernel

theorem live_tick_proved : provesTwo live ⟨3, 0⟩ liveHours tickProof = true := kernel_rfl%

theorem stutterless_proof_refused : provesTwo live ⟨3, 0⟩ liveHours (tickProof.map stutterless) = false := kernel_rfl%

theorem stutterless_times_refused : provesTwo live ⟨3, 1⟩ liveHours (timesProof.map stutterless) = false := kernel_rfl%

/-- Twelve hours, twelve proofs. Eleven are not enough, and neither is one of them twice. -/
theorem live_times_parts : timesProof.length = 12 := rfl
theorem missing_hour_refused : provesTwo live ⟨3, 1⟩ liveHours (timesProof.take 11) = false := kernel_rfl%
theorem repeated_hour_refused :
    provesTwo live ⟨3, 1⟩ liveHours (timesProof.take 11 ++ timesProof.take 1) = false := kernel_rfl%

/-! ## What a stutter satisfies -/

def stopped : TwoContext := two% "steps.json" "stopped"
def running : TwoContext := two% "steps.json" "running"
def unread : TwoContext := two% "steps.json" "unread"
def three : Tree := tree% "steps_running.cert.json"

theorem stopped_only_forward : provesTwo stopped ⟨2, 0⟩ three (proofs% "steps_stopped.cert.json" "2.0") = true :=
  kernel_rfl%
theorem stopped_keeps_stepping : brokenTwo stopped ⟨2, 1⟩ (lasso% "steps_stopped.cert.json" "2.1") = true := kernel_rfl%
theorem stopped_settles : brokenTwo stopped ⟨2, 2⟩ (lasso% "steps_stopped.cert.json" "2.2") = true := kernel_rfl%
theorem stopped_ticks : brokenTwo stopped ⟨2, 3⟩ (lasso% "steps_stopped.cert.json" "2.3") = true := kernel_rfl%
theorem stopped_leaves_one : brokenTwo stopped ⟨2, 4⟩ (lasso% "steps_stopped.cert.json" "2.4") = true := kernel_rfl%

theorem running_only_forward : provesTwo running ⟨3, 0⟩ three (proofs% "steps_running.cert.json" "3.0") = true :=
  kernel_rfl%
theorem running_keeps_stepping : provesTwo running ⟨3, 1⟩ three (proofs% "steps_running.cert.json" "3.1") = true :=
  kernel_rfl%
theorem running_settles : brokenTwo running ⟨3, 2⟩ (lasso% "steps_running.cert.json" "3.2") = true := kernel_rfl%
theorem running_ticks : provesTwo running ⟨3, 3⟩ three (proofs% "steps_running.cert.json" "3.3") = true := kernel_rfl%
theorem running_leaves_one : provesTwo running ⟨3, 4⟩ three (proofs% "steps_running.cert.json" "3.4") = true :=
  kernel_rfl%

/-! `leads_to` takes both of its sides as `eventually` does. A negation between an operator and a predicate of a step,
such as the left of `==>`, turns the answer of a stutter around. -/

theorem stopped_answered : brokenTwo stopped ⟨2, 5⟩ (lasso% "steps_stopped.cert.json" "2.5") = true := kernel_rfl%
theorem stopped_vacuous : provesTwo stopped ⟨2, 6⟩ three (proofs% "steps_stopped.cert.json" "2.6") = true :=
  kernel_rfl%
theorem stopped_keeps_reaching : brokenTwo stopped ⟨2, 7⟩ (lasso% "steps_stopped.cert.json" "2.7") = true :=
  kernel_rfl%

def hour (h : Int) : V := .con 0 [.int h]

/-- The clock that never moves satisfies it, and the one that stops at 2 does not. -/
theorem stopped_keeps_reaching_still : brokenTwo stopped ⟨2, 7⟩ ⟨[], hour 1, []⟩ = false := kernel_rfl%
theorem stopped_keeps_reaching_moved : brokenTwo stopped ⟨2, 7⟩ ⟨[hour 1], hour 2, []⟩ = true := kernel_rfl%
theorem stopped_never_stays : provesTwo stopped ⟨2, 8⟩ three (proofs% "steps_stopped.cert.json" "2.8") = true :=
  kernel_rfl%
theorem running_answered : provesTwo running ⟨3, 5⟩ three (proofs% "steps_running.cert.json" "3.5") = true :=
  kernel_rfl%
theorem running_vacuous : provesTwo running ⟨3, 6⟩ three (proofs% "steps_running.cert.json" "3.6") = true :=
  kernel_rfl%
theorem running_keeps_reaching : provesTwo running ⟨3, 7⟩ three (proofs% "steps_running.cert.json" "3.7") = true :=
  kernel_rfl%
theorem running_never_stays : provesTwo running ⟨3, 8⟩ three (proofs% "steps_running.cert.json" "3.8") = true :=
  kernel_rfl%

/-- The proof of one property is none for another. -/
theorem running_other_proof : provesTwo running ⟨3, 1⟩ three (proofs% "steps_running.cert.json" "3.0") = false :=
  kernel_rfl%

/-! ### Under `!` and on the left of `==>` -/

def negated : TwoContext := two% "steps.json" "negated"

theorem negated_premise_false : brokenTwo negated ⟨2, 0⟩ (lasso% "steps_negated.cert.json" "2.0") = true :=
  kernel_rfl%
theorem negated_not_both : brokenTwo negated ⟨2, 1⟩ (lasso% "steps_negated.cert.json" "2.1") = true := kernel_rfl%
theorem negated_premise_stays : provesTwo negated ⟨2, 2⟩ three (proofs% "steps_negated.cert.json" "2.2") = true :=
  kernel_rfl%
theorem negated_leads_premise : brokenTwo negated ⟨2, 3⟩ (lasso% "steps_negated.cert.json" "2.3") = true :=
  kernel_rfl%
theorem negated_leads_still : brokenTwo negated ⟨2, 3⟩ ⟨[], hour 1, []⟩ = false := kernel_rfl%

/-- `!` over a predicate of a step, named or not, a disjunction with one, and a binder over no value stay open. -/
theorem unread_none : unread.judged.map (·.at_) = [] := kernel_rfl%
theorem unread_four : unread.temporal.standings.map (·.2.judged) = [false, false, false, false] := kernel_rfl%

end F0.V11.TwoControls
