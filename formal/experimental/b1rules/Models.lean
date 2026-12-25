import ProgramRule
import SurfaceQuote
import ModelCheck

/- Consumers of the rules. The graphs are the exporter's output for the
   unchanged corpus files, and for one copy of each with one changed guard. -/
namespace B1.V1.Actions.Rules.Models
open Surface F0029 Receiver SetupProof

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

elab "graph%" name:str : term => do F0029.quoteGraph (← IO.FS.readFile (name.getString ++ ".json"))

def ready (g : Graph) (m : String) : Option (SourceSem.Ctx × List SourceSem.Val) :=
  match SourceSem.load g m with | .ready ctx starts => some (ctx,starts) | _ => none

theorem loads {g m} (ok : (ready g m).isSome = true) :
    SourceSem.load g m = .ready ((ready g m).get ok).1 ((ready g m).get ok).2 := by
  unfold ready at ok ⊢
  generalize SourceSem.load g m = x at ok ⊢
  cases x <;> first | rfl | contradiction

def pairs (xs : List Int) {n} : Fin n → SourceSem.Val × TypedTLA.Val := fun i =>
  (.int (xs.getD i.val 0),.int (xs.getD i.val 0))

theorem ints {cs : Columns} (xs : List Int) (all : ∀ i, (cs.get i).kind = .int) :
    Receiver.Matches (cs := cs) (pairs xs) := fun i => by rw [all i]; exact .int _

def strict (m : String) : _root_.Scope.Invocation :=
  ⟨m,_root_.Scope.engineFlags.map (·,"") ++ [("model",m)]⟩

-- Free helper, partial and complete records, bindings, six alternatives.
def jugs : Graph := graph% "die_hard"
def jugsGuard : Graph := graph% "die_hard_guard"

theorem die_hard : Translates jugs "die_hard" :=
  classified (c := strict "die_hard") (q := (classify jugs (strict "die_hard")).get (by decide +kernel))
    (by rfl')

def jugsCore := (Machine.produce jugs "die_hard").get (by decide +kernel)
def jugsCtx : SourceSem.Ctx := ((ready jugs "die_hard").get (by decide +kernel)).1
def otherJugs := (Machine.produce jugsGuard "die_hard").get (by decide +kernel)

/-- The helper's `m < n` changed to `n < m`. The producer admits the changed
file, and its core model is refused as a translation of the original. -/
theorem die_hard_guard : ∃ ctx starts, SourceSem.load jugs "die_hard" = .ready ctx starts ∧
    ∃ σ : State (columns ctx.frame.state), Receiver.Matches σ ∧
      ¬ Agrees (columns ctx.frame.state) ctx
        (SourceSem.step ctx (record ctx.frame.state.name.text σ))
        (otherJugs.model.evA (Pipeline.Model.env (value σ)) otherJugs.model.next) := by
  obtain ⟨ctx,starts,load,c,made,all⟩ := die_hard
  have eq : c = jugsCore := Option.some.inj (made.symm.trans (by rfl'))
  have same : ctx = jugsCtx :=
    (SourceSem.Loaded.ready.inj (load.symm.trans (loads (by decide +kernel)))).1
  subst same eq
  have good := ints (cs := columns jugsCtx.frame.state) [5,3] (by decide +kernel)
  exact ⟨_,_,load,_,good,refused (all _ good) (by decide +kernel)⟩

-- Terminal self calls, remainder, equality guards, unbounded integers.
def handshake : Graph := graph% "handshake"
def handshakeGuard : Graph := graph% "handshake_guard"

def ctx : SourceSem.Ctx := ((ready handshake "mc").get (by decide +kernel)).1
theorem admitted : (admit ctx).isSome = true := by decide +kernel

theorem two_phase_handshake : Translates handshake "mc" := by
  let c := (Machine.produce handshake "mc").get (by decide +kernel)
  exact ⟨ctx,_,loads (by decide +kernel),c,by rfl',
    produced c admitted (by rfl')⟩

def otherCore := (Machine.produce handshakeGuard "mc").get (by decide +kernel)

/-- The consumer's `!=` changed to `==`. -/
theorem handshake_guard : ∃ ctx starts, SourceSem.load handshake "mc" = .ready ctx starts ∧
    ∃ σ : State (columns ctx.frame.state), Receiver.Matches σ ∧
      ¬ Agrees (columns ctx.frame.state) ctx
        (SourceSem.step ctx (record ctx.frame.state.name.text σ))
        (otherCore.model.evA (Pipeline.Model.env (value σ)) otherCore.model.next) := by
  let c := (Machine.produce handshake "mc").get (by decide +kernel)
  have good := ints (cs := columns ctx.frame.state) [0,0,0] (by decide +kernel)
  exact ⟨ctx,_,loads (by decide +kernel),_,good,
    refused (produced c admitted (by rfl') _ good) (by decide +kernel)⟩

-- A corpus file that needed no change to a rule, a reader or a proof.
def clock : Graph := graph% "hour_clock"
def clockCtx : SourceSem.Ctx := ((ready clock "hc").get (by decide +kernel)).1

theorem hour_clock : Translates clock "hc" := by
  let c := (Machine.produce clock "hc").get (by decide +kernel)
  exact ⟨clockCtx,_,loads (by decide +kernel),c,by rfl',
    produced c (by decide +kernel) (by rfl')⟩

#print axioms hour_clock
#print axioms die_hard
#print axioms die_hard_guard
#print axioms two_phase_handshake
#print axioms handshake_guard
end B1.V1.Actions.Rules.Models
