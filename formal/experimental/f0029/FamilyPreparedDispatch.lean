import FamilyPreparedSites

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000
set_option Elab.async false

variable {s : Check.St}

local macro "actorHit " r:ident a:ident h:ident : term =>
  `(actor_call (d := 984) (actionFound $r ($a).call ($a).fn (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl))
    ($r).plain ($r).unit (($r).use (by kernel_rfl)) rfl (by kernel_rfl) (by kernel_rfl)
    boundActor (show ($a).fn.params = ($a).g.params by kernel_rfl)
    (show ($a).fn.body = ($a).g.body by kernel_rfl) _ $h)

def schedule (n : Nat) (yes no : Step) (u : receive.Action) (v : prepareRM.Action)
    (w : chooseRM.Action) (x : commitRM.Action) (y : abortRM.Action) : Step :=
  Ta.any [yes,no,Ta.oneOf actorVar (actorSet n) (Ta.any [
    receive.wrap u,prepareRM.wrap v,chooseRM.wrap w,commitRM.wrap x,abortRM.wrap y])]

theorem dispatch {n} (r : Ready (stepCx s) (labels n))
    {yes no : Step} {u : receive.Action} {v : prepareRM.Action}
    {w : chooseRM.Action} {x : commitRM.Action} {y : abortRM.Action}
    (commit : BlockAct (commitTM.cx s) 994 commitTM.body yes)
    (abort : BlockAct (abortTM.cx s) 994 abortTM.body no)
    (h0 : BlockAct (receive.cx s) 987 receive.g.body u)
    (h1 : BlockAct (prepareRM.cx s) 987 prepareRM.g.body v)
    (h2 : BlockAct (chooseRM.cx s) 987 chooseRM.g.body w)
    (h3 : BlockAct (commitRM.cx s) 987 commitRM.g.body x)
    (h4 : BlockAct (abortRM.cx s) 987 abortRM.g.body y) :
    stepActOf s stateShape route.next SelfEnv true = .ok (schedule n yes no u v w x y) := by
  have row : Ready (callerCx s) (labels n) := ⟨rfl,r.plain,r.book,r.tables⟩
  have a := globalFound r commitTM (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) commit
  have b := globalFound r abortTM (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) abort
  have k0 := actorHit row receive h0
  have k1 := actorHit row prepareRM h1
  have k2 := actorHit row chooseRM h2
  have k3 := actorHit row commitRM h3
  have k4 := actorHit row abortRM h4
  have atoms := declared_atoms (labels n)
  rw [← r.tables.types] at atoms
  have bound := (ordinary_reads (cx := stepCx s) r.plain r.book actor.p).2.2.1.trans (actorBound _)
  have actions := Arms.cons k0 (Arms.cons k1 (Arms.cons k2 (Arms.cons k3 (Arms.cons k4 Arms.nil))))
  have inner := nested_choice (Γ := SelfEnv) (d := 992) actor atoms r.plain.bases bound
    (n := n) (by simp [labels]) (many_arms (p := actor.tail.sp) actions)
  refine step_body nextHeader.2 (by kernel_rfl) ?_
  exact tail_block (many_arms (Arms.cons a (Arms.cons b (Arms.cons inner Arms.nil))))

#print axioms dispatch
run_cmd audit ``dispatch
end F0029.Induction.Run
