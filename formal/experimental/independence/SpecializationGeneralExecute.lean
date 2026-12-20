import SpecializationGeneralScope

/-! Run the production defineMono under the actual pending environment.
The derivation and event list depend only on source types and the body. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

open Independence.Body

def Job.active (j : Job) (s : St) :=
  {s with cur := j.spec.unit,tySubst := j.spec.sub,selfTy? := some (.def_ j.slot),body := j.body}

def Job.out (j : Job) (s : St) (xs : List Event) :=
  carry {s with within := none,inMono := false,synthetic := false}
    (run j.key (j.active s) xs)

variable {j : Job} {s : St} {t : Ty} {xs : List Event}

def CheckedBody (j : Job) (t : Ty) (xs : List Event) :=
  (j.decl.params.map Prod.fst).Nodup ∧ j.decl.method.startsWith "__law_" = false ∧
    Chain.Types ([] :: j.scopes) (checkDepth-1) j.decl.tail j.spec.arg.type t xs

theorem withBody_ok {α} {s z : St} {a : α} {m : Check.M α} {body : Check.Body}
    (ok : m.run {s with body} = .ok (a,z)) :
    (withBody body m).run s = .ok (a,{z with body := s.body}) := by
  simp only [withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind]
  rw [catch_ok _ ok]
  rfl

theorem CheckedBody.block (ok : CheckedBody j t xs) (s : St) :
    (fnBlock (.mk [] j.decl.tail default) j.spec.arg.type).run
      (live j.key j.scopes (j.active s)) =
    .ok ({ty := t},live j.key j.scopes (carry (j.active s) (run j.key (j.active s) xs))) := by
  have fn : fnBlock (.mk [] j.decl.tail default) j.spec.arg.type =
      Check.block (.mk [] j.decl.tail default) (some j.spec.arg.type) := by
    cases j.spec.arg <;> rfl
  rw [fn,frame]
  exact inBlock (ok.2.2.check j.key (by decide) _) default

theorem CheckedBody.execute (ok : CheckedBody j t xs) (listed : j.Listed s)
    (on_ : s.record = true) :
    (Independence.Body.lower j.pending).run s = .ok (none,j.out s xs) := by
  let z := {s with cur := j.spec.unit,tySubst := j.spec.sub}
  have body := ok.block s
  have inner : (defineMono j.pending).run z =
      .ok ((),j.out z xs) := by
    rw [Job.define (s := z) listed ok.1 ok.2.1]
    let u := {z with within := some j.key,inMono := true,synthetic := false}
    let work := live j.key j.scopes (carry (j.active s) (run j.key (j.active s) xs))
    refine Chain.afterRun (v := ()) (z := u) rfl ?_
    refine Chain.afterRun (self_ok (withBody_ok (z := work) (a := ()) ?_)) ?_
    · have reset : {{u with selfTy? := some (.def_ j.slot)} with body := j.body} =
          live j.key j.scopes (j.active s) := by
        simp only [u,z,live,Job.active,on_]
        rfl
      rw [reset]
      exact Chain.afterRun body rfl
    · have act : j.active z = j.active s := rfl
      have recZ : z.record = true := on_
      simp only [work,live,Job.out,carry,act,recZ]
      rfl
  unfold Independence.Body.lower collect
  exact catch_ok _ (Chain.afterRun (inUnit_ok (subst_ok inner)) rfl)

end Independence.General
