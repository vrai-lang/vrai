import V11PastTargets

/-!
# `previously`, `weak_previously` and `prev_distinct` told apart

No model of the corpus has either of the first two, so the models are those of `controls/previous.spock`: Off, Warm and
On, and then On forever. They differ in one property and in nothing else.

- At the first state `previously` is false and `weak_previously` is true (`strong`, `weak`).
- After the change to On all three ask the state Warm. One stutter later the first two ask On, and `prev_distinct` still asks
  Warm (`late`, `lateWeak`, `apart`).

Every result is finite: the tree has each of the three states.
-/

namespace F0.V11.PastPrevious
open PastStatementV11 PastTargets
set_option Elab.async false
set_option maxRecDepth 65536

def previous : Surface.Graph := inputGraph% "previous.json"

/-- The states, which are those of every model here. -/
def steps : Tree := tree% "previous_steady.cert.json"

/-! ## first_strong -/

def strong : PastContext := timely% "previous.json" "first_strong"

theorem strong_bound : BoundP previous "first_strong" strong.base.scope strong := ⟨kernel_rfl%, rfl⟩

theorem strong_said : said previous "first_strong" = [(⟨2, 0⟩, .always (.implies (.atom "State::off") (.previously (.atom "State::off"))))] := kernel_rfl%

def strongLasso : Loop V := broken% "previous_first_strong.cert.json" "2.0"

/-- Off is the first state, and nothing is before it. -/
theorem strong_fails : ViolationP previous "first_strong" strong.base.scope ⟨2, 0⟩ strongLasso :=
  violationP (x := miss% "previous_first_strong.cert.json" "2.0") strong_bound kernel_rfl%

theorem strong_open : pendingOf previous "first_strong" (.refuted ⟨2, 0⟩ strongLasso) = [] := kernel_rfl%

theorem strong_claim : Claim previous "first_strong" .Full [] none [] [] (askedOf previous "first_strong") [(⟨2, 0⟩, .past)]
    (.refuted ⟨2, 0⟩ strongLasso) :=
  strong_open ▸ claim (coverage := strong.base.scope) kernel_rfl% strong_fails

/-- So no certificate proves it. -/
theorem strong_never (x : Kept) : provesP strong ⟨2, 0⟩ steps x = false :=
  refusesP strong_bound (closedP (all := steps) strong_bound ⟨rfl, rfl⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)) kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) strong_fails

/-! ## first_weak -/

def weak : PastContext := timely% "previous.json" "first_weak"

theorem weak_bound : BoundP previous "first_weak" weak.base.scope weak := ⟨kernel_rfl%, rfl⟩

theorem weak_said : said previous "first_weak" = [(⟨2, 0⟩, .always (.implies (.atom "State::off") (.weakPreviously (.atom "State::off"))))] := kernel_rfl%

/-- **The other operator, and the same property holds**: nothing before it is enough. -/
theorem weak_holds : SafeP previous "first_weak" weak.base.scope [] [⟨2, 0⟩] :=
  holdsP (all := steps) (x := kept% "previous_first_weak.cert.json" "2.0") weak_bound
    (closedP (all := steps) weak_bound ⟨rfl, rfl⟩ kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%
      (show Tree.every _ _ = true from kernel_rfl%))
    kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%

theorem weak_open : pendingOf previous "first_weak" (.holds [] [⟨2, 0⟩]) = [] := kernel_rfl%

theorem weak_claim : Claim previous "first_weak" .Full [] none [] [] (askedOf previous "first_weak") [(⟨2, 0⟩, .past)]
    (.holds [] [⟨2, 0⟩]) :=
  weak_open ▸ claim (coverage := weak.base.scope) kernel_rfl% weak_holds

/-! ## stutter_strong -/

def late : PastContext := timely% "previous.json" "stutter_strong"

theorem late_bound : BoundP previous "stutter_strong" late.base.scope late := ⟨kernel_rfl%, rfl⟩

theorem late_said : said previous "stutter_strong" = [(⟨2, 0⟩, .always (.implies (.atom "State::on") (.previously (.atom "State::warm"))))] := kernel_rfl%

def lateLasso : Loop V := broken% "previous_stutter_strong.cert.json" "2.0"

/-- Off, Warm, On, On: at the last place the state before is On. -/
theorem late_fails : ViolationP previous "stutter_strong" late.base.scope ⟨2, 0⟩ lateLasso :=
  violationP (x := miss% "previous_stutter_strong.cert.json" "2.0") late_bound kernel_rfl%

theorem late_open : pendingOf previous "stutter_strong" (.refuted ⟨2, 0⟩ lateLasso) = [] := kernel_rfl%

theorem late_claim : Claim previous "stutter_strong" .Full [] none [] [] (askedOf previous "stutter_strong") [(⟨2, 0⟩, .past)]
    (.refuted ⟨2, 0⟩ lateLasso) :=
  late_open ▸ claim (coverage := late.base.scope) kernel_rfl% late_fails

/-- So no certificate proves it. -/
theorem late_never (x : Kept) : provesP late ⟨2, 0⟩ steps x = false :=
  refusesP late_bound (closedP (all := steps) late_bound ⟨rfl, rfl⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)) kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) late_fails

/-! ## stutter_weak -/

def lateWeak : PastContext := timely% "previous.json" "stutter_weak"

theorem lateWeak_bound : BoundP previous "stutter_weak" lateWeak.base.scope lateWeak := ⟨kernel_rfl%, rfl⟩

theorem lateWeak_said : said previous "stutter_weak" = [(⟨2, 0⟩, .always (.implies (.atom "State::on") (.weakPreviously (.atom "State::warm"))))] := kernel_rfl%

def lateWeakLasso : Loop V := broken% "previous_stutter_weak.cert.json" "2.0"

/-- The same for the weak one. It is no weaker after the first state. -/
theorem lateWeak_fails : ViolationP previous "stutter_weak" lateWeak.base.scope ⟨2, 0⟩ lateWeakLasso :=
  violationP (x := miss% "previous_stutter_weak.cert.json" "2.0") lateWeak_bound kernel_rfl%

theorem lateWeak_open : pendingOf previous "stutter_weak" (.refuted ⟨2, 0⟩ lateWeakLasso) = [] := kernel_rfl%

theorem lateWeak_claim : Claim previous "stutter_weak" .Full [] none [] [] (askedOf previous "stutter_weak") [(⟨2, 0⟩, .past)]
    (.refuted ⟨2, 0⟩ lateWeakLasso) :=
  lateWeak_open ▸ claim (coverage := lateWeak.base.scope) kernel_rfl% lateWeak_fails

/-- So no certificate proves it. -/
theorem lateWeak_never (x : Kept) : provesP lateWeak ⟨2, 0⟩ steps x = false :=
  refusesP lateWeak_bound (closedP (all := steps) lateWeak_bound ⟨rfl, rfl⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)) kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) lateWeak_fails

/-! ## stutter_distinct -/

def apart : PastContext := timely% "previous.json" "stutter_distinct"

theorem apart_bound : BoundP previous "stutter_distinct" apart.base.scope apart := ⟨kernel_rfl%, rfl⟩

theorem apart_said : said previous "stutter_distinct" = [(⟨2, 0⟩, .always (.implies (.atom "State::on") (.prevDistinct (.atom "State::warm"))))] := kernel_rfl%

/-- **A stutter makes no other state**, so this one holds. -/
theorem apart_holds : SafeP previous "stutter_distinct" apart.base.scope [] [⟨2, 0⟩] :=
  holdsP (all := steps) (x := kept% "previous_stutter_distinct.cert.json" "2.0") apart_bound
    (closedP (all := steps) apart_bound ⟨rfl, rfl⟩ kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%
      (show Tree.every _ _ = true from kernel_rfl%))
    kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%

theorem apart_open : pendingOf previous "stutter_distinct" (.holds [] [⟨2, 0⟩]) = [] := kernel_rfl%

theorem apart_claim : Claim previous "stutter_distinct" .Full [] none [] [] (askedOf previous "stutter_distinct") [(⟨2, 0⟩, .past)]
    (.holds [] [⟨2, 0⟩]) :=
  apart_open ▸ claim (coverage := apart.base.scope) kernel_rfl% apart_holds

/-! ## steady: under each other, and under the older operators -/

def steady : PastContext := timely% "previous.json" "steady"

theorem steady_bound : BoundP previous "steady" steady.base.scope steady := ⟨kernel_rfl%, rfl⟩

theorem steady_said : said previous "steady" = [
    (⟨2, 0⟩, .always (.implies (.atom "State::on")
      (.or (.previously (.atom "State::warm")) (.previously (.atom "State::on"))))),
    (⟨2, 1⟩, .always (.implies (.previously (.previously (.atom "State::on"))) (.atom "State::on"))),
    (⟨2, 2⟩, .always (.implies (.atom "State::on") (.once (.previously (.atom "State::off"))))),
    (⟨2, 3⟩, .always (.historically (.or (.atom "State::on") (.weakPreviously (.not (.atom "State::on")))))),
    (⟨2, 4⟩, .always (.implies (.atom "State::on")
      (.since (.atom "State::on") (.previously (.atom "State::warm")))))] := kernel_rfl%

def steadyKept : Kept := kept% "previous_steady.cert.json" "2.0"

local macro "and% " older:term:max x:term:max : term =>
  `(holdsP (all := steps) (x := $x) steady_bound $older kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%)

theorem steady_holds : SafeP previous "steady" steady.base.scope [] [⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨2, 4⟩] :=
  and% (and% (and% (and% (and%
    (closedP (all := steps) steady_bound ⟨rfl, rfl⟩ kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%
      (show Tree.every _ _ = true from kernel_rfl%))
    (kept% "previous_steady.cert.json" "2.4")) (kept% "previous_steady.cert.json" "2.3"))
    (kept% "previous_steady.cert.json" "2.2")) (kept% "previous_steady.cert.json" "2.1")) steadyKept

/-! ## Certificates that must not pass -/

/-- **What proves `weak_previously` is no proof of `previously`**, and the reverse of that is not asked: there is none. -/
theorem weak_is_not_strong : provesP weak ⟨2, 0⟩ steps (kept% "previous_first_weak.cert.json" "2.0") = true ∧
    provesP strong ⟨2, 0⟩ steps (kept% "previous_first_weak.cert.json" "2.0") = false := ⟨kernel_rfl%, kernel_rfl%⟩

/-- Nor is what proves `prev_distinct`. -/
theorem distinct_is_not_previous : provesP apart ⟨2, 0⟩ steps (kept% "previous_stutter_distinct.cert.json" "2.0") = true ∧
    provesP late ⟨2, 0⟩ steps (kept% "previous_stutter_distinct.cert.json" "2.0") = false := ⟨kernel_rfl%, kernel_rfl%⟩

def machine (k : Nat) : V := .con 0 [.con k []]

def kinds (x : Kept) (v : V) : Nat := match x with
  | .past hs => ((hs.find v).getD []).length
  | .due _ => 0

/-- Leaves one history of `v` out. -/
def forget (v : V) (i : Nat) : Kept → Kept
  | .past hs => .past (chain (hs.toList.map fun (w, ms) => (w, if w.same v then ms.eraseIdx i else ms)))
  | x => x
where
  chain : List (V × List Memo) → Histories
    | [] => .leaf
    | (v, a) :: rest => .node .leaf v a (chain rest)

/-- **A stutter must be followed.** On is reached with Warm before it and, by a stutter, with On before it. The formula is true
in both histories, and a certificate without either of them is refused. -/
theorem stutter_is_followed : kinds steadyKept (machine 2) = 2 ∧
    provesP steady ⟨2, 0⟩ steps (forget (machine 2) 2 steadyKept) = true ∧
    provesP steady ⟨2, 0⟩ steps (forget (machine 2) 1 steadyKept) = false ∧
    provesP steady ⟨2, 0⟩ steps (forget (machine 2) 0 steadyKept) = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- The two behaviors that fail are the ones that the source describes: the first state alone, and On after On. -/
theorem traces : strongLasso.states = [machine 0] ∧ lateLasso.states = [machine 0, machine 1, machine 2, machine 2] ∧
    lateWeakLasso.states = lateLasso.states := ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- Without the stutter the behavior shows nothing: at its last change the state before is Warm. -/
theorem change_shows_nothing : brokenP late ⟨2, 0⟩ lateLasso ⟨3, 0⟩ = true ∧ brokenP late ⟨2, 0⟩ lateLasso ⟨2, 0⟩ = false :=
  ⟨kernel_rfl%, kernel_rfl%⟩

end F0.V11.PastPrevious
