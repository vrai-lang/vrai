import V11PastQuote
import CanonicalQuote
import PastStatementV11

/-!
# The properties of the past and the deadlines of the corpus

Eleven models with fourteen requests. Five models are `Full`. In the other six the property fails on a lasso that the
kernel replays, and `expect` is the one setting that stays open: it is not evidence for the failure.

`run.py` compiles this beside the exported graphs and what `V11PastSearch` proposes.
-/

namespace F0.V11.PastTargets
open PastStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

/-- What `answers` says of every property: here each of them is unsupported, with a reason that has a place in the text
of the source. -/
def askedOf (g : Surface.Graph) (m : String) : List (Occurrence × AskedT) :=
  match answers g m with
  | .ok (_, as) => as.map (·.brief)
  | .error _ => []

def named {α β} (f : α → β) : Past α → Past β
  | .atom a => .atom (f a)
  | .not p => .not (named f p)
  | .and p q => .and (named f p) (named f q)
  | .or p q => .or (named f p) (named f q)
  | .implies p q => .implies (named f p) (named f q)
  | .once p => .once (named f p)
  | .historically p => .historically (named f p)
  | .since p q => .since (named f p) (named f q)
  | .prevDistinct p => .prevDistinct (named f p)
  | .previously p => .previously (named f p)
  | .weakPreviously p => .weakPreviously (named f p)

def namedForm {α β} (f : α → β) : Form α → Form β
  | .atom a => .atom (f a)
  | .not p => .not (namedForm f p)
  | .and p q => .and (namedForm f p) (namedForm f q)
  | .or p q => .or (namedForm f p) (namedForm f q)
  | .implies p q => .implies (namedForm f p) (namedForm f q)
  | .always p => .always (namedForm f p)
  | .eventually p => .eventually (namedForm f p)
  | .leadsTo p q => .leadsTo (namedForm f p) (namedForm f q)

def namedTimed {α β} (f : α → β) : Timed α → Timed β
  | .always p => .always (named f p)
  | .within k p q => .within k (namedForm f p) (namedForm f q)

/-- What each judged property asks, with the names of the functions that its atoms run. -/
def said (g : Surface.Graph) (m : String) : List (Occurrence × Timed String) :=
  match prepare g m, timely g m with
  | .ok (plan, _), .ok js => match scene plan m with
    | .ok (env, _, _) => js.map fun j => (j.at_, namedTimed (fun i => match env.funcs[i]? with
      | some f => f.owner ++ "::" ++ f.item.name.text
      | none => "inline") j.form)
    | _ => []
  | _, _ => []

/-- The states, the starts and the steps are safe, by the check of the older lanes. -/
local macro "states% " bound:term:max all:term:max : term =>
  `(closedP (all := $all) $bound ⟨rfl, rfl⟩ kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%
    (show Tree.every _ _ = true from kernel_rfl%))

/-- And then one more property by its certificate. -/
local macro "and% " bound:term:max all:term:max older:term:max x:term:max : term =>
  `(holdsP (all := $all) (x := $x) $bound $older kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%)

def lease : Surface.Graph := inputGraph% "lease_deadline.json"
def release : Surface.Graph := inputGraph% "signed_release.json"
def orders : Surface.Graph := inputGraph% "shipping_history.json"
def history : Surface.Graph := inputGraph% "history_idioms.json"

/-! ## lease_deadline.spock::two_changes -/

def two : PastContext := timely% "lease_deadline.json" "two_changes"

theorem two_bound : BoundP lease "two_changes" two.base.scope two := ⟨kernel_rfl%, rfl⟩

theorem two_said : said lease "two_changes" = [
    (⟨2, 0⟩, .within 2 (.atom "State::requested") (.atom "State::released"))] := kernel_rfl%

def twoStates : Tree := tree% "lease_deadline_two_changes.cert.json"

/-- The goal is at most two changes away from each request. Waiting in Requested costs none of them. -/
theorem two_holds : SafeP lease "two_changes" two.base.scope [] [⟨2, 0⟩] :=
  and% two_bound twoStates
      (states% two_bound twoStates)
      (kept% "lease_deadline_two_changes.cert.json" "2.0")

theorem two_open : pendingOf lease "two_changes" (.holds [] [⟨2, 0⟩]) = [] := kernel_rfl%

theorem two_claim : Claim lease "two_changes" .Full [] none [] [] (askedOf lease "two_changes")
    [(⟨2, 0⟩, .within 2)]
    (.holds [] [⟨2, 0⟩]) :=
  two_open ▸ claim (coverage := two.base.scope) kernel_rfl% two_holds

/-! ## lease_deadline.spock::one_change -/

def one : PastContext := timely% "lease_deadline.json" "one_change"

theorem one_bound : BoundP lease "one_change" one.base.scope one := ⟨kernel_rfl%, rfl⟩

theorem one_said : said lease "one_change" = [
    (⟨2, 0⟩, .within 1 (.atom "State::requested") (.atom "State::released"))] := kernel_rfl%

def oneLasso : Loop V := broken% "lease_deadline_one_change.cert.json" "2.0"

/-- Requested, Draining, Released: the second change is one too many. -/
theorem one_fails : ViolationP lease "one_change" one.base.scope ⟨2, 0⟩ oneLasso :=
  violationP (x := miss% "lease_deadline_one_change.cert.json" "2.0") one_bound kernel_rfl%

theorem one_open : pendingOf lease "one_change" (.refuted ⟨2, 0⟩ oneLasso) = [] := kernel_rfl%

theorem one_claim : Claim lease "one_change" (.Projected ("expect", 3) []) [] none [] []
    (askedOf lease "one_change") [(⟨2, 0⟩, .within 1)] (.refuted ⟨2, 0⟩ oneLasso) :=
  one_open ▸ claim (coverage := one.base.scope) kernel_rfl% one_fails

/-! ## signed_release.spock::reviewed_release -/

def reviewed : PastContext := timely% "signed_release.json" "reviewed_release"

theorem reviewed_bound : BoundP release "reviewed_release" reviewed.base.scope reviewed := ⟨kernel_rfl%, rfl⟩

theorem reviewed_said : said release "reviewed_release" = [
    (⟨3, 0⟩, .always (.implies (.atom "State::published") (.once (.atom "State::reviewed"))))] := kernel_rfl%

def reviewedStates : Tree := tree% "signed_release_reviewed_release.cert.json"

/-- Each published state has a review in its own past. -/
theorem reviewed_holds : SafeP release "reviewed_release" reviewed.base.scope [] [⟨3, 0⟩] :=
  and% reviewed_bound reviewedStates
      (states% reviewed_bound reviewedStates)
      (kept% "signed_release_reviewed_release.cert.json" "3.0")

theorem reviewed_open : pendingOf release "reviewed_release" (.holds [] [⟨3, 0⟩]) = [] := kernel_rfl%

theorem reviewed_claim : Claim release "reviewed_release" .Full [] none [] [] (askedOf release "reviewed_release")
    [(⟨3, 0⟩, .past)]
    (.holds [] [⟨3, 0⟩]) :=
  reviewed_open ▸ claim (coverage := reviewed.base.scope) kernel_rfl% reviewed_holds

/-! ## signed_release.spock::unsigned_release -/

def unsigned : PastContext := timely% "signed_release.json" "unsigned_release"

theorem unsigned_bound : BoundP release "unsigned_release" unsigned.base.scope unsigned := ⟨kernel_rfl%, rfl⟩

theorem unsigned_said : said release "unsigned_release" = [
    (⟨3, 0⟩, .always (.implies (.atom "State::published") (.once (.atom "State::reviewed"))))] := kernel_rfl%

def unsignedLasso : Loop V := broken% "signed_release_unsigned_release.cert.json" "3.0"

/-- Draft, Queued, Published. The other way into Queued has a review, and does not help this one. -/
theorem unsigned_fails : ViolationP release "unsigned_release" unsigned.base.scope ⟨3, 0⟩ unsignedLasso :=
  violationP (x := miss% "signed_release_unsigned_release.cert.json" "3.0") unsigned_bound kernel_rfl%

theorem unsigned_open : pendingOf release "unsigned_release" (.refuted ⟨3, 0⟩ unsignedLasso) = [] := kernel_rfl%

theorem unsigned_claim : Claim release "unsigned_release" (.Projected ("expect", 4) []) [] none [] []
    (askedOf release "unsigned_release") [(⟨3, 0⟩, .past)] (.refuted ⟨3, 0⟩ unsignedLasso) :=
  unsigned_open ▸ claim (coverage := unsigned.base.scope) kernel_rfl% unsigned_fails

/-! ## shipping_history.spock::signed_orders -/

def signed : PastContext := timely% "shipping_history.json" "signed_orders"

theorem signed_bound : BoundP orders "signed_orders" signed.base.scope signed := ⟨kernel_rfl%, rfl⟩

theorem signed_said : said orders "signed_orders" = [
    (⟨3, 0⟩, .always (.implies (.atom "State::shipped") (.once (.atom "State::signed"))))] := kernel_rfl%

def signedStates : Tree := tree% "shipping_history_signed_orders.cert.json"

/-- Each shipped order was signed. -/
theorem signed_holds : SafeP orders "signed_orders" signed.base.scope [] [⟨3, 0⟩] :=
  and% signed_bound signedStates
      (states% signed_bound signedStates)
      (kept% "shipping_history_signed_orders.cert.json" "3.0")

theorem signed_open : pendingOf orders "signed_orders" (.holds [] [⟨3, 0⟩]) = [] := kernel_rfl%

theorem signed_claim : Claim orders "signed_orders" .Full [] none [] [] (askedOf orders "signed_orders")
    [(⟨3, 0⟩, .past)]
    (.holds [] [⟨3, 0⟩]) :=
  signed_open ▸ claim (coverage := signed.base.scope) kernel_rfl% signed_holds

/-! ## shipping_history.spock::missing_signoff -/

def missing : PastContext := timely% "shipping_history.json" "missing_signoff"

theorem missing_bound : BoundP orders "missing_signoff" missing.base.scope missing := ⟨kernel_rfl%, rfl⟩

theorem missing_said : said orders "missing_signoff" = [
    (⟨3, 0⟩, .always (.implies (.atom "State::shipped") (.once (.atom "State::signed"))))] := kernel_rfl%

def missingLasso : Loop V := broken% "shipping_history_missing_signoff.cert.json" "3.0"

/-- Open, Ready, Shipped: nobody signed on this path. -/
theorem missing_fails : ViolationP orders "missing_signoff" missing.base.scope ⟨3, 0⟩ missingLasso :=
  violationP (x := miss% "shipping_history_missing_signoff.cert.json" "3.0") missing_bound kernel_rfl%

theorem missing_open : pendingOf orders "missing_signoff" (.refuted ⟨3, 0⟩ missingLasso) = [] := kernel_rfl%

theorem missing_claim : Claim orders "missing_signoff" (.Projected ("expect", 5) []) [] none [] []
    (askedOf orders "missing_signoff") [(⟨3, 0⟩, .past)] (.refuted ⟨3, 0⟩ missingLasso) :=
  missing_open ▸ claim (coverage := missing.base.scope) kernel_rfl% missing_fails

/-! ## history_idioms.spock::clean_native -/

def idioms : PastContext := timely% "history_idioms.json" "clean_native"

theorem idioms_bound : BoundP history "clean_native" idioms.base.scope idioms := ⟨kernel_rfl%, rfl⟩

theorem idioms_said : said history "clean_native" = [
    (⟨11, 0⟩, .always (.implies (.atom "State::shipped") (.once (.atom "State::signed")))),
    (⟨11, 1⟩, .always (.implies (.atom "State::cancelled") (.historically (.atom "State::not_ready")))),
    (⟨11, 2⟩, .always (.implies (.atom "State::shipped") (.since (.atom "State::not_open") (.atom "State::signed")))),
    (⟨11, 3⟩, .always (.implies (.atom "State::held") (.prevDistinct (.atom "State::not_held"))))] := kernel_rfl%

def idiomsStates : Tree := tree% "history_idioms_clean_native.cert.json"

/-- All four operators, each in a request of its own. -/
theorem idioms_holds : SafeP history "clean_native" idioms.base.scope [] [⟨11, 0⟩, ⟨11, 1⟩, ⟨11, 2⟩, ⟨11, 3⟩] :=
  and% idioms_bound idiomsStates
      (and% idioms_bound idiomsStates
      (and% idioms_bound idiomsStates
      (and% idioms_bound idiomsStates
      (states% idioms_bound idiomsStates)
      (kept% "history_idioms_clean_native.cert.json" "11.3"))
      (kept% "history_idioms_clean_native.cert.json" "11.2"))
      (kept% "history_idioms_clean_native.cert.json" "11.1"))
      (kept% "history_idioms_clean_native.cert.json" "11.0")

theorem idioms_open : pendingOf history "clean_native" (.holds [] [⟨11, 0⟩, ⟨11, 1⟩, ⟨11, 2⟩, ⟨11, 3⟩]) = [] := kernel_rfl%

theorem idioms_claim : Claim history "clean_native" .Full [] (some ⟨10, []⟩) [] [] (askedOf history "clean_native")
    [(⟨11, 0⟩, .past), (⟨11, 1⟩, .past), (⟨11, 2⟩, .past), (⟨11, 3⟩, .past)]
    (.holds [] [⟨11, 0⟩, ⟨11, 1⟩, ⟨11, 2⟩, ⟨11, 3⟩]) :=
  idioms_open ▸ claim (coverage := idioms.base.scope) kernel_rfl% idioms_holds

/-! ## history_idioms.spock::unhold_ship_native -/

def unhold : PastContext := timely% "history_idioms.json" "unhold_ship_native"

theorem unhold_bound : BoundP history "unhold_ship_native" unhold.base.scope unhold := ⟨kernel_rfl%, rfl⟩

theorem unhold_said : said history "unhold_ship_native" = [
    (⟨11, 0⟩, .always (.implies (.atom "State::held") (.prevDistinct (.atom "State::not_held"))))] := kernel_rfl%

def unholdStates : Tree := tree% "history_idioms_unhold_ship_native.cert.json"

/-- A held order may ship, and the step that ships it releases it. -/
theorem unhold_holds : SafeP history "unhold_ship_native" unhold.base.scope [] [⟨11, 0⟩] :=
  and% unhold_bound unholdStates
      (states% unhold_bound unholdStates)
      (kept% "history_idioms_unhold_ship_native.cert.json" "11.0")

theorem unhold_open : pendingOf history "unhold_ship_native" (.holds [] [⟨11, 0⟩]) = [] := kernel_rfl%

theorem unhold_claim : Claim history "unhold_ship_native" .Full [] (some ⟨10, []⟩) [] [] (askedOf history "unhold_ship_native")
    [(⟨11, 0⟩, .past)]
    (.holds [] [⟨11, 0⟩]) :=
  unhold_open ▸ claim (coverage := unhold.base.scope) kernel_rfl% unhold_holds

/-! ## history_idioms.spock::skip_native -/

def skip : PastContext := timely% "history_idioms.json" "skip_native"

theorem skip_bound : BoundP history "skip_native" skip.base.scope skip := ⟨kernel_rfl%, rfl⟩

theorem skip_said : said history "skip_native" = [
    (⟨11, 0⟩, .always (.implies (.atom "State::shipped") (.since (.atom "State::not_open") (.atom "State::signed"))))] := kernel_rfl%

def skipLasso : Loop V := broken% "history_idioms_skip_native.cert.json" "11.0"

/-- Open, Ready, Shipped: not_open since signed is false without a signature. -/
theorem skip_fails : ViolationP history "skip_native" skip.base.scope ⟨11, 0⟩ skipLasso :=
  violationP (x := miss% "history_idioms_skip_native.cert.json" "11.0") skip_bound kernel_rfl%

theorem skip_open : pendingOf history "skip_native" (.refuted ⟨11, 0⟩ skipLasso) = [] := kernel_rfl%

theorem skip_claim : Claim history "skip_native" (.Projected ("expect", 12) []) [] (some ⟨10, []⟩) [] []
    (askedOf history "skip_native") [(⟨11, 0⟩, .past)] (.refuted ⟨11, 0⟩ skipLasso) :=
  skip_open ▸ claim (coverage := skip.base.scope) kernel_rfl% skip_fails

/-! ## history_idioms.spock::revise_ready_native -/

def revise : PastContext := timely% "history_idioms.json" "revise_ready_native"

theorem revise_bound : BoundP history "revise_ready_native" revise.base.scope revise := ⟨kernel_rfl%, rfl⟩

theorem revise_said : said history "revise_ready_native" = [
    (⟨11, 0⟩, .always (.implies (.atom "State::cancelled") (.historically (.atom "State::not_ready"))))] := kernel_rfl%

def reviseLasso : Loop V := broken% "history_idioms_revise_ready_native.cert.json" "11.0"

/-- A Ready order is opened again and then cancelled. Its past still has Ready. -/
theorem revise_fails : ViolationP history "revise_ready_native" revise.base.scope ⟨11, 0⟩ reviseLasso :=
  violationP (x := miss% "history_idioms_revise_ready_native.cert.json" "11.0") revise_bound kernel_rfl%

theorem revise_open : pendingOf history "revise_ready_native" (.refuted ⟨11, 0⟩ reviseLasso) = [] := kernel_rfl%

theorem revise_claim : Claim history "revise_ready_native" (.Projected ("expect", 12) []) [] (some ⟨10, []⟩) [] []
    (askedOf history "revise_ready_native") [(⟨11, 0⟩, .past)] (.refuted ⟨11, 0⟩ reviseLasso) :=
  revise_open ▸ claim (coverage := revise.base.scope) kernel_rfl% revise_fails

/-! ## history_idioms.spock::ship_held_native -/

def held : PastContext := timely% "history_idioms.json" "ship_held_native"

theorem held_bound : BoundP history "ship_held_native" held.base.scope held := ⟨kernel_rfl%, rfl⟩

theorem held_said : said history "ship_held_native" = [
    (⟨11, 0⟩, .always (.implies (.atom "State::held") (.prevDistinct (.atom "State::not_held"))))] := kernel_rfl%

def heldLasso : Loop V := broken% "history_idioms_ship_held_native.cert.json" "11.0"

/-- A held order ships and stays held, so the state before was held too. -/
theorem held_fails : ViolationP history "ship_held_native" held.base.scope ⟨11, 0⟩ heldLasso :=
  violationP (x := miss% "history_idioms_ship_held_native.cert.json" "11.0") held_bound kernel_rfl%

theorem held_open : pendingOf history "ship_held_native" (.refuted ⟨11, 0⟩ heldLasso) = [] := kernel_rfl%

theorem held_claim : Claim history "ship_held_native" (.Projected ("expect", 12) []) [] (some ⟨10, []⟩) [] []
    (askedOf history "ship_held_native") [(⟨11, 0⟩, .past)] (.refuted ⟨11, 0⟩ heldLasso) :=
  held_open ▸ claim (coverage := held.base.scope) kernel_rfl% held_fails

end F0.V11.PastTargets
