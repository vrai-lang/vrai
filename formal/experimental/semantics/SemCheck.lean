import SemSystem

/-!
# Checking safety and violations against the source semantics (#531)

Executable checks whose soundness is proved here, so a closed state list or a trace found
by search becomes a theorem about `Safe` or `Violation`. Search itself is untrusted: the
checks re-establish every fact they rely on.
-/

namespace SourceSem
open Surface

/-- A state list that contains the starts, is closed under successors and has no failure. -/
def closedSafe (ctx : Ctx) (starts S : List Val) : Bool :=
  starts.all (fun v => decide (v ∈ S)) &&
    S.all (fun v => (successors ctx v).all (fun w => decide (w ∈ S)) &&
      decide (diagnose ctx v = .ok none))

def checkSafe (g : Graph) (m : String) (S : List Val) : Bool :=
  match load g m with
  | .ready ctx starts => closedSafe ctx starts S
  | _ => false

theorem reachable_mem {ctx : Ctx} {starts S : List Val}
    (hs : ∀ v ∈ starts, v ∈ S) (hc : ∀ v ∈ S, ∀ w ∈ successors ctx v, w ∈ S)
    {v : Val} (h : Reachable ctx starts v) : v ∈ S := by
  induction h with
  | start m => exact hs _ m
  | step _ f ih => exact hc _ ih _ f

theorem checkSafe_sound {g : Graph} {m : String} {S : List Val}
    (h : checkSafe g m S = true) : Safe g m := by
  unfold checkSafe at h
  unfold Safe
  split at h
  · rename_i ctx starts e
    rw [e]
    simp only [closedSafe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨hs, hc⟩ := h
    intro v r
    exact (hc v (reachable_mem hs (fun v m w f => (hc v m).1 w f) r)).2
  · cases h

/-- Breadth-first exploration from the starts. Untrusted. -/
def explore (ctx : Ctx) : Nat → List Val → List Val → List Val
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | n + 1, seen, v :: frontier =>
    let new := (successors ctx v).filter (fun w => !decide (w ∈ seen))
    explore ctx n (seen ++ new) (frontier ++ new)

def reach (g : Graph) (m : String) (fuel : Nat) : List Val :=
  match load g m with
  | .ready ctx starts => explore ctx fuel starts starts
  | _ => []

def traceB (ctx : Ctx) (starts : List Val) : List Val → Bool
  | [] => false
  | [v] => decide (v ∈ starts)
  | w :: v :: vs => traceB ctx starts (v :: vs) && decide (w ∈ successors ctx v)

theorem traceB_sound {ctx : Ctx} {starts : List Val} :
    ∀ {tr : List Val}, traceB ctx starts tr = true → IsTrace ctx starts tr
  | [], h => by cases h
  | [v], h => by simpa [traceB, IsTrace] using h
  | w :: v :: vs, h => by
    simp only [traceB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨traceB_sound h.1, h.2⟩

def checkViolation (g : Graph) (m : String) (tr : List Val) (f : Failure) : Bool :=
  match load g m, tr with
  | .ready ctx starts, w :: rest =>
    traceB ctx starts (w :: rest) && rest.all (fun v => decide (diagnose ctx v = .ok none)) &&
      decide (diagnose ctx w = .ok (some f))
  | _, _ => false

theorem checkViolation_sound {g : Graph} {m : String} {tr : List Val} {f : Failure}
    (h : checkViolation g m tr f = true) : Violation g m tr f := by
  unfold checkViolation at h
  unfold Violation
  split at h
  · rename_i ctx starts w rest e
    rw [e]
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨traceB_sound h.1.1, h.1.2, h.2⟩
  · cases h

/-- Breadth-first search for the shortest trace to a failure, final state first. Untrusted. -/
def search (ctx : Ctx) : Nat → List Val → List (List Val) → Option (List Val)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | n + 1, seen, [] :: queue => search ctx n seen queue
  | n + 1, seen, (v :: path) :: queue =>
    if diagnose ctx v = .ok none then
      let new := (successors ctx v).filter (fun w => !decide (w ∈ seen))
      search ctx n (seen ++ new) (queue ++ new.map (· :: v :: path))
    else some (v :: path)

def findTrace (g : Graph) (m : String) (fuel : Nat) : List Val :=
  match load g m with
  | .ready ctx starts => (search ctx fuel starts (starts.map ([·]))).getD []
  | _ => []

end SourceSem
