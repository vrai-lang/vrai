import EffectLayout

namespace SourceSem.Chunks.Rust

private def record (id : Nat) (name : String) (fields : List (String × α))
    (read : α → SpockIR.Val → Option Val) (v : SpockIR.Val) : Option Val := do
  let .struct d xs := v | none
  guard (d == id && fields.length == xs.length)
  let vs ← (fields.zip xs).mapM fun (f, x) => read f.2 x
  return .record name (fields.map Prod.fst) (.ofList vs)

private def handlerValue (h : Handler) : SpockIR.Val → Option Val :=
  record h.id h.name h.fields fun b x => do
    let .int n := x | none
    guard (b.lo ≤ n && n ≤ b.hi)
    return .int n

private def slotValue (slot : Slot) (x : SpockIR.Val) : Option Val := do
  match slot with
  | .direct h => handlerValue h x
  | .keyed b h =>
    let .map entries := x | none
    guard (Int.ofNat entries.length == b.hi - b.lo + 1)
    let pairs ← entries.zipIdx.mapM fun ((k, v), i) => do
      let .int n := k | none
      guard (n == b.lo + Int.ofNat i)
      return (Val.int n, ← handlerValue h v)
    return .map (.ofList (pairs.map Prod.fst)) (.ofList (pairs.map Prod.snd))

def project (l : Layout) : SpockIR.Val → Option Val :=
  record l.id l.name l.fields slotValue

/-- Both lists are consumed in lockstep. A repeated occurrence would
    have to appear on both sides, which the distinctness check excludes. -/
inductive SameRows (l : Layout) : List SpockIR.Val → List Val → Prop
  | nil : SameRows l [] []
  | cons {x xs y ys} : project l x = some y → SameRows l xs ys →
      SameRows l (x :: xs) (y :: ys)

def compareRows (l : Layout) : List SpockIR.Val → List Val → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (project l x = some y) && compareRows l xs ys
  | _, _ => false

theorem aligned {l : Layout} {xs : List SpockIR.Val} {ys : List Val}
    (h : compareRows l xs ys = true) : SameRows l xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp only [compareRows, Bool.false_eq_true] at h; exact .nil
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [compareRows, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .cons h.1 (ih h.2)

theorem SameRows.length {l : Layout} {xs : List SpockIR.Val} {ys : List Val}
    (h : SameRows l xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem SameRows.compared {l : Layout} {xs : List SpockIR.Val} {ys : List Val}
    (h : SameRows l xs ys) : compareRows l xs ys = true := by
  induction h with
  | nil => rfl
  | cons eq _ ih => simp only [compareRows, eq, decide_true, ih, Bool.and_self]

theorem SameRows.member {l : Layout} {xs : List SpockIR.Val} {ys : List Val}
    (h : SameRows l xs ys) {x : SpockIR.Val} (mem : x ∈ xs) :
    ∃ y ∈ ys, project l x = some y := by
  induction h with
  | nil => contradiction
  | cons eq _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_, List.mem_cons_self, eq⟩
    · obtain ⟨y, hy, e⟩ := ih tail
      exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

theorem SameRows.nodup {l : Layout} {xs : List SpockIR.Val} {ys : List Val}
    (h : SameRows l xs ys) (nd : ys.Nodup) : xs.Nodup := by
  induction h with
  | nil => exact .nil
  | cons eq tail ih =>
    obtain ⟨head, rest⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨fun mem => ?_, ih rest⟩
    obtain ⟨y, hy, e⟩ := tail.member mem
    exact head ((Option.some.inj (e.symm.trans eq)) ▸ hy)

def irStarts (p : SpockIR.Program) : Option (List SpockIR.Val) := do
  let ir ← (SpockIR.Ctx.load p).toOption
  ir.initStates.toOption

def sourceStarts (g : Surface.Graph) (m : String) : Option (List Val) :=
  match load g m with
  | .ready _ starts => some starts
  | _ => none

/-- One initial row, as recorded at depth zero in this experiment.
    The IR start uses propositional equality. SpockIR.Val.cmp erases ids. -/
structure Agreement (g : Surface.Graph) (m : String) (p : SpockIR.Program)
    (xs : List SpockIR.Val) (ys : List Val) (reported : Nat) : Prop where
  paired : ∃ l, layout g m p = some l ∧ SameRows l xs ys
  count : ys.length = reported
  nonempty : ys ≠ []
  distinct : ys.Nodup
  initialIR : irStarts p = some (xs.take 1)
  initialSource : sourceStarts g m = some (ys.take 1)

theorem Agreement.raw {g m p xs ys n} (a : Agreement g m p xs ys n) :
    xs.length = n ∧ xs.Nodup := by
  obtain ⟨_, _, rows⟩ := a.paired
  exact ⟨rows.length.trans a.count, rows.nodup a.distinct⟩

theorem Agreement.compared {g m p xs ys n} (a : Agreement g m p xs ys n)
    {l} (decls : layout g m p = some l) : compareRows l xs ys = true := by
  obtain ⟨_, h, rows⟩ := a.paired
  cases Option.some.inj (h.symm.trans decls)
  exact rows.compared

end SourceSem.Chunks.Rust
