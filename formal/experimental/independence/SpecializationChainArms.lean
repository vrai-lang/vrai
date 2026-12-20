import SpecializationChainScan

/-! Relate the indexed production loop to left-to-right checking. With
a supplied destination every slot starts empty. A step fills exactly
the slot after the completed prefix. -/
namespace Independence.Chain
open Surface Check

set_option maxHeartbeats 900000

abbrev Slots := Option Ty × Option Ty × Array (Option V)

def checkStep (n : Nat) (bs : Array Branch) (i : Nat) (q : Slots) :
    M (ForInStep Slots) := do
  let (w,first,vs) := q
  let _ ← exprAt n bs[i]!.1 (some .bool)
  if vs[i]!.isNone then
    let v ← Check.blockAt n bs[i]!.2 w
    if w.isNone then return .yield (some (siblingTy v.ty),some v.ty,vs.set! i (some v))
    else return .yield (w,first,vs.set! i (some v))
  else return .yield (w,first,vs)

theorem afterRun {α β : Type} {s z : St} {x : M α} {v : α} {f : α → M β}
    {res : Except Diag (β × St)} (h : x.run s = .ok (v,z)) (next : (f v).run z = res) :
    (x >>= f).run s = res := by rw [StateT.run_bind,h]; exact next

inductive Runs (n : Nat) (t : Ty) : List Arm → List V → St → St → Prop
  | nil : Runs n t [] [] s s
  | cons {a : Arm}
      (guard : (exprAt n a.guard (some .bool)).run s = .ok ({ty := .bool},u))
      (body : (Check.blockAt n a.branch.2 (some t)).run u = .ok (v,w))
      (tail : Runs n t as' vs w z) :
      Runs n t (a :: as') (v :: vs) s z

private theorem atNext {α : Type} [Inhabited α] (xs : List α) (a : α) (ys : List α) :
    (xs ++ a :: ys).toArray[xs.length]! = a := by
  simp

private theorem fill {α : Type} (xs : List α) (x y : α) (ys : List α) :
    (xs ++ x :: ys).toArray.set! xs.length y = (xs ++ y :: ys).toArray := by
  apply Array.toList_inj.mp
  simp

variable {n : Nat} {t : Ty} {arms : List Arm} {vs : List V} {s z : St}

private theorem Runs.loop (h : Runs n t arms vs s z) (bs : List Branch) (done : List V)
    (len : bs.length = done.length) :
    (forIn (List.range' bs.length arms.length)
      (some t,none,(done.map some ++ arms.map fun _ => none).toArray)
      (checkStep n (bs ++ arms.map Arm.branch).toArray)).run s =
      .ok ((some t,none,((done ++ vs).map some).toArray),z) := by
  induction h generalizing bs done with
  | nil => simp; rfl
  | @cons s u v w rest vs z a guard body tail ih =>
    rw [List.length_cons,List.range'_succ,List.forIn_cons]
    simp only [List.map_cons]
    have idx : (done.map some).length = bs.length := by simp [len]
    have read := atNext (done.map some) none (rest.map fun _ => none)
    have write := fill (done.map some) none (some v) (rest.map fun _ => none)
    rw [idx] at read write
    have step : (checkStep n (bs ++ a.branch :: rest.map Arm.branch).toArray bs.length
        (some t,none,(done.map some ++ none :: rest.map fun _ => none).toArray)).run s =
        .ok (.yield (some t,none,(done.map some ++ some v :: rest.map fun _ => none).toArray),w) := by
      unfold checkStep
      simp only [atNext,read,Option.isNone_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
      refine afterRun guard ?_
      refine afterRun body ?_
      rw [write]
      rfl
    refine afterRun step ?_
    simpa only [List.length_append,List.length_singleton,List.map_append,List.map_singleton,
      List.append_assoc,List.singleton_append] using
      ih (bs ++ [a.branch]) (done ++ [v]) (by simp [len])

theorem Runs.checked (h : Runs n t arms vs s z) :
    let bs := (arms.map Arm.branch).toArray
    (forIn (List.range bs.size) (some t,none,bs.map fun _ => none)
      (checkStep n bs)).run s =
      .ok ((some t,none,(vs.map some).toArray),z) := by
  simpa [List.range_eq_range',Function.comp_def] using h.loop [] [] rfl

end Independence.Chain
