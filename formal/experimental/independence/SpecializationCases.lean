import LayoutControls
import SpecializationWrites

/-! A nonempty domain for the theorem. The same source spans are used
at every type, including both occurrences of n. -/
namespace Independence.Cases
open Surface F0029.Raw.Provider.Controls

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Row where
  key : String
  argument : TypeExpr
  first : TypeExpr
  second : TypeExpr
  n : Check.Ty
  x : Check.Ty
  ret : Check.Ty
  wn : Option Check.Ty
  wx : Option Check.Ty
  gn : Ground n
  gx : Ground x
  gr : Ground ret
  cn : Conversion n wn
  cx : Conversion x wx

def Row.fn (r : Row) : FnItem :=
  { choose with
    ret := ty "T", body := .mk [] deep default,
    params := [formal "p" "Bool", formal "q" "Bool",
      .mk (ident "n") r.first default, .mk (ident "x") r.second default] }

def Row.profile (r : Row) : Profile :=
  { key := r.key, unit := 1, fn := r.fn, params := [.bool,.bool,r.n,r.x], result := r.ret,
    inputs := by
      intro t m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl | rfl
      all_goals first | exact .flag | exact r.gn | exact r.gx
    output := r.gr, tail := deep, span := default, body := rfl
    sites := .branch r.ret r.gr (.path "p" .bool none .keep) (.path "n" r.n r.wn r.cn)
      (.branch r.ret r.gr (.path "q" .bool none .keep) (.path "x" r.x r.wx r.cx)
        (.path "n" r.n r.wn r.cn)) }

def seed : Check.St := { model := default, units := #[], record := true }

def Row.writes (r : Row) : History :=
  let leaf (i : Nat) (x : String) (t : Check.Ty) (w : Option Check.Ty) : List Write :=
    [.resolve 1 (atPos (i+100)) x, .stamp 1 (atPos i) t] ++
      (w.map (Write.narrow 1 (atPos i))).toList
  let events : List Write :=
    [.declare 1 r.fn r.profile.params r.ret] ++
    leaf 2 "p" .bool none ++ leaf 3 "n" r.n r.wn ++ leaf 5 "q" .bool none ++
    leaf 6 "x" r.x r.wx ++ leaf 7 "n" r.n r.wn ++
    [.stamp 1 (atPos 4) r.ret, .stamp 1 (atPos 1) r.ret]
  events.map (r.key,·)

theorem Row.present (r : Row) : r.profile.Present (replay seed r.writes) := by
  cases hn : r.wn <;> cases hx : r.wx <;>
    constructor <;> simp only [profile,writes,hn,hx,Option.map,Option.toList,List.cons_append,
      List.nil_append,List.map_cons,List.map_nil,replay,List.foldl_cons,List.foldl_nil,
      Write.apply,Check.St.recordSuffix,Bool.true_or,↓reduceIte,seed,deep,chain,refAt,
      F0029.Raw.branch,F0029.Raw.path,atPos,Sites.recorded,typed,wants,context,
      Std.HashMap.get?_insert,lookupNew,beq_iff_eq,Prod.mk.injEq,eq_self,true_and]
      <;> simp [Std.HashMap.getElem_insert]


section
variable {α : Type} [DecidableEq α] (row : α → Row)

/-- First visits, as in the pending queue. -/
def schedule (seen : List α) : List α → History
  | [] => []
  | a :: rest =>
    if a ∈ seen then schedule seen rest
    else (row a).writes ++ schedule (a :: seen) rest

variable {row} (keys : ∀ a b, (row a).key = (row b).key → a = b)
include keys

theorem visitsOnce (a : α) (xs seen : List α) :
    owned (row a).key (schedule row seen xs) =
      if a ∈ xs ∧ a ∉ seen then (row a).writes else [] := by
  induction xs generalizing seen with
  | nil => simp [schedule,owned]
  | cons b bs ih =>
    rw [schedule]
    by_cases seenB : b ∈ seen
    · rw [ite_eq_left seenB,ih]
      by_cases ab : a = b
      · subst b; simp [seenB]
      · simp [ab]
    rw [ite_eq_right seenB,owned,List.filter_append]
    change owned _ (row b).writes ++ owned _ (schedule _ _ _) = _
    rw [ih]
    by_cases eq : b = a
    · subst b
      have own : owned (row a).key (row a).writes = (row a).writes := by
        rw [owned,List.filter_eq_self]
        intro e mem
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        exact beq_self_eq_true _
      simp [seenB,own]
    · have ne : (row b).key ≠ (row a).key := fun h => eq (keys _ _ h)
      have foreign : owned (row a).key (row b).writes = [] := by
        simp [owned,Row.writes,List.filter_map,Function.comp_def,ne]
      rw [foreign]
      simp [Ne.symm eq]

theorem scheduled {xs : List α} {a : α} (mem : a ∈ xs) :
    (row a).profile.Present (replay seed (schedule row [] xs)) := by
  have h := project (row a).key (schedule row [] xs) (.refl _ seed)
  rw [visitsOnce keys,ite_eq_left ⟨mem,by simp⟩] at h
  exact h.symm.present (row a).present

theorem independent {xs ys : List α} {a : α} (l : a ∈ xs) (r : a ∈ ys)
    (fuel : Nat) (ρ : TypedTLA.ValEnv) (plug : TypedTLA.Expr → Pipeline.Model) :
    observeCode ρ plug (translate (replay seed (schedule row [] xs)) (row a).key fuel) =
    observeCode ρ plug (translate (replay seed (schedule row [] ys)) (row a).key fuel) := by
  have h := Profile.stable (scheduled keys l) (scheduled keys r) fuel
  exact congrArg (observeCode ρ plug) h

end


def container (t elem : String) : TypeExpr :=
  .mk (.path ⟨[ident t],default⟩ [ty elem]) default

inductive Family where
  | numbers | layouts | sequences | sets

def Family.row : Family → Bool → Row
  | .numbers, true =>
    ⟨natKey,ty "Nat",ty "Nat",ty "Int",.nat,.int,.nat,none,some .nat,
      .natural,.signed,.natural,.keep,.number⟩
  | .numbers, false =>
    ⟨intKey,ty "Int",ty "Nat",ty "Int",.nat,.int,.int,none,none,
      .natural,.signed,.signed,.keep,.keep⟩
  | .layouts, true =>
    ⟨boolKey,ty "Bool",ty "T",ty "T",.bool,.bool,.bool,none,none,
      .flag,.flag,.flag,.keep,.keep⟩
  | .layouts, false =>
    ⟨intKey,ty "Int",ty "T",ty "T",.int,.int,.int,none,none,
      .signed,.signed,.signed,.keep,.keep⟩
  | .sequences, true =>
    ⟨"lib::Box<Seq<Nat>>::choose",container "Seq" "Nat",ty "T",ty "T",
      .seq .nat,.seq .nat,.seq .nat,none,none,.seqNat,.seqNat,.seqNat,.keep,.keep⟩
  | .sequences, false =>
    ⟨"lib::Box<Seq<Int>>::choose",container "Seq" "Int",ty "T",ty "T",
      .seq .int,.seq .int,.seq .int,none,none,.seqInt,.seqInt,.seqInt,.keep,.keep⟩
  | .sets, true =>
    ⟨"lib::Box<Set<Nat>>::choose",container "Set" "Nat",container "Set" "Int",container "Set" "Int",
      .set .int,.set .int,.set .nat,some (.set .nat),some (.set .nat),
      .setInt,.setInt,.setNat,.elements,.elements⟩
  | .sets, false =>
    ⟨"lib::Box<Set<Int>>::choose",container "Set" "Int",container "Set" "Int",container "Set" "Int",
      .set .int,.set .int,.set .int,none,none,.setInt,.setInt,.setInt,.keep,.keep⟩

theorem Family.keys (f : Family) : ∀ a b, (f.row a).key = (f.row b).key → a = b := by
  intro a b
  cases a <;> cases b <;> cases f <;> decide +kernel

theorem Family.stable (f : Family) {xs ys : List Bool} {a : Bool} (l : a ∈ xs) (r : a ∈ ys)
    (fuel : Nat) (ρ : TypedTLA.ValEnv) (plug : TypedTLA.Expr → Pipeline.Model) :
    observeCode ρ plug (translate (replay seed (schedule f.row [] xs)) (f.row a).key fuel) =
    observeCode ρ plug (translate (replay seed (schedule f.row [] ys)) (f.row a).key fuel) :=
  independent f.keys l r fuel ρ plug

def Family.batch (f : Family) : Batch Bool :=
  ⟨forImpl { generic with items := [(f.row true).fn] },
    fun a => ⟨1,"lib::Box",[(f.row a).argument],default⟩⟩

def orders : List (List Bool) := [[true],[false],[true,false],[false,true]]

private theorem covered {xs : List Bool} (nd : xs.Nodup) {a : Bool} (mem : a ∈ xs) :
    xs ∈ orders := by
  match xs with
  | [] => contradiction
  | [x] => cases x <;> decide
  | [x,y] => cases x <;> cases y <;> simp_all [orders]
  | x :: y :: z :: _ =>
    cases x <;> cases y <;> cases z <;> simp_all

/-- For each pair the production theorem needs cache and recording
facts about four concrete runs, regardless of the two schedule lengths. -/
theorem Family.production (f : Family)
    (checks : ∀ xs ∈ orders, ∀ a ∈ xs, f.batch.Cached xs a ∧
      ∃ s, f.batch.check xs = .ok s ∧ (f.row a).profile.Present s)
    {xs ys : List Bool} {a : Bool} (l : a ∈ xs) (r : a ∈ ys)
    (fuel : Nat) (ρ : TypedTLA.ValEnv) (plug : TypedTLA.Expr → Pipeline.Model) :
    observeCode ρ plug (f.batch.code xs (f.row a).key fuel) =
    observeCode ρ plug (f.batch.code ys (f.row a).key fuel) := by
  have cert : f.batch.Certified (fun a => (f.row a).profile.Present) :=
    ⟨fun xs nd a m => (checks xs (covered nd m) a m).1,
     fun xs nd a m => (checks xs (covered nd m) a m).2⟩
  exact observations (profile := fun i => (f.row i).profile) cert l r fuel ρ plug

-- Executable checks of the allocation and body tables on both sides
-- of drainPending. Keep these separate from the kernel proof.
def Row.allocated (r : Row) (s : Check.St) : Bool := Id.run do
  let some (item,1) := s.genericStructs.get? "lib::Box" | return false
  let .ok (t,_) := (Check.tyAt (checkDepth-1) r.argument).run { s with cur := 1 } | return false
  let some (.def_ id) := s.monoTypes.lookup ("lib::Box",[t]) | return false
  return item.typeParams.length == 1 && t == r.ret && s.monoDone.contains id

def Row.agrees (r : Row) (s : Check.St) : Bool := Id.run do
  let some (f,1) := s.fnDefs.get? r.key | return false
  let some (.fn ps ret) := s.callables.get? r.key | return false
  let expected := replay seed r.writes
  return names f == names r.fn && ps == r.profile.params && ret == r.ret &&
    [1,2,3,4,5,6,7].all (fun i =>
      let sp := (r.key,1,i,i+1)
      let path := (r.key,1,i+100,i+101)
      s.monoTy.get? sp == expected.monoTy.get? sp &&
      s.monoWant.get? sp == expected.monoWant.get? sp &&
      s.monoRes.get? path == expected.monoRes.get? path) &&
    (translate s r.key 1000).isOk

def Family.check (f : Family) : Bool :=
  (orders ++ [[true,false,true],[false,true,false]]).all fun xs => Id.run do
    let .ok queued := f.batch.queue xs | return false
    let .ok s := Batch.finish queued | return false
    return s.pending.isEmpty && s.monoClash.isEmpty && s.resClash.isEmpty &&
      s.wantAt.isEmpty && xs.all fun a => (f.row a).allocated queued && (f.row a).agrees s

#guard Family.numbers.check
#guard Family.layouts.check
#guard Family.sequences.check
#guard Family.sets.check

end Independence.Cases
