import TupleProof

namespace TupleProof.FiniteMap
open SourceSem Surface

-- One total map, flattened in binder order. The columns are constructor
-- ordinals. Keys are never read as offsets without checking their tag.
structure Shape where
  owner : String
  field : String
  domain : String
  labels : List String
  variant : String
  cases : List String

def keysFrom (d : String) (base : Nat) : Nat → List Val
  | 0 => []
  | n+1 => .atom d base :: keysFrom d (base+1) n

def Shape.keys (s : Shape) := keysFrom s.domain 0 s.labels.length
def Shape.cell (s : Shape) (z : Int) := Val.ctor s.variant z.toNat .nil
def Shape.row (s : Shape) (xs : Row) :=
  Val.record s.owner [s.field] (.ofList [.map (.ofList s.keys) (.ofList (xs.map s.cell))])

def Shape.valid (s : Shape) (xs : Row) :=
  xs.length = s.labels.length ∧ ∀ z ∈ xs, 0 ≤ z ∧ z < (s.cases.length : Int)

def schema (c : Ctx) : Option Shape := do
  let [f] := c.frame.state.fields | none
  let .mk (.path ⟨[m],_⟩ [k,v]) _ := f.ty | none
  guard (m.text == "Map")
  let d ← typeName? k
  let t ← typeName? v
  let labels ← domainMembers c.frame d
  let [(_,cs)] := c.frame.variants.filter (·.1 == t) | none
  guard (!cs.isEmpty && cs.length ≤ 32 && cs.eraseDups == cs)
  let s := Shape.mk c.frame.state.name.text f.name.text d labels t cs
  let .ok ks := typeDomain c k | none
  let .ok vs := typeDomain c v | none
  guard (ks = s.keys ∧ vs = (List.range cs.length).map (Val.ctor t · .nil))
  return s

def Shape.encode (s : Shape) (v : Val) : Option Row := do
  let .record _ _ (.cons (.map _ vs) .nil) := v | none
  let xs ← vs.toList.mapM fun
    | .ctor _ i .nil => if i < s.cases.length then some (Int.ofNat i) else none
    | _ => none
  guard (xs.length = s.labels.length ∧ s.row xs = v)
  return xs

def Shape.validRows (s : Shape) (rows : List Row) :=
  rows.all fun xs => xs.length == s.labels.length &&
    xs.all fun z => decide (0 ≤ z ∧ z < (s.cases.length : Int))

def initial (c : Ctx) (starts : List Val) : Option (Shape × List Row) := do
  let s ← schema c
  guard (!starts.isEmpty && starts.length ≤ maxStarts)
  let rows ← starts.mapM s.encode
  guard (s.validRows rows ∧ rows.map s.row = starts)
  return (s,rows)

theorem initial_sound {c starts s rows} (hit : initial c starts = some (s,rows)) :
    starts = rows.map s.row ∧ ∀ xs ∈ rows, s.valid xs := by
  simp [initial,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,_,_,⟨ok,back⟩,rfl,rfl⟩ := hit
  exact ⟨back.symm,by simpa [Shape.validRows,Shape.valid] using ok⟩

def Shape.index (s : Shape) : Val → Option Nat
  | .atom d i => if d == s.domain && i < s.labels.length then some i else none
  | _ => none

def Shape.get (s : Shape) (xs : Row) (key : Val) : Option Val := do
  let i ← s.index key
  return s.cell (← xs[i]?)

def Shape.put (s : Shape) (xs : Row) (key value : Val) : Option Row := do
  let i ← s.index key
  let .ctor t j .nil := value | none
  guard (t == s.variant && j < s.cases.length && xs.length == s.labels.length)
  return xs.set i (Int.ofNat j)

-- Both equations hold for arbitrary column values, without splitting on
-- any constructor. Source replacement keeps every other column intact.
theorem columns (d : String) (cell : Int → Val) (z : Int) (xs : Row)
    (base i : Nat) (hi : i < xs.length) :
    lookup (.atom d (base+i)) (keysFrom d base xs.length) (xs.map cell) =
      xs[i]?.map cell ∧
    replace (.atom d (base+i)) (cell z) (keysFrom d base xs.length) (xs.map cell) =
      some ((xs.set i z).map cell) := by
  induction xs generalizing base i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [keysFrom,lookup,replace]
    | succ i =>
      have h := ih (base+1) i (by simpa using hi)
      simp [keysFrom,lookup,replace,show base+i.succ = base+1+i by omega,
        show base+1+i ≠ base by omega,h.1,h.2]

theorem get_put (s : Shape) (xs : Row) (len : xs.length = s.labels.length)
    (i j : Nat) (hi : i < s.labels.length) (hj : j < s.cases.length) :
    let k := Val.atom s.domain i
    let v := Val.ctor s.variant j .nil
    s.get xs k = lookup k s.keys (xs.map s.cell) ∧
    s.put xs k v = some (xs.set i (Int.ofNat j)) ∧
    replace k v s.keys (xs.map s.cell) = some ((xs.set i (Int.ofNat j)).map s.cell) := by
  have h := columns s.domain s.cell (Int.ofNat j) xs 0 i (by omega)
  rw [Nat.zero_add,len] at h
  refine ⟨?_,?_,h.2⟩
  · simp [Shape.get,Shape.index,hi,Shape.keys,h.1]
    cases xs[i]? <;> rfl
  · simp [Shape.put,Shape.index,hi,hj,len]
    rfl

theorem preserve (s : Shape) (xs : Row) (h : s.valid xs) (i j : Nat)
    (hj : j < s.cases.length) : s.valid (xs.set i (Int.ofNat j)) := by
  refine ⟨by simp [h.1],?_⟩
  intro z hz
  rcases List.mem_or_eq_of_mem_set hz with old | eq
  · exact h.2 z old
  · subst z
    simp only [Int.ofNat_eq_natCast]
    omega

-- Extract one parameterized, equality-guarded store. As in tuple_bridge,
-- the parser proposes an operation. The open equations below check it.
structure Store where
  before : Nat
  after : Nat

def constructorIndex (s : Shape) (c : Ctx) (e : Expr) : Option Nat := do
  let .ok (.ctor t i .nil) := eval budget c ⟨[],none,[]⟩ e | none
  guard (t == s.variant && i < s.cases.length)
  return i

def store (s : Shape) (c : Ctx) (f : FnItem) : Option Store := do
  let [.mk p ty _] := f.params | none
  guard (typeName? ty == some s.domain)
  let .mk [.require (.mk (.binary .eq (.mk (.index r k) _) a) _) _]
      (.mk (.struct _ [] [(field,some (.mk (.method r' m [key,b]) _))] _) _) _ := f.body | none
  for recv in [r,r'] do
    let .mk (.field (.mk .selfValue _) n) _ := recv | none
    guard (n.text == s.field)
  for arg in [k,argValue key] do
    let .mk (.path ⟨[x],_⟩) _ := arg | none
    guard (x.text == p.text)
  guard (field.text == s.field && m.text == "update")
  return ⟨← constructorIndex s c a, ← constructorIndex s c (argValue b)⟩

def Store.writes (op : Store) (s : Shape) (i : Nat) : List Write :=
  (List.range s.labels.length).map fun j =>
    if j == i then .put (Int.ofNat op.after) else .copy j

def Store.result (op : Store) (s : Shape) (i : Nat) (xs : Row) : Row :=
  (op.writes s i).map (Write.value xs)

-- Use the loaded method body, including argument binding and record assembly.
-- Compare the guard and the store independently, even on disabled branches.
def sourceParts (c : Ctx) (f : FnItem) (v k : Val) : Res (Val × Val) := do
  let env ← bindParams c ⟨[],some v,[]⟩ f.params [k]
  let .mk [.require g _] tail _ := f.body | .fault
  return (← eval budget c env g, ← eval budget c env tail)

def Shape.table (s : Shape) (xs : Row) :=
  Val.map (.ofList s.keys) (.ofList (xs.map s.cell))

def Shape.ty (s : Shape) := VTy.map (.atoms s.domain) (.variant s.variant)

-- Preserve the evaluator's validation of old cells during record assembly.
def finish (s : Shape) (c : Ctx) (xs : Row) (guardValue : Val) : Res (Val × Val) := do
  let record ← (do
    let vs ← (do
      let v ← narrowV c s.ty (s.table xs)
      let rest ← Res.ok ([] : List Val)
      pure (v :: rest))
    pure (Val.record s.owner [s.field] (.ofList vs)))
  return (guardValue,record)

def Shape.checked (s : Shape) (c : Ctx) :=
  (List.range s.cases.length).all fun i =>
    decide (checkValue c .nat 15 (.variant s.variant) (.ctor s.variant i .nil) = .ok true)

private theorem roundtrip (vs : List Val) : (Vals.ofList vs).toList = vs := by
  induction vs <;> simp_all [Vals.toList,Vals.ofList]

private theorem keyCheck (c : Ctx) (d : String) (n start : Nat) :
    allOk (checkValue c .nat 15 (.atoms d)) (keysFrom d start n) = .ok true := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    have hd : checkValue c .nat 15 (.atoms d) (.atom d start) = .ok true := by simp [checkValue]
    rw [keysFrom,allOk,hd]
    exact ih (start+1)

private theorem cellCheck (s : Shape) (c : Ctx) (ok : s.checked c = true) (xs : Row)
    (h : ∀ z ∈ xs, 0 ≤ z ∧ z < (s.cases.length : Int)) :
    allOk (checkValue c .nat 15 (.variant s.variant)) (xs.map s.cell) = .ok true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have v := of_decide_eq_true ((List.all_eq_true.mp ok) x.toNat (List.mem_range.mpr (by omega)))
    rw [List.map_cons,allOk,Shape.cell,v]
    exact ih (fun z hz => h z (by simp [hz]))

theorem finish_ok (s : Shape) (c : Ctx) (ok : s.checked c = true) (xs : Row)
    (h : s.valid xs) (g : Val) : finish s c xs g = .ok (g,s.row xs) := by
  have good : checkValue c .nat SourceSem.checkDepth s.ty (s.table xs) = .ok true := by
    unfold SourceSem.checkDepth Shape.ty Shape.table
    rw [checkValue,roundtrip,roundtrip,Shape.keys,keyCheck]
    exact cellCheck s c ok xs h.2
  unfold finish narrowV
  rw [good]
  rfl

def Store.bridge (op : Store) (s : Shape) (c : Ctx) (f : FnItem) : Prop :=
  All s.labels.length fun xs => ∀ i ∈ List.range s.labels.length,
    let key := Val.atom s.domain i
    let next := op.result s i xs
    s.put xs key (.ctor s.variant op.after .nil) = some next ∧
    sourceParts c f (s.row xs) key = (do
      let some old := s.get xs key | .fault
      finish s c next (.bool (decide (old = Val.ctor s.variant op.before .nil))))

theorem lookup_total (s : Shape) (xs : Row) (valid : s.valid xs)
    (i : Nat) (hi : i < s.labels.length) :
    lookup (.atom s.domain i) s.keys (xs.map s.cell) = some (s.cell (atI xs i)) := by
  have h := columns s.domain s.cell 0 xs 0 i (by rw [valid.1]; exact hi)
  have lt : i < xs.length := by rw [valid.1]; exact hi
  rw [Nat.zero_add,valid.1] at h
  simp [Shape.keys,h.1,atI,List.getElem?_eq_getElem lt]

theorem Store.sound {op : Store} {s c f} (bridge : op.bridge s c f)
    (ok : s.checked c = true) (bound : op.after < s.cases.length)
    {xs} (valid : s.valid xs) {i} (hi : i < s.labels.length) :
    let next := op.result s i xs
    s.valid next ∧ sourceParts c f (s.row xs) (.atom s.domain i) =
      .ok (.bool (decide (s.cell (atI xs i) = Val.ctor s.variant op.before .nil)),s.row next) := by
  have h := All.use bridge valid.1 i (List.mem_range.mpr hi)
  have law := get_put s xs valid.1 i op.after hi bound
  have out : s.valid (op.result s i xs) := by
    rw [Option.some.inj (h.1.symm.trans law.2.1)]
    exact preserve s xs valid i op.after bound
  refine ⟨out,?_⟩
  rw [h.2,law.1,lookup_total s xs valid i hi]
  exact finish_ok s c ok _ out _

end TupleProof.FiniteMap
