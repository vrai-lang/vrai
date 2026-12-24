import RustSearchPacket
import SemValue

/- The two consumers have different representations. The production and
   F0029 models use F0020's tuple/sum layout. The independent semantics
   keeps the record, field and nominal type names. Never deserialize a
   second cover or trace for either consumer. -/
namespace F0029.RustSearch

def scalar (p : SpockIR.Program) : SpockIR.Val → Option SourceSem.Val
  | .bool b => some (.bool b)
  | .int n => some (.int n)
  | .atom d i => do
    let t ← p.types[d]?
    let .atoms names := t.kind | none
    guard (i < names.length)
    return .atom t.name i
  | .ctor d i [] => do
    let t ← p.types[d]?
    let .variant cs := t.kind | none
    let tag ← cs[i]?
    guard tag.fields.isEmpty
    return .ctor t.name i .nil
  | _ => none

def fieldValue (p : SpockIR.Program) : SpockIR.Val → Option SourceSem.Val
  | .map kvs => do
    let keys ← kvs.mapM (fun kv => scalar p kv.1)
    let vals ← kvs.mapM (fun kv => scalar p kv.2)
    return .map (.ofList keys) (.ofList vals)
  | v => scalar p v

def sourceState (p : SpockIR.Program) (x : SpockIR.Val) : Option SourceSem.Val := do
  let .struct d fs := x | none
  guard (d == p.state)
  let t ← p.types[d]?
  let .struct fields := t.kind | none
  guard (fields.length == fs.length)
  let vs ← fs.mapM (fieldValue p)
  return .record t.name (fields.map (·.name)) (.ofList vs)

def sourceRows (p : SpockIR.Program) : List SpockIR.Val → Option (List SourceSem.Val)
  | [] => some []
  | x :: xs => do return (← sourceState p x) :: (← sourceRows p xs)

def coreRows (p : SpockIR.Program) (xs : List SpockIR.Val) : List TypedTLA.Val :=
  xs.map (Pipeline.Lowering.bk p)

/-- Positional correspondence, including repetitions. Only the source
    representation can refuse a row. No filtering or reordering. -/
inductive SameRows (p : SpockIR.Program) :
    List SpockIR.Val → List TypedTLA.Val → List SourceSem.Val → Prop
  | nil : SameRows p [] [] []
  | cons {x xs cs s ss} : sourceState p x = some s → SameRows p xs cs ss →
      SameRows p (x :: xs) (Pipeline.Lowering.bk p x :: cs) (s :: ss)

theorem sameRows {p : SpockIR.Program} {xs : List SpockIR.Val} {ss : List SourceSem.Val}
    (h : sourceRows p xs = some ss) : SameRows p xs (coreRows p xs) ss := by
  induction xs generalizing ss with
  | nil => simp only [sourceRows, Option.some.injEq] at h; subst ss; exact .nil
  | cons x xs ih =>
    cases hx : sourceState p x with
    | none => simp [sourceRows, hx] at h
    | some s =>
      cases ht : sourceRows p xs with
      | none => simp [sourceRows, hx, ht] at h
      | some rest =>
        have e : s :: rest = ss := by simpa [sourceRows, hx, ht] using h
        subst ss
        exact .cons hx (ih ht)

end F0029.RustSearch
