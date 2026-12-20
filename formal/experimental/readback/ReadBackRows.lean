import ReadBackIR
import RustSearchRows
import SemSystem

namespace F0029.RustSearch.ReadBack
open SpockIR

def raw : Answer → List Val
  | .closure xs | .invariant _ xs => xs

/-- The atom position and the nominal record tag are still present here.
    Require a total table in declaration order, including unused keys. -/
def table (l : Layout) (n : Nominal) (x : Val) : Option SourceSem.Val := do
  let .map entries := x | none
  guard (entries.length == l.labels.length)
  let cells ← entries.zipIdx.mapM fun ((k,v),i) => do
    let .atom d j := k | none
    guard (d == n.keyId && j == i)
    let .struct h [.int z] := v | none
    guard (h == n.handlerId && SourceSem.inRange z)
    return SourceSem.Val.record l.handler [l.payload] (.cons (.int z) .nil)
  return .map (.ofList ((List.range l.labels.length).map (.atom l.key ·))) (.ofList cells)

def row (p : Packet) (l : Layout) (n : Nominal) (x : Val) : Option SourceSem.Val := do
  let .struct s fields := x | none
  let decl := l.frame.state
  guard (s == p.program.state && fields.length == decl.fields.length && l.field < fields.length)
  let vs ← fields.zipIdx.mapM fun (v,i) => do
    if i == l.field then table l n v else
    let .int z := v | none
    guard (SourceSem.inRange z)
    return SourceSem.Val.int z
  return .record decl.name.text (decl.fields.map (·.name.text)) (.ofList vs)

def readRows (p : Packet) (l : Layout) (n : Nominal) :
    List Val → Option (List SourceSem.Val)
  | [] => some []
  | x :: xs => do return (← row p l n x) :: (← readRows p l n xs)

/-- This bounded route requires a single initial state at position zero
    in both the cover and the chronological trace. No second exploration. -/
structure Admission (p : Packet) where
  layout : Layout
  tags : Nominal
  selected : source p.graph p.id.model = some layout
  typed : nominal layout p.program = some tags
  operations : calls p layout tags = some ()
  first : Val
  rest : List Val
  initial : SourceSem.Val
  more : List SourceSem.Val
  answer : raw p.answer = first :: rest
  mapped : readRows p layout tags (raw p.answer) = some (initial :: more)
  ir : SpockIR.Ctx
  loadedIR : SpockIR.Ctx.load p.program = .ok ir
  startsIR : ir.initStates = .ok [first]
  ctx : SourceSem.Ctx
  loaded : SourceSem.load p.graph p.id.model = .ready ctx [initial]

def admit (p : Packet) : Option (Admission p) :=
  match hs : source p.graph p.id.model with
  | none => none
  | some l =>
  match ht : nominal l p.program with
  | none => none
  | some n =>
  match ho : calls p l n with
  | none => none
  | some () =>
  match ha : raw p.answer with
  | [] => none
  | first :: rest =>
  match hm : readRows p l n (raw p.answer) with
  | none | some [] => none
  | some (initial :: more) =>
  match hi : SpockIR.Ctx.load p.program with
  | .error _ => none
  | .ok ir =>
  match hu : ir.initStates with
  | .ok [v] =>
    if hv : v = first then
      match hl : SourceSem.load p.graph p.id.model with
      | .ready ctx [w] =>
        if hw : w = initial then
          some ⟨l,n,hs,ht,ho,first,rest,initial,more,ha,hm,ir,hi,
            by rw [hu,hv],ctx,by rw [hl,hw]⟩
        else none
      | _ => none
    else none
  | _ => none

/-- Positional alignment for every occurrence, including repeats. The
    erased image is derived only after the nominal checks have passed. -/
inductive Aligned {p : Packet} (a : Admission p) :
    List Val → List TypedTLA.Val → List SourceSem.Val → Prop where
  | nil : Aligned a [] [] []
  | cons {x xs cs y ys} : row p a.layout a.tags x = some y → Aligned a xs cs ys →
      Aligned a (x :: xs) (Pipeline.Lowering.bk p.program x :: cs) (y :: ys)

theorem Admission.aligned {p : Packet} (a : Admission p) :
    Aligned a (raw p.answer) (coreRows p.program (raw p.answer)) (a.initial :: a.more) := by
  suffices ∀ xs ys, readRows p a.layout a.tags xs = some ys →
      Aligned a xs (coreRows p.program xs) ys from this _ _ a.mapped
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases Option.some.inj h
    exact .nil
  | cons x xs ih =>
    intro ys h
    rw [readRows] at h
    obtain ⟨y,hy,he⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,hz,eq⟩ := Option.bind_eq_some_iff.mp he
    cases Option.some.inj eq
    exact .cons hy (ih _ hz)

end F0029.RustSearch.ReadBack
