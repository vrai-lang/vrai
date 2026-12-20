import ReadBackIRControls
import ReadBackBoundary

namespace F0029.RustSearch.ReadBack.Tests
open SpockIR

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

inductive Change where
  | drop | cross | direct | indirect | forged | guardRead | fromLast | fromWrite

/-- Keep every ordinary destination and both local-use type annotations.
    In the direct case replace just the value of the existing first write. -/
def editTail (how : Change) (s : Step) : Step :=
  match s with
  | .let_ k v a => .let_ k v (editTail how a)
  | .bind k op args a => .bind k op args (editTail how a)
  | .yield (.mk (.update base updates) t) =>
    let handle := updates.findSome? fun
      | ([.field _,.index _],.mk h _) => some h
      | _ => none
    .yield (.mk (.update base (updates.flatMap fun u => match how,u with
      | .drop, ([.field _,.index _],_) => []
      | .cross, ([.field i,.index (.mk _ kt)],v) =>
        [([.field i,.index (.mk (.atom 0 1) kt)],v)]
      | .direct, ([.field 0],.mk x it) => [([.field 0],.mk (handle.getD x) it)]
      | _, _ => [u])) t)
  | x => x

def edit (how : Change) (s : Step) : Step :=
  match s with
  | .ite (.mk (.binary op (.mk left it) right) bt)
      (.let_ v init k@(.bind _ _ [.mk cell ht,_] _)) b =>
    match how with
    | .indirect => .ite (.mk (.binary op (.mk left it) right) bt) (.let_ v (.mk cell ht) k) b
    | .forged => .ite (.mk (.binary op (.mk left it) right) bt) (.let_ v (.mk cell it) k) b
    | .guardRead => .ite (.mk (.binary op (.mk cell it) right) bt) (.let_ v init k) b
    | _ => .ite (.mk (.binary op (.mk left it) right) bt) (.let_ v init (editTail how k)) b
  | x => x

def damaged (p : Packet) (how : Change) : Packet :=
  let pr := p.program
  let handler := if p.id.model == "tail" then "Tail" else "Zero"
  {p with program := {pr with actions := pr.actions.map fun a =>
    let body := match how, a.body with
      | .fromLast, .yield (.mk (.tuple [h,.mk _ it]) t) =>
        if a.name == handler ++ "::last" then .yield (.mk (.tuple [h,.mk (.local_ 0) it]) t)
        else a.body
      | .fromWrite, .yield (.mk (.struct i [.mk _ it]) t) =>
        if a.name == handler ++ "::append" then .yield (.mk (.struct i [.mk (.local_ 0) it]) t)
        else a.body
      | _, s => if a.name == "State::write_read" then edit how s else s
    {a with body}}}

def destinations : Step → List Nat
  | .ite _ a _ | .let_ _ _ a | .bind _ _ _ a => destinations a
  | .yield (.mk (.update _ updates) _) =>
    updates.filterMap fun | (.field i :: _,_) => some i | _ => none
  | _ => []

def isolated (p : Packet) (c : Change) : Bool :=
  let target := damaged p c
  target.program.actions.toList.flatMap (destinations ·.body) == [0,1,2,3] &&
    (dispatch target).isNone

def escapes := [Change.direct, .indirect, .forged, .guardRead, .fromLast, .fromWrite]

theorem committed_once :
    [tail,zero].all (fun p => (dispatch (damaged p .drop)).isNone &&
      isolated p .cross && escapes.all (isolated p)) = true := by decide +kernel

end F0029.RustSearch.ReadBack.Tests
