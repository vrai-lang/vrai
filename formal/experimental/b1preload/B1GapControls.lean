import B1GapBodies
import B1PreControls

namespace B1.V1.PreLoad.Tests
open Surface F0029 SetupProof.Controls Receiver
open SourceSem (recordGap)

def deep : Nat → Expr
  | 0 => field (idAt "live") default default
  | n+1 => .mk (.unary .not (deep n)) default

def ignored (e : Expr) : FnItem :=
  ⟨false,.fn,idAt "ignored",some ⟨.move,default⟩,[],ty "Bool",.mk [] e default,default,[]⟩

def helper : FnItem :=
  ⟨false,.fn,idAt "spare",none,[],ty "Bool",
    .mk [] (.mk (.bool true) default) default,default,[]⟩

-- The helper appears after the impl. Neither is referenced from the model.
def withUnused (e : Expr) : Graph :=
  let g := mixed 2
  {g with files := g.files.map fun file => {file with ast :=
    ⟨(file.ast.items.map fun
      | .impl i => .impl {i with items := i.items ++ [ignored e]}
      | x => x) ++ [.fn helper]⟩}}

def good := withUnused (deep 126)

-- Take the header and the classifier only, without even reading a frame.
private theorem prior (g : Graph) (c : _root_.Scope.Invocation) {q h} (hdr : header g c = some h)
    (classified : classify g c = some q) :
    (bodies h.items).findSome? (recordGap h.state 256) = none := by
  obtain ⟨⟨_,s⟩,room⟩ := classify_iff.mp classified
  cases Option.some.inj (s.original.symm.trans hdr)
  exact scan s room

-- This graph exercises both pours, including their spreads.
theorem pours :
    (bodies jugs.h.items).findSome? (recordGap jugs.h.state 256) = none :=
  prior Pour.graph Pour.call (q := jugs.q) (by rfl') (by rfl')

def hd := (header good invocation).get (by decide +kernel)
def cand := (classify good invocation).get (by decide +kernel)

theorem unused :
    (bodies hd.items).drop 3 = [wrap (ignored (deep 126)),wrap helper] ∧
    (bodies hd.items).findSome? (recordGap hd.state 256) = none :=
  ⟨by rfl',prior good invocation (q := cand) (Option.some_get _).symm (Option.some_get _).symm⟩

-- The field receiver costs one additional level and the wrapper another.
theorem depth :
    recordGap hd.state 127 (deep 126) = some .fuel ∧
    recordGap hd.state 128 (deep 126) = none ∧
    recordGap hd.state 128 (wrap (ignored (deep 126))) = some .fuel ∧
    recordGap hd.state 129 (wrap (ignored (deep 126))) = none :=
  by decide +kernel

def spareCall := Expr.mk (.call (.mk (.path ⟨[idAt "spare"],default⟩) default) []) default

theorem designator :
    recordGap hd.state 1 spareCall = some .fuel ∧ recordGap hd.state 2 spareCall = none :=
  ⟨rfl,scalarScan (t := [("spare",leaf)]) (flat := true) (m := 1)
    (z := callSize leaf []) (by rfl') (by decide)⟩

def bad := withUnused (.mk (.struct ⟨[idAt "State"],default⟩ []
  [(idAt "x",some (int 1)),(idAt "y",some (int 4)),(idAt "count",some (int 99)),
    (idAt "live",some (.mk (.bool true) default)),(idAt "x",some (int 2))] none) ⟨201,209⟩)

theorem duplicate :
    SourceSem.readFrame bad invocation.model =
      .gap (.construct "field given twice" ⟨201,209⟩) ∧ classify bad invocation = none :=
  ⟨by rfl',by rfl'⟩

#print axioms pours
#print axioms unused
#print axioms depth
#print axioms designator
#print axioms duplicate
end B1.V1.PreLoad.Tests
