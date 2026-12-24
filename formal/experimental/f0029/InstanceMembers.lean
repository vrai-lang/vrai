import InstanceRecord
import InstanceArithmetic
import FamilyQuant

/- Derive ordinary actions and predicates from the declaration list.
Explicit premises check the selected nominal IDs, dispatch, variable
scope and exact field types, including in unused declarations. -/
namespace F0029.Instance.Run
open _root_.Surface Family.Decl Family.Decl.Replay
open Pipeline.Surface.Tr.Fragment (Header headerKey)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem instanceMember {h : Header}
    (ordinary : Check.lawCopy h.1 h.2 = false) (impl : h.1.isSome = true)
    (self : h.2.selfParam.isSome = true) :
    Member (entry h) state.state (headerKey h) idx :=
  memberAt types start rfl rfl rfl rfl ordinary impl self

def fieldType (x : Ident) :=
  ((columns.find? (·.name == x.text)).map Check.Field.ty).getD .bool

def sourceType : Expr → Check.Ty
  | .mk (.index (.mk (.field _ x) _) _) _ => element (fieldType x)
  | .mk (.field _ x) _ => fieldType x
  | _ => .bool

def tagComparison {s k env d a b sp w op}
    (root : Root s) (free : direct a = true) (tag : tagExpr b = true)
    (kind : (op == BinaryOp.eq || op == .ne) = true)
    (lhs : Eval s k env (d+3) a none (.def_ (indexOf (sourceType a))))
    (rhs : Raw s k env d b (some (.def_ (indexOf (sourceType a)))) (.def_ (indexOf (sourceType a)))) :
    Raw s k env (d+6) (.mk (.binary op a b) sp) w .bool :=
  Replay.equal root free tag (by cases op <;> first | exact .inl rfl | exact .inr rfl | contradiction) lhs rhs

def tableLength {s : Check.St} {k env d e sp w} {m : Ident}
    (static : s.staticOnly = false) (name : m.text = "len")
    (base : Eval s k env (d+1) e none (.map (.def_ carrier) (element (sourceType e)))) :
    Raw s k env (d+2) (.mk (.method e m []) sp) w .int :=
  Numeric.length static name base

-- A bare path may denote a constructor. Test the local lookup before
-- choosing the binder rule so that constructor resolution still runs.
def localArg {s k d t p sp} {x : Ident} {env : Env} (r : Root s)
    (present : (env.findSome? (fun scope => scope.lookup x.text)).isSome = true)
    (bound : (env.findSome? (fun scope => scope.lookup x.text)).get present = (t,Check.Opaque.none)) :
    Eval s k env (d+4) (localExpr x p sp) (some t) t :=
  localValue r ((Option.some_get present).symm.trans (congrArg some bound)) (.inr rfl)

def asInteger {s k env d e t}
    (eq : t = Check.Ty.int)
    (v : Raw s k env d e (some .int) .int) :
    Raw s k env d e (some t) t := by rw [eq]; exact v

def actionPart {hs} {h : Header}
    (act : h.2.kind = .action) (m : Member (entry h) state.state (headerKey h) idx)
    (proof : Member (entry h) state.state (headerKey h) idx →
      Derivation (entry h) (headerKey h) (context plan.names idx h).scopes
        (Check.stepBlockAt checkDepth h.2.body (.def_ idx)))
    (tail : Part hs) : Part (h::hs) :=
  SegmentAction act (proof m) tail

def predicatePart {hs} {h : Header}
    (fn : h.2.kind = .fn) (m : Member (entry h) state.state (headerKey h) idx)
    (proof : Member (entry h) state.state (headerKey h) idx →
      Replay.Evidence (headerKey h) (Returns (entry h)
        (context plan.names idx h).scopes (Check.blockAt checkDepth h.2.body (some .bool)) {ty := .bool}))
    (tail : Part hs) : Part (h::hs) :=
  SegmentFn fn (proof m) tail

attribute [local irreducible] Check.blockAt Check.stepAt Check.stepBlockAt Check.exprAt Check.exprBodyAt

local macro "bodyRules" : tactic => `(tactic| (
  intro m
  have r := m.toRoot
  repeat' first
    | refine truth ?_
    | refine allOne bodyScope r bodyAtoms (by kernel_rfl) ?_
    | refine bodyStep ?_
    | refine guarded ?_ ?_
    | refine stateStep (Replay.record r (.inr rfl) (selfLiteral m bodyScope bodyState (by kernel_rfl) ?_ ?_))
    | refine spread ?_
    | refine Numeric.assignInteger r (by kernel_rfl) (by kernel_rfl) ?_
    | refine assign (by kernel_rfl) (by kernel_rfl) (Replay.record r (.inr rfl) ?_) ?_
    | exact noFields
    | refine asTable (by kernel_rfl) (Replay.update m.dynamic (by kernel_rfl) ?_ ?_ ?_)
    | exact receiver r m.hasSelf m.selfTy (.inr rfl)
    | exact receiver r m.hasSelf m.selfTy (.inl rfl)
    | exact localArg r (by decide +kernel) (by kernel_rfl)
    | refine Replay.record r (.inr rfl) ?_
    | refine Replay.record r (.inl rfl) ?_
    | refine Numeric.implies ?_ ?_
    | refine asInteger (by kernel_rfl) (Numeric.increment r (by kernel_rfl) ?_)
    | refine Numeric.equalsMethod r (by kernel_rfl) ?_ ?_
    | refine tableLength m.dynamic (by kernel_rfl) ?_
    | refine tagComparison r (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) ?_ ?_
    | refine Replay.index (a := .def_ carrier) ?_ ?_
    | refine selectField bodyState m.plain (by kernel_rfl) ?_
    | exact asTag (by kernel_rfl) (nullary r (by kernel_rfl) (by kernel_rfl)
        (by kernel_rfl) (by kernel_rfl) (by kernel_rfl))
))

local macro "deriveParts" : tactic => `(tactic| (
  repeat' first
    | exact Segment.empty
    | refine predicatePart (by rfl) (instanceMember (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)) ?_ ?_
      · bodyRules
    | refine actionPart (by rfl) (instanceMember (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)) ?_ ?_
      · bodyRules
))

def prior := (methods.takeWhile (fun h => headerKey h != key header.next)).tail
def later := (methods.dropWhile (fun h => headerKey h != key header.next)).tail

def beforeStep : Part prior := by deriveParts
def afterStep : Part later := by deriveParts

run_cmd Induction.audit ``beforeStep
run_cmd Induction.audit ``afterStep
end F0029.Instance.Run
