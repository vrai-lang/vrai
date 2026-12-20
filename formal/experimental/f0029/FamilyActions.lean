import FamilyInit
import FamilyReads
import FamilyCompare
import FamilyPayload
import FamilyQuant
import FamilyInfer

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Family.Decl.Replay
open Pipeline.Surface.Tr.Fragment (Header headerKey)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem member {xs : List Ident} {h : Header}
    (ordinary : Check.lawCopy h.1 h.2 = false) (impl : h.1.isSome = true)
    (self : h.2.selfParam.isSome = true) :
    Member (entry xs h) ownerSchema.state (headerKey h) stateId :=
  memberAt (typedAt xs) (startAt xs) rfl rfl rfl rfl ordinary impl self

def fieldType (x : Ident) :=
  ((stateFields.find? (·.name == x.text)).map Check.Field.ty).getD .bool

def fieldEqInt {s k env d a sp w n p q} {x : Ident} (r : Root s)
    (lhs : Eval s k env (d+3) (.mk (.field a x) q) none (interval (fieldType x))) :
    Raw s k env (d+6) (.mk (.binary .eq (.mk (.field a x) q) (.mk (.int n) p)) sp) w .bool :=
  equalInt r rfl _ _ lhs

def leftId : Expr → Nat
  | .mk (.index (.mk (.field _ x) _) _) _ => typeIndex (valueType (fieldType x))
  | .mk (.field _ x) _ => typeIndex (fieldType x)
  | _ => 0

def equality {s k env d a b sp w op}
    (root : Root s) (free : direct a = true) (tag : tagExpr b = true)
    (kind : (op == BinaryOp.eq || op == .ne) = true)
    (lhs : Eval s k env (d+3) a none (.def_ (leftId a)))
    (rhs : Raw s k env d b (some (.def_ (leftId a))) (.def_ (leftId a))) :
    Raw s k env (d+6) (.mk (.binary op a b) sp) w .bool :=
  Replay.equal root free tag (by cases op <;> first | exact .inl rfl | exact .inr rfl | contradiction) lhs rhs

def membership {s k env d a b sp w q} {x : Ident}
    (right : Eval s k env d (.mk (.field b x) q) none (.set (.def_ (typeIndex (valueType (fieldType x))))))
    (left : Eval s k env d a (some (.def_ (typeIndex (valueType (fieldType x)))))
      (.def_ (typeIndex (valueType (fieldType x))))) :
    Raw s k env (d+1) (.mk (.binary .in_ a (.mk (.field b x) q)) sp) w .bool :=
  memberOf right left

-- Test existence before committing to the local rule. A path can also
-- name a variant. The separate equality checks its type and opacity.
def localArg {s k d t p sp} {x : Ident} {env : Env}
    (r : Root s)
    (present : (env.findSome? (fun scope => scope.lookup x.text)).isSome = true)
    (bound : (env.findSome? (fun scope => scope.lookup x.text)).get present = (t,Check.Opaque.none)) :
    Eval s k env (d+4) (localExpr x p sp) (some t) t :=
  localValue r ((Option.some_get present).symm.trans (congrArg some bound)) (.inr rfl)

def which (id : Nat) (x : Ident) :=
  ((tagsOf id).2.findIdx? (·.name == x.text)).getD 0

def payloadType (id : Nat) (x : Ident) :=
  (((tagsOf id).2[which id x]!.fields.head?).map Check.Field.ty).getD .bool

def namedTag {xs h k id d p sp v env} {x f : Ident}
    (r : Root (entry xs h))
    (variant : (populatedTypes xs).types[id]? =
      some ⟨(tagsOf id).1,.variant (tagsOf id).2⟩)
    (idx : (tagsOf id).2.findIdx? (·.name == x.text) = some (which id x))
    (tag : (tagsOf id).2[which id x]!.fields = [⟨f.text,payloadType id x⟩])
    (own : (x.text == "Self") = false) (miss : schema.names.lookup x.text = none)
    (value : Replay.Evidence k (Returns (entry xs h) env (argument (d+1) f v (payloadType id x))
      {ty := payloadType id x})) :
    Raw (entry xs h) k env (d+2) (stateExpr x p [(f,v)] none sp) (some (.def_ id)) (.def_ id) :=
  payload (name := (tagsOf id).1) r bodyScope (by rw [typesAt]; exact variant) idx tag own miss value

def addPredicate {xs hs} {h : Header}
    (fn : h.2.kind = .fn)
    (m : Member (entry xs h) ownerSchema.state (headerKey h) stateId)
    (proof : Member (entry xs h) ownerSchema.state (headerKey h) stateId →
      Replay.Evidence (headerKey h) (Returns (entry xs h)
        (context schema.names stateId h).scopes (Check.blockAt checkDepth h.2.body (some .bool)) {ty := .bool}))
    (tail : Segment schema.names stateId (declared xs) hs) :
    Segment schema.names stateId (declared xs) (h::hs) :=
  SegmentFn fn (proof m) tail

def addAction {xs hs} {h : Header}
    (act : h.2.kind = .action)
    (m : Member (entry xs h) ownerSchema.state (headerKey h) stateId)
    (proof : Member (entry xs h) ownerSchema.state (headerKey h) stateId →
      Derivation (entry xs h) (headerKey h) (context schema.names stateId h).scopes
        (Check.stepBlockAt checkDepth h.2.body (.def_ stateId)))
    (tail : Segment schema.names stateId (declared xs) hs) :
    Segment schema.names stateId (declared xs) (h::hs) :=
  SegmentAction act (proof m) tail

theorem helperHit {xs h} {m : Ident}
    (sig : signature schema.names stateId methods {header.next with member := m} =
      some (.fn [.def_ stateId] .bool)) :
    (entry xs h).callables.get? (methodName ownerSchema.state m) =
      some (.fn [.def_ stateId] .bool) := by
  have hit := ((tablesAt xs).hit sig).1
  have eq : key {header.next with member := m} = methodName ownerSchema.state m := by kernel_rfl
  rw [eq] at hit
  exact hit

def tagHit (xs : List Ident) (h : Header) (id : Nat) (x : Ident) :=
  (entry xs h).ctors.get? x.text = some [(id,which id x)]

def registeredTags := (rootFile header.labels).ast.items.flatMap (inventory schema.names)

theorem tagLookup {xs h id} {x : Ident}
    (hit : registeredTags.foldl (addTag x.text) none = some [(id,which id x)]) :
    tagHit xs h id x := by
  apply constructorHit _ hit
  unfold entry declared
  rw [Methods.frame]
  kernel_rfl

def listMembership {xs h k env d a c sp w q bp bsp} {x : Ident}
    (r : Root (entry xs h))
    (plain : (x.text == "None") = false)
    (hit : tagHit xs h (leftId a) x)
    (rhs : Eval (entry xs h) k env d (.mk (.set [localExpr x bp bsp,c]) q)
      none (.set (.def_ (leftId a))))
    (lhs : Eval (entry xs h) k env d a (some (.def_ (leftId a))) (.def_ (leftId a))) :
    Raw (entry xs h) k env (d+1) (.mk (.binary .in_ a (.mk (.set [localExpr x bp bsp,c]) q)) sp) w .bool :=
  inTags rfl (standalone (d := 99998) r plain hit) rhs lhs

def pairTags {xs h k env d c q bp bsp id} {x : Ident}
    (r : Root (entry xs h))
    (plain : (x.text == "None" || x.text == "Some") = false)
    (hit : tagHit xs h id x)
    (ctx : Check.ctxIsModelConst (entry xs h).body.ctx = false)
    (variant : (populatedTypes xs).types[id]? =
      some ⟨(tagsOf id).1,.variant (tagsOf id).2⟩)
    (empty : (tagsOf id).2[which id x]!.fields = [])
    (free : List.findSome? (fun scope => List.lookup x.text scope) (env : Env) = none)
    (second : Eval (entry xs h) k env (d+5) c (some (.def_ id)) (.def_ id)) :
    Raw (entry xs h) k env (d+6) (.mk (.set [localExpr x bp bsp,c]) q) none (.set (.def_ id)) :=
  twoTags (standalone (d := 99999) r (Bool.or_eq_false_iff.mp plain).1 hit)
    (Replay.record r (.inl rfl) (knownTag (name := (tagsOf id).1) (cs := (tagsOf id).2)
      r ctx bodyConsts (by rw [typesAt]; exact variant) plain hit empty free)) second

attribute [local irreducible] argument rest Check.blockAt arms Check.stepAt Check.stepBlockAt Check.stepBranchAt
  Check.exprAt Check.exprBodyAt

-- Introduction rules follow the expression at the current goal. The
-- kernel checks each reflected lookup and each premise of the chosen rule.
local macro "deriveBody" : tactic => `(tactic| (
  intro m
  have r := m.toRoot
  repeat' first
    | refine truth ?_
    | refine allOne bodyScope r bodyAtoms (by kernel_rfl) ?_
    | refine allTwo bodyScope r bodyAtoms (by kernel_rfl) (by kernel_rfl) ?_
    | refine bodyStep ?_
    | refine choices ?_
    | refine addArm ?_ ?_
    | exact emptyArms
    | refine blockBranch ?_
    | refine guarded ?_ ?_
    | refine stateStep (Replay.record r (.inr rfl) (selfLiteral m bodyScope bodyState (by kernel_rfl) ?_ ?_))
    | refine spread ?_
    | refine assignInt r (by kernel_rfl) (by dsimp only; kernel_rfl) (by kernel_rfl) ?_
    | refine assign (by kernel_rfl) (by kernel_rfl) (Replay.record r (.inr rfl) ?_) ?_
    | exact noFields
    | refine asSet (by kernel_rfl) (Replay.union ?_ ?_)
    | refine asSet (by kernel_rfl) (Replay.singleton ?_)
    | exact asSet (by kernel_rfl) emptySet
    | refine asMap (by kernel_rfl) (Replay.update m.dynamic (by kernel_rfl) ?_ ?_ ?_)
    | exact receiver r m.hasSelf m.selfTy (.inr rfl)
    | exact receiver r m.hasSelf m.selfTy (.inl rfl)
    | exact localArg r (by decide +kernel) (by kernel_rfl)
    | refine Replay.record r (.inr rfl) ?_
    | refine Replay.record r (.inl rfl) ?_
    | refine logical (.inl rfl) ?_ ?_
    | refine logical (.inr rfl) ?_ ?_
    | refine more ?_ ?_
    | exact stop
    | exact helper m (helperHit (by kernel_rfl))
    | refine listMembership r (by kernel_rfl) (tagLookup (by kernel_rfl)) ?_ ?_
    | refine pairTags r (by kernel_rfl) (tagLookup (by kernel_rfl))
        (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) ?_
    | refine membership ?_ ?_
    | refine negate ?_
    | refine fieldEqInt r ?_
    | refine equality r (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) ?_ ?_
    | refine Replay.index (a := .def_ carrierId) ?_ ?_
    | refine selectField bodyState m.plain (by kernel_rfl) ?_
    | refine asData (by kernel_rfl) (namedTag r (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
        (by kernel_rfl) (by kernel_rfl) ?_)
    | exact shorthand r (by kernel_rfl)
    | exact flag r (by kernel_rfl)
    | exact asData (by kernel_rfl) (bare r (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl))
))

local macro "deriveMembers" : tactic => `(tactic| (
  repeat' first
    | exact Segment.empty
    | refine addPredicate (by rfl) (member (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)) ?_ ?_
      · deriveBody
    | refine addAction (by rfl) (member (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)) ?_ ?_
      · deriveBody
  ))

def predicates (xs : List Ident) : Segment schema.names stateId (declared xs) afterNext := by
  deriveMembers

run_cmd audit ``predicates

def remaining := beforeNext.tail

def otherBodies (xs : List Ident) :
    Segment schema.names stateId (declared xs) remaining := by
  deriveMembers

run_cmd audit ``otherBodies

end F0029.Induction.Run
