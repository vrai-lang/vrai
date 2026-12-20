import FamilyCtor

/- Membership in a set of two constructors without a type hint. The first
constructor must be unambiguous in the actual registration table. -/

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

namespace Replay

abbrev Registration := String × Nat × Nat
abbrev Constructors := Std.HashMap String (List (Nat × Nat))

def inventory (ns : Names) : Item → List Registration
  | .type t => match t.def_, ns.lookup t.name.text with
    | .variant cs, some id =>
      (cs.zip (List.range cs.length)).map (fun p => (p.1.name.text,id,p.2))
    | _,_ => []
  | _ => []

def insertTag (m : Constructors) (e : Registration) :=
  m.insert e.1 (m.getD e.1 [] ++ [e.2])

def addTag (key : String) (before : Option (List (Nat × Nat))) (e : Registration) :=
  if e.1 == key then some (before.getD [] ++ [e.2]) else before

theorem lookupTag (key : String) (es : List Registration) (m : Constructors) :
    (es.foldl insertTag m).get? key = es.foldl (addTag key) (m.get? key) := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih,List.foldl_cons]
    congr 1
    by_cases eq : e.1 = key
    · simp [insertTag,addTag,eq,Std.HashMap.getD_eq_getD_getElem?]
    · simp [insertTag,addTag,Std.HashMap.getElem?_insert,eq]

theorem constructorHit {s : St} {es : List Registration} {x : String} {id i}
    (table : s.ctors = es.foldl insertTag ({} : Constructors))
    (hit : es.foldl (addTag x) none = some [(id,i)]) :
    s.ctors.get? x = some [(id,i)] := by
  rw [table,lookupTag]
  simpa using hit

run_cmd Induction.audit ``constructorHit

theorem inferTag {s env l id i} (r : Root s) (x : Ident) (p : Span) (d : Nat)
    (plain : (x.text == "None" || x.text == "Some") = false)
    (idx : s.ctors.get? x.text = some [(id,i)]) :
    (resolveCtorAt (d+1) ⟨[x],p⟩ none).run (atEnv s env l) =
      .ok (some (.def_ id,i),atEnv s env l) := by
  rw [resolveCtorAt.eq_def]
  dsimp only
  rw [StateT.run_bind,onePath r,ok_bind]
  dsimp only
  rw [StateT.run_bind,StateT.run_get,pure_bind]
  dsimp only
  rw [plain,ite_eq_right (by decide : ¬ false = true),StateT.run_bind,StateT.run_get,pure_bind,
    show (atEnv s env l).units[0]!.pre = "" from r.root,String.empty_append,
    show (atEnv s env l).ctors.get? x.text = _ from idx]
  rfl

def knownTag {s k id name cs i d p sp} {x : Ident} {env : Env} (r : Root s)
    (ctx : ctxIsModelConst s.body.ctx = false) (empty : s.consts = {})
    (h : s.types[id]? = some ⟨name,.variant cs⟩)
    (plain : (x.text == "None" || x.text == "Some") = false)
    (idx : s.ctors.get? x.text = some [(id,i)]) (bare : cs[i]!.fields = [])
    (free : env.findSome? (fun scope => scope.lookup x.text) = none) :
    Raw s k env (d+2) (localExpr x p sp) none (.def_ id) :=
  resolvedTag r ctx empty h (fun _ => inferTag r x p d plain idx) bare free

def independent (s : St) (e : Expr) (d : Nat := checkDepth) :=
  ∀ env l, (needsContextAt d e).run (atEnv s env l) = .ok (false,atEnv s env l)

theorem standalone {s id i d} {x : Ident} {p sp} (r : Root s)
    (plain : (x.text == "None") = false)
    (idx : s.ctors.get? x.text = some [(id,i)]) :
    independent s (localExpr x p sp) (d+1) := by
  intro env l
  have has : s.ctors.contains x.text = true := by
    rw [Std.HashMap.contains_eq_isSome_getElem?]
    change (s.ctors.get? _).isSome = _
    rw [idx]; rfl
  rw [needsContextAt]
  simp [localExpr,Expr.k,pathText,plain,usedCtorPath,usedCtor,Check.lookup,StateT.run_bind,
    atEnv,putLog,r.cur,r.root,has]
  rfl

theorem independentSet {s a} (h : independent s a 99999) (b : Expr) (sp : Span) :
    independent s (.mk (.set [a,b]) sp) := by
  intro env l
  rw [show checkDepth = 99999 + 1 by rfl,needsContextAt]
  dsimp only [Expr.k]
  have first := h env l
  rw [List.allM_cons]
  erw [StateT.run_bind,first]
  rfl

def twoTags {s k env d a b sp id}
    (free : independent s a)
    (first : Eval s k env d a none (.def_ id))
    (second : Eval s k env d b (some (.def_ id)) (.def_ id)) :
    Raw s k env (d+1) (.mk (.set [a,b]) sp) none (.set (.def_ id)) :=
  first.pair second fun l _ u x y => by
    unfold Returns at *
    have both : (sameTypeAt (d+1) [a,b] none).run (atEnv s env l) =
        .ok (([{ty := .def_ id},{ty := .def_ id}],.def_ id),atEnv s env u) := by
      rw [sameTypeAt.eq_def]
      dsimp only
      rw [show List.range [a,b].length = [0,1] by rfl]
      have h : (needsContext a).run (atEnv s env l) = .ok (false,atEnv s env l) := free env l
      rw [ite_eq_left (show (none : Option Ty).isNone = true from rfl)]
      simp only [List.findM?,StateT.run_bind,List.getElem!_cons_zero,h,ok_bind,
        StateT.run_pure,pure_bind,Bool.not_false,x]
      simp only [List.forIn_cons,StateT.run_bind,StateT.run_pure,pure_bind,beq_self_eq_true,
        show (0 == (1 : Nat)) = false from rfl,Bool.false_eq_true,↓reduceIte]
      rw [show [a,b][1]! = b by rfl,siblingTy.eq_def]
      erw [y]
      rw [ok_bind,pure_bind]
      dsimp only
      rw [List.forIn_nil,StateT.run_pure,pure_bind]
      dsimp only
      simp [joinSiblings,coerce,needsCoerce.eq_def]
      rfl
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k]
    erw [StateT.run_bind,both]
    rfl

def inTags {s k env d a b c sp w id q}
    (notLiteral : untypedLiteral b = false) (free : independent s b 99999)
    (rhs : Eval s k env d (.mk (.set [b,c]) q) none (.set (.def_ id)))
    (lhs : Eval s k env d a (some (.def_ id)) (.def_ id)) :
    Raw s k env (d+1) (.mk (.binary .in_ a (.mk (.set [b,c]) q)) sp) w .bool :=
  rhs.pair lhs fun l _ _ y x => by
    unfold Returns at *
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k,Expr.sp]
    rw [binaryAt.eq_def]
    dsimp only
    have ctx : (needsContext (.mk (.set [b,c]) q)).run (atEnv s env l) =
        .ok (false,atEnv s env l) := independentSet free c q env l
    simp [literalSet,notLiteral,StateT.run_bind,ctx,ok_bind,y,probeTy,x]
    rfl

run_cmd Induction.audit ``twoTags
run_cmd Induction.audit ``inTags

end Replay
end F0029.Family.Decl
