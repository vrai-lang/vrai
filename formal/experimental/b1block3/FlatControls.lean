import FlatRoutes

namespace B1.V1.Flat.Controls
open Surface F0029 Strict

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def idOf (x : String) : Ident := ⟨x,default⟩
def ref (x : String) := Raw.path (idOf x) default default
def rhs := branch (ref "b") (ref "x") (ref "y") default default default default
def tail : Expr := .mk (.binary .sub (ref "z") (ref "z")) default
def test := body (idOf "z") default default default default rhs tail
def cost := node [node [price leaf leaf leaf],node [leaf,leaf]]

def formals : Lex.Names :=
  [⟨"b",default,.flag⟩,⟨"x",default,.int⟩,⟨"y",default,.int⟩]

def scope (shadow : Bool) : Lex.Env :=
  ⟨"",[],[],if shadow then ⟨"y",default,.int⟩ :: ⟨"x",default,.int⟩ :: formals
    else formals,false⟩

def expected (shadow : Bool) : Machine.Term :=
  if shadow then .select (raw (ref "b")) (raw (ref "x")) (raw (ref "y")) else raw rhs

-- The only equalities computed here to instantiate root are source
-- formation and size. Both environments see exactly the same syntax.
theorem both (shadow : Bool) {s ρ l} (ctx : SourceSem.Ctx)
    (a : Typed (scope shadow).vars s ρ l)
    (ps : l.scalarNames = if shadow then ["b"] else ["b","x","y"]) (depth δ) :
    Machine.expression l false (names (scope shadow).vars) none rhs = some (expected shadow) ∧
    Evidence (scope shadow).vars .int (expected shadow) ∧
    Related .int (SourceSem.eval SourceSem.budget ctx s rhs) ((expected shadow).evalIn depth δ ρ) ∧
    Result ctx s ρ l (scope shadow).vars (idOf "z") default default default default rhs tail
      .int false (some .int) 256 SourceSem.budget depth δ := by
  have look := paths (ctx := ctx) (g := idOf "b") (x := idOf "x") (y := idOf "y")
    (bg := ⟨"b",default,.flag⟩) (bx := ⟨"x",default,.int⟩) (by' := ⟨"y",default,.int⟩)
    a (by cases shadow <;> rfl) rfl (by cases shadow <;> rfl) (by cases shadow <;> rfl)
    rfl default default default default default default default default default default false depth δ
  rw [ps] at look
  have forms : ∃ uses, Lex.block (Lex.resolve 127) (scope shadow) false test =
      some ⟨.int,uses⟩ := by cases shadow <;> exact ⟨_,rfl⟩
  obtain ⟨uses,lex⟩ := forms
  have scan : block (measure [] 241) false true true test = some cost := rfl
  have run := root (ctx := ctx) (.cond (.path _ _ _) (.path _ _ _) (.path _ _ _))
    (.sub (.path _ _ _) (.path _ _ _)) lex scan (roots := [cost]) (by simp)
    (fields := 2) (ranges := 10) (within_iff.mp rfl) a false (w := some .int) (by decide) depth δ
  refine ⟨?_,?_,?_,run⟩
  · cases shadow <;> exact look.1
  · cases shadow <;> exact look.2.1
  · cases shadow <;> exact look.2.2

def param (x t : String) : Param :=
  .mk (idOf x) (.mk (.path ⟨[idOf t],default⟩ []) default) default

def ps := [param "b" "Bool",param "x" "Int",param "y" "Int"]
def base : Machine.Layout := {atom := "",variants := [],owner := "",outer := none,tags := [],fields := []}
def start := base.scope ps (formalHints formals)
def afterX := push start "x" (Machine.hint start (ref "x"))
def afterY := push afterX "y" (Machine.hint afterX (ref "y"))
def aliases := [localLet (idOf "x") default default default (ref "x"),
                localLet (idOf "y") default default default (ref "y")]

-- Shadow both formals by unannotated aliases. Their Int hints survive
-- while their scalar-formal status disappears.
example : Machine.parameters base ps = some (formalHints formals) ∧
    Machine.localBindings Machine.expression start false (names formals) aliases =
      some (afterY,names (scope true).vars,[("x",raw (ref "x")),("y",raw (ref "y"))]) ∧
    Machine.hint afterY (ref "x") = some .int ∧ Machine.hint afterY (ref "y") = some .int ∧
    Machine.hint afterY rhs = none := by
  refine ⟨by decide +kernel,?_,rfl,rfl,rfl⟩
  have vx : Machine.variableName start "x" = true := by decide +kernel
  have vy : Machine.variableName start "y" = true := by decide +kernel
  have rx : Machine.expression start false (names formals) none (ref "x") = some (raw (ref "x")) := rfl
  have ry : Machine.expression afterX false ("x" :: names formals) none (ref "y") =
      some (raw (ref "y")) := rfl
  simp [Machine.localBindings,aliases,localLet,vx,vy,rx,guard,Machine.distinct,idOf]
  erw [ry]
  rfl

def source (b : Bool) (x y : Int) :=
  ((SourceSem.Env.bind ⟨[],none,[]⟩ "b" (.bool b) (some .bool)).bind
    "x" (.int x) (some .int)).bind "y" (.int y) (some .int)

def machine (ρ : TypedTLA.ValEnv) (b : Bool) (x y : Int) :=
  ((ρ.extend "b" (.bool b)).extend "x" (.int x)).extend "y" (.int y)

def locals (shadow : Bool) (s : SourceSem.Env) (x y : Int) :=
  if shadow then (s.bind "x" (.int x) (some .int)).bind "y" (.int y) (some .int) else s

def values (shadow : Bool) (ρ : TypedTLA.ValEnv) (x y : Int) :=
  if shadow then (ρ.extend "x" (.int x)).extend "y" (.int y) else ρ

def args (b : Bool) (x y : Int) : Values :=
  [(⟨"b",default,.flag⟩,.bool b),(⟨"x",default,.int⟩,.int x),(⟨"y",default,.int⟩,.int y)]

theorem parameters (b : Bool) (x y : Int) :
    Parameters ps [.bool b,.int x,.int y] (args b x y) :=
  .cons rfl rfl (.flag b) (.cons rfl rfl (.int x) (.cons rfl rfl (.int y) .nil))

theorem inputs (ctx : SourceSem.Ctx) (ρ : TypedTLA.ValEnv) (shadow b : Bool) (x y : Int) :
    Typed (scope shadow).vars (locals shadow (source b x y) x y)
      (values shadow (machine ρ b x y) x y) (if shadow then afterY else start) := by
  have h := parameters b x y
  obtain ⟨s,eq,_,ok⟩ := h.typed (by change ["b","x","y"].Nodup; decide) ctx ρ (l := base) rfl rfl
  have formed : SourceSem.bindParams ctx ⟨[],none,[]⟩ ps [.bool b,.int x,.int y] =
      .ok (source b x y) := rfl
  cases SourceSem.Res.ok.inj (formed.symm.trans eq)
  cases shadow
  · exact ok
  · have first := ok.extend (b := ⟨"x",default,.int⟩)
      (bs' := ⟨"x",default,.int⟩ :: formals) rfl (.int x) .int
      (h := Machine.hint start (ref "x")) (.inr rfl)
    exact first.extend (b := ⟨"y",default,.int⟩) (bs' := (scope true).vars) rfl (.int y) .int
      (h := Machine.hint afterX (ref "y")) (.inr rfl)

-- Both routes are inhabited for every value and every ambient caller.
-- The unequal-arm result checks the branch before subtraction erases it.
theorem arbitrary (ctx : SourceSem.Ctx) (ρ : TypedTLA.ValEnv) (shadow b : Bool) (x y : Int)
    (depth δ) :
    let l := if shadow then afterY else start
    let s := locals shadow (source b x y) x y
    let r := values shadow (machine ρ b x y) x y
    Machine.expression l false (names (scope shadow).vars) none rhs = some (expected shadow) ∧
    SourceSem.eval SourceSem.budget ctx s rhs = .ok (.int (if b then x else y)) ∧
    (expected shadow).evalIn depth δ r = .ok (.int (if b then x else y)) ∧
    Result ctx s r l (scope shadow).vars (idOf "z") default default default default rhs tail
      .int false (some .int) 256 SourceSem.budget depth δ ∧
    SourceSem.evalBlock SourceSem.budget ctx s test = .ok (.int 0) := by
  have a := inputs ctx ρ shadow b x y
  obtain ⟨hit,_,agree,whole⟩ := both shadow ctx a (by cases shadow <;> rfl) depth δ
  dsimp only
  have result : SourceSem.eval SourceSem.budget ctx (locals shadow (source b x y) x y) rhs =
      .ok (.int (if b then x else y)) := by cases shadow <;> cases b <;> rfl
  rw [result] at agree
  refine ⟨hit,result,?_,whole,?_⟩
  · generalize (expected shadow).evalIn depth δ (values shadow (machine ρ b x y) x y) = v at agree ⊢
    cases agree with | ok eq => cases eq; rfl
  · cases shadow <;> cases b
    all_goals first
      | change SourceSem.checked (x - x) = _; rw [Int.sub_self]; rfl
      | change SourceSem.checked (y - y) = _; rw [Int.sub_self]; rfl

-- One visit suffices only for the inline case. The source else path
-- needs four units because it descends through a block expression.
example : Machine.visit 1 start false (names formals) none rhs = some (raw rhs) ∧
    Machine.visit 1 afterY false (names (scope true).vars) none rhs = none ∧
    Machine.visit 2 afterY false (names (scope true).vars) none rhs = some (expected true) :=
  ⟨rfl,rfl,rfl⟩

example (ctx : SourceSem.Ctx) (x y : Int) :
    SourceSem.eval 3 ctx (source false x y) rhs = .gap .fuel ∧
    SourceSem.eval 4 ctx (source false x y) rhs = .ok (.int y) ∧
    SourceSem.eval 3 ctx (source true x y) rhs = .ok (.int x) := ⟨rfl,rfl,rfl⟩

-- Neither arm has a literal. The same checked subtraction overflows
-- at both endpoints below, but it runs only when the guard holds.
def diff := branch (.mk (.binary .lt (ref "x") (ref "y")) default)
  (.mk (.binary .sub (ref "y") (ref "x")) default) (ref "x") default default default default

theorem checked_arm (ctx : SourceSem.Ctx) (ρ : TypedTLA.ValEnv) (x y : Int) :
    ∃ t, Machine.expression start false (names formals) none diff = some t ∧
      ∀ d δ, Related .int (SourceSem.eval SourceSem.budget ctx (source true x y) diff)
        (t.evalIn d δ (machine ρ true x y)) := by
  have lex : ∃ uses, Lex.resolve 127 (scope false) false diff = some ⟨.int,uses⟩ := ⟨_,rfl⟩
  have scan : measure [] 241 false true diff =
      some (price (node [leaf,leaf]) (node [leaf,leaf]) leaf) := rfl
  obtain ⟨_,ok⟩ := lex
  have term : Slice diff := .cond (.lt (.path _ _ _) (.path _ _ _))
    (.sub (.path _ _ _) (.path _ _ _)) (.path _ _ _)
  have h := derive (ctx := ctx) term ok scan (inputs ctx ρ false true x y)
  obtain ⟨t,hit,_,rel⟩ := h.read 256 (by decide) false none (by decide)
  exact ⟨t,hit,rel SourceSem.budget (by decide)⟩

theorem extremes (ctx : SourceSem.Ctx) (ρ : TypedTLA.ValEnv) (d δ) :
    ∃ t, Machine.expression start false (names formals) none diff = some t ∧
      SourceSem.eval SourceSem.budget ctx (source true SourceSem.minI64 SourceSem.maxI64) diff =
        .fault ∧
      t.evalIn d δ (machine ρ true SourceSem.minI64 SourceSem.maxI64) = .err ∧
      SourceSem.eval SourceSem.budget ctx (source true SourceSem.maxI64 SourceSem.minI64) diff =
        .ok (.int SourceSem.maxI64) ∧
      t.evalIn d δ (machine ρ true SourceSem.maxI64 SourceSem.minI64) = .ok (.int SourceSem.maxI64) := by
  obtain ⟨t,hit,err⟩ := checked_arm ctx ρ SourceSem.minI64 SourceSem.maxI64
  obtain ⟨t',hit',ok⟩ := checked_arm ctx ρ SourceSem.maxI64 SourceSem.minI64
  cases Option.some.inj (hit.symm.trans hit')
  have bad : Related .int .fault (t.evalIn d δ (machine ρ true SourceSem.minI64 SourceSem.maxI64)) :=
    err d δ
  have good : Related .int (.ok (.int SourceSem.maxI64))
      (t.evalIn d δ (machine ρ true SourceSem.maxI64 SourceSem.minI64)) := ok d δ
  refine ⟨t,hit,rfl,?_,rfl,?_⟩
  · generalize t.evalIn d δ (machine ρ true SourceSem.minI64 SourceSem.maxI64) = v at bad ⊢
    cases bad; rfl
  · generalize t.evalIn d δ (machine ρ true SourceSem.maxI64 SourceSem.minI64) = v at good ⊢
    cases good with | ok eq => cases eq; rfl

end B1.V1.Flat.Controls
