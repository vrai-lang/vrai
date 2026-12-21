import FlatControls

namespace B1.V1.Flat.Controls
open Surface F0029 Strict

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

-- One extra empty block in the first arm, two in the second.
def yes := wrap (ref "x") default default
def no := wrap (wrap (ref "y") default default) default default
def nested := branch (ref "b") yes no default default default default
def nestedSize := price leaf (node [leaf]) (node [node [leaf]])

def context (shadow : Bool) (base : Machine.Context) : Machine.Context :=
  let Γ := Machine.scope base (formalHints formals)
  if shadow then (Γ.extend "x" .int).extend "y" .int else Γ

theorem alignedContext (shadow : Bool) (base : Machine.Context) :
    InScope (scope shadow).vars (context shadow base) := by
  have inScope : InScope formals (Machine.scope base (formalHints formals)) :=
    (parameters false 0 0).context (bs := []) (by change ["b","x","y"].Nodup; decide)
      (by simp [InScope,Lex.lookup])
  cases shadow
  · exact inScope
  · have x := inScope.cons (b := ⟨"x",default,.int⟩) (t := .int) rfl
    exact x.cons (b := ⟨"y",default,.int⟩) (t := .int) rfl

def emitted (shadow : Bool) : Machine.Term :=
  if shadow then .select (raw (ref "b")) (raw yes) (raw no) else raw nested

-- Use the actual contexts under arbitrary hidden staging. Nothing about
-- the execution or checker result is needed to instantiate derive.
theorem nested_production (ctx : SourceSem.Ctx) (ρ : TypedTLA.ValEnv)
    (Γ : Machine.Context) (temps : List (String × Machine.Shape))
    (shadow b : Bool) (x y : Int) :
    let l := if shadow then afterY else start
    let s := locals shadow (source b x y) x y
    let r := values shadow (machine ρ b x y) x y
    let scope' := Machine.scope (context shadow Γ) (temps.map fun (x,t) => (temp x,t))
    Machine.expression l false (names (scope shadow).vars) none nested = some (emitted shadow) ∧
    (∃ v : Machine.Value scope' (emitted shadow) .int,
      Machine.infer scope' (emitted shadow) = some ⟨_,v⟩) ∧
    (∃ c : Raw.Checked scope'.raw none nested (.scalar .int),
      Raw.produce (Raw.depth nested) scope'.raw none nested = some ⟨_,c⟩) ∧
    Runs ctx s r nested .int nestedSize (emitted shadow) := by
  have lex : ∃ uses, Lex.resolve 127 (scope shadow) false nested = some ⟨.int,uses⟩ :=
    by cases shadow <;> exact ⟨_,rfl⟩
  obtain ⟨_,read⟩ := lex
  have scan : measure [] 241 false true nested = some nestedSize := rfl
  have a := inputs ctx ρ shadow b x y
  have h := derive (ctx := ctx) (.cond (.path _ _ _) (.empty (.path _ _ _))
    (.empty (.empty (.path _ _ _)))) read scan a
  have align : InScope (scope shadow).vars _ := (alignedContext shadow Γ).hidden a temps
  obtain ⟨t,hit,valid,run⟩ := h.read 256 (by decide) false none (by decide)
  have eq : t = emitted shadow := by
    apply Option.some.inj
    rw [← hit]
    cases shadow <;> rfl
  subst t
  obtain ⟨sh,kind,check⟩ := valid.infer (Φ := Machine.Signatures.empty) align
  cases Option.some.inj (show some Machine.Shape.int = some sh from kind)
  have emb := (h.embed (by cases shadow <;> rfl)).1
  obtain ⟨u,hu,_,proof⟩ := emb.produce align
  have id : u = .int := by cases u <;> simp [shapeOf,Machine.ofScalar] at hu ⊢
  subst u
  exact ⟨hit,check,proof,run⟩

-- The guard can take the first arm, but changing the second arm's
-- context still destroys raw evidence. One unit below Raw.depth also fails.
example (ctx : SourceSem.Ctx) (x y : Int) :
    let Γ := context false (fun _ => none)
    SourceSem.eval 5 ctx (source true x y) nested = .ok (.int x) ∧
    Raw.produce (Raw.depth nested) (Γ.extend "y" .bool).raw none nested = none ∧
    Machine.infer (Γ.extend "y" .bool) (emitted false) = none ∧
    Machine.infer (Γ.extend "y" .bool) (emitted true) = none ∧
    Raw.produce (Raw.depth nested - 1) Γ.raw none nested = none := ⟨rfl,rfl,rfl,rfl,rfl⟩

example (ctx : SourceSem.Ctx) (x y : Int) :
    2 * nestedSize.expanded = 10 ∧
    SourceSem.eval 4 ctx (source true x y) nested = .gap .fuel ∧
    SourceSem.eval 5 ctx (source true x y) nested = .ok (.int x) ∧
    SourceSem.eval 7 ctx (source false x y) nested = .gap .fuel ∧
    SourceSem.eval 8 ctx (source false x y) nested = .ok (.int y) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- A nonshared empty block requires an actual recursive reader visit.
example :
    let sub := Expr.mk (.binary .sub (ref "x") (ref "y")) default
    let e := wrap sub default default
    Machine.visit 2 start false (names formals) none e = none ∧
    Machine.visit 3 start false (names formals) none e =
      some (.sub (raw (ref "x")) (raw (ref "y"))) := ⟨rfl,rfl⟩

end B1.V1.Flat.Controls
