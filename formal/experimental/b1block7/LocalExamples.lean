import LocalBody
import ScalarRoutes

namespace B1.V1.Receiver.Nested.Lets
open Surface F0029 Strict Routes

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option pp.maxSteps 80

-- Development expressions in the existing caller. Local x is 7, self.x is 8.
def ref (name : String) := Raw.path ⟨name,default⟩ default default
def one (name : String) (a b : Expr) :=
  Raw.binding ⟨name,default⟩ default default default a b default default
def rawLets := one "x" (one "saved" localX (ref "saved"))
  (one "x" (choose (bit true) localX (num 1)) localX)
def receiverX := field ⟨"x",default⟩ default default
def fromField := one "x" receiverX localX
def fromCall := one "x" (write 1).2 localX
def ignored := one "unused" (write 4).2 localX
def noHint := one "x" (num 9) (.mk (.binary .sub localX receiverX) default)

def caller : Machine.Layout :=
  match Pass.first d.l (globals d.h.items) with
  | .ok (l,[]) => inner (actionLayout l [])
  | _ => d.l

theorem aligned :
    (∃ xs last, Pass.Source graph cmd d.h q xs ∧
      Pass.Finished d.l xs (globals d.h.items) last ∧
      caller = inner (actionLayout last []) ∧ Prefix d.ctx caller env table xs) ∧
    ∀ live, Rel d.cs env.vars d.ctx caller (boundState live) (Routes.target live) (state live) := by
  obtain ⟨xs,last,src,done,all⟩ := automatic
  obtain ⟨_,bound,⟨_,ready⟩,_⟩ := original
  have shape : caller = inner (actionLayout last []) := by
    unfold caller
    rw [done.firstPass]
  refine ⟨⟨xs,last,src,done,shape,?_⟩,?_⟩
  · rw [shape]
    exact Prefix.full src bound ready done.built rfl (Free.entries src bound ready d.l) d.cs [x]
  · intro live
    rw [shape]
    obtain ⟨_,g⟩ := all []
    have base := g.fields.start g.clean.tags g.clean.constants (valid live)
    have v := g.introTerm.uniform base.runtime
    exact (extend base (Scope.initial _) initializer.2.2.2.2 (.int 7)
      (v.known 511 (by decide +kernel)) v.hint rfl).1

def outcome (e : Expr) (live : Bool) :=
  (Machine.expression caller true ["x"] none e).map (fun t =>
    t.evalIn 0 (fun _ => none) (Routes.target live))

def ordinary (e : Expr) :=
  match Machine.expression caller true ["x"] none e with
  | some (.bind ..) => true
  | _ => false

-- The pre-block-7 coverage check refuses the admitted shared example.
-- Check the emitted inline occurrence and its actual raw producer.
theorem embedded :
    supported 126 rawLets = false ∧
    Machine.visit 256 caller true ["x"] none rawLets = some (Flat.raw rawLets) ∧
    (∀ {Γ}, InScope [x] Γ → ∃ c : Raw.Checked Γ.raw none rawLets (.scalar .int),
      Raw.produce (Raw.depth rawLets) Γ.raw none rawLets = some ⟨_,c⟩) ∧
    Emitted (.method d.cs) d.ctx caller [x] rawLets .int (charge rawLets) 256 none (Flat.raw rawLets) ∧
    ∀ xs depth δ, (Flat.raw rawLets).evalIn depth δ (stage (Routes.target false) xs) = .ok (.int 7) := by
  have lex : Lex.resolve 126 env false rawLets = some ⟨.int,refs [x] 126 rawLets⟩ := by rfl'
  have fee : measure table 240 false true rawLets = some (charge rawLets) := by rfl'
  have raw : Machine.shared caller (Flat.names env.vars) rawLets = true := by rfl'
  have hit : Machine.visit 256 caller true ["x"] none rawLets = some (Flat.raw rawLets) := by rfl'
  obtain ⟨⟨_,_,_,_,_,lib⟩,all⟩ := aligned
  have h := all false
  have derived := deriveShared (ctx := d.ctx) lex fee h.locals raw
  obtain ⟨t,res⟩ := Receiver.compile lib (by rfl) lex fee h.runtime (d := 256)
    (by decide +kernel) (w := none) (by decide)
  cases Option.some.inj (hit.symm.trans res.read)
  refine ⟨by rfl',hit,?_,res,?_⟩
  · intro Γ scope
    obtain ⟨s,eq,_,c,read⟩ := (derived.embed raw).1.produce scope
    cases s <;> first | contradiction | exact ⟨c,read⟩
  · intro xs depth δ
    have go := (res.uniform h.runtime).run xs 509 (by decide +kernel) depth δ
    have src : SourceSem.eval 509 d.ctx (boundState false) rawLets = .ok (.int 7) := by rfl'
    rw [src] at go
    generalize (Flat.raw rawLets).evalIn depth δ (stage (Routes.target false) xs) = out at go ⊢
    cases go with
    | ok same => cases same; rfl

theorem controls :
    ordinary fromField = true ∧ outcome fromField false = some (.ok (.int 8)) ∧
    ordinary fromCall = true ∧ outcome fromCall false = some (.ok (.int 6)) ∧
    ordinary ignored = true ∧ outcome ignored false = some (.ok (.int 7)) ∧
    outcome ignored true = some .err ∧
    Machine.hint caller localX = some .int ∧
    Machine.hint (push caller "x" (Machine.hint caller (num 9))) localX = none ∧
    outcome noHint false = some (.ok (.int 1)) ∧
    Lex.resolve 126 env false (one "x" (bit true) localX) = none :=
  ⟨by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl'⟩

end B1.V1.Receiver.Nested.Lets
