import B1V1Admission
import B1Fuel
import B1RowList

/-! F0029, conditional scalar cover evidence. The caller owns strict observation,
    inventory (including literal endpoint identity) and ordinary acceptance.
    The only supplied state data are the executed IR rows. -/
namespace B1.V1.Scheduled.Cover
open F0029 RustSearch Pipeline Pipeline.Lowering B1Feas

variable {g : Surface.Graph} {c : _root_.Scope.Invocation} {a : Admission g c}
  {p : SpockIR.Program} {ir : SpockIR.Ctx} {xs : List SpockIR.Val} {n : Nat}

def shape (xs : List SpockIR.Val) (n : Nat) : Bool :=
  decide (xs ≠ [] ∧ xs.Nodup ∧ xs.length = n)

-- Sort only the search index. Check multiplicities against the unsorted
-- projection directly, without depending on the private sort implementation.
def index (p : SpockIR.Program) (xs : List SpockIR.Val) : VTree :=
  Tree.ofList (RustSearch.ordered (coreRows p xs))

def coreCheck (a : Admission g c) (p : SpockIR.Program) (xs : List SpockIR.Val) : Bool :=
  let data := coreRows p xs
  let sorted := RustSearch.ordered data
  let tree := Tree.ofList sorted
  decide (tree.toList = sorted ∧ tree.toList.Perm data) &&
    Finite.accepts a.core (.closure tree)

def check (a : Admission g c) (ir : SpockIR.Ctx) (xs : List SpockIR.Val) (n : Nat) : Bool :=
  CertifiedRun.continuationFree ir.prog &&
  ir.prog.model.name == c.model && ir.prog.model.deadlock &&
  shape xs n && RowAdapter.aligned a.header ir.prog xs &&
  Fuel.profile.test ir a.core.model &&
  (CertifiedRun.cover ir xs).isOk &&
  coreCheck a ir.prog xs &&
  (sourceRows ir.prog xs).any (SourceSem.checkSafe g c.model)

structure Evidence (a : Admission g c) (p : SpockIR.Program) (ir : SpockIR.Ctx)
    (xs : List SpockIR.Val) (n : Nat) : Prop where
  loaded : SpockIR.Ctx.load p = .ok ir
  program : ir.prog = p
  order : CertifiedRun.continuationFree p = true
  selection : p.model.name = c.model
  enabled : p.model.deadlock = true ∧ a.core.model.deadlock = true
  compared : Rows.Compared Fuel.profile ir a.core.model
  eqv : ∃ cx m, mkCx ir = some cx ∧ liftModel cx liftFuel = some m ∧ ModelEquiv m a.core.model
  entries : xs ≠ [] ∧ xs.Nodup ∧ xs.length = n
  aligned : RowAdapter.aligned a.header p xs = true
  raw : CertifiedRun.cover ir xs = .ok ()
  cover : CertifiedRun.CoverOK ir xs
  contains : ∀ x, IRReach ir x → x ∈ xs
  safeIR : IRSafe ir
  transferred : SafeC a.core.model
  exactTree : (index p xs).toList = RustSearch.ordered (coreRows p xs)
  permutation : (index p xs).toList.Perm (coreRows p xs)
  accepted : Finite.accepts a.core (.closure (index p xs)) = true
  certified : Finite.Certified a.core (.closure (index p xs))
  source : ∃ ss, RowAdapter.Projection a.header p xs ss ∧ ss.length = n ∧
    SourceSem.checkSafe g c.model ss = true ∧
    ∃ ctx starts, SourceSem.load g c.model = .ready ctx starts ∧ SourceSem.Closure ctx starts ss
  safe : SourceSem.Safe g c.model

private theorem sourceClosure {ss : List SourceSem.Val}
    (ok : SourceSem.checkSafe g c.model ss = true) :
    ∃ ctx starts, SourceSem.load g c.model = .ready ctx starts ∧ SourceSem.Closure ctx starts ss := by
  unfold SourceSem.checkSafe at ok
  split at ok
  · next ctx starts eq => exact ⟨ctx,starts,eq,SourceSem.closedSafe_closure ok⟩
  · contradiction

-- n counts supplied cover entries. Reachable states are included. There
-- is no converse reachability obligation or traversal order requirement.
theorem checked (load : SpockIR.Ctx.load p = .ok ir) (ok : check a ir xs n = true) :
    Evidence a p ir xs n := by
  have prog := Rows.loadedProgram load
  simp only [check,Bool.and_eq_true,beq_iff_eq,shape,decide_eq_true_eq,prog] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨order,model⟩,enabled⟩,count⟩,aligned⟩,test⟩,valid⟩,core⟩,source⟩ := ok
  have raw : CertifiedRun.cover ir xs = .ok () := by
    cases e : CertifiedRun.cover ir xs with
    | ok u => rfl
    | error _ => rw [e] at valid; contradiction
  obtain ⟨comp,eqv⟩ := Fuel.compared test
  have cover := CertifiedRun.cover_ok raw
  obtain ⟨members,safe,transfer⟩ := Rows.closure comp cover
  simp only [coreCheck,Bool.and_eq_true,decide_eq_true_eq] at core
  obtain ⟨ss,projection⟩ := RowAdapter.project aligned
  rw [projection.read,Option.any_some] at source
  have len : ss.length = n := by
    obtain ⟨rs,_,left,right⟩ := projection.common
    have lengths := congrArg List.length left
    rw [← right,List.length_map,← count.2.2]
    simpa only [coreRows,List.length_map] using lengths
  exact ⟨load,prog,order,model,⟨enabled,a.enabled⟩,comp,eqv,count,aligned,raw,cover,
    members,safe,transfer,core.1.1,core.1.2,core.2,Finite.certify a.core _ a.ready core.2,
    ⟨ss,projection,len,source,sourceClosure source⟩,SourceSem.closure_safe source⟩

#print axioms checked
end B1.V1.Scheduled.Cover
