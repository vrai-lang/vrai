import InstanceRangeDomain
import InstanceRangeEnd

/- Endpoints are read through the same cache at body and predicate
translation. A body log must preserve the earlier type recordings. -/
namespace F0029.Instance.Case
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr TypedTLA
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
set_option Elab.async false

def completed (l : Log) :=
  {Direct.result ownerId witness.header (putLog atEntry l) with effects := []}

def Keeps (l : Log) :=
  ∀ p : Span, atEntry.tyAt.get? (Ranges.site p) = some .int →
    l.types.get? (Ranges.site p) = some .int

theorem keepsAtEntry : Keeps (capture atEntry) := fun _ h => h

def valueRange := ((keyType.column (record.fields[0]'(of_decide_eq_true (by kernel_rfl))).ty).get (by kernel_rfl)).2

theorem layout (l : Log) :
    stateOf (completed l) = .ok (.def_ ownerId,Finite.Run.checked.source.plan.state.core) ∧
    columns.map Check.Field.ty = [.map keyType.target.type valueRange.type,valueRange.type] :=
  ⟨by kernel_rfl,by kernel_rfl⟩

theorem endpoints (l : Log) (k : String) :
    (completed l).boundExprs.get? k = Ranges.keys keyType record k := by
  rw [show (completed l).boundExprs = populated.boundExprs by kernel_rfl]
  exact Ranges.keyAt (s := bound) (i := ownerId) (fs := columns) (by kernel_rfl) k

theorem endpoint {l : Log} (keep : Keeps l) {k n b} (p : Span)
    (read : Ranges.keys keyType record k = some (boundLit n p,0,b))
    (used : (record.fields.any (keyType.touches p) || keyType.target.touches p) = true) :
    Ranges.LiteralAt (completed l) k n b := by
  refine ⟨⟨p,(endpoints _ _).trans read,?_,?_⟩,by kernel_rfl,by kernel_rfl⟩
  · rw [show (completed l).tyAt = l.types by kernel_rfl]
    apply keep p
    rw [show atEntry.tyAt = declared.tyAt.insert (Ranges.site limit.pos) .int by kernel_rfl]
    rw [Std.HashMap.get?_insert,written,used]
    split <;> rfl
  · rw [show (completed l).wantAt = {} by kernel_rfl]
    simp

theorem rangeDomains {l : Log} (keep : Keeps l) :
    Ranges.Domain (completed l) "0" "1" 0 2 true ∧
    Ranges.Domain (completed l) "0" "3" 0 3 false := by
  have zero : Ranges.LiteralAt (completed l) "0" 0 false :=
    endpoint keep keyType.target.lower (by kernel_rfl) (by kernel_rfl)
  exact ⟨⟨zero,endpoint keep keyType.target.upper (by kernel_rfl) (by kernel_rfl)⟩,
    ⟨zero,endpoint keep valueRange.upper (by kernel_rfl) (by kernel_rfl)⟩⟩

def cx (s : Check.St) : Cx := {st := s,unit := 0,fn := "type_ok"}

theorem intervals {l : Log} (keep : Keeps l) (d : Nat) (Φ : FnTyEnv) (Γ : TyEnv) :
    tyDom (d+4) Φ Γ (cx (completed l)) keyType.target.type =
      .ok ⟨.set .int,Tm.rangeSet (Tm.intLit 0) (Tm.intLit 1)⟩ ∧
    tyDom (d+4) Φ Γ (cx (completed l)) valueRange.type =
      .ok ⟨.set .int,Tm.rangeSet (Tm.intLit 0) (Tm.intLit 3)⟩ := by
  have a := Ranges.domain (cx := cx (completed l)) (rangeDomains keep).1 d Φ Γ
  have b := Ranges.domain (cx := cx (completed l)) (rangeDomains keep).2 d Φ Γ
  rw [show keyType.target.type = .range "0" "1" by kernel_rfl,
    show valueRange.type = .range "0" "3" by kernel_rfl,a,b]
  exact ⟨by kernel_rfl,by kernel_rfl⟩

def withoutFlag (s : Check.St) (p : Span) : Check.St :=
  {s with boundExprs := s.boundExprs.insert "1" (boundLit 2 p,0,false)}

/-- Only the flag changes. Treating key 1 as an inclusive entry with
the same recorded expression admits the out-of-range index 2. -/
theorem wrongEndpoint {l : Log} (keep : Keeps l) (Φ : FnTyEnv) (Γ : TyEnv) :
    ∃ p, (completed l).boundExprs.get? "1" = some (boundLit 2 p,0,true) ∧
      tyDom 1000 Φ Γ (cx (withoutFlag (completed l) p)) keyType.target.type =
        .ok ⟨.set .int,Tm.rangeSet (Tm.intLit 0) (Tm.intLit 2)⟩ := by
  obtain ⟨left,right⟩ := (rangeDomains keep).1
  obtain ⟨p,hit,t,w⟩ := right.hit
  refine ⟨p,hit,?_⟩
  have altered : Ranges.Domain (withoutFlag (completed l) p) "0" "1" 0 2 false := by
    obtain ⟨x,read,tx,wx⟩ := left.hit
    refine ⟨⟨⟨x,?_,tx,wx⟩,left.ordinary,left.noWant⟩,
      ⟨⟨p,?_,t,w⟩,right.ordinary,right.noWant⟩⟩
    · simp only [withoutFlag,Std.HashMap.get?_insert,show ("1" == "0") = false by decide,
        Bool.false_eq_true,↓reduceIte,read]
    · simp [withoutFlag]
  rw [show keyType.target.type = .range "0" "1" by kernel_rfl]
  exact Ranges.domain (cx := cx (withoutFlag (completed l) p)) altered 996 Φ Γ

#print axioms wrongEndpoint
run_cmd Induction.audit ``wrongEndpoint
#print axioms layout
#print axioms intervals
run_cmd Induction.audit ``layout
run_cmd Induction.audit ``intervals
end F0029.Instance.Case
