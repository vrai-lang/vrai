import SpecializationReduction

/-! Equations for the production checker on a selector in a generic method.
The active scope and key are separated from the mutable recording fields.
All dispatcher and branch equations are checked by the kernel. -/
namespace Independence.Body
open Surface

set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
set_option cbv.warning false
set_option pp.maxSteps 280

attribute [local cbv_opaque] Check.exprAt Check.blockAt Check.needsContext

abbrev Scopes := List (List (String × Check.Ty × Check.Opaque))

def live (k : String) (Γ : Scopes) (s : Check.St) : Check.St :=
  {s with body := {s.body with scopes := Γ}, record := true, inMono := true,
          synthetic := false, within := some k}

def stamp (k : String) (sp : Span) (t : Check.Ty) (s : Check.St) : Check.St :=
  let key := (k,s.cur,sp.lo,sp.hi)
  match s.monoTy.get? key with
  | none => {s with monoTy := s.monoTy.insert key t}
  | some old => if old != t then {s with monoClash := s.monoClash.insert key} else s

def visit (k : String) (sp : Span) (t : Check.Ty) (s : Check.St) : Check.St :=
  {stamp k sp t s with typed := s.typed.push (s.units[s.cur]!.path,sp,t)}

def resolve (k : String) (sp : Span) (x : String) (s : Check.St) : Check.St :=
  {s with monoRes := s.monoRes.insertIfNew (k,s.cur,sp.lo,sp.hi) (.local_ x),
          resClash := s.afterRes (some k) s.cur sp.lo sp.hi (.local_ x)}

def narrow (k : String) (sp : Span) (w : Check.Ty) (s : Check.St) : Check.St :=
  {s with monoWant := s.monoWant.insertIfNew (k,s.cur,sp.lo,sp.hi) w}

variable {k : String} {Γ : Scopes} {s z : Check.St} {w t : Check.Ty} {d : Nat} {e : Expr}

theorem inBlock (h : (Check.exprAt d e (some w)).run (live k ([] :: Γ) s) =
    .ok ({ty := t},live k ([] :: Γ) z)) (sp : Span) :
    (Check.blockAt (d+1) (.mk [] e sp) (some w)).run (live k Γ s) =
      .ok ({ty := t},live k Γ z) := by
  rw [Check.blockAt.eq_def]
  unfold StateT.run at h
  cbv
  erw [h]
  rfl

theorem stamped (h : (Check.exprBodyAt d e (some w)).run (live k Γ s) =
    .ok ({ty := t},live k Γ z)) :
    (Check.exprInnerAt (d+1) e (some w)).run (live k Γ s) =
      .ok ({ty := t},live k Γ (visit k e.sp t z)) := by
  rw [Check.exprInnerAt.eq_def]
  rw [StateT.run_bind,h]
  have ok {α : Type} (a : α) : Except.ok (ε := Check.Diag) a = pure a := rfl
  simp only [ok,StateT.run_bind,StateT.run_get,pure_bind,live,Bool.true_or,
    Bool.true_and,↓reduceIte]
  dsimp only [visit,stamp]
  cases eq : z.monoTy.get? (k,z.cur,e.sp.lo,e.sp.hi) with
  | none => rfl
  | some old =>
    dsimp only
    cases dec : (old != t) <;> rfl

def bound (Γ : Scopes) (x : String) := Γ.findSome? (fun sc => sc.lookup x)

theorem localPath (x : Ident) (p : Span) (h : bound Γ x.text = some (t,.none)) :
    (Check.pathExprAt (d+1) ⟨[x],p⟩ (some w)).run (live k Γ s) =
      .ok ({ty := t},live k Γ (resolve k p x.text s)) := by
  have found : (Check.lookup x.text).run (live k Γ s) = .ok (some (t,.none),live k Γ s) := by
    change Except.ok (bound Γ x.text,live k Γ s) = _
    rw [h]
  rw [Check.pathExprAt.eq_def]
  simp only [StateT.run_bind,found]
  rfl

inductive Form : Expr → Prop
  | path : Form (.mk (.path p) sp)
  | bool : Form (.mk (.bool b) sp)
  | block : Form (.mk (.block u) sp)
  | ite : Form (.mk (.if_ g a b) sp)

inductive Accept : Check.Ty → Check.Ty → Check.Ty → Option Check.Ty → Prop
  | same {u} : Ground u → Accept u u u none
  | wider : Accept .nat .int .nat none
  | number : Accept .int .nat .nat (some .nat)
  | elements : Accept (.set .int) (.set .nat) (.set .nat) (some (.set .nat))

def adjust (k : String) (sp : Span) (m : Option Check.Ty) (s : Check.St) : Check.St :=
  match m with
  | some dst => narrow k sp dst s
  | none => s

theorem expected (form : Form e) (pick : Accept t w result conversion)
    (h : (Check.exprBodyAt d e (some w)).run (live k Γ s) =
      .ok ({ty := t},live k Γ z)) :
    (Check.exprAt (d+2) e (some w)).run (live k Γ s) =
      .ok ({ty := result},live k Γ (adjust k e.sp conversion (visit k e.sp t z))) := by
  rw [Check.exprAt.eq_def,StateT.run_bind,stamped h]
  cases pick with
  | same g => cases form <;> cases g <;> rfl
  | _ => cases form <;> rfl

inductive End : Expr → Expr → Prop
  | block : End (.mk (.block (.mk [] b bs)) es) b
  | path : End (.mk (.path p) sp) (.mk (.path p) sp)
  | bool : End (.mk (.bool b) sp) (.mk (.bool b) sp)

/-- All three arms have the destination type after checking, except that
Nat can be left unchanged in an Int context. Every mixed join returns Int. -/
inductive Join : Check.Ty → Check.Ty → Check.Ty → Check.Ty → Prop
  | same : Ground u → Join u u u u
  | nni : Join .nat .nat .int .int
  | nin : Join .nat .int .nat .int
  | nii : Join .nat .int .int .int
  | inn : Join .int .nat .nat .int
  | ini : Join .int .nat .int .int
  | iin : Join .int .int .nat .int

theorem Join.ground (h : Join u v y result) : Ground result := by
  cases h with
  | same g => exact g
  | _ => exact .signed

theorem stampLive (k : String) (Γ : Scopes) (s : Check.St) (sp : Span) (t : Check.Ty) :
    (live k Γ s).recordSuffix sp t = live k Γ (stamp k sp t s) := by
  simp only [Check.St.recordSuffix,live,Bool.true_or,↓reduceIte,stamp]
  cases eq : s.monoTy.get? (k,s.cur,sp.lo,sp.hi) with
  | none => rfl
  | some old =>
    dsimp only
    cases dec : (old != t) <;> rfl

attribute [local cbv_opaque] live stamp

/-- A single guard with either a direct final leaf or a stripped block. -/
theorem branch {g a b last : Expr} (gs ts : Span) {d : Nat} {t l r : Check.Ty}
    {s u v z : Check.St} (terminal : End last b) (join : Join l r r t)
    (record : z.record = true)
    (test : Bool) (probe : Check.needsContext a s = .ok (test,s))
    (hg : (Check.exprAt d g (some .bool)).run s = .ok ({ty := .bool},u))
    (ha : (Check.blockAt d (.mk [] a ts) (some t)).run u = .ok ({ty := l},v))
    (hb : (Check.exprAt d b (some t)).run v = .ok ({ty := r},z)) :
    (Check.ifExprAt (d+1) (.mk (.if_ g (.mk [] a ts) (some last)) gs) (some t)).run s =
      .ok ({ty := t},z) := by
  unfold StateT.run at hg ha hb
  have reset : z = {z with record := true} := by rw [← record]
  cases terminal
  all_goals
    cbv
    rw [probe]
    cbv
    rw [hg]
    cbv
    rw [ha]
    cbv
    rw [hb,reset]
    cases join with
    | same gr => cases gr <;> rfl
    | _ => rfl

theorem flattened {g a h b c last : Expr} (outer first inner second : Span) {n : Nat}
    {u v y result : Check.Ty} {s₁ s₂ s₃ s₄ : Check.St}
    (terminal : End last c) (join : Join u v y result)
    (test : Bool) (probe : Check.needsContext a (live k Γ s) = .ok (test,live k Γ s))
    (hg : (Check.exprAt n g (some .bool)).run (live k Γ s) = .ok ({ty := .bool},s₁))
    (ha : (Check.blockAt n (.mk [] a first) (some result)).run s₁ = .ok ({ty := u},s₂))
    (hh : (Check.exprAt n h (some .bool)).run s₂ = .ok ({ty := .bool},s₃))
    (hb : (Check.blockAt n (.mk [] b second) (some result)).run s₃ = .ok ({ty := v},s₄))
    (hc : (Check.exprAt n c (some result)).run s₄ = .ok ({ty := y},live k Γ z)) :
    (Check.ifExprAt (n+1) (.mk (.if_ g (.mk [] a first)
      (some (.mk (.if_ h (.mk [] b second) (some last)) inner))) outer) (some result)).run
      (live k Γ s) = .ok ({ty := result},live k Γ (stamp k inner result z)) := by
  unfold StateT.run at hg ha hh hb hc
  cases terminal
  all_goals
    cbv
    rw [probe]
    cbv
    rw [hg]
    cbv
    rw [ha]
    cbv
    rw [hh]
    cbv
    rw [hb]
    cbv
    rw [hc]
    rw [← stampLive]
    cases join with
    | same gr => cases gr <;> rfl
    | _ => rfl

end Independence.Body
