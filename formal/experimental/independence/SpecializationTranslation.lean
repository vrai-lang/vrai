import Pipeline.Surface.Tr.Expr

/-! SI-05. Which facts can the production translator observe in a selector?
A selector reads parameters and branches, with arbitrary nesting. Its
parameter values may be whole sets or sequences. Nothing here equates
allocated owner IDs, the global type array or two translated expressions. -/
namespace Independence
open Surface Pipeline.Surface.Tr
open TypedTLA (FnTyEnv TyEnv)

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- These layouts do not follow any allocated type ID. -/
inductive Ground : Check.Ty → Prop
  | flag : Ground .bool
  | signed : Ground .int
  | natural : Ground .nat
  | setInt : Ground (.set .int)
  | setNat : Ground (.set .nat)
  | seqInt : Ground (.seq .int)
  | seqNat : Ground (.seq .nat)

theorem Ground.layout {t} (h : Ground t) (x y : Cx) : x.lay t = y.lay t := by
  cases h <;> rfl

/-- A missing conversion is a real dependency. Even with a keyed type,
a shared wantAt entry could otherwise introduce a conversion. -/
inductive Conversion : Check.Ty → Option Check.Ty → Prop
  | keep : Conversion t none
  | number : Conversion .int (some .nat)
  | elements : Conversion (.set .int) (some (.set .nat))

structure Leaf (x : Cx) (p : Path) (sp : Span) (name : String)
    (t : Check.Ty) (w : Option Check.Ty) : Prop where
  localName : x.resAtRec x.unit p.span = some (.local_ name)
  stamp : x.tyAtRec x.unit sp = some t
  want : x.wantAtRec x.unit sp = w

/-- Only the actual sites of this expression matter. In particular the
resolution span of a path need not be the span of its expression. -/
inductive Reads (x y : Cx) : Expr → Prop
  | path : Conversion t w → Leaf x p sp name t w → Leaf y p sp name t w →
      Reads x y (.mk (.path p) sp)
  | flag : x.wantAtRec x.unit sp = none → y.wantAtRec y.unit sp = none →
      Reads x y (.mk (.bool b) sp)
  | block : x.wantAtRec x.unit sp = none → y.wantAtRec y.unit sp = none →
      Reads x y e → Reads x y (.mk (.block (.mk [] e b)) sp)
  | branch : Ground t → x.tyAtRec x.unit sp = some t → y.tyAtRec y.unit sp = some t →
      x.wantAtRec x.unit sp = none → y.wantAtRec y.unit sp = none →
      Reads x y c → Reads x y a → Reads x y b →
      Reads x y (.mk (.if_ c (.mk [] a bs) (some b)) sp)

variable {x : Cx} {s : Check.St} {p : Path} {sp : Span} {name : String}
  {t : Check.Ty} {w : Option Check.Ty} {e : Expr}

private theorem localPath (a : Leaf x p sp name t w)
    (b : Leaf {x with st := s} p sp name t w) (Φ : FnTyEnv) (Γ : TyEnv) (n : Nat) :
    trPath n Φ Γ x p.span = trPath n Φ Γ {x with st := s} p.span := by
  cases n with
  | zero => rw [trPath,trPath]
  | succ n =>
    rw [trPath,trPath]
    simp only [Cx.res,a.localName,b.localName,Bind.bind,Except.bind,Pure.pure,Except.pure]

private theorem converted (conv : Conversion t w) (a : Leaf x p sp name t w)
    (b : Leaf {x with st := s} p sp name t w) (Φ : FnTyEnv) (Γ : TyEnv) (n : Nat) :
    tr n Φ Γ x (.mk (.path p) sp) =
      tr n Φ Γ {x with st := s} (.mk (.path p) sp) := by
  induction n generalizing x with
  | zero => rw [tr,tr]
  | succ n ih =>
    rw [tr,tr,a.want,b.want]
    have again := ih (x := {x with met := some (x.unit,sp.lo,sp.hi)})
      ⟨a.localName,a.stamp,a.want⟩ ⟨b.localName,b.stamp,b.want⟩
    have same := localPath a b Φ Γ n
    cases conv with
    | keep => exact same
    | number | elements =>
      by_cases met : x.met != some (x.unit,sp.lo,sp.hi)
      · simp only [met,↓reduceIte,a.stamp,b.stamp]
        erw [again]
        rfl
      · simp only [met]
        exact same

private theorem tailBlock (h : ∀ n, tr n Φ Γ x e = tr n Φ Γ y e) (n : Nat) :
    trBlock n Φ Γ x [] e = trBlock n Φ Γ y [] e := by
  cases n with
  | zero => rw [trBlock,trBlock]
  | succ n => rw [trBlock,trBlock]; exact h n

theorem blockAt (h : ∀ n, tr n Φ Γ x e = tr n Φ Γ y e) (n : Nat) (τ : TypedTLA.Ty) :
    trBlockAt n Φ Γ x τ [] e = trBlockAt n Φ Γ y τ [] e := by
  cases n with
  | zero => rw [trBlockAt,trBlockAt]
  | succ n => rw [trBlockAt,trBlockAt,tailBlock h]

private theorem expected (r : Reads x y e) (h : ∀ n, tr n Φ Γ x e = tr n Φ Γ y e)
    (n : Nat) (τ : TypedTLA.Ty) : trAt n Φ Γ x τ e = trAt n Φ Γ y τ e := by
  cases n with
  | zero => rw [trAt,trAt]
  | succ n =>
    have eq : (do let v ← tr n Φ Γ x e; v.at τ "an expression") =
        (do let v ← tr n Φ Γ y e; v.at τ "an expression") := by rw [h]
    rw [trAt.eq_def,trAt.eq_def]
    cases τ <;> try exact eq
    case set elem => cases elem <;> first | exact eq | cases r <;> exact eq
    case bv => cases r <;> exact eq

/-- Equality includes all translation errors, at *every* common fuel,
and the actual typed terms on success. -/
theorem Reads.translate (r : Reads x {x with st := s} e) (Φ : FnTyEnv) (Γ : TyEnv) :
    ∀ n, tr n Φ Γ x e = tr n Φ Γ {x with st := s} e := by
  induction r with
  | path conv a b => exact converted conv a b Φ Γ
  | flag a b =>
    intro n
    cases n with
    | zero => rw [tr,tr]
    | succ n => rw [tr,tr,a,b]
  | block a b _ ih =>
    intro n
    cases n with
    | zero => rw [tr,tr]
    | succ n => rw [tr,tr,a,b]; exact tailBlock ih n
  | @branch t sp c a b bs g left right wx wy rc _ rb ic ia ib =>
    intro n
    cases n with
    | zero => rw [tr,tr]
    | succ n =>
      have ty : x.tyAt sp = ({x with st := s} : Cx).tyAt sp := by
        simp only [Cx.tyAt,Cx.checkTy,left,right,Bind.bind,Except.bind,Pure.pure,Except.pure]
        exact g.layout _ _
      rw [tr,tr,wx,wy]
      change (do
        let τ ← x.tyAt sp
        let test ← trAt n Φ Γ x .bool c
        let yes ← trBlockAt n Φ Γ x τ [] a
        let no ← trAt n Φ Γ x τ b
        pure (⟨τ,Tm.ite test yes no⟩ : STm Φ Γ)) = _
      simp only [ty,expected rc ic,blockAt ia,expected rb ib]

end Independence
