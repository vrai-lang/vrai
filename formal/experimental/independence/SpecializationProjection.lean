import SpecializationDrain

/-! Pure source-side checks on spans. Read the first event addressing
each site. These lists are derived by syntax, never obtained by executing
the checker. A collision that loses a required write fails the check. -/
namespace Independence.Body
open Surface Cases

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def here (p sp : Span) : Prop := p.lo = sp.lo ∧ p.hi = sp.hi

instance (p sp : Span) : Decidable (here p sp) := by unfold here; infer_instance

def typeAt (sp : Span) : Event → Option Check.Ty
  | .value p t _ | .suffix p t => if here p sp then some t else none
  | _ => none

def pathAt (sp : Span) : Event → Option Check.Res
  | .read p x => if here p sp then some (.local_ x) else none
  | _ => none

def wantAt (sp : Span) : Event → Option Check.Ty
  | .value p _ w => if here p sp then w else none
  | _ => none

def covers (xs : List Event) : {e : Expr} → Sites e → Prop
  | .mk (.path p) sp, .path x t w _ =>
    xs.findSome? (pathAt p.span) = some (.local_ x) ∧
    xs.findSome? (typeAt sp) = some t ∧ xs.findSome? (wantAt sp) = w
  | .mk _ sp, .flag => xs.findSome? (wantAt sp) = none
  | .mk _ sp, .block b => xs.findSome? (wantAt sp) = none ∧ covers xs b
  | .mk _ sp, .branch t _ c l r =>
    xs.findSome? (typeAt sp) = some t ∧ xs.findSome? (wantAt sp) = none ∧
    covers xs c ∧ covers xs l ∧ covers xs r

def observe (s : Check.St) (k : String) (u : Nat) (sp : Span) :=
  let q := (k,u,sp.lo,sp.hi)
  (s.monoTy.get? q,s.monoRes.get? q,s.monoWant.get? q)

def combine (a b : Option Check.Ty × Option Check.Res × Option Check.Ty) :=
  (a.1 <|> b.1,a.2.1 <|> b.2.1,a.2.2 <|> b.2.2)

def predict (xs : List Event) (sp : Span) :=
  (xs.findSome? (typeAt sp),xs.findSome? (pathAt sp),xs.findSome? (wantAt sp))

theorem Event.observe (s : Check.St) (k : String) (sp : Span) (x : Event) :
    Body.observe (x.apply k s) k s.cur sp =
    combine (Body.observe s k s.cur sp) (predict [x] sp) := by
  cases x with
  | read p n =>
    simp only [Body.observe,combine,predict,apply,resolve,lookupNew,List.findSome?_cons,
      typeAt,wantAt,pathAt,List.findSome?_nil,beq_iff_eq,Prod.mk.injEq,true_and,here]
    split <;> simp_all
  | suffix p t =>
    by_cases same : here p sp
    · cases p; cases sp
      obtain ⟨rfl,rfl⟩ := same
      simp only [Body.observe,combine,predict,apply,stamp,List.findSome?_cons,typeAt,
        wantAt,pathAt,List.findSome?_nil,here,eq_self,and_self,↓reduceIte]
      split
      · rename_i miss; simp [-Std.HashMap.get?_eq_getElem?,Std.HashMap.get?_insert,miss]
      · rename_i old found; split <;> simp [-Std.HashMap.get?_eq_getElem?,found]
    · simp only [Body.observe,combine,predict,apply,stamp,List.findSome?_cons,typeAt,
        wantAt,pathAt,List.findSome?_nil,same,↓reduceIte]
      unfold here at same
      split
      · simp [-Std.HashMap.get?_eq_getElem?,Std.HashMap.get?_insert,beq_iff_eq,same]
      · split <;> simp
  | value p t m =>
    cases m <;> by_cases same : here p sp
    all_goals try (cases p; cases sp; obtain ⟨rfl,rfl⟩ := same)
    all_goals
      simp only [Body.observe,combine,predict,apply,stamp,visit,narrow,adjust,List.findSome?_cons,
        typeAt,wantAt,pathAt,List.findSome?_nil,here,eq_self,and_self,↓reduceIte]
      split
      · rename_i miss; simp_all [-not_and,-Std.HashMap.get?_eq_getElem?,here,Std.HashMap.get?_insert,lookupNew,beq_iff_eq]
      · rename_i old found; split <;> simp_all [-not_and,-Std.HashMap.get?_eq_getElem?,here,lookupNew,beq_iff_eq]


private theorem firstCons {α : Type} (f : Event → Option α) (x : Event) (xs : List Event) :
    (x :: xs).findSome? f = ([x].findSome? f <|> xs.findSome? f) := by
  cases h : f x <;> simp [h]

private theorem assoc (a b c) : combine (combine a b) c = combine a (combine b c) := by
  simp only [combine]
  rcases a with ⟨_|a,_|b,_|c⟩ <;> rfl

theorem observe_run (s : Check.St) (k : String) (xs : List Event) (sp : Span) :
    observe (run k s xs) k s.cur sp = combine (observe s k s.cur sp) (predict xs sp) := by
  induction xs generalizing s with
  | nil =>
    simp [observe,run,predict,combine]
  | cons x xs ih =>
    change observe (run k (x.apply k s) xs) k s.cur sp = _
    have prev := ih (x.apply k s)
    rw [(x.effect (k := k) s k).1,x.observe,assoc] at prev
    rw [prev]
    simp only [predict,firstCons _ x xs,combine]

def emptyAt (s : Check.St) (k : String) :=
  ∀ sp : Span, observe s k 1 sp = (none,none,none) ∧ s.wantAt.get? (1,sp.lo,sp.hi) = none

theorem covers.recorded {xs : List Event} {e : Expr} {sites : Sites e} {s : Check.St}
    (h : covers xs sites) (k : String) (f : FnItem)
    (actual : ∀ sp : Span, observe s k 1 sp = predict xs sp ∧
      s.wantAt.get? (1,sp.lo,sp.hi) = none) :
    sites.recorded (context s k 1 f) := by
  have ty (sp) := congrArg Prod.fst (actual sp).1
  have path (sp) := congrArg (fun q => q.2.1) (actual sp).1
  have want (sp) := congrArg (fun q => q.2.2) (actual sp).1
  have plain (sp) := (actual sp).2
  simp only [observe,predict] at ty path want
  induction sites <;> simp_all only [Sites.recorded,typed,wants,context,ty,path,want,plain,
    and_true,covers]

theorem state_observe {r : Row} {s : Check.St} {p : Check.Pending} {xs : List Event}
    (fresh : emptyAt s r.key) (sp : Span) :
    observe (resultState s r p xs) r.key 1 sp = predict xs sp ∧
    (resultState s r p xs).wantAt.get? (1,sp.lo,sp.hi) = none := by
  refine ⟨?_,(fresh sp).2⟩
  have h := observe_run (active s r p) r.key xs sp
  have init : observe (active s r p) r.key (active s r p).cur sp = (none,none,none) :=
    (fresh sp).1
  rw [init] at h
  exact h

end Independence.Body
