import FamilyFields

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check

set_option maxHeartbeats 240000

structure BoundReady (s : St) : Prop where
  cur : s.cur = 0
  record : s.record = true
  mono : s.inMono = false
  synth : s.synthetic = false
  types : ∀ x, s.tyAt.get? x = none ∨ s.tyAt.get? x = some .int

def boundLit (n : Int) (p : Span) := Expr.mk (.int n) p

def noteInt (s : St) (p : Span) : St :=
  {s with
    typed := s.typed.push (s.units[0]!.path,p,.int),
    tyAt := s.tyAt.insert (0,p.lo,p.hi) .int}

def remember (s : St) (n : Int) (p : Span) : St :=
  let key := toString n
  {noteInt s p with
    boundNames := if s.boundNames.contains key then s.boundNames else s.boundNames.insert key key,
    boundExprs := if s.boundExprs.contains key then s.boundExprs
                  else s.boundExprs.insert key (boundLit n p,0,false)}

theorem BoundReady.remembered {s : St} (a : BoundReady s) (n p) :
    BoundReady (remember s n p) := by
  refine ⟨a.cur,a.record,a.mono,a.synth,?_⟩
  intro x
  simp only [remember,noteInt,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert]
  split
  · exact Or.inr rfl
  · exact a.types x

private theorem pass {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

theorem int_body (s : St) (n : Int) (p : Span) (d : Nat) (w : Option Ty)
    (bv : (bvWant n w p).run s = .ok (none,s)) :
    (exprBodyAt (d+1) (boundLit n p) w).run s = .ok ({ty := .int,lit := some n},s) := by
  rw [exprBodyAt.eq_def]
  dsimp only [boundLit,Expr.k,Expr.sp]
  rw [StateT.run_bind,bv]
  rfl

theorem bound_value {s} (a : BoundReady s) (n : Int) (p : Span) (d : Nat) :
    (exprAt (d+3) (boundLit n p) (some .int)).run s =
      .ok ({ty := .int,lit := some n},noteInt s p) := by
  have inner : (exprInnerAt (d+2) (boundLit n p) (some .int)).run s =
      .ok ({ty := .int,lit := some n},noteInt s p) := by
    rw [exprInnerAt,StateT.run_bind,int_body s n p d _ rfl,pass]
    rcases a.types (0,p.lo,p.hi) with h|h <;>
      simp only [StateT.run_bind,StateT.run_get,StateT.run_pure,StateT.run_set,pure_bind,
        a.cur,a.record,a.mono,a.synth,Bool.false_or,Bool.true_and,Bool.not_false,
        Bool.false_eq_true,↓reduceIte,Check.unit,noteInt,boundLit,Expr.sp,h] <;> rfl
  rw [exprAt,StateT.run_bind,inner,pass]
  change (expectedV (boundLit n p) {ty := .int, lit := some n} (some .int)).run (noteInt s p) = _
  generalize noteInt s p = u
  unfold expectedV
  dsimp only [Expr.k,boundLit,Expr.sp]
  rw [StateT.run_bind,show (expectTy .int .int p).run u = .ok ((),u) by rfl,pass]
  cases h : u.record <;> simp [StateT.run_bind,h,show (Ty.int == Ty.nat) = false by rfl,show narrowsToNat .int .int = false by rfl,
    show needsCoerce .int .int = false by rfl] <;> first | rfl | split <;> first | rfl | split <;> rfl

theorem bound_run {s} (a : BoundReady s) (n : Int) (p : Span) (d : Nat) :
    (boundConstAt (d+4) (boundLit n p) false).run s = .ok (toString n,remember s n p) := by
  let b := freshBody (.const false)
  have act := bound_value (s := {s with body := b})
    ⟨a.cur,a.record,a.mono,a.synth,a.types⟩ n p d
  have run : (withBody b (exprAt (d+3) (boundLit n p) (some .int))).run s =
      .ok ({ty := .int,lit := some n},noteInt s p) := by
    have tr (f : Check.M V) k (t : St) :
        (tryCatch f k).run t = tryCatch (f.run t) (fun d => (k d).run t) := rfl
    simp only [withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,tr,act]
    rfl
  rw [boundConstAt,StateT.run_bind,run,pass]
  have c : (canon (boundLit n p)).run (noteInt s p) = .ok (toString n,noteInt s p) := by
    unfold canon
    rw [show checkDepth = 99999 + 1 by rfl,canon.go.eq_def]
    rfl
  rw [StateT.run_bind,c,pass]
  simp only [Bool.false_eq_true,↓reduceIte,StateT.run_bind,StateT.run_modify,
    pure_bind,remember,noteInt,a.cur]
  rfl

def boundField (ns : Names) (d : FieldDecl) : Option Check.Field :=
  match d.ty with
  | .mk (.range (.mk (.int lo) _) (.mk (.int hi) _) true) _ =>
    some ⟨d.name.text,.range (toString lo) (toString hi)⟩
  | _ => field ns d

def noteField (s : St) (d : FieldDecl) : St :=
  match d.ty with
  | .mk (.range (.mk (.int lo) l) (.mk (.int hi) h) true) _ =>
    remember (remember s lo l) hi h
  | _ => s

theorem note_ready (s : St) (d : FieldDecl) (a : BoundReady s) :
    BoundReady (noteField s d) := by
  unfold noteField
  split
  · exact (a.remembered _ _).remembered _ _
  · exact a

theorem range_ty {s} (a : BoundReady s) (lo hi : Int) (l h sp : Span) :
    (Check.ty (.mk (.range (boundLit lo l) (boundLit hi h) true) sp)).run s =
      .ok (.range (toString lo) (toString hi),remember (remember s lo l) hi h) := by
  unfold Check.ty
  rw [show checkDepth = 99999 + 1 by rfl,tyAt]
  dsimp only
  rw [StateT.run_bind,bound_run a lo l 99995,pass,StateT.run_bind,Bool.not_true,
    bound_run (a.remembered lo l) hi h 99995]
  rfl

theorem bound_column {ns s d f} (a : Scope ns s) (b : BoundReady s)
    (ok : boundField ns d = some f) :
    f.name = d.name.text ∧ (Check.ty d.ty).run s = .ok (f.ty,noteField s d) := by
  unfold boundField at ok
  unfold noteField
  split at ok
  · rename_i lo l hi h sp eq
    cases ok
    rw [eq]
    exact ⟨rfl,range_ty b _ _ _ _ _⟩
  · obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨rfl,column_run a ht⟩

def recordLayout (ns : Names) := collect (fun d => d.name.text) (boundField ns)

theorem Scope.remembered {s ns} (h : Scope ns s) (i p) : Scope ns (remember s i p) := by
  unfold remember noteInt
  exact ⟨⟨h.cur,h.root,h.subs,h.structs,h.types⟩,h.names⟩

theorem record_fields {s ns ds fs} (a : Scope ns s) (b : BoundReady s)
    (ok : recordLayout ns ds = some fs) :
    (Check.fields ds).run s = .ok (fs,ds.foldl noteField s) := by
  unfold Check.fields
  rw [StateT.run_bind]
  generalize stepEq : (fun (d : FieldDecl) (out : List Check.Field) => _) = step
  let P := fun st => Scope ns st ∧ BoundReady st
  have act : ∀ d f out st, P st → d.name.text ∉ out.map Check.Field.name →
      boundField ns d = some f → f.name = d.name.text ∧ P (noteField st d) ∧
      (step d out).run st = .ok (.yield (out ++ [f]),noteField st d) := by
    intro d f out st hs fresh hd
    obtain ⟨name,run⟩ := bound_column hs.1 hs.2 hd
    refine ⟨name,⟨?_,note_ready _ _ hs.2⟩,?_⟩
    · unfold noteField
      obtain ⟨h,_⟩ := hs
      split
      · exact (h.remembered _ _).remembered _ _
      · exact h
    have no : (out.any fun x => x.name == d.name.text) ≠ true := by
      simp [List.any_eq_true]
      exact fun x hx eq => fresh (List.mem_map.mpr ⟨_,hx,eq⟩)
    rw [← stepEq]
    dsimp only
    rw [ite_eq_right no, StateT.run_bind, run,← name]
    rfl
  rw [collect_run (fun d : FieldDecl => d.name.text) Check.Field.name (boundField ns)
    noteField P step act (xs := ds) (ys := fs) ok s ⟨a,b⟩]
  rfl

end F0029.Family.Decl
