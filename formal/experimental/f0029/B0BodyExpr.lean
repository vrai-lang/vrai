import B0Marks

namespace F0029.B0
open Surface Surface.Check
set_option Elab.async false

open Pipeline.Surface.Tr.Fragment (fresh_bool_step)

def receivers : Expr → List Span
  | .mk (.field (.mk .selfValue r) _) _ => [r]
  | .mk (.unary _ a) _ => receivers a
  | .mk (.binary _ a b) _ => receivers a ++ receivers b
  | _ => []

def boolFields (fs : List Ident) : List Field := fs.map fun f => ⟨f.text,.bool⟩

theorem bool_columns (s : Source) : columnsOf s = boolFields s.fs := by
  simp [columnsOf,boolFields,Source.fs,Function.comp_def]

variable {fs : List Ident} {k : String} {st : St} {a b : Marks} {e : Expr}
  {n : Nat} {sp : Span} {w : Option Ty} {d : Nat}

structure Room (st : St) (k : String) (fs : List Ident) extends Active st k where
  fields : st.types[0]!.kind = .struct (boolFields fs)
  plain : st.plainFields = {}

def HasSelf (st : St) := st.body.hasSelf = true ∧ st.body.selfTy = .def_ 0

theorem field_hit {x : String} (h : x ∈ fs.map Ident.text) :
    (boolFields fs).find? (·.name == x) = some ⟨x,.bool⟩ := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    rw [boolFields,List.map_cons,List.find?_cons]
    by_cases he : f.text = x
    · simp [he]
    · simp only [beq_eq_false_iff_ne.mpr he]; exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm he))

private theorem ok_bind {α β : Type} {x : α} {f : α → Except Diag β} :
    (Except.ok x >>= f) = f x := rfl

theorem record_expr {t : Ty} (act : Active st k) (fr : b.free e.sp)
    (run : (exprBodyAt d e w).run (a.put st) = .ok ({ty := t},b.put st)) :
    (exprInnerAt (d+1) e w).run (a.put st) =
      .ok ({ty := t},(b.add st k e.sp t).put st) := by
  have fresh := act.slot fr
  rw [← act.save,exprInnerAt]
  dsimp only
  rw [StateT.run_bind, run, ok_bind]
  cases syn : (b.put st).synthetic <;>
    simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_set, pure_bind,
      fresh.record, fresh.mono, fresh.within, syn, Bool.false_or, Bool.true_and,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Check.unit,
      fresh.span, fresh.instanceKey, Pipeline.Surface.Tr.Fragment.saveType] <;> rfl

private theorem self_expr (h : Room st k fs) (self : HasSelf st) (fr : a.free sp) (d : Nat) :
    (exprAt (d+3) (.mk .selfValue sp) none).run (a.put st) =
      .ok ({ty := .def_ 0},(a.add st k sp (.def_ 0)).put st) := by
  rw [exprAt,StateT.run_bind,record_expr (e := .mk .selfValue sp) h.toActive fr (t := .def_ 0) (b := a),ok_bind]
  · rfl
  · rw [exprBodyAt] <;> try simp
    simp only [Expr.k,StateT.run_bind,StateT.run_get,pure_bind,
      show (a.put st).body.hasSelf = true from self.1,
      show (a.put st).body.selfTy = .def_ 0 from self.2]
    rfl

abbrev Rhs := List (Expr × Span)
def restAnd (d : Nat) (tail : Rhs) : Check.M V := do
  for (r, _) in tail do let _ ← exprAt d r (some .bool)
  return {ty := .bool}

def scanAnd (d : Nat) (args : Expr × Rhs) : Check.M V := do
  let _ ← exprAt d args.1 (some .bool)
  restAnd d args.2

theorem rest_cons (tail : Rhs)
    (run : (exprAt d e (some .bool)).run (a.put st) = .ok ({ty := .bool},b.put st)) :
    (restAnd d ((e,sp) :: tail)).run (a.put st) = (restAnd d tail).run (b.put st) := by
  simp only [restAnd,List.forIn_cons,StateT.run_bind,run,ok_bind,StateT.run_pure,pure_bind]

def Direct (st : St) (k : String) (e : Expr) (n : Nat) : Prop :=
  ∀ {a d w}, Clear a (liveSites e) → 6 * n ≤ d →
    (w = none ∨ w = some Ty.bool) →
    ∃ b, Saved k (liveSites e) (receivers e) a b ∧
      (exprAt (d+3) e w).run (a.put st) = .ok ({ty := .bool},b.put st)

def Flat (st : St) (k : String) (e : Expr) (n : Nat) : Prop :=
  ∀ {a d}, Clear a (liveSites e) → 6 * n ≤ d →
    ∃ b, Saved k (liveSites e) (receivers e) a b ∧ ∀ tail,
      (scanAnd (d+3) (chain.go .and e tail)).run (a.put st) =
        (restAnd (d+3) tail).run (b.put st)

theorem Direct.terminal (h : Direct st k e n)
    (stop : ∀ tail, chain.go .and e tail = (e,tail)) : Direct st k e n ∧ Flat st k e n := by
  refine ⟨h,?_⟩
  intro a d fr fuel
  obtain ⟨b,s,run⟩ := h fr fuel (.inr rfl)
  refine ⟨b,s,fun tail => ?_⟩
  rw [stop,scanAnd,StateT.run_bind,run,ok_bind]

theorem direct_step {x : ExprKind} {xs ys : List Span} (act : Active st k)
    (fresh : Clear a (sp :: xs)) (h : Saved k xs ys a b)
    (plain : ∀ z, x ≠ .set [z]) (want : w = none ∨ w = some Ty.bool)
    (run : (exprBodyAt (d+1) (.mk x sp) w).run (a.put st) = .ok ({ty := .bool},b.put st)) :
    ∃ c, Saved k (sp :: xs) ys a c ∧
      (exprAt (d+3) (.mk x sp) w).run (a.put st) = .ok ({ty := .bool},c.put st) := by
  refine ⟨_,h.more fresh st,?_⟩
  rw [← act.save]
  exact (fresh_bool_step (e := .mk x sp) (act.slot (h.root fresh)) plain want run).1

theorem flat_and {l r : Expr} {x y : Nat} (lhs : Flat st k l x) (rhs : Direct st k r y)
    (fr : Clear a (liveSites l ++ liveSites r)) (fuel : 6 * max x y ≤ d) :
    ∃ b, Saved k (liveSites l ++ liveSites r) (receivers l ++ receivers r) a b ∧
      ∀ tail, (scanAnd (d+3) (chain.go .and l ((r,sp)::tail))).run (a.put st) =
        (restAnd (d+3) tail).run (b.put st) := by
  obtain ⟨m,lm,left⟩ := lhs (d := d) fr.left (by omega)
  obtain ⟨b,mb,right⟩ := rhs (d := d) (lm.after fr) (by omega) (.inr rfl)
  exact ⟨b,lm.seq mb fr,fun tail => by rw [left,rest_cons tail right]⟩

theorem Direct.conj {l r : Expr} {x y : Nat} (act : Active st k) (lhs : Flat st k l x)
    (rhs : Direct st k r y) (p : Span) :
    Direct st k (.mk (.binary .and l r) p) (max x y + 1) ∧
    Flat st k (.mk (.binary .and l r) p) (max x y + 1) := by
  constructor
  · intro a d w fr fuel want
    obtain ⟨d,rfl⟩ : ∃ j, d = j+4 := ⟨d-4,by omega⟩
    rw [liveSites] at fr
    obtain ⟨b,h,scan⟩ := flat_and (d := d) (sp := p) lhs rhs fr.tail (by omega)
    rw [liveSites,receivers]
    apply direct_step act fr h (by simp) want
    rw [exprBodyAt] <;> try solve | rcases want with rfl | rfl <;> simp
    simp only [Expr.k]
    rw [binaryAt] <;> try solve | simp
    exact scan []
  · intro a d fr fuel
    rw [liveSites] at fr
    obtain ⟨b,h,scan⟩ := flat_and (d := d) (sp := p) lhs rhs fr.tail (by omega)
    rw [liveSites,receivers]
    refine ⟨b,⟨⟨?_,?_⟩,fun q hq => .tail _ (h.subset hq),h.hit⟩,?_⟩
    · exact fun q hq => h.empty q (fun m => hq (.tail _ m))
    · exact fun j q hq => h.read j q (fun m => hq (.tail _ m))
    · intro tail; rw [chain.go.eq_def]; exact scan tail

theorem direct_field {f : Ident} {i : Fin fs.length} (h : Room st k fs) (self : HasSelf st)
    (pos : position fs f.text = some i) (r s : Span) :
    Direct st k (.mk (.field (.mk .selfValue r) f) s) 1 := by
  intro a d w fr fuel want
  obtain ⟨d,rfl⟩ : ∃ j, d = j+3 := ⟨d-3,by omega⟩
  simp only [liveSites,receivers] at fr ⊢
  have leaf := (Saved.nil a k).record fr.tail st
  apply direct_step h.toActive fr leaf (by simp) want
  have mem := List.mem_map_of_mem (f := Ident.text) (fs.get_mem i)
  rw [position_name pos] at mem
  let b := a.add st k r (.def_ 0)
  have fields : (Check.structFields (.def_ 0)).run (b.put st) =
      .ok (some (0,boolFields fs),b.put st) := by
    simp only [Check.structFields,defOf,StateT.run_bind,StateT.run_get,pure_bind,
      StateT.run_pure,show (b.put st).types[0]!.kind = _ from h.fields]
    rfl
  have none : (b.put st).plainFields.getD (0,f.text) .none = .none := by
    rw [show (b.put st).plainFields = _ from h.plain]; simp
  rw [exprBodyAt] <;> try solve | rcases want with rfl | rfl <;> simp
  unfold b at fields none
  simp only [Expr.k,StateT.run_bind,self_expr h self (fr.tail.empty r (.head _)) d,
    ok_bind,fields,field_hit mem,StateT.run_get,pure_bind,none]
  rfl

theorem Reads.check {u x} (r : Reads fs u e x) (h : Room st k fs)
    (self : receivers e ≠ [] → HasSelf st) :
    Direct st k e (x.depth 1) ∧ Flat st k e (x.depth 1) := by
  induction r with
  | @lit w v s =>
    refine Direct.terminal ?_ (fun _ => by rw [chain.go.eq_def])
    intro a d w fr _ want
    simp only [liveSites,receivers] at fr ⊢
    apply direct_step h.toActive fr (Saved.nil a k) (by simp) want
    rw [exprBodyAt] <;> try solve | rcases want with rfl | rfl <;> simp
    rfl
  | @field i w r s f pos =>
    exact Direct.terminal (direct_field h (self (by simp [receivers])) pos r s)
      (fun _ => by rw [chain.go.eq_def])
  | @neg e x w s _ ih =>
    refine Direct.terminal ?_ (fun _ => by rw [chain.go.eq_def])
    intro a d w fr fuel want
    simp only [Term.depth] at fuel
    obtain ⟨d,rfl⟩ : ∃ j, d = j+3 := ⟨d-3,by omega⟩
    rw [liveSites] at fr
    rw [receivers] at self
    obtain ⟨b,save,run⟩ := (ih self).1 (d := d) fr.tail (by omega) (.inl rfl)
    rw [liveSites,receivers]
    apply direct_step h.toActive fr save (by simp) want
    rw [exprBodyAt] <;> try solve | rcases want with rfl | rfl <;> simp
    simp only [Expr.k,show (UnaryOp.not == .neg) = false by decide,
      Bool.false_eq_true,↓reduceIte,StateT.run_bind,run,ok_bind]
    rfl
  | @conj b a x y w s _ _ l r =>
    simp only [receivers,ne_eq,List.append_eq_nil_iff] at self
    exact Direct.conj h.toActive (l (fun ne => self (fun both => ne both.1))).2
      (r (fun ne => self (fun both => ne both.2))).1 s

run_cmd Induction.audit ``Reads.check
#print axioms Reads.check

end F0029.B0
