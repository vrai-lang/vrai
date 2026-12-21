import ReceiverProjection
import PassProduction

/- Declaration facts before any action or global has been compiled. -/
namespace B1.V1.SetupProof
open Surface F0029 Receiver

-- Width narrows Lex.column: direct, inclusive, nonnegative literal bounds.
inductive Direct : TypeExpr → Lex.Kind → Prop
  | flag (x p t : Span) : Direct (.mk (.path ⟨[⟨"Bool",x⟩],p⟩ []) t) .flag
  | int (x p t : Span) : Direct (.mk (.path ⟨[⟨"Int",x⟩],p⟩ []) t) .int
  | range (a b : Int) (x y t : Span) (ok : 0 ≤ a ∧ a ≤ b ∧ b ≤ 9223372036854775807) :
      Direct (.mk (.range (.mk (.int a) x) (.mk (.int b) y) true) t) .int

private theorem named {n t} (ok : B0.namedType n t = true) :
    ∃ x p s, t = .mk (.path ⟨[⟨n,x⟩],p⟩ []) s := by
  unfold B0.namedType at ok
  split at ok <;> try contradiction
  exact ⟨_,_,_,by rw [← eq_of_beq ok]⟩

private theorem fromWidth {t w} (hit : width t = some w) : ∃ k, Direct t k := by
  unfold width at hit
  split at hit
  · split at hit <;> try contradiction
    exact ⟨_,.range _ _ _ _ _ (by assumption)⟩
  · split at hit <;> try contradiction
    next ok =>
      unfold Lex.scalar at ok
      split at ok
      · next h =>
        obtain ⟨_,_,_,rfl⟩ := named h
        exact ⟨_,.int ..⟩
      · split at ok <;> try contradiction
        next h =>
          obtain ⟨_,_,_,rfl⟩ := named h
          exact ⟨_,.flag ..⟩

theorem Direct.lex {t k} (d : Direct t k) : Lex.column t = some k := by
  cases d with
  | flag | int => rfl
  | range a b x y t ok =>
    have la : Lex.fits a = true := by unfold Lex.fits; exact decide_eq_true (by omega)
    have lb : Lex.fits b = true := by unfold Lex.fits; exact decide_eq_true (by omega)
    simp [Lex.column,Lex.number,la,lb,guard,ok.2.1]

theorem Direct.typed {t k} (d : Direct t k) (ctx : SourceSem.Ctx) :
    HasType k (SourceSem.ofType ctx t) := by
  cases d with
  | flag => exact .flag
  | int => exact .int
  | range a b x y t ok =>
    have la : SourceSem.inRange a = true := by
      simp only [SourceSem.inRange,SourceSem.minI64,SourceSem.maxI64,Bool.and_eq_true]
      constructor <;> apply decide_eq_true <;> omega
    have lb : SourceSem.inRange b = true := by
      simp only [SourceSem.inRange,SourceSem.minI64,SourceSem.maxI64,Bool.and_eq_true]
      constructor <;> apply decide_eq_true <;> omega
    rw [SourceSem.ofType,SourceSem.ofTypeAt]
    simp only [SourceSem.boundOf,SourceSem.literalInt,la,lb,ite_true]
    exact .range a b

def make (f : FieldDecl) : Column := ⟨f,(Lex.column f.ty).getD .flag⟩
def columns (st : StructItem) : Columns := st.fields.map make

theorem decls (st : StructItem) : (columns st).map Column.decl = st.fields := by
  simp [columns,make,Function.comp_def]

private theorem measured {fs : List FieldDecl} {ws}
    (hit : fs.mapM (fun f => width f.ty) = some ws) :
    ws.length = fs.length ∧ ∀ c ∈ fs.map make, Direct c.decl.ty c.kind := by
  induction fs generalizing ws with
  | nil => simp_all
  | cons f fs ih =>
    rw [List.mapM_cons] at hit
    obtain ⟨_,a,tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,b,last⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj last
    obtain ⟨len,rest⟩ := ih b
    obtain ⟨k,ok⟩ := fromWidth a
    refine ⟨by simp [len],List.forall_mem_cons.mpr ⟨?_,rest⟩⟩
    simpa [make,ok.lex] using ok

theorem measuredFields {g c h q} (s : Formed g c h q) (room : Within q.cost) :
    (∀ a ∈ columns h.state, Direct a.decl.ty a.kind) ∧
    (columns h.state).length + 2 ≤ limits.layout ∧ q.cost.ranges ≤ limits.ranges := by
  have hit := s.counted
  simp only [costs,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,widths,_,_,_,_,eq⟩ := hit
  obtain ⟨len,ds⟩ := measured widths
  refine ⟨ds,?_,room.2.1⟩
  have size := room.1
  rw [← eq] at size
  simpa [columns,total,len] using size

end B1.V1.SetupProof
