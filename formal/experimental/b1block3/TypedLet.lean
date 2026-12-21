import TypedParams

namespace B1.V1
open Surface F0029

def localLet (x : Ident) (p q r : Span) (e : Expr) : Stmt :=
  .let_ (.mk (.path ⟨[x],p⟩) q) none e r

variable {bs : Lex.Names} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {l : Machine.Layout}

-- Derive the producer update for an unannotated let. In particular the
-- old hint disappears even if the new initializer carries no hint.
theorem Typed.bindOne (a : Typed bs s ρ l) {x : Ident} (ok : Lex.allowed x.text = true)
    (p q r : Span) {read : Machine.Reader} {recv names e v}
    (visit : read l recv names none e = some v) :
    Machine.localBindings read l recv names [localLet x p q r e] =
      some (push l x.text (Machine.hint l e),x.text :: names,[(x.text,v)]) := by
  obtain ⟨name,ne⟩ := a.variable ok
  simp at ne
  simp [Machine.localBindings,localLet,visit,name,Machine.distinct,ne,guard,push]

theorem push_names (l : Machine.Layout) (x : String) (h) :
    (push l x h).scalarNames = l.scalarNames.filter (· != x) := by
  simp only [push,Machine.Layout.shadow,Machine.Layout.scalarNames]
  induction l.scalarParams with
  | nil => rfl
  | cons p ps ih =>
    cases p
    simp only [List.map_cons,List.filter_cons]
    split <;> simp_all

-- The old value-only relation permits a source gap on two integer reads.
-- With a literal on either side, this control would no longer discriminate.
theorem missing_type (ctx : SourceSem.Ctx) (x : Ident) (ok : Lex.allowed x.text = true)
    (p q r : Span) (n : Nat) (v : Int) :
    let env := SourceSem.Env.bind ⟨[],none,[]⟩ x.text (.int v) none
    let ρ := TypedTLA.ValEnv.extend (fun _ => none) x.text (.int v)
    let e := Raw.path x p q
    Aligned [⟨x.text,x.span,.int⟩] env ρ ∧
    SourceSem.support ctx env (n+1) (.mk (.binary .sub e e) r) =
      some (.construct "set difference" r) ∧
    ∀ layout, ¬Typed [⟨x.text,x.span,.int⟩] env ρ layout := by
  refine ⟨Aligned.empty.cons ok (.int v) none,?_,?_⟩
  · simp [SourceSem.support,SourceSem.tyOf,Raw.path,SourceSem.Env.bind,SourceSem.Ident.lookup]
  · intro layout a
    obtain ⟨t,hit,ty⟩ := a.source (x := x.text) (b := ⟨x.text,x.span,.int⟩)
      (by simp [Lex.lookup])
    simp [SourceSem.Env.bind,SourceSem.Ident.lookup] at hit
    subst t
    cases ty

end B1.V1
