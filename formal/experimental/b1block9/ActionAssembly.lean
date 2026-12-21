import ActionRoots
import B1RecordRun

namespace B1.V1.Actions
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {table : Table} {pre : List Pass.Entry} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
  {n m d fuel : Nat} {v : Lex.Value} {q : Size} {e : Expr}

open Assembly

private theorem input {init}
    (names : (cs.map Column.key).all B0.identifier = true)
    (a : World cs ctx l env table pre) (r : env.receiver = !init)
    (free : init = true → env.vars = []) (h : Runtime (mode cs init) env.vars ctx l s ρ) :
    Input cs ctx l env init s ρ := by
  refine ⟨⟨a.schema,names,a.fields,a.owner⟩,r,h.locals,?_,?_⟩
  · rintro rfl
    exact ⟨free rfl,h.2⟩
  · rintro rfl
    exact h

private theorem visible {init Γ} (r : env.receiver = !init)
    (scope : ContextOK (mode cs init) env.vars Γ) : Visible cs env Γ := by
  cases init
  · exact ⟨scope.locals,fun _ => scope.self⟩
  · exact ⟨scope,by simp [r]⟩

theorem children {init r} (a : World cs ctx l env table pre) :
    Children cs ctx l env init table n m true r := by
  intro _ x e _ s ρ σ v z fields lex cost rel room w safe
  obtain ⟨t,compiled⟩ := Receiver.compile (mode := .method cs) a.lib fields lex cost
    rel.runtime room safe
  refine ⟨t,compiled.read,?_,(compiled.uniform rel.runtime).run []⟩
  intro Γ scope Φ
  obtain ⟨u,shape,ev,_⟩ := compiled.infer scope Φ
  exact ⟨u,shape,⟨ev⟩⟩

private theorem outcomes {res out} (ok : Outcome cs ctx.frame.state.name.text res out) :
    Agrees cs ctx (.ofRes res) out := by
  cases ok with
  | ok σ same => exact ⟨[σ],by simpa using same,rfl,rfl⟩
  | fault => exact ⟨[],by simp,rfl,rfl⟩

theorem assembled {g c h candidate} (formed : Formed g c h candidate) :
    Records (SetupProof.columns h.state) ctx table pre := by
  intro l env init s ρ e n m v q a r free rel lex fee room
  obtain ⟨lit,rfl⟩ := Assembly.shape lex
  obtain ⟨ts,plan,run⟩ := Assembly.agreement
    (input (Assembly.legal formed) a r free rel) lex fee room (children a)
  refine ⟨_,plan.read,?_,?_⟩
  · intro Γ scope
    obtain ⟨ev,_⟩ := plan.check (visible r scope)
    exact ⟨ev⟩
  · exact fun j enough depth => outcomes (run j enough depth)

end B1.V1.Actions
