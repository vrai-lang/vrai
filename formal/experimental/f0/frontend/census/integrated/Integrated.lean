import Compatibility
import ModuleResolve
import ModelCompose

namespace Frontend.Integrated
open Surface

-- Ordinary single units have no module work. In particular do not run
-- inheritance twice or subject these to the linker's narrower grammar.
def modules : Stage := fun g m => do
  if let [f] := g.files then
    unless f.ast.items.any (fun | .spec .. | .use .. => true | _ => false) do
      return g
  match F0.Modules.resolve g m with
  | .ok r => return r.graph
  | .error e => throw ("modules: " ++ e)

def models : Stage := fun g m =>
  match F0.Models.compose g m .rust with
  | .ok c => .ok c.flatten
  | .error e => .error ("models: " ++ reprStr e)

abbrev read := pipeline modules models

def Safe (g : Graph) (m : String) : Prop :=
  ∃ p, read g m = .ok p ∧ SourceSem.Safe p.graph m

def graph (g : Graph) (m : String) : Graph := ((read g m).toOption.map (·.graph)).getD g

theorem establish (g m) (ok : (read g m).toOption.isSome)
    (safe : SourceSem.Safe (graph g m) m) : Safe g m := by
  unfold graph at safe
  cases h : read g m with
  | error e => simp [h, Except.toOption] at ok
  | ok p => exact ⟨p,h,by simpa [h, Except.toOption] using safe⟩

theorem canonical {g m} (safe : Safe g m) :
    ∃ linked c, modules g m = .ok linked ∧ F0.Models.compose linked m .rust = .ok c ∧
      ViewSafe c.flatten m := by
  obtain ⟨p,h,s⟩ := safe
  obtain ⟨l,t,hl,ht,hp⟩ := pipeline_success h
  unfold models at ht
  split at ht <;> try contradiction
  rename_i c hc
  cases ht
  exact ⟨l,c,hl,hc,p,hp,s⟩

end Frontend.Integrated
