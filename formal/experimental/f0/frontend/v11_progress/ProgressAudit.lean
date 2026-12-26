import SymAudit

/-! Dependencies shared by the standalone proof, the driver and the review index.
    The symbolic audit checks the safety reader, induction and absence of writers and closures as well. -/
namespace ProgressAudit
open Lean

def progress : List Name :=
  [`ProgressStatementV11.claim, `TemporalStatementV11.claim, `F0.V11.readT, `F0.V11.answers,
   `F0.V11.Fairness.Fair, `F0.V11.Progress.proved, `F0.V11.Progress.holds_of, `F0.V11.Progress.asks,
   `F0.V11.Progress.dutiesOf, `F0.V11.Progress.duty_sat, `F0.V11.Progress.serves,
   `F0.V11.Progress.Helped.eventually, `F0.V11.Progress.measured, `F0.V11.Progress.entry_sound,
   `F0.V11.Progress.served_sound, `F0.V11.Progress.answered_sound, `F0.V11.Progress.pair_sound]

def steps : List Name := [`F0.V11.Sym.safeS, `F0.V11.Sym.edge_sound, `F0.V11.readS]

def response : List Name :=
  [`F0.V11.Fairness.Fair, `F0.V11.judgedOfT, `F0.V11.fairnessOf,
   `F0.V11.Progress.served_sound, `F0.V11.Progress.answered_sound, `F0.V11.Progress.Filter.read,
   `F0.V11.Progress.Filter.proved, `F0.V11.Progress.Filter.Service.continues, `F0.V11.Progress.Filter.responds,
   `F0.V11.Progress.Filter.admitted_sound, `F0.V11.Progress.Filter.first_sound, `F0.V11.Progress.Filter.change_sound]

end ProgressAudit
