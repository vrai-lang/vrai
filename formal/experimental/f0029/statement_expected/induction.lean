/- Reviewed reference statements (#577), written apart from the endpoints.
The generic lemmas and the transfer every induction strategy issues through. -/
namespace StatementReference
open F0029.Machine F0029.Induction

def «F0029.Induction.conclude» : Prop :=
  ∀ {g : _root_.Surface.Graph} {name : String} (c : Checked g name) {repr : TypedTLA.Val → Prop},
    g.models.contains name = true → Initialization c repr → Preservation c repr →
      Safety c repr → Result c

def «F0029.Driver.projectResult» : Prop :=
  ∀ {g : _root_.Surface.Graph} {name : String} {h : _root_.Surface.Graph}
    (target : Checked g name) (strong : Checked h name),
    g.models.contains name = true →
    target.source.load = strong.source.load →
    target.source.assumptions = strong.source.assumptions →
    target.source.initial = strong.source.initial →
    target.source.successors = strong.source.successors →
    target.source.frame.header.deadlock = strong.source.frame.header.deadlock →
    (∀ v, ∃ rest, strong.source.observations v = target.source.observations v ++ rest) →
    Result strong → Result target

def «F0029.Induction.Run.transfer» : Prop :=
  Result F0029.Induction.Run.checked → Result F0029.Induction.Run.target

def «F0029.Induction.Run.certified» : Prop := Result F0029.Induction.Run.target

end StatementReference
