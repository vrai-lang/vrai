import SemQuote
import Canonical

elab "inputGraph% " name:str : term => do
  SourceSem.quoteGraph (← IO.FS.readFile name.getString)

namespace F0.Canonical

def matchGap (g : Surface.Graph) (m : String) : Bool :=
  match read g m with
  | .error (.gap (.frame "match admission")) => true
  | _ => false

end F0.Canonical
