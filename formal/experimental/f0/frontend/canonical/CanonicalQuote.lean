import SemQuote
import Canonical

elab "inputGraph% " name:str : term => do
  SourceSem.quoteGraph (← IO.FS.readFile name.getString)

namespace F0.Canonical

/-- Why admission refused a selection, if it did. -/
def refusal (g : Surface.Graph) (m : String) : Option String :=
  match read g m with
  | .error (.admission why) => some why
  | _ => none

def matchGap (g : Surface.Graph) (m : String) : Bool :=
  match read g m with
  | .error (.gap (.frame "match admission")) => true
  | _ => false

end F0.Canonical
