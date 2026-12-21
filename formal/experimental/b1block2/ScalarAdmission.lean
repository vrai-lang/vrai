import ScalarCosts

namespace B1.V1
open Surface

-- Explicit source-policy witness. Header additionally checks the option
-- grammar and uniqueness. The original layout keeps absent and true apart.
def policy (g : Graph) : Bool :=
  g.files.all fun file => file.ast.items.all fun
    | .model m => m.entries.all fun
      | .set k (.mk (.bool false) _) _ => k.text != "deadlock"
      | _ => true
    | _ => true

def names (h : Header) : Bool :=
  !["Self","Bool","Int","Nat","Map","Set","Seq","Option"].contains h.state.name.text

structure Candidate where
  reading : Reading
  cost : Cost

/-- Independent, bounded formation on the original graph and invocation.
    No ordinary acceptance, lowering, engine outcome or evaluation premise. -/
structure Formed (g : Graph) (c : Scope.Invocation) (h : Header) (q : Candidate) : Prop where
  entry : g.entry ≠ ""
  selected : g.models = [c.model]
  enabled : policy g = true
  original : header g c = some h
  owner : names h = true
  counted : costs h = some q.cost
  lexical : Lex.resolveAll (schedule h) = some q.reading.uses
  layout : h.layout c = some q.reading.layout
  positions : ordered q.reading.layout = true

def Spec (g : Graph) (c : Scope.Invocation) (q : Candidate) : Prop :=
  (∃ h, Formed g c h q) ∧ Within q.cost

def Eligible (g : Graph) (c : Scope.Invocation) := ∃ q, Spec g c q

def read (g : Graph) (c : Scope.Invocation) : Option Candidate := do
  guard (g.entry != "" && g.models == [c.model] && policy g)
  let h ← header g c
  guard (names h)
  let s ← costs h
  let refs ← Lex.resolveAll (schedule h)
  let l ← h.layout c
  guard (ordered l)
  return ⟨⟨l,refs⟩,s⟩

def classify (g : Graph) (c : Scope.Invocation) : Option Candidate :=
  (read g c).filter (fun q => within q.cost)

theorem guard_ok {b : Bool} {u : Unit} : (guard b : Option Unit) = some u ↔ b = true := by
  cases b <;> cases u <;> decide

theorem read_iff {g c q} : read g c = some q ↔ ∃ h, Formed g c h q := by
  simp only [read,bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok]
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,Option.some.injEq]
  constructor
  · rintro ⟨_,⟨⟨entry,model⟩,enabled⟩,h,orig,_,owner,s,cost,refs,lex,l,layout,_,ord,rfl⟩
    exact ⟨h,entry,model,enabled,orig,owner,cost,lex,layout,ord⟩
  · rintro ⟨h,d⟩
    exact ⟨(),⟨⟨d.entry,d.selected⟩,d.enabled⟩,h,d.original,(),d.owner,q.cost,d.counted,
      q.reading.uses,d.lexical,q.reading.layout,d.layout,(),d.positions,rfl⟩

theorem classify_iff {g c q} : classify g c = some q ↔ Spec g c q := by
  rw [classify,Option.filter_eq_some_iff,read_iff,within_iff]
  rfl

theorem eligible_iff {g c} : (classify g c).isSome = true ↔ Eligible g c := by
  simp only [Eligible,Option.isSome_iff_exists, classify_iff]

theorem independent (g : Graph) (c : Scope.Invocation) (xs : List (String × Option String)) :
    classify {g with lowered := xs} c = classify g c := rfl

end B1.V1
