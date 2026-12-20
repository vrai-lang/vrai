import InstanceNames

/- Replay the first production pass in source order, across every unit.
The checked table retains the production IDs, unit numbers and alias
targets. Restrict this pass to monomorphic declarations. -/
namespace F0029.Instance.Names
open _root_.Surface _root_.Surface.Check
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option Elab.async false

abbrev Progress := Pending × Book

def gather (g : Pending) : ModelEntry → Option Pending
  | e@(.atoms x ..) =>
    if (g.lookup x.text).isSome then none else some (g ++ [(x.text,e)])
  | _ => some g

def advance (s : St) (p : Progress) : Item → Option Progress
  | .struct r => do
    if r.typeParams.isEmpty && free s r.name p.2 then
      return (p.1,allocate s r.name (.struct []) p.2)
    else none
  | .type t => do
    if !(t.typeParams.isEmpty && free s t.name p.2) then none else
    match t.def_ with
    | .variant _ => return (p.1,allocate s t.name (.variant []) p.2)
    | .alias te => return (p.1,put s t.name (.alias te s.cur) p.2)
    | .atoms =>
      if s.cur != 0 then
        let (te,u) ← fromParent s t.name
        return (p.1,put s t.name (.alias te u) p.2)
      else
        let some (.atoms _ xs _) := p.1.lookup t.name.text | none
        return (p.1.filter (·.1 != t.name.text),labels s t.name xs p.2)
  | _ => some p

def enter (s : St) (p : Progress) (i : Nat) : Option Progress :=
  s.units[i]!.file.items.foldlM (advance {s with cur := i}) p

def build (s : St) (b : Book) : Option Book := do
  let g ← s.model.entries.foldlM gather []
  let ([],out) ← (List.range s.units.size).foldlM (enter s) (g,b) | none
  return out

def Correct (step : Step) : Prop :=
  ∀ s i g b out, Book.Exact b → advance s (g,b) i = some out →
    (step i g).run (b.view s) = .ok (.yield out.1,out.2.view s) ∧ out.2.Exact

theorem iterate {α : Type} {s : St} {next : Progress → α → Option Progress}
    {step : α → Pending → Check.M (ForInStep Pending)}
    (act : ∀ i g b out, Book.Exact b → next (g,b) i = some out →
      (step i g).run (b.view s) = .ok (.yield out.1,out.2.view s) ∧ out.2.Exact)
    {xs g b out} (a : Book.Exact b)
    (ok : List.foldlM next (g,b) xs = some out) :
    (forIn xs g step).run (b.view s) = .ok (out.1,out.2.view s) ∧ out.2.Exact := by
  induction xs generalizing g b with
  | nil => cases ok; exact ⟨rfl,a⟩
  | cons i xs ih =>
    rw [List.foldlM_cons] at ok
    cases e : next (g,b) i with
    | none => simp [e] at ok
    | some p =>
      rw [e] at ok
      obtain ⟨run,h⟩ := act _ _ _ _ a e
      rw [List.forIn_cons,StateT.run_bind,run]
      exact ih h ok

theorem withinUnit {α : Type} (s : St) (b c : Book) (i : Nat)
    (act : Check.M α) (v : α)
    (run : act.run (b.view {s with cur := i}) = .ok (v,c.view {s with cur := i})) :
    (inUnit i act).run (b.view s) = .ok (v,c.view s) := by
  have success (k : Diag → Check.M α) :
      (tryCatch act k).run (b.view {s with cur := i}) = pure (v,c.view {s with cur := i}) := by
    change tryCatch (act.run _) (fun d => (k d).run _) = _
    rw [run]
    rfl
  simp only [inUnit,StateT.run_bind,StateT.run_get,StateT.run_modify,StateT.run_pure,
    pure_bind',show {(b.view s) with cur := i} = b.view {s with cur := i} from rfl,success]
  rfl

private theorem collect {read : ModelEntry → Pending → Check.M (ForInStep Pending)}
    (act : ∀ e g next, gather g e = some next → read e g = pure (.yield next))
    {xs g out} (ok : List.foldlM gather g xs = some out) :
    forIn xs g read = pure out := by
  induction xs generalizing g with
  | nil => cases ok; rfl
  | cons e xs ih =>
    rw [List.foldlM_cons] at ok
    cases h : gather g e with
    | none => simp [h] at ok
    | some q =>
      rw [List.forIn_cons,act e _ _ h]
      rw [h] at ok
      exact ih ok

theorem declare {s : St} {b out : Book} (a : b.Exact) (ok : build s b = some out) :
    declareTypes.run (b.view s) = .ok ((),out.view s) ∧ out.Exact := by
  obtain ⟨g,inputs,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨pending,c⟩,done,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases pending <;> try contradiction
  cases eq
  unfold declareTypes
  rw [StateT.run_bind,StateT.run_get,pure_bind']
  dsimp only
  generalize entryEq : (fun (e : ModelEntry) (g : Pending) => _) = read
  have collected : forIn s.model.entries ([] : Pending) read = pure g := by
    apply collect _ inputs
    intro e q next h
    rw [← entryEq]
    cases e <;> try (cases h; rfl)
    simp only [gather] at h
    split at h <;> try contradiction
    rename_i no
    cases h
    simp only [no]
    rfl
  rw [show (b.view s).model = s.model from rfl,collected,StateT.run_bind,StateT.run_pure,
    pure_bind',StateT.run_bind,StateT.run_get,pure_bind']
  dsimp only
  generalize stepEq : (fun (i : Item) (g : Pending) => _) = step
  have act : Correct step := by
    intro r i pending book next scope valid
    rw [← stepEq]
    cases i <;> try (cases valid; exact ⟨rfl,scope⟩)
    · rename_i t
      cases hp : t.typeParams <;> cases fresh : free r t.name book <;>
        simp [advance,hp,fresh] at valid
      cases hc : t.def_ <;> simp only [hc] at valid
      · split at valid
        · rename_i home
          have zero : (r.cur != 0) = false := by simp [home]
          split at valid <;> try contradiction
          rename_i _ xs _ found
          cases valid
          obtain ⟨builtin,absent⟩ := Names.fresh scope fresh
          refine ⟨?_,put_exact scope r t.name (.def_ book.types.size)⟩
          simp only [key] at absent
          simp only [hp,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte,hc,zero,
            found,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind',q,Check.unit,
            pushType,declareTypeName,StateT.run_modify,builtin,absent,Book.view]
          rw [Family.Decl.atom_loop book.types.size]
          · rfl
          · rintro ⟨_,_⟩ _
            rfl
        · rename_i away
          have neq : (r.cur != 0) = true := by simp [away]
          obtain ⟨⟨te,u⟩,found,eq⟩ := Option.bind_eq_some_iff.mp valid
          cases eq
          simp only [hp,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte,
            hc,StateT.run_bind,StateT.run_get,pure_bind',show (book.view r).cur = r.cur from rfl,
            neq,parent book found,pure_bind']
          exact alias scope fresh te u pending
      · cases valid
        simp only [hp,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte,hc]
        exact ordinary scope fresh (.variant []) pending
      · cases valid
        simp only [hp,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte,hc,
          StateT.run_bind,StateT.run_get,pure_bind']
        exact alias scope fresh _ r.cur pending
    · rename_i r'
      cases hp : r'.typeParams <;> cases fresh : free r r'.name book <;>
        simp [advance,hp,fresh] at valid
      cases valid
      simp only [hp,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      exact ordinary scope fresh (.struct []) pending
  generalize visitEq : (fun (i : Nat) (g : Pending) => _) = visit
  have unitStep : ∀ i g b p, Book.Exact b → enter s (g,b) i = some p →
      (visit i g).run (b.view s) = .ok (.yield p.1,p.2.view s) ∧ p.2.Exact := by
    intro i p book next exactBook success
    obtain ⟨loop,keep⟩ := iterate (act {s with cur := i}) exactBook success
    refine ⟨?_,keep⟩
    rw [← visitEq,StateT.run_bind,withinUnit s book next.2 i _ next.1]
    · rfl
    · rw [StateT.run_bind,Check.unit,StateT.run_bind,StateT.run_get,pure_bind',
        StateT.run_pure,pure_bind',StateT.run_bind]
      erw [loop]
      rfl
  obtain ⟨finished,keep⟩ := iterate unitStep a done
  refine ⟨?_,keep⟩
  rw [StateT.run_bind,show (b.view s).units = s.units from rfl,finished]
  rfl

end F0029.Instance.Names
