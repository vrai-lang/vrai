import FamilyBodyEntry

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)
open Pipeline.Surface.Tr.Fragment (Schema RecordScope leaveBody checkBody bodyLoop bodyLoop_nil headers)

/-- The subset of mutable state used by ordinary record bodies. All
declaration tables, the model, pending queue and lexical scope stay fixed. -/
structure Log where
  monoDone : List Nat
  patterns : Std.HashMap (Nat × Nat × Nat) Ty
  typed : Array (String × Span × Ty)
  types : Std.HashMap (Nat × Nat × Nat) Ty
  resolutions : Std.HashMap (Nat × Nat × Nat) Res
  clashes : Std.HashSet (Option String × Nat × Nat × Nat)
  refs : Std.HashMap String (List String)
  stepped : Std.HashMap String (List String)

def capture (s : St) : Log :=
  ⟨s.monoDone,s.patTy,s.typed,s.tyAt,s.resAt,s.resClash,s.refs,s.stepped⟩

def putLog (s : St) (l : Log) : St :=
  {s with
    monoDone := l.monoDone, patTy := l.patterns,
    typed := l.typed, tyAt := l.types, resAt := l.resolutions, resClash := l.clashes,
    refs := l.refs, stepped := l.stepped}

theorem put_capture (s : St) : putLog s (capture s) = s := rfl

def Log.edge (l : Log) (caller callee : String) (step : Bool) : Log :=
  {l with refs := l.refs.insert caller (l.refs.getD caller [] ++ [callee])
          stepped := if step then l.stepped.insert caller (l.stepped.getD caller [] ++ [callee])
            else l.stepped}

theorem edge_lookup (l : Log) (caller callee : String) (step : Bool) (x : String) :
    (l.edge caller callee step).refs.getD x [] =
      l.refs.getD x [] ++ (if caller = x then [callee] else []) := by
  by_cases h : caller = x
  · subst caller
    simp [Log.edge,Std.HashMap.getD_eq_getD_getElem?]
  · simp [Log.edge,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_insert,h]

structure Start (owner : Schema) (ns : Names) (id : Nat) (hs : List Header) (t : St) : Prop where
  scope : RecordScope owner id t
  root : Root t
  unitSize : t.units.size = 1
  plain : t.units[0]!.file.items.all (Methods.simple owner) = true
  list : t.units[0]!.file.items.flatMap headers = hs
  valid : hs.all (Methods.valid owner ns) = true
  args : hs.all (fun h => argumentsOK h.2) = true
  empty : t.pending = []
  outside : t.within = none

/-- Each successful block carries its own evidence about what was
written. The next block receives the resulting tables, including all
prior type recordings. -/
inductive Visits (ns : Names) (id : Nat) (t : St) :
    List Header → Log → Log → Prop where
  | nil (l) : Visits ns id t [] l l
  | cons {h hs l mid last}
      (body : (checkBody id h.2).run (enterBody ns id h (putLog t l)) =
        .ok ((), putLog (enterBody ns id h t) mid))
      (rest : Visits ns id t hs mid last) : Visits ns id t (h :: hs) l last

theorem define_bodies {owner ns id hs s t last}
    (a : Tables ns id hs s t) (b : Start owner ns id hs t)
    (visits : Visits ns id t hs (capture t) last) :
    defineCallables.run t = .ok ([],putLog t last) ∧ Preserved t (putLog t last) := by
  have walk (xs : List Header) (sub : xs ⊆ hs) (l u : Log) (v : Visits ns id t xs l u) :
      (bodyLoop xs []).run (putLog t l) = .ok ([],putLog t u) := by
    induction v with
    | nil l => exact bodyLoop_nil _ [] b.empty
    | @cons h tail l mid last body _ ih =>
      have root : RecordScope owner id (putLog t l) :=
        ⟨⟨b.scope.plain.cur,b.scope.plain.root,b.scope.plain.subs,b.scope.plain.structs,
          b.scope.plain.types⟩,b.scope.other,b.scope.hit,b.scope.layout⟩
      have mem := sub (show h ∈ h :: tail from .head _)
      rw [body_cons root (List.all_eq_true.mp b.valid _ mem)
        (List.all_eq_true.mp b.args _ mem) (a.installed _ mem).1 body]
      have back : {leaveBody (putLog t l) (putLog (enterBody ns id h t) mid) with cur := 0} =
          putLog t mid := by
        unfold leaveBody putLog enterBody
        dsimp only
        rw [← b.root.cur,← b.outside,← b.root.synthetic]
      rw [back]
      exact ih (fun _ hx => sub (.tail _ hx))
  have root : Root (putLog t last) :=
    ⟨b.root.cur,b.root.root,b.root.uses,b.root.record,b.root.mono,b.root.synthetic,b.root.dispatch⟩
  refine ⟨?_,root,rfl,rfl,rfl,b.empty⟩
  rw [single_loop b.scope b.unitSize (fun i hi => (Methods.simple_item
    (List.all_eq_true.mp b.plain i hi)).1),b.list]
  exact walk hs (List.Subset.refl _) _ _ visits

run_cmd Induction.audit ``define_bodies

def recursionOK (hs : List Header) (out : String → List String) (fuel : Nat) :=
  hs.all (fun h => Safe out (headerKey h) fuel [] (out (headerKey h)))

theorem accept {owner ns id hs s t last h}
    (a : Tables ns id hs s t) (b : Start owner ns id hs t)
    (goals : Targets ns id hs h) (entries : s.model.entries = h.entries)
    (one : h.more = []) (req : h.tail ≠ .plain)
    (visits : Visits ns id t hs (capture t) last)
    (out : String → List String) (graph : ∀ x, last.refs.getD x [] = out x)
    (fuel : Nat) (bounded : fuel ≤ checkDepth) (safe : recursionOK hs out fuel = true) :
    Accepted hs h s t (putLog t last)
      (lowered id (putLog t last) h.init h.next h.invs) := by
  obtain ⟨checked,keep⟩ := define_bodies a b visits
  exact complete a goals entries one req checked keep
    (acyclic_of_headers a keep.calls out (funext graph) fuel bounded safe)

run_cmd Induction.audit ``accept

end F0029.Family.Decl
