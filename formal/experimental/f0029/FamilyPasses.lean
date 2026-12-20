import ParametricInput
import FamilyTableControls

/- One template for every selected model. Only the source inventory is
computed. Neither the production passes nor their state are reduced here. -/
namespace F0029.Induction.Run
open _root_.Surface Family.Decl

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

def rootFile (xs : List Ident) :=
  (withLabels xs).files.head (of_decide_eq_true (by kernel_rfl))

def rootModel (xs : List Ident) :=
  (Frame.named (rootFile xs).ast.items request.2).head (of_decide_eq_true (by kernel_rfl))

def initial (xs : List Ident) := Family.start (withLabels xs) (rootFile xs) (rootModel xs)

def schema : Plan :=
  (Family.Decl.plan header.carrier.text (rootFile header.labels).ast.items).get (by kernel_rfl)

def populatedTypes (xs : List Ident) :=
  schema.result (rootFile xs).ast.items xs (initial xs)

theorem typedAt (xs : List Ident) :
    Typed schema.names (initial xs) (populatedTypes xs) := by
  exact type_passes (g := withLabels xs) (f := rootFile xs) (m := rootModel xs)
    (p := schema) {header with labels := xs} (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)

theorem typeIdentity (n m : Nat) (x : String) :
    (populatedTypes (labels n)).names.get? x = (populatedTypes (labels m)).names.get? x :=
  (typedAt _).same_names (typedAt _) x

theorem selectedTypes (n : Nat) (pos : 0 < n) :
    let s := initial (labels n)
    let last := populatedTypes (labels n)
    Check.checkModelInfo (graphAt n) request.2 true false = Family.finish s ∧
    typePasses.run s = .ok ((),last) ∧
    last.model = s.model ∧ last.model.entries = (instanceAtSize n pos).source.frame.header.entries := by
  have a := typedAt (labels n)
  have ready : Family.Plain (graphAt n) request.2 (rootFile (labels n)) (rootModel (labels n)) :=
    ⟨of_decide_eq_true (by kernel_rfl),by kernel_rfl,by kernel_rfl,by kernel_rfl,
      of_decide_eq_true (by kernel_rfl),by kernel_rfl,by kernel_rfl⟩
  have resolved := Family.resolve (m := rootModel (labels n)) (name := request.2)
    ready.unique (by kernel_rfl) (by kernel_rfl) ready.slots
  have model : (populatedTypes (labels n)).model = (initial (labels n)).model := by
    rw [a.frame]
  exact ⟨ready.checker (by kernel_rfl) (by kernel_rfl) resolved,a.success,model,
    (congrArg Check.ResolvedModel.entries model).trans (by kernel_rfl)⟩

#print axioms selectedTypes
run_cmd audit ``typedAt
run_cmd audit ``typeIdentity
run_cmd audit ``selectedTypes

open Pipeline.Surface.Tr.Fragment (Schema RecordScope headers headerKey)

def ownerSchema : Schema := ⟨header.init.owner.text,[],[]⟩

def stateId := (schema.names.lookup ownerSchema.state).get (by kernel_rfl)

def methods := (rootFile header.labels).ast.items.flatMap headers

def declared (xs : List Ident) :=
  methods.foldl (Methods.install schema.names stateId) (populatedTypes xs)

private def fieldsOf (t : Option Check.TypeDef) :=
  match t with
  | some ⟨_,.struct fs⟩ => fs
  | _ => []

theorem tablesAt (xs : List Ident) :
    Tables schema.names stateId methods (initial xs) (declared xs) := by
  have a := typedAt xs
  have record : RecordScope ownerSchema stateId (populatedTypes xs) := by
    refine ⟨a.scope.toPlainScope, of_decide_eq_true (by kernel_rfl), ?_, ?_⟩
    · rw [a.scope.names]; kernel_rfl
    · exact ⟨fieldsOf (populatedTypes xs).types[stateId]?,by kernel_rfl⟩
  exact table_passes (hs := methods) a rfl rfl rfl rfl record (by kernel_rfl)
    (by kernel_rfl) (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl)

theorem tableIdentity (n m : Nat) (x : String) :
    let t := declared (labels n)
    let v := declared (labels m)
    t.names.get? x = v.names.get? x ∧
    t.callables.get? x = v.callables.get? x ∧ t.fnDefs.get? x = v.fnDefs.get? x :=
  (tablesAt _).same (tablesAt _) x

#print axioms tablesAt
run_cmd audit ``tablesAt
run_cmd audit ``tableIdentity

def specialized (xs : List Ident) := {header with labels := xs}

theorem targetsAt (xs : List Ident) :
    Targets schema.names stateId methods (specialized xs) := by
  exact ⟨of_decide_eq_true (by kernel_rfl),by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem selectedTables (n : Nat) (pos : 0 < n) :
    let s := initial (labels n)
    let t := declared (labels n)
    let h := specialized (labels n)
    Check.checkModelInfo (graphAt n) request.2 true false = Family.finish s ∧
    (Check.run false).run s = bodies.run t ∧
    t.model.entries = (instanceAtSize n pos).source.frame.header.entries ∧
    Resolved methods h t (lowered stateId t h.init h.next h.invs) := by
  have a := tablesAt (labels n)
  have root : Root (declared (labels n)) := by
    unfold declared
    rw [Methods.frame, (typedAt _).frame]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨(selectedTypes n pos).1,a.rest,?_,?_⟩
  · rw [a.model]; kernel_rfl
  · exact resolve_all a (targetsAt _) root rfl rfl (by rw [a.model]; kernel_rfl)
      (by kernel_rfl) (by
        intro eq
        let named : Frame.Tail → Bool := fun | .plain => false | _ => true
        have yes : named (specialized (labels n)).tail = true := by kernel_rfl
        rw [eq] at yes
        contradiction)

#print axioms selectedTables
run_cmd audit ``selectedTables

def resolvedAt (n : Nat) :=
  lowered stateId (declared (labels n)) header.init header.next header.invs

theorem resolutionIdentity (n m : Nat) (pos : 0 < n) (pos' : 0 < m)
    (p : Frame.Ref) (mem : p ∈ refs header) :
    (resolvedAt n).resAt.get? (site p) = (resolvedAt m).resAt.get? (site p) ∧
    Pipeline.Surface.Tr.refFn (resolvedAt n) p.expr =
      Pipeline.Surface.Tr.refFn (resolvedAt m) p.expr := by
  obtain ⟨a,f,src,hit⟩ := (selectedTables n pos).2.2.2.reference p mem
  obtain ⟨b,g,src',hit'⟩ := (selectedTables m pos').2.2.2.reference p mem
  have eq := Option.some.inj (src.symm.trans src')
  subst g
  exact ⟨a.1.trans b.1.symm,hit.trans hit'.symm⟩

run_cmd audit ``resolutionIdentity

-- Keep the reference and member names fixed while moving declarations.
def wrongOwner := methods.map fun m =>
  (m.1.map (fun o => {o with text := "OtherOwner"}),m.2)

theorem ownerControl : ¬Targets schema.names stateId wrongOwner header := by
  have absent : signature schema.names stateId wrongOwner header.init = none := by kernel_rfl
  intro bad
  rw [bad.init] at absent
  contradiction

theorem tableControls (n : Nat) (pos : 0 < n) :
    let h := specialized (labels n)
    let t := lowered stateId (declared (labels n)) h.init h.next h.invs
    ∀ p ∈ refs h, linked t p ∧ ¬linked (corrupt t p "") p ∧ ¬linked (missing t p) p ∧
      (Pipeline.Surface.Tr.refFn (missing t p) p.expr).toOption = none := by
  intro h t p mem
  apply mutations (selectedTables n pos).2.2.2 p mem
  intro e
  have len := congrArg String.length e
  simp [key,show "::".length = 2 by decide] at len
  omega

run_cmd audit ``ownerControl
run_cmd audit ``tableControls

end F0029.Induction.Run
