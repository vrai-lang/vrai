import FamilyPasses
import FamilySegments

namespace F0029.Induction.Run
open _root_.Surface Family.Decl
open Pipeline.Surface.Tr.Fragment (RecordScope)

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

theorem startAt (xs : List Ident) :
    Start ownerSchema schema.names stateId methods (declared xs) := by
  have record : RecordScope ownerSchema stateId (populatedTypes xs) := by
    have a := typedAt xs
    refine ⟨a.scope.toPlainScope, of_decide_eq_true (by kernel_rfl), ?_, ?_⟩
    · rw [a.scope.names]; kernel_rfl
    · let fields := match (populatedTypes xs).types[stateId]? with
        | some ⟨_,.struct fs⟩ => fs
        | _ => []
      exact ⟨fields,by kernel_rfl⟩
  unfold declared
  rw [Methods.frame]
  have same := (typedAt xs).frame
  refine ⟨⟨⟨record.plain.cur,record.plain.root,record.plain.subs,record.plain.structs,
    record.plain.types⟩,record.other,record.hit,record.layout⟩,?_,?_,?_,?_,by kernel_rfl,by kernel_rfl,?_,?_⟩
  all_goals rw [same]
  all_goals first | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | kernel_rfl

theorem acceptAt (n : Nat) (pos : 0 < n) (last : Log)
    (blocks : Visits schema.names stateId (declared (labels n)) methods
      (capture (declared (labels n))) last)
    (out : String → List String) (graph : ∀ x, last.refs.getD x [] = out x)
    (fuel : Nat) (bounded : fuel ≤ checkDepth) (safe : recursionOK methods out fuel = true) :
    let h := specialized (labels n)
    let u := putLog (declared (labels n)) last
    let v := lowered stateId u h.init h.next h.invs
    Accepted methods h (initial (labels n)) (declared (labels n)) u v ∧
    Check.checkModelInfo (graphAt n) request.2 true false =
      .ok ({invariants := h.invs.map key, deadlock := h.deadlock}, {v with effects := []}) := by
  have proof := accept (tablesAt _) (startAt _) (targetsAt (labels n)) (by kernel_rfl)
    (by kernel_rfl) (by
      intro eq
      let named : Frame.Tail → Bool := fun | .plain => false | _ => true
      have yes : named (specialized (labels n)).tail = true := by kernel_rfl
      rw [eq] at yes
      contradiction) blocks out graph fuel bounded safe
  refine ⟨proof,?_⟩
  rw [(selectedTables n pos).1]
  unfold Family.finish
  rw [proof.success]
  rfl

#print axioms acceptAt
run_cmd audit ``startAt
run_cmd audit ``acceptAt

set_option maxHeartbeats 500000

-- Expose the selected syntax to the introduction rules without making
-- unification reduce the entire structural checker to read the header.
def syntaxHeader := (Frame.selectInput request.1 request.2).get (by kernel_rfl)
theorem syntaxSelection : syntaxHeader = checked.source.frame.header := by kernel_rfl
run_cmd audit ``syntaxSelection

def nextHeader := (source methods syntaxHeader.next).get (by kernel_rfl)
def nextEntry (xs : List Ident) :=
  enterBody schema.names stateId nextHeader (declared xs)
def carrierId := (schema.names.lookup header.carrier.text).get (by kernel_rfl)

theorem next_active (xs : List Ident) :
    Active (nextEntry xs) ownerSchema.state (key header.next) stateId := by
  apply active_entry (startAt xs) nextHeader _ (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  unfold declared
  rw [Methods.frame,(typedAt _).frame]
  rfl

theorem next_scope (xs : List Ident) : Family.Decl.Scope schema.names (nextEntry xs) :=
  scope_entry (tablesAt xs).scope _ _

theorem next_atoms (xs : List Ident) :
    (nextEntry xs).types[carrierId]? = some ⟨header.carrier.text,.atoms (xs.map Ident.text)⟩ := by
  unfold nextEntry declared
  rw [Methods.frame]
  kernel_rfl

theorem next_hit {xs : List Ident} {m : Ident} {c : Check.Callable}
    (sig : signature schema.names stateId methods {header.next with member := m} = some c) :
    (nextEntry xs).callables.get? (methodName ownerSchema.state m) = some c := by
  have hit := ((tablesAt xs).hit sig).1
  have eq : key {header.next with member := m} = methodName ownerSchema.state m := by kernel_rfl
  rw [eq] at hit
  exact hit

-- Choose the introduction rule from the syntax of the goal. Unifying
-- unrelated recursive checker functions here would unfold their fuel.
attribute [local irreducible] arms Check.stepAt Check.stepBlockAt Check.stepBranchAt
def nextProof (xs : List Ident) :
    Derivation (nextEntry xs) (key header.next) (nextEntry xs).body.scopes
      (Check.stepBlockAt checkDepth nextHeader.2.body (.def_ stateId)) := by
  have active := next_active xs
  repeat' first
    | refine bodyStep ?_
    | refine chooseOne (next_scope xs) active.toRoot (next_atoms xs) (by kernel_rfl) ?_
    | refine choices ?_
    | refine addArm ?_ ?_
    | exact emptyArms
    | refine Family.Decl.branch (by kernel_rfl) ?_
    | exact call0 active (next_hit (by kernel_rfl))
    | exact call1 active (t := .def_ carrierId) (by kernel_rfl) (next_hit (by kernel_rfl))

run_cmd audit ``nextProof

theorem nextMem : nextHeader ∈ methods := by
  have hit : source methods header.next = some nextHeader := by kernel_rfl
  exact List.mem_of_find?_eq_some hit

theorem nextVisit (xs : List Ident) (l : Log) (free : Free l (nextProof xs).sites) :
    ∃ u, Visits schema.names stateId (declared xs) [nextHeader] l u ∧
      Delta l u (nextProof xs).sites (key header.next) (nextProof xs).calls := by
  exact action_visit (h := nextHeader) (t := declared xs) (ns := schema.names)
    (by kernel_rfl) (nextProof xs) l (of_decide_eq_true (by kernel_rfl)) free

-- The declaration pass records integer literals before any body runs.
def boundSites : List Site :=
  (rootFile header.labels).ast.items.flatMap fun
    | .struct r => r.fields.flatMap fun d => match d.ty with
      | .mk (.range lo hi true) _ => [slot lo.sp,slot hi.sp]
      | _ => []
    | _ => []

def seedTypes (x : Site) : Option Check.Ty := if x ∈ boundSites then some .int else none

theorem priorTypes (xs : List Ident) (x : Site) : (declared xs).tyAt.get? x = seedTypes x := by
  let add := fun (m : Std.HashMap Site Check.Ty) (p : Site) => m.insert p .int
  have eq : (declared xs).tyAt = boundSites.foldl add {} := by kernel_rfl
  rw [eq]
  have read (ps : List Site) (m : Std.HashMap Site Check.Ty) :
      (ps.foldl add m).get? x = if x ∈ ps then some .int else m.get? x := by
    induction ps generalizing m with
    | nil => simp
    | cons p ps ih =>
      rw [List.foldl_cons,ih]
      simp [add,Std.HashMap.getElem?_insert]
      grind
  rw [read]
  simp [seedTypes]

theorem unused {xs : List Ident} {ps : List Site} (sep : (boundSites ++ ps).Nodup) :
    Free (capture (declared xs)) ps := by
  suffices ∀ s : Check.St, (∀ x, s.tyAt.get? x = seedTypes x) → Free (capture s) ps from
    this _ (priorTypes xs)
  intro s eq x hx
  change s.tyAt.get? x = _
  rw [eq,seedTypes,ite_eq_right (fun h => (List.nodup_append.mp sep).2.2 x h x hx rfl)]

theorem noCalls (xs : List Ident) : (declared xs).refs = {} := by
  unfold declared
  rw [Methods.frame,(typedAt _).frame]
  rfl

theorem nextChecked (xs : List Ident) :
    ∃ u, (Check.defineCallable nextHeader.1 none nextHeader.2).run (declared xs) =
      .ok ((),putLog (declared xs) u) ∧
      u.refs.getD (key header.next) [] = (nextProof xs).calls := by
  have free : Free (capture (declared xs)) (nextProof xs).sites := by
    exact unused (of_decide_eq_true (by kernel_rfl))
  obtain ⟨u,v,delta⟩ := nextVisit xs _ free
  have checked := visit_one (tablesAt xs) (startAt xs) nextMem v
  rw [put_capture] at checked
  refine ⟨u,checked,?_⟩
  rw [delta.graph]
  simp [capture,noCalls]

#print axioms nextChecked
run_cmd audit ``nextVisit
run_cmd audit ``nextChecked

open Pipeline.Surface.Tr.Fragment (headerKey)

def beforeNext := methods.takeWhile (fun h => headerKey h != key syntaxHeader.next)
def afterNext := (methods.dropWhile (fun h => headerKey h != key syntaxHeader.next)).tail

theorem order : beforeNext ++ ([nextHeader] ++ afterNext) = methods := by kernel_rfl

def dispatcher (xs : List Ident) :
    Segment schema.names stateId (declared xs) [nextHeader] :=
  Segment.action nextHeader (by kernel_rfl) (by kernel_rfl) (nextProof xs)

/-- Only the remaining segments need body evidence. The slot and graph
checks are finite computations on their combined derivations. -/
theorem assemble (n : Nat) (pos : 0 < n)
    (front : Segment schema.names stateId (declared (labels n)) beforeNext)
    (back : Segment schema.names stateId (declared (labels n)) afterNext)
    (fuel : Nat) (bound : fuel ≤ checkDepth)
    (sep : (boundSites ++ (front.join ((dispatcher (labels n)).join back)).sites).Nodup)
    (unique : (front.join ((dispatcher (labels n)).join back)).sites.Nodup)
    (graph : recursionOK methods (front.join ((dispatcher (labels n)).join back)).outgoing fuel = true) :
    let h := specialized (labels n)
    ∃ v, Check.checkModelInfo (graphAt n) request.2 true false =
      .ok ({invariants := h.invs.map key, deadlock := h.deadlock},v) := by
  obtain ⟨last,blocks,out⟩ := Segment.replay _ (noCalls _) (unused sep) unique
  rw [order] at blocks
  exact ⟨_,(acceptAt n pos last blocks _ out fuel bound graph).2⟩

#print axioms assemble
run_cmd audit ``assemble
run_cmd audit ``dispatcher

end F0029.Induction.Run
