import HistoryGoalReader
import Lean

/-!
# A single exported F0027 case

The export test binds the report to a source snapshot and replays the saved
inputs. These proofs start at the quoted parser graph and records. The action
labels come from comparing the case with the final trace. Neither an edge nor
ordinary replay alone proves that this label produced this particular edge.
-/

namespace F0.V11.HistoryCase
open HistoryGoalReader Surface
variable {g : Graph} {name : String}

/-- A zero-based first failure. Each step towards it consumes one reader
and one hit, checks the cumulative offset and reads true at that position. -/
inductive FirstFalse (xs : List V) :
    Nat → Nat → List HitChain.GoalReader → List HitChain.Hit → Nat → Prop where
  | here {i j : Nat} {goal : HitChain.GoalReader} {gs} {hit : HitChain.Hit} {hs v}
      (offset : hit.offset = i + hit.depth) (pos : xs[hit.offset]? = some v)
      (no : goal v hit.key = SourceSem.Res.ok false) :
      FirstFalse xs i j (goal :: gs) (hit :: hs) j
  | next {i j : Nat} {goal : HitChain.GoalReader} {gs} {hit : HitChain.Hit} {hs v k}
      (offset : hit.offset = i + hit.depth) (pos : xs[hit.offset]? = some v)
      (yes : goal v hit.key = SourceSem.Res.ok true)
      (later : FirstFalse xs hit.offset (j + 1) gs hs k) :
      FirstFalse xs i j (goal :: gs) (hit :: hs) k

-- Name the reader's private diagnostic recursion in proofs only. The
-- equations below must hold by definition for that exact declaration.
elab "readerExplain%" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `HistoryGoalReader
    `F0.V11.HistoryGoalReader.explain)

private def justified (xs : List V) (i j : Nat) (gs : List HitChain.GoalReader)
    (hs : List HitChain.Hit) : Outcome → Prop
  | .hit => False
  | .predicateFalse k => FirstFalse xs i j gs hs k
  | _ => True

private theorem explain_sound (xs : List V) (i j : Nat) (gs : List HitChain.GoalReader)
    (hs : List HitChain.Hit) :
    justified xs i j gs hs (readerExplain% xs i j gs hs) := by
  induction gs generalizing i j hs with
  | nil => cases hs <;> exact True.intro
  | cons goal gs ih =>
    cases hs with
    | nil => exact True.intro
    | cons hit hs =>
      change justified xs i j (goal :: gs) (hit :: hs) (if hit.offset = i + hit.depth then
        match xs[hit.offset]? with
        | some v => match goal v hit.key with
          | .ok false => .predicateFalse j
          | .ok true => readerExplain% xs hit.offset (j + 1) gs hs
          | .gap why => .unsupported why
          | .fault => .fault
        | none => .miss
        else .miss)
      split
      · rename_i offset
        cases pos : xs[hit.offset]? with
        | none => exact True.intro
        | some v =>
          change justified xs i j (goal :: gs) (hit :: hs) (match goal v hit.key with
            | .ok false => .predicateFalse j
            | .ok true => readerExplain% xs hit.offset (j + 1) gs hs
            | .gap why => .unsupported why
            | .fault => .fault)
          cases ans : goal v hit.key with
          | fault => exact True.intro
          | gap => exact True.intro
          | ok b =>
            cases b with
            | false => exact FirstFalse.here offset pos ans
            | true =>
              change justified xs i j (goal :: gs) (hit :: hs)
                (readerExplain% xs hit.offset (j + 1) gs hs)
              have rest := ih hit.offset (j + 1) hs
              cases eq : readerExplain% xs hit.offset (j + 1) gs hs <;>
                rw [eq] at rest
              · exact False.elim rest
              · exact True.intro
              · exact FirstFalse.next offset pos ans rest
              · exact True.intro
              · exact True.intro
      · exact True.intro

variable (r : Reader g name) (xs : List V) (hs : List HitChain.Hit)

private theorem miss_sound (h : r.check xs hs = .ok false) :
    justified xs 0 0 r.readers hs (r.outcome xs hs) := by
  unfold Reader.outcome
  rw [h]
  cases xs with
  | nil => exact True.intro
  | cons v vs =>
    change justified (v :: vs) 0 0 r.readers hs (if mem v r.program.starts then
      match HitChain.walk r.program v vs with
      | .ok true => readerExplain% (v :: vs) 0 0 r.readers hs
      | _ => .miss
      else .miss)
    split
    · cases HitChain.walk r.program v vs with
      | ok b =>
        cases b with
        | false => exact True.intro
        | true => exact explain_sound (v :: vs) 0 0 r.readers hs
      | fault => exact True.intro
      | gap => exact True.intro
    · exact True.intro

theorem hit_iff : r.outcome xs hs = .hit ↔ r.check xs hs = .ok true := by
  constructor
  · intro h
    cases c : r.check xs hs with
    | gap => unfold Reader.outcome at h; rw [c] at h; cases h
    | fault => unfold Reader.outcome at h; rw [c] at h; cases h
    | ok b =>
      cases b with
      | true => rfl
      | false =>
        have f := miss_sound r xs hs c
        rw [h] at f
        exact False.elim f
  · intro h
    simp only [Reader.outcome, h]

theorem false_sound {j : Nat} (h : r.outcome xs hs = .predicateFalse j) :
    r.check xs hs = .ok false ∧ FirstFalse xs 0 0 r.readers hs j := by
  cases c : r.check xs hs with
  | gap => unfold Reader.outcome at h; rw [c] at h; cases h
  | fault => unfold Reader.outcome at h; rw [c] at h; cases h
  | ok b =>
    cases b with
    | true => unfold Reader.outcome at h; rw [c] at h; cases h
    | false =>
      have f := miss_sound r xs hs c
      rw [h] at f
      exact ⟨rfl, f⟩

/- The small wire fragment used here has integer action arguments and Bool
map keys. An absent Bool in a well-formed map still faults in HitRead. -/
structure Input where
  action : String
  args : List Int
  deriving BEq

structure Stage where
  goal : String
  id : String
  depth : Nat
  input_index : Nat
  key : Option Bool
  deriving BEq

def Stage.hit (s : Stage) : HitChain.Hit :=
  ⟨s.depth, s.input_index, s.key.map V.bool⟩

structure Record where
  spec : String
  model : String
  goal : String
  action : String
  describes : String
  inputs : List Input
  stages : List Stage
  deriving BEq

structure Declaration where
  goal : String
  id : String
  stage : Nat
  carrier : String
  keyed : Bool
  body : String

structure Export where
  saved : Record
  reported : Record
  declarations : List Declaration
  sourceBytes : List Nat
  states : List V

def Export.hits (e : Export) := e.saved.stages.map Stage.hit

-- The compact transport admits ASCII bodies. Rust supplies the source
-- snapshot, Lean selects the byte extent from the bound method itself.
def bodyMatches (bytes : List Nat) (block : Block) (text : String) : Bool :=
  let sp := match block with
    | .mk [] (.mk _ tail) _ => tail
    | .mk _ _ whole => whole
  let codes := text.toList.map Char.toNat
  Nat.ble sp.hi bytes.length && Nat.ble sp.lo sp.hi &&
    codes.all (fun n => Nat.ble n 127) &&
    ((bytes.drop sp.lo).take (sp.hi - sp.lo) == codes)

def aligned (e : Export) : Bool :=
  e.saved == e.reported && e.saved.spec == g.entry && e.saved.model == name &&
  Nat.beq e.states.length (e.saved.inputs.length + 1) &&
  Nat.beq e.declarations.length r.stages.rows.length &&
  Nat.beq e.saved.stages.length r.stages.rows.length &&
  (e.declarations.getLast?.any fun d =>
    e.saved.goal == d.id && e.saved.action == d.goal && e.saved.describes == d.body) &&
  ((r.stages.rows.zip (e.declarations.zip e.saved.stages)).zipIdx.all fun item =>
    let (row, d, stage) := item.1
    d.goal == (row.stage.owner ++ "::" ++ row.stage.method) &&
    Nat.beq d.stage (item.2 + 1) && stage.id == d.id && stage.goal == d.goal &&
    d.carrier == row.carrier.field.name.text && d.keyed == row.carrier.key.isSome &&
    Nat.beq row.carrier.layout.index r.args.state &&
    (r.source.env.funcs[row.predicate]?).any fun f =>
      bodyMatches e.sourceBytes f.item.body d.body)

def keyFits (goal : HitRead.Goal) (key : Option V) : Bool :=
  match goal.carrier, goal.layout[goal.carrier.slot]?, key with
  | .field _, some (.data _), none => true
  | .keyed _, some (.map .bool (.data _)), some (.bool _) => true
  | _, _, _ => false

def typed : Bool :=
  Nat.beq r.goals.length hs.length &&
    (r.goals.zip hs).all fun (goal, hit) => keyFits goal hit.key

def diagnose : Outcome :=
  if typed r hs then r.outcome xs hs else .unsupported (.frame "history key or arity")

def check (g : Graph) (name : String) (e : Export) : Outcome :=
  match HistoryGoalReader.read g name with
  | .error (.gap why) => .unsupported why
  | .error _ => .unsupported (.frame "history source")
  | .ok reader =>
    if aligned reader e then diagnose reader e.states e.hits
    else .unsupported (.frame "case and trace")

/-- Every receiver was selected at its own hit, in order. -/
def Observed (states : List V) : List HitRead.Goal → List HitChain.Hit → Prop
  | [], [] => True
  | goal :: goals, hit :: hits =>
    (∃ fields t field v,
      states[hit.offset]? = some (.con 0 fields) ∧
      goal.layout[goal.carrier.slot]? = some t ∧ fields[goal.carrier.slot]? = some field ∧
      HitRead.Selected goal.carrier t field hit.key v ∧
      eval goal.prog budget [] (.call goal.predicate [.lit v]) = .ok (.bool true)) ∧
    Observed states goals hits
  | _, _ => False

theorem observed_sound {states i} {goals : List HitRead.Goal} {hits}
    (h : HitChain.Ordered states i (goals.map HitRead.read) hits) :
    Observed states goals hits := by
  induction goals generalizing i hits with
  | nil =>
    cases hits with
    | nil => exact True.intro
    | cons => exact False.elim h
  | cons goal goals ih =>
    cases hits with
    | nil => exact False.elim h
    | cons hit hits =>
      rw [List.map_cons, HitChain.Ordered] at h
      obtain ⟨offset, ⟨s, pos, yes⟩, rest⟩ := h
      obtain ⟨fields, t, field, v, state, _, ty, value, sel, result⟩ :=
        HitRead.read_sound yes
      rw [← offset, state] at pos
      exact ⟨⟨fields, t, field, v, pos, ty, value, sel, result⟩, ih rest⟩

def BoundRows : Prop :=
  ∃ (k : Ident) (es : List Expr), k.text = "covers" ∧
    r.source.model.entries[r.stages.position]? =
      some (.set k (.mk (.seq es) r.stages.listSpan) r.stages.entrySpan) ∧
    0 < es.length ∧ es.length = r.goals.length ∧
    ∀ (j : Nat) (goal : HitRead.Goal), r.goals[j]? = some goal →
      ∃ (row : Row r.source) (a b : Ident),
        r.stages.rows[j]? = some row ∧
        es[j]? = some (.mk (.path ⟨[a, b], row.stage.pathSpan⟩) row.stage.span) ∧
        a.text = row.stage.owner ∧ b.text = row.stage.method ∧
        goal = row.goal r.program.prog ∧
        row.carrier.field.name.text.startsWith "#" = true ∧
        row.carrier.state.fields[row.carrier.index]? = some row.carrier.field ∧
        row.carrier.slot.effect = row.stage.owner ∧
        row.carrier.layout.types[row.carrier.index]? =
          some (HitLayout.expected row.carrier.receiver row.carrier.key) ∧
        r.program.prog.defs = HitLayout.project row.carrier.layout.raw ∧
        functionNamed r.source.env row.carrier.binding.handler row.stage.method = .ok row.predicate ∧
        ∃ f body, r.source.env.funcs[row.predicate]? = some f ∧
          f.owner = row.carrier.binding.handler ∧ f.item.name.text = row.stage.method ∧
          f.item.isSpec = true ∧ compileFn r.source.env f = .ok body ∧
          r.program.prog.funcs[row.predicate]? = some body

theorem rows_sound : BoundRows r := by
  obtain ⟨_, _, _, k, es, text, atEntry, nonempty, len, each⟩ := goals_sound r
  refine ⟨k, es, text, atEntry, nonempty, len, ?_⟩
  intro j goal pos
  obtain ⟨row, a, b, atRow, path, owner, method, same⟩ := each j goal pos
  obtain ⟨field, effect, ty, _⟩ := slot_sound row.carrier
  exact ⟨row, a, b, atRow, path, owner, method, same, row.carrier.ghost, field, effect, ty,
    linked_sound r row (List.mem_of_getElem? atRow)⟩

/-- The same original graph, selected model, positions, compiled predicates,
actions, obligations and initial states justify this ordered path. -/
def Accepted (g : Graph) (name : String) (e : Export) : Prop :=
  ∃ reader : Reader g name,
    HistoryGoalReader.read g name = .ok reader ∧
    g.files = [reader.source.file] ∧ reader.source.file.path = g.entry ∧
    Handle.modelsOf name reader.source.file.ast.items = [reader.source.model] ∧
    reader.source.model.base = none ∧
    Handle.normalize g name = .ok reader.source.normal ∧
    inputs reader.source = .ok reader.args ∧
    linkModel reader.source.env (roots reader.args reader.stages) = .ok reader.linked ∧
    Handle.committed reader.linked (operations reader.source) = true ∧
    start reader.args reader.program.prog = .ok reader.program.starts ∧
    BoundRows reader ∧ aligned reader e = true ∧ typed reader e.hits = true ∧
    HitChain.check reader.program reader.readers e.states e.hits = .ok true ∧
    e.hits ≠ [] ∧ reader.program.path e.states.reverse ∧
    (∃ v vs, e.states = v :: vs ∧ v ∈ reader.program.starts ∧ HitChain.Edges reader.program v vs) ∧
    (∀ w ∈ e.states, reader.program.diagnostic w = .ok none) ∧
    HitChain.Ordered e.states 0 reader.readers e.hits ∧ Observed e.states reader.goals e.hits

theorem check_sound {e : Export} (h : check g name e = .hit) : Accepted g name e := by
  unfold check at h
  cases eq : HistoryGoalReader.read g name with
  | error why => rw [eq] at h; cases why <;> cases h
  | ok reader =>
    rw [eq] at h
    change (if aligned reader e then diagnose reader e.states e.hits
      else Outcome.unsupported (.frame "case and trace")) = .hit at h
    split at h
    · rename_i matched
      unfold diagnose at h
      split at h
      · rename_i keys
        have good := (hit_iff reader e.states e.hits).mp h
        obtain ⟨ne, path, edges, clean, ordered⟩ := HitChain.check_sound
          (p := reader.program) (goals := reader.readers) (xs := e.states) (hits := e.hits) good
        exact ⟨reader, eq, reader.source.sole, reader.source.entry, reader.source.selected,
          reader.source.noBase, reader.source.normalized, reader.obligations, reader.linkage,
          reader.commitOk, reader.initial, rows_sound reader, matched, keys, good, ne, path,
          edges, clean, ordered, observed_sound (goals := reader.goals) ordered⟩
      · cases h
    · cases h

end F0.V11.HistoryCase
