import HistoryCase
import V11HandleCert

/-!
# Named calls on a checked history (F0027)

One call per edge, independent of where the goals fall. A call may have
several results. Membership of the full successor proves compatibility,
not which of two equally possible calls ran.
-/

namespace F0.V11.HistoryStep
open Surface HistoryGoalReader
open HistoryCase (Input Export)

variable {g : Graph} {name : String} (r : Reader g name)

def actionName (c : Callable) := c.owner ++ "::" ++ c.item.name.text

def candidates (env : Env) (label : String) :=
  env.acts.zipIdx.filter fun row => actionName row.1 == label

-- Resolve aliases in the same scope as compileAct. The input wire format
-- carries integers only. In particular a Bool cannot be given as 0 or 1.
def argument (env : Env) (p : Param) (z : Int) : Bool :=
  let .mk _ t _ := p
  ile (lowest true 64) z && ile z (highest true 64) &&
    match typeOf env.declared depth t with
    | .ok .int => true
    | .ok .nat => ile 0 z
    | .ok (.range lo hi) => ile lo z && ile z hi
    | _ => false

def signatureOK (c : Callable) (args : List Int) : Bool :=
  let env := r.source.env
  match c.item.kind, c.item.selfParam, result env c.owner c.item with
  | .action, some ⟨.move, _⟩, .ok (.data d) =>
    c.owner != "" && c.owner == r.source.world.owner &&
    declAt env c.owner == some r.args.state && d == r.args.state &&
    !c.item.isSpec && c.item.typeParams.isEmpty &&
    c.item.params.length == args.length &&
    (c.item.params.zip args).all fun pair => argument (scopeOf env c) pair.1 pair.2
  | _, _, _ => false

def liveSlot : Act → Bool
  | .unused => false
  | _ => true

structure Resolution (r : Reader g name) (x : Input) where
  c : Callable
  index : Nat
  body : Act
  only : candidates r.source.env x.action = [(c, index)]
  valid : signatureOK r c x.args = true
  slot : r.program.prog.acts[index]? = some body
  used : liveSlot body = true

-- Count before checking eligibility. A second match is always ambiguous.
def resolve (x : Input) : Option (Resolution r x) :=
  match rows : candidates r.source.env x.action with
  | [(c, i)] =>
    if sig : signatureOK r c x.args = true then
      match slot : r.program.prog.acts[i]? with
      | some body =>
        if used : liveSlot body = true then some ⟨c, i, body, rows, sig, slot, used⟩
        else none
      | none => none
    else none
  | _ => none

theorem binding_sound {x : Input} (a : Resolution r x) :
    r.source.env.acts[a.index]? = some a.c ∧ actionName a.c = x.action ∧
    a.body ≠ .unused ∧ compileAct r.source.env a.c = .ok a.body := by
  have member : (a.c, a.index) ∈ candidates r.source.env x.action := by
    rw [a.only]
    exact List.mem_singleton_self _
  obtain ⟨pos, label⟩ := List.mem_filter.mp member
  have found := List.mk_mem_zipIdx_iff_getElem?.mp pos
  have used : a.body ≠ .unused := by
    intro eq
    have yes := a.used
    rw [eq] at yes
    cases yes
  refine ⟨found, eq_of_beq label, used, ?_⟩
  have code : nth r.linked.acts a.index = some a.body := by
    rw [nth_eq]
    exact a.slot
  obtain ⟨c, src, compiled⟩ :=
    (Handle.link_source (linkModel_link r.linkage) code).resolve_left used
  rw [nth_eq] at src
  have same := Option.some.inj (src.symm.trans found)
  subst c
  exact compiled

def containsResult (w : V) : Run → Outcome
  | .gap why => .unsupported why
  | .done _ true => .fault
  | .done ws false => if mem w ws then .hit else .miss

theorem containsResult_sound {w out} (h : containsResult w out = .hit) :
    ∃ ws, out = .done ws false ∧ w ∈ ws := by
  cases out with
  | gap => cases h
  | done ws fault =>
    cases fault with
    | true => cases h
    | false =>
      rw [containsResult] at h
      split at h
      · exact ⟨ws, rfl, mem_iff.mp (by assumption)⟩
      · cases h

/-- The exact call used by Handle.gives, keeping gaps and faults distinct. -/
def step (v w : V) (x : Input) : Outcome :=
  match resolve r x with
  | none => .unsupported (.frame "history action")
  | some a => containsResult w (run r.program.prog budget []
      (.call a.index ((v :: x.args.map V.int).map Core.lit)))

def Permitted (v w : V) (x : Input) : Prop :=
  ∃ (c : Callable) (i : Nat) (body : Act) (ws : List V),
    candidates r.source.env x.action = [(c, i)] ∧
    r.source.env.acts[i]? = some c ∧ actionName c = x.action ∧
    signatureOK r c x.args = true ∧ body ≠ .unused ∧
    compileAct r.source.env c = .ok body ∧ r.program.prog.acts[i]? = some body ∧
    Handle.gives r.program (some i) (v :: x.args.map V.int) = some ws ∧ w ∈ ws

theorem step_sound {v w x} (h : step r v w x = .hit) : Permitted r v w x := by
  unfold step at h
  cases eq : resolve r x with
  | none => rw [eq] at h; cases h
  | some a =>
    rw [eq] at h
    obtain ⟨src, label, used, compiled⟩ := binding_sound r a
    obtain ⟨ws, ran, yes⟩ := containsResult_sound h
    refine ⟨a.c, a.index, a.body, ws, a.only, src, label, a.valid, used, compiled,
      a.slot, ?_, yes⟩
    simp only [Handle.gives, ran]

def onHit (s : Outcome) (next : Unit → Outcome) : Outcome :=
  match s with
  | .hit => next ()
  | other => other

theorem onHit_sound {s next} (h : onHit s next = .hit) :
    s = .hit ∧ next () = .hit := by
  cases s with
  | hit => exact ⟨rfl, h⟩
  | _ => cases h

def walk (v : V) : List V → List Input → Outcome
  | [], [] => .hit
  | w :: ws, x :: xs => onHit (step r v w x) fun _ => walk w ws xs
  | _, _ => .miss

def Indexed (states : List V) (xs : List Input) : Prop :=
  states.length = xs.length + 1 ∧
  ∀ (i : Nat) (x : Input), xs[i]? = some x →
    ∃ v w, states[i]? = some v ∧ states[i+1]? = some w ∧ Permitted r v w x

theorem walk_sound {v ws xs} (h : walk r v ws xs = .hit) : Indexed r (v :: ws) xs := by
  induction ws generalizing v xs with
  | nil =>
    cases xs with
    | nil => exact ⟨rfl, by intro i x pos; simp at pos⟩
    | cons => cases h
  | cons w ws ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      rw [walk] at h
      obtain ⟨first, later⟩ := onHit_sound h
      obtain ⟨len, each⟩ := ih (v := w) (xs := xs) later
      refine ⟨congrArg Nat.succ len, ?_⟩
      intro i y pos
      cases i with
      | zero =>
        change some x = some y at pos
        cases pos
        exact ⟨v, w, rfl, rfl, step_sound r first⟩
      | succ i =>
        rw [List.getElem?_cons_succ] at pos
        obtain ⟨u, z, left, right, ok⟩ := each i y pos
        exact ⟨u, z, by rw [List.getElem?_cons_succ]; exact left,
          by rw [List.getElem?_cons_succ]; exact right, ok⟩

private def needsCalls : Outcome → Bool
  | .hit | .predicateFalse _ => true
  | _ => false

-- Only the reader can supply a predicate index. Even for a failure at
-- offset zero, require the recorded calls through the end of the trace.
private def confirm (answer : Outcome) (calls : Unit → Outcome) : Outcome :=
  if needsCalls answer then
    match calls () with
    | .hit => answer
    | .unsupported why => .unsupported why
    | .fault => .fault
    | _ => .miss
  else answer

private theorem confirm_sound {answer result : Outcome} {calls : Unit → Outcome}
    (h : confirm answer calls = result) (wanted : needsCalls result = true) :
    answer = result ∧ calls () = .hit := by
  subst result
  unfold confirm at wanted ⊢
  by_cases eligible : needsCalls answer = true
  · rw [ite_eq_left eligible] at wanted ⊢
    cases eq : calls () <;> rw [eq] at wanted
    · exact ⟨rfl, rfl⟩
    all_goals cases wanted
  · rw [ite_eq_right eligible] at wanted
    exact False.elim (eligible wanted)

def check (g : Graph) (name : String) (e : Export) : Outcome :=
  confirm (HistoryCase.check g name e) fun _ =>
    match HistoryGoalReader.read g name, e.states with
    | .ok reader, v :: vs => walk reader v vs e.saved.inputs
    | _, _ => .unsupported (.frame "history trace")

def Accepted (g : Graph) (name : String) (e : Export) : Prop :=
  HistoryCase.Accepted g name e ∧
  ∃ reader : Reader g name, HistoryGoalReader.read g name = .ok reader ∧
    HitChain.check reader.program reader.readers e.states e.hits = .ok true ∧
    (∃ v vs, e.states = v :: vs ∧ v ∈ reader.program.starts ∧
      HitChain.Edges reader.program v vs) ∧
    Indexed reader e.states e.saved.inputs

theorem check_sound {e : Export} (h : check g name e = .hit) : Accepted g name e := by
  unfold check at h
  obtain ⟨old, calls⟩ := confirm_sound h rfl
  have accepted := HistoryCase.check_sound old
  refine ⟨accepted, ?_⟩
  obtain ⟨reader, readOk, _, _, _, _, _, _, _, _, _, _, _, _, chain, _, _, edges, _⟩ := accepted
  refine ⟨reader, readOk, chain, edges, ?_⟩
  obtain ⟨v, vs, states, _⟩ := edges
  rw [readOk, states] at calls
  rw [states]
  exact walk_sound reader (v := v) (ws := vs) (xs := e.saved.inputs) calls

/-- FirstFalse checks offsets and keys up to and including j. Both
the clean program path and the indexed calls cover the entire record. -/
def BoundFalse (g : Graph) (name : String) (e : Export) (j : Nat) : Prop :=
  ∃ reader : Reader g name,
    HistoryGoalReader.read g name = .ok reader ∧
    HistoryCase.BoundRows reader ∧ HistoryCase.aligned reader e = true ∧
    HistoryCase.typed reader e.hits = true ∧
    HitChain.check reader.program reader.readers e.states e.hits = .ok false ∧
    reader.program.path e.states.reverse ∧
    (∃ v vs, e.states = v :: vs ∧ v ∈ reader.program.starts ∧
      HitChain.Edges reader.program v vs) ∧
    (∀ w ∈ e.states, reader.program.diagnostic w = .ok none) ∧
    HistoryCase.FirstFalse e.states 0 0 reader.readers e.hits j ∧
    Indexed reader e.states e.saved.inputs

-- A negative check by itself need not have a path. Reader.outcome only
-- reaches the predicate explanation after checking init and every edge.
private theorem false_path {xs hs j}
    (failed : r.check xs hs = .ok false) (h : r.outcome xs hs = .predicateFalse j) :
    ∃ v vs, xs = v :: vs ∧ v ∈ r.program.starts ∧
      HitChain.walk r.program v vs = .ok true := by
  unfold Reader.outcome at h
  rw [failed] at h
  cases xs with
  | nil => cases h
  | cons v vs =>
    cases initial : mem v r.program.starts with
    | false => simp [initial] at h
    | true =>
      refine ⟨v, vs, rfl, mem_iff.mp initial, ?_⟩
      cases walked : HitChain.walk r.program v vs with
      | gap => simp [initial, walked] at h
      | fault => simp [initial, walked] at h
      | ok b =>
        cases b with
        | false => simp [initial, walked] at h
        | true => rfl

theorem false_sound {e : Export} {j : Nat}
    (h : check g name e = .predicateFalse j) : BoundFalse g name e j := by
  unfold check at h
  obtain ⟨old, calls⟩ := confirm_sound h rfl
  unfold HistoryCase.check at old
  cases eq : HistoryGoalReader.read g name with
  | error why => rw [eq] at old; cases why <;> cases old
  | ok reader =>
    rw [eq] at old calls
    change (if HistoryCase.aligned reader e then HistoryCase.diagnose reader e.states e.hits
      else Outcome.unsupported (.frame "case and trace")) = .predicateFalse j at old
    split at old
    · rename_i matched
      unfold HistoryCase.diagnose at old
      split at old
      · rename_i keys
        obtain ⟨failed, first⟩ := HistoryCase.false_sound reader e.states e.hits old
        obtain ⟨v, vs, states, initial, walked⟩ := false_path reader failed old
        obtain ⟨path, edges, clean⟩ :=
          HitChain.walk_sound (p := reader.program) (v := v) (prev := []) initial walked
        refine ⟨reader, eq, HistoryCase.rows_sound reader, matched, keys, failed, ?_,
          ⟨v, vs, states, initial, edges⟩, ?_, first, ?_⟩
        · rw [states, List.reverse_cons]
          exact path
        · rw [states]
          exact clean
        · rw [states] at calls ⊢
          exact walk_sound reader (v := v) (ws := vs) (xs := e.saved.inputs) calls
      · cases old
    · cases old

end F0.V11.HistoryStep
