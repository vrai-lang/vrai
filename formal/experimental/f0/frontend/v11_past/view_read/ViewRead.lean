import ViewFiber
import V11Refine

/-! F0015, internal only. Read a local integer view before projecting the
selected model down to state settings. No change to ordinary admission. -/

namespace F0.V11.ViewRead
open Surface

structure Site where
  slot : Nat
  writer : Models.Origin
  owner : String
  name : String

def localUnit (g : Graph) (m : String) (c : Models.Composition) : Bool :=
  let items := c.file.ast.items
  let names := items.filterMap fun | .model x => some x.name.text | _ => none
  c.file.path == g.entry && !g.entry.isEmpty && names == g.models && names.contains m &&
    items.all fun
      | .model _ => true
      | .struct s => s.typeParams.isEmpty && s.derived.isEmpty
      | .impl i => i.typeParams.isEmpty && i.tyArgs.isEmpty && i.bounds.isEmpty &&
          i.traitPath.isNone && i.traitArgs.isEmpty
      | _ => false

def isView := sets ["view"]

def allowed := sets ["init", "next", "invariants", "view"]

def originalPath (s : Models.Slot) (owner name : String) : Bool :=
  match s.entry with
  | .set k e _ => k.text == "view" &&
      (SourceSem.pair e).any fun (a, b) => a.text == owner && b.text == name
  | _ => false

/-- Count effective settings before inspecting their values. The position
comes from canonical entries, the writer from composition on the original
single unit. A replacement need not have the same writer as its base. -/
def locate (g : Graph) (m : String) (es : List ModelEntry) : Except String Site :=
  match Models.compose g m .rust with
  | .error _ => .error "composition"
  | .ok c =>
    if localUnit g m c && es.all allowed then
      match es.zipIdx.filter (isView ·.1) with
      | [(.set _ v _, i)] =>
        match SourceSem.pair v, c.slots[i]? with
        | some (o, n), some s =>
          if originalPath s o.text n.text then .ok ⟨i, s.origin, o.text, n.text⟩
          else .error "view origin"
        | _, _ => .error "view path or slot"
      | _ => .error "one view"
    else .error "nonlocal or extra duty"

def Effective (g : Graph) (m : String) (es : List ModelEntry) (s : Site) : Prop :=
  ∃ c k v span o n slot,
    Models.compose g m .rust = .ok c ∧ localUnit g m c = true ∧ es.all allowed = true ∧
    es.zipIdx.filter (isView ·.1) = [(.set k v span, s.slot)] ∧
    SourceSem.pair v = some (o, n) ∧ o.text = s.owner ∧ n.text = s.name ∧
    c.slots[s.slot]? = some slot ∧ slot.origin = s.writer ∧
    originalPath slot s.owner s.name = true

theorem locate_sound {g m es s} (h : locate g m es = .ok s) : Effective g m es s := by
  unfold locate at h
  split at h <;> try contradiction
  rename_i c composed
  split at h <;> try contradiction
  rename_i checks
  split at h <;> try contradiction
  rename_i k v span i unique
  split at h <;> try contradiction
  rename_i o n slot path found
  split at h <;> try contradiction
  rename_i agrees
  cases h
  exact ⟨c, k, v, span, o, n, slot, composed, (Bool.and_eq_true_iff.mp checks).1,
    (Bool.and_eq_true_iff.mp checks).2, unique, path, rfl, rfl, found, rfl, agrees⟩

def statePlan (g : Graph) (m : String) (linked : Link.Linked) (flat : Graph)
    (items : List Item) (es : List ModelEntry) : Except String Loading.Plan :=
  let rest := es.filter (!isView ·)
  planOf g linked flat m items rest (Frontend.replaceEntries flat m rest) rest

def signature (f : FnItem) : Bool :=
  f.kind == .fn && !f.isSpec && f.typeParams.isEmpty && f.params.isEmpty &&
    f.selfParam.any (·.mode == .move)

structure Input where
  site : Site
  program : Program
  index : Nat
  table : Prog

/-- The state roots alone may leave the key and its callees unused. Link
the key as a root in the same scene and use the loaded program's defs. -/
def runKey (p : Program) (t : Prog) (i : Nat) : ViewFiber.Key := fun v =>
  match eval { t with defs := p.prog.defs } budget [] (.call i [.lit v]) with
  | .ok (.int n) => .ok (.int n)
  | .ok _ => .gap (.frame "view value")
  | .fault => .fault
  | .gap reason => .gap reason

def Input.key (x : Input) := runKey x.program x.table x.index

def resolve (g : Graph) (m : String) : Except Refusal Input :=
  match canonical g m with
  | .error e => .error (.admission e)
  | .ok (linked, flat, items, es) =>
    match locate g m es with
    | .error e => .error (.admission e)
    | .ok s =>
      match statePlan g m linked flat items es with
      | .error e => .error (.admission e)
      | .ok plan =>
        match load plan m, scene plan m with
        | .ok p, .ok (env, _, owner) =>
          if s.owner = owner then
            match callable env.funcs owner s.name with
            | none => .error (.admission "view method")
            | some (i, f) =>
              if signature f then
                match result env owner f with
                | .ok .int =>
                  match linkModel env [(false, i)] with
                  | .ok t => .ok ⟨s, p, i, t⟩
                  | .error w => .error (.gap w)
                | _ => .error (.admission "view result")
              else .error (.admission "view signature")
          else .error (.admission "view owner")
        | .gap w, _ | _, .gap w => .error (.gap w)
        | .stop w, _ | _, .stop w => .error (.stop w)

/-- Both arguments of ViewFiber come from one selection. Reads identifies
the environment and init owner. The function lookup retains the entire
FnItem, including its body, and linkModel compiles it at that index. -/
def Binding (g : Graph) (m : String) (x : Input) : Prop :=
  ∃ linked flat items es plan env defs f,
    canonical g m = .ok (linked, flat, items, es) ∧ Effective g m es x.site ∧
    statePlan g m linked flat items es = .ok plan ∧ plan.source = g ∧
    load plan m = .ok x.program ∧ scene plan m = .ok (env, defs, x.site.owner) ∧
    Reads plan m env x.site.owner ∧ defsOf env = .ok defs ∧
    callable env.funcs x.site.owner x.site.name = some (x.index, f) ∧
    signature f = true ∧ result env x.site.owner f = .ok .int ∧
    linkModel env [(false, x.index)] = .ok x.table ∧
    x.key = runKey x.program x.table x.index

theorem resolve_sound {g m x} (h : resolve g m = .ok x) : Binding g m x := by
  unfold resolve at h
  split at h <;> try contradiction
  rename_i linked flat items es canon
  split at h <;> try contradiction
  rename_i s located
  split at h <;> try contradiction
  rename_i plan planned
  split at h <;> try contradiction
  rename_i p env defs owner loaded seen
  split at h <;> try contradiction
  subst owner
  split at h <;> try contradiction
  rename_i i f found
  split at h <;> try contradiction
  rename_i sig
  split at h <;> try contradiction
  rename_i typed
  split at h <;> try contradiction
  rename_i t compiled
  cases h
  unfold statePlan at planned
  have source := (planOf_shape planned).1
  exact ⟨linked, flat, items, es, plan, env, defs, f, canon, locate_sound located, planned,
    source, loaded, seen, (scene_reads seen).1, (scene_reads seen).2, found, sig, typed,
    compiled, rfl⟩

inductive Certificate where
  | safe (concrete representatives : List V)
  | failure (keys trace : List V) (reason : SourceSem.Failure)

inductive Verdict where
  | safe
  | violation (reason : SourceSem.Failure)

/-- None is a refusal, including for an unaligned or unevaluable key. -/
def check (g : Graph) (m : String) (cert : Certificate) : Option Verdict :=
  match resolve g m with
  | .error _ => none
  | .ok x =>
    match cert with
    | .safe xs rs =>
      if ViewFiber.checkSafe x.program x.key xs rs then some .safe else none
    | .failure ks tr f =>
      if ViewFiber.checkFailure x.program x.key ks tr f then some (.violation f) else none

theorem safe_sound {g m xs rs} (h : check g m (.safe xs rs) = some .safe) :
    ∃ x, resolve g m = .ok x ∧ Binding g m x ∧
      ViewFiber.checkSafe x.program x.key xs rs = true ∧ x.program.Safe := by
  cases read : resolve g m with
  | error => simp [check, read] at h
  | ok x =>
    simp only [check, read] at h
    split at h <;> try contradiction
    rename_i ok
    exact ⟨x, rfl, resolve_sound read, ok, ViewFiber.checkSafe_sound ok⟩

theorem failure_sound {g m ks tr f reason}
    (h : check g m (.failure ks tr f) = some (.violation reason)) :
    ∃ x, resolve g m = .ok x ∧ Binding g m x ∧ reason = f ∧
      tr.map x.key = ks.map SourceSem.Res.ok ∧ x.program.Violation tr.reverse reason := by
  cases read : resolve g m with
  | error => simp [check, read] at h
  | ok x =>
    simp only [check, read] at h
    split at h <;> try contradiction
    rename_i ok
    cases h
    exact ⟨x, rfl, resolve_sound read, rfl, ViewFiber.checkFailure_sound ok⟩

end F0.V11.ViewRead
