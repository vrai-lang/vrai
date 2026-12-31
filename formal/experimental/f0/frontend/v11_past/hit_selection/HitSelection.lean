import V11Handle

/-!
# Source positions of ordered history goals (F0027)

The caller supplies the original entry file's Surface AST and the requested
local model name. Other model names may occur. We check uniqueness here,
before rewriting entries or resolving predicates. Identifier spelling and
span provenance rely on the input being the parser's AST for that file.

This internal selector does not establish full source admission, resolve
the effect to its handler or link the program. The reader must still bind
each stage to its carrier, typed layout and callable in that same program.
A gap is unsupported input, never a false goal.
-/

namespace F0.V11.HitSelection
open Surface

structure Stage where
  owner : String
  method : String
  pathSpan : Span
  span : Span

structure Request where
  position : Nat
  entrySpan : Span
  listSpan : Span
  stages : List Stage

def matchesStage (g : Stage) : Expr → Bool
  | .mk (.path ⟨[a, b], p⟩) s =>
    a.text != "" && b.text != "" &&
    a.text == g.owner && b.text == g.method &&
    decide (p = g.pathSpan) && decide (s = g.span)
  | _ => false

/-- Consume one source element per stage, including repeated paths. -/
def aligned : List Expr → List Stage → Bool
  | [], [] => true
  | x :: xs, g :: gs => matchesStage g x && aligned xs gs
  | _, _ => false

def isCover : ModelEntry × Nat → Bool
  | (.set k _ _, _) => k.text == "covers"
  | _ => false

/-- Count all assignments before inspecting the first one's shape. -/
def bound (es : List ModelEntry) (r : Request) : Bool :=
  match es.zipIdx.filter isCover with
  | (.set _key (.mk (.seq xs) ls) esSpan, i) :: rest =>
    rest.isEmpty && i == r.position && decide (esSpan = r.entrySpan) &&
    decide (ls = r.listSpan) && decide (0 < xs.length) && aligned xs r.stages
  | _ => false

def check (file : File) (name : String) (r : Request) : SourceSem.Res Unit :=
  match Handle.modelsOf name file.items with
  | m :: ms =>
    if ms.isEmpty && m.base.isNone && bound m.entries r then .ok ()
    else bad "history selection"
  | [] => bad "history selection"

theorem matchesStage_sound {g x} (h : matchesStage g x = true) :
    ∃ a b : Ident, x = .mk (.path ⟨[a, b], g.pathSpan⟩) g.span ∧
      a.text ≠ "" ∧ b.text ≠ "" ∧ a.text = g.owner ∧ b.text = g.method := by
  unfold matchesStage at h
  split at h
  · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, owner⟩, method⟩, pathEq⟩, spanEq⟩ := h
    exact ⟨_, _, by rw [pathEq, spanEq], ha, hb, owner, method⟩
  · cases h

theorem aligned_sound : ∀ {xs : List Expr} {gs : List Stage}, aligned xs gs = true →
    xs.length = gs.length ∧
    ∀ (j : Nat) (g : Stage), gs[j]? = some g →
      ∃ a b : Ident, xs[j]? = some (.mk (.path ⟨[a, b], g.pathSpan⟩) g.span) ∧
        a.text ≠ "" ∧ b.text ≠ "" ∧ a.text = g.owner ∧ b.text = g.method
  | [], [], _ => by
    refine ⟨rfl, ?_⟩
    intro j g atIndex
    simp at atIndex
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, g :: gs, h => by
    rw [aligned, Bool.and_eq_true] at h
    obtain ⟨len, later⟩ := aligned_sound h.2
    refine ⟨congrArg Nat.succ len, ?_⟩
    intro j stage atIndex
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atIndex
      subst stage
      obtain ⟨a, b, elemEq, names⟩ := matchesStage_sound h.1
      exact ⟨a, b, congrArg some elemEq, names⟩
    | succ i => exact later i stage atIndex

theorem bound_sound {es r} (h : bound es r = true) :
    ∃ (k : Ident) (xs : List Expr), k.text = "covers" ∧
      es[r.position]? = some (.set k (.mk (.seq xs) r.listSpan) r.entrySpan) ∧
      (∀ (i : Nat) (key : Ident) (v : Expr) (s : Span),
        es[i]? = some (.set key v s) → key.text = "covers" → i = r.position) ∧
      0 < xs.length ∧ aligned xs r.stages = true := by
  unfold bound at h
  split at h
  · rename_i k xs ls esSpan i rest rows
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨empty, pos⟩, entryEq⟩, listEq⟩, nonempty⟩, stages⟩ := h
    rw [empty, pos, entryEq, listEq] at rows
    have member : (ModelEntry.set k (.mk (.seq xs) r.listSpan) r.entrySpan, r.position) ∈
        es.zipIdx.filter isCover := by
      rw [rows]
      exact List.mem_singleton_self _
    obtain ⟨atIndex, keyEq⟩ := List.mem_filter.mp member
    simp only [isCover, beq_iff_eq] at keyEq
    refine ⟨k, xs, keyEq, List.mk_mem_zipIdx_iff_getElem?.mp atIndex, ?_, nonempty, stages⟩
    intro j key v s slot name
    have other : (ModelEntry.set key v s, j) ∈ es.zipIdx.filter isCover :=
      List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr slot, by simp [isCover, name]⟩
    rw [rows] at other
    exact congrArg Prod.snd (List.mem_singleton.mp other)
  · cases h

/-- A single source assignment witnesses every stage at its original index. -/
theorem check_sound {file name r} (h : check file name r = .ok ()) :
    ∃ (m : ModelItem) (k : Ident) (xs : List Expr),
      Handle.modelsOf name file.items = [m] ∧ m.base = none ∧ k.text = "covers" ∧
      m.entries[r.position]? = some (.set k (.mk (.seq xs) r.listSpan) r.entrySpan) ∧
      (∀ (i : Nat) (key : Ident) (v : Expr) (s : Span),
        m.entries[i]? = some (.set key v s) → key.text = "covers" → i = r.position) ∧
      0 < xs.length ∧ xs.length = r.stages.length ∧
      ∀ (j : Nat) (g : Stage), r.stages[j]? = some g →
        ∃ a b : Ident, xs[j]? = some (.mk (.path ⟨[a, b], g.pathSpan⟩) g.span) ∧
          a.text ≠ "" ∧ b.text ≠ "" ∧ a.text = g.owner ∧ b.text = g.method := by
  unfold check at h
  split at h
  · rename_i m ms models
    split at h
    · rename_i valid
      simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at valid
      obtain ⟨⟨empty, localModel⟩, entries⟩ := valid
      rw [empty] at models
      obtain ⟨k, xs, key, slot, unique, nonempty, stages⟩ := bound_sound entries
      exact ⟨m, k, xs, models, localModel, key, slot, unique, nonempty, aligned_sound stages⟩
    · cases h
  · cases h

end F0.V11.HitSelection
