import InductionSelect
import Pipeline.SymEval
import ParametricGenerator
namespace F0029.Induction.Run
open Machine TypedTLA
open _root_.Surface
set_option maxRecDepth 32768
set_option maxHeartbeats 750000
set_option Elab.async false

-- Specialize the selected raw graph, retaining all declaration and
-- request evidence only after both selections and resolution agree.
-- The compact header carries only the legacy fields. The full frame below
-- retains assumptions. Keep assignments outside the single-carrier pilot.
private theorem noBindings : checked.source.frame.header.given = [] := by kernel_rfl

private def evidenceHeader : Frame.Header :=
  let h := checked.source.frame.header
  let d := h.domains.head (by decide +kernel)
  ⟨d.name,d.labels,d.span,h.domains.tail,h.initial,h.init,h.step,h.next,h.tail⟩

-- Keep the public graph independent of model elaboration. The legacy
-- selector has no assumptions syntax. Only that separate evidence case
-- may use the compact projection of the full checked frame.
def header : Frame.Header := by
  first
  | exact (Frame.select request.1 request.2).toOption.get (by decide +kernel)
  | have _ : checked.source.frame.header.assumptions.entries.isEmpty = false := by decide +kernel
    exact evidenceHeader

private theorem headerAgreement : header = evidenceHeader := by kernel_rfl

def withLabels (xs : List Ident) : Graph :=
  { request.1 with files := request.1.files.map fun f =>
    { f with ast := ⟨f.ast.items.map fun
      | .model m =>
        if m.name.text == request.2 then
          .model {m with entries := m.entries.map fun
            | .atoms a old s => .atoms a (if a.text == header.carrier.text then xs else old) s
            | e => e}
        else .model m
      | i => i⟩ } }

def frame (xs : List Ident) : Frame.Input :=
  {checked.source.frame.header with domains := [⟨header.carrier,xs,header.atomSpan⟩]}

theorem fromGraph (xs : List Ident) :
    Frame.selectInput (withLabels xs) request.2 = some (frame xs) := by kernel_rfl

-- The inline resolver numbers primary labels before checking freshness.
private theorem indexedNames (xs : List Ident) :
    (([Frame.Domain.mk header.carrier xs header.atomSpan].zipIdx.flatMap fun (d,i) =>
      d.labels.zipIdx.map fun (a,j) =>
        (a.text, if i == 0 then Term.atomAt j else .brand d.name.text (.atomAt j))).map Prod.fst) =
      xs.map Ident.text := by
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.map_map]
  have e := congrArg (List.map Ident.text) (List.zipIdx_map_fst 0 xs)
  rw [List.map_map] at e
  exact e

private def items (xs : List Ident) :=
  ((withLabels xs).files.head (by exact List.cons_ne_nil _ _)).ast.items

theorem plan (xs : List Ident) (nd : distinct (xs.map Ident.text) = true)
    (ne : xs.isEmpty = false) :
    (resolveInput (withLabels xs) request.2 (frame xs)).toOption = some checked.source.plan := by
  -- Follow resolveSingle. In the inline case reduce only after proving
  -- both label guards, leaving the original declaration plan as the target.
  first
  | have _ : checked.source.frame.header.assumptions.entries.isEmpty = true := by decide +kernel
    have e : resolveInput (withLabels xs) request.2 (frame xs) =
        need .declarations (do
          guard (true && !xs.isEmpty && distinct (xs.map Ident.text))
          pure checked.source.plan) := by kernel_rfl
    rw [e, ne, nd]
    rfl
  | have e : resolveInput (withLabels xs) request.2 (frame xs) =
        resolveInline (items xs) (frame xs) := by kernel_rfl
    rw [e]
    simp only [resolveInline,environment,frame,List.all_cons,List.all_nil,ne,indexedNames,nd]
    change _ = some checked.source.plan
    kernel_rfl

-- The original spelling fixes the label stem. Keep the original
-- span at each old position, and use the enclosing span for new ones.
def stem := ((header.labels.headD header.carrier).text.dropEnd 1).toString
def label (i : Nat) : Ident :=
  ⟨stem ++ (i+1).repr, (header.labels[i]?.map Ident.span).getD header.atomSpan⟩
def labels (n : Nat) := (List.range n).map label
def graphAt (n : Nat) := withLabels (labels n)

theorem fresh (i : Nat) : (label i).text ∉ Parametric.declarationsIn request.1 :=
  Parametric.freshLabel (stem := stem) (by kernel_rfl) i

theorem count (n : Nat) : (labels n).length = n := by simp [labels]

theorem names (n : Nat) : distinct ((labels n).map Ident.text) = true := by
  simp only [distinct, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, labels, List.map_map]
  constructor
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    simp [label]
  · rw [List.Nodup, List.pairwise_map]
    apply List.nodup_range.imp
    intro a b ne eq
    apply ne
    exact Nat.succ.inj (Nat.repr_injective ((String.append_right_inj stem).mp eq))

theorem original : graphAt header.labels.length = request.1 := by kernel_rfl

-- Avoid reducing the whole checked graph when transporting evidence.
def reindex (c : Checked g name) (sel : Frame.Selected g' name)
    (same : (resolveInput g' name sel.header).toOption = some c.source.plan)
    (claims : sel.header.invs = c.source.frame.header.invs)
    (closed : sel.header.assumptions = c.source.frame.header.assumptions) : Checked g' name :=
  let src : Source g' name :=
    ⟨sel,c.source.plan,c.source.invs,c.source.assumes,same,
      by rw [claims]; exact c.source.origins,
      by rw [closed]; exact c.source.closedOrigins⟩
  let d := c.proof
  ⟨src,⟨d.init,d.next,d.helpers,d.functions,d.methods,d.constants,d.ranges,
    d.assumptions,d.predicates,d.invs⟩⟩

theorem populated (n : Nat) (pos : 0 < n) : (labels n).isEmpty = false := by
  rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, count]
  exact pos

def instanceAtSize (n : Nat) (pos : 0 < n) : Checked (graphAt n) request.2 :=
  reindex checked (g' := graphAt n) ⟨frame (labels n), fromGraph _⟩
    (plan _ (names n) (populated n pos)) (by kernel_rfl) (by kernel_rfl)

theorem instanceSize (n : Nat) (pos : 0 < n) : (instanceAtSize n pos).source.size = n := by
  exact count n

theorem selectedAt (n : Nat) : (graphAt n).models.contains request.2 = true := by kernel_rfl

structure Exact (c : Checked (graphAt n) request.2) : Prop where
  init : c.source.frame.header.init = checked.source.frame.header.init
  next : c.source.frame.header.next = checked.source.frame.header.next
  body : c.source.plan = checked.source.plan
  refs : c.source.frame.header.invs = checked.source.frame.header.invs
  slot : ∀ i, c.source.index i = checked.source.plan.generated.toList.length + i
  checks : c.model.invs.length =
    checked.source.plan.generated.toList.length + checked.source.frame.header.invs.length
  unconditional : c.source.frame.header.assumptions = .absent
  policy : c.source.frame.header.deadlock = checked.source.frame.header.deadlock

-- Existing receipts still require an assumption-free request.
theorem exactAt (n : Nat) (pos : 0 < n)
    (empty : checked.source.frame.header.assumptions = .absent := by kernel_rfl) :
    Exact (instanceAtSize n pos) := by
  refine ⟨rfl,rfl,rfl,rfl,fun _ => rfl,?_,empty,rfl⟩
  kernel_rfl

theorem admitted (n : Nat) (pos : 0 < n) :
    produce (graphAt n) request.2 = some (instanceAtSize n pos) := produce_complete _

#eval (request.2, header.labels.map Ident.text, header.init.key, header.next.key,
  header.invs.map Frame.Ref.key)
run_cmd audit ``noBindings
run_cmd audit ``headerAgreement
run_cmd audit ``admitted
run_cmd audit ``original
run_cmd audit ``fresh
end F0029.Induction.Run
