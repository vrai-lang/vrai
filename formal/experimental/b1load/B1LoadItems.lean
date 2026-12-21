import B1GapBodies
import B1PreLoad

namespace B1.V1.LoadProof
open Surface F0029 SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {u : Frame.Input} {f : FnItem}

-- Keep the spelling and all spans. The header checks these exact shapes
-- before constructing the lexical schedule, which is never used as input.
def tag : ModelEntry → Option String
  | .set k e _ => match k.text,e with
    | "init",_ | "next",_ | "invariants",.mk (.seq _) _ | "deadlock",.mk (.bool true) _ =>
      some k.text
    | _,_ => none
  | _ => none

def models (items : List Item) := items.filterMap fun | .model m => some m | _ => none

structure Raw (g : Graph) (c : _root_.Scope.Invocation) (h : Header) : Prop where
  file : ∃ file, g.files = [file] ∧ file.path = g.entry ∧
    file.path = h.file ∧ file.ast.items = h.items
  model : models h.items = [h.selected]
  name : h.selected.name.text = c.model
  base : h.selected.base = none
  keys : ∃ names, h.selected.entries.mapM tag = some names ∧
    (names = ["init","next","invariants"] ∨ names = ["init","next","invariants","deadlock"])
  init : actionKey h.selected.entries "init" h.state.name.text = some h.init
  next : actionKey h.selected.entries "next" h.state.name.text = some h.next

theorem raw (s : Formed g c h q) : Raw g c h := by
  have hit := s.original
  unfold header at hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  split at rest <;> try contradiction
  next file eq =>
    obtain ⟨_,path,tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
    split at tail <;> try contradiction
    split at tail <;> try contradiction
    split at tail <;> try contradiction
    next model one =>
      simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok,Option.some.injEq] at tail
      obtain ⟨_,checks,names,tags,_,order,_,init,_,next,_,_,rfl⟩ := tail
      simp only [Bool.or_eq_true,beq_iff_eq] at order
      obtain ⟨more,noBase⟩ := Bool.and_eq_true_iff.mp checks
      refine ⟨⟨file,eq,eq_of_beq (guard_ok.mp path),rfl,rfl⟩,one,
        eq_of_beq (Bool.and_eq_true_iff.mp more).2,Option.isNone_iff_eq_none.mp noBase,
        ⟨names,tags,order⟩,init,next⟩

theorem Raw.named (r : Raw g c h) : Frame.named h.items c.model = [h.selected] := by
  have keep (items : List Item) :
      Frame.named items c.model = (models items).filter (·.name.text = c.model) := by
    induction items with
    | nil => rfl
    | cons i is ih =>
      cases i <;> first | exact ih | skip
      simp only [Frame.named,models,List.filterMap_cons] at ih ⊢
      rename_i m
      by_cases eq : m.name.text = c.model <;> simp [eq,ih]
  rw [keep,r.model,List.filter_cons]
  simp [r.name]

theorem Raw.select (r : Raw g c h) :
    SourceSem.selectModel c.model h.items = .ok h.selected := by
  change (show SourceSem.Res ModelItem from match Frame.named h.items c.model with
    | [x] => if x.base.isNone then .ok x else .gap (.frame "model base")
    | _ => .gap (.name c.model)) = _
  simp [r.named,r.base]

theorem Raw.input (r : Raw g c h) :
    Frame.selectInput g c.model = Frame.parseInput h.selected.entries := by
  obtain ⟨file,eq,path,_,items⟩ := r.file
  simp [Frame.selectInput,eq,path,items,r.named,r.base,guard]

end B1.V1.LoadProof
