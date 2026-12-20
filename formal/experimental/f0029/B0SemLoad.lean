import B0SemWrites

namespace F0029.B0
open Surface
open SourceSem (Val)
set_option Elab.async false

theorem bool_type {t} (h : namedType "Bool" t = true) (fr : SourceSem.Frame) :
    SourceSem.rangesIn 16 t = [] ∧ SourceSem.typeBound fr SourceSem.bodyDepth t = .ok false := by
  unfold namedType at h
  split at h <;> try contradiction
  refine ⟨rfl,?_⟩
  rw [SourceSem.bodyDepth,SourceSem.typeBound,eq_of_beq h]
  rfl

theorem no_bounds {ds : List FieldDecl} (types : ∀ d ∈ ds, namedType "Bool" d.ty = true)
    (fr : SourceSem.Frame) :
    ds.flatMap (fun d => SourceSem.rangesIn 16 d.ty) = [] ∧
    SourceSem.mapM' (fun d => SourceSem.typeBound fr SourceSem.bodyDepth d.ty) ds =
      .ok (List.replicate ds.length false) := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp types
    obtain ⟨ranges,bound⟩ := bool_type head fr
    obtain ⟨rest,marks⟩ := ih tail
    constructor
    · rw [List.flatMap_cons,ranges,rest]; rfl
    · rw [SourceSem.mapM',bound,res_ok,marks,res_ok,List.length_cons,List.replicate_succ]
      rfl

theorem no_generated (fr : SourceSem.Frame)
    (types : ∀ d ∈ fr.state.fields, namedType "Bool" d.ty = true) (v : Val) :
    SourceSem.generated fr v = .ok none := by
  have empty (n : Nat) : (List.replicate n false).any id = false := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.any_cons,ih]; rfl
  rw [SourceSem.generated,(no_bounds types fr).2,res_ok,empty]
  rfl

variable {s : Source} {ini nxt : FnItem} {ps : SemRequests} {sf : Span} {g : Graph} {m : String}

theorem source_load {v} (frame : SourceSem.readFrame g m = .ok (semFrame s ini nxt ps sf))
    (types : ∀ d ∈ s.record.fields, namedType "Bool" d.ty = true)
    (start : SourceSem.runBody ⟨semFrame s ini nxt ps sf,[]⟩ none ini = .done [v] false) :
    SourceSem.load g m = .ready ⟨semFrame s ini nxt ps sf,[]⟩ [v] := by
  let fr := semFrame s ini nxt ps sf
  have free : SourceSem.boundTypes fr = [] := by
    change [] ++ [] ++ s.record.fields.flatMap (fun d => SourceSem.rangesIn 16 d.ty) = []
    rw [(no_bounds types fr).1]; rfl
  rw [SourceSem.load,frame]
  have constants : SourceSem.evalConsts fr [] (SourceSem.constOrder fr.consts) =
      .inr ⟨fr,[]⟩ := rfl
  dsimp only
  erw [constants]
  dsimp only
  erw [free]
  change (match SourceSem.runBody ⟨fr,[]⟩ none ini with
    | .gap g => SourceSem.Loaded.gap g
    | .done _ true => .stop .initFault
    | .done [] false => .stop .emptyStart
    | .done sts false => .ready ⟨fr,[]⟩ (SourceSem.dedup sts)) = _
  rw [start]
  rfl

end F0029.B0
