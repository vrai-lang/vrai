import B0Actions
import SemOutcome

namespace B1.V1
open Surface F0029.B0
open SourceSem (Val Res mapM')

theorem done_bind {x : α} {f : α → Res β} : Res.ok x >>= f = f x := rfl

-- Evaluate a finite map in written order, using a single environment.
-- The image can be indexed by any key, including field declaration name.
theorem mapped {xs : List α} {f : α → Res β} {image : α → β}
    (each : ∀ a ∈ xs, f a = .ok (image a)) :
    mapM' f xs = .ok (xs.map image) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp each
    rw [mapM',head,done_bind,ih tail]
    rfl

-- One name-indexed value function suffices for arbitrary declaration
-- and constructor orders. The fallback is unreachable on declared names.
def atName (fs : List Surface.Ident) (σ : State fs.length) (key : String) : Val :=
  match position fs key with
  | some i => .bool (σ i)
  | none => .bool false

def flags (fs : List Surface.Ident) (owner : String) (σ : State fs.length) : Val :=
  let keys := fs.map Surface.Ident.text
  .record owner keys (.ofList (keys.map (atName fs σ)))

theorem atIndex {fs : List Surface.Ident} (nd : (fs.map Surface.Ident.text).Nodup)
    (σ : State fs.length) (i : Fin fs.length) :
    atName fs σ (fs.get i).text = .bool (σ i) := by
  rw [atName,position_get fs nd]

theorem read_image (v : String → Val) {xs : List String} {k : String} (mem : k ∈ xs) :
    SourceSem.field k xs (SourceSem.Vals.ofList (xs.map v)).toList = some (v k) ∧
    SourceSem.Ident.lookup k (xs.map fun x => (x,v x)) = some (v k) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,SourceSem.Vals.ofList,SourceSem.Vals.toList,SourceSem.field,
      List.map_cons,SourceSem.Ident.lookup]
    by_cases e : k = x
    · simp [e]
    · simpa only [ite_eq_right e] using ih ((List.mem_cons.mp mem).resolve_left e)

private theorem stable {xs : List String} (nd : xs.Nodup) : xs.eraseDups.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
    have keep : xs.filter (fun b => !(b == x)) = xs :=
      List.filter_eq_self.mpr fun y hy => bne_iff_ne.mpr fun e => absent (e ▸ hy)
    rw [List.eraseDups_cons,keep,List.length_cons,List.length_cons,ih rest]

private theorem noMissing {xs ys : List String} (h : xs ⊆ ys) :
    xs.any (· ∉ ys) = false :=
  List.any_eq_false.mpr fun _ mem => by simp [h mem]

variable {s : Source} {ws : Fields} {xs : Fin s.fs.length → Term s.fs.length}

def labels (ws : Fields) := ws.map fun a => a.1.text

structure Complete (fs : List Surface.Ident) (ws : Fields) : Prop where
  distinct : (labels ws).Nodup
  closed : labels ws ⊆ fs.map Surface.Ident.text
  full : fs.map Surface.Ident.text ⊆ labels ws

theorem complete (w : Writes s.fs ws (live s.fs) xs) : Complete s.fs ws := by
  refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp w.distinct).2,?_,?_⟩
  · intro k h
    obtain ⟨_,ha,rfl⟩ := List.mem_map.mp h
    exact w.known _ ha
  · intro k h
    obtain ⟨_,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨_,_,eq,_⟩ := w.field i
    have same := List.find?_some eq
    exact List.mem_map.mpr ⟨_,List.mem_of_find?_eq_some eq,eq_of_beq same⟩

theorem Complete.clean {id : Surface.Ident} (c : Complete s.fs ws)
    (owner : (id.text == s.record.name.text || id.text == "Self") = true) (sp) :
    SourceSem.recordIssue s.record ⟨[id],sp⟩ ws none = none := by
  have closed := noMissing c.closed
  have full := noMissing c.full
  have unique := stable c.distinct
  simp only [Source.fs,labels,List.map_map,Function.comp_def] at closed full unique
  simp [SourceSem.recordIssue,Bool.or_comm _ (id.text == s.record.name.text),owner,
    unique]
  erw [closed,full]; rfl

end B1.V1
