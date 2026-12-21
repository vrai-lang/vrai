import PredicateDeclaration
import B0Input

namespace B1.V1.Methods
open Surface F0029 Receiver SetupProof Actions

-- Index each direct read by exactly the methods already appended. The
-- table is in declaration order, even for unused or repeated requests.
inductive Sequence (cs : Columns) (ctx : SourceSem.Ctx) (last : Machine.Layout) :
    List Machine.Function → List FnItem → List Machine.Function → Prop where
  | nil : Sequence cs ctx last prev [] []
  | cons : Direct cs ctx (unscoped last prev) f t →
      Sequence cs ctx last (prev ++ [entry f t]) fs ms →
      Sequence cs ctx last prev (f :: fs) (entry f t :: ms)

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {ctx : SourceSem.Ctx} {f : FnItem} {last : Machine.Layout} {u : Frame.Input}
  {cs : Columns} {prev ms : List Machine.Function} {fs : List FnItem}

theorem Sequence.keys (seq : Sequence cs ctx last prev fs ms) :
    ms.map Machine.Function.key = fs.map (·.name.text) := by
  induction seq with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

theorem Sequence.bodies (seq : Sequence cs ctx last prev fs ms) :
    B0.roots ms = ms.map (fun d => (d.key,d.body)) := by
  induction seq with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

theorem Sequence.evidence (seq : Sequence cs ctx last prev fs ms) :
    Nonempty (Machine.Evidence (Machine.Method (packed cs)) ms) := by
  induction seq with
  | nil => exact ⟨.nil⟩
  | cons d _ ih => exact d.method.elim fun a => ih.elim fun tail => ⟨.cons a tail⟩

-- Both the raw method lookup and the filtered predicate lookup must
-- return the very body read with its own prefix. No failed-option match.
theorem Sequence.lookup (seq : Sequence cs ctx last prev fs ms)
    (nd : (fs.map (·.name.text)).Nodup) (mem : f ∈ fs) :
    ∃ before after t, ms = before ++ entry f t :: after ∧
      Direct cs ctx (unscoped last (prev ++ before)) f t ∧
      ms.find? (·.key == f.name.text) = some (entry f t) ∧
      (B0.roots ms).lookup f.name.text = some t := by
  induction seq with
  | nil => contradiction
  | @cons prev x t fs ms d sub ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨[],ms,t,rfl,by simpa using d,by simp [entry],
        by rw [(Sequence.cons d sub).bodies]; simp [entry]⟩
    · obtain ⟨left,right,b,split,read,hit,lookup⟩ := ih tail later
      have ne : x.name.text ≠ f.name.text := fun eq =>
        absent (List.mem_map.mpr ⟨_,later,eq.symm⟩)
      refine ⟨entry x t :: left,right,b,by rw [split]; rfl,by simpa using read,?_,?_⟩
      · simp [entry,ne,hit]
      · change ((x.name.text,t) :: B0.roots ms).lookup _ = _
        rw [List.lookup_cons,beq_eq_false_iff_ne.mpr ne.symm]
        exact lookup

-- The second producer loop, with the original two selected keys.
def extra (u : Frame.Input) (l : Machine.Layout) (f : FnItem) (prev : List Machine.Helper) :
    Pass.Run (ForInStep (List Machine.Helper)) := do
  let mut helpers := prev
  if f.kind == .action && f.selfParam.isSome &&
      ![u.init.member.text,u.next.member.text].contains f.name.text then
    let decl ← Machine.need (.action f.name.text) (Machine.runBlock l helpers true l.owner f)
    helpers := helpers ++ [decl]
  return .yield helpers

private theorem action (s : Formed g c h q) (mem : f ∈ h.methods)
    (pick : written h f = false) :
    f.kind = .action ∧ (f.name.text = h.init ∨ f.name.text = h.next) := by
  have nd : (h.methods.map (·.name.text)).Nodup :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (namesOf s).methods).2
  have hit : select h f.name.text = some f := Pass.found (fun x : FnItem => x.name.text) nd mem
  have kind : (f.kind == .action) = true ∧ (f.name.text = h.init ∨ f.name.text = h.next) := by
    by_cases i : f.name.text = h.init
    · rw [i] at hit
      exact ⟨(initialRead s hit).1.action,.inl i⟩
    · have j : f.name.text = h.next := by simpa [written,i] using pick
      rw [j] at hit
      exact ⟨(nextRead s hit).1.action,.inr j⟩
  obtain ⟨k,sel⟩ := kind
  exact ⟨by cases e : f.kind <;> rw [e] at k <;> first | rfl | contradiction,sel⟩

def predicates (h : Header) := h.methods.filter (·.kind == .fn)

-- Characterize the table by declaration kind independently of the
-- action selectors used to invert lexical checking.
theorem byKind (s : Formed g c h q) :
    h.methods.filter (written h) = predicates h := by
  apply List.filter_congr
  intro f mem
  cases pick : written h f with
  | false => rw [(action s mem pick).1]; rfl
  | true =>
    simp only [written,Bool.and_eq_true,bne_iff_ne] at pick
    exact (otherMethod s mem pick.1 pick.2).1.symm

theorem loop (s : Formed g c h q) (input : SetupProof.Aligned h u)
    (all : Available h ctx last) (inside : ∀ f ∈ fs, f ∈ h.methods) (prev) :
    ∃ ms, forIn fs (unscoped last prev) B0.methodStep =
        .ok (unscoped last (prev ++ ms)) ∧
      Sequence (columns h.state) ctx last prev (fs.filter (written h)) ms ∧
      ∀ l, forIn fs [] (extra u l) = .ok [] := by
  induction fs generalizing prev with
  | nil => exact ⟨[],by simp; rfl,.nil,fun _ => by simp; rfl⟩
  | cons f fs ih =>
    obtain ⟨mem,rest⟩ := List.forall_mem_cons.mp inside
    cases test : written h f with
    | false =>
      obtain ⟨kind,sel⟩ := action s mem test
      have skip : B0.methodStep f (unscoped last prev) = .ok (.yield (unscoped last prev)) := by
        rw [B0.methodStep,kind]; rfl
      have keep (l) : extra u l f [] = .ok (.yield []) := by
        rcases sel with eq | eq <;> simp [extra,input.init.2,input.next.2,eq] <;> rfl
      obtain ⟨ms,pass,seq,empty⟩ := ih rest prev
      rw [List.filter_cons,test]
      exact ⟨ms,(B0.yield_step skip).trans pass,seq,fun l =>
        (B0.yield_step (keep l)).trans (empty l)⟩
    | true =>
      obtain ⟨t,d⟩ := all prev f mem test
      have recv : f.selfParam.isSome = true := by
        have eq := d.recv
        cases h : f.selfParam <;> rw [h] at eq <;> first | rfl | contradiction
      have no : f.selfParam.isNone = false := by
        cases h : f.selfParam <;> rw [h] at recv <;> first | rfl | contradiction
      have push : B0.methodStep f (unscoped last prev) =
          .ok (.yield (unscoped last (prev ++ [entry f t]))) := by
        simp only [B0.methodStep,d.kind,no,recv,Bool.and_false,Bool.false_eq_true,ite_false,
          show (FnKind.fn == FnKind.fn) = true from rfl,Bool.and_self,ite_true,d.resolved]
        rfl
      have skip (l) : extra u l f [] = .ok (.yield []) := by rw [extra,d.kind]; rfl
      obtain ⟨ms,pass,seq,empty⟩ := ih rest (prev ++ [entry f t])
      simp only [List.filter_cons,test,ite_true]
      refine ⟨entry f t :: ms,?_,.cons d seq,fun l =>
        (B0.yield_step (skip l)).trans (empty l)⟩
      rw [B0.yield_step push]
      simpa using pass

end B1.V1.Methods
