import PassSource
import ModelBlocks

namespace B1.V1.Pass
open Surface F0029
open Machine (resolveValue)

structure Clean (l : Machine.Layout) : Prop where
  tags : l.tags = []
  constants : l.constants = []
  ranges : l.ranges = []

def push (l : Machine.Layout) (f : Machine.Function) :=
  {l with functions := l.functions ++ [f]}

-- A derivation records the exact layout at each declaration. There is
-- no oracle for a final lookup and no right to see a later declaration.
inductive Built (base : Machine.Layout) : List Entry → Machine.Layout → Prop
  | empty : Clean base → base.functions = [] → Built base [] base
  | add {pre l} {a : Entry} {f : Machine.Function} :
      Built base pre l → resolveValue l false a.fn = some f → f.key = a.key →
      Built base (pre ++ [a]) (push l f)

variable {base l : Machine.Layout} {xs pre : List Entry} {a : Entry}

theorem Built.clean (b : Built base xs l) : Clean l := by
  induction b with
  | empty h _ => exact h
  | add _ _ _ ih => exact ⟨ih.tags,ih.constants,ih.ranges⟩

theorem Built.keys (b : Built base xs l) :
    l.functions.map Machine.Function.key = xs.map Entry.key := by
  induction b with
  | empty _ h => simp [h]
  | add _ _ eq ih => simp [push,ih,eq]

-- Key uniqueness is needed even though the two lists are produced in
-- the same order. find? always takes the first matching declaration.
theorem found {α} (key : α → String) {items : List α} {x : α}
    (nd : (items.map key).Nodup) (mem : x ∈ items) :
    items.find? (fun y => key y == key x) = some x := by
  induction items with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨no,more⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl | later
    · simp
    have ne : key y ≠ key x := fun eq => no (List.mem_map.mpr ⟨x,later,eq.symm⟩)
    simp [ne,ih more later]

theorem Built.origin (b : Built base xs l) (mem : a ∈ xs) :
    ∃ left right prior f, xs = left ++ a :: right ∧ Built base left prior ∧
      resolveValue prior false a.fn = some f ∧ f.key = a.key ∧ f ∈ l.functions := by
  induction b with
  | empty => contradiction
  | @add pre before e f built read key ih =>
    rcases List.mem_append.mp mem with old | last
    · obtain ⟨left,right,prior,g,eq,earlier,compiled,name,hit⟩ := ih old
      exact ⟨left,right ++ [e],prior,g,by simp [eq],earlier,compiled,name,
        List.mem_append_left _ hit⟩
    · cases List.mem_singleton.mp last
      exact ⟨pre,[],before,f,rfl,built,read,key,by simp [push]⟩

theorem Built.lookup (b : Built base xs l) (nd : (xs.map Entry.key).Nodup) (mem : a ∈ xs) :
    ∃ left right prior, xs = left ++ a :: right ∧ Built base left prior ∧
      l.functions.find? (·.key == a.key) = resolveValue prior false a.fn := by
  obtain ⟨left,right,prior,f,eq,build,read,key,hit⟩ := b.origin mem
  have search := found Machine.Function.key (by rw [b.keys]; exact nd) hit
  rw [key] at search
  exact ⟨left,right,prior,eq,build,search.trans read.symm⟩

-- Actual inner forIn step in resolveInline. A failed read queues the
-- function for another pass. The induction below shows an empty retry list.
abbrev State := Machine.Layout × List FnItem
abbrev Run := Except Machine.Stop

def step (f : FnItem) (st : State) : Run (ForInStep State) :=
  match resolveValue st.1 false f with
  | some decl => pure (.yield (push st.1 decl,st.2))
  | _ => pure (.yield (st.1,f :: st.2))

def first (l : Machine.Layout) (fs : List FnItem) : Run State :=
  forIn fs (l,[]) step

def iteration (_ : FnItem) (st : State) : Run (ForInStep State) := do
  let result ← first st.1 st.2
  let later := result.2
  if later.isEmpty then return .done (result.1,st.2)
  if later.length == st.2.length then
    throw (.function (← Machine.need .declarations st.2.head?).name.text)
  return .yield (result.1,later.reverse)

def rounds (l : Machine.Layout) (fs : List FnItem) : Run State :=
  forIn fs (l,fs) iteration

def reorder (l : Machine.Layout) (fs : List FnItem) : Run (List Machine.Function) :=
  fs.mapM fun f => Machine.need (.function f.name.text) (l.functions.find? (·.key == f.name.text))

-- The one remaining compilation obligation sees the actual prefix, its
-- order proof, and exactly one source body. It cannot prescribe a schedule.
def Compile (base : Machine.Layout) (es : List Entry) :=
  ∀ pre a rest l, es = pre ++ a :: rest → Built base pre l → Recorded a → Before pre a →
    ∃ f, resolveValue l false a.fn = some f ∧ f.key = a.key

theorem walk {es} (build : Compile base es) (ord : Ordered pre xs)
    (eq : es = pre ++ xs) (start : Built base pre l) :
    ∃ last, first l (xs.map Entry.fn) = .ok (last,[]) ∧ Built base es last := by
  induction xs generalizing pre l with
  | nil =>
    rw [List.append_nil] at eq
    subst es
    exact ⟨l,by simp [first]; rfl,start⟩
  | cons a xs ih =>
    obtain ⟨⟨ok,prior⟩,ordered⟩ := ord.head
    obtain ⟨f,read,key⟩ := build pre a xs l eq start ok prior
    obtain ⟨last,loop,done⟩ := ih ordered (by simpa using eq) (.add start read key)
    refine ⟨last,?_,done⟩
    have one : step a.fn (l,[]) = .ok (.yield (push l f,[])) := by simp [step,read]; rfl
    rw [first,List.map_cons,List.forIn_cons,one]
    exact loop

theorem once {fs} (ok : first base fs = .ok (l,[])) :
    rounds base fs = .ok (l,fs) := by
  cases fs with
  | nil =>
    simp [first] at ok
    cases ok
    rfl
  | cons f fs =>
    rw [rounds,List.forIn_cons]
    simp only [iteration,ok]
    rfl

private theorem reorderAll {fs : List FnItem} {codes : List Machine.Function}
    (eq : codes.map Machine.Function.key = fs.map (·.name.text))
    (nd : (l.functions.map Machine.Function.key).Nodup)
    (incl : ∀ f ∈ codes, f ∈ l.functions) : reorder l fs = .ok codes := by
  induction fs generalizing codes with
  | nil => cases codes <;> first | rfl | contradiction
  | cons f fs ih =>
    cases codes with
    | nil => contradiction
    | cons g gs =>
      obtain ⟨key,more⟩ := List.cons.inj eq
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp incl
      have hit := found Machine.Function.key nd head
      rw [key] at hit
      have rest := ih more tail
      unfold reorder at rest ⊢
      rw [List.mapM_cons,rest]
      simp only [hit,Machine.need]
      rfl

theorem Built.reorder (b : Built base xs l) (nd : (xs.map Entry.key).Nodup) :
    Pass.reorder l (xs.map Entry.fn) = .ok l.functions :=
  reorderAll (by rw [b.keys,List.map_map]; rfl) (by rw [b.keys]; exact nd) (fun _ h => h)

end B1.V1.Pass
