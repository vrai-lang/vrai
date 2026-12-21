import ScalarRecursive
import FieldGraphs

namespace B1.V1.Receiver.Nested
open Surface F0029 Strict Tests

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 80

def graph := receiverGraph% "nested"
def cmd := invocation "probe"
def d := (inputs graph cmd.model).get (by decide +kernel)
def q := (classify graph cmd).get (by decide +kernel)
def next := d.ctx.frame.next

-- Keep the original identifiers, expression spans and order.
abbrev Write := Ident × Expr

def extract : Block → Option (Ident × Expr × List Write)
  | .mk [.let_ (.mk (.path ⟨[x],_⟩) _) none e _]
      (.mk (.struct _ [] fs none) _) _ => do
    return (x,e,← fs.mapM fun (y,r) => do return (y,← r))
  | _ => none

def source := (extract next.body).get (by decide +kernel)
def x : Lex.Binder := ⟨source.1.text,source.1.span,.int⟩
def init := source.2.1
def writes := source.2.2
def env := globalsEnv d.h d.cs [x]
def table := prices d.h

theorem original :
    Formed graph cmd d.h q ∧ Within q.cost ∧
    (∃ vs, SourceSem.load graph cmd.model = .ready d.ctx vs) ∧
    cross graph cmd q.reading.layout = true ∧ Agreement graph cmd.model q.reading.layout ∧
    accepts graph cmd q.reading.layout = false ∧
    extract d.ctx.frame.next.body = some (source.1,init,writes) ∧
    d.cs.map Column.key = writes.map (·.1.text) ∧
    (globals d.h.items).map (·.name.text) = ["f","early","later","second","first","risk"] := by
  have spec := classify_iff.mp (show classify graph cmd = some q by rfl')
  obtain ⟨cr,ag⟩ := crossing spec (by rfl')
  obtain ⟨⟨h,formed⟩,bound⟩ := spec
  cases Option.some.inj (formed.original.symm.trans (show header graph cmd = some d.h by rfl'))
  exact ⟨formed,bound,⟨_,by rfl'⟩,cr,ag,by rfl',by rfl',by rfl',by rfl'⟩

theorem schema : Schema d.cs d.ctx d.l := by
  refine ⟨by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro c mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨rfl,.int⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨rfl,.int⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨rfl,.int⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨rfl,.int⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨rfl,.int⟩
  cases List.mem_singleton.mp mem
  exact ⟨rfl,.flag⟩

-- Uniform previous-body obligation only. No application or actuals here.
theorem leaves : ∀ f ∈ globals d.h.items, Leaf.Covered f.body := by
  refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, by simp⟩⟩⟩⟩⟩⟩
  all_goals apply Leaf.Covered.tail
  all_goals
    repeat' first
      | exact Flat.Slice.path _ _ _
      | exact Flat.Slice.int _ _
      | refine Flat.Slice.sub ?_ ?_
      | refine Flat.Slice.cond ?_ ?_ ?_

def root := (bodySize table next).get (by decide +kernel)
def roots := (table.map Prod.snd ++ (d.h.methods.mapM (bodySize table)).getD [])

def charge (e : Expr) := (measure table 240 false true e).getD leaf

def start := (measure table 241 false true init).getD leaf
def refs (bs : Lex.Names) (n : Nat) (e : Expr) :=
  ((Lex.resolve n (globalsEnv d.h d.cs bs) false e).map Lex.Value.uses).getD []
def kind (a : Write) := ((Lex.lookup env.fields a.1.text).map Lex.Binder.kind).getD .record
def slot (a : Write) := (d.cs.map fun c => (c.key,c.slot)).lookup a.1.text

-- Check the frozen readings at their actual traversal depths. Only the
-- enclosing action is charged as a method root.
def Checked (a : Write) : Prop :=
  supported 126 a.2 = true ∧
  Lex.resolve 126 env false a.2 = some ⟨kind a,refs [x] 126 a.2⟩ ∧
  measure table 240 false true a.2 = some (charge a.2) ∧
  (charge a.2).height + 3 ≤ root.height ∧
  (charge a.2).expanded + 3 ≤ root.expanded ∧
  charge a.2 ∉ roots ∧ slot a = shapeOf (kind a) ∧ slot a ≠ some .nat

instance (a) : Decidable (Checked a) := by unfold Checked; infer_instance

theorem readings : ∀ a ∈ writes, Checked a := by
  have h : writes.all (fun a => decide (Checked a)) = true := by decide +kernel
  exact fun a mem => of_decide_eq_true (List.all_eq_true.mp h a mem)

theorem initializer :
    supported 127 init = true ∧
    Lex.resolve 127 (globalsEnv d.h d.cs []) false init = some ⟨.int,refs [] 127 init⟩ ∧
    measure table 241 false true init = some start ∧
    start.height + 2 ≤ root.height ∧ start.expanded + 2 ≤ root.expanded ∧
    Lex.extend [] x = some [x] := by decide +kernel

theorem enclosing : bodySize table next = some root ∧
    d.h.methods[1]? = some next ∧
    (d.h.methods.mapM (bodySize table)).isSome = true ∧
    root ∈ roots ∧ q.cost = total 6 0 roots ∧ root = ⟨8,1,11,111⟩ := by
  exact ⟨by rfl',by rfl',by rfl',by decide +kernel,by rfl',by rfl'⟩

theorem room : root.height ≤ 256 ∧ 2 * root.expanded + 12 ≤ SourceSem.budget := by
  obtain ⟨_,_,_,member,eq,_⟩ := enclosing
  have paid := original.2.1
  rw [eq] at paid
  exact root_room paid member

end B1.V1.Receiver.Nested
