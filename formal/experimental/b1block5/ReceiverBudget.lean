import PassLookup

namespace B1.V1.Receiver
open Surface F0029

-- A positional first argument at a branch-local initializer. Keep the
-- original pattern, second and later actuals, tail, and all delimiters.
structure Use where
  id : Ident
  designator : Span
  head : Span
  call : Span
  arg : Expr
  rest : List Arg
  pattern : Pattern
  stmt : Span
  tail : Expr
  block : Span
  armSpan : Span

def Use.expr (u : Use) : Expr :=
  .mk (.call (.mk (.path ⟨[u.id],u.designator⟩) u.head) (.mk none u.arg :: u.rest)) u.call

def Use.arm (u : Use) : Expr :=
  .mk (.block (.mk [.let_ u.pattern none u.expr u.stmt] u.tail u.block)) u.armSpan

structure Inside (h : Header) (f : FnItem) (u : Use) : Prop where
  method : f ∈ h.methods
  action : f.kind = .action
  receiver : f.selfParam.map (·.mode) = some .move
  empty : f.params = []
  body : ∃ arms p sp, f.body = .mk [] (.mk (.any [] (.arms arms)) p) sp ∧ u.arm ∈ arms

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {t : Table} {f : FnItem} {u : Use} {root : Size}

private theorem mapped {xs : List α} {x : α} {fn : α → Option β} {ys}
    (ok : xs.mapM fn = some ys) (mem : x ∈ xs) :
    ∃ y ∈ ys, fn x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨head,hit,more,tail,rfl⟩ := ok
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,List.mem_cons_self,hit⟩
    obtain ⟨b,atKey,eq⟩ := ih tail later
    exact ⟨_,List.mem_cons_of_mem head atKey,eq⟩

theorem Inside.rootSize (i : Inside h f u) (s : Formed g c h q) (bound : Within q.cost)
    (fees : chargeHelpers (globals h.items) [] = some t) :
    ∃ size, bodySize t f = some size ∧ size.height ≤ 256 ∧
      2 * size.expanded + 12 ≤ SourceSem.budget := by
  have counts := s.counted
  simp only [costs,fees,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at counts
  obtain ⟨ws,_,_,rfl,methods,ok,tot⟩ := counts
  obtain ⟨size,mem,hit⟩ := mapped ok i.method
  rw [← tot] at bound
  exact ⟨size,hit,Strict.root_room bound (List.mem_append_right _ mem)⟩

private theorem underMax {a : Size} {xs} (mem : a ∈ xs) (f : Size → Nat) :
    f a ≤ maxOf xs f := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change f a ≤ max (f x) (maxOf xs f)
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih later) (Nat.le_max_right ..)

private theorem Inside.armSize (i : Inside h f u) (size : bodySize t f = some root) :
    ∃ arm, measure t 240 true true u.arm = some arm ∧
      arm.height + 2 ≤ root.height ∧ arm.expanded + 2 ≤ root.expanded := by
  obtain ⟨arms,p,sp,body,mem⟩ := i.body
  rw [bodySize,i.action,body] at size
  change block (measure t 241) true true true (.mk [] (.mk (.any [] (.arms arms)) p) sp) =
    some root at size
  simp only [block,List.mapM_nil,bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at size
  obtain ⟨_,_,_,rfl,_,atChoice,rfl⟩ := size
  rw [measure] at atChoice
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at atChoice
  obtain ⟨_,_,sizes,ok,rfl⟩ := atChoice
  obtain ⟨a,here,hit⟩ := mapped ok mem
  have := underMax here Size.height
  have := underMax here Size.expanded
  refine ⟨a,hit,?_⟩
  simp only [node,List.nil_append,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at *
  omega

private theorem initializer {arm} (ok : measure t 240 true true u.arm = some arm) :
    ∃ call, measure t 239 false true u.expr = some call ∧
      call.height + 2 ≤ arm.height ∧ call.expanded + 2 ≤ arm.expanded := by
  rw [Use.arm,measure,block] at ok
  simp only [List.mapM_cons,List.mapM_nil,bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,_,⟨_,⟨call,hit,rfl⟩,_,rfl,rfl⟩,_,_,rfl⟩ := ok
  refine ⟨call,hit,?_⟩
  simp only [node,List.cons_append,List.nil_append,maxOf,List.map_cons,List.map_nil,
    List.foldr_cons,List.foldr_nil]
  omega

-- The action wrapper, any, and branch block consume three source ticks.
-- The let uses eval at 509, then the call uses eval at 508 for each
-- argument. Machine.actionValue starts a fresh expression reader at 256.
structure Budget (t : Table) (f : FnItem) (u : Use) (fee size : Size) : Prop where
  measured : measure t 238 false true u.arg = some size
  descent : ∃ root call more, bodySize t f = some root ∧
    measure t 239 false true u.expr = some call ∧ call = callSize fee (size :: more) ∧
    call.height + 4 ≤ root.height ∧ call.expanded + 4 ≤ root.expanded ∧
    root.height ≤ 256 ∧ 2 * root.expanded + 12 ≤ SourceSem.budget
  reader : size.height ≤ 255
  evaluator : 2 * size.expanded + 12 ≤ 508

theorem Inside.budget (i : Inside h f u) (s : Formed g c h q) (bound : Within q.cost)
    (fees : chargeHelpers (globals h.items) [] = some t) {fee}
    (price : t.lookup u.id.text = some fee) :
    ∃ size, Budget t f u fee size := by
  obtain ⟨root,hit,hd,hn⟩ := i.rootSize s bound fees
  obtain ⟨arm,atArm,d1,n1⟩ := i.armSize hit
  obtain ⟨call,atCall,d2,n2⟩ := initializer atArm
  have eq := atCall
  rw [Use.expr,measure] at eq
  simp only [price,List.mapM_cons,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at eq
  obtain ⟨_,rfl,_,⟨child,cost,more,_,rfl⟩,rfl⟩ := eq
  unfold SourceSem.budget at hn
  have room := Strict.call_room (callee := fee) (args := child :: more)
    (visits := 255) (fuel := 508) (by omega) (by omega)
  exact ⟨child,cost,⟨root,_,more,hit,atCall,rfl,by omega,by omega,hd,hn⟩,
    (room.2 child List.mem_cons_self).1,(room.2 child List.mem_cons_self).2⟩

-- Follow an explicit assignment through the original branch and record.
-- The assignment wrapper itself is also charged by the scalar meter.
def WrittenField (e : Expr) (x : Ident) (rhs : Expr) : Prop :=
  ∃ path fs base sp, e = .mk (.struct path [] fs base) sp ∧
    fs.find? (·.1.text == x.text) = some (x,some rhs)

theorem Inside.fieldSize (i : Inside h f u) (size : bodySize t f = some root)
    {x rhs} (field : WrittenField u.tail x rhs) :
    ∃ child, measure t 238 false true rhs = some child ∧
      child.height + 5 ≤ root.height ∧ child.expanded + 5 ≤ root.expanded := by
  obtain ⟨arm,ok,d,n⟩ := i.armSize size
  rw [Use.arm,measure,block] at ok
  simp only [List.mapM_cons,List.mapM_nil,bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,_,⟨_,_,_,rfl,rfl⟩,tail,hit,rfl⟩ := ok
  obtain ⟨path,fs,base,sp,eq,found⟩ := field
  rw [eq,measure] at hit
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨fields,read,rfl⟩ := hit
  obtain ⟨slot,here,val⟩ := mapped read (List.mem_of_find?_eq_some found)
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at val
  obtain ⟨child,atChild,rfl⟩ := val
  have mem := List.mem_append_left (base.toList.map fun _ => leaf) here
  have := underMax mem Size.height
  have := underMax mem Size.expanded
  refine ⟨child,atChild,?_⟩
  simp only [node,List.cons_append,List.nil_append,maxOf,List.map_cons,List.map_nil,
    List.foldr_cons,List.foldr_nil] at *
  omega

end B1.V1.Receiver
