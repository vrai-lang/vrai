import ExportBatch

namespace B1.V1.Receiver.Batch
open Surface F0029 Strict Tests

-- Read the independent frame. Collect every explicit write after a
-- single binding in an alternative, and every requested predicate tail.
def bindings : Expr → List Binding
  | .mk (.block (.mk [.let_ (.mk (.path ⟨[x],_⟩) _) none e _]
      (.mk (.struct _ [] fs _) _) _)) _ =>
    fs.filterMap fun (y,r) => r.map (fun rhs => ⟨x,e,y,rhs⟩)
  | _ => []

def pairs (d : Data) : List Binding :=
  match d.ctx.frame.next.body with
  | .mk [] (.mk (.any [] (.arms arms)) _) _ => arms.flatMap bindings
  | _ => []

def predicates (d : Data) : List (FnItem × Site) :=
  d.ctx.frame.requests.filterMap fun (_,f) =>
    match f.body with
    | .mk [] e _ => some (f,⟨e,.flag,127,241,1⟩)
    | _ => none

def roots (d : Data) :=
  let t := prices d.h
  t.map Prod.snd ++ (d.h.methods.mapM (bodySize t)).getD []

def root (d : Data) (f : FnItem) := (bodySize (prices d.h) f).getD leaf

def Charged (d : Data) (f : FnItem) :=
  bodySize (prices d.h) f = some (root d f) ∧ root d f ∈ roots d

instance (d f) : Decidable (Charged d f) := by unfold Charged; infer_instance

def Checks (d : Data) (q : Candidate) :=
  q.cost = total d.cs.length q.cost.ranges (roots d) ∧
  (d.h.methods.mapM (bodySize (prices d.h))).isSome = true ∧
  Charged d d.ctx.frame.next ∧
  (pairs d).all (fun b => decide (b.Checked d (root d d.ctx.frame.next))) = true ∧
  (predicates d).all (fun (f,a) => decide (Charged d f) &&
    decide (a.Paid d [] (root d f))) = true ∧
  (predicates d).length = d.ctx.frame.requests.length

instance (d q) : Decidable (Checks d q) := by unfold Checks; infer_instance

variable {d : Data} {q : Candidate} {l : Machine.Layout} {g : Graph} {c : _root_.Scope.Invocation}

structure Inputs (g : Graph) (c : _root_.Scope.Invocation) (d : Data) (q : Candidate) : Prop where
  formed : Formed g c d.h q
  bound : Within q.cost
  ready : ∃ vs, SourceSem.load g c.model = .ready d.ctx vs
  agreement : agrees g c.model q.reading.layout = true
  schema : Schema d.cs d.ctx d.l
  clean : Pass.Clean d.l
  empty : d.l.functions = []
  leaves : ∀ f ∈ globals d.h.items, Leaf.Covered f.body
  readings : Checks d q

def Projected (d : Data) (l : Machine.Layout) : Prop :=
  Schema d.cs d.ctx l ∧ Pass.Clean l ∧
  (∀ b ∈ pairs d, b.Proved d l) ∧
  ∀ row ∈ predicates d, 2 * (row.2.cost d).expanded ≤ 507 ∧
    ∃ t, row.2.Code d l [] (some .bool) t ∧
      ∀ σ : State d.cs, Matches σ → ∀ ys depth δ,
        Related row.2.kind (SourceSem.eval 511 d.ctx (initial d.ctx σ) row.2.e)
          (t.evalIn depth δ (stage (ambient σ) ys))

def Verified (g : Graph) (c : _root_.Scope.Invocation) (d : Data) (q : Candidate) :=
  cross g c q.reading.layout = true ∧ Agreement g c.model q.reading.layout ∧
  Checks d q ∧
  ∃ xs last, Pass.Source g c d.h q xs ∧ Pass.Finished d.l xs (globals d.h.items) last ∧
    ∀ methods, Projected d (actionLayout last methods)

theorem walk (input : Inputs g c d q) : Verified g c d q := by
  obtain ⟨formed,bound,⟨vs,ready⟩,agree,schema,clean,empty,leaves,checks⟩ := input
  obtain ⟨cr,ag⟩ := crossing (q := q) ⟨⟨d.h,formed⟩,bound⟩ agree
  obtain ⟨xs,last,src,done⟩ := ordered formed bound clean empty leaves d.ctx
  refine ⟨cr,ag,checks,xs,last,src,done,?_⟩
  intro methods
  let l := actionLayout last methods
  have s := schema.after done.built
  have fields : Schema d.cs d.ctx l :=
    ⟨s.nonempty,s.unique,s.owner,s.source,s.fields,s.columns,s.outer,s.typed⟩
  have ok : Pass.Clean l :=
    ⟨done.built.clean.tags,done.built.clean.constants,done.built.clean.ranges⟩
  have lib : Library d l xs :=
    fun same bs => Prefix.full src bound ready done.built same leaves d.cs bs
  obtain ⟨totalFee,_,next,arms,ps,_⟩ := checks
  have budget := totalFee ▸ bound
  have enough {f} (fee : Charged d f) : Room (root d f) :=
    root_room (fields := d.cs.length) (ranges := q.cost.ranges) budget fee.2
  refine ⟨fields,ok,?_,?_⟩
  · intro b mem
    exact Binding.prove (of_decide_eq_true (List.all_eq_true.mp arms b mem))
      (enough next) lib fields ok
  · rintro ⟨f,a⟩ mem
    have checked := List.all_eq_true.mp ps (f,a) mem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨σ,valid⟩ := fields.inhabited
    obtain ⟨limit,t,code⟩ := checked.2.emit (enough checked.1) lib rfl
      (fields.start ok.tags ok.constants valid) (w := some .bool) (by decide)
    exact ⟨limit,t,code,fun _ good ys depth δ =>
      (code.uniform (fields.start ok.tags ok.constants good).runtime).run ys 511 (by omega) depth δ⟩

end B1.V1.Receiver.Batch
