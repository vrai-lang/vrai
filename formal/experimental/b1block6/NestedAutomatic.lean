import NestedGraph
import FreePass

namespace B1.V1.Receiver.Nested
open Surface F0029 Strict

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
set_option pp.maxSteps 100

def inner (l : Machine.Layout) := push l x.name (Machine.hint l init)

-- Each expression is compiled once. The local is arbitrary at this point,
-- including when evaluation of the initializer will never reach the tail.
structure Generated (l : Machine.Layout) (t : Machine.Term) : Prop where
  fields : Schema d.cs d.ctx l
  clean : Pass.Clean l
  introTerm : Emitted (.method d.cs) d.ctx l [] init .int start 256 none t
  rhs : ∀ a ∈ writes, ∃ u, Emitted (.method d.cs) d.ctx (inner l) [x] a.2 (kind a)
    (charge a.2) 256 ((inner l).columns.lookup a.1.text) u

theorem automatic :
    ∃ xs last, Pass.Source graph cmd d.h q xs ∧ Pass.Finished d.l xs (globals d.h.items) last ∧
      ∀ methods, ∃ t, Generated (actionLayout last methods) t := by
  obtain ⟨formed,bound,⟨vs,ready⟩,_⟩ := original
  obtain ⟨xs,last,src,done,proofs⟩ := Free.finish formed bound ready (base := d.l) ⟨rfl,rfl,rfl⟩ rfl
  refine ⟨xs,last,src,done,?_⟩
  intro methods
  let l := actionLayout last methods
  have b := schema.after done.built
  have fields : Schema d.cs d.ctx l :=
    ⟨b.nonempty,b.unique,b.owner,b.source,b.fields,b.columns,b.outer,b.typed⟩
  have clean : Pass.Clean l :=
    ⟨done.built.clean.tags,done.built.clean.constants,done.built.clean.ranges⟩
  obtain ⟨σ,ok⟩ := fields.inhabited
  have seed := fields.start clean.tags clean.constants ok
  obtain ⟨lex,cost,hd,hn,step⟩ := initializer
  obtain ⟨depth,fuel⟩ := room
  unfold SourceSem.budget at fuel
  have lib := Prefix.full src bound ready done.built (l := l) rfl proofs d.cs []
  obtain ⟨t,r⟩ := Receiver.compile lib (by rfl) lex cost seed.runtime (d := 256)
    (by omega) (w := none) (by decide)
  refine ⟨t,fields,clean,r,?_⟩
  have val := r.uniform seed.runtime
  have rel := (extend seed (Scope.initial _) step (.int 0)
    (val.known 511 (by omega)) val.hint rfl).1
  have ext := Prefix.full src bound ready done.built (l := inner l) rfl proofs d.cs [x]
  intro a mem
  obtain ⟨lexical,fee,height,_,_,_,safe⟩ := readings a mem
  have hit : (inner l).columns.lookup a.1.text = slot a := by
    change l.columns.lookup a.1.text = _
    rw [fields.columns]
    rfl
  rw [hit]
  exact Receiver.compile ext (by rfl) lexical fee rel.runtime (by omega) safe

-- A projection through the real local binding, before assembling the
-- complete simultaneous update. runBody uses 512 for the outer block,
-- 511 for the initializer and tail run, 510 for the record, 509 per RHS.
def compute (σ : State d.cs) (a : Write) :=
  let s := initial d.ctx σ
  SourceSem.eval 511 d.ctx s init >>= fun v =>
    SourceSem.eval 509 d.ctx (s.bind x.name v (SourceSem.tyOf d.ctx 511 s.tys init)) a.2

theorem Generated.project {l t} (g : Generated l t) {a} (mem : a ∈ writes) :
    ∃ u, Machine.expression (inner l) true [x.name] ((inner l).columns.lookup a.1.text)
        a.2 = some u ∧
      ∀ σ : State d.cs, Matches σ → ∀ xs depth δ,
        Related (kind a) (compute σ a)
          ((Machine.Term.bind x.name t u).evalIn depth δ (stage (ambient σ) xs)) := by
  obtain ⟨u,ev⟩ := g.rhs a mem
  refine ⟨u,ev.read,?_⟩
  intro σ ok xs depth δ
  obtain ⟨_,_,_,hi,step⟩ := initializer
  obtain ⟨_,_,_,hr,_⟩ := readings a mem
  have fuel := room.2
  unfold SourceSem.budget at fuel
  have initRoom : 2 * start.expanded ≤ 511 := by omega
  have rhsRoom : 2 * (charge a.2).expanded ≤ 509 := by omega
  have h := g.fields.start g.clean.tags g.clean.constants ok
  have first := g.introTerm.uniform h.runtime
  have v := first.run xs 511 initRoom depth δ
  unfold compute
  dsimp only
  rw [Machine.Term.evalIn]
  generalize SourceSem.eval 511 d.ctx (initial d.ctx σ) init = src,
    t.evalIn depth δ (stage (ambient σ) xs) = tgt at v ⊢
  cases v with
  | fault => exact .fault
  | ok same =>
    cases same with
    | int i =>
      have r := (extend (h.staged xs) (Scope.initial _) step (.int i)
        (first.known 511 initRoom) first.hint rfl).1
      exact (ev.uniform r.runtime).run [] 509 rhsRoom depth δ

end B1.V1.Receiver.Nested
