import ReceiverCall
import ReceiverSite

namespace B1.V1.Receiver
open Surface F0029

-- Compute the scheduled signatures from the original, ordered free
-- declarations. This makes source readings independent of pass witnesses.
def signature (f : FnItem) : Option (Lex.Binder × List Lex.Kind) := do
  return (⟨f.name.text,f.name.span,← Lex.scalar f.ret⟩,(← f.params.mapM Pass.formal).map Lex.Binder.kind)

def globalsEnv (h : Header) (cs : Columns) (bs : Lex.Names := []) : Lex.Env :=
  ⟨h.state.name.text,cs.map Column.binder,
    ((globals h.items).reverse.mapM signature).getD [],bs,true⟩

def prices (h : Header) := (chargeHelpers (globals h.items) []).getD []

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {base last l : Machine.Layout} {ctx : SourceSem.Ctx} {starts}
  {xs : List Pass.Entry} {u : Leaf.Site} {fn : FnItem}

private theorem signatures {ys : List Pass.Entry} (all : ∀ a ∈ ys, Pass.Recorded a) :
    (ys.map Pass.Entry.fn).mapM signature = some (ys.map Pass.Entry.signature) := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    obtain ⟨r,tail⟩ := List.forall_mem_cons.mp all
    rw [List.map_cons,List.mapM_cons,ih tail]
    simp [signature,r.ret,r.params,Pass.Entry.signature,Pass.Entry.key]

theorem locate (src : Pass.Source g c h q xs) (bound : Within q.cost)
    (load : SourceSem.load g c.model = .ready ctx starts)
    (done : Pass.Finished base xs (globals h.items) last)
    (member : fn ∈ globals h.items) (key : u.id.text = fn.name.text)
    (leaf : Leaf.Covered fn.body) (same : l.functions = last.functions) (cs bs) :
    ∃ a prior, a ∈ xs ∧ a.fn = fn ∧ Linked a u ctx (globalsEnv h cs bs) (prices h) prior l := by
  rw [← src.original] at member
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨original,sig,fee,_,_,prior,_,prefixOK,found⟩ := Pass.aligned src load done mem
  have name : u.id.text = a.key := key
  refine ⟨a,prior,mem,rfl,src.ordered.mem mem,leaf,prefixOK.clean,(src.room bound mem).1,
    name,?_,by rw [name]; exact original,?_,?_,by rw [name,same]; exact found⟩
  · rw [SourceSem.ctorCall?,(src.functions load).2]; rfl
  · have all := signatures (ys := xs.reverse)
      (fun _ m => src.ordered.mem (List.mem_reverse.mp m))
    unfold globalsEnv
    rw [← src.original,← List.map_reverse,all,name]
    exact sig
  · rw [prices,src.charges,name]
    exact fee

end B1.V1.Receiver
