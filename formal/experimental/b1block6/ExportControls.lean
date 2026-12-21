import ExportApply

namespace B1.V1.Receiver.Batch.Exports
open Surface F0029 Tests

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option pp.maxSteps 80

def label (b : Binding) : Option (String × String × String × Int) :=
  match b.init with
  | .mk (.call (.mk (.path ⟨[id],_⟩) _)
      [.mk none _,.mk none (.mk (.int limit) _)]) _ =>
    some (b.name.text,b.dest.text,id.text,limit)
  | _ => none

def part (d : Data) (q : Candidate) (a : Site) (bs : Lex.Names) : Bool :=
  let refs := a.refs d bs
  let allUses := q.reading.uses
  decide (a.cost d ∉ roots d) && !refs.isEmpty &&
    (List.range allUses.length).any fun i => decide ((allUses.drop i).take refs.length = refs)

-- Check every occurrence against the scheduled pass, including the token,
-- namespace, target name, target sort and declaration span.
def sites (d : Data) (q : Candidate) : Bool :=
  (pairs d).all (fun b => part d q b.first [] && part d q b.last [b.localVar]) &&
  (predicates d).all (fun a => part d q a.2 [])

theorem identity (v) :
    (pairs (data v)).mapM label =
      some [("big","small","min",5),("small","big","min",3)] ∧
    (predicates (data v)).map (·.1.name.text) = ["not_solved"] ∧
    (candidate v).reading.layout.sites.map (fun a => (a.written.index,a.physical)) = [(0,1)] ∧
    sites (data v) (candidate v) = true := by
  cases v <;> exact ⟨by rfl',by rfl',by rfl',by decide +kernel⟩

def testForm : Expr → Option (String × Int × Bool)
  | .mk (.binary .ne (.mk (.field (.mk .selfValue _) id) _) (.mk (.int v) _)) _ =>
    some (id.text,v,false)
  | .mk (.unary .not (.mk (.binary .eq (.mk (.field (.mk .selfValue _) id) _)
      (.mk (.int v) _)) _)) _ => some (id.text,v,true)
  | _ => none

def sizes (d : Data) :=
  (pairs d).flatMap (fun b => [(b.first.cost d).nodes,(b.last.cost d).nodes]) ++
    (predicates d).map (fun a => (a.2.cost d).nodes)

-- Deliberately unequal expression trees as well as a field permutation.
theorem discriminate :
    (data .original).cs.map Column.key = ["big","small"] ∧
    (data .changed).cs.map Column.key = ["small","big"] ∧
    sizes (data .original) = [17,7,17,7,4] ∧ sizes (data .changed) = [26,7,26,16,5] ∧
    (predicates (data .original)).mapM (fun a => testForm a.2.e) = some [("big",4,false)] ∧
    (predicates (data .changed)).mapM (fun a => testForm a.2.e) = some [("big",4,true)] ∧
    agrees (graph .original) cmd.model (candidate .changed).reading.layout = false ∧
    agrees (graph .changed) cmd.model (candidate .original).reading.layout = false ∧
    sites (data .original) (candidate .changed) = false ∧
    sites (data .changed) (candidate .original) = false := by
  exact ⟨rfl,rfl,by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl'⟩

end B1.V1.Receiver.Batch.Exports
