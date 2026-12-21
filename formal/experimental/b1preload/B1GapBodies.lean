import B1GapBlock

namespace B1.V1.PreLoad
open Surface F0029 Receiver SetupProof Assembly

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {f : FnItem} {env : Lex.Env}
open SourceSem (recordGap children blockExprs stmtExprs)

variable {t : Table} {m fuel : Nat} {z : Size} {e : Expr} {st : StructItem}
  {act flat outer : Bool} {ss : List Stmt} {sp : Span}


def wrap (f : FnItem) : Expr := .mk (.block f.body) f.span

theorem fnScan {b : Block} (hit : block (measure t m) false flat true b = some z)
    (paid : z.height ≤ fuel) (pos : Span) :
    recordGap st fuel (.mk (.block b) pos) = none := by
  cases b
  exact wrapped hit paid (fun _ _ a _ => scalarScan a) (fun _ a _ => scalarScan a) _

theorem helperScan (s : Formed g c h q) (room : Within q.cost) (mem : f ∈ globals h.items) :
    recordGap h.state 256 (wrap f) = none := by
  obtain ⟨xs,src⟩ := Pass.source s
  rw [← src.original] at mem
  obtain ⟨a,inside,rfl⟩ := List.mem_map.mp mem
  have recd := src.ordered.mem inside
  have cost := recd.size
  rw [bodySize,recd.fn] at cost
  exact fnScan cost (src.room room inside).1 _

theorem methodScan (s : Formed g c h q) (room : Within q.cost) (mem : f ∈ h.methods) :
    recordGap h.state 256 (wrap f) = none := by
  obtain ⟨env,refs,fixed,lex⟩ := methodRead s mem
  have fields := Fixed.names s fixed
  obtain ⟨t,z,hit,ht,_⟩ := methodSize s room mem
  by_cases init : f.name.text = h.init
  · obtain ⟨act,r,sp,v,tail,write⟩ := initRead lex init
    rw [bodySize,act,tail] at hit
    unfold wrap
    rw [tail]
    exact wrapped hit ht (fun _ _ a _ => scalarScan a)
      (fun _ a _ => recordScan fields write a) _
  simp only [Lex.method,schedule,beq_eq_false_iff_ne.mpr init,Bool.or_false,
    Bool.false_eq_true,↓reduceIte,bind,Option.bind_eq_some_iff,guard_ok] at lex
  obtain ⟨_,_,_,both,_,_,v,body,_⟩ := lex
  have same : (f.kind == .action) = (f.name.text == h.next) := by
    generalize f.kind = k at both ⊢
    cases eq : (f.name.text == h.next) <;> rw [eq] at both <;>
      cases k <;> first | rfl | contradiction
  rw [bodySize,same] at hit
  exact outerScan (env := {env with receiver := true})
    ⟨fields.owner,fields.names,fields.legal⟩ body hit ht _

-- Exactly the original order and wrappers in SourceSem.readFrame. No
-- reachability, selection, or successful evaluator is needed for this cut.
def bodies (items : List Item) := items.flatMap fun
  | .impl i => i.items.map wrap
  | .fn f => [wrap f]
  | _ => []

theorem allBodies (s : Formed g c h q) (room : Within q.cost) :
    ∀ e ∈ bodies h.items, recordGap h.state 256 e = none := by
  intro e mem
  obtain ⟨it,inside,hit⟩ := List.mem_flatMap.mp mem
  split at hit <;> try contradiction
  · rename_i impl
    obtain ⟨i,orig⟩ := originalOf s
    have belongs : impl ∈ impls h.items := List.mem_filterMap.mpr ⟨_,inside,rfl⟩
    rw [orig.impl,List.mem_singleton] at belongs
    subst impl
    obtain ⟨a,method,rfl⟩ := List.mem_map.mp hit
    exact methodScan s room (orig.methods.symm ▸ method)
  · rename_i a
    cases List.mem_singleton.mp hit
    exact helperScan s room (List.mem_filterMap.mpr ⟨_,inside,rfl⟩)

theorem scan (s : Formed g c h q) (room : Within q.cost) :
    (bodies h.items).findSome? (recordGap h.state 256) = none :=
  noHit (allBodies s room)

#print axioms helperScan
#print axioms methodScan
#print axioms allBodies
#print axioms scan

end B1.V1.PreLoad
