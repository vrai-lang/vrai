import FamilyEvidence

/- Quantifier bodies get a fresh lexical scope after the binders. Recording
of the pattern sites survives the scope exit. -/

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

namespace Replay

def truth {s k env d e sp}
    (proof : Eval s k ([] :: env) d e (some .bool) .bool) :
    Evidence k (Returns s env (blockAt (d+1) (.mk [] e sp) (some .bool)) {ty := .bool}) :=
  proof.map fun _ _ hit => by
    unfold Returns at *
    rw [blockAt.eq_def]
    dsimp only
    rw [scope_run,StateT.run_bind,List.forIn_nil,StateT.run_pure,pure_bind]
    erw [StateT.run_bind,hit]
    rfl

def predicate {s k env d b}
    (proof : Evidence k (Returns s env (blockAt d b (some .bool)) {ty := .bool})) :
    Derivation s k env (do let _ ← blockAt d b (some .bool)) :=
  unit <| proof.map fun _ _ hit => by
    unfold Returns at *
    rw [StateT.run_bind,hit]; rfl

def quantify {s k env d b bs p w} (scope : List (String × Ty × Check.Opaque)) (g : Log → Log)
    (before : Notes → Notes) (recorded : ∀ l, notes (g l) = before (notes l))
    (ty : ∀ l, (g l).types = l.types) (refs : ∀ l, (g l).refs = l.refs)
    (bound : ∀ l, ∃ ts, (bindersAt d bs false).run (atEnv s ([]::env) l) =
      .ok ((ts,[]),atEnv s (scope :: env) (g l)))
    (proof : Evidence k (Returns s (scope :: env) (blockAt d b (some .bool)) {ty := .bool})) :
    Raw s k env d (.mk (.quant .all bs b) p) w .bool :=
  proof.pre g before recorded ty refs fun l _ hit => by
    obtain ⟨_,run⟩ := bound l
    unfold Returns at *
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k]
    rw [scope_run,StateT.run_bind]
    erw [run,ok_bind,StateT.run_bind,hit]
    rfl

def allOne {ns s k env d te name labels id q sp z b p w} {x : Ident}
    (a : Scope ns s) (r : Root s)
    (atoms : s.types[id]? = some ⟨name,.atoms labels⟩)
    (ty : scalar ns te = some (.def_ id))
    (proof : Evidence k (Returns s ([(x.text,.def_ id,.none)] :: env)
      (blockAt (d+5) b (some .bool)) {ty := .bool})) :
    Raw s k env (d+5) (.mk (.quant .all [varBinder x q sp te z] b) p) w .bool :=
  quantify _ (fun l => l.pattern sp (.def_ id)) (fun a => a.bind sp (.def_ id))
    (fun l => notes_bind l _ _) (fun _ => rfl) (fun _ => rfl)
    (fun l => ⟨_,bind_one a r d ty atoms x q sp z l env⟩) proof

def allTwo {ns s k env d te tf name labels id q sp z q' sp' z' b p w} {x y : Ident}
    (a : Scope ns s) (r : Root s)
    (atoms : s.types[id]? = some ⟨name,.atoms labels⟩)
    (ty : scalar ns te = some (.def_ id)) (ty' : scalar ns tf = some (.def_ id))
    (proof : Evidence k (Returns s ([(y.text,.def_ id,.none),(x.text,.def_ id,.none)] :: env)
      (blockAt (d+5) b (some .bool)) {ty := .bool})) :
    Raw s k env (d+5) (.mk (.quant .all [varBinder x q sp te z,varBinder y q' sp' tf z'] b) p) w .bool := by
  refine quantify _ (fun l => (l.pattern sp (.def_ id)).pattern sp' (.def_ id))
    (fun a => (a.bind sp (.def_ id)).bind sp' (.def_ id)) (by intro l; simp only [notes_bind])
    (fun _ => rfl) (fun _ => rfl) ?_ proof
  intro l
  refine ⟨[.def_ id,.def_ id],?_⟩
  have dom (e : Env) (u : Log) (t : TypeExpr) (hit : scalar ns t = some (.def_ id)) :
      (domainWantAt (d+4) (.type t) none).run (atEnv s e u) = .ok (.def_ id,atEnv s e u) :=
    domain (s := atEnv s e u) (ns := ns) ⟨⟨a.cur,a.root,a.subs,a.structs,a.types⟩,a.names⟩ d hit
      (name := name) (labels := labels) atoms
  rw [bindersAt]
  dsimp only [varBinder]
  rw [List.forIn_cons,StateT.run_bind,StateT.run_bind,StateT.run_bind,dom _ _ _ ty,ok_bind]
  have first := dom ([(x.text,.def_ id,.none)]::env) (l.pattern sp (.def_ id)) tf ty'
  simp [notePat,StateT.run_bind,atEnv,putLog,r.record,r.mono,r.synthetic,r.cur,Check.bind,
    pathText,Log.pattern,slot] at first ⊢
  erw [first]
  rfl

run_cmd Induction.audit ``allOne
run_cmd Induction.audit ``allTwo

def SegmentFn {ns id t hs} {h : Header}
    (fn : h.2.kind = .fn)
    (proof : Evidence (headerKey h) (Returns (enterBody ns id h t)
      (context ns id h).scopes (blockAt checkDepth h.2.body (some .bool)) {ty := .bool}))
    (tail : Segment ns id t hs) : Segment ns id t (h::hs) := by
  refine Segment.join (xs := [h]) (Segment.single ?_) tail
  unfold Pipeline.Surface.Tr.Fragment.checkBody
  rw [fn]
  exact predicate proof

def SegmentAction {ns id t hs} {h : Header}
    (act : h.2.kind = .action)
    (proof : Derivation (enterBody ns id h t) (headerKey h)
      (context ns id h).scopes (stepBlockAt checkDepth h.2.body (.def_ id)))
    (tail : Segment ns id t hs) : Segment ns id t (h::hs) :=
  Segment.join (Segment.action h act rfl proof) tail

run_cmd Induction.audit ``SegmentFn
run_cmd Induction.audit ``SegmentAction

end Replay
end F0029.Family.Decl
