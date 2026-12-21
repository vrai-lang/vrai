import ReceiverLookup
import FieldGraphs

namespace B1.V1.Receiver.Calls
open Surface F0029 Strict Tests

set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option pp.maxSteps 80

-- Use the original first and second declarations and receiver layout.
-- The argument probes below are development expressions in that scope.
def graph := receiverGraph% "laterActual"
def cmd := invocation "probe"
def d := (inputs graph cmd.model).get (by decide +kernel)
def q := (classify graph cmd).get (by decide +kernel)

def state : State d.cs := fun i => if i.val = 0 then (.int 7,.int 7) else (.int 1,.int 1)
def b : Lex.Binder := ⟨"x",default,.int⟩
def env := globalsEnv d.h d.cs [b]
def s := (initial d.ctx state).bind "x" (.int 42) (some .int)
def ρ := (ambient state).extend "x" (.int 42)
def Γ := Machine.Context.extend (Machine.Context.receiver (packed d.cs)) "x" .int

theorem setup :
    ∃ xs last, Pass.Source graph cmd d.h q xs ∧ Within q.cost ∧
      Pass.Finished d.l xs (globals d.h.items) last ∧
      (∃ starts, SourceSem.load graph cmd.model = .ready d.ctx starts) ∧
      Rel d.cs [b] d.ctx (push last "x" none) s ρ state ∧ Scope d.cs [b] Γ ∧
      ∀ f ∈ globals d.h.items, Leaf.Covered f.body := by
  obtain ⟨⟨h,formed⟩,bound⟩ := classify_iff.mp
    (show classify graph cmd = some q by rfl')
  cases Option.some.inj (formed.original.symm.trans (show header graph cmd = some d.h by rfl'))
  have leaves : ∀ f ∈ globals d.h.items, Leaf.Covered f.body := by
    intro f mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact .tail (.path _ _ _)
    cases List.mem_singleton.mp later
    exact .tail (.path _ _ _)
  have schema : Schema d.cs d.ctx d.l := by
    refine ⟨by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro c mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨rfl,.int⟩
    cases List.mem_singleton.mp later
    exact ⟨rfl,.int⟩
  have ok : Matches state := Fin.cases (.int 7) (Fin.cases (.int 1) (fun i => Fin.elim0 i))
  obtain ⟨xs,last,src,done⟩ := ordered formed bound (base := d.l) ⟨rfl,rfl,rfl⟩ rfl leaves d.ctx
  have h := (schema.after done.built).start done.built.clean.tags done.built.clean.constants ok
  obtain ⟨rel,scope⟩ := extend (b := b) h (Scope.initial _) (by rfl') (.int 42) .int (.inl rfl) rfl
  refine ⟨xs,last,src,bound,done,?_,rel,scope,leaves⟩
  exact ⟨_,by rfl'⟩

def zero : Expr := .mk (.int 0) default
def one : Expr := .mk (.int 1) default
def top : Expr := .mk (.int 9223372036854775807) default
def sub (x y : Expr) : Expr := .mk (.binary .sub x y) default
def overflow := sub top (sub zero one)
def guarded (b : Bool) := Flat.branch (.mk (.bool b) default) overflow zero default default default default
def x := field ⟨"x",default⟩ default default
def y := field ⟨"y",default⟩ default default
def add (a b : Expr) : Expr := .mk (.binary .add a b) default
def site (name : String) (a b : Expr) : Leaf.Site :=
  ⟨⟨name,default⟩,default,default,default,[.mk none a,.mk none b]⟩

def expected : Option Int → SourceSem.Res SourceSem.Val
  | none => .fault
  | some i => .ok (.int i)
def compiled : Option Int → TypedTLA.EvalRes
  | none => .err
  | some i => .ok (.int i)

def Observed (u : Leaf.Site) (z : Option Int) :=
  SourceSem.eval 32 d.ctx s u.expr = expected z ∧
  ∃ xs last t, Pass.Source graph cmd d.h q xs ∧ Pass.Finished d.l xs (globals d.h.items) last ∧
    Machine.visit 16 (push last "x" none) true ["x"] none u.expr = some t ∧
    (∀ Φ, ∃ ev : Machine.ValueIn Φ Γ t .int, Machine.inferIn Φ Γ t = some ⟨_,ev⟩) ∧
    ∀ hidden depth δ, t.evalIn depth δ (stage ρ hidden) = compiled z

def price (u : Leaf.Site) := (measure (prices d.h) 16 false true u.expr).getD leaf
def refs (u : Leaf.Site) := ((Lex.resolve 16 env false u.expr).map Lex.Value.uses).getD []

private theorem check {u z} {f : FnItem} (mem : f ∈ globals d.h.items)
    (name : u.id.text = f.name.text)
    (lex : Lex.resolve 16 env false u.expr = some ⟨.int,refs u⟩)
    (cost : measure (prices d.h) 16 false true u.expr = some (price u))
    (room : (price u).height ≤ 16 ∧ 2 * (price u).expanded ≤ 32)
    (args : ∀ arg ∈ u.args, Derives (SourceSem.argValue arg))
    (srcValue : SourceSem.eval 32 d.ctx s u.expr = expected z) : Observed u z := by
  obtain ⟨xs,last,src,bound,done,⟨_,ready⟩,a,scope,leaves⟩ := setup
  obtain ⟨_,_,_,_,link⟩ := locate src bound ready done mem name (leaves _ mem)
    (l := push last "x" none) rfl d.cs [b]
  obtain ⟨t,r⟩ := invoke link (by rfl) lex cost args a.runtime (d := 15) room.1 (w := none) (by decide)
  refine ⟨srcValue,xs,last,t,src,done,r.visit,?_,?_⟩
  · intro Φ
    obtain ⟨_,eq,ev⟩ := r.infer scope Φ
    cases Option.some.inj eq
    exact ev
  · intro hidden depth δ
    have run := (r.uniform a.runtime).run hidden 32 room.2 depth δ
    rw [srcValue] at run
    generalize Machine.Term.evalIn .. = v at run ⊢
    cases z with
    | none => cases run; rfl
    | some => cases run with | ok same => cases same; rfl

private theorem pair {name a b} (left : Derives a) (right : Derives b) :
    ∀ arg ∈ (site name a b).args, Derives (SourceSem.argValue arg) :=
  List.forall_mem_cons.mpr ⟨left,List.forall_mem_cons.mpr ⟨right,by simp⟩⟩

def first := ((globals d.h.items)[0]?).get (by decide +kernel)
def second := ((globals d.h.items)[1]?).get (by decide +kernel)

-- The earlier formal x=0 must not replace either local x=42 or self.y.
theorem later :
    Observed (site "second" zero (add (Raw.path ⟨"x",default⟩ default default) y)) (some 43) := by
  refine check (f := second) (List.mem_of_getElem? (i := 1) (by rfl')) rfl (by rfl') rfl (by decide +kernel)
    (pair (Derives.flat (.int _ _)) (Derives.add
      (Derives.flat (.path _ _ _)) (Derives.project _ _ _)))
    (by rfl')

theorem unused : Observed (site "first" x (add top y)) none := by
  refine check (f := first) (List.mem_of_getElem? (i := 0) (by rfl')) rfl (by rfl') rfl (by decide +kernel)
    (pair (Derives.project _ _ _) (Derives.add (Derives.flat (.int _ _)) (Derives.project _ _ _)))
    (by rfl')

theorem masked (guard : Bool) :
    Observed (site "first" x (guarded guard)) (if guard then none else some 7) := by
  cases guard <;>
    refine check (f := first) (List.mem_of_getElem? (i := 0) (by rfl')) rfl (by rfl') rfl (by decide +kernel)
      (pair (Derives.project _ _ _) (Derives.flat (.cond (.bool _ _)
        (.sub (.int _ _) (.sub (.int _ _) (.int _ _))) (.int _ _)))) (by rfl')

-- A present receiver in the caller grants no access to a free body.
theorem freeBody {us vs} (pars : Parameters second.params us vs)
    (nd : (keys vs).Nodup) (xs) :
    ∃ last e, SourceSem.bindParams d.ctx ⟨[],none,[]⟩ second.params us = .ok e ∧
      e.self = none ∧ Typed (vars vs) e (enter (stage ρ xs) vs)
        ((push last "x" none).scope second.params (formalHints (vars vs))) ∧
      Machine.visit 16 ((push last "x" none).scope second.params (formalHints (vars vs)))
        false (Flat.names (vars vs)) none y = none := by
  obtain ⟨_,last,_,_,_,_,a,_⟩ := setup
  exact ⟨last,isolated a pars nd xs ⟨"y",default⟩ default default 15 _ (by decide)⟩

theorem gaps (hidden depth δ) :
    let u := site "first" x (add top y)
    SourceSem.eval 1 d.ctx s u.expr = .gap .fuel ∧
    ∃ last t, Machine.visit 0 last true ["x"] none u.expr = none ∧
      Machine.visit 16 last true ["x"] none u.expr = some t ∧
      t.evalIn depth δ (stage ρ hidden) = .err ∧
      ¬Related .int (SourceSem.eval 1 d.ctx s u.expr) (t.evalIn depth δ (stage ρ hidden)) := by
  obtain ⟨_,_,last,t,_,_,hit,_,ev⟩ := unused
  exact ⟨by rfl',push last "x" none,t,rfl,hit,ev hidden depth δ,no_gap⟩

end B1.V1.Receiver.Calls
