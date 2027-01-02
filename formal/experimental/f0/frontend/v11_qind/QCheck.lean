import QActions
import QRead
import QTotal

/-! Local proof obligations for response under fairness. Cases are requested
by the symbolic evaluator on a single action or a single predicate at a time.
An unresolved obligation is never evidence of progress. -/
namespace F0.V11.QInd
open Sym

structure Box where
  shape : Sv
  dom : Cube

def Box.Inside (b : Box) (v : V) : Prop := ∃ ρ, b.dom.Sat ρ ∧ b.shape.inst ρ = v

/-- Guess the values of the new cells in order of occurrence. Seats and fits
validate both the domains and the reconstruction, including repeated cells. -/
def extract (c : Cube) : Nat → Sv → Sv → List Sv
  | 0, _, _ => []
  | _+1, .cell _, v => [v]
  | n+1, .con _ ps, v =>
    match v.fields c with
    | some (_, vs) => (ps.zip vs).flatMap fun (p,s) => extract c n p s
    | none => []
  | n+1, .list ps, v =>
    match v.elems c with
    | some vs => (ps.zip vs).flatMap fun (p,s) => extract c n p s
    | none => []
  | _, _, _ => []

def Box.accepts (b : Box) (c : Cube) (w : Sv) : Bool :=
  let σ := extract c sameDepth b.shape w
  c.seats σ b.dom && c.fits σ b.shape w

theorem Box.accepts_sound {b : Box} {c ρ w} (sat : Cube.Sat c ρ) (ok : b.accepts c w = true) :
    b.Inside (w.inst ρ) := by
  obtain ⟨seat, fit⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨_, seats_sound sat seat, fits_sound sat fit⟩

def Box.forall (b : Box) (test : Cube → Sx Bool) : Bool :=
  verify test b.dom.doms.length b.dom

def Box.next (b : Box) (p : Program) := jobs p.prog p.next b.shape
def Box.fair (b : Box) (f : Fairness) (k : Clause) := jobs f.table k.act b.shape

def every {α} (f : α → Sx Bool) : List α → Sx Bool
  | [] => .ok true
  | x :: xs => (f x).bind fun a => if a then every f xs else .ok false

def after (p : Prog) (j : Job) (c : Cube) (post : Sv → Sx Bool) : Sx Bool :=
  match j.tryRun p c with
  | .done ws false => every post ws
  | .done _ true => .fault
  | .need w => .need w

/-- Success in one branch of a separately checked, total action. -/
def finds (p : Prog) (js : List Job) (c : Cube) (w : Sv) : Bool :=
  js.any fun j => match j.tryRun p c with
    | .done ws false => ws.any fun u => c.equal u w
    | _ => false

structure Extra where
  step : Cube → Sv → Bool
  fair : Clause → Cube → Sv → Bool

def direct : Extra := ⟨fun _ _ => true, fun _ _ _ => true⟩

def Box.legal (b : Box) (p : Program) (f : Fairness) (e : Extra) (j : Clause × Job) : Bool :=
  b.forall fun c => after f.table j.2 c fun w =>
    .ok ((c.equal b.shape w || finds p.prog (b.next p) c w) && e.fair j.1 c w)

/-- Only the state argument varies. The values bound by the source quantifier
are fixed by the two-state reader. Step predicates stay open here. -/
def atom (j : JudgedTwo) (i : Nat) (c : Cube) (v : Sv) : Sx Bool :=
  match nth j.atoms i with
  | some ⟨e, args, none⟩ =>
    (sev j.table c budget (v :: args.map Sv.val) e).bind (Sv.truth c)
  | _ => .need .stuck

def defined (x : Sx Bool) : Sx Bool := x.bind fun _ => .ok true

def Box.slot (b : Box) (p : Program) (i : Nat) : Bool :=
  b.forall fun c =>
    let e := Core.call i [.var 0]
    if Typed.check p.prog c budget [b.shape] .boolean e then .ok true
    else defined ((sev p.prog c budget [b.shape] e).bind (Sv.truth c))

structure Response where
  src : Nat
  dst : Nat

def whenPending (b : Box) (j : JudgedTwo) (r : Response) (c : Cube) (test : Unit → Sx Bool) : Sx Bool :=
  (atom j r.src c b.shape).bind fun a =>
    if !a then .ok true else (atom j r.dst c b.shape).bind fun z =>
      if z then .ok true else test ()

/-- If the inputs of the outer operation are unchanged, the premise is
unchanged. It is unnecessary to decide the old and new value separately. -/
def framed (j : JudgedTwo) (i : Nat) (c : Cube) (v w : Sv) : Bool :=
  match nth j.atoms i with
  | some ⟨.op _ es,args,none⟩ =>
    let inputs := fun u => sEvals (sev j.table c (budget-1) (u :: args.map Sv.val)) es
    match inputs v, inputs w with
    | .ok xs, .ok ys => c.equal (.list xs) (.list ys)
    | _,_ => false
  | _ => false

/-- Split any remaining cells only after the branch has run, and separately
for each conjunct. Testing an unrelated participant cannot multiply the cost
of evaluating a guard. -/
def Box.preserve (b : Box) (j : JudgedTwo) (c : Cube) (w : Sv) (r : Response) : Bool :=
  framed j r.src c b.shape w || verify (fun d => whenPending b j r d fun _ =>
    (atom j r.src d w).bind fun a => if a then .ok true else atom j r.dst d w) b.dom.doms.length c

def Box.landing (b : Box) (j : JudgedTwo) (e : Extra) (c : Cube) (w : Sv) : Sx Bool :=
  .ok ((b.accepts c w && e.step c w) &&
    j.form.conjuncts.all fun
    | .always (.eventually (.atom _)) => true
    | .leadsTo (.atom x) (.atom y) => b.preserve j c w ⟨x,y⟩
    | _ => false)

def Box.kept (b : Box) (p : Program) (j : JudgedTwo) (e : Extra) (t : Job) : Bool :=
  b.forall fun c => after p.prog t c (b.landing j e c)

/-- A helper must actually produce a successor. Every outcome reaches a
goal false at the source, hence at least one outcome changes state. -/
def Box.finish (b : Box) (f : Fairness) (j : JudgedTwo) (r : Response) (k : Clause) : Bool :=
  b.forall fun c => whenPending b j r c fun _ =>
    match (sinterp f.table c budget).rn [b.shape] (.call k.act [.var 0]) with
    | .done (w :: ws) false => every (atom j r.dst c) (w :: ws)
    | .need x => .need x
    | _ => .ok false

def Box.basic (b : Box) (p : Program) (j : JudgedTwo) : Bool :=
  !p.bounded && p.terminal.isNone && !p.starts.isEmpty &&
    p.starts.all (fun v => b.accepts blank (.val v)) &&
    p.invariants.all (b.slot p) &&
    (j.form.atoms.all fun i => b.forall fun c => defined (atom j i c b.shape))

def Box.setup (b : Box) (p : Program) (f : Fairness) (j : JudgedTwo) : Bool :=
  b.basic p j &&
    j.form.conjuncts.all fun
      | .leadsTo (.atom x) (.atom y) => f.clauses.any (b.finish f j ⟨x,y⟩)
      | _ => false

def Box.fairJobs (b : Box) (f : Fairness) := f.clauses.flatMap fun k => (b.fair f k).map (k, ·)

def Box.check (b : Box) (p : Program) (f : Fairness) (j : JudgedTwo) : Bool :=
  b.setup p f j && (b.next p).all (b.kept p j direct) && (b.fairJobs f).all (b.legal p f direct)

end F0.V11.QInd
