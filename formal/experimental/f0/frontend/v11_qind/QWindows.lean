import QProof
import QDrain

/-! Check a proposed family of finite decreasing measures with a common
pool of temporary blockers. The writer supplies positions and witnesses.
Membership, source enablement and every successor are checked here. -/
namespace F0.V11.QInd
open Sym

abbrev Holder := Path × Nat
abbrev Measure := Path × Nat × List (V × Nat)

structure Plan where
  holders : List Holder
  measures : List Measure

def held (x : V) (path : Path) (v : V) : Prop := x ∈ values path v

def vacant (b : Box) (c : Cube) (x : V) (hs : List Holder) : Sx Bool :=
  every (fun h => (contents c h.1 b.shape).bind fun vs => .ok (!mem x vs)) hs

def unchanged (b : Box) (c : Cube) (w : Sv) (path : Path) : Bool :=
  match select c path b.shape, select c path w with
  | some v, some u => c.equal v u
  | _, _ => false

/-- Any new member of this field was absent from every field in the group. -/
def exclusive (b : Box) (hs : List Holder) (c : Cube) (w : Sv) (h : Holder) : Bool :=
  unchanged b c w h.1 ||
    verify (fun d => (contents d h.1 b.shape).bind fun xs =>
      (contents d h.1 w).bind fun ys =>
        every (fun x => if mem x xs then .ok true else vacant b d x hs) ys) b.dom.doms.length c

def decreases (b : Box) (c : Cube) (w : Sv) (path : Path) (strict : Bool) : Bool :=
  (!strict && unchanged b c w path) ||
    verify (fun d => (contents d path b.shape).bind fun xs =>
      if xs.isEmpty then .ok true else
        (contents d path w).bind fun ys =>
          .ok (decide (ys.length < xs.length) || (!strict && decide (ys = xs)))) b.dom.doms.length c

def Plan.extra (a : Plan) (b : Box) : Extra where
  step c w := a.holders.all (exclusive b a.holders c w) &&
    a.measures.all fun r => decreases b c w r.1 false
  fair k c w := a.measures.all fun r => k.act != r.2.1 || decreases b c w r.1 true

/-- Some fair action empties this field whenever it is nonempty. -/
def releases (b : Box) (f : Fairness) (path : Path) (k : Clause) : Bool :=
  b.forall fun c => (contents c path b.shape).bind fun vs =>
    if vs.isEmpty then .ok true else
    match (sinterp f.table c budget).rn [b.shape] (.call k.act [.var 0]) with
    | .done (w :: ws) false =>
      every (fun u => (contents c path u).bind fun xs => .ok xs.isEmpty) (w :: ws)
    | .need x => .need x
    | _ => .ok false

/-- An individual branch witnesses enablement. Totality and strict decrease
on all results of this fair action are checked separately. -/
def opens (b : Box) (f : Fairness) (path : Path) (hs : List Holder) (x : V) (t : Job) : Bool :=
  b.forall fun c => (contents c path b.shape).bind fun vs =>
    if !mem x vs then .ok true else
    (vacant b c x hs).bind fun clear => if !clear then .ok true else
      match t.tryRun f.table c with
      | .done (w :: _) false => (contents c path w).bind fun ys => .ok (decide (ys.length < vs.length))
      | .need a => .need a
      | _ => .ok false

def support (b : Box) (f : Fairness) (hs : List Holder) (r : Measure) : Bool :=
  (b.forall fun c => (contents c r.1 b.shape).bind fun vs =>
    .ok (vs.all fun x => mem x (r.2.2.map Prod.fst))) &&
  f.clauses.any fun k => k.act == r.2.1 && k.strong &&
    r.2.2.all fun (x,i) => match (b.fair f k)[i]? with
      | some t => opens b f r.1 hs x t
      | none => false

def covers (b : Box) (j : JudgedTwo) (part : Form Nat) (r : Measure) : Bool :=
  b.forall fun c => (contents c r.1 b.shape).bind fun vs =>
    if !vs.isEmpty then .ok true else
    match part with
    | .always (.eventually (.atom z)) => atom j z c b.shape
    | .leadsTo (.atom x) (.atom y) => whenPending b j ⟨x,y⟩ c fun _ => .ok false
    | _ => .ok false

def Plan.setup (a : Plan) (b : Box) (p : Program) (f : Fairness) (j : JudgedTwo) : Bool :=
  b.basic p j &&
    (j.form.conjuncts.all fun part => a.measures.any (covers b j part)) &&
    (a.holders.all fun h => f.clauses.any fun k => k.act == h.2 && releases b f h.1 k)

def Plan.check (a : Plan) (b : Box) (p : Program) (f : Fairness) (j : JudgedTwo) : Bool :=
  a.setup b p f j && a.measures.all (support b f a.holders) &&
    (b.next p).all (b.kept p j (a.extra b)) &&
    (b.fairJobs f).all (b.legal p f (a.extra b))

end F0.V11.QInd
