import SymEdge
import V11RefineQuote

/-!
# Refinement maps by a symbolic invariant

`F0.V11.SafeR` asks more than `SafeS`: every raw start maps to a start of the spec, every raw step from a state
within the constraints leaves the image as it is or is a step of the spec, and the map and the spec's step
answer at both ends. `mapCheck` shows this for one request from an arbitrary state of the invariant, and lists no
state, no start and no image.

The image of a state is a term, as the state is. Where it depends on more cells than can be split, `Two` gives
new cells to its parts and says how the parts of source and target go together. So the image of six processes
takes the cases of each process apart from those of the others.

Each request runs on the table that the loader links for it (`Refined.table`). `AroundR` reads the requests from
the source without running `init`.
-/

namespace F0.V11.Sym
open SourceSem (Res Gap)
open F0.Canonical (Coverage)

/-! ## One expression in two environments -/

/-- How to evaluate an expression in the environments of a source and a target together. -/
inductive Two where
  /-- The evaluator gives both values here. -/
  | plain
  /-- Both values are equal in every case. One new cell stands for them. -/
  | same (d : Dom) (tree : Case Unit)
  /-- A new cell for each value. -/
  | apart (a b : Dom) (tree : Case Unit)
  /-- One for each argument of a constructor, a list or an operator. -/
  | parts (kids : List Two)
  /-- The body of a function. The evaluator gives its arguments. -/
  | call (kid : Two)
  /-- One for each element of the domain of a comprehension. -/
  | each (kids : List Two)

/-- A domain for a new cell. A mark is about another cell, so it is none. -/
def Dom.plain : Dom → Bool
  | .mark .. => false
  | _ => true

/-- The context, with new cells, and the two values in it. -/
abbrev Both := Ctx → Nat → List Sv → List Sv → Core → Two → Option (Ctx × Sv × Sv)

section
variable (T : Tables) (q : Prog)

def twoArgs (rec : Both) (n : Nat) (ea eb : List Sv) : Ctx → List Core → List Two →
    Option (Ctx × List Sv × List Sv)
  | x, [], [] => some (x, [], [])
  | x, e :: es, t :: ts => if wfs x.cube ea && wfs x.cube eb then match rec x n ea eb e t with
      | some (y, a, b) => if a.wf y.cube && b.wf y.cube then match twoArgs rec n ea eb y es ts with
          | some (z, as, bs) => some (z, a :: as, b :: bs)
          | none => none
        else none
      | none => none
    else none
  | _, _, _ => none

/-- The lists that the body gives for each pair of elements, joined. -/
def twoEach (rec : Both) (n : Nat) (ea eb : List Sv) (e : Core) : Ctx → List Sv → List Sv → List Two →
    Option (Ctx × List Sv × List Sv)
  | x, [], [], [] => some (x, [], [])
  | x, s :: ss, t :: ts, k :: ks =>
    if (wfs x.cube ea && wfs x.cube eb) && (wfs x.cube ss && wfs x.cube ts) then
      match rec x n (s :: ea) (t :: eb) e k with
      | some (y, a, b) => match a.elems y.cube, b.elems y.cube with
        | some as, some bs => if wfs y.cube as && wfs y.cube bs then
            match twoEach rec n ea eb e y ss ts ks with
            | some (z, us, vs) => some (z, as ++ us, bs ++ vs)
            | none => none
          else none
        | _, _ => none
      | none => none
    else none
  | _, _, _, _ => none

def twoParts (rec : Both) (x : Ctx) (n : Nat) (ea eb : List Sv) (ts : List Two) : Core → Option (Ctx × Sv × Sv)
  | .con i args => match twoArgs rec n ea eb x args ts with
    | some (y, as, bs) => some (y, .con i as, .con i bs)
    | none => none
  | .list args => match twoArgs rec n ea eb x args ts with
    | some (y, as, bs) => some (y, .list as, .list bs)
    | none => none
  | .op o args => match twoArgs rec n ea eb x args ts with
    | some (y, as, bs) => match sapply y.cube o as, sapply y.cube o bs with
      | .ok a, .ok b => some (y, a, b)
      | _, _ => none
    | none => none
  | _ => none

/-- The domain of a new cell for a value that is one term in both environments. -/
def inSame (d : Dom) (n : Nat) (ea eb : List Sv) (e : Core) (x : Ctx) : Bool :=
  match sev q x.cube n ea e, sev q x.cube n eb e with
  | .ok a, .ok b => x.cube.inDom [] d a && x.cube.equal a b
  | _, _ => false

def inBoth (d d' : Dom) (n : Nat) (ea eb : List Sv) (e : Core) (x : Ctx) : Bool :=
  match sev q x.cube n ea e, sev q x.cube n eb e with
  | .ok a, .ok b => x.cube.inDom [] d a && x.cube.inDom [] d' b
  | _, _ => false

def two : Nat → Both
  | 0, _, _, _, _, _, _ => none
  | k + 1, x, n, ea, eb, e, t => match t with
    | .plain => match sev q x.cube n ea e, sev q x.cube n eb e with
      | .ok a, .ok b => some (x, a, b)
      | _, _ => none
    | .same d tree => if d.plain && (x.closed [] [] && Case.check T (fun y _ => inSame q d n ea eb e y) deep x tree) then
        some (x.add [d], .cell x.cube.doms.length, .cell x.cube.doms.length) else none
    | .apart d d' tree => if (d.plain && d'.plain) &&
        (x.closed [] [] && Case.check T (fun y _ => inBoth q d d' n ea eb e y) deep x tree) then
        some (x.add [d, d'], .cell x.cube.doms.length, .cell (x.cube.doms.length + 1)) else none
    | .parts kids => match n with
      | n + 1 => twoParts (two k) x n ea eb kids e
      | 0 => none
    | .call kid => match n, e with
      | n + 1, .call f args => match sEvals (sev q x.cube n ea) args, sEvals (sev q x.cube n eb) args, nth q.funcs f with
        | .ok as, .ok bs, some b => two k x n (sFrame as []) (sFrame bs []) b kid
        | _, _, _ => none
      | _, _ => none
    | .each kids => match n, e with
      | n + 1, .collect d b => match sElements x.cube (sev q x.cube n ea d), sElements x.cube (sev q x.cube n eb d) with
        | .ok ss, .ok ts => match twoEach (two k) n ea eb b x ss ts kids with
          | some (y, as, bs) => some (y, .list as, .list bs)
          | none => none
        | _, _ => none
      | _, _ => none
end

/-- `y` has the cells of `x` with their values, and maybe more. -/
structure Grown (T : Tables) (x : Ctx) (ρ : Nat → V) (y : Ctx) (ρ' : Nat → V) : Prop where
  valid : y.Valid T ρ'
  same : Same x.cube ρ ρ'
  more : ∀ i, (nth x.cube.doms i).isSome = true → (nth y.cube.doms i).isSome = true

theorem Grown.refl {T x ρ} (v : x.Valid T ρ) : Grown T x ρ x ρ := ⟨v, fun _ _ => rfl, fun _ h => h⟩

theorem Grown.trans {T x ρ y ρ' z ρ''} (a : Grown T x ρ y ρ') (b : Grown T y ρ' z ρ'') : Grown T x ρ z ρ'' :=
  ⟨b.valid, fun i h => (b.same i (a.more i h)).trans (a.same i h), fun i h => b.more i (a.more i h)⟩

theorem grown_add {T} {x : Ctx} {ρ ds ws} (v : x.Valid T ρ) (closed : x.closed [] [] = true) (fill : Fill ds ws) :
    Grown T x ρ (x.add ds) (extend ρ x.cube.doms.length ws) :=
  ⟨valid_add v closed fill, same_extend, fun i h => by
    have := below h
    simp only [Ctx.add, Cube.add, nth_get] at h ⊢
    rwa [List.getElem?_append_left this]⟩

theorem fill_one {ρ : Nat → V} {d : Dom} {v ds vs} (ok : d.plain = true) (h : d.Has ρ v) (rest : Fill ds vs) :
    Fill (d :: ds) (v :: vs) := by
  cases d with
  | fin => exact .cons h rest
  | int => obtain ⟨z, rfl⟩ := h; exact .int rest
  | any => exact .any rest
  | mark => cases ok

section
variable {T : Tables} {q : Prog}

/-- Both values are what the canonical evaluator gives in the two environments. -/
def BothSound (T : Tables) (q : Prog) (rec : Both) : Prop :=
  ∀ {x n ea eb e t y a b ρ}, x.Valid T ρ → rec x n ea eb e t = some (y, a, b) → ∃ ρ', Grown T x ρ y ρ' ∧
    eval q n (ea.map (Sv.inst ρ)) e = .ok (a.inst ρ') ∧ eval q n (eb.map (Sv.inst ρ)) e = .ok (b.inst ρ')

theorem twoArgs_sound {rec : Both} (ih : BothSound T q rec) {n ea eb} : ∀ {es ts x y as bs ρ}, x.Valid T ρ →
    twoArgs rec n ea eb x es ts = some (y, as, bs) → ∃ ρ', Grown T x ρ y ρ' ∧
      evals (eval q n (ea.map (Sv.inst ρ))) es = .ok (insts ρ' as) ∧
      evals (eval q n (eb.map (Sv.inst ρ))) es = .ok (insts ρ' bs)
  | [], [], _, _, _, _, ρ, v, h => by cases h; exact ⟨ρ, .refl v, rfl, rfl⟩
  | [], _ :: _, _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, _, _, h => by cases h
  | e :: es, t :: ts, x, y, as, bs, ρ, v, h => by
    unfold twoArgs at h
    split at h <;> try contradiction
    rename_i envs
    simp only [Bool.and_eq_true] at envs
    split at h <;> try contradiction
    rename_i z a b one
    split at h <;> try contradiction
    rename_i wf
    simp only [Bool.and_eq_true] at wf
    split at h <;> cases h
    rename_i as bs rest
    obtain ⟨ρ₁, g₁, ha, hb⟩ := ih v one
    obtain ⟨ρ₂, g₂, has, hbs⟩ := twoArgs_sound ih g₁.valid rest
    rw [← insts_map, same_insts g₁.same envs.1, insts_map] at has
    rw [← insts_map, same_insts g₁.same envs.2, insts_map] at hbs
    refine ⟨ρ₂, g₁.trans g₂, ?_, ?_⟩
    · rw [evals_cons, ha, has]
      simp only [Res.bind, insts, same_inst g₂.same wf.1]
    · rw [evals_cons, hb, hbs]
      simp only [Res.bind, insts, same_inst g₂.same wf.2]

theorem twoEach_sound {rec : Both} (ih : BothSound T q rec) {n ea eb e} : ∀ {ss ts ks x y as bs ρ}, x.Valid T ρ →
    twoEach rec n ea eb e x ss ts ks = some (y, as, bs) → ∃ ρ', Grown T x ρ y ρ' ∧
      gather (fun v => eval q n (v :: ea.map (Sv.inst ρ)) e) (insts ρ ss) = .ok (insts ρ' as) ∧
      gather (fun v => eval q n (v :: eb.map (Sv.inst ρ)) e) (insts ρ ts) = .ok (insts ρ' bs)
  | [], ts, ks, _, _, _, _, ρ, v, h => by
    cases ts <;> cases ks <;> cases h
    exact ⟨ρ, .refl v, rfl, rfl⟩
  | s :: ss, ts, ks, x, y, as, bs, ρ, v, h => by
    cases ts with
    | nil => cases h
    | cons t ts =>
    cases ks with
    | nil => cases h
    | cons k ks =>
    unfold twoEach at h
    split at h <;> try contradiction
    rename_i envs
    simp only [Bool.and_eq_true] at envs
    split at h <;> try contradiction
    rename_i z a b one
    split at h <;> try contradiction
    rename_i as bs ea' eb'
    split at h <;> try contradiction
    rename_i wf
    simp only [Bool.and_eq_true] at wf
    split at h <;> cases h
    rename_i us vs rest
    obtain ⟨ρ₁, g₁, ha, hb⟩ := ih v one
    obtain ⟨ρ₂, g₂, has, hbs⟩ := twoEach_sound ih g₁.valid rest
    rw [← insts_map, same_insts g₁.same envs.1.1, same_insts g₁.same envs.2.1, insts_map] at has
    rw [← insts_map, same_insts g₁.same envs.1.2, same_insts g₁.same envs.2.2, insts_map] at hbs
    rw [elems_sound g₁.valid.sat ea'] at ha
    rw [elems_sound g₁.valid.sat eb'] at hb
    refine ⟨ρ₂, g₁.trans g₂, ?_, ?_⟩
    · simp only [insts, gather, show eval q n (s.inst ρ :: _) e = _ from ha, has, insts_append,
        same_insts g₂.same wf.1]
    · simp only [insts, gather, show eval q n (t.inst ρ :: _) e = _ from hb, hbs, insts_append,
        same_insts g₂.same wf.2]

theorem twoParts_sound {rec : Both} (ih : BothSound T q rec) {n ea eb e ts x y a b ρ} (v : x.Valid T ρ)
    (h : twoParts rec x n ea eb ts e = some (y, a, b)) : ∃ ρ', Grown T x ρ y ρ' ∧
      eval q (n + 1) (ea.map (Sv.inst ρ)) e = .ok (a.inst ρ') ∧
      eval q (n + 1) (eb.map (Sv.inst ρ)) e = .ok (b.inst ρ') := by
  unfold twoParts at h
  split at h <;> try contradiction
  · rename_i i args
    split at h <;> cases h
    rename_i r
    obtain ⟨ρ', g, ha, hb⟩ := twoArgs_sound ih v r
    refine ⟨ρ', g, ?_, ?_⟩
    · change (evals (eval q n _) args).bind _ = _
      rw [ha]; rfl
    · change (evals (eval q n _) args).bind _ = _
      rw [hb]; rfl
  · rename_i args
    split at h <;> cases h
    rename_i r
    obtain ⟨ρ', g, ha, hb⟩ := twoArgs_sound ih v r
    refine ⟨ρ', g, ?_, ?_⟩
    · change (evals (eval q n _) args).bind _ = _
      rw [ha]; rfl
    · change (evals (eval q n _) args).bind _ = _
      rw [hb]; rfl
  · rename_i o args
    split at h <;> try contradiction
    rename_i as bs r
    split at h <;> cases h
    rename_i ka kb
    obtain ⟨ρ', g, ha, hb⟩ := twoArgs_sound ih v r
    have a' := apply_agrees (o := o) (ss := as) g.valid.sat
    have b' := apply_agrees (o := o) (ss := bs) g.valid.sat
    rw [ka] at a'
    rw [kb] at b'
    refine ⟨ρ', g, ?_, ?_⟩
    · change (evals (eval q n _) args).bind (apply o) = _
      rw [ha]; exact a'
    · change (evals (eval q n _) args).bind (apply o) = _
      rw [hb]; exact b'

theorem inBoth_sound {d d' n ea eb e} {x : Ctx} {tree : Case Unit} {ρ} (v : x.Valid T ρ)
    (h : Case.check T (fun y _ => inBoth q d d' n ea eb e y) deep x tree = true) :
    ∃ a b, d.Has (assign [] ρ) a ∧ d'.Has (assign [] ρ) b ∧
      eval q n (ea.map (Sv.inst ρ)) e = .ok a ∧ eval q n (eb.map (Sv.inst ρ)) e = .ok b := by
  refine case_sound (fun y _ v ok => ?_) v h
  unfold inBoth at ok
  split at ok <;> try contradiction
  rename_i a b ha hb
  simp only [Bool.and_eq_true] at ok
  exact ⟨_, _, inDom_sound v.sat ok.1, inDom_sound v.sat ok.2, sev_ok v.sat ha, sev_ok v.sat hb⟩

theorem inSame_sound {d n ea eb e} {x : Ctx} {tree : Case Unit} {ρ} (v : x.Valid T ρ)
    (h : Case.check T (fun y _ => inSame q d n ea eb e y) deep x tree = true) :
    ∃ a, d.Has (assign [] ρ) a ∧
      eval q n (ea.map (Sv.inst ρ)) e = .ok a ∧ eval q n (eb.map (Sv.inst ρ)) e = .ok a := by
  refine case_sound (fun y _ v ok => ?_) v h
  unfold inSame at ok
  split at ok <;> try contradiction
  rename_i a b ha hb
  simp only [Bool.and_eq_true] at ok
  exact ⟨_, inDom_sound v.sat ok.1, sev_ok v.sat ha, equal_sound v.sat ok.2 ▸ sev_ok v.sat hb⟩

theorem two_sound : ∀ {k}, BothSound T q (two T q k)
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | k + 1, x, n, ea, eb, e, t, y, a, b, ρ, v, h => by
    unfold two at h
    split at h
    · split at h <;> cases h
      rename_i ha hb
      exact ⟨ρ, .refl v, sev_ok v.sat ha, sev_ok v.sat hb⟩
    · rename_i d tree
      split at h <;> cases h
      rename_i ok
      simp only [Bool.and_eq_true] at ok
      obtain ⟨w, dom, ha, hb⟩ := inSame_sound v ok.2.2
      have cell : extend ρ x.cube.doms.length [w] (x.cube.doms.length + 0) = w := extend_at rfl
      exact ⟨_, grown_add v ok.2.1 (fill_one ok.1 dom .nil), ha.trans (congrArg Res.ok cell.symm),
        hb.trans (congrArg Res.ok cell.symm)⟩
    · rename_i d d' tree
      split at h <;> cases h
      rename_i ok
      simp only [Bool.and_eq_true] at ok
      obtain ⟨w, w', dom, dom', ha, hb⟩ := inBoth_sound v ok.2.2
      have cell : extend ρ x.cube.doms.length [w, w'] (x.cube.doms.length + 0) = w := extend_at rfl
      have cell' : extend ρ x.cube.doms.length [w, w'] (x.cube.doms.length + 1) = w' := extend_at rfl
      exact ⟨_, grown_add v ok.2.1 (fill_one ok.1.1 dom (fill_one ok.1.2 dom' .nil)),
        ha.trans (congrArg Res.ok cell.symm), hb.trans (congrArg Res.ok cell'.symm)⟩
    · split at h
      · exact twoParts_sound (two_sound (k := k)) v h
      · cases h
    · split at h <;> try contradiction
      rename_i n f args
      split at h <;> try contradiction
      rename_i as bs body ha hb found
      obtain ⟨ρ', g, ra, rb⟩ := two_sound (k := k) v h
      have a' := evals_agrees (es := args) fun e => sev_agrees (p := q) (n := n) (env := ea) (e := e) v.sat
      have b' := evals_agrees (es := args) fun e => sev_agrees (p := q) (n := n) (env := eb) (e := e) v.sat
      rw [ha] at a'
      rw [hb] at b'
      refine ⟨ρ', g, ?_, ?_⟩
      · change evCall q (eval q n) _ f args = _
        unfold evCall
        rw [show evals _ _ = _ from a']
        simp only [Res.bind, found]
        rw [show ([] : List V) = insts ρ [] from rfl, frame_insts, insts_map]
        exact ra
      · change evCall q (eval q n) _ f args = _
        unfold evCall
        rw [show evals _ _ = _ from b']
        simp only [Res.bind, found]
        rw [show ([] : List V) = insts ρ [] from rfl, frame_insts, insts_map]
        exact rb
    · split at h <;> try contradiction
      rename_i n d body
      split at h <;> try contradiction
      rename_i ss ts ha hb
      split at h <;> cases h
      rename_i r
      obtain ⟨ρ', g, ra, rb⟩ := twoEach_sound (two_sound (k := k)) v r
      have a' := elements_agrees v.sat (sev_agrees (p := q) (n := n) (env := ea) (e := d) v.sat)
      have b' := elements_agrees v.sat (sev_agrees (p := q) (n := n) (env := eb) (e := d) v.sat)
      rw [ha] at a'
      rw [hb] at b'
      refine ⟨ρ', g, ?_, ?_⟩
      · change evCollect (eval q n) _ d body = _
        unfold evCollect
        rw [show elements _ = _ from a']
        simp only [Res.bind, ra]
        rfl
      · change evCollect (eval q n) _ d body = _
        unfold evCollect
        rw [show elements _ = _ from b']
        simp only [Res.bind, rb]
        rfl
end

/-! ## What a certificate says of one request -/

/-- A pattern for the images. From each of them the spec's step answers, and so does its `init`. Neither
certificate says anything of the states that they give. -/
structure Image where
  shape : Sv
  cube : Cube
  next : Cert (Case Unit)
  nextSubs : Subs (Case Unit) := []
  init : Cert (Case Unit)
  initSubs : Subs (Case Unit) := []

def Image.has (p : Image) (x : Ctx) (cells : List Sv) (a : Sv) : Bool :=
  x.cube.seats cells p.cube && x.cube.fits cells p.shape a

def Image.Has (p : Image) (v : V) : Prop := ∃ ρ, p.cube.Sat ρ ∧ p.shape.inst ρ = v

theorem image_has {T : Tables} {p : Image} {x : Ctx} {cells a ρ} (v : x.Valid T ρ) (h : p.has x cells a = true) :
    p.Has (a.inst ρ) := by
  simp only [Image.has, Bool.and_eq_true] at h
  exact ⟨_, seats_sound v.sat h.1, fits_sound v.sat h.2⟩

/-- The state has an image. -/
structure Seen where
  two : Two
  /-- The cells of the image in the pattern. -/
  cells : List Sv

/-- A start whose image is a start of the spec. -/
structure Opened where
  two : Two
  cells : List Sv
  /-- The path of the spec's `init` that gives it. -/
  path : Case (List Pick)

inductive How where
  /-- The image stays as it is. -/
  | same
  /-- The path of the spec's step that gives the new one. -/
  | path (ps : List Pick)

/-- A step that the spec allows. -/
structure Moved where
  two : Two
  /-- The cells of the target's image. The source has been seen. -/
  cells : List Sv
  how : Case How

/-- The images of two states. -/
def images (T : Tables) (r : Refined) (x : Ctx) (a b : Sv) (t : Two) : Option (Ctx × Sv × Sv) :=
  two T r.table deep x budget [a] [b] (.call r.map [.var 0]) t

def seenGoal (T : Tables) (r : Refined) (p : Image) (x : Ctx) (s : Sv) (t : Case Seen) : Bool :=
  Case.check T (fun x d => match images T r x s s d.two with
    | some (y, a, _) => p.has y d.cells a
    | none => false) deep x t

/-- The term at the end of a path of the spec is `a`. -/
def reaches (r : Refined) (x : Ctx) (env : List Sv) (act : Act) (ps : List Pick) (a : Sv) : Bool :=
  match follow r.table x.cube deep [] budget env act ps with
  | some w => x.cube.equal w a
  | none => false

def openedGoal (T : Tables) (r : Refined) (p : Image) (x : Ctx) (s : Sv) (t : Case Opened) : Bool :=
  Case.check T (fun x d => match images T r x s s d.two with
    | some (y, a, _) => p.has y d.cells a &&
        Case.check T (fun z ps => reaches r z [] (.call r.init []) ps a) deep y d.path
    | none => false) deep x t

def allowed (r : Refined) (a b : Sv) (x : Ctx) : How → Bool
  | .same => x.cube.equal a b
  | .path ps => reaches r x [a] (.call r.next [.var 0]) ps b

def movedGoal (T : Tables) (r : Refined) (p : Image) (x : Ctx) (s : Sv) (t : Case Moved) : Bool :=
  match s.fields x.cube with
  | some (_, [a, b]) => Case.check T (fun x d => match images T r x a b d.two with
      | some (y, a, b) => p.has y d.cells b && Case.check T (allowed r a b) deep y d.how
      | none => false) deep x t
  | _ => false

theorem imageOf_env {r : Refined} {v} : r.imageOf v = eval r.table budget [v] (.call r.map [.var 0]) := by
  unfold Refined.imageOf
  rw [show budget = budget - 2 + 2 from rfl, call_lit]

theorem after_env {r : Refined} {a} : r.after a = (run r.table budget [a] (.call r.next [.var 0])).whole := by
  unfold Refined.after
  rw [show budget = budget - 2 + 2 from rfl]
  rfl

theorem images_sound {T : Tables} {r : Refined} {x : Ctx} {s t d y a b ρ} (v : x.Valid T ρ)
    (h : images T r x s t d = some (y, a, b)) : ∃ ρ', Grown T x ρ y ρ' ∧
      r.imageOf (s.inst ρ) = .ok (a.inst ρ') ∧ r.imageOf (t.inst ρ) = .ok (b.inst ρ') := by
  rw [imageOf_env, imageOf_env]
  exact two_sound v h

/-- What the first half of the check of a request gives: the spec answers from every image. -/
structure Answers (r : Refined) (p : Image) : Prop where
  next : ∀ a, p.Has a → ∃ ws, r.after a = .ok ws
  init : ∃ vs, r.starts = .ok vs

theorem whole_mem {r : Run} {vs P} (h : r.whole = .ok vs) (g : Gives r P) : ∃ w ∈ vs, P w := by
  cases r with
  | gap => cases h
  | done ws f => cases f <;> cases h; exact g _ _ rfl

theorem reaches_sound {r : Refined} {x : Ctx} {T : Tables} {env act ps a vs ρ} (v : x.Valid T ρ)
    (h : reaches r x env act ps a = true) (all : (run r.table budget (env.map (Sv.inst ρ)) act).whole = .ok vs) :
    a.inst ρ ∈ vs := by
  unfold reaches at h
  split at h
  · rename_i w e
    obtain ⟨u, m, same⟩ := whole_mem all (follow_sound v.sat e)
    rw [← equal_sound v.sat h, ← show u = w.inst ρ from same]
    exact m
  · cases h

theorem seenGoal_sound {T : Tables} {r : Refined} {p : Image} (answers : Answers r p) :
    GoalSound T (seenGoal T r p) fun w => ∃ seen, r.look w = .ok seen := by
  intro x s t ρ v h
  refine case_sound (fun y d v ok => ?_) v h
  split at ok
  · rename_i z a b e
    obtain ⟨ρ', g, image, _⟩ := images_sound v e
    obtain ⟨ws, after⟩ := answers.next _ (image_has g.valid ok)
    exact ⟨_, Refined.look_ok.mpr ⟨image, after⟩⟩
  · cases ok

theorem openedGoal_sound {T : Tables} {r : Refined} {p : Image} (answers : Answers r p) :
    GoalSound T (openedGoal T r p) fun w => r.opens w = .ok true := by
  intro x s t ρ v h
  refine case_sound (fun y d v ok => ?_) v h
  split at ok
  · rename_i z a b e
    simp only [Bool.and_eq_true] at ok
    obtain ⟨ρ', g, image, _⟩ := images_sound v e
    obtain ⟨ws, after⟩ := answers.next _ (image_has g.valid ok.1)
    obtain ⟨vs, starts⟩ := answers.init
    have m : a.inst ρ' ∈ vs := case_sound
      (fun u ps v ok => reaches_sound (env := []) (act := .call r.init []) v ok starts) g.valid ok.2
    simp only [Refined.opens, Refined.look_ok.mpr ⟨image, after⟩, starts, mem_iff.mpr m]
  · cases ok

theorem movedGoal_sound {T : Tables} {r : Refined} {p : Image} (answers : Answers r p) :
    GoalSound T (movedGoal T r p) fun e => ∃ i v w, e = .con i [v, w] ∧
      ((∃ seen, r.look v = .ok seen) → r.moves ⟨v, w⟩ = .ok true) := by
  intro x s t ρ v h
  unfold movedGoal at h
  split at h
  · rename_i i a b e
    refine ⟨i, _, _, fields_sound v.sat e, ?_⟩
    rintro ⟨⟨a', ws⟩, source⟩
    refine case_sound (fun y d v ok => ?_) v h
    split at ok
    · rename_i z a₁ b₁ e
      simp only [Bool.and_eq_true] at ok
      obtain ⟨ρ', g, from_, to⟩ := images_sound v e
      obtain ⟨us, after⟩ := answers.next _ (image_has g.valid ok.1)
      obtain ⟨image, before⟩ := Refined.look_ok.mp source
      cases image.symm.trans from_
      have yes : ((a₁.inst ρ').same (b₁.inst ρ') || mem (b₁.inst ρ') ws) = true := by
        refine case_sound (fun u how v ok => ?_) g.valid ok.2
        cases how with
        | same => rw [same_iff.mpr (equal_sound v.sat ok), Bool.true_or]
        | path ps => rw [mem_iff.mpr (reaches_sound (env := [a₁]) v ok (after_env.symm.trans before)), Bool.or_true]
      simp only [Refined.moves, source, Refined.look_ok.mpr ⟨to, after⟩, yes]
    · cases ok
  · cases h

/-! ## The check of one request -/

structure MapCert where
  image : Image
  /-- Every state of the invariant has an image. -/
  seen : Cert (Case Seen)
  seenSubs : Subs (Case Seen) := []
  /-- Every raw start maps to a start. -/
  opened : Cert (Case Opened)
  openedSubs : Subs (Case Opened) := []
  /-- Every raw step from a state of the invariant is one of the spec, or leaves the image as it is. -/
  moved : Cert (Case Moved)
  movedSubs : Subs (Case Moved) := []

/-- An action of the spec, of which only is asked that it runs through. -/
def answersRun (r : Refined) (x : Ctx) (env : List Sv) (act : Act) (t : Cert (Case Unit))
    (subs : Subs (Case Unit)) (a b p q : Nat) : Bool :=
  check (fun _ => r.table) (fun _ _ _ => true) (filled (fun _ => r.table) (fun _ _ _ => true) subs a b p q) deep x []
    budget env act t

def nextRun (r : Refined) (p : Image) (a b c d : Nat) : Bool :=
  answersRun r ⟨p.cube, []⟩ [p.shape] (.call r.next [.var 0]) p.next p.nextSubs a b c d

def initRun (r : Refined) (p : Image) (a b c d : Nat) : Bool :=
  answersRun r nothing [] (.call r.init []) p.init p.initSubs a b c d

def seenRun (c : Context) (h : Hint) (r : Refined) (t : MapCert) (a b p q : Nat) : Bool :=
  let T := tables c.base.prog h
  check T (seenGoal T r t.image) (filled T (seenGoal T r t.image) t.seenSubs a b p q) deep (source c h) [] budget
    [h.shape] (.ret (.var 0)) t.seen

def openedRun (c : Context) (h : Hint) (i : Nat) (r : Refined) (t : MapCert) (a b p q : Nat) : Bool :=
  let T := tables c.base.prog h
  check T (openedGoal T r t.image) (filled T (openedGoal T r t.image) t.openedSubs a b p q) deep nothing [] budget []
    (.call i []) t.opened

def movedRun (c : Context) (h : Hint) (r : Refined) (t : MapCert) (a b p q : Nat) : Bool :=
  let T := tables c.base.prog h
  check T (movedGoal T r t.image) (filled T (movedGoal T r t.image) t.movedSubs a b p q) deep (source c h) []
    (budget + 1) [h.shape] (paired c.base.next) t.moved

theorem nextRun_groups {r p a b d m n} (l : nextRun r p a b m n = true) (k : nextRun r p b d m n = true) :
    nextRun r p a d m n = true := check_meet groups_join l k
theorem nextRun_parts {r p a b m n o} (l : nextRun r p a b m n = true) (k : nextRun r p a b n o = true) :
    nextRun r p a b m o = true := check_meet parts_join l k
theorem initRun_groups {r p a b d m n} (l : initRun r p a b m n = true) (k : initRun r p b d m n = true) :
    initRun r p a d m n = true := check_meet groups_join l k
theorem initRun_parts {r p a b m n o} (l : initRun r p a b m n = true) (k : initRun r p a b n o = true) :
    initRun r p a b m o = true := check_meet parts_join l k
theorem seenRun_groups {c h r t a b d m n} (l : seenRun c h r t a b m n = true) (k : seenRun c h r t b d m n = true) :
    seenRun c h r t a d m n = true := check_meet groups_join l k
theorem seenRun_parts {c h r t a b m n o} (l : seenRun c h r t a b m n = true) (k : seenRun c h r t a b n o = true) :
    seenRun c h r t a b m o = true := check_meet parts_join l k
theorem openedRun_groups {c h i r t a b d m n} (l : openedRun c h i r t a b m n = true)
    (k : openedRun c h i r t b d m n = true) : openedRun c h i r t a d m n = true := check_meet groups_join l k
theorem openedRun_parts {c h i r t a b m n o} (l : openedRun c h i r t a b m n = true)
    (k : openedRun c h i r t a b n o = true) : openedRun c h i r t a b m o = true := check_meet parts_join l k
theorem movedRun_groups {c h r t a b d m n} (l : movedRun c h r t a b m n = true) (k : movedRun c h r t b d m n = true) :
    movedRun c h r t a d m n = true := check_meet groups_join l k
theorem movedRun_parts {c h r t a b m n o} (l : movedRun c h r t a b m n = true) (k : movedRun c h r t a b n o = true) :
    movedRun c h r t a b m o = true := check_meet parts_join l k

/-- A run with all its pieces. -/
def Whole {δ} (run : Nat → Nat → Nat → Nat → Bool) (subs : Subs δ) : Prop :=
  run 0 subs.length 0 (longest subs) = true

theorem whole_of {δ} {run : Nat → Nat → Nat → Nat → Bool} {subs : Subs δ} {n m} (ok : run 0 n 0 m = true)
    (sizes : (Nat.beq subs.length n && Nat.beq (longest subs) m) = true) : Whole run subs := by
  simp only [Bool.and_eq_true] at sizes
  cases Nat.eq_of_beq_eq_true sizes.1
  cases Nat.eq_of_beq_eq_true sizes.2
  exact ok

/-- One request holds from every state of the invariant and from every start. -/
structure MapCheck (c : Context) (h : Hint) (i : Nat) (r : Refined) (t : MapCert) : Prop where
  next : Whole (nextRun r t.image) t.image.nextSubs
  init : Whole (initRun r t.image) t.image.initSubs
  seen : Whole (seenRun c h r t) t.seenSubs
  opened : Whole (openedRun c h i r t) t.openedSubs
  moved : Whole (movedRun c h r t) t.movedSubs

theorem answers_good {r : Refined} {x : Ctx} {env act t subs ρ} (v : x.Valid (fun _ => r.table) ρ)
    (ok : answersRun r x env act t subs 0 subs.length 0 (longest subs) = true) :
    ∃ ws, (run r.table budget (env.map (Sv.inst ρ)) act).whole = .ok ws := by
  obtain ⟨ws, ran, _⟩ := filled_sound (Q := fun _ => True) (fun _ _ _ _ _ _ => trivial) v ok
  exact ⟨ws, by rw [show run r.table budget _ act = _ from ran]; rfl⟩

theorem MapCheck.answers {c h i r t} (ok : MapCheck c h i r t) : Answers r t.image := by
  constructor
  · rintro _ ⟨ρ, sat, rfl⟩
    rw [after_env]
    exact answers_good (x := ⟨t.image.cube, []⟩) (env := [t.image.shape])
      ⟨sat, fun _ m => by cases m⟩ ok.next
  · exact answers_good (ρ := fun _ => .bool false) nothing_valid ok.init

/-- Every admitted state of the invariant has an image, and the spec answers from it. -/
theorem MapCheck.looks {c : Context} {h : Hint} {i} {r : Refined} {t v} (ok : MapCheck c h i r t)
    (admitted : c.lets none v = .ok true) (inv : h.Inv (tables c.base.prog h) v) : ∃ seen, r.look v = .ok seen := by
  obtain ⟨⟨_, sat, rfl⟩, preds⟩ := inv
  obtain ⟨ρ, sat, same⟩ := room_sat sat
  rw [← same] at admitted preds ⊢
  obtain ⟨ws, ran, each⟩ := filled_sound (seenGoal_sound ok.answers) (source_valid sat admitted preds) ok.seen
  have one : run c.base.prog budget [h.shape.inst ρ] (.ret (.var 0)) = .done [h.shape.inst ρ] false := by
    rw [show budget = budget - 2 + 2 from rfl]
    rfl
  cases one.symm.trans ran
  exact each _ List.mem_cons_self

/-- Every raw start maps to a start of the spec, also one that the constraints exclude. -/
theorem MapCheck.opens {c : Context} {h : Hint} {i raw} {r : Refined} {t v} (ok : MapCheck c h i r t)
    (ran : Loads.initial c.base.prog i = .done raw false) (m : v ∈ raw) : r.opens v = .ok true := by
  obtain ⟨ws, ran', each⟩ := filled_sound (openedGoal_sound ok.answers) (nothing_valid (ρ := fun _ => .bool false))
    ok.opened
  cases ran.symm.trans ran'
  exact each v m

/-- Every raw step from an admitted state of the invariant is allowed, also one that the constraints exclude. -/
theorem MapCheck.moves {c : Context} {h : Hint} {i} {r : Refined} {t v w} (ok : MapCheck c h i r t)
    (admitted : c.lets none v = .ok true) (inv : h.Inv (tables c.base.prog h) v) (m : w ∈ c.base.edges v) :
    r.moves ⟨v, w⟩ = .ok true := by
  have seen := ok.looks admitted inv
  obtain ⟨⟨_, sat, rfl⟩, preds⟩ := inv
  obtain ⟨ρ, sat, same⟩ := room_sat sat
  rw [← same] at admitted preds m seen ⊢
  unfold Program.edges at m
  split at m
  · rename_i ws f l
    obtain ⟨b, ran⟩ := look_ran l
    obtain ⟨us, all, each⟩ := filled_sound (movedGoal_sound ok.answers) (source_valid sat admitted preds) ok.moved
    have pairs : us = ws.map fun w => .con 0 [h.shape.inst ρ, w] := by
      have := (paired_run ran).symm.trans all
      injection this with e
      exact e.symm
    obtain ⟨i, a, b, e, good⟩ := each (.con 0 [h.shape.inst ρ, w])
      (pairs ▸ List.mem_map_of_mem (mem_dedup.mp m))
    cases e
    exact good seen
  · cases m

/-- The request holds of a model whose starts `init` gives and whose states satisfy the invariant. -/
theorem MapCheck.holds {c : Context} {h : Hint} {i raw} {r : Refined} {t} (ok : MapCheck c h i r t) {s : StepContext}
    (same : s.context = Loads.startAt c raw) (ran : Loads.initial c.base.prog i = .done raw false)
    (inside : ∀ v, (Loads.startAt c raw).Within v → h.Inv (tables c.base.prog h) v) : r.Holds s := by
  refine Refined.holds_within (fun v => c.lets none v = .ok true ∧ h.Inv (tables c.base.prog h) v)
    (fun v w => ?_) (fun v m => ?_) (fun v i => ok.looks i.1 i.2) fun v i w m => ?_
  · rw [same] at w
    exact ⟨lets_starts.symm.trans (within_lets w), inside v w⟩
  · rw [same] at m
    exact ok.opens ran (mem_compact.mp m)
  · rw [same] at m
    exact ok.moves i.1 i.2 m

/-! ## The requests of the source -/

/-- What `readR` takes from the requests: their standings, and what the selected ones run. No start is listed. -/
def placings (g : Surface.Graph) (m : String) (route : Route) :
    Option (List (Occurrence × Standing) × List Refined) :=
  match placed g m route with
  | .ok xs => some (xs.map fun x => (x.1.request.at_, x.1.standing), xs.filterMap (·.2))
  | .error _ => none

/-- The source asks for these requests, each with a table of its own. -/
def AroundR (g : Surface.Graph) (m : String) (route : Route) (standings : List (Occurrence × Standing))
    (refined : List Refined) : Prop := placings g m route = some (standings, refined)

theorem aroundR {g m route standings refined} (h : placings g m route = some (standings, refined)) :
    AroundR g m route standings refined := h

theorem boundR {g m route scope standings refined} {s : StepContext} (steps : BoundS g m scope s)
    (around : AroundR g m route standings refined) : BoundR g m route scope ⟨s, standings, refined⟩ := by
  refine ⟨?_, steps.2⟩
  unfold AroundR placings at around
  split at around <;> cases around
  rename_i all
  exact readR_of steps.1 all

/-- A certificate for each request, in order. -/
inductive Mapped (c : Context) (h : Hint) (i : Nat) : List Refined → Prop where
  | nil : Mapped c h i []
  | cons {r rs} (t : MapCert) (ok : MapCheck c h i r t) (rest : Mapped c h i rs) : Mapped c h i (r :: rs)

theorem Mapped.each {c h i rs} (h' : Mapped c h i rs) : ∀ r ∈ rs, ∃ t, MapCheck c h i r t := by
  induction h' with
  | nil => intro r m; cases m
  | cons t ok _ ih => exact fun r m => (List.mem_cons.mp m).elim (fun e => ⟨t, e ▸ ok⟩) (ih r)

/-- The model is safe, and every selected request holds. It sets no step properties. All certificates and the hint
are untrusted, and the starts of `c` are a placeholder. -/
theorem safeR {g m scope i standings refined} {c : Context} (h : Hint) {frames cert pick subs t} (free : StepFree g m)
    (around : Loads.AroundC g m c i) (same : c.base.scope = scope)
    (starts : startCheck c h i frames cert pick subs = true) (body : stepCheck c h t = true)
    (requests : AroundR g m .finite standings refined) (maps : Mapped c h i refined) : SafeR g m .finite scope := by
  obtain ⟨raw, ran, _, bound, safe, inside⟩ := covers h around same starts body
  refine safeR_of_safeS (boundR ⟨readS_free free bound.1, bound.2⟩ requests)
    ((safeS_free free).mpr ⟨_, bound, safe⟩) fun r m => ?_
  obtain ⟨t, ok⟩ := maps.each r m
  exact ok.holds rfl ran inside

/-- The same for a model with step properties. -/
theorem safeSR {g m scope i standings refined} {c : Context} {e : Judged} (h : Hint) {frames cert pick subs t}
    (around : Loads.AroundC g m c i) (same : c.base.scope = scope)
    (starts : startCheck c h i frames cert pick subs = true) (body : stepCheck c h t = true)
    (h' : Hint) {frames' cert' pick' subs' u} (table : AroundS g m e)
    (number : numbered 0 e.setting.names e.preds = some e.properties)
    (first : startCheck e.states h' e.place frames' cert' pick' subs' = true)
    (linked : h.steps = e.table.prog) (edges : edgeCheck c h e.properties u = true)
    (requests : AroundR g m .finite standings refined) (maps : Mapped c h i refined) : SafeR g m .finite scope := by
  obtain ⟨raw, ran, _, bound, _, inside⟩ := covers h around same starts body
  obtain ⟨raw', ran', some_, _⟩ := init_sound first
  refine safeR_of_safeS (boundR (boundS bound table number ran' some_) requests)
    (safeS h around same starts body h' table number first linked edges) fun r m => ?_
  obtain ⟨t, ok⟩ := maps.each r m
  exact ok.holds rfl ran inside

/-! ## Reading the source for a proof file -/

open Lean Elab

/-- The requests with their tables. `AroundR` checks them. -/
def placedOf (g : Surface.Graph) (m : String) : Except String (List (Occurrence × Standing) × List Refined) :=
  match placings g m .finite with
  | some x => .ok x
  | none => .error "the requests have no meaning"

elab "standings% " path:str model:str : term => do
  match placedOf (← graphFile path.getString) model.getString with
  | .ok x => pure (toExpr x.1)
  | .error e => throwError e

/-- One selected request, by its place among them. -/
elab "refined% " path:str model:str place:num : term => do
  match placedOf (← graphFile path.getString) model.getString with
  | .ok x => match x.2[place.getNat]? with
    | some r => pure (toExpr r)
    | none => throwError "no such request"
  | .error e => throwError e

end F0.V11.Sym
