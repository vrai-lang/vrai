import SymCover

/-!
# Checking an action against a certificate

`check` follows an action as `interp` does and accepts it only if no branch can fault or reach a
gap, and every state it gives passes `goal`. The certificate says where to split, which branches
there are and what a guard proves. It is untrusted: `check_sound` holds for every certificate.

The hypotheses are an explicit part of the context. `check` hands them down a branch and never up
or across, so a guard is in scope only for what comes after it.
-/

namespace F0.V11.Sym
open SourceSem (Res Gap)

/-- A run with no gap and no fault, all of whose states satisfy `Q`. -/
def Good (r : Run) (Q : V → Prop) : Prop := ∃ ws, r = .done ws false ∧ ∀ w ∈ ws, Q w

theorem Good.mono {r Q R} (h : Good r Q) (k : ∀ w, Q w → R w) : Good r R :=
  let ⟨ws, e, q⟩ := h
  ⟨ws, e, fun w m => k w (q w m)⟩

theorem good_none {Q} : Good (.done [] false) Q := ⟨[], rfl, by simp⟩

theorem good_join {a b Q} (h : Good a Q) (k : Good b Q) : Good (a.join b) Q := by
  obtain ⟨vs, rfl, hv⟩ := h
  obtain ⟨ws, rfl, hw⟩ := k
  exact ⟨vs ++ ws, rfl, fun w m => (List.mem_append.mp m).elim (hv w) (hw w)⟩

theorem good_runs {α} {f : α → Run} {Q} : ∀ {xs}, (∀ x ∈ xs, Good (f x) Q) → Good (runs f xs) Q
  | [], _ => good_none
  | x :: _, h => good_join (h x List.mem_cons_self)
      (good_runs fun y m => h y (List.mem_cons_of_mem _ m))

theorem good_bind {rn : Runner} {env b r Q} (h : Good r fun w => Good (rn (w :: env) b) Q) :
    Good (rnBind rn env b r) Q := by
  obtain ⟨ws, rfl, h⟩ := h
  exact good_join good_none (good_runs h)

/-! ## Certificates -/

/-- `δ` is what a certificate says about a state that the action gives. -/
inductive Cert (δ : Type) where
  | move (m : Move) (kids : List (Cert δ))
  /-- One for each branch of `arms`. -/
  | arms (kids : List (Cert δ))
  /-- One for each possible element of a domain or candidate for a minimum. -/
  | any (kids : List (Cert δ))
  /-- One new cell stands for every element of a domain that is known. -/
  | fresh (kid : Cert δ)
  /-- One new cell for each key stands for every map of `maps(keys, values)`. -/
  | maps (kid : Cert δ)
  /-- The guard gives a Boolean. Where it holds it is a hypothesis for the rest of the branch. -/
  | guard (total : Total) (kid : Cert δ)
  /-- A guard is false here, or no arm matches, so there is nothing to check. -/
  | off
  /-- The action ends here with a state. -/
  | done (d : δ)
  /-- Another certificate goes on here. `Holes` says whether it is accepted. -/
  | hole (i : Nat)
  /-- One for each kind of element that `cover` finds in a domain, before there is any cell. -/
  | cover (kids : List (Cert δ))
  /-- One new cell, with two facts for its bounds, stands for every integer of a range whose ends are integers. -/
  | range (kid : Cert δ)

/-- What is still to do with a result: an action for each, innermost first, with its fuel. -/
abbrev Stack := List (Nat × List Sv × Act)

def stackWf (c : Cube) : Stack → Bool
  | [] => true
  | (_, env, _) :: s => wfs c env && stackWf c s

/-- Every term in use names declared cells only. New cells then cannot touch an old one. -/
def Ctx.closed (x : Ctx) (s : Stack) (env : List Sv) : Bool :=
  x.cube.wf && (wfs x.cube env && (stackWf x.cube s && x.hyps.all fun h => wfs x.cube h.env))

def Ctx.add (x : Ctx) (ds : List Dom) : Ctx := { x with cube := x.cube.add ds }

/-- The entries of a map from known keys to new cells, the first of which is `i`. -/
def entries (i : Nat) : List V → List Sv
  | [] => []
  | k :: ks => .con 0 [.val k, .cell i] :: entries (i + 1) ks

def values (c : Cube) (s : Sv) : Option (List V) :=
  match s.elems c with
  | some ss => knowns c ss
  | none => none

/-- A comprehension that emits one pair per key, keeping the key itself. -/
def mapRow (b : Core) : Core := .list [.con 0 [.var 0, b]]

def boolValues : List V := [.bool false, .bool true]

/-- Check each value independently. The final goal will see *all* assignments to
the fresh cells. Build the map with the usual duplicate check and key order. -/
def tabMap (T : Tables) (x : Ctx) (env : List Sv) : Nat → Core → Option (Ctx × Sv)
  | n + 5, .op .toMap [.collect d (.list [.con 0 [.var 0, b]])] =>
    match sev (T .model) x.cube (n + 3) env d with
    | .ok s => match values x.cube s with
      | some ks =>
        let y := x.add (ks.map fun _ => .fin boolValues)
        if x.closed [] env && ks.all (fun k => boolResult T [] x (n + 1) (.val k :: env) b) then
          match sBuild y.cube (entries x.cube.doms.length ks) with
          | .ok ss => some (y, .list ss)
          | _ => none
        else none
      | none => none
    | _ => none
  | _, _ => none

/-- A returned map, possibly wrapped in constructors. -/
def tabulate (T : Tables) (x : Ctx) (env : List Sv) : Nat → Core → Option (Ctx × Sv)
  | n + 1, .con t [e] => match tabulate T x env n e with
    | some (y, v) => some (y, .con t [v])
    | none => none
  | n, e => tabMap T x env n e

/-- Elaboration may already have reduced a constant range to a literal.
Check every entry before treating that list as an interval. -/
private def consecutive (z : Int) : List V → Bool
  | [] => true
  | .int a :: vs => a == z && consecutive (z + 1) vs
  | _ => false

private theorem consecutive_mem {vs : List V} {z : Int} (h : consecutive z vs = true) (w : V) :
    w ∈ vs ↔ ∃ a, w = .int a ∧ z ≤ a ∧ a ≤ z + vs.length - 1 := by
  induction vs generalizing z with
  | nil =>
    simp only [List.not_mem_nil, List.length_nil, false_iff]
    rintro ⟨_, _, _, _⟩
    omega
  | cons v vs ih =>
    cases v <;> try contradiction
    simp only [consecutive, Bool.and_eq_true, beq_iff_eq] at h
    rename_i b
    obtain ⟨eq, rest⟩ := h
    subst b
    rw [List.mem_cons, ih rest, List.length_cons]
    constructor
    · rintro (rfl | ⟨a, rfl, _, _⟩)
      · exact ⟨_, rfl, by omega, by omega⟩
      · exact ⟨_, rfl, by omega, by omega⟩
    · rintro ⟨a, rfl, l, r⟩
      by_cases e : a = z
      · exact Or.inl (congrArg V.int e)
      · exact Or.inr ⟨_, rfl, by omega, by omega⟩

/-- The first and the last integer of a range, at the fuel `n` of the domain. The ends are evaluated as the domain does it, so one
that may fault or lacks fuel gives nothing. The range may be empty. -/
def rangeOf (p : Prog) (c : Cube) (n : Nat) (env : List Sv) (d : Core) : Option (Atom × Atom) :=
  match n, d with
  | _ + 1, .lit (.list (.int z :: vs)) =>
    -- A singleton has no split to avoid and keeps its finite certificate.
    if !vs.isEmpty && consecutive (z + 1) vs then some (.const z, .const (z + vs.length)) else none
  | m + 1, .op (.range inclusive) args => match sEvals (sev p c m env) args with
    | .ok [a, b] => match a.form c, b.form c with
      | some x, some y => some (x, if inclusive then y else y.sub (.const 1))
      | _, _ => none
    | _ => none
  | _, _ => none

/-- The cell `i` as a linear form. -/
def Atom.cell (i : Nat) : Atom := ⟨0, [(1, i)]⟩

/-- A new integer from `x` to `y`. -/
def Ctx.between (c : Ctx) (x y : Atom) : Ctx :=
  let i := c.cube.doms.length
  { c with cube := ((c.cube.add [.int]).know (x.sub (.cell i))).know ((Atom.cell i).sub y) }

/-- The integer terms of a list, only when every element has a linear form. -/
def formsOf (c : Cube) : List Sv → Option (List Atom)
  | [] => some []
  | s :: ss => match s.form c, formsOf c ss with
    | some a, some as => some (a :: as)
    | _, _ => none

/-- The case where `a` attains the minimum (`least = true`) or maximum (`least = false`).
Ties may satisfy several cases. -/
def extremumCase (least : Bool) (x : Ctx) (as : List Atom) (a : Atom) : Ctx × Sv :=
  let facts := as.map (fun b => if least then a.sub b else b.sub a) ++ x.cube.facts
  ({ x with cube := { x.cube with facts } }, a.term)

/-- Split on the result of a minimum or maximum instead of the comparison history. Evaluate the
whole list at its original fuel, two operators below the binding. An empty set has neither. -/
def minimumCases (p : Prog) (x : Ctx) (n : Nat) (env : List Sv) (e : Core) : Option (List (Ctx × Sv)) :=
  match n, e with
  | m + 2, .op o [.op .toSet [arg]] =>
    let least? : Option Bool := match o with
      | .min => some true
      | .max => some false
      | _ => none
    match least? with
    | some least => match sev p x.cube m env arg with
      | .ok r => match r.elems x.cube with
        | some ss => match formsOf x.cube ss with
          | some (a :: as) => some ((a :: as).map (extremumCase least x (a :: as)))
          | _ => none
        | none => none
      | _ => none
    | none => none
  | _, _ => none

section
variable {δ : Type} (T : Tables) (goal : Ctx → Sv → δ → Bool)

/-- What the rest of the certificate is checked with: one step less of depth. -/
abbrev Checker (δ : Type) := Ctx → Stack → Nat → List Sv → Act → Cert δ → Bool

/-- `one_of(maps(keys, values))`, at the fuel `n` of its domain. The bound on the number of maps is
that of `opMaps`, since a larger set is a gap there. -/
def checkMaps (rec : Checker δ) (x : Ctx) (s : Stack) (n : Nat) (env : List Sv) (d : Core) (a : Act)
    (kid : Cert δ) : Bool :=
  match n, d with
  | m + 1, .op .maps args => match sEvals (sev (T .model) x.cube m env) args with
    | .ok [k, v] => match values x.cube k, values x.cube v with
      | some ks, some vs => Nat.ble (vs.length ^ ks.length) mostMaps && (x.closed s env &&
          rec (x.add (ks.map fun _ => .fin vs)) s n (.list (entries x.cube.doms.length ks) :: env) a kid)
      | _, _ => false
    | _ => false
  | _, _ => false

/-- `one_of(a..b)`. The facts are about terms of the old cube, so the new cell is no part of its own bounds. -/
def checkRange (rec : Checker δ) (x : Ctx) (s : Stack) (n : Nat) (env : List Sv) (d : Core) (a : Act)
    (kid : Cert δ) : Bool :=
  match rangeOf (T .model) x.cube n env d with
  | some (u, v) => x.cube.terms u.ts && (x.cube.terms v.ts && (x.closed s env &&
      rec (x.between u v) s n (.cell x.cube.doms.length :: env) a kid))
  | none => false

/-- A choice needs a branch for each possible row, in order. A row
known to be absent contributes no choice. A fault is never an empty list. -/
def choiceRows (c : Cube) : Sr → Option (List Item)
  | .ok r => (r.items c).map fun xs => xs.filter fun
    | (.lit false, _) => false
    | _ => true
  | _ => none

/-- A chosen row is present. A disjunction of bits singles out no one
cell, so in that case check the branch on the entire original cube. -/
def Ctx.chosen (x : Ctx) : Bit → Ctx
  | .cell i => { x with cube := x.cube.fix i (.bool true) }
  | _ => x

def checkAny (rec : Checker δ) (x : Ctx) (s : Stack) (n : Nat) (env : List Sv) (d : Core) (a : Act) :
    Cert δ → Bool
  | .fresh kid => match (sev (T .model) x.cube n env d).bind fun r => match values x.cube r with
      | some vs => .ok vs
      | none => .need .stuck with
    | .ok vs => x.closed s env && rec (x.add [.fin vs]) s n (.cell x.cube.doms.length :: env) a kid
    | _ => false
  | .maps kid => checkMaps T rec x s n env d a kid
  | .cover kids => match cover (T .model) deep x.cube [] n env d with
    | some k => x.cube.doms.isEmpty && (x.closed s env &&
        zipAll (fun f t => rec ⟨f.cube, []⟩ s n (f.term :: env) a t) k.fams kids)
    | none => false
  | .range kid => checkRange T rec x s n env d a kid
  | .any kids => match choiceRows x.cube (sev (T .model) x.cube n env d) with
    | some rows => zipAll (fun row t => rec (x.chosen row.1) s n (row.2 :: env) a t) rows kids
    | none => false
  | _ => false

def Cert.isOff : Cert δ → Bool
  | .off => true
  | _ => false

def checkAct (rec : Checker δ) (x : Ctx) (s : Stack) (n : Nat) (env : List Sv) (t : Cert δ) :
    Act → Bool
  | .ret e => match sev (T .model) x.cube n env e with
    | .ok v => match s with
      | [] => match t with
        | .done d => goal x v d
        | _ => false
      | (m, env', b) :: s => rec x s m (v :: env') b t
    | .need _ => match s, t with
      | [], .done d => match tabulate T x env n e with
        | some (y, r) => goal y r d
        | none => false
      | _, _ => false
    | .fault => false
  | .require e a => match t with
    | .guard total kid => total.check T .model deep none x n env e &&
        rec (x.assume ⟨.model, n, env, e, true⟩) s n env a kid
    | t => match (sev (T .model) x.cube n env e).bind (Sv.truth x.cube) with
      | .ok true => rec x s n env a t
      | .ok false => t.isOff
      | _ => false
  | .let_ e a => match sev (T .model) x.cube n env e with
    | .ok v => rec x s n (v :: env) a t
    | .need _ => match t with
      | .any kids => match minimumCases (T .model) x n env e with
        | some cs => zipAll (fun y kid => rec y.1 s n (y.2 :: env) a kid) cs kids
        | none => false
      | _ => false
    | .fault => false
  | .ite e a b => match (sev (T .model) x.cube n env e).bind (Sv.truth x.cube) with
    | .ok true => rec x s n env a t
    | .ok false => rec x s n env b t
    | _ => false
  | .any d a => checkAny T rec x s n env d a t
  | .arms as => match t with
    | .arms kids => zipAll (fun a t => rec x s n env a t) as kids
    | _ => false
  | .call f args => match sEvals (sev (T .model) x.cube n env) args, nth (T .model).acts f with
    | .ok vs, some b => rec x s n (sFrame vs []) b t
    | _, _ => false
  | .bind a b => rec x ((n, env, b) :: s) n env a t
  | .match_ part e arms => match sev (T .model) x.cube n env e with
    | .ok v => match sSelect x.cube (sev (T .model) x.cube n) v env arms with
      | .ok (some (env', b)) => rec x s n env' b t
      | .ok none => part && t.isOff
      | _ => false
    | _ => false
  | .unused => false

/-- Judges a hole by its number and by what is left to check there. -/
abbrev Holes := Ctx → Stack → Nat → List Sv → Act → Nat → Bool

/-- A certificate without holes. -/
def noHoles : Holes := fun _ _ _ _ _ _ => false

/-- `n` is the fuel of the action, as in `interp`. The first number bounds the depth of the
certificate. -/
def check (hole : Holes) : Nat → Ctx → Stack → Nat → List Sv → Act → Cert δ → Bool
  | 0, _, _, _, _, _, _ => false
  | k + 1, x, s, n, env, a, t => match t with
    | .move m kids => match m.open T x with
      | some xs => zipAll (fun y t => check hole k y s n env a t) xs kids
      | none => false
    | .hole i => hole x s n env a i
    | t => match n with
      | 0 => false
      | n + 1 => checkAct T goal (check hole k) x s n env t a
end

/-! ## Soundness -/

/-- What becomes of a result: the rest of the stack runs on it, and `Q` holds at the end. -/
def Post (T : Tables) (ρ : Nat → V) (Q : V → Prop) : Stack → V → Prop
  | [], w => Q w
  | (n, env, b) :: s, w => Good (run (T .model) n (w :: env.map (Sv.inst ρ)) b) (Post T ρ Q s)

/-- An accepted state satisfies `Q`, on every assignment that the context allows. -/
def GoalSound {δ} (T : Tables) (goal : Ctx → Sv → δ → Bool) (Q : V → Prop) : Prop :=
  ∀ x s d ρ, x.Valid T ρ → goal x s d = true → Q (s.inst ρ)

theorem post_same {T : Tables} {Q} {c : Cube} {ρ ρ'} (same : Same c ρ ρ') : ∀ {s}, stackWf c s = true →
    Post T ρ' Q s = Post T ρ Q s
  | [], _ => rfl
  | (n, env, b) :: s, h => by
    simp only [stackWf, Bool.and_eq_true] at h
    funext w
    simp only [Post, ← insts_map, same_insts same h.1, post_same same h.2]

theorem valid_add {T : Tables} {x : Ctx} {s env ds ws ρ} (v : x.Valid T ρ)
    (closed : x.closed s env = true) (fill : Fill ds ws) :
    (x.add ds).Valid T (extend ρ x.cube.doms.length ws) := by
  simp only [Ctx.closed, Bool.and_eq_true, List.all_eq_true] at closed
  refine ⟨sat_add v.sat closed.1 fill, fun h m => ?_⟩
  have := v.hyps h m
  unfold Hyp.Holds at *
  rwa [← insts_map, same_insts same_extend (closed.2.2.2 h m), insts_map]

theorem values_sound {c : Cube} {ρ s vs} (sat : c.Sat ρ) (h : values c s = some vs) :
    s.inst ρ = .list vs := by
  unfold values at h
  split at h
  · rename_i e; rw [elems_sound sat e, knowns_sound sat h]
  · cases h

/-! ### Map products -/

theorem mem_product : ∀ {xss : List (List V)} {ys}, ys ∈ product xss ↔
    ys.length = xss.length ∧ ∀ i x xs, nth ys i = some x → nth xss i = some xs → x ∈ xs
  | [], ys => by
    simp only [product, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, by intro i x xs h; cases h⟩
    · exact fun h => List.length_eq_zero_iff.mp h.1
  | xs :: rest, ys => by
    simp only [product, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, zs, hz, rfl⟩
      obtain ⟨len, each⟩ := mem_product.mp hz
      refine ⟨by simp [len], fun i y us h k => ?_⟩
      cases i with
      | zero => cases h; cases k; exact hx
      | succ i => exact each i y us h k
    · rintro ⟨len, each⟩
      cases ys with
      | nil => cases len
      | cons y ys =>
        exact ⟨y, each 0 y xs rfl rfl, ys, mem_product.mpr
          ⟨by simpa using len, fun i x us h k => each (i + 1) x us h k⟩, rfl⟩

/-- The elements of `opMaps ks vs` are exactly the maps that give each key some value of `vs`. -/
theorem maps_cells {ks vs ms m} (h : opMaps ks vs = .ok (.list ms)) :
    m ∈ ms ↔ ∃ xs, xs.length = ks.length ∧ (∀ x ∈ xs, x ∈ vs) ∧ m = .list (List.zipWith pairOf ks xs) := by
  unfold opMaps at h
  split at h <;> cases h
  simp only [List.mem_map]
  have go : ∀ {ks : List V} {ys}, ys ∈ product (ks.map fun k => vs.map (pairOf k ·)) ↔
      ∃ xs, xs.length = ks.length ∧ (∀ x ∈ xs, x ∈ vs) ∧ ys = List.zipWith pairOf ks xs := by
    intro ks
    induction ks with
    | nil =>
      intro ys
      simp only [List.map_nil, product, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨[], rfl, by simp, rfl⟩
      · rintro ⟨_, _, _, rfl⟩; rfl
    | cons k ks ih =>
      intro ys
      simp only [List.map_cons, product, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, zs, hz, rfl⟩
        obtain ⟨xs, len, all, rfl⟩ := ih.mp hz
        exact ⟨x :: xs, by simp [len], by simpa using ⟨hx, all⟩, rfl⟩
      · rintro ⟨xs, len, all, rfl⟩
        cases xs with
        | nil => cases len
        | cons x xs =>
          exact ⟨_, ⟨x, all x List.mem_cons_self, rfl⟩, _, ih.mpr ⟨xs, by simpa using len,
            fun y m => all y (List.mem_cons_of_mem _ m), rfl⟩, rfl⟩
  constructor
  · rintro ⟨ys, hy, rfl⟩
    obtain ⟨xs, len, all, rfl⟩ := go.mp hy
    exact ⟨xs, len, all, rfl⟩
  · rintro ⟨xs, len, all, rfl⟩
    exact ⟨_, go.mpr ⟨xs, len, all, rfl⟩, rfl⟩

theorem fill_maps {vs : List V} : ∀ {ks : List V} {xs : List V}, xs.length = ks.length →
    (∀ x ∈ xs, x ∈ vs) → Fill (ks.map fun _ => .fin vs) xs
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | _ :: ks, x :: xs, h, all => .cons (all x List.mem_cons_self)
      (fill_maps (by simpa using h) fun y m => all y (List.mem_cons_of_mem _ m))

theorem entries_inst {ρ : Nat → V} : ∀ {ks xs : List V} {i}, xs.length = ks.length →
    (∀ j x, nth xs j = some x → ρ (i + j) = x) → insts ρ (entries i ks) = List.zipWith pairOf ks xs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | k :: ks, x :: xs, i, h, at_ => by
    have rest := entries_inst (ks := ks) (xs := xs) (i := i + 1) (by simpa using h) fun j y e => by
      rw [Nat.add_right_comm]; exact at_ (j + 1) y e
    simp only [entries, insts, Sv.inst, rest, List.zipWith_cons_cons, pairOf]
    rw [show ρ i = x from at_ 0 x rfl]

/-! ### Maps computed one key at a time -/

theorem rows_total {T : Tables} {x : Ctx} {ρ n env b} (v : x.Valid T ρ) :
    ∀ {ks : List V}, (∀ k ∈ ks, boolResult T [] x (n + 1) (.val k :: env) b = true) →
    ∃ vs : List V, vs.length = ks.length ∧ (∀ w ∈ vs, w ∈ boolValues) ∧
      gather (fun k => eval (T .model) (n + 3) (k :: env.map (Sv.inst ρ)) (mapRow b)) ks =
        .ok (List.zipWith pairOf ks vs)
  | [], _ => ⟨[], rfl, by simp, rfl⟩
  | k :: ks, all => by
    obtain ⟨r, value, _⟩ := boolResult_sound (all k List.mem_cons_self) ρ v
    obtain ⟨vs, len, every, rest⟩ := rows_total v fun u m => all u (List.mem_cons_of_mem _ m)
    refine ⟨.bool r :: vs, by simp [len], ?_, ?_⟩
    · intro w m
      rcases List.mem_cons.mp m with rfl | m
      · cases r <;> simp [boolValues]
      · exact every w m
    · have one : eval (T .model) (n + 3) (k :: env.map (Sv.inst ρ)) (mapRow b) = .ok (.list [pairOf k (.bool r)]) := by
        change eval (T .model) (n + 1) (k :: env.map (Sv.inst ρ)) b = _ at value
        change (evals (eval (T .model) (n + 2) _) [.con 0 [.var 0, b]]).bind _ = _
        have pair : eval (T .model) (n + 2) (k :: env.map (Sv.inst ρ)) (.con 0 [.var 0, b]) = .ok (pairOf k (.bool r)) := by
          change (evals (eval (T .model) (n + 1) _) [.var 0, b]).bind _ = _
          simp only [evals, value]; rfl
        simp only [evals, pair]; rfl
      simp only [gather, one, rest, List.zipWith_cons_cons]; rfl

theorem tabMap_sound {T : Tables} {x y : Ctx} {ρ env s} (v : x.Valid T ρ) :
    ∀ {n e}, tabMap T x env n e = some (y, s) →
    ∃ σ, y.Valid T σ ∧ eval (T .model) n (env.map (Sv.inst ρ)) e = .ok (s.inst σ) := by
  intro n e h
  simp only [tabMap] at h
  split at h <;> try contradiction
  rename_i m d b
  split at h <;> try contradiction
  rename_i u ev
  split at h <;> try contradiction
  rename_i ks keys
  split at h <;> try contradiction
  rename_i test
  split at h <;> try contradiction
  rename_i ss built
  cases h
  simp only [Bool.and_eq_true, List.all_eq_true] at test
  obtain ⟨vs, len, every, rows⟩ := rows_total v test.2
  let σ := extend ρ x.cube.doms.length vs
  have valid := valid_add v test.1 (fill_maps (ks := ks) len every)
  refine ⟨σ, valid, ?_⟩
  have map := build_agrees (ss := entries x.cube.doms.length ks) valid.sat
  rw [built] at map
  have result : buildMap (List.zipWith pairOf ks vs) = .ok (insts σ ss) := by
    rw [← entries_inst (ρ := σ) (i := x.cube.doms.length) len fun j z => extend_at]
    exact map
  have dom := sev_ok v.sat ev
  rw [values_sound v.sat keys] at dom
  have collected : eval (T .model) (m + 4) (env.map (Sv.inst ρ)) (.collect d (mapRow b)) =
      .ok (.list (List.zipWith pairOf ks vs)) := by
    change evCollect (eval (T .model) (m + 3)) _ d (mapRow b) = _
    simp only [evCollect, dom, elements, Res.bind, rows]
  change (evals (eval (T .model) (m + 4) _) [.collect d (mapRow b)]).bind (apply .toMap) = _
  simp only [evals, collected]
  change (buildMap (List.zipWith pairOf ks vs)).bind _ = _
  rw [result]
  rfl

theorem tabulate_sound {T : Tables} {x : Ctx} {ρ env} (v : x.Valid T ρ) :
    ∀ {n e y s}, tabulate T x env n e = some (y, s) →
    ∃ σ, y.Valid T σ ∧ eval (T .model) n (env.map (Sv.inst ρ)) e = .ok (s.inst σ)
  | n, e, y, s, h => by
    unfold tabulate at h
    split at h
    · rename_i m t a
      split at h <;> try contradiction
      rename_i z r k
      cases h
      obtain ⟨σ, valid, val⟩ := tabulate_sound v k
      refine ⟨σ, valid, ?_⟩
      change (evals (eval (T .model) m _) [a]).bind _ = _
      simp only [evals, val]; rfl
    · exact tabMap_sound v h

/-! ### Ranges -/

/-- The domain is a list with exactly the integers between the two forms. -/
theorem rangeOf_sound {p : Prog} {c : Cube} {n env d x y ρ} (sat : c.Sat ρ) (h : rangeOf p c n env d = some (x, y)) :
    ∃ vs, eval p n (env.map (Sv.inst ρ)) d = .ok (.list vs) ∧
      ∀ w, w ∈ vs ↔ ∃ z, w = .int z ∧ x.eval ρ ≤ z ∧ z ≤ y.eval ρ := by
  unfold rangeOf at h
  split at h <;> try contradiction
  · rename_i m z vs
    split at h <;> try contradiction
    rename_i rest
    cases h
    refine ⟨.int z :: vs, rfl, fun w => ?_⟩
    simp only [Bool.and_eq_true] at rest
    have all : consecutive z (.int z :: vs) = true := by simp [consecutive, rest.2]
    rw [consecutive_mem all, const_eval, const_eval, List.length_cons]
    rw [show z + ((vs.length + 1 : Nat) : Int) - 1 = z + vs.length by omega]
  rename_i m inclusive args
  split at h <;> try contradiction
  rename_i a b k
  split at h <;> try contradiction
  rename_i u v hu hv
  cases h
  have ends := evals_agrees (es := args) fun e => sev_agrees (p := p) (n := m) (env := env) (e := e) sat
  rw [k] at ends
  refine ⟨(List.range ((if inclusive then v.eval ρ + 1 else v.eval ρ) - x.eval ρ).toNat).map fun k => .int (x.eval ρ + Int.ofNat k),
    ?_, fun w => ?_⟩
  · change (evals (eval p m _) args).bind (apply (.range inclusive)) = _
    rw [show evals _ _ = _ from ends]
    simp only [insts, form_sound sat hu, form_sound sat hv]
    rfl
  · simp only [List.mem_map, List.mem_range, Int.ofNat_eq_natCast]
    have last : (if inclusive then v else v.sub (.const 1)).eval ρ + 1 = if inclusive then v.eval ρ + 1 else v.eval ρ := by
      cases inclusive
      · simp only [Bool.false_eq_true, ite_false, sub_eval, const_eval]; omega
      · rfl
    rw [← last]
    constructor
    · rintro ⟨k, l, rfl⟩
      exact ⟨_, rfl, by omega, by omega⟩
    · rintro ⟨z, rfl, l, r⟩
      exact ⟨(z - x.eval ρ).toNat, by omega, by rw [show x.eval ρ + ((z - x.eval ρ).toNat : Int) = z by omega]⟩

theorem formsOf_sound {c : Cube} {ρ} (sat : c.Sat ρ) : ∀ {ss as}, formsOf c ss = some as →
    insts ρ ss = as.map (fun a => V.int (a.eval ρ))
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by
    simp only [formsOf] at h
    split at h <;> try contradiction
    rename_i a as ha has
    cases h
    simp only [insts, form_sound sat ha, formsOf_sound sat has, List.map_cons]

/-- The first value of the ordered set comes from an input and is at most every input. -/
theorem minimum_attained (ρ : Nat → V) (a : Atom) (as : List Atom) :
    ∃ b ∈ a :: as, orFault (toSet ((a :: as).map fun d => V.int (d.eval ρ))).head? = .ok (.int (b.eval ρ)) ∧
      ∀ d ∈ a :: as, b.eval ρ ≤ d.eval ρ := by
  let vs := (a :: as).map fun d => V.int (d.eval ρ)
  have mem : ∀ d ∈ a :: as, V.int (d.eval ρ) ∈ toSet vs :=
    fun d hd => mem_toSet.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩)
  have asc := toSet_ascending vs
  change ∃ b ∈ a :: as, orFault (toSet vs).head? = _ ∧ _
  cases e : toSet vs with
  | nil =>
    have h := mem a List.mem_cons_self
    rw [e] at h
    cases h
  | cons v ws =>
    have hv : v ∈ toSet vs := by rw [e]; exact List.mem_cons_self
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (mem_toSet.mp hv)
    refine ⟨b, hb, rfl, fun d hd => ?_⟩
    have h := mem d hd
    rw [e] at h asc
    rcases List.mem_cons.mp h with same | tail
    · exact Int.le_of_eq (V.int.inj same).symm
    · exact Int.le_of_lt (icmp_lt.mp (asc.1 _ tail))

private theorem getLast?_mem : ∀ {xs : List V} {v : V}, xs.getLast? = some v → v ∈ xs
  | [], _, h => by cases h
  | [_], _, h => by simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h; exact List.mem_cons_self
  | _ :: y :: ys, _, h => by
    simp only [List.getLast?_cons_cons] at h
    exact List.mem_cons_of_mem _ (getLast?_mem h)

private theorem ascending_le_last : ∀ {xs v}, Ascending xs → xs.getLast? = some v →
    ∀ u ∈ xs, u = v ∨ V.cmp u v = .lt
  | [], _, _, h, _, m => by cases m
  | [w], v, _, h, u, m => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    exact .inl (List.mem_singleton.mp m)
  | w :: x :: xs, v, asc, h, u, m => by
    simp only [List.getLast?_cons_cons] at h
    rcases List.mem_cons.mp m with rfl | m
    · exact .inr (asc.1 v (getLast?_mem h))
    · exact ascending_le_last asc.2 h u m

/-- The last value of the ordered set comes from an input and is at least every input. -/
theorem maximum_attained (ρ : Nat → V) (a : Atom) (as : List Atom) :
    ∃ b ∈ a :: as, orFault (toSet ((a :: as).map fun d => V.int (d.eval ρ))).getLast? = .ok (.int (b.eval ρ)) ∧
      ∀ d ∈ a :: as, d.eval ρ ≤ b.eval ρ := by
  let vs := (a :: as).map fun d => V.int (d.eval ρ)
  have mem : ∀ d ∈ a :: as, V.int (d.eval ρ) ∈ toSet vs :=
    fun d hd => mem_toSet.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩)
  have asc := toSet_ascending vs
  change ∃ b ∈ a :: as, orFault (toSet vs).getLast? = _ ∧ _
  cases e : (toSet vs).getLast? with
  | none =>
    have h := mem a List.mem_cons_self
    cases l : toSet vs with
    | nil => rw [l] at h; cases h
    | cons _ _ => rw [l, List.getLast?_cons] at e; cases e
  | some v =>
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (mem_toSet.mp (getLast?_mem e))
    refine ⟨b, hb, rfl, fun d hd => ?_⟩
    rcases ascending_le_last asc e _ (mem d hd) with same | lt
    · exact Int.le_of_eq (V.int.inj same)
    · exact Int.le_of_lt (icmp_lt.mp lt)

theorem minimumCases_sound {T : Tables} {x : Ctx} {ρ n env e cs} (v : x.Valid T ρ)
    (h : minimumCases (T .model) x n env e = some cs) :
    ∃ y ∈ cs, y.1.Valid T ρ ∧ eval (T .model) n (env.map (Sv.inst ρ)) e = .ok (y.2.inst ρ) := by
  unfold minimumCases at h
  split at h <;> try contradiction
  rename_i m o arg
  dsimp only at h
  split at h <;> try contradiction
  rename_i least hleast
  split at h <;> try contradiction
  rename_i r he
  split at h <;> try contradiction
  rename_i ss hs
  split at h <;> try contradiction
  rename_i a as ha
  cases h
  have argVal := sev_ok v.sat he
  rw [elems_sound v.sat hs, formsOf_sound v.sat ha] at argVal
  have setVal : eval (T .model) (m + 1) (env.map (Sv.inst ρ)) (.op .toSet [arg]) =
      .ok (.list (toSet ((a :: as).map fun d => V.int (d.eval ρ)))) := by
    change (evals (eval (T .model) m _) [arg]).bind (apply .toSet) = _
    simp only [evals, argVal, Res.bind, apply, opList]
  cases o <;> simp only at hleast <;> try cases hleast
  · obtain ⟨b, hb, val, le⟩ := minimum_attained ρ a as
    refine ⟨extremumCase true x (a :: as) b, List.mem_map.mpr ⟨b, hb, rfl⟩, ?_, ?_⟩
    · refine ⟨⟨v.sat.1, fun f hf => ?_⟩, v.hyps⟩
      rcases List.mem_append.mp hf with new | old
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp new
        simp only [Atom.Holds, ite_true, sub_eval]
        exact Int.sub_nonpos_of_le (le d hd)
      · exact v.sat.2 f old
    · change (evals (eval (T .model) (m + 1) _) [.op .toSet [arg]]).bind (apply .min) = .ok (b.term.inst ρ)
      simp only [evals, setVal, Res.bind, apply, opList, term_inst]
      exact val
  · obtain ⟨b, hb, val, le⟩ := maximum_attained ρ a as
    refine ⟨extremumCase false x (a :: as) b, List.mem_map.mpr ⟨b, hb, rfl⟩, ?_, ?_⟩
    · refine ⟨⟨v.sat.1, fun f hf => ?_⟩, v.hyps⟩
      rcases List.mem_append.mp hf with new | old
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp new
        simp only [Atom.Holds, Bool.false_eq_true, ite_false, sub_eval]
        exact Int.sub_nonpos_of_le (le d hd)
      · exact v.sat.2 f old
    · change (evals (eval (T .model) (m + 1) _) [.op .toSet [arg]]).bind (apply .max) = .ok (b.term.inst ρ)
      simp only [evals, setVal, Res.bind, apply, opList, term_inst]
      exact val

theorem valid_between {T : Tables} {x : Ctx} {s env u v z ρ} (valid : x.Valid T ρ) (closed : x.closed s env = true)
    (hu : x.cube.terms u.ts = true) (hv : x.cube.terms v.ts = true) (low : u.eval ρ ≤ z) (high : z ≤ v.eval ρ) :
    (x.between u v).Valid T (extend ρ x.cube.doms.length [.int z]) := by
  have more := valid_add valid closed (.int (z := z) .nil)
  have same : ∀ {a : Atom}, x.cube.terms a.ts = true → a.eval (extend ρ x.cube.doms.length [.int z]) = a.eval ρ := fun h => by
    unfold Atom.eval
    rw [same_tsum same_extend h]
  have new : (Atom.cell x.cube.doms.length).eval (extend ρ x.cube.doms.length [.int z]) = z := by
    have at_ : extend ρ x.cube.doms.length [V.int z] x.cube.doms.length = .int z := extend_at (j := 0) rfl
    simp only [Atom.cell, Atom.eval, tsum, at_, num]
    omega
  refine ⟨sat_know (sat_know more.sat ?_) ?_, more.hyps⟩
  · simp only [Atom.Holds, sub_eval, new, same hu]
    omega
  · simp only [Atom.Holds, sub_eval, new, same hv]
    omega

/-! ### The checker -/

section
variable {δ : Type} {T : Tables} {goal : Ctx → Sv → δ → Bool} {Q : V → Prop}

/-- What `check_sound` says of the checker at one depth. -/
def Checks (T : Tables) (Q : V → Prop) (rec : Checker δ) : Prop :=
  ∀ {x s n env a t ρ}, x.Valid T ρ → rec x s n env a t = true →
    Good (run (T .model) n (env.map (Sv.inst ρ)) a) (Post T ρ Q s)

theorem maps_sound {rec : Checker δ} (ih : Checks T Q rec) {x s n env d a kid ρ} (v : x.Valid T ρ)
    (h : checkMaps T rec x s n env d a kid = true) :
    Good (run (T .model) (n + 1) (env.map (Sv.inst ρ)) (.any d a)) (Post T ρ Q s) := by
  unfold checkMaps at h
  split at h <;> try contradiction
  rename_i m args
  split at h <;> try contradiction
  rename_i k u r
  split at h <;> try contradiction
  rename_i ks vs hk hv
  simp only [Bool.and_eq_true] at h
  obtain ⟨small, closed, h⟩ := h
  have wf := closed
  simp only [Ctx.closed, Bool.and_eq_true] at wf
  have a' := evals_agrees (es := args)
    fun e => sev_agrees (p := T .model) (n := m) (env := env) (e := e) v.sat
  rw [r] at a'
  have dom : eval (T .model) (m + 1) (env.map (Sv.inst ρ)) (.op .maps args) = opMaps ks vs := by
    change (evals (eval (T .model) m _) args).bind (apply .maps) = _
    rw [show evals _ _ = _ from a']
    simp only [insts, values_sound v.sat hk, values_sound v.sat hv]
    rfl
  obtain ⟨ms, e⟩ : ∃ ms, opMaps ks vs = .ok (.list ms) := by
    unfold opMaps; rw [small]; exact ⟨_, rfl⟩
  change Good (Run.after (elements (eval (T .model) (m + 1) _ (.op .maps args))) _) _
  rw [dom, e]
  refine good_runs fun w hw => ?_
  obtain ⟨xs, len, all, rfl⟩ := (maps_cells e).mp hw
  have fill := fill_maps (ks := ks) len all
  have := ih (valid_add v closed fill) h
  rw [post_same same_extend wf.2.2.1] at this
  rw [← insts_map] at this ⊢
  simp only [insts, Sv.inst, same_insts same_extend wf.2.1,
    entries_inst len fun j x => extend_at] at this
  exact this

theorem between_sound {rec : Checker δ} (ih : Checks T Q rec) {x s n env d a kid ρ} (v : x.Valid T ρ)
    (h : checkRange T rec x s n env d a kid = true) :
    Good (run (T .model) (n + 1) (env.map (Sv.inst ρ)) (.any d a)) (Post T ρ Q s) := by
  unfold checkRange at h
  split at h <;> try contradiction
  rename_i lo hi found
  simp only [Bool.and_eq_true] at h
  obtain ⟨wl, wh, closed, h⟩ := h
  have wf := closed
  simp only [Ctx.closed, Bool.and_eq_true] at wf
  obtain ⟨vs, dom, each⟩ := rangeOf_sound v.sat found
  change Good (Run.after (elements (eval (T .model) n _ d)) _) _
  rw [dom]
  refine good_runs fun w hw => ?_
  obtain ⟨z, rfl, low, high⟩ := (each w).mp hw
  have := ih (valid_between v closed wl wh low high) h
  rw [post_same same_extend wf.2.2.1] at this
  rw [← insts_map] at this ⊢
  have new : extend ρ x.cube.doms.length [V.int z] x.cube.doms.length = .int z := extend_at (j := 0) rfl
  simp only [insts, Sv.inst, same_insts same_extend wf.2.1, new] at this
  exact this

theorem valid_chosen {x : Ctx} {g : Bit} {ρ} (v : x.Valid T ρ) (h : g.inst ρ = true) :
    (x.chosen g).Valid T ρ := by
  cases g with
  | cell i =>
    have e : ρ i = .bool true := by
      change isYes (ρ i) = true at h
      cases hval : ρ i <;> rw [hval] at h <;> try contradiction
      exact congrArg V.bool h
    have sat := sat_fix (i := i) v.sat
    rw [e] at sat
    exact ⟨sat, v.hyps⟩
  | _ => exact v

theorem any_sound {rec : Checker δ} (ih : Checks T Q rec) {x s n env d a t ρ} (v : x.Valid T ρ)
    (h : checkAny T rec x s n env d a t = true) :
    Good (run (T .model) (n + 1) (env.map (Sv.inst ρ)) (.any d a)) (Post T ρ Q s) := by
  unfold checkAny at h
  split at h
  · rename_i kid
    split at h <;> try contradiction
    rename_i vs r
    simp only [Bool.and_eq_true] at h
    obtain ⟨closed, h⟩ := h
    have wf := closed
    simp only [Ctx.closed, Bool.and_eq_true] at wf
    cases k : sev (T .model) x.cube n env d with
    | ok e =>
      rw [k] at r
      simp only [Sx.bind] at r
      split at r <;> cases r
      rename_i known_
      change Good (Run.after (elements (eval (T .model) n _ d)) _) _
      rw [sev_ok v.sat k, values_sound v.sat known_]
      refine good_runs fun w hw => ?_
      have := ih (valid_add v closed (.cons hw .nil)) h
      rw [post_same same_extend wf.2.2.1] at this
      rw [← insts_map] at this ⊢
      have new : extend ρ x.cube.doms.length [w] x.cube.doms.length = w :=
        extend_at (j := 0) rfl
      simp only [insts, Sv.inst, same_insts same_extend wf.2.1, new] at this
      exact this
    | fault => rw [k] at r; cases r
    | need => rw [k] at r; cases r
  · exact maps_sound ih v h
  · split at h <;> try contradiction
    rename_i k found
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨none_, closed, h⟩ := h
    simp only [Ctx.closed, Bool.and_eq_true] at closed
    obtain ⟨ws, val, all, _⟩ := cover_sound v.sat (fun _ m => by cases m) found
    change Good (Run.after (elements (eval (T .model) n _ d)) _) _
    rw [val]
    refine good_runs fun w hw => ?_
    obtain ⟨f, mf, ρ', sat', rfl⟩ := all w hw
    obtain ⟨t, h⟩ := zipAll_mem h f mf
    have same : Same x.cube ρ ρ' := fun i e => by rw [none_] at e; cases e
    have := ih (x := ⟨f.cube, []⟩) ⟨sat', fun _ m => by cases m⟩ h
    rw [post_same same closed.2.2.1, List.map_cons, ← insts_map, same_insts same closed.2.1, insts_map] at this
    exact this
  · exact between_sound ih v h
  · split at h <;> try contradiction
    rename_i rows r
    unfold choiceRows at r
    split at r <;> try contradiction
    rename_i result ev
    cases found : result.items x.cube with
    | none => rw [found] at r; cases r
    | some xs =>
      rw [found] at r
      cases r
      change Good (Run.after (elements (eval (T .model) n _ d)) _) _
      rw [sev_ok v.sat ev, items_sound v.sat found]
      refine good_runs fun w hw => ?_
      obtain ⟨⟨g, e⟩, mem, on_, rfl⟩ := there_mem.mp hw
      obtain ⟨t, ht⟩ := zipAll_mem h (g, e) (List.mem_filter.mpr ⟨mem, by
        cases g with
        | lit b => cases b <;> first | rfl | contradiction
        | _ => rfl⟩)
      exact ih (valid_chosen (g := g) v on_) ht
  · cases h

theorem act_sound (sound : GoalSound T goal Q) {rec : Checker δ} (ih : Checks T Q rec)
    {x s n env t a ρ} (v : x.Valid T ρ) (h : checkAct T goal rec x s n env t a = true) :
    Good (run (T .model) (n + 1) (env.map (Sv.inst ρ)) a) (Post T ρ Q s) := by
  cases a with
  | ret e =>
    simp only [checkAct] at h
    change Good (Run.after (eval (T .model) n _ e) _) _
    split at h
    · rename_i r k
      rw [sev_ok v.sat k]
      refine ⟨[r.inst ρ], rfl, fun w m => ?_⟩
      cases List.mem_singleton.mp m
      split at h
      · split at h
        · exact sound _ _ _ _ v h
        · cases h
      · exact ih (env := r :: _) v h
    · split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i y r k
      obtain ⟨σ, valid, val⟩ := tabulate_sound v k
      rw [val]
      refine ⟨[r.inst σ], rfl, fun w m => ?_⟩
      cases List.mem_singleton.mp m
      exact sound _ _ _ _ valid h
    · cases h
  | require e a =>
    simp only [checkAct] at h
    change Good (onBool (eval (T .model) n _ e) (fun _ => run (T .model) n _ a)
      (fun _ => .done [] false) (.done [] true) .gap) _
    split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨b, k, _⟩ := total_sound h.1 ρ v
      rw [k]
      cases b with
      | true => exact ih (valid_assume (h := ⟨.model, n, env, e, true⟩) v k) h.2
      | false => exact good_none
    · have one := truth_cases v.sat (sev_agrees (p := T .model) (n := n) (env := env) (e := e) v.sat)
      split at h <;> try contradiction
      · rename_i k; rw [k] at one; rw [show eval _ _ _ _ = _ from one]; exact ih v h
      · rename_i k; rw [k] at one; rw [show eval _ _ _ _ = _ from one]; exact good_none
  | let_ e a =>
    simp only [checkAct] at h
    change Good (Run.after (eval (T .model) n _ e) _) _
    split at h <;> try contradiction
    · rename_i r k
      rw [sev_ok v.sat k]
      exact ih (env := r :: env) v h
    · split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i cs found
      obtain ⟨y, m, valid, val⟩ := minimumCases_sound v found
      obtain ⟨kid, k⟩ := zipAll_mem h y m
      rw [val]
      exact ih (env := y.2 :: env) valid k
  | ite e a b =>
    simp only [checkAct] at h
    change Good (onBool (eval (T .model) n _ e) (fun _ => run (T .model) n _ a)
      (fun _ => run (T .model) n _ b) _ _) _
    have one := truth_cases v.sat (sev_agrees (p := T .model) (n := n) (env := env) (e := e) v.sat)
    split at h <;> try contradiction
    · rename_i k; rw [k] at one; rw [show eval _ _ _ _ = _ from one]; exact ih v h
    · rename_i k; rw [k] at one; rw [show eval _ _ _ _ = _ from one]; exact ih v h
  | any d a =>
    simp only [checkAct] at h
    exact any_sound ih v h
  | arms as =>
    simp only [checkAct] at h
    split at h <;> try contradiction
    refine good_runs fun a m => ?_
    obtain ⟨t, h⟩ := zipAll_mem h a m
    exact ih v h
  | call f args =>
    simp only [checkAct] at h
    split at h <;> try contradiction
    rename_i vs b r found
    have a' := evals_agrees (es := args)
      fun e => sev_agrees (p := T .model) (n := n) (env := env) (e := e) v.sat
    rw [r] at a'
    change Good (Run.after (evals (eval (T .model) n _) args) _) _
    rw [show evals _ _ = _ from a']
    simp only [Run.after, found]
    rw [show ([] : List V) = insts ρ [] from rfl, frame_insts, insts_map]
    exact ih v h
  | bind a b => exact good_bind (ih v h)
  | match_ part e arms =>
    simp only [checkAct] at h
    split at h <;> try contradiction
    rename_i r k
    change Good (Run.after (eval (T .model) n _ e) fun v => Run.after
      (select (eval (T .model) n) v _ arms) _) _
    rw [sev_ok v.sat k]
    have a' := select_agrees (β := Act) (f := eval (T .model) n) v.sat (mirror v.sat n).ev
      (s := r) (env := env) (arms := arms)
    change Good (Run.after (select (eval (T .model) n) _ _ arms) _) _
    split at h <;> try contradiction
    · rename_i env' b l
      rw [show sSelect x.cube (sinterp (T .model) x.cube n).ev r env arms = _ from l] at a'
      rw [← insts_map, show select _ _ _ _ = _ from a']
      simp only [armOf, Option.map_some, Run.after]
      rw [insts_map]
      exact ih v h
    · rename_i l
      simp only [Bool.and_eq_true] at h
      rw [show sSelect x.cube (sinterp (T .model) x.cube n).ev r env arms = _ from l] at a'
      rw [← insts_map, show select _ _ _ _ = _ from a', h.1]
      exact good_none
  | unused => cases h

/-- An accepted action neither faults nor reaches a gap, and every state it gives satisfies `Q`. -/
theorem check_sound (sound : GoalSound T goal Q) {hole : Holes}
    (holes : ∀ {x s n env a i ρ}, x.Valid T ρ → hole x s n env a i = true →
      Good (run (T .model) n (env.map (Sv.inst ρ)) a) (Post T ρ Q s)) :
    ∀ {k}, Checks T Q (check T goal hole k)
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | k + 1, x, s, n, env, a, t, ρ, v, h => by
    unfold check at h
    split at h
    · split at h
      · rename_i xs e
        obtain ⟨y, m, v'⟩ := open_sound e v
        obtain ⟨t, h⟩ := zipAll_mem h y m
        exact check_sound sound holes (k := k) v' h
      · cases h
    · exact holes v h
    · split at h
      · cases h
      · exact act_sound sound (check_sound sound holes (k := k)) v h
end

/-! ## A certificate in pieces -/

section
variable {δ : Type} {T : Tables} {goal : Ctx → Sv → δ → Bool}

/-- What the first two checkers accept, the third does. -/
def Meets (r₁ r₂ r₃ : Checker δ) : Prop :=
  ∀ {x s n env a t}, r₁ x s n env a t = true → r₂ x s n env a t = true → r₃ x s n env a t = true

theorem zipAll_meet {α β} {f g h : α → β → Bool} (m : ∀ {a b}, f a b = true → g a b = true → h a b = true) :
    ∀ {as bs}, zipAll f as bs = true → zipAll g as bs = true → zipAll h as bs = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | _ :: _, _ :: _, h₁, h₂ => by
    simp only [zipAll, Bool.and_eq_true] at *
    exact ⟨m h₁.1 h₂.1, zipAll_meet m h₁.2 h₂.2⟩

theorem maps_meet {r₁ r₂ r₃ : Checker δ} (m : Meets r₁ r₂ r₃) {x s n env d a kid}
    (h₁ : checkMaps T r₁ x s n env d a kid = true) (h₂ : checkMaps T r₂ x s n env d a kid = true) :
    checkMaps T r₃ x s n env d a kid = true := by
  unfold checkMaps at *
  split at h₁ <;> try contradiction
  split at h₁ <;> try contradiction
  rename_i e
  simp only [e] at h₂ ⊢
  split at h₁ <;> try contradiction
  rename_i e₁ e₂
  simp only [e₁, e₂, Bool.and_eq_true] at h₁ h₂ ⊢
  exact ⟨h₁.1, h₁.2.1, m h₁.2.2 h₂.2.2⟩

theorem range_meet {r₁ r₂ r₃ : Checker δ} (m : Meets r₁ r₂ r₃) {x s n env d a kid}
    (h₁ : checkRange T r₁ x s n env d a kid = true) (h₂ : checkRange T r₂ x s n env d a kid = true) :
    checkRange T r₃ x s n env d a kid = true := by
  unfold checkRange at *
  split at h₁ <;> try contradiction
  rename_i e
  simp only [e, Bool.and_eq_true] at h₁ h₂ ⊢
  exact ⟨h₁.1, h₁.2.1, h₁.2.2.1, m h₁.2.2.2 h₂.2.2.2⟩

theorem any_meet {r₁ r₂ r₃ : Checker δ} (m : Meets r₁ r₂ r₃) {x s n env d a t}
    (h₁ : checkAny T r₁ x s n env d a t = true) (h₂ : checkAny T r₂ x s n env d a t = true) :
    checkAny T r₃ x s n env d a t = true := by
  unfold checkAny at *
  split at h₁
  · dsimp only at h₂ ⊢
    split at h₁ <;> try contradiction
    rename_i e
    simp only [e, Bool.and_eq_true] at h₁ h₂ ⊢
    exact ⟨h₁.1, m h₁.2 h₂.2⟩
  · exact maps_meet m h₁ h₂
  · dsimp only at h₂ ⊢
    split at h₁ <;> try contradiction
    rename_i e
    simp only [e, Bool.and_eq_true] at h₁ h₂ ⊢
    exact ⟨h₁.1, h₁.2.1, zipAll_meet m h₁.2.2 h₂.2.2⟩
  · exact range_meet m h₁ h₂
  · dsimp only at h₂ ⊢
    split at h₁ <;> try contradiction
    rename_i e
    simp only [e] at h₂ ⊢
    exact zipAll_meet m h₁ h₂
  · cases h₁

theorem act_meet {r₁ r₂ r₃ : Checker δ} (m : Meets r₁ r₂ r₃) {x s n env t a}
    (h₁ : checkAct T goal r₁ x s n env t a = true) (h₂ : checkAct T goal r₂ x s n env t a = true) :
    checkAct T goal r₃ x s n env t a = true := by
  cases a with
  | ret e =>
    simp only [checkAct] at *
    cases val : sev (T .model) x.cube n env e <;> simp only [val] at h₁ h₂ <;> try exact h₁
    cases s with
    | nil => exact h₁
    | cons f s => exact m h₁ h₂
  | require e a =>
    cases t
    case guard =>
      simp only [checkAct, Bool.and_eq_true] at *
      exact ⟨h₁.1, m h₁.2 h₂.2⟩
    all_goals
      simp only [checkAct] at *
      cases e : (sev (T .model) x.cube n env e).bind (Sv.truth x.cube) with
      | ok b => simp only [e] at h₁ h₂ ⊢; cases b <;> first | exact h₁ | exact m h₁ h₂
      | _ => simp only [e] at h₁; cases h₁
  | let_ e a =>
    simp only [checkAct] at *
    split at h₁ <;> try contradiction
    · rename_i eq
      simp only [eq] at h₂ ⊢
      exact m h₁ h₂
    · rename_i eq
      simp only [eq] at h₂ ⊢
      split at h₁ <;> try contradiction
      split at h₁ <;> try contradiction
      rename_i found
      simp only [found] at h₂ ⊢
      exact zipAll_meet m h₁ h₂
  | ite e a b =>
    simp only [checkAct] at *
    split at h₁ <;> try contradiction
    all_goals
      rename_i e
      simp only [e] at h₂ ⊢
      exact m h₁ h₂
  | any d a => exact any_meet (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) m h₁ h₂
  | arms as =>
    simp only [checkAct] at *
    split at h₁ <;> try contradiction
    exact zipAll_meet m h₁ h₂
  | call f args =>
    simp only [checkAct] at *
    split at h₁ <;> try contradiction
    rename_i e₁ e₂
    simp only [e₁, e₂] at h₂ ⊢
    exact m h₁ h₂
  | bind a b => exact m (t := t) h₁ h₂
  | match_ part e arms =>
    simp only [checkAct] at *
    split at h₁ <;> try contradiction
    rename_i e
    simp only [e] at h₂ ⊢
    split at h₁ <;> try contradiction
    · rename_i e; simp only [e] at h₂ ⊢; exact m h₁ h₂
    · exact h₁
  | unused => cases h₁

/-- The same certificate, checked twice with different holes left open. -/
theorem check_meet {h₁ h₂ h₃ : Holes}
    (m : ∀ {x s n env a i}, h₁ x s n env a i = true → h₂ x s n env a i = true → h₃ x s n env a i = true) :
    ∀ {k}, Meets (check T goal h₁ k) (check T goal h₂ k) (check T goal h₃ k)
  | 0, _, _, _, _, _, _, h, _ => by cases h
  | k + 1, x, s, n, env, a, t, l, r => by
    unfold check at *
    cases t
    case move =>
      dsimp only at *
      split at l <;> try contradiction
      rename_i e
      simp only [e] at r ⊢
      exact zipAll_meet (check_meet m (k := k)) l r
    case hole => exact m l r
    all_goals
      cases n with
      | zero => cases l
      | succ n =>
        exact act_meet (r₁ := check T goal h₁ k) (r₂ := check T goal h₂ k) (r₃ := check T goal h₃ k)
          (check_meet m (k := k)) l r

/-- Only fetch a certificate for the piece that checks it. The kernel can share the length
across all the other holes instead of walking a different prefix for each one. -/
def fill {α} (T : Tables) (goal : Ctx → Sv → δ → Bool) (inner : α → Cert δ × Holes) (subs : List α) (a b : Nat) :
    Holes :=
  fun x s n env act i =>
    if Nat.ble a i && Nat.ble (i + 1) b then
      match nth subs i with
      | some u => check T goal (inner u).2 deep x s n env act (inner u).1
      | none => false
    else Nat.ble (i + 1) subs.length

/-- The same as looking up every hole, including those outside the piece. -/
private theorem fill_eq {α} {inner : α → Cert δ × Holes} {subs : List α} {a b x s n env act i} :
    fill T goal inner subs a b x s n env act i =
      match nth subs i with
      | some u => !(Nat.ble a i && Nat.ble (i + 1) b) || check T goal (inner u).2 deep x s n env act (inner u).1
      | none => false := by
  unfold fill
  cases e : nth subs i with
  | some u =>
    rw [nth_get] at e
    have lt : i + 1 ≤ subs.length := (List.getElem?_eq_some_iff.mp e).1
    rw [Nat.ble_eq_true_of_le lt]
    cases (Nat.ble a i && Nat.ble (i + 1) b) <;> rfl
  | none =>
    rw [nth_get, List.getElem?_eq_none_iff] at e
    have bad : Nat.ble (i + 1) subs.length = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
    simp [bad]

/-- The certificates for the holes of a certificate, each with those for its own holes. -/
abbrev Subs (δ : Type) := List (Cert δ × List (Cert δ))

/-- Two levels of holes: of the groups from `a` up to `b`, the parts from `p` up to `q` are checked. A piece
of a run then needs the top, the top of its group and its own parts, and nothing else. -/
def filled (T : Tables) (goal : Ctx → Sv → δ → Bool) (subs : Subs δ) (a b p q : Nat) : Holes :=
  fill T goal (fun u => (u.1, fill T goal (fun t => (t, noHoles)) u.2 p q)) subs a b

theorem fill_join {α} {inner : α → Cert δ × Holes} {subs : List α} {a b c x s n env act i}
    (h₁ : fill T goal inner subs a b x s n env act i = true)
    (h₂ : fill T goal inner subs b c x s n env act i = true) :
    fill T goal inner subs a c x s n env act i = true := by
  rw [fill_eq] at h₁ h₂ ⊢
  split at h₁ <;> try contradiction
  rename_i e
  simp only [e, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h₂ ⊢
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h₁
  rcases h₁ with h₁ | h₁
  · rcases h₂ with h₂ | h₂
    · simp only [← Bool.not_eq_true, Nat.ble_eq] at h₁ h₂ ⊢
      refine .inl ?_
      omega
    · exact .inr h₂
  · exact .inr h₁

/-- Two ranges of groups. -/
theorem groups_join {subs : Subs δ} {a b c p q x s n env act i}
    (h₁ : filled T goal subs a b p q x s n env act i = true)
    (h₂ : filled T goal subs b c p q x s n env act i = true) :
    filled T goal subs a c p q x s n env act i = true := fill_join h₁ h₂

/-- Two ranges of parts of the same groups. -/
theorem parts_join {subs : Subs δ} {a b p q r x s n env act i}
    (h₁ : filled T goal subs a b p q x s n env act i = true)
    (h₂ : filled T goal subs a b q r x s n env act i = true) :
    filled T goal subs a b p r x s n env act i = true := by
  unfold filled at *
  rw [fill_eq] at h₁ h₂ ⊢
  split at h₁ <;> try contradiction
  rename_i e
  simp only [e, Bool.or_eq_true] at h₁ h₂ ⊢
  rcases h₁ with h₁ | h₁
  · exact .inl h₁
  · rcases h₂ with h₂ | h₂
    · exact .inl h₂
    · exact .inr (check_meet fill_join h₁ h₂)
end

section
variable {δ : Type} {T : Tables} {goal : Ctx → Sv → δ → Bool} {Q : V → Prop}

theorem fill_sound (sound : GoalSound T goal Q) {α} {inner : α → Cert δ × Holes} {subs : List α} {b}
    (whole : subs.length ≤ b)
    (holes : ∀ u ∈ subs, ∀ {x s n env a i ρ}, x.Valid T ρ → (inner u).2 x s n env a i = true →
      Good (run (T .model) n (env.map (Sv.inst ρ)) a) (Post T ρ Q s)) :
    ∀ {x s n env a i ρ}, x.Valid T ρ → fill T goal inner subs 0 b x s n env a i = true →
      Good (run (T .model) n (env.map (Sv.inst ρ)) a) (Post T ρ Q s) := by
  intro x s n env act i ρ v h
  rw [fill_eq] at h
  split at h
  · rename_i u e
    rw [nth_get] at e
    have below : i < subs.length := (List.getElem?_eq_some_iff.mp e).1
    rw [Nat.ble_eq_true_of_le (Nat.zero_le i),
      Nat.ble_eq_true_of_le (show i + 1 ≤ b from Nat.le_trans below whole)] at h
    exact check_sound sound (hole := (inner u).2) (holes u (List.mem_of_getElem? e)) v h
  · cases h

/-- The most parts of a group. -/
def longest (subs : Subs δ) : Nat := subs.foldr (fun u n => Nat.max u.2.length n) 0

theorem longest_le {subs : Subs δ} : ∀ u ∈ subs, u.2.length ≤ longest subs := by
  induction subs with
  | nil => intro u m; cases m
  | cons s ss ih =>
    intro u m
    cases m with
    | head => exact Nat.le_max_left _ _
    | tail _ m => exact Nat.le_trans (ih u m) (Nat.le_max_right _ _)

/-- A certificate whose holes are all filled. -/
theorem filled_sound (sound : GoalSound T goal Q) {subs : Subs δ} {k} :
    Checks T Q (check T goal (filled T goal subs 0 subs.length 0 (longest subs)) k) :=
  check_sound sound (fill_sound sound (Nat.le_refl _) fun u m =>
    fill_sound sound (longest_le u m) (by intro _ _ _ _ _ _ _ _ _ _ h; cases h))
end

end F0.V11.Sym
