import V11Wide

/-!
# Reading a graph with an unknown number of atoms

`readUpTo` on a graph whose type `T` has the atoms `ls`, for a variable `ls`. The kernel evaluates the reader on such a
graph wherever the result does not depend on the atoms. It stops at five places that go through the list, and here each has a rule:

- the names are distinct and not reserved (`unambiguous_relabel`, `unreserved_relabel`);
- the table of constructors has an empty row for each atom, which states no bound (`holdsRange_alike`, `erase_alike`);
- the domain of a binder over `T` is the list of all atoms (`domainUpTo_atoms`), wherever a function is compiled (`link_domain`).

The rules are about every environment. No model has a rule of its own.
-/

namespace F0.V11.Family
open Surface
open SourceSem (Gap Res)

/-- The values of a type with `N` atoms. -/
def atoms (N : Nat) : List V := (List.range N).map fun i => .con i []

/-! ## Names -/

def relabelOne (T : String) (ls : List String) : String × Decl → String × Decl
  | (x, .atoms old) => (x, .atoms (if x == T then ls else old))
  | d => d

/-- The declarations with other atoms for `T`. -/
def relabel (T : String) (ls : List String) (ds : List (String × Decl)) : List (String × Decl) :=
  ds.map (relabelOne T ls)

def reenv (T : String) (ls : List String) (env : Env) : Env := { env with decls := relabel T ls env.decls }

theorem relabelOne_fst {T ls} (d : String × Decl) : (relabelOne T ls d).1 = d.1 := by
  unfold relabelOne
  split <;> rfl

theorem relabel_names {T ls ds} : (relabel T ls ds).map (·.1) = ds.map (·.1) := by
  simp only [relabel, List.map_map]
  exact List.map_congr_left fun d _ => relabelOne_fst d

theorem unambiguous_relabel {T ls env} (h : unambiguous env = true) (free : distinct ls = true) :
    unambiguous (reenv T ls env) = true := by
  simp only [unambiguous, reenv, relabel_names, Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  simp only [relabel, List.all_map]
  refine List.all_eq_true.mpr fun d hd => ?_
  have := List.all_eq_true.mp h.2 d hd
  obtain ⟨x, d⟩ := d
  cases d with
  | atoms old =>
    simp only [Function.comp, relabelOne] at this ⊢
    split
    · exact free
    · exact this
  | struct => exact this
  | variant => exact this

theorem lookup_relabel {T ls} (x : String) : ∀ ds : List (String × Decl),
    lookup x (relabel T ls ds) = (lookup x ds).map fun d => (relabelOne T ls (x, d)).2
  | [] => rfl
  | (y, d) :: rest => by
    have ih := lookup_relabel (T := T) (ls := ls) x rest
    by_cases e : (x == y) = true
    · cases eq_of_beq e
      cases d <;> simp [relabel, relabelOne, lookup]
    · cases d <;> simpa [relabel, relabelOne, lookup, e] using ih

theorem flatMap_relabel {T ls ds} {f : String × Decl → List String} (h : ∀ p, f (relabelOne T ls p) = f p) :
    (relabel T ls ds).flatMap f = ds.flatMap f := by
  simp only [relabel, List.flatMap_map, h]

theorem any_relabel {T ls ds} {f : String × Decl → List String} {b : String → Bool}
    (h : ∀ p, (f (relabelOne T ls p)).any b = true → (f p).any b = true) :
    ((relabel T ls ds).flatMap f).any b = true → (ds.flatMap f).any b = true := by
  simp only [relabel, List.flatMap_map, List.any_flatMap, List.any_eq_true (l := ds)]
  exact fun ⟨p, hp, k⟩ => ⟨p, hp, h p k⟩

theorem unreserved_relabel {T ls env cs env'} (h : unreserved env cs = .ok env')
    (free : ∀ x ∈ ls, builtinNames.contains x = false) :
    unreserved (reenv T ls env) cs = .ok (reenv T ls env') := by
  have clean : ls.any builtinNames.contains = false := List.any_eq_false.mpr fun x hx => by rw [free x hx]; simp
  unfold unreserved at h ⊢
  simp only [reenv, relabel_names, lookup_relabel, List.any_append, Bind.bind, Except.bind, Pure.pure,
    Except.pure] at h ⊢
  rw [flatMap_relabel (by rintro ⟨x, d⟩; cases d <;> rfl)]
  rcases found : lookup "Rational" env.decls with _ | d
  all_goals try cases d
  all_goals
    simp only [found, Option.map, relabelOne] at h ⊢
    split at h
    · cases h
    rename_i no
    cases h
    refine (ite_eq_right ?_).trans rfl
    · intro yes
      apply no
      simp only [Bool.or_eq_true] at yes ⊢
      rcases yes with yes | ((yes | yes) | yes) | yes
      · exact .inl yes
      · exact .inr (.inl (.inl (.inl yes)))
      · refine .inr (.inl (.inl (.inr (any_relabel ?_ yes))))
        rintro ⟨x, d⟩ k
        cases d with
        | atoms old =>
          simp only [relabelOne] at k ⊢
          split at k
          · rw [clean] at k
            cases k
          · exact k
        | struct => exact k
        | variant => exact k
      · exact .inr (.inl (.inr yes))
      · exact .inr (.inr yes)

/-! ## The table of constructors -/

/-- Two tables with the same rows, except where neither has an argument in any constructor. -/
def Alike (a b : Defs) : Prop := ∀ d, nth a d = nth b d ∨
  ∃ x y, nth a d = some x ∧ nth b d = some y ∧ (∀ r ∈ x, r = []) ∧ ∀ r ∈ y, r = []

theorem any_empty {x : List (List Ty)} {f : Ty → Bool} (h : ∀ r ∈ x, r = []) : x.any (·.any f) = false := by
  rw [List.any_eq_false]
  intro r hr
  rw [h r hr]
  simp

theorem holdsRange_alike {a b} (h : Alike a b) : ∀ n seen t, holdsRange a n seen t = holdsRange b n seen t
  | 0, _, _ => rfl
  | n + 1, seen, t => by
    have ih : ∀ seen, holdsRange a n seen = holdsRange b n seen :=
      fun seen => funext (holdsRange_alike h n seen)
    cases t <;> simp only [holdsRange, ih]
    rename_i d
    congr 1
    rcases h d with e | ⟨x, y, hx, hy, ex, ey⟩
    · rw [e]
    · simp only [hx, hy, any_empty ex, any_empty ey]

theorem erase_alike {a b} (h : Alike a b) : ∀ n t, erase a n t = erase b n t
  | 0, _ => rfl
  | n + 1, t => by
    have ih : erase a n = erase b n := funext (erase_alike h n)
    cases t <;> simp only [erase, ih, holdsRange_alike h]

def setRow (row : List (List Ty)) : Defs → Nat → Defs
  | [], _ => []
  | _ :: rs, 0 => row :: rs
  | r :: rs, d + 1 => r :: setRow row rs d

theorem alike_setRow {row : List (List Ty)} (empty : ∀ r ∈ row, r = []) : ∀ {R : Defs} {d x}, nth R d = some x →
    x.all (·.isEmpty) = true → Alike (setRow row R d) R
  | [], _, _, h, _ => by cases h
  | r :: rs, 0, x, h, k => by
    cases h
    intro e
    cases e with
    | zero =>
      refine .inr ⟨row, r, rfl, rfl, empty, fun s hs => ?_⟩
      exact List.isEmpty_iff.mp (List.all_eq_true.mp k s hs)
    | succ => exact .inl rfl
  | r :: rs, d + 1, x, h, k => by
    intro e
    cases e with
    | zero => exact .inl rfl
    | succ e => exact alike_setRow (R := rs) (d := d) empty h k e

theorem map_setRow {row : List (List Ty)} (f : Ty → Ty) (empty : ∀ r ∈ row, r = []) : ∀ (R : Defs) (d : Nat),
    (setRow row R d).map (·.map (·.map f)) = setRow row (R.map (·.map (·.map f))) d
  | [], _ => rfl
  | r :: rs, 0 => by
    simp only [setRow, List.map_cons]
    congr 1
    refine (List.map_congr_left fun r hr => ?_).trans (List.map_id _)
    rw [empty r hr]
    rfl
  | r :: rs, d + 1 => by simp only [setRow, List.map_cons, map_setRow f empty rs d]

/-- The argument types of every constructor, as they are declared. -/
def rows (env : Env) : M Defs := (List.range env.decls.length).mapM fun i => do
  pure ((← signature env i).map (·.map (·.2)))

/-- With `N` atoms the table has `N` empty entries in the row of the type, and the other rows are as they were. -/
theorem defsOf_atoms {env env' : Env} {R defs : Defs} {d N x} (old : rows env = .ok R) (now : rows env' = .ok (setRow (List.replicate N []) R d))
    (at_ : nth R d = some x) (empty : x.all (·.isEmpty) = true) (is : defsOf env = .ok defs) :
    defsOf env' = .ok (setRow (List.replicate N []) defs d) := by
  have none : ∀ r ∈ List.replicate N ([] : List Ty), r = [] := fun r hr => (List.mem_replicate.mp hr).2
  have same := funext (erase_alike (alike_setRow none at_ empty) depth)
  change (rows env).bind _ = _ at is
  change (rows env').bind _ = _
  rw [old] at is
  rw [now]
  cases is
  change Except.ok _ = Except.ok _
  rw [same, map_setRow _ none]

/-! ## The domain of a binder -/

theorem mapM_ok {α β} {f : α → M β} {g : α → β} : ∀ {xs : List α}, (∀ x ∈ xs, f x = .ok (g x)) → xs.mapM f = .ok (xs.map g)
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, h x (by simp), mapM_ok fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

theorem size_atoms {limit env n} : ∀ (ls : List String) (acc : Nat), acc + ls.length ≤ limit →
    (ls.map fun _ => ([] : List (String × Ty))).foldlM (fun acc ts => do
      let k ← (ts.map (·.2)).foldlM (fun acc t => do
        let s ← sizeUpTo limit env n t
        if Nat.ble (acc * s) limit then pure (acc * s) else throw (.frame "binder budget")) 1
      if Nat.ble (acc + k) limit then pure (acc + k) else throw (.frame "binder budget")) acc =
      (Except.ok (acc + ls.length) : M Nat)
  | [], _, _ => rfl
  | l :: ls, acc, h => by
    simp only [List.length_cons] at h
    simp only [List.map_cons, List.foldlM_cons, List.map_nil, List.foldlM_nil, pure_bind]
    have : Nat.ble (acc + 1) limit = true := Nat.ble_eq.mpr (by omega)
    rw [ite_eq_left this, pure_bind, size_atoms ls (acc + 1) (by omega)]
    simp only [List.length_cons]
    congr 1
    omega

theorem domainUpTo_atoms {limit env d x} {ls : List String} (is : nth env.decls d = some (x, .atoms ls))
    (small : ls.length ≤ limit) : domainUpTo limit env (.data d) = .ok (.lit (.list (atoms ls.length))) := by
  have sig : signature env d = .ok (ls.map fun _ => []) := by
    simp only [signature, decl, is]
    rfl
  have sized : ∀ n, sizeUpTo limit env (n + 1) (.data d) = .ok ls.length := by
    intro n
    simp only [sizeUpTo, sig]
    exact (size_atoms (limit := limit) ls 0 (by rw [Nat.zero_add]; exact small)).trans (by rw [Nat.zero_add])
  have listed : ∀ n, elementsOf env (n + 1) (.data d) = .ok (atoms ls.length) := by
    intro n
    simp only [elementsOf, sig]
    change Except.bind (List.mapM _ (ls.map fun _ => []).zipIdx) _ = _
    rw [mapM_ok (g := fun (p : List (String × Ty) × Nat) => [V.con p.2 []]) ?_]
    · change Except.ok _ = Except.ok _
      congr 1
      rw [← List.flatMap_def, atoms]
      have : ∀ (ls : List String) k, (((ls.map fun _ => ([] : List (String × Ty))).zipIdx k).flatMap
          fun p => [V.con p.2 []]) = (List.range' k ls.length).map fun i => V.con i [] := by
        intro ls
        induction ls with
        | nil => intro k; rfl
        | cons l ls ih =>
          intro k
          simp only [List.map_cons, List.zipIdx_cons, List.flatMap_cons, List.length_cons, List.range'_succ, ih]
          rfl
      rw [this, List.range_eq_range']
    · rintro ⟨ts, i⟩ hp
      have : ts = [] := by
        have := List.fst_mem_of_mem_zipIdx hp
        obtain ⟨_, _, e⟩ := List.mem_map.mp this
        exact e.symm
      subst this
      rfl
  have s := sized 23
  have e := listed 23
  unfold domainUpTo
  rw [show depth = 23 + 1 from rfl, s, e]
  rfl

/-- What answers with `x` still does so with `y`. -/
def Le {α} (x y : M α) : Prop := ∀ a, x = .ok a → y = .ok a

theorem Le.refl {α} (x : M α) : Le x x := fun _ h => h

theorem Le.bind {α β} {x y : M α} {f g : α → M β} (h : Le x y) (k : ∀ a, Le (f a) (g a)) : Le (x >>= f) (y >>= g) := by
  intro b e
  cases x with
  | error => cases e
  | ok a => rw [h a rfl]; exact k a b e

theorem Le.fold {α β} {f g : β → α → M β} (h : ∀ b a, Le (f b a) (g b a)) : ∀ (xs : List α) b,
    Le (xs.foldlM f b) (xs.foldlM g b)
  | [], _ => Le.refl _
  | x :: xs, b => by
    simp only [List.foldlM_cons]
    exact Le.bind (h b x) fun b => Le.fold h xs b

theorem Le.cap {limit limit'} (h : limit ≤ limit') (k : Nat) :
    Le (if Nat.ble k limit then pure k else throw (.frame "binder budget"))
      (if Nat.ble k limit' then pure k else throw (.frame "binder budget")) := by
  intro a e
  split at e
  · rename_i small
    rw [ite_eq_left (Nat.ble_eq.mpr (Nat.le_trans (Nat.ble_eq.mp small) h))]
    exact e
  · cases e

/-- A higher limit refuses no type that a lower one allows. -/
theorem sizeUpTo_le {limit limit' env} (h : limit ≤ limit') : ∀ n t, Le (sizeUpTo limit env n t) (sizeUpTo limit' env n t)
  | 0, _ => Le.refl _
  | n + 1, t => by
    have ih := sizeUpTo_le (env := env) h n
    have many : ∀ ts : List Ty, Le
        (ts.foldlM (fun acc t => do
          let s ← sizeUpTo limit env n t
          if Nat.ble (acc * s) limit then pure (acc * s) else throw (.frame "binder budget")) 1)
        (ts.foldlM (fun acc t => do
          let s ← sizeUpTo limit' env n t
          if Nat.ble (acc * s) limit' then pure (acc * s) else throw (.frame "binder budget")) 1) :=
      fun ts => Le.fold (fun acc t => Le.bind (ih t) fun s => Le.cap h _) ts 1
    cases t <;> simp only [sizeUpTo] <;> try exact Le.refl _
    · exact Le.cap h _
    · exact Le.bind (Le.refl _) fun sig => Le.fold (fun acc ts => Le.bind (many _) fun s => Le.cap h _) sig 0
    · exact Le.bind (ih _) fun s => Le.cap h _
    · exact many _
    · refine Le.bind (ih _) fun k => ?_
      split
      · exact Le.cap h _
      · exact Le.refl _
    · refine Le.bind (ih _) fun k => Le.bind (ih _) fun v => ?_
      split
      · exact Le.refl _
      · split
        · exact Le.cap h _
        · exact Le.refl _

theorem domainUpTo_le {limit env t c} (h : budgetSet ≤ limit) (is : domainOf env t = .ok c) :
    domainUpTo limit env t = .ok c := by
  rw [← domainUpTo_budget] at is
  exact Le.bind (sizeUpTo_le h _ _) (fun _ => Le.refl _) c is

/-- The domain of a binder, for a type `d` of `N` atoms and any limit that `N` is within: what the kernel can evaluate. -/
noncomputable def domain (limit d N : Nat) (env : Env) (t : Ty) : M Core :=
  let other := fun t => match domainOf env t with
    | .ok c => .ok c
    | .error _ => domainUpTo limit env t
  match t with
  | .data i => if Nat.beq i d then .ok (.lit (.list (atoms N))) else other t
  | t => other t

theorem domain_eq {limit d env x} {ls : List String} (is : nth env.decls d = some (x, .atoms ls))
    (today : budgetSet ≤ limit) (small : ls.length ≤ limit) :
    domainUpTo limit env = domain limit d ls.length env := by
  funext t
  have other : ∀ t, domainUpTo limit env t = (match domainOf env t with
      | .ok c => .ok c
      | .error _ => domainUpTo limit env t) := fun t => by
    split
    · exact domainUpTo_le today (by assumption)
    · rfl
  unfold domain
  split
  · split
    · rename_i i e
      cases Nat.eq_of_beq_eq_true e
      exact domainUpTo_atoms is small
    · exact other _
  · exact other _

/-! ## Compiling asks for a domain only in its own environment -/

section
variable {dom dom' : Env → Ty → M Core} {env : Env}

theorem bindersOf_domain (h : dom env = dom' env) (r s a ls bs) :
    Wide.Rec.bindersOf dom r env s a ls bs = Wide.Rec.bindersOf dom' r env s a ls bs := by
  have : Wide.Rec.bindersOf._f dom r env s a = Wide.Rec.bindersOf._f dom' r env s a := by
    delta Wide.Rec.bindersOf._f
    simp only [h]
  delta Wide.Rec.bindersOf
  rw [this]

theorem expr_domain (h : dom env = dom' env) (r) : Wide.Rec.expr dom r env = Wide.Rec.expr dom' r env := by
  delta Wide.Rec.expr Wide.Rec.binders
  simp only [bindersOf_domain h]

theorem action_domain (h : dom env = dom' env) (r) : Wide.Rec.action dom r env = Wide.Rec.action dom' r env := by
  delta Wide.Rec.action
  simp only [bindersOf_domain h]

theorem elaborator_domain (h : dom env = dom' env) : ∀ n, Wide.elaborator dom n env = Wide.elaborator dom' n env
  | 0 => rfl
  | n + 1 => by
    change (⟨Wide.Rec.expr dom (Wide.elaborator dom n env) env, Wide.Rec.action dom (Wide.elaborator dom n env) env⟩ : Rec) =
      ⟨Wide.Rec.expr dom' (Wide.elaborator dom' n env) env, Wide.Rec.action dom' (Wide.elaborator dom' n env) env⟩
    rw [elaborator_domain h n, expr_domain h, action_domain h]

theorem link_domain (h : ∀ owner, dom { env with owner } = dom' { env with owner }) :
    Wide.link dom env = Wide.link dom' env := by
  have fn : Wide.compileFn dom env = Wide.compileFn dom' env := by
    funext c
    delta Wide.compileFn
    simp only [scopeOf, elaborator_domain (h c.owner)]
  have act : Wide.compileAct dom env = Wide.compileAct dom' env := by
    funext c
    delta Wide.compileAct
    simp only [scopeOf, elaborator_domain (h c.owner)]
  have all : Wide.reached dom env = Wide.reached dom' env := by
    have : Wide.reached._f dom env = Wide.reached._f dom' env := by
      delta Wide.reached._f
      simp only [fn, act]
    delta Wide.reached
    rw [this]
  delta Wide.link
  rw [all]
end

end F0.V11.Family
