import V11Constrain
import WideAbstract

/-!
# Reading a graph with an unknown number of atoms

`readC` on a graph whose type `T` has the atoms `ls`, for a variable `ls`. The kernel evaluates the reader on such a
graph wherever the result does not depend on the atoms. It stops at five places that go through the list, and here each has a rule:

- the names are distinct and not reserved (`unambiguous_relabel`, `unreserved_relabel`);
- the table of constructors has an empty row for each atom, which states no bound (`holdsRange_alike`, `erase_alike`);
- the domain of a binder over `T` is the list of all atoms (`domainOf_atoms`), wherever a function is compiled (`link_domain`).

For the last rule the proof needs the reader with that one function replaced by an equal one, inside definitions that call each other. `abstract_constant`
writes `Wide.readC` for this, which is `readC` with `domainOf` as an argument. No statement mentions it, and `Wide.readC.same` says that with
`domainOf` it is `readC`.

The rules are about every environment. No model has a rule of its own.
-/

abstract_constant F0.V11.domainOf in F0.V11.readC as F0.V11.Wide

namespace F0.V11.Family
open Surface
open SourceSem (Gap Res)

/-- The elements of the type that varies. Maps are sorted by `V.cmp`, so the elements must come in its order. -/
class Elems where
  at_ : Nat → V
  order : ∀ i j, V.cmp (at_ i) (at_ j) = ncmp i j

/-- The atoms of a type. This is the instance where nothing else is said. -/
instance atomElems : Elems where
  at_ i := .con i []
  order i j := by
    simp only [V.cmp, cmpAll]
    cases ncmp i j <;> rfl

/-- The element `i`. -/
def atomV [Elems] (i : Nat) : V := Elems.at_ i

/-- The values of a type with `N` elements. -/
def atoms [Elems] (N : Nat) : List V := (List.range N).map atomV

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

private theorem filterMap_relabel {T ls ds} {f : String × Decl → Option String}
    (h : ∀ p, f (relabelOne T ls p) = f p) :
    (relabel T ls ds).filterMap f = ds.filterMap f := by
  simp only [relabel, List.filterMap_map, Function.comp_def, h]

theorem any_relabel {T ls ds} {f : String × Decl → List String} {b : String → Bool}
    (h : ∀ p, (f (relabelOne T ls p)).any b = true → (f p).any b = true) :
    ((relabel T ls ds).flatMap f).any b = true → (ds.flatMap f).any b = true := by
  simp only [relabel, List.flatMap_map, List.any_flatMap, List.any_eq_true (l := ds)]
  exact fun ⟨p, hp, k⟩ => ⟨p, hp, h p k⟩

theorem linkedReserved_relabel {T ls env cs own} :
    linkedReserved (reenv T ls env) cs own = linkedReserved env cs own := by
  have same : constructorsOf (relabel T ls env.decls) = constructorsOf env.decls := by
    simp only [constructorsOf, relabel, List.map_map]
    exact List.map_congr_left fun ⟨_, d⟩ _ => by cases d <;> rfl
  simp only [linkedReserved, reenv, same]

theorem unreserved_relabel {T ls env cs env'} (h : unreserved env cs = .ok env')
    (free : ∀ x ∈ ls, builtinNames.contains x = false) :
    unreserved (reenv T ls env) cs = .ok (reenv T ls env') := by
  have clean : ls.any builtinNames.contains = false := List.any_eq_false.mpr fun x hx => by rw [free x hx]; simp
  unfold unreserved at h ⊢
  simp only [reenv, lookup_relabel, List.any_append, Bind.bind, Except.bind, Pure.pure,
    Except.pure] at h ⊢
  rw [flatMap_relabel (by rintro ⟨x, d⟩; cases d <;> rfl)]
  rw [filterMap_relabel (by rintro ⟨x, d⟩; cases d <;> rfl)]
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
      rcases yes with (yes | ((yes | yes) | yes) | yes) | yes
      rotate_right
      · exact .inr (linkedReserved_relabel.symm.trans yes)
      all_goals refine .inl ?_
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

/-- Atoms have no fields, so each counts as one value. -/
theorem fold_blank {β} {f : Nat → List β → M Nat} (h : ∀ k, f k [] = .ok (k + 1)) : ∀ (ls : List String) k,
    (ls.map fun _ => ([] : List β)).foldlM f k = .ok (k + ls.length)
  | [], _ => rfl
  | l :: ls, k => by
    rw [List.map_cons, List.foldlM_cons, h k]
    change (ls.map fun _ => ([] : List β)).foldlM f (k + 1) = _
    rw [fold_blank h ls (k + 1), List.length_cons]
    congr 1
    omega

/-- The reader lists any number of atoms. -/
theorem domainOf_atoms {env d x} {ls : List String} (is : nth env.decls d = some (x, .atoms ls)) :
    domainOf env (.data d) = .ok (.lit (.list (atoms ls.length))) := by
  have sig : signature env d = .ok (ls.map fun _ => []) := by
    simp only [signature, decl, is]
    rfl
  have sized : ∀ n, size env (n + 1) (.data d) = .ok ls.length := by
    intro n
    simp only [size, sig]
    exact (fold_blank (fun _ => rfl) ls 0).trans (by rw [Nat.zero_add])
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
      rfl
    · rintro ⟨ts, i⟩ hp
      have : ts = [] := by
        have := List.fst_mem_of_mem_zipIdx hp
        obtain ⟨_, _, e⟩ := List.mem_map.mp this
        exact e.symm
      subst this
      rfl
  have s := sized 11999
  have e := listed 11999
  unfold domainOf
  rw [show depth = 11999 + 1 from rfl, s, e]
  rfl

/-- The domain of a binder, for a type `d` of `N` atoms: what the kernel can evaluate. -/
def domain (d N : Nat) (env : Env) (t : Ty) : M Core := match t with
  | .data i => if Nat.beq i d then .ok (.lit (.list (atoms N))) else domainOf env (.data i)
  | t => domainOf env t

theorem domain_eq {d env x} {ls : List String} (is : nth env.decls d = some (x, .atoms ls)) :
    domainOf env = domain d ls.length env := by
  funext t
  unfold domain
  split
  · split
    · rename_i i e
      cases Nat.eq_of_beq_eq_true e
      exact domainOf_atoms is
    · rfl
  · rfl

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

/-! The two proofs that follow keep `scopeOf env c` folded. Otherwise the kernel compares two compilers under different names for one
environment, and unfolds them through all of their fuel. -/

theorem compileFn_domain (h : ∀ owner, dom { env with owner } = dom' { env with owner }) :
    Wide.compileFn dom env = Wide.compileFn dom' env := by
  funext c
  have e := elaborator_domain (env := scopeOf env c) (h c.owner) elabFuel
  delta Wide.compileFn
  dsimp only
  rw [e]

theorem compileAct_domain (h : ∀ owner, dom { env with owner } = dom' { env with owner }) :
    Wide.compileAct dom env = Wide.compileAct dom' env := by
  funext c
  have e := elaborator_domain (env := scopeOf env c) (h c.owner) elabFuel
  delta Wide.compileAct
  dsimp only
  rw [e]

theorem reached_domain (h : ∀ owner, dom { env with owner } = dom' { env with owner }) :
    Wide.reached dom env = Wide.reached dom' env := by
  have : Wide.reached._f dom env = Wide.reached._f dom' env := by
    delta Wide.reached._f
    simp only [compileFn_domain h, compileAct_domain h]
  delta Wide.reached
  rw [this]

theorem link_domain (h : ∀ owner, dom { env with owner } = dom' { env with owner }) :
    Wide.link dom env = Wide.link dom' env := by
  delta Wide.link
  rw [reached_domain h]

/-- `Bounds.held` changes the aliases, the functions and the actions. -/
theorem rest_domain (h : ∀ owner aliases funcs acts,
      dom { env with owner, aliases, funcs, acts } = dom' { env with owner, aliases, funcs, acts }) :
    Wide.Bounds.rest dom env = Wide.Bounds.rest dom' env := by
  have : Wide.Bounds.callable dom env = Wide.Bounds.callable dom' env := by
    funext c
    have f := compileFn_domain (env := Bounds.held env c.item) fun owner => h owner _ _ _
    have a := compileAct_domain (env := Bounds.held env c.item) fun owner => h owner _ _ _
    delta Wide.Bounds.callable
    dsimp only
    rw [f, a]
  delta Wide.Bounds.rest
  rw [this]

theorem linkModel_domain (h : ∀ owner aliases funcs acts,
      dom { env with owner, aliases, funcs, acts } = dom' { env with owner, aliases, funcs, acts }) :
    Wide.linkModel dom env = Wide.linkModel dom' env := by
  delta Wide.linkModel
  rw [link_domain fun owner => h owner env.aliases env.funcs env.acts, rest_domain h]
end

end F0.V11.Family
