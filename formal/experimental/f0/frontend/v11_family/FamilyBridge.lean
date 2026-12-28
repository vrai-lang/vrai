import FamilyLoad

/-!
# From the source to the program over `N` atoms

`read_atoms` is the whole reader on a graph whose type `T` has the atoms `ls`. Each hypothesis is an equation
that the kernel evaluates with `ls` as a variable, or one about the source as it is written. The two facts about the
names of the atoms come from `FamilyStatementV11.fresh`. The last hypothesis but one is the run of `init`.
-/

namespace F0.V11.Family
open Surface
open SourceSem (Gap Res)

/-- The environment before names are checked. -/
def envOf (items : List Item) (gs : List Given) (ds : List (String × Decl)) : Env :=
  initialEnv items gs ds

/-- The constants are evaluated with the names as a variable, so they cannot depend on them. -/
theorem environment_atoms {dom items es ds gs bare env T} {ls : List String}
    (given_ : givens items es = .ok gs)
    (decls : declsOf items es = .ok (relabel T ls ds))
    (apart : unambiguous (envOf items gs ds) = true)
    (names : unreserved (envOf items gs ds) (gs.map (·.name)) = .ok bare)
    (plain : disorderedDecls (reenv T ls bare) = [])
    (consts : Wide.constants dom gs.length (reenv T ls bare) gs = .ok (reenv T ls env))
    (distinct_ : distinct ls = true) (free : ∀ x ∈ ls, builtinNames.contains x = false) :
    Wide.environment dom items es = .ok (gs, reenv T ls env) := by
  have a := unambiguous_relabel (T := T) apart distinct_
  have b := unreserved_relabel (T := T) names free
  have pre : ∀ {α β} (a : α) (f : α → Load β), (Load.ok a >>= f) = f a := fun _ _ => rfl
  have e1 : Load.of (givens items es) = .ok gs := by rw [given_]; rfl
  have e2 : Load.of (declsOf items es) = .ok (relabel T ls ds) := by rw [decls]; rfl
  have e3 : Load.of (unreserved (reenv T ls (envOf items gs ds)) (gs.map (·.name))) = .ok (reenv T ls bare) := by rw [b]; rfl
  delta Wide.environment
  simp only [e1, e2, pre]
  change (if !unambiguous (reenv T ls (envOf items gs ds)) then _ else
    Load.of (unreserved (reenv T ls (envOf items gs ds)) (gs.map (·.name))) >>= _) = _
  rw [a, e3]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, pre, plain, consts]
  rfl

theorem blank {ls : List String} : ((ls.map fun _ => ([] : List (String × Ty))).map (·.map (·.2))) =
    List.replicate ls.length [] := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons, ih, List.length_cons, List.replicate_succ, List.map_nil]

/-- The compiled identity comprehension over the varying domain. -/
def populated (n : Nat) : Core :=
  .op .not [.op .isEmpty [.op .toSet [.collect (.lit (.list (atoms n))) (.list [.var 0])]]]

private theorem unary {p k o e v} (h : eval p k [] e = .ok v) :
    eval p (k + 1) [] (.op o [e]) = apply o [v] := by
  change (evals (eval p k []) [e]).bind _ = _
  rw [evals, h]
  rfl

theorem populated_true {p : Prog} {f} {ls : List Ident} (names : ls.isEmpty = false)
    (body : nth p.funcs f = some (populated ls.length)) :
    eval p budget [] (.call f []) = .ok (.bool true) := by
  have collect : ∀ xs, gather (fun v => eval p (budget - 5) [v] (.list [.var 0])) xs = .ok xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons v vs ih =>
      rw [gather, show eval p (budget - 5) [v] (.list [.var 0]) = .ok (.list [v]) from rfl, ih]
      rfl
  have gathered : eval p (budget - 4) [] (.collect (.lit (.list (atoms ls.length))) (.list [.var 0])) =
      .ok (.list (atoms ls.length)) := by
    change (gather (fun v => eval p (budget - 5) [v] (.list [.var 0])) (atoms ls.length)).bind _ = _
    rw [collect]
    rfl
  have built : eval p (budget - 3) [] (.op .toSet [.collect (.lit (.list (atoms ls.length))) (.list [.var 0])]) =
      .ok (.list (toSet (atoms ls.length))) := unary (o := .toSet) gathered
  have nonempty : (toSet (atoms ls.length)).isEmpty = false := by
    generalize h : atoms ls.length = xs
    cases xs with
    | nil =>
      have len := congrArg List.length h
      simp [atoms] at len
      simp [len] at names
    | cons v vs =>
      rw [toSet]
      cases toSet vs with
      | nil => rfl
      | cons w ws => unfold insert; split <;> rfl
  have empty := unary (o := .isEmpty) built
  change _ = Res.ok (V.bool (toSet (atoms ls.length)).isEmpty) at empty
  rw [nonempty] at empty
  change evCall p (interp p (budget - 1)).ev [] f [] = _
  simp only [evCall, body]
  exact unary (o := .not) empty

theorem checked_nil (p i) : assumptions p i [] = .ok () := rfl

theorem checked_cons {p i f fs} (first : eval p budget [] (.call f []) = .ok (.bool true))
    (rest : assumptions p (i + 1) fs = .ok ()) : assumptions p i (f :: fs) = .ok () := by
  rw [assumptions, first]
  exact rest

theorem read_atoms {g m plan fs x all model ds gs bare env T d ls N R row defs p init more asms vs ks}
    (named : (let paths := g.files.map (·.path)
      paths.contains g.entry && distinct paths && g.models.contains m && distinct g.models) = true)
    (planned : prepare g m = .ok (plan, fs))
    (unit : SourceSem.entryItems plan.view.graph = .ok (x, all))
    (sorted : orderedFiles plan.source = .ok ())
    (items : SourceSem.itemsRead (all.filter (!isTest ·)) = .ok ())
    (selected : SourceSem.selectModel m (all.filter (!isTest ·)) = .ok model)
    (entries : SourceSem.entriesRead ((entriesOf model).filter (!isTerminal ·)) = .ok ())
    (given_ : givens (all.filter (!isTest ·)) (entriesOf model) = .ok gs)
    (decls : declsOf (all.filter (!isTest ·)) (entriesOf model) = .ok (relabel T ls ds))
    (apart : unambiguous (envOf (all.filter (!isTest ·)) gs ds) = true)
    (names : unreserved (envOf (all.filter (!isTest ·)) gs ds) (gs.map (·.name)) = .ok bare)
    (plain : disorderedDecls (reenv T ls bare) = [])
    (consts : constants gs.length (reenv T ls bare) gs = .ok (reenv T ls env))
    (bounded : constBounds (setRow (List.replicate N []) defs d) gs env.consts = .ok ())
    (place : nth (reenv T ls env).decls d = some (T, .atoms ls))
    (rowsOld : rows env = .ok R)
    (rowsNow : rows (reenv T ls env) = .ok (setRow ((ls.map fun _ => ([] : List (String × Ty))).map (·.map (·.2))) R d))
    (rowOld : nth R d = some row) (rowBlank : row.all (·.isEmpty) = true)
    (defs_ : defsOf env = .ok defs) (defsBlank : nth defs d = some row)
    (distinct_ : distinct ls = true) (free : ∀ x ∈ ls, builtinNames.contains x = false)
    (count : ls.length = N)
    (compiled : assemble (Wide.linkModel (domain d N) (reenv T ls env))
      (fun d => (erase defs depth (.data d), holdsRange defs typeDepth [] (.data d))) plan
      (fs.map fun f => (f.kind, f.name)) (entriesOf model) (reenv T ls env)
      (setRow (List.replicate N []) defs d) = .ok (p, init, more, asms))
    (checked : assumptions p.prog 0 asms = .ok ())
    (start : run p.prog budget [] (.call init []) = .done vs false) (some_ : vs.isEmpty = false)
    (attached : attach fs more = some ks) :
    readC g m = .ok ⟨{ p with starts := compact vs }, ks⟩ := by
  subst count
  have none : ∀ r ∈ List.replicate ls.length ([] : List Ty), r = [] := fun r hr => (List.mem_replicate.mp hr).2
  have table := defsOf_atoms rowsOld (blank ▸ rowsNow) rowOld rowBlank defs_
  have alike := alike_setRow none defsBlank rowBlank
  have linked : Wide.linkModel domainOf (reenv T ls env) = Wide.linkModel (domain d ls.length) (reenv T ls env) :=
    linkModel_domain fun owner aliases funcs acts => domain_eq (env := { reenv T ls env with owner, aliases, funcs, acts }) place
  have parts := load_parts (dom := domainOf) (extra := fs.map fun f => (f.kind, f.name)) unit sorted items selected entries
    (environment_atoms given_ decls apart names plain (Wide.constants.same ▸ consts) distinct_ free) table bounded
  have shape : (fun e => (erase (setRow (List.replicate ls.length []) defs d) depth (.data e),
      holdsRange (setRow (List.replicate ls.length []) defs d) typeDepth [] (.data e))) =
      fun e => (erase defs depth (.data e), holdsRange defs typeDepth [] (.data e)) := by
    funext e
    rw [erase_alike alike, holdsRange_alike alike]
  rw [linked, shape, compiled] at parts
  change _ = (assumptions p.prog 0 asms >>= fun _ => launch p init more) at parts
  rw [checked] at parts
  have launched : launch p init more = .ok ({ p with starts := compact vs }, more) := by
    unfold launch
    rw [start]
    cases vs with
    | nil => cases some_
    | cons => rfl
  have loaded := parts.trans launched
  rw [Wide.readC.same]
  delta Wide.readC
  dsimp only at named ⊢
  rw [named, planned]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, loaded, attached]

end F0.V11.Family
