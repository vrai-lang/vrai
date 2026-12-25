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
def envOf (items : List Item) (ds : List (String × Decl)) : Env :=
  { decls := ds, aliases := aliasesOf items, waiting := [], funcs := callablesOf false items
    acts := callablesOf true items }

theorem environment_atoms {dom items es ds env T} {ls : List String}
    (none : givens items es = .ok [])
    (decls : declsOf items es = .ok (relabel T ls ds))
    (apart : unambiguous (envOf items ds) = true)
    (names : unreserved (envOf items ds) [] = .ok env)
    (plain : disorderedDecls (reenv T ls env) = [])
    (distinct_ : distinct ls = true) (free : ∀ x ∈ ls, builtinNames.contains x = false) :
    Wide.environment dom items es = .ok ([], reenv T ls env) := by
  have a := unambiguous_relabel (T := T) apart distinct_
  have b := unreserved_relabel (T := T) names free
  have pre : ∀ {α β} (a : α) (f : α → Load β), (Load.ok a >>= f) = f a := fun _ _ => rfl
  have e1 : Load.of (givens items es) = .ok [] := by rw [none]; rfl
  have e2 : Load.of (declsOf items es) = .ok (relabel T ls ds) := by rw [decls]; rfl
  have e3 : Load.of (unreserved (reenv T ls (envOf items ds)) []) = .ok (reenv T ls env) := by rw [b]; rfl
  delta Wide.environment
  simp only [e1, e2, pre, List.map_nil]
  change (if !unambiguous (reenv T ls (envOf items ds)) then _ else
    Load.of (unreserved (reenv T ls (envOf items ds)) []) >>= _) = _
  rw [a, e3]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, pre, plain]
  rfl

theorem blank {ls : List String} : ((ls.map fun _ => ([] : List (String × Ty))).map (·.map (·.2))) =
    List.replicate ls.length [] := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons, ih, List.length_cons, List.replicate_succ, List.map_nil]

theorem read_atoms {limit g m plan fs x all model ds env T d ls N R row defs p init more vs ks}
    (named : (let paths := g.files.map (·.path)
      paths.contains g.entry && distinct paths && g.models.contains m && distinct g.models) = true)
    (planned : prepare g m = .ok (plan, fs))
    (unit : SourceSem.entryItems plan.view.graph = .ok (x, all))
    (items : SourceSem.itemsRead (all.filter (!isTest ·)) = .ok ())
    (selected : SourceSem.selectModel m (all.filter (!isTest ·)) = .ok model)
    (entries : SourceSem.entriesRead ((entriesOf model).filter (!isTerminal ·)) = .ok ())
    (noConsts : givens (all.filter (!isTest ·)) (entriesOf model) = .ok [])
    (decls : declsOf (all.filter (!isTest ·)) (entriesOf model) = .ok (relabel T ls ds))
    (apart : unambiguous (envOf (all.filter (!isTest ·)) ds) = true)
    (names : unreserved (envOf (all.filter (!isTest ·)) ds) [] = .ok env)
    (unbound : env.consts = [])
    (plain : disorderedDecls (reenv T ls env) = [])
    (place : nth (reenv T ls env).decls d = some (T, .atoms ls))
    (rowsOld : rows env = .ok R)
    (rowsNow : rows (reenv T ls env) = .ok (setRow ((ls.map fun _ => ([] : List (String × Ty))).map (·.map (·.2))) R d))
    (rowOld : nth R d = some row) (rowBlank : row.all (·.isEmpty) = true)
    (defs_ : defsOf env = .ok defs) (defsBlank : nth defs d = some row)
    (distinct_ : distinct ls = true) (free : ∀ x ∈ ls, builtinNames.contains x = false)
    (count : ls.length = N) (today : budgetSet ≤ limit) (small : N ≤ limit)
    (compiled : front (Wide.link (domain limit d N) (reenv T ls env))
      (fun d => (erase defs depth (.data d), holdsRange defs 64 [] (.data d))) plan
      (fs.map fun f => (f.kind, f.name)) (entriesOf model) (reenv T ls env)
      (setRow (List.replicate N []) defs d) = .ok (p, init, more))
    (start : run p.prog budget [] (.call init []) = .done vs false) (some_ : vs.isEmpty = false)
    (attached : attach fs more = some ks) :
    readUpTo limit g m = .ok ⟨{ p with starts := compact vs }, ks⟩ := by
  subst count
  have none : ∀ r ∈ List.replicate ls.length ([] : List Ty), r = [] := fun r hr => (List.mem_replicate.mp hr).2
  have table := defsOf_atoms rowsOld (blank ▸ rowsNow) rowOld rowBlank defs_
  have alike := alike_setRow none defsBlank rowBlank
  have linked : Wide.link (domainUpTo limit) (reenv T ls env) = Wide.link (domain limit d ls.length) (reenv T ls env) :=
    link_domain fun owner => domain_eq (env := { reenv T ls env with owner }) place today small
  have parts := load_parts (dom := domainUpTo limit) (extra := fs.map fun f => (f.kind, f.name)) unit items selected entries
    (environment_atoms noConsts decls apart names plain distinct_ free) table (by
      change constBounds _ [] env.consts = _
      rw [unbound]; rfl)
  have shape : (fun e => (erase (setRow (List.replicate ls.length []) defs d) depth (.data e),
      holdsRange (setRow (List.replicate ls.length []) defs d) 64 [] (.data e))) =
      fun e => (erase defs depth (.data e), holdsRange defs 64 [] (.data e)) := by
    funext e
    rw [erase_alike alike, holdsRange_alike alike]
  rw [linked, shape, compiled] at parts
  have launched : launch p init more = .ok ({ p with starts := compact vs }, more) := by
    unfold launch
    rw [start]
    cases vs with
    | nil => cases some_
    | cons => rfl
  have loaded := parts.trans launched
  delta readUpTo Wide.readC
  dsimp only at named ⊢
  rw [named, planned]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, loaded, attached]

end F0.V11.Family
