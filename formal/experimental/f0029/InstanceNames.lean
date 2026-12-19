import FamilyAllocate

/- A reflected name table for the first production declaration pass.
Keep the actual maps in the output. Only lookup uses a list, including
the unit in which an alias target must be interpreted. -/
namespace F0029.Instance.Names
open _root_.Surface _root_.Surface.Check
open Family.Decl (Atoms pushAtom atom_loop)
set_option maxHeartbeats 1200000

abbrev Pending := Family.Decl.Given
abbrev Step := Item → Pending → Check.M (ForInStep Pending)

structure Book where
  types : Array Check.TypeDef := #[]
  origins : Array Nat := #[]
  atoms : Atoms := {}
  names : Std.HashMap String TypeName := {}
  entries : List (String × TypeName) := []

def Book.view (b : Book) (s : St) : St :=
  {s with types := b.types, typeUnits := b.origins, atoms := b.atoms, names := b.names}

def Book.Exact (b : Book) := ∀ key, b.names.get? key = b.entries.lookup key

def key (s : St) (x : Ident) := s.units[s.cur]!.pre ++ x.text

def free (s : St) (x : Ident) (b : Book) : Bool :=
  !builtinTypes.contains x.text && !(b.entries.lookup (key s x)).isSome

def put (s : St) (x : Ident) (t : TypeName) (b : Book) : Book :=
  {b with names := b.names.insert (key s x) t, entries := (key s x,t) :: b.entries}

def allocate (s : St) (x : Ident) (k : DefKind) (b : Book) : Book :=
  {put s x (.def_ b.types.size) b with
    types := b.types.push ⟨key s x,k⟩, origins := b.origins.push s.cur}

def labels (s : St) (x : Ident) (xs : List Ident) (b : Book) : Book :=
  {allocate s x (.atoms (xs.map Ident.text)) b with
    atoms := (xs.zip (List.range xs.length)).foldl (pushAtom b.types.size) b.atoms}

theorem fresh {s x b} (a : Book.Exact b) (valid : free s x b = true) :
    builtinTypes.contains x.text = false ∧ b.names.contains (key s x) = false := by
  simp only [free,Bool.and_eq_true,Bool.not_eq_true'] at valid
  rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?,a]
  exact valid

theorem put_exact {b} (h : Book.Exact b) (s x t) : Book.Exact (put s x t b) := by
  intro y
  simp only [put,Std.HashMap.get?_insert,List.lookup,h y]
  rw [BEq.comm]
  cases y == key s x <;> rfl

theorem pure_bind' {α β : Type} {x : α} {k : α → Except Diag β} :
    (pure x >>= k) = k x := rfl

theorem alias {s x b} (a : Book.Exact b) (valid : free s x b = true)
    (te : TypeExpr) (u : Nat) (g : Pending) :
    (do declareTypeName x (.alias te u)
        pure (.yield g) : Check.M (ForInStep Pending)).run (b.view s) =
      .ok (.yield g,(put s x (.alias te u) b).view s) ∧
    Book.Exact (put s x (.alias te u) b) := by
  obtain ⟨builtin,absent⟩ := fresh a valid
  refine ⟨?_,put_exact a _ _ _⟩
  simp only [key] at absent
  simp only [Book.view,q,Check.unit,declareTypeName,builtin,Bool.false_eq_true,↓reduceIte,
    StateT.run_bind,StateT.run_get,StateT.run_modify,StateT.run_pure,absent,pure_bind']
  rfl

theorem ordinary {s x b} (a : Book.Exact b) (valid : free s x b = true)
    (kind : DefKind) (g : Pending) :
    (do let id ← pushType ⟨← q x.text,kind⟩
        declareTypeName x (.def_ id)
        pure (.yield g) : Check.M (ForInStep Pending)).run (b.view s) =
      .ok (.yield g,(allocate s x kind b).view s) ∧
    Book.Exact (allocate s x kind b) := by
  obtain ⟨builtin,absent⟩ := fresh a valid
  refine ⟨?_,put_exact a s x (.def_ b.types.size)⟩
  simp only [key] at absent
  simp only [Book.view,q,Check.unit,pushType,declareTypeName,builtin,Bool.false_eq_true,
    ↓reduceIte,StateT.run_bind,StateT.run_get,StateT.run_modify,StateT.run_pure,absent,pure_bind']
  rfl

def supplied (x : Ident) : List _root_.Surface.Given → Option TypeExpr
  | [] => none
  | .type n te _ :: gs => if n.text == x.text then some te else supplied x gs
  | _ :: gs => supplied x gs

def fromParent (s : St) (x : Ident) : Option (TypeExpr × Nat) := do
  let (u,parent) ← s.units[s.cur]!.used
  return (← supplied x u.givens,parent)

theorem parent {s x te u} (b : Book) (h : fromParent s x = some (te,u)) :
    (givenType x).run (b.view s) = .ok ((te,u),b.view s) := by
  unfold fromParent at h
  obtain ⟨⟨use,parent⟩,used,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨target,found,eq⟩ := Option.bind_eq_some_iff.mp rest
  injection eq with eq'
  cases eq'
  simp only [givenType,Check.unit,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind',Book.view,used]
  generalize use.givens = gs at *
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    rw [List.forIn_cons]
    cases g with
    | type n t sp =>
      simp only [supplied] at found
      split at found
      · rename_i yes
        cases found
        simp only [yes,↓reduceIte]
        rfl
      · rename_i no
        simp only [no]
        exact ih found
    | const => exact ih found

end F0029.Instance.Names
