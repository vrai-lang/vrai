import InstanceScheduleTypes

/- Expand atom labels in declaration order. Resolving an atom in a
supplied model constant must select the expected nominal domain, even
when several domains use the same spelling. -/
namespace F0029.Instance.Schedule
open _root_.Surface _root_.Surface.Check Family.Decl
set_option maxHeartbeats 1800000
set_option Elab.async false

abbrev Group := Nat × List Ident

def groups (b : Names.Book) (ds : List Frame.Domain) : List Group :=
  ds.map fun d => ((b.index d.name.text).getD 0,d.labels)

def add (m : Atoms) (g : Group) :=
  (g.2.zip (List.range g.2.length)).foldl (pushAtom g.1) m

def append (x : String) (id : Nat) (prior : List (Nat × Nat)) (p : Ident × Nat) :=
  if x == p.1.text then prior ++ [(id,p.2)] else prior

def options (x : String) (acc : List (Nat × Nat)) (g : Group) :=
  (g.2.zip (List.range g.2.length)).foldl (append x g.1) acc

private theorem batch (x : String) (id : Nat) (ps : List (Ident × Nat)) (m : Atoms) :
    (ps.foldl (pushAtom id) m).getD x [] = ps.foldl (append x id) (m.getD x []) := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons,ih,List.foldl_cons]
    congr 1
    by_cases eq : x = p.1.text
    · subst x
      simp [pushAtom,append,Std.HashMap.getD_eq_getD_getElem?]
    · simp [pushAtom,append,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_insert,eq,Ne.symm eq]

theorem labels (gs : List Group) (x : String) :
    (gs.foldl add ({} : Atoms)).getD x [] = gs.foldl (options x) [] := by
  suffices ∀ m : Atoms, (gs.foldl add m).getD x [] = gs.foldl (options x) (m.getD x []) by
    simpa using this {}
  intro m
  induction gs generalizing m with
  | nil => rfl
  | cons g gs ih => rw [List.foldl_cons,ih,List.foldl_cons,add,batch]; rfl

theorem frame (ts : Types) (s : St) :
    ts.foldl install s = {s with constTys := (ts.foldl install s).constTys} := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih => exact ih (install s t)

def selected (gs : List Group) (x : String) (id : Nat) :=
  (gs.foldl (options x) []).find? (fun p => p.1 == id)

theorem find {gs : List Group} {x : String} {id i : Nat} {m : Atoms}
    (table : m = gs.foldl add {}) (hit : selected gs x id = some (id,i)) :
    ∃ xs, m.get? x = some xs ∧ xs.find? (fun p => p.1 == id) = some (id,i) := by
  have same : m.getD x [] = gs.foldl (options x) [] := by rw [table,labels]
  unfold selected at hit
  rw [← same,Std.HashMap.getD_eq_getD_getElem?] at hit
  cases h : m[x]? with
  | none => rw [h] at hit; contradiction
  | some xs => rw [h] at hit; exact ⟨xs,h,hit⟩

run_cmd Induction.audit ``find
end F0029.Instance.Schedule
