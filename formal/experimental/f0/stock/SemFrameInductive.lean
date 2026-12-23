import SemSystem

/- A proof-only view. No B0 module imports this reader. -/
namespace InductiveFrame
open Surface SourceSem

inductive Reason where
  | frame (gap : Gap)
  | repeatedKey | malformed | owner | method | signature | repeatedMethod | unsupported
  deriving DecidableEq

structure Error where
  reason : Reason
  site : Span

structure Reference where
  site : Span
  fn : FnItem

structure Metadata where
  index : Nat
  site : Span
  refs : List Reference

structure Entry where
  index : Nat
  site : Span
  value : Expr

-- Selection failures go to the existing loader, which retains its exact gap.
def selected (g : Graph) (m : String) : Option ModelItem := do
  let .ok (_,items) := entryItems g | none
  let .ok model := selectModel m items | none
  return model

def entries (g : Graph) (m : String) : List Entry :=
  match selected g m with
  | none => []
  | some model => model.entries.zipIdx.filterMap fun
    | (.set k e s,i) => if k.text == "inductive" then some ⟨i,s,e⟩ else none
    | _ => none

-- selectModel has established a single occurrence in a single file.
def erase (g : Graph) (m : String) (i : Nat) : Graph :=
  { g with files := g.files.map fun f =>
    { f with ast := { items := f.ast.items.map fun
      | .model x => .model (if x.name.text == m then
          { x with entries := x.entries.eraseIdx i } else x)
      | x => x } } }

def operational (g : Graph) (m : String) : Option Metadata → Graph
  | none => g
  | some a => erase g m a.index

private def field (name : String) : Expr → Bool
  | .mk (.field (.mk .selfValue _) f) _ => f.text == name
  | _ => false

-- Only pure field arithmetic, literals and integer constants. No calls.
private def scalar (fr : Frame) : Expr → Bool
  | .mk (.int n) _ => inRange n
  | .mk (.path ⟨[k],_⟩) _ =>
    match fr.constTys.filter (·.1 == k.text) with
    | [(_,t)] => typeName? t == some "Int"
    | _ => false
  | _ => false

private def supported (fr : Frame) (fn : FnItem) : Bool :=
  match fn.body with
  | .mk [] (.mk (.binary .eq (.mk (.binary .add a b) _) rhs) _) _ =>
    field "free" a && field "held" b && scalar fr rhs
  | .mk [] (.mk (.binary .and (.mk (.binary .ge a x) _)
      (.mk (.binary .ge b y) _)) _) _ =>
    field "free" a && field "held" b && scalar fr x && scalar fr y
  | _ => false

private def resolve (items : List Item) (fr : Frame) (e : Expr) : Except Error Reference := do
  let site := exprSpan e
  let some (o,n) := pair e | throw ⟨.malformed,site⟩
  unless o.text == fr.state.name.text do throw ⟨.owner,site⟩
  let [_] := items.filter (fun
    | .struct s => s.name.text == o.text
    | .type t => t.name.text == o.text
    | _ => false)
    | throw ⟨.owner,site⟩
  let [f,h] := fr.state.fields | throw ⟨.unsupported,site⟩
  unless f.name.text == "free" && h.name.text == "held" &&
      typeName? f.ty == some "Int" && typeName? h.ty == some "Int" do
    throw ⟨.unsupported,site⟩
  let [(impl,fn)] := items.flatMap (fun
    | .impl i => if i.ty.text == o.text && i.traitPath.isNone then
        (i.items.filter (·.name.text == n.text)).map (i,·) else []
    | _ => []) | throw ⟨.method,site⟩
  unless impl.typeParams.isEmpty && impl.tyArgs.isEmpty && fn.kind == .fn &&
      !fn.isSpec && fn.typeParams.isEmpty && fn.params.isEmpty &&
      fn.selfParam.any (·.mode == .move) && typeName? fn.ret == some "Bool" do
    throw ⟨.signature,site⟩
  unless supported fr fn do throw ⟨.unsupported,site⟩
  return ⟨site,fn⟩

private def validate (g : Graph) (m : String) (i : Nat) (site : Span) (e : Expr) :
    Except Error (List Reference) := do
  let .mk (.seq (x :: xs)) _ := e | throw ⟨.malformed,site⟩
  let .ok (_,items) := entryItems g | throw ⟨.unsupported,site⟩
  let fr ← match readFrame (erase g m i) m with
    | .ok fr => pure fr
    | .gap gap => throw ⟨.frame gap,site⟩
    | .fault => throw ⟨.frame (.frame "frame"),site⟩
  let mut refs : List Reference := []
  for term in x :: xs do
    let r ← resolve items fr term
    if refs.any (·.fn.name.text == r.fn.name.text) then throw ⟨.repeatedMethod,r.site⟩
    refs := r :: refs
  return refs.reverse

def read (g : Graph) (m : String) : Except Error (Option Metadata) :=
  match entries g m with
  | [] => .ok none
  | [k] => match validate g m k.index k.site k.value with
    | .ok refs => .ok (some ⟨k.index,k.site,refs⟩)
    | .error e => .error e
  | _ :: k :: _ => .error ⟨.repeatedKey,k.site⟩

theorem single_deletion {g m a} (h : read g m = .ok (some a)) :
    ∃ k, entries g m = [k] ∧ a.index = k.index ∧ a.site = k.site ∧
      operational g m (some a) = erase g m k.index := by
  unfold read at h
  split at h
  · cases h
  · rename_i k eq
    split at h
    · cases h
      exact ⟨k,eq,rfl,rfl,rfl⟩
    · contradiction
  · contradiction

-- The stored offset really points to that source setting, not another key.
theorem source_site {g m a} (h : read g m = .ok (some a)) :
    ∃ (model : ModelItem) (key : Ident) (e : Expr), selected g m = some model ∧ key.text = "inductive" ∧
      model.entries[a.index]? = some (.set key e a.site) ∧
      model.entries.eraseIdx a.index =
        model.entries.take a.index ++ model.entries.drop (a.index + 1) := by
  obtain ⟨k,eq,idx,site,_⟩ := single_deletion h
  have mem : k ∈ entries g m := by rw [eq]; exact List.mem_singleton.mpr rfl
  unfold entries at mem
  split at mem
  · contradiction
  rename_i model sel
  obtain ⟨⟨x,i⟩,hx,hk⟩ := List.mem_filterMap.mp mem
  obtain ⟨_,lt,val⟩ := List.mem_zipIdx hx
  simp only [Nat.zero_add, Nat.sub_zero] at lt val
  cases x <;> simp only at hk <;> try contradiction
  rename_i key e s
  split at hk
  · rename_i name
    cases hk
    refine ⟨model,key,e,sel,eq_of_beq name,?_,List.eraseIdx_eq_take_drop_succ _ _⟩
    rw [idx,site,List.getElem?_eq_getElem lt]
    exact congrArg some val.symm
  · contradiction

def loadView (g : Graph) (m : String) : Except Error Loaded :=
  match read g m with
  | .ok a => .ok (load (operational g m a) m)
  | .error ⟨.frame gap,_⟩ => .ok (.gap gap)
  | .error err => .error err

def ViewSafe (g : Graph) (m : String) : Prop :=
  ∃ a, read g m = .ok a ∧ Safe (operational g m a) m

theorem unchanged {g m} (h : entries g m = []) :
    read g m = .ok none ∧ operational g m none = g ∧ loadView g m = .ok (load g m) ∧
    (ViewSafe g m ↔ Safe g m) := by
  have eq : read g m = .ok none := by simp [read,h]
  refine ⟨eq,rfl,by rw [loadView,eq]; rfl,?_⟩
  simp [ViewSafe,eq,operational]

-- Every model accepted by the old entry check takes the identity path,
-- even when a later assumption, initialization or evaluation fails.
theorem admitted {g m model} (sel : selected g m = some model)
    (ok : entriesRead model.entries = .ok ()) :
    loadView g m = .ok (load g m) ∧ (ViewSafe g m ↔ Safe g m) := by
  suffices h : entries g m = [] from (unchanged h).2.2
  rw [entries,sel]
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨entry,i⟩ mem
  obtain ⟨_,_,val⟩ := List.mem_zipIdx mem
  have inside : entry ∈ model.entries := by rw [val]; apply List.getElem_mem
  cases entry <;> try rfl
  rename_i k e s
  by_cases same : k.text = "inductive"
  · unfold entriesRead at ok
    dsimp only at ok
    split at ok
    · contradiction
    · rename_i found
      have impossible := List.find?_eq_none.mp found _ inside
      simp only [same] at impossible
      exact False.elim (impossible (by decide))
  · simp [same]

end InductiveFrame
