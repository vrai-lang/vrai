import B1SetupProduction

namespace B1.V1.Assembly
open Surface F0029 Receiver

abbrev Write := Ident × Option Expr

structure Literal where
  id : Ident
  path : Span
  fs : List Write
  spread : Option Expr
  span : Span

def Literal.expr (r : Literal) : Expr :=
  .mk (.struct ⟨[r.id],r.path⟩ [] r.fs r.spread) r.span

def key (w : Write) := w.1.text
def find (fs : List Write) (k : String) := fs.find? (fun w => w.1.text == k)

-- This is the single written occurrence inside Lex.writes.
private def occurrence (n : Nat) (env : Lex.Env) (init : Bool) (w : Write) :
    Option (List Lex.Use) := do
  let (id,rhs) := w
  let f ← Lex.lookup env.fields id.text
  let v ← match rhs with
    | none => do guard (!init); Lex.read .lexical env.vars id
    | some r => do
      guard (!init || (r matches .mk (.bool _) _) || (Lex.number r).isSome)
      Lex.resolve n env false r
  guard (v.kind == f.kind)
  return Lex.Use.mk .field id.span f :: v.uses

private def cost (t : Table) (m : Nat) (flat : Bool) : Write → Option Size
  | (_,none) => some (node [leaf])
  | (_,some e) => do return node [← measure t m false flat e]

variable {env : Lex.Env} {init flat : Bool} {t : Table} {n m : Nat}
  {r : Literal} {v : Lex.Value} {q : Size}

def Spread (env : Lex.Env) (init : Bool) (r : Literal) : Prop :=
  match r.spread with
  | none => r.fs.length = env.fields.length
  | some e => init = false ∧ env.receiver = true ∧ ∃ sp, e = .mk .selfValue sp

def Checked (n : Nat) (env : Lex.Env) (init : Bool) (t : Table) (m : Nat)
    (flat : Bool) (q : Size) (w : Write) : Prop :=
  ∃ b, Lex.lookup env.fields (key w) = some b ∧
    match w.2 with
    | none => init = false ∧ ∃ a, Lex.lookup env.vars (key w) = some a ∧ a.kind = b.kind
    | some e => ∃ v sz, Lex.resolve n env false e = some v ∧ v.kind = b.kind ∧
        measure t m false flat e = some sz ∧ sz.height < q.height ∧ sz.expanded < q.expanded ∧
        (init = true → (e matches .mk (.bool _) _) || (Lex.number e).isSome)

structure Syntax (n : Nat) (env : Lex.Env) (init : Bool) (t : Table) (m : Nat)
    (flat : Bool) (q : Size) (r : Literal) : Prop where
  owner : (r.id.text == env.record || r.id.text == "Self") = true
  unique : ((r.fs.map key).eraseDups.length == (r.fs.map key).length) = true
  spread : Spread env init r
  children : ∀ w ∈ r.fs, Checked n env init t m flat q w
  positive : 0 < q.expanded

private theorem mapped {f : α → Option β} {xs ys} (h : List.mapM f xs = some ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨a,ok,rest,hit,rfl⟩ := h
    intro y m
    rcases List.mem_cons.mp m with rfl | mem
    · exact ⟨_,by simp,ok⟩
    obtain ⟨b,mb,hb⟩ := ih hit y mem
    exact ⟨b,List.mem_cons_of_mem _ mb,hb⟩

private theorem below {z : Size} {zs : List Size} (h : z ∈ zs) (f : Size → Nat) :
    f z ≤ maxOf zs f := by
  induction zs with
  | nil => contradiction
  | cons a zs ih =>
    change f z ≤ max (f a) (maxOf zs f)
    rcases List.mem_cons.mp h with rfl | later
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih later) (Nat.le_max_right ..)

private theorem parts {w uses z zs} (read : occurrence n env init w = some uses)
    (measured : cost t m flat w = some z) (mem : z ∈ zs) :
    Checked n env init t m flat (node zs true) w := by
  rcases w with ⟨id,_|e⟩ <;>
    simp only [occurrence,Lex.read,bind,Option.bind_eq_some_iff,guard_ok,
      Option.pure_def,Option.some.injEq] at read
  · obtain ⟨b,hb,_,hi,_,⟨a,ha,rfl⟩,_,kind,_⟩ := read
    unfold Checked
    dsimp only
    exact ⟨b,hb,by simpa using hi,a,ha,eq_of_beq kind⟩
  · obtain ⟨b,hb,_,hi,v,hv,_,kind,_⟩ := read
    simp only [cost,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at measured
    obtain ⟨sz,hm,rfl⟩ := measured
    have h := below mem Size.height
    have k := below mem Size.expanded
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at h k
    unfold Checked
    dsimp only
    refine ⟨b,hb,v,sz,hv,eq_of_beq kind,hm,?_,?_,?_⟩
    · simp only [node,maxOf]; omega
    · simp only [node,maxOf]; omega
    · intro eq; simpa [eq] using hi

theorem shape {e} (read : Lex.writes (Lex.resolve n) env init e = some v) :
    ∃ r : Literal, e = r.expr := by
  unfold Lex.writes at read
  split at read <;> try contradiction
  exact ⟨⟨_,_,_,_,_⟩,rfl⟩

theorem derive (read : Lex.writes (Lex.resolve n) env init r.expr = some v)
    (measured : measure t (m+1) true flat r.expr = some q) :
    Syntax n env init t m flat q r := by
  rw [Literal.expr,measure] at measured
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at measured
  obtain ⟨zs,meas,rfl⟩ := measured
  change r.fs.mapM (cost t m flat) = some zs at meas
  simp only [Literal.expr,Lex.writes,bind,Option.bind_eq_some_iff,guard_ok] at read
  obtain ⟨_,owner,_,nd,read⟩ := read
  have both : Spread env init r ∧ ∃ gs, r.fs.mapM (occurrence n env init) = some gs := by
    unfold Spread
    split at read <;> try contradiction
    all_goals simp only [Option.bind_eq_some_iff,guard_ok] at read
    · next sp eq =>
        obtain ⟨_,guarded,gs,run,_⟩ := read
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at guarded
        rw [eq]
        exact ⟨⟨guarded.1,guarded.2,sp,rfl⟩,gs,run⟩
    · next eq =>
        obtain ⟨_,len,gs,run,_⟩ := read
        rw [eq]
        exact ⟨by simpa using len,gs,run⟩
  obtain ⟨spread,gs,run⟩ := both
  refine ⟨owner,nd,spread,?_,by simp [node]; omega⟩
  intro w mem
  obtain ⟨a,_,lex⟩ := mapped run w mem
  obtain ⟨z,mz,hit⟩ := mapped meas w mem
  exact parts lex hit (List.mem_append_left _ mz)

end B1.V1.Assembly
