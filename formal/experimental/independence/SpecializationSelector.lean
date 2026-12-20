import SpecializationProduction

/-! A source-side construction of the selector profile. The source supplies a
generic method body, its parameters, and ground arguments. No keys, resolved
names, instantiated signatures, stamps or conversion sites are inputs. This is
a partial construction. The production proof separately checks each prediction,
including that the flattened chain has the expected result at every suffix. -/
namespace Independence.Selector
open Surface Cases Source F0029.Raw.Provider.Controls

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

inductive Arg where
  | bool | nat | int | seqNat | seqInt | setNat | setInt
  deriving DecidableEq

def Arg.raw : Arg → TypeExpr
  | .bool => ty "Bool"
  | .nat => ty "Nat"
  | .int => ty "Int"
  | .seqNat => container "Seq" "Nat"
  | .seqInt => container "Seq" "Int"
  | .setNat => container "Set" "Nat"
  | .setInt => container "Set" "Int"

def Arg.text : Arg → String
  | .bool => "Bool"
  | .nat => "Nat"
  | .int => "Int"
  | .seqNat => "Seq<Nat>"
  | .seqInt => "Seq<Int>"
  | .setNat => "Set<Nat>"
  | .setInt => "Set<Int>"

def Arg.type : Arg → Check.Ty
  | .bool => .bool
  | .nat => .nat
  | .int => .int
  | .seqNat => .seq .nat
  | .seqInt => .seq .int
  | .setNat => .set .nat
  | .setInt => .set .int

theorem Arg.ground (t : Arg) : Ground t.type := by cases t <;> constructor

/-- A concrete type annotation or the type variable T. -/
inductive Annotation where
  | fixed (t : Arg)
  | var

def Annotation.raw : Annotation → TypeExpr
  | .var => ty "T"
  | .fixed t => t.raw

def Annotation.atArg (t : Arg) : Annotation → Arg
  | .var => t
  | .fixed a => a

structure Decl where
  params : List (String × Annotation)
  tail : Expr
  method : String := "choose"

def Decl.fn (d : Decl) : FnItem :=
  { choose with
    name := ident d.method, ret := ty "T", body := .mk [] d.tail default,
    params := d.params.map fun (x,t) => .mk (ident x) t.raw default}

def Decl.key (d : Decl) (a : Arg) := "lib::Box<" ++ a.text ++ ">::" ++ d.method

def Decl.batch {α : Type} (d : Decl) (args : α → Arg) : Batch α :=
  ⟨forImpl { generic with items := [d.fn] },
    fun a => ⟨1,"lib::Box",[(args a).raw],default⟩⟩

def Decl.env (d : Decl) (a : Arg) : List (String × Arg) :=
  d.params.map fun (x,t) => (x,t.atArg a)

def localSite (p : Path) (sp : Span) (x : String) (src dst : Arg) :
    Option (Sites (.mk (.path p) sp)) :=
  match src,dst with
  | .int,.nat => some (.path x .int (some .nat) .number)
  | .setInt,.setNat => some (.path x (.set .int) (some (.set .nat)) .elements)
  | .nat,.int => some (.path x .nat none .keep)
  | .seqNat,.seqInt => some (.path x (.seq .nat) none .keep)
  | .setNat,.setInt => some (.path x (.set .nat) none .keep)
  | t,w => if t = w then some (.path x t.type none .keep) else none

/-- Traverse the unselected arm too. The result is indexed by the original
expression, so even the path and expression spans cannot be supplied anew. -/
def sites (env : List (String × Arg)) :
    Nat → Arg → (e : Expr) → Option (Sites e)
  | 0, _, _ => none
  | _+1, w, .mk (.path p) sp => do
    let [x] := p.segments | none
    localSite p sp x.text (← env.lookup x.text) w
  | _+1, w, .mk (.bool _) _ => if w = .bool then some .flag else none
  | n+1, w, .mk (.block (.mk [] e _)) _ => do
    return .block (← sites env n w e)
  | n+1, w, .mk (.if_ c (.mk [] l _) (some r)) _ => do
    return .branch w.type w.ground (← sites env n .bool c)
      (← sites env n w l) (← sites env n w r)
  | _+1, _, _ => none

def Decl.profile (d : Decl) (a : Arg) : Option Profile := do
  let env := d.env a
  let tree ← sites env checkDepth a d.tail
  return { key := d.key a, unit := 1, fn := d.fn, params := env.map fun p => p.2.type,
           result := a.type, inputs := by
             intro t m
             obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
             exact p.2.ground
           output := a.ground, tail := d.tail, span := default, body := rfl, sites := tree }

/-- The useful recording statement for a source declaration. Its inputs have
no profile, trace, success assumption or precomputed table. -/
def Recorded {α : Type} [DecidableEq α] (d : Decl) (args : α → Arg) : Prop :=
  ∀ xs : List α, Fits xs → ∃ s, (d.batch args).check xs = .ok s ∧
    ∀ a ∈ xs, ∃ p, d.profile (args a) = some p ∧ p.Present s

theorem Recorded.stable {α : Type} [DecidableEq α] {d : Decl} {args : α → Arg}
    (h : Recorded d args) {xs ys : List α} {a} (fx : Fits xs) (fy : Fits ys)
    (l : a ∈ xs) (r : a ∈ ys) (fuel : Nat) :
    (d.batch args).code xs (d.key (args a)) fuel =
    (d.batch args).code ys (d.key (args a)) fuel := by
  obtain ⟨s,run,ps⟩ := h xs fx
  obtain ⟨t,run',pt⟩ := h ys fy
  obtain ⟨p,hp,hps⟩ := ps a l
  obtain ⟨q,hq,hqt⟩ := pt a r
  rw [hp] at hq
  cases hq
  have key : p.key = d.key (args a) := by
    unfold Decl.profile at hp
    cases he : sites (d.env (args a)) checkDepth (args a) d.tail <;>
      simp [he] at hp
    subst p
    rfl
  rw [← key,Batch.code,Batch.code,run,run']
  exact Profile.stable hps hqt fuel

end Independence.Selector
