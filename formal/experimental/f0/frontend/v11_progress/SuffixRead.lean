import ProgressSuffix
import V11FairRefine

/-!
# Reading a restriction on late changes

An experimental reading of `(all x { <>[][A(x)] }) ==> []<>q`, where
`[A]` is `t == s || steps_to(s.action(...), t)`. Expand actions with the
ordinary fairness compiler, but never add a restriction to the fairness
of the model. It is a premise of just this property.
-/

namespace F0.V11.Progress.Suffix
open Surface SourceSem Frontend Loading

private def named : Expr → Option String
  | .mk (.path ⟨[x], _⟩) _ => some x.text
  | _ => none

private def operator (op : String) : Expr → Option Expr
  | .mk (.call (.mk (.path ⟨[x], _⟩) _) [.mk none e]) _ =>
    if x.text == op then some e else none
  | _ => none

private def resolve (env : Env) : Expr → Option (String × Expr)
  | .mk (.path p) _ | .mk (.call (.mk (.path p) _) []) _ => formulaAt env "Temporal" p
  | _ => none

/-- Accept only a method on the old state, with binder variables as arguments.
In particular the destination cannot occur in the action expression. -/
private def changes (env : Env) (state : Nat) (ls : Locals) (names : List String)
    (e : Expr) : Option Act := do
  let (x, tx, y, ty, body, s) ← match e with
    | .mk (.closure [.mk x tx _, .mk y ty _] body) s => some (x, tx, y, ty, body, s)
    | .mk (.lambda .fn [.mk (.mk (.path ⟨[x], _⟩) _) (some tx) _,
        .mk (.mk (.path ⟨[y], _⟩) _) (some ty) _] none body) s => some (x, tx, y, ty, body, s)
    | _ => none
  let body := match body with | .mk (.block (.mk [] b _)) _ => b | b => b
  let .mk (.binary .or (.mk (.binary .eq lhs rhs) _) test) _ := body | none
  guard (x.text != y.text && !names.contains x.text && !names.contains y.text)
  guard (named lhs == some y.text && named rhs == some x.text)
  let .mk (.call (.mk (.path ⟨[op], _⟩) _) [.mk none a, .mk none dest]) _ := test | none
  guard (op.text == "steps_to" && named dest == some y.text)
  let .mk (.method receiver _ args) _ := a | none
  guard (named receiver == some x.text)
  let es ← (plain args s).toOption
  guard (es.all fun arg => (named arg).any names.contains)
  guard (sameTy depth (← (typeOf env depth ty).toOption) (.data state))
  (closureAct env state ls x (some tx) none a s).toOption

private def restrictions (env : Env) (defs : Defs) (state : Nat) (q : Query)
    (e : Expr) : Option Fairness := do
  let (owner, .mk (.quant .all bs (.mk [] body _)) _) ← resolve env e | none
  let inner := { env with owner }
  let (names, ds, ls) ← (domainsOf inner [] bs).toOption
  let step ← operator "eventually" body >>= operator "always"
  let a ← changes inner state ls names step
  let fs : List Family := [⟨false, names, ds, a⟩]
  let t ← (link env (fs.flatMap Family.roots)).toOption
  let is ← (instancesFrom { t with defs } q.at_.position 0 fs).toOption
  guard (!is.isEmpty)
  return (expansionOn { t with defs } q.at_.position fs is).fairness

/-- One source property and every instance of the original fairness. A binder
that cannot be expanded, a view or another property keeps the request open. -/
def read (g : Graph) (m : String) : Option (Fairness × Fairness × JudgedT) := do
  let (plan, _) ← (prepare g m).toOption
  let .none ← (leftOut plan "symmetry").toOption | none
  let [q] ← (queries plan).toOption | none
  let .ok (env, defs, owner) := scene plan m | none
  let state ← declAt env owner
  let setting ← (leftOut plan "fairness").toOption
  let ex ← (expansionOf env defs state setting).toOption
  guard (ex.vacant.isEmpty)
  let (_, .mk (.binary .implies lhs rhs) _) ← resolve env q.written | none
  let r ← restrictions env defs state q lhs
  let .mk (.call (.mk (.path _) _) []) _ := rhs | none
  let j ← (judgedOfT env defs state { q with written := rhs }).toOption
  let .always (.eventually (.atom _)) := j.form | none
  return (ex.fairness, r, j)

/-- The safety scope is retained. Both families must have defined actions
everywhere. Fair continuation is unconditional on the temporal premise. -/
def Claim (g : Graph) (m : String) (scope : F0.Canonical.Coverage) : Prop :=
  ∃ c f r j, BoundC g m scope c ∧ c.Safe ∧ read g m = some (f, r, j) ∧
    (∃ v ∈ c.base.starts, c.lets none v = .ok true) ∧
    (∀ v, c.Within v → Filter.Continues c f v ∧
      (∀ k ∈ f.clauses, ∃ ws, f.changes k v = .ok ws) ∧
      (∀ k ∈ r.clauses, ∃ ws, r.changes k v = .ok ws) ∧
      (∀ i ∈ j.form.atoms, ∃ b, j.truth i v = .ok b)) ∧
    ∀ σ, c.Behavior σ → f.Fair σ → Only r σ → j.Sat σ

end F0.V11.Progress.Suffix
