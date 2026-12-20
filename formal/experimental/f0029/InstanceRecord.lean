import InstanceDispatch
import InstanceIntFields

/- Read layouts at the selected instance. The proofs below get their
names, fields, patterns and initial expressions from the quoted graph. -/
namespace F0029.Instance.Run
open _root_.Surface Family.Decl Family.Decl.Replay
open Pipeline.Surface.Tr.Fragment (Header headerKey)
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem bodyScope {h : Header} : Family.Decl.Scope plan.names (entry h) :=
  scope_entry tables.scope _ _

theorem bodyFacts {h : Header} :
    (entry h).types = typed.types ∧ (entry h).consts = {} ∧ (entry h).plainFields = {} :=
  staticAt (id := idx) (h := h) (hs := methods) types rfl rfl

theorem bodyAtoms {h : Header} :
    (entry h).types[carrier]? = some ⟨header.carrier.text,.atoms (header.labels.map Ident.text)⟩ := by
  rw [bodyFacts.1]
  kernel_rfl

def columns := match typed.types[idx]? with
  | some ⟨_,.struct fs⟩ => fs
  | _ => []

theorem bodyState {h : Header} :
    (entry h).types[idx]? = some ⟨state.state,.struct columns⟩ := by
  rw [bodyFacts.1]
  kernel_rfl

def variantAt (id : Nat) := match typed.types[id]? with
  | some ⟨n,.variant cs⟩ => (n,cs)
  | _ => ("",[])

def nullary {h k id d p sp} {x : Ident} {env : Env}
    (r : Root (entry h))
    (ctx : Check.ctxIsModelConst (context plan.names idx h).ctx = false)
    (variant : typed.types[id]? = some ⟨(variantAt id).1,.variant (variantAt id).2⟩)
    (pos : ((variantAt id).2.findIdx? (·.name == x.text)).isSome = true)
    (empty : (variantAt id).2[((variantAt id).2.findIdx? (·.name == x.text)).get pos]!.fields = [])
    (free : List.findSome? (fun scope => List.lookup x.text scope) (env : Env) = none) :
    Raw (entry h) k env (d+2) (localExpr x p sp) (some (.def_ id)) (.def_ id) :=
  fromTable (name := (variantAt id).1) (cs := (variantAt id).2) (s := declared)
    (ns := plan.names) (id := idx) (h := h) r ctx bodyFacts.2.1
    (by change (entry h).types[_]? = _; rw [bodyFacts.1]; exact variant) pos empty free

def element : Check.Ty → Check.Ty
  | .map _ t => t
  | _ => .bool

def indexOf : Check.Ty → Nat
  | .def_ id => id
  | _ => 0

def asTable {s k env d e t}
    (eq : t = Check.Ty.map (.def_ carrier) (element t))
    (v : Raw s k env d e (some (.map (.def_ carrier) (element t))) (.map (.def_ carrier) (element t))) :
    Raw s k env d e (some t) t := by
  generalize element t = a at *
  rw [eq]
  exact v

def asIntTable {s k env d e t}
    (eq : t = Check.Ty.map (.def_ carrier) .int)
    (v : Raw s k env d e (some (.map (.def_ carrier) .int)) (.map (.def_ carrier) .int)) :
    Raw s k env d e (some t) t := by rw [eq]; exact v

def asTag {s k env d e t}
    (eq : t = Check.Ty.def_ (indexOf t))
    (v : Raw s k env d e (some (.def_ (indexOf t))) (.def_ (indexOf t))) :
    Raw s k env d e (some t) t := by
  generalize indexOf t = a at *
  rw [eq]
  exact v

def initDecl := (source methods header.init).get (by kernel_rfl)

attribute [local irreducible] Check.stepAt Check.stepBlockAt Check.exprAt Check.exprBodyAt

def initialPart : Part [initDecl] := by
  have r : Root (entry initDecl) := rootAt start.root (by kernel_rfl)
  refine Segment.action initDecl (by kernel_rfl) rfl ?_
  change Derivation (entry initDecl) _ _ (Check.stepBlockAt checkDepth _ _)
  refine bodyStep (stateStep (Replay.record r (.inr rfl) (literal r bodyScope bodyState
    (by rw [ite_eq_right (by decide)]; kernel_rfl) ?_ (complete (by kernel_rfl)))))
  repeat' first
    | refine Numeric.assignInteger r (by kernel_rfl) (by kernel_rfl) ?_
    | refine assign (by kernel_rfl) (by kernel_rfl) (Replay.record r (.inr rfl) ?_) ?_
    | exact noFields
    | exact asIntTable (by kernel_rfl) (Numeric.integerMap bodyScope r bodyAtoms (by kernel_rfl) (by kernel_rfl))
    | refine asTable (by kernel_rfl) (mapInit bodyScope r bodyAtoms (by kernel_rfl)
        (by kernel_rfl) (Replay.record r (.inr rfl) ?_))
    | exact asTag (by kernel_rfl) (nullary r (by kernel_rfl) (by kernel_rfl)
        (by kernel_rfl) (by kernel_rfl) (by kernel_rfl))

run_cmd Induction.audit ``initialPart
end F0029.Instance.Run
