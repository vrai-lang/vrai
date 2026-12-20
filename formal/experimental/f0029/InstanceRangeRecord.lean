import InstanceColumns
import FamilyLiteral

/- Family.Decl.Replay.literal assumes an exhaustive table of nominal
names. With aliases present the only nominal lookup justified here is
the one for the actual record owner. Reuse the field loop evidence. -/
namespace F0029.Instance.Columns
open _root_.Surface _root_.Surface.Check Family.Decl Family.Decl.Replay
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option Elab.async false

def construct {s k env d id name ds fs base p sp ns} {x : Ident}
    (r : Root s) (a : Visible ns s)
    (layout : s.types[id]? = some ⟨name,.struct ds⟩)
    (owner : if x.text == "Self" then s.body.owner = some (.def_ id)
      else ns.lookup x.text = some id)
    (fields : Replay.Evidence k (Writes s env d ds fs []))
    (finish : Replay.Evidence k (BaseOK s env d id ds fs base)) :
    Raw s k env (d+1) (stateExpr x p fs base sp) (some (.def_ id)) (.def_ id) :=
  fields.pair finish <| by
    intro l m u check tail
    unfold Returns
    rw [exprBodyAt.eq_def]
    dsimp only [stateExpr,Expr.k,Expr.sp]
    rw [structExprAt.eq_def]
    dsimp only
    cases eq : x.text == "Self"
    case' false =>
      rw [eq,ite_eq_right (by decide : ¬ false = true)] at owner
      have hit : (atEnv s env l).names.get? x.text = some (.def_ id) := a.names _ _ owner
      have empty : (atEnv s env l).genericStructs.contains x.text = false := by
        simp [atEnv,putLog,a.structs]
      simp only [Bool.false_eq_true,↓reduceIte,List.isEmpty_nil,pure_bind]
      rw [StateT.run_bind,onePath r,Replay.ok_bind]
      simp only [StateT.run_bind,StateT.run_get,pure_bind,
        show (atEnv s env l).units[0]!.pre = "" from r.root,String.empty_append,empty,
        Bool.false_eq_true,↓reduceIte,hit]
    case' true =>
      rw [eq,ite_eq_left rfl] at owner
      simp only [↓reduceIte,List.isEmpty_nil,StateT.run_bind,StateT.run_get,pure_bind,
        show (atEnv s env l).body.owner = some (.def_ id) from owner]
    all_goals
      rw [readDef layout,Replay.ok_bind]
      dsimp only
      generalize stepEq : (fun (i : Ident × Option Expr) (_ : List String) => _) = step
      have run := check step (by
        intro y v f acc b c _ found fresh hit
        unfold Returns at *
        rw [← stepEq]
        dsimp only
        rw [found]
        dsimp only
        rw [fresh,ite_eq_right (by decide : ¬ false = true),StateT.run_bind,hit]
        rfl)
      unfold Returns at run
      rw [StateT.run_bind,run,Replay.ok_bind]
      cases base with
      | none =>
        obtain ⟨all,rfl⟩ := tail
        dsimp only
        rw [all]
        rfl
      | some e =>
        change Returns _ _ _ _ _ _ at tail
        unfold Returns at tail
        dsimp only
        rw [StateT.run_bind,tail]
        rfl

#print axioms construct
run_cmd Induction.audit ``construct
end F0029.Instance.Columns
