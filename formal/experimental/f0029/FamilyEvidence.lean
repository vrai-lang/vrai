import FamilySegments

/- Compose expression and block evidence in source order. Only the recording
log can vary. Each enclosing segment checks the list of writes for overlap. -/

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

namespace Replay

theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

/-- Ordered checker writes with a reusable statement about the result.
A block discharges the two finite checks once for all its children. -/
structure Evidence (caller : String) (P : Log → Log → Prop) where
  sites : List Site
  calls : List String
  summary : Summary
  run : ∀ l, sites.Nodup → Free l sites → ∃ u, P l u ∧ WithNotes summary l u (Delta l u sites caller calls)

variable {k : String} {P Q R : Log → Log → Prop}

def Evidence.pure (h : ∀ l, P l l) : Evidence k P where
  sites := []
  calls := []
  summary := some (fun a => a)
  run l _ _ := ⟨l,h l,rfl,fun _ _ => rfl,fun _ => by simp⟩

def Evidence.map (x : Evidence k P) (f : ∀ l u, P l u → Q l u) : Evidence k Q where
  sites := x.sites
  calls := x.calls
  summary := x.summary
  run l nd fresh := by
    obtain ⟨u,done,w⟩ := x.run l nd fresh
    exact ⟨u,f _ _ done,w⟩

def Evidence.pair (x : Evidence k P) (y : Evidence k Q)
    (f : ∀ l m u, P l m → Q m u → R l u) : Evidence k R where
  sites := x.sites ++ y.sites
  calls := x.calls ++ y.calls
  summary := sequence x.summary y.summary
  run := by
    intro l nd fresh
    obtain ⟨nd₁,nd₂,sep⟩ := List.nodup_append.mp nd
    obtain ⟨m,first,w⟩ := x.run l nd₁ (fun z hz => fresh z (List.mem_append_left _ hz))
    obtain ⟨left,w⟩ := withNotes.mp w
    have next : Free m y.sites := by
      intro z hz
      rw [w.types z (fun h => sep z h z hz rfl)]
      exact fresh z (List.mem_append_right _ hz)
    obtain ⟨u,tail,r⟩ := y.run m nd₂ next
    obtain ⟨right,r⟩ := withNotes.mp r
    refine ⟨u,f _ _ _ first tail,withNotes.mpr ⟨left.thenDo right,?_,?_⟩⟩
    · intro z hz
      simp only [List.mem_append,not_or] at hz
      exact (r.types z hz.2).trans (w.types z hz.1)
    · intro z
      rw [r.graph,w.graph]
      split <;> simp

def Evidence.pre (x : Evidence k P) (g : Log → Log)
    (before : Notes → Notes) (recorded : ∀ l, notes (g l) = before (notes l))
    (ty : ∀ l, (g l).types = l.types) (refs : ∀ l, (g l).refs = l.refs)
    (f : ∀ l u, P (g l) u → Q l u) : Evidence k Q where
  sites := x.sites
  calls := x.calls
  summary := sequence (some before) x.summary
  run l nd fresh := by
    obtain ⟨u,done,w⟩ := x.run (g l) nd (by intro z hz; rw [ty]; exact fresh z hz)
    obtain ⟨a,w⟩ := withNotes.mp w
    exact ⟨u,f _ _ done,withNotes.mpr ⟨(tracked (recorded l)).thenDo a,
      fun z hz => by rw [w.types z hz,ty],fun z => by rw [w.graph,refs]⟩⟩

def Returns {α : Type} (s : St) (env : Env) (cmd : Check.M α) (v : α) (l u : Log) :=
  cmd.run (atEnv s env l) = .ok (v,atEnv s env u)

abbrev Eval (s : St) (k : String) (env : Env) (d : Nat) (e : Expr) (w : Option Ty) (t : Ty) :=
  Evidence k (Returns s env (exprAt d e w) {ty := t})

abbrev Raw (s : St) (k : String) (env : Env) (d : Nat) (e : Expr) (w : Option Ty) (t : Ty) :=
  Evidence k (Returns s env (exprBodyAt (d+1) e w) {ty := t})

def inner {s env d e w} {v : V} (root : Root s)
    (body : Evidence k (Returns s env (exprBodyAt (d+1) e w) v)) : Evidence k (Returns s env (exprInnerAt (d+2) e w) v) where
  sites := slot e.sp :: body.sites
  calls := body.calls
  summary := sequence body.summary (some (fun a => a.save e.sp v.ty))
  run := by
    intro l nd fresh
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨u,done,r⟩ := body.run l tail (fun z h => fresh z (.tail _ h))
    obtain ⟨a,r⟩ := withNotes.mp r
    have vacant := (r.types _ ne).trans (fresh _ (.head _))
    refine ⟨saves s u e.sp v.ty,save_inner root vacant done,
      withNotes.mpr ⟨a.thenDo (tracked (notes_save s u _ _)),?_,r.graph⟩⟩
    intro x hx
    simp only [List.mem_cons,not_or] at hx
    simpa [saves,Std.HashMap.getElem?_insert, Ne.symm hx.1] using r.types x hx.2

def record {s env d e w t} (root : Root s) (want : w = none ∨ w = some t)
    (body : Raw s k env d e w t) : Eval s k env (d+3) e w t :=
  (inner root body).map fun _ _ hit => by
    unfold Returns at *
    rw [exprAt,StateT.run_bind,hit,ok_bind]
    rcases want with rfl | rfl
    · rfl
    · exact expect_same _ _ _

def unit {s env cmd} (proof : Evidence k (Returns s env cmd ())) :
    Derivation s k env cmd := ⟨proof.sites,proof.calls,proof.summary,proof.run⟩

def ofUnit {s env cmd} (proof : Derivation s k env cmd) :
    Evidence k (Returns s env cmd ()) := ⟨proof.sites,proof.calls,proof.summary,proof.run⟩

run_cmd Induction.audit ``record
run_cmd Induction.audit ``Evidence.pair


end Replay
end F0029.Family.Decl
