import FamilySteps

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

def arms (d id : Nat) (es : List Expr) : Check.M Unit := do
  for e in es do stepBranchAt d e (.def_ id)

def emptyArms {s caller env d id} : Derivation s caller env (arms d id []) where
  sites := []
  calls := []
  summary := some (fun a => a)
  run := by
    intro l _ _
    exact ⟨l,rfl,rfl,fun _ _ => rfl,fun _ => by simp⟩

def addArm {s caller env d id e es}
    (front : Derivation s caller env (stepBranchAt d e (.def_ id)))
    (rest : Derivation s caller env (arms d id es)) :
    Derivation s caller env (arms d id (e :: es)) where
  sites := front.sites ++ rest.sites
  calls := front.calls ++ rest.calls
  summary := sequence front.summary rest.summary
  run := by
    intro l nd free
    obtain ⟨nd₁,nd₂,sep⟩ := List.nodup_append.mp nd
    obtain ⟨m,first,w⟩ := front.run l nd₁ (fun x hx => free x (List.mem_append_left _ hx))
    obtain ⟨fw,w⟩ := withNotes.mp w
    have next : Free m rest.sites := by
      intro x hx
      rw [w.types x (fun h => sep x h x hx rfl)]
      exact free x (List.mem_append_right _ hx)
    obtain ⟨u,tail,z⟩ := rest.run m nd₂ next
    obtain ⟨rz,z⟩ := withNotes.mp z
    refine ⟨u,?_,withNotes.mpr ⟨fw.thenDo rz,?_,?_⟩⟩
    · unfold arms at *
      rw [List.forIn_cons,StateT.run_bind,StateT.run_bind,StateT.run_bind,first]
      exact tail
    · intro x hx
      simp only [List.mem_append,not_or] at hx
      exact (z.types x hx.2).trans (w.types x hx.1)
    · intro x
      rw [z.graph,w.graph]
      split <;> simp

def branch {s caller env d id e}
    (plain : (match Expr.k e with | .block _ => false | _ => true) = true)
    (run : Step s caller env id d e) :
    Derivation s caller env (stepBranchAt (d+1) e (.def_ id)) := by
  have same : stepBranchAt (d+1) e (.def_ id) = stepAt d e (.def_ id) := by
    rw [stepBranchAt]
    dsimp only
    split
    · rename_i b eq
      rw [eq] at plain
      contradiction
    rfl
  rw [same]
  exact run

def pushScope (st : St) : St :=
  {st with body := {st.body with scopes := [] :: st.body.scopes}}

def popScope (st : St) : St :=
  {st with body := {st.body with scopes := st.body.scopes.tail}}

theorem scope_run {α : Type} (st : St) (act : Check.M α) :
    (Check.scope act).run st =
      (act.run (pushScope st)).map fun r => (r.1, popScope r.2) := by
  have catch_run {a : Check.M α} {k : Check.Diag → Check.M α} {t : St} :
      (tryCatch a k).run t = tryCatch (a.run t) (fun d => (k d).run t) := rfl
  simp only [Check.scope, enter, leave, StateT.run_bind, StateT.run_modify, pure_bind, catch_run]
  cases eq : act.run (pushScope st) with
  | ok r => cases r; unfold pushScope at eq; rw [eq]; rfl
  | error d => unfold pushScope at eq; rw [eq]; rfl


def choices {s caller env d id es sp}
    (run : Derivation s caller ([]::env) (arms (d+1) id es)) :
    Step s caller env id (d+2) (.mk (.any [] (.arms es)) sp) where
  sites := run.sites
  calls := run.calls
  summary := run.summary
  run := by
    intro l nd fresh
    obtain ⟨u,hit,delta⟩ := run.run l nd fresh
    refine ⟨u,?_,delta⟩
    rw [stepAt]
    dsimp only [Expr.k]
    rw [scope_run,StateT.run_bind]
    have zero : (bindersAt (d+1) [] false).run (pushScope (atEnv s env l)) =
        .ok (([],[]),atEnv s ([]::env) l) := by rw [bindersAt]; rfl
    rw [zero,ok_bind]
    unfold arms at hit
    rw [hit]
    rfl

def bodyStep {s caller env d id e sp}
    (run : Step s caller ([]::env) id d e) :
    Derivation s caller env (stepBlockAt (d+1) (.mk [] e sp) (.def_ id)) where
  sites := run.sites
  calls := run.calls
  summary := run.summary
  run := by
    intro l nd fresh
    obtain ⟨u,hit,delta⟩ := run.run l nd fresh
    refine ⟨u,?_,delta⟩
    rw [stepBlockAt]
    dsimp only
    rw [scope_run,StateT.run_bind,List.forIn_nil,StateT.run_pure,pure_bind]
    erw [hit]
    rfl

def chooseOne {ns s caller env d id te name labels aid} {x : Ident} {p sp z b outer}
    (a : Scope ns s) (r : Root s)
    (atoms : s.types[aid]? = some ⟨name,.atoms labels⟩)
    (ty : scalar ns te = some (.def_ aid))
    (run : Derivation s caller ([(x.text,.def_ aid,.none)] :: env)
      (stepBlockAt (d+5) b (.def_ id))) :
    Step s caller env id (d+6) (.mk (.any [varBinder x p sp te z] (.block b)) outer) where
  sites := run.sites
  calls := run.calls
  summary := sequence (some (fun a => a.bind sp (.def_ aid))) run.summary
  run := by
    intro l nd fresh
    obtain ⟨u,hit,delta⟩ := run.run (l.pattern sp (.def_ aid)) nd fresh
    obtain ⟨recording,diff⟩ := withNotes.mp delta
    refine ⟨u,?_,withNotes.mpr ⟨Tracks.thenDo (tracked (notes_bind l _ _)) recording,diff.types,diff.graph⟩⟩
    rw [stepAt]
    dsimp only [Expr.k]
    rw [scope_run,StateT.run_bind]
    erw [bind_one a r d ty atoms x p sp z l env,ok_bind,hit]
    rfl

run_cmd Induction.audit ``call0
run_cmd Induction.audit ``call1
run_cmd Induction.audit ``chooseOne
run_cmd Induction.audit ``choices
run_cmd Induction.audit ``addArm

-- Transport through the entry record before specializing the declaration
-- state. This keeps structural comparisons independent of family size.
theorem active_entry {t owner ns id hs} (b : Start owner ns id hs t) (h : Header)
    (caller : String) (keyEq : headerKey h = caller) (ordinary : lawCopy h.1 h.2 = false)
    (recv : h.2.selfParam.isSome = true) (origin : t.monoOrigin = {}) :
    Active (enterBody ns id h t) owner.state caller id := by
  refine ⟨⟨b.root.cur,b.root.root,b.root.uses,b.root.record,b.root.mono,ordinary,b.root.dispatch⟩,
    congrArg Option.some keyEq,recv,?_,origin,b.scope.layout⟩
  change (if h.2.selfParam.isSome then Ty.def_ id else .bool) = _
  rw [recv]; rfl

theorem scope_entry {t ns} (a : Scope ns t) (id : Nat) (h : Header) :
    Scope ns (enterBody ns id h t) :=
  ⟨⟨a.cur,a.root,a.subs,a.structs,a.types⟩,a.names⟩

theorem Visits.append {ns id t xs ys l m u}
    (a : Visits ns id t xs l m) (b : Visits ns id t ys m u) :
    Visits ns id t (xs ++ ys) l u := by
  induction a with
  | nil => exact b
  | cons run _ ih => exact .cons run (ih b)

theorem action_recording {ns id t caller} {h : Header} (act : h.2.kind = FnKind.action)
    (proof : Derivation (enterBody ns id h t) caller (enterBody ns id h t).body.scopes
      (stepBlockAt checkDepth h.2.body (.def_ id)))
    (l : Log) (distinct : proof.sites.Nodup) (free : Free l proof.sites) :
    ∃ u, Visits ns id t [h] l u ∧ WithNotes proof.summary l u (Delta l u proof.sites caller proof.calls) := by
  obtain ⟨u,body,marks⟩ := proof.run l distinct free
  refine ⟨u,.cons ?_ (.nil _),marks⟩
  unfold Pipeline.Surface.Tr.Fragment.checkBody
  rw [act]
  exact body

theorem action_visit {ns id t caller} {h : Header} (act : h.2.kind = FnKind.action)
    (proof : Derivation (enterBody ns id h t) caller (enterBody ns id h t).body.scopes
      (stepBlockAt checkDepth h.2.body (.def_ id)))
    (l : Log) (distinct : proof.sites.Nodup) (free : Free l proof.sites) :
    ∃ u, Visits ns id t [h] l u ∧ Delta l u proof.sites caller proof.calls := by
  obtain ⟨u,v,w⟩ := action_recording act proof l distinct free
  exact ⟨u,v,(withNotes.mp w).2⟩

theorem visit_one {ns id t h owner s hs l u}
    (a : Tables ns id hs s t) (b : Start owner ns id hs t) (mem : h ∈ hs)
    (visit : Visits ns id t [h] l u) :
    (Check.defineCallable h.1 none h.2).run (putLog t l) = .ok ((),putLog t u) := by
  cases visit with
  | cons body rest =>
    cases rest
    have root : Pipeline.Surface.Tr.Fragment.RecordScope owner id (putLog t l) :=
      ⟨⟨b.scope.plain.cur,b.scope.plain.root,b.scope.plain.subs,b.scope.plain.structs,
        b.scope.plain.types⟩,b.scope.other,b.scope.hit,b.scope.layout⟩
    rw [callable_body root (List.all_eq_true.mp b.valid h mem)
      (List.all_eq_true.mp b.args h mem) (a.installed _ mem).1, body]
    simp only [Except.map,Pipeline.Surface.Tr.Fragment.leaveBody,putLog,enterBody]
    rw [← b.outside,← b.root.synthetic]

run_cmd Induction.audit ``action_visit
run_cmd Induction.audit ``visit_one

end F0029.Family.Decl
