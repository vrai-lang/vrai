import RustSearchKernel

/- #585 diagnostic for the two Lost Update captures. The concrete proofs
   stop at the production body schedule. The closing theorem requires
   evidence from both subsequent passes. It cannot issue either claim. -/
namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 1400000
attribute [local cbv_opaque] String.hash Std.HashMap.toList

/-- A selector read by production, without effect substitution. -/
structure Selected (g : Graph) (m : String) where
  file : SourceFile
  found : g.files.head? = some file
  ast : File
  pureFile : Pure.read file.ast = .ok ast
  direct : (Effects.models ast).any (·.name.text == m) = true
  bound : File
  resolved : Effects.resolve ast (some m) = .ok bound
  body : File × Effects.Subst
  plain : Effects.resolvePlain bound m [] = .ok body
  model : ResolvedModel
  chosen : resolveModel body.1 m = .ok model
  units : Array SrcUnit
  assembled : mkUnits body.1 g = .ok units
  empty : Effects.bindings ((Effects.lift ast).getD ast) (some m) = []

def select (g : Graph) (m : String) : Except String (Selected g m) := do
  let ⟨f,hf⟩ ← checkedSome "entry" g.files.head?
  let ⟨ast,ha⟩ ← checkedOk "pure" (Pure.read f.ast)
  let ⟨hd⟩ ← requireFact "model" ((Effects.models ast).any (·.name.text == m) = true)
  let ⟨b,hb⟩ ← checkedOk "effects" (Effects.resolve ast (some m))
  let ⟨body,hp⟩ ← checkedOk "plain" (Effects.resolvePlain b m [])
  let ⟨model,hm⟩ ← checkedOk "select" (resolveModel body.1 m)
  let ⟨units,hu⟩ ← checkedOk "units" (mkUnits body.1 g)
  let ⟨empty⟩ ← requireFact "handlers" (Effects.bindings ((Effects.lift ast).getD ast) (some m) = [])
  return ⟨f,hf,ast,ha,hd,b,hb,body,hp,model,hm,units,hu,empty⟩

variable {g : Graph} {m : String}

def Selected.start (a : Selected g m) (record : Bool) : St :=
  { units := a.units, model := a.model, plain := a.body.2, record }

def lastState (record : Bool) (pair : ModelInfo × St) : St :=
  if record then {pair.2 with effects := []} else pair.2

theorem Selected.enter (a : Selected g m) (record : Bool) :
    checkModel g m record = ((Check.run false).run (a.start record)).map (lastState record) := by
  unfold checkModel checkModelInfo
  simp only [a.found,a.pureFile,Except.mapError,Except.bind,Bind.bind]
  rcases h : a.body with ⟨resolved, plain⟩
  have hp := a.plain.trans (congrArg Except.ok h)
  have hm := a.chosen
  have hu := a.assembled
  rw [h] at hm hu
  rcases m.splitOn "[" with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
    simp only [a.direct, ↓reduceIte, a.resolved, hp, hm, hu, a.empty, Selected.start, h]
  all_goals
    cases e : (Check.run false).run { units := a.units, model := a.model, record, plain } <;>
      cases record <;> rfl

def chosen := (select capture.1.graph capture.1.id.model).toOption.get (by decide +kernel)

def declarations : M (List Diag) := do
  declareTypes
  declareConsts false
  checkGivens
  defineTypes
  declareCallables
  declareDerived
  declareSpecs
  defineConsts

def remaining (prior : List Diag) : M ModelInfo := do
  let errors := prior ++ (← defineCallables)
  if let some d ← firstError errors then throw d
  let info ← inUnit 0 (lowerModel false)
  if let some d ← firstError (← drainPending) then throw d
  markRecursion
  return info

theorem split_pass : Check.run false = (declarations >>= remaining) := by
  simp only [Check.run, declarations, bind_assoc]
  rfl

def frame : Except Diag (List Diag × St) → Option St
  | .ok ([],s) => some s
  | _ => none

theorem frame_spec {d : Except Diag (List Diag × St)} (h : (frame d).isSome = true) :
    d = .ok ([], (frame d).get h) := by
  cases d with
  | error => cases h
  | ok v =>
    obtain ⟨_ | _,s⟩ := v
    · rfl
    · cases h

-- Keep the computational state free of selection proof terms for cbv.
-- entered checks definitional equality with the actual production start.
private def fileAST := (capture.1.graph.files.head?.get (by decide +kernel)).ast
private def initial : Except Diag St := do
  return {units := ← mkUnits fileAST capture.1.graph, model := ← resolveModel fileAST capture.1.id.model}

private def startState (r : Bool) : St :=
  {(initial.toOption.get (by decide +kernel)) with record := r}

def declared (r : Bool) := frame (declarations.run (startState r))

theorem passed (r : Bool) : (declared r).isSome = true := by
  cases r <;> cbv

def baseState (r : Bool) := (declared r).get (passed r)

theorem entered (r : Bool) : checkModel capture.1.graph capture.1.id.model r =
    ((remaining []).run (baseState r)).map (lastState r) := by
  have hstart : chosen.start r = startState r := by rfl'
  rw [chosen.enter, hstart, split_pass, StateT.run_bind, frame_spec (passed r)]
  rfl

abbrev Header := Option Ident × Option Surface.Path × FnItem

def scheduled (s : St) : Option (List Header × St) :=
  if s.units.size = 1 then ((inUnit 0 fnItems).run s).toOption else none

def names (x : List Header × St) := x.1.map fun (o,_,f) => (o.map Ident.text, f.name.text)

theorem schedule (r : Bool) :
    (scheduled (baseState r)).map names = some
      (["init","read","write","next","no_lost_update","terminated"].map (some "State", ·)) := by
  cases r <;> cbv

def atBodies (r : Bool) := (scheduled (baseState r)).get (by
  have h := congrArg Option.isSome (schedule r)
  simpa using h)

/-- One obligation per scheduled production call. No elision of the
    per-unit wrapper or the end-of-sweep drain. -/
inductive Bodies : List Header → St → St → Prop where
  | done {s t} : drainPending.run s = .ok ([],t) → Bodies [] s t
  | next {s mid t o i f hs} : (inUnit 0 (defineCallable o i f)).run s = .ok ((),mid) →
      Bodies hs mid t → Bodies ((o,i,f) :: hs) s t

private theorem ok_bind {α β : Type} {v : α} {k : α → Except Diag β} :
    (Except.ok v >>= k) = k v := rfl

private theorem clean {s t : St} {act : M Unit} (ok : act.run s = .ok ((),t)) :
    (Check.collect act).run s = .ok (none,t) := by
  unfold Check.collect
  change tryCatch ((act >>= fun _ => pure (none : Option Diag)).run s)
    (fun d => (pure (some d) : M _).run s) = _
  rw [StateT.run_bind,ok]
  rfl

theorem Bodies.pass {s u t : St} {hs : List Header}
    (selected : scheduled s = some (hs,u)) (checkedBodies : Bodies hs u t) :
    defineCallables.run s = .ok ([], t) := by
  unfold scheduled at selected
  split at selected
  · rename_i size
    have items : (inUnit 0 fnItems).run s = .ok (hs,u) := by
      cases h : (inUnit 0 fnItems).run s <;> simp [h,Except.toOption] at selected
      exact congrArg Except.ok selected
    unfold defineCallables
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only
    rw [size,show List.range 1 = [0] by rfl,List.forIn_cons,StateT.run_bind,StateT.run_bind,
      StateT.run_bind,items,ok_bind]
    dsimp only
    generalize eq : (fun (_ : Header) (_ : List Diag) => _) = step
    have loop {xs p q} (b : Bodies xs p q) :
        (do let es ← forIn xs [] step; return es ++ (← drainPending) : M _).run p = .ok ([],q) := by
      induction b with
      | done flushed =>
        rw [List.forIn_nil, pure_bind, StateT.run_bind, flushed]
        rfl
      | @next l m n o i f rest hit _ ih =>
        have progress : (step (o,i,f) []).run l = .ok (.yield [],m) := by
          rw [← eq]
          dsimp only
          rw [StateT.run_bind,clean hit]
          rfl
        rw [List.forIn_cons,StateT.run_bind,StateT.run_bind,progress]
        exact ih
    have h := loop checkedBodies
    simp only [StateT.run_bind, StateT.run_pure, pure_bind, List.forIn_nil, bind_assoc] at h ⊢
    exact h
  · cases selected

/-- Each action calls only leaves, with room for the final empty round. -/
def Shallow (s : St) : Prop :=
  ∀ a ps ret, s.callables[a]? = some (.action ps ret) →
    let ns := s.refs.getD a []
    ns.length < checkDepth ∧ ∀ n ∈ ns, (n == a) = false ∧ s.refs.getD n [] = []

-- Extend the empty-worklist argument of FragmentRecursion.mark_recursion_empty
-- without importing the capture-specific translation proofs. No permutation
-- assumption about the backing map is needed.
theorem recursion (st : St) (safe : Shallow st) :
    markRecursion.run st = .ok ((), st) := by
  unfold markRecursion
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind]
  generalize stepEq : (fun (p : String × Callable) (_ : PUnit) => _) = step
  have visit (a : String) (c : Callable) (hit : st.callables[a]? = some c) :
      (step (a, c) .unit).run st = .ok (.yield .unit, st) := by
    rw [← stepEq]
    cases c with
    | fn | formula => rfl
    | action ps ret =>
      dsimp only
      obtain ⟨room,leaves⟩ := safe a ps ret hit
      erw [Std.Legacy.Range.forIn_eq_forIn_range']
      generalize roundEq : (fun (_ : Nat) (_ : List String × List String × Bool) => _) = tick
      have finish (ns seen : List String) (i k stride : Nat)
          (small : ns.length < k) (ok : ∀ n ∈ ns, (n == a) = false ∧ st.refs.getD n [] = []) :
          ∃ visited, forIn (List.range' i k stride) (seen, ns, false) tick =
            pure (visited, [], true) := by
        induction ns generalizing seen i k with
        | nil =>
          cases k with
          | zero => cases small
          | succ =>
            refine ⟨seen, ?_⟩
            rw [List.range'_succ,List.forIn_cons,← roundEq]
            rfl
        | cons n ns ih =>
          cases k with
          | zero => cases small
          | succ k =>
            obtain ⟨different,empty⟩ := ok n (.head _)
            have move : ∃ ys, tick i (seen, n :: ns, false) = pure (.yield (ys, ns, false)) := by
              rw [← roundEq]
              dsimp only
              rw [different]
              simp only [Bool.false_eq_true,↓reduceIte,empty,List.nil_append]
              split <;> exact ⟨_,rfl⟩
            obtain ⟨ys,next⟩ := move
            rw [List.range'_succ,List.forIn_cons,next,pure_bind]
            exact ih ys _ k (Nat.lt_of_succ_lt_succ small) (fun x h => ok x (.tail _ h))
      obtain ⟨_,done⟩ := finish _ [] ([:checkDepth] : Std.Legacy.Range).start
        ([:checkDepth] : Std.Legacy.Range).size ([:checkDepth] : Std.Legacy.Range).step
        room leaves
      rw [done,pure_bind]
      rfl
  have walk (xs : List (String × Callable)) (live : ∀ x ∈ xs, x ∈ st.callables.toList) :
      (forIn xs PUnit.unit step).run st = .ok (.unit, st) := by
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      obtain ⟨a, c⟩ := p
      rw [List.forIn_cons, StateT.run_bind,
        visit a c (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (live _ (.head _)))]
      exact ih (fun x h => live x (.tail _ h))
  rw [walk _ (fun _ h => h)]
  rfl

/-- The branch shape needed for two sibling steps, in either order.
    This needs the actual post-body reference table. -/
theorem fork (s : St) (root x y : String)
    (edges : ∀ a, s.refs.getD a [] = if a = root then [x,y] else [])
    (left : x ≠ root) (right : y ≠ root) : Shallow s := by
  intro a ps ret _
  by_cases h : a = root
  · subst a
    simp only [edges, ↓reduceIte]
    refine ⟨by change 2 < checkDepth; decide,?_⟩
    intro n mem
    have different : n ≠ root := by
      rcases List.mem_cons.mp mem with h | h
      · exact h ▸ left
      · rwa [List.mem_singleton.mp h]
    simp [different]
  · simp [edges, h, checkDepth]

theorem rejectCycle {s : St} {a ps ret} (live : s.callables[a]? = some (.action ps ret))
    (self : a ∈ s.refs.getD a []) : ¬Shallow s := by
  intro safe
  have bad := ((safe a ps ret live).2 a self).1
  simp at bad

theorem scheduled_at (r : Bool) : scheduled (baseState r) = some (atBodies r) :=
  (Option.some_get _).symm

theorem order (r : Bool) : names (atBodies r) =
    ["init","read","write","next","no_lost_update","terminated"].map (some "State", ·) := by
  have h := schedule r
  rw [scheduled_at] at h
  exact Option.some.inj h

private theorem nonempty (r : Bool) : (atBodies r).1 ≠ [] := by
  intro h
  have eq := order r
  unfold names at eq
  rw [h] at eq
  cases eq

def firstHeader (r : Bool) := (atBodies r).1.head (nonempty r)

def First (r : Bool) : Prop :=
  let (owner, iface, f) := firstHeader r
  ∃ next, (inUnit 0 (defineCallable owner iface f)).run (atBodies r).2 = .ok ((),next)

theorem first_required {r : Bool} {t : St} (b : Bodies (atBodies r).1 (atBodies r).2 t) :
    First r := by
  have first {xs : List Header} {s : St} (ready : Bodies xs s t) (ne : xs ≠ []) :
      let (o,i,f) := xs.head ne
      ∃ next, (inUnit 0 (defineCallable o i f)).run s = .ok ((),next) := by
    cases ready with
    | done => contradiction
    | next hit _ => exact ⟨_,hit⟩
  exact first b (nonempty r)

def settings (ds : List Diag) : M ModelInfo := do
  if let some d ← firstError ds then throw d
  let info ← inUnit 0 (lowerModel false)
  if let some d ← firstError (← drainPending) then throw d
  return info

/-- Sufficient obligations. No assertion here that either body sweep succeeds. -/
def Residual (r : Bool) (out : St) : Prop :=
  ∃ t info last, Bodies (atBodies r).1 (atBodies r).2 t ∧
    (settings []).run t = .ok (info,last) ∧ Shallow last ∧ lastState r (info,last) = out

theorem Residual.accepts {r : Bool} {s : St} (done : Residual r s) :
    checkModel capture.1.graph capture.1.id.model r = .ok s := by
  obtain ⟨t,info,last,bodies,settingsOk,shallow,rfl⟩ := done
  have eq : remaining [] = (do
      let ds ← defineCallables
      let info ← settings ([] ++ ds)
      markRecursion
      return info) := by
    simp only [remaining,settings,bind_assoc]
    congr 1
    funext ds
    congr 1
    funext d
    cases d with
    | some => rfl
    | none =>
      simp only [bind_assoc]
      congr 1
      funext i
      congr 1
      funext errors
      congr 1
      funext e
      cases e <;> simp only [bind_assoc,pure_bind]

  rw [entered,eq,StateT.run_bind,Bodies.pass (scheduled_at r) bodies,ok_bind]
  change Except.map _ ((settings [] >>= fun i => do markRecursion; return i).run t) = _
  rw [StateT.run_bind,settingsOk,ok_bind,StateT.run_bind,recursion last shallow]
  rfl

open Pipeline.Surface

theorem finish {plain st t}
    (accept : Residual false plain) (record : Residual true st)
    (translate : Tr.trFull st = .ok t)
    (discipline : Tr.disciplineOf st (SurfaceErase.file chosen.file.ast) capture.1.id.model = .ok ())
    (same : t.model.M = capture.2.1)
    (inventory : ∀ b c, _root_.Scope.Bound limits capture.1.graph capture.1.call b →
      Machine.produce capture.1.graph capture.1.id.model = some c →
      align capture.1 st t b c = .ok ()) :
    Established capture.1 capture.2.2 := by
  have front : Front.run capture.1.graph capture.1.id.model = .ok st := by
    unfold Front.run
    rw [record.accepts]
    rfl
  exact checked.establish accept.accepts front
    (Tr.accept_iff.mpr ⟨chosen.file,st,chosen.found,front,translate,discipline⟩) same inventory

#print axioms entered
#print axioms order
#print axioms recursion
#print axioms finish
run_cmd do
  for decl in [``entered, ``order, ``first_required, ``recursion, ``fork, ``rejectCycle, ``finish] do
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "unapproved dependency in {decl}"

end F0029.RustSearch.Kernel
