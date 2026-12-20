import SpecializationDiscoveryRelocation

/-! Production owns diagnostics. Only a completed check can be compared with discovery. An audit gap is never a program verdict. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

inductive Gap where
  | outside (reason : Stop)
  | references
  | queues
  | reads
  deriving Repr

inductive Resource where
  | first
  | second
  | checker (d : Diag)
  | traversal

inductive Outcome where
  | accepted (i : Inventory) (r : Execution)
  | rejected (d : Diag)
  | exhausted (resource : Resource)

def depthError (d : Diag) : Bool :=
  [limit.msg,"check: recursion deeper than checkDepth",
    "check: formula nests deeper than checkDepth","check: more than checkDepth units of files",
    "type nests too deeply"].contains d.msg

def diagnostic (d : Diag) : Outcome :=
  if depthError d then .exhausted (.checker d) else .rejected d

def reconcile (g : Graph) (name : String) (n : Nat) (r : Execution) : Except Gap Outcome :=
  match discover g name n with
  | .error .depth => .ok (.exhausted .traversal)
  | .error (.exhausted ..) => .error .queues
  | .error why => .error (.outside why)
  | .ok i =>
    if !referencesOK i r then .error .references
    else if !queuesOK g i r then .error .queues
    else if !i.work.jobs.all (jobOK i r.recording) then .error .reads
    else .ok (.accepted i r)

def assess (g : Graph) (name : String) (budget := checkDepth) : Except Gap Outcome :=
  match meteredSource g name with
  | none =>
    if budget < checkDepth then .error (.outside .source)
    else
      match checkModelInfo g name true false with
      | .error d => .ok (diagnostic d)
      | .ok _ => .error (.outside .source)
  | some src =>
    match execute (min budget checkDepth) src.start with
    | .error .first => .ok (.exhausted .first)
    | .error .second => .ok (.exhausted .second)
    | .error (.diagnostic d) => .ok (diagnostic d)
    | .ok r => reconcile g name budget r

/-- Never consult the unmetered fallback when the requested limit is smaller. -/
theorem unmetered_gap {g name n} (outside : meteredSource g name = none) (small : n < checkDepth) :
    assess g name n = .error (.outside .source) := by
  simp [assess,outside,small]

structure Agreement (g : Graph) (name : String) (n : Nat) (i : Inventory) (r : Execution) : Prop where
  extraction : Extracted g name n i
  execution : execute (min n checkDepth) i.source.start = .ok r
  production : checkModelInfo g name true false = .ok (r.info,r.recording)
  references : References i r
  queues : ∃ s, Queues g i r s
  reads : RecordedJobs i r.recording

def Sound (g : Graph) (name : String) (n : Nat) : Outcome → Prop
  | .accepted i r => Agreement g name n i r
  | .rejected d => checkModelInfo g name true false = .error d ∧ depthError d = false
  | .exhausted (.checker d) => checkModelInfo g name true false = .error d ∧ depthError d = true
  | .exhausted .first => ∃ src, meteredSource g name = some src ∧
      execute (min n checkDepth) src.start = .error .first
  | .exhausted .second => ∃ src, meteredSource g name = some src ∧
      execute (min n checkDepth) src.start = .error .second
  | .exhausted .traversal => discover g name n = .error .depth ∧
      ∃ result, checkModelInfo g name true false = .ok result

theorem diagnostic_sound {g name d} (h : checkModelInfo g name true false = .error d) (n) :
    Sound g name n (diagnostic d) := by
  cases e : depthError d <;> simp [diagnostic,e,Sound,h]

theorem reconcile_sound {g name n src r o} (input : meteredSource g name = some src)
    (run : execute (min n checkDepth) src.start = .ok r)
    (ok : reconcile g name n r = .ok o) : Sound g name n o := by
  have checked := execution_ok input run
  unfold reconcile at ok
  split at ok <;> try contradiction
  · cases ok
    exact ⟨by assumption,_,checked⟩
  rename_i _ i inventory
  iterate 3 (split at ok <;> try contradiction)
  cases ok
  rename_i refs queues reads
  simp at refs queues reads
  have x := extracted inventory
  rw [read_metered x.source] at input
  cases Option.some.inj input
  exact ⟨x,run,checked,references_sound refs,queues_sound queues,jobs_sound (List.all_eq_true.mpr reads)⟩

theorem assess_sound {g name n o} (ok : assess g name n = .ok o) : Sound g name n o := by
  unfold assess at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact diagnostic_sound (by assumption) _
  rename_i _ src input
  split at ok
  · cases ok; exact ⟨src,input,by assumption⟩
  · cases ok; exact ⟨src,input,by assumption⟩
  · cases ok; exact diagnostic_sound (execution_rejected (n := n) input (by assumption)) _
  · exact reconcile_sound input (by assumption) ok

theorem agreement {g name n i r} (ok : assess g name n = .ok (.accepted i r)) :
    Agreement g name n i r := assess_sound ok

theorem rejection {g name n d} (ok : assess g name n = .ok (.rejected d)) :
    checkModelInfo g name true false = .error d ∧
    Pipeline.Surface.Front.run g name = .error d.msg := by
  have h : checkModelInfo g name true false = .error d ∧ depthError d = false := assess_sound ok
  exact ⟨h.1,by rw [Pipeline.Surface.Front.run,checkModel,h.1]; rfl⟩

theorem exhausted_first {g name n} (ok : assess g name n = .ok (.exhausted .first)) :
    ∃ src errors s, meteredSource g name = some src ∧ before.run src.start = .ok (errors,s) ∧
      meter (min n checkDepth) [] ([],false) s = none := by
  obtain ⟨src,input,run⟩ := assess_sound ok
  unfold execute at run
  split at run <;> try solve | cases run
  split at run <;> try solve | cases run
  · exact ⟨src,_,_,input,by assumption,by assumption⟩
  iterate 3 (split at run <;> try solve | cases run)

theorem exhausted_second {g name n} (ok : assess g name n = .ok (.exhausted .second)) :
    ∃ src errors s d info t, meteredSource g name = some src ∧ before.run src.start = .ok (errors,s) ∧
      meter (min n checkDepth) [] ([],false) s = some (.ok d) ∧
      (between (errors ++ d.errors)).run d.state = .ok (info,t) ∧
      meter (min n checkDepth) [] ([],false) t = none := by
  obtain ⟨src,input,run⟩ := assess_sound ok
  unfold execute at run
  iterate 4 (split at run <;> try solve | cases run)
  · exact ⟨src,_,_,_,_,_,input,by assumption,by assumption,by assumption,by assumption⟩
  split at run <;> cases run

theorem exhausted_limit {g name which}
    (ok : assess g name checkDepth = .ok (.exhausted which))
    (queue : which = .first ∨ which = .second) : checkModelInfo g name true false = .error limit := by
  rcases queue with rfl|rfl <;> obtain ⟨src,input,run⟩ := assess_sound ok <;>
    rw [Nat.min_self] at run <;> rw [metered_reader input,Source.finish,← execute_eq,run] <;> rfl

theorem Agreement.front {g name n i r} (h : Agreement g name n i r) :
    Pipeline.Surface.Front.run g name = .ok r.recording := by
  rw [Pipeline.Surface.Front.run,checkModel,h.production]
  rfl

theorem Agreement.complete {g name n i r} (h : Agreement g name n i r) (a k) :
    (a,k) ∈ paths r.callersDone ↔ ∃ hit ∈ i.hits, hit.address = a ∧ hit.key i.defs = k := by
  rw [h.references.complete.mem_iff]
  simp only [Inventory.records,List.mem_map,Prod.mk.injEq]

/-- One production run and arbitrary catalog schedules retaining the site.
The environment, enclosing model constructor and translation fuel are common. -/
theorem independence {g name n i r} (ok : assess g name n = .ok (.accepted i r))
    {hit : Hit} (m : hit ∈ i.hits) :
    ∀ xs ys : List Hit, xs ⊆ i.hits → ys ⊆ i.hits → hit ∈ xs → hit ∈ ys →
    ∀ fuel ρ (plug : TypedTLA.Expr → Pipeline.Model),
      let k := hit.key i.defs
      translate r.recording k fuel = i.c.batch.code (schedule xs) k fuel ∧
      observeCode ρ plug (translate r.recording k fuel) =
        observeCode ρ plug (i.c.batch.code (schedule ys) k fuel) := by
  have h := agreement ok
  obtain ⟨f,hf,key⟩ := Hit.selected_key h.extraction m
  intro xs ys sx sy hx hy fuel ρ plug
  dsimp only
  rw [key]
  have member := List.mem_of_getElem? hf
  have eq := RecordedJobs.translation h.extraction h.reads (List.mem_map_of_mem m)
    member (schedule_sub sx) (List.mem_map_of_mem hx) fuel
  refine ⟨eq,?_⟩
  erw [eq]
  exact h.extraction.accepted.observations (schedule_sub sx) (schedule_sub sy)
    (p := hit.result.call) (q := hit.result.call) (List.mem_map_of_mem hx)
    (List.mem_map_of_mem hy) rfl member fuel ρ plug

/-- At the production budget even a scanner failure cannot hide a program
diagnostic. Pending exhaustion has its own branch before firstError. -/
theorem rejection_iff {g name d} :
    assess g name checkDepth = .ok (.rejected d) ↔
    checkModelInfo g name true false = .error d ∧ depthError d = false := by
  constructor
  · exact fun h => assess_sound h
  rintro ⟨h,ordinary⟩
  unfold assess
  cases input : meteredSource g name with
  | none => simp [h,diagnostic,ordinary]
  | some src =>
    rw [metered_reader input,Source.finish,← execute_eq] at h
    rw [Nat.min_self]
    cases run : execute checkDepth src.start with
    | ok => rw [run] at h; cases h
    | error stop =>
      rw [run] at h
      cases stop with
      | diagnostic err =>
        change Except.error err = Except.error d at h
        cases h
        simp [run,diagnostic,ordinary]
      | first | second =>
        change Except.error limit = Except.error d at h
        cases h
        contradiction

end Independence.Discovery
