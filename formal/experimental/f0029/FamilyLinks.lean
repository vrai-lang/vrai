import FamilyRefs

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

def source (hs : List Header) (p : Frame.Ref) :=
  hs.find? (fun h => headerKey h == key p)

def signature (ns : Names) (id : Nat) (hs : List Header) (p : Frame.Ref) :=
  (source hs p).map (fun h => Methods.callable ns id h.2)

def refs (h : Frame.Header) := h.init :: h.next :: h.invs

structure Targets (ns : Names) (id : Nat) (hs : List Header) (h : Frame.Header) : Prop where
  sites : ((refs h).map site).Nodup
  init : signature ns id hs h.init = some (.action [] (.def_ id))
  next : signature ns id hs h.next = some (.action [.def_ id] (.def_ id))
  invs : h.invs.map (signature ns id hs) = h.invs.map (fun _ => some (.fn [.def_ id] .bool))

theorem Targets.pred {ns id hs h} (a : Targets ns id hs h) (p) (mem : p ∈ h.invs) :
    signature ns id hs p = some (.fn [.def_ id] .bool) := by
  have hit := List.mem_map_of_mem (f := signature ns id hs) mem
  rw [a.invs] at hit
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hit
  exact eq.symm

theorem Targets.request {ns id hs h} (a : Targets ns id hs h) {p} (mem : p ∈ refs h) :
    ∃ c, signature ns id hs p = some c := by
  simp only [refs,List.mem_cons] at mem
  rcases mem with rfl | rfl | m
  · exact ⟨_,a.init⟩
  · exact ⟨_,a.next⟩
  · exact ⟨_,a.pred _ m⟩

theorem Tables.hit {s t ns id hs p c} (a : Tables ns id hs s t)
    (requested : signature ns id hs p = some c) :
    t.callables.get? (key p) = some c ∧
    t.fnDefs.get? (key p) = (source hs p).map (fun h => (h.2,0)) := by
  unfold signature at requested
  cases eq : source hs p with
  | none => rw [eq] at requested; contradiction
  | some h =>
    have found := List.find?_some (show hs.find? (fun m => headerKey m == key p) = some h from eq)
    have k : headerKey h = key p := eq_of_beq found
    obtain ⟨x,y⟩ := a.installed h (List.mem_of_find?_eq_some eq)
    rw [k] at x y
    rw [eq] at requested
    exact ⟨x.trans requested,y⟩

private theorem keep (st : St) (rs : List Frame.Ref) :
    let t := rs.foldl recordRef st
    t.model = st.model ∧ t.fnDefs = st.fnDefs ∧
    ∀ x ∉ rs.map site, t.resAt.get? x = st.resAt.get? x := by
  induction rs generalizing st with
  | nil => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨model,defs,rest⟩ := ih (recordRef st p)
    refine ⟨model,defs,?_⟩
    intro x hx
    simp only [List.map_cons,List.mem_cons,not_or] at hx
    exact (rest x hx.2).trans (by simp [recordRef,Std.HashMap.getElem?_insert,Ne.symm hx.1])

private theorem recorded (st : St) (rs : List Frame.Ref) (nd : (rs.map site).Nodup)
    (p : Frame.Ref) (mem : p ∈ rs) :
    (rs.foldl recordRef st).resAt.get? (site p) = some (.fn (key p)) := by
  induction rs generalizing st with
  | nil => contradiction
  | cons q qs ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ((keep (recordRef st p) qs).2.2 _ nd.1).trans (by simp [recordRef])
    exact ih _ nd.2 tail

def linked (st : St) (p : Frame.Ref) : Prop :=
  st.resAt.get? (site p) = some (.fn (key p)) ∧
  ∃ f, st.fnDefs.get? (key p) = some (f,0)

structure Resolved (hs : List Header) (h : Frame.Header) (s t : St) : Prop where
  run : (Check.lowerModel false).run s =
    .ok ({invariants := h.invs.map key, deadlock := h.deadlock},t)
  model : t.model = s.model
  reference : ∀ p ∈ refs h, linked t p ∧
    ∃ m, source hs p = some m ∧
      Pipeline.Surface.Tr.refFn t p.expr = .ok (m.2,0,key p)

/-- The body checker may change the expression tables. Model lowering
only needs the original declarations, model and an active root scope. -/
theorem resolve_all {ns id hs h s t u} (a : Tables ns id hs s t)
    (goals : Targets ns id hs h) (root : Root u)
    (calls : u.callables = t.callables) (defs : u.fnDefs = t.fnDefs)
    (entries : u.model.entries = h.entries)
    (one : h.more = []) (req : h.tail ≠ .plain) :
    Resolved hs h u (lowered id u h.init h.next h.invs) := by
  let start := {u with stateTy := some (.def_ id)}
  have run := lower root h entries one req
    (id := id) (by rw [calls]; exact (a.hit goals.init).1)
    (by rw [calls]; exact (a.hit goals.next).1)
    (fun p hp => by rw [calls]; exact (a.hit (goals.pred p hp)).1)
  refine ⟨run, (keep (after id u h.init h.next) h.invs).1, ?_⟩
  intro p hp
  let last := lowered id u h.init h.next h.invs
  have recd : last.resAt.get? (site p) = some (.fn (key p)) :=
    recorded start _ goals.sites _ hp
  obtain ⟨_,c⟩ := goals.request hp
  have defn := (a.hit c).2
  have eq : last.fnDefs = t.fnDefs :=
    (keep (after id u h.init h.next) h.invs).2.1.trans defs
  rw [← eq] at defn
  cases src : source hs p with
  | none => unfold signature at c; rw [src] at c; contradiction
  | some m =>
    rw [src] at defn
    refine ⟨⟨recd,m.2,defn⟩,m,rfl,?_⟩
    change Pipeline.Surface.Tr.refFn last p.expr = _
    unfold site at recd
    simp only [Pipeline.Surface.Tr.refFn,Pipeline.Surface.Tr.pathKey,Pipeline.Surface.Tr.refPath,
      Frame.Ref.expr,Bind.bind,Except.bind,pure,Except.pure,recd,defn]
    rfl

run_cmd F0029.Induction.audit ``resolve_all

end F0029.Family.Decl
