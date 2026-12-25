import FamilySegments
import FamilyReaders

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check Pipeline.Surface
open Pipeline.Surface.Tr.Fragment (Header)

def selectedBehavior (i n : Frame.Ref) (a b : Header) : Tr.Behavior :=
  ⟨0,i.owner.text,(a.2,0,key i),(b.2,0,key n)⟩

/-- The production action reader succeeds with the declarations from the
export. The two lookups use recorded resolutions even with effects cleared. -/
theorem behavior_ok {st : St} {h : Frame.Input} (read : Reads st h)
    {a b : Header} (fx : st.effects = [])
    (ir : st.resAt.get? (site h.init) = some (.fn (key h.init)))
    (nr : st.resAt.get? (site h.next) = some (.fn (key h.next)))
    (ia : st.fnDefs.get? (key h.init) = some (a.2,0))
    (nb : st.fnDefs.get? (key h.next) = some (b.2,0)) :
    Tr.behaviorOf st = .ok (selectedBehavior h.init h.next a b) := by
  have i := read.init
  have n := read.next
  simp only [Tr.setting, Tr.entriesOf, read.expanded, Except.toOption, Option.map,
    Option.getD] at i n
  unfold site at ir nr
  simp only [Tr.behaviorOf,read.expanded,Bind.bind,Except.bind,i,n,read.initialPath,read.stepPath,
    path, pure, Except.pure,ir,nr,ia,nb,fx]
  rfl

run_cmd Induction.audit ``behavior_ok

theorem layout_eq {u v : St} (types : u.types = v.types)
    (opaqueEq : u.opaqueTys = v.opaqueTys) (d : Nat) :
    (∀ t, Front.lay u d t = Front.lay v d t) ∧
    (∀ ts, Front.layAll u d ts = Front.layAll v d ts) ∧
    (∀ cs, Front.layCtors u d cs = Front.layCtors v d cs) := by
  induction d with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | succ d ih =>
    obtain ⟨a,b,c⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro t
      cases t <;> simp only [Front.lay,types,opaqueEq,a,b,c]
    · intro ts
      cases ts <;> simp only [Front.layAll,a,b]
    · intro cs
      cases cs <;> simp only [Front.layCtors,b,c]

theorem layout_state {w : St} {id S} (ty : w.stateTy = some (.def_ id))
    (layout : Front.lay w Front.layDepth (.def_ id) = some S) :
    Tr.stateOf w = .ok (.def_ id,S) := by
  unfold Tr.stateOf
  rw [ty]
  dsimp only
  rw [layout]
  rfl

theorem layout_from {t w : St} {id S} (ty : w.stateTy = some (.def_ id))
    (types : w.types = t.types) (op : w.opaqueTys = t.opaqueTys)
    (layout : Front.lay t Front.layDepth (.def_ id) = some S) :
    Tr.stateOf w = .ok (.def_ id,S) :=
  layout_state ty (((layout_eq types op Front.layDepth).1 _).trans layout)

theorem keep_layout (rs : List Frame.Ref) (u : St) :
    let v := rs.foldl recordRef u
    v.stateTy = u.stateTy ∧ v.types = u.types ∧ v.opaqueTys = u.opaqueTys := by
  induction rs generalizing u with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p ps ih => exact ih (recordRef u p)

def clearEffects (s : St) : St := {s with effects := []}

theorem after_layout (u : St) (id : Nat) (i n : Frame.Ref) :
    let v := after id u i n
    v.stateTy = some (.def_ id) ∧ v.types = u.types ∧ v.opaqueTys = u.opaqueTys := by
  exact ⟨rfl,rfl,rfl⟩

theorem state_ok {id : Nat} {t : St} {i n : Frame.Ref} {rs : List Frame.Ref}
    {S : TypedTLA.Ty} (l : Log) (layout : Front.lay t Front.layDepth (.def_ id) = some S) :
    let v := lowered id (putLog t l) i n rs
    Tr.stateOf (clearEffects v) = .ok (.def_ id,S) := by
  let v := lowered id (putLog t l) i n rs
  let w := clearEffects v
  have a := keep_layout rs (after id (putLog t l) i n)
  have b := after_layout (putLog t l) id i n
  exact layout_from (w := w) (t := t) (id := id) (a.1.trans b.1)
    (a.2.1.trans b.2.1) (a.2.2.trans b.2.2) layout

run_cmd Induction.audit ``state_ok

end F0029.Family.Decl
