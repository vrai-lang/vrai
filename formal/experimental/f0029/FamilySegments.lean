import FamilyChoices

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)
open Pipeline.Surface.Tr.Fragment (checkBody)

/-- A segment of the declaration list. Recordings accumulate in source
order. The graph argument can be computed without reducing a hash map. -/
structure Segment (ns : Names) (id : Nat) (t : St) (hs : List Header) where
  sites : List Site
  outgoing : String → List String
  summary : Summary
  run : ∀ l, sites.Nodup → Free l sites → ∃ u,
    Visits ns id t hs l u ∧ Tracks summary l u ∧
    (∀ x ∉ sites, u.types.get? x = l.types.get? x) ∧
    ∀ x, u.refs.getD x [] = l.refs.getD x [] ++ outgoing x

def Segment.empty {ns id t} : Segment ns id t [] where
  sites := []
  outgoing := fun _ => []
  summary := some (fun a => a)
  run := by
    intro l _ _
    exact ⟨l,.nil _,tracked rfl,fun _ _ => rfl,fun _ => by simp⟩

def Segment.single {ns id t h}
    (d : Derivation (enterBody ns id h t) (headerKey h)
      (context ns id h).scopes (checkBody id h.2)) :
    Segment ns id t [h] where
  sites := d.sites
  summary := d.summary
  outgoing := fun x => if headerKey h = x then d.calls else []
  run := by
    intro l nd fresh
    obtain ⟨u,body,delta⟩ := d.run l nd fresh
    obtain ⟨recording,delta⟩ := withNotes.mp delta
    exact ⟨u,.cons body (.nil _),recording,delta.types,delta.graph⟩

def Segment.join {ns id t xs ys} (a : Segment ns id t xs) (b : Segment ns id t ys) :
    Segment ns id t (xs ++ ys) where
  sites := a.sites ++ b.sites
  summary := sequence a.summary b.summary
  outgoing := fun x => a.outgoing x ++ b.outgoing x
  run := by
    intro l nd fresh
    obtain ⟨nd₁,nd₂,sep⟩ := List.nodup_append.mp nd
    obtain ⟨m,first,f,ty,graph⟩ := a.run l nd₁ (fun x hx => fresh x (List.mem_append_left _ hx))
    have next : Free m b.sites := by
      intro x hx
      rw [ty x (fun h => sep x h x hx rfl)]
      exact fresh x (List.mem_append_right _ hx)
    obtain ⟨u,tail,g,more,rest⟩ := b.run m nd₂ next
    refine ⟨u,first.append tail,f.thenDo g,?_,?_⟩
    · intro x hx
      simp only [List.mem_append,not_or] at hx
      exact (more x hx.2).trans (ty x hx.1)
    · intro x
      rw [rest,graph,List.append_assoc]

theorem Segment.recordings {ns id t hs} (a : Segment ns id t hs)
    (empty : t.refs = {}) (free : Free (capture t) a.sites) (nd : a.sites.Nodup) :
    ∃ u, Visits ns id t hs (capture t) u ∧ Tracks a.summary (capture t) u ∧
      ∀ x, u.refs.getD x [] = a.outgoing x := by
  obtain ⟨u,checked,tracking,_,graph⟩ := a.run (capture t) nd free
  exact ⟨u,checked,tracking,fun x => by rw [graph]; simp [capture,empty]⟩


theorem Segment.replay {ns id t hs} (a : Segment ns id t hs)
    (empty : t.refs = {}) (free : Free (capture t) a.sites) (nd : a.sites.Nodup) :
    ∃ u, Visits ns id t hs (capture t) u ∧ ∀ x, u.refs.getD x [] = a.outgoing x := by
  obtain ⟨u,checked,_,graph⟩ := a.recordings empty free nd
  exact ⟨u,checked,graph⟩

run_cmd Induction.audit ``Segment.single
run_cmd Induction.audit ``Segment.join
run_cmd Induction.audit ``Segment.recordings
run_cmd Induction.audit ``Segment.replay

def Segment.action {ns id t caller} (h : Header)
    (act : h.2.kind = .action) (keyEq : headerKey h = caller)
    (proof : Derivation (enterBody ns id h t) caller (enterBody ns id h t).body.scopes
      (stepBlockAt checkDepth h.2.body (.def_ id))) : Segment ns id t [h] where
  sites := proof.sites
  summary := proof.summary
  outgoing := fun x => if headerKey h = x then proof.calls else []
  run := by
    intro l nd free
    obtain ⟨u,v,d⟩ := action_recording act proof l nd free
    obtain ⟨recording,d⟩ := withNotes.mp d
    exact ⟨u,v,recording,d.types,fun x => by rw [d.graph,keyEq]⟩

run_cmd Induction.audit ``Segment.action

end F0029.Family.Decl
