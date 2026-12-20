import SpecializationDiscoveryTraversal

/-! The model inventory is owned by #580. Here we only establish that no
selected setting can issue another generic request. Keep every entry and
refuse unsupported siblings. Do not replace the graph with a projection. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def passive : ModelEntry → Bool
  | .set _ (.mk (.path _) _) _ | .set _ (.mk (.bool _) _) _ => true
  | .set _ (.mk (.seq es) _) _ => es.all fun
    | .mk (.path _) _ => true
    | _ => false
  | _ => false

def ordinaryType (t : TypeExpr) := (bareName t).isSome || groundSyntax t

def ordinarySignature (f : FnItem) : Bool :=
  !f.isSpec && f.typeParams.isEmpty && ordinaryType f.ret &&
    f.params.all fun | .mk _ t _ => ordinaryType t

def allowedItem (s : St) (u : Nat) : Item → Bool
  | .use x => x.givens.isEmpty
  | .model _ => true
  | .fn f => ordinarySignature f
  | .struct t => t.derived.isEmpty && (if t.typeParams.isEmpty then
      t.fields.all (fun f => ordinaryType f.ty) else true)
  | .impl i =>
    let key := s.units[u]!.pre ++ i.ty.text
    i.traitPath.isNone && i.traitArgs.isEmpty && i.bounds.isEmpty &&
    (if s.genericStructs.contains key then
      !i.typeParams.isEmpty && i.items.all fun f =>
        match callableSites s u f with
        | .ok [] => true
        | _ => false
    else i.typeParams.isEmpty && i.tyArgs.isEmpty && i.items.all ordinarySignature)
  | _ => false

def scope (s : St) : Bool :=
  s.model.entries.all passive && s.genericTypes.isEmpty && s.builtinImpls.isEmpty &&
  s.monoTypes.isEmpty && s.pending.isEmpty && s.monoDone.isEmpty &&
  (List.range s.units.size).all fun u => s.units[u]!.file.items.all (allowedItem s u)

structure Hit where
  visit : Visit
  result : Occurrence

def Hit.calls (h : Hit) : List Call :=
  if h.visit.probe then [h.result.call,h.result.call] else [h.result.call]

def locate (s : St) (ds : List Definition) (v : Visit) : Option Hit :=
  (occurrence s ds v.site).map (Hit.mk v)

structure Inventory where
  source : Source
  defs : List Definition
  hits : List Hit

def Inventory.c (i : Inventory) := catalog i.defs
def Inventory.calls (i : Inventory) := i.hits.map (·.result.call)
def Inventory.requests (i : Inventory) := i.hits.flatMap Hit.calls
def Inventory.work (i : Inventory) := i.c.plan i.calls
def Inventory.first (i : Inventory) := i.c.rounds i.calls

/-- A poll remains necessary in the second drain even without settings
that trigger specialization. The bound applies separately to each drain. -/
def Inventory.check (i : Inventory) (budget : Nat) : Except Stop Inventory :=
  if !Infer.accepts i.c i.calls then .error .outsideSelector
  else if i.first ≤ min budget checkDepth ∧ 1 ≤ min budget checkDepth then .ok i
  else .error (.exhausted i.first 1)

def discover (g : Graph) (name : String) (budget := checkDepth) : Except Stop Inventory := do
  let some src := read g name | throw .source
  let .ok (_,s) := declare.run src.start | throw .declarations
  unless scope s do throw .unsupported
  let some ds := definitions g s | throw .unsupported
  let vs ← visits s
  let some hs := vs.mapM (locate s ds) | throw .resolution
  Inventory.check ⟨src,ds,hs⟩ budget

structure Extracted (g : Graph) (name : String) (budget : Nat) (i : Inventory) : Prop where
  source : read g name = some i.source
  traversal : ∃ s vs, declare.run i.source.start = .ok ((),s) ∧ scope s = true ∧
    definitions g s = some i.defs ∧ visits s = .ok vs ∧ vs.mapM (locate s i.defs) = some i.hits
  test : Infer.accepts i.c i.calls = true
  accepted : Accepted i.c i.calls
  room : i.first ≤ budget ∧ 1 ≤ budget

theorem check_inventory {i budget j} (ok : Inventory.check i budget = .ok j) :
    i = j ∧ Infer.accepts i.c i.calls = true ∧ Accepted i.c i.calls ∧ i.first ≤ budget ∧ 1 ≤ budget := by
  unfold Inventory.check at ok
  split at ok <;> try contradiction
  rename_i test
  split at ok <;> try contradiction
  rename_i fits
  cases ok
  simp at test
  exact ⟨rfl,test,⟨Infer.sound test,Nat.le_trans fits.1 (Nat.min_le_right ..)⟩,
    Nat.le_trans fits.1 (Nat.min_le_left ..),Nat.le_trans fits.2 (Nat.min_le_left ..)⟩

theorem extracted {g name budget i} (ok : discover g name budget = .ok i) :
    Extracted g name budget i := by
  unfold discover at ok
  split at ok <;> try contradiction
  rename_i src file
  split at ok <;> try contradiction
  rename_i _ _ s dec
  cases h : scope s <;> simp only [h, Bool.false_eq_true,↓reduceIte] at ok
  · contradiction
  split at ok <;> try contradiction
  rename_i ds defs
  cases v : visits s with
  | error => simp [v,Bind.bind,Except.bind] at ok
  | ok vs =>
    simp only [v,Bind.bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i hs hits
    obtain ⟨rfl,test,good,room⟩ := check_inventory ok
    exact ⟨file,⟨s,vs,dec,h,defs,v,hits⟩,test,good,room⟩

theorem next_twice (p : Plan) (r : Spec) : (p.next r).next r = p.next r := by
  cases hit : p.seen.lookup r.id <;> simp [Plan.next,hit,Plan.add]

/-- Equality of the whole plan, including the allocation order and every
method job, not merely equality of the number of distinct owners. -/
theorem probes (i : Inventory) : i.c.plan i.requests = i.work := by
  suffices ∀ (hs : List Hit) (p : Plan),
      (hs.flatMap Hit.calls).foldl (fun p q => p.next (i.c.spec q)) p =
      (hs.map (·.result.call)).foldl (fun p q => p.next (i.c.spec q)) p from this i.hits {}
  intro hs
  induction hs with
  | nil => intro; rfl
  | cons h hs ih =>
    intro p
    cases e : h.visit.probe <;> simp [Hit.calls,e,next_twice,ih]

theorem Extracted.planned {g name budget i} (h : Extracted g name budget i) :
    (i.c.plan i.requests).Sound i.c (fun q => q ∈ i.calls) ∧
    ∀ k, ((i.c.plan i.requests).seen.lookup k).isSome = true ↔
      ∃ q ∈ i.calls, k = (i.c.spec q).id := by
  rw [probes]
  exact h.accepted.selectors.planned i.calls (fun _ m => m)

theorem Extracted.reader {g name budget i} (h : Extracted g name budget i) :
    checkModelInfo g name true false = i.source.finish :=
  Discovery.reader h.source

theorem Extracted.each {g name budget i} (h : Extracted g name budget i) :
    ∃ s, declare.run i.source.start = .ok ((),s) ∧
      visits s = .ok (i.hits.map Hit.visit) ∧
      ∀ hit ∈ i.hits, occurrence s i.defs hit.visit.site = some hit.result := by
  obtain ⟨s,vs,dec,_,_,v,hs⟩ := h.traversal
  suffices ∀ (xs : List Visit) (ys : List Hit), xs.mapM (locate s i.defs) = some ys →
      xs = ys.map Hit.visit ∧ ∀ hit ∈ ys, occurrence s i.defs hit.visit.site = some hit.result by
    obtain ⟨eq,all⟩ := this vs i.hits hs
    exact ⟨s,dec,by rw [v,eq],all⟩
  intro xs
  induction xs with
  | nil => intro ys e; cases Option.some.inj e; simp
  | cons x xs ih =>
    intro ys e
    rw [List.mapM_cons] at e
    obtain ⟨a,first,next⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨b,tail,out⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj out
    obtain ⟨o,found,rfl⟩ := Option.map_eq_some_iff.mp first
    obtain ⟨eq,all⟩ := ih b tail
    refine ⟨by rw [List.map_cons,← eq],?_⟩
    intro hit m
    rcases List.mem_cons.mp m with rfl|rest
    · exact found
    · exact all _ rest

end Independence.Discovery
