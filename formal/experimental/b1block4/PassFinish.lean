import PassCall

namespace B1.V1.Pass
open Surface F0029

variable {base l k : Machine.Layout} {xs : List Entry}

-- Running the exact first-pass step on a built prefix has no pending
-- entries. A common list and base thus determine a unique layout.
private theorem Built.resume (b : Built base xs l) (fs : List FnItem) :
    first base (xs.map Entry.fn ++ fs) = first l fs := by
  induction b generalizing fs with
  | empty => rfl
  | @add pre prev a f _ hit _ ih =>
    rw [List.map_append,List.append_assoc,ih]
    have one : step a.fn (prev,[]) = .ok (.yield (push prev f,[])) := by
      simp [step,hit]; rfl
    rw [List.map_singleton,List.singleton_append,first,List.forIn_cons,one]
    rfl

theorem Built.unique (b : Built base xs l) (other : Built base xs k) : l = k := by
  have eq := (b.resume []).symm.trans (other.resume [])
  change Except.ok (ε := Machine.Stop) (l,([] : List FnItem)) = .ok (k,[]) at eq
  exact (Prod.mk.inj (Except.ok.inj eq)).1

-- Recover the induction step at any reachable cut of the constructed
-- chain. No lookup on the completed producer is used as a premise.
theorem Built.compile (built : Built base xs l) : Compile base xs := by
  induction built with
  | empty => intro pre a rest k eq; simp at eq
  | @add pre prev a f earlier hit key ih =>
    intro left e rest k split before r scope
    rcases List.append_eq_append_iff.mp split with ⟨ys,eq,last⟩ | ⟨ys,eq,last⟩
    · cases ys with
      | nil =>
        rw [List.append_nil] at eq
        subst left
        cases last
        cases earlier.unique before
        exact ⟨_,hit,key⟩
      | cons y ys => simp at last
    · cases ys with
      | nil =>
        rw [List.append_nil] at eq
        subst left
        cases last
        cases earlier.unique before
        exact ⟨_,hit,key⟩
      | cons y ys =>
        obtain ⟨rfl,_⟩ := List.cons.inj last
        exact ih left e ys k eq before r scope

-- Retain the whole source item and function at a fixed key. A cost
-- comparison alone cannot distinguish two bodies of the same size.
structure Listed (ctx : SourceSem.Ctx) (xs : List Entry) (last : Machine.Layout)
    (a : Entry) (prior : Machine.Layout) (code : Machine.Function) : Prop where
  original : SourceSem.function? ctx a.key = some a.fn
  lexical : (signatures xs).find? (·.1.name == a.key) = some a.signature
  cost : (table xs).lookup a.key = some a.size
  resolved : Machine.resolveValue prior false a.fn = some code
  name : code.key = a.key
  found : last.functions.find? (·.key == a.key) = some code

variable {g : Graph} {c : Scope.Invocation} {h : Header} {q : Candidate}
  {ctx : SourceSem.Ctx} {starts} {a b : Entry} {prior last : Machine.Layout}
  {code : Machine.Function}

theorem Source.listed (s : Source g c h q xs)
    (ready : SourceSem.load g c.model = .ready ctx starts)
    (done : Finished base xs (globals h.items) last)
    (mem : a ∈ xs) (hit : Machine.resolveValue prior false a.fn = some code)
    (key : code.key = a.key) (present : code ∈ last.functions) :
    Listed ctx xs last a prior code := by
  have lookup := found Machine.Function.key (by rw [done.built.keys]; exact s.unique) present
  rw [key] at lookup
  exact ⟨s.lookup ready mem,signature s.unique mem,prices s.unique mem,hit,key,lookup⟩

-- Both entries are present after the production mapM. Keep the same
-- compiled leaf as the one seen by the application in the caller.
theorem Prepared.listed {pre u qs t}
    (p : Prepared base l ctx pre b a u prior qs)
    (s : Source g c h q (pre ++ [b])) (ready : SourceSem.load g c.model = .ready ctx starts)
    (done : Finished base (pre ++ [b]) (globals h.items) (push l (b.code t)))
    (compiled : Compiled l ctx b u t) :
    Listed ctx (pre ++ [b]) (push l (b.code t)) b l (b.code t) ∧
    ∃ f, Listed ctx (pre ++ [b]) (push l (b.code t)) a prior f ∧
      l.functions.find? (·.key == u.id.text) = some f := by
  refine ⟨s.listed ready done (by simp) (Leaf.resolved compiled.declaration) rfl
    (by simp [push]),?_⟩
  obtain ⟨left,right,eq,_⟩ := p.origin
  have mem : a ∈ pre ++ [b] := by rw [eq]; simp
  obtain ⟨_,_,args⟩ := parameterWitness (s.ordered.mem mem).params
  obtain ⟨_,_,_,read,_⟩ := p.valid.compile args ctx (fun _ => none) p.declaration.1
    (n := SourceSem.budget) (by
      have := p.declaration.2
      change 2 * a.size.expanded ≤ _
      omega) 0 (fun _ => none)
  have hit := Leaf.resolved read
  have entry : l.functions.find? (·.key == u.id.text) =
      Machine.resolveValue prior false a.fn :=
    (p.link ⟨[],none,[]⟩ (fun _ => none) 0 0 (fun _ => none)).entry
  have earlier := entry.trans hit
  exact ⟨_,s.listed ready done mem hit rfl
    (List.mem_append_left _ (List.mem_of_find?_eq_some earlier)),earlier⟩

end B1.V1.Pass
