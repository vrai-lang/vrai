import B1LoadDecls

namespace B1.V1.LoadProof
open Surface F0029 SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {u : Frame.Input} {f : FnItem}
open SourceSem (Res opt pair indexed mapM')

abbrev Request := _root_.Scope.RequestOcc × FnItem

def request (h : Header) (p : Nat × Expr) : Res Request := do
  let (o,mem) ← opt "invariant path" (pair p.2)
  if o.text ≠ h.state.name.text then .gap (.frame "invariant owner") else
  let fn ← opt ("method " ++ mem.text) (find h mem.text)
  pure (⟨.invariants,2,p.1,p.2⟩,fn)

def frame (h : Header) (w : Written) (i n : FnItem) (rs : List Request) : SourceSem.Frame :=
  ⟨h.file,[],[],[],[],[],[],h.state,h.methods,globals h.items,i,n,[],rs,policyId w.policy⟩

private theorem bindOk {α β} (a : α) (k : α → Res β) :
    (Res.ok a >>= k) = k a := rfl

variable {w : Written} {i n : FnItem}

-- Factor the reader at its ordered request traversal. All previous
-- work is discharged, including the scan of declarations without callers.
theorem reader (s : Formed g c h q) (room : Within q.cost) (o : InOrder h w)
    (init : find h h.init = some i) (next : find h h.next = some n)
    {rs} (requests : mapM' (request h) (indexed 0 w.xs) = .ok rs) :
    SourceSem.readFrame g c.model = .ok (frame h w i n rs) := by
  have t := tables s
  obtain ⟨state,methods⟩ := declarations s
  rw [SourceSem.readFrame,(Pass.original s).1,bindOk]
  dsimp only
  rw [t.read,bindOk,(raw s).select,bindOk]
  rw [o.read,bindOk]
  erw [t.consts,SourceSem.mapM',bindOk,t.variants,t.ctors,t.aliases,t.types]
  have first : opt "init" (SourceSem.setting h.selected.entries "init") =
      .ok (w.init.expr,w.first.span) := by rw [o.original]; rfl
  have second : opt "next" (SourceSem.setting h.selected.entries "next") =
      .ok (w.next.expr,w.step.span) := by rw [o.original]; rfl
  rw [first,bindOk,second,bindOk]
  have ref (why : String) (r : Frame.Ref) : opt why (pair r.expr) = .ok (r.owner,r.member) := rfl
  simp only [ref,bindOk,o.init.1,o.next.1,o.init.2,o.next.2,ne_eq,not_true_eq_false,↓reduceIte]
  unfold stateOf at state
  unfold methodsOf at methods
  erw [state,methods]
  have given : ((indexed 0 h.selected.entries).filterMap fun
    | (j,.const k v _) => some (k.text,j,v) | _ => none) = [] := by
    rw [o.original,Written.entries]; cases w.policy <;> rfl
  have domains : (h.selected.entries.filterMap fun
    | .atoms k xs _ => some (k.text,xs.map (·.text)) | _ => none) = [] := by
    rw [o.original,Written.entries]; cases w.policy <;> rfl
  have scan := PreLoad.scan s room
  have nat := signatures s
  unfold PreLoad.bodies at scan
  unfold globals natSignature at nat
  erw [given,domains,List.map_nil,List.append_nil,opt,bindOk,scan,nat]
  unfold find at init next
  simp only [init,next,opt,bindOk]
  rw [o.original,Written.entries]
  unfold frame
  cases w.policy <;>
    change (mapM' (request h) (indexed 0 w.xs) >>= fun xs =>
      Res.ok (SourceSem.Frame.mk h.file [] [] [] [] [] [] h.state h.methods
        (globals h.items) i n [] xs _)) = _ <;>
    rw [requests,bindOk] <;> rfl

-- Preserve both selected references and both reader lookups, even
-- though only init is executed by the loader.
structure Selected (g : Graph) (c : _root_.Scope.Invocation) (h : Header)
    (w : Written) (u : Frame.Input) (i n : FnItem) : Prop where
  input : Input g c h u w
  entry : SourceSem.entryItems g = .ok (h.file,h.items)
  items : SourceSem.itemsRead h.items = .ok ()
  model : SourceSem.selectModel c.model h.items = .ok h.selected
  entries : SourceSem.entriesRead h.selected.entries = .ok ()
  init : find h h.init = some i
  next : find h h.next = some n
  first : find h u.init.member.text = some i
  step : find h u.next.member.text = some n
  read : ∀ {rs}, mapM' (request h) (indexed 0 w.xs) = .ok rs →
    SourceSem.readFrame g c.model = .ok (frame h w i n rs)

theorem selected (s : Formed g c h q) (room : Within q.cost) :
    ∃ w u i n, Selected g c h w u i n := by
  obtain ⟨w,o⟩ := inOrder s
  obtain ⟨u,inp⟩ := input s o
  obtain ⟨i,n,init,next⟩ := actions s
  exact ⟨w,u,i,n,inp,(Pass.original s).1,(tables s).read,(raw s).select,o.read,init,next,
    by rw [inp.aligned.init.2,init],by rw [inp.aligned.next.2,next],reader s room o init next⟩

#print axioms reader
#print axioms selected

end B1.V1.LoadProof
