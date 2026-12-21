import B1LoadEntries

namespace B1.V1.LoadProof
open Surface F0029 SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {u : Frame.Input} {f : FnItem}
variable {w : Written}
open _root_.Scope (RequestOcc)

-- Name resolution uses the original methods. The schedule affects only
-- the lexical walk that showed that the two names are present.
def find (h : Header) (n : String) := h.methods.find? (·.name.text = n)

private theorem present {n : String} (m : (h.methods.map (·.name.text)).contains n = true) :
    ∃ f, find h n = some f := by
  obtain ⟨f,mem,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp m)
  exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨f,mem,by simp⟩)

theorem actions (s : Formed g c h q) :
    ∃ i n, find h h.init = some i ∧ find h h.next = some n := by
  have lex := s.lexical
  unfold Lex.resolveAll at lex
  simp only [bind,Option.bind_eq_some_iff,guard_ok] at lex
  obtain ⟨_,_,_,nd,_⟩ := lex
  obtain ⟨before,last⟩ := Bool.and_eq_true_iff.mp nd
  obtain ⟨i,init⟩ := present (h := h) (Bool.and_eq_true_iff.mp before).2
  obtain ⟨n,next⟩ := present (h := h) last
  exact ⟨i,n,init,next⟩

def resolve (h : Header) (o : RequestOcc) : Option Site := do
  let (_,n,_) ← keyPath o.expr
  let [f] := h.methods.filter (·.name.text == n.text) | none
  site h.inv.bounded h.state.name.text o f

theorem layout (s : Formed g c h q) :
    q.reading.layout.file = h.file ∧
    q.reading.layout.binding = _root_.Scope.Binding.ofInventory .engineLinked c h.inv ∧
    h.inv.invariants.mapM (resolve h) = some q.reading.layout.sites := by
  have hit := s.layout
  unfold Header.layout at hit
  simp only [bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,rows,ok,last⟩ := hit
  have eq := Option.some.inj last
  rw [← eq]
  exact ⟨rfl,rfl,ok⟩

structure Resolved (h : Header) (o : RequestOcc) (r : Frame.Ref) (f : FnItem) : Prop where
  written : o.expr = r.expr
  owner : r.owner.text = h.state.name.text
  unique : h.methods.filter (·.name.text == r.member.text) = [f]
  lookup : find h r.member.text = some f

theorem resolved {o : RequestOcc} {a : Site} (hit : resolve h o = some a) :
    ∃ r f, Resolved h o r f ∧ site h.inv.bounded h.state.name.text o f = some a := by
  obtain ⟨⟨x,y,p⟩,path,hit⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at hit
  split at hit <;> try contradiction
  next f eq =>
    have check := hit
    unfold site at check
    rw [path] at check
    obtain ⟨_,check',check⟩ := Option.bind_eq_some_iff.mp check
    cases check'
    dsimp only at check
    obtain ⟨_,guard,_⟩ := Option.bind_eq_some_iff.mp check
    have owner := eq_of_beq (Bool.and_eq_true_iff.mp (guard_ok.mp guard)).1
    have found : find h y.text = some f := by
      unfold find
      have same : (fun k : FnItem => decide (k.name.text = y.text)) =
          (fun k => k.name.text == y.text) := by funext k; apply Bool.eq_iff_iff.mpr; simp
      rw [← List.head?_filter,same,eq]
      rfl
    unfold keyPath at path
    split at path <;> try contradiction
    rename_i i j pos sp e
    cases path
    exact ⟨⟨_,_,_,sp⟩,f,⟨e,owner,eq,found⟩,hit⟩

private theorem refs {es : List Expr} (paths : ∀ e ∈ es, ∃ r : Frame.Ref, e = r.expr) :
    ∃ rs : List Frame.Ref, es = rs.map Frame.Ref.expr := by
  induction es with
  | nil => exact ⟨[],rfl⟩
  | cons a as ih =>
    obtain ⟨r,rfl⟩ := paths a List.mem_cons_self
    obtain ⟨rs,rfl⟩ := ih (fun e m => paths e (List.mem_cons_of_mem _ m))
    exact ⟨r :: rs,rfl⟩

theorem paths (s : Formed g c h q) (o : InOrder h w) :
    ∃ rs : List Frame.Ref, w.xs = rs.map Frame.Ref.expr := by
  apply refs
  intro e mem
  have orig := _root_.Scope.elemsOf_expr .invariants 2 w.xs
  rw [← o.invariants] at orig
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (orig.symm ▸ mem :
    e ∈ h.inv.invariants.map (·.expr))
  obtain ⟨_,_,read⟩ := PreLoad.mapped (layout s).2.2 ma
  obtain ⟨r,_,ok,_⟩ := resolved read
  exact ⟨r,ok.written⟩

def Written.tail (w : Written) (rs : List Frame.Ref) : Frame.Tail :=
  match w.policy with
  | none => .named w.prop rs w.listSpan
  | some (key,flag) => .explicit w.prop rs w.listSpan key true flag

def Written.input (w : Written) (rs : List Frame.Ref) : Frame.Input :=
  ⟨[],[],w.first,w.init,w.step,w.next,.absent,w.tail rs⟩

theorem parse {rs} (eq : w.xs = List.map Frame.Ref.expr rs) :
    Frame.parseInput w.entries = some (w.input rs) := by
  have read := (Frame.refs_iff (rs := rs)).mpr eq
  unfold Written.entries Written.input Written.tail
  cases w.policy <;> simp [Frame.parseInput,Frame.domains,Frame.bindings,Frame.readClaims,
    Frame.readTail,extra,Frame.Slot.entry,Frame.ref?,Frame.Ref.expr,guard,read,Except.toOption]

structure Input (g : Graph) (c : _root_.Scope.Invocation) (h : Header)
    (u : Frame.Input) (w : Written) : Prop where
  order : InOrder h w
  select : Frame.selectInput g c.model = some u
  entries : u.entries = h.selected.entries
  aligned : SetupProof.Aligned h u
  refs : u.invs.map Frame.Ref.expr = w.xs
  init : u.init = w.init
  next : u.next = w.next

theorem input (s : Formed g c h q) (o : InOrder h w) : ∃ u, Input g c h u w := by
  obtain ⟨rs,es⟩ := paths s o
  have p := parse es
  refine ⟨w.input rs,o,by rw [(raw s).input,o.original,p],
    (Frame.input_exact p).symm.trans o.original.symm,⟨rfl,rfl,o.init,o.next⟩,?_,rfl,rfl⟩
  unfold Frame.Input.invs Written.input Written.tail
  cases w.policy <;> exact es.symm

#print axioms input

end B1.V1.LoadProof
