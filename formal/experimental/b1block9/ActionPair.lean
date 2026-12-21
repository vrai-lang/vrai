import ActionRunBlock

namespace B1.V1.Actions
open Surface F0029 Receiver Strict SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {f : FnItem} {env : Lex.Env} {ctx : SourceSem.Ctx} {l : Machine.Layout}

-- Keys select original declarations, never positions in the request
-- list. Keep the guard on empty parameters visible to Pass.remaining.
def Pair (h : Header) (ctx : SourceSem.Ctx) (u : Frame.Input)
    (last : Machine.Layout) (i j : FnItem) : Prop :=
  select h u.init.member.text = some i ∧ select h u.next.member.text = some j ∧
  i.params = [] ∧ j.params = [] ∧
  ∀ ms hs, ∃ init next,
    Start (columns h.state) ctx (unscoped last ms) hs i init ∧
    Transition (columns h.state) ctx (unscoped last ms) hs j next

def BuiltPair (g : Graph) (c : _root_.Scope.Invocation) (h : Header) (q : Candidate)
    (ctx : SourceSem.Ctx) (u : Frame.Input) (i j : FnItem) : Prop :=
  ∃ xs last, Pass.Source g c h q xs ∧
    Pass.Finished (base h.state) xs (globals h.items) last ∧
    Machine.resolveInline h.items u =
      Pass.remaining u h.methods last (packed (columns h.state)) (generated h.state) ∧
    Pair h ctx u last i j

-- Both runBlock derivations use the same completed globals and the
-- same arbitrary tables. Neither table is assumed to have been built.
theorem roots {u starts}
    (s : Formed g c h q) (bound : Within q.cost)
    (load : SourceSem.load g c.model = .ready ctx starts)
    (state : ctx.frame.state = h.state) (aligned : SetupProof.Aligned h u) :
    ∃ i j, BuiltPair g c h q ctx u i j := by
  obtain ⟨_,xs,last,src,done,_,remaining,world⟩ := production s bound load state aligned
  obtain ⟨i,j,init,next⟩ := selected s
  refine ⟨i,j,xs,last,src,done,remaining,by rw [aligned.init.2]; exact init,
    by rw [aligned.next.2]; exact next,(initialRead s init).1.params,
    (nextRead s next).1.params,?_⟩
  intro ms hs
  obtain ⟨ci,wi⟩ := world ms false
  obtain ⟨cj,wj⟩ := world ms true
  obtain ⟨x,first⟩ := start (hs := hs) (ms := ms) (l := last) s bound init ci wi
  obtain ⟨y,second⟩ := transition (hs := hs) (ms := ms) (l := last) s bound next cj wj
  exact ⟨x,y,first,second⟩

-- Separate the source-frame crossing from lexical selection. In
-- particular Aligned does not assert Frame.selectInput succeeded.
structure Crossed (g : Graph) (c : _root_.Scope.Invocation) (h : Header)
    (ctx : SourceSem.Ctx) (u : Frame.Input) : Prop where
  origin : Frame.selectInput g c.model = some u
  aligned : SetupProof.Aligned h u
  state : ctx.frame.state = h.state
  methods : ctx.frame.methods = h.methods
  init : select h h.init = some ctx.frame.init
  next : select h h.next = some ctx.frame.next

theorem fromFrame {u starts}
    (s : Formed g c h q) (bound : Within q.cost)
    (load : SourceSem.load g c.model = .ready ctx starts)
    (frame : Crossed g c h ctx u) :
    BuiltPair g c h q ctx u ctx.frame.init ctx.frame.next := by
  obtain ⟨i,j,xs,last,src,done,remaining,pair⟩ :=
    roots s bound load frame.state frame.aligned
  have pi := pair.1
  have pj := pair.2.1
  rw [frame.aligned.init.2,frame.init] at pi
  rw [frame.aligned.next.2,frame.next] at pj
  cases Option.some.inj pi
  cases Option.some.inj pj
  exact ⟨xs,last,src,done,remaining,pair⟩

end B1.V1.Actions
