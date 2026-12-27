import RecordRule
import RangeRule
import ScalarCompile

/- One total reader for blocks, guards, bindings, choices, record results
   and terminal self calls. It returns the source fuel that suffices. The
   walker depth is the recursion depth. The scalar reader and the table of
   callable methods are parameters. -/
namespace B1.V1.Actions.Rules
open Surface F0029 Receiver Strict Assembly

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {hs : List Machine.Helper}
  {d n : Nat} {e b : Expr} {ss : List Stmt} {next : Machine.Continue}
  {read : Reads} {good : Machine.Layout → Lex.Env → Prop} {calls : String → Option Nat}

def statements (read : Reads) (last : Lex.Env → Option Nat) :
    Lex.Env → List Stmt → Option Nat
  | env,[] => last env
  | env,.require a _ :: ss => do
    let (v,q) ← read env a
    guard (v.kind == .flag)
    return max (2*q.expanded) (← statements read last env ss)
  | env,.let_ (.mk (.path ⟨[x],_⟩) _) none a _ :: ss => do
    let (v,q) ← read env a
    let bs ← Lex.extend env.vars ⟨x.text,x.span,v.kind⟩
    return max (2*q.expanded) (← statements read last {env with vars := bs} ss)
  | _,_ => none

def boundCost (read : Reads) (visit : Lex.Env → Expr → Option Nat) (env : Lex.Env) :
    AnyBody → Option Nat
  | .block (.mk ss b _) => statements read (fun env => visit env b) env ss
  | .arms es => do
    guard (!es.isEmpty)
    return most (← es.mapM (visit env))

private def integerItem (env : Lex.Env) (e : Expr) : Option Size := do
  let (v,q) ← Extension.read env [] true 127 e
  guard (v.kind == .int)
  guard (decide (q.height ≤ 255))
  return q

private theorem integerItemReads {u} (want : Option Machine.Shape) (safe : want ≠ some .nat) (S : Scalars cs ctx read good) (g : good l env)
    (h : Runtime (.method cs) env.vars ctx l s ρ) (hit : integerItem env e = some u) :
    ∃ t, Emitted (.method cs) ctx l env.vars e .int u 255 want t := by
  simp only [integerItem,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨⟨v,q⟩,lex,_,kind,_,room,rfl⟩ := hit
  rw [← show v.kind = .int from eq_of_beq kind]
  exact Extension.compile (mode := .method cs) (S.fields g).1 h lex (of_decide_eq_true room) safe

def action (read : Reads) (calls : String → Option Nat) : Nat → Lex.Env → Expr → Option Nat
  | 0,_,_ => none
  | d+1,env,e => match e with
    | .mk (.block (.mk ss b _)) _ => do
      return (← statements read (fun env => action read calls d env b) env ss) + 1
    | .mk (.if_ test (.mk ss a _) (some b)) _ => do
      let (v,q) ← read env test
      guard (v.kind == .flag)
      let left ← statements read (fun env => action read calls d env a) env ss
      let right ← action read calls d env b
      return max (2*q.expanded) (max left right) + 1
    | .mk (.any [] (.arms es)) _ => do
      guard (!es.isEmpty)
      return most (← es.mapM (action read calls d env)) + 1
    | .mk (.any [.mk (.mk (.path ⟨[x],_⟩) _)
        (.in_ (.mk (.set [.mk (.bool _) _,.mk (.bool _) _]) _)) _] body) _ => do
      let bs ← Lex.extend env.vars ⟨x.text,x.span,.flag⟩
      return max 3 (← boundCost read (action read calls d) {env with vars := bs} body) + 1
    | .mk (.any [.mk (.mk (.path ⟨[x],_⟩) _)
        (.in_ (.mk (.set [item]) _)) _] body) _ => do
      let (v,q) ← Extension.read env [] true 127 item
      guard (decide (q.height ≤ 255))
      let bs ← Lex.extend env.vars ⟨x.text,x.span,v.kind⟩
      return max (2*q.expanded+2) (← boundCost read (action read calls d) {env with vars := bs} body) + 1
    | .mk (.any [.mk (.mk (.path ⟨[x],_⟩) _)
        (.in_ (.mk (.set [a,z]) _)) _] body) _ => do
      guard (plainInt a)
      guard (plainInt z)
      let left ← integerItem env a
      let right ← integerItem env z
      let bs ← Lex.extend env.vars ⟨x.text,x.span,.int⟩
      return max (max (2*left.expanded) (2*right.expanded) + 2)
        (← boundCost read (action read calls d) {env with vars := bs} body) + 1
    | .mk (.any [.mk (.mk (.path ⟨[x],_⟩) _)
        (.in_ (.mk (.range (.mk (.int a) _) (.mk (.int z) _) _) _)) _] body) _ => do
      guard (Lex.fits a)
      guard (Lex.fits z)
      let bs ← Lex.extend env.vars ⟨x.text,x.span,.int⟩
      return max 2 (← boundCost read (action read calls d) {env with vars := bs} body) + 1
    | .mk (.any [.mk (.mk (.path ⟨[x],_⟩) _)
        (.in_ (.mk (.range a z true) _)) _] body) _ => do
      let lo ← integerItem env a
      let hi ← integerItem env z
      let bs ← Lex.extend env.vars ⟨x.text,x.span,.int⟩
      return max (max (2*lo.expanded) (2*hi.expanded) + 1)
        (← boundCost read (action read calls d) {env with vars := bs} body) + 1
    | .mk (.any [.mk (.mk (.path ⟨[x],_⟩) _)
        (.type (.mk (.range (.mk (.int a) _) (.mk (.int z) _) inc) _)) _] body) _ => do
      guard (Lex.fits a)
      guard (Lex.fits z)
      guard (Lex.fits (lastValue z inc))
      let bs ← Lex.extend env.vars ⟨x.text,x.span,.int⟩
      return max 2 (← boundCost read (action read calls d) {env with vars := bs} body) + 1
    | .mk .selfValue _ => some 2
    | .mk (.method (.mk .selfValue _) m []) _ => do return max ((← calls m.text)+1) 2
    | .mk (.struct ⟨[id],p⟩ [] fs base) sp => do
      return 2 * (← literal read env ⟨id,p,fs,base,sp⟩) + 1
    | _ => none

/-- Every name in the table is a method whose body has been related. -/
def Callable (cs : Columns) (ctx : SourceSem.Ctx) (hs : List Machine.Helper)
    (calls : String → Option Nat) : Prop :=
  ∀ key n, calls key = some n → ∃ f h c, Callee cs ctx hs n key f h c

theorem sequence (S : Scalars cs ctx read good) {last : Lex.Env → Option Nat}
    (tail : ∀ {l env s ρ n}, good l env → Runtime (.method cs) env.vars ctx l s ρ →
      last env = some n → Emits (.method cs) cs ctx l env.vars n (next l (Flat.names env.vars))
        (fun j s => SourceSem.run j ctx s b))
    (g : good l env) (h : Runtime (.method cs) env.vars ctx l s ρ)
    (hit : statements read last env ss = some n) : Sequence cs ctx l env n next ss b := by
  induction ss generalizing l env s ρ n with
  | nil => exact tail g h hit
  | cons st ss ih =>
    unfold statements at hit
    split at hit <;> try contradiction
    · next a sp rest eq =>
      cases eq
      simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨⟨v,q⟩,first,_,flag,m,later,rfl⟩ := hit
      obtain ⟨t,em⟩ := S.compile g h first none (by decide)
      rw [show v.kind = .flag from eq_of_beq flag] at em
      exact require (S.direct g first) em (Nat.le_max_left ..)
        (mono (ih g h later) (Nat.le_max_right ..))
    · next x p r a k rest eq =>
      cases eq
      simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨⟨v,q⟩,first,bs,step,m,later,rfl⟩ := hit
      cases (step_eq step).1
      obtain ⟨t,em⟩ := S.compile g h first none (by decide)
      have val := em.uniform h
      obtain ⟨_,_,seed⟩ := h.seed step (val.known (2*q.expanded) (Nat.le_refl _)) val.hint
      exact letIn h (S.direct g first) step em (Nat.le_max_left ..)
        (mono (ih (S.under g ⟨x.text,x.span,v.kind⟩ _) seed later) (Nat.le_max_right ..))

private theorem boundWalk (S : Scalars cs ctx read good) {source : AnyBody}
    (ih : ∀ {l env s ρ n e}, good l env → Runtime (.method cs) env.vars ctx l s ρ →
      action read calls d env e = some n → Walks cs ctx hs l env.vars d n e)
    (g : good l env) (h : Runtime (.method cs) env.vars ctx l s ρ)
    (hit : boundCost read (action read calls d) env source = some n) :
    BoundBody cs ctx hs d l env.vars n source := by
  cases source with
  | block b =>
    cases b with
    | mk ss e p =>
      exact sequence (b := e) (ss := ss) (next := fun c ys => Machine.walk hs true d c ys e)
        S (fun g h hit => ih g h hit) g h hit
  | arms es =>
    simp only [boundCost,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,
      Option.some.injEq] at hit
    obtain ⟨_,ne,ns,all,rfl⟩ := hit
    refine choices (es := es) (read := Machine.walk hs true d l (Flat.names env.vars))
      (by intro bad; simp [bad] at ne) fun e mem => ?_
    obtain ⟨m,mem,one⟩ := mapped all e mem
    exact mono (ih g h one) (underMost mem)

/-- Everything the reader admits has the source's candidates, order,
repetitions and fault, for every state and every ambient environment. -/
theorem walks (S : Scalars cs ctx read good) (table : Callable cs ctx hs calls)
    (g : good l env) (h : Runtime (.method cs) env.vars ctx l s ρ)
    (hit : action read calls d env e = some n) : Walks cs ctx hs l env.vars d n e := by
  induction d generalizing l env s ρ n e with
  | zero => contradiction
  | succ d ih =>
    unfold action at hit
    split at hit <;> try contradiction
    · simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨m,first,rfl⟩ := hit
      exact block (sequence S (fun g h hit => ih g h hit) g h first)
    · simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨⟨v,q⟩,first,_,flag,left,yes,right,no,rfl⟩ := hit
      obtain ⟨t,em⟩ := S.compile g h first (some .bool) (by decide)
      rw [show v.kind = .flag from eq_of_beq flag] at em
      refine branch em (Nat.le_max_left ..) ?_ ?_
      · exact mono (sequence S (fun g h hit => ih g h hit) g h yes) (by omega)
      · exact mono (ih g h no) (by omega)
    · next es sp =>
      simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨_,ne,ns,all,rfl⟩ := hit
      refine any (by intro bad; simp [bad] at ne) fun e mem => ?_
      obtain ⟨m,mem,one⟩ := mapped all e mem
      exact mono (ih g h one) (underMost mem)
    · next x p q a i b j r k source sp =>
      simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨bs,step,n,body,rfl⟩ := hit
      cases (step_eq step).1
      have seed := h.enter step (.flag false) .flag (.inl rfl) []
      exact chooseFlags h step (boundWalk S (fun g h hit => ih g h hit)
        (S.under g ⟨x.text,x.span,.flag⟩ none) seed body)
    · next x p q a r k source sp =>
      simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨⟨v,size⟩,lex,_,room,bs,step,n,body,rfl⟩ := hit
      cases (step_eq step).1
      obtain ⟨t,em⟩ := Extension.compile (mode := .method cs) (S.fields g).1 h lex
        (of_decide_eq_true room) (w := none) (by decide)
      obtain ⟨_,_,seed⟩ := h.seed step ((em.uniform h).known (2*size.expanded) (Nat.le_refl _))
        (.inl rfl)
      exact drawScalar h step em (boundWalk S (fun g h hit => ih g h hit)
        (S.under g ⟨x.text,x.span,v.kind⟩ none) seed body)
    · next x p q a z r k source sp _ =>
      simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨_,pa,_,pz,u,ha,v,hz,bs,step,n,body,rfl⟩ := hit
      cases (step_eq step).1
      obtain ⟨_,left⟩ := integerItemReads none (by decide) S g h ha
      obtain ⟨_,right⟩ := integerItemReads none (by decide) S g h hz
      have seed := h.enter step (.int 0) .int (.inl rfl) []
      exact chooseIntegers h step pa pz left right (boundWalk S (fun g h hit => ih g h hit)
        (S.under g ⟨x.text,x.span,.int⟩ none) seed body)
    · next x p q a i z j inc r k source sp =>
      simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨_,ha,_,hz,bs,step,n,body,rfl⟩ := hit
      cases (step_eq step).1
      have seed := h.enter step (.int a) .int (.inr rfl) []
      exact domainChoice ha hz h step (boundWalk S (fun g h hit => ih g h hit)
        (S.under g ⟨x.text,x.span,.int⟩ (some .int)) seed body)
    · next x p q a z r k source sp _ =>
      simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨u,lo,v,hi,bs,step,n,body,rfl⟩ := hit
      cases (step_eq step).1
      obtain ⟨_,left⟩ := integerItemReads (some .int) (by decide) S g h lo
      obtain ⟨_,right⟩ := integerItemReads (some .int) (by decide) S g h hi
      have seed := h.enter step (.int 0) .int (.inr rfl) []
      exact inclusiveChoice h step left right (boundWalk S (fun g h hit => ih g h hit)
        (S.under g ⟨x.text,x.span,.int⟩ (some .int)) seed body)
    · next x p q a i z j inc r k source sp =>
      simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨_,ha,_,hz,_,top,bs,step,n,body,rfl⟩ := hit
      cases (step_eq step).1
      have seed := h.enter step (.int a) .int (.inl rfl) []
      exact typedChoice ha hz top h step (boundWalk S (fun g h hit => ih g h hit)
        (S.under g ⟨x.text,x.span,.int⟩ none) seed body)
    · cases hit
      exact stutter (S.schema g).nonempty
    · simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨m,known,rfl⟩ := hit
      obtain ⟨_,_,_,k⟩ := table _ _ known
      exact call k
    · next id p fs base sp =>
      simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨m,known,rfl⟩ := hit
      exact update (r := ⟨id,p,fs,base,sp⟩) S g h known

def body (read : Reads) (calls : String → Option Nat) (env : Lex.Env) (f : FnItem) : Option Nat := do
  guard (f.kind == .action && Machine.bare f.ret == some env.record && f.typeParams.isEmpty &&
    !f.isSpec && f.params.isEmpty && f.selfParam.map (·.mode) == some .move && env.vars.isEmpty)
  let .mk ss b _ := f.body
  statements read (fun env => action read calls 128 env b) env ss

/-- The producer reads an admitted method to one step. That step agrees
with the source body in every related state. -/
structure Method (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout)
    (hs : List Machine.Helper) (n : Nat) (f : FnItem) (step : Machine.Step) : Prop where
  read : Machine.runBlock l hs true l.owner f = some ⟨f.name.text,[],step⟩
  runs : Runs (.method cs) cs ctx (l.scope [] []) [] n
    (Actions.execute ctx (SourceSem.blockParts f.body).1 (SourceSem.blockParts f.body).2) step

theorem method (S : Scalars cs ctx read good) (table : Callable cs ctx hs calls)
    (g : good (l.scope [] []) env) (tags : l.tags = []) (constants : l.constants = [])
    {f : FnItem} (hit : body read calls env f = some n) :
    ∃ step, Method cs ctx l hs n f step := by
  unfold body at hit
  simp only [bind,Option.bind_eq_some_iff,guard_ok] at hit
  obtain ⟨_,shape,hit⟩ := hit
  simp only [Bool.and_eq_true,and_assoc] at shape
  obtain ⟨kind,ret,types,spec,none,self,empty⟩ := shape
  have vars := List.isEmpty_iff.mp empty
  have params := List.isEmpty_iff.mp none
  have owner : env.record = l.owner := (S.fields g).2.1
  have schema := S.schema g
  obtain ⟨σ,ok⟩ := schema.inhabited
  have start : Runtime (.method cs) env.vars ctx (l.scope [] []) (initial ctx σ) (ambient σ) := by
    rw [vars]; exact (schema.start tags constants ok).runtime
  cases eq : f.body with
  | mk ss b p =>
    rw [eq] at hit
    obtain ⟨step,read,ev,run⟩ := sequence (next := fun c ys => Machine.walk hs true 128 c ys b)
      S (fun g h hit => walks S table g h hit) g start hit
    rw [vars] at read ev run
    refine ⟨step,?_,?_⟩
    · have none : Machine.parameters l [] = some [] := rfl
      rw [Machine.runBlock,kind,types,spec,show Machine.bare f.ret = some l.owner from
        owner ▸ eq_of_beq ret,params,none,eq]
      simp only [beq_self_eq_true,Bool.and_self,ite_true,self]
      change (Machine.statements true (fun c ys => Machine.walk hs true 128 c ys b) ss
        (l.scope [] []) [] >>= fun s => some (Machine.Helper.mk f.name.text [] s)) = _
      rw [show Machine.statements true (fun c ys => Machine.walk hs true 128 c ys b) ss
        (l.scope [] []) [] = some step from read]
      rfl
    · rw [eq]; exact ⟨ev,run⟩

/-- The whole body, at the source's own budget. -/
theorem Method.agrees {f step} (m : Method cs ctx l hs n f step) (room : n < SourceSem.budget)
    (schema : Schema cs ctx (l.scope [] [])) (tags : l.tags = []) (constants : l.constants = [])
    (σ : State cs) (ok : Receiver.Matches σ) (depth : Nat) :
    Agrees cs ctx (SourceSem.runBody ctx (some (record ctx.frame.state.name.text σ)) f)
      (step.run depth (ambient σ)) := by
  obtain ⟨k,eq⟩ : ∃ k, SourceSem.budget = k+1 := ⟨SourceSem.budget-1,by omega⟩
  rw [SourceSem.runBody,eq]
  exact m.runs.2 (schema.start tags constants ok).runtime k (by omega) depth

abbrev Known := List (String × Nat)
def Known.find (known : Known) (key : String) : Option Nat := List.lookup key known

/-- Helpers in declaration order. A method may call only earlier ones. -/
def helpers (read : Reads) (env : Lex.Env) :
    List FnItem → Known → Option Known
  | [],known => some known
  | f :: fs,known => do
    guard (known.find f.name.text).isNone
    let n ← body read known.find env f
    helpers read env fs (known ++ [(f.name.text,n)])

def resolve (l : Machine.Layout) : List FnItem → List Machine.Helper → Option (List Machine.Helper)
  | [],hs => some hs
  | f :: fs,hs => do resolve l fs (hs ++ [← Machine.runBlock l hs true l.owner f])

private theorem grow {known : Known} {f : FnItem} {step}
    (table : Callable cs ctx hs known.find)
    (names : ∀ key, known.find key = none → hs.find? (·.key == key) = none)
    (fresh : known.find f.name.text = none)
    (source : SourceSem.method? ctx .action f.name.text = some f) (formals : f.params = [])
    (schema : Schema cs ctx (l.scope [] [])) (tags : l.tags = []) (constants : l.constants = [])
    (m : Method cs ctx l hs n f step) :
    let hs' := hs ++ [⟨f.name.text,[],step⟩]
    let known' := known ++ [(f.name.text,n)]
    Callable cs ctx hs' (Known.find known') ∧
      ∀ key, Known.find known' key = none → hs'.find? (·.key == key) = none := by
  refine ⟨fun key k hit => ?_,fun key miss => ?_⟩
  · rw [Known.find,List.lookup_append] at hit
    cases old : List.lookup key known with
    | some z =>
      rw [old] at hit
      cases hit
      obtain ⟨f,h,c,k⟩ := table key _ old
      exact ⟨f,h,c,{k with target := by rw [List.find?_append,k.target]; rfl}⟩
    | none =>
      rw [old,Option.none_or] at hit
      by_cases same : key = f.name.text
      · subst same
        simp only [List.lookup,beq_self_eq_true,Option.some.injEq] at hit
        subst hit
        exact ⟨f,⟨f.name.text,[],step⟩,_,source,by rw [List.find?_append,names _ fresh]; simp,
          formals,rfl,schema,tags,constants,m.runs⟩
      · simp [List.lookup,beq_eq_false_iff_ne.mpr same] at hit
  · rw [Known.find,List.lookup_append,Option.or_eq_none_iff] at miss
    rw [List.find?_append,names key miss.1,Option.none_or]
    have ne : f.name.text ≠ key := by
      rintro rfl
      simp [List.lookup] at miss
    simp [ne]

theorem table (S : Scalars cs ctx read good) (g : good (l.scope [] []) env)
    (tags : l.tags = []) (constants : l.constants = []) {fs : List FnItem}
    (source : ∀ f ∈ fs, SourceSem.method? ctx .action f.name.text = some f)
    {known out : Known} (start : Callable cs ctx hs known.find)
    (names : ∀ key, known.find key = none → hs.find? (·.key == key) = none)
    (hit : helpers read env fs known = some out) :
    ∃ hs', resolve l fs hs = some hs' ∧ Callable cs ctx hs' out.find := by
  induction fs generalizing hs known with
  | nil => cases hit; exact ⟨hs,rfl,start⟩
  | cons f fs ih =>
    simp only [helpers,bind,Option.bind_eq_some_iff,guard_ok] at hit
    obtain ⟨_,fresh,n,first,rest⟩ := hit
    obtain ⟨step,m⟩ := method S start g tags constants first
    have formals : f.params = [] := by
      unfold body at first
      simp only [bind,Option.bind_eq_some_iff,guard_ok] at first
      obtain ⟨_,shape,_⟩ := first
      simp only [Bool.and_eq_true,and_assoc] at shape
      exact List.isEmpty_iff.mp shape.2.2.2.2.1
    obtain ⟨a,b⟩ := grow start names (Option.isNone_iff_eq_none.mp fresh)
      (source f (by simp)) formals (S.schema g) tags constants m
    obtain ⟨hs',done,all⟩ := ih (fun f m => source f (List.mem_cons_of_mem _ m)) a b rest
    exact ⟨hs',by rw [resolve,m.read]; exact done,all⟩

end B1.V1.Actions.Rules
