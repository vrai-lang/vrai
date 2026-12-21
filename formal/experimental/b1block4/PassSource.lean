import PassFrame
import ScalarRoom

namespace B1.V1.Pass
open Surface

def formal : Param → Option Lex.Binder
  | .mk x t _ => do
    guard (Lex.allowed x.text)
    return ⟨x.text,x.span,← Lex.scalar t⟩

-- One row per original declaration. The scope and table are those just
-- before the declaration, without its own signature or body charge.
structure Entry where
  fn : FnItem
  env : Lex.Env
  table : Table
  size : Size
  kind : Lex.Kind
  params : Lex.Names
  uses : List Lex.Use

def Entry.key (a : Entry) := a.fn.name.text
def Entry.signature (a : Entry) : Lex.Binder × List Lex.Kind :=
  (⟨a.key,a.fn.name.span,a.kind⟩,a.params.map Lex.Binder.kind)
def Entry.charge (a : Entry) := (a.key,a.size)
def Entry.locals (a : Entry) := {a.env with vars := a.params,receiver := false}

def signatures (xs : List Entry) := xs.reverse.map Entry.signature
def table (xs : List Entry) := xs.reverse.map Entry.charge

structure Recorded (a : Entry) : Prop where
  fn : a.fn.kind = .fn
  self : a.fn.selfParam.isNone
  ordinary : a.key ≠ "maps" ∧ a.key ≠ "Some"
  lexical : Lex.helper a.env a.fn = some (a.signature :: a.env.helpers,a.uses)
  ret : Lex.scalar a.fn.ret = some a.kind
  params : a.fn.params.mapM formal = some a.params
  body : Lex.block (Lex.resolve 127) a.locals false a.fn.body = some ⟨a.kind,a.uses⟩
  size : bodySize a.table a.fn = some a.size

structure Before (pre : List Entry) (a : Entry) : Prop where
  scope : a.env.helpers = signatures pre
  prices : a.table = table pre

def Ordered (pre xs : List Entry) :=
  ∀ left a right, xs = left ++ a :: right → Recorded a ∧ Before (pre ++ left) a

variable {a : Entry} {pre xs : List Entry}

theorem Ordered.head {tail} (o : Ordered pre (a :: tail)) :
    (Recorded a ∧ Before pre a) ∧ Ordered (pre ++ [a]) tail := by
  refine ⟨by simpa using o [] a tail rfl,?_⟩
  intro left b right eq
  simpa using o (a :: left) b right (by rw [eq]; rfl)

theorem Ordered.mem (o : Ordered pre xs) (mem : a ∈ xs) : Recorded a := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp mem
  exact (o l a r eq).1

theorem Ordered.left {ys} (o : Ordered pre (xs ++ ys)) : Ordered pre xs := by
  intro l b r eq
  exact o l b (r ++ ys) (by simp [eq])

private theorem record {f env out t size}
    (hit : Lex.helper env f = some out) (cost : bodySize t f = some size) :
    ∃ a : Entry, Recorded a ∧ a.fn = f ∧ a.env = env ∧ a.table = t ∧ a.size = size ∧
      out = (a.signature :: env.helpers,a.uses) := by
  have reading := hit
  unfold Lex.helper at reading
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok,Option.some.injEq] at reading
  obtain ⟨_,guarded,k,ret,bs,ps,_,_,⟨kind,refs⟩,body,_,eq,rfl⟩ := reading
  change (kind == k) = true at eq
  cases eq_of_beq eq
  simp only [Bool.and_eq_true] at guarded
  obtain ⟨⟨⟨⟨⟨fn,_⟩,_⟩,noSelf⟩,legal⟩,avoid⟩ := guarded
  let a : Entry := ⟨f,env,t,size,k,bs,refs⟩
  refine ⟨a,⟨?_,noSelf,?_,hit,ret,ps,body,cost⟩,rfl,rfl,rfl,rfl,rfl⟩
  · change f.kind = .fn
    cases h : f.kind <;> rw [h] at fn <;> first | rfl | contradiction
  · change f.name.text ≠ "maps" ∧ f.name.text ≠ "Some"
    constructor
    · intro bad; simp [bad] at avoid
    · intro bad; simp [Lex.allowed,bad] at legal

-- In particular, the method suffix cannot erase the helper uses.
private theorem extendsUses {xs : List α} {start final : β}
    {step : α → β → Option (ForInStep β)} (uses : β → List Lex.Use)
    (run : forIn xs start step = some final)
    (adds : ∀ x s r, step x s = some r →
      ∃ t more, r = .yield t ∧ uses t = uses s ++ more) :
    ∃ rest, uses final = uses start ++ rest := by
  induction xs generalizing start with
  | nil =>
    cases run
    exact ⟨[],by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,hit,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨t,more,rfl,eq⟩ := adds _ _ _ hit
    obtain ⟨endUses,last⟩ := ih rest
    exact ⟨more ++ endUses,by rw [last,eq,List.append_assoc]⟩

-- Follow the actual lexical loop and cost recursion together. Each
-- successful iteration extends both reversed projections by exactly one.
private theorem collect {fs : List FnItem} {tail : List Item}
    {start final : Lex.Env × List Lex.Use} {step : Item → _ → Option (ForInStep (Lex.Env × List Lex.Use))}
    {t : Table} (initial : start.1.helpers = signatures pre)
    (run : forIn (fs.map Item.fn ++ tail) start step = some final)
    (checked : ∀ f s r, step (.fn f) s = some r →
      ∃ hs refs, Lex.helper s.1 f = some (hs,refs) ∧
        r = .yield ({s.1 with helpers := hs},s.2 ++ refs))
    (adds : ∀ x s r, step x s = some r →
      ∃ t more, r = .yield t ∧ t.2 = s.2 ++ more)
    (costs : chargeHelpers fs (table pre) = some t) :
    ∃ xs, xs.map Entry.fn = fs ∧ Ordered pre xs ∧ table (pre ++ xs) = t ∧
      ∃ more, final.2 = start.2 ++ xs.flatMap Entry.uses ++ more := by
  induction fs generalizing start pre with
  | nil =>
    cases costs
    obtain ⟨more,eq⟩ := extendsUses Prod.snd run adds
    exact ⟨[],rfl,by simp [Ordered],by simp,more,by simpa using eq⟩
  | cons f fs ih =>
    rw [List.map_cons,List.cons_append,List.forIn_cons] at run
    obtain ⟨r,hit,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨hs,refs,lex,rfl⟩ := checked f start r hit
    rw [chargeHelpers] at costs
    obtain ⟨size,price,remaining⟩ := Option.bind_eq_some_iff.mp costs
    obtain ⟨a,ok,rfl,env,tbl,rfl,eq⟩ := record lex price
    have scope : hs = signatures (pre ++ [a]) := by
      simp [initial,signatures] at eq ⊢
      exact eq.1
    have charges : chargeHelpers fs (table (pre ++ [a])) = some t := by
      simpa [table,Entry.charge,Entry.key] using remaining
    obtain ⟨xs,keys,ordered,total,more,last⟩ := ih (pre := pre ++ [a])
      (start := ({start.1 with helpers := hs}, start.2 ++ refs)) scope rest charges
    have names : refs = a.uses := congrArg Prod.snd eq
    refine ⟨a :: xs,by rw [List.map_cons,keys],?_,by simpa using total,more,?_⟩
    case refine_2 => simpa [names,List.append_assoc] using last
    intro left b right matchList
    cases left with
    | nil =>
      cases matchList
      exact ⟨ok,by simpa using (show Before pre a from ⟨by rw [env,initial],tbl⟩)⟩
    | cons x l =>
      cases matchList
      simpa using ordered l b right rfl

structure Source (g : Graph) (c : Scope.Invocation) (h : Header) (q : Candidate)
    (xs : List Entry) : Prop where
  formed : Formed g c h q
  original : xs.map Entry.fn = globals h.items
  unique : (xs.map Entry.key).Nodup
  ordered : Ordered [] xs
  uses : ∃ more, q.reading.uses = xs.flatMap Entry.uses ++ more
  charges : chargeHelpers (globals h.items) [] = some (table xs)
  total : ∃ fields ranges methods, q.cost = V1.total fields ranges
    ((table xs).map Prod.snd ++ methods)

variable {g : Graph} {c : Scope.Invocation} {h : Header} {q : Candidate}

theorem source (s : Formed g c h q) : ∃ xs, Source g c h q xs := by
  have counts := s.counted
  simp only [costs,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at counts
  obtain ⟨widths,_,t,charge,methods,_,tot⟩ := counts
  have pass := s.lexical
  unfold Lex.resolveAll at pass
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok] at pass
  obtain ⟨_,_,_,_,_,_,_,run,last⟩ := pass
  obtain ⟨xs,eq,ok,cost,more,uses⟩ := collect (pre := []) (fs := globals h.items) rfl run
    (by
      intro f st r hit
      simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
      obtain ⟨⟨hs,refs⟩,lex,rfl⟩ := hit
      exact ⟨hs,refs,lex,rfl⟩)
    (by
      intro x st r hit
      cases x <;> first | cases hit; exact ⟨_,[],rfl,by simp⟩ | skip
      all_goals
        obtain ⟨v,first,eq⟩ := Option.bind_eq_some_iff.mp hit
        first
        | obtain ⟨_,_⟩ := v
          cases eq
          exact ⟨_,_,rfl,rfl⟩
        | obtain ⟨more,append⟩ := extendsUses id first (by
            intro method before out step
            obtain ⟨refs,_,endStep⟩ := Option.bind_eq_some_iff.mp step
            cases endStep
            exact ⟨_,refs,rfl,rfl⟩)
          cases eq
          exact ⟨_,more,rfl,append⟩) charge
  rw [List.nil_append] at cost
  subst t
  have nd := s.helpers.1
  rw [← eq,List.map_map] at nd
  have refs := Option.some.inj last
  exact ⟨xs,s,eq,nd,ok,⟨more,by rw [← refs]; simpa using uses⟩,charge,_,_,_,tot.symm⟩

theorem Source.room (s : Source g c h q xs) (bound : Within q.cost) (mem : a ∈ xs) :
    a.size.height ≤ 256 ∧ 2 * a.size.expanded + 12 ≤ SourceSem.budget := by
  obtain ⟨_,_,_,eq⟩ := s.total
  rw [eq] at bound
  apply Strict.root_room bound
  exact List.mem_append_left _ (List.mem_map.mpr
    ⟨a.charge,List.mem_map.mpr ⟨a,List.mem_reverse.mpr mem,rfl⟩,rfl⟩)

end B1.V1.Pass
