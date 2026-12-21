import B1RecordInput

namespace B1.V1.Assembly
open Surface F0029 Receiver Strict

-- One RHS in the unchanged caller environment.
def rhs (n : Nat) (ctx : SourceSem.Ctx) (s : SourceSem.Env) (w : Write) :=
  match w.2 with
  | some e => SourceSem.eval n ctx s e
  | none => SourceSem.resolveName ctx s w.1.text

def prior (s : SourceSem.Env) (r : Literal) := if r.spread.isSome then s.self else none

def copy (b : Option SourceSem.Val) (k : String) : Option SourceSem.Val :=
  match b with
  | some (.record _ ns vs) => SourceSem.field k ns vs.toList
  | _ => none

def readAt (n : Nat) (ctx : SourceSem.Ctx) (s : SourceSem.Env) (r : Literal) (k : String) :
    SourceSem.Res SourceSem.Val :=
  match find r.fs k with
  | some w => rhs n ctx s w
  | none => match copy (prior s r) k with
    | some v => .ok v
    | none => .gap (.name k)

-- Definitionally the mapM child of Machine.assignments.
def emitAt (l : Machine.Layout) (env : Lex.Env) (r : Literal) (k : String) :
    Option Machine.Term := do
  match find r.fs k with
  | some (_,some e) => Machine.expression l env.receiver (Flat.names env.vars) (l.columns.lookup k) e
  | some (id,none) =>
    guard ((Flat.names env.vars).contains k)
    return .piece (.inline (Raw.path id id.span id.span))
  | none =>
    guard env.receiver
    Machine.project k (.name "self") l.fields

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {n m : Nat} {t : Table} {init flat : Bool} {q : Size} {r : Literal}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}

structure Field (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout) (env : Lex.Env)
    (q : Size) (r : Literal) (s : SourceSem.Env) (ρ : TypedTLA.ValEnv)
    (i : Fin cs.length) (code : Machine.Term) : Prop where
  read : emitAt l env r (cs.get i).key = some code
  typed : ∀ {Γ}, Visible cs env Γ → Nonempty (Machine.Value Γ code (cs.get i).slot)
  runs : ∀ fuel, 2*q.expanded ≤ fuel+1 → ∀ depth δ,
    Related (cs.get i).kind (readAt fuel ctx s r (cs.get i).key) (code.evalIn depth δ ρ)

private theorem restored (vs : List SourceSem.Val) : (SourceSem.Vals.ofList vs).toList = vs := by
  induction vs <;> simp_all [SourceSem.Vals.ofList,SourceSem.Vals.toList]

private theorem omitted (a : Input cs ctx l env init s ρ) (ok : Syntax n env init t m flat q r)
    (i : Fin cs.length) (miss : find r.fs (cs.get i).key = none) :
    Field cs ctx l env q r s ρ i (Receiver.path i) := by
  obtain ⟨mode,recv,sp,spread⟩ := (partition a.toLayout ok).omitted ok i miss
  obtain ⟨σ,h⟩ := a.method mode
  constructor
  · rw [emitAt,miss,recv]; exact a.schema.project i
  · intro Γ scope
    exact Receiver.evidence (Φ := Machine.Signatures.empty) ⟨scope.locals,scope.self recv⟩ i
  · intro fuel _ depth δ
    have get := (Receiver.named a.schema.unique i σ).2.2
    rw [readAt,miss,Receiver.target h]
    simp only [prior,spread,Option.isSome_some,ite_true,h.source,Receiver.record,copy,restored,get]
    exact .ok (h.same i)

private theorem short (a : Input cs ctx l env init s ρ)
    (i : Fin cs.length) {x b} (hit : find r.fs (cs.get i).key = some (x,none))
    (pick : Lex.lookup env.vars x.text = some b) (kind : b.kind = (cs.get i).kind) :
    Field cs ctx l env q r s ρ i (Flat.raw (Raw.path x x.span x.span)) := by
  have name : x.text = (cs.get i).key := eq_of_beq (List.find?_some (p := fun w : Write => key w == (cs.get i).key) hit)
  constructor
  · rw [emitAt,hit,← name]
    simp only [Flat.visible pick]; rfl
  · intro Γ scope
    obtain ⟨_,eq,ev⟩ := (Flat.Inline.path pick a.locals x.span x.span).evidence scope.locals
      Machine.Signatures.empty
    rw [kind] at eq
    cases Option.some.inj (eq.symm.trans (a.toLayout.slot i).2.1)
    exact ev
  · intro fuel _ depth δ
    obtain ⟨_,u,v,same,left,right⟩ := a.locals.values pick
    rw [readAt,hit]
    simp only [rhs,SourceSem.resolveName,left,Flat.raw,Raw.path,Machine.Term.evalIn,
      Machine.Site.eval,Raw.observeRaw,right]
    exact .ok (kind ▸ same)

theorem column (a : Input cs ctx l env init s ρ) (ok : Syntax n env init t m flat q r)
    (room : q.height ≤ 256) (ih : Children cs ctx l env init t n m flat r)
    (i : Fin cs.length) : ∃ code, Field cs ctx l env q r s ρ i code := by
  cases hit : find r.fs (cs.get i).key with
  | none => exact ⟨_,omitted a ok i hit⟩
  | some w =>
    have mem := List.mem_of_find?_eq_some hit
    obtain ⟨b,pick,child⟩ := ok.children w mem
    have name : key w = (cs.get i).key := eq_of_beq (List.find?_some (p := fun w : Write => key w == (cs.get i).key) hit)
    rw [name,a.toLayout.lookup i] at pick
    cases pick
    rcases w with ⟨x,_|e⟩ <;> dsimp only [Column.binder] at child
    · obtain ⟨_,b,localRead,kind⟩ := child
      exact ⟨_,short a i hit localRead kind⟩
    · obtain ⟨v,z,lex,kind,size,small,lower,basic⟩ := child
      obtain ⟨code,read,typed,run⟩ := explicit a ih basic mem i lex kind size (by omega)
      refine ⟨code,?_,typed,?_⟩
      · rw [emitAt,hit,(a.toLayout.slot i).1]; exact read
      · intro fuel hf depth δ
        rw [readAt,hit]
        exact run fuel (by omega) depth δ

end B1.V1.Assembly
