import ScalarAdmission
import ScalarRecord

namespace B1.V1
open Surface F0029.B0

-- A judgment about expressions, with no policy or profile premise.
-- Conjunction belongs to B0 alone. The common operators are unambiguous.
inductive Common (fs : List Ident) : Expr → Term fs.length → Prop where
  | lit : Common fs (.mk (.bool b) s) (.lit b)
  | field {f : Ident} : position fs f.text = some i →
      Common fs (.mk (.field (.mk .selfValue r) f) s) (.read i)
  | neg : Common fs a x → Common fs (.mk (.unary .not a) s) (.neg x)

variable {fs : List Ident} {a : Expr} {x : Term fs.length} {ctx : SourceSem.Ctx}

theorem Common.reads (h : Common fs a x) (w) : Reads fs w a x := by
  induction h generalizing w with
  | lit => exact .lit
  | field pos => exact .field pos
  | neg _ ih => exact .neg (ih _)

-- Conversely, intersect the B0 derivation with the actual scalar syntax
-- traversal. A forbidden operator cannot be hidden under a negation.
theorem common_of_measure {w table n flat} (h : Reads fs w a x)
    (ok : (measure table n false flat a).isSome = true) : Common fs a x := by
  induction h generalizing n with
  | lit => exact .lit
  | field pos => exact .field pos
  | neg _ ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      apply Common.neg
      apply ih (n := n)
      rw [measure] at ok
      obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp ok
      obtain ⟨s,eq,_⟩ := Option.bind_eq_some_iff.mp ok
      exact Option.isSome_iff_exists.mpr ⟨s,eq⟩
  | conj => cases n <;> contradiction

def flag (f : Ident) : Lex.Binder := ⟨f.text,f.span,.flag⟩

theorem Common.lexical {env : Lex.Env} (h : Common fs a x)
    (fields : env.fields = fs.map flag) (self : env.receiver = true)
    {n : Nat} (fuel : x.depth 2 ≤ n) (t : Table) (flat : Bool) :
    (measure t n false flat a).isSome = true ∧
    ∃ uses, Lex.resolve n env false a = some ⟨.flag,uses⟩ := by
  induction h generalizing n with
  | lit =>
    cases n with
    | zero => simp [Term.depth] at fuel
    | succ => exact ⟨rfl,[],rfl⟩
  | @field i r sp f pos =>
    cases n with
    | zero => simp [Term.depth] at fuel
    | succ n =>
      have present : (Lex.lookup env.fields f.text).isSome = true := by
        rw [fields]
        exact List.find?_isSome.mpr ⟨flag (fs.get i),List.mem_map_of_mem (fs.get_mem i),
          beq_iff_eq.mpr (position_name pos)⟩
      obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp present
      have mem := List.mem_of_find?_eq_some hit
      rw [fields] at mem
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
      exact ⟨rfl,[⟨.field,f.span,flag d⟩],by simp [Lex.resolve,Lex.read,self,guard,hit,flag]⟩
  | neg _ ih =>
    cases n with
    | zero => simp [Term.depth] at fuel
    | succ n =>
      rw [Term.depth] at fuel
      obtain ⟨ok,uses,read⟩ := ih (Nat.le_of_succ_le_succ fuel)
      obtain ⟨s,eq⟩ := Option.isSome_iff_exists.mp ok
      exact ⟨by simp [measure,eq],uses,by simp [Lex.resolve,read,guard]⟩

theorem Common.eval_at (h : Common fs a x)
    (fields : ctx.frame.state.fields.map FieldDecl.name = fs)
    (σ : State fs.length) (owner : String) {n} (fuel : x.depth 2 ≤ n) :
    SourceSem.eval n ctx ⟨[],some (flags fs owner σ),[]⟩ a =
      .ok (.bool (eval σ x)) := by
  induction h generalizing n with
  | lit =>
    cases n with
    | zero => simp [Term.depth] at fuel
    | succ => rw [SourceSem.eval]; rfl
  | neg _ ih =>
    cases n with
    | zero => simp [Term.depth] at fuel
    | succ n =>
      rw [Term.depth] at fuel
      rw [SourceSem.eval]
      simp only [SourceSem.support,ih (Nat.le_of_succ_le_succ fuel),done_bind,SourceSem.boolOf]
      rfl
  | @field i r sp f pos =>
    rw [Term.depth] at fuel
    obtain ⟨k,rfl⟩ : ∃ k, n = k + 2 := ⟨n-2,by omega⟩
    have name := position_name pos
    have member : f.text ∈ fs.map Ident.text :=
      List.mem_map.mpr ⟨fs.get i,fs.get_mem i,name⟩
    have present : (SourceSem.stateField? ctx f.text).isSome = true := by
      rw [← fields,List.map_map] at member
      obtain ⟨d,mem,key⟩ := List.mem_map.mp member
      exact List.find?_isSome.mpr ⟨d,mem,decide_eq_true key⟩
    have read := (read_image (atName fs σ) member).1
    rw [SourceSem.eval]
    simp only [SourceSem.support,SourceSem.tyOf,present,ite_true]
    rw [SourceSem.eval]
    simp only [SourceSem.support,flags,done_bind,read,atName,pos]
    rfl

theorem Common.expression {env : Lex.Env} (h : Common fs a x)
    (fields : ctx.frame.state.fields.map FieldDecl.name = fs)
    (cols : env.fields = fs.map flag) (self : env.receiver = true)
    (σ : State fs.length) (owner : String) (room : x.depth 2 ≤ 127) :
    Reads fs .boolean a x ∧ (measure [] 127 false true a).isSome = true ∧
    (∃ uses, Lex.resolve 127 env false a = some ⟨.flag,uses⟩) ∧
    SourceSem.eval 127 ctx ⟨[],some (flags fs owner σ),[]⟩ a =
      .ok (.bool (eval σ x)) := by
  obtain ⟨ok,lex⟩ := h.lexical cols self room [] true
  exact ⟨h.reads _,ok,lex,h.eval_at fields σ owner room⟩

end B1.V1
