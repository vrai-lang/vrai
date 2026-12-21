import ScalarRecursive

namespace B1.V1.Receiver.Free
open Surface F0029 Strict

variable {ctx : SourceSem.Ctx} {prior l : Machine.Layout} {env : Lex.Env}
  {table : Table} {pre : List Pass.Entry}

-- The body itself is a Block. Each initializer and the return-hinted
-- tail starts at visit 256. evalBlock spends one tick before blockWith.
structure Body (ctx : SourceSem.Ctx) (l : Machine.Layout) (bs : Lex.Names)
    (b : Block) (k : Lex.Kind) (q : Size) (t : Machine.Shape) (code : Machine.Term) : Prop where
  read : Leaf.readBody l bs t b = some code
  evidence : Flat.Evidence bs k code
  run : ∀ {s ρ}, Typed bs s ρ l → s.self = none → ∀ n, 2*q.expanded ≤ n → ∀ depth δ,
    Related k (SourceSem.evalBlock n ctx s b) (code.evalIn depth δ ρ)

theorem body {b v q t s ρ}
    (lib : Prefix ctx l env table pre) (free : env.receiver = false)
    (lex : Lex.block (Lex.resolve 127) env false b = some v)
    (fee : block (measure table 241) false true true b = some q)
    (room : q.height ≤ 256) (hint : shapeOf v.kind = some t)
    (typed : Typed env.vars s ρ l) (absent : s.self = none) :
    ∃ code, Body ctx l env.vars b v.kind q t code := by
  cases b with
  | mk ss tail p =>
    have safe : some t ≠ some Machine.Shape.nat := (Hint.safe (k := v.kind) (.inr hint.symm)).1
    have parts : Locals.Children .free ctx table pre 127 241 true ss tail :=
      fun _ _ _ _ nested => recursive nested
    obtain ⟨_,code,limit,ok⟩ := Locals.ordered (d := 256) lib parts free ⟨typed,absent⟩
      lex fee (Nat.le.step room) safe
    refine ⟨code,?_,ok.proof,?_⟩
    · obtain ⟨after,xs,defs,u,steps,read,eq⟩ := ok.code
      have localRead := steps.actual
      simp only [Mode.recv] at localRead read
      simp only [Leaf.readBody,Machine.expression,localRead,bind,Option.bind_some,read,
        Option.pure_def,eq,Locals.chain]
    · intro s ρ typed absent n room depth δ
      cases n with
      | zero => omega
      | succ n => exact ok.run ⟨typed,absent⟩ [] n (by omega) depth δ

end B1.V1.Receiver.Free
