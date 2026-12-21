import LocalStep

namespace B1.V1.Receiver.Locals
open Surface F0029 Strict

abbrev Defs := List (String × Machine.Term)
abbrev Cursor := Machine.Layout × List String × Defs

-- Individual production reads in statement order. The reader uses a
-- reversed accumulator, then folds the returned list from the right.
inductive Steps (recv : Bool) (d : Nat) : Machine.Layout → List String → List Stmt → Cursor → Prop
  | nil : Steps recv d l xs [] (l,xs,[])
  | cons {x : Ident} :
      Machine.variableName l x.text = true → x.text.isEmpty = false →
      Machine.visit d l recv xs none a = some t →
      Steps recv d (push l x.text (Machine.hint l a)) (x.text :: xs) ss (last,ys,defs) →
      Steps recv d l xs (localLet x i j k a :: ss) (last,ys,(x.text,t) :: defs)

variable {recv : Bool} {l last : Machine.Layout} {xs ys : List String} {ss : List Stmt} {defs : Defs} {d : Nat}

-- Abstract the actual forIn callback, including the fixed initial
-- layout used by variableName. All visited layouts keep its tags.
private theorem loop (h : Steps recv d l xs ss (last,ys,defs))
    {tags} (same : l.tags = tags) (acc : Defs)
    {step : Stmt → Cursor → Option (ForInStep Cursor)}
    (one : ∀ {x : Ident} {a i j k} {c : Machine.Layout} {ns t ds}, c.tags = tags →
      Machine.variableName c x.text = true → x.text.isEmpty = false →
      Machine.visit d c recv ns none a = some t →
      step (localLet x i j k a) (c,ns,ds) =
        some (.yield (push c x.text (Machine.hint c a),x.text :: ns,(x.text,t) :: ds))) :
    forIn ss (l,xs,acc) step = some (last,ys,defs.reverse ++ acc) := by
  generalize eq : (last,ys,defs) = out at h
  induction h generalizing last ys defs acc with
  | nil => cases eq; simp
  | cons ok nonempty read _ ih =>
    cases eq
    rw [List.forIn_cons,one same ok nonempty read,List.reverse_cons,List.append_assoc]
    exact ih same _ rfl

theorem Steps.actual (h : Steps recv d l xs ss (last,ys,defs)) :
    Machine.localBindings (Machine.visit d) l recv xs ss = some (last,ys,defs) := by
  unfold Machine.localBindings
  dsimp only
  rw [loop h rfl]
  · simp
  · intro x a i j k c ns t ds same ok ne read
    have name : Machine.variableName l x.text = true := by
      simpa only [Machine.variableName,same] using ok
    simp at ne
    simp [localLet,read,name,ne,Machine.distinct,guard,push]

end B1.V1.Receiver.Locals
