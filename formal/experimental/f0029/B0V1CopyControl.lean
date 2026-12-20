import Surface.Check.Model

/-! Test only. A renamed copy of Tr.stateless with neither a legacy
    reference nor a legacy import. Reach it only from the proof. -/
namespace F0029.B0.V1.Control

def renamed (st : _root_.Surface.Check.St) : Bool :=
  !st.model.entries.any fun
    | .spec .. => true
    | .set k _ _ => k.text == "init" || k.text == "next"
    | _ => false

theorem consume (_ : Surface.Check.St → Bool) : True := True.intro
theorem copied : True := consume renamed

end F0029.B0.V1.Control
