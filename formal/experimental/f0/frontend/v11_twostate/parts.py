"""Kernel replay shared by the finite sweep and the command's experimental review."""


def parts(at: str, proof: str, count: int) -> tuple[str, list[str], str]:
    """Definitions, one reduction per conjunct, and their joint conclusion.
    The count controls where to split. The kernel checks the remaining suffix too.
    """
    lines = [
        f"def place : Occurrence := {at}",
        "theorem found : (c.at_ place).isSome = true := kernel_rfl%",
        "def question : JudgedTwo := (c.at_ place).get found",
        f"def ps : List Proof := {proof}",
        "theorem answers : all.every (c.answered question) = true := kernel_rfl%",
        "theorem closed : closes c.temporal all (waysFirst ps) = true := kernel_rfl%",
    ]
    checks = [
        f"theorem part{i} : c.parts question ((question.form.conjuncts.drop {i}).take 1) "
        f"((ps.drop {i}).take 1) = true := kernel_rfl%\n"
        for i in range(count)
    ]
    # Give the lists and offsets explicitly. Inferring them can force the elaborator
    # to normalize the entire concrete certificate before the kernel sees the proof.
    step = "@TwoContext.parts_step c question question.form.conjuncts ps"
    assembled = "".join(f"{step} {i} part{i} (" for i in range(count)) + "remainder" + ")" * count
    conclusion = [
        f"theorem remainder : c.parts question (question.form.conjuncts.drop {count}) "
        f"(ps.drop {count}) = true := kernel_rfl%",
        "theorem parts : c.parts question question.form.conjuncts ps = true :=",
        f"  @TwoContext.parts_zero c question question.form.conjuncts ps ({assembled})",
        "theorem checked : provesTwo c place all ps = true :=",
        "  @provesTwo_of_parts c place all ps question kernel_rfl% answers closed parts",
    ]
    return "\n".join(lines) + "\n", checks, "\n".join(conclusion) + "\n"
