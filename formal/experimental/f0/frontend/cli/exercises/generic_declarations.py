"""Generic headers matter even when the model has no instance of the declared type."""
from __future__ import annotations

from typing import TYPE_CHECKING

from ordinary import ROUTES

if TYPE_CHECKING:
    from exercise import Exercise

MODEL = """struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { self }
    fn safe(self) -> Bool { self.n == 0 }
}
model m { init = State::init; next = State::next; invariants = [State::safe]; }
"""
BOXED = ("struct Box<T> { x: T }\n" + MODEL.replace("n: Int", "n: Box<Int>")
         .replace("n: 0", "n: Box { x: 0 }").replace("self.n", "self.n.x"))
DUPLICATE = "struct Bad<T, T> { value: T }"
DERIVED = "struct Bad<T> { x: T, y: Int = 1 }"


def generic_declarations(exercise: Exercise) -> None:
    exercise.place("generic_derived.spock", DERIVED + "\n")
    wrong = []
    for i, (header, model, kind, expected) in enumerate([
        (DUPLICATE, MODEL, "error", "unverified"),
        (DUPLICATE, BOXED, "error", "unverified"),
        (DERIVED, MODEL, "error", "unverified"),
        ("struct Bad<T> { x: T, y: Int = true }", MODEL, "error", "unverified"),
        ("use generic_derived;", ROUTES["imports"][0] + MODEL, "error", "unverified"),
        ("type Bad<T, T> = | A(T)", MODEL, "error", "unverified"),
        ("struct Bad<T> { x: T }\nstruct Bad<U> { y: U }", MODEL, "error", "unverified"),
        ("type Bad = | A\nstruct Bad<T> { x: T }", MODEL, "error", "unverified"),
        ("struct Int<T> { x: T }", MODEL, "error", "unverified"),
        # Lean reserves Self and requires disjoint names in either order. Spock accepts these two.
        ("struct Bad<T> { x: T }\ntype Bad = | A", MODEL, "ok", "unverified"),
        ("struct Self<T> { x: T }", MODEL, "ok", "unverified"),
        ("struct Good<T> { x: T }\ntype Either<T, U> = | A(T) | B(U)", MODEL, "ok", "verified-full"),
        ("struct Good<T> { x: T }", BOXED, "ok", "verified-full"),
        ("struct Good<T> { x: T }\nstruct D { x: Int, y: Int = 1 }", MODEL, "ok", "verified-full"),
    ]):
        source = f"generic_declaration_{i}.spock"
        exercise.place(source, header + "\n" + model)
        outcome = exercise.engine_outcome(source, "m")
        if outcome["kind"] != kind:
            raise AssertionError((header, kind, outcome))
        result = exercise.finite(dict(graph=exercise.graph(source, exercise.home), model="m",
                                       consent=False, limit=4200, engine=None))
        print(header, outcome["kind"], result["status"], result.get("reason"), flush=True)
        if result["status"] != expected or expected == "unverified" and "generic data" not in result["reason"]:
            wrong.append((header, expected, result))
    if wrong:
        raise AssertionError(wrong)
