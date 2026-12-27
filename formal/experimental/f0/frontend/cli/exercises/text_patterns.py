"""Source patterns retain the original tag and match only their own type."""
from __future__ import annotations

from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def text_patterns(exercise: Exercise) -> None:
    source = "ci/language_coverage/text_patterns.spock"
    for name in ("letter", "word"):
        exercise.run(source, name + "_ok", "verified-full", room=())
        exercise.run(source, name + "_bad", "refuted", room=())

    # A character is represented by an integer and a string by a list.
    # Neither representation licenses a match across source types.
    for name, before, after in (
        ("letter", "match symbol", "match 97"),
        ("word", "match label", "match [99, 97, 102, 233]"),
    ):
        path = exercise.mutate(name + "_type.spock", source, (before, after))
        request = dict(graph=exercise.graph(path, exercise.home), model=name + "_ok", consent=False, limit=10000)
        result = exercise.finite(request)
        assert result["status"] == "unverified" and "pattern type" in result["reason"], result

    # Test the codec independently of the engine, including malformed dumps.
    exercise.place("TextPatternCodec.lean", r'''
import Surface.Json
open Surface

private def roundtrip (kind payload : String) : Bool :=
  let j := obj [("kind", tag kind (.str payload)), ("span", encSpan ⟨1, 2⟩)]
  match decodePattern j with
  | .ok p => (encPattern p).compress == j.compress
  | .error _ => false

#guard roundtrip "Char" "λ" && roundtrip "Char" "'"
#guard roundtrip "Str" "" && roundtrip "Str" "\\\"λ"
#guard roundtrip "BitVec" "18u8"
#guard !(decodePatternKind "Char" (.str "")).isOk
#guard !(decodePatternKind "Char" (.str "ab")).isOk
#guard !(decodePatternKind "BitVec" (.str "'x")).isOk
#guard !(decodePatternKind "BitVec" (.str "\"abc")).isOk
''')
    check.compile_module(exercise.lean, exercise.lib, exercise.home, "TextPatternCodec")
