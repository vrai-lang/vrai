"""Minimize a program while a predicate holds: whole items, then lines, then line contents.

The predicate is the caller's, so the same loop shrinks a three-checker disagreement or a
planted one in a test. Each distinct candidate is tried once; the budget counts predicate
calls, which dominate (an F0029 run costs seconds). An optional cheap `keep` filter (the
Rust engine still reports the same outcome, say) runs first and is not charged.
"""
from __future__ import annotations

import re
import sys
from collections.abc import Callable
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "fuzz"))
from fuzz import candidates as expression_candidates  # noqa: E402


def list_candidates(line: str) -> list[str]:
    """Drop one element of an `any { .. }` choice or a `[..]` model list on this line."""
    out = []
    for m in re.finditer(r"(any(?:\s+\w+\s*(?::|in)\s*[^{]+)?\s*\{)|(=\s*\[)", line):
        start = m.end()
        depth, cur, parts, end = 0, "", [], None
        for i in range(start, len(line)):
            ch = line[i]
            if ch in "({[":
                depth += 1
            elif ch in ")}]":
                if depth == 0:
                    end = i
                    break
                depth -= 1
            if ch == "," and depth == 0:
                parts.append(cur)
                cur = ""
            else:
                cur += ch
        if end is None:
            continue
        parts.append(cur)
        parts = [p.strip() for p in parts if p.strip()]
        if len(parts) > 1:
            for i in range(len(parts)):
                rest = parts[:i] + parts[i + 1:]
                pad = " " if m.group(1) else ""
                out.append(line[:start] + pad + ", ".join(rest) + pad + line[end:])
        if m.group(1) and re.fullmatch(r"any\s*\{", m.group(1)) and parts:
            # An unbound choice can become one of its arms.
            out.extend(line[:m.start()] + p + line[end + 1:] for p in parts)
    return out


def item_starts(lines: list[str]) -> list[int]:
    starts, depth = [], 0
    for i, line in enumerate(lines):
        if depth == 0:
            starts.append(i)
        depth += line.count("{") - line.count("}")
    return starts


def members(lines: list[str]) -> list[tuple[int, int]]:
    """Line ranges of the members of every impl: a member opens at depth 1."""
    out, depth, start = [], 0, None
    for i, line in enumerate(lines):
        if depth == 1 and re.match(r"\s+(action|fn)\b", line):
            start = i
        depth += line.count("{") - line.count("}")
        if start is not None and depth == 1:
            out.append((start, i + 1))
            start = None
    return out


def shrink(text: str, holds: Callable[[str], bool], budget: int = 80,
           keep: Callable[[str], bool] | None = None) -> tuple[str, int]:
    lines = text.splitlines()
    tried: dict[str, bool] = {}
    calls = 0

    def check(candidate: list[str]) -> bool:
        nonlocal calls
        key = "\n".join(candidate) + "\n"
        if key not in tried:
            if keep is not None and not keep(key):
                tried[key] = False
                return False
            if calls >= budget:
                return False
            calls += 1
            tried[key] = holds(key)
        return tried[key]

    progress = True
    while progress and calls < budget:
        progress = False
        spans = [(s, e) for s, e in members(lines)]
        starts = item_starts(lines)
        spans += [(s, starts[k + 1] if k + 1 < len(starts) else len(lines)) for k, s in enumerate(starts)]
        for s, e in sorted(spans, key=lambda r: r[0] - r[1]):
            candidate = lines[:s] + lines[e:]
            if candidate and check(candidate):
                lines, progress = candidate, True
                break
        if progress:
            continue
        for i in range(len(lines)):
            candidate = lines[:i] + lines[i + 1:]
            if candidate and check(candidate):
                lines, progress = candidate, True
                break
        if progress:
            continue
        for i, line in enumerate(lines):
            for smaller in list_candidates(line) + expression_candidates(line):
                if check(lines[:i] + [smaller] + lines[i + 1:]):
                    lines[i], progress = smaller, True
                    break
            if progress:
                break
    return "\n".join(lines) + "\n", calls
