"""Extract only intact benchmark series. No interpolation over missing rows."""
from dataclasses import dataclass
import re
import sys
from pathlib import Path

from bench import SIZES


@dataclass(frozen=True)
class Point:
    status: str
    seconds: float
    peak_kib: int

    def successful_seconds(self) -> float | None:
        return self.seconds if self.status == "complete" else None


def slope_us(n: int, a: float, m: int, b: float) -> float:
    return (b - a) * 1e6 / (m - n)


def parse(lines: list[str]) -> dict[tuple[int, str], Point]:
    points: dict[tuple[int, str], Point] = {}
    captured: dict[int, str] = {}
    runs: set[str] = set()
    packets: set[int] = set()
    current = None

    def add(n: int, name: str, value: Point) -> None:
        if (n, name) in points:
            raise ValueError(f"duplicate {name} at {n}")
        points[n, name] = value

    for line in lines:
        match = re.search(r"\bCAPTURE (\d+) (\d+) ([a-f0-9]{64}) ([a-f0-9]{64})$", line)
        if match:
            size, ms, digest, nonce = match.groups()
            if nonce in runs:
                raise ValueError("repeated invocation")
            runs.add(nonce)
            captured[int(size)] = digest
            add(int(size), "Capture", Point("complete", int(ms) / 1000, 0))
        match = re.search(r"\bPACKET (\d+) (\d+) ([a-f0-9]{64})$", line)
        if match:
            current = int(match[1])
            if captured.get(current) != match[3] or current in packets:
                raise ValueError(f"repeated packet or wrong digest at {current}")
            packets.add(current)
        match = re.search(r"\bPHASE (\w+) (\d+)$", line)
        if match and current is not None:
            add(current, match[1], Point("diagnostic", int(match[2]) / 1e9, 0))
        match = re.search(r"\bBENCH (\d+) (\w+) (\w+) ([\d.]+) s (\d+) KiB$", line)
        if match:
            size, name, status, sec, kib = match.groups()
            add(int(size), name, Point(status, float(sec), int(kib)))
            if current != int(size):
                raise ValueError(f"wrong measurement size {size}")
    if set(captured) != set(SIZES) or packets != set(SIZES):
        raise ValueError("missing or extra packets")
    for n in SIZES:
        if (n, "Profile") not in points:
            raise ValueError(f"missing profile at {n}")
    return points


def table(points: dict[tuple[int, str], Point]) -> None:
    print("stage,states,status,seconds,peak_KiB,us_per_added_state")
    for name in sorted({phase for _, phase in points}):
        previous = None
        for n in SIZES:
            point = points.get((n, name))
            if point is None:
                previous = None
                continue
            seconds = point.successful_seconds()
            if point.status == "diagnostic":
                seconds = point.seconds
            marginal = ""
            if seconds is not None and previous is not None:
                marginal = f"{slope_us(*previous, n, seconds):.3f}"
            print(f"{name},{n},{point.status},{point.seconds:.6f},{point.peak_kib or ''},{marginal}")
            previous = (n, seconds) if seconds is not None else None


if __name__ == "__main__":
    table(parse(Path(sys.argv[1]).read_text().splitlines()))
