"""Exact integer definitions and verifiers for Collatz failure-world controls.

All worlds use the shortcut map:
  T(2n) = n,   T(2n + 1) = (mult * n + d) // 2   (when mult * n + d is even).
Zero floats are used for exact cycle/divisibility properties.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable


def word_stats(word: str, mult: int = 3) -> tuple[int, int, int, int]:
    """Return (L, O, D, B) where D = 2^L - mult^O and B is the positive parity-word sum."""
    L = len(word)
    O = word.count("1")
    D = (1 << L) - (mult ** O)
    B = 0
    j = 0
    for i, ch in enumerate(word):
        if ch == "1":
            B += (mult ** (O - 1 - j)) * (1 << i)
            j += 1
        elif ch != "0":
            raise ValueError(f"Invalid parity character {ch!r} in word {word!r}")
    return L, O, D, B


def trace_cycle(
    start: int,
    step_fn: Callable[[int], tuple[int, str]],
    max_steps: int = 200,
) -> tuple[list[int], str]:
    """Trace an exact closed integer cycle from `start` under `step_fn`."""
    x = start
    seq = [x]
    bits: list[str] = []
    for _ in range(max_steps):
        nx, b = step_fn(x)
        bits.append(b)
        if nx == start:
            return seq, "".join(bits)
        if nx in seq:
            raise AssertionError(f"Entered non-returning loop from {start}: {seq} -> {nx}")
        seq.append(nx)
        x = nx
    raise AssertionError(f"Orbit from {start} did not close within {max_steps} steps")


def make_shortcut(
    mult: int = 3,
    d: int = 1,
    overrides: dict[int, int] | None = None,
) -> Callable[[int], tuple[int, str]]:
    def step(x: int) -> tuple[int, str]:
        if overrides and x in overrides:
            return overrides[x], ("0" if x % 2 == 0 else "1")
        if x % 2 == 0:
            return x // 2, "0"
        num = mult * x + d
        assert num % 2 == 0, f"Non-even numerator {num} for x={x}, mult={mult}, d={d}"
        return num // 2, "1"

    return step


@dataclass(frozen=True)
class CycleControl:
    name: str
    kind: str  # "real_cycle_world" or "surgery_near_cycle"
    mult: int
    d: int
    start: int
    overrides: tuple[tuple[int, int], ...]
    description: str

    def build_witness(self) -> dict[str, object]:
        ov = dict(self.overrides) if self.overrides else None
        seq, word = trace_cycle(self.start, make_shortcut(self.mult, self.d, ov))
        L, O, D, B = word_stats(word, mult=self.mult)
        assert D != 0, f"{self.name}: degenerate D=0"
        # For pure 3n+d or 5n+1, exact closure means d * B == D * start (or abs(d*B) % abs(D) == 0).
        if self.kind == "real_cycle_world":
            assert (self.d * B) == (D * self.start), (
                f"{self.name}: expected d*B == D*start, got {self.d*B} vs {D*self.start}"
            )
            collatz_divides = (B % abs(D) == 0)
        else:
            # Surgery near-cycles MUST satisfy D > 0 and fail 3n+1 divisibility D | B.
            assert D > 0 and (B % abs(D) != 0), (
                f"{self.name}: surgery control failed D>0 and D∤B check (D={D}, B%D={B%abs(D)})"
            )
            collatz_divides = False
        return {
            "name": self.name,
            "kind": self.kind,
            "mult": self.mult,
            "d": self.d,
            "start": self.start,
            "L": L,
            "O": O,
            "D": D,
            "B": B,
            "B_mod_absD": B % abs(D),
            "word": word,
            "length_seq": len(seq),
            "collatz_3n1_divides": collatz_divides,
            "description": self.description,
        }


CYCLE_CONTROLS: list[CycleControl] = [
    CycleControl(
        name="3n-1_5",
        kind="real_cycle_world",
        mult=3,
        d=-1,
        start=5,
        overrides=(),
        description="3n-1 nontrivial 1-circuit cycle {5, 7, 10} (word 110, D=-1).",
    ),
    CycleControl(
        name="3n-1_17",
        kind="real_cycle_world",
        mult=3,
        d=-1,
        start=17,
        overrides=(),
        description="3n-1 nontrivial 2-circuit cycle starting at 17 (L=11, O=7, D=-139).",
    ),
    CycleControl(
        name="3n+5_19",
        kind="real_cycle_world",
        mult=3,
        d=5,
        start=19,
        overrides=(),
        description="3n+5 nontrivial cycle {19, 31, 49, 76, 38} (L=5, O=3, D=5).",
    ),
    CycleControl(
        name="3n+5_23",
        kind="real_cycle_world",
        mult=3,
        d=5,
        start=23,
        overrides=(),
        description="3n+5 nontrivial cycle {23, 37, 58, 29, 46} (L=5, O=3, D=5).",
    ),
    CycleControl(
        name="3n+7_5",
        kind="real_cycle_world",
        mult=3,
        d=7,
        start=5,
        overrides=(),
        description="3n+7 nontrivial cycle {5, 11, 20, 10} (L=4, O=2, D=7).",
    ),
    CycleControl(
        name="5n+1_13",
        kind="real_cycle_world",
        mult=5,
        d=1,
        start=13,
        overrides=(),
        description="5n+1 nontrivial cycle starting at 13 (L=7, O=3, D=101).",
    ),
    CycleControl(
        name="5n+1_17",
        kind="real_cycle_world",
        mult=5,
        d=1,
        start=17,
        overrides=(),
        description="5n+1 nontrivial cycle starting at 17 (L=7, O=3, D=101).",
    ),
    CycleControl(
        name="S20",
        kind="surgery_near_cycle",
        mult=3,
        d=1,
        start=20,
        overrides=((20, 9),),
        description="Principia ±1 one-point surgery T(20):=9 (L=8, O=5, D=13, B%13=5).",
    ),
    CycleControl(
        name="N92",
        kind="surgery_near_cycle",
        mult=3,
        d=1,
        start=92,
        overrides=((92, 47),),
        description="Principia ±1 one-point surgery T(92):=47 (L=54, O=34, D=1337216809815415).",
    ),
]


def verify_planted_5(limit: int = 1000) -> dict[str, object]:
    """Verify planted-5 wrong-target label on 3n+1 orbits for 1..limit."""
    step = make_shortcut(3, 1)
    cache: dict[int, int] = {1: 0, 5: 1}

    def hits_5_before_1(n: int) -> int:
        trail: list[int] = []
        x = n
        while x not in cache:
            trail.append(x)
            x, _ = step(x)
        val = cache[x]
        for t in trail:
            cache[t] = val
        return val

    ones = sum(hits_5_before_1(n) for n in range(1, limit + 1))
    zeros = limit - ones
    assert hits_5_before_1(5) == 1
    assert hits_5_before_1(85) == 0
    assert ones > 50 and zeros > 50
    return {
        "name": "planted-5",
        "kind": "label_control",
        "limit": limit,
        "count_hits_5": ones,
        "count_avoids_5": zeros,
        "f_5": 1,
        "f_85": 0,
        "description": "Wrong-target label: 1 iff 3n+1 hits 5 before 1 (forces positive density both sides).",
    }


def verify_5n1_growth(samples: tuple[int, ...] = (7, 11, 19, 27, 31, 41, 43, 53), steps: int = 40) -> dict[str, object]:
    """Verify empirical bit-length growth on sample odd starts under shortcut (5n+1)/2."""
    step = make_shortcut(5, 1)
    deltas = []
    for s in samples:
        x = s
        for _ in range(steps):
            x, _ = step(x)
        deltas.append(x.bit_length() - s.bit_length())
    pos_count = sum(1 for d in deltas if d > 0)
    assert pos_count > len(samples) // 2 and sum(deltas) > 0, (
        f"Expected positive growth in 5n+1, got deltas={deltas}"
    )
    return {
        "name": "5n+1-escape",
        "kind": "divergence_control",
        "samples": list(samples),
        "steps": steps,
        "bit_deltas": deltas,
        "growing_count": pos_count,
        "description": "Heuristic escape control: (5n+1)/2 has mean multiplier 5/4 > 1.",
    }


def build_all_controls() -> dict[str, object]:
    return {
        "cycles": [c.build_witness() for c in CYCLE_CONTROLS],
        "planted_5": verify_planted_5(),
        "escape_5n1": verify_5n1_growth(),
    }
