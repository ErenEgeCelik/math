#!/usr/bin/env python3
"""
Stage 1 Falsifier & 7-Chunk Witness Generator for Campaign `erdos_985_full`:
Full Finite Base of Erdős Problem #985 — ALL 405 Odd Primes 3 <= p <= 2791.

Independently verifies:
1. Every odd prime 3 <= p <= 2791 has a prime primitive root q(p) < p and
   complete distinct prime factorization fs of p - 1.
2. The 7 contiguous intervals
     [3, 300], [301, 650], [651, 1050], [1051, 1450],
     [1451, 1900], [1901, 2350], [2351, 2791]
   partition all 405 odd primes with 0 gaps and 0 overlaps.
3. Every chunk passes an exact Python mirror of the Lean 4 kernel checker
   (`isPrimRootCert` and `allOddPrimesInRangeCovered`).
4. Extended audit up to p <= 100,000 confirms 0 counterexamples among all 9,591 odd primes.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
from typing import Any


AUDIT_LIMIT = 100_000
GRH_THRESHOLD = 2791

INTERVALS: list[tuple[int, int]] = [
    (3, 300),
    (301, 650),
    (651, 1050),
    (1051, 1450),
    (1451, 1900),
    (1901, 2350),
    (2351, 2791),
]


def sieve_primes(limit: int) -> tuple[list[int], bytearray]:
    """Exact Sieve of Eratosthenes up to limit (inclusive)."""
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    i = 2
    while i * i <= limit:
        if is_prime[i]:
            step = i
            start = i * i
            is_prime[start : limit + 1 : step] = b"\x00" * (((limit - start) // step) + 1)
        i += 1
    primes = [n for n in range(2, limit + 1) if is_prime[n]]
    return primes, is_prime


def distinct_prime_factors(n: int, primes: list[int]) -> list[int]:
    """Return sorted list of distinct prime factors of n >= 1."""
    assert n >= 1
    factors: list[int] = []
    rem = n
    for p in primes:
        if p * p > rem:
            break
        if rem % p == 0:
            factors.append(p)
            while rem % p == 0:
                rem //= p
    if rem > 1:
        factors.append(rem)
    return factors


# --- Exact Python mirror of Lean 4 core definitions ---

def lean_pow_mod(b: int, e: int, m: int) -> int:
    if e == 0:
        return 1 % m
    h = lean_pow_mod(b, e // 2, m)
    sq = (h * h) % m
    return (sq * (b % m)) % m if (e % 2 == 1) else sq


def lean_is_prime_check(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def lean_strip_all_factors(m: int, fs: list[int]) -> int:
    rem = m
    for r in fs:
        if r >= 2:
            while rem % r == 0:
                rem //= r
    return rem


def lean_has_valid_prime_factors(m: int, fs: list[int]) -> bool:
    if m == 0:
        return False
    if not all(lean_is_prime_check(r) and (m % r == 0) for r in fs):
        return False
    return lean_strip_all_factors(m, fs) == 1


def lean_is_prim_root_cert(p: int, q: int, fs: list[int]) -> bool:
    if not (q < p):
        return False
    if not lean_is_prime_check(p):
        return False
    if not lean_is_prime_check(q):
        return False
    if not lean_has_valid_prime_factors(p - 1, fs):
        return False
    if lean_pow_mod(q, p - 1, p) != 1:
        return False
    return all(lean_pow_mod(q, (p - 1) // r, p) != 1 for r in fs)


def lean_all_odd_primes_in_range_covered(
    lo: int, hi: int, ws: list[tuple[int, int, list[int]]]
) -> bool:
    if not all(lean_is_prim_root_cert(p, q, fs) for (p, q, fs) in ws):
        return False
    present = {p for (p, _, _) in ws}
    for n in range(lo, hi + 1):
        if n % 2 == 1 and lean_is_prime_check(n):
            if n not in present:
                return False
    return True


def main() -> int:
    # 1. Verify interval partition invariants
    assert INTERVALS[0][0] == 3, "First interval must start at 3"
    assert INTERVALS[-1][1] == GRH_THRESHOLD, f"Last interval must end at {GRH_THRESHOLD}"
    for idx in range(len(INTERVALS)):
        lo, hi = INTERVALS[idx]
        assert lo <= hi, f"Empty interval {(lo, hi)}"
        if idx > 0:
            prev_lo, prev_hi = INTERVALS[idx - 1]
            assert lo == prev_hi + 1, f"Gap/overlap between {(prev_lo, prev_hi)} and {(lo, hi)}"

    # 2. Sieve primes and find minimal prime primitive root q(p) < p
    primes, is_prime_arr = sieve_primes(AUDIT_LIMIT)
    assert len(primes) == 9592
    odd_primes = primes[1:]
    assert len(odd_primes) == 9591

    witnesses_all_2791: list[tuple[int, int, list[int]]] = []
    max_q_2791 = (0, 0)
    worst_ratio_2791 = (Fraction(0, 1), 0, 0)
    worst_ratio_gt3_2791 = (Fraction(0, 1), 0, 0)
    max_q_100k = (0, 0)

    for p in odd_primes:
        fs = distinct_prime_factors(p - 1, primes)
        found_q: int | None = None
        for q in primes:
            if q >= p:
                break
            if pow(q, p - 1, p) != 1:
                continue
            if all(pow(q, (p - 1) // r, p) != 1 for r in fs):
                found_q = q
                break
        assert found_q is not None, f"COUNTEREXAMPLE FOUND at p = {p}"
        if found_q > max_q_100k[0]:
            max_q_100k = (found_q, p)

        if p <= GRH_THRESHOLD:
            assert lean_is_prim_root_cert(p, found_q, fs), (
                f"Lean mirror cert failed for {(p, found_q, fs)}"
            )
            witnesses_all_2791.append((p, found_q, fs))
            ratio = Fraction(found_q, p)
            if found_q > max_q_2791[0]:
                max_q_2791 = (found_q, p)
            if ratio > worst_ratio_2791[0]:
                worst_ratio_2791 = (ratio, found_q, p)
            if p > 3 and ratio > worst_ratio_gt3_2791[0]:
                worst_ratio_gt3_2791 = (ratio, found_q, p)

    assert len(witnesses_all_2791) == 405, f"Expected 405 odd primes <= 2791, got {len(witnesses_all_2791)}"

    # 3. Partition into 7 contiguous intervals and verify 0 gaps / 0 overlaps
    chunks: list[dict[str, Any]] = []
    seen_primes: list[int] = []
    for idx, (lo, hi) in enumerate(INTERVALS, start=1):
        chunk_ws = [w for w in witnesses_all_2791 if lo <= w[0] <= hi]
        assert len(chunk_ws) > 0, f"Chunk {idx} [{lo}, {hi}] is empty"
        assert lean_all_odd_primes_in_range_covered(lo, hi, chunk_ws), (
            f"Chunk {idx} [{lo}, {hi}] failed Lean mirror range coverage check"
        )
        chunk_max_q = max(chunk_ws, key=lambda w: w[1])
        seen_primes.extend(w[0] for w in chunk_ws)
        chunks.append(
            {
                "chunk_id": idx,
                "lo": lo,
                "hi": hi,
                "count": len(chunk_ws),
                "max_q": chunk_max_q[1],
                "max_q_at_p": chunk_max_q[0],
                "witnesses": [
                    {"p": p, "q": q, "fs": fs} for (p, q, fs) in chunk_ws
                ],
            }
        )

    expected_primes = [w[0] for w in witnesses_all_2791]
    assert len(seen_primes) == 405, f"Union size mismatch: {len(seen_primes)}"
    assert len(set(seen_primes)) == 405, "Overlap detected across chunks"
    assert seen_primes == expected_primes, "Gap or ordering mismatch across chunks"

    # 4. Write witnesses_7chunks.json
    out_path = Path(__file__).resolve().parent / "witnesses_7chunks.json"
    payload = {
        "campaign": "erdos_985_full",
        "bound": GRH_THRESHOLD,
        "total_odd_primes": len(witnesses_all_2791),
        "audited_bound": AUDIT_LIMIT,
        "audited_odd_primes": len(odd_primes),
        "counterexamples": 0,
        "max_q_le_2791": {"q": max_q_2791[0], "p": max_q_2791[1]},
        "worst_ratio_le_2791": {
            "ratio": str(worst_ratio_2791[0]),
            "q": worst_ratio_2791[1],
            "p": worst_ratio_2791[2],
        },
        "worst_ratio_gt3_le_2791": {
            "ratio": str(worst_ratio_gt3_2791[0]),
            "q": worst_ratio_gt3_2791[1],
            "p": worst_ratio_gt3_2791[2],
        },
        "max_q_le_100000": {"q": max_q_100k[0], "p": max_q_100k[1]},
        "chunks": chunks,
    }
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    print(
        f"ERDOS #985 FULL FALSIFIER PASSED: all {len(witnesses_all_2791)} odd primes in [3, {GRH_THRESHOLD}] "
        f"verified across {len(chunks)} contiguous chunks (0 gaps, 0 overlaps, 0 counterexamples up to {AUDIT_LIMIT})."
    )
    for c in chunks:
        print(
            f"  Chunk {c['chunk_id']}: [{c['lo']:4d}, {c['hi']:4d}] -> {c['count']:2d} odd primes, "
            f"max q = {c['max_q']} at p = {c['max_q_at_p']}"
        )
    print(
        f"  Global [3, 2791]: max q = {max_q_2791[0]} at p = {max_q_2791[1]}, "
        f"worst q/p = {worst_ratio_2791[0]} (p={worst_ratio_2791[2]}), "
        f"worst q/p (p>3) = {worst_ratio_gt3_2791[0]} (p={worst_ratio_gt3_2791[2]})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
