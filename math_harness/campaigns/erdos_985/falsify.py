#!/usr/bin/env python3
"""
Exact Certificate Generator & Falsifier for Erdős Problem #985:
"Does every odd prime p have a prime primitive root q < p?"

Verifies every odd prime p <= 100,000 with exact integer arithmetic,
computes exact statistics (using fractions.Fraction), and writes the
exact witness table for all 405 odd primes p <= 2791 to witnesses_2791.json.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
from typing import Any


LIMIT = 100_000
GRH_THRESHOLD = 2791
LEAN_BOUND = 300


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


def is_prime_exact(n: int) -> bool:
    """Independent deterministic trial-division primality check."""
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


def verify_prime_factors_complete(m: int, fs: list[int], is_prime_arr: bytearray) -> bool:
    """Exact verification that fs is the complete set of distinct prime factors of m."""
    if m < 1:
        return False
    rem = m
    for r in fs:
        if r < 2 or not is_prime_arr[r]:
            return False
        if m % r != 0:
            return False
        while rem % r == 0:
            rem //= r
    return rem == 1


def verify_primitive_root_cert(p: int, q: int, fs: list[int], is_prime_arr: bytearray) -> bool:
    """Exact integer verification of a prime primitive root certificate (p, q, fs)."""
    if not (p >= 3 and p % 2 == 1 and is_prime_arr[p]):
        return False
    if not (2 <= q < p and is_prime_arr[q]):
        return False
    if not verify_prime_factors_complete(p - 1, fs, is_prime_arr):
        return False
    if pow(q, p - 1, p) != 1:
        return False
    for r in fs:
        if pow(q, (p - 1) // r, p) == 1:
            return False
    return True


def main() -> int:
    primes, is_prime_arr = sieve_primes(LIMIT)
    assert len(primes) == 9592, f"Expected 9592 primes <= {LIMIT}, got {len(primes)}"
    odd_primes = primes[1:]
    assert len(odd_primes) == 9591, f"Expected 9591 odd primes <= {LIMIT}, got {len(odd_primes)}"

    witnesses_2791: list[dict[str, Any]] = []
    counterexamples: list[int] = []

    max_q_2791 = (0, 0)  # (q, p)
    max_q_all = (0, 0)   # (q, p)
    worst_ratio_2791 = (Fraction(0, 1), 0, 0)  # (q/p, q, p)
    worst_ratio_all = (Fraction(0, 1), 0, 0)   # (q/p, q, p)
    worst_ratio_gt3 = (Fraction(0, 1), 0, 0)   # (q/p, q, p) for p > 3
    worst_ratio_gt2791 = (Fraction(0, 1), 0, 0)  # (q/p, q, p) for p > 2791

    count_le_300 = 0
    max_q_300 = (0, 0)

    for p in odd_primes:
        fs = distinct_prime_factors(p - 1, primes)
        assert verify_prime_factors_complete(p - 1, fs, is_prime_arr), f"Factorization failed for {p - 1}"

        found_q: int | None = None
        for q in primes:
            if q >= p:
                break
            if pow(q, p - 1, p) != 1:
                continue
            is_prim_root = True
            for r in fs:
                if pow(q, (p - 1) // r, p) == 1:
                    is_prim_root = False
                    break
            if is_prim_root:
                found_q = q
                break

        if found_q is None:
            counterexamples.append(p)
            continue

        assert verify_primitive_root_cert(p, found_q, fs, is_prime_arr), (
            f"Certificate verification failed for p={p}, q={found_q}, fs={fs}"
        )

        ratio = Fraction(found_q, p)
        if found_q > max_q_all[0]:
            max_q_all = (found_q, p)
        if ratio > worst_ratio_all[0]:
            worst_ratio_all = (ratio, found_q, p)
        if p > 3 and ratio > worst_ratio_gt3[0]:
            worst_ratio_gt3 = (ratio, found_q, p)
        if p > GRH_THRESHOLD and ratio > worst_ratio_gt2791[0]:
            worst_ratio_gt2791 = (ratio, found_q, p)

        if p <= LEAN_BOUND:
            count_le_300 += 1
            if found_q > max_q_300[0]:
                max_q_300 = (found_q, p)

        if p <= GRH_THRESHOLD:
            # Independent trial-division double check for every p <= 2791
            assert is_prime_exact(p) and is_prime_exact(found_q)
            for r in fs:
                assert is_prime_exact(r)
            if found_q > max_q_2791[0]:
                max_q_2791 = (found_q, p)
            if ratio > worst_ratio_2791[0]:
                worst_ratio_2791 = (ratio, found_q, p)
            witnesses_2791.append(
                {
                    "p": p,
                    "q": found_q,
                    "prime_factors_p_minus_1": fs,
                }
            )

    assert len(counterexamples) == 0, f"Found counterexamples: {counterexamples}"
    assert len(witnesses_2791) == 405, f"Expected 405 odd primes <= {GRH_THRESHOLD}, got {len(witnesses_2791)}"
    assert count_le_300 == 61, f"Expected 61 odd primes <= {LEAN_BOUND}, got {count_le_300}"

    out_dir = Path(__file__).resolve().parent
    witness_path = out_dir / "witnesses_2791.json"
    payload = {
        "problem": "Erdos #985: Every odd prime p has a prime primitive root q < p",
        "bound_witnesses": GRH_THRESHOLD,
        "odd_primes_in_witnesses": len(witnesses_2791),
        "audited_bound": LIMIT,
        "odd_primes_audited": len(odd_primes),
        "counterexamples": 0,
        "stats": {
            "le_300": {
                "count": count_le_300,
                "max_q": max_q_300[0],
                "max_q_at_p": max_q_300[1],
            },
            "le_2791": {
                "count": len(witnesses_2791),
                "max_q": max_q_2791[0],
                "max_q_at_p": max_q_2791[1],
                "worst_ratio": str(worst_ratio_2791[0]),
                "worst_ratio_float": float(worst_ratio_2791[0]),
                "worst_ratio_q": worst_ratio_2791[1],
                "worst_ratio_p": worst_ratio_2791[2],
            },
            "le_100000": {
                "count": len(odd_primes),
                "max_q": max_q_all[0],
                "max_q_at_p": max_q_all[1],
                "worst_ratio_overall": str(worst_ratio_all[0]),
                "worst_ratio_overall_q": worst_ratio_all[1],
                "worst_ratio_overall_p": worst_ratio_all[2],
                "worst_ratio_p_gt_3": str(worst_ratio_gt3[0]),
                "worst_ratio_p_gt_3_float": float(worst_ratio_gt3[0]),
                "worst_ratio_p_gt_3_q": worst_ratio_gt3[1],
                "worst_ratio_p_gt_3_p": worst_ratio_gt3[2],
                "worst_ratio_p_gt_2791": str(worst_ratio_gt2791[0]),
                "worst_ratio_p_gt_2791_float": float(worst_ratio_gt2791[0]),
                "worst_ratio_p_gt_2791_q": worst_ratio_gt2791[1],
                "worst_ratio_p_gt_2791_p": worst_ratio_gt2791[2],
            },
        },
        "witnesses": witnesses_2791,
    }
    witness_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    print(f"ERDOS #985 FALSIFIER PASSED: 0 counterexamples among {len(odd_primes)} odd primes <= {LIMIT}")
    print(f"  p <= 300:    {count_le_300} odd primes, max q(p) = {max_q_300[0]} at p = {max_q_300[1]}")
    print(
        f"  p <= 2791:   {len(witnesses_2791)} odd primes, max q(p) = {max_q_2791[0]} at p = {max_q_2791[1]}, "
        f"worst q/p = {worst_ratio_2791[0]} ({float(worst_ratio_2791[0]):.6f}) at p = {worst_ratio_2791[2]}"
    )
    print(
        f"  p <= 100000: {len(odd_primes)} odd primes, max q(p) = {max_q_all[0]} at p = {max_q_all[1]}, "
        f"worst q/p (overall) = {worst_ratio_all[0]} at p = {worst_ratio_all[2]}, "
        f"worst q/p (p > 3) = {worst_ratio_gt3[0]} ({float(worst_ratio_gt3[0]):.6f}) at p = {worst_ratio_gt3[2]}, "
        f"worst q/p (p > 2791) = {worst_ratio_gt2791[0]} ({float(worst_ratio_gt2791[0]):.6f}) at p = {worst_ratio_gt2791[2]}"
    )
    print(f"  Saved {len(witnesses_2791)} exact witnesses to {witness_path.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
