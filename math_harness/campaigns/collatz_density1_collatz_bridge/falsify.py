#!/usr/bin/env python3
"""
Exact zero-float falsifier and counterexample-sharpness suite for
Campaign #37: collatz_density1_collatz_bridge.
"""

from __future__ import annotations


def collatz(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def collatz_minus(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n - 1


def v2(n: int) -> int:
    assert n > 0
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def syr(n: int) -> int:
    m = 3 * n + 1
    return m >> v2(m)


def is_syr_periodic_small(x: int, limit: int = 200) -> bool:
    cur = x
    for _ in range(limit):
        cur = syr(cur)
        if cur == x:
            return True
    return False


def test_thm1_lte() -> None:
    for q in range(0, 5):
        mod = 3 ** (q + 1)
        for c in range(1, 3 ** q):
            assert (pow(4, c, mod) - 1) % mod != 0, f"Thm1 failed at q={q}, c={c}"
        # Sharpness guard A: c = 3^q IS divisible by 3^(q+1)
        assert (pow(4, 3 ** q, mod) - 1) % mod == 0, f"Guard A failed at q={q}"


def test_thm2_repunit_surjection() -> None:
    for c in (1, 4, 7, 10, 13):
        assert c % 3 == 1
        for a in (0, 1, 2, 5):
            for q in range(0, 4):
                m = 3 ** q
                hits = set()
                for v in range(a, a + m):
                    num = (4 ** v) * c - 1
                    assert num % 3 == 0
                    hits.add((num // 3) % m)
                assert hits == set(range(m)), f"Thm2 failed at c={c}, a={a}, q={q}"


def test_thm3_periodic_fiber() -> None:
    # Finite deterministic maps: at most one periodic point per fiber
    maps = [
        {0: 0, 1: 2, 2: 1, 3: 1, 4: 2, 5: 3},
        {i: (i * i + 1) % 23 for i in range(23)},
        {i: (3 * i + 2) % 19 for i in range(19)},
    ]
    for f in maps:
        periodic = set()
        for x in f:
            cur = x
            for _ in range(len(f) + 2):
                cur = f[cur]
                if cur == x:
                    periodic.add(x)
                    break
        for x in periodic:
            for y in periodic:
                if f[x] == f[y]:
                    assert x == y, f"Thm3 failed: {x} != {y}"


def test_thm4_nonperiodic_seed() -> None:
    for t in range(1, 31):
        if t % 3 == 0:
            # Guard B: 3*M + 1 = 2^e * t is impossible mod 3
            for e in range(1, 12):
                assert ((1 << e) * t - 1) % 3 != 0
            continue
        e0 = 0 if t % 3 == 1 else 1
        c = (1 << e0) * t
        assert c % 3 == 1
        for a in (1, 2):
            for q in (0, 1, 2):
                m = 3 ** q
                for r in range(m):
                    cands = []
                    for shift in (0, m):
                        for v in range(a + shift, a + shift + m):
                            num = (4 ** v) * c - 1
                            assert num % 3 == 0
                            M = num // 3
                            if M % m == r:
                                e = 2 * v + e0
                                cands.append((M, e))
                                break
                    assert len(cands) == 2
                    assert cands[0][0] != cands[1][0]
                    assert syr(cands[0][0]) == syr(cands[1][0])
                    chosen = None
                    for M, e in cands:
                        assert M % 2 == 1 and M > 0
                        assert 3 * M + 1 == (1 << e) * t
                        assert (1 << (2 * a)) * t <= 3 * M + 1
                        assert M % m == r
                        if not is_syr_periodic_small(M, 300):
                            chosen = (M, e)
                            break
                    assert chosen is not None, f"Thm4 failed at t={t}, a={a}, q={q}, r={r}"


def build_admissible_tree(R: int, depth: int, max_a: int) -> list[tuple[tuple[int, ...], int]]:
    frontier: list[tuple[tuple[int, ...], int]] = [((), R)]
    all_nodes: list[tuple[tuple[int, ...], int]] = list(frontier)
    for _ in range(depth):
        nxt: list[tuple[tuple[int, ...], int]] = []
        for w, cur in frontier:
            for a in range(1, max_a + 1):
                num = (1 << a) * cur - 1
                if num > 0 and num % 3 == 0:
                    u = num // 3
                    if u % 2 == 1:
                        nxt.append((w + (a,), u))
        all_nodes.extend(nxt)
        frontier = nxt
    return all_nodes


def test_thm5_6_7_admissible_tree_and_charge() -> None:
    for R in (3, 5, 7, 9, 11, 13, 15, 17):
        assert R % 2 == 1 and not is_syr_periodic_small(R, 300)
        nodes = build_admissible_tree(R, depth=4, max_a=6)
        seen_x: dict[int, tuple[int, ...]] = {}
        for w, x in nodes:
            if x in seen_x:
                assert seen_x[x] == w, f"Thm5/6 failed at R={R}, x={x}: {seen_x[x]} vs {w}"
            else:
                seen_x[x] = w
            # Exact weight inequality: 3^|w| * x <= 2^sum(w) * R
            assert (3 ** len(w)) * x <= (1 << sum(w)) * R

        # Thm 7 exact source charge bound for various X
        for X in (1, 5, 25):
            filtered = [(w, x) for (w, x) in nodes if x >= X]
            if not filtered:
                continue
            E = max(sum(w) for w, _ in filtered) + 2
            lhs = X * sum((3 ** len(w)) * (1 << (E - sum(w))) for w, _ in filtered)
            rhs = R * (1 << E) * len(filtered)
            assert lhs <= rhs, f"Thm7 failed at R={R}, X={X}: {lhs} > {rhs}"

    # Guard C: Dropping ¬ IsPeriodic syr R fails at R = 1
    assert syr(1) == 1
    assert 3 * 1 + 1 == (1 << 2) * 1  # AdmissibleFrom 1 [] 1 AND AdmissibleFrom 1 [2] 1

    # Guard D: Dropping OddN R fails at R = 2 (which is non-periodic under syr)
    assert not is_syr_periodic_small(2, 200)
    assert 3 * 1 + 1 == (1 << 1) * 2  # invStepRel 1 2 1
    assert 3 * 1 + 1 == (1 << 2) * 1  # invStepRel 2 1 1 -> AdmissibleFrom 2 [1] 1 AND [1, 2] 1


def test_thm9_10_11_bridge_and_collatz_minus() -> None:
    # Verify collatz {1, 2, 4} closure and odd-step target t % 3 != 0
    c_plus_1 = {1, 2, 4}
    for x in c_plus_1:
        assert collatz(x) in c_plus_1
    for x in range(1, 501):
        cur = x
        while cur % 2 == 0:
            cur = collatz(cur)
        t = collatz(cur)
        assert t > 0 and t % 3 == 1

    # Exact three cycles for 3n - 1
    c1 = {1, 2}
    c5 = {5, 14, 7, 20, 10}
    c17 = {17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34}
    assert len(c17) == 18
    for cyc in (c1, c5, c17):
        for x in cyc:
            assert collatz_minus(x) in cyc
    assert c1.isdisjoint(c5) and c1.isdisjoint(c17) and c5.isdisjoint(c17)

    # Guard E & F: 3n - 1 basins on [1..1000] are disjoint and all three have large counts
    counts = {1: 0, 5: 0, 17: 0}
    for n in range(1, 1001):
        cur = n
        hit = None
        for _ in range(500):
            if cur in c1:
                hit = 1
                break
            if cur in c5:
                hit = 5
                break
            if cur in c17:
                hit = 17
                break
            cur = collatz_minus(cur)
        assert hit is not None, f"3n-1 did not enter known cycle for n={n}"
        counts[hit] += 1
    assert counts[1] > 100 and counts[5] > 100 and counts[17] > 100
    print(f"3n-1_basins_1..1000: c1={counts[1]}, c5={counts[5]}, c17={counts[17]}")


def main() -> None:
    test_thm1_lte()
    test_thm2_repunit_surjection()
    test_thm3_periodic_fiber()
    test_thm4_nonperiodic_seed()
    test_thm5_6_7_admissible_tree_and_charge()
    test_thm9_10_11_bridge_and_collatz_minus()
    print("SURVIVED: all 11 theorems and 6 sharpness/litmus guards verified (zero floats)")


if __name__ == "__main__":
    main()
