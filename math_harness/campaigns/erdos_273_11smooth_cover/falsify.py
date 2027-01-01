#!/usr/bin/env python3
"""Rebuild the 720-period obstruction with integers and exact fractions.

Run without arguments to check the inequalities. With --emit-lean, print
the witness definitions, including the tree and the packed count hints.
No files are read. Factor search is intentionally incomplete. A missed
composite is charged at full price, which only makes the test harder.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, lcm, prod
import sys

PRIMES = (2, 3, 5, 7, 11)
BOX = (12, 8, 5, 5, 4)
CORE = (4, 6, 10, 16, 18, 12, 40, 30, 36)
L = 720
H = L // 2
SCALE = L * 10**10
ODD = prod(Fraction(p, p - 1) for p in PRIMES[1:])
TAIL = ODD * sum(Fraction(2 if p == 2 else 1, p**b)
                 for p, b in zip(PRIMES, BOX))


def ceiling(x):
    return -(-x.numerator // x.denominator)


def proper_factor(n):
    for d in range(3, min(5000, isqrt(n) + 1), 2):
        if n % d == 0:
            return d
    return 0


def box_data():
    rows, retained, excluded = [], [], 0
    for a in range(1, BOX[0]):
        group = []
        for b in range(BOX[1]):
            row = []
            for c, d, e in product(*(range(k) for k in BOX[2:])):
                m = 2**a * 3**b * 5**c * 7**d * 11**e
                f = proper_factor(m + 1)
                row.append(f)
                if f:
                    assert 1 < f < m + 1 and f * ((m + 1) // f) == m + 1
                    excluded += 1
                elif m >= 4:
                    retained.append(m)
                else:
                    assert m == 2
            group.append(row)
        rows.append(group)
    assert len(retained) == len(set(retained)) == 2412
    assert excluded == 6387 and set(CORE) <= set(retained)
    buckets = Counter()
    for m in sorted(retained):
        buckets[gcd(m, L)] += (SCALE + m - 1) // m
    assert len(buckets) == 24
    assert sum(buckets.values()) + ceiling(SCALE * TAIL) == 8459852211034
    return rows, dict(buckets)


ROWS, BUCKETS = box_data()
TAIL_COST = ceiling(SCALE * TAIL)


def controls():
    assert ODD == Fraction(77, 32) and TAIL_COST == 18858217526
    # A larger finite shell is bounded by the infinite geometric estimate.
    def rect(limits):
        return prod(sum(Fraction(1, p**j) for j in range(int(p == 2), b))
                    for p, b in zip(PRIMES, limits))
    assert 0 < rect([b + 3 for b in BOX]) - rect(BOX) < TAIL
    assert all(m % 2 == 0 for m in range(4, 10000)
               if all((m + 1) % d for d in range(2, isqrt(m + 1) + 1)))
    # Allowing modulus 2 changes the answer. Check the full covering period.
    system = [(0, 2), (3, 4), (5, 6), (9, 10), (9, 12), (13, 18),
              (25, 30), (25, 36), (37, 40), (13, 60), (1, 72), (1, 180)]
    assert len(set(m for _, m in system)) == len(system)
    assert all(any((n - r) % m == 0 for r, m in system) for n in range(L))
    assert sum(L // m for _, m in system) >= L
    core = tuple((r, m) for r, m in system if m in (4, 6, 10))
    rest = [m for _, m in system if m not in (4, 6, 10)]
    (x, u), (y, v) = profiles(core)
    for a, b in ((0, 1), (1, 0), (1, 1), (5, 4), (4, 5)):
        cap = sum((L // m) * 2 * max(a * u[gcd(m, L)], b * v[gcd(m, L)])
                  for m in rest)
        assert L * (a * x + b * y) <= cap


@lru_cache(None)
def profile(side):
    # Compute actual counts directly, independently of the packed Lean test.
    free = [x for x in range(H) if all(x % m != r for r, m in side)]
    mx = {}
    packed = sum(1024**x for x in free)
    assert packed % 1023 == len(free)
    for g in BUCKETS:
        h = g // 2
        counts = [0] * h
        for x in free:
            counts[x % h] += 1
        cap = max(counts)
        mx[g] = h * cap
        ones = (1024**h - 1) // 1023
        digits = packed % (1024**h - 1)
        assert (digits + (511 - cap) * ones) & (512 * ones) == 0
        if cap:
            assert (digits + (512 - cap) * ones) & (512 * ones)
    return len(free), mx


def profiles(core):
    return [profile(tuple((r // 2, m // 2) for r, m in core if r % 2 == j))
            for j in (0, 1)]


def weights(core):
    (x, u), (y, v) = profiles(core)
    mods = {m for _, m in core}
    assert len(mods) == len(core)
    for a, b in [(1, 1), (1, 0), (0, 1)] + [(v[g], u[g]) for g in BUCKETS]:
        need = SCALE * (a * x + b * y)
        available = L * max(a, b) * TAIL_COST
        for g, full in BUCKETS.items():
            rem = full - (SCALE // g if g in mods else 0)
            assert rem >= 0
            available += 2 * rem * max(a * u[g], b * v[g])
        if need > available:
            return a // gcd(a, b), b // gcd(a, b)
    return None


def routes(core, m):
    if not core:
        return [(r, r) for r in range(m)], [0]
    shifts, children = [], set()
    for r in range(m):
        h = lcm(2, *(n for x, n in core if x % 2 == r % 2))
        k = next(i * h for i in range(m) if (r - i * h) % m < gcd(h, m))
        shift = (0, k) if r % 2 else (k, 0)
        assert all((x - shift[x % 2]) % n == x for x, n in core)
        shifts.append(shift)
        children.add((r - k) % m)
    return shifts, sorted(children)


def search(core, pending):
    w = weights(core)
    if w:
        return 1, w
    best = (10**8, None)
    for m in (pending if len(pending) <= 3 else pending[:1]):
        shifts, children = routes(core, m)
        count, subtrees = 0, []
        for r in children:
            size, child = search(((r, m),) + core, tuple(q for q in pending if q != m))
            count += size
            if count >= best[0]:
                break
            subtrees.append((r, child))
        else:
            best = count, (m, shifts, subtrees)
    return best


def check_tree(tree, emit):
    hints, nodes, depths = {}, [], Counter()
    raw = 0

    def hint(mx):
        value = sum(x // (g // 2) * 1024**(g // 2) for g, x in mx.items())
        return hints.setdefault(value, 'hint' + str(len(hints)))

    def visit(core, t):
        nonlocal raw
        if len(t) == 2:
            assert weights(core) == t
            a, b = t
            (_, u), (_, v) = profiles(core)
            depths[len(core)] += 1
            return f'.leaf {a} {b} {hint(u)} {hint(v)}'
        m, shifts, children = t
        assert m in CORE and L % m == 0 and len(shifts) == m
        raw += m
        for r, shift in enumerate(shifts):
            assert shift[0] == shift[1] or all(k % 2 == 0 for k in shift)
            assert all((x - shift[x % 2]) % n == x for x, n in core)
            assert (r - shift[r % 2]) % m in dict(children)
        kids = ',\n    '.join(f'({r}, {visit(((r, m),) + core, st)})'
                             for r, st in children)
        name = 'fork' + str(len(nodes))
        nodes.append(f'private def {name} : Tree := .node {m} {shifts}\n  [ {kids} ]\n')
        return name

    root = visit((), tree)
    assert depths == {4: 5, 5: 13, 6: 83, 7: 132, 8: 40}
    assert (len(nodes), raw, len(hints)) == (44, 900, 64)
    if emit:
        print('private def box11Wits : List (List (List Nat)) := [')
        print(',\n'.join('  [\n' + ',\n'.join('    ' + str(row) for row in group)
                         + '\n  ]' for group in ROWS) + '\n]')
        print('private def buckets : List (Nat × Nat) :=', sorted(BUCKETS.items()))
        print('\n'.join(f'private def {v} : Nat := {k}' for k, v in hints.items()))
        print()
        print('\n'.join(nodes))
        print(f'private theorem tree_ok : verify 10 [] {root} = true := by decide +kernel')
    else:
        print('Computed | 8800 entries, 6387 factor witnesses, 2412 retained, 1 below threshold')
        print('Computed | 24 buckets, tail ceiling', TAIL_COST, 'at scale', SCALE)
        print('Computed | 44 internal nodes, 900 residue routes, 273 strict leaves, 0 survivors')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    controls()
    size, result = search((), CORE)
    assert size == 273 and result is not None
    check_tree(result, '--emit-lean' in sys.argv)
