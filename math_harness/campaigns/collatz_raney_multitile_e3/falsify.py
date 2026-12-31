"""Exact Raney tile bounds, odd-walk minima, witnesses and word-only controls."""

import ast
from functools import cache
from heapq import merge
from itertools import count, product
from pathlib import Path
import re

LEAN = Path(__file__).with_name("Solution.lean")
# key -> length, exponent sum, largest exponent, expected B maximum
TILES = {
    "T": (17, 27, 2, 4323113533), "U": (12, 19, 2, 6906895),
    "H": (17, 27, 3, 20737064665), "L": (12, 19, 3, 18181123),
    "C": (8, 13, 3, 77587), "F": (4, 6, 3, 179), "A": (7, 11, 3, 16177),
}


@cache
def stats(k, total, cap):
    """Count words and optimize B by the first exponent, independently of F123."""
    if k == 0:
        assert total == 0
        return 1, 0
    children = [(e, stats(k - 1, total - e, cap)) for e in range(1, cap + 1)
                if k - 1 <= total - e <= cap * (k - 1)]
    return (sum(n for _, (n, _) in children),
            3 ** (k - 1) + max(b << e for e, (_, b) in children))


def block(order):
    """Return length, sum, D and the attainable B maximum by concatenation."""
    k = total = b = 0
    for tile in order:
        length, weight, _, maximum = TILES[tile]
        b = 3 ** length * b + (maximum << total)
        k += length
        total += weight
    return k, total, (1 << total) - 3 ** k, b


def ceiling(order, sign=1):
    _, _, gap, b = block(order)
    assert sign * gap > 0
    return divmod(b, sign * gap)[0]


def step(x, sign):
    v = 3 * x + sign
    e = (v & -v).bit_length() - 1
    return e, v >> e


def finish(x, sign, k, total, cap):
    for _ in range(k):
        e, x = step(x, sign)
        if e > cap:
            return None
        total -= e
    return x if total == 0 else None


def run(x, sign, order):
    for tile in order:
        x = finish(x, sign, *TILES[tile][:3])
        if x is None:
            return None
    return x


def cylinders(tile, sign):
    """Partition possible first-tile starts into disjoint odd residue classes.

    A prefix with weight s and offset b forces p*x + sign*b = 2^s mod 2^(s+1).
    Peel the last step modulo each earlier power to recover oddness throughout.
    Stop early on large ternary trees and check the remaining steps directly.
    """
    length, weight, cap, _ = TILES[tile]
    cut = weight if cap == 2 else min(weight, 14)

    def visit(k, s, b):
        if s >= cut:
            q, p = 1 << s, 3 ** k
            residue = (q - sign * b) * pow(p, -1, 2 * q) % (2 * q)
            assert residue & 1
            yield residue, 2 * q, (p * residue + sign * b) >> s, 2 * p, length - k, weight - s
            return
        remaining = length - k - 1
        for e in range(1, cap + 1):
            if remaining <= weight - s - e <= cap * remaining:
                yield from visit(k + 1, s + e, 3 * b + (1 << s))

    yield from visit(0, 0, 0)


def progression(r, modulus, y, delta, k, total):
    for j in count():
        yield r + modulus * j, y + delta * j, k, total


def starts(tile, sign):
    """Merge increasing progressions so the first success certifies minimality."""
    cap = TILES[tile][2]
    streams = (progression(*row) for row in cylinders(tile, sign))
    for x, y, k, total in merge(*streams):
        z = finish(y, sign, k, total, cap)
        if z is not None:
            yield x, z


def floors(orders, sign, limit):
    first = orders[0][0]
    assert all(order.startswith(first) for order in orders)
    minima = {}
    small = {order: [] for order in orders}
    for x, y in starts(first, sign):
        if x > limit and len(minima) == len(orders):
            break
        for order in orders:
            if x > limit and order in minima:
                continue
            z = run(y, sign, order[1:])
            if z is not None:
                if order not in minima:
                    assert run(x, sign, order) == z
                    minima[order] = x
                if x <= limit:
                    small[order].append(x)
    # Independent bounded scan catches any incomplete prefix partition.
    if limit:
        for order in orders:
            assert small[order] == [x for x in range(1, limit + 1, 2)
                                    if run(x, sign, order) is not None]
    print(f"sign {sign:+d}", f"starts through {limit}" if limit else "dual orders")
    for order in orders:
        detail = f"count {len(small[order])}, first entries {small[order][:8]}" if limit else ""
        print(order, "floor", minima[order], detail)
    return minima, small


def raney_orders(pair, depth, sign):
    """At a plus maximum all prefixes contract. At a minus minimum all expand."""
    for n in range(1, depth + 1):
        for letters in product(pair, repeat=n):
            order = "".join(letters)
            if all(sign * block(order[:i])[2] > 0 for i in range(1, n + 1)):
                yield order


def bounds():
    for tile, (k, total, cap, maximum) in TILES.items():
        n, b = stats(k, total, cap)
        assert b == maximum
        if cap == 3:
            c, parity = divmod(total - k, 2)
            f = (28 if parity else 6) * 8 ** c * 3 ** (k - c - parity)
            assert 5 * b + 3 ** k + 5 * (1 << total) == f
        gap = block(tile)[2]
        bound = ceiling(tile, 1 if gap > 0 else -1)
        print(tile, "words", n, "D", gap, "Bmax", b, "bound", bound)
        for sign in (1, -1):
            hits = [(x, y) for x in range(1, bound + 1, 2)
                    if (y := run(x, sign, tile)) is not None]
            fixed = [x for x, y in hits if x == y]
            assert fixed == ([5, 7] if tile == "F" and sign == -1 else [])
            print("  sign", sign, "starts", len(hits), "fixed", fixed)
    assert stats(17, 27, 3)[0] ** 50 > 2 ** (61 * 17)
    for r in range(16):
        m = 1
        while block("T" * m + "U" * r)[2] <= 0:
            m += 1
        order = "T" * m + "U" * r
        k, total, _, _ = block(order)
        print("binary r,m,k,E,ceiling", r, m, k, total, ceiling(order))
        if r <= 11:
            assert ceiling(order) <= 57181
        if r == 11:
            assert (m, k, total, ceiling(order)) == (4, 200, 317, 57181)
    for order, expected in {"H": 4084, "HL": 7743, "HLL": 20055, "C": 47,
                            "CCF": 129, "CA": 124, "CAA": 313, "CAAA": 1492}.items():
        assert ceiling(order) == expected
        print("plus suffix", order, ceiling(order))
    for order in ("HLLL", "CF", "CAAAA"):
        print("expanding", order, "D", block(order)[2], "minus bound", ceiling(order, -1))


# Expected least starts for the plus and minus maps on identical tile orders.
EXPECTED = {
    "T": (38891, 40287), "TT": (151817345, 96706325), "TU": (3832491, 4744575),
    "U": (897, 2175), "UU": (968193, 187231),
    "H": (171, 13), "HH": (10593, 10519), "HL": (5959, 2039),
    "HHH": (188841, 1826593), "HHL": (283261, 353987),
    "HLH": (283261, 353987), "HLL": (113433, 336003),
    "L": (97, 9), "LL": (3769, 1289), "LLL": (95711, 9351),
    "C": (109, 9), "CC": (733, 1535), "F": (9, 3), "FC": (97, 647), "FF": (55, 5),
    "CA": (189, 13), "CCC": (11099, 14975), "CCA": (3769, 14573),
    "CAC": (7945, 6933), "CAA": (7399, 6933),
    "A": (83, 7), "AA": (145, 9), "AAA": (9703, 7993),
}


def comparisons():
    seen = set()
    for pair, depth, limit in (("TU", 2, 57181), ("HL", 3, 20055),
                               ("CF", 2, 129), ("CA", 3, 1492)):
        for direction in (1, -1):
            orders = list(raney_orders(pair, depth, direction))
            seen.update(orders)
            for column, sign in enumerate((1, -1)):
                minima, small = floors(orders, sign, limit if direction == 1 else 0)
                assert minima == {o: EXPECTED[o][column] for o in orders}
                if direction == sign == 1:
                    assert all(not small[o] for o in orders if len(o) == depth)
                    if pair == "HL":
                        assert small["HL"] == [5959] and small["HH"] == [10593]
                    if pair == "TU":
                        assert small["T"] == [38891, 40903, 54537]
    assert seen == EXPECTED.keys()


def witnesses(source):
    # Replay the exact Lean data without using any Lean evaluation.
    for name, order in (("T17_T12_123_r3", "HLLLH"), ("C8_A7_123_r4", "CAAAAC")):
        body = source.split("theorem " + name, 1)[1].split(" := by", 1)[0]
        words = [ast.literal_eval(w) for w in re.findall(r"Word := (\[[0-9, ]+\])", body)]
        xs = [int(x) for x in re.findall(r"let x\d+ := (\d+)", body)]
        assert len(words) == 2 and len(xs) == len(order) + 1
        assert xs[0] & 1 and xs[0] != xs[-1]
        for i, tile in enumerate(order):
            word = words[int(tile != order[0])]
            k, total, cap, _ = TILES[tile]
            assert len(word) == k and sum(word) == total and max(word) == cap == 3
            x = xs[i]
            for expected in word:
                e, x = step(x, 1)
                assert e == expected and x > 0 and x & 1
            assert x == xs[i + 1]
        assert xs[-2] > max(xs[:-2] + xs[-1:])
        assert block(order[:-1])[2] < 0 < block(order[-1])[2]
        print(order, "local peak", xs[-2])

    for sign in (1, -1):
        x = 5
        trace = [x]
        for _ in range(4):
            e, x = step(x, sign)
            trace.append(x)
        if sign < 0:
            assert trace == [5, 7, 5, 7, 5]
            assert [step(y, sign)[0] for y in trace[:-1]] == [1, 2, 1, 2]
        else:
            assert run(5, sign, "F") is None
        print("sign", sign, "from 5", trace)


def exponents(word):
    if not isinstance(word, str) or "1" not in word or set(word) - {"0", "1"}:
        raise ValueError("expected binary shortcut word with an odd step")
    indices = [i for i, bit in enumerate(word) if bit == "1"]
    return tuple(b - a for a, b in zip(indices, indices[1:] + [len(word) + indices[0]]))


def prefixes(es):
    """Yield the coefficients in q*y = p*x + b after each odd step."""
    p, q, b = 1, 1, 0
    for e in es:
        p, q, b = 3 * p, q << e, 3 * b + q
        yield p, q, b


def check_cycle(world):
    es = exponents(world["word"])
    n = len(es)
    gap = (1 << sum(es)) - 3 ** n
    if gap <= 0:
        return True, f"D={gap} precludes a positive plus cycle"

    # For each cyclic shift the same positive D multiplies its start to give B.
    # Thus B orders the starts. No division or congruence modulo D is needed.
    rotations = [es[i:] + es[:i] for i in range(n)]
    ranked = [(list(prefixes(rot))[-1][2], rot) for rot in rotations]
    for extremum, (bound, rot) in (("maximum", max(ranked)), ("minimum", min(ranked))):
        for depth, (p, q, b) in enumerate(prefixes(rot[:-1]), 1):
            if extremum == "maximum" and p >= q:
                return True, f"noncontracting maximum prefix of length {depth}"
            # Odd endpoint forces p*x+b == q modulo 2*q, hence x >= r.
            r = (q - b) * pow(p, -1, 2 * q) % (2 * q)
            if gap * r > bound:
                return True, (f"{extremum} prefix {depth} of {n}, E={q.bit_length()-1}, "
                              f"r={r}, D*r={gap*r} > B={bound}")
    return False, "no contradiction from strict prefixes"


def check_planted5(_):
    return False, "trajectory labels supply no closed word"


def check_escape5n1(_):
    return False, "open prefixes supply no closed word"


def audit(source):
    assert re.findall(r"^import .*", source, re.M) == ["import Init"]
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|Mathlib)\b"
                         r"|debug\.skipKernelTC|\+native", source)
    names = re.findall(r"^theorem (\w+)", source, re.M)
    assert len(names) == 15
    assert names == re.findall(r"^#print axioms RaneyE3\.(\w+)", source, re.M)
    assert all(len(line) < 80 for line in source.splitlines()
               if line.startswith("#print axioms "))
    script = Path(__file__).read_text(encoding="utf-8")
    assert chr(47) not in script
    tree = ast.parse(script)
    for node in ast.walk(tree):
        assert not isinstance(node, (ast.Div, ast.FloorDiv, ast.Pass))
        if isinstance(node, ast.Constant):
            assert not isinstance(node.value, (float, complex))
    # The checker depends only on the parity word.
    checker = next(node for node in tree.body
                   if isinstance(node, ast.FunctionDef) and node.name == "check_cycle")
    references = [node for node in ast.walk(checker)
                  if isinstance(node, ast.Name) and node.id == "world"]
    assert len(references) == 1
    assert any(isinstance(node, ast.Subscript) and node.value is references[0]
               and ast.literal_eval(node.slice) == "word" for node in ast.walk(checker))
    for n in range(1, 17):
        for pair in ("10", "01"):
            assert not check_cycle({"word": pair * n})[0]
    print("Static checks and trivial cycles OK")


def controls():
    # Canonical cycle and surgery words from the harness control suite.
    words = (
        ("3n-1_5", "110"),
        ("3n-1_17", "11110111000"),
        ("3n+5_19", "11100"),
        ("3n+5_23", "11010"),
        ("3n+7_5", "1100"),
        ("5n+1_13", "1110000"),
        ("5n+1_17", "1100100"),
        ("S20", "01011101"),
        ("N92", "011110101101110111101001110110111111001111000101010001"),
    )
    for name, word in words:
        breaks, detail = check_cycle({"word": word})
        assert breaks, (name, detail)
        print(f"[BREAKS] {name} {detail}")
    for name, check in (("planted-5", check_planted5), ("5n+1-escape", check_escape5n1)):
        breaks, detail = check({})
        assert not breaks, (name, detail)
        print(f"[BLIND] {name} {detail}")
    print("Cycle and surgery controls: 9 of 9 BREAKS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    lean = LEAN.read_text(encoding="utf-8")
    audit(lean)
    bounds()
    comparisons()
    witnesses(lean)
    controls()
    print("All exact checks OK")
