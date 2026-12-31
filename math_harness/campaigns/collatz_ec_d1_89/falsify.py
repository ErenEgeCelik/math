#!/usr/bin/env python3
"""Cross-check cheap fixed-lag D=1 exits by integer forward and reverse searches."""

from dataclasses import dataclass


@dataclass(frozen=True, order=True)
class Witness:
    k: int
    p: int
    ap: int
    word: tuple[int, ...]


def exit_constant(a):
    return 2 ** (a - 1) - 1


def split(value):
    assert value > 0
    power = value & -value
    return power.bit_length() - 1, value // power


def strip_prefix(k, x):
    word = []
    for remaining in range(k - 1, -1, -1):
        value = x - 3**remaining
        if value <= 0 or value % 2:
            return None
        exponent, x = split(value)
        word.append(exponent)
    return x, tuple(word)


def forward(a, k, p):
    valuation, x = split(exit_constant(a) * p + 3**k)
    ap = valuation + 1
    if not 2 <= ap <= a:
        return None
    prefix = strip_prefix(k, x)
    if prefix is None:
        return None
    x, word = prefix
    budget = a - ap - (sum(word) - k)
    seen = set()
    while budget >= 0 and x != 1:
        if x > 2**budget or x in seen:
            return None
        seen.add(x)
        exponent, x = split(3 * x - 1)
        budget -= exponent - 1
        word += (exponent,)
    if budget == 0:
        return Witness(k, p, ap, word)
    return None


def reverse_tails(x, budget, word=()):
    yield x, budget, word
    # An exponent of one reduces the predecessor for x > 1.
    # Every higher exponent spends budget. Skip the self-loop at 1.
    for exponent in range(1, budget + 2):
        previous, remainder = divmod(2**exponent * x + 1, 3)
        if not remainder and previous > 1:
            yield from reverse_tails(
                previous, budget - (exponent - 1), (exponent, *word)
            )


def reverse_prefixes(k, remaining, x, budget, word):
    if not remaining:
        if not budget:
            yield x, word
        return
    offset = 3 ** (k - remaining)
    for exponent in range(1, budget + 2):
        yield from reverse_prefixes(
            k,
            remaining - 1,
            offset + 2**exponent * x,
            budget - (exponent - 1),
            (exponent, *word),
        )


def backward(a, limit):
    found = set()
    for ap in range(2, a + 1):
        for x, budget, tail in reverse_tails(1, a - ap):
            for k in range(1, limit + 1):
                for initial, word in reverse_prefixes(k, k, x, budget, tail):
                    p, remainder = divmod(
                        2 ** (ap - 1) * initial - 3**k, exit_constant(a)
                    )
                    if not remainder and 0 < p < 2**k and p % 2:
                        found.add(Witness(k, p, ap, word))
    return found


def equation_holds(a, p, k, ap, n, word):
    weight = 0
    for length, exponent in enumerate(reversed(word)):
        weight = 3**length + 2**exponent * weight
    return 3**n * (p * exit_constant(a) + 3**k) == (
        2 ** (ap - 1) * (2 ** sum(word) + weight)
    )


def verify_witness(a, witness):
    k, p, ap, word = witness.k, witness.p, witness.ap, witness.word
    n = len(word) - k
    assert 0 < p < 2**k and p % 2
    assert ap >= 2 and n >= 0 and all(e > 0 for e in word)
    assert ap + sum(word) == a + n + k
    assert equation_holds(a, p, k, ap, n, word)


def main():
    expected = {
        8: {(3, 7), (5, 31)},
        9: {(5, 25), (6, 53), (7, 101), (9, 445), (10, 983)},
    }
    for a, limit in ((8, 11), (9, 13)):
        assert 3**limit < exit_constant(a) * 2**limit
        assert 3 ** (limit + 1) >= exit_constant(a) * 2 ** (limit + 1)
        found = set()
        checked = 0
        for k in range(1, limit + 1):
            for p in range(1, 2**k, 2):
                checked += 1
                witness = forward(a, k, p)
                if witness is not None:
                    verify_witness(a, witness)
                    found.add(witness)
        assert found == backward(a, limit)
        assert {(w.k, w.p) for w in found} == expected[a]
        print(f"exit {a}: {checked} candidates, pairs (k, p) = {sorted(expected[a])}")

    assert not expected[8] & expected[9]
    for k, p in expected[8]:
        valuation, initial = split(exit_constant(9) * p + 3**k)
        assert valuation == 2
        result = strip_prefix(k, initial)
        assert result is not None and result[0] == 13
    assert [split(3 * x - 1)[1] for x in (13, 19, 7, 5)] == [19, 7, 5, 7]
    print("exit 9: both exit-8 pairs enter 13 → 19 → 7 → 5 → 7")

    # Positive words of unrestricted length are a different arithmetic problem.
    assert equation_holds(9, 7, 3, 3, 0, (1, 2, 4, 1))
    assert equation_holds(9, 31, 5, 3, 7, (1, 3, 2, 2, 2, 1, 2, 4, 5))
    print("length controls: both unrestricted-length equations have witnesses")


if __name__ == "__main__":
    main()
