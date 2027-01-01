#!/usr/bin/env python3
"""Independently check the two-run bounds and the 8a+1 column automaton."""

from itertools import product


# The six short columns are ordered lexicographically. Compute the least
# closure by a worklist, independently of the bounded expansion in Lean.
EXPECTED = {
    "001100110": [1, 5, 2, 4, 1, 2],
    "011001100": [2, 1, 1, 2, 1, 4],
    "100110011": [4, 1, 2, 1, 1, 2],
    "110011001": [2, 1, 4, 2, 5, 1],
}


def avoids(word, differences):
    return all(not (word[j] == word[j + d] == word[j + 2 * d])
               for d in differences for j in range(len(word) - 2 * d))


def compatible(first, second, third, middle_carry, last_carry):
    for level_step in (1, 3):
        mid = level_step + middle_carry
        end = 2 * level_step + last_carry
        for j in range(min(len(first), len(second) - mid, len(third) - end)):
            if first[j] == second[j + mid] == third[j + end]:
                return False
    return True


def forcing_differences(a):
    return {a, a + 1, 2 * a, 3 * a, 3 * a + 1}


def check_uniform_window():
    for a in (1, 2):
        assert not any(avoids((0,) + rest, forcing_differences(a))
                       for rest in product((0, 1), repeat=8 * a))
        print("direct", a, 8 * a + 1)

    short = [w for w in product((0, 1), repeat=8) if avoids(w, (1, 2, 3))]
    long = [w for w in product((0, 1), repeat=9) if avoids(w, (1, 2, 3))]
    assert (len(long), len(short)) == (4, 6)
    assert ["".join(map(str, w)) for w in long] == list(EXPECTED)
    for first in long:
        counts = []
        for second in short:
            reached = {(second, w) for w in short if compatible(first, second, w, 0, 0)}
            work = list(reached)
            while work:
                left, right = work.pop()
                assert not (compatible(left, right, first, 0, 1)
                            and compatible(right, first, second, 1, 1))
                for next_word in short:
                    state = right, next_word
                    if state not in reached and compatible(left, right, next_word, 0, 0):
                        reached.add(state)
                        work.append(state)
            counts.append(len(reached))
        key = "".join(map(str, first))
        assert counts == EXPECTED[key], (key, counts)
        print("closure", key, counts, "accepted 0")

    for a in range(1, 65):
        period = tuple(int(x < 2 * a) for x in range(4 * a))
        # Every start residue, including those whose two steps wrap.
        assert avoids(period * 3, range(a, 3 * a + 1))
        assert avoids(period * 2, forcing_differences(a))
        assert not avoids(period * 2 + period[:1], {3 * a + 1})
    print("step and window sharpness checks 64")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_uniform_window()
