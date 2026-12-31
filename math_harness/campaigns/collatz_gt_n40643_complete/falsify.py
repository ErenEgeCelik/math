#!/usr/bin/env python3
"""Exact zero-float falsifier for Campaign #36 (collatz_gt_n40643_complete)."""

from itertools import accumulate, product


def t2_host(slacks):
    out = []
    for s in slacks:
        out.extend([1] * s + [1, 1, 1, 8, 1])
    return out


def t2_vis(slacks):
    out = []
    for s in slacks:
        out.extend([1] * s + [3, 2, 2, 2, 3])
    return out


def host89(steps):
    out = []
    for b, s in steps:
        out.extend([1] * s + [1, 1, 1, 9 if b else 8, 1])
    return out


def vis19(steps):
    out = []
    for b, s in steps:
        out.extend([1] * s + ([2, 2, 3, 3, 3] if b else [2, 2, 3, 1, 4]))
    return out


def alt_host(slacks):
    out = []
    phase = False
    for s in slacks:
        if not phase:
            out.extend([1] * s + [1, 1, 1, 8, 1, 1])
        else:
            out.extend([1] * s + [1, 1, 9, 1, 1, 1])
        phase = not phase
    return out


def alt_vis(slacks):
    out = []
    phase = False
    for s in slacks:
        if not phase:
            out.extend([1] * s + [2, 2, 2, 1, 3, 2])
        else:
            out.extend([1] * s + [4, 2, 1, 1, 2, 5])
        phase = not phase
    return out


def dates(w):
    return list(accumulate(w, initial=0))


def word_data(w):
    scale, offset = 1, 0
    for e in w:
        offset = 3 * offset + scale
        scale <<= e
    return 3 ** len(w), scale, offset


def lift_host(w, extra_mod=1, sign=1):
    mult, scale, offset = word_data(w)
    mod2 = 2 * scale
    r = (scale - sign * offset) * pow(mult, -1, mod2) % mod2
    t = (-sign - r) * pow(mod2, -1, extra_mod) % extra_mod
    return r + mod2 * t


def replay(x, w, sign=1):
    vals = [x]
    for e in w:
        num = 3 * vals[-1] + sign
        assert num % (1 << e) == 0 and (num >> e) % 2 == 1 and num > 0
        vals.append(num >> e)
    return vals


def check_run_holds(x, w, sign=1):
    cur = x
    for e in w:
        if cur % 2 != 1 or cur <= 0:
            return False
        num = 3 * cur + sign
        if num % (1 << e) != 0:
            return False
        nxt = num >> e
        if nxt % 2 != 1 or nxt <= 0:
            return False
        cur = nxt
    return cur % 2 == 1 and cur > 0


def main():
    # 1 & 2: T2 date identity and div 127
    for slacks in ([], [0], [1], [5], [0, 0], [0, 1, 0, 2], [3, 0, 4, 0, 0], [0] * 8):
        h = t2_host(slacks)
        v = t2_vis(slacks)
        assert len(h) == len(v)
        th, tv = dates(h), dates(v)
        for i in range(len(h) - 3):
            lhs = (
                1536 * (1 << th[i])
                + 128 * (1 << th[i + 1])
                + 32 * (1 << th[i + 2])
                + 8 * (1 << th[i + 3])
                + 3 * (1 << th[i + 4])
            )
            rhs = 1016 * (1 << tv[i + 1])
            assert lhs == rhs
            assert lhs % 127 == 0

    # 3: T2 raw orbit identity (+1 and -1 sign-blind check)
    for sign in (1, -1):
        for slacks in ([], [0], [0, 0], [1, 2, 0], [0, 0, 0]):
            h, v = t2_host(slacks), t2_vis(slacks)
            x0 = lift_host(h + [1, 1, 1], extra_mod=1, sign=sign)
            xs = replay(x0, h, sign=sign)
            assert (7 * (x0 + sign)) % 8 == 0
            y0 = (7 * (x0 + sign)) // 8 - sign
            ys = replay(y0, v, sign=sign)
            assert 8 * (ys[-1] + sign) == 7 * (xs[-1] + sign)
            th, tv = dates(h), dates(v)
            sh = [(1 << th[j]) * xs[j] for j in range(len(xs))]
            sv = [(1 << tv[j]) * ys[j] for j in range(len(ys))]
            for i in range(len(h) - 3):
                lhs = 1536 * sh[i] + 128 * sh[i + 1] + 32 * sh[i + 2] + 8 * sh[i + 3] + 3 * sh[i + 4]
                assert lhs == 1016 * sv[i + 1]

    # 4: Degree <= 3 pure-Int (Z - 2) witness check
    for shift_h, shift_v in product(range(5), range(5)):
        slacks = [0] * (shift_h + shift_v + 3)
        h, v = t2_host(slacks), t2_vis(slacks)
        i = 4 + 4 * shift_h
        assert i + shift_h + 4 <= len(h)
        assert i + shift_v + 1 <= len(v)
        assert h[i + shift_h : i + shift_h + 4] == [1, 1, 1, 1]
        assert v[i + shift_v] in (2, 3)

    # 5: 19/24 arbitrary padded {8, 9}
    for length in range(5):
        for bits in product((False, True), repeat=length):
            steps = [(b, (idx % 2)) for idx, b in enumerate(bits)]
            h, v = host89(steps), vis19(steps)
            x0 = lift_host(h + [1, 1, 1], extra_mod=3, sign=1)
            xs = replay(x0, h)
            assert (19 * (x0 + 1)) % 24 == 0
            y0 = (19 * (x0 + 1)) // 24 - 1
            ys = replay(y0, v)
            assert y0 > 0 and y0 % 2 == 1 and ys[-1] > 0 and ys[-1] % 2 == 1
            assert 24 * (ys[-1] + 1) == 19 * (xs[-1] + 1)
            assert sum(v) == sum(h) and len(v) == len(h)

    # 6: 25/72 alternating (8, 9, 8, ...)
    for slacks in ([], [0], [2], [0, 0], [1, 0, 2], [0, 1, 0, 0], [0, 0, 1, 0, 0]):
        h, v = alt_host(slacks), alt_vis(slacks)
        final_lag = 3 if len(slacks) % 2 == 0 else 2
        final_den = 72 if len(slacks) % 2 == 0 else 36
        x0 = lift_host(h + [1] * final_lag, extra_mod=9, sign=1)
        xs = replay(x0, h)
        assert (25 * (x0 + 1)) % 72 == 0
        y0 = (25 * (x0 + 1)) // 72 - 1
        ys = replay(y0, v)
        assert y0 > 0 and y0 % 2 == 1 and ys[-1] > 0 and ys[-1] % 2 == 1
        assert final_den * (ys[-1] + 1) == 25 * (xs[-1] + 1)
        assert len(v) == len(h)
        assert sum(v) + 3 == sum(h) + final_lag
        assert 72 * (1 << sum(v)) * (ys[-1] + 1) == 25 * (1 << sum(h)) * (xs[-1] + 1)

    # Blind-critic counterexamples are properly excluded by tightened hypotheses
    assert check_run_holds(8975, t2_host([0])) and not check_run_holds(replay(8975, t2_host([0]))[-1], [1, 1, 1])
    assert check_run_holds(33551, t2_host([0])) and not check_run_holds(replay(33551, t2_host([0]))[-1], [1, 1, 1])
    assert (783 + 1) % 3 != 0
    assert (783 + 1) % 9 != 0
    assert check_run_holds(181007, alt_host([0])) and not check_run_holds(replay(181007, alt_host([0]))[-1], [1, 1])
    assert not check_run_holds(7, [1, 1, 1])
    assert not check_run_holds(23, [1, 1, 1])

    print("[PASS] collatz_gt_n40643_complete falsify.py: all 6 theorems + 7 critic guards verified (exact int, sign-blind confirmed).")


if __name__ == "__main__":
    main()
