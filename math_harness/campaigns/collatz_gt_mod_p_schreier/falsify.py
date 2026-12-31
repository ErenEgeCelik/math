#!/usr/bin/env python3
"""Standalone exact replay of the Schreier campaign's computational checks.

The cover searches mirror the research verifier and keep a visitor word for
each retained edge. Direct coefficient checks use the original lock equations.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt

BLOCKS = {
    "L": [1, 2, 1],
    "H8": [1, 8, 1],
    "H9": [1, 9, 1],
}
M2_LOCKS = ((76, 47, -33), (19, 47, -14))
M2_TRANSITIONS = {
    (0, "L"):  (0, [1, 1, 2]),
    (0, "H8"): (1, [2, 5, 1]),
    (0, "H9"): (1, [2, 6, 1]),
    (1, "L"):  (0, [3, 1, 2]),
    (1, "H8"): (1, [4, 5, 1]),
    (1, "H9"): (1, [4, 6, 1]),
}


def rW(w):
    res = 0
    pow2 = 1
    n = len(w)
    for i, e in enumerate(w):
        res += (3 ** (n - 1 - i)) * pow2
        pow2 <<= e
    return res


@lru_cache(maxsize=None)
def all_rW_map(length, total_gap):
    if length < 1 or total_gap < length:
        return {}
    res = {}

    def rec(rem_len, rem_gap, cur_r, cur_pow2, cur_w):
        if rem_len == 1:
            if rem_gap >= 1:
                val = cur_r + cur_pow2
                if val not in res:
                    res[val] = cur_w + [rem_gap]
            return
        p3 = 3 ** (rem_len - 1)
        for e in range(1, rem_gap - rem_len + 2):
            rec(rem_len - 1, rem_gap - e, cur_r + p3 * cur_pow2, cur_pow2 << e, cur_w + [e])

    rec(length, total_gap, 0, 1, [])
    return res


def T_z(z, a, mod):
    return ((27 * z + 57) * pow(1 << (a + 2), -1, mod)) % mod


def T_z_inv(w, a, mod):
    return (((1 << (a + 2)) * w - 57) * pow(27, -1, mod)) % mod


def verify_affine_transition(source, destination, host_word, visitor_word):
    """Check both coefficients of the transported lock by cross multiplication."""
    c, p, r = source
    next_c, next_p, next_r = destination
    assert visitor_word and all(gap > 0 for gap in visitor_word)
    host_scale = 1 << sum(host_word)
    visitor_scale = 1 << sum(visitor_word)
    host_multiplier = 3 ** len(host_word)
    visitor_multiplier = 3 ** len(visitor_word)
    src_factor = host_scale * next_c
    dst_factor = visitor_scale * c
    assert src_factor * visitor_multiplier * p == dst_factor * host_multiplier * next_p
    assert src_factor * (visitor_multiplier * r + c * rW(visitor_word)) == (
        dst_factor * (next_p * rW(host_word) + host_scale * next_r)
    )


def verify_commutator(modulus):
    step = 57 * pow(1 << 10, -1, modulus) % modulus
    for w in range(modulus):
        assert T_z(T_z_inv(w, 9, modulus), 8, modulus) == 2 * w % modulus
        # Apply M2 H8 M2^-1 H8^-1 from right to left.
        u = T_z_inv(w, 8, modulus)
        v = T_z(T_z_inv(u, 8, modulus), 9, modulus)
        y = T_z(v, 8, modulus)
        assert T_z(T_z_inv(y, 9, modulus), 8, modulus) == (w + step) % modulus


def is_prime(n):
    return n >= 2 and all(n % d != 0 for d in range(2, isqrt(n) + 1))


def verify_two_state_covers():
    """Enumerate strongly connected two-state pairs with positive visitor words."""
    def check_realizable(mu, z):
        p, c = mu.numerator, mu.denominator
        r_frac = -Fraction(p, 2) * (z + 1)
        if r_frac.denominator != 1:
            return False
        r = int(r_frac)
        return ((p + r) % 2 == 1) if (c % 2 == 1) else (r % 2 == 1)

    def odd_part_cop6(n):
        while n % 2 == 0:
            n //= 2
        while n % 3 == 0:
            n //= 3
        return n

    unique_2st = {}
    for A in range(3):
        # Orient the pair so A >= 0, and B >= 0 if A == 0.
        # Each crossing needs length >= 1 and total gaps >= length.
        # With host gap sums <= 11, opposite crossings give -8 <= A + B <= 8.
        for C in range(0 if A == 0 else -8, 9):
            B = C - A
            s3 = 3 ** A
            s2p = (1 << B) if B >= 0 else 1
            s2n = (1 << (-B)) if B < 0 else 1
            D = s3 * s2p

            def f_int(src, dst, s3=s3, s2p=s2p, s2n=s2n):
                return 2 * (s3 if dst == 0 else 1) * (s2p if src == 0 else s2n)

            for dL in product((0, 1), repeat=2):
                lL0, gL0 = 3 + (A if dL[0] else 0), 4 - (B if dL[0] else 0)
                lL1, gL1 = 3 + (0 if dL[1] else -A), 4 + (0 if dL[1] else B)
                if lL0 < 1 or lL1 < 1 or gL0 < lL0 or gL1 < lL1:
                    continue
                mL0, mL1 = all_rW_map(lL0, gL0), all_rW_map(lL1, gL1)
                m00 = -27 + (16 if dL[0] == 0 else 0)
                m01 = 16 if dL[0] == 1 else 0
                m10 = 16 if dL[1] == 0 else 0
                m11 = -27 + (16 if dL[1] == 1 else 0)
                detM = m00 * m11 - m01 * m10
                fL0_i, fL1_i = f_int(0, dL[0]), f_int(1, dL[1])
                for d8 in product((0, 1), repeat=2):
                    l80, g80 = 3 + (A if d8[0] else 0), 10 - (B if d8[0] else 0)
                    l81, g81 = 3 + (0 if d8[1] else -A), 10 + (0 if d8[1] else B)
                    if l80 < 1 or l81 < 1 or g80 < l80 or g81 < l81:
                        continue
                    m80, m81 = all_rW_map(l80, g80), all_rW_map(l81, g81)
                    valid_d9s = []
                    for d9 in product((0, 1), repeat=2):
                        if not (((dL[0] == 1) or (d8[0] == 1) or (d9[0] == 1)) and
                                ((dL[1] == 0) or (d8[1] == 0) or (d9[1] == 0))):
                            continue
                        l90, g90 = 3 + (A if d9[0] else 0), 11 - (B if d9[0] else 0)
                        l91, g91 = 3 + (0 if d9[1] else -A), 11 + (0 if d9[1] else B)
                        if l90 < 1 or l91 < 1 or g90 < l90 or g91 < l91:
                            continue
                        m90, m91 = all_rW_map(l90, g90), all_rW_map(l91, g91)
                        if m90 and m91:
                            valid_d9s.append((d9, m90, m91, f_int(0, d9[0]) * detM, f_int(1, d9[1]) * detM))
                    if not valid_d9s:
                        continue
                    f80_i, f81_i = f_int(0, d8[0]) * detM, f_int(1, d8[1]) * detM
                    sign_S = 1 if D * detM > 0 else -1
                    for RL0 in mL0:
                        cL0 = fL0_i * RL0
                        for RL1 in mL1:
                            cL1 = fL1_i * RL1
                            V0 = -m11 * cL0 + m01 * cL1
                            V1 = m10 * cL0 - m00 * cL1
                            Vs = (V0, V1)
                            b80 = 1024 * Vs[d8[0]] - 27 * V0
                            b81 = 1024 * Vs[d8[1]] - 27 * V1
                            diff8 = b80 - b81
                            for R80 in m80:
                                denom_int = b80 + f80_i * R80
                                if denom_int * sign_S <= 0:
                                    continue
                                num81 = diff8 + f80_i * R80
                                if num81 % f81_i != 0:
                                    continue
                                R81 = num81 // f81_i
                                if R81 not in m81:
                                    continue
                                t9 = 127 * denom_int
                                for d9, m90, m91, f90_i, f91_i in valid_d9s:
                                    b90 = 2048 * Vs[d9[0]] - 27 * V0
                                    num90 = t9 - 63 * b90
                                    den90 = 63 * f90_i
                                    R90, rem90 = divmod(num90, den90)
                                    if rem90 or R90 not in m90:
                                        continue
                                    b91 = 2048 * Vs[d9[1]] - 27 * V1
                                    num91 = t9 - 63 * b91
                                    den91 = 63 * f91_i
                                    R91, rem91 = divmod(num91, den91)
                                    if rem91 or R91 not in m91:
                                        continue
                                    lam = Fraction(57 * 1008 * D * detM, 11 * denom_int)
                                    mu0 = Fraction(lam.denominator, lam.numerator)
                                    mu1 = mu0 * s3 * (Fraction(s2p, 1) if B >= 0 else Fraction(1, s2n))
                                    if min(mu0, mu1) >= 1:
                                        continue
                                    z0 = Fraction(-57, 11) + Fraction(V0, D * detM) * lam
                                    z1 = Fraction(-57, 11) + Fraction(V1, D * detM) * lam
                                    if A == 0 and B == 0 and z0 == z1:
                                        continue
                                    if check_realizable(mu0, z0) and check_realizable(mu1, z1):
                                        st0 = (mu0.denominator, mu0.numerator, int(-Fraction(mu0.numerator, 2) * (z0 + 1)))
                                        st1 = (mu1.denominator, mu1.numerator, int(-Fraction(mu1.numerator, 2) * (z1 + 1)))
                                        states = (st0, st1)
                                        key = tuple(sorted(states))
                                        if key not in unique_2st:
                                            edges = {
                                                (0, "L"):  (dL[0], mL0[RL0]),
                                                (1, "L"):  (dL[1], mL1[RL1]),
                                                (0, "H8"): (d8[0], m80[R80]),
                                                (1, "H8"): (d8[1], m81[R81]),
                                                (0, "H9"): (d9[0], m90[R90]),
                                                (1, "H9"): (d9[1], m91[R91]),
                                            }
                                            unique_2st[key] = (states, edges)

    q_counts = {}
    checked_edges = 0
    for states, edges in unique_2st.values():
        assert len(edges) == 6
        assert any(edges[0, block][0] == 1 for block in BLOCKS)
        assert any(edges[1, block][0] == 0 for block in BLOCKS)
        assert Fraction(states[0][1], states[0][0]) != Fraction(states[1][1], states[1][0])
        for (source, block), (destination, word) in edges.items():
            verify_affine_transition(states[source], states[destination], BLOCKS[block], word)
            checked_edges += 1
        q0 = odd_part_cop6(states[0][0])
        q1 = odd_part_cop6(states[1][0])
        assert q0 == q1
        q_counts[q0] = q_counts.get(q0, 0) + 1
        if q0 == 1:
            assert (1, 1, 0) in states or (3, 2, -1) in states
        elif q0 == 19:
            # Verify both states lock x == 10 (mod 19)!
            for c, p, r in states:
                assert (p * 10 + r) % 19 == 0
    assert q_counts == {1: 9, 19: 31}
    assert checked_edges == 240
    assert tuple(sorted(M2_LOCKS)) in unique_2st
    print(f"  3c. {len(unique_2st)} strongly connected, state-realizable pairs: {dict(sorted(q_counts.items()))}.")
    print(f"      Checked all {checked_edges} affine transitions. All 31 q=19 pairs lock x == 10 (mod 19).")
    return sorted(unique_2st)


def verify_mod5_exclusion():
    # 3d. Exhaustive UNBOUNDED 5-state variable-clock (|v| >= 1) mod-5 search on Z/5Z
    edges_no3 = [(0, 2, 4), (2, 1, 4), (1, 4, 4), (4, 0, 4),
                 (1, 1, 10), (2, 4, 10), (4, 0, 10),
                 (2, 2, 11), (0, 4, 11), (4, 0, 11)]
    # Fix A[0] = C[0] = 0. Along the L-cycle 0 -> 2 -> 1 -> 4 -> 0,
    # each A increment is >= -2 and each C increment is <= 1.
    # The H9 edge 0 -> 4 gives A[4] >= -2; H8's 2 -> 4 then gives A[2] <= 4.
    valid_A = [[0, A1, A2, 0, A4]
               for A1 in range(-4, 5) for A2 in range(-2, 5) for A4 in range(-2, 3)
               if all(3 + [0, A1, A2, 0, A4][t] - [0, A1, A2, 0, A4][s] >= 1 for s, t, _ in edges_no3)]
    valid_C = [[0, C1, C2, 0, C4]
               for C1 in range(-2, 3) for C2 in range(-3, 2) for C4 in range(-1, 4)
               if all([0, C1, C2, 0, C4][t] - [0, C1, C2, 0, C4][s] <= E - 3 for s, t, E in edges_no3)]
    assert len(valid_A) == 130 and len(valid_C) == 35

    D4 = 27 ** 4 - 16 ** 4
    r81_list = sorted(all_rW_map(3, 10))
    r92_set = all_rW_map(3, 11)
    mod5_hits = 0
    combos_5 = 0
    subsystem_survivors = 0
    for A in valid_A:
        shiftA = max(0, max(A))
        for C in valid_C:
            B = [C[i] - A[i] for i in range(5)]
            shiftB = max(0, max(B))
            D = (3 ** shiftA) * (1 << shiftB)

            def f5(s, t, A=A, B=B, shiftA=shiftA, shiftB=shiftB):
                return 2 * (3 ** (shiftA - A[t])) * (1 << (shiftB - B[s]))

            rL0 = sorted(all_rW_map(3 + A[2] - A[0], 4 + B[0] - B[2]))
            rL2 = sorted(all_rW_map(3 + A[1] - A[2], 4 + B[2] - B[1]))
            rL1 = sorted(all_rW_map(3 + A[4] - A[1], 4 + B[1] - B[4]))
            rL4 = sorted(all_rW_map(3 + A[0] - A[4], 4 + B[4] - B[0]))
            s8_24 = all_rW_map(3 + A[4] - A[2], 10 + B[2] - B[4])
            s8_40 = all_rW_map(3 + A[0] - A[4], 10 + B[4] - B[0])
            s9_04 = all_rW_map(3 + A[4] - A[0], 11 + B[0] - B[4])
            s9_40 = all_rW_map(3 + A[0] - A[4], 11 + B[4] - B[0])
            fL0, fL2, fL1, fL4 = f5(0, 2), f5(2, 1), f5(1, 4), f5(4, 0)
            f81, f824, f840 = f5(1, 1) * D4, f5(2, 4) * D4, f5(4, 0) * D4
            f92, f904, f940 = f5(2, 2) * D4, f5(0, 4) * D4, f5(4, 0) * D4
            for R0 in rL0:
                c0 = fL0 * R0
                for R2 in rL2:
                    c2 = fL2 * R2
                    for R1 in rL1:
                        c1 = fL1 * R1
                        for R4 in rL4:
                            combos_5 += 1
                            c4 = fL4 * R4
                            V0 = 19683 * c0 + 11664 * c2 + 6912 * c1 + 4096 * c4
                            V2 = 19683 * c2 + 11664 * c1 + 6912 * c4 + 4096 * c0
                            V1 = 19683 * c1 + 11664 * c4 + 6912 * c0 + 4096 * c2
                            V4 = 19683 * c4 + 11664 * c0 + 6912 * c2 + 4096 * c1
                            b81 = 997 * V1
                            b824 = 1024 * V4 - 27 * V2
                            b840 = 1024 * V0 - 27 * V4
                            b92 = 2021 * V2
                            b904 = 2048 * V4 - 27 * V0
                            b940 = 2048 * V0 - 27 * V4
                            d824, d840 = b81 - b824, b81 - b840
                            for R81 in r81_list:
                                denom_int = b81 + f81 * R81
                                if denom_int <= 0:
                                    continue
                                n824 = d824 + f81 * R81
                                if n824 % f824 != 0 or (n824 // f824) not in s8_24:
                                    continue
                                n840 = d840 + f81 * R81
                                if n840 % f840 != 0 or (n840 // f840) not in s8_40:
                                    continue
                                t9 = 127 * denom_int
                                n92 = t9 - 63 * b92
                                if n92 % (63 * f92) != 0 or (n92 // (63 * f92)) not in r92_set:
                                    continue
                                n904 = t9 - 63 * b904
                                if n904 % (63 * f904) != 0 or (n904 // (63 * f904)) not in s9_04:
                                    continue
                                n940 = t9 - 63 * b940
                                if n940 % (63 * f940) != 0 or (n940 // (63 * f940)) not in s9_40:
                                    continue
                                subsystem_survivors += 1
                                lam = Fraction(57 * 1008 * D * D4, 11 * denom_int)
                                mu0 = Fraction(lam.denominator, lam.numerator)
                                if mu0.denominator % 5 == 0:
                                    mod5_hits += 1
    assert (combos_5, subsystem_survivors, mod5_hits) == (177450, 244, 0)
    print(f"  3d. Exhaustive unbounded 5-state Z/5Z variable-clock (|v|>=1): {combos_5} combos checked, {mod5_hits} mod-5 hits.")


def trace(x, w):
    seq = [x]
    cur = x
    for e in w:
        assert cur % 2 == 1 and cur > 0 and (3 * cur + 1) % (1 << e) == 0
        cur = (3 * cur + 1) // (1 << e)
        assert cur % 2 == 1
        seq.append(cur)
    return seq


def min_crt_host(bseq, rem, mod_odd):
    w = [e for b in bseq for e in BLOCKS[b]]
    A = 3 ** len(w)
    E = sum(w)
    R = rW(w)
    mod2 = 1 << (E + 1)
    x2 = (((1 << E) - R) * pow(A, -1, mod2)) % mod2
    t = ((rem - x2) * pow(mod2, -1, mod_odd)) % mod_odd
    x = x2 + mod2 * t
    if x == 0:
        x += mod_odd * mod2
    return x


def verify_47_76_transitions():
    for (source, block), (destination, word) in M2_TRANSITIONS.items():
        verify_affine_transition(M2_LOCKS[source], M2_LOCKS[destination], BLOCKS[block], word)
        x = min_crt_host([block, "L"], 10, 19)
        c, p, r = M2_LOCKS[source]
        y, remainder = divmod(p * x + r, c)
        assert remainder == 0
        host_end = trace(x, BLOCKS[block])[-1]
        visitor_end = trace(y, word)[-1]
        next_c, next_p, next_r = M2_LOCKS[destination]
        assert next_c * visitor_end == next_p * host_end + next_r
        assert len(word) == len(BLOCKS[block])
        assert c * (1 << sum(word)) == next_c * (1 << sum(BLOCKS[block]))
    print("  Verified all six 47/76 cover transitions, including positive odd replays and clock balance.")


if __name__ == "__main__":
    for prime in range(5, 102):
        if is_prime(prime):
            verify_commutator(prime)
            verify_commutator(prime ** 2)
    verify_commutator(19 ** 3)
    print("  Verified doubling and commutator translation on every residue of the tested moduli.")
    verify_two_state_covers()
    verify_mod5_exclusion()
    verify_47_76_transitions()
    print("  All exact falsifier checks completed.")
