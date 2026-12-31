#!/usr/bin/env python3
"""Exact zero-float falsifier & replay of Campaign #32 certificates and word-only controls.

Verifies:
1. Mixed-slope Global-Max Raney ceilings (A_5^{m(r)} A_7^r and strictly-<8/5
   T_{17,27}^{m(r)} T_{12,19}^r for r = 0..15), concatenated B_max bounds,
   2-adic entry floors (first A_5 walk 107 > 50, first T_{17,27} walk 38,891 > 5,231),
   and zero-float entropy bounds.
2. Exact 3n+1 vs 3n-1 sign-asymmetry dichotomy: 2-adic residue survival tables,
   burst phase-transition inversion, and unrestricted S_7 cycle survival at x = 17.
3. Sharp phase-transition obstruction witnesses: infinite progressions for
   A_5 U A_7 (no A_7^2, no gap>=2) and T_{17,27} U T_{12,19} (r = 3).
4. Independent word-only Global-Max/Min Raney + Strict-Proper-Prefix 2-adic controls:
   soundness on trivial 3n+1 cycles, 9/9 BREAKS on cycle/surgery controls, honest BLIND
   on planted-5 and 5n+1-escape.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations
import math


def word_to_exps(word: str) -> list[int]:
    """Convert a cyclic shortcut binary parity word to its odd-exponent word."""
    idx = word.index("1")
    w = word[idx:] + word[:idx]
    exps: list[int] = []
    cur = 0
    for ch in w:
        if ch == "1":
            if cur > 0:
                exps.append(cur)
            cur = 1
        elif ch == "0":
            cur += 1
        else:
            raise ValueError(f"Invalid bit {ch!r}")
    if cur > 0:
        exps.append(cur)
    return exps


def B_exps_3n1(exps: list[int]) -> int:
    """Exact integer numerator B(e_0, ..., e_{m-1}) = sum_{r=0}^{m-1} 3^{m-1-r} 2^{E_r}."""
    m = len(exps)
    acc = 0
    E = 0
    p3 = 3 ** (m - 1)
    for e in exps:
        acc += p3 * (1 << E)
        E += e
        p3 //= 3
    return acc


def Bmax_tile12(k: int, E: int) -> int:
    """Exact maximum of B(T) over T in {1, 2}^k with sum E."""
    return 2 * (4 ** (E - k)) * (3 ** (2 * k - E)) - (3 ** k) - (1 << E)


def Bmax_concat(blocks: list[tuple[int, int]]) -> int:
    """Exact maximum of B(T_1 ++ ... ++ T_m) for T_i in Tile12(k_i, E_i)."""
    acc = 0
    E_tot = 0
    for k, E in blocks:
        acc = (3 ** k) * acc + (1 << E_tot) * Bmax_tile12(k, E)
        E_tot += E
    return acc


def exact_2adic_residue_3n1(prefix: list[int]) -> int:
    """Unique odd r in [1, 2^(E+1)-1] with 3^k * r + B(prefix) == 2^E (mod 2^(E+1))."""
    k = len(prefix)
    E = sum(prefix)
    b = B_exps_3n1(prefix)
    mod = 1 << (E + 1)
    inv3 = pow(3 ** k, -1, mod)
    return (((1 << E) - b) * inv3) % mod


def raney_shift_counts(exps: list[int]) -> tuple[int, int]:
    """Count cyclic shifts with all non-empty prefixes strictly contracting (+1) or expanding (-1)."""
    O = len(exps)
    pos_cnt = 0
    neg_cnt = 0
    for j in range(O):
        rot = exps[j:] + exps[:j]
        E_acc = 0
        all_con = True
        all_exp = True
        p3 = 1
        for e in rot:
            E_acc += e
            p3 *= 3
            pow2 = 1 << E_acc
            if pow2 <= p3:
                all_con = False
            if pow2 >= p3:
                all_exp = False
            if not all_con and not all_exp:
                break
        if all_con:
            pos_cnt += 1
        if all_exp:
            neg_cnt += 1
    return pos_cnt, neg_cnt


def raney_global_extrema_ceilings(exps: list[int]) -> tuple[int, int, list[int], list[int], int, int]:
    """Compute (X_max, X_min, w_max, w_min, best_suf_len, best_pre_len) for D > 0."""
    O = len(exps)
    L = sum(exps)
    D = (1 << L) - (3 ** O)
    assert D > 0
    Bs = [B_exps_3n1(exps[j:] + exps[:j]) for j in range(O)]
    j_max = max(range(O), key=lambda j: Bs[j])
    j_min = min(range(O), key=lambda j: Bs[j])
    w_max = exps[j_max:] + exps[:j_max]
    w_min = exps[j_min:] + exps[:j_min]

    X_max = Bs[j_max] // D
    best_suf = O
    for r in range(1, O):
        V = w_max[O - r :]
        Dv = (1 << sum(V)) - (3 ** r)
        if Dv > 0:
            cand = B_exps_3n1(V) // Dv
            if cand < X_max:
                X_max = cand
                best_suf = r

    X_min = Bs[j_min] // D
    best_pre = O
    for s in range(1, O):
        U = w_min[:s]
        Du = (1 << sum(U)) - (3 ** s)
        if Du > 0:
            cand = B_exps_3n1(U) // Du
            if cand < X_min:
                X_min = cand
                best_pre = s

    return X_max, X_min, w_max, w_min, best_suf, best_pre


def check_cycle(world: dict[str, object]) -> tuple[bool, str]:
    """Global-Max/Min Raney + Strict-Proper-Prefix 2-Adic Residue Forcing check on world['word']."""
    word = str(world["word"])
    exps = word_to_exps(word)
    O = len(exps)
    L = sum(exps)
    D = (1 << L) - (3 ** O)
    pos_shifts, neg_shifts = raney_shift_counts(exps)
    slope_frac = Fraction(L, O)
    crit_slope = 5 * L < 8 * O

    if D <= 0:
        return (
            True,
            f"sign-asymmetry: D={D}<=0 (Raney+1={pos_shifts}, Raney-1={neg_shifts}) | "
            f"O={O} L={L} L/O={slope_frac} crit={crit_slope}",
        )

    X_max, X_min, w_max, w_min, best_suf, best_pre = raney_global_extrema_ceilings(exps)
    for s in range(1, O):
        U_max = w_max[:s]
        r_max = exact_2adic_residue_3n1(U_max)
        if r_max > X_max:
            return (
                True,
                f"Global-Max 2-adic kill at s={s}/{O}: r_exact={r_max}>X_max={X_max} (suf={best_suf})",
            )
        U_min = w_min[:s]
        r_min = exact_2adic_residue_3n1(U_min)
        if r_min > X_min:
            return (
                True,
                f"Global-Min 2-adic kill at s={s}/{O}: r_exact={r_min}>X_min={X_min} (pre={best_pre})",
            )

    return False, f"SURVIVED strict proper prefixes (X_max={X_max}, X_min={X_min})"


def check_planted5(ctrl: dict[str, object]) -> tuple[bool, str]:
    limit = int(ctrl["limit"])
    return False, f"BLIND (out-of-scope: closed-cycle Raney forcing does not apply to open orbits on 1..{limit})"


def check_escape5n1(ctrl: dict[str, object]) -> tuple[bool, str]:
    n_samples = len(ctrl["samples"])
    steps = int(ctrl["steps"])
    return False, f"BLIND (out-of-scope: open 5n+1 prefixes {n_samples}x{steps} lack cycle closure)"


def verify_walk_exact(T: list[int], x: int, d: int = 1) -> int:
    """Execute exact Syracuse walk T from odd x under 3n+d and return final odd y."""
    cur = x
    for e in T:
        v = 3 * cur + d
        assert v > 0 and (v & ((1 << e) - 1)) == 0
        nxt = v >> e
        assert nxt > 0 and (nxt & 1) == 1
        cur = nxt
    return cur


def syr_step(x: int, d: int = 1) -> tuple[int, int]:
    v = 3 * x + d
    assert v > 0 and (v & 1) == 0
    e = 0
    while (v & 1) == 0:
        v >>= 1
        e += 1
    return v, e


def syr_walk_k(x: int, k: int, d: int = 1) -> tuple[int, list[int]]:
    cur = x
    exps: list[int] = []
    for _ in range(k):
        cur, e = syr_step(cur, d)
        exps.append(e)
    return cur, exps


def is_tile12(exps: list[int], k: int, E: int) -> bool:
    return len(exps) == k and sum(exps) == E and all(e in (1, 2) for e in exps)


def verify_macro_tile_ceilings() -> None:
    assert Bmax_tile12(5, 8) == 653
    assert Bmax_tile12(7, 11) == 9589
    assert Bmax_tile12(12, 19) == 6906895
    assert Bmax_tile12(17, 27) == 4323113533

    assert Bmax_concat([(5, 8), (5, 8), (7, 11)]) == 1341052093
    assert Bmax_concat([(17, 27), (12, 19)]) == 3224507533525613
    assert Bmax_concat([(17, 27), (12, 19), (12, 19)]) == 2199665035441371891613

    exp_A = {
        0: (1, 5, 8, 50, 50),
        1: (2, 17, 27, 264, 242),
        2: (3, 29, 46, 727, 629),
        3: (4, 41, 65, 2327, 1899),
        4: (6, 58, 92, 784, 587),
        5: (7, 70, 111, 1343, 948),
        6: (8, 82, 130, 2590, 1724),
        7: (9, 94, 149, 7505, 4714),
        11: (14, 147, 233, 17443, 8435),
        15: (19, 200, 317, 38627, 14381),
    }
    for r in range(16):
        m = 0
        while (1 << (8 * m + 11 * r)) <= (3 ** (5 * m + 7 * r)):
            m += 1
        k = 5 * m + 7 * r
        E = 8 * m + 11 * r
        D = (1 << E) - (3 ** k)
        X_suf = Bmax_concat([(5, 8)] * m + [(7, 11)] * r) // D
        X_pre = Bmax_concat([(7, 11)] * r + [(5, 8)] * m) // D
        if r in exp_A:
            assert (m, k, E, X_suf, X_pre) == exp_A[r]

    exp_T = {
        0: (1, 17, 27, 851, 851),
        1: (1, 29, 46, 1854, 1816),
        2: (1, 41, 65, 5231, 5065),
        3: (2, 70, 111, 2956, 2799),
        4: (2, 82, 130, 5316, 4985),
        5: (2, 94, 149, 14502, 13489),
        8: (3, 147, 233, 29508, 26377),
        10: (4, 188, 298, 15047, 13017),
        11: (4, 200, 317, 57181, 49129),
        14: (5, 253, 401, 123078, 101643),
    }
    for r in range(16):
        m = 0
        while (1 << (27 * m + 19 * r)) <= (3 ** (17 * m + 12 * r)):
            m += 1
        k = 17 * m + 12 * r
        E = 27 * m + 19 * r
        D = (1 << E) - (3 ** k)
        X_suf = Bmax_concat([(17, 27)] * m + [(12, 19)] * r) // D
        X_pre = Bmax_concat([(12, 19)] * r + [(17, 27)] * m) // D
        if r in exp_T:
            assert (m, k, E, X_suf, X_pre) == exp_T[r]
        if r <= 10:
            assert X_suf < 38891
        if r == 11:
            assert X_suf > 38891

    first_A5 = next(x for x in range(1, 200, 2) if is_tile12(syr_walk_k(x, 5, 1)[1], 5, 8))
    assert first_A5 == 107 and first_A5 > 50
    first_T17 = next(x for x in range(1, 40000, 2) if is_tile12(syr_walk_k(x, 17, 1)[1], 17, 27))
    assert first_T17 == 38891 and first_T17 > 29508 > 5231 > 1854 > 851

    n17 = math.comb(17, 10)
    n12 = math.comb(12, 7)
    assert n17 == 19448 and n12 == 792
    assert (1 << 14246) < (n17 ** 1000) < (1 << 14263)
    assert (3 ** 17) < (n17 ** 2)
    assert (3 ** 29) < ((n17 * n12) ** 2)
    print("  [PASS] Macro-tile ceilings (A_5/A_7 & T_{17,27}/T_{12,19}, r=0..15), entry floors, entropy")


def verify_sign_asymmetry() -> None:
    expected_surv = {
        ("A_5", 5, 8, +1): (13, 50, 107, 0),
        ("A_5", 5, 8, -1): (13, 50, 7, 1),
        ("A_7", 7, 11, +1): (-139, 68, 161, 0),
        ("A_7", 7, 11, -1): (-139, 68, 7, 2),
        ("T_{12,19}", 12, 19, +1): (-7153, 965, 897, 1),
        ("T_{12,19}", 12, 19, -1): (-7153, 965, 2175, 0),
        ("T_{17,27}", 17, 27, +1): (5077565, 851, 38891, 0),
        ("T_{17,27}", 17, 27, -1): (5077565, 851, 40287, 0),
    }
    for (_, k, E, d), (exp_D, exp_Xmax, exp_min_r, exp_cnt) in expected_surv.items():
        D = (1 << E) - (3 ** k)
        X_max = Bmax_tile12(k, E) // abs(D)
        modE1 = 1 << (E + 1)
        inv3 = pow(3 ** k, -1, modE1)
        min_r = modE1
        cnt = 0
        for pos2 in combinations(range(k), E - k):
            T = [1] * k
            for idx in pos2:
                T[idx] = 2
            b = B_exps_3n1(T)
            r = (((1 << E) - d * b) * inv3) % modE1
            if r < min_r:
                min_r = r
            if r <= X_max:
                cnt += 1
        assert (D, X_max, min_r, cnt) == (exp_D, exp_Xmax, exp_min_r, exp_cnt)

    mod27 = 1 << 27
    inv3_17 = pow(3 ** 17, -1, mod27)
    raw_min = {}
    for d in (+1, -1):
        mr = mod27
        for pos2 in combinations(range(17), 10):
            T = [1] * 17
            for idx in pos2:
                T[idx] = 2
            r = (-d * B_exps_3n1(T) * inv3_17) % mod27
            if (r & 1) == 1 and r < mr:
                mr = r
        raw_min[d] = mr
    assert raw_min[+1] == 14383 and raw_min[-1] == 2175

    Xmax_m1_A5A7 = Bmax_concat([(5, 8), (7, 11)]) // ((3 ** 12) - (1 << 19))
    assert Xmax_m1_A5A7 == 542
    for x in range(1, Xmax_m1_A5A7 + 1, 2):
        y1, ex1 = syr_walk_k(x, 5, -1)
        if is_tile12(ex1, 5, 8):
            _, ex2 = syr_walk_k(y1, 7, -1)
            assert not is_tile12(ex2, 7, 11)

    Xmax_m1_T17T12_3 = Bmax_concat([(17, 27), (12, 19), (12, 19), (12, 19)]) // ((3 ** 53) - (1 << 84))
    assert Xmax_m1_T17T12_3 == 35214 and 2175 < Xmax_m1_T17T12_3 < 40287

    w_s7 = [1, 1, 1, 2, 1, 1, 4]
    assert len(w_s7) == 7 and sum(w_s7) == 11
    assert verify_walk_exact(w_s7, 17, d=-1) == 17
    assert raney_shift_counts(w_s7) == (0, 1)
    print("  [PASS] Exact 3n+1 vs 3n-1 sign-asymmetry dichotomy & S_7 cycle witness")


def verify_phase_transition_obstructions() -> None:
    T5 = [1, 2, 2, 1, 2]
    T7 = [1, 2, 1, 2, 2, 1, 2]
    for q in (1, 2, 3):
        W_full = (T5 + T7) * q + T5
        E_full = sum(W_full)
        x0 = exact_2adic_residue_3n1(W_full)
        for m in (0, 1, 10):
            cand = x0 + (m << (E_full + 1))
            cur = cand
            pts = [cur]
            for blk in ([T5, T7] * q + [T5]):
                cur = verify_walk_exact(blk, cur, d=1)
                pts.append(cur)
            xmax = pts[-2]
            assert all(p < xmax for i, p in enumerate(pts) if i != len(pts) - 2)
            if q == 1 and m == 0:
                assert pts == [14785643, 14034811, 14987371, 14226295]

    T17 = [2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1]
    T12 = [2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1]
    W_r3 = T17 + T12 * 3 + T17
    E_r3 = sum(W_r3)
    x0_r3 = exact_2adic_residue_3n1(W_r3)
    for m in (0, 1, 10):
        cand = x0_r3 + (m << (E_r3 + 1))
        cur = cand
        pts = [cur]
        for blk in [T17, T12, T12, T12, T17]:
            cur = verify_walk_exact(blk, cur, d=1)
            pts.append(cur)
        xmax = pts[-2]
        assert all(p < xmax for i, p in enumerate(pts) if i != len(pts) - 2)
        if m == 0:
            assert pts == [
                3301729825066168839250243270818617,
                3176822720401037705587574942284601,
                3220164953904433973875363187604281,
                3264098516975262251873582625930041,
                3308631477279377644344231842626361,
                3183463277539533566900865199167725,
            ]
    print("  [PASS] Sharp phase-transition obstruction witnesses (A_5/A_7 no A_7^2 & T_{17,27}/T_{12,19} r=3)")


def verify_controls() -> None:
    for rep in (1, 2, 3):
        w = "10" * rep
        breaks, detail = check_cycle({"word": w})
        assert not breaks, f"Soundness failure on {w!r}: {detail}"

    words = (
        "110",
        "11110111000",
        "11100",
        "11010",
        "1100",
        "1110000",
        "1100100",
        "01011101",
        "011110101101110111101001110110111111001111000101010001",
    )
    assert sum(check_cycle({"word": w})[0] for w in words) == 9
    assert not check_planted5({"limit": 1000})[0]
    assert not check_escape5n1({"samples": range(8), "steps": 40})[0]
    print("  [PASS] 9/9 BREAKS on cycle/surgery controls; trivial 3n+1 cycles SURVIVE; planted-5 & 5n+1-escape BLIND")


if __name__ == "__main__":
    verify_macro_tile_ceilings()
    verify_sign_asymmetry()
    verify_phase_transition_obstructions()
    verify_controls()
    print("SURVIVED")
