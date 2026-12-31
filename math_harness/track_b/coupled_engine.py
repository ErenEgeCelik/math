#!/usr/bin/env python3
"""Track B — Multi-State / Coupled Certificate Search & Anti-Overfitting Engine (zero floats).

Extracts a 12-component exact rational per-step feature vector strictly from raw
integer trajectories `xs = [x_0, ..., x_s]` (never reading `mult`, `d`, `role`, or
`name`), optionally aggregates by a finite regime state `(parity, |x| mod 3, dL2>0)`,
searches for an exact `Fraction` linear separator, and runs a mandatory 3-gate
anti-overfitting gauntlet:
  1. 18-world guillotine check (all 12 orbit seeds incl. neg_3n1_z_minus5 & 10^12)
  2. Blind Out-of-Sample (OOS) stress (100 unseen 10^12 3n+1 + 100 unseen 10^12 3n-1
     + unseen adversarial 3^100-1, 2^200-1, 8^20-5, 5n+1 z=11,13)
  3. 2-adic reflection (y <-> 2^64-y) & implicit mod-3/x+1 shift-cheat check.

Usage:
  python3 -B math_harness/track_b/coupled_engine.py --self-test
  python3 -B math_harness/track_b/coupled_engine.py --search-coupled [--switched] [--steps 100] [--json]
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from math_harness.track_b.guillotine import build_guillotine_worlds

FEATURE_NAMES: tuple[str, ...] = (
    "e_t",
    "dL2",
    "ds3",
    "c3_next",
    "dv3_0",
    "dpop",
    "lo_rip_num",
    "xor_pop",
    "d_tr1",
    "scale_inv_carry",
    "odd_drop",
    "even_mod3_zero",
)


def _trace_shortcut(start: int, mult: int, d: int, steps: int) -> list[int]:
    xs = [start]
    x = start
    for _ in range(steps):
        x = x // 2 if x % 2 == 0 else (mult * x + d) // 2
        xs.append(x)
    return xs


def _s3(n: int) -> int:
    t = abs(n)
    s = 0
    while t > 0:
        s += t % 3
        t //= 3
    return s


def _v3(n: int) -> int:
    t = abs(n)
    if t == 0:
        return 0
    v = 0
    while t % 3 == 0:
        t //= 3
        v += 1
    return v


def _v2_plus1(n: int) -> int:
    t = abs(n) + 1
    v = 0
    while t > 0 and (t & 1) == 0:
        t >>= 1
        v += 1
    return v


def _c3(n: int) -> int:
    """Exact number of base-3 carries in |n| + |n| = 2|n|."""
    a = abs(n)
    return (2 * _s3(a) - _s3(2 * a)) // 2


def _low_run_ones(n: int) -> int:
    c = 0
    while n & 1:
        c += 1
        n >>= 1
    return c


def _popcount(n: int) -> int:
    return bin(abs(n)).count("1")


def _fmt_frac(f: Fraction, digits: int = 4) -> str:
    sign = "-" if f < 0 else ""
    af = abs(f)
    scale = 10 ** digits
    scaled = (af.numerator * scale) // af.denominator
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def extract_step_features(xs: list[int]) -> list[tuple[int, tuple[Fraction, ...]]]:
    """Extract (regime_state_id, 12-tuple of exact Fraction observables) strictly from raw `xs`.

    `regime_state_id` in 0..11 encodes `(abs(x_t) % 2, abs(x_t) % 3, 1 if dL2 > 0 else 0)`.
    """
    if len(xs) < 2:
        raise ValueError("Trajectory must contain at least 2 integers.")
    out: list[tuple[int, tuple[Fraction, ...]]] = []
    for t in range(len(xs) - 1):
        a_raw, b_raw = xs[t], xs[t + 1]
        a, b = abs(a_raw), abs(b_raw)
        e_t = Fraction(1 if (a & 1) == 0 else 0)
        la = max(1, a.bit_length())
        lb = max(1, b.bit_length())
        dL2 = Fraction(lb - la)
        ds3 = Fraction(_s3(b) - _s3(a))
        c3_next = Fraction(_c3(b))
        dv3_0 = Fraction(_v3(b) - _v3(a))
        dpop = Fraction(_popcount(b) - _popcount(a))
        carry = (a + b) ^ a ^ b
        lo_rip = _low_run_ones(carry >> 1)
        lo_rip_num = Fraction(lo_rip)
        xor_pop = Fraction(_popcount(a ^ b))
        d_tr1 = Fraction(_v2_plus1(b) - _v2_plus1(a))
        scale_inv_carry = Fraction(lo_rip, la)
        odd_drop = Fraction(1 if ((a & 1) == 1 and b < a) else 0)
        even_mod3_zero = Fraction(1 if ((a & 1) == 0 and (b % 3 == 0)) else 0)
        state_id = ((a & 1) * 6) + ((a % 3) * 2) + (1 if dL2 > 0 else 0)
        out.append((
            state_id,
            (e_t, dL2, ds3, c3_next, dv3_0, dpop, lo_rip_num, xor_pop, d_tr1, scale_inv_carry, odd_drop, even_mod3_zero),
        ))
    return out


def aggregate_trajectory_vector(xs: list[int], switched: bool = False) -> list[Fraction]:
    """Mean feature vector strictly from raw `xs`. If `switched=True`, returns 12*6=72 regime means by (parity, |x|%3)."""
    steps = extract_step_features(xs)
    n = len(steps)
    dim = len(FEATURE_NAMES)
    if not switched:
        sums = [Fraction(0)] * dim
        for _, fv in steps:
            for i in range(dim):
                sums[i] += fv[i]
        return [s / n for s in sums]
    # Compact 6-state switching: (parity, |x| % 3) -> 6 * 12 = 72 dims (mean weighted by occupancy fraction)
    out = [Fraction(0)] * (6 * dim)
    for sid, fv in steps:
        r = sid // 2  # 0..5
        base = r * dim
        for i in range(dim):
            out[base + i] += fv[i]
    return [s / n for s in out]


def _feature_labels(switched: bool = False) -> list[str]:
    if not switched:
        return list(FEATURE_NAMES)
    labels: list[str] = []
    for p in (0, 1):
        for m3 in (0, 1, 2):
            for fn in FEATURE_NAMES:
                labels.append(f"p{p}_m{m3}:{fn}")
    return labels


def _dot(w: list[Fraction], v: list[Fraction]) -> Fraction:
    acc = Fraction(0)
    for wi, vi in zip(w, v):
        if wi and vi:
            acc += wi * vi
    return acc


def _bound_frac(f: Fraction, max_den: int = 256) -> Fraction:
    return f.limit_denominator(max_den)


def find_rational_separator(
    pos_vecs: list[list[Fraction]],
    neg_vecs: list[list[Fraction]],
    max_iters: int = 400,
    max_den: int = 64,
) -> dict[str, object]:
    """Exact Fraction perceptron + margin polish (zero floats)."""
    if not pos_vecs or not neg_vecs:
        raise ValueError("Need non-empty pos_vecs and neg_vecs.")
    dim = len(pos_vecs[0])
    w = [Fraction(0)] * dim
    b = Fraction(0)

    # Coordinate-wise step normalization by max |v_i| so updates stay balanced
    scales: list[Fraction] = []
    for i in range(dim):
        mx = max(abs(v[i]) for v in pos_vecs + neg_vecs)
        scales.append(Fraction(1, 1) if mx == 0 else mx)

    data = [(v, 1) for v in pos_vecs] + [(v, -1) for v in neg_vecs]
    best_err = len(data) + 1
    best_w = list(w)
    best_b = b
    lr = Fraction(1, 1)

    for it in range(max_iters):
        errs = 0
        for v, y in data:
            score = _dot(w, v) - b
            # Require strict positive margin on pos, non-positive on neg
            if (y == 1 and score <= 0) or (y == -1 and score > 0):
                errs += 1
                step = lr * y
                for i in range(dim):
                    if v[i]:
                        w[i] += step * (v[i] / (scales[i] * scales[i]))
                b -= step
        if errs < best_err:
            best_err = errs
            best_w = list(w)
            best_b = b
        if errs == 0:
            break
        if (it + 1) % 80 == 0:
            lr = lr / 2

    # Try exact rational rounding of best weights
    bw = [_bound_frac(wi, max_den) for wi in best_w]
    bb = _bound_frac(best_b, max_den)
    # Verify exact errors after denominator bounding; fall back to unrounded if rounding broke a point
    def count_errs(wv: list[Fraction], bv: Fraction) -> int:
        c = 0
        for v, y in data:
            sc = _dot(wv, v) - bv
            if (y == 1 and sc <= 0) or (y == -1 and sc > 0):
                c += 1
        return c

    if count_errs(bw, bb) <= best_err:
        w_out, b_out = bw, bb
    else:
        w_out, b_out = best_w, best_b

    pos_scores = [_dot(w_out, v) - b_out for v in pos_vecs]
    neg_scores = [_dot(w_out, v) - b_out for v in neg_vecs]
    exact_errs = count_errs(w_out, b_out)
    return {
        "weights": w_out,
        "bias": b_out,
        "train_errors": exact_errs,
        "train_total": len(data),
        "separates_train": exact_errs == 0,
        "min_pos_margin": min(pos_scores),
        "max_neg_margin": max(neg_scores),
        "nonzero_dims": sum(1 for x in w_out if x != 0),
    }


def _lcg_unaligned_odds(n_samples: int, base: int = 10 ** 12, seed: int = 999983) -> list[int]:
    u = seed & 0xFFFFFFFF
    out: list[int] = []
    for _ in range(n_samples):
        u = (1664525 * u + 1013904223) & 0xFFFFFFFF
        off = 2 * (u % (1 << 20)) + 1
        x = base + off
        if x % 2 == 0:
            x += 1
        out.append(x)
    return out


def audit_coupled_candidate(
    w: list[Fraction],
    b: Fraction,
    switched: bool = False,
    steps: int = 100,
) -> dict[str, object]:
    """Mandatory 3-gate anti-overfitting gauntlet: 18 worlds + blind OOS + 2^64 reflection."""
    gw = build_guillotine_worlds()
    orbit_seeds = gw["orbit_seeds"]

    # Gate 1: 18-world orbit guillotine (12 orbit seeds)
    g1_failures: list[str] = []
    g1_rows: list[dict[str, str]] = []
    for s in orbit_seeds:
        zs = list(s.get("family_zs", [s["z"]]))
        st = int(s["steps"])
        scores = [_dot(w, aggregate_trajectory_vector(_trace_shortcut(int(z), int(s["mult"]), int(s["d"]), st), switched)) - b for z in zs]
        holds = all(sc > 0 for sc in scores)
        if s["role"] == "must_hold":
            v = "PASS_HOLD" if holds else "FAIL_HOLD"
        else:
            v = "PASS_BREAK" if not holds else "FAIL_BLIND"
        g1_rows.append({"control": str(s["name"]), "role": str(s["role"]), "verdict": v, "min_score": _fmt_frac(min(scores)), "max_score": _fmt_frac(max(scores))})
        if v.startswith("FAIL"):
            g1_failures.append(str(s["name"]))

    # Gate 2: Blind Out-of-Sample (OOS) stress
    oos_starts = _lcg_unaligned_odds(100, base=10 ** 12, seed=7712345)
    oos_plus_pass = 0
    oos_minus_break = 0
    for x in oos_starts:
        sp = _dot(w, aggregate_trajectory_vector(_trace_shortcut(x, 3, 1, steps), switched)) - b
        sm = _dot(w, aggregate_trajectory_vector(_trace_shortcut(x, 3, -1, steps), switched)) - b
        if sp > 0:
            oos_plus_pass += 1
        if sm <= 0:
            oos_minus_break += 1

    adv_hold = [
        ("cantor_3^100-1", (3 ** 100) - 1, 3, 1, 140),
        ("ones_2^200-1", (1 << 200) - 1, 3, 1, 220),
        ("shadow_8^20-5", (8 ** 20) - 5, 3, 1, 120),
    ]
    adv_break = [
        ("5n+1_z11", 11, 5, 1, 120),
        ("5n+1_z13", 13, 5, 1, 120),
        ("neg_3n1_z-1", -1, 3, 1, 60),
    ]
    adv_failures: list[str] = []
    for name, z, m, d, st in adv_hold:
        sc = _dot(w, aggregate_trajectory_vector(_trace_shortcut(z, m, d, st), switched)) - b
        if sc <= 0:
            adv_failures.append(f"{name}({_fmt_frac(sc)})")
    for name, z, m, d, st in adv_break:
        sc = _dot(w, aggregate_trajectory_vector(_trace_shortcut(z, m, d, st), switched)) - b
        if sc > 0:
            adv_failures.append(f"{name}({_fmt_frac(sc)})")

    # Gate 3: Reflection y <-> 2^64-y (N=20, 16 steps) + implicit mod-3 shift proxy check
    ref_starts = _lcg_unaligned_odds(20, base=10 ** 12, seed=424242)
    mod64 = 1 << 64
    ref_plus_scores: list[Fraction] = []
    ref_minus_scores: list[Fraction] = []
    for y in ref_starts:
        ref_plus_scores.append(_dot(w, aggregate_trajectory_vector(_trace_shortcut(y, 3, 1, 16), switched)) - b)
        ref_minus_scores.append(_dot(w, aggregate_trajectory_vector(_trace_shortcut(mod64 - y, 3, -1, 16), switched)) - b)
    ref_plus_mean = sum(ref_plus_scores) / len(ref_plus_scores)
    ref_minus_mean = sum(ref_minus_scores) / len(ref_minus_scores)
    ref_overlaps = not (min(ref_plus_scores) > max(ref_minus_scores) or max(ref_plus_scores) < min(ref_minus_scores))

    labels = _feature_labels(switched)
    heavy_mod3 = [
        labels[i] for i, wi in enumerate(w)
        if wi != 0 and ("even_mod3_zero" in labels[i] or "m0:" in labels[i] or "m1:" in labels[i] or "m2:" in labels[i])
    ]

    all_pass = (not g1_failures) and (oos_plus_pass == 100) and (oos_minus_break == 100) and (not adv_failures)
    return {
        "verdict": "SURVIVES_OOS" if all_pass else "KILL_OR_OVERFIT",
        "gate1_guillotine_failures": g1_failures,
        "gate1_rows": g1_rows,
        "gate2_oos_plus_pass": f"{oos_plus_pass}/100",
        "gate2_oos_minus_break": f"{oos_minus_break}/100",
        "gate2_adv_failures": adv_failures,
        "gate3_ref_plus_mean": _fmt_frac(ref_plus_mean),
        "gate3_ref_minus_mean": _fmt_frac(ref_minus_mean),
        "gate3_ref_overlaps": ref_overlaps,
        "gate3_mod3_weighted_features": heavy_mod3[:12],
    }


def search_coupled(switched: bool = False, steps: int = 100) -> dict[str, object]:
    gw = build_guillotine_worlds()
    pos_vecs: list[list[Fraction]] = []
    neg_vecs: list[list[Fraction]] = []
    for s in gw["orbit_seeds"]:
        zs = list(s.get("family_zs", [s["z"]]))
        st = int(s["steps"])
        for z in zs:
            vec = aggregate_trajectory_vector(_trace_shortcut(int(z), int(s["mult"]), int(s["d"]), st), switched)
            if s["role"] == "must_hold":
                pos_vecs.append(vec)
            else:
                neg_vecs.append(vec)

    sep = find_rational_separator(pos_vecs, neg_vecs)
    audit = audit_coupled_candidate(sep["weights"], sep["bias"], switched=switched, steps=steps)
    labels = _feature_labels(switched)
    active_weights = {
        labels[i]: str(wi) for i, wi in enumerate(sep["weights"]) if wi != 0
    }
    return {
        "switched": switched,
        "dim": len(labels),
        "train_pos": len(pos_vecs),
        "train_neg": len(neg_vecs),
        "train_errors": sep["train_errors"],
        "separates_train": sep["separates_train"],
        "nonzero_dims": sep["nonzero_dims"],
        "bias": str(sep["bias"]),
        "active_weights": active_weights,
        "audit": audit,
    }


def cmd_self_test() -> int:
    # 1) Feature extraction is pure raw-xs & returns 12 exact Fractions
    xs = _trace_shortcut(27, 3, 1, 20)
    feats = extract_step_features(xs)
    assert len(feats) == 20 and len(feats[0][1]) == len(FEATURE_NAMES)
    assert all(isinstance(v, Fraction) for v in feats[0][1])
    # 2) Separator trivially separates orthogonal synthetic vectors
    sep = find_rational_separator(
        [[Fraction(1), Fraction(0)], [Fraction(2), Fraction(0)]],
        [[Fraction(0), Fraction(1)], [Fraction(-1), Fraction(2)]],
    )
    assert sep["separates_train"] is True, sep
    # 3) Negative trajectories accepted cleanly via abs() without crashing
    neg_xs = _trace_shortcut(-5, 3, 1, 20)
    v_neg = aggregate_trajectory_vector(neg_xs, switched=False)
    assert len(v_neg) == len(FEATURE_NAMES)
    print("[PASS] coupled_engine.py self-test: 12-dim raw-xs basis, exact Fraction separator & negative-orbit handling OK.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Track B Multi-State / Coupled Certificate Search Engine")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--search-coupled", action="store_true")
    parser.add_argument("--switched", action="store_true")
    parser.add_argument("--steps", type=int, default=100)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    if args.self_test:
        return cmd_self_test()
    if args.search_coupled:
        rep = search_coupled(switched=args.switched, steps=args.steps)
        if args.json:
            print(json.dumps(rep, indent=2))
        else:
            a = rep["audit"]
            print(f"=== Coupled Engine Search (switched={rep['switched']}, dim={rep['dim']}) -> {a['verdict']} ===")
            print(f"  Train: pos={rep['train_pos']} neg={rep['train_neg']} errors={rep['train_errors']} nonzero={rep['nonzero_dims']} bias={rep['bias']}")
            print(f"  Gate 1 (18-world guillotine) failures: {a['gate1_guillotine_failures']}")
            print(f"  Gate 2 (blind OOS 10^12): plus_pass={a['gate2_oos_plus_pass']} minus_break={a['gate2_oos_minus_break']} adv_fail={a['gate2_adv_failures']}")
            print(f"  Gate 3 (2^64 reflection): plus_mean={a['gate3_ref_plus_mean']} minus_mean={a['gate3_ref_minus_mean']} overlaps={a['gate3_ref_overlaps']}")
            print(f"  Mod-3 weighted features ({len(a['gate3_mod3_weighted_features'])} shown): {a['gate3_mod3_weighted_features']}")
        return 0
    parser.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
