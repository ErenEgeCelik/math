#!/usr/bin/env python3
"""
Exact zero-float falsifier and witness cross-checker for Campaign #40 (ramsey_r3333_51).
Pure Python stdlib, exact integer arithmetic only.
"""

from __future__ import annotations

import random
import re
from collections import Counter
from pathlib import Path

CAMPAIGN_DIR = Path(__file__).resolve().parent
PROOFLAB_LEAN_ROOT = CAMPAIGN_DIR.parents[2]

WITNESS_PATHS = {
    "k49": PROOFLAB_LEAN_ROOT / "tasks/v15_r3333_k51_sat/solutions/c2a_K49_Z7xZ7_cadical_K49.txt",
    "chung": PROOFLAB_LEAN_ROOT / "tasks/v14_r3333_and_erdos273/chung_K50.txt",
    "twisted": PROOFLAB_LEAN_ROOT / "tasks/v15_r3333_k51_sat/solutions/nonchung_twisted_K50.txt",
}


def load_matrix(path: Path) -> list[list[int]]:
    rows = [line.strip() for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]
    n = len(rows)
    mat = [[int(ch) for ch in r] for r in rows]
    assert all(len(r) == n for r in mat), f"Non-square matrix in {path}"
    for u in range(n):
        for v in range(n):
            assert 0 <= mat[u][v] < 4, f"Out-of-range color at ({u},{v}) in {path}"
            assert mat[u][v] == mat[v][u], f"Asymmetry at ({u},{v}) in {path}"
    return mat


def extract_lean_hex(lean_path: Path, def_name: str) -> int:
    text = lean_path.read_text(encoding="utf-8")
    m = re.search(rf"\bdef\s+{re.escape(def_name)}\s*:\s*Nat\s*:=\s*(0x[0-9a-fA-F]+)", text)
    assert m is not None, f"Could not find hex def {def_name} in {lean_path}"
    return int(m.group(1), 16)


def decode_table(tbl: int, n: int) -> list[list[int]]:
    return [[(tbl >> (2 * (n * u + v))) & 3 for v in range(n)] for u in range(n)]


def count_monochromatic_triangles(mat: list[list[int]]) -> int:
    n = len(mat)
    tris = 0
    for u in range(n):
        ru = mat[u]
        for v in range(u + 1, n):
            cuv = ru[v]
            rv = mat[v]
            for w in range(v + 1, n):
                if ru[w] == cuv and rv[w] == cuv:
                    tris += 1
    return tris


def c4_diagonal_invariants(mat: list[list[int]]) -> tuple[int, int, dict[int, int]]:
    """
    Returns (same_diag_unordered, diff_diag_unordered, per_edge_same_diag_dist).
    Each unordered monochromatic C_4 has two diagonals; counting over ordered diagonal
    pairs (u<v, w<x) counts each C_4 twice, so dividing by 2 gives unordered C_4 counts.
    """
    n = len(mat)
    adj = [[0] * n for _ in range(4)]
    for u in range(n):
        for v in range(n):
            if u != v:
                adj[mat[u][v]][u] |= 1 << v

    same_ord = 0
    diff_ord = 0
    per_edge_dist: Counter[int] = Counter()
    for u in range(n):
        for v in range(u + 1, n):
            cuv = mat[u][v]
            sd_edge = 0
            for c in range(4):
                mask = adj[c][u] & adj[c][v]
                nbrs = [w for w in range(n) if (mask >> w) & 1]
                for i1 in range(len(nbrs)):
                    w = nbrs[i1]
                    for i2 in range(i1 + 1, len(nbrs)):
                        x = nbrs[i2]
                        if mat[w][x] == cuv:
                            same_ord += 1
                            sd_edge += 1
                        else:
                            diff_ord += 1
            per_edge_dist[sd_edge] += 1
    assert same_ord % 2 == 0 and diff_ord % 2 == 0
    return same_ord // 2, diff_ord // 2, dict(sorted(per_edge_dist.items()))


def permute_coloring(mat: list[list[int]], pi: list[int], sigma: list[int]) -> list[list[int]]:
    n = len(mat)
    inv_pi = [0] * n
    for i, p in enumerate(pi):
        inv_pi[p] = i
    out = [[0] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v:
                out[u][v] = sigma[mat[inv_pi[u]][inv_pi[v]]]
    return out


def main() -> None:
    challenge_lean = CAMPAIGN_DIR / "Challenge.lean"
    solution_lean = CAMPAIGN_DIR / "Solution.lean"

    chung = decode_table(extract_lean_hex(challenge_lean, "chungK50Table"), 50)
    twisted = decode_table(extract_lean_hex(challenge_lean, "twistedK50Table"), 50)
    k49 = decode_table(extract_lean_hex(solution_lean, "k49Z7xZ7Table"), 49)
    assert len(k49) == 49 and len(chung) == 50 and len(twisted) == 50

    # 1. Exact bit-for-bit table fidelity between Challenge.lean, Solution.lean, and optional .txt sources
    assert decode_table(extract_lean_hex(solution_lean, "chungK50Table"), 50) == chung
    assert decode_table(extract_lean_hex(solution_lean, "twistedK50Table"), 50) == twisted
    for key, mat in (("k49", k49), ("chung", chung), ("twisted", twisted)):
        p = WITNESS_PATHS[key]
        if p.exists():
            assert load_matrix(p) == mat, f"Mismatch vs {p}"
        for u in range(len(mat)):
            for v in range(len(mat)):
                assert 0 <= mat[u][v] < 4 and mat[u][v] == mat[v][u]

    # 2. Exhaustive triangle-free checks
    assert count_monochromatic_triangles(k49) == 0
    assert count_monochromatic_triangles(chung) == 0
    assert count_monochromatic_triangles(twisted) == 0

    # 3. Exact C_4 diagonal invariants separating chungK50 and twistedK50
    c_same, c_diff, c_dist = c4_diagonal_invariants(chung)
    t_same, t_diff, t_dist = c4_diagonal_invariants(twisted)
    assert (c_same, c_diff) == (6120, 8160), (c_same, c_diff)
    assert (t_same, t_diff) == (5736, 8544), (t_same, t_diff)
    assert min(c_dist.keys()) == 2 and 1 not in c_dist
    assert min(t_dist.keys()) == 1 and t_dist[1] == 192

    # 4. Verify exact uniqueness of same-diagonal C_4 on edge (0, 27) in twistedK50
    c027 = twisted[0][27]
    tw_027_pairs = []
    for w in range(50):
        if w in (0, 27) or twisted[0][w] != twisted[27][w]:
            continue
        col = twisted[0][w]
        for x in range(w + 1, 50):
            if x in (0, 27):
                continue
            if twisted[0][x] == col and twisted[27][x] == col and twisted[w][x] == c027:
                tw_027_pairs.append((w, x))
    assert tw_027_pairs == [(9, 10)], tw_027_pairs

    # 5. Cross-check every entry of chungWitnessTable in Solution.lean
    wit_tbl = extract_lean_hex(solution_lean, "chungWitnessTable")
    for v in range(50):
        base = v * (v - 1) // 2
        for u in range(v):
            p = wit_tbl >> (24 * (base + u))
            w1 = p & 63
            x1 = (p >> 6) & 63
            w2 = (p >> 12) & 63
            x2 = (p >> 18) & 63
            assert {w1, x1} != {w2, x2}
            for w, x in ((w1, x1), (w2, x2)):
                assert 0 <= w < 50 and 0 <= x < 50 and w != x
                assert w not in (u, v) and x not in (u, v)
                col = chung[u][w]
                assert chung[v][w] == col and chung[u][x] == col and chung[v][x] == col
                assert chung[w][x] == chung[u][v]

    # 6. Negative controls: triangle injection caught, isomorphism invariance preserved
    bad = [row[:] for row in chung]
    # Pick a non-monochromatic triangle (0, 1, 2) and force all 3 edges to color 0
    bad[0][1] = bad[1][0] = 0
    bad[1][2] = bad[2][1] = 0
    bad[0][2] = bad[2][0] = 0
    assert count_monochromatic_triangles(bad) >= 1

    rng = random.Random(40)
    for _ in range(3):
        pi = list(range(50))
        sigma = list(range(4))
        rng.shuffle(pi)
        rng.shuffle(sigma)
        c_perm = permute_coloring(chung, pi, sigma)
        t_perm = permute_coloring(twisted, pi, sigma)
        assert c4_diagonal_invariants(c_perm)[:2] == (6120, 8160)
        assert min(c4_diagonal_invariants(c_perm)[2].keys()) == 2
        assert c4_diagonal_invariants(t_perm)[:2] == (5736, 8544)
        assert min(c4_diagonal_invariants(t_perm)[2].keys()) == 1

    print(
        "PASS ramsey_r3333_51 falsify: "
        "K49(0 tri), chungK50(0 tri, C4=(6120,8160), min_sd=2), "
        "twistedK50(0 tri, C4=(5736,8544), min_sd=1, (0,27)->[(9,10)]), "
        "1225/1225 witness entries verified, controls passed."
    )


if __name__ == "__main__":
    main()
