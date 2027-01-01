# Independent Correctness Audit: Erdős #273 (`lcm_scan 10^8` & `refute_exact` 7/11-Smooth)

**Verdict: `AUDIT_PASS`**

Independent line-by-line code audit of [erdos273_waste.c](erdos273_waste.c) (Parts 5 and 6) and pure-stdlib exact `int`/`Fraction` verification ([audit_10e8.py](audit_10e8.py), zero floating-point operations in any bound, sieve, or decision) confirm zero soundness bugs in:
- `lcm_scan 100000000 1` ($\operatorname{lcm}(M) > 10^8$),
- `refute_exact 7 4 6 10` ($7$-smooth non-existence, $L = 60$, $6$ leaves),
- `refute_exact 11 4 6 10 12 16 18 28` ($11$-smooth non-existence, $L = 5040$, $166$ leaves).

---

## 1. Integer Overflow Audit

### 1.1 `lcm_scan 100000000 1` (Part 5, lines [1213–1580](erdos273_waste.c#L1213-L1580))

| Quantity / Expression | C Type | Code Location | Exact Bound at $L \le 10^8$ | Type Max | Headroom |
|---|---|---|---|---|---|
| Sieve indices `i`, `j`, `maxL + 1` | `int` | [L1518–L1524](erdos273_waste.c#L1518-L1524) | `i <= 10000`, `j + i <= 100010000` | $2^{31}-1 \approx 2.14 \times 10^9$ | $21\times$ |
| Divisor stride `k + dh` | `int` | [L1533](erdos273_waste.c#L1533) | `k <= 5e7`, `dh <= 5e7`, sum $\le 10^8$ | $2^{31}-1$ | $21\times$ |
| `S_fp[k]` ($K = 2^{50}$) | `uint64_t` | [L1529–L1534](erdos273_waste.c#L1529-L1534) | Observed max `1,346,296,809,132,155`; worst-case $< 6 \cdot 2^{50} + 768 < 2^{53}$ | $2^{64}-1 \approx 1.84 \times 10^{19}$ | $> 13{,}701\times$ |
| `all_d[16384]`, `divs[2048]`, `pf[32]` | `int[]` | [L1372–L1393](erdos273_waste.c#L1372-L1393) | $\max \tau(L) = 768$ (at $L = 73{,}513{,}440$); $\omega(L) \le 8$ | `16384`, `2048`, `32` | Safe |
| `exact_N`, `N_g[i]` | `uint64_t` | [L1394–L1425](erdos273_waste.c#L1394-L1425) | $\le L \cdot S(L) < 1.2 \times 10^8$ | $2^{64}-1$ | $> 10^{11}\times$ |
| `L0`, `L0_half`, `nwords` | `int` | [L1429–L1432](erdos273_waste.c#L1429-L1432) | $L_0 \mid 5040$, $L_{0,h} \le 2520$, `nwords <= 40` | `5048`, `REFUTE_WORDS = 64` | Safe |
| `2 * a`, `mx0[i]`, `mx1[i]` | `uint64_t` | [L1259–L1286](erdos273_waste.c#L1259-L1286) | $a, b, \text{mx}_p \le 2520$; $2a \cdot \text{mx}_p \le 1.27 \times 10^7$ | $2^{64}-1$ | $> 10^{12}\times$ |
| `lhs`, `rhs` in `exact_lcm_dfs` | `__uint128_t` | [L1281–L1288](erdos273_waste.c#L1281-L1288) | Observed max `lhs = 1.51e15`, `rhs = 1.26e15`; analytical $< 2 \times 10^{15}$ | $2^{128}-1 \approx 3.40 \times 10^{38}$ | $> 10^{23}\times$ |

### 1.2 `refute_exact` for $B = 7$ ($L = 60$) and $B = 11$ ($L = 5040$) (Part 6, lines [1591–2084](erdos273_waste.c#L1591-L2084))

| Quantity / Expression | C Type | Code Location | Exact Value ($B=7$ / $B=11$) | Type Max | Headroom |
|---|---|---|---|---|---|
| `cur` in `box_enum_rec` | `__uint128_t` | [L1922–L1958](erdos273_waste.c#L1922-L1958) | $5.33 \times 10^9$ / $2.13 \times 10^{14}$ (both $< 2^{63}$) | $2^{128}-1$ | $> 10^{23}\times$ |
| `D_scale` $= L \cdot 10^{12}$ | `__uint128_t` | [L1963](erdos273_waste.c#L1963) | $6.0 \times 10^{13}$ / $5.04 \times 10^{15}$ | $2^{128}-1$ | $> 10^{22}\times$ |
| `ceil_div_u128` return value | `uint64_t` | [L1632–L1634](erdos273_waste.c#L1632-L1634) | Max $1.50 \times 10^{13}$ / $1.26 \times 10^{15}$ | $2^{64}-1 \approx 1.84 \times 10^{19}$ | $> 14{,}600\times$ |
| `term_num` in `N_tail` | `__uint128_t` | [L2005–L2007](erdos273_waste.c#L2005-L2007) | $\le 1.26 \times 10^{16}$ / $\le 1.16 \times 10^{19}$ | $2^{128}-1$ | $> 10^{19}\times$ |
| `v0 = 2 * a * mx0[i]` | `uint64_t` | [L1756–L1757](erdos273_waste.c#L1756-L1757) | $\le 1{,}800$ / $\le 12{,}700{,}800$ | $2^{64}-1$ | $> 10^{12}\times$ |
| `lhs`, `rhs` in `fast_node_refuted` | `__uint128_t` | [L1749–L1759](erdos273_waste.c#L1749-L1759) | Max `lhs` $= 1.16 \times 10^{17}$ / $7.54 \times 10^{22}$ | $2^{128}-1 \approx 3.40 \times 10^{38}$ | $> 4.5 \times 10^{15}\times$ |

No integer overflow or truncation occurs in any variable across `lcm_scan 100000000 1` or `refute_exact` for $B \in \{7, 11\}$.

---

## 2. Prime Sieve & Boundary Audit

- **Sieve upper bound ([L1518–L1524](erdos273_waste.c#L1518-L1524)):** `is_comp` is allocated with `maxL + 2 = 100,000,002` bytes (indices `0..100,000,001`). Both sieve loops run to `<= maxL + 1`. When `d = maxL = 100,000,000`, `is_comp[d + 1]` accesses `is_comp[100,000,001]`, which is in bounds and properly marked composite ($100{,}000{,}001 = 17 \times 5{,}882{,}353$). No off-by-one error.
- **Exclusion of $d = 2$ and odd $d$ ([L1530](erdos273_waste.c#L1530), [L1397](erdos273_waste.c#L1397)):** Erdős #273 requires $p \ge 5$ prime, so every valid modulus $d = p - 1$ is even and satisfies $d \ge 4$ ($d = 2$ corresponds to excluded $p = 3$; odd $d \ge 4$ gives even $d + 1 \ge 5$, never prime).
- **Exclusion of odd $L$ ([L1528–L1542](erdos273_waste.c#L1528-L1542)):** Every divisor of an odd integer $L$ is odd, whereas every $d \in \mathcal{M}$ is even. Thus $\mathcal{M}(L) = \emptyset$ and $S(L) = 0 < 1$ for every odd $L$.
- **Primality in `refute_exact` ([L1605–L1629](erdos273_waste.c#L1605-L1629), [L1936–L1941](erdos273_waste.c#L1936-L1941)):** `is_prime_mr64` uses the 12-base deterministic Miller–Rabin set $\{2,3,5,7,11,13,17,19,23,29,31,37\}$ (deterministic for all $n < 3.317 \times 10^{24}$, well above $2^{64}$). All box points for $B = 7$ ($\le 5.33 \times 10^9$) and $B = 11$ ($\le 2.13 \times 10^{14}$) satisfy `cur < 2^63`; `cur = 2` is excluded by `cur >= 4`.

---

## 3. Fixed-Point Rounding Direction Audit

In [L1527–L1542](erdos273_waste.c#L1527-L1542), $K = 2^{50}$ and each $d \in \mathcal{M}$ adds $\text{inc}(d) = \lfloor K / d \rfloor + 1$ to every multiple $L = 2k$ of $d$.

1. **Zero false negatives (strict upward rounding):** Writing $K = q d + r$ with $0 \le r < d$, $\lfloor K/d \rfloor + 1 = (K + d - r)/d > K/d$ strictly, even when $d \mid K$ ($r = 0$, where $\lfloor K/d \rfloor + 1 = K/d + 1 > K/d$). Thus for every even $L \le 10^8$ with $S(L) \ge 1$,
   $$S_{\text{fp}}[L/2] > K \cdot S(L) \ge K,$$
   and since $S_{\text{fp}}[L/2] < 2^{53} \ll 2^{64}$ (no wrap-around), every $L \le 10^8$ with $S(L) \ge 1$ is guaranteed to be flagged.
2. **Why `exact_S_lt_1 = 0` (zero false positives):** If $S(L) < 1$ for $L \le 10^8$, then $S(L) = N(L)/L \le 1 - 1/L \le 1 - 10^{-8}$, so
   $$S_{\text{fp}}[L/2] \le K \cdot (1 - 10^{-8}) + \tau(L) \le K - 11{,}258{,}999 + 768 < K.$$
   Hence $S_{\text{fp}}[L/2] \ge K \iff S(L) \ge 1$ holds identically on $[1, 10^8]$.

---

## 4. Symmetry-Breaking, Bucketing & Dual Inequality Soundness

1. **Parity-swap symmetry ([L1328](erdos273_waste.c#L1328), [L1801](erdos273_waste.c#L1801), [L1862](erdos273_waste.c#L1862)):** Every $m \in \mathcal{M}$ is even, so shifting all residues $a_m \mapsto a_m + 1$ swaps even and odd classes without changing the moduli set. Before the first modulus of $P$ is placed, `lcm0 == 1` and `cov0 == cov1 == 0`; once the first modulus ($m \ge 4 \implies m_h \ge 2$) is placed on parity $0$, `nlcm0 = mh >= 2 > 1` permanently enables parity $1$. Sound.
2. **Independent translation symmetry ([L1312–L1343](erdos273_waste.c#L1312-L1343), [L1789–L1814](erdos273_waste.c#L1789-L1814)):** Because all $m \in \mathcal{M}$ are even, even and odd progressions partition into disjoint subsets covering $2\mathbb{Z}$ and $2\mathbb{Z}+1$ independently, so half-residues on parity $p \in \{0, 1\}$ may be translated independently by any multiple of $d_p = \text{lcm}_p$. By induction, $\text{cov}_p$ is invariant under translation by $d_p$, while shifting the newly placed half-residue $r \pmod{m_h}$ by $t \cdot d_p$ generates the coset $r + \langle \gcd(d_p, m_h) \rangle \subseteq \mathbb{Z}/m_h\mathbb{Z}$, which has a unique representative in $\{0, \dots, \gcd(d_p, m_h) - 1\}$. Updating `nlcm_p = lcm_u64(lcm_p, mh)` preserves the invariant (whether or not $m_h$ introduces prime factors coprime to $d_p$). Confirmed at every DFS node via explicit shift-invariance assertions in [audit_10e8.py](audit_10e8.py).
3. **Redundant-residue pruning (`if (!changed) continue`):** If `cov_p | pm == cov_p`, the congruence $r + m_h\mathbb{Z}$ is already covered by previously placed moduli, so deleting $m$ from any covering system $M$ yields a valid covering system $M \setminus \{m\}$ already covered by the `omit` branch (Option 0) with strictly preserved period `lcm_p`. Sound.
4. **Integer dual inequality in `refute_exact` ([L1746–L1762](erdos273_waste.c#L1746-L1762)):** For any nonnegative integers $(a, b)$ and remaining $m$ with $g = \gcd(m, L)$ ($g_h = g/2$), Generalized CRT gives $\delta((a_m + m\mathbb{Z}) \cap \tilde{E}_p) \le \frac{2 g_h m_p(g)}{m L} = \frac{2 \text{mx}_p(g)}{m L}$. Multiplying $a \frac{|E_0|}{L} + b \frac{|E_1|}{L} \le \sum_g S_{\text{box}}(g) \frac{\max(2a\text{mx}_0(g), 2b\text{mx}_1(g))}{L} + T_{\text{even}} \max(a, b)$ by $D \cdot L$ ($D = L \cdot 10^{12}$) and replacing $D S_{\text{box}}(g)$ and $D T_{\text{even}}$ with per-term ceilings $N_g \ge D S_{\text{box}}(g)$ and $N_{\text{tail}} \ge D T_{\text{even}}$ (subtracting exact $D / m$ for branched $m \in P$, which divides $L \mid D$) makes the strict integer inequality
   $$N_{\text{tail}} \cdot L \cdot \max(a, b) + \sum_{g} N_g \cdot \max\big(2 a \, \text{mx}_0(g),\, 2 b \, \text{mx}_1(g)\big) < D \cdot (a |E_0| + b |E_1|)$$
   100% sound and truncation-free. When $|E_0| = |E_1| = 0$, `rhs == 0` is skipped so a genuine covering is never falsely refuted.
5. **Even-restricted box & geometric tail $T_{\text{even}}$ ([L1951–L2009](erdos273_waste.c#L1951-L2009)):** `box_enum_rec` enumerates $[1, A_0 - 1] \times \prod_{j=1}^r [0, A_j - 1]$. Outside this box, either $e_0 \ge A_0$ (sum $\frac{2}{2^{A_0}} C_{\text{odd}}$) or $e_j \ge A_j$ for some $j \ge 1$ with $e_0 \ge 1$ (sum $\frac{1}{p_j^{A_j}} C_{\text{odd}}$, since $\sum_{e_0 \ge 1} 2^{-e_0} = 1$). For $B = 7$, $C_{\text{odd}} = \frac{35}{16}$; for $B = 11$, $C_{\text{odd}} = \frac{77}{32}$. Exact complement identity $C_{\text{odd}} - \sum_{n \in \text{box}} 1/n$ confirms zero off-by-one errors:
   - $B = 7$, box $(10,6,4,4)$: $T_{\text{even}} = 0.011684225\dots > \text{exact complement} = 0.011662257\dots$.
   - $B = 11$, box $(11,7,5,4,4)$: $T_{\text{even}} = 0.005386641\dots > \text{exact complement} = 0.005382350\dots$.
6. **`gcd` bucketing in `lcm_scan` ([L1420–L1463](erdos273_waste.c#L1420-L1463)):** All 14 elements of `P_base` have $m \ge 4$ even and $m + 1$ prime, with $\operatorname{lcm}(P_{\text{base}}) = 5040$. Every $d \in \mathcal{M}(L)$ is bucketed into $g = \gcd(d, L_0)$ (even divisor of $L_0 = \operatorname{lcm}(P_L)$). Every $m \in P_L$ lies in $\mathcal{M}(L)$ and maps to $g = m$, so `N_g[m]` holds $L/m$ plus any $d \notin P_L$ with $\gcd(d, L_0) = m$; branching subtracts only $L/m$, leaving all $d \notin P_L$ intact.

---

## 5. Independent Python Verification Results ([audit_10e8.py](audit_10e8.py))

Executed with `python3 -B audit_10e8.py` (12.63s, zero floats):

- **Complete independent enumeration of ALL $L \in [1, 10^8]$ with $S(L) \ge 1$** (via exact multiplicative branch-and-bound + prime sieve to $10^8 + 1$, 0.33s):
  - Total count: **`10,136`** (exact match to `./erdos273_waste lcm_scan 100000000 1`, independently re-run: `10136` flagged, `0` below 1, `10136` refuted, `0` survived, `92900` nodes).
  - Sub-intervals: `[1, 2e7]`: `2,042`; `(2e7, 5e7]`: `3,070`; `(5e7, 1e8]`: `5,024` (all exact matches).
  - Extremes: $\min L = 55{,}440$ ($S = 1.043668\dots$); $\max L = 99{,}999{,}900$ ($S = 1.017338\dots$); global peak $L = 99{,}459{,}360$ ($S = 1.195751772\dots$).
- **Stratified random sample of 100 $L$ values near $10^8$:** `100/100` match (`2` with $S \ge 1$, `98` with $S < 1$, `0` missed, `0` false flags).
- **Independent exact refutation of 55 diverse $L$ values across $[1, 10^8]$** (boundary $10^8$ with $S(10^8) = 0.460428500$, odd $99{,}999{,}999$, max $\tau(73{,}513{,}440) = 768$, top 5 global $S(L)$ peaks, all 6 `REPORT.md` frontier candidates, and deterministic random sample): all `45/45` candidates with $S(L) \ge 1$ independently refuted (`0` survivors), with exact `Fraction` cross-checks and shift-invariance assertions passing at every node.
- **Independent `7`-smooth & `11`-smooth certificate verification:**
  - `7`-smooth ($L = 60$, $P = \{4,6,10\}$, box $(10,6,4,4)$): `box = 864`, `primes = 278`, `nodes = 9`, `refuted = 6 (phi = 5)`, `survived = 0`. Additionally verified by **zero-symmetry-breaking brute force** over all $(1+4)(1+6)(1+10) = 385$ placements (`385/385` refuted).
  - `11`-smooth ($L = 5040$, $P = \{4,6,10,12,16,18,28\}$, box $(11,7,5,4,4)$): `box = 5600`, `primes = 1397`, `nodes = 226`, `refuted = 166 (phi = 141)`, `survived = 0`.

---

## 6. Non-Soundness Defensive Notes (No Soundness Impact)

1. **Cosmetic node counter in `fast_worker` ([L1899–L1901](erdos273_waste.c#L1899-L1901)):** The comment mentions subtracting `1` node for each re-entered task root, but `st.nodes--` is omitted, so C prints `nodes = 240` ($= 226 + 14$ tasks) for $11$-smooth Cert A where the true tree has `226` nodes. `refuted = 166`, `phi = 141`, and `survived = 0` are unaffected.
2. **Defensive return type of `ceil_div_u128` ([L1632](erdos273_waste.c#L1632)):** Returns `uint64_t` instead of `__uint128_t`. Safe with $> 14{,}600\times$ headroom for all audited parameters ($L \le 5040$, $D = L \cdot 10^{12}$), though returning `__uint128_t` would prevent silent truncation under larger future scales.
3. **Missing CLI input-validation guards in `run_refute_exact_cmd` ([L1960–L2043](erdos273_waste.c#L1960-L2043)):** No runtime assertions enforce `L <= 5040`, `nP <= 32`, distinct `P[i]`, box membership of `P[i]`, or primality of `P[i] + 1`; all hold for the audited theorem invocations.
4. **32-bit `int` index scope in `run_lcm_scan_cmd` ([L1517–L1545](erdos273_waste.c#L1517-L1545)):** Completely safe at `maxL = 10^8` (up to `maxL <= 10^9`); scaling beyond $2^{30}$ would require `int64_t`/`uint64_t`.

---

## 1-Sentence Referee Critique

Line-by-line inspection and independent exact-integer Python re-verification confirm that `lcm_scan 100000000 1` ($\operatorname{lcm}(M) > 10^8$) and `refute_exact` ($7$-smooth and $11$-smooth) are free of overflow, off-by-one, rounding-direction, and symmetry-breaking bugs, with only a cosmetic task-root node-count overcount and missing defensive CLI bounds checks.

## Not excluded:

- Covering systems with distinct moduli $M \subseteq \{p - 1 : p \ge 5 \text{ prime}\}$ whose $\operatorname{lcm}(M) > 10^8$ and whose largest prime factor is $\ge 13$ (including $13$-smooth systems with $\operatorname{lcm}(M) > 10^8$ and general non-smooth systems with $\operatorname{lcm}(M) > 10^8$).
- Formal kernel verification in Lean 4 of the `lcm_scan 10^8` theorem (the C executable and Python audit are independent empirical implementations, not kernel-checked proofs).
