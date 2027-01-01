# Erdős Problem #273: Unconditional Smooth Non-Existence Theorems and General LCM Lower Bound

## 1. Problem Statement & Prior-Art Check

**Erdős Problem #273** (Erdős–Graham, *Old and New Problems and Results in Combinatorial Number Theory*, 1980, p. 24; tracked on `erdosproblems.com/273` and formalized in `formal-conjectures`):
> Does there exist a finite distinct covering system of $\mathbb{Z}$ all of whose moduli belong to $\mathcal{M} := \{p - 1 : p \ge 5 \text{ prime}\}$?

(Selfridge constructed a covering system using divisors of $360$ when $p = 3$, i.e. modulus $2$, is allowed; restricting to $p \ge 5$ leaves the problem open.)

**Prior-art check (`search_web`):**
- Erdős #273 remains open in general.
- Recent partial work by Rafik Zeraoulia (2025–2026) established the general lower bound $\operatorname{lcm}(M) \ge 393{,}120$ via reciprocal-sum sieves.
- Prior internal benchmark recorded $\operatorname{lcm}(M) > 8 \times 10^6$ (with $8{,}316{,}000$ as a frontier candidate) and $W(P_{10}) = 13/144$ for $7$-smooth moduli.
- No published unconditional non-existence theorem for all $7$-smooth or all $11$-smooth $p - 1$ covering systems (without an upper cutoff on $\operatorname{lcm}(M)$), nor a general lower bound reaching $10^8$, appeared in our prior-art search.

---

## 2. Mathematical Methods (All Exact Integer / Rational Arithmetic, Zero Floats)

Let $\mathcal{M}_B := \{m \in \mathcal{M} : m \text{ is } B\text{-smooth}\}$. Because every prime $p \ge 5$ is odd, every $m \in \mathcal{M}$ is even ($v_2(m) \ge 1$) and satisfies $m \ge 4$.

### 2.1 Exact Monotonicity Inequality for Overlap Waste $W(P)$
For any finite subset $P \subseteq \mathcal{M}_B$, define
$$C_{\max}(P) := \max_{\{b_m : m \in P\}} \delta\!\left(\bigcup_{m \in P} (b_m + m\mathbb{Z})\right), \qquad W(P) := \sum_{m \in P} \frac{1}{m} - C_{\max}(P).$$
For **any** finite subset $M \subseteq \mathcal{M}_B$ (whether or not $P \subseteq M$) and any residues $\{a_m : m \in M\}$:
$$\delta\!\left(\bigcup_{m \in M} (a_m + m\mathbb{Z})\right) \le \delta\!\left(\bigcup_{m \in M \cap P} (a_m + m\mathbb{Z})\right) + \sum_{m \in M \setminus P} \frac{1}{m} \le C_{\max}(P) + \left(S_\infty(B) - \sum_{m \in P} \frac{1}{m}\right) = S_\infty(B) - W(P),$$
where $S_\infty(B) := \sum_{m \in \mathcal{M}_B} \frac{1}{m}$, using monotonicity of union ($\bigcup_{m \in M \cap P} \subseteq \bigcup_{m \in P}$ for arbitrary extension of residues to $P \setminus M$). Thus $S_\infty(B) - W(P) < 1$ unconditionally eliminates every $B$-smooth covering system for all $\operatorname{lcm}(M) < \infty$.

### 2.2 Parity-Weighted Residue-Density Dual (Adaptive Refutation Tree)
A strictly sharper exact inequality retains the interaction between a finite core $P \subseteq \mathcal{M}_B$ (with $L = \operatorname{lcm}(P)$, $L_h = L/2$) and all remaining infinitely many moduli $\mathcal{M}_B \setminus P$.

Fix any placement of $A = M \cap P$. Since every $m \in \mathcal{M}$ is even, $A$ splits into even progressions covering $\text{cov}_0 \subseteq \mathbb{Z}/L_h\mathbb{Z}$ (leaving $E_0$, density $u_0 = |E_0|/L$) and odd progressions covering $\text{cov}_1 \subseteq \mathbb{Z}/L_h\mathbb{Z}$ (leaving $E_1$, density $u_1 = |E_1|/L$). For every remaining modulus $m \in M \setminus P$ with $g = \gcd(m, L)$ (even, $g_h = g/2$):
- By the generalized Chinese Remainder Theorem, if $a_m$ is even,
  $$\delta\big((a_m + m\mathbb{Z}) \cap E_0\big) = \frac{g}{m} \cdot \delta\big((a_m + g\mathbb{Z}) \cap E_0\big) \le \frac{r_0(g)}{m}, \quad r_0(g) := \frac{2 g_h}{L} \max_{c \bmod g_h} \big|\{x \in E_0 : x \equiv c \pmod{g_h}\}\big|,$$
  and analogously $\le r_1(g)/m$ if $a_m$ is odd.
- For moduli in the infinite tail outside a finite box, each $m$ contributes at most $1/m$ to whichever parity it lies on.

For any nonnegative integers $(a, b)$ with $a + b > 0$, summing over all $m \in M \setminus P$ yields the necessary covering condition:
$$a u_0 + b u_1 \le \sum_{g \mid L} S_{\text{box}}(g) \max\big(a r_0(g),\, b r_1(g)\big) + T_{\text{box}} \max(a, b),$$
where $S_{\text{box}}(g) = \sum_{m \in \text{box} \setminus P,\, \gcd(m, L) = g} 1/m$ and $T_{\text{box}}$ is an exact rational upper bound on $\sum_{m \in \mathcal{M}_B \setminus \text{box}} 1/m$. Scaling by $D = L \cdot 10^{12}$ and taking exact integer ceilings $N_g = \lceil D \cdot S_{\text{box}}(g) \rceil$ and $N_{\text{tail}} = \lceil D \cdot T_{\text{box}} \rceil$ (and subtracting the exact integer $D / m$ when $m \in P$ is branched on), a node is **unconditionally refuted** whenever the strict integer inequality
$$N_{\text{tail}} \cdot L \cdot \max(a, b) + \sum_{g \mid L} N_g \cdot \max\big(2 a \, \text{mx}_0(g),\, 2 b \, \text{mx}_1(g)\big) < D \cdot (a \, |E_0| + b \, |E_1|)$$
holds (where $\text{mx}_p(g) = g_h \max_{c \bmod g_h} |\{x \in E_p : x \equiv c \pmod{g_h}\}|$). Specializing $(a, b) = (1, 1)$ gives the unweighted bound $\Phi(E) < 1$.

Exact symmetry reductions applied at each branching step $m \in P$ ($m_h = m/2$):
1. Parity-swap symmetry: the first placed modulus lies on parity $0$.
2. Translation symmetry on parity $p$: if the previously placed moduli on parity $p$ have half-modulus lcm $d_p$, translating $\mathbb{Z}/L_h\mathbb{Z}$ by multiples of $d_p$ leaves $\text{cov}_p$ invariant, so only residues $r \in \{0, \dots, \gcd(d_p, m_h) - 1\}$ need be tested.
3. Redundant-residue elimination: any residue $r$ with $\text{cov}_p \cup (r + m_h\mathbb{Z}) = \text{cov}_p$ produces the identical state as the already-explored `omit` branch.

### 2.3 Exact Geometric Tail Bounds (Even-Restricted vs. Unrestricted)
Let $p_0 = 2 < p_1 < \dots < p_r \le B$ be the primes $\le B$, and $C_{\text{odd}} := \prod_{j=1}^r \frac{p_j}{p_j - 1}$.
- **Even-restricted box** $[1, A_0 - 1] \times \prod_{j=1}^r [0, A_j - 1]$ (valid because $2 \mid m$ for all $m \in \mathcal{M}_B$):
  $$T_{\text{even}}(A_0, \dots, A_r) = C_{\text{odd}} \left( \frac{2}{2^{A_0}} + \sum_{j=1}^r \frac{1}{p_j^{A_j}} \right).$$
  For $B = 7$: $C_{\text{odd}} = \frac{3}{2}\cdot\frac{5}{4}\cdot\frac{7}{6} = \frac{35}{16}$.
  For $B = 11$: $C_{\text{odd}} = \frac{35}{16}\cdot\frac{11}{10} = \frac{77}{32}$.
- **Unrestricted 4-term bound** ($B = 7$): $T_{\text{full}}(A, B, C, D) = \frac{35}{8}\left(2^{-A} + 3^{-B} + 5^{-C} + 7^{-D}\right)$.

---

## 3. Goal 1 Results: Unconditional Infinite-Family Smooth Non-Existence Theorems

### 3.1 Exact Overlap Waste $W(P)$ Computed by `erdos273_waste.c`

| Subset $P$ | $|P|$ | $\operatorname{lcm}(P)$ | $\sum_{m \in P} 1/m$ | Exact $C_{\max}(P)$ | Exact $W(P)$ | Decimal $W(P)$ |
|---|---:|---:|---|---|---|---|
| $\{4,6,10,12,16,18\}$ | 6 | 720 | $517/720$ | $473/720$ | $11/180$ | $0.061111111$ |
| $\{4,6,10,12,16,18,28,30\}$ | 8 | 5040 | $3967/5040$ | $593/840$ | $409/5040$ | $0.081150794$ |
| $\{4,6,10,12,16,18,28,30,36,40\}$ | 10 | 5040 | $1411/1680$ | $1889/2520$ | $13/144$ | $0.090277778$ |
| $\{4,6,10,12,16,18,28,30,36,40,42,60\}$ | 12 | 5040 | $493/560$ | $139/180$ | $109/1008$ | $0.108134921$ |
| $\{4,6,10,12,16,18,22,28,30,36,40,42\}$ ($11$-smooth) | 12 | 55440 | $16801/18480$ | $2143/2772$ | $7543/55440$ | $0.136056999$ |
| $\{4,\dots,42,60,66\}$ ($11$-smooth) | 14 | 55440 | $17389/18480$ | $21919/27720$ | $8329/55440$ | $0.150234488$ |

(`W(P_6)` and `W(P_8)` are independently re-verified in exact `Fraction` arithmetic in `verify_erdos273_smooth.py`.)

### 3.2 Theorem 1 (Unconditional $7$-Smooth Non-Existence — Optimal Lean 4.37.1 Boxes)

**Theorem 1.** *No covering system of $\mathbb{Z}$ exists with distinct moduli $M \subseteq \mathcal{M}_7 = \{p - 1 : p \ge 5 \text{ prime},\ p - 1 \text{ is } 7\text{-smooth}\}$ (for any $\operatorname{lcm}(M) < \infty$).*

We provide **two** exact, zero-float proof architectures for pure `import Init` Lean 4.37.1 certification:

#### Architecture 1A: 6-Leaf Parity Certificate Modulo $L = 60$ (Recommended for Lean 4.37.1)
Using $P = \{4, 6, 10\}$ ($L = 60$, $L_h = 30$ fits in a single 32-bit word) and box $(10, 6, 4, 4)$ ($864$ even box points, $278$ primes $n + 1$, $S_{\text{box}} = 1.063833\dots$, $T_{\text{even}} = 0.011684\dots$), because $4/2 = 2$, $6/2 = 3$, $10/2 = 5$ are pairwise coprime, CRT eliminates **all** residue branching. There are **only 6 cases total**:

| Leaf (Parity Pattern of $\{4, 6, 10\}$) | Integer Weights $(a, b)$ | Exact $\text{LHS}/\text{RHS}$ | Status |
|---|---|---|---|
| `4:omit` | $(1, 1)$ | $0.825517 < 1$ | Refuted |
| `4:p0:0, 6:omit` | $(1, 1)$ | $0.878467 < 1$ | Refuted |
| `4:p0:0, 6:p0:0` | $(1, 1)$ | $0.988275 < 1$ | Refuted |
| `4:p0:0, 6:p1:0, 10:omit` | $(1, 1)$ | $0.946361 < 1$ | Refuted |
| `4:p0:0, 6:p1:0, 10:p0:0` | $(1, 1)$ | $0.990295 < 1$ | Refuted |
| `4:p0:0, 6:p1:0, 10:p1:0` | $(24, 30) \equiv (4, 5)$ | $0.997667 < 1$ | Refuted |

This avoids computing $W(P_{10})$ over $L = 5040$ in Lean entirely: Lean checks only $864$ box entries and $6$ integer inequalities modulo $60$.

#### Architecture 1B: Direct $S_{\text{box}} + T - W(P) < 1$ Boxes (Verified Exact in `verify_erdos273_smooth.py`)

| Method | Box $(A,B,C,D)$ | Even Box Points | Primes $n+1$ | $S_{\text{box}}$ | Tail $T$ | Upper Bound $S_{\text{box}} + T - W(P)$ | Margin $< 1$ |
|---|---|---:|---:|---:|---:|---:|---:|
| $W(P_{12}) = 109/1008$, even tail | $(8, 5, 3, 3)$ | 315 | 122 | $1.046992$ | $0.049969$ | $0.988826$ | $0.011173$ |
| $W(P_{10}) = 13/144$, even tail | $(8, 5, 4, 3)$ | 420 | 154 | $1.054059$ | $0.035969$ | $0.999751$ | $0.000248$ |
| $W(P_{10}) = 13/144$, even tail | $(8, 5, 4, 4)$ | 560 | 191 | $1.055269$ | $0.030502$ | $0.995494$ | $0.004505$ |
| $W(P_{10}) = 13/144$, full $35/8$ tail | $(9, 6, 4, 4)$ | 768 | 251 | $1.063439$ | $0.023368$ | $0.996530$ | $0.003469$ |
| $W(P_{10}) = 13/144$, full $35/8$ tail | $(10, 6, 4, 4)$ | 864 | 278 | $1.063833$ | $0.019095$ | $0.992651$ | $0.007348$ |
| $W(P_8) = 409/5040$, even tail | $(9, 6, 4, 4)$ | 768 | 251 | $1.063439$ | $0.015956$ | $0.998245$ | $0.001754$ |

### 3.3 Theorem 2 (Unconditional $11$-Smooth Non-Existence — All $L < \infty$)

**Theorem 2.** *No covering system of $\mathbb{Z}$ exists with distinct moduli $M \subseteq \mathcal{M}_{11} = \{p - 1 : p \ge 5 \text{ prime},\ p - 1 \text{ is } 11\text{-smooth}\}$ (for any $\operatorname{lcm}(M) < \infty$).*

Plain overlap waste $W(P_k)$ on $11$-smooth moduli reaches $8329/55440 \approx 0.150234$ at $k = 14$ (still below $S_\infty(11) - 1 \approx 0.1729$). By contrast, our parity-weighted residue-density refutation tree eliminates **all** $11$-smooth covering systems unconditionally using only $7$–$8$ branching moduli, verified independently in **both** `erdos273_waste.c` (`refute_exact`, zero floats) and pure stdlib `verify_erdos273_smooth.py` (exact `int`/`Fraction`, zero floats):

| Certificate | $L = \operatorname{lcm}(P)$ | Branching Moduli $P$ | Box $(A,B,C,D,E)$ | Box Points / Primes | $S_{\text{box}} + T_{\text{even}}$ | Tree Nodes | Refuted Leaves ($\Phi$) | Survivors |
|---|---:|---|---|---:|---:|---:|---:|---:|
| **Cert A (smallest tree)** | $5040$ | $\{4,6,10,12,16,18,28\}$ | $(11,7,5,4,4)$ | $5{,}600 / 1{,}397$ | $1.177368$ | $226$ | $166$ ($141$) | **$0$** |
| **Cert B (smallest $L$)** | $720$ | $\{4,6,10,12,16,18,30,36\}$ | $(12,8,5,5,4)$ | $8{,}800 / 1{,}983$ | $1.174978$ | $431$ | $359$ ($336$) | **$0$** |

Cert A ($166$ leaves, $5{,}600$ box points) and Cert B ($359$ leaves, $L = 720$, $L_h = 360$) are both compact enough for direct Lean 4.37.1 certification.

### 3.4 Status on $13$-Smooth ($S_\infty(13) \approx 1.24683$)
- Probing greedy placements on $L = 5040$ shows $\Phi(E)$ drops below $1$ at $k = 12$ divisors of $5040$ ($\Phi = 0.99867$), reaching $\Phi = 0.98687$ (ratio $0.93837$) at $k = 14$ ($\{4,\dots,72\}$) and $\Phi = 0.97037$ (ratio $0.83333$) over all $25$ divisors of $5040$.
- Exact zero-float depth-$11$ search on $P = \{4,6,10,12,16,18,28,30,36,40,42\}$ (`box=(15,9,6,5,5,4)`, $75{,}600$ points) refutes $322{,}367$ leaves across $387{,}544$ nodes, leaving $37{,}888$ surviving branches. Closing $13$-smooth remains open for depth $12$–$14$ search paired with a multi-coset ($D = 24$ or $D = 60$) rational LP dual certificate.

---

## 4. Goal 2 Results: General $\operatorname{lcm}(M)$ Lower Bound Pushed to $10^8$

**Theorem 3.** *If a covering system of $\mathbb{Z}$ exists with distinct moduli $M \subseteq \{p - 1 : p \ge 5 \text{ prime}\}$, then $\operatorname{lcm}(M) > 100{,}000{,}000$ ($10^8$).*

**Exact zero-float verification pipeline (`./erdos273_waste lcm_scan 100000000 1`, 3 threads, 33s):**
1. **Rounded-UP fixed-point integer sieve** (scale $K = 2^{50}$; each even $d \in [4, 10^8]$ with $d+1$ prime adds $\lfloor K/d \rfloor + 1 > K/d$ to all multiples of $d$): any even $L \le 10^8$ with $S_{\text{fp}}[L/2] < K$ provably satisfies $S(L) < 1$. This flags exactly **$10{,}136$** even integers $L \in [1, 10^8]$ ($2{,}042$ in $[1, 2\times 10^7]$, $3{,}070$ in $(2\times 10^7, 5\times 10^7]$, and $5{,}024$ in $(5\times 10^7, 10^8]$).
2. **Exact integer divisor sum:** all $10{,}136$ flagged candidates satisfy $\sum_{d \mid L,\, d \ge 4 \text{ even},\, d+1 \text{ prime}} (L/d) \ge L$.
3. **Exact `__uint128_t` adaptive parity-dual refutation** on $P_L = \{4,6,10,12,16,18,28,30,36,40,42,60,70,72\} \cap \operatorname{div}(L)$ (with zero tail, exact numerator $N_g = \sum L/d$):
   - **Refuted:** $10{,}136 / 10{,}136$ (**$0$ survivors**).
   - **Total tree nodes across all $10{,}136$ candidates:** $92{,}900$ (mean $9.17$ nodes per candidate).
   - **Independent pure-Python exact `Fraction` cross-checks** in `verify_erdos273_smooth.py` confirm exact refutation of the hardest frontier candidates:
     - $L = 8{,}316{,}000$ ($S(L) = 1.116708$, $36$ nodes, $0$ survivors)
     - $L = 8{,}648{,}640$ ($S(L) = 1.157547$, $77$ nodes, $0$ survivors)
     - $L = 14{,}414{,}400$ (max $S(L) = 1.162951$ on $[1, 2\times 10^7]$, $101$ nodes, $0$ survivors)
     - $L = 43{,}243{,}200$ (max $S(L) = 1.187188$ on $[1, 5\times 10^7]$, $332$ nodes, $0$ survivors)
     - $L = 86{,}486{,}400$ ($S(L) = 1.191846$, $429$ nodes, $0$ survivors)
     - $L = 93{,}693{,}600$ ($S(L) = 1.155384$, $85$ nodes, $0$ survivors)

This improves the prior $\operatorname{lcm}(M) > 8 \times 10^6$ bound by $12.5\times$ and Zeraoulia's $393{,}120$ bound by $254\times$.

---

## 5. Artifacts & Reproduction Commands

- [erdos273_waste.c](erdos273_waste.c) — compiled via `/usr/bin/clang -O3 -pthread -lm -o erdos273_waste erdos273_waste.c` (strictly capped at 3 threads):
  - `./erdos273_waste waste 4 6 10 12 16 18 28 30 36 40`
  - `./erdos273_waste refute_exact 7 4 6 10`
  - `./erdos273_waste refute_exact 11 4 6 10 12 16 18 28`
  - `./erdos273_waste lcm_scan 100000000 1`
- [verify_erdos273_smooth.py](verify_erdos273_smooth.py) — pure stdlib exact `int`/`Fraction` verifier (zero floats):
  - `python3 -B verify_erdos273_smooth.py`

---

## 1-Sentence Referee Critique

The unconditional $7$-smooth (6 leaves, $L=60$) and $11$-smooth ($166$ leaves, $L=5040$) non-existence proofs and the exact-integer $\operatorname{lcm}(M) > 10^8$ scan are arithmetically airtight, though the $10^8$ scan relies on a C implementation rather than a kernel-checked formal proof and $13$-smooth remains unclosed.

## Not excluded:

- Covering systems with distinct moduli $M \subseteq \{p - 1 : p \ge 5 \text{ prime}\}$ whose $\operatorname{lcm}(M) > 10^8$ and whose largest prime factor is $\ge 13$ (including $13$-smooth systems with $\operatorname{lcm}(M) > 10^8$, and general non-smooth systems with $\operatorname{lcm}(M) > 10^8$).
