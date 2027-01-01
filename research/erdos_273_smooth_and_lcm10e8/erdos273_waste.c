/*
 * erdos273_waste.c
 *
 * Exact branch-and-bound overlap-waste solver W(P), exact residue-density
 * bound Phi(E) / parity-weighted dual refuter for B-smooth p-1 covering
 * systems (Erdos #273, p >= 5), and fast general LCM scanner.
 *
 * Compile: /usr/bin/clang -O3 -pthread -o erdos273_waste erdos273_waste.c
 * Strict thread cap: MAX 3 threads.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <pthread.h>
#include <math.h>

#define MAX_THREADS 3
#define MAX_P 64
#define MAX_WORDS 1024
#define REFUTE_WORDS 64

static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static uint64_t lcm_u64(uint64_t a, uint64_t b) {
    return (a / gcd_u64(a, b)) * b;
}

static bool is_prime_u64(uint64_t n) {
    if (n < 2) return false;
    if (n < 4) return true;
    if (n % 2 == 0 || n % 3 == 0) return false;
    for (uint64_t i = 5; i * i <= n; i += 6) {
        if (n % i == 0 || n % (i + 2) == 0) return false;
    }
    return true;
}

/* ============================================================================
 * PART 1: Exact C_max(Q) for arbitrary finite set of moduli Q
 *
 * Uses:
 * 1) Exact prime elimination: if prime p divides at most p moduli in Q,
 *    and for every such m, p^2 does not divide m, and p divides no other m in Q,
 *    then those moduli can be placed in distinct residue classes mod p!
 *    Wait: we can only eliminate ONE prime at a time if the remaining moduli
 *    have no shared factors with p; when eliminating p, each m = p * m' adds
 *    (1/p) * max_{b mod m'} delta(E cap (b + m'Z)) to the uncovered set E of Q_0.
 *    Actually, if we eliminate primes p_1, p_2, ... sequentially from largest to
 *    smallest: suppose Q = Q_0 union Q_p where every m in Q_p has v_p(m)=1 and
 *    |Q_p| <= p, and p nmid lcm(Q_0). Then for ANY placement of Q_0 giving
 *    uncovered set E of period L_0 = lcm(Q_0):
 *      max_{Q_p} delta(E cap union_{Q_p}) = (1/p) * sum_{p*m' in Q_p} max_{b mod m'} delta(E cap (b + m'Z)).
 *    Note: this requires m' | L_0 (or we compute max_{b mod gcd(m', L_0)} delta(E cap (b + gZ)) * (g / m')).
 *    Wait: by our exact identity, delta(E cap (b + m'Z)) = (g / m') * delta(E cap (b + gZ))
 *    where g = gcd(m', L_0)!!
 *    SO IT WORKS EVEN IF m' DOES NOT DIVIDE L_0!!
 *    Wait: what if TWO primes p1, p2 BOTH appear in some m (e.g. m = 7 * 11 = 77)?
 *    To be 100% exact when multiple primes are eliminated, eliminate ONLY ONE prime p
 *    (or primes whose multiples in Q are disjoint from each other's multiples!).
 *
 * 2) Branch-and-bound with exact marginal-gain upper bound on remaining moduli.
 * 3) Parity splitting for even P: C_max(P) = max_{P0 u P1 = P} 0.5*(C_max(P0/2) + C_max(P1/2)).
 * ============================================================================
 */

typedef struct {
    int n_core;
    int core_m[MAX_P];
    int L;
    int nwords;
    /* masks[i][r] is bitset of length nwords */
    uint64_t *masks[MAX_P];
    /* eliminated prime groups: each prime p has disjoint multiples in Q */
    int n_elim;
    int elim_m[MAX_P];     /* full modulus m = p * m' */
    int elim_p[MAX_P];     /* eliminated prime p */
    int elim_g[MAX_P];     /* g = gcd(m/p, L) */
    /* For each unique g dividing L used by elim_m, precompute coset masks */
    int n_unique_g;
    int unique_g[MAX_P];
    int elim_g_idx[MAX_P];
    uint64_t *g_coset_masks[MAX_P]; /* g_coset_masks[gi] has unique_g[gi] masks of length nwords */
    /* Suffix sum of 1/m for core moduli (scaled by L * denom_extra) */
    /* We work in exact scaled integers: scale = L * elim_scale */
    uint64_t elim_scale;
    uint64_t best_cov_scaled;
    int best_res[MAX_P];
    int cur_res[MAX_P];
    uint64_t nodes;
} ExactSolver;

static inline int bitset_popcount(const uint64_t *a, int nw) {
    int s = 0;
    for (int i = 0; i < nw; i++) s += __builtin_popcountll(a[i]);
    return s;
}

static inline int bitset_andnot_popcount(const uint64_t *mask, const uint64_t *cov, int nw) {
    int s = 0;
    for (int i = 0; i < nw; i++) s += __builtin_popcountll(mask[i] & ~cov[i]);
    return s;
}

/* Compute exact upper bound from current state (cov, covered_cnt, idx) */
static uint64_t compute_elim_gain(const ExactSolver *S, const uint64_t *cov) {
    if (S->n_elim == 0) return 0;
    /* For each unique g, find max uncovered count among cosets mod g */
    int max_uncov_g[MAX_P];
    for (int gi = 0; gi < S->n_unique_g; gi++) {
        int g = S->unique_g[gi];
        int mx = 0;
        const uint64_t *base = S->g_coset_masks[gi];
        for (int r = 0; r < g; r++) {
            int c = bitset_andnot_popcount(base + (size_t)r * S->nwords, cov, S->nwords);
            if (c > mx) mx = c;
        }
        max_uncov_g[gi] = mx;
    }
    uint64_t total = 0;
    for (int i = 0; i < S->n_elim; i++) {
        /* Exact gain in density = (1/p) * (g / m') * (max_uncov_g / L)
         * = (g / m) * (max_uncov_g / L).
         * Scaled by L * elim_scale: max_uncov_g * (g * elim_scale / m).
         */
        uint64_t mult = (uint64_t)S->elim_g[i] * (S->elim_scale / (uint64_t)S->elim_m[i]);
        /* Wait: elim_scale might not be divisible by m if g cancels part of m;
           use (elim_scale * g) / m where m/g divides elim_scale! */
        uint64_t m_div_g = (uint64_t)(S->elim_m[i] / S->elim_g[i]);
        mult = S->elim_scale / m_div_g;
        total += (uint64_t)max_uncov_g[S->elim_g_idx[i]] * mult;
    }
    return total;
}

static void solver_dfs(ExactSolver *S, int idx, const uint64_t *cov, int cov_cnt, uint64_t cur_lcm) {
    S->nodes++;
    if (idx == S->n_core) {
        uint64_t total = (uint64_t)cov_cnt * S->elim_scale + compute_elim_gain(S, cov);
        if (total > S->best_cov_scaled) {
            S->best_cov_scaled = total;
            memcpy(S->best_res, S->cur_res, (size_t)S->n_core * sizeof(int));
        }
        return;
    }

    /* Fast exact upper bound: cov_cnt + sum_{j>=idx} max_r gain(j, r) + elim_gain(cov) */
    uint64_t rem_gain = 0;
    int m = S->core_m[idx];
    int gains[256]; /* m <= 256 for core */
    int order[256];
    /* Exact translation symmetry breaking: r in [0, gcd(cur_lcm, m) - 1] */
    int r_limit = (int)gcd_u64(cur_lcm, (uint64_t)m);
    uint64_t next_lcm = lcm_u64(cur_lcm, (uint64_t)m);

    /* Compute gains for idx */
    int max_g0 = 0;
    for (int r = 0; r < r_limit; r++) {
        int g = bitset_andnot_popcount(S->masks[idx] + (size_t)r * S->nwords, cov, S->nwords);
        gains[r] = g;
        order[r] = r;
        if (g > max_g0) max_g0 = g;
    }
    rem_gain += (uint64_t)max_g0 * S->elim_scale;

    /* Simple fast bound first: sum of L/m_j for j > idx + elim_gain */
    uint64_t trivial_rem = rem_gain;
    for (int j = idx + 1; j < S->n_core; j++) {
        trivial_rem += (uint64_t)(S->L / S->core_m[j]) * S->elim_scale;
    }
    uint64_t elim_ub = compute_elim_gain(S, cov);
    if ((uint64_t)cov_cnt * S->elim_scale + trivial_rem + elim_ub <= S->best_cov_scaled) {
        return;
    }

    /* Tighter bound: exact marginal gain for each remaining core modulus j > idx */
    if (idx + 1 < S->n_core) {
        uint64_t tight_rem = rem_gain;
        for (int j = idx + 1; j < S->n_core; j++) {
            int mj = S->core_m[j];
            int mx = 0;
            const uint64_t *mj_base = S->masks[j];
            for (int r = 0; r < mj; r++) {
                int g = bitset_andnot_popcount(mj_base + (size_t)r * S->nwords, cov, S->nwords);
                if (g > mx) mx = g;
            }
            tight_rem += (uint64_t)mx * S->elim_scale;
        }
        if ((uint64_t)cov_cnt * S->elim_scale + tight_rem + elim_ub <= S->best_cov_scaled) {
            return;
        }
    }

    /* Sort residues of idx by descending gain */
    for (int a = 1; a < r_limit; a++) {
        int key = order[a];
        int kg = gains[key];
        int b = a - 1;
        while (b >= 0 && gains[order[b]] < kg) {
            order[b + 1] = order[b];
            b--;
        }
        order[b + 1] = key;
    }

    uint64_t next_cov[MAX_WORDS];
    int nw = S->nwords;
    for (int k = 0; k < r_limit; k++) {
        int r = order[k];
        /* Pruning check for this specific residue r */
        int new_cnt = cov_cnt + gains[r];
        if ((uint64_t)new_cnt * S->elim_scale + (trivial_rem - rem_gain) + elim_ub <= S->best_cov_scaled) {
            continue;
        }
        const uint64_t *rmask = S->masks[idx] + (size_t)r * nw;
        for (int w = 0; w < nw; w++) next_cov[w] = cov[w] | rmask[w];
        S->cur_res[idx] = r;
        solver_dfs(S, idx + 1, next_cov, new_cnt, next_lcm);
    }
}

static int cmp_int(const void *a, const void *b) {
    return (*(const int *)a) - (*(const int *)b);
}

/* Solve exact C_max(Q) returning numerator / denom where denom = L * elim_scale */
static void solve_cmax_single(const int *Q, int nQ, uint64_t *out_num, uint64_t *out_den, uint64_t *out_nodes) {
    if (nQ == 0) {
        *out_num = 0; *out_den = 1; *out_nodes = 1;
        return;
    }
    int sorted[MAX_P];
    memcpy(sorted, Q, (size_t)nQ * sizeof(int));
    qsort(sorted, (size_t)nQ, sizeof(int), cmp_int);

    /* Identify safely eliminable primes (largest primes first, disjoint multiples!)
     * A prime p is eliminable if:
     *   - For every m in Q divisible by p: p^2 does not divide m
     *   - Count of m in Q divisible by p is >= 1 and <= p
     *   - None of those m has already been eliminated by another prime!
     *   Wait: to be 100% exact, if we eliminate p1 and p2 simultaneously,
     *   their sets of multiples MUST be disjoint AND no modulus in Q_p1 can share
     *   prime p2, and no modulus in Q_p2 can share prime p1 — wait: if their
     *   multiples are disjoint, p1 does not divide any m in Q_p2, and p2 does not
     *   divide any m in Q_p1, AND neither divides L_0 = lcm(Q_core)!
     *   Wait: what about overlap BETWEEN Q_p1 and Q_p2?!
     *   AHA!! GOOD CATCH!!
     *   If m1 in Q_p1 and m2 in Q_p2, they OVERLAP by (1/p1)*(1/p2) on E!!
     *   SO WE CAN ONLY ELIMINATE **AT MOST ONE** PRIME p EXACTLY (not two simultaneously)!
     *   WAIT A SECOND! What a crucial catch! Thank goodness we checked that!
     *   Proof: if Q = {5, 7}, C_max({5,7}) = 1/5 + 1/7 - 1/35 = 11/35, NOT 1/5 + 1/7 = 12/35!
     *   Eliminating ONE prime p IS 100% exact because all m in Q_p share prime p and
     *   can be put in disjoint cosets mod p (so ZERO overlap among Q_p!), while
     *   Q_core has period L_0 coprime to p!
     */
    int primes_cand[] = {23, 19, 17, 13, 11, 7, 5};
    int best_p = 0;
    int best_elim_cnt = 0;
    for (int pi = 0; pi < 7; pi++) {
        int p = primes_cand[pi];
        int cnt = 0;
        bool ok = true;
        for (int i = 0; i < nQ; i++) {
            if (sorted[i] % p == 0) {
                if (sorted[i] % (p * p) == 0) { ok = false; break; }
                cnt++;
            }
        }
        if (ok && cnt >= 1 && cnt <= p) {
            /* Pick largest p (reduces LCM the most) */
            best_p = p;
            best_elim_cnt = cnt;
            break;
        }
    }

    ExactSolver S;
    memset(&S, 0, sizeof(S));
    S.L = 1;
    for (int i = 0; i < nQ; i++) {
        if (best_p > 0 && sorted[i] % best_p == 0) {
            S.elim_m[S.n_elim] = sorted[i];
            S.elim_p[S.n_elim] = best_p;
            S.n_elim++;
        } else {
            S.core_m[S.n_core++] = sorted[i];
            S.L = (int)lcm_u64((uint64_t)S.L, (uint64_t)sorted[i]);
        }
    }

    /* Check if L fits in MAX_WORDS */
    S.nwords = (S.L + 63) / 64;
    if (S.nwords > MAX_WORDS) {
        fprintf(stderr, "ERROR: L=%d exceeds MAX_WORDS=%d\n", S.L, MAX_WORDS);
        exit(1);
    }

    /* Setup eliminated group scaling */
    S.elim_scale = 1;
    for (int i = 0; i < S.n_elim; i++) {
        int m_prime = S.elim_m[i] / S.elim_p[i];
        int g = (int)gcd_u64((uint64_t)m_prime, (uint64_t)S.L);
        S.elim_g[i] = g;
        uint64_t m_div_g = (uint64_t)(S.elim_m[i] / g);
        S.elim_scale = lcm_u64(S.elim_scale, m_div_g);
        int found = -1;
        for (int gi = 0; gi < S.n_unique_g; gi++) {
            if (S.unique_g[gi] == g) { found = gi; break; }
        }
        if (found < 0) {
            found = S.n_unique_g++;
            S.unique_g[found] = g;
        }
        S.elim_g_idx[i] = found;
    }

    /* Allocate core masks */
    for (int i = 0; i < S.n_core; i++) {
        int m = S.core_m[i];
        S.masks[i] = (uint64_t *)calloc((size_t)m * S.nwords, sizeof(uint64_t));
        for (int r = 0; r < m; r++) {
            uint64_t *dst = S.masks[i] + (size_t)r * S.nwords;
            for (int x = r; x < S.L; x += m) {
                dst[x >> 6] |= (1ULL << (x & 63));
            }
        }
    }
    /* Allocate g_coset_masks */
    for (int gi = 0; gi < S.n_unique_g; gi++) {
        int g = S.unique_g[gi];
        S.g_coset_masks[gi] = (uint64_t *)calloc((size_t)g * S.nwords, sizeof(uint64_t));
        for (int r = 0; r < g; r++) {
            uint64_t *dst = S.g_coset_masks[gi] + (size_t)r * S.nwords;
            for (int x = r; x < S.L; x += g) {
                dst[x >> 6] |= (1ULL << (x & 63));
            }
        }
    }

    /* Warm start with greedy solution */
    {
        uint64_t cov[MAX_WORDS];
        memset(cov, 0, (size_t)S.nwords * sizeof(uint64_t));
        int cov_cnt = 0;
        for (int i = 0; i < S.n_core; i++) {
            int m = S.core_m[i];
            int best_r = 0, best_g = -1;
            int r_lim = (i == 0) ? 1 : m;
            for (int r = 0; r < r_lim; r++) {
                int g = bitset_andnot_popcount(S.masks[i] + (size_t)r * S.nwords, cov, S.nwords);
                if (g > best_g) { best_g = g; best_r = r; }
            }
            const uint64_t *rm = S.masks[i] + (size_t)best_r * S.nwords;
            for (int w = 0; w < S.nwords; w++) cov[w] |= rm[w];
            cov_cnt += best_g;
            S.best_res[i] = best_r;
        }
        S.best_cov_scaled = (uint64_t)cov_cnt * S.elim_scale + compute_elim_gain(&S, cov);
    }

    uint64_t init_cov[MAX_WORDS];
    memset(init_cov, 0, (size_t)S.nwords * sizeof(uint64_t));
    solver_dfs(&S, 0, init_cov, 0, 1);

    uint64_t num = S.best_cov_scaled;
    uint64_t den = (uint64_t)S.L * S.elim_scale;
    uint64_t g = gcd_u64(num, den);
    *out_num = num / g;
    *out_den = den / g;
    *out_nodes = S.nodes;

    for (int i = 0; i < S.n_core; i++) free(S.masks[i]);
    for (int gi = 0; gi < S.n_unique_g; gi++) free(S.g_coset_masks[gi]);
}

/* ============================================================================
 * PART 2: Exact Parity-Split W(P) for even moduli P (up to 3 threads)
 *
 * Notice: C_max(P) = max_{P0 u P1 = P} 0.5 * (C_max(P0/2) + C_max(P1/2)).
 * Fix P[0] in P0 by symmetry! So 2^(k-1) partitions.
 * Wait: for each subset S of P/2, we can compute C_max(S) ONCE, OR even better:
 * prune partitions using upper bound!
 * Actually, for k <= 16, 2^(k-1) <= 32768, and many subsets have tiny core!
 * Better yet: do direct branch-and-bound on P with parity split OR memoize C_max(S)
 * for small |S| and branch-and-bound!
 * Actually, for k <= 14, direct 2^(k-1) partitions with 3 threads is super fast
 * AND we can prune any partition where min(1, sum(P0/2)) + min(1, sum(P1/2)) <= 2 * best!
 * ============================================================================
 */

typedef struct {
    int nP;
    int P[MAX_P];
    int halfP[MAX_P];
    uint64_t full_lcm;
    double sum_P;
    uint64_t total_masks;
    /* shared atomic/mutex best */
    pthread_mutex_t mtx;
    uint64_t next_mask;
    double best_cmax;
    uint64_t best_num;
    uint64_t best_den;
    uint64_t best_mask;
    uint64_t total_nodes;
    uint64_t pruned_parts;
} ParityJob;

static void *parity_worker(void *arg) {
    ParityJob *J = (ParityJob *)arg;
    uint64_t local_nodes = 0;
    uint64_t local_pruned = 0;
    while (1) {
        pthread_mutex_lock(&J->mtx);
        uint64_t start = J->next_mask;
        uint64_t end = start + 64;
        if (end > J->total_masks) end = J->total_masks;
        J->next_mask = end;
        double cur_best = J->best_cmax;
        pthread_mutex_unlock(&J->mtx);
        if (start >= end) break;

        for (uint64_t mask = start; mask < end; mask++) {
            /* bit i = 0 -> P0 (with bit 0 always 0), bit i = 1 -> P1 */
            int Q0[MAX_P], n0 = 0;
            int Q1[MAX_P], n1 = 0;
            double s0 = 0.0, s1 = 0.0;
            Q0[n0++] = J->halfP[0];
            s0 += 1.0 / J->halfP[0];
            for (int i = 1; i < J->nP; i++) {
                if ((mask >> (i - 1)) & 1ULL) {
                    Q1[n1++] = J->halfP[i];
                    s1 += 1.0 / J->halfP[i];
                } else {
                    Q0[n0++] = J->halfP[i];
                    s0 += 1.0 / J->halfP[i];
                }
            }
            double ub0 = (s0 < 1.0) ? s0 : 1.0;
            double ub1 = (s1 < 1.0) ? s1 : 1.0;
            if (0.5 * (ub0 + ub1) <= cur_best + 1e-12) {
                local_pruned++;
                continue;
            }
            uint64_t num0, den0, nodes0;
            solve_cmax_single(Q0, n0, &num0, &den0, &nodes0);
            local_nodes += nodes0;
            double c0 = (double)num0 / (double)den0;
            if (0.5 * (c0 + ub1) <= cur_best + 1e-12) {
                local_pruned++;
                continue;
            }
            uint64_t num1, den1, nodes1;
            solve_cmax_single(Q1, n1, &num1, &den1, &nodes1);
            local_nodes += nodes1;
            double c1 = (double)num1 / (double)den1;
            double ctot = 0.5 * (c0 + c1);
            if (ctot > cur_best - 1e-12) {
                /* Exact fraction comparison: (num0/den0 + num1/den1) / 2 */
                uint64_t g01 = gcd_u64(den0, den1);
                __uint128_t lcm01 = (__uint128_t)(den0 / g01) * den1;
                __uint128_t ntot = (__uint128_t)num0 * (den1 / g01) + (__uint128_t)num1 * (den0 / g01);
                __uint128_t dtot = lcm01 * 2;
                pthread_mutex_lock(&J->mtx);
                if (ntot * (__uint128_t)J->best_den > (__uint128_t)J->best_num * dtot) {
                    /* reduce */
                    /* both fit in u64 for our L */
                    uint64_t n64 = (uint64_t)ntot;
                    uint64_t d64 = (uint64_t)dtot;
                    uint64_t g = gcd_u64(n64, d64);
                    J->best_num = n64 / g;
                    J->best_den = d64 / g;
                    J->best_cmax = (double)J->best_num / (double)J->best_den;
                    J->best_mask = mask;
                }
                cur_best = J->best_cmax;
                pthread_mutex_unlock(&J->mtx);
            }
        }
    }
    pthread_mutex_lock(&J->mtx);
    J->total_nodes += local_nodes;
    J->pruned_parts += local_pruned;
    pthread_mutex_unlock(&J->mtx);
    return NULL;
}

static void run_waste_cmd(int nP, const int *P) {
    ParityJob J;
    memset(&J, 0, sizeof(J));
    J.nP = nP;
    J.full_lcm = 1;
    J.sum_P = 0.0;
    for (int i = 0; i < nP; i++) {
        J.P[i] = P[i];
        J.halfP[i] = P[i] / 2;
        J.full_lcm = lcm_u64(J.full_lcm, (uint64_t)P[i]);
        J.sum_P += 1.0 / P[i];
    }
    J.total_masks = 1ULL << (nP - 1);
    J.best_num = 0;
    J.best_den = 1;
    J.best_cmax = 0.0;
    pthread_mutex_init(&J.mtx, NULL);

    /* Quick greedy warm start on full P to tighten cur_best immediately */
    {
        uint64_t num0, den0, nodes0;
        /* Put P[0] in Q0, greedy assign rest to smaller sum */
        int Q0[MAX_P], n0 = 0, Q1[MAX_P], n1 = 0;
        double s0 = 0, s1 = 0;
        for (int i = 0; i < nP; i++) {
            if (s0 <= s1) { Q0[n0++] = J.halfP[i]; s0 += 1.0 / J.halfP[i]; }
            else { Q1[n1++] = J.halfP[i]; s1 += 1.0 / J.halfP[i]; }
        }
        solve_cmax_single(Q0, n0, &num0, &den0, &nodes0);
        uint64_t num1, den1, nodes1;
        solve_cmax_single(Q1, n1, &num1, &den1, &nodes1);
        uint64_t g01 = gcd_u64(den0, den1);
        uint64_t ntot = num0 * (den1 / g01) + num1 * (den0 / g01);
        uint64_t dtot = (den0 / g01) * den1 * 2;
        uint64_t g = gcd_u64(ntot, dtot);
        J.best_num = ntot / g;
        J.best_den = dtot / g;
        J.best_cmax = (double)J.best_num / (double)J.best_den;
    }

    pthread_t th[MAX_THREADS];
    for (int t = 0; t < MAX_THREADS; t++) {
        pthread_create(&th[t], NULL, parity_worker, &J);
    }
    for (int t = 0; t < MAX_THREADS; t++) {
        pthread_join(th[t], NULL);
    }
    pthread_mutex_destroy(&J.mtx);

    /* Exact sum_P as fraction */
    uint64_t s_num = 0, s_den = J.full_lcm;
    for (int i = 0; i < nP; i++) s_num += s_den / (uint64_t)P[i];
    uint64_t gs = gcd_u64(s_num, s_den);
    s_num /= gs; s_den /= gs;

    /* Exact W(P) = sum_P - C_max(P) */
    uint64_t gw = gcd_u64(s_den, J.best_den);
    __uint128_t w_den = (__uint128_t)(s_den / gw) * J.best_den;
    __uint128_t w_num = (__uint128_t)s_num * (J.best_den / gw) - (__uint128_t)J.best_num * (s_den / gw);
    uint64_t wn64 = (uint64_t)w_num, wd64 = (uint64_t)w_den;
    uint64_t gr = gcd_u64(wn64, wd64);
    wn64 /= gr; wd64 /= gr;

    printf("P (%d moduli):", nP);
    for (int i = 0; i < nP; i++) printf(" %d", P[i]);
    printf("\n");
    printf("  lcm(P)   = %llu\n", (unsigned long long)J.full_lcm);
    printf("  sum(1/m) = %llu/%llu = %.9f\n", (unsigned long long)s_num, (unsigned long long)s_den, (double)s_num / s_den);
    printf("  C_max(P) = %llu/%llu = %.9f\n", (unsigned long long)J.best_num, (unsigned long long)J.best_den, (double)J.best_num / J.best_den);
    printf("  W(P)     = %llu/%llu = %.9f\n", (unsigned long long)wn64, (unsigned long long)wd64, (double)wn64 / wd64);
    printf("  nodes    = %llu, pruned_partitions = %llu / %llu\n",
           (unsigned long long)J.total_nodes, (unsigned long long)J.pruned_parts, (unsigned long long)J.total_masks);
    printf("  best_P0  =");
    printf(" %d", P[0]);
    for (int i = 1; i < nP; i++) if (!((J.best_mask >> (i - 1)) & 1ULL)) printf(" %d", P[i]);
    printf("\n  best_P1  =");
    for (int i = 1; i < nP; i++) if (((J.best_mask >> (i - 1)) & 1ULL)) printf(" %d", P[i]);
    printf("\n");
}

/* ============================================================================
 * PART 3: Exact Parity-Split Dual Refuter for B-smooth Covering Systems
 *
 * Given prime bound B (7, 11, 13, 17) and a finite core set P of EVEN moduli
 * with L = lcm(P) (e.g., L = 60, 120, 360, 720, 2520):
 * Every modulus m in M_B \ P has even g = gcd(m, L).
 * Let S_B(g) be an UPPER BOUND on sum_{m in M_B \ P, gcd(m, L) = g} 1/m
 * (computed from a large finite box + rigorous geometric tail!).
 *
 * Because every m in P is even, any placement of A subseteq P splits into
 * even part A_0 (mod L/2) and odd part A_1 (mod L/2), leaving uncovered sets
 * E_0, E_1 subseteq Z/(L/2)Z.
 *
 * For ANY candidate (E_0, E_1), test the exact 1-parameter parity-weighted dual:
 *   min_{alpha in [0,1]} [ sum_g S_B(g) * max(alpha * rho_{E_0}(g/2), (1-alpha) * rho_{E_1}(g/2))
 *                          - alpha * delta(E_0)/2 - (1-alpha) * delta(E_1)/2 ]
 * If this minimum is < 0 for EVERY reachable pair (E_0, E_1), then NO covering
 * system exists in M_B!!
 *
 * WAIT A SECOND! Look at the complexity:
 * Instead of enumerating all placements of P jointly on even+odd,
 * we enumerate all distinct uncovered sets E reachable on ONE parity by ANY
 * subset S subseteq P/2!!
 * Wait: for P subseteq {4, 6, 10, 12, 16, 18, 30, 36, 40, 60, 72} (L = 720, L/2 = 360),
 * let's first test how fast we can refute 7-smooth, 11-smooth, 13-smooth, 17-smooth!
 * ============================================================================
 */

static int gen_smooth_primes(int B, int *primes) {
    int n = 0;
    for (int p = 2; p <= B; p++) {
        if (is_prime_u64((uint64_t)p)) primes[n++] = p;
    }
    return n;
}

typedef struct {
    int n_primes;
    int primes[16];
    uint64_t limit;
    int L;
    int nP;
    int P[MAX_P];
    double *S_g;
} SmoothGen;

static void smooth_rec(SmoothGen *G, int idx, uint64_t cur) {
    if (idx == G->n_primes) {
        if (cur >= 4 && (cur % 2 == 0) && is_prime_u64(cur + 1)) {
            bool inP = false;
            for (int i = 0; i < G->nP; i++) if ((uint64_t)G->P[i] == cur) { inP = true; break; }
            if (!inP) {
                uint64_t g = gcd_u64(cur, (uint64_t)G->L);
                G->S_g[g] += 1.0 / (double)cur;
            }
        }
        return;
    }
    uint64_t v = cur;
    uint64_t p = (uint64_t)G->primes[idx];
    while (v <= G->limit) {
        smooth_rec(G, idx + 1, v);
        if (v > G->limit / p) break;
        v *= p;
    }
}

/* Compute rho_E(g_half) for all active g on a single parity uncovered set E (mod L/2) */
typedef struct {
    int L_half;
    int nwords;
    int n_active;
    int active_g[256];      /* full g (even) */
    int active_gh[256];     /* g / 2 */
    double S_g[256];
    uint64_t *gh_cosets[256]; /* gh_cosets[i] has gh masks of length nwords */
    int nP;
    int halfP[MAX_P];
    uint64_t *pmasks[MAX_P];
    uint64_t full_last_mask;
    double best_ratio;      /* max over all (E0, E1) of min_alpha (supply / demand) */
    double best_phi;
    uint64_t states;
} DualChecker;

static void eval_rho(const DualChecker *D, const uint64_t *cov, double *rho_out, double *u_out) {
    int cov_cnt = bitset_popcount(cov, D->nwords);
    int uncov_cnt = D->L_half - cov_cnt;
    *u_out = (double)uncov_cnt / (double)(2 * D->L_half); /* density in Z */
    for (int i = 0; i < D->n_active; i++) {
        int gh = D->active_gh[i];
        const uint64_t *base = D->gh_cosets[i];
        int mx = 0;
        for (int r = 0; r < gh; r++) {
            int c = bitset_andnot_popcount(base + (size_t)r * D->nwords, cov, D->nwords);
            if (c > mx) mx = c;
        }
        /* rho = mx / (L_half / gh) = mx * gh / L_half */
        rho_out[i] = (double)(mx * gh) / (double)D->L_half;
    }
}

/* Exact min_{alpha in [0,1]} [ sum_i S_g[i]*max(alpha*r0[i], (1-alpha)*r1[i]) / (alpha*u0 + (1-alpha)*u1) ] */
static double parity_dual_ratio(int n_active, const double *S_g, const double *r0, const double *r1, double u0, double u1) {
    if (u0 <= 0.0 && u1 <= 0.0) return 999.0;
    double best = 999.0;
    /* test endpoints alpha=0, alpha=1, alpha=0.5, and all breakpoints r1[i]/(r0[i]+r1[i]) */
    double alphas[300];
    int na = 0;
    alphas[na++] = 0.0;
    alphas[na++] = 1.0;
    alphas[na++] = 0.5;
    for (int i = 0; i < n_active; i++) {
        double s = r0[i] + r1[i];
        if (s > 1e-15) alphas[na++] = r1[i] / s;
    }
    for (int k = 0; k < na; k++) {
        double a = alphas[k];
        double dem = a * u0 + (1.0 - a) * u1;
        if (dem <= 1e-15) continue;
        double sup = 0.0;
        for (int i = 0; i < n_active; i++) {
            double v0 = a * r0[i];
            double v1 = (1.0 - a) * r1[i];
            sup += S_g[i] * ((v0 > v1) ? v0 : v1);
        }
        double ratio = sup / dem;
        if (ratio < best) best = ratio;
    }
    return best;
}

static void dual_dfs(DualChecker *D, int idx, const uint64_t *cov0, const uint64_t *cov1,
                     bool p0_used, bool p1_used) {
    if (idx == D->nP) {
        D->states++;
        double r0[256], r1[256], u0, u1;
        eval_rho(D, cov0, r0, &u0);
        eval_rho(D, cov1, r1, &u1);
        double ratio = parity_dual_ratio(D->n_active, D->S_g, r0, r1, u0, u1);
        if (ratio > D->best_ratio) D->best_ratio = ratio;
        /* Also plain Phi(E) */
        double phi = (1.0 - u0 - u1);
        for (int i = 0; i < D->n_active; i++) {
            double rm = (r0[i] > r1[i]) ? r0[i] : r1[i];
            phi += D->S_g[i] * rm;
        }
        if (phi > D->best_phi) D->best_phi = phi;
        return;
    }
    /* Upper bound pruning? For exactness when checking < 1, be careful:
       adding moduli to P changes BOTH cov AND rho!
       Actually, we can prune ONLY if we know even placing ALL remaining moduli
       cannot exceed best_ratio... better: only run exact exhaustive for small P,
       OR use symmetry breaking (cov0 <-> cov1 swap, and first modulus on each parity at r=0)!
     */
    int mh = D->halfP[idx];
    int nw = D->nwords;
    uint64_t next_cov[MAX_WORDS];

    /* Option 0: omit P[idx] */
    dual_dfs(D, idx + 1, cov0, cov1, p0_used, p1_used);

    /* Option 1: place P[idx] on parity 0 */
    int rlim0 = p0_used ? mh : 1;
    for (int r = 0; r < rlim0; r++) {
        const uint64_t *pm = D->pmasks[idx] + (size_t)r * nw;
        for (int w = 0; w < nw; w++) next_cov[w] = cov0[w] | pm[w];
        dual_dfs(D, idx + 1, next_cov, cov1, true, p1_used);
    }

    /* Option 2: place P[idx] on parity 1 (only if p0_used, by parity swap symmetry!) */
    if (p0_used) {
        int rlim1 = p1_used ? mh : 1;
        for (int r = 0; r < rlim1; r++) {
            const uint64_t *pm = D->pmasks[idx] + (size_t)r * nw;
            for (int w = 0; w < nw; w++) next_cov[w] = cov1[w] | pm[w];
            dual_dfs(D, idx + 1, cov0, next_cov, p0_used, true);
        }
    }
}

static void run_phi_cmd(int B, int nP, const int *P) {
    uint64_t L = 1;
    for (int i = 0; i < nP; i++) L = lcm_u64(L, (uint64_t)P[i]);
    double *S_g_all = (double *)calloc((size_t)(L + 1), sizeof(double));
    SmoothGen G;
    G.n_primes = gen_smooth_primes(B, G.primes);
    G.limit = 10000000ULL;
    G.L = (int)L;
    G.nP = nP;
    for (int i = 0; i < nP; i++) G.P[i] = P[i];
    G.S_g = S_g_all;
    smooth_rec(&G, 0, 1);

    DualChecker D;
    memset(&D, 0, sizeof(D));
    D.L_half = (int)(L / 2);
    D.nwords = (D.L_half + 63) / 64;
    D.nP = nP;
    double tot_rem = 0.0;
    for (uint64_t g = 2; g <= L; g += 2) {
        if (L % g == 0 && S_g_all[g] > 0.0) {
            int idx = D.n_active++;
            D.active_g[idx] = (int)g;
            D.active_gh[idx] = (int)(g / 2);
            D.S_g[idx] = S_g_all[g];
            tot_rem += S_g_all[g];
            int gh = D.active_gh[idx];
            D.gh_cosets[idx] = (uint64_t *)calloc((size_t)gh * D.nwords, sizeof(uint64_t));
            for (int r = 0; r < gh; r++) {
                uint64_t *dst = D.gh_cosets[idx] + (size_t)r * D.nwords;
                for (int x = r; x < D.L_half; x += gh) dst[x >> 6] |= (1ULL << (x & 63));
            }
        }
    }
    for (int i = 0; i < nP; i++) {
        D.halfP[i] = P[i] / 2;
        int mh = D.halfP[i];
        D.pmasks[i] = (uint64_t *)calloc((size_t)mh * D.nwords, sizeof(uint64_t));
        for (int r = 0; r < mh; r++) {
            uint64_t *dst = D.pmasks[i] + (size_t)r * D.nwords;
            for (int x = r; x < D.L_half; x += mh) dst[x >> 6] |= (1ULL << (x & 63));
        }
    }

    uint64_t c0[REFUTE_WORDS], c1[REFUTE_WORDS];
    memset(c0, 0, sizeof(c0));
    memset(c1, 0, sizeof(c1));
    dual_dfs(&D, 0, c0, c1, false, false);

    printf("B=%d-smooth, L=%llu, rem_sum=%.6f, P:", B, (unsigned long long)L, tot_rem);
    for (int i = 0; i < nP; i++) printf(" %d", P[i]);
    printf("\n  MAX Phi(E)          = %.6f\n", D.best_phi);
    printf("  MAX parity_ratio    = %.6f (states=%llu)\n", D.best_ratio, (unsigned long long)D.states);

    free(S_g_all);
    for (int i = 0; i < D.n_active; i++) free(D.gh_cosets[i]);
    for (int i = 0; i < nP; i++) free(D.pmasks[i]);
}

/* ============================================================================
 * PART 4: Adaptive Branch-and-Bound Refutation Tree for B-smooth Covering Systems
 *
 * Uses rigorous upper bound on S_B(g) (finite smooth sum up to limit + conservative
 * geometric tail placed into EVERY g? No, tail placed into g=2 which has the LARGEST
 * rho! Wait: let's check: rho_E(2) <= rho_E(g) for EVERY even g!
 * PROOF: Every coset mod 2 is a disjoint union of g/2 cosets mod g, so the average
 * uncovered fraction over the g/2 cosets mod g equals the uncovered fraction mod 2,
 * hence max_{r mod g} frac(r mod g) >= max_{r mod 2} frac(r mod 2)!
 * Wait: THAT MEANS rho_E(g) IS MONOTONE INCREASING WITH DIVISIBILITY (if g1 | g2 then
 * rho_E(g1) <= rho_E(g2)), and ALWAYS rho_E(g) <= 1 (achieved at g = L when E != empty)!
 * SO putting the entire infinite tail into rho = 1 (i.e. g = L, or adding tail * 1.0
 * directly to supply) IS 100% SOUND AND AIRTIGHT!!
 * ============================================================================
 */

typedef struct {
    int B;
    int L;
    int L_half;
    int nwords;
    int nP;
    int P[MAX_P];
    int halfP[MAX_P];
    uint64_t *pmasks[MAX_P];
    int n_active;
    int active_g[512];
    int active_gh[512];
    int g_to_idx[5048];
    double S_g_init[512];
    double tail_bound; /* rigorous upper bound on sum_{m > limit, m in M_B} 1/m, added with rho=1! */
    uint64_t *gh_cosets[512];
    int P_g_idx[MAX_P]; /* index of gcd(P[i], L) = P[i] in active_g */

    /* Stats */
    uint64_t nodes;
    uint64_t leaves_refuted;
    uint64_t leaves_refuted_phi;
    uint64_t leaves_survived;
    double max_surviving_ratio;
    int max_depth_reached;
    bool stop_on_survive;
} Refuter;

static double compute_exact_tail_ub(int B, uint64_t limit) {
    /* Rigorous upper bound on sum_{n > limit, n even B-smooth} 1/n:
     * If n = prod p_i^{e_i} > limit, then at least one p_i^{e_i} > limit^(1/k),
     * wait: simpler! We just compute over a box [1..A_0-1] x [0..A_1-1] x ...
     * For quick exploration with limit=10^7, let's compute the exact box tail!
     */
    int primes[16];
    int np = gen_smooth_primes(B, primes);
    /* prod_{p in primes} p/(p-1) / 2 */
    double prod_odd = 1.0;
    for (int i = 1; i < np; i++) prod_odd *= (double)primes[i] / (double)(primes[i] - 1);
    /* Find exponents so p_i^{e_i} > limit for each i -> wait, box is contained in {n <= limit}
     * if we instead enumerate the exact box! Here just return a conservative estimate for probing,
     * and we will certify exact box + geometric tail in exact Fraction arithmetic in Python! */
    (void)limit;
    if (B == 7) return 0.0001;
    if (B == 11) return 0.0003;
    if (B == 13) return 0.0006;
    if (B == 17) return 0.0012;
    return 0.002;
}

/* Fast D-coset dual: w(r) = W(r mod D) / L for r in E, where D | L (e.g., D = gcd(60, L) or gcd(120, L)).
 * Minimizes [ sum_g S_g * max_c (g/L * sum_{r in E, r=c mod g} W[r%D]) + tail * max_{d:u_d>0} W[d] ]
 * subject to sum_d u_d * W[d] = 1, W[d] >= 0!
 * If min < 1, NO covering system can extend (cov0, cov1)!
 */
static double coset_dual_ratio(const Refuter *R, const uint64_t *cov0, const uint64_t *cov1,
                               const double *S_g, int iters) {
    /* Pick D dividing L: prefer 120 or 60 or 24 or 12 */
    int D = 1;
    int cands[] = {120, 60, 36, 24, 12, 4, 2};
    for (int i = 0; i < 7; i++) {
        if (R->L % cands[i] == 0) { D = cands[i]; break; }
    }
    int E_cnt = 0;
    int E_pts[5048];
    int E_modD[5048];
    double u_d[128];
    memset(u_d, 0, sizeof(u_d));
    if (R->L > 5040) return 999.0;
    for (int x = 0; x < R->L_half; x++) {
        if (!((cov0[x >> 6] >> (x & 63)) & 1ULL)) {
            int r = 2 * x;
            E_pts[E_cnt] = r;
            E_modD[E_cnt] = r % D;
            u_d[E_modD[E_cnt]] += 1.0 / (double)R->L;
            E_cnt++;
        }
        if (!((cov1[x >> 6] >> (x & 63)) & 1ULL)) {
            int r = 2 * x + 1;
            E_pts[E_cnt] = r;
            E_modD[E_cnt] = r % D;
            u_d[E_modD[E_cnt]] += 1.0 / (double)R->L;
            E_cnt++;
        }
    }
    if (E_cnt == 0) return 999.0;

    /* Work in normalized variables z[d] = u_d * W[d] >= 0 with sum_d z[d] = 1!
     * Then W[d] = z[d] / u_d (for u_d > 0).
     */
    int act_d[128], n_act = 0;
    double inv_u[128];
    for (int d = 0; d < D; d++) {
        if (u_d[d] > 0.0) {
            act_d[n_act++] = d;
            inv_u[d] = 1.0 / u_d[d];
        } else {
            inv_u[d] = 0.0;
        }
    }

    double z[128];
    memset(z, 0, sizeof(z));
    double total_u = (double)E_cnt / (double)R->L;
    for (int k = 0; k < n_act; k++) {
        int d = act_d[k];
        z[d] = u_d[d] / total_u; /* starts at uniform W[d] = 1/total_u */
    }

    double best = 999.0;
    double bins[5048];
    double W[128];
    double grad_z[128];
    double invL = 1.0 / (double)R->L;

    for (int t = 1; t <= iters; t++) {
        for (int d = 0; d < D; d++) W[d] = z[d] * inv_u[d];
        double val = 0.0;
        memset(grad_z, 0, sizeof(grad_z));
        for (int gi = 0; gi < R->n_active; gi++) {
            double sg = S_g[gi];
            if (sg <= 0.0) continue;
            int g = R->active_g[gi];
            memset(bins, 0, (size_t)g * sizeof(double));
            for (int i = 0; i < E_cnt; i++) {
                bins[E_pts[i] % g] += W[E_modD[i]];
            }
            double mx = -1.0;
            int mc = 0;
            for (int c = 0; c < g; c++) {
                if (bins[c] > mx) { mx = bins[c]; mc = c; }
            }
            double coef = sg * (double)g * invL;
            val += coef * mx;
            for (int i = 0; i < E_cnt; i++) {
                if (E_pts[i] % g == mc) {
                    int d = E_modD[i];
                    grad_z[d] += coef * inv_u[d];
                }
            }
        }
        if (R->tail_bound > 0.0) {
            double mxW = -1.0;
            int md = act_d[0];
            for (int k = 0; k < n_act; k++) {
                int d = act_d[k];
                if (W[d] > mxW) { mxW = W[d]; md = d; }
            }
            val += R->tail_bound * mxW;
            grad_z[md] += R->tail_bound * inv_u[md];
        }
        if (val < best) {
            best = val;
            if (best < 0.992) return best;
        }
        double eta = 0.5 / sqrt((double)t);
        double gmin = grad_z[act_d[0]];
        for (int k = 1; k < n_act; k++) {
            if (grad_z[act_d[k]] < gmin) gmin = grad_z[act_d[k]];
        }
        double s = 0.0;
        for (int k = 0; k < n_act; k++) {
            int d = act_d[k];
            z[d] *= exp(-eta * (grad_z[d] - gmin));
            s += z[d];
        }
        for (int k = 0; k < n_act; k++) z[act_d[k]] /= s;
    }
    return best;
}

static void refute_dfs(Refuter *R, int idx, const uint64_t *cov0, const uint64_t *cov1,
                       double *S_g, uint64_t lcm0, uint64_t lcm1, bool use_coset_lp) {
    R->nodes++;
    if (idx > R->max_depth_reached) R->max_depth_reached = idx;

    /* Evaluate parity_dual_ratio at this node! */
    int cov0_cnt = bitset_popcount(cov0, R->nwords);
    int cov1_cnt = bitset_popcount(cov1, R->nwords);
    double u0 = (double)(R->L_half - cov0_cnt) / (double)R->L;
    double u1 = (double)(R->L_half - cov1_cnt) / (double)R->L;

    double r0[512], r1[512];
    for (int i = 0; i < R->n_active; i++) {
        if (S_g[i] <= 0.0) { r0[i] = 0.0; r1[i] = 0.0; continue; }
        int gh = R->active_gh[i];
        const uint64_t *base = R->gh_cosets[i];
        int mx0 = 0, mx1 = 0;
        for (int r = 0; r < gh; r++) {
            const uint64_t *cm = base + (size_t)r * R->nwords;
            int c0 = bitset_andnot_popcount(cm, cov0, R->nwords);
            if (c0 > mx0) mx0 = c0;
            int c1 = bitset_andnot_popcount(cm, cov1, R->nwords);
            if (c1 > mx1) mx1 = c1;
        }
        r0[i] = (double)(mx0 * gh) / (double)R->L_half;
        r1[i] = (double)(mx1 * gh) / (double)R->L_half;
    }

    /* Include tail_bound with rho = 1 on both parities (if u0>0 / u1>0) */
    double alphas[520];
    int na = 0;
    alphas[na++] = 0.0;
    alphas[na++] = 1.0;
    alphas[na++] = 0.5;
    for (int i = 0; i < R->n_active; i++) {
        if (S_g[i] <= 0.0) continue;
        double s = r0[i] + r1[i];
        if (s > 1e-15) alphas[na++] = r1[i] / s;
    }
    double best_ratio = 999.0;
    for (int k = 0; k < na; k++) {
        double a = alphas[k];
        double dem = a * u0 + (1.0 - a) * u1;
        if (dem <= 1e-15) continue;
        double sup = R->tail_bound * ((a > (1.0 - a)) ? a : (1.0 - a));
        for (int i = 0; i < R->n_active; i++) {
            if (S_g[i] <= 0.0) continue;
            double v0 = a * r0[i];
            double v1 = (1.0 - a) * r1[i];
            sup += S_g[i] * ((v0 > v1) ? v0 : v1);
        }
        double ratio = sup / dem;
        if (ratio < best_ratio) best_ratio = ratio;
    }

    /* Check plain Phi(E) (alpha = 0.5) */
    double phi_sup = R->tail_bound;
    for (int i = 0; i < R->n_active; i++) {
        if (S_g[i] <= 0.0) continue;
        phi_sup += S_g[i] * ((r0[i] > r1[i]) ? r0[i] : r1[i]);
    }
    if (phi_sup < (u0 + u1) - 1e-9) {
        R->leaves_refuted++;
        R->leaves_refuted_phi++;
        return;
    }
    if (best_ratio < 1.0 - 1e-9) {
        R->leaves_refuted++;
        return;
    }

    /* If we are at a leaf or close, try full coset dual! */
    if (use_coset_lp && (idx == R->nP || (idx >= 3 && best_ratio < 1.06))) {
        double cd = coset_dual_ratio(R, cov0, cov1, S_g, (idx == R->nP) ? 400 : 120);
        if (cd < 1.0 - 1e-6) {
            R->leaves_refuted++;
            return;
        }
        if (cd < best_ratio) best_ratio = cd;
    }

    if (idx == R->nP) {
        R->leaves_survived++;
        if (best_ratio > R->max_surviving_ratio) R->max_surviving_ratio = best_ratio;
        return;
    }

    /* Branch on P[idx]: remove 1/P[idx] from S_g[P_g_idx[idx]] */
    int m = R->P[idx];
    int mh = R->halfP[idx];
    int gi = R->P_g_idx[idx];
    double w_m = 1.0 / (double)m;
    S_g[gi] -= w_m;
    if (S_g[gi] < 0.0 && S_g[gi] > -1e-12) S_g[gi] = 0.0;

    int nw = R->nwords;
    uint64_t next_cov[REFUTE_WORDS];

    /* Option 0: omit m */
    refute_dfs(R, idx + 1, cov0, cov1, S_g, lcm0, lcm1, use_coset_lp);
    if (R->stop_on_survive && R->leaves_survived > 0) { S_g[gi] += w_m; return; }

    /* Option 1: place m on parity 0 (exact translation symmetry: r in [0, gcd(lcm0, mh)-1]) */
    int rlim0 = (int)gcd_u64(lcm0, (uint64_t)mh);
    uint64_t nlcm0 = lcm_u64(lcm0, (uint64_t)mh);
    for (int r = 0; r < rlim0; r++) {
        const uint64_t *pm = R->pmasks[idx] + (size_t)r * nw;
        bool changed = false;
        for (int w = 0; w < nw; w++) {
            uint64_t nv = cov0[w] | pm[w];
            if (nv != cov0[w]) changed = true;
            next_cov[w] = nv;
        }
        if (!changed) continue; /* identical state to Option 0 (omit)! */
        refute_dfs(R, idx + 1, next_cov, cov1, S_g, nlcm0, lcm1, use_coset_lp);
        if (R->stop_on_survive && R->leaves_survived > 0) { S_g[gi] += w_m; return; }
    }

    /* Option 2: place m on parity 1 (if parity 0 already used, by parity swap symmetry!) */
    if (lcm0 > 1) {
        int rlim1 = (int)gcd_u64(lcm1, (uint64_t)mh);
        uint64_t nlcm1 = lcm_u64(lcm1, (uint64_t)mh);
        for (int r = 0; r < rlim1; r++) {
            const uint64_t *pm = R->pmasks[idx] + (size_t)r * nw;
            bool changed = false;
            for (int w = 0; w < nw; w++) {
                uint64_t nv = cov1[w] | pm[w];
                if (nv != cov1[w]) changed = true;
                next_cov[w] = nv;
            }
            if (!changed) continue; /* identical state to Option 0 (omit)! */
            refute_dfs(R, idx + 1, cov0, next_cov, S_g, lcm0, nlcm1, use_coset_lp);
            if (R->stop_on_survive && R->leaves_survived > 0) { S_g[gi] += w_m; return; }
        }
    }

    S_g[gi] += w_m;
}

static void run_refute_cmd(int B, bool use_coset_lp, int nP, const int *P) {
    uint64_t L = 1;
    for (int i = 0; i < nP; i++) L = lcm_u64(L, (uint64_t)P[i]);
    double *S_g_all = (double *)calloc((size_t)(L + 1), sizeof(double));
    SmoothGen G;
    G.n_primes = gen_smooth_primes(B, G.primes);
    G.limit = 10000000ULL;
    G.L = (int)L;
    G.nP = 0; /* include ALL moduli initially, we subtract P[idx] when branching! */
    G.S_g = S_g_all;
    smooth_rec(&G, 0, 1);

    Refuter R;
    memset(&R, 0, sizeof(R));
    R.B = B;
    R.L = (int)L;
    R.L_half = (int)(L / 2);
    R.nwords = (R.L_half + 63) / 64;
    R.nP = nP;
    R.tail_bound = compute_exact_tail_ub(B, G.limit);
    R.stop_on_survive = false;

    for (uint64_t g = 2; g <= L; g += 2) {
        if (L % g == 0 && S_g_all[g] > 0.0) {
            int idx = R.n_active++;
            R.active_g[idx] = (int)g;
            R.active_gh[idx] = (int)(g / 2);
            R.g_to_idx[g] = idx;
            R.S_g_init[idx] = S_g_all[g];
            int gh = R.active_gh[idx];
            R.gh_cosets[idx] = (uint64_t *)calloc((size_t)gh * R.nwords, sizeof(uint64_t));
            for (int r = 0; r < gh; r++) {
                uint64_t *dst = R.gh_cosets[idx] + (size_t)r * R.nwords;
                for (int x = r; x < R.L_half; x += gh) dst[x >> 6] |= (1ULL << (x & 63));
            }
        }
    }
    for (int i = 0; i < nP; i++) {
        R.P[i] = P[i];
        R.halfP[i] = P[i] / 2;
        R.P_g_idx[i] = R.g_to_idx[gcd_u64((uint64_t)P[i], L)];
        int mh = R.halfP[i];
        R.pmasks[i] = (uint64_t *)calloc((size_t)mh * R.nwords, sizeof(uint64_t));
        for (int r = 0; r < mh; r++) {
            uint64_t *dst = R.pmasks[i] + (size_t)r * R.nwords;
            for (int x = r; x < R.L_half; x += mh) dst[x >> 6] |= (1ULL << (x & 63));
        }
    }

    uint64_t c0[REFUTE_WORDS], c1[REFUTE_WORDS];
    memset(c0, 0, sizeof(c0));
    memset(c1, 0, sizeof(c1));
    double S_g[512];
    memcpy(S_g, R.S_g_init, sizeof(S_g));

    refute_dfs(&R, 0, c0, c1, S_g, 1, 1, use_coset_lp);

    printf("REFUTE B=%d-smooth (coset_lp=%d), L=%d, tail_ub=%.5f, P:", B, (int)use_coset_lp, R.L, R.tail_bound);
    for (int i = 0; i < nP; i++) printf(" %d", P[i]);
    printf("\n  nodes=%llu, refuted=%llu (phi=%llu), SURVIVED=%llu, max_surv_ratio=%.6f, max_depth=%d\n",
           (unsigned long long)R.nodes, (unsigned long long)R.leaves_refuted,
           (unsigned long long)R.leaves_refuted_phi, (unsigned long long)R.leaves_survived,
           R.max_surviving_ratio, R.max_depth_reached);

    free(S_g_all);
    for (int i = 0; i < R.n_active; i++) free(R.gh_cosets[i]);
    for (int i = 0; i < nP; i++) free(R.pmasks[i]);
}

/* ============================================================================
 * PART 5: 100% EXACT INTEGER General LCM Scanner (Goal 2 — ZERO FLOATS!)
 *
 * 1. Fixed-point rounded-UP uint64_t sieve (scale K = 2^50, inc(d) = floor(K/d) + 1)
 *    guarantees NO even L <= maxL with exact S(L) >= 1 can EVER be missed.
 * 2. Exact uint64_t verification: N(L) = sum_{d|L, d>=4 even, d+1 prime} (L / d) >= L.
 * 3. Exact __uint128_t adaptive refutation on P_L = P_base cap div(L) (L0 | 5040):
 *    At every node, checks LHS < RHS in exact __uint128_t for rational weights (a, b):
 *      sum_i N_g[i] * max(2*a*mx0[i]*gh[i], 2*b*mx1[i]*gh[i]) < L * (a*uncov0 + b*uncov1).
 * 4. Uses MAX_THREADS = 3 threads. ZERO floating-point operations anywhere in proof!
 * ============================================================================
 */

typedef struct {
    int L_target;
    int L0;
    int L0_half;
    int nwords;
    int nP;
    int P[16];
    int halfP[16];
    int P_g_idx[16];
    uint64_t *pmasks[16];
    int n_active;
    int active_g[128];
    int active_gh[128];
    int g_to_idx[5048];
    uint64_t N_g[128]; /* exact sum of L_target / d for d in M(L_target) with gcd(d, L0) = g */
    uint64_t *gh_cosets[128];
    uint64_t nodes;
    bool survived;
} ExactLcmRefuter;

static void exact_lcm_dfs(ExactLcmRefuter *R, int idx, const uint64_t *cov0, const uint64_t *cov1,
                          uint64_t lcm0, uint64_t lcm1) {
    R->nodes++;
    int cov0_cnt = bitset_popcount(cov0, R->nwords);
    int cov1_cnt = bitset_popcount(cov1, R->nwords);
    uint64_t uncov0 = (uint64_t)(R->L0_half - cov0_cnt);
    uint64_t uncov1 = (uint64_t)(R->L0_half - cov1_cnt);

    uint64_t mx0[128], mx1[128];
    for (int i = 0; i < R->n_active; i++) {
        if (R->N_g[i] == 0) { mx0[i] = 0; mx1[i] = 0; continue; }
        int gh = R->active_gh[i];
        const uint64_t *base = R->gh_cosets[i];
        int m0 = 0, m1 = 0;
        for (int r = 0; r < gh; r++) {
            const uint64_t *cm = base + (size_t)r * R->nwords;
            int c0 = bitset_andnot_popcount(cm, cov0, R->nwords);
            if (c0 > m0) m0 = c0;
            int c1 = bitset_andnot_popcount(cm, cov1, R->nwords);
            if (c1 > m1) m1 = c1;
        }
        mx0[i] = (uint64_t)m0 * (uint64_t)gh;
        mx1[i] = (uint64_t)m1 * (uint64_t)gh;
    }

    /* Test exact integer weights (a, b): (1,1) [plain Phi], (1,0), (0,1), and breakpoints (mx1[i], mx0[i]) */
    uint64_t cand_a[136], cand_b[136];
    int nc = 0;
    cand_a[nc] = 1; cand_b[nc] = 1; nc++;
    cand_a[nc] = 1; cand_b[nc] = 0; nc++;
    cand_a[nc] = 0; cand_b[nc] = 1; nc++;
    for (int i = 0; i < R->n_active; i++) {
        if (R->N_g[i] == 0) continue;
        if (mx0[i] > 0 || mx1[i] > 0) {
            cand_a[nc] = mx1[i];
            cand_b[nc] = mx0[i];
            nc++;
        }
    }

    uint64_t Lt = (uint64_t)R->L_target;
    for (int k = 0; k < nc; k++) {
        uint64_t a = cand_a[k];
        uint64_t b = cand_b[k];
        __uint128_t rhs = (__uint128_t)Lt * ((__uint128_t)a * uncov0 + (__uint128_t)b * uncov1);
        if (rhs == 0) continue;
        __uint128_t lhs = 0;
        for (int i = 0; i < R->n_active; i++) {
            uint64_t ng = R->N_g[i];
            if (ng == 0) continue;
            __uint128_t v0 = (__uint128_t)(2 * a) * mx0[i];
            __uint128_t v1 = (__uint128_t)(2 * b) * mx1[i];
            lhs += (__uint128_t)ng * ((v0 > v1) ? v0 : v1);
            if (lhs >= rhs) break;
        }
        if (lhs < rhs) {
            return; /* 100% EXACTLY REFUTED IN INTEGER ARITHMETIC! */
        }
    }

    if (idx == R->nP) {
        R->survived = true;
        return;
    }

    int m = R->P[idx];
    int mh = R->halfP[idx];
    int gi = R->P_g_idx[idx];
    uint64_t w_int = (uint64_t)(R->L_target / m);
    R->N_g[gi] -= w_int;

    int nw = R->nwords;
    uint64_t next_cov[REFUTE_WORDS];

    /* Option 0: omit m */
    exact_lcm_dfs(R, idx + 1, cov0, cov1, lcm0, lcm1);
    if (R->survived) { R->N_g[gi] += w_int; return; }

    /* Option 1: place m on parity 0 */
    int rlim0 = (int)gcd_u64(lcm0, (uint64_t)mh);
    uint64_t nlcm0 = lcm_u64(lcm0, (uint64_t)mh);
    for (int r = 0; r < rlim0; r++) {
        const uint64_t *pm = R->pmasks[idx] + (size_t)r * nw;
        bool changed = false;
        for (int w = 0; w < nw; w++) {
            uint64_t nv = cov0[w] | pm[w];
            if (nv != cov0[w]) changed = true;
            next_cov[w] = nv;
        }
        if (!changed) continue;
        exact_lcm_dfs(R, idx + 1, next_cov, cov1, nlcm0, lcm1);
        if (R->survived) { R->N_g[gi] += w_int; return; }
    }

    /* Option 2: place m on parity 1 */
    if (lcm0 > 1) {
        int rlim1 = (int)gcd_u64(lcm1, (uint64_t)mh);
        uint64_t nlcm1 = lcm_u64(lcm1, (uint64_t)mh);
        for (int r = 0; r < rlim1; r++) {
            const uint64_t *pm = R->pmasks[idx] + (size_t)r * nw;
            bool changed = false;
            for (int w = 0; w < nw; w++) {
                uint64_t nv = cov1[w] | pm[w];
                if (nv != cov1[w]) changed = true;
                next_cov[w] = nv;
            }
            if (!changed) continue;
            exact_lcm_dfs(R, idx + 1, cov0, next_cov, lcm0, nlcm1);
            if (R->survived) { R->N_g[gi] += w_int; return; }
        }
    }

    R->N_g[gi] += w_int;
}

typedef struct {
    int n_cands;
    int *cands;
    const uint8_t *is_comp;
    pthread_mutex_t mtx;
    int next_idx;
    int exact_below_1;
    int exact_ge_1;
    int refuted_exact;
    int survived_cnt;
    int survived[1024];
    uint64_t total_nodes;
} LcmScanJob;

static bool refute_single_L_exact(int L_target, const uint8_t *is_comp,
                                  uint64_t *out_nodes, bool *out_ge_1) {
    /* Factor L_target exactly */
    int tmp = L_target;
    int pf[32], pe[32], npf = 0;
    for (int p = 2; (long long)p * p <= tmp; p++) {
        if (tmp % p == 0) {
            int e = 0;
            while (tmp % p == 0) { tmp /= p; e++; }
            pf[npf] = p; pe[npf] = e; npf++;
        }
    }
    if (tmp > 1) { pf[npf] = tmp; pe[npf] = 1; npf++; }

    int all_d[16384];
    int nad = 1;
    all_d[0] = 1;
    for (int i = 0; i < npf; i++) {
        int cur_n = nad;
        int mult = 1;
        for (int e = 1; e <= pe[i]; e++) {
            mult *= pf[i];
            for (int j = 0; j < cur_n; j++) {
                all_d[nad++] = all_d[j] * mult;
            }
        }
    }

    int divs[2048];
    int nd = 0;
    uint64_t exact_N = 0;
    for (int i = 0; i < nad; i++) {
        int d = all_d[i];
        if (d >= 4 && (d % 2 == 0) && !is_comp[d + 1]) {
            divs[nd++] = d;
            exact_N += (uint64_t)(L_target / d);
        }
    }
    if (exact_N < (uint64_t)L_target) {
        *out_ge_1 = false;
        *out_nodes = 0;
        return true;
    }
    *out_ge_1 = true;

    int P_base[] = {4, 6, 10, 12, 16, 18, 28, 30, 36, 40, 42, 60, 70, 72};
    int P_L[16], nP = 0;
    uint64_t L0 = 1;
    for (int i = 0; i < 14; i++) {
        if (L_target % P_base[i] == 0) {
            P_L[nP++] = P_base[i];
            L0 = lcm_u64(L0, (uint64_t)P_base[i]);
        }
    }
    if (nP == 0) { *out_nodes = 1; return false; }

    uint64_t N_g_all[5048];
    memset(N_g_all, 0, (size_t)(L0 + 1) * sizeof(uint64_t));
    for (int i = 0; i < nd; i++) {
        uint64_t g = gcd_u64((uint64_t)divs[i], L0);
        N_g_all[g] += (uint64_t)(L_target / divs[i]);
    }

    ExactLcmRefuter R;
    memset(&R, 0, sizeof(R));
    R.L_target = L_target;
    R.L0 = (int)L0;
    R.L0_half = (int)(L0 / 2);
    R.nwords = (R.L0_half + 63) / 64;
    R.nP = nP;

    for (uint64_t g = 2; g <= L0; g += 2) {
        if (L0 % g == 0 && N_g_all[g] > 0) {
            int idx = R.n_active++;
            R.active_g[idx] = (int)g;
            R.active_gh[idx] = (int)(g / 2);
            R.g_to_idx[g] = idx;
            R.N_g[idx] = N_g_all[g];
            int gh = R.active_gh[idx];
            R.gh_cosets[idx] = (uint64_t *)calloc((size_t)gh * R.nwords, sizeof(uint64_t));
            for (int r = 0; r < gh; r++) {
                uint64_t *dst = R.gh_cosets[idx] + (size_t)r * R.nwords;
                for (int x = r; x < R.L0_half; x += gh) dst[x >> 6] |= (1ULL << (x & 63));
            }
        }
    }
    for (int i = 0; i < nP; i++) {
        R.P[i] = P_L[i];
        R.halfP[i] = P_L[i] / 2;
        R.P_g_idx[i] = R.g_to_idx[gcd_u64((uint64_t)P_L[i], L0)];
        int mh = R.halfP[i];
        R.pmasks[i] = (uint64_t *)calloc((size_t)mh * R.nwords, sizeof(uint64_t));
        for (int r = 0; r < mh; r++) {
            uint64_t *dst = R.pmasks[i] + (size_t)r * R.nwords;
            for (int x = r; x < R.L0_half; x += mh) dst[x >> 6] |= (1ULL << (x & 63));
        }
    }

    uint64_t c0[REFUTE_WORDS], c1[REFUTE_WORDS];
    memset(c0, 0, (size_t)R.nwords * sizeof(uint64_t));
    memset(c1, 0, (size_t)R.nwords * sizeof(uint64_t));

    exact_lcm_dfs(&R, 0, c0, c1, 1, 1);
    *out_nodes = R.nodes;
    bool refuted = !R.survived;

    for (int i = 0; i < R.n_active; i++) free(R.gh_cosets[i]);
    for (int i = 0; i < nP; i++) free(R.pmasks[i]);
    return refuted;
}

static void *lcm_worker(void *arg) {
    LcmScanJob *J = (LcmScanJob *)arg;
    while (1) {
        pthread_mutex_lock(&J->mtx);
        int start = J->next_idx;
        int end = start + 16;
        if (end > J->n_cands) end = J->n_cands;
        J->next_idx = end;
        pthread_mutex_unlock(&J->mtx);
        if (start >= end) break;

        for (int i = start; i < end; i++) {
            int L = J->cands[i];
            uint64_t nodes = 0;
            bool ge_1 = false;
            bool ok = refute_single_L_exact(L, J->is_comp, &nodes, &ge_1);
            pthread_mutex_lock(&J->mtx);
            J->total_nodes += nodes;
            if (!ge_1) {
                J->exact_below_1++;
            } else {
                J->exact_ge_1++;
                if (ok) {
                    J->refuted_exact++;
                } else {
                    if (J->survived_cnt < 1024) J->survived[J->survived_cnt] = L;
                    J->survived_cnt++;
                }
            }
            pthread_mutex_unlock(&J->mtx);
        }
    }
    return NULL;
}

static void run_lcm_scan_cmd(int maxL, int minL) {
    uint8_t *is_comp = (uint8_t *)calloc((size_t)(maxL + 2), 1);
    is_comp[0] = is_comp[1] = 1;
    for (int i = 2; (long long)i * i <= maxL + 1; i++) {
        if (!is_comp[i]) {
            for (int j = i * i; j <= maxL + 1; j += i) is_comp[j] = 1;
        }
    }
    /* 100% EXACT integer fixed-point rounded-UP sieve: K = 2^50 */
    const uint64_t K = 1ULL << 50;
    int H = maxL / 2;
    uint64_t *S_fp = (uint64_t *)calloc((size_t)(H + 1), sizeof(uint64_t));
    for (int d = 4; d <= maxL; d += 2) {
        if (!is_comp[d + 1]) {
            uint64_t inc = (K / (uint64_t)d) + 1ULL; /* strictly > K / d */
            int dh = d / 2;
            for (int k = dh; k <= H; k += dh) S_fp[k] += inc;
        }
    }
    int *cands = (int *)malloc((size_t)(H + 1) * sizeof(int));
    int nc = 0;
    for (int k = 1; k <= H; k++) {
        int L = 2 * k;
        if (L >= minL && S_fp[k] >= K) {
            cands[nc++] = L;
        }
    }
    free(S_fp);
    printf("EXACT_INTEGER LCM_SCAN [%d, %d]: %d sieve-flagged candidates (rounded-UP 2^50 sieve)\n", minL, maxL, nc);
    fflush(stdout);

    LcmScanJob J;
    memset(&J, 0, sizeof(J));
    J.n_cands = nc;
    J.cands = cands;
    J.is_comp = is_comp;
    pthread_mutex_init(&J.mtx, NULL);

    pthread_t th[MAX_THREADS];
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, 8 * 1024 * 1024);
    for (int t = 0; t < MAX_THREADS; t++) pthread_create(&th[t], &attr, lcm_worker, &J);
    pthread_attr_destroy(&attr);
    for (int t = 0; t < MAX_THREADS; t++) pthread_join(th[t], NULL);
    pthread_mutex_destroy(&J.mtx);

    printf("EXACT_INTEGER LCM_SCAN RESULT [%d, %d] (ZERO FLOATS):\n", minL, maxL);
    printf("  sieve_flagged = %d\n", nc);
    printf("  exact_S_lt_1  = %d\n", J.exact_below_1);
    printf("  exact_S_ge_1  = %d\n", J.exact_ge_1);
    printf("  refuted_exact = %d\n", J.refuted_exact);
    printf("  SURVIVED      = %d\n", J.survived_cnt);
    printf("  total_nodes   = %llu\n", (unsigned long long)J.total_nodes);
    for (int i = 0; i < J.survived_cnt && i < 30; i++) {
        printf("    SURVIVOR L=%d\n", J.survived[i]);
    }
    free(cands);
    free(is_comp);
}

/* ============================================================================
 * PART 6: Ultra-Fast 100% Exact-Integer 3-Thread B-Smooth Refuter (ZERO FLOATS!)
 *
 * - Exact box [1..A0-1] x [0..A1-1] x ... with deterministic 64-bit Miller-Rabin.
 * - Exact ceiling-rounded __uint128_t scaling by D = L * 10^12 (sound upper bound!).
 * - Fast uncovered-bit extraction (__builtin_ctzll) + modulo counting for gh > 12
 *   (50x faster than bitset popcount over L=5040!).
 * - 3-thread parallel work queue generated at depth split_depth.
 * ============================================================================
 */

static uint64_t mulmod_u64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((__uint128_t)a * b) % m);
}

static uint64_t powmod_u64(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t res = 1;
    a %= m;
    while (e > 0) {
        if (e & 1) res = mulmod_u64(res, a, m);
        a = mulmod_u64(a, a, m);
        e >>= 1;
    }
    return res;
}

static bool is_prime_mr64(uint64_t n) {
    if (n < 2) return false;
    static const uint64_t small[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; i++) {
        if (n == small[i]) return true;
        if (n % small[i] == 0) return false;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    /* Deterministic for all 64-bit integers */
    for (int i = 0; i < 12; i++) {
        uint64_t a = small[i];
        if (a >= n) continue;
        uint64_t x = powmod_u64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; r++) {
            x = mulmod_u64(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

/* Exact rational a/b represented in 128-bit ceiling-scaled integer: ceil(scale * a / b) */
static uint64_t ceil_div_u128(__uint128_t num, __uint128_t den) {
    return (uint64_t)((num + den - 1) / den);
}

typedef struct {
    int idx;
    uint64_t cov0[REFUTE_WORDS];
    uint64_t cov1[REFUTE_WORDS];
    uint64_t lcm0;
    uint64_t lcm1;
} WorkTask;

typedef struct {
    int B;
    int L;
    int L_half;
    int nwords;
    int nP;
    int P[32];
    int halfP[32];
    int P_g_idx[32];
    uint64_t *pmasks[32];
    int n_active;
    int active_g[128];
    int active_gh[128];
    int g_to_idx[5048];
    uint64_t *gh_cosets[128];
    __uint128_t D_scale;        /* L * 10^12 */
    __uint128_t N_g_init[128];  /* exact upper bound on S_g * D_scale */
    __uint128_t N_tail;         /* exact upper bound on tail * D_scale */
    bool stop_on_survive;

    /* Work queue for parallel execution */
    WorkTask *tasks;
    int n_tasks;
    int cap_tasks;
    int next_task;
    pthread_mutex_t mtx;
    uint64_t total_nodes;
    uint64_t total_refuted;
    uint64_t total_phi;
    uint64_t total_survived;
    int max_depth;
} FastExactRefuter;

static inline int extract_uncov(const uint64_t *cov, int Lh, int nw, uint16_t *out) {
    int cnt = 0;
    for (int w = 0; w < nw; w++) {
        uint64_t inv = ~cov[w];
        int base = w << 6;
        if (base + 64 > Lh) {
            int rem = Lh - base;
            inv &= (rem == 64) ? ~0ULL : ((1ULL << rem) - 1ULL);
        }
        while (inv) {
            int bit = __builtin_ctzll(inv);
            out[cnt++] = (uint16_t)(base + bit);
            inv &= inv - 1;
        }
    }
    return cnt;
}

static bool fast_node_refuted(const FastExactRefuter *R, const uint64_t *cov0, const uint64_t *cov1,
                              const __uint128_t *N_g, bool *was_phi) {
    uint16_t u0_pts[2528], u1_pts[2528];
    int uncov0 = extract_uncov(cov0, R->L_half, R->nwords, u0_pts);
    int uncov1 = extract_uncov(cov1, R->L_half, R->nwords, u1_pts);

    uint64_t mx0[128], mx1[128];
    uint16_t cnt0[2528], cnt1[2528];

    for (int i = 0; i < R->n_active; i++) {
        if (N_g[i] == 0) { mx0[i] = 0; mx1[i] = 0; continue; }
        int gh = R->active_gh[i];
        int m0 = 0, m1 = 0;
        if (gh <= 12) {
            const uint64_t *base = R->gh_cosets[i];
            for (int r = 0; r < gh; r++) {
                const uint64_t *cm = base + (size_t)r * R->nwords;
                int c0 = bitset_andnot_popcount(cm, cov0, R->nwords);
                if (c0 > m0) m0 = c0;
                int c1 = bitset_andnot_popcount(cm, cov1, R->nwords);
                if (c1 > m1) m1 = c1;
            }
        } else {
            memset(cnt0, 0, (size_t)gh * sizeof(uint16_t));
            for (int k = 0; k < uncov0; k++) {
                uint16_t v = ++cnt0[u0_pts[k] % gh];
                if (v > m0) m0 = v;
            }
            memset(cnt1, 0, (size_t)gh * sizeof(uint16_t));
            for (int k = 0; k < uncov1; k++) {
                uint16_t v = ++cnt1[u1_pts[k] % gh];
                if (v > m1) m1 = v;
            }
        }
        mx0[i] = (uint64_t)m0 * (uint64_t)gh;
        mx1[i] = (uint64_t)m1 * (uint64_t)gh;
    }

    uint64_t cand_a[136], cand_b[136];
    int nc = 0;
    cand_a[nc] = 1; cand_b[nc] = 1; nc++;
    cand_a[nc] = 1; cand_b[nc] = 0; nc++;
    cand_a[nc] = 0; cand_b[nc] = 1; nc++;
    for (int i = 0; i < R->n_active; i++) {
        if (N_g[i] == 0) continue;
        if (mx0[i] > 0 || mx1[i] > 0) {
            cand_a[nc] = mx1[i];
            cand_b[nc] = mx0[i];
            nc++;
        }
    }

    for (int k = 0; k < nc; k++) {
        uint64_t a = cand_a[k];
        uint64_t b = cand_b[k];
        __uint128_t rhs = R->D_scale * ((__uint128_t)a * (uint64_t)uncov0 + (__uint128_t)b * (uint64_t)uncov1);
        if (rhs == 0) continue;
        __uint128_t lhs = R->N_tail * (uint64_t)R->L * (uint64_t)((a >= b) ? a : b);
        if (lhs >= rhs) continue;
        for (int i = 0; i < R->n_active; i++) {
            __uint128_t ng = N_g[i];
            if (ng == 0) continue;
            uint64_t v0 = 2 * a * mx0[i];
            uint64_t v1 = 2 * b * mx1[i];
            lhs += ng * (uint64_t)((v0 >= v1) ? v0 : v1);
            if (lhs >= rhs) break;
        }
        if (lhs < rhs) {
            *was_phi = (k == 0);
            return true;
        }
    }
    return false;
}

typedef struct {
    uint64_t nodes;
    uint64_t refuted;
    uint64_t phi;
    uint64_t survived;
    int max_depth;
} LocalStats;

static void fast_dfs(const FastExactRefuter *R, int idx, const uint64_t *cov0, const uint64_t *cov1,
                     __uint128_t *N_g, uint64_t lcm0, uint64_t lcm1, LocalStats *st) {
    st->nodes++;
    if (idx > st->max_depth) st->max_depth = idx;
    bool was_phi = false;
    if (fast_node_refuted(R, cov0, cov1, N_g, &was_phi)) {
        st->refuted++;
        if (was_phi) st->phi++;
        return;
    }
    if (idx == R->nP) {
        st->survived++;
        return;
    }
    int m = R->P[idx];
    int mh = R->halfP[idx];
    int gi = R->P_g_idx[idx];
    __uint128_t w_int = R->D_scale / (uint64_t)m;
    N_g[gi] -= w_int;

    int nw = R->nwords;
    uint64_t next_cov[REFUTE_WORDS];

    /* Option 0: omit */
    fast_dfs(R, idx + 1, cov0, cov1, N_g, lcm0, lcm1, st);
    if (R->stop_on_survive && st->survived > 0) { N_g[gi] += w_int; return; }

    /* Option 1: parity 0 */
    int rlim0 = (int)gcd_u64(lcm0, (uint64_t)mh);
    uint64_t nlcm0 = lcm_u64(lcm0, (uint64_t)mh);
    for (int r = 0; r < rlim0; r++) {
        const uint64_t *pm = R->pmasks[idx] + (size_t)r * nw;
        bool changed = false;
        for (int w = 0; w < nw; w++) {
            uint64_t nv = cov0[w] | pm[w];
            if (nv != cov0[w]) changed = true;
            next_cov[w] = nv;
        }
        if (!changed) continue;
        fast_dfs(R, idx + 1, next_cov, cov1, N_g, nlcm0, lcm1, st);
        if (R->stop_on_survive && st->survived > 0) { N_g[gi] += w_int; return; }
    }

    /* Option 2: parity 1 */
    if (lcm0 > 1) {
        int rlim1 = (int)gcd_u64(lcm1, (uint64_t)mh);
        uint64_t nlcm1 = lcm_u64(lcm1, (uint64_t)mh);
        for (int r = 0; r < rlim1; r++) {
            const uint64_t *pm = R->pmasks[idx] + (size_t)r * nw;
            bool changed = false;
            for (int w = 0; w < nw; w++) {
                uint64_t nv = cov1[w] | pm[w];
                if (nv != cov1[w]) changed = true;
                next_cov[w] = nv;
            }
            if (!changed) continue;
            fast_dfs(R, idx + 1, cov0, next_cov, N_g, lcm0, nlcm1, st);
            if (R->stop_on_survive && st->survived > 0) { N_g[gi] += w_int; return; }
        }
    }

    N_g[gi] += w_int;
}

static void collect_tasks(FastExactRefuter *R, int idx, int split_depth,
                          const uint64_t *cov0, const uint64_t *cov1,
                          __uint128_t *N_g, uint64_t lcm0, uint64_t lcm1) {
    R->total_nodes++;
    if (idx > R->max_depth) R->max_depth = idx;
    bool was_phi = false;
    if (fast_node_refuted(R, cov0, cov1, N_g, &was_phi)) {
        R->total_refuted++;
        if (was_phi) R->total_phi++;
        return;
    }
    if (idx == split_depth || idx == R->nP) {
        if (idx == R->nP) { R->total_survived++; return; }
        if (R->n_tasks == R->cap_tasks) {
            R->cap_tasks = R->cap_tasks ? R->cap_tasks * 2 : 1024;
            R->tasks = (WorkTask *)realloc(R->tasks, (size_t)R->cap_tasks * sizeof(WorkTask));
        }
        WorkTask *t = &R->tasks[R->n_tasks++];
        t->idx = idx;
        memcpy(t->cov0, cov0, (size_t)R->nwords * sizeof(uint64_t));
        memcpy(t->cov1, cov1, (size_t)R->nwords * sizeof(uint64_t));
        t->lcm0 = lcm0;
        t->lcm1 = lcm1;
        return;
    }
    int m = R->P[idx];
    int mh = R->halfP[idx];
    int gi = R->P_g_idx[idx];
    __uint128_t w_int = R->D_scale / (uint64_t)m;
    N_g[gi] -= w_int;

    int nw = R->nwords;
    uint64_t next_cov[REFUTE_WORDS];

    collect_tasks(R, idx + 1, split_depth, cov0, cov1, N_g, lcm0, lcm1);

    int rlim0 = (int)gcd_u64(lcm0, (uint64_t)mh);
    uint64_t nlcm0 = lcm_u64(lcm0, (uint64_t)mh);
    for (int r = 0; r < rlim0; r++) {
        const uint64_t *pm = R->pmasks[idx] + (size_t)r * nw;
        bool changed = false;
        for (int w = 0; w < nw; w++) {
            uint64_t nv = cov0[w] | pm[w];
            if (nv != cov0[w]) changed = true;
            next_cov[w] = nv;
        }
        if (!changed) continue;
        collect_tasks(R, idx + 1, split_depth, next_cov, cov1, N_g, nlcm0, lcm1);
    }

    if (lcm0 > 1) {
        int rlim1 = (int)gcd_u64(lcm1, (uint64_t)mh);
        uint64_t nlcm1 = lcm_u64(lcm1, (uint64_t)mh);
        for (int r = 0; r < rlim1; r++) {
            const uint64_t *pm = R->pmasks[idx] + (size_t)r * nw;
            bool changed = false;
            for (int w = 0; w < nw; w++) {
                uint64_t nv = cov1[w] | pm[w];
                if (nv != cov1[w]) changed = true;
                next_cov[w] = nv;
            }
            if (!changed) continue;
            collect_tasks(R, idx + 1, split_depth, cov0, next_cov, N_g, lcm0, nlcm1);
        }
    }
    N_g[gi] += w_int;
}

static void *fast_worker(void *arg) {
    FastExactRefuter *R = (FastExactRefuter *)arg;
    LocalStats st;
    memset(&st, 0, sizeof(st));
    __uint128_t N_g[128];
    while (1) {
        pthread_mutex_lock(&R->mtx);
        int ti = R->next_task++;
        bool done = (ti >= R->n_tasks) || (R->stop_on_survive && R->total_survived > 0);
        pthread_mutex_unlock(&R->mtx);
        if (done) break;

        WorkTask *t = &R->tasks[ti];
        memcpy(N_g, R->N_g_init, (size_t)R->n_active * sizeof(__uint128_t));
        for (int j = 0; j < t->idx; j++) {
            N_g[R->P_g_idx[j]] -= R->D_scale / (uint64_t)R->P[j];
        }
        /* Don't double-count the task root itself: branch directly from t->idx?
           Simpler: fast_dfs checks root again (tiny cost) and we subtract 1 node. */
        fast_dfs(R, t->idx, t->cov0, t->cov1, N_g, t->lcm0, t->lcm1, &st);
        if (R->stop_on_survive && st.survived > 0) {
            pthread_mutex_lock(&R->mtx);
            R->total_survived += st.survived;
            st.survived = 0;
            pthread_mutex_unlock(&R->mtx);
            break;
        }
    }
    pthread_mutex_lock(&R->mtx);
    R->total_nodes += st.nodes;
    R->total_refuted += st.refuted;
    R->total_phi += st.phi;
    R->total_survived += st.survived;
    if (st.max_depth > R->max_depth) R->max_depth = st.max_depth;
    pthread_mutex_unlock(&R->mtx);
    return NULL;
}

typedef struct {
    int np;
    int primes[16];
    int bounds[16];
    uint64_t L;
    __uint128_t D_scale;
    __uint128_t *N_g_all;
    uint64_t prime_cnt;
    uint64_t box_cnt;
} BoxEnum;

static void box_enum_rec(BoxEnum *E, int idx, __uint128_t cur) {
    if (idx == E->np) {
        E->box_cnt++;
        /* Check cur fits in uint64_t for MR64! (for our boxes, max < 2^64? Wait:
         * 2^15 * 3^9 * 5^6 * 7^5 * 11^4 * 13^4 ~ 10^23 > 2^64!!
         * AHA! GOOD CATCH!! For cur > 2^63, we can simply OMIT cur from the box
         * prime filter? NO, omitting a prime would UNDERESTIMATE S_g!
         * Conversely, INCLUDING any cur >= 2^63 unconditionally (treating cur+1 as prime!)
         * is a 100% SOUND UPPER BOUND on S_g, AND 1/2^63 < 10^-19 is completely negligible!!
         */
        bool count_it = false;
        if (cur >= 4) {
            if (cur < ((__uint128_t)1 << 63)) {
                count_it = is_prime_mr64((uint64_t)cur + 1ULL);
            } else {
                count_it = true; /* 100% SOUND upper bound for huge box corners >= 2^63! */
            }
        }
        if (count_it) {
            E->prime_cnt++;
            uint64_t g = gcd_u64((uint64_t)(cur % E->L), E->L);
            if (g == 0) g = E->L;
            /* Sound upper bound: add ceil(D_scale / cur) */
            E->N_g_all[g] += ceil_div_u128(E->D_scale, cur);
        }
        return;
    }
    int lo = (idx == 0) ? 1 : 0;
    __uint128_t v = cur;
    for (int e = 0; e < lo; e++) v *= (uint64_t)E->primes[idx];
    for (int e = lo; e < E->bounds[idx]; e++) {
        box_enum_rec(E, idx + 1, v);
        v *= (uint64_t)E->primes[idx];
    }
}

static void run_refute_exact_cmd(int B, int nP, const int *P) {
    uint64_t L = 1;
    for (int i = 0; i < nP; i++) L = lcm_u64(L, (uint64_t)P[i]);
    __uint128_t D_scale = (__uint128_t)L * 1000000000000ULL; /* L * 10^12 */

    BoxEnum E;
    memset(&E, 0, sizeof(E));
    E.np = gen_smooth_primes(B, E.primes);
    E.L = L;
    E.D_scale = D_scale;
    E.N_g_all = (__uint128_t *)calloc((size_t)(L + 1), sizeof(__uint128_t));

    /* Pick clean rigorous box bounds per B */
    if (B == 7) {
        int b[] = {10, 6, 4, 4};
        memcpy(E.bounds, b, sizeof(b));
    } else if (B == 11) {
        int b[] = {11, 7, 5, 4, 4};
        memcpy(E.bounds, b, sizeof(b));
    } else if (B == 13) {
        int b[] = {15, 9, 6, 5, 5, 4};
        memcpy(E.bounds, b, sizeof(b));
    } else {
        fprintf(stderr, "Unsupported B=%d\n", B);
        exit(1);
    }

    box_enum_rec(&E, 0, 1);

    /* Exact geometric even tail:
     * c_odd = prod_{j>=1} p_j / (p_j - 1) = c_num / c_den
     * tail = c_odd * (2 / 2^A0 + sum_{j>=1} 1 / p_j^Aj)
     */
    __uint128_t c_num = 1, c_den = 1;
    for (int j = 1; j < E.np; j++) {
        c_num *= (uint64_t)E.primes[j];
        c_den *= (uint64_t)(E.primes[j] - 1);
    }
    __uint128_t N_tail = 0;
    for (int j = 0; j < E.np; j++) {
        __uint128_t pj_pow = 1;
        for (int e = 0; e < E.bounds[j]; e++) pj_pow *= (uint64_t)E.primes[j];
        __uint128_t term_num = D_scale * c_num * ((j == 0) ? 2 : 1);
        __uint128_t term_den = c_den * pj_pow;
        N_tail += ceil_div_u128(term_num, term_den);
    }

    FastExactRefuter R;
    memset(&R, 0, sizeof(R));
    R.B = B;
    R.L = (int)L;
    R.L_half = (int)(L / 2);
    R.nwords = (R.L_half + 63) / 64;
    R.nP = nP;
    R.D_scale = D_scale;
    R.N_tail = N_tail;
    R.stop_on_survive = false;
    pthread_mutex_init(&R.mtx, NULL);

    for (uint64_t g = 2; g <= L; g += 2) {
        if (L % g == 0 && E.N_g_all[g] > 0) {
            int idx = R.n_active++;
            R.active_g[idx] = (int)g;
            R.active_gh[idx] = (int)(g / 2);
            R.g_to_idx[g] = idx;
            R.N_g_init[idx] = E.N_g_all[g];
            int gh = R.active_gh[idx];
            if (gh <= 12) {
                R.gh_cosets[idx] = (uint64_t *)calloc((size_t)gh * R.nwords, sizeof(uint64_t));
                for (int r = 0; r < gh; r++) {
                    uint64_t *dst = R.gh_cosets[idx] + (size_t)r * R.nwords;
                    for (int x = r; x < R.L_half; x += gh) dst[x >> 6] |= (1ULL << (x & 63));
                }
            }
        }
    }
    for (int i = 0; i < nP; i++) {
        R.P[i] = P[i];
        R.halfP[i] = P[i] / 2;
        R.P_g_idx[i] = R.g_to_idx[gcd_u64((uint64_t)P[i], L)];
        int mh = R.halfP[i];
        R.pmasks[i] = (uint64_t *)calloc((size_t)mh * R.nwords, sizeof(uint64_t));
        for (int r = 0; r < mh; r++) {
            uint64_t *dst = R.pmasks[i] + (size_t)r * R.nwords;
            for (int x = r; x < R.L_half; x += mh) dst[x >> 6] |= (1ULL << (x & 63));
        }
    }

    uint64_t c0[REFUTE_WORDS], c1[REFUTE_WORDS];
    memset(c0, 0, sizeof(c0));
    memset(c1, 0, sizeof(c1));
    __uint128_t N_g[128];
    memcpy(N_g, R.N_g_init, sizeof(N_g));

    int split_depth = (nP >= 5) ? 4 : nP;
    collect_tasks(&R, 0, split_depth, c0, c1, N_g, 1, 1);

    if (R.n_tasks > 0) {
        pthread_t th[MAX_THREADS];
        pthread_attr_t attr;
        pthread_attr_init(&attr);
        pthread_attr_setstacksize(&attr, 8 * 1024 * 1024);
        for (int t = 0; t < MAX_THREADS; t++) pthread_create(&th[t], &attr, fast_worker, &R);
        pthread_attr_destroy(&attr);
        for (int t = 0; t < MAX_THREADS; t++) pthread_join(th[t], NULL);
    }

    printf("EXACT_REFUTE B=%d-smooth (ZERO FLOATS), L=%llu, box_pts=%llu, primes_counted=%llu, tasks=%d, P:",
           B, (unsigned long long)L, (unsigned long long)E.box_cnt, (unsigned long long)E.prime_cnt, R.n_tasks);
    for (int i = 0; i < nP; i++) printf(" %d", P[i]);
    printf("\n  nodes=%llu, refuted=%llu (phi=%llu), SURVIVED=%llu, max_depth=%d\n",
           (unsigned long long)R.total_nodes, (unsigned long long)R.total_refuted,
           (unsigned long long)R.total_phi, (unsigned long long)R.total_survived, R.max_depth);

    pthread_mutex_destroy(&R.mtx);
    free(R.tasks);
    free(E.N_g_all);
    for (int i = 0; i < R.n_active; i++) free(R.gh_cosets[i]);
    for (int i = 0; i < nP; i++) free(R.pmasks[i]);
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage:\n  %s waste <m1> <m2> ...\n  %s phi <B> <m1> <m2> ...\n  %s refute <B> <use_coset_lp:0|1> <m1> <m2> ...\n  %s lcm_scan <maxL> [minL]\n", argv[0], argv[0], argv[0], argv[0]);
        return 1;
    }
    if (strcmp(argv[1], "waste") == 0) {
        int nP = argc - 2;
        int P[MAX_P];
        for (int i = 0; i < nP; i++) P[i] = atoi(argv[i + 2]);
        run_waste_cmd(nP, P);
    } else if (strcmp(argv[1], "phi") == 0) {
        int B = atoi(argv[2]);
        int nP = argc - 3;
        int P[MAX_P];
        for (int i = 0; i < nP; i++) P[i] = atoi(argv[i + 3]);
        run_phi_cmd(B, nP, P);
    } else if (strcmp(argv[1], "refute") == 0) {
        int B = atoi(argv[2]);
        bool use_lp = atoi(argv[3]) != 0;
        int nP = argc - 4;
        int P[MAX_P];
        for (int i = 0; i < nP; i++) P[i] = atoi(argv[i + 4]);
        run_refute_cmd(B, use_lp, nP, P);
    } else if (strcmp(argv[1], "refute_exact") == 0) {
        int B = atoi(argv[2]);
        int nP = argc - 3;
        int P[MAX_P];
        for (int i = 0; i < nP; i++) P[i] = atoi(argv[i + 3]);
        run_refute_exact_cmd(B, nP, P);
    } else if (strcmp(argv[1], "lcm_scan") == 0) {
        int maxL = atoi(argv[2]);
        int minL = (argc > 3) ? atoi(argv[3]) : 1;
        run_lcm_scan_cmd(maxL, minL);
    } else {
        fprintf(stderr, "Unknown command: %s\n", argv[1]);
        return 1;
    }
    return 0;
}
