# Erdős #273 · Distinct covers with 11-smooth moduli

**Obstruction** · The Lean statement excludes a finite covering system of
distinct moduli of the form `p − 1` for primes `p ≥ 5` when every modulus is
a product of powers of 2, 3, 5, 7 and 11. There is no upper bound on the
common period or on these exponents. This addresses a restricted family
of Erdős problem #273, category (a). A cover of all integers would in
particular cover the natural numbers used in the statement.

## Kernel targets

The namespace is `Erdos273ElevenSmooth`. All five statements use only
`import Init`. The manifest pins a complete proof-bearing copy of the source.

| Theorem | Conclusion |
| --- | --- |
| `erdos273_modulus_even` | Every allowed modulus is even. |
| `covering_reciprocal_sum_ge_one` | For a common multiple M of the moduli, the sum of M/m is at least M. |
| `eleven_smooth_box_tail_bound` | For any numerator M, the sum of floor(M/m) over a distinct list of even 11-smooth moduli outside the box is at most M times the geometric tail bound below. |
| `parity_dual_covering_ineq` | At any positive even period L divisible by the core moduli, arbitrary nonnegative integer weights give a necessary inequality on the remaining classes. |
| `no_11smooth_erdos273_covering` | The covering, distinctness, prime-successor and smoothness hypotheses together imply a contradiction. |

## How the certificate works

**Computed** · The exponent ranges are 1 through 11 for 2, 0 through 7
for 3, 0 through 4 for 5 and 7, and 0 through 3 for 11. The geometric
bound outside these ranges is

```text
(77/32) × (2/2^12 + 1/3^8 + 1/5^5 + 1/7^5 + 1/11^4).
```

The proof splits a finite list into a term without a chosen prime and
terms containing that prime, then inducts on the numerator after division.
This gives the five geometric estimates without infinite sums.

**Computed** · Of 8,800 points, one is below 4 and 6,387 have a checked
proper factor of the successor. The other 2,412 points all receive full
reciprocal cost. They can include composites with no small factor found.
The integer scale is 7,200,000,000,000. Each cost rounds up separately,
and the tail rounds up to 18,858,217,526. There are 24 gcd buckets at
period 720.

**Computed** · The tree branches on 4, 6, 10, 16, 18 and 12 as needed,
then chooses among 40, 30 and 36. A missing modulus can be added without
losing coverage. A translation normalizes the first residue. Subsequent
even translations act independently on the two parities. Lean checks that
each move preserves the earlier residues and reaches a listed child. The
44 internal nodes check 900 residue routes. All 273 leaves violate the
necessary inequality strictly.

Each parity has 360 positions. The encoding uses one base-1024 digit per
position. Intersecting the single-class masks gives the uncovered positions.
Reduction modulo `1024^g − 1` collects them by residue modulo g, with no
carry. A high-bit test verifies a proposed upper bound simultaneously in
all digits. A failed hint falls back to the exact maximum. The mask formula,
the digit argument and the implication from the checked tree to the final
theorem are all checked in Lean.

## Reproduction

With `PROOFLAB_LEAN` set to the absolute Lean 4.37.1 executable, run from
the repository root.

```sh
LEAN_NUM_THREADS=3 python3 -B math_harness/harness_gate.py --campaign erdos_273_11smooth_cover
```

The standalone `falsify.py` uses direct counters and exact fractions.
It also tests the covering inequality on a cover allowing modulus 2.
The optional `--emit-lean` flag regenerates the box witnesses, buckets,
hints and tree on standard output. The audit dependencies are
`propext`, `Classical.choice` and `Quot.sound`.

## Scope

**Hoped** · Extending the argument to 13-smooth moduli requires a further
bound or a new certificate. Covers with any prime factor above 11 in a
modulus remain outside this result.
