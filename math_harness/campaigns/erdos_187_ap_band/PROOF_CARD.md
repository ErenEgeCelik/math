# Erdős #187 · Sharp three-term thresholds and finite bands

**Computed** · Lean 4.37.1 checks six targets in `Erdos187APBand` using only
`import Init`. Five are unconditional. The sixth has an explicit van der
Waerden hypothesis. The campaign addresses the structural intermediate
results in category (c).

## What the statements say

Fix a positive integer `a`. Color all integers with two colors. Write
`S = {a, 2a, 3a, a+1, 3a+1}`.

| Target | Scope |
| --- | --- |
| `two_run_avoids_3ap_up_to_3a` | The coloring with two runs of length `2a` per period avoids every monochromatic triple at steps in `[a,3a]`. |
| `forced_3ap_step_le_3a_plus_1` | Every coloring has a monochromatic triple at some step in `S`. The least forcing upper endpoint for steps starting at `a` is therefore `3a+1`. |
| `two_run_avoids_8a_window` | The same coloring avoids the five specified steps on `[0,8a−1]`. |
| `forced_3ap_window_8a_plus_1` | Every coloring contains a triple at one of those steps on `[0,8a]`. |
| `isAdmissible_iff_every_tail_band_forces` | For any length profile `f`, admissibility holds exactly when each positive lower endpoint `D` admits a finite upper endpoint `B` forcing an `f(d)`-term progression at some `D ≤ d ≤ B` in every coloring. |
| `no_universal_upper_envelope` | Assuming `VdW`, for each `h` some nondecreasing admissible `g` violates every bound `g(d) ≤ C(h(d)+1)` with constant natural `C`. |

## Why the argument is uniform

**Computed** · For `a ≥ 3`, residue columns at positions `r + aj` have
length nine for residue zero and eight for all other residues. Avoiding
the first three steps leaves four long words and six short words. Each
initial pair determines a set of reachable pairs of short words. Lean
checks that this set contains the seeds, is closed under every allowed
transition, and has no pair passing both wrap tests. Induction then covers
paths of arbitrary length. Cases `a = 1, 2` use the surviving words directly.

**Computed** · The compactness argument successively fixes integer coordinates
while retaining avoiders for arbitrarily large upper endpoints. Every
candidate progression uses finitely many coordinates, so the limiting
coloring would avoid the entire tail. Conversely, one of the two colors
must occur for unbounded steps. The extra theorem assumes bounded-step
forcing for every fixed length. It dilates those bounds on successive
intervals and takes a running maximum of the selected lengths.

**Hoped** · A growth classification for general profiles still requires
control of forcing bands as `D` increases. The conditional theorem does
not supply a proof of `VdW`.

## Reproduction

Run the following from the repository root with `PROOFLAB_LEAN` set to
the absolute path of the Lean 4.37.1 executable.

```sh
LEAN_NUM_THREADS=2 python3 -B math_harness/harness_gate.py --campaign erdos_187_ap_band
```

The standalone `falsify.py` enumerates the two small windows, computes
the 24 closures independently by a worklist, and checks step and window
sharpness for `1 ≤ a ≤ 64`. The compactness and dilation arguments are
checked in Lean. The manifest pins a complete proof-bearing copy of the
source. Each target uses only `propext`, `Classical.choice`, and `Quot.sound`.
