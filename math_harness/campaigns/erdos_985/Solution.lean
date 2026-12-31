/-!
# Erdős Problem #985: Prime Primitive Roots Below Every Odd Prime

Self-contained, zero-Mathlib Lean 4 formalization of:
1. Pure structural-recursion modular exponentiation (`powMod`), trial-division
   primality checker (`isPrimeCheck`), complete prime-factorization checker
   (`hasValidPrimeFactors`), and primitive-root certificate verifier (`isPrimRootCert`).
2. Structural soundness theorems (`powMod_zero`, `primRoot_cert_lt`,
   `primRoot_cert_prime_q`, `primRoot_cert_fermat`).
3. Kernel-checked completeness certification (`erdos985_complete_le_300`) showing
   that EVERY odd prime `3 ≤ p ≤ 300` (all 61 odd primes in range) admits a
   verified prime primitive root `q < p`.
-/

namespace Erdos985

/-! ## 1. Core Definitions (Pure Structural Recursion for Fast Kernel Reduction) -/

/-- Structural-fuel binary exponentiation `b ^ e mod m`. -/
def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModAux fuel b (e / 2) m
      let sq := (h * h) % m
      if e % 2 = 1 then (sq * (b % m)) % m else sq

/-- Fast modular exponentiation `b ^ e mod m`. -/
def powMod (b e m : Nat) : Nat :=
  powModAux e b e m

/-- Trial division helper checking odd divisors `d, d + 2, ...` with `d * d ≤ n`. -/
def hasNoDivisorFrom : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, n, d =>
    if d * d > n then true
    else if n % d = 0 then false
    else hasNoDivisorFrom fuel n (d + 2)

/-- Deterministic trial-division primality test. -/
def isPrimeCheck (n : Nat) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else hasNoDivisorFrom n n 3

/-- Divide out all powers of `r` (for `r ≥ 2`) from `m`. -/
def stripFactorAux : Nat → Nat → Nat → Nat
  | 0, m, _ => m
  | fuel + 1, m, r =>
    if r < 2 then m
    else if m % r = 0 then stripFactorAux fuel (m / r) r
    else m

/-- Strip all factors of `r` from `m`. -/
def stripFactor (m r : Nat) : Nat :=
  stripFactorAux m m r

/-- Strip all factors listed in `fs` from `m`. -/
def stripAllFactors (m : Nat) : List Nat → Nat
  | [] => m
  | r :: rs => stripAllFactors (stripFactor m r) rs

/-- Verifies `fs` is the complete set of distinct prime factors of `m ≥ 1`. -/
def hasValidPrimeFactors (m : Nat) (fs : List Nat) : Bool :=
  (m != 0) &&
  fs.all (fun r => isPrimeCheck r && (m % r == 0)) &&
  (stripAllFactors m fs == 1)

/-- Verifies that `q < p` is a prime primitive root modulo prime `p`, certified by `fs`. -/
def isPrimRootCert (p q : Nat) (fs : List Nat) : Bool :=
  if q < p then
    if isPrimeCheck p = true then
      if isPrimeCheck q = true then
        if hasValidPrimeFactors (p - 1) fs = true then
          if powMod q (p - 1) p = 1 then
            fs.all (fun r => powMod q ((p - 1) / r) p != 1)
          else false
        else false
      else false
    else false
  else false

/-- Checks whether `n` appears as the prime `p` in the witness list `ws`. -/
def hasWitnessFor (ws : List (Nat × Nat × List Nat)) (n : Nat) : Bool :=
  ws.any (fun w => w.1 == n)

/-- Checks every witness `(p, q, fs)` in `ws` passes `isPrimRootCert`. -/
def allCertsValid (ws : List (Nat × Nat × List Nat)) : Bool :=
  ws.all (fun w => isPrimRootCert w.1 w.2.1 w.2.2)

/-- Checks every odd prime `n` with `3 ≤ n ≤ bound` appears in `ws`. -/
def allOddPrimesInRangeAux : Nat → List (Nat × Nat × List Nat) → Bool
  | 0, _ => true
  | n + 1, ws =>
    let cur := n + 1
    let ok :=
      if cur < 3 then true
      else if cur % 2 = 1 then
        if isPrimeCheck cur = true then hasWitnessFor ws cur else true
      else true
    ok && allOddPrimesInRangeAux n ws

/-- Complete range certificate: all entries valid AND every odd prime `≤ bound` covered. -/
def allOddPrimesCovered (bound : Nat) (ws : List (Nat × Nat × List Nat)) : Bool :=
  allCertsValid ws && allOddPrimesInRangeAux bound ws

/-! ## 2. Exact Witness Table for All 61 Odd Primes `3 ≤ p ≤ 300` -/

def witnesses300 : List (Nat × Nat × List Nat) := [
  (3, 2, [2]),
  (5, 2, [2]),
  (7, 3, [2, 3]),
  (11, 2, [2, 5]),
  (13, 2, [2, 3]),
  (17, 3, [2]),
  (19, 2, [2, 3]),
  (23, 5, [2, 11]),
  (29, 2, [2, 7]),
  (31, 3, [2, 3, 5]),
  (37, 2, [2, 3]),
  (41, 7, [2, 5]),
  (43, 3, [2, 3, 7]),
  (47, 5, [2, 23]),
  (53, 2, [2, 13]),
  (59, 2, [2, 29]),
  (61, 2, [2, 3, 5]),
  (67, 2, [2, 3, 11]),
  (71, 7, [2, 5, 7]),
  (73, 5, [2, 3]),
  (79, 3, [2, 3, 13]),
  (83, 2, [2, 41]),
  (89, 3, [2, 11]),
  (97, 5, [2, 3]),
  (101, 2, [2, 5]),
  (103, 5, [2, 3, 17]),
  (107, 2, [2, 53]),
  (109, 11, [2, 3]),
  (113, 3, [2, 7]),
  (127, 3, [2, 3, 7]),
  (131, 2, [2, 5, 13]),
  (137, 3, [2, 17]),
  (139, 2, [2, 3, 23]),
  (149, 2, [2, 37]),
  (151, 7, [2, 3, 5]),
  (157, 5, [2, 3, 13]),
  (163, 2, [2, 3]),
  (167, 5, [2, 83]),
  (173, 2, [2, 43]),
  (179, 2, [2, 89]),
  (181, 2, [2, 3, 5]),
  (191, 19, [2, 5, 19]),
  (193, 5, [2, 3]),
  (197, 2, [2, 7]),
  (199, 3, [2, 3, 11]),
  (211, 2, [2, 3, 5, 7]),
  (223, 3, [2, 3, 37]),
  (227, 2, [2, 113]),
  (229, 7, [2, 3, 19]),
  (233, 3, [2, 29]),
  (239, 7, [2, 7, 17]),
  (241, 7, [2, 3, 5]),
  (251, 11, [2, 5]),
  (257, 3, [2]),
  (263, 5, [2, 131]),
  (269, 2, [2, 67]),
  (271, 43, [2, 3, 5]),
  (277, 5, [2, 3, 23]),
  (281, 3, [2, 5, 7]),
  (283, 3, [2, 3, 47]),
  (293, 2, [2, 73])
]

/-! ## 3. Structural Soundness & Kernel-Certified Completeness Theorems -/

theorem powMod_zero (b m : Nat) : powMod b 0 m = 1 % m := rfl

theorem primRoot_cert_lt (p q : Nat) (fs : List Nat) (h : isPrimRootCert p q fs = true) : q < p := by
  unfold isPrimRootCert at h
  split at h
  · assumption
  · cases h

theorem primRoot_cert_prime_q (p q : Nat) (fs : List Nat) (h : isPrimRootCert p q fs = true) : isPrimeCheck q = true := by
  unfold isPrimRootCert at h
  split at h
  · split at h
    · split at h
      · assumption
      · cases h
    · cases h
  · cases h

theorem primRoot_cert_fermat (p q : Nat) (fs : List Nat) (h : isPrimRootCert p q fs = true) : powMod q (p - 1) p = 1 := by
  unfold isPrimRootCert at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · assumption
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

set_option maxRecDepth 8192 in
theorem erdos985_complete_le_300 : allOddPrimesCovered 300 witnesses300 = true := by decide

end Erdos985
