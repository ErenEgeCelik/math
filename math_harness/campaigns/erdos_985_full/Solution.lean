/-!
# Erdős Problem #985 (Full Finite Base): All 405 Odd Primes `3 ≤ p ≤ 2791`

Self-contained, zero-Mathlib Lean 4.37.1 formalization certifying that EVERY odd prime
`3 ≤ p ≤ 2791` (all 405 odd primes in the finite base below the GRH character-sum threshold)
admits a prime primitive root `q < p`.

Architecture:
1. Pure structural-recursion modular exponentiation (`powMod`), trial-division primality
   checker (`isPrimeCheck`), complete prime-factorization verifier (`hasValidPrimeFactors`),
   primitive-root certificate verifier (`isPrimRootCert`), and contiguous interval verifier
   (`allOddPrimesInRangeCovered`).
2. Seven contiguous witness tables `witnesses_1` .. `witnesses_7` partitioning `[3, 2791]`
   into 7 balanced intervals of 53–61 odd primes each (0 gaps, 0 overlaps).
3. Seven kernel-checked `by decide` interval certificates (`erdos985_range_1` ..
   `erdos985_range_7`), ZERO `native_decide`, ZERO `sorry`, ZERO Mathlib.
4. Pure structural soundness (`certified_of_range_covered`) and interval gluing
   (`range_glue`) combining all 7 chunks into the unified theorem
   `erdos985_all_odd_primes_le_2791`.
-/

namespace Erdos985Full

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
def hasWitnessFor : List (Nat × Nat × List Nat) → Nat → Bool
  | [], _ => false
  | w :: ws, n => if w.1 = n then true else hasWitnessFor ws n

/-- Checks every witness `(p, q, fs)` in `ws` passes `isPrimRootCert`. -/
def allCertsValid : List (Nat × Nat × List Nat) → Bool
  | [] => true
  | w :: ws =>
    if isPrimRootCert w.1 w.2.1 w.2.2 = true then allCertsValid ws else false

/-- Checks that if `n` is an odd prime, it appears in `ws`. -/
def checkOddPrime (ws : List (Nat × Nat × List Nat)) (n : Nat) : Bool :=
  if n % 2 = 1 then
    if isPrimeCheck n = true then hasWitnessFor ws n else true
  else true

/-- Checks every odd prime `n` with `lo ≤ n < lo + count` appears in `ws`. -/
def allOddPrimesFrom (lo : Nat) : Nat → List (Nat × Nat × List Nat) → Bool
  | 0, _ => true
  | count + 1, ws =>
    if checkOddPrime ws (lo + count) = true then
      allOddPrimesFrom lo count ws
    else false

/-- Complete interval certificate: all entries in `ws` pass `isPrimRootCert`,
    AND every odd prime `n` with `lo ≤ n ≤ hi` appears in `ws`. -/
def allOddPrimesInRangeCovered (lo hi : Nat) (ws : List (Nat × Nat × List Nat)) : Bool :=
  if allCertsValid ws = true then allOddPrimesFrom lo (hi + 1 - lo) ws else false

/-! ## 2. Exact 7-Chunk Witness Tables for All 405 Odd Primes `3 ≤ p ≤ 2791` -/

/-- Exact witnesses for Chunk 1: all 61 odd primes in `[3, 300]`. -/
def witnesses_1 : List (Nat × Nat × List Nat) := [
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

/-- Exact witnesses for Chunk 2: all 56 odd primes in `[301, 650]`. -/
def witnesses_2 : List (Nat × Nat × List Nat) := [
  (307, 5, [2, 3, 17]),
  (311, 17, [2, 5, 31]),
  (313, 17, [2, 3, 13]),
  (317, 2, [2, 79]),
  (331, 3, [2, 3, 5, 11]),
  (337, 19, [2, 3, 7]),
  (347, 2, [2, 173]),
  (349, 2, [2, 3, 29]),
  (353, 3, [2, 11]),
  (359, 7, [2, 179]),
  (367, 11, [2, 3, 61]),
  (373, 2, [2, 3, 31]),
  (379, 2, [2, 3, 7]),
  (383, 5, [2, 191]),
  (389, 2, [2, 97]),
  (397, 5, [2, 3, 11]),
  (401, 3, [2, 5]),
  (409, 29, [2, 3, 17]),
  (419, 2, [2, 11, 19]),
  (421, 2, [2, 3, 5, 7]),
  (431, 7, [2, 5, 43]),
  (433, 5, [2, 3]),
  (439, 17, [2, 3, 73]),
  (443, 2, [2, 13, 17]),
  (449, 3, [2, 7]),
  (457, 13, [2, 3, 19]),
  (461, 2, [2, 5, 23]),
  (463, 3, [2, 3, 7, 11]),
  (467, 2, [2, 233]),
  (479, 13, [2, 239]),
  (487, 3, [2, 3]),
  (491, 2, [2, 5, 7]),
  (499, 7, [2, 3, 83]),
  (503, 5, [2, 251]),
  (509, 2, [2, 127]),
  (521, 3, [2, 5, 13]),
  (523, 2, [2, 3, 29]),
  (541, 2, [2, 3, 5]),
  (547, 2, [2, 3, 7, 13]),
  (557, 2, [2, 139]),
  (563, 2, [2, 281]),
  (569, 3, [2, 71]),
  (571, 3, [2, 3, 5, 19]),
  (577, 5, [2, 3]),
  (587, 2, [2, 293]),
  (593, 3, [2, 37]),
  (599, 7, [2, 13, 23]),
  (601, 7, [2, 3, 5]),
  (607, 3, [2, 3, 101]),
  (613, 2, [2, 3, 17]),
  (617, 3, [2, 7, 11]),
  (619, 2, [2, 3, 103]),
  (631, 3, [2, 3, 5, 7]),
  (641, 3, [2, 5]),
  (643, 11, [2, 3, 107]),
  (647, 5, [2, 17, 19])
]

/-- Exact witnesses for Chunk 3: all 58 odd primes in `[651, 1050]`. -/
def witnesses_3 : List (Nat × Nat × List Nat) := [
  (653, 2, [2, 163]),
  (659, 2, [2, 7, 47]),
  (661, 2, [2, 3, 5, 11]),
  (673, 5, [2, 3, 7]),
  (677, 2, [2, 13]),
  (683, 5, [2, 11, 31]),
  (691, 3, [2, 3, 5, 23]),
  (701, 2, [2, 5, 7]),
  (709, 2, [2, 3, 59]),
  (719, 11, [2, 359]),
  (727, 5, [2, 3, 11]),
  (733, 7, [2, 3, 61]),
  (739, 3, [2, 3, 41]),
  (743, 5, [2, 7, 53]),
  (751, 3, [2, 3, 5]),
  (757, 2, [2, 3, 7]),
  (761, 7, [2, 5, 19]),
  (769, 11, [2, 3]),
  (773, 2, [2, 193]),
  (787, 2, [2, 3, 131]),
  (797, 2, [2, 199]),
  (809, 3, [2, 101]),
  (811, 3, [2, 3, 5]),
  (821, 2, [2, 5, 41]),
  (823, 3, [2, 3, 137]),
  (827, 2, [2, 7, 59]),
  (829, 2, [2, 3, 23]),
  (839, 11, [2, 419]),
  (853, 2, [2, 3, 71]),
  (857, 3, [2, 107]),
  (859, 2, [2, 3, 11, 13]),
  (863, 5, [2, 431]),
  (877, 2, [2, 3, 73]),
  (881, 3, [2, 5, 11]),
  (883, 2, [2, 3, 7]),
  (887, 5, [2, 443]),
  (907, 2, [2, 3, 151]),
  (911, 17, [2, 5, 7, 13]),
  (919, 7, [2, 3, 17]),
  (929, 3, [2, 29]),
  (937, 5, [2, 3, 13]),
  (941, 2, [2, 5, 47]),
  (947, 2, [2, 11, 43]),
  (953, 3, [2, 7, 17]),
  (967, 5, [2, 3, 7, 23]),
  (971, 11, [2, 5, 97]),
  (977, 3, [2, 61]),
  (983, 5, [2, 491]),
  (991, 7, [2, 3, 5, 11]),
  (997, 7, [2, 3, 83]),
  (1009, 11, [2, 3, 7]),
  (1013, 3, [2, 11, 23]),
  (1019, 2, [2, 509]),
  (1021, 31, [2, 3, 5, 17]),
  (1031, 37, [2, 5, 103]),
  (1033, 5, [2, 3, 43]),
  (1039, 3, [2, 3, 173]),
  (1049, 3, [2, 131])
]

/-- Exact witnesses for Chunk 4: all 53 odd primes in `[1051, 1450]`. -/
def witnesses_4 : List (Nat × Nat × List Nat) := [
  (1051, 7, [2, 3, 5, 7]),
  (1061, 2, [2, 5, 53]),
  (1063, 3, [2, 3, 59]),
  (1069, 7, [2, 3, 89]),
  (1087, 3, [2, 3, 181]),
  (1091, 2, [2, 5, 109]),
  (1093, 5, [2, 3, 7, 13]),
  (1097, 3, [2, 137]),
  (1103, 5, [2, 19, 29]),
  (1109, 2, [2, 277]),
  (1117, 2, [2, 3, 31]),
  (1123, 2, [2, 3, 11, 17]),
  (1129, 11, [2, 3, 47]),
  (1151, 17, [2, 5, 23]),
  (1153, 5, [2, 3]),
  (1163, 5, [2, 7, 83]),
  (1171, 2, [2, 3, 5, 13]),
  (1181, 7, [2, 5, 59]),
  (1187, 2, [2, 593]),
  (1193, 3, [2, 149]),
  (1201, 11, [2, 3, 5]),
  (1213, 2, [2, 3, 101]),
  (1217, 3, [2, 19]),
  (1223, 5, [2, 13, 47]),
  (1229, 2, [2, 307]),
  (1231, 3, [2, 3, 5, 41]),
  (1237, 2, [2, 3, 103]),
  (1249, 7, [2, 3, 13]),
  (1259, 2, [2, 17, 37]),
  (1277, 2, [2, 11, 29]),
  (1279, 3, [2, 3, 71]),
  (1283, 2, [2, 641]),
  (1289, 11, [2, 7, 23]),
  (1291, 2, [2, 3, 5, 43]),
  (1297, 17, [2, 3]),
  (1301, 2, [2, 5, 13]),
  (1303, 7, [2, 3, 7, 31]),
  (1307, 2, [2, 653]),
  (1319, 13, [2, 659]),
  (1321, 13, [2, 3, 5, 11]),
  (1327, 3, [2, 3, 13, 17]),
  (1361, 3, [2, 5, 17]),
  (1367, 5, [2, 683]),
  (1373, 2, [2, 7]),
  (1381, 2, [2, 3, 5, 23]),
  (1399, 13, [2, 3, 233]),
  (1409, 3, [2, 11]),
  (1423, 3, [2, 3, 79]),
  (1427, 2, [2, 23, 31]),
  (1429, 11, [2, 3, 7, 17]),
  (1433, 3, [2, 179]),
  (1439, 7, [2, 719]),
  (1447, 3, [2, 3, 241])
]

/-- Exact witnesses for Chunk 5: all 61 odd primes in `[1451, 1900]`. -/
def witnesses_5 : List (Nat × Nat × List Nat) := [
  (1451, 2, [2, 5, 29]),
  (1453, 2, [2, 3, 11]),
  (1459, 3, [2, 3]),
  (1471, 7, [2, 3, 5, 7]),
  (1481, 3, [2, 5, 37]),
  (1483, 2, [2, 3, 13, 19]),
  (1487, 5, [2, 743]),
  (1489, 29, [2, 3, 31]),
  (1493, 2, [2, 373]),
  (1499, 2, [2, 7, 107]),
  (1511, 11, [2, 5, 151]),
  (1523, 2, [2, 761]),
  (1531, 2, [2, 3, 5, 17]),
  (1543, 5, [2, 3, 257]),
  (1549, 2, [2, 3, 43]),
  (1553, 3, [2, 97]),
  (1559, 19, [2, 19, 41]),
  (1567, 3, [2, 3, 29]),
  (1571, 2, [2, 5, 157]),
  (1579, 3, [2, 3, 263]),
  (1583, 5, [2, 7, 113]),
  (1597, 11, [2, 3, 7, 19]),
  (1601, 3, [2, 5]),
  (1607, 5, [2, 11, 73]),
  (1609, 7, [2, 3, 67]),
  (1613, 3, [2, 13, 31]),
  (1619, 2, [2, 809]),
  (1621, 2, [2, 3, 5]),
  (1627, 3, [2, 3, 271]),
  (1637, 2, [2, 409]),
  (1657, 11, [2, 3, 23]),
  (1663, 3, [2, 3, 277]),
  (1667, 2, [2, 7, 17]),
  (1669, 2, [2, 3, 139]),
  (1693, 2, [2, 3, 47]),
  (1697, 3, [2, 53]),
  (1699, 3, [2, 3, 283]),
  (1709, 3, [2, 7, 61]),
  (1721, 3, [2, 5, 43]),
  (1723, 3, [2, 3, 7, 41]),
  (1733, 2, [2, 433]),
  (1741, 2, [2, 3, 5, 29]),
  (1747, 2, [2, 3, 97]),
  (1753, 7, [2, 3, 73]),
  (1759, 7, [2, 3, 293]),
  (1777, 5, [2, 3, 37]),
  (1783, 11, [2, 3, 11]),
  (1787, 2, [2, 19, 47]),
  (1789, 19, [2, 3, 149]),
  (1801, 11, [2, 3, 5]),
  (1811, 41, [2, 5, 181]),
  (1823, 5, [2, 911]),
  (1831, 3, [2, 3, 5, 61]),
  (1847, 5, [2, 13, 71]),
  (1861, 2, [2, 3, 5, 31]),
  (1867, 2, [2, 3, 311]),
  (1871, 19, [2, 5, 11, 17]),
  (1873, 37, [2, 3, 13]),
  (1877, 2, [2, 7, 67]),
  (1879, 11, [2, 3, 313]),
  (1889, 3, [2, 59])
]

/-- Exact witnesses for Chunk 6: all 58 odd primes in `[1901, 2350]`. -/
def witnesses_6 : List (Nat × Nat × List Nat) := [
  (1901, 2, [2, 5, 19]),
  (1907, 2, [2, 953]),
  (1913, 3, [2, 239]),
  (1931, 2, [2, 5, 193]),
  (1933, 5, [2, 3, 7, 23]),
  (1949, 2, [2, 487]),
  (1951, 3, [2, 3, 5, 13]),
  (1973, 2, [2, 17, 29]),
  (1979, 2, [2, 23, 43]),
  (1987, 2, [2, 3, 331]),
  (1993, 5, [2, 3, 83]),
  (1997, 2, [2, 499]),
  (1999, 3, [2, 3, 37]),
  (2003, 5, [2, 7, 11, 13]),
  (2011, 3, [2, 3, 5, 67]),
  (2017, 5, [2, 3, 7]),
  (2027, 2, [2, 1013]),
  (2029, 2, [2, 3, 13]),
  (2039, 7, [2, 1019]),
  (2053, 2, [2, 3, 19]),
  (2063, 5, [2, 1031]),
  (2069, 2, [2, 11, 47]),
  (2081, 3, [2, 5, 13]),
  (2083, 2, [2, 3, 347]),
  (2087, 5, [2, 7, 149]),
  (2089, 7, [2, 3, 29]),
  (2099, 2, [2, 1049]),
  (2111, 7, [2, 5, 211]),
  (2113, 5, [2, 3, 11]),
  (2129, 3, [2, 7, 19]),
  (2131, 2, [2, 3, 5, 71]),
  (2137, 23, [2, 3, 89]),
  (2141, 2, [2, 5, 107]),
  (2143, 3, [2, 3, 7, 17]),
  (2153, 3, [2, 269]),
  (2161, 23, [2, 3, 5]),
  (2179, 7, [2, 3, 11]),
  (2203, 5, [2, 3, 367]),
  (2207, 5, [2, 1103]),
  (2213, 2, [2, 7, 79]),
  (2221, 2, [2, 3, 5, 37]),
  (2237, 2, [2, 13, 43]),
  (2239, 3, [2, 3, 373]),
  (2243, 2, [2, 19, 59]),
  (2251, 7, [2, 3, 5]),
  (2267, 2, [2, 11, 103]),
  (2269, 2, [2, 3, 7]),
  (2273, 3, [2, 71]),
  (2281, 7, [2, 3, 5, 19]),
  (2287, 19, [2, 3, 127]),
  (2293, 2, [2, 3, 191]),
  (2297, 5, [2, 7, 41]),
  (2309, 2, [2, 577]),
  (2311, 3, [2, 3, 5, 7, 11]),
  (2333, 2, [2, 11, 53]),
  (2339, 2, [2, 7, 167]),
  (2341, 7, [2, 3, 5, 13]),
  (2347, 3, [2, 3, 17, 23])
]

/-- Exact witnesses for Chunk 7: all 58 odd primes in `[2351, 2791]`. -/
def witnesses_7 : List (Nat × Nat × List Nat) := [
  (2351, 13, [2, 5, 47]),
  (2357, 2, [2, 19, 31]),
  (2371, 2, [2, 3, 5, 79]),
  (2377, 5, [2, 3, 11]),
  (2381, 3, [2, 5, 7, 17]),
  (2383, 5, [2, 3, 397]),
  (2389, 2, [2, 3, 199]),
  (2393, 3, [2, 13, 23]),
  (2399, 11, [2, 11, 109]),
  (2411, 17, [2, 5, 241]),
  (2417, 3, [2, 151]),
  (2423, 5, [2, 7, 173]),
  (2437, 2, [2, 3, 7, 29]),
  (2441, 11, [2, 5, 61]),
  (2447, 5, [2, 1223]),
  (2459, 2, [2, 1229]),
  (2467, 2, [2, 3, 137]),
  (2473, 5, [2, 3, 103]),
  (2477, 2, [2, 619]),
  (2503, 3, [2, 3, 139]),
  (2521, 17, [2, 3, 5, 7]),
  (2531, 2, [2, 5, 11, 23]),
  (2539, 2, [2, 3, 47]),
  (2543, 5, [2, 31, 41]),
  (2549, 2, [2, 7, 13]),
  (2551, 19, [2, 3, 5, 17]),
  (2557, 2, [2, 3, 71]),
  (2579, 2, [2, 1289]),
  (2591, 7, [2, 5, 7, 37]),
  (2593, 7, [2, 3]),
  (2609, 3, [2, 163]),
  (2617, 5, [2, 3, 109]),
  (2621, 2, [2, 5, 131]),
  (2633, 3, [2, 7, 47]),
  (2647, 3, [2, 3, 7]),
  (2657, 3, [2, 83]),
  (2659, 2, [2, 3, 443]),
  (2663, 5, [2, 11]),
  (2671, 7, [2, 3, 5, 89]),
  (2677, 2, [2, 3, 223]),
  (2683, 2, [2, 3, 149]),
  (2687, 5, [2, 17, 79]),
  (2689, 19, [2, 3, 7]),
  (2693, 2, [2, 673]),
  (2699, 2, [2, 19, 71]),
  (2707, 2, [2, 3, 11, 41]),
  (2711, 7, [2, 5, 271]),
  (2713, 5, [2, 3, 113]),
  (2719, 3, [2, 3, 151]),
  (2729, 3, [2, 11, 31]),
  (2731, 3, [2, 3, 5, 7, 13]),
  (2741, 2, [2, 5, 137]),
  (2749, 13, [2, 3, 229]),
  (2753, 3, [2, 43]),
  (2767, 3, [2, 3, 461]),
  (2777, 3, [2, 347]),
  (2789, 2, [2, 17, 41]),
  (2791, 53, [2, 3, 5, 31])
]

/-! ## 3. Structural Soundness & Interval Gluing Theorems -/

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

private theorem witness_cert_of_valid (ws : List (Nat × Nat × List Nat)) (p : Nat)
    (hvalid : allCertsValid ws = true) (hhas : hasWitnessFor ws p = true) :
    ∃ q fs, isPrimRootCert p q fs = true := by
  induction ws with
  | nil =>
    unfold hasWitnessFor at hhas
    cases hhas
  | cons w ws ih =>
    unfold allCertsValid at hvalid
    unfold hasWitnessFor at hhas
    split at hvalid
    · rename_i hcert
      split at hhas
      · rename_i heq
        rw [← heq]
        exact ⟨w.2.1, w.2.2, hcert⟩
      · exact ih hvalid hhas
    · cases hvalid

private theorem hasWitness_of_allOddPrimesFrom (lo count : Nat) (ws : List (Nat × Nat × List Nat))
    (hcov : allOddPrimesFrom lo count ws = true)
    (p : Nat) (hlo : lo ≤ p) (hhi : p < lo + count)
    (hodd : p % 2 = 1) (hprime : isPrimeCheck p = true) :
    hasWitnessFor ws p = true := by
  induction count with
  | zero =>
    omega
  | succ k ih =>
    unfold allOddPrimesFrom at hcov
    split at hcov
    · rename_i hok
      have hsplit : p = lo + k ∨ p < lo + k := by omega
      cases hsplit with
      | inl heq =>
        rw [heq] at hodd hprime ⊢
        simp [checkOddPrime, hodd, hprime] at hok
        exact hok
      | inr hlt =>
        exact ih hcov hlt
    · cases hcov

theorem certified_of_range_covered (lo hi : Nat) (ws : List (Nat × Nat × List Nat))
    (hcov : allOddPrimesInRangeCovered lo hi ws = true)
    (p : Nat) (hlo : lo ≤ p) (hhi : p ≤ hi)
    (hodd : p % 2 = 1) (hprime : isPrimeCheck p = true) :
    ∃ q fs, isPrimRootCert p q fs = true := by
  unfold allOddPrimesInRangeCovered at hcov
  split at hcov
  · rename_i hvalid
    have hlt : p < lo + (hi + 1 - lo) := by omega
    have hhas : hasWitnessFor ws p = true :=
      hasWitness_of_allOddPrimesFrom lo (hi + 1 - lo) ws hcov p hlo hlt hodd hprime
    exact witness_cert_of_valid ws p hvalid hhas
  · cases hcov

theorem range_glue (a b c : Nat) (ws1 ws2 : List (Nat × Nat × List Nat))
    (h1 : allOddPrimesInRangeCovered a b ws1 = true)
    (h2 : allOddPrimesInRangeCovered (b + 1) c ws2 = true) :
    ∀ p, a ≤ p → p ≤ c → p % 2 = 1 → isPrimeCheck p = true →
      ∃ q fs, isPrimRootCert p q fs = true := by
  intro p ha hc hodd hprime
  have hsplit : p ≤ b ∨ b + 1 ≤ p := by omega
  cases hsplit with
  | inl hle => exact certified_of_range_covered a b ws1 h1 p ha hle hodd hprime
  | inr hge => exact certified_of_range_covered (b + 1) c ws2 h2 p hge hc hodd hprime

/-! ## 4. Kernel-Checked 7-Chunk Certificates & Unified Theorem (`3 ≤ p ≤ 2791`) -/

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem erdos985_range_1 : allOddPrimesInRangeCovered 3 300 witnesses_1 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem erdos985_range_2 : allOddPrimesInRangeCovered 301 650 witnesses_2 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem erdos985_range_3 : allOddPrimesInRangeCovered 651 1050 witnesses_3 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem erdos985_range_4 : allOddPrimesInRangeCovered 1051 1450 witnesses_4 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem erdos985_range_5 : allOddPrimesInRangeCovered 1451 1900 witnesses_5 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem erdos985_range_6 : allOddPrimesInRangeCovered 1901 2350 witnesses_6 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem erdos985_range_7 : allOddPrimesInRangeCovered 2351 2791 witnesses_7 = true := by decide

theorem erdos985_all_odd_primes_le_2791 :
    ∀ p, 3 ≤ p → p ≤ 2791 → p % 2 = 1 → isPrimeCheck p = true →
      ∃ q fs, isPrimRootCert p q fs = true := by
  intro p hlo hhi hodd hprime
  have hsplit1 : p ≤ 650 ∨ 651 ≤ p := by omega
  cases hsplit1 with
  | inl h650 =>
    exact range_glue 3 300 650 witnesses_1 witnesses_2 erdos985_range_1 erdos985_range_2 p hlo h650 hodd hprime
  | inr h651 =>
    have hsplit2 : p ≤ 1450 ∨ 1451 ≤ p := by omega
    cases hsplit2 with
    | inl h1450 =>
      exact range_glue 651 1050 1450 witnesses_3 witnesses_4 erdos985_range_3 erdos985_range_4 p h651 h1450 hodd hprime
    | inr h1451 =>
      have hsplit3 : p ≤ 2350 ∨ 2351 ≤ p := by omega
      cases hsplit3 with
      | inl h2350 =>
        exact range_glue 1451 1900 2350 witnesses_5 witnesses_6 erdos985_range_5 erdos985_range_6 p h1451 h2350 hodd hprime
      | inr h2351 =>
        exact certified_of_range_covered 2351 2791 witnesses_7 erdos985_range_7 p h2351 hhi hodd hprime

end Erdos985Full
