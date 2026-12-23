module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Divisors

/-!
# Challenge — Unconditional Upper Bounds on the Largest Prime Factors of Odd Perfect Numbers

Minimal, human-auditable statement surface for Palomar Registry verification (`lake comparator`).
Contains **zero** custom definitions: uses exclusively standard Mathlib definitions
`Nat.Perfect`, `Odd`, `Nat.primeFactors`, `Finset.sort`, `List.getD`, `Nat.Prime`,
`Nat.Coprime`, and `Nat.factorization`.

Here `(n.primeFactors.sort (· ≥ ·)).getD 0 0 = P₁(n)`,
`(n.primeFactors.sort (· ≥ ·)).getD 1 0 = P₂(n)`, and
`(n.primeFactors.sort (· ≥ ·)).getD 2 0 = P₃(n)` denote the three largest distinct prime
factors of `n` in strictly decreasing order.

**Effective domain**: Mathlib's `Nat.Perfect n` requires `0 < n` (`σ(n) = 2 n`). Under
`Odd n ∧ Nat.Perfect n`, Sylvester's theorem (proved internally in `Proofs/SylvesterOmega.lean`)
forces `5 ≤ n.primeFactors.card`, so `n.primeFactors.sort (· ≥ ·)` has length at least `5` and
the defaulted lookups `.getD 0 0`, `.getD 1 0`, `.getD 2 0` never fall back to `0` (they yield
strictly decreasing odd primes `P₁(n) > P₂(n) > P₃(n) ≥ 3`). In Theorem 3,
`Odd n ∧ Nat.Perfect n ∧ p.Prime ∧ Nat.Coprime p m ∧ n = p * m ^ 2` uniquely identifies `p` as
Euler's special prime with exponent `α = 1`, and `q ∈ m.primeFactors` implies
`q.Prime ∧ q ∣ m ∧ m ≠ 0`, excluding all defaulted cases of `m.factorization q`.
-/

public section

namespace OddPerfectTopPrimes

/-- **Theorem 1 (Unconditional `P₁(n) * P₂(n)` bound, exponent `12 / 25 = 0.48`)**:
For every odd perfect number `n`, `(P₁(n) * P₂(n)) ^ 25 < 2 ^ 25 * n ^ 12`.
Unconditionally lowers the exponent of Zelinsky (*Int. J. Number Theory* 15(6), 2019:
`P₁(n) * P₂(n) < 6 ^ (1 / 4) * n ^ (1 / 2)`) from `1 / 2` to `12 / 25` (strictly sharper for
every `n ≥ 211159`). -/
theorem odd_perfect_top_two_primes_prod_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (((n.primeFactors.sort (· ≥ ·)).getD 0 0) *
     ((n.primeFactors.sort (· ≥ ·)).getD 1 0)) ^ 25 < 2 ^ 25 * n ^ 12 := by
  sorry

/-- **Theorem 2 (Unconditional `P₁(n) * P₂(n) * P₃(n)` bound, exponent `29 / 50 = 0.58`)**:
For every odd perfect number `n`, `(P₁(n) * P₂(n) * P₃(n)) ^ 50 < 2 ^ 50 * n ^ 29`.
Unconditionally lowers the exponent of Bibby–Vyncke–Zelinsky (*Integers* 21, #A115, 2021:
`P₁(n) * P₂(n) * P₃(n) < (2 * n) ^ (3 / 5)`) from `3 / 5` to `29 / 50` (strictly sharper for
every `n > 2 ^ 20 = 1048576`). -/
theorem odd_perfect_top_three_primes_prod_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (((n.primeFactors.sort (· ≥ ·)).getD 0 0) *
     ((n.primeFactors.sort (· ≥ ·)).getD 1 0) *
     ((n.primeFactors.sort (· ≥ ·)).getD 2 0)) ^ 50 < 2 ^ 50 * n ^ 29 := by
  sorry

/-- **Theorem 3 (Sub-`1 / 3` largest prime factor bound under a squarefree Euler generator,
exponent `8 / 25 = 0.32 < 1 / 3`)**:
For every odd perfect number `n = p * m ^ 2` with `p` prime, `Nat.Coprime p m`, and a prime
factor `q ∈ m.primeFactors` satisfying `m.factorization q = 1` and `p ∣ q ^ 2 + q + 1`,
we have `P₁(n) ^ 25 < 2 ^ 25 * n ^ 8`, lowering the Acquaah–Konyagin (*Int. J. Number Theory*
8(6), 2012: `P₁(n) < (3 * n) ^ (1 / 3)`) exponent from `1 / 3` to `8 / 25` (strictly sharper
for every `n ≥ 44588032274`). -/
theorem odd_perfect_sqfree_gen_largest_prime_lt (n p m q : ℕ) (hodd : Odd n)
    (hperf : Nat.Perfect n) (hp : p.Prime) (hcop : Nat.Coprime p m)
    (hn_eq : n = p * m ^ 2) (hq : q ∈ m.primeFactors) (he1 : m.factorization q = 1)
    (hp_dvd : p ∣ q ^ 2 + q + 1) :
    ((n.primeFactors.sort (· ≥ ·)).getD 0 0) ^ 25 < 2 ^ 25 * n ^ 8 := by
  sorry

end OddPerfectTopPrimes

end
