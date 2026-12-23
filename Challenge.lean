module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Divisors

/-!
# Challenge — Unconditional Exponent Breakthroughs on the Top Prime Factors of Odd Perfect Numbers

Minimal, human-auditable statement surface for Palomar Registry verification (`lake comparator`).
Contains **zero** custom definitions: uses exclusively standard Mathlib definitions
`Nat.Perfect`, `Odd`, `Nat.primeFactors`, `Finset.sort`, `List.getD`, `Nat.Prime`,
`Nat.Coprime`, `Nat.factorization`, and `Finset`.

Here `(n.primeFactors.sort (· ≥ ·)).getD 0 0 = P₁(n)`,
`(n.primeFactors.sort (· ≥ ·)).getD 1 0 = P₂(n)`, and
`(n.primeFactors.sort (· ≥ ·)).getD 2 0 = P₃(n)` denote the three largest distinct prime
factors of `n` in strictly decreasing order.
-/

public section

/-- **Theorem 1 (Unconditional `P₁(n) * P₂(n)` record, exponent `12 / 25 = 0.48`)**:
For every odd perfect number `n`, `(P₁(n) * P₂(n)) ^ 25 < 2 ^ 25 * n ^ 12`.
Unconditionally improves Zelinsky (2019: `P₁(n) * P₂(n) < n ^ (1 / 2)`). -/
theorem odd_perfect_top_two_primes_prod_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (((n.primeFactors.sort (· ≥ ·)).getD 0 0) *
     ((n.primeFactors.sort (· ≥ ·)).getD 1 0)) ^ 25 < 2 ^ 25 * n ^ 12 := by
  sorry

/-- **Theorem 2 (Unconditional `P₁(n) * P₂(n) * P₃(n)` record, exponent `29 / 50 = 0.58`)**:
For every odd perfect number `n`, `(P₁(n) * P₂(n) * P₃(n)) ^ 50 < 2 ^ 50 * n ^ 29`.
Unconditionally improves Bibby–Vyncke–Zelinsky (2021: `P₁(n) * P₂(n) * P₃(n) < 2 * n ^ (3 / 5)`). -/
theorem odd_perfect_top_three_primes_prod_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (((n.primeFactors.sort (· ≥ ·)).getD 0 0) *
     ((n.primeFactors.sort (· ≥ ·)).getD 1 0) *
     ((n.primeFactors.sort (· ≥ ·)).getD 2 0)) ^ 50 < 2 ^ 50 * n ^ 29 := by
  sorry

/-- **Theorem 3 (Sub-`1/3` largest prime factor bound under a squarefree Euler generator,
exponent `8 / 25 = 0.32 < 1 / 3`)**:
For every odd perfect number `n = p * m ^ 2` with `p` prime, `Nat.Coprime p m`, and a prime
factor `q ∈ m.primeFactors` satisfying `m.factorization q = 1` and `p ∣ q ^ 2 + q + 1`,
we have `P₁(n) ^ 25 < 2 ^ 25 * n ^ 8`, strictly breaking the Acquaah–Konyagin (2012) `1 / 3`
barrier. -/
theorem odd_perfect_sqfree_gen_largest_prime_lt (n p m q : ℕ) (hodd : Odd n)
    (hperf : Nat.Perfect n) (hp : p.Prime) (hcop : Nat.Coprime p m)
    (hn_eq : n = p * m ^ 2) (hq : q ∈ m.primeFactors) (he1 : m.factorization q = 1)
    (hp_dvd : p ∣ q ^ 2 + q + 1) :
    ((n.primeFactors.sort (· ≥ ·)).getD 0 0) ^ 25 < 2 ^ 25 * n ^ 8 := by
  sorry

/-- **Theorem 4 (Anti-spoof witness on Descartes' odd spoof)**:
Descartes' odd spoof `198585576189 = 3² · 7² · 11² · 13² · 22021` strictly violates the
`8 / 25` bound at its composite pseudo-Euler factor `22021 = 19² · 61`, which divides none
of `q ^ 2 + q + 1` for `q ∈ {3, 7, 11, 13}`. -/
theorem descartesSpoof_violates_sqfree_gen_8_25 :
    2 ^ 25 * (198585576189 : ℕ) ^ 8 < 22021 ^ 25 ∧
    ¬ Nat.Prime 22021 ∧
    ∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ (q ^ 2 + q + 1)) := by
  sorry

end
