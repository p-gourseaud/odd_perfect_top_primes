module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Divisors
import Proofs.TopTwoPrimes
import Proofs.TopThreePrimes

/-!
# Solution — Unconditional Exponent Breakthroughs on the Top Prime Factors of Odd Perfect Numbers

Discharges all four theorems of `Challenge.lean` using only standard axioms
`[propext, Quot.sound, Classical.choice]` and pure `ℕ` arithmetic (no real numbers, no
external assumptions).
-/

public section

theorem odd_perfect_top_two_primes_prod_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (((n.primeFactors.sort (· ≥ ·)).getD 0 0) *
     ((n.primeFactors.sort (· ≥ ·)).getD 1 0)) ^ 25 < 2 ^ 25 * n ^ 12 :=
  Proofs.odd_perfect_top_two_primes_prod_lt n hodd hperf

theorem odd_perfect_top_three_primes_prod_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (((n.primeFactors.sort (· ≥ ·)).getD 0 0) *
     ((n.primeFactors.sort (· ≥ ·)).getD 1 0) *
     ((n.primeFactors.sort (· ≥ ·)).getD 2 0)) ^ 50 < 2 ^ 50 * n ^ 29 :=
  Proofs.odd_perfect_top_three_primes_prod_lt n hodd hperf

theorem odd_perfect_sqfree_gen_largest_prime_lt (n p m q : ℕ) (hodd : Odd n)
    (hperf : Nat.Perfect n) (hp : p.Prime) (hcop : Nat.Coprime p m)
    (hn_eq : n = p * m ^ 2) (hq : q ∈ m.primeFactors) (he1 : m.factorization q = 1)
    (hp_dvd : p ∣ q ^ 2 + q + 1) :
    ((n.primeFactors.sort (· ≥ ·)).getD 0 0) ^ 25 < 2 ^ 25 * n ^ 8 :=
  Proofs.odd_perfect_sqfree_gen_largest_prime_lt n p m q hodd hperf hp hcop hn_eq hq he1 hp_dvd

theorem descartesSpoof_violates_sqfree_gen_8_25 :
    2 ^ 25 * (198585576189 : ℕ) ^ 8 < 22021 ^ 25 ∧
    ¬ Nat.Prime 22021 ∧
    ∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ (q ^ 2 + q + 1)) :=
  Proofs.descartesSpoof_violates_sqfree_gen_8_25

end
