module

public import Mathlib.Algebra.Squarefree.Basic
public import Proofs.Euler
public import Proofs.SylvesterOmega
import Mathlib.Data.Nat.Squarefree

/-!
# Canonical Parameterization `OddPerfectParams` and `nthLargestPrimeFactor_spec`

Self-contained standalone foundation for the Palomar package `odd_perfect_top_primes`
(zero custom global typeclass instances; imports `Proofs.SylvesterOmega`).
-/

public section

namespace Proofs

open ArithmeticFunction Finset
open scoped sigma

/-- Canonical parameterization `(p, α, s, u, v)` of a hypothetical odd perfect number `n`. -/
structure OddPerfectParams (n : ℕ) where
  p : ℕ
  α : ℕ
  s : ℕ
  u : ℕ
  v : ℕ
  hp_prime : Nat.Prime p
  hs_squarefree : Squarefree s
  hs_pos : 0 < s
  hu_pos : 0 < u
  hv_pos : 0 < v
  hcop : Nat.Coprime p (s * u * v)
  hp4 : p % 4 = 1
  hα4 : α % 4 = 1
  hn_eq : n = p ^ α * (s * u * v) ^ 2
  hsigma_p : σ 1 (p ^ α) = 2 * s * v ^ 2
  hsigma_m : σ 1 ((s * u * v) ^ 2) = p ^ α * s * u ^ 2
  hgcd_eq : Nat.gcd ((s * u * v) ^ 2) (σ 1 ((s * u * v) ^ 2)) = s * u ^ 2

/-- Square-root part `m = s * u * v` of the even-exponent component `m ^ 2`. -/
abbrev OddPerfectParams.m {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  P.s * P.u * P.v

/-- Fundamental index `d = gcd(m ^ 2, σ(m ^ 2)) = s * u ^ 2 = σ(m ^ 2) / p ^ α`. -/
abbrev OddPerfectParams.index {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  P.s * P.u ^ 2

private theorem one_add_pred_mul_geom_sum_h {p : ℕ} (hp : 1 ≤ p) (α : ℕ) :
    1 + (p - 1) * ∑ i ∈ range (α + 1), p ^ i = p ^ (α + 1) := by
  induction α with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one, pow_one]
    omega
  | succ α ih =>
    rw [sum_range_succ, mul_add, ← add_assoc, ih]
    have hmul : (p - 1) * p ^ (α + 1) + p ^ (α + 1) = p * p ^ (α + 1) := by
      rw [← add_one_mul, Nat.sub_add_cancel hp]
    rw [add_comm (p ^ (α + 1)), hmul, ← pow_succ']

private theorem coprime_prime_sigma_one_prime_pow_h {p : ℕ} (hp : p.Prime) (α : ℕ) :
    Nat.Coprime p (σ 1 (p ^ α)) := by
  refine Nat.coprime_of_dvd fun q hq hqp hqσ ↦ ?_
  have h1 : 1 + (p - 1) * σ 1 (p ^ α) = p ^ (α + 1) := by
    rw [sigma_one_prime_pow hp]
    exact one_add_pred_mul_geom_sum_h hp.one_le α
  have hq_lhs : q ∣ (p - 1) * σ 1 (p ^ α) := dvd_mul_of_dvd_right hqσ (p - 1)
  have hq_rhs : q ∣ p ^ (α + 1) := dvd_pow hqp (Nat.succ_ne_zero α)
  have hq_one : q ∣ 1 := by
    rw [← h1] at hq_rhs
    exact (Nat.dvd_add_left hq_lhs).mp hq_rhs
  exact hq.not_dvd_one hq_one

private theorem factorization_le_one_of_squarefree_h {s q : ℕ} (hs : Squarefree s) (hq : q.Prime) :
    s.factorization q ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ s.factorization q := by omega
  have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr h2
  rw [sq] at hq2
  exact hq.not_isUnit (hs q hq2)

private theorem eq_of_squarefree_mul_sq_eq_sq_h {s₁ s₂ w m : ℕ}
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂) (hw : 0 < w)
    (heq : s₁ * s₂ * w ^ 2 = m ^ 2) : s₁ = s₂ := by
  have hs₁_ne : s₁ ≠ 0 := hs₁.ne_zero
  have hs₂_ne : s₂ ≠ 0 := hs₂.ne_zero
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hpos : 0 < s₁ * s₂ * w ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hs₁_ne) (Nat.pos_of_ne_zero hs₂_ne))
        (pow_pos hw 2)
    rw [heq, hm0] at hpos
    omega
  have hfact : s₁.factorization = s₂.factorization := by
    ext q
    by_cases hq : q.Prime
    · have h1 : s₁.factorization q ≤ 1 := factorization_le_one_of_squarefree_h hs₁ hq
      have h2 : s₂.factorization q ≤ 1 := factorization_le_one_of_squarefree_h hs₂ hq
      have hLHS : (s₁ * s₂ * w ^ 2).factorization q =
          s₁.factorization q + s₂.factorization q + 2 * w.factorization q := by
        rw [Nat.factorization_mul (mul_ne_zero hs₁_ne hs₂_ne) (pow_ne_zero 2 hw.ne'),
          Nat.factorization_mul hs₁_ne hs₂_ne, Nat.factorization_pow]
        simp only [add_apply, smul_apply, smul_eq_mul]
      have hRHS : (m ^ 2).factorization q = 2 * m.factorization q := by
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
      have heq_q : (s₁ * s₂ * w ^ 2).factorization q = (m ^ 2).factorization q := by rw [heq]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime s₁ hq,
        Nat.factorization_eq_zero_of_not_prime s₂ hq]
  rw [← Nat.prod_factorization_pow_eq_self hs₁_ne, ← Nat.prod_factorization_pow_eq_self hs₂_ne,
    hfact]

/-- Every odd perfect number admits a canonical parameterization `OddPerfectParams n`. -/
theorem canonical_decomposition (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    Nonempty (OddPerfectParams n) := by
  obtain ⟨p, α, m, hp_prime, hcop, hp4, hα4, hn_eq⟩ := euler_odd_perfect n hodd hperf
  have hpos : 0 < n := hperf.2
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, zero_pow (by decide), mul_zero] at hn_eq
    omega
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hα_odd : Odd α := Nat.odd_iff.mpr (by omega)
  have hσp_even : Even (σ 1 (p ^ α)) :=
    (even_sigma_one_prime_pow_iff hp_prime hp_odd α).mpr hα_odd
  obtain ⟨t, ht_eq⟩ := even_iff_two_dvd.mp hσp_even
  have ht_pos : 0 < t := by
    have hσp_pos : 0 < σ 1 (p ^ α) := by
      rw [sigma_one_prime_pow hp_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hp_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos α)⟩
    omega
  have hsigma : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  have hsigma_mul : σ 1 n = σ 1 (p ^ α) * σ 1 (m ^ 2) := by
    rw [hn_eq]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow α 2)
  have hmain : t * σ 1 (m ^ 2) = p ^ α * m ^ 2 := by
    have h2 : 2 * (t * σ 1 (m ^ 2)) = 2 * (p ^ α * m ^ 2) := by
      calc
        2 * (t * σ 1 (m ^ 2)) = (2 * t) * σ 1 (m ^ 2) := by ring
        _ = σ 1 (p ^ α) * σ 1 (m ^ 2) := by rw [← ht_eq]
        _ = σ 1 n := hsigma_mul.symm
        _ = 2 * n := hsigma
        _ = 2 * (p ^ α * m ^ 2) := by rw [hn_eq]
    omega
  have hcop_p_t : Nat.Coprime (p ^ α) t := by
    have hcop_p_σ : Nat.Coprime p (σ 1 (p ^ α)) := coprime_prime_sigma_one_prime_pow_h hp_prime α
    have htdvd : t ∣ σ 1 (p ^ α) := ⟨2, by rw [ht_eq, mul_comm]⟩
    exact (hcop_p_σ.coprime_dvd_right htdvd).pow_left α
  have hpα_dvd : p ^ α ∣ σ 1 (m ^ 2) := by
    have h1 : p ^ α ∣ t * σ 1 (m ^ 2) := ⟨m ^ 2, hmain⟩
    exact hcop_p_t.dvd_of_dvd_mul_left h1
  obtain ⟨d, hd_eq⟩ := hpα_dvd
  have hpα_pos : 0 < p ^ α := pow_pos hp_prime.pos α
  have hm2_eq : m ^ 2 = d * t := by
    have h1 : p ^ α * (d * t) = p ^ α * m ^ 2 := by
      calc
        p ^ α * (d * t) = t * (p ^ α * d) := by ring
        _ = t * σ 1 (m ^ 2) := by rw [← hd_eq]
        _ = p ^ α * m ^ 2 := hmain
    exact (Nat.mul_left_cancel hpα_pos h1).symm
  have hd_pos : 0 < d := by
    by_contra hd0
    have : d = 0 := by omega
    rw [this, zero_mul] at hm2_eq
    have : 0 < m ^ 2 := pow_pos hm_pos 2
    omega
  have hgcd_d : Nat.gcd (m ^ 2) (σ 1 (m ^ 2)) = d := by
    rw [hd_eq, hm2_eq, mul_comm (p ^ α) d, Nat.gcd_mul_left, hcop_p_t.symm.gcd_eq_one, mul_one]
  obtain ⟨s, u, hs_pos, hu_pos, hu2s_eq, hs_sf⟩ := Nat.sq_mul_squarefree_of_pos hd_pos
  obtain ⟨s', v, hs'_pos, hv_pos, hv2s'_eq, hs'_sf⟩ := Nat.sq_mul_squarefree_of_pos ht_pos
  have hss'_sq : s * s' * (u * v) ^ 2 = m ^ 2 := by
    calc
      s * s' * (u * v) ^ 2 = (u ^ 2 * s) * (v ^ 2 * s') := by ring
      _ = d * t := by rw [hu2s_eq, hv2s'_eq]
      _ = m ^ 2 := hm2_eq.symm
  have hs_eq_s' : s = s' :=
    eq_of_squarefree_mul_sq_eq_sq_h hs_sf hs'_sf (Nat.mul_pos hu_pos hv_pos) hss'_sq
  subst hs_eq_s'
  have hm_eq : m = s * u * v := by
    have hsq : (s * u * v) ^ 2 = m ^ 2 := by
      calc
        (s * u * v) ^ 2 = s * s * (u * v) ^ 2 := by ring
        _ = m ^ 2 := hss'_sq
    exact (Nat.pow_left_injective (by decide : 2 ≠ 0) hsq).symm
  have hd_val : d = s * u ^ 2 := by rw [← hu2s_eq, mul_comm]
  have ht_val : t = s * v ^ 2 := by rw [← hv2s'_eq, mul_comm]
  refine ⟨{
    p := p
    α := α
    s := s
    u := u
    v := v
    hp_prime := hp_prime
    hs_squarefree := hs_sf
    hs_pos := hs_pos
    hu_pos := hu_pos
    hv_pos := hv_pos
    hcop := by rwa [← hm_eq]
    hp4 := hp4
    hα4 := hα4
    hn_eq := by rwa [← hm_eq]
    hsigma_p := by rw [ht_eq, ht_val]; ring
    hsigma_m := by rw [← hm_eq, hd_eq, hd_val]; ring
    hgcd_eq := by rw [← hm_eq, hgcd_d, hd_val]
  }⟩

/-- Exact decomposition of `n.primeFactors`, `omega n`, and `radical n` for `OddPerfectParams n`. -/
theorem omega_and_radical_eq_of_params (n : ℕ) (P : OddPerfectParams n) :
    n.primeFactors = insert P.p P.m.primeFactors ∧
    P.p ∉ P.m.primeFactors ∧
    omega n = omega P.m + 1 ∧
    radical n = P.p * radical P.m := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hα0 : P.α ≠ 0 := by have := P.hα4; omega
  have hpf : n.primeFactors = insert P.p P.m.primeFactors := by
    conv_lhs => rw [P.hn_eq]
    rw [Nat.primeFactors_mul hpα0 hm20, Nat.primeFactors_prime_pow hα0 P.hp_prime,
      Nat.primeFactors_pow P.m (by decide), Finset.singleton_union]
  have hp_not_mem : P.p ∉ P.m.primeFactors := by
    intro hp_mem
    have hp_dvd_m : P.p ∣ P.m := Nat.dvd_of_mem_primeFactors hp_mem
    exact P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hp_dvd_m)
  have homega : omega n = omega P.m + 1 := by
    unfold omega
    rw [hpf, Finset.card_insert_of_notMem hp_not_mem]
  have hrad : radical n = P.p * radical P.m := by
    unfold radical
    rw [hpf, Finset.prod_insert hp_not_mem]
  exact ⟨hpf, hp_not_mem, homega, hrad⟩

private theorem odd_of_dvd_odd_h {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem list_getD_eq_getElem_h :
    ∀ (L : List ℕ) (i d : ℕ) (hi : i < L.length), L.getD i d = L[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: t, i + 1, d, hi => list_getD_eq_getElem_h t i d (Nat.lt_of_succ_lt_succ hi)

private theorem pairwise_gt_sort_desc_h (S : Finset ℕ) : (S.sort (· ≥ ·)).Pairwise (· > ·) := by
  have hle : (S.sort (· ≥ ·)).Pairwise (· ≥ ·) := Finset.pairwise_sort S (· ≥ ·)
  have hnd : (S.sort (· ≥ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≥ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij).symm

private theorem nthLargestPrimeFactor_eq_getElem_h {n k : ℕ} (hk1 : 1 ≤ k)
    (hk_le : k ≤ omega n) :
    ∃ hk_len : k - 1 < (n.primeFactors.sort (· ≥ ·)).length,
      nthLargestPrimeFactor n k = (n.primeFactors.sort (· ≥ ·))[k - 1]'hk_len := by
  have hlen : (n.primeFactors.sort (· ≥ ·)).length = omega n := Finset.length_sort (· ≥ ·)
  have hk_len : k - 1 < (n.primeFactors.sort (· ≥ ·)).length := by omega
  refine ⟨hk_len, ?_⟩
  unfold nthLargestPrimeFactor
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte]
  exact list_getD_eq_getElem_h _ (k - 1) 0 hk_len

private theorem nthLargestPrimeFactor_eq_zero_h {n k : ℕ} (hk : k = 0 ∨ omega n < k) :
    nthLargestPrimeFactor n k = 0 := by
  unfold nthLargestPrimeFactor
  rcases hk with rfl | hgt
  · simp only [↓reduceIte]
  · have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    have hlen : (n.primeFactors.sort (· ≥ ·)).length = omega n := Finset.length_sort (· ≥ ·)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

private theorem nthLargestPrimeFactor_strict_anti_h {n i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j)
    (hj_le : j ≤ omega n) :
    nthLargestPrimeFactor n j < nthLargestPrimeFactor n i := by
  have hi_le : i ≤ omega n := le_trans (Nat.le_of_lt hij) hj_le
  have hj1 : 1 ≤ j := le_trans hi1 (Nat.le_of_lt hij)
  obtain ⟨hi_len, hi_eq⟩ := nthLargestPrimeFactor_eq_getElem_h (n := n) hi1 hi_le
  obtain ⟨hj_len, hj_eq⟩ := nthLargestPrimeFactor_eq_getElem_h (n := n) hj1 hj_le
  rw [hi_eq, hj_eq]
  have hgt := pairwise_gt_sort_desc_h n.primeFactors
  exact (List.pairwise_iff_getElem.mp hgt) (i - 1) (j - 1) hi_len hj_len (by omega)

/-- Complete specification of `nthLargestPrimeFactor n k` for every odd perfect number `n`. -/
theorem nthLargestPrimeFactor_spec (n : ℕ) (hodd : Odd n) (_hperf : Nat.Perfect n) :
    (∀ k : ℕ, (k = 0 ∨ omega n < k) → nthLargestPrimeFactor n k = 0) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ omega n →
      nthLargestPrimeFactor n k ∈ n.primeFactors ∧
      (nthLargestPrimeFactor n k).Prime ∧
      Odd (nthLargestPrimeFactor n k) ∧
      3 ≤ nthLargestPrimeFactor n k ∧
      nthLargestPrimeFactor n k ∣ n) ∧
    (∀ i j : ℕ, 1 ≤ i → i < j → j ≤ omega n →
      nthLargestPrimeFactor n j < nthLargestPrimeFactor n i) := by
  refine ⟨fun k hk ↦ nthLargestPrimeFactor_eq_zero_h hk, ?_,
    fun i j hi hij hj ↦ nthLargestPrimeFactor_strict_anti_h hi hij hj⟩
  intro k hk1 hk_le
  obtain ⟨hlen, heq⟩ := nthLargestPrimeFactor_eq_getElem_h hk1 hk_le
  have hmem : nthLargestPrimeFactor n k ∈ n.primeFactors := by
    rw [heq]
    exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlen)
  have hpr : (nthLargestPrimeFactor n k).Prime := Nat.prime_of_mem_primeFactors hmem
  have hdvd : nthLargestPrimeFactor n k ∣ n := Nat.dvd_of_mem_primeFactors hmem
  have hod : Odd (nthLargestPrimeFactor n k) := odd_of_dvd_odd_h hodd hdvd
  have h2le := hpr.two_le
  have hmod2 := Nat.odd_iff.mp hod
  exact ⟨hmem, hpr, hod, by omega, hdvd⟩

end Proofs
