# Unconditional Upper Bounds on the Products of the Two and Three Largest Prime Factors of Odd Perfect Numbers

[![CI](https://github.com/p-gourseaud/odd_perfect_top_primes/actions/workflows/ci.yml/badge.svg)](https://github.com/p-gourseaud/odd_perfect_top_primes/actions/workflows/ci.yml)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-24-000286.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000286)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.37.0-3B82F6)](lean-toolchain)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-2EA44F)](LICENSE)

Standalone, unconditional Lean 4 (`v4.37.0`) + Mathlib formalization lowering the unconditional upper-bound exponents on the products of the two and three largest prime divisors $P_1(n) > P_2(n) > P_3(n)$ of any odd perfect number $n$ by $1/50 = 0.02$ (and lowering Acquaah–Konyagin's $1/3$ exponent on $P_1(n)$ to $8/25 = 0.32$ under a squarefree-component Euler generator), verified via `lake comparator` (Lean's kernel, `con-ron`, and `nanoda`) and **registered on [Palomar](https://palomar-registry.org/) as [`PALOMAR-2026-12-24-000286`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000286)** (`v1`, 24 December 2026; Mathlib-only statement dependencies; [submission form](https://submit.palomar-registry.org/)).

This proof first appeared in the author's parent Lean 4 repository [`p-gourseaud/perfect-number`](https://github.com/p-gourseaud/perfect-number) (commit `bfae8c1bbf21d31c5dac8f511cf7b5619291aa99`, files `strategy/Strategy/Proofs/TopPrimesEngine.lean`, `TopTwoPrimes.lean`, and `TopThreePrimes.lean`, archived at Zenodo DOI [`10.5281/zenodo.25443766`](https://doi.org/10.5281/zenodo.25443766)). The present repository extracts only its minimal 8-module unconditional dependency closure for standalone `lake comparator` verification.

## Main Statements (`Challenge.lean` — Zero Custom Definitions)

All statements in [`Challenge.lean`](Challenge.lean) use exclusively standard Mathlib definitions (`Nat.Perfect`, `Odd`, `Nat.primeFactors`, `Finset.sort`, `List.getD`, `Nat.Prime`, `Nat.Coprime`, `Nat.factorization`), where $P_k(n) := (n.\mathrm{primeFactors.sort}\;(\cdot \ge \cdot)).\mathrm{getD}\;(k - 1)\;0$. Under `Odd n ∧ Nat.Perfect n`, Sylvester's theorem ($\omega(n) \ge 5$, proved internally in [`Proofs/SylvesterOmega.lean`](Proofs/SylvesterOmega.lean)) ensures that `n.primeFactors.sort (· ≥ ·)` has length at least $5$, so `.getD 0 0`, `.getD 1 0`, and `.getD 2 0` never fall back to the default $0$ and represent strictly decreasing odd primes $P_1(n) > P_2(n) > P_3(n) \ge 3$. Likewise, in Theorem 3, `Odd n ∧ Nat.Perfect n ∧ p.Prime ∧ Nat.Coprime p m ∧ n = p * m ^ 2` uniquely identifies $p$ as Euler's special prime with exponent $\alpha = 1$, and `q ∈ m.primeFactors` ensures `q.Prime ∧ q ∣ m ∧ m ≠ 0`, excluding all defaulted cases of `m.factorization q`:

1. **Product of the two largest prime factors** (`OddPerfectTopPrimes.odd_perfect_top_two_primes_prod_lt`, exponent $12/25 = 0.48$):
   $$\forall n \in \mathbb{N},\quad \mathrm{Odd}(n) \implies \mathrm{Perfect}(n) \implies \bigl(P_1(n)\,P_2(n)\bigr)^{25} < 2^{25}\,n^{12}.$$
2. **Product of the three largest prime factors** (`OddPerfectTopPrimes.odd_perfect_top_three_primes_prod_lt`, exponent $29/50 = 0.58$):
   $$\forall n \in \mathbb{N},\quad \mathrm{Odd}(n) \implies \mathrm{Perfect}(n) \implies \bigl(P_1(n)\,P_2(n)\,P_3(n)\bigr)^{50} < 2^{50}\,n^{29}.$$
3. **Sub-$1/3$ bound on $P_1(n)$ under a squarefree Euler generator** (`OddPerfectTopPrimes.odd_perfect_sqfree_gen_largest_prime_lt`, exponent $8/25 = 0.32$):
   $$\forall n, p, m, q \in \mathbb{N},\quad \mathrm{Odd}(n) \implies \mathrm{Perfect}(n) \implies \mathrm{Prime}(p) \implies \gcd(p, m) = 1 \implies n = p m^2 \implies \mathrm{Prime}(q) \implies q \mid m \implies v_q(m) = 1 \implies p \mid q^2 + q + 1 \implies P_1(n)^{25} < 2^{25}\,n^8.$$

## Literature Context

| Quantity | Prior Bound Cited | New Unconditional Bound | Exponent Drop (Crossover) |
| :--- | :--- | :--- | :---: |
| $P_1(n)\,P_2(n)$ | $6^{1/4} n^{1/2}$ (Zelinsky, *IJNT* 15, 2019) | **$2\,n^{12/25}$** | $0.5000 \to \mathbf{0.4800}$ ($n \ge 211{,}159$) |
| $P_1(n)\,P_2(n)\,P_3(n)$ | $(2n)^{3/5}$ (Bibby–Vyncke–Zelinsky, *Integers* 21, 2021) | **$2\,n^{29/50}$** | $0.6000 \to \mathbf{0.5800}$ ($n > 2^{20}$) |
| $P_1(n)$ ($\alpha=1, e_q=1$) | $(3n)^{1/3}$ (Acquaah–Konyagin, *IJNT* 8, 2012) | **$2\,n^{8/25}$** | $0.3333 \to \mathbf{0.3200}$ ($n \ge 44{,}588{,}032{,}274$) |

Literature was compared against Sylvester (1888), Acquaah–Konyagin (2012), Zelinsky (2019), and Bibby–Vyncke–Zelinsky (2021); no claim of exhaustive literature coverage beyond these cited works is made. As a sanity check against spoofs, Descartes' odd spoof $N = 198{,}585{,}576{,}189 = 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021$ has composite pseudo-Euler factor $22021 = 19^2 \cdot 61$ violating $22021^{25} < 2^{25} N^8$ (indeed $2^{25} N^8 < 22021^{25}$, and $22021$ divides none of $q^2+q+1$ for $q \in \{3,7,11,13\}$), reflecting that the $8/25$ proof relies on genuine primality of $p$ in $p \mid \sigma(m^2)$.

## Proof Architecture

The advertised statements are formulated directly over $\mathbb{N}$; the unconditional proof (`0 sorry`, axioms `[propext, Quot.sound, Classical.choice]`, zero real numbers) spans eight modules in [`Proofs/`](Proofs/) combining elementary $\mathbb{N}$ arithmetic, finite-field modular arithmetic in `ZMod` (for Sylvester's $\omega(n) \ge 5$), and `decide`/`norm_num` finite arithmetic checks:

- **[`Proofs/Euler.lean`](Proofs/Euler.lean)** (`euler_odd_perfect`): self-contained proof of Euler's theorem $n = p^\alpha m^2$ ($p \equiv \alpha \equiv 1 \pmod 4$, $\gcd(p,m) = 1$, $p$ prime) and $\sigma$-multiplicativity helpers.
- **[`Proofs/Sylvester.lean`](Proofs/Sylvester.lean)** (`sylvester_not_dvd_105`): self-contained proof of $105 \nmid n$ using integer abundancy monotonicity and `decide` checks.
- **[`Proofs/AcquaahKonyagin.lean`](Proofs/AcquaahKonyagin.lean)** (`prime_factor_cube_lt_three_mul`, `acquaah_konyagin_upper_bound`): self-contained proof that every prime factor $r \mid n$ satisfies $r^3 < 3n$ (and $r^4 < n$ for $r \ne p$).
- **[`Proofs/SylvesterOmega.lean`](Proofs/SylvesterOmega.lean)** (`sylvester_omega_ge_five`): self-contained proof of Sylvester's theorem $\omega(n) \ge 5$, combining $\mathbb{N}$ abundancy inequalities with finite-field modular arithmetic in `ZMod`, `interval_cases`, and `decide` case checks.
- **[`Proofs/Helpers.lean`](Proofs/Helpers.lean)** (`OddPerfectParams`, `canonical_decomposition`, `nthLargestPrimeFactor_spec`): canonical parameterization of $n = p^\alpha m^2$ and sorted prime-factor indexing.
- **[`Proofs/TopPrimesEngine.lean`](Proofs/TopPrimesEngine.lean)**: core $\alpha = 1$ engine over $\mathbb{N}$ (with `decide`/`norm_num` finite checks), proving exponent-lifting helpers (`pow_lift_two_bound`, `pow_lift_two_bound_mul`), Euler-generator decompositions (`alpha_one_euler_gen_decomp`, `alpha_one_e_eq_one_decomp`), the joint $q^{f+g}$-divisibility bounds for Configuration B (`subcase_4b_bounds`, handling both $g = 0$ and $g \ge 1$), the square-root-free 5-subcase parity-elimination proof of $q < 2t^4$ using $\omega(m') \ge 3$ (`parity_elimination_q_lt_two_t_pow_four`), and the sharp `8/25` and `12/25` bounds (`alpha_one_sqfree_gen_bounds`).
- **[`Proofs/TopTwoPrimes.lean`](Proofs/TopTwoPrimes.lean)**: exhaustive 4-case analysis (`top_two_case1_both_non_euler_t2p`, `top_two_case2_alpha_ge_five_t2p`, `top_two_case3_alpha_one_p_eq_P2_t2p`, `top_two_case4_alpha_one_p_eq_P1_t2p`) proving `odd_perfect_top_two_primes_prod_lt`, plus `odd_perfect_sqfree_gen_largest_prime_lt`.
- **[`Proofs/TopThreePrimes.lean`](Proofs/TopThreePrimes.lean)**: exhaustive 7-case analysis (`case1_not_euler_ttp` through `case7_p_eq_P1_gen_P2_ttp`) closing `odd_perfect_top_three_primes_prod_lt`.

## Repository Layout

- [`Challenge.lean`](Challenge.lean) — minimal statement-only surface audited by readers (72 lines, Mathlib imports only; deliberate `sorry`s).
- [`Solution.lean`](Solution.lean) — discharges all three advertised theorems (`0 sorry`, zero warnings, standard axioms `[propext, Quot.sound, Classical.choice]`).
- [`Proofs/`](Proofs/) — minimal 8-module unconditional proof library (`Euler.lean`, `Sylvester.lean`, `AcquaahKonyagin.lean`, `SylvesterOmega.lean`, `Helpers.lean`, `TopPrimesEngine.lean`, `TopTwoPrimes.lean`, `TopThreePrimes.lean`).
- [`comparator.json`](comparator.json) — configuration for `lake comparator`.
- [`formalization.yaml`](formalization.yaml) — Palomar `v0.4` metadata including AI-assistance disclosure.

## Local Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build Challenge Solution
./scripts/verify-comparator.sh
```

## Citation

If you cite the registered Palomar record (`v1`, 24 December 2026), use:

```bibtex
@misc{palomar-2026-12-24-000286-v1,
  author = {{Pierre Gourseaud}},
  title = {{Unconditional Upper Bounds on the Products of the Two and Three Largest Prime Factors of Odd Perfect Numbers}},
  year = {2026},
  howpublished = {Palomar, PALOMAR-2026-12-24-000286 v1},
  url = {https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000286&version=1},
}
```

## AI Assistance Disclosure & License

Developed by **Pierre Gourseaud** (ORCID [`0009-0007-6909-4737`](https://orcid.org/0009-0007-6909-4737)) with substantial AI assistance (Gemini 4 via Antigravity CLI). Proofs were verified mechanically by Lean's default kernel, NanoDa, and con-ron via `./scripts/verify-comparator.sh` (`lake comparator`). Licensed under [Apache-2.0](LICENSE).
