# Unconditional Exponent Breakthroughs on the Top Prime Factors of Odd Perfect Numbers

[![CI](https://github.com/p-gourseaud/odd_perfect_top_primes/actions/workflows/ci.yml/badge.svg)](https://github.com/p-gourseaud/odd_perfect_top_primes/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.37.0-3B82F6)](lean-toolchain)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-2EA44F)](LICENSE)

Standalone, unconditional Lean 4 (`v4.37.0`) + Mathlib formalization lowering the published unconditional upper-bound exponents on the products of the two and three largest prime divisors $P_1(n) > P_2(n) > P_3(n)$ of any odd perfect number $n$ by a full $1/50 = 0.02$ (and breaking Acquaah–Konyagin's $1/3$ barrier on $P_1(n)$ under a squarefree-component Euler generator), verified with `lake comparator` across six independent kernels for registration on [Palomar](https://palomar-registry.org/) ([submission form](https://submit.palomar-registry.org/)).

This proof first appeared in the author's parent Lean 4 repository [`p-gourseaud/perfect-number`](https://github.com/p-gourseaud/perfect-number) (commit `bfae8c1bbf21d31c5dac8f511cf7b5619291aa99`, files `strategy/Strategy/Proofs/TopPrimesEngine.lean`, `TopTwoPrimes.lean`, and `TopThreePrimes.lean`, archived at Zenodo DOI [`10.5281/zenodo.25443766`](https://doi.org/10.5281/zenodo.25443766)). The present repository extracts only its minimal 8-module unconditional dependency closure for standalone `lake comparator` verification.

## Main Statements (`Challenge.lean` — Zero Custom Definitions)

All statements in [`Challenge.lean`](Challenge.lean) use exclusively standard Mathlib definitions (`Nat.Perfect`, `Odd`, `Nat.primeFactors`, `Finset.sort`, `List.getD`, `Nat.Prime`, `Nat.Coprime`, `Nat.factorization`, `Finset`), where $P_k(n) := (n.\mathrm{primeFactors.sort}\;(\cdot \ge \cdot)).\mathrm{getD}\;(k - 1)\;0$:

1. **Product of the two largest prime factors** (`odd_perfect_top_two_primes_prod_lt`, exponent $12/25 = 0.48$):
   $$\forall n \in \mathbb{N},\quad \mathrm{Odd}(n) \implies \mathrm{Perfect}(n) \implies \bigl(P_1(n)\,P_2(n)\bigr)^{25} < 2^{25}\,n^{12}.$$
2. **Product of the three largest prime factors** (`odd_perfect_top_three_primes_prod_lt`, exponent $29/50 = 0.58$):
   $$\forall n \in \mathbb{N},\quad \mathrm{Odd}(n) \implies \mathrm{Perfect}(n) \implies \bigl(P_1(n)\,P_2(n)\,P_3(n)\bigr)^{50} < 2^{50}\,n^{29}.$$
3. **Breaking $1/3$ on $P_1(n)$ under a squarefree Euler generator** (`odd_perfect_sqfree_gen_largest_prime_lt`, exponent $8/25 = 0.32$):
   $$\forall n, p, m, q \in \mathbb{N},\quad \mathrm{Odd}(n) \implies \mathrm{Perfect}(n) \implies \mathrm{Prime}(p) \implies \gcd(p, m) = 1 \implies n = p m^2 \implies q \mid m \implies v_q(m) = 1 \implies p \mid q^2 + q + 1 \implies P_1(n)^{25} < 2^{25}\,n^8.$$
4. **Anti-spoof witness on Descartes' odd spoof** (`descartesSpoof_violates_sqfree_gen_8_25`):
   For $N_D = 198{,}585{,}576{,}189 = 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021$, $2^{25} N_D^8 < 22021^{25}$ (ratio $\approx 4.59 \times 10^{10}$), $22021 = 19^2 \cdot 61$ is composite, and $22021 \nmid q^2 + q + 1$ for all $q \in \{3, 7, 11, 13\}$.

## Literature Context

| Quantity | Prior Unconditional Record | New Unconditional Bound | Exponent Drop |
| :--- | :--- | :--- | :---: |
| $P_1(n)\,P_2(n)$ | $6^{1/4} n^{1/2}$ (Zelinsky, *IJNT* 15, 2019) | **$2\,n^{12/25}$** | $0.5000 \to \mathbf{0.4800}$ ($-0.0200$) |
| $P_1(n)\,P_2(n)\,P_3(n)$ | $(2n)^{3/5}$ (Bibby–Vyncke–Zelinsky, *Integers* 21, 2021) | **$2\,n^{29/50}$** | $0.6000 \to \mathbf{0.5800}$ ($-0.0200$) |
| $P_1(n)$ ($\alpha=1, e_q=1$) | $(3n)^{1/3}$ (Acquaah–Konyagin, *IJNT* 8, 2012) | **$2\,n^{8/25}$** | $0.3333 \to \mathbf{0.3200}$ ($-0.0133$) |

## Repository Layout

- [`Challenge.lean`](Challenge.lean) — minimal statement-only surface audited by readers (64 lines, Mathlib imports only; deliberate `sorry`s).
- [`Solution.lean`](Solution.lean) — discharges all four advertised theorems (`0 sorry`, zero warnings, standard axioms `[propext, Quot.sound, Classical.choice]`).
- [`Proofs/`](Proofs/) — minimal 8-module pure-`ℕ` proof library (`Euler.lean`, `Sylvester.lean`, `AcquaahKonyagin.lean`, `SylvesterOmega.lean`, `Helpers.lean`, `TopPrimesEngine.lean`, `TopTwoPrimes.lean`, `TopThreePrimes.lean`).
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

## AI Assistance Disclosure & License

Developed by **Pierre Gourseaud** (ORCID [`0009-0007-6909-4737`](https://orcid.org/0009-0007-6909-4737)) with substantial AI assistance (Gemini 4 via Antigravity CLI) under deterministic Lean `v4.37.0` kernel gating and 6-kernel `lake comparator --paranoid` verification. Licensed under [Apache-2.0](LICENSE).
