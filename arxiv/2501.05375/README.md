# Some Factorization Results for Formal Power Series

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source of `arXiv:2501.05375v2` (`POWERSERIES2025v4.tex`).

### 1. Theorem A: nonassociate factors versus coprime factors

- **Source location (`arXiv:2501.05375v2`)**: Section 1, Theorem A (`POWERSERIES2025v4.tex`, lines 92–101).
- **Note**: Theorem A assumes only that `a₀ = m * n` where `m` and `n` are nonassociate nonzero nonunits in a PID `R`, whereas its proof immediately invokes Bézout's identity `(m) + (n) = R`, which requires `m` and `n` to be coprime. Without coprimality, `m` and `n` can share a common prime factor.
- **Counterexample theorem**: `Papers.arxiv_2501_05375.theoremA_nonassociate_counterexample` (`IntroductionAndPID.lean`) verifies that `f = 8 + X ∈ ℤ⟦X⟧` satisfies `f(0) = 2 * 4` with `2` and `4` nonassociate nonzero nonunits in `ℤ`, yet `f` is irreducible by `theoremB`.
- **Amended theorems**: `Papers.arxiv_2501_05375.theoremA` and `Papers.arxiv_2501_05375.theoremA_factorization` (`IntroductionAndPID.lean`) replace the nonassociate condition with `IsCoprime m n` (valid over any commutative ring `R`).

### 2. Theorem C: `a₀` and `a₁` nonassociate versus prime-power/divisibility condition

- **Source location (`arXiv:2501.05375v2`)**: Section 1, Theorem C (`POWERSERIES2025v4.tex`, lines 108–120).
- **Note**: Theorem C assumes `a₀ = u ∏_{i=1}^r p_i^{k_i}` and requires only that `a₀` and `a₁` are nonassociates, and its proof deduces `p_t ∤ b_{t,1}` for every `t = 1, ..., r` from the congruence `a₁ ≡ b_{t,1} u u_t⁻¹ ∏_{j ≠ t} p_j^{k_j} (mod p_t)`. However, `a₀` and `a₁` being nonassociates does not prevent `p_t ∣ a₁` for some `t` with `k_t ≥ 2`, allowing the corresponding factor to split further.
- **Counterexample theorem**: `Papers.arxiv_2501_05375.theorem1b_nonassociate_counterexample` (`IntroductionAndPID.lean`) verifies that `f = (2 + X)(2 + 3X)(3 + X) = 12 + 28X + 17X² + 3X³ ∈ ℤ⟦X⟧` has `a₀ = 2² · 3` (`r = 2` distinct primes) and `¬ Associated 12 28`, yet `seriesFactorCount f = 3 ≠ 2`.
- **Formalized statement**: `Papers.arxiv_2501_05375.theorem1b` (`IntroductionAndPID.lean`) replaces `¬ Associated a₀ a₁` with `∀ i, k i = 1 ∨ ¬ p i ∣ PowerSeries.coeff 1 f`.

### 3. Theorem D, part (ii): reducibility in `ℤ[z]` versus `ℤ⟦z⟧`

- **Source location (`arXiv:2501.05375v2`)**: Section 1, Theorem D (`POWERSERIES2025v4.tex`, lines 122–128).
- **Note**: Part (ii) literally states that for `n ≤ 2m`, the polynomial `f ∈ ℤ[z]` is reducible in `ℤ[z]` if and only if `f` has a root `ρ ∈ ℤ_p` with `v_p(ρ) ≥ 1` (citing Birmajer–Gil `[Daniel2007]`, where the equivalence holds in `ℤ⟦z⟧`). A polynomial in `ℤ[z]` satisfying all hypotheses of Theorem D with `2 ≤ deg f` and `n ≤ 2m` can be irreducible in `ℤ[z]` while having a root in `p ℤ_p` (and hence factoring in `ℤ⟦z⟧`). Note also that `1 ≤ m` follows from `2 ≤ n ≤ 2m`, and `1 ≤ γ` is unused when `p ∤ γ` and `2 ≤ deg f`.
- **Counterexample theorem**: `Papers.arxiv_2501_05375.theoremA2_poly_counterexample` (`PadicCriteria.lean`) proves that `f = 25 + 5X + 3X² ∈ ℤ[X]` satisfies all stated hypotheses (`p = 5`, `n = 2`, `m = 1`, `γ = 1`, `n ≤ 2m`) and is irreducible in `ℤ[X]`, yet admits a root `ρ ∈ 5 ℤ_[5]`.
- **Formalized statement**: `Papers.arxiv_2501_05375.theoremA2_part2` (`PadicCriteria.lean`) establishes the equivalence between reducibility in `ℤ⟦X⟧` and existence of a root `ρ ∈ p ℤ_[p]` for `2 ≤ f.natDegree`.

### 4. Hoffmann's Product Theorem (Theorem E) and vertical Newton polygon characterization

- **Source location (`arXiv:2501.05375v2`)**: Section 2, Definition and Theorem E (`POWERSERIES2025v4.tex`, lines 241 and 256–262).
- **Statement discrepancies**:
  1. Theorem E is stated for arbitrary `f, g ∈ K⟦z⟧` without requiring `f ≠ 0` and `g ≠ 0`. When `f = 0`, `S(0) = -∞ ≤ S(g)`, and the finiteness/guard hypotheses of part (iii) hold vacuously, yet `f * g = 0` has `(f * g)*(-∞) = 0 ≠ ∞`.
  2. The definition at line 241 characterizes `f*(-∞) = ∞` by "`NP(f)` consists of only `y`-axis". For a nonzero power series `f` with `f(0) = 0` whose valuations decrease faster than any real affine function, `NP(f)` has its vertical boundary along `x = ord(f) > 0` rather than the `y`-axis `x = 0`, while `f` is still inadmissible (`S(f) = -∞`, `f*(-∞) = ∞`).
- **Counterexample theorems**:
  - `Papers.arxiv_2501_05375.hoffmann_zero_counterexample` (`NewtonDumasCriteria.lean`) verifies for `f = 0`, `g = 1` over `ℚ` with the `p`-adic valuation that `S(0) = ⊥ ≤ ⊤ = S(1)` and `{t < S(0) | f*(t) + g*(t) ≠ 0}` is finite, while `(f * g)*(⊥) = 0 ≠ ⊤`.
  - `Papers.arxiv_2501_05375.hoffmann_vertical_line_inadmissible_example` (`NewtonDumasCriteria.lean`) verifies for `f = X * ∑_{n ≥ 0} p^{-n²} X^n` over `ℚ` that `f` is inadmissible (`S(f) = ⊥`, `f*(⊥) = ⊤`) while `f.order = 1`.
- **Amended theorems**: `Papers.arxiv_2501_05375.theoremE_part1`, `theoremE_part2`, and `theoremE_part3` (`NewtonDumasCriteria.lean`, wrapping `PowerSeries.hoffmannSlopeWidth_mul_*` in `PaperLib.NumberTheory.NewtonPolygon.HoffmannProduct`) require `f ≠ 0` and `g ≠ 0` (and omit the unused assumption `ℤ ⊆ v(K)`).

### 5. Example 6: degree valuation on `K[y]` and reducible bivariate polynomial

- **Source location (`arXiv:2501.05375v2`)**: Section 3, Example 6 (`POWERSERIES2025v4.tex`, lines 402–414).
- **Statement discrepancies**:
  1. Example 6 asserts that `(K[y], v_∞)` with `v_∞(a) = -deg a` is a discrete valuation domain with any linear polynomial as a uniformizing parameter. In fact, `K[y]` is not even a local ring (`y` and `1 - y` are nonunits summing to `1`), `v_∞` takes negative values on `K[y]`, and the valuation ring of `v_∞` on `K(y)` has uniformizer `1/y` rather than `1 + y`.
  2. Condition (ii) reverses the `(1 + y)`-adic Newton-polygon inequality to `k/n > deg(a_i)/(n - i)`. Moreover, for the concrete polynomial `(1+y)^8 + (1+y)^4 z + (1+y)^2 z² + y z³ ∈ (ℚ[y])⟦z⟧` at line 409, the leading coefficient `a_3 = y ∉ ℚ` fails condition (i) `a_n ∈ K`, and the polynomial is actually reducible in `(ℚ[y])⟦z⟧`.
- **Counterexample theorems**:
  - `Papers.arxiv_2501_05375.example6_not_dvr_counterexample` (`Examples.lean`) proves `¬ IsDiscreteValuationRing (Polynomial K)` for every field `K`.
  - `Papers.arxiv_2501_05375.example6_reducible_counterexample` (`Examples.lean`) constructs explicit nonunits `g, h ∈ (ℚ[y])⟦X⟧` such that `(1+y)^8 + (1+y)^4 X + (1+y)^2 X² + y X³ = g * h`.
- **Amended theorems**: `Papers.arxiv_2501_05375.example6_repaired` (`Examples.lean`) states the corrected criterion over `K[y]` via localization at `(y + 1)` with `v_{(y+1)}(a_i) > (k/n)(n - i)`, and `Papers.arxiv_2501_05375.example6_bivariate_repaired` proves irreducibility of `(1+y)^8 + (1+y)^6 X + (1+y)^3 X² + y X³` in `(ℚ[y])⟦X⟧`.

### 6. Example 7: primality of `4 + 3i` and factor count in `ℤ[i]⟦z⟧`

- **Source location (`arXiv:2501.05375v2`)**: Section 3, Example 7 (`POWERSERIES2025v4.tex`, lines 415–421).
- **Statement discrepancies**:
  1. Example 7 asserts that `4 + 3i` is a Gaussian prime, whereas `4 + 3i = (-i)(1 + 2i)²` in `ℤ[i]` (`4² + 3² = 25 = 5²`).
  2. The example is stated for every positive integer `k ≥ 1`, taking `n₁ = n₂ = k - 1`, which fails to be positive at `k = 1`; for `k = 1`, `u = 1`, `g = 1`, `f₇ = (80 + 57i) + z` is irreducible in `ℤ[i]⟦z⟧` (`80² + 57² = 9649` is prime), giving `1` factor rather than `2`.
  3. Even for `k ≥ 2`, because `4 + 3i` has a repeated prime factor `(1 + 2i)²`, `f₇` can have `3` irreducible factors (for example at `k = 3`, `u = i`, `g = -169 x z` with `x = 46367 (1 - 2i)²`).
- **Counterexample theorems**:
  - `Papers.arxiv_2501_05375.example7_not_prime_counterexample` (`Examples.lean`) proves `¬ Prime (4 + 3i : GaussianInt)`.
  - `Papers.arxiv_2501_05375.example7_k1_irreducible_counterexample` (`Examples.lean`) proves `Irreducible f₇` and `seriesFactorCount f₇ = 1 ≠ 2` for `k = 1`, `u = 1`, `g = 1`.
  - `Papers.arxiv_2501_05375.example7_k3_three_factors_counterexample` (`Examples.lean`) factors `f₇` explicitly into `3` irreducibles at `k = 3`, proving `seriesFactorCount f₇ = 3 ≠ 2`.
- **Formalized statement**: `Papers.arxiv_2501_05375.example7_repaired` (`Examples.lean`) replaces `4 + 3i` with the Gaussian prime `2 + i` and requires `2 ≤ k`, proving `seriesFactorCount f₇ = 2` for every unit `u : ℤ[i]` and `g : ℤ[i]⟦X⟧`.

## Source & Attribution

- **Title**: *Some factorization results for formal power series*
- **Author(s)**: Rishu Garg, Jitender Singh
- **Copyright**: Copyright © 2025 Rishu Garg, Jitender Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.05375 (`arXiv:2501.05375v2`); DOI: https://doi.org/10.1080/00927872.2025.2561963; Communications in Algebra (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization targets `arXiv:2501.05375v2` (`POWERSERIES2025v4.tex`) and is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) via the root module `Papers.arxiv_2501_05375` (`Papers/arxiv_2501_05375.lean`).

- **Formalized**: All compiled mathematical definitions, propositions, lemmas, theorems, corollaries, remarks, and Examples 1–7 in Sections 1–3 of `POWERSERIES2025v4.tex`, together with the general Newton polygon theory for Hoffmann's slope-width function and product theorem in `PaperLib`.
- **Amended statements**: Six discrepancies identified in `arXiv:2501.05375v2` (Theorem A, Theorem C, Theorem D(ii), Theorem E and the vertical Newton polygon description, Example 6, and Example 7) are proved not holding as written by explicit counterexamples in Lean and replaced with amended theorems in the corresponding modules.

## Module Mapping

| Source Section / Label | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Hoffmann slope-width function (`NP(f)`, `f*`, `S(f)`) | `PaperLib.NumberTheory.NewtonPolygon.HoffmannSlope` | `PowerSeries.hoffmannSlopeWidth`, `PowerSeries.hoffmannMaxSlope`, face/unit-slope characterizations, `linearGrowthInf` formula, `zero_le_hoffmannMaxSlope_of_nonneg` |
| Hoffmann's product theorem (Theorem E) | `PaperLib.NumberTheory.NewtonPolygon.HoffmannProduct` | `PowerSeries.hoffmannSlopeWidth_mul_of_lt`, `PowerSeries.hoffmannSlopeWidth_mul_ge_of_infinite`, `PowerSeries.hoffmannSlopeWidth_mul_of_finite`, sharpness of `g*(S) = 0` |
| Shared counting & valuation definitions | `Papers.arxiv_2501_05375.Defs` | `omegaCount` (`ω`), `bigOmegaCount` (`Ω`), `seriesFactorCount` (`Ω_f`), `dvrRealVal`, `isDiscreteValuationRing_atPrime`, `pidAtPrimeAddVal`, `pidAtPrimeRealVal`, `padicIntRealVal`, `exists_int_sub_dvd_pow` |
| Section 1 (Theorem A, Theorem B, Theorem C) & Section 2 (Theorem 1, Corollary 2) | `Papers.arxiv_2501_05375.IntroductionAndPID` | `theoremA_factorization`, `theoremA`, `theoremA_finset_factorization`, `theoremA_nonassociate_counterexample`, `theoremB`, `theorem1b`, `theorem1b_nonassociate_counterexample`, `theorem1`, `corollary1` |
| Section 1 (Theorem D) & Section 2 (Theorem 3, Theorem 4, remarks) | `Papers.arxiv_2501_05375.PadicCriteria` | `theorem2G`, `remark_theorem2G_addVal`, `theorem2`, `theorem2_sharp_example`, `theoremA2_part1`, `theoremA2_poly_counterexample`, `theoremA2_part2`, `theoremA2_two_factors_of_not_irreducible` |
| Section 2 (Theorem 5, Theorem 6, Corollary 7, Theorem E, Theorem 8, Lemma 9, Theorem 10, Theorem 11, Theorem 12, remarks) | `Papers.arxiv_2501_05375.NewtonDumasCriteria` | `theoremE_part1`, `theoremE_part2`, `theoremE_part3`, `dumas_powerSeries_counterexample`, `hoffmann_zero_counterexample`, `hoffmann_vertical_line_inadmissible_example`, `theorem6`, `remark_theorem6_ceil_bound`, `remark_theorem6_ceil_eq`, `remark_theorem6_ceil_le_iff`, `lemma1`, `theorem3`, `theorem4`, `corollary2`, `theorem8`, `theorem7`, `theorem9` |
| Section 3 (Examples 1–7) | `Papers.arxiv_2501_05375.Examples` | `example1_linear_irreducible`, `example1`, `example2`, `example3`, `example4`, `example5`, `example6_not_dvr_counterexample`, `example6_reducible_counterexample`, `example6_repaired`, `example6_bivariate_repaired`, `example7_not_prime_counterexample`, `example7_k1_irreducible_counterexample`, `example7_k3_three_factors_counterexample`, `example7_repaired` |
