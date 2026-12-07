# Winding Quotients for Virtual Period Maps of Rank 1 (`arXiv:2510.04558`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Kyoji Saito, *Winding quotients for virtual period maps of rank 1* (`arXiv:2510.04558`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source `WindMorphism12_5Final.tex` (`arXiv:2510.04558`) while formalizing it in Lean 4, together with the exact witness disproofs and sharp amended statements proved under standard Lean axioms in `Papers.arxiv_2510_04558`.

1. **Section 4, Reality of `2πi / τ` (`WindMorphism12_5Final.tex:214`, `arXiv:2510.04558`)**
   - **Compiled statement**: Line 214 writes *"where we note $\frac{2\pi\sqrt{-1}}{\tau} \in \mathbb{R}_{>0}$"* under the standing hypothesis `Im(τ) > 0` (`τ ∈ ℍ`).
   - **Note**: Writing `τ = x + i y` with `y > 0`, one has
     `2πi / τ = (2π y / (x² + y²)) + i · (2π x / (x² + y²))`.
     Hence `Re(2πi / τ) > 0` always holds (`re_two_pi_I_div_pos` in `PeriodEquation.lean`), whereas `2πi / τ ∈ ℝ_{>0}` holds if and only if `Re(τ) = 0` (`im_two_pi_I_div_eq_zero_iff` in `PeriodEquation.lean`).
   - **Lean witness & adjusted formulation**: `Papers.arxiv_2510_04558.witness_oneAddI` (`Papers/arxiv_2510_04558/PeriodEquation.lean`) exhibits `τ₁ = 1 + i ∈ ℍ`, where `0 < Re(2πi / τ₁)` and `Im(2πi / τ₁) ≠ 0`. Using the condition `Re(2πi / τ) > 0` instead of `2πi / τ ∈ ℝ_{>0}` preserves the independence of `Γ_g = 2πi ℤ` and `Γ_w = (2πi / τ) ℤ` and all results in Sections 4–5 (`monodromyGroup_inf_windingGroup_eq_bot`, `diagram_cartesian`).

2. **Section 6, Normalization of Eisenstein Series `E_2(τ)` (`WindMorphism12_5Final.tex:484`, `arXiv:2510.04558`)**
   - **Compiled statement**: Following Assertion B Equation (9), line 484 defines
     `E_2(τ) = (1 / π²) ∑_m (∑_n' 1 / (m τ + n)²)` while citing Zagier (p. 19) and writing the correction term `-(π² / 3) E_2(τ)` in Equations (9), (11), and (12) (lines 474, 494, 560, 590, 605, 610).
   - **Note**: Zagier's normalization (`EisensteinSeries.E2 τ`) carries the prefactor `3 / π²`, satisfying `G_2(τ) = (π² / 3) E_2(τ)` (`G2_eq_pi_sq_div_three_mul_E2`), where `G_2(τ) = ∑_m ∑_n' 1 / (m τ + n)²`. With the `1 / π²` prefactor on line 484, `-(π² / 3) E_2(τ)` evaluates to `-G_2(τ) / 3` instead of `-G_2(τ)`, disagreeing by a factor of `3` in Equations (9), (11), (12), and Section 7.
   - **Lean witness & adjusted formulation**: `Papers.arxiv_2510_04558.eisensteinE2_line484_counterexample` (`Papers/arxiv_2510_04558/SigmaZetaPullback.lean`) proves at `τ = i ∈ ℍ` that `(1 / π²) G_2(i) = 1 / π ≠ 3 / π = E_2(i)`. All theorems in `SigmaZetaPullback.lean`, `EllipticPullback.lean`, and `InversionProblem.lean` use Zagier's normalized `EisensteinSeries.E2` (`3 / π²` prefactor), under which Equations (9), (11), (12), and Section 7 hold verbatim.

3. **Section 6, Remark 6.3(2) Lambert Series Display (`WindMorphism12_5Final.tex:521`, `arXiv:2510.04558`)**
   - **Compiled statement**: Line 518 announces a Lambert series representation for `𝒱_+(w, q)` on `𝔻_w`, and line 521 displays
     `∑_{n=0}^∞ (w^n q^n) / (1 - q^n) = ∑_{n=0}^∞ (w q^n) / (1 - w q^n)|_{𝔻_w × 𝔻_q} = 𝒱(w, q)|_{𝔻_w × 𝔻_q}`.
   - **Note**: On `𝔻_w × 𝔻_q`: (a) the index `n = 0` gives denominator `1 - q^0 = 0`; (b) the sum `∑_{n ≥ 1} (w q)^n / (1 - q^n)` equals `𝒱_+(q w, q)` (`lambertSeries_mul_eq_windingVPlus`) rather than `𝒱_+(w, q)`, whose true Lambert series is `∑_{n ≥ 1} w^n / (1 - q^n)` (`windingVPlus_eq_lambertSeries`); and (c) the right-hand side writes `𝒱(w, q)` instead of `𝒱_+(w, q)`.
   - **Lean witness & adjusted formulation**: `Papers.arxiv_2510_04558.lambert_remark63_counterexample` (`Papers/arxiv_2510_04558/SigmaZetaPullback.lean`) verifies at `(w, q) = (1 / 2, 1 / 4)` that `1 - (1 / 4)^0 = 0` at `n = 0`, while over `n ≥ 1` (`ℕ+`) the displayed Lambert series equals `𝒱_+(1 / 8, 1 / 4)` with strictly positive real part, strictly smaller than `(𝒱_+(1 / 2, 1 / 4)).re` and unequal to `𝒱(1 / 2, 1 / 4) = 0`. Both the sharp unshifted identity `windingVPlus_eq_lambertSeries` (`∑_{n ≥ 1} w^n / (1 - q^n) = 𝒱_+(w, q)`) and the shifted identity `lambertSeries_mul_eq_windingVPlus` (`∑_{n ≥ 1} (w q)^n / (1 - q^n) = 𝒱_+(q w, q)`) are proved on `{‖w‖ < 1, ‖q‖ < 1}`.

4. **Appendix, Equation (2) Denominator Typo (`WindMorphism12_5Final.tex:582`, `arXiv:2510.04558`)**
   - **Compiled statement**: Restating Equation (2) from Section 6, line 582 writes
     `𝒰(w, q) = (w; q)_∞ · (w⁻¹; q)_∞ / (1 - w) = ∏_{m=0}^∞ (1 - w q^m) ∏_{m=1}^∞ (1 - w⁻¹ q^m)`.
   - **Note**: Line 323 of Section 6 correctly defines `𝒰_-(w, q) := (w⁻¹; q)_∞ / (1 - w⁻¹) = ∏_{m=1}^∞ (1 - w⁻¹ q^m)`. Dividing by `1 - w` instead of `1 - w⁻¹` multiplies the right-hand side by `-w⁻¹`.
   - **Lean witness & adjusted formulation**: `Papers.arxiv_2510_04558.appendix_eq2_counterexample` (`Papers/arxiv_2510_04558/WindingProduct.lean`) proves at `(w, q) = (-2, 1 / 2)` that `𝒰(-2, 1 / 2) = (-2; 1 / 2)_∞ ((-2)⁻¹; 1 / 2)_∞ / (1 - (-2)⁻¹)` while `𝒰(-2, 1 / 2) ≠ (-2; 1 / 2)_∞ ((-2)⁻¹; 1 / 2)_∞ / (1 - (-2))`.

## Source & Attribution

- **Title**: *Winding quotients for virtual period maps of rank 1*
- **Author(s)**: Kyoji Saito
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2510.04558 (`arXiv:2510.04558v6`); arXiv math.CV (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source file**: `WindMorphism12_5Final.tex` (compiled body lines 1–759 of `arXiv:2510.04558`, `2026-01-25`, no external figures).
- **Coverage**: All mathematical definitions, constructions, assertions, remarks, and proofs in Sections 2–7 and the Appendix of `WindMorphism12_5Final.tex` are formalized inside `namespace Papers.arxiv_2510_04558` (historical/bibliographical context in Section 1 / Remark 1.1 and Remark 6.2's philosophical analogy are non-theorem prose). Four mathematical formula discrepancies found in the compiled preprint text are documented with compiling Lean disproofs and adjusted formulations in `## Formalization Notes`.

## Module Map

1. **`PeriodEquation.lean`** (`Papers/arxiv_2510_04558/PeriodEquation.lean`):
   - **Section 2**: Rank-1 virtual period ODE (`IsVirtualPeriodSolution`), universal-cover lift `virtualPeriodLift` (`u ↦ exp(τ u)`), ODE pullback and uniqueness (`eq_mul_virtualPeriodLift_of_isVirtualPeriodSolution`, `eq_virtualPeriodLift_of_hasDerivAt`), monodromy group `Γ_g = 2πi ℤ` (`monodromyGroup`), quotient covering (`isAddQuotientCoveringMap_exp`), multiplier `q = exp(2πi τ)` (`monodromyMultiplier`, `norm_monodromyMultiplier_lt_one`), and faithful monodromy representation (`monodromyRep_injective`).
   - **Section 3**: Impossibility of a single-valued inverse map `ℂ_w^× → ℂ_z^×` intertwining `z^τ` (`not_exists_singleValued_inverse`, `not_exists_holomorphic_singleValued_inverse`).
   - **Section 4**: Winding group `Γ_w = (2πi / τ) ℤ` (`windingGroup`), sharp sign/reality analysis (`re_two_pi_I_div_pos`, `im_two_pi_I_div_eq_zero_iff`), quotient covering (`isAddQuotientCoveringMap_virtualPeriodLift`), and distinction from `Γ_g` (`two_pi_I_notMem_windingGroup`).
   - **Section 5**: Combined lattice `Γ_g ⊔ Γ_w` (`windingLatticePeriodPair`, `monodromyGroup_sup_windingGroup_eq`, `monodromyGroup_inf_windingGroup_eq_bot`), rescaled elliptic uniformization (`ellipticCurvePoint`, `windingQuotientCurveEquiv`), and the Cartesian diagram `(*)` (`domainToEllipticCurve`, `rangeToEllipticCurve`, `diagram_cartesian`).
   - Concrete witnesses: `isVirtualPeriodSolution_slitPlane`, `witness_upperHalfPlaneI`, `witness_oneAddI`.

2. **`WindingProduct.lean`** (`Papers/arxiv_2510_04558/WindingProduct.lean`):
   - **Section 6 Eq. (1)**: Compact-uniform convergence (`hasProdLocallyUniformlyOn_qPochhammerInf`), joint holomorphy on `ℂ × 𝔻` (`differentiableOn_qPochhammerInf`), and zero locus (`qPochhammerInf_eq_zero_iff`) of `TauCeti.qPochhammerInf`.
   - **Section 6 Eq. (2)–(5)**: Infinite products `windingUPlus`, `windingUMinus`, `windingU` (= `TauCeti.qTheta`), joint holomorphy (`differentiableOn_windingU`), infinite sums `windingVPlus`, `windingVMinus`, `windingV`, termwise logarithmic derivatives (`windingV_eq_neg_mul_logDeriv`), formal relations (4), and involution laws (5) (`windingU_div_inv`, `windingV_add_inv_add_one`), plus `appendix_eq2_counterexample`.
   - **Section 6 Assertion A(ii), Eq. (6)**: `q`-quasi-periodicity of `𝒰_±, 𝒰` and `𝒱_±, 𝒱`.

3. **`WindingFunctions.lean`** (`Papers/arxiv_2510_04558/WindingFunctions.lean`):
   - **Section 6 Assertion A(i)**: Exhausting open domains `exhaustingDomain n`, tail majoration (`windingVPlusTail_compact_majoration`), compact-uniform convergence (`hasSumLocallyUniformlyOn_windingVPlusTail`), joint holomorphy away from pole divisors, and fixed-`q` meromorphicity with simple poles and exact residues `-q^{-m}` (`meromorphicOn_windingV`, `residue_windingV_pole`).
   - **Section 6 Eq. (7)–(8)**: Double-pole function `windingW` (`𝒲(w, q)`), termwise differentiation `𝒲(w, q) = w ∂_w 𝒱(w, q)` (`windingW_eq_mul_deriv`), holomorphy, meromorphicity with double poles and residues `q^{-m}` (`meromorphicOn_windingW`, `residue_windingW_pole`), `q`-periodicity (`windingW_mul_left`), and inversion symmetry (`windingW_inv`), with witnesses `witness_windingW_neg_one_half` and `witness_residue_one_half`.

4. **`SigmaZetaPullback.lean`** (`Papers/arxiv_2510_04558/SigmaZetaPullback.lean`):
   - **Appendix Assertion C, Eq. (11)–(12) & Note**: Pullback formulas for Weierstrass `σ(u, τ)` (`weierstrassSigma_periodPair_eq`, oddness recovery `weierstrassSigma_neg_of_eq12`) and `ζ(u, τ)` (`weierstrassZeta_periodPair_eq`, evaluated at `τ = i`, `u = 1/2` in `weierstrassZeta_I_half`), together with Zagier normalization `G2_eq_pi_sq_div_three_mul_E2` and `eisensteinE2_line484_counterexample`.
   - **Section 6 Remark 6.3(1)–(2)**: Jacobi triple product identity (`jacobi_triple_product_windingU`, `jacobi_triple_product_tprod`), Lambert series on `𝔻_w × 𝔻_q` (`windingVPlus_eq_lambertSeries`, `lambertSeries_mul_eq_windingVPlus`), and `lambert_remark63_counterexample`.

5. **`EllipticPullback.lean`** (`Papers/arxiv_2510_04558/EllipticPullback.lean`):
   - **Section 6 Remark (lines 449–453)**: Divergence of naive negative products and series (`not_multipliable_one_sub_zpow_neg`, `not_summable_windingV_naive_neg`, `not_summable_windingV_naive`).
   - **Section 6 Assertion B, Eq. (9)–(10)**: Pullbacks of `℘(u, τ)` and `℘'(u, τ)` (`weierstrassP_periodPair_eq`, `derivWeierstrassP_periodPair_eq`), double periodicity (`pullback_windingW_periodic`), Borcherds Fourier expansion (`weierstrassP_eq_borcherds_fourier`), and strip surjectivity onto `ℍ` (`borcherds_strip_surjective_onto_upperHalfPlane`).
   - **Section 6 Remark 6.3(3)**: Bilateral basic hypergeometric `${}_2\psi_2` identity (`summable_psi22_windingW`, `psi22_eq_windingW`) and non-vacuity witness `witness_ellipticPullback_I`.

6. **`InversionProblem.lean`** (`Papers/arxiv_2510_04558/InversionProblem.lean`):
   - **Section 7 Main Theorem**: Coordinate functions `windingX`, `windingY`, Weierstrass cubic identity (`windingX_windingY_equation`), homogeneous coordinates `windingCurveCoords` and `windingProjectiveCoords`, projective morphisms `windingProjectiveCurvePoint`, `windingCurvePoint`, and `windingProjectivePoint` into `E_τ(ℂ)` and `ℙ²(ℂ)`, identification with `rangeToEllipticCurve` (`windingCurvePoint_eq_rangeToEllipticCurve`), `q^ℤ`-invariance, surjectivity (`windingCurvePoint_surjective`, `windingProjectiveCurvePoint_surjective`), commutativity and Cartesian property of diagram `(*)` (`diagram_star_commutative`), local holomorphy across poles (`exists_analyticAt_windingCurveCoords`, `exists_analyticAt_windingProjectivePoint`), continuity on all of `ℂ_w^×` (`continuous_windingProjectiveCurvePoint`, `continuous_windingProjectivePoint`), combined theorem `section7_inversion_theorem`, and joint witness `witness_inversionProblem_I`.

## Canonical Shared Foundations

The formalization builds directly on upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers, including:
- `TauCeti.qPochhammerInf`, `TauCeti.qTheta` (`PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer`, `TauCeti.Analysis.SpecialFunctions.QPochhammer`), `QCalculus.tsum_jacobi_triple_product` (`PaperLib.Analysis.QCalculus.QGauss`), and `QCalculus.psi11Ratio` (`PaperLib.Analysis.QCalculus.RamanujanPsi11`).
- `ModularForm.eta`, `EisensteinSeries.E2`, `EisensteinSeries.G2`, `PeriodPair.weierstrassP`, `PeriodPair.derivWeierstrassP`, `PeriodPair.weierstrassZeta`, `PeriodPair.weierstrassSigma`, `PeriodPair.weierstrassCurve`, `PeriodPair.weierstrassPoint`, and `WeierstrassCurve.Projective.Point.toProjectivization` across `Mathlib`, `TauCeti`, and `PaperLib.NumberTheory.ModularForms.HeckeTrick` / `PaperLib.Analysis.SpecialFunctions.WeierstrassSigma`.
