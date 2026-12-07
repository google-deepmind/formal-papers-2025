# Formalization of *Addendum on data driven regularization by projection* (`arXiv:2508.07709v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Addendum on data driven regularization by projection*
- **Author(s)**: Martin Hanke, Otmar Scherzer
- **Copyright**: Copyright © 2025 Martin Hanke, Otmar Scherzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.07709 (`arXiv:2508.07709v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of Martin Hanke and Otmar Scherzer, *Addendum on data driven regularization by projection* (`HanSch25.tex`, `arXiv:2508.07709v1`), two minor discrepancies in the compiled source were identified, documented with public counterexamples under standard Lean axioms, and paired with their sharp repairs, alongside two standard formalization guards:

1. **Regularization parameter scaling in the empirical MAP normal equation (`HanSch25.tex:456-458, 625-627`, equations (19) and (25), `arXiv:2508.07709v1`)**:
   - *Source text*: Equation `(19)` (`HanSch25.tex:457`) minimizes `‖K x - y‖_Y^2 + α ‖x - x°‖_E^2` over `x ∈ x° + E`, whereas `HanSch25.tex:625-627` states that to compute the MAP estimate `(19)` of `x^\dagger`, one replaces `L_n^\dagger` by `(L_n^* L_n + α I)^{-1} L_n^*` in equation `(25)` (`x_n^{III} = x°_n + U_n Λ L_n^\dagger (y - y°_n)`).
   - *Analysis & repair*: Under the isometric parameterization `x - x°_n = J^{-1} ξ = n^{-1/2} U_n Λ ξ` and `K_n(x - x°_n) = n^{-1/2} L_n ξ`, one has `‖x - x°_n‖_{E_n}^2 = ‖ξ‖_2^2` and
     `‖K_n(x - x°_n) - (y - y°_n)‖_Y^2 + α ‖x - x°_n‖_{E_n}^2 = n^{-1} (‖L_n ξ - √n (y - y°_n)‖_Y^2 + (n α) ‖ξ‖_2^2)`.
     Replacing `L_n^\dagger` by `(L_n^* L_n + α I)^{-1} L_n^*` without scaling `α` by `n` therefore minimizes the `n`-rescaled functional `n ‖K_n(x - x°_n) - (y - y°_n)‖_Y^2 + α ‖x - x°_n‖_{E_n}^2` (equivalently `‖K_n(x - x°_n) - (y - y°_n)‖_Y^2 + (α / n) ‖x - x°_n‖_{E_n}^2`) rather than `‖K_n(x - x°_n) - (y - y°_n)‖_Y^2 + α ‖x - x°_n‖_{E_n}^2` whenever `n ≥ 2` and `L_n^*(y - y°_n) ≠ 0` (even when `x°_n = 0` and training pairs are exact so `K_n = K P_{E_n}`), whereas scaling `α` to `n α` yields the exact minimizer.
   - *Lean formalization*: `Papers.arxiv_2508_07709.priorTikhonovMAP` (`existsUnique_priorTikhonovMAP`) formalizes equation `(19)` for a general positive prior covariance `Γ`, and `Papers.arxiv_2508_07709.tikhonovMAP` (`tikhonovMAP_eq_priorTikhonovMAP`) specializes it to `(x°_n, Γ_n)` (`HanSch25.tex:480-493`). `Papers.arxiv_2508_07709.exists_unscaled_tikhonov_not_minimizer` gives a concrete counterexample on `lp (fun _ : ℕ ↦ ℝ) 2` with an injective bounded operator `K` having non-closed range; `Papers.arxiv_2508_07709.CompactSVD.centeredTikhonovMAP_isMin`, `Papers.arxiv_2508_07709.CompactSVD.tikhonov_minimizer_of_normalEq`, and `Papers.arxiv_2508_07709.CompactSVD.centeredTikhonovMAP_eq_tikhonovMAP_of_exact` prove optimality and exact-data coincidence with `(L_n^* L_n + (n α) I)^{-1} L_n^*`; and `Papers.arxiv_2508_07709.CompactSVD.tikhonov_unscaled_isMin` characterizes the unscaled `(L_n^* L_n + α I)^{-1} L_n^*` estimator for the `n`-rescaled objective.

2. **Mean-in-Cameron–Martin hypothesis for Method III coincidence with Method I (`HanSch25.tex:225-229`, equation (2), `arXiv:2508.07709v1`)**:
   - *Source text*: Section 1 (`HanSch25.tex:225-229`) states that if the training data are exact (`K x_k = y_k`) and `K` is injective, then Method III reduces to Method I.
   - *Analysis & repair*: When `x°_n ∉ E_n` (equivalently `p' = p - 1`, as in Figure 1 and Example A.1), Method I minimizes over the linear subspace `X_n` whereas Method III minimizes over the proper affine hyperplane `x°_n + E_n ⊂neq X_n`. Consequently, the two methods can produce distinct reconstructions even when `K` is injective and `y_k = K x_k` for all `k` (for example, when `y = 0` and `0 ∉ x°_n + E_n`, `x_n^I = 0 ≠ x_n^{III}`). Method III coincides with Method I under exact training data and injectivity of `K|_{X_n}` whenever `x°_n ∈ E_n` (in particular when `x°_n = 0`, as assumed in Section 4, `HanSch25.tex:649-656`).
   - *Lean formalization*: `Papers.arxiv_2508_07709.exists_exact_injective_methodI_ne_methodIII` gives a concrete counterexample on `lp (fun _ : ℕ ↦ ℝ) 2` with an injective bounded operator `K` having non-closed range and exact training data `y_k = K x_k`; `Papers.arxiv_2508_07709.CompactSVD.methodIII_eq_methodI_of_exact_of_injOn_of_sampleMean_mem`, `Papers.arxiv_2508_07709.CompactSVD.methodIII_eq_methodI_of_exact_of_injective_of_sampleMean_mem`, `Papers.arxiv_2508_07709.CompactSVD.methodIII_eq_methodI_of_exact_of_injOn_of_sampleMean_eq_zero`, and `Papers.arxiv_2508_07709.CompactSVD.methodIII_eq_methodI_of_sampleMean_eq_zero_of_injOn` prove the repaired coincidence theorems.

3. **Standing `1 ≤ n` sample-size convention and `1 ≤ dim E_n` guard in Proposition 4.2 (`HanSch25.tex:250-252, 482-498, 748-763`, `arXiv:2508.07709v1`)**:
   - The source manuscript indexes training pairs `k = 1, ..., n` with `n ≥ 1` implicitly throughout Sections 2–4 and Appendix A (needed for `n⁻¹`, `√n`, `n - 1`, and `n α > 0`), which is stated explicitly via `(hn : 1 ≤ n)` where required.
   - In Proposition 4.2 (`HanSch25.tex:748-763`), the norm bound `‖d_n‖_X ≤ μ_n⁻¹ (...)` requires `1 ≤ dim E_n` (`hp : 1 ≤ Module.finrank ℝ (centeredSubspace x)`) so that the smallest singular value `μ_n = smallestCenteredSingularVal x yData` of `K_n|_{E_n}` is strictly positive; in the rank-zero case `E_n = {0}`, `CompactSVD.methodIII_sub_exact_eq_add_residual` and `methodIIIErrorTerm_eq_zero_of_finrank_eq_zero` yield `d_n = 0` directly without dividing by `μ_n`.

## Mathematical Scope & Verification Status

This Lean 4 formalization covers the mathematical definitions, constructions, lemmas, propositions, and concrete examples of Sections 2–4 and Appendix A of `HanSch25.tex` (`arXiv:2508.07709v1`) over arbitrary (possibly infinite-dimensional) complete real Hilbert spaces `X` and `Y`, together with the Section 1 and Section 3 repairs documented in `## Formalization Notes`. All proofs are machine-checked with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Module Map

- [`Papers/arxiv_2508_07709/Defs.lean`](Papers/arxiv_2508_07709/Defs.lean): Shared definitions (`samplePrefix`, `CompactSVD`, `canonicalCompactSVD`, `sampleMean`, `centeredSample`, `centeredSubspace`, `sampleCovariance`, `sampleRank`, `covarianceRank`, `empiricalAffineSubspace`, `allOnesEuclidean`, `empiricalOp`, `cameronMartinInner`, `cameronMartinNormSq`, `cameronMartinENormSq`, `centeredEmpiricalOp`) built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- [`Papers/arxiv_2508_07709/Setting.lean`](Papers/arxiv_2508_07709/Setting.lean): Section 2 (Setting):
  - Sample prefixes `samplePrefix`, nested trial subspaces `X_n = colSpan (samplePrefix n seq)`, synthesis/analysis quasimatrices `X_n` and `X_n^*`, `dim X_n ≤ n`, and `antitone_singularVal_canonicalCompactSVD`.
  - Hilbert–Schmidt residual functional `Φ(Z) = ‖Y_n - Z Λ Ξ*‖_{HS}`, Pythagorean splitting via `[Ξ Ξ']`, and strict uniqueness of the minimizer `Z_n = Y_n Ξ Λ⁻¹`.
- [`Papers/arxiv_2508_07709/EmpiricalMethods.lean`](Papers/arxiv_2508_07709/EmpiricalMethods.lean): Sections 2.3–2.4 (Empirical operator and projection methods):
  - Empirical operator `K_n = Z_n U_n^* = Y_n X_n^\dagger = Y_n X_n^* (X_n X_n^*)^\dagger`, SVD-choice independence, exact-data reduction `K_n = K P_{X_n}`, and noisy bounds `‖(K_n - K) U_n Λ‖_{HS} ≤ 2 √n δ` and `‖(K_n - K) u_k‖ ≤ 2 (√n δ) / σ_k`.
  - Method I (`(K P_{X_n})^\dagger y` and `K_n^\dagger y`) and Method II (minimal-norm solution of `minimize ‖P_{Y_n} K x - P_{Y_n} y‖`).
- [`Papers/arxiv_2508_07709/Bayesian.lean`](Papers/arxiv_2508_07709/Bayesian.lean): Section 3 (A Bayesian framework):
  - Centered sample SVD `X_n - X°_n = U_n Λ Ξ*`, eigenvalues `λ_k = σ_k^2 / n` of `Γ_n`, zero-mean singular-value coincidence, and orthogonality of `Ξ` to the all-ones vector `𝟏 ∈ ℝ^n`.
  - Discrete Cameron–Martin inner product `⟪u, Γ_n^\dagger v⟫_X`, quadratic form `‖u‖_{E_n}^2 = n ‖Λ⁻¹ U_n^* u‖_2^2`, extended `ℝ≥0∞`-valued norm (`+∞` outside `E_n`), and isometric coordinate equivalence `J : E_n ≃ₗ[ℝ] ℝ^{p'}`.
  - Centered empirical operator `K_n` (including exact-data identity `K_n = K P_{E_n}`), inversion-avoiding operator `L_n = (Y_n - Y°_n) Ξ = Z_n Λ = K_n U_n Λ = √n K_n J⁻¹`, Method III `x_n^{III} = x°_n + U_n Λ L_n^\dagger (y - y°_n)`, its minimal-Cameron–Martin-norm dual least-squares variational characterizations, SVD-choice independence, general prior Tikhonov MAP estimator `priorTikhonovMAP` (`existsUnique_priorTikhonovMAP`), empirical specialization `tikhonovMAP` (`existsUnique_tikhonovMAP`, `tikhonovMAP_eq_priorTikhonovMAP`), empirical MAP normal-equation optimality (`CompactSVD.centeredTikhonovMAP`, `CompactSVD.centeredTikhonovMAP_isMin`, `CompactSVD.tikhonov_minimizer_of_normalEq`, `CompactSVD.centeredTikhonovMAP_eq_tikhonovMAP_of_exact`), unscaled variational characterization (`CompactSVD.tikhonov_unscaled_isMin`), and infinite-dimensional counterexample `exists_unscaled_tikhonov_not_minimizer`.
- [`Papers/arxiv_2508_07709/ErrorEstimate.lean`](Papers/arxiv_2508_07709/ErrorEstimate.lean): Section 4 (A basic error estimate) and Section 1 (equation `(2)`):
  - Zero-mean and exact-data comparisons of Method I and Method III (`CompactSVD.methodIII_eq_methodI_of_sampleMean_eq_zero_of_injOn`, `exists_zeroMean_methodI_ne_methodIII_finTwo`, `CompactSVD.methodIII_eq_methodI_of_exact_of_injOn_of_sampleMean_mem`, `CompactSVD.methodIII_eq_methodI_of_exact_of_injective_of_sampleMean_mem`, `CompactSVD.methodIII_eq_methodI_of_exact_of_injOn_of_sampleMean_eq_zero`, and `exists_exact_injective_methodI_ne_methodIII`).
  - Lemma 4.1: unconditional Penrose identities for `A = U_n Λ L_n^\dagger` and proof that `K_n^\dagger = U_n Λ L_n^\dagger` when `K_n|_{E_n}` is injective.
  - Sufficient injectivity criteria for `K_n|_{E_n}` (exact training data with `K|_{E_n}` injective, or `dim(span{y_1 - y°_n, ..., y_n - y°_n}) = n - 1`).
  - Proposition 4.2: exact operator norm `‖K_n^\dagger‖ = 1 / μ_n` (`norm_moorePenrose_centeredEmpiricalOp_eq`), error term `methodIIIErrorTerm` (`methodIIIErrorTerm_eq_zero_of_finrank_eq_zero`), decomposition `x_n^{III} - x^\dagger = (I - P_{E_n})(x°_n - x^\dagger) + d_n`, norm bound `‖d_n‖_X ≤ μ_n⁻¹ (‖(K - K_n)(x°_n - x^\dagger)‖_Y + ‖y°_n - K x°_n‖_Y)` (`CompactSVD.proposition_error_estimate`, guarded by `1 ≤ dim E_n`), and joint-hypothesis witness `exists_proposition_error_estimate_witness`.
- [`Papers/arxiv_2508_07709/Appendix.lean`](Papers/arxiv_2508_07709/Appendix.lean): Appendix A (On the rank of the sample covariance matrix) and Section 3 covariance-rank discussion:
  - Sample mean `x°_n`, centered sample `x_k - x°_n`, sample covariance operator `Γ_n`, quadratic form, kernel `(E_n)ᗮ`, range `E_n = range(Γ_n^{1/2})`, sharp rank bounds `p - 1 ≤ p' ≤ min{p, n - 1}`, and empirical affine-subspace dichotomy for `x°_n + E_n`.
- [`Papers/arxiv_2508_07709/AppendixExamples.lean`](Papers/arxiv_2508_07709/AppendixExamples.lean):
  - Two-sample affine-subspace dichotomy witness (Figure 1) and concrete three-vector examples in `ℝ^3` (Examples A.1 and A.2).

## Citation

If you use this formalization, please cite both the original preprint and this formalization:

- Martin Hanke and Otmar Scherzer, *Addendum on data driven regularization by projection*, `arXiv:2508.07709v1` (2025), https://arxiv.org/abs/2508.07709.
