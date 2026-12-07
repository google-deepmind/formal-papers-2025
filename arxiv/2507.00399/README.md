# The Predicable Dance of Random Walk: Local Limit Theorems on Finitely-Generated Abelian Groups (`arXiv:2507.00399v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Evan Randles and Yutong Yan**, *"The predicable dance of random walk: local limit theorems on finitely-generated abelian groups"*, `arXiv:2507.00399v1` (submitted 2025-07-01, https://arxiv.org/abs/2507.00399).

## Scope

Every definition, construction, lemma, proposition, theorem, corollary, mathematical remark, example, and classification table in `arXiv:2507.00399v1` (`DRW_Arxiv_Randles_Yan.tex`) is formalized inside `namespace Papers.arxiv_2507_00399` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems. Numerical plot panels in Figures 1 and 3–9 are visual illustrations of the exact convolution powers, dance functions, and Gaussian/uniform attractors proved analytically across `ExamplesFinite.lean` and `ExamplesInfinite.lean` (while the commutative diagram in Figure 2 is formalized as `omegaEquiv`, `map_omegaEquiv_canonicalOmegaMeasure`, and `danceFn_map_addEquiv` in `WalkingDancing.lean`).

Three mathematical discrepancies in `arXiv:2507.00399v1` — the uninverted covariance matrix $\Gamma$ in the displayed heat kernel of Theorem 3.1(2) (line 613), the $\mathrm{GL}_k(\mathbb{Z})$ membership and $k = 1$ determinant sign in Appendix B, Lemma B.1, and the prose vertical-marginal formula in Section 5, Example 5(2) (line 1787) — are documented with formal counterexamples and sharp amended theorems in `## Formalization Notes`.

## Canonical Shared Carriers

All results are stated directly on canonical `Mathlib` and `TauCeti` types:

- **Finitely-generated abelian groups, torsion & rank**: `[AddCommGroup G] [AddGroup.FG G]`, `AddCommGroup.torsion G`, `AddSubgroup G`, `Module.finrank ℤ`, `TauCeti.IsPrimitive`.
- **Random walks, Markov chains & total variation**: `PMF G`, `MeasureTheory.Measure.convolutionPower`, `MeasureTheory.Measure.additiveWalk`, `ProbabilityTheory.Kernel.IsIrreducible`, `ProbabilityTheory.Kernel.period`, `MeasureTheory.tvDist`.
- **Pontryagin duality & Haar integration**: `PontryaginDual (Multiplicative G)` with `[DiscreteTopology G]`, `TauCeti.haarProb`, `Circle`, `AddCircle (2 * Real.pi)`, `AddCircle.haarAddCircle`.
- **Affine geometry & multivariate Gaussian density**: `AffineSubspace ℝ (Fin k → ℝ)`, `Matrix.PosDef`, `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.charFun_multivariateGaussian`, `TauCeti.Probability.multivariateGaussianPDFReal`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2507_00399.lean` | Top-level umbrella exporting the complete formalization. |
| `Papers/arxiv_2507_00399/AffineDimension.lean` | Definition 3.4 (`IsRealSetOfDim`, `IsIntSetOfDim`, `IsWalkOfDim`, `IsGenuinelyFullDimWalk`), torsion-free splitting of FG abelian groups, and Lemma 4.8. |
| `Papers/arxiv_2507_00399/TwistingSpace.lean` | Appendix B twisting-space linear algebra: Lemma B.1 (counterexamples + amended forms), Lemma B.2, and Lemma 4.9. |
| `Papers/arxiv_2507_00399/Defs.lean` | `conv`, `convPow`, `additiveWalk`/`convolutionPower` bridges, `IsIrreducible`, `walkPeriod`, `IsAperiodic`, `pmfTvNorm`, word norm, $\mathcal{M}_2(G)$ (`HasFiniteSecondMoment`), Lemma 1.2, `walkSubgroup`, Pontryagin duality, `fourierTransform`, and Proposition 2.1. |
| `Papers/arxiv_2507_00399/WalkingDancing.lean` | Phase subgroup `omegaSubgroup`, canonical Haar measure `canonicalOmegaMeasure`, dance function `danceFn`, Propositions 1.1, 1.3, 2.2–2.5, Lemma 2.6, Appendix A periodic classes, Proposition 2.7, Corollary 2.8, and Proposition 2.9. |
| `Papers/arxiv_2507_00399/TorusHaar.lean` | Torus Pontryagin duality $\mathbb{T}^d \cong \widehat{\mathbb{Z}^d}$ (`torusDualEquiv`), normalized Haar measure `torusHaar`, Haar box change of variables (`setIntegral_torusBox_eq`), and `fourierTransformIntVec`. |
| `Papers/arxiv_2507_00399/GaussianMoments.lean` | `walkMean`, `walkCovMatrix`, positive semidefiniteness and positive definiteness (`posDef_walkCovMatrix`), principal-branch logarithm Taylor expansion (`isLittleO_log_fourierTransformIntVec`), and local Gaussian envelope (`exists_euclidBox_norm_fourierTransformIntVec_le`). |
| `Papers/arxiv_2507_00399/GaussianKernel.lean` | `heatKernel`, bridge to `TauCeti.Probability.multivariateGaussianPDFReal`, Fourier integral identity, Lemma 4.6 (`exists_torusBox_local_limit_approx`), and uniform time-shift asymptotics (`tendsto_uniform_heatKernel_shift`). |
| `Papers/arxiv_2507_00399/ProductGroupLLT.lean` | Section 4 product-group theory on $H = A \times \mathbb{Z}^{d_B} \times \mathbb{Z}^{d_C}$ (`ModelGroup`): Properties `(P1)` and `(P2)`, Lemmas 4.1–4.7, Corollary 4.5, Remark 5, and rank-$0$ sharp error bounds. |
| `Papers/arxiv_2507_00399/MainTheorems.lean` | Theorem 3.1 (`mainLLT_rank_zero`, `mainLLT_rank_pos`, `mainLLT`, plus uninverted-$\Gamma$ counterexample), Remarks 1–4, Proposition 4.10, Corollaries 3.2–3.3 (with mean-zero sharpness witness `oneTwoWalk`), Theorem 3.5 (`timeAverageLLT_finite`, `timeAverageLLT_infinite`), and Theorem 3.6 (`pmfTvNorm_convPow_le_of_finite_walkSubgroup`). |
| `Papers/arxiv_2507_00399/ExamplesFinite.lean` | Intro Examples 1–2 (`clockWalkPMF` on `ZMod 12`), Section 5, Example 3 (`zmod9TwoPointPMF` and sub-examples `(1,3)`, `(1,4)`, `(0,3)` on `ZMod 9`), and Section 5, Example 4 (`torus4x6TwoPointPMF`, all 24 cells of Table 1 `discreteTorusTableSubgroup`, coprime tori contrast, and `goodTorusWalkPMF`). |
| `Papers/arxiv_2507_00399/ExamplesInfinite.lean` | Section 5, Example 5 (`elevatorUpPMF` in Example 5(1) and `elevatorDiffusivePMF` in Example 5(2) on `ZMod 4 × ℤ`, including the line-1787 vertical-marginal formalization note and line-1785 local limit proof) and Section 5, Example 6 (`spitzerWalkPMF` on `Fin 2 → ℤ`, covering both displayed Spitzer-walk local limit theorems). |

## Formalization Notes

**Source**: Evan Randles and Yutong Yan, *"The predicable dance of random walk: local limit theorems on finitely-generated abelian groups"*, `arXiv:2507.00399v1` (`DRW_Arxiv_Randles_Yan.tex`).

The notes below record mathematical discrepancies in the compiled statements or remarks of `arXiv:2507.00399v1`, together with the corresponding Lean 4 counterexamples and amended theorems in `namespace Papers.arxiv_2507_00399`.

---

### 1. Theorem 3.1(2) (display after Equation (13), line 613): Uninverted $\Gamma$ in Heat-Kernel Exponent

- **Compiled statement (`arXiv:2507.00399v1`, Section 3, Theorem 3.1(2), line 613)**: Defines the Gaussian density / heat kernel in Theorem 3.1(2) as
  $$K^t_{\varphi_*(p)}(y) = \frac{1}{(2\pi t)^{d/2}\sqrt{\det(\Gamma)}} \exp\left(-\frac{y \cdot \Gamma y}{2t}\right)$$
  with $\Gamma = \mathrm{Cov}[\varphi_*(p)]$ rather than $\Gamma^{-1}$ in the quadratic form. Elsewhere in the paper — in the proof of Theorem 3.5 (line 702), in the Section 4 definition of $K_{p_B}^t$ preceding Lemma 4.6 (line 930), and in the proof of Theorem 3.1 at Equation (31) (line 1342) — the exponent is written with the inverse covariance matrix $\Gamma^{-1}$.
- **Counterexample (`MainTheorems.lean`)**: Let $G = \mathbb{Z}^1$ (`Fin 1 → ℤ`) and consider the symmetric, irreducible, aperiodic lazy walk `Papers.arxiv_2507_00399.erratumSymmetricWalk` with $p(\pm e_1) = 1/8$ and $p(0) = 3/4$. Here $G_p = \mathbb{Z}^1$ ($d = 1$), $\Omega(p) = \{0\}$, $\Theta_p \equiv 1$, $|\mathrm{Tor}(G)| = 1$, and every surjective homomorphism $\varphi : \mathbb{Z}^1 \to \mathbb{Z}^1$ is $\pm \mathrm{id}$, so $\varphi_*(p) = p$ has mean $0$, variance $\Gamma = (1/4)$, and $\Gamma^{-1} = (4)$. Evaluating at $n = m^2$ and $x_m = (m)$, the true asymptotic $m \cdot p^{(m^2)}(m) \to (2\pi)^{-1/2} \cdot 2 e^{-2}$ differs strictly from the uninverted-$\Gamma$ value $(2\pi)^{-1/2} \cdot 2 e^{-1/8}$ (`Papers.arxiv_2507_00399.not_exists_surjective_mainLLT_uninverted_cov`).
- **Repair (`GaussianKernel.lean`, `MainTheorems.lean`)**: `Papers.arxiv_2507_00399.heatKernel` uses `(walkCovMatrix p)⁻¹` in the exponent (matching `TauCeti.Probability.multivariateGaussianPDFReal` via `Papers.arxiv_2507_00399.heatKernel_eq_multivariateGaussianPDFReal`), and Theorem 3.1(2) is proved in `Papers.arxiv_2507_00399.mainLLT_rank_pos` and `Papers.arxiv_2507_00399.mainLLT`.

---

### 2. Appendix B, Lemma B.1 (lines 1958–1962): $\mathrm{GL}_k(\mathbb{Z})$ Membership for $\gcd > 1$ and Determinant Sign at $k = 1$

- **Compiled statement (`arXiv:2507.00399v1`, Appendix B, Lemma B.1, lines 1958–1962)**: For $k \ge 1$ and integers $a_1, \dots, a_k$ not all zero, asserts the existence of $M \in \mathrm{Gl}_k(\mathbb{Z})$ whose bottom row is $(a_1, \dots, a_k)$ and whose determinant satisfies $\det(M) = \gcd(a_1, \dots, a_k) > 0$.
  1. In standard notation (consistent with Definition 3.4 and Lemma B.2), $\mathrm{GL}_k(\mathbb{Z})$ consists of unimodular integer matrices with $\det(M) \in \{\pm 1\}$; when $\gcd(a_1, \dots, a_k) > 1$, every integer matrix with bottom row $(a_1, \dots, a_k)$ has determinant divisible by $\gcd(a_1, \dots, a_k)$ and therefore cannot belong to $\mathrm{GL}_k(\mathbb{Z})$ (whereas $M \in M_k(\mathbb{Z}) \cap \mathrm{GL}_k(\mathbb{Q})$, which suffices for Lemma B.2 since Lemma B.2 divides by $\gcd(a_1, \dots, a_k)$ to reduce to the primitive case $\gcd = 1$).
  2. When $k = 1$ and $a_1 < 0$ (for example $a_1 = -1$), the unique $1 \times 1$ matrix with bottom row $(a_1)$ has $\det(M) = a_1 = -|a_1| < 0$, because negating a row other than the bottom row requires $k \ge 2$.
- **Counterexamples (`TwistingSpace.lean`)**:
  - `Papers.arxiv_2507_00399.not_exists_gl_int_bottomRow_two_zero_det_two` and `Papers.arxiv_2507_00399.not_exists_gl_int_bottomRow_two_zero` ($k = 2$, $(a_1, a_2) = (2, 0)$).
  - `Papers.arxiv_2507_00399.not_exists_int_matrix_fin_one_bottomRow_neg_one_det_one` ($k = 1$, $a_1 = -1$).
- **Repair (`TwistingSpace.lean`)**:
  - For all $k \ge 1$: `Papers.arxiv_2507_00399.exists_int_matrix_bottomRow_natAbs_det_eq_gcd` produces $M \in M_k(\mathbb{Z})$ with bottom row $a$ and $|\det M| = \gcd(a_1, \dots, a_k)$, and `Papers.arxiv_2507_00399.exists_gl_int_bottomRow_of_gcd_eq_one` produces $M \in \mathrm{GL}_k(\mathbb{Z})$ when $\gcd(a_1, \dots, a_k) = 1$.
  - For all $k \ge 2$: `Papers.arxiv_2507_00399.exists_int_matrix_bottomRow_det_eq_gcd` achieves positive determinant $\det M = +\gcd(a_1, \dots, a_k)$, and `Papers.arxiv_2507_00399.exists_gl_int_bottomRow_det_one_of_gcd_eq_one` achieves $M \in \mathrm{GL}_k(\mathbb{Z})$ with $\det M = 1$ when $\gcd(a_1, \dots, a_k) = 1$.

---

### 3. Section 5, Example 5(2) (line 1787): Vertical Marginal $\varphi_*(p_2)$ Prose Formula

- **Compiled remark (`arXiv:2507.00399v1`, Section 5, Example 5(2), line 1787)**: For the diffusive elevator walk $p_2 \in \mathcal{M}_2(\mathbb{Z}_4 \times \mathbb{Z})$ defined by $p_2(\pm 1, 0) = p_2(0, \pm 1) = 1/4$ and $0$ otherwise, the prose sentence following the displayed local limit theorem states that $\varphi_*(p_2)(b) = \sum_{a \in \mathbb{Z}_4} p_2(a, b)$ equals $1/2$ when $b = \pm 1$ and $0$ otherwise.
- **Discrepancy & Verification of Displayed Local Limit (`ExamplesInfinite.lean`)**: Summing $p_2(a, b)$ over $a \in \mathbb{Z}_4$ gives $\varphi_*(p_2)(0) = p_2(1, 0) + p_2(-1, 0) = 1/2$, $\varphi_*(p_2)(1) = p_2(0, 1) = 1/4$, $\varphi_*(p_2)(-1) = p_2(0, -1) = 1/4$, and $0$ for $|b| \ge 2$ (`Papers.arxiv_2507_00399.toReal_elevatorDiffusiveMarginalZ`, `Papers.arxiv_2507_00399.not_elevatorDiffusiveMarginalZ_prose_claim`). This true marginal has mean $0$ and variance $\Gamma = 1/2$ (`Papers.arxiv_2507_00399.walkCovMatrix_elevatorDiffusiveMarginalB`), for which $K_{\varphi_*(p_2)}^n(b) = (2\pi n \cdot (1/2))^{-1/2} \exp(-b^2 / (2 \cdot (1/2) n)) = (n\pi)^{-1/2} e^{-b^2/n}$ (`Papers.arxiv_2507_00399.heatKernel_elevatorDiffusiveMarginalB`). Consequently, the displayed local limit formula on line 1785,
  $$p_2^{(n)}(a, b) = \frac{\Theta_{p_2}(n, a, b)}{4\sqrt{n\pi}} e^{-b^2/n} + o(1/\sqrt{n}),$$
  holds exactly as printed (`Papers.arxiv_2507_00399.exists_convPow_elevatorDiffusivePMF_approx`).

## Source & Attribution

- **Title**: *The predicable dance of random walk: local limit theorems on finitely-generated abelian groups*
- **Author(s)**: Evan Randles, Yutong Yan
- **Copyright**: Copyright © 2025 Evan Randles, Yutong Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.00399 (`arXiv:2507.00399v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
