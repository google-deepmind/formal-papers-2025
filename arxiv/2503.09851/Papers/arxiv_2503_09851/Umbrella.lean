module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Shyntar, Thomas Hillen, "First
   and Second Moments and Fractional Anisotropy of General von Mises-Fisher and Peanut
   Distributions", arXiv:2503.09851 (v1), https://arxiv.org/abs/2503.09851. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09851.Anisotropy
import Papers.arxiv_2503_09851.Peanut
import Papers.arxiv_2503_09851.VonMisesFisher

/-!
# Moments and Fractional Anisotropy of General von Mises–Fisher and Peanut Distributions

Root export module for the Lean 4 formalization of:

* Alexandra Shyntar, Thomas Hillen, *"First and Second Moments and Fractional Anisotropy of
  General von Mises-Fisher and Peanut Distributions"*, `arXiv:2503.09851v1` (`CC BY 4.0`).

## Exported modules

* `Papers.arxiv_2503_09851.VonMisesFisher`: expectation and variance-covariance matrix of the
  $n$-dimensional unimodal and bimodal von Mises–Fisher distributions, half-integer modified
  Bessel ratio identities, and three-dimensional
  $\coth$ specializations (Eqs. (23)–(24)).
* `Papers.arxiv_2503_09851.Peanut`: antipodal vanishing of expectation and all odd moments for
  even spherical densities of the form $F(\theta^T A \theta)$ or $F(\theta^T A^{-1} \theta)$
  (Lemma 3.1, including the ODF Eq. (25) and Bingham Eq. (26) forms), fourth-moment polarization on
  $\mathbb{S}^{n-1}$, and the expectation and variance-covariance matrix of the $n$-dimensional
  peanut distribution.
* `Papers.arxiv_2503_09851.Anisotropy`: velocity-jump diffusion tensor
  (Definition 4.1, Eq. (30)), two- and three-dimensional fractional anisotropy indices
  $\mathrm{FA}_2, \mathrm{FA}_3$ and anisotropy ratio $R$, eigenvalues and
  uniform anisotropy bounds for the peanut distribution, and eigenvalues,
  bounds, and small/large-concentration asymptotic limits for the bimodal von Mises–Fisher
  distribution.
-/

public section

namespace Papers.arxiv_2503_09851

open Real

/-- Machine-checked counterexample to the printed sign in Eq. (36) (`main.tex:495`,
`arXiv:2503.09851v1`): for $A = I_3$ ($\hat{\lambda}_1 = \hat{\lambda}_2 = \hat{\lambda}_3 = 1$,
$\mathrm{tr}(A) = 3$), the true three-dimensional fractional anisotropy is $0$, whereas the
printed expression with $+ \hat{\lambda}_2$ in the first numerator term evaluates to
$\sqrt{8 / 225} = 2\sqrt{2}/15 \ne 0$. -/
theorem erratum_FA3_peanut_printed_sign_counterexample :
    let l₁ : ℝ := 1
    let l₂ : ℝ := 1
    let l₃ : ℝ := 1
    let trA : ℝ := 3
    let trueFA3 := Real.sqrt (2 * ((2 * l₁ - l₂ - l₃) ^ 2 + (2 * l₂ - l₁ - l₃) ^ 2 +
        (2 * l₃ - l₁ - l₂) ^ 2) /
      (3 * ((trA + 2 * l₁) ^ 2 + (trA + 2 * l₂) ^ 2 + (trA + 2 * l₃) ^ 2)))
    let printedFA3 := Real.sqrt (2 * ((2 * l₁ + l₂ - l₃) ^ 2 + (2 * l₂ - l₁ - l₃) ^ 2 +
        (2 * l₃ - l₁ - l₂) ^ 2) /
      (3 * ((trA + 2 * l₁) ^ 2 + (trA + 2 * l₂) ^ 2 + (trA + 2 * l₃) ^ 2)))
    trueFA3 = 0 ∧ printedFA3 = Real.sqrt (8 / 225) ∧ printedFA3 ≠ trueFA3 := by
  dsimp only
  have htrue : Real.sqrt (2 * ((2 * (1 : ℝ) - 1 - 1) ^ 2 + (2 * 1 - 1 - 1) ^ 2 +
      (2 * 1 - 1 - 1) ^ 2) /
      (3 * ((3 + 2 * 1) ^ 2 + (3 + 2 * 1) ^ 2 + (3 + 2 * 1) ^ 2))) = 0 := by
    norm_num
  have hprinted : Real.sqrt (2 * ((2 * (1 : ℝ) + 1 - 1) ^ 2 + (2 * 1 - 1 - 1) ^ 2 +
      (2 * 1 - 1 - 1) ^ 2) /
      (3 * ((3 + 2 * 1) ^ 2 + (3 + 2 * 1) ^ 2 + (3 + 2 * 1) ^ 2))) = Real.sqrt (8 / 225) := by
    norm_num
  refine ⟨htrue, hprinted, ?_⟩
  rw [htrue, hprinted]
  positivity

/-- Machine-checked counterexample to the omitted $s^2/\mu$ factor in the large-$k$ limit of
$\beta(k)$ (`main.tex:568`, `arXiv:2503.09851v1`): for $n = 3$, $s = 2$, $\mu = 1$,
$\lim_{k \to +\infty} \beta(k) = s^2/\mu = 4 \ne 1$. -/
theorem erratum_biVmfBeta_atTop_prefactor_counterexample :
    Filter.Tendsto (biVmfBeta 3 2 1) Filter.atTop (nhds 4) ∧
      ¬ Filter.Tendsto (biVmfBeta 3 2 1) Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto (biVmfBeta 3 2 1) Filter.atTop (nhds 4) := by
    convert tendsto_biVmfBeta_atTop (by decide : 1 ≤ 3) 2 1 using 2
    norm_num
  refine ⟨hlim, fun h1 ↦ ?_⟩
  have heq : (4 : ℝ) = 1 := tendsto_nhds_unique hlim h1
  norm_num at heq

end Papers.arxiv_2503_09851
