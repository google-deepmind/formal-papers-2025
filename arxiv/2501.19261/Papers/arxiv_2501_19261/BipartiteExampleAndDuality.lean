module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v1), https://arxiv.org/abs/2501.19261v1, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.BetaDensity
public import PaperLib.Probability.Distributions.FourParamBeta
public import Papers.arxiv_2501_19261.SchmidtOrbitAverages
public import Papers.arxiv_2501_19261.CliffordAntiFlatness
public import Papers.arxiv_2501_19261.HaarCovariance
public import Papers.arxiv_2501_19261.HaarMoments

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Product
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Beta.Square
import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Exact $2 \times d_B$ Bipartite Example, Marginal Law, and Entanglement–Magic Duality Breaking

This module formalizes Sections 5 and 6 of Iannotti–Esposito–Campos Venuti–Hamma
(`arXiv:2501.19261v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact $2 \times d_B$ conditional mean $\tilde{M}_{2, d_B}(e)$** (Section 5, Eqs. 39 & 41):
   `conditionalAvgMagicTwo`, `schmidtOrbitAvgM_two_eq_conditionalAvgMagicTwo`, boundary identities
   at $e = 0$ and $e = 1/2$, and the large-$d_B$ expansion bound
   `abs_conditionalAvgMagicTwo_sub_approx_le`.
2. **Repaired $2 \times d_B$ marginal entanglement law and density $P_{2, d_B}(e)$** (Section 5,
   Eqs. 40 & 42): `marginalELinPDFTwo`,
   `marginalELinPDFTwo_eq_fourParamBetaPDFReal`, unit normalization
   `integral_Ioo_marginalELinPDFTwo_eq_one`, recovery of the Haar mean
   `integral_conditionalAvgMagicTwo_mul_marginalELinPDFTwo`, and the Beta-product representation
   `hasLaw_linearEntanglementEntropy_two_mul` (the Haar pushforward theorem is proved in
   `MarginalEntanglementLaw`).
3. **Anti-flatness rewrite, asymptotic coefficient orders, and duality breaking** (Section 6,
   Eqs. 46–48): `universalEntanglementG`, the repaired Eq. (47) identity
   `schmidtOrbitAvgM_eq_antiFlatness_rewrite`, asymptotic coefficient bounds for
   $n_B \ge n_A \ge 2$,
   the explicit equal-$(e, \mathcal{F}_A)$ / distinct-$\bar{M}$ witness
   `exists_schmidtSpectrum_eq_entanglement_antiFlatness_ne_avgM`, and the local-unitary vs.
   Clifford reachability asymmetry `localUnitary_max_linearSE_product_lt_global_max`.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v1`):
  - Section 5, Eqs. (39)–(42) (lines 682–700).
  - Section 6, Eqs. (44)–(48) (lines 711–751).

## Formalization Notes

- Section 5, Eq. (40) (line 688): prints $d_B^2$ in the prefactor
  instead of $2^{d_B}$ (`marginalELinPDFTwo` repairs this;
  `integral_Ioo_printedPE2_ne_one_at_eight` witnesses non-normalization at $d_B = 8$).
- Section 6, Eq. (47) (line 737): the final expression drops the coefficient
  $\mu$ in front of $\sum_i \lambda_i^4$ (`schmidtOrbitAvgM_eq_antiFlatness_rewrite` restores
  `schmidtMu dA dB`).
- Section 6, Eq. (48) (line 744): states $\delta = O(1/d^2)$, which holds in the equal-dimension
  regime $d_A = d_B = \sqrt{d}$ (`abs_schmidtDelta_eqDim_le`), while the general asymmetric bound
  is $|\delta| \le 1505 / (d\,d_A^2)$ (`abs_schmidtDelta_le`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix Kronecker BigOperators

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Exact $2 \times d_B$ Conditional Mean $\tilde{M}_{2, d_B}(e)$ (Eqs. 39 & 41) -/

/-- Exact conditional Haar mean of $M_{\mathrm{lin}}$ at fixed linear entanglement $e$ for a
$2 \times d_B$ bipartite pure state (Section 5, Eq. 39):
$\tilde{M}_{2, d_B}(e) =
\frac{5 d_B^2 - 24 d_B e^2 + 24 d_B e - d_B - 60 e^2}{5 d_B (d_B + 3)}$. -/
@[nolint defsWithUnderscore]
noncomputable def conditionalAvgMagicTwo (dB e : ℝ) : ℝ :=
  (5 * dB ^ 2 - 24 * dB * e ^ 2 + 24 * dB * e - dB - 60 * e ^ 2) / (5 * dB * (dB + 3))

/-- Definitional unfolding of `conditionalAvgMagicTwo`. -/
lemma conditionalAvgMagicTwo_def (dB e : ℝ) :
    conditionalAvgMagicTwo dB e =
      (5 * dB ^ 2 - 24 * dB * e ^ 2 + 24 * dB * e - dB - 60 * e ^ 2) /
        (5 * dB * (dB + 3)) := by rfl

private lemma sum_qubitIdx_one {α : Type*} [AddCommMonoid α] (f : QubitIdx 1 → α) :
    ∑ i : QubitIdx 1, f i = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  let e : QubitIdx 1 ≃ Fin 2 :=
    { toFun := fun x ↦ x 0
      invFun := fun b _ ↦ b
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun b ↦ f (fun _ ↦ b)) fun x ↦ by
    congr 1; funext i; fin_cases i; rfl]
  exact Fin.sum_univ_two _

private lemma two_qubitIdx_sum_pow_three_four {lam : QubitIdx 1 → ℝ} (hsum : ∑ i, lam i = 1) :
    let e : ℝ := 1 - ∑ i, lam i ^ 2
    (∑ i, lam i ^ 3) = 1 - (3 / 2) * e ∧ (∑ i, lam i ^ 4) = 1 - 2 * e + (1 / 2) * e ^ 2 := by
  rw [sum_qubitIdx_one] at hsum ⊢
  simp only [sum_qubitIdx_one]
  set a : ℝ := lam (fun _ ↦ 0)
  set b : ℝ := lam (fun _ ↦ 1)
  have hba : b = 1 - a := by linarith
  rw [hba]
  constructor <;> ring

private lemma two_pow_sub_three_ne_zero_local (n : ℕ) : (2 : ℝ) ^ n - 3 ≠ 0 := by
  intro h
  have hnat : (2 : ℕ) ^ n = 3 := Nat.cast_injective
    (by simpa using sub_eq_zero.mp h : ((2 ^ n : ℕ) : ℝ) = 3)
  cases n with
  | zero => norm_num at hnat
  | succ k => have : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega); omega

private lemma conditionalAvgMagicTwo_alg {dB e : ℝ}
    (hdB0 : dB ≠ 0) (hdB3m : dB - 3 ≠ 0) (hdB3p : dB + 3 ≠ 0) :
    schmidtAlpha 2 dB + schmidtBeta 2 dB * e + schmidtGamma 2 dB * e ^ 2 +
        schmidtDelta 2 dB * (1 - (3 / 2) * e) +
        schmidtMu 2 dB * (1 - 2 * e + (1 / 2) * e ^ 2) =
      conditionalAvgMagicTwo dB e := by
  rw [schmidtAlpha_def, schmidtBeta_def, schmidtGamma_def, schmidtDelta_def, schmidtMu_def,
    conditionalAvgMagicTwo_def]
  rw [show (2 : ℝ) ^ 2 - 9 = -5 by norm_num,
    show dB ^ 2 - 9 = (dB - 3) * (dB + 3) by ring]
  field_simp [hdB0, hdB3m, hdB3p]
  ring

/-- **Exact $2 \times d_B$ conditional mean** (Section 5, Eq. 39):
for $d_A = 2$ ($n_A = 1$) and any normalized Schmidt spectrum $\lambda$ with linear entanglement
$e = E_{\mathrm{lin}}(\psi^{\boldsymbol{\lambda}})$,
$\bar{M}(\psi^{\boldsymbol{\lambda}}) = \tilde{M}_{2, d_B}(e)$. -/
theorem schmidtOrbitAvgM_two_eq_conditionalAvgMagicTwo {nB : ℕ}
    (ι : QubitIdx 1 ↪ QubitIdx nB) {lam : QubitIdx 1 → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    schmidtOrbitAvgM (schmidtRefState ι lam) =
      conditionalAvgMagicTwo ((2 : ℝ) ^ nB)
        (linearEntanglementEntropy (schmidtRefState ι lam)) := by
  have he : linearEntanglementEntropy (schmidtRefState ι lam) = 1 - ∑ i, lam i ^ 2 :=
    linearEntanglementEntropy_schmidtRefState ι hnonneg
  obtain ⟨hs3, hs4⟩ := two_qubitIdx_sum_pow_three_four hsum
  rw [schmidtOrbitAvgM_schmidtRef ι hnonneg hsum, he, hs3, hs4]
  simp only [pow_one]
  exact conditionalAvgMagicTwo_alg (pow_ne_zero nB (by norm_num))
    (two_pow_sub_three_ne_zero_local nB) (by positivity)

/-- Consistency check of Eq. (39) at $e = 0$ (separable states):
$\tilde{M}_{2, d_B}(0) = 1 - \frac{16}{5(d_B + 3)}$. -/
theorem conditionalAvgMagicTwo_zero {dB : ℝ} (hdB0 : dB ≠ 0) (hdB3p : dB + 3 ≠ 0) :
    conditionalAvgMagicTwo dB 0 = 1 - 16 / (5 * (dB + 3)) := by
  rw [conditionalAvgMagicTwo_def]
  field_simp [hdB0, hdB3p]
  ring

/-- Consistency check of Eq. (39) at $e = 1/2$ (maximally entangled $2 \times d_B$ states),
matching `schmidtOrbitAvgM_maxEntangled`. -/
theorem conditionalAvgMagicTwo_half (dB : ℝ) :
    conditionalAvgMagicTwo dB (1 / 2) = (dB ^ 2 + dB - 3) / (dB * (dB + 3)) := by
  rw [conditionalAvgMagicTwo_def,
    show 5 * dB ^ 2 - 24 * dB * (1 / 2) ^ 2 + 24 * dB * (1 / 2) - dB - 60 * (1 / 2) ^ 2 =
      5 * (dB ^ 2 + dB - 3) by ring,
    show 5 * dB * (dB + 3) = 5 * (dB * (dB + 3)) by ring]
  exact mul_div_mul_left _ _ (by norm_num)

/-- Consistency check of `conditionalAvgMagicTwo ((2 : ℝ) ^ nB) (1 / 2)` against
`schmidtOrbitAvgM_maxEntangled` for $n_A = 1$. -/
theorem conditionalAvgMagicTwo_half_eq_schmidtOrbitAvgM_maxEntangled {nB : ℕ}
    (ι : QubitIdx 1 ↪ QubitIdx nB) :
    conditionalAvgMagicTwo ((2 : ℝ) ^ nB) (1 / 2) =
      schmidtOrbitAvgM (schmidtRefState ι (fun _ ↦ ((2 : ℝ) ^ 1)⁻¹)) := by
  rw [schmidtOrbitAvgM_maxEntangled ι, conditionalAvgMagicTwo_half]
  set dB : ℝ := (2 : ℝ) ^ nB
  have hdB0 : dB ≠ 0 := pow_ne_zero nB (by norm_num)
  have hdB3m : dB - 3 ≠ 0 := two_pow_sub_three_ne_zero_local nB
  have hdB3p : dB + 3 ≠ 0 := by positivity
  have hden2 : ((2 : ℝ) ^ 1) ^ 3 * (dB - 3) * dB * (dB + 3) ≠ 0 := by
    rw [pow_one]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hdB3m) hdB0) hdB3p
  rw [div_eq_div_iff (mul_ne_zero hdB0 hdB3p) hden2]
  norm_num
  ring

/-- **Large-$d_B$ expansion bound** (Section 5, Eq. 41): for $d_B \ge 4$ and $e \in [0, 1/2]$,
$|\tilde{M}_{2, d_B}(e) - (1 - \frac{8(3e^2 - 3e + 2)}{5 d_B})| \le \frac{10}{d_B^2}$. -/
theorem abs_conditionalAvgMagicTwo_sub_approx_le {dB e : ℝ}
    (hdB : 4 ≤ dB) (he0 : 0 ≤ e) (he1 : e ≤ 1 / 2) :
    |conditionalAvgMagicTwo dB e - (1 - 8 * (3 * e ^ 2 - 3 * e + 2) / (5 * dB))| ≤
      10 / dB ^ 2 := by
  have hdB0 : dB ≠ 0 := by linarith
  have hdB3p : dB + 3 ≠ 0 := by linarith
  have hdiff :
      conditionalAvgMagicTwo dB e - (1 - 8 * (3 * e ^ 2 - 3 * e + 2) / (5 * dB)) =
        12 * (e ^ 2 - 6 * e + 4) / (5 * dB * (dB + 3)) := by
    rw [conditionalAvgMagicTwo_def]
    field_simp [hdB0, hdB3p]
    ring
  rw [hdiff, abs_div]
  have hpoly_nonneg : 0 ≤ e ^ 2 - 6 * e + 4 := by nlinarith
  have hpoly_le : e ^ 2 - 6 * e + 4 ≤ 4 := by nlinarith
  have hnum : |12 * (e ^ 2 - 6 * e + 4)| ≤ 48 := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have hden : 5 * dB ^ 2 ≤ |5 * dB * (dB + 3)| := by
    rw [abs_of_pos (by positivity)]; nlinarith
  refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ dB ^ 2 := sq_nonneg dB
  linarith

/-! ### Part 2: Repaired Marginal Density $P_{2, d_B}(e)$ and Eq. (42) Recovery -/

/-- Repaired marginal density $P_{2, d_B}(e)$ of linear entanglement entropy for $2 \times d_B$
Haar random pure states on $(0, 1/2)$ (Section 5, Eq. 40, replacing
the misprinted prefactor $d_B^2$ with $2^{d_B}$). -/
@[nolint defsWithUnderscore]
noncomputable def marginalELinPDFTwo (dB e : ℝ) : ℝ :=
  if 0 < e ∧ e < 1 / 2 then
    (2 : ℝ) ^ dB * e ^ (dB - 2) * Real.sqrt (1 - 2 * e) * Real.Gamma (dB + 1 / 2) /
      (Real.sqrt Real.pi * Real.Gamma (dB - 1))
  else
    0

/-- Definitional unfolding of `marginalELinPDFTwo`. -/
lemma marginalELinPDFTwo_def (dB e : ℝ) :
    marginalELinPDFTwo dB e =
      if 0 < e ∧ e < 1 / 2 then
        (2 : ℝ) ^ dB * e ^ (dB - 2) * Real.sqrt (1 - 2 * e) * Real.Gamma (dB + 1 / 2) /
          (Real.sqrt Real.pi * Real.Gamma (dB - 1))
      else
        0 := by rfl

private lemma gamma_three_halves_eq : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
  have h := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  linarith

/-- For $1 < d_B$, `marginalELinPDFTwo dB e` coincides identically on $\mathbb{R}$ with the
four-parameter Beta density `fourParamBetaPDFReal (dB - 1) (3 / 2) 0 (1 / 2) e`. -/
theorem marginalELinPDFTwo_eq_fourParamBetaPDFReal {dB : ℝ} (hdB : 1 < dB) (e : ℝ) :
    marginalELinPDFTwo dB e =
      ProbabilityTheory.fourParamBetaPDFReal (dB - 1) (3 / 2) 0 (1 / 2) e := by
  rw [marginalELinPDFTwo_def, ProbabilityTheory.fourParamBetaPDFReal_def]
  by_cases he : 0 < e ∧ e < 1 / 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd he h),
      ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
    have h12e : 0 < 1 - 2 * e := by linarith [he.2]
    have hhalf_e : (1 / 2 : ℝ) - e = (1 - 2 * e) * (1 / 2) := by ring
    have hsqrt : (1 / 2 - e) ^ ((3 / 2 : ℝ) - 1) =
        Real.sqrt (1 - 2 * e) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, hhalf_e,
        Real.mul_rpow h12e.le (by norm_num), Real.sqrt_eq_rpow]
    have hspan : (1 / 2 - 0 : ℝ) ^ (dB - 1 + 3 / 2 - 1) =
        (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (dB - 1) := by
      rw [sub_zero, show dB - 1 + 3 / 2 - 1 = (1 / 2 : ℝ) + (dB - 1) by ring,
        Real.rpow_add (by norm_num)]
    have hpow2 : (2 : ℝ) ^ dB = 2 * ((1 / 2 : ℝ) ^ (dB - 1))⁻¹ := by
      rw [one_div, Real.inv_rpow (by norm_num), inv_inv,
        show dB = 1 + (dB - 1) by ring, Real.rpow_add (by norm_num), Real.rpow_one,
        show (1 + (dB - 1) : ℝ) - 1 = dB - 1 by ring]
    have hbeta : ProbabilityTheory.beta (dB - 1) (3 / 2) =
        Real.Gamma (dB - 1) * (Real.sqrt Real.pi / 2) / Real.Gamma (dB + 1 / 2) := by
      rw [ProbabilityTheory.beta, gamma_three_halves_eq,
        show dB - 1 + 3 / 2 = dB + 1 / 2 by ring]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hg1 : Real.Gamma (dB - 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (sub_pos.mpr hdB)).ne'
    have hg2 : Real.Gamma (dB + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have h2r : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2d : (1 / 2 : ℝ) ^ (dB - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num) _).ne'
    rw [sub_zero, hsqrt, hspan, hbeta, hpow2]
    field_simp [hpi, hg1, hg2, h2r, h2d]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he),
      ite_eq_right_iff.mpr (fun h ↦ absurd h he)]

/-- For $1 < d_B$, `marginalELinPDFTwo dB e` is non-negative everywhere. -/
theorem marginalELinPDFTwo_nonneg {dB : ℝ} (hdB : 1 < dB) (e : ℝ) :
    0 ≤ marginalELinPDFTwo dB e := by
  rw [marginalELinPDFTwo_eq_fourParamBetaPDFReal hdB e]
  exact ProbabilityTheory.fourParamBetaPDFReal_nonneg (sub_pos.mpr hdB) (by norm_num) e

/-- For $1 < d_B$, the repaired marginal density integrates to $1$ on $(0, 1/2)$:
$\int_0^{1/2} P_{2, d_B}(e)\,\mathrm{d}e = 1$. -/
theorem integral_Ioo_marginalELinPDFTwo_eq_one {dB : ℝ} (hdB : 1 < dB) :
    ∫ e in Ioo 0 (1 / 2), marginalELinPDFTwo dB e = 1 := by
  simp_rw [marginalELinPDFTwo_eq_fourParamBetaPDFReal hdB]
  exact ProbabilityTheory.integral_Ioo_fourParamBetaPDFReal_eq_one
    (sub_pos.mpr hdB) (by norm_num) (by norm_num)

/-- Erratum witness for Section 5, Eq. (40): with the printed
prefactor $d_B^2$ in place of $2^{d_B}$, the $d_B = 8$ density integrates to $1/4 \neq 1$. -/
theorem integral_Ioo_printedPE2_ne_one_at_eight :
    (∫ e in Ioo 0 (1 / 2),
      (8 : ℝ) ^ 2 * e ^ ((8 : ℝ) - 2) * Real.sqrt (1 - 2 * e) * Real.Gamma (8 + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma (8 - 1))) ≠ 1 := by
  have hfun : EqOn
      (fun e : ℝ ↦ (8 : ℝ) ^ 2 * e ^ ((8 : ℝ) - 2) * Real.sqrt (1 - 2 * e) *
        Real.Gamma (8 + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma (8 - 1)))
      (fun e : ℝ ↦ (1 / 4 : ℝ) * marginalELinPDFTwo 8 e) (Ioo 0 (1 / 2)) := by
    intro e he
    dsimp only
    rw [marginalELinPDFTwo_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨he.1, he.2⟩ h)]
    have htwo : (2 : ℝ) ^ (8 : ℝ) = 256 := by norm_cast
    rw [htwo]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hfun, integral_const_mul,
    integral_Ioo_marginalELinPDFTwo_eq_one (by norm_num)]
  norm_num

private lemma integral_quad_betaMeasure {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (c0 c1 c2 : ℝ) :
    ∫ x : ℝ, (c0 + c1 * x + c2 * x ^ 2) ∂betaMeasure p q =
      c0 + c1 * (p / (p + q)) + c2 * ((p / (p + q)) * ((p + 1) / (p + q + 1))) := by
  have : IsProbabilityMeasure (betaMeasure p q) := isProbabilityMeasureBeta hp hq
  have hi0 : Integrable (fun _ : ℝ ↦ c0) (betaMeasure p q) := integrable_const c0
  have hi1 : Integrable (fun x : ℝ ↦ c1 * x) (betaMeasure p q) := by
    simpa only [pow_one] using (TauCeti.Probability.integrable_pow_betaMeasure hp hq 1).const_mul c1
  have hi2 : Integrable (fun x : ℝ ↦ c2 * x ^ 2) (betaMeasure p q) :=
    (TauCeti.Probability.integrable_pow_betaMeasure hp hq 2).const_mul c2
  rw [integral_add (f := fun x : ℝ ↦ c0 + c1 * x) (g := fun x : ℝ ↦ c2 * x ^ 2)
      (hi0.add hi1) hi2,
    integral_add (f := fun _ : ℝ ↦ c0) (g := fun x : ℝ ↦ c1 * x) hi0 hi1,
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, integral_const_mul,
    TauCeti.Probability.integral_id_betaMeasure hp hq,
    TauCeti.Probability.integral_pow_betaMeasure_eq_prod hp hq 2]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, add_zero, Nat.cast_one,
    one_mul]

private lemma conditionalAvgMagicTwo_moment_alg {dB : ℝ} (hdB : 1 < dB) :
    let c0 : ℝ := (5 * dB ^ 2 - dB) / (5 * dB * (dB + 3))
    let c1 : ℝ := (12 * dB) / (5 * dB * (dB + 3))
    let c2 : ℝ := -(6 * dB + 15) / (5 * dB * (dB + 3))
    c0 + c1 * ((dB - 1) / ((2 * dB + 1) / 2)) +
        c2 * (((dB - 1) / ((2 * dB + 1) / 2)) *
          ((dB - 1 + 1) / ((2 * dB + 3) / 2))) =
      1 - 4 / (2 * dB + 3) := by
  intro c0 c1 c2
  dsimp only [c0, c1, c2]
  have hdB0 : dB ≠ 0 := by linarith
  have hdB3p : dB + 3 ≠ 0 := by linarith
  have h2dB1 : 2 * dB + 1 ≠ 0 := by linarith
  have h2dB3 : 2 * dB + 3 ≠ 0 := by linarith
  field_simp [hdB0, hdB3p, h2dB1, h2dB3]
  ring

/-- **Exact recovery of the Haar mean by integrating Eq. (39) against Eq. (40)**
(Section 5, Eq. 42, line 699): for all $1 < d_B$,
$\int_0^{1/2} \tilde{M}_{2, d_B}(e)\,P_{2, d_B}(e)\,\mathrm{d}e = 1 - \frac{4}{2 d_B + 3}$. -/
theorem integral_conditionalAvgMagicTwo_mul_marginalELinPDFTwo {dB : ℝ} (hdB : 1 < dB) :
    ∫ e in Ioo 0 (1 / 2), conditionalAvgMagicTwo dB e * marginalELinPDFTwo dB e =
      1 - 4 / (2 * dB + 3) := by
  have hp : 0 < dB - 1 := sub_pos.mpr hdB
  have hq : (0 : ℝ) < 3 / 2 := by norm_num
  have hab : (0 : ℝ) < 1 / 2 := by norm_num
  have hIoo : (∫ e in Ioo 0 (1 / 2), conditionalAvgMagicTwo dB e * marginalELinPDFTwo dB e) =
      ∫ e, ProbabilityTheory.fourParamBetaPDFReal (dB - 1) (3 / 2) 0 (1 / 2) e *
        conditionalAvgMagicTwo dB e := by
    rw [← integral_indicator measurableSet_Ioo]
    congr 1; funext e
    by_cases he : e ∈ Ioo 0 (1 / 2)
    · rw [indicator_of_mem he, marginalELinPDFTwo_eq_fourParamBetaPDFReal hdB, mul_comm]
    · rw [indicator_of_notMem he, ProbabilityTheory.fourParamBetaPDFReal_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.1, h.2⟩ he), zero_mul]
  rw [hIoo]
  have htrans : (∫ y, conditionalAvgMagicTwo dB y
      ∂ProbabilityTheory.fourParamBetaMeasure (dB - 1) (3 / 2) 0 (1 / 2)) =
    ∫ y, ProbabilityTheory.fourParamBetaPDFReal (dB - 1) (3 / 2) 0 (1 / 2) y *
      conditionalAvgMagicTwo dB y := by
    simpa only [smul_eq_mul] using
      ProbabilityTheory.integral_fourParamBetaMeasure_eq hp hq hab (conditionalAvgMagicTwo dB)
  rw [← htrans, ProbabilityTheory.fourParamBetaMeasure_def]
  have hcont : Continuous (conditionalAvgMagicTwo dB) := by
    rw [show conditionalAvgMagicTwo dB = fun e ↦
        (5 * dB ^ 2 - 24 * dB * e ^ 2 + 24 * dB * e - dB - 60 * e ^ 2) / (5 * dB * (dB + 3)) from
      funext (conditionalAvgMagicTwo_def dB)]
    fun_prop
  rw [integral_map (by fun_prop) hcont.aestronglyMeasurable]
  set c0 : ℝ := (5 * dB ^ 2 - dB) / (5 * dB * (dB + 3))
  set c1 : ℝ := (12 * dB) / (5 * dB * (dB + 3))
  set c2 : ℝ := -(6 * dB + 15) / (5 * dB * (dB + 3))
  have hpoly : (fun x : ℝ ↦ conditionalAvgMagicTwo dB (0 + (1 / 2 - 0) * x)) =
      fun x ↦ c0 + c1 * x + c2 * x ^ 2 := by
    funext x
    rw [conditionalAvgMagicTwo_def]
    dsimp [c0, c1, c2]
    ring
  rw [hpoly, integral_quad_betaMeasure hp hq c0 c1 c2,
    show dB - 1 + 3 / 2 = (2 * dB + 1) / 2 by ring,
    show (2 * dB + 1) / 2 + 1 = (2 * dB + 3) / 2 by ring]
  exact conditionalAvgMagicTwo_moment_alg hdB

/-- Equality between the Eq. (42) conditional integral and the $(1 + n_B)$-qubit Haar expectation
$\mathbb{E}_U[M_{\mathrm{lin}}(U \rho U^\dagger)]$ for all $n_B \ge 1$. -/
theorem integral_conditionalAvgMagicTwo_mul_marginalELinPDFTwo_eq_haarIntegral
    {nB : ℕ} (hnB : 1 ≤ nB) {ρ : Matrix (QubitIdx (1 + nB)) (QubitIdx (1 + nB)) ℂ}
    (hρ : IsPureStateMatrix ρ) :
    (∫ e in Ioo 0 (1 / 2), conditionalAvgMagicTwo ((2 : ℝ) ^ nB) e *
        marginalELinPDFTwo ((2 : ℝ) ^ nB) e) =
      ∫ U : Matrix.unitaryGroup (QubitIdx (1 + nB)) ℂ,
        linearStabilizerEntropy (unitaryConj U ρ)
          ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (1 + nB)) ℂ) := by
  have hdB : (1 : ℝ) < (2 : ℝ) ^ nB := by
    calc (1 : ℝ) < 2 := by norm_num
      _ = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ nB := pow_le_pow_right₀ (by norm_num) hnB
  rw [integral_conditionalAvgMagicTwo_mul_marginalELinPDFTwo hdB,
    haarIntegral_linearStabilizerEntropy_pureState (1 + nB) hρ, pow_add, pow_one]

/-- Exact Beta-product representation for the $2 \times d_B$ linear entanglement law:
if $T \sim \mathrm{Beta}(d_B, d_B)$ and $S \sim \mathrm{Beta}(d_B - 1, 1)$ are independent, then
$\frac{1}{2} (4 T (1 - T)) S \sim \mathrm{FourParamBeta}(d_B - 1, \frac{3}{2}, 0, \frac{1}{2})$. -/
theorem hasLaw_linearEntanglementEntropy_two_mul {dB : ℝ} (hdB : 1 < dB) :
    ((betaMeasure dB dB).prod (betaMeasure (dB - 1) 1)).map
      (fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * (4 * z.1 * (1 - z.1)) * z.2) =
      ProbabilityTheory.fourParamBetaMeasure (dB - 1) (3 / 2) 0 (1 / 2) := by
  have hp : 0 < dB - 1 := sub_pos.mpr hdB
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hdB_pos : 0 < dB := by linarith
  have : IsProbabilityMeasure (betaMeasure dB dB) := isProbabilityMeasureBeta hdB_pos hdB_pos
  have : IsProbabilityMeasure (betaMeasure (dB - 1) 1) := isProbabilityMeasureBeta hp h1
  have : IsProbabilityMeasure (betaMeasure dB (1 / 2)) := isProbabilityMeasureBeta hdB_pos hhalf
  have hT_sq : (betaMeasure dB dB).map (fun t ↦ 4 * t * (1 - t)) = betaMeasure dB (1 / 2) := by
    have hfun : (fun t : ℝ ↦ 4 * t * (1 - t)) =
        (fun u : ℝ ↦ 1 - u) ∘ (fun t : ℝ ↦ (-1 + 2 * t) ^ 2) := by
      funext t; dsimp; ring
    rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
      TauCeti.Probability.betaMeasure_map_centered_sq dB,
      TauCeti.Probability.betaMeasure_map_one_sub]
  have h_prod : ((betaMeasure (dB - 1) 1).prod (betaMeasure dB (1 / 2))).map
      (fun z : ℝ × ℝ ↦ z.1 * z.2) = betaMeasure (dB - 1) (3 / 2) := by
    have hadd := TauCeti.Probability.map_mul_prod_betaMeasure hp h1 hhalf
    rwa [show dB - 1 + 1 = dB by ring, show (1 : ℝ) + 1 / 2 = 3 / 2 by ring] at hadd
  have hswap : ((betaMeasure dB dB).prod (betaMeasure (dB - 1) 1)).map
      (fun z : ℝ × ℝ ↦ z.2 * (4 * z.1 * (1 - z.1))) = betaMeasure (dB - 1) (3 / 2) := by
    have hmap : ((betaMeasure dB dB).prod (betaMeasure (dB - 1) 1)).map
        (fun z : ℝ × ℝ ↦ (z.2, 4 * z.1 * (1 - z.1))) =
        (betaMeasure (dB - 1) 1).prod (betaMeasure dB (1 / 2)) := by
      have hdecomp : (fun z : ℝ × ℝ ↦ (z.2, 4 * z.1 * (1 - z.1))) =
          Prod.swap ∘ Prod.map (fun t ↦ 4 * t * (1 - t)) id := by
        funext z; rfl
      rw [hdecomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_prod_map (betaMeasure dB dB) (betaMeasure (dB - 1) 1)
          (by fun_prop) measurable_id,
        Measure.map_id, hT_sq, Measure.prod_swap]
    rw [show (fun z : ℝ × ℝ ↦ z.2 * (4 * z.1 * (1 - z.1))) =
        (fun w : ℝ × ℝ ↦ w.1 * w.2) ∘ (fun z : ℝ × ℝ ↦ (z.2, 4 * z.1 * (1 - z.1))) by rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hmap, h_prod]
  rw [ProbabilityTheory.fourParamBetaMeasure_def]
  have hscale : (fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * (4 * z.1 * (1 - z.1)) * z.2) =
      (fun w : ℝ ↦ 0 + (1 / 2 - 0) * w) ∘ (fun z : ℝ × ℝ ↦ z.2 * (4 * z.1 * (1 - z.1))) := by
    funext z; dsimp; ring
  rw [hscale, ← Measure.map_map (by fun_prop) (by fun_prop), hswap]

/-! ### Part 3: Section 6 Anti-Flatness Rewrite, Asymptotics, and Duality Breaking -/

/-- Universal entanglement function $G(e)$ of Section 6 (line 741):
$G(e) = \alpha + \delta + (\beta - 2\delta) e + (\gamma + \delta) e^2$. -/
@[nolint defsWithUnderscore]
noncomputable def universalEntanglementG (dA dB e : ℝ) : ℝ :=
  schmidtAlpha dA dB + schmidtDelta dA dB +
    (schmidtBeta dA dB - 2 * schmidtDelta dA dB) * e +
    (schmidtGamma dA dB + schmidtDelta dA dB) * e ^ 2

/-- Definitional unfolding of `universalEntanglementG`. -/
lemma universalEntanglementG_def (dA dB e : ℝ) :
    universalEntanglementG dA dB e =
      schmidtAlpha dA dB + schmidtDelta dA dB +
        (schmidtBeta dA dB - 2 * schmidtDelta dA dB) * e +
        (schmidtGamma dA dB + schmidtDelta dA dB) * e ^ 2 := by rfl

/-- **Repaired anti-flatness rewrite** (Section 6, Eq. 47, restoring the
omitted coefficient $\mu$ before $\sum_i \lambda_i^4$):
$\bar{M}(\psi^{\boldsymbol{\lambda}}) = \delta\,\mathcal{F}_A(\psi^{\boldsymbol{\lambda}}) +
G(e) + \mu \sum_i \lambda_i^4$. -/
theorem schmidtOrbitAvgM_eq_antiFlatness_rewrite {nA nB : ℕ}
    (ι : QubitIdx nA ↪ QubitIdx nB) {lam : QubitIdx nA → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    let e : ℝ := linearEntanglementEntropy (schmidtRefState ι lam)
    schmidtOrbitAvgM (schmidtRefState ι lam) =
      schmidtDelta dA dB * antiFlatness (schmidtRefState ι lam) +
        universalEntanglementG dA dB e + schmidtMu dA dB * (∑ i, lam i ^ 4) := by
  intro dA dB e
  rw [schmidtOrbitAvgM_schmidtRef ι hnonneg hsum, antiFlatness_schmidtRefState ι hnonneg,
    universalEntanglementG_def]
  have hs2 : ∑ i, lam i ^ 2 = 1 - e := by
    dsimp [e]; rw [linearEntanglementEntropy_schmidtRefState ι hnonneg]; ring
  rw [hs2]
  ring

/-- Equivalent anti-flatness rewrite expressed via `splitBipartite` on the $(n_A + n_B)$-qubit
reindexing of `schmidtRefState ι lam`. -/
theorem schmidtOrbitAvgM_eq_antiFlatness_rewrite_splitBipartite {nA nB : ℕ}
    (ι : QubitIdx nA ↪ QubitIdx nB) {lam : QubitIdx nA → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    let ρ : Matrix (QubitIdx (nA + nB)) (QubitIdx (nA + nB)) ℂ :=
      Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm
        (schmidtRefState ι lam)
    let e : ℝ := linearEntanglementEntropy (splitBipartite ρ)
    schmidtOrbitAvgM (splitBipartite ρ) =
      schmidtDelta dA dB * antiFlatness (splitBipartite ρ) +
        universalEntanglementG dA dB e + schmidtMu dA dB * (∑ i, lam i ^ 4) := by
  intro dA dB ρ e
  have hsp : splitBipartite ρ = schmidtRefState ι lam := by
    ext p q; simp [splitBipartite_apply, ρ, Matrix.reindex_apply]
  have he_eq : e = linearEntanglementEntropy (schmidtRefState ι lam) := by
    dsimp [e]; rw [hsp]
  change schmidtOrbitAvgM (splitBipartite ρ) =
    schmidtDelta dA dB * antiFlatness (splitBipartite ρ) +
      universalEntanglementG dA dB e + schmidtMu dA dB * (∑ i, lam i ^ 4)
  rw [hsp, he_eq]
  exact schmidtOrbitAvgM_eq_antiFlatness_rewrite ι hnonneg hsum

private lemma two_pow_ge_four {n : ℕ} (hn : 2 ≤ n) : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
  calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn

/-- Asymptotic order of $\alpha$ (Section 6, Eq. 48): for $n_A, n_B \ge 2$ ($d = d_A d_B$),
$|\alpha - 1| \le 39 / d$ (so $\alpha = 1 + O(1/d) = O(1)$). -/
theorem abs_schmidtAlpha_sub_one_le {nA nB : ℕ} (hnA : 2 ≤ nA) (hnB : 2 ≤ nB) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    let d : ℝ := dA * dB
    |schmidtAlpha dA dB - 1| ≤ 39 / d := by
  intro dA dB d
  have hdA : 4 ≤ dA := two_pow_ge_four hnA
  have hdB : 4 ≤ dB := two_pow_ge_four hnB
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hsubA : dA / 4 ≤ dA - 3 := by linarith
  have hsubB : dB / 4 ≤ dB - 3 := by linarith
  have hmul_sub : d / 16 ≤ (dA - 3) * (dB - 3) := by
    dsimp [d]; nlinarith
  have hsub_pos : 0 < (dA - 3) * (dB - 3) := by nlinarith
  have hmul_add : d ≤ (dA + 3) * (dB + 3) := by
    dsimp [d]; nlinarith
  have h1 : 1 / ((dA - 3) * (dB - 3)) ≤ 16 / d := by
    rw [div_le_div_iff₀ hsub_pos hd_pos]
    linarith
  have h2 : 5 / ((dA + 3) * (dB + 3)) ≤ 5 / d := by
    rw [div_le_div_iff₀ (by positivity) hd_pos]
    linarith
  rw [schmidtAlpha_def,
    show 1 - 4 / 3 * (8 / d + 5 / ((dA + 3) * (dB + 3)) - 1 / ((dA - 3) * (dB - 3))) - 1 =
      -(4 / 3) * (8 / d + 5 / ((dA + 3) * (dB + 3)) - 1 / ((dA - 3) * (dB - 3))) by ring,
    abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
  have htri : |8 / d + 5 / ((dA + 3) * (dB + 3)) - 1 / ((dA - 3) * (dB - 3))| ≤ 29 / d := by
    have hsum_nn : 0 ≤ 8 / d + 5 / ((dA + 3) * (dB + 3)) := by positivity
    have hinv_nn : 0 ≤ 1 / ((dA - 3) * (dB - 3)) := div_nonneg (by norm_num) hsub_pos.le
    have hle1 := abs_sub (8 / d + 5 / ((dA + 3) * (dB + 3))) (1 / ((dA - 3) * (dB - 3)))
    rw [abs_of_nonneg hsum_nn, abs_of_nonneg hinv_nn] at hle1
    have hsum29 : 8 / d + 5 / ((dA + 3) * (dB + 3)) + 1 / ((dA - 3) * (dB - 3)) ≤ 29 / d := by
      have hring : 8 / d + 5 / d + 16 / d = 29 / d := by ring
      linarith
    exact hle1.trans hsum29
  calc (4 / 3 : ℝ) * |8 / d + 5 / ((dA + 3) * (dB + 3)) - 1 / ((dA - 3) * (dB - 3))|
      ≤ (4 / 3 : ℝ) * (29 / d) := by gcongr
    _ = (116 / 3) / d := by ring
    _ ≤ 39 / d := by rw [div_le_div_iff₀ hd_pos hd_pos]; linarith

/-- Asymptotic order of $\beta$ (Section 6, Eq. 48): for $n_A, n_B \ge 2$,
$|\beta| \le 24 / d$. -/
theorem abs_schmidtBeta_le {nA nB : ℕ} (hnA : 2 ≤ nA) (hnB : 2 ≤ nB) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    |schmidtBeta dA dB| ≤ 24 / (dA * dB) := by
  intro dA dB
  have hdA : 4 ≤ dA := two_pow_ge_four hnA
  have hdB : 4 ≤ dB := two_pow_ge_four hnB
  have hd_pos : 0 < dA * dB := by positivity
  rw [schmidtBeta_def, abs_of_nonneg (by positivity)]
  have h : 8 / ((dA + 3) * (dB + 3)) ≤ 8 / (dA * dB) := by
    rw [div_le_div_iff₀ (by positivity) hd_pos]
    nlinarith
  have hsum : 8 / (dA * dB) + 16 / (dA * dB) = 24 / (dA * dB) := by ring
  linarith

/-- Asymptotic order of $\gamma$ (Section 6, Eq. 48): for $n_A, n_B \ge 2$,
$|\gamma| \le 41 / d$. -/
theorem abs_schmidtGamma_le {nA nB : ℕ} (hnA : 2 ≤ nA) (hnB : 2 ≤ nB) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    |schmidtGamma dA dB| ≤ 41 / (dA * dB) := by
  intro dA dB
  have hdA : 4 ≤ dA := two_pow_ge_four hnA
  have hdB : 4 ≤ dB := two_pow_ge_four hnB
  have hd : 16 ≤ dA * dB := by nlinarith
  have hd_pos : 0 < dA * dB := by positivity
  have hA9_pos : 0 < dA ^ 2 - 9 := by nlinarith
  have hB9_pos : 0 < dB ^ 2 - 9 := by nlinarith
  have hA9 : (7 / 16 : ℝ) * dA ^ 2 ≤ dA ^ 2 - 9 := by nlinarith
  have hB9 : (7 / 16 : ℝ) * dB ^ 2 ≤ dB ^ 2 - 9 := by nlinarith
  have hAB9 : (49 / 256 : ℝ) * (dA * dB) ^ 2 ≤ (dA ^ 2 - 9) * (dB ^ 2 - 9) := by
    calc (49 / 256 : ℝ) * (dA * dB) ^ 2 = ((7 / 16) * dA ^ 2) * ((7 / 16) * dB ^ 2) := by ring
      _ ≤ (dA ^ 2 - 9) * (dB ^ 2 - 9) := mul_le_mul hA9 hB9 (by positivity) (by positivity)
  have hnum : 4 * (dA * dB + 9) ≤ (25 / 4 : ℝ) * (dA * dB) := by linarith
  have h1 : 4 * (dA * dB + 9) / ((dA ^ 2 - 9) * (dB ^ 2 - 9)) ≤ 33 / (dA * dB) := by
    rw [div_le_div_iff₀ (mul_pos hA9_pos hB9_pos) hd_pos]
    calc 4 * (dA * dB + 9) * (dA * dB)
        ≤ ((25 / 4 : ℝ) * (dA * dB)) * (dA * dB) := by gcongr
      _ = (25 / 4 : ℝ) * (dA * dB) ^ 2 := by ring
      _ ≤ (33 * (49 / 256 : ℝ)) * (dA * dB) ^ 2 := by gcongr; norm_num
      _ = 33 * ((49 / 256 : ℝ) * (dA * dB) ^ 2) := by ring
      _ ≤ 33 * ((dA ^ 2 - 9) * (dB ^ 2 - 9)) := by gcongr
  rw [schmidtGamma_def, abs_neg, abs_of_nonneg (add_nonneg
    (div_nonneg (by positivity) (mul_pos hA9_pos hB9_pos).le) (by positivity))]
  have hsum : 33 / (dA * dB) + 8 / (dA * dB) = 41 / (dA * dB) := by ring
  linarith

/-- Asymptotic order of $\delta$ (Section 6, Eq. 48): for $2 \le n_A \le n_B$
($d = d_A d_B$), $|\delta| \le \frac{1505}{d\,d_A^2}$. In the equal-dimension regime
$n_A = n_B$, this gives $|\delta| \le 1505 / d^2$. -/
theorem abs_schmidtDelta_le {nA nB : ℕ} (hnA : 2 ≤ nA) (hnB : nA ≤ nB) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    |schmidtDelta dA dB| ≤ 1505 / (dA * dB * dA ^ 2) := by
  intro dA dB
  have hdA : 4 ≤ dA := two_pow_ge_four hnA
  have hdB_ge : dA ≤ dB := pow_le_pow_right₀ (by norm_num) hnB
  have hdB : 4 ≤ dB := hdA.trans hdB_ge
  have hA9_pos : 0 < dA ^ 2 - 9 := by nlinarith
  have hB9_pos : 0 < dB ^ 2 - 9 := by nlinarith
  have hA9 : (7 / 16 : ℝ) * dA ^ 2 ≤ dA ^ 2 - 9 := by nlinarith
  have hB9 : (7 / 16 : ℝ) * dB ^ 2 ≤ dB ^ 2 - 9 := by nlinarith
  have hnum_nn : 0 ≤ dA ^ 2 + dA * dB + dB ^ 2 - 9 := by nlinarith
  have hden_pos : 0 < dA * (dA ^ 2 - 9) * dB * (dB ^ 2 - 9) := by positivity
  have hnum_le : 96 * (dA ^ 2 + dA * dB + dB ^ 2 - 9) ≤ 288 * dB ^ 2 := by nlinarith
  have hden_ge : (49 / 256 : ℝ) * (dA ^ 3 * dB ^ 3) ≤ dA * (dA ^ 2 - 9) * dB * (dB ^ 2 - 9) := by
    have hAB : (49 / 256 : ℝ) * (dA ^ 2 * dB ^ 2) ≤ (dA ^ 2 - 9) * (dB ^ 2 - 9) := by
      calc (49 / 256 : ℝ) * (dA ^ 2 * dB ^ 2) = ((7 / 16) * dA ^ 2) * ((7 / 16) * dB ^ 2) := by ring
        _ ≤ (dA ^ 2 - 9) * (dB ^ 2 - 9) := mul_le_mul hA9 hB9 (by positivity) (by positivity)
    calc (49 / 256 : ℝ) * (dA ^ 3 * dB ^ 3) =
          (dA * dB) * ((49 / 256 : ℝ) * (dA ^ 2 * dB ^ 2)) := by ring
      _ ≤ (dA * dB) * ((dA ^ 2 - 9) * (dB ^ 2 - 9)) := by gcongr
      _ = dA * (dA ^ 2 - 9) * dB * (dB ^ 2 - 9) := by ring
  rw [schmidtDelta_def, abs_neg, abs_of_nonneg (div_nonneg (by positivity) hden_pos.le),
    div_le_div_iff₀ hden_pos (by positivity)]
  calc 96 * (dA ^ 2 + dA * dB + dB ^ 2 - 9) * (dA * dB * dA ^ 2)
      ≤ (288 * dB ^ 2) * (dA ^ 3 * dB) := by
        rw [show dA * dB * dA ^ 2 = dA ^ 3 * dB by ring]
        exact mul_le_mul_of_nonneg_right hnum_le (by positivity)
    _ = 288 * (dA ^ 3 * dB ^ 3) := by ring
    _ ≤ (1505 * (49 / 256 : ℝ)) * (dA ^ 3 * dB ^ 3) := by gcongr; norm_num
    _ = 1505 * ((49 / 256 : ℝ) * (dA ^ 3 * dB ^ 3)) := by ring
    _ ≤ 1505 * (dA * (dA ^ 2 - 9) * dB * (dB ^ 2 - 9)) := by gcongr

/-- Equal-dimension $O(1/d^2)$ specialization of `abs_schmidtDelta_le` (Section 6, Eq. 48)
for $n_A = n_B = m \ge 2$ ($d = 2^{2m}$). -/
theorem abs_schmidtDelta_eqDim_le {m : ℕ} (hm : 2 ≤ m) :
    let dA : ℝ := (2 : ℝ) ^ m
    let d : ℝ := dA * dA
    |schmidtDelta dA dA| ≤ 1505 / d ^ 2 := by
  simpa [sq, mul_assoc, mul_comm, mul_left_comm] using abs_schmidtDelta_le hm le_rfl

/-- Asymptotic order of $\mu$ (Section 6, Eq. 48): for $n_A, n_B \ge 2$,
$|\mu| \le \frac{126 (d_A + d_B)}{d^2}$. -/
theorem abs_schmidtMu_le {nA nB : ℕ} (hnA : 2 ≤ nA) (hnB : 2 ≤ nB) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    let d : ℝ := dA * dB
    |schmidtMu dA dB| ≤ 126 * (dA + dB) / d ^ 2 := by
  intro dA dB d
  have hdA : 4 ≤ dA := two_pow_ge_four hnA
  have hdB : 4 ≤ dB := two_pow_ge_four hnB
  have hA9_pos : 0 < dA ^ 2 - 9 := by nlinarith
  have hB9_pos : 0 < dB ^ 2 - 9 := by nlinarith
  have hA9 : (7 / 16 : ℝ) * dA ^ 2 ≤ dA ^ 2 - 9 := by nlinarith
  have hB9 : (7 / 16 : ℝ) * dB ^ 2 ≤ dB ^ 2 - 9 := by nlinarith
  have hden_pos : 0 < (dA ^ 2 - 9) * (dB ^ 2 - 9) := mul_pos hA9_pos hB9_pos
  have hden_ge : (49 / 256 : ℝ) * d ^ 2 ≤ (dA ^ 2 - 9) * (dB ^ 2 - 9) := by
    calc (49 / 256 : ℝ) * d ^ 2 = ((7 / 16) * dA ^ 2) * ((7 / 16) * dB ^ 2) := by
          dsimp [d]; ring
      _ ≤ (dA ^ 2 - 9) * (dB ^ 2 - 9) := mul_le_mul hA9 hB9 (by positivity) (by positivity)
  rw [schmidtMu_def, abs_of_nonneg (div_nonneg (by positivity) hden_pos.le),
    div_le_div_iff₀ hden_pos (by dsimp [d]; positivity)]
  calc 24 * (dA + dB) * d ^ 2
      ≤ (126 * (49 / 256 : ℝ)) * ((dA + dB) * d ^ 2) := by
        rw [← mul_assoc]; gcongr; norm_num
    _ = 126 * (dA + dB) * ((49 / 256 : ℝ) * d ^ 2) := by ring
    _ ≤ 126 * (dA + dB) * ((dA ^ 2 - 9) * (dB ^ 2 - 9)) := by gcongr

private def qubit2ToFin4 (x : QubitIdx 2) : Fin 4 :=
  ⟨2 * (x 0).1 + (x 1).1, by have h0 := (x 0).isLt; have h1 := (x 1).isLt; omega⟩

private def fin4ToQubit2 (k : Fin 4) : QubitIdx 2
  | 0 => ⟨k.1 / 2, by omega⟩
  | 1 => ⟨k.1 % 2, by omega⟩

private def qubit2EquivFin4 : QubitIdx 2 ≃ Fin 4 where
  toFun := qubit2ToFin4
  invFun := fin4ToQubit2
  left_inv x := funext fun i ↦ by
    have h0 := (x 0).isLt
    have h1 := (x 1).isLt
    fin_cases i <;> apply Fin.ext <;> simp [qubit2ToFin4, fin4ToQubit2] <;> omega
  right_inv k := by
    fin_cases k <;> rfl

private noncomputable def witLam1Vec : Fin 4 → ℝ := ![1 / 8, 1 / 8, 3 / 8, 3 / 8]
private noncomputable def witLam2Vec : Fin 4 → ℝ := ![3 / 40, 9 / 40, 11 / 40, 17 / 40]

/-- **Duality-breaking witness theorem** (Section 6, Eq. 47): for all $n_A \ge 2$, $n_B \ge n_A$,
and $\iota : \mathrm{QubitIdx}\,n_A \hookrightarrow \mathrm{QubitIdx}\,n_B$, there exist normalized
Schmidt distributions $\boldsymbol{\lambda}^{(1)}, \boldsymbol{\lambda}^{(2)}$ sharing identical
linear entanglement entropy ($11/16$) and identical reduced-state anti-flatness ($3/256$), while
having strictly distinct fourth moments $\sum_i (\lambda_i^{(1)})^4 < \sum_i (\lambda_i^{(2)})^4$
and strictly distinct Schmidt-orbit stabilizer entropy averages
$\bar{M}(\psi^{\boldsymbol{\lambda}^{(1)}}) \neq \bar{M}(\psi^{\boldsymbol{\lambda}^{(2)}})$. -/
theorem exists_schmidtSpectrum_eq_entanglement_antiFlatness_ne_avgM {nA nB : ℕ}
    (hnA : 2 ≤ nA) (hnB : nA ≤ nB) (ι : QubitIdx nA ↪ QubitIdx nB) :
    ∃ lam₁ lam₂ : QubitIdx nA → ℝ,
      (∀ i, 0 ≤ lam₁ i) ∧ (∑ i, lam₁ i = 1) ∧
      (∀ i, 0 ≤ lam₂ i) ∧ (∑ i, lam₂ i = 1) ∧
      linearEntanglementEntropy (schmidtRefState ι lam₁) =
        linearEntanglementEntropy (schmidtRefState ι lam₂) ∧
      antiFlatness (schmidtRefState ι lam₁) = antiFlatness (schmidtRefState ι lam₂) ∧
      (∑ i, lam₁ i ^ 4) < (∑ i, lam₂ i ^ 4) ∧
      schmidtOrbitAvgM (schmidtRefState ι lam₁) ≠ schmidtOrbitAvgM (schmidtRefState ι lam₂) := by
  let emb : QubitIdx 2 ↪ QubitIdx nA := qubitSplitInj hnA
  let lift (v : Fin 4 → ℝ) (i : QubitIdx nA) : ℝ :=
    if h : ∃ x : QubitIdx 2, emb x = i then v (qubit2EquivFin4 h.choose) else 0
  let lam₁ := lift witLam1Vec
  let lam₂ := lift witLam2Vec
  have hlift_sum (v : Fin 4 → ℝ) (m : ℕ) (hm : 1 ≤ m) :
      ∑ i : QubitIdx nA, lift v i ^ m = ∑ k : Fin 4, v k ^ m := by
    have hsplit : ∑ i : QubitIdx nA, lift v i ^ m =
        ∑ i ∈ Finset.univ.image emb, lift v i ^ m := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      have hno : ¬ ∃ x : QubitIdx 2, emb x = i := fun ⟨x, hx⟩ ↦
        hi (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
      simp [lift, hno, zero_pow (by omega : m ≠ 0)]
    rw [hsplit, Finset.sum_image (fun x _ y _ hxy ↦ emb.injective hxy)]
    have hterm (x : QubitIdx 2) : lift v (emb x) ^ m = v (qubit2EquivFin4 x) ^ m := by
      have hex : ∃ y : QubitIdx 2, emb y = emb x := ⟨x, rfl⟩
      have hl : lift v (emb x) = v (qubit2EquivFin4 hex.choose) := by
        dsimp [lift]; split_ifs
        rfl
      rw [hl, emb.injective hex.choose_spec]
    simp_rw [hterm]
    exact Fintype.sum_equiv qubit2EquivFin4 _ (fun k ↦ v k ^ m) fun _ ↦ rfl
  have hnn1 : ∀ i, 0 ≤ lam₁ i := fun i ↦ by
    dsimp [lam₁, lift]; split_ifs with h
    · generalize qubit2EquivFin4 h.choose = k
      fin_cases k <;> norm_num [witLam1Vec]
    · norm_num
  have hnn2 : ∀ i, 0 ≤ lam₂ i := fun i ↦ by
    dsimp [lam₂, lift]; split_ifs with h
    · generalize qubit2EquivFin4 h.choose = k
      fin_cases k <;> norm_num [witLam2Vec]
    · norm_num
  have hs1_1 : ∑ i, lam₁ i = 1 := by
    simpa only [pow_one] using hlift_sum witLam1Vec 1 (by omega) |>.trans
      (by simp [Fin.sum_univ_four, witLam1Vec]; norm_num)
  have hs1_2 : ∑ i, lam₂ i = 1 := by
    simpa only [pow_one] using hlift_sum witLam2Vec 1 (by omega) |>.trans
      (by simp [Fin.sum_univ_four, witLam2Vec]; norm_num)
  have hs2_1 : ∑ i, lam₁ i ^ 2 = 5 / 16 := by
    rw [hlift_sum witLam1Vec 2 (by omega)]
    simp [Fin.sum_univ_four, witLam1Vec]; norm_num
  have hs2_2 : ∑ i, lam₂ i ^ 2 = 5 / 16 := by
    rw [hlift_sum witLam2Vec 2 (by omega)]
    simp [Fin.sum_univ_four, witLam2Vec]; norm_num
  have hs3_1 : ∑ i, lam₁ i ^ 3 = 7 / 64 := by
    rw [hlift_sum witLam1Vec 3 (by omega)]
    simp [Fin.sum_univ_four, witLam1Vec]; norm_num
  have hs3_2 : ∑ i, lam₂ i ^ 3 = 7 / 64 := by
    rw [hlift_sum witLam2Vec 3 (by omega)]
    simp [Fin.sum_univ_four, witLam2Vec]; norm_num
  have hs4_1 : ∑ i, lam₁ i ^ 4 = 41 / 1024 := by
    rw [hlift_sum witLam1Vec 4 (by omega)]
    simp [Fin.sum_univ_four, witLam1Vec]; norm_num
  have hs4_2 : ∑ i, lam₂ i ^ 4 = 26201 / 640000 := by
    rw [hlift_sum witLam2Vec 4 (by omega)]
    simp [Fin.sum_univ_four, witLam2Vec]; norm_num
  have he_eq : linearEntanglementEntropy (schmidtRefState ι lam₁) =
      linearEntanglementEntropy (schmidtRefState ι lam₂) := by
    rw [linearEntanglementEntropy_schmidtRefState ι hnn1,
      linearEntanglementEntropy_schmidtRefState ι hnn2, hs2_1, hs2_2]
  have hf_eq : antiFlatness (schmidtRefState ι lam₁) = antiFlatness (schmidtRefState ι lam₂) := by
    rw [antiFlatness_schmidtRefState ι hnn1, antiFlatness_schmidtRefState ι hnn2,
      hs2_1, hs2_2, hs3_1, hs3_2]
  have hs4_lt : ∑ i, lam₁ i ^ 4 < ∑ i, lam₂ i ^ 4 := by
    rw [hs4_1, hs4_2]; norm_num
  have hmu_pos : 0 < schmidtMu ((2 : ℝ) ^ nA) ((2 : ℝ) ^ nB) := by
    have hdA : (4 : ℝ) ≤ (2 : ℝ) ^ nA := two_pow_ge_four hnA
    have hdB : (4 : ℝ) ≤ (2 : ℝ) ^ nB := two_pow_ge_four (hnA.trans hnB)
    rw [schmidtMu_def]
    have hA9 : 0 < ((2 : ℝ) ^ nA) ^ 2 - 9 := by nlinarith
    have hB9 : 0 < ((2 : ℝ) ^ nB) ^ 2 - 9 := by nlinarith
    positivity
  have havg_lt : schmidtOrbitAvgM (schmidtRefState ι lam₁) <
      schmidtOrbitAvgM (schmidtRefState ι lam₂) := by
    rw [schmidtOrbitAvgM_eq_antiFlatness_rewrite ι hnn1 hs1_1,
      schmidtOrbitAvgM_eq_antiFlatness_rewrite ι hnn2 hs1_2, he_eq, hf_eq]
    linarith [mul_lt_mul_of_pos_left hs4_lt hmu_pos]
  exact ⟨lam₁, lam₂, hnn1, hs1_1, hnn2, hs1_2, he_eq, hf_eq, hs4_lt, havg_lt.ne⟩

private lemma stabilizerPurity_qubitTensorProd_eq_prod {n : ℕ}
    (ρ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (hρ : ∀ i, (ρ i).IsHermitian) :
    stabilizerPurity (qubitTensorProd ρ) =
      ∏ i : Fin n, stabilizerPurity (Matrix.reindex (Equiv.funUnique (Fin 1) (Fin 2)).symm
        (Equiv.funUnique (Fin 1) (Fin 2)).symm (ρ i)) := by
  have hH : (qubitTensorProd ρ).IsHermitian := by
    rw [Matrix.IsHermitian, qubitTensorProd_conjTranspose]
    congr 1; funext i; exact (hρ i).eq
  rw [stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian hH]
  have hfac (α : PauliLabel n) :
      ((pauliString α * qubitTensorProd ρ).trace.re) ^ 4 =
        ∏ i : Fin n, ((singlePauli (α i) * ρ i).trace.re) ^ 4 := by
    have htr : (pauliString α * qubitTensorProd ρ).trace =
        ((∏ i : Fin n, (singlePauli (α i) * ρ i).trace.re : ℝ) : ℂ) := by
      rw [pauliString_def, qubitTensorProd_mul, qubitTensorProd_trace, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hIm : (singlePauli (α i) * ρ i).trace.im = 0 := by
        have hc : star (singlePauli (α i) * ρ i).trace = (singlePauli (α i) * ρ i).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (hρ i).eq,
            singlePauli_conjTranspose, Matrix.trace_mul_comm]
        exact Complex.conj_eq_iff_im.mp hc
      exact Complex.ext rfl (by simpa using hIm)
    rw [htr, Complex.ofReal_re, ← Finset.prod_pow]
  simp_rw [hfac, ← Fintype.prod_sum (fun i (a : Fin 4) ↦ ((singlePauli a * ρ i).trace.re) ^ 4)]
  have hterm (i : Fin n) :
      (∑ a : Fin 4, ((singlePauli a * ρ i).trace.re) ^ 4) / (2 : ℝ) =
        stabilizerPurity (Matrix.reindex (Equiv.funUnique (Fin 1) (Fin 2)).symm
          (Equiv.funUnique (Fin 1) (Fin 2)).symm (ρ i)) := by
    let e2 := Equiv.funUnique (Fin 1) (Fin 2)
    let e4 := Equiv.funUnique (Fin 1) (Fin 4)
    let ρ' : Matrix (QubitIdx 1) (QubitIdx 1) ℂ := Matrix.reindex e2.symm e2.symm (ρ i)
    have hρ' : ρ'.IsHermitian := (hρ i).submatrix _
    have hsp := stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian hρ'
    rw [pow_one] at hsp
    rw [hsp]
    congr 1
    refine (Fintype.sum_equiv e4 _ (fun a : Fin 4 ↦ ((singlePauli a * ρ i).trace.re) ^ 4)
      fun α ↦ ?_).symm
    congr 2
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliString_apply,
      Fin.prod_univ_one, ρ', Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      e2, e4, Equiv.funUnique_apply]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun x ↦ ?_
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun y ↦ ?_
    rfl
  rw [show (2 : ℝ) ^ n = ∏ _i : Fin n, (2 : ℝ) by simp, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ hterm i

private lemma isPureStateMatrix_reindex_local {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    {ρ : Matrix m m ℂ} (hρ : IsPureStateMatrix ρ) : IsPureStateMatrix (ρ.reindex e e) := by
  refine ⟨hρ.1.submatrix e.symm, ?_, ?_⟩
  · rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ e.symm, hρ.2.1]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp e.symm fun x ↦ ρ x x]
    exact hρ.2.2

private lemma exists_pureStateMatrix_stabilizerPurity_lt_two_thirds_pow :
    ∀ n : ℕ, 2 ≤ n → ∃ σ : Matrix (QubitIdx n) (QubitIdx n) ℂ,
      IsPureStateMatrix σ ∧ stabilizerPurity σ < (2 / 3 : ℝ) ^ n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · refine ⟨entangledMagicWitness, isPureStateMatrix_entangledMagicWitness, ?_⟩
      have hSP : stabilizerPurity entangledMagicWitness = 7 / 16 := by
        linarith [linearStabilizerEntropy_entangledMagicWitness,
          linearStabilizerEntropy_def entangledMagicWitness]
      rw [hSP]; norm_num
    · rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn3
      · let σ₃ : Matrix (QubitIdx (2 + 1)) (QubitIdx (2 + 1)) ℂ :=
          bipartiteTensor entangledMagicWitness goldenStateMatrix
        refine ⟨σ₃, ?_, ?_⟩
        · exact isPureStateMatrix_reindex_local (qubitSplitEquiv 2 1).symm
            ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
                isPureStateMatrix_entangledMagicWitness.1.eq,
                isPureStateMatrix_goldenStateMatrix.1.eq],
             by rw [← Matrix.mul_kronecker_mul, isPureStateMatrix_entangledMagicWitness.2.1,
                isPureStateMatrix_goldenStateMatrix.2.1],
             by rw [Matrix.trace_kronecker, isPureStateMatrix_entangledMagicWitness.2.2,
                isPureStateMatrix_goldenStateMatrix.2.2, mul_one]⟩
        · rw [stabilizerPurity_bipartiteTensor isPureStateMatrix_entangledMagicWitness.1
            isPureStateMatrix_goldenStateMatrix.1, stabilizerPurity_goldenStateMatrix]
          have hSP : stabilizerPurity entangledMagicWitness = 7 / 16 := by
            linarith [linearStabilizerEntropy_entangledMagicWitness,
              linearStabilizerEntropy_def entangledMagicWitness]
          rw [hSP]; norm_num
      · obtain ⟨σprev, hσprev, hlt⟩ := ih (n - 2) (by omega) (by omega)
        have hlen : (n - 2) + 2 = n := by omega
        let e := Equiv.piCongrLeft (fun _ ↦ Fin 2) (finCongr hlen)
        let σraw := bipartiteTensor σprev entangledMagicWitness
        let σ := σraw.reindex e e
        have hraw : IsPureStateMatrix σraw :=
          isPureStateMatrix_reindex_local (qubitSplitEquiv (n - 2) 2).symm
            ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hσprev.1.eq,
                isPureStateMatrix_entangledMagicWitness.1.eq],
             by rw [← Matrix.mul_kronecker_mul, hσprev.2.1,
                isPureStateMatrix_entangledMagicWitness.2.1],
             by rw [Matrix.trace_kronecker, hσprev.2.2,
                isPureStateMatrix_entangledMagicWitness.2.2, mul_one]⟩
        have hσ : IsPureStateMatrix σ := isPureStateMatrix_reindex_local e hraw
        refine ⟨σ, hσ, ?_⟩
        have hsp_eq : stabilizerPurity σ = stabilizerPurity σraw := by
          rw [stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian hσ.1,
            stabilizerPurity_eq_sum_trace_pow_four_of_isHermitian hraw.1]
          refine congrArg₂ (· / ·) ?_ (by congr 1; exact hlen.symm)
          let eP : PauliLabel n ≃ PauliLabel (n - 2 + 2) :=
            Equiv.piCongrLeft (fun _ ↦ Fin 4) (finCongr hlen.symm)
          refine Fintype.sum_equiv eP _ _ fun α ↦ ?_
          congr 2
          have hP : pauliString α = (pauliString (eP α)).reindex e e := by
            ext x y
            simp only [pauliString_apply, Matrix.reindex_apply, Matrix.submatrix_apply, e, eP]
            refine Fintype.prod_equiv (finCongr hlen.symm) _ _ fun i ↦ ?_
            congr 1
          rw [hP, show (pauliString (eP α)).reindex e e * σraw.reindex e e =
              (pauliString (eP α) * σraw).reindex e e from by
            ext x y; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
            exact Equiv.sum_comp e.symm fun k ↦
              pauliString (eP α) (e.symm x) k * σraw k (e.symm y)]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
          exact Equiv.sum_comp e.symm fun x ↦ (pauliString (eP α) * σraw) x x
        rw [hsp_eq, stabilizerPurity_bipartiteTensor hσprev.1
          isPureStateMatrix_entangledMagicWitness.1]
        have hSP2 : stabilizerPurity entangledMagicWitness = 7 / 16 := by
          linarith [linearStabilizerEntropy_entangledMagicWitness,
            linearStabilizerEntropy_def entangledMagicWitness]
        rw [hSP2]
        have hpow : (2 / 3 : ℝ) ^ n = (2 / 3 : ℝ) ^ (n - 2) * (2 / 3 : ℝ) ^ 2 := by
          conv_lhs => rw [← hlen, pow_add]
        rw [hpow]
        have hlt2 : (7 / 16 : ℝ) < (2 / 3 : ℝ) ^ 2 := by norm_num
        exact mul_lt_mul' hlt.le hlt2 (by norm_num) (by positivity)

/-- **Clifford vs. local-unitary reachability asymmetry** (Section 6, line 748):
for every $n \ge 2$, every product state obtained from $|0\rangle^{\otimes n}$ by single-qubit local
unitaries has linear stabilizer entropy at most $1 - (2/3)^n$, whereas there exists a globally
entangled pure $n$-qubit state with strictly higher linear stabilizer entropy. In contrast, the
Clifford group reaches maximal bipartite entanglement $1 - 2^{-n_A}$ for all $n_A \le n_B$
(`cliffordGroup_reaches_maxEntanglement`). -/
theorem localUnitary_max_linearSE_product_lt_global_max {n : ℕ} (hn : 2 ≤ n) :
    ∃ ψ : Matrix (QubitIdx n) (QubitIdx n) ℂ, IsPureStateMatrix ψ ∧
      (∀ U : Fin n → Matrix.unitaryGroup (QubitIdx 1) ℂ,
        let ρ₀ : Matrix (QubitIdx 1) (QubitIdx 1) ℂ := compBasisState 0
        let ρprod : Matrix (QubitIdx n) (QubitIdx n) ℂ :=
          qubitTensorProd fun i ↦
            Matrix.reindex (Equiv.funUnique (Fin 1) (Fin 2))
              (Equiv.funUnique (Fin 1) (Fin 2)) (unitaryConj (U i) ρ₀)
        linearStabilizerEntropy ρprod ≤ 1 - (2 / 3 : ℝ) ^ n ∧
          1 - (2 / 3 : ℝ) ^ n < linearStabilizerEntropy ψ) := by
  obtain ⟨ψ, hψ, hSP_lt⟩ := exists_pureStateMatrix_stabilizerPurity_lt_two_thirds_pow n hn
  refine ⟨ψ, hψ, fun U ↦ ?_⟩
  dsimp only
  have hM_gt : 1 - (2 / 3 : ℝ) ^ n < linearStabilizerEntropy ψ := by
    rw [linearStabilizerEntropy_def]; linarith
  refine ⟨?_, hM_gt⟩
  have h1 (i : Fin n) :
      IsPureStateMatrix (unitaryConj (U i) (compBasisState 0)) :=
    (isPureStateMatrix_compBasisState (0 : QubitIdx 1)).unitaryConj (U i)
  have hH (i : Fin n) :
      (Matrix.reindex (Equiv.funUnique (Fin 1) (Fin 2)) (Equiv.funUnique (Fin 1) (Fin 2))
        (unitaryConj (U i) (compBasisState 0))).IsHermitian :=
    (h1 i).1.submatrix _
  rw [linearStabilizerEntropy_def, stabilizerPurity_qubitTensorProd_eq_prod _ hH]
  have hge (i : Fin n) : (2 / 3 : ℝ) ≤ stabilizerPurity (Matrix.reindex
      (Equiv.funUnique (Fin 1) (Fin 2)).symm (Equiv.funUnique (Fin 1) (Fin 2)).symm
      (Matrix.reindex (Equiv.funUnique (Fin 1) (Fin 2)) (Equiv.funUnique (Fin 1) (Fin 2))
        (unitaryConj (U i) (compBasisState 0)))) := by
    have hre : Matrix.reindex (Equiv.funUnique (Fin 1) (Fin 2)).symm
        (Equiv.funUnique (Fin 1) (Fin 2)).symm
        (Matrix.reindex (Equiv.funUnique (Fin 1) (Fin 2)) (Equiv.funUnique (Fin 1) (Fin 2))
          (unitaryConj (U i) (compBasisState 0))) =
        unitaryConj (U i) (compBasisState 0) := by
      ext x y
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      congr 1 <;> funext k <;> fin_cases k <;> rfl
    rw [hre]
    exact stabilizerPurity_ge_goldenState_of_pure (h1 i)
  have hprod : (2 / 3 : ℝ) ^ n ≤ ∏ i : Fin n, stabilizerPurity (Matrix.reindex
      (Equiv.funUnique (Fin 1) (Fin 2)).symm (Equiv.funUnique (Fin 1) (Fin 2)).symm
      (Matrix.reindex (Equiv.funUnique (Fin 1) (Fin 2)) (Equiv.funUnique (Fin 1) (Fin 2))
        (unitaryConj (U i) (compBasisState 0)))) := by
    calc (2 / 3 : ℝ) ^ n
        = ∏ _i : Fin n, (2 / 3 : ℝ) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin n, stabilizerPurity (Matrix.reindex
          (Equiv.funUnique (Fin 1) (Fin 2)).symm (Equiv.funUnique (Fin 1) (Fin 2)).symm
          (Matrix.reindex (Equiv.funUnique (Fin 1) (Fin 2)) (Equiv.funUnique (Fin 1) (Fin 2))
            (unitaryConj (U i) (compBasisState 0)))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ hge i
  linarith

/-- For $n \ge 5$, the Haar mean $1 - \frac{4}{2^n + 3}$ already witnesses a pure $n$-qubit
state strictly above the $n$-qubit factorized-unitary ceiling $1 - (2/3)^n$. -/
theorem exists_pureStateMatrix_haarMean_gt_goldenProduct {n : ℕ} (hn : 5 ≤ n) :
    ∃ ψ : Matrix (QubitIdx n) (QubitIdx n) ℂ, IsPureStateMatrix ψ ∧
      1 - (2 / 3 : ℝ) ^ n < 1 - 4 / ((2 : ℝ) ^ n + 3) ∧
      1 - 4 / ((2 : ℝ) ^ n + 3) ≤ linearStabilizerEntropy ψ := by
  have hmean := haarIntegral_linearStabilizerEntropy_pureState n
    (isPureStateMatrix_compBasisState (0 : QubitIdx n))
  have hlt : 1 - (2 / 3 : ℝ) ^ n < 1 - 4 / ((2 : ℝ) ^ n + 3) :=
    (goldenStateProduct_linearSE_lt_haarMean_iff n).mpr hn
  have hex : ∃ U : Matrix.unitaryGroup (QubitIdx n) ℂ,
      1 - 4 / ((2 : ℝ) ^ n + 3) ≤
        linearStabilizerEntropy (unitaryConj U (compBasisState 0)) := by
    by_contra! hnot
    let f : Matrix.unitaryGroup (QubitIdx n) ℂ → ℝ :=
      fun U ↦ linearStabilizerEntropy (unitaryConj U (compBasisState 0))
    have hcont : Continuous f := by
      refine continuous_linearStabilizerEntropy.comp ?_
      simpa only [unitaryConj_def] using
        Matrix.continuous_unitaryGroup_conj (compBasisState (0 : QubitIdx n))
    obtain ⟨U₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn
      (⟨1, Set.mem_univ _⟩ : (Set.univ : Set (Matrix.unitaryGroup (QubitIdx n) ℂ)).Nonempty)
      hcont.continuousOn
    have hle : ∀ U, f U ≤ f U₀ := fun U ↦ hmax (Set.mem_univ U)
    have hint : Integrable f (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) :=
      TauCeti.integrable_continuousMap _ ⟨f, hcont⟩
    have hmono := integral_mono hint (integrable_const (f U₀)) hle
    rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_mul] at hmono
    change (∫ U, linearStabilizerEntropy (unitaryConj U (compBasisState 0))
      ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) ≤ f U₀ at hmono
    rw [hmean] at hmono
    exact absurd hmono (not_le_of_gt (hnot U₀))
  obtain ⟨U, hU⟩ := hex
  exact ⟨unitaryConj U (compBasisState 0),
    (isPureStateMatrix_compBasisState (0 : QubitIdx n)).unitaryConj U, hlt, hU⟩

end Papers.arxiv_2501_19261
