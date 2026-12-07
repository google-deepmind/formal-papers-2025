module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Diaconu, "Moment Inequalities for
   Suprema of Gaussian Random Processes", arXiv:2504.12478, https://arxiv.org/abs/2504.12478.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2504_12478.GaussianInterpolation

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.CovarianceBilin
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Pearson Correlation and Variance/Correlation Bounds Along Gaussian Interpolation

This module formalizes Pearson correlation and the covariance/correlation comparison along the
Gaussian interpolation path `W(t) = √t • X + √(1 - t) • Y` from Subsection 2.2
(`\label{sect02}`, `\eqref{inneqq}`) of Simona Diaconu, *Moment Inequalities for Suprema of
Gaussian Random Processes* (`arXiv:2504.12478v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_12478.corr`: Pearson correlation coefficient
  `cov[X, Y; P] / √(Var[X; P] * Var[Y; P])` of two real random variables, with `_def`, `_apply`,
  symmetry `corr_comm`, and Cauchy–Schwarz bound `abs_corr_le_one`.
* `Papers.arxiv_2504_12478.memLp_two_coord_of_hasLaw_multivariateGaussian`,
  `Papers.arxiv_2504_12478.covariance_gaussianInterp_coords`,
  `Papers.arxiv_2504_12478.variance_gaussianInterp_coord`: coordinate-level second-moment
  and covariance identities along `gaussianInterp t X Y`.
* `Papers.arxiv_2504_12478.variance_gaussianInterp_mem_Icc` and
  `Papers.arxiv_2504_12478.abs_corr_gaussianInterp_le_max`: variance sandwich
  `Var(W_j(t)) ∈ [v_min, v_max]` and correlation contraction
  `|Corr(W_0(t), W_1(t))| ≤ max(|Corr(X_0, X_1)|, |Corr(Y_0, Y_1)|)` in `ℝ²`.

## Source correspondence

* Subsection 2.2, `\label{lemmadelta}` and `\eqref{inneqq}`: `variance_gaussianInterp_mem_Icc`,
  `abs_corr_gaussianInterp_le_max`.

## Formalization Notes

* In the proof of `\label{lemmadelta}`, the setup line writes `ρ_x = Cov(X_1, X_2)` and
  `ρ_y = Cov(Y_1, Y_2)` while the next display substitutes `Cov(X_1, X_2) = ρ_x √(a c)` and
  `Cov(Y_1, Y_2) = ρ_y √(b d)` (using `ρ_x, ρ_y` for the correlations `Corr(X_1, X_2)` and
  `Corr(Y_1, Y_2)`). The statement of `\label{lemmadelta}` itself is unaffected and holds as stated.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators Topology Matrix NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2504_12478

/-! ### 1. Pearson Correlation Coefficient -/

/-- Pearson correlation coefficient `Corr(X, Y) = Cov(X, Y) / √(Var(X) Var(Y))` of two real random
variables under a measure `P`. -/
def corr {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  cov[X, Y; P] / √(Var[X; P] * Var[Y; P])

/-- Definitional unfolding of `corr`. -/
theorem corr_def {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) :
    corr X Y P = cov[X, Y; P] / √(Var[X; P] * Var[Y; P]) := by rfl

/-- Evaluation formula for `corr`. -/
@[simp, grind =]
theorem corr_apply {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) :
    corr X Y P = cov[X, Y; P] / √(Var[X; P] * Var[Y; P]) := by rfl

/-- Symmetry of Pearson correlation: `corr X Y P = corr Y X P`. -/
theorem corr_comm {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) :
    corr X Y P = corr Y X P := by
  rw [corr_def, corr_def, covariance_comm, mul_comm Var[X; P]]

/-- Cauchy–Schwarz inequality for covariance: `(cov[X, Y; P]) ^ 2 ≤ Var[X; P] * Var[Y; P]`. -/
theorem sq_cov_le_mul_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] ^ 2 ≤ Var[X; P] * Var[Y; P] := by
  by_cases hvX : Var[X; P] = 0
  · have hquad (t : ℝ) : 0 ≤ 2 * t * cov[X, Y; P] + Var[Y; P] := by
      have hv := variance_nonneg (t • X + Y) P
      rw [variance_add (hX.const_smul t) hY, variance_smul, hvX, mul_zero, zero_add,
        covariance_smul_left] at hv
      linarith
    have hcov0 : cov[X, Y; P] = 0 := by
      by_contra hne
      have ht := hquad (-(Var[Y; P] + 1) / (2 * cov[X, Y; P]))
      have hsimp : 2 * (-(Var[Y; P] + 1) / (2 * cov[X, Y; P])) * cov[X, Y; P] =
          -(Var[Y; P] + 1) := by field_simp [hne]
      linarith
    simp [hvX, hcov0]
  · have hvX_pos : 0 < Var[X; P] := lt_of_le_of_ne (variance_nonneg X P) (Ne.symm hvX)
    let t : ℝ := -cov[X, Y; P] / Var[X; P]
    have hv := variance_nonneg (t • X + Y) P
    rw [variance_add (hX.const_smul t) hY, variance_smul, covariance_smul_left] at hv
    have hmul : 0 ≤ Var[X; P] * (t ^ 2 * Var[X; P] + 2 * (t * cov[X, Y; P]) + Var[Y; P]) :=
      mul_nonneg hvX_pos.le hv
    have hid : Var[X; P] * (t ^ 2 * Var[X; P] + 2 * (t * cov[X, Y; P]) + Var[Y; P]) =
        Var[X; P] * Var[Y; P] - cov[X, Y; P] ^ 2 := by
      dsimp only [t]; field_simp [hvX]; ring
    linarith

/-- The absolute value of Pearson correlation is at most `1`. -/
theorem abs_corr_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |corr X Y P| ≤ 1 := by
  rw [corr_def, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hprod : Var[X; P] * Var[Y; P] = 0
  · rw [hprod, Real.sqrt_zero, div_zero]; norm_num
  · have hpos : 0 < Var[X; P] * Var[Y; P] :=
      lt_of_le_of_ne (mul_nonneg (variance_nonneg X P) (variance_nonneg Y P)) (Ne.symm hprod)
    rw [div_le_one (Real.sqrt_pos.mpr hpos)]
    have hcs := Real.sqrt_le_sqrt (sq_cov_le_mul_variance hX hY)
    rwa [Real.sqrt_sq_eq_abs] at hcs

/-! ### 2. Covariance and Correlation along Gaussian Interpolation -/

/-- Coordinate-level second moment membership for a centered multivariate Gaussian vector. -/
theorem memLp_two_coord_of_hasLaw_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P) (i : Fin d) :
    MemLp (fun ω ↦ Z ω i) 2 P := by
  have hmem_id : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (multivariateGaussian 0 S) := IsGaussian.memLp_two_id
  have hmem_map : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (P.map Z) := by
    rwa [hZ.map_eq]
  have hmemZ : MemLp Z 2 P :=
    (memLp_map_measure_iff hmem_map.aestronglyMeasurable hZ.aemeasurable).mp hmem_map
  exact hmemZ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)

/-- Covariance along `gaussianInterp t X Y` for independent square-integrable random vectors in
`EuclideanSpace ℝ (Fin d)`. -/
theorem covariance_gaussianInterp_coords {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P)
    (hindep : IndepFun X Y P) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (i j : Fin d) :
    cov[fun ω ↦ gaussianInterp t X Y ω i, fun ω ↦ gaussianInterp t X Y ω j; P] =
      t * cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] +
        (1 - t) * cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P] := by
  have hind_ij : ∀ a b : Fin d, IndepFun (fun ω ↦ X ω a) (fun ω ↦ Y ω b) P := fun a b ↦
    hindep.comp (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable
      (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable
  have hfn_i : (fun ω ↦ gaussianInterp t X Y ω i) =
      (√t • fun ω ↦ X ω i) + (√(1 - t) • fun ω ↦ Y ω i) := by
    ext ω; simp [gaussianInterp_apply]
  have hfn_j : (fun ω ↦ gaussianInterp t X Y ω j) =
      (√t • fun ω ↦ X ω j) + (√(1 - t) • fun ω ↦ Y ω j) := by
    ext ω; simp [gaussianInterp_apply]
  rw [hfn_i, hfn_j,
    covariance_add_left ((hX i).const_smul _) ((hY i).const_smul _)
      (((hX j).const_smul _).add ((hY j).const_smul _)),
    covariance_add_right ((hX i).const_smul _) ((hX j).const_smul _) ((hY j).const_smul _),
    covariance_add_right ((hY i).const_smul _) ((hX j).const_smul _) ((hY j).const_smul _)]
  simp only [covariance_smul_left, covariance_smul_right]
  rw [(hind_ij i j).covariance_eq_zero (hX i) (hY j),
    (hind_ij j i).symm.covariance_eq_zero (hY i) (hX j)]
  have hsq1 : √t * √t = t := Real.mul_self_sqrt ht.1
  have hsq2 : √(1 - t) * √(1 - t) = 1 - t := Real.mul_self_sqrt (sub_nonneg.mpr ht.2)
  linear_combination cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] * hsq1 +
    cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P] * hsq2

/-- Variance along `gaussianInterp t X Y` equals `t Var(X_j) + (1 - t) Var(Y_j)`. -/
theorem variance_gaussianInterp_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P)
    (hindep : IndepFun X Y P) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (j : Fin d) :
    Var[fun ω ↦ gaussianInterp t X Y ω j; P] =
      t * Var[fun ω ↦ X ω j; P] + (1 - t) * Var[fun ω ↦ Y ω j; P] := by
  have hw : MemLp (fun ω ↦ gaussianInterp t X Y ω j) 2 P := by
    have hfn : (fun ω ↦ gaussianInterp t X Y ω j) =
        (√t • fun ω ↦ X ω j) + (√(1 - t) • fun ω ↦ Y ω j) := by
      ext ω; simp [gaussianInterp_apply]
    rw [hfn]
    exact ((hX j).const_smul _).add ((hY j).const_smul _)
  rw [← covariance_self hw.aemeasurable,
    covariance_gaussianInterp_coords hX hY hindep ht j j,
    covariance_self (hX j).aemeasurable, covariance_self (hY j).aemeasurable]

/-- **Variance bounds along Gaussian interpolation.** Let `X, Y : Ω → EuclideanSpace ℝ (Fin 2)` be
independent Gaussian vectors in `ℝ²` and `W(t) = √t • X + √(1 - t) • Y` for `t ∈ [0, 1]`. For each
`j ∈ {0, 1}`, `Var(W_j(t)) = t Var(X_j) + (1 - t) Var(Y_j) ∈ [v_min, v_max]`, where
`v_min = min(Var(X_0), Var(X_1), Var(Y_0), Var(Y_1))` and
`v_max = max(Var(X_0), Var(X_1), Var(Y_0), Var(Y_1))`. -/
theorem variance_gaussianInterp_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P)
    (hindep : IndepFun X Y P) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (j : Fin 2) :
    let vmin := min (min Var[fun ω ↦ X ω 0; P] Var[fun ω ↦ X ω 1; P])
      (min Var[fun ω ↦ Y ω 0; P] Var[fun ω ↦ Y ω 1; P])
    let vmax := max (max Var[fun ω ↦ X ω 0; P] Var[fun ω ↦ X ω 1; P])
      (max Var[fun ω ↦ Y ω 0; P] Var[fun ω ↦ Y ω 1; P])
    Var[fun ω ↦ gaussianInterp t X Y ω j; P] =
        t * Var[fun ω ↦ X ω j; P] + (1 - t) * Var[fun ω ↦ Y ω j; P] ∧
      Var[fun ω ↦ gaussianInterp t X Y ω j; P] ∈ Set.Icc vmin vmax := by
  intro vmin vmax
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hXm (i : Fin 2) : MemLp (fun ω ↦ X ω i) 2 P := by
    have hm : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 (P.map X) :=
      (hX.isGaussian_map).memLp_two_id
    have hmX : MemLp X 2 P := (memLp_map_measure_iff hm.aestronglyMeasurable hX.aemeasurable).mp hm
    exact hmX.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hYm (i : Fin 2) : MemLp (fun ω ↦ Y ω i) 2 P := by
    have hm : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 (P.map Y) :=
      (hY.isGaussian_map).memLp_two_id
    have hmY : MemLp Y 2 P := (memLp_map_measure_iff hm.aestronglyMeasurable hY.aemeasurable).mp hm
    exact hmY.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have heq := variance_gaussianInterp_coord hXm hYm hindep ht j
  refine ⟨heq, ?_⟩
  rw [heq]
  have hX_ge : vmin ≤ Var[fun ω ↦ X ω j; P] := by
    fin_cases j
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  have hY_ge : vmin ≤ Var[fun ω ↦ Y ω j; P] := by
    fin_cases j
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hX_le : Var[fun ω ↦ X ω j; P] ≤ vmax := by
    fin_cases j
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
  have hY_le : Var[fun ω ↦ Y ω j; P] ≤ vmax := by
    fin_cases j
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  constructor
  · calc
      vmin = t * vmin + (1 - t) * vmin := by ring
      _ ≤ t * Var[fun ω ↦ X ω j; P] + (1 - t) * Var[fun ω ↦ Y ω j; P] :=
        add_le_add (mul_le_mul_of_nonneg_left hX_ge ht0) (mul_le_mul_of_nonneg_left hY_ge ht1)
  · calc
      t * Var[fun ω ↦ X ω j; P] + (1 - t) * Var[fun ω ↦ Y ω j; P]
          ≤ t * vmax + (1 - t) * vmax :=
        add_le_add (mul_le_mul_of_nonneg_left hX_le ht0) (mul_le_mul_of_nonneg_left hY_le ht1)
      _ = vmax := by ring

/-- **Correlation bound along Gaussian interpolation.** Let `X, Y : Ω → EuclideanSpace ℝ (Fin 2)`
be independent Gaussian vectors in `ℝ²` with positive coordinate variances and
`W(t) = √t • X + √(1 - t) • Y` for `t ∈ [0, 1]`. Then
`|corr (W_0(t)) (W_1(t)) P| ≤ max |corr X_0 X_1 P| |corr Y_0 Y_1 P|`. -/
theorem abs_corr_gaussianInterp_le_max {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P)
    (hindep : IndepFun X Y P)
    (hvarX : ∀ j : Fin 2, 0 < Var[fun ω ↦ X ω j; P])
    (hvarY : ∀ j : Fin 2, 0 < Var[fun ω ↦ Y ω j; P])
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |corr (fun ω ↦ gaussianInterp t X Y ω 0) (fun ω ↦ gaussianInterp t X Y ω 1) P| ≤
      max |corr (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P|
        |corr (fun ω ↦ Y ω 0) (fun ω ↦ Y ω 1) P| := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hXm (i : Fin 2) : MemLp (fun ω ↦ X ω i) 2 P := by
    have hm : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 (P.map X) :=
      (hX.isGaussian_map).memLp_two_id
    have hmX : MemLp X 2 P := (memLp_map_measure_iff hm.aestronglyMeasurable hX.aemeasurable).mp hm
    exact hmX.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hYm (i : Fin 2) : MemLp (fun ω ↦ Y ω i) 2 P := by
    have hm : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 (P.map Y) :=
      (hY.isGaussian_map).memLp_two_id
    have hmY : MemLp Y 2 P := (memLp_map_measure_iff hm.aestronglyMeasurable hY.aemeasurable).mp hm
    exact hmY.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  set a := Var[fun ω ↦ X ω 0; P]
  set c := Var[fun ω ↦ X ω 1; P]
  set b := Var[fun ω ↦ Y ω 0; P]
  set d := Var[fun ω ↦ Y ω 1; P]
  have ha : 0 < a := hvarX 0
  have hc : 0 < c := hvarX 1
  have hb : 0 < b := hvarY 0
  have hd : 0 < d := hvarY 1
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hv0 := variance_gaussianInterp_coord hXm hYm hindep ht 0
  have hv1 := variance_gaussianInterp_coord hXm hYm hindep ht 1
  have hcov := covariance_gaussianInterp_coords hXm hYm hindep ht 0 1
  have hden0_pos : 0 < t * a + (1 - t) * b := by
    by_cases ht_zero : t = 0
    · subst ht_zero; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht_zero)) ha)
        (mul_nonneg ht1 hb.le)
  have hden1_pos : 0 < t * c + (1 - t) * d := by
    by_cases ht_zero : t = 0
    · subst ht_zero; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht_zero)) hc)
        (mul_nonneg ht1 hd.le)
  set M := max |corr (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P|
    |corr (fun ω ↦ Y ω 0) (fun ω ↦ Y ω 1) P|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hcovX_le : |cov[fun ω ↦ X ω 0, fun ω ↦ X ω 1; P]| ≤ M * √(a * c) := by
    have h1 : |corr (fun ω ↦ X ω 0) (fun ω ↦ X ω 1) P| ≤ M := le_max_left _ _
    rw [corr_def, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos ha hc))] at h1
    exact h1
  have hcovY_le : |cov[fun ω ↦ Y ω 0, fun ω ↦ Y ω 1; P]| ≤ M * √(b * d) := by
    have h1 : |corr (fun ω ↦ Y ω 0) (fun ω ↦ Y ω 1) P| ≤ M := le_max_right _ _
    rw [corr_def, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hb hd))] at h1
    exact h1
  have hcs_alg : t * √(a * c) + (1 - t) * √(b * d) ≤
      √((t * a + (1 - t) * b) * (t * c + (1 - t) * d)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq_ac : √(a * c) ^ 2 = a * c := Real.sq_sqrt (mul_pos ha hc).le
    have hsq_bd : √(b * d) ^ 2 = b * d := Real.sq_sqrt (mul_pos hb hd).le
    have hprod_sqrt : √(a * c) * √(b * d) = √(a * d) * √(b * c) := by
      rw [Real.sqrt_mul ha.le, Real.sqrt_mul hb.le, Real.sqrt_mul ha.le, Real.sqrt_mul hb.le]
      ring
    have hsq_ad : √(a * d) ^ 2 = a * d := Real.sq_sqrt (mul_pos ha hd).le
    have hsq_bc : √(b * c) ^ 2 = b * c := Real.sq_sqrt (mul_pos hb hc).le
    have hdiff_nn : 0 ≤ t * (1 - t) * (√(a * d) - √(b * c)) ^ 2 :=
      mul_nonneg (mul_nonneg ht0 ht1) (sq_nonneg _)
    have hid : (t * a + (1 - t) * b) * (t * c + (1 - t) * d) -
        (t * √(a * c) + (1 - t) * √(b * d)) ^ 2 =
          t * (1 - t) * (√(a * d) - √(b * c)) ^ 2 := by
      linear_combination (-(t ^ 2)) * hsq_ac - (1 - t) ^ 2 * hsq_bd -
        2 * t * (1 - t) * hprod_sqrt - t * (1 - t) * hsq_ad - t * (1 - t) * hsq_bc
    linarith
  rw [corr_def, hv0, hv1, hcov, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hden0_pos hden1_pos))]
  calc
    |t * cov[fun ω ↦ X ω 0, fun ω ↦ X ω 1; P] +
        (1 - t) * cov[fun ω ↦ Y ω 0, fun ω ↦ Y ω 1; P]|
        ≤ |t * cov[fun ω ↦ X ω 0, fun ω ↦ X ω 1; P]| +
            |(1 - t) * cov[fun ω ↦ Y ω 0, fun ω ↦ Y ω 1; P]| := abs_add_le _ _
    _ = t * |cov[fun ω ↦ X ω 0, fun ω ↦ X ω 1; P]| +
          (1 - t) * |cov[fun ω ↦ Y ω 0, fun ω ↦ Y ω 1; P]| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg ht1]
    _ ≤ t * (M * √(a * c)) + (1 - t) * (M * √(b * d)) :=
        add_le_add (mul_le_mul_of_nonneg_left hcovX_le ht0)
          (mul_le_mul_of_nonneg_left hcovY_le ht1)
    _ = M * (t * √(a * c) + (1 - t) * √(b * d)) := by ring
    _ ≤ M * √((t * a + (1 - t) * b) * (t * c + (1 - t) * d)) :=
        mul_le_mul_of_nonneg_left hcs_alg hM_nn

end Papers.arxiv_2504_12478
