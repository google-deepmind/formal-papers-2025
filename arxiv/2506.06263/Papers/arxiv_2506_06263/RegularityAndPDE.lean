module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Dynamics of rotationally invariant polynomial root sets under iterated differentiations",
   arXiv:2506.06263, https://arxiv.org/abs/2506.06263. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2506_06263.Defs

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


/-!
# Quantile Identity, Inverse Bijection, Regularity, and PDEs for Limiting Radial Laws

Formalization of Theorem `\label{main}` Parts 2–5 from
`Dynamicsofrootsets.tex` (`arXiv:2506.06263v2`):

- **Part 2** (`limitingRadialLaw_scaled_quantile_eq`, `\eqref{eqquantiles}`):
  $q_{(1-t)\nu_t}(x) = x \, q_{\nu_0}(x + t) / (x + t)$ for $0 \le t < 1$ and $0 \le x \le 1 - t$.
- **Part 3** (`limitingRadialLaw_bijection_and_inverse_ratio`, `\eqref{Psi}`):
  When $\Psi_0(x) = \nu_0([0, x])$ is a continuous strictly increasing bijection from $[0, A]$
  onto $[0, 1]$, the scaled distribution function $\Psi_t(x) = (1-t)\nu_t([0, x])$ is a continuous
  strictly increasing bijection from $[0, A(1-t)]$ onto $[0, 1-t]$ with inverse $q_{(1-t)\nu_t}$
  satisfying $\Psi_t^{\langle -1 \rangle}(x) / x = \Psi_0^{\langle -1 \rangle}(x+t) / (x+t)$.
- **Part 4** (`limitingRadialLaw_cdf_contDiff_and_pde`, `\eqref{equationPsixt}`):
  When $\nu_0$ has a continuous strictly positive density $\psi_0$ on $(0, A)$, $(1-t)\nu_t$ has
  a continuous distribution function $\Psi_t$ with strictly positive density
  $\psi(t, x) = \partial_x \Psi_t(x)$ on $(0, A(1-t))$, $(t, x) \mapsto \Psi_t(x)$ is $C^1$ on
  $\{(t, x) \in [0, 1) \times \mathbb{R} : 0 < x < A(1-t)\}$, and
  $\partial_t \Psi_t(x) = x \, \partial_x \Psi_t(x) / \Psi_t(x) - 1$.
- **Part 5** (`limitingRadialLaw_density_contDiff_and_pde`, `\eqref{PDErotationalmaintheorem}`):
  When $\psi_0$ is also $C^1$ on $(0, A)$, $(t, x) \mapsto \psi(t, x)$ is $C^1$ on the same domain
  and satisfies $\partial_t \psi = \partial_x (\psi / (\frac{1}{x} \int_0^x \psi(y, t)\,dy))$.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2506_06263

section Definitions

/-- Scaled radial cumulative distribution function $\Psi_t(x) = (1 - t)\nu_t([0, x])$. -/
def scaledRadialCdf (ν₀ : ProbabilityMeasure ℝ) {t : ℝ} (ht1 : t < 1) (x : ℝ) : ℝ :=
  (1 - t) * (limitingRadialLaw ν₀ ht1 : Measure ℝ).real (Set.Iic x)

/-- Definitional unfolding of `scaledRadialCdf`. -/
theorem scaledRadialCdf_def (ν₀ : ProbabilityMeasure ℝ) {t : ℝ} (ht1 : t < 1) (x : ℝ) :
    scaledRadialCdf ν₀ ht1 x =
      (1 - t) * (limitingRadialLaw ν₀ ht1 : Measure ℝ).real (Set.Iic x) := (rfl)

/-- Pointwise evaluation of `scaledRadialCdf`. -/
@[simp, grind =]
theorem scaledRadialCdf_apply (ν₀ : ProbabilityMeasure ℝ) {t : ℝ} (ht1 : t < 1) (x : ℝ) :
    scaledRadialCdf ν₀ ht1 x =
      (1 - t) * (limitingRadialLaw ν₀ ht1 : Measure ℝ).real (Set.Iic x) := (rfl)

/-- Scaled radial density $\psi(t, x) = \partial_x \Psi_t(x)$ for $t < 1$. -/
def scaledRadialDensity (ν₀ : ProbabilityMeasure ℝ) {t : ℝ} (ht1 : t < 1) (x : ℝ) : ℝ :=
  deriv (scaledRadialCdf ν₀ ht1) x

/-- Definitional unfolding of `scaledRadialDensity`. -/
theorem scaledRadialDensity_def (ν₀ : ProbabilityMeasure ℝ) {t : ℝ} (ht1 : t < 1) (x : ℝ) :
    scaledRadialDensity ν₀ ht1 x = deriv (scaledRadialCdf ν₀ ht1) x := (rfl)

/-- Pointwise evaluation of `scaledRadialDensity`. -/
@[simp, grind =]
theorem scaledRadialDensity_apply (ν₀ : ProbabilityMeasure ℝ) {t : ℝ} (ht1 : t < 1) (x : ℝ) :
    scaledRadialDensity ν₀ ht1 x = deriv (scaledRadialCdf ν₀ ht1) x := (rfl)

/-- Space-time domain $\{(t, x) \in [0, 1) \times \mathbb{R} : 0 < x < A(1 - t)\}$. -/
def pdeDomain (A : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Ico 0 1 ∧ p.2 ∈ Set.Ioo 0 (A * (1 - p.1))}

/-- Definitional unfolding of `pdeDomain`. -/
theorem pdeDomain_def (A : ℝ) :
    pdeDomain A = {p : ℝ × ℝ | p.1 ∈ Set.Ico 0 1 ∧ p.2 ∈ Set.Ioo 0 (A * (1 - p.1))} := (rfl)

/-- Membership characterization for `pdeDomain`. -/
@[simp, grind =]
theorem mem_pdeDomain (A : ℝ) (p : ℝ × ℝ) :
    p ∈ pdeDomain A ↔ p.1 ∈ Set.Ico 0 1 ∧ p.2 ∈ Set.Ioo 0 (A * (1 - p.1)) := Iff.rfl

end Definitions

/-! ### Part 2: Quantile identity for $(1 - t)\nu_t$ -/
section QuantileIdentity

private lemma quantile_nonneg_of_measure_Iio_zero (ν₀ : ProbabilityMeasure ℝ)
    (hsupp : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) (u : ℝ) : 0 ≤ (ν₀ : Measure ℝ).quantile u :=
  finiteQuantile_eq_quantile (ν₀ : Measure ℝ) hsupp u ▸ finiteQuantile_nonneg (ν₀ : Measure ℝ) u

private lemma measureReal_Iic_zero_eq_singleton (ν₀ : ProbabilityMeasure ℝ)
    (hsupp : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) :
    (ν₀ : Measure ℝ).real (Set.Iic 0) = (ν₀ : Measure ℝ).real {0} := by
  rw [← Set.Iio_union_right, measureReal_union
    (Set.disjoint_singleton_right.mpr (lt_irrefl (0 : ℝ))) (measurableSet_singleton 0)]
  simp [measureReal_def, hsupp]

private lemma quantile_pos_of_measureReal_singleton_lt (ν₀ : ProbabilityMeasure ℝ)
    (hsupp : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) {u : ℝ} (hu0 : (ν₀ : Measure ℝ).real {0} < u)
    (hu1 : u < 1) : 0 < (ν₀ : Measure ℝ).quantile u := by
  rw [Measure.lt_quantile_iff (ν₀ : Measure ℝ) (lt_of_le_of_lt measureReal_nonneg hu0) hu1,
    ProbabilityTheory.cdf_eq_real, measureReal_Iic_zero_eq_singleton ν₀ hsupp]; exact hu0

private lemma unifInterval_toMeasure {t : ℝ} (ht1 : t < 1) :
    (unifInterval ht1 : Measure ℝ) = uniformMeasure t 1 := unifInterval_def ht1 ▸ rfl

private lemma unifInterval_compl_Ioc_eq_zero {t : ℝ} (ht1 : t < 1) :
    (unifInterval ht1 : Measure ℝ) (Set.Ioc t 1)ᶜ = 0 := by
  rw [unifInterval_toMeasure, uniformMeasure_eq_smul, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty, mul_zero]

private lemma limitingRadialLaw_measure_Iio_zero (ν₀ : ProbabilityMeasure ℝ)
    (hsupp : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (limitingRadialLaw ν₀ ht1 : Measure ℝ) (Set.Iio 0) = 0 := by
  rw [limitingRadialLaw_def, ProbabilityMeasure.toMeasure_map, unifInterval_toMeasure,
    Measure.map_apply (measurable_limitingRadialMap ν₀ t) measurableSet_Iio]
  refine measure_mono_null (t := (Set.Ioc t 1)ᶜ) (fun v hv hv_mem ↦ ?_)
    (unifInterval_toMeasure ht1 ▸ unifInterval_compl_Ioc_eq_zero ht1)
  simp only [Set.mem_preimage, Set.mem_Iio] at hv hv_mem
  have h1 := sub_nonneg.mpr ((div_le_one (lt_of_le_of_lt ht0 hv_mem.1)).mpr hv_mem.1.le)
  exact (mul_nonneg h1 (quantile_nonneg_of_measure_Iio_zero ν₀ hsupp v)).not_gt hv

private lemma limitingRadialLaw_eq_self_at_zero (ν₀ : ProbabilityMeasure ℝ) (h01 : (0 : ℝ) < 1) :
    (limitingRadialLaw ν₀ h01 : Measure ℝ) = (ν₀ : Measure ℝ) := by
  rw [limitingRadialLaw_def, ProbabilityMeasure.toMeasure_map, unifInterval_toMeasure,
    show (fun x : ℝ ↦ (1 - 0 / x) * (ν₀ : Measure ℝ).quantile x) = (ν₀ : Measure ℝ).quantile by
      ext x; simp,
    uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact Measure.map_quantile_volume_Ioo (ν₀ : Measure ℝ)

private lemma strictMonoOn_limitingRadialMap_Ioo (ν₀ : ProbabilityMeasure ℝ)
    (hsupp : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) {t : ℝ} (ht0 : 0 < t) :
    StrictMonoOn (fun v : ℝ ↦ (1 - t / v) * (ν₀ : Measure ℝ).quantile v)
      (Set.Ioo (max t ((ν₀ : Measure ℝ).real {0})) 1) := by
  intro v₁ hv₁ v₂ hv₂ hv12
  have ht_v1 : t < v₁ := lt_of_le_of_lt (le_max_left _ _) hv₁.1
  have hv1_pos : 0 < v₁ := lt_trans ht0 ht_v1
  have hfac_pos : 0 < 1 - t / v₁ := sub_pos.mpr ((div_lt_one hv1_pos).mpr ht_v1)
  have hfac_lt : 1 - t / v₁ < 1 - t / v₂ :=
    sub_lt_sub_left (div_lt_div_of_pos_left ht0 hv1_pos hv12) 1
  have hq_pos := quantile_pos_of_measureReal_singleton_lt ν₀ hsupp
    (lt_of_le_of_lt (le_max_right _ _) hv₁.1) hv₁.2
  have hq_le := Measure.monotoneOn_quantile (ν₀ : Measure ℝ)
    ⟨hv1_pos, hv₁.2⟩ ⟨lt_trans hv1_pos hv12, hv₂.2⟩ hv12.le
  calc (1 - t / v₁) * (ν₀ : Measure ℝ).quantile v₁
      < (1 - t / v₂) * (ν₀ : Measure ℝ).quantile v₁ := mul_lt_mul_of_pos_right hfac_lt hq_pos
    _ ≤ (1 - t / v₂) * (ν₀ : Measure ℝ).quantile v₂ :=
      mul_le_mul_of_nonneg_left hq_le (lt_trans hfac_pos hfac_lt).le

private lemma limitingRadialMap_eq_zero_of_le_max (ν₀ : ProbabilityMeasure ℝ)
    (hsupp : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) {t v : ℝ} (ht0 : 0 < t)
    (hv_gt : t < v) (hv_le : v ≤ max t ((ν₀ : Measure ℝ).real {0})) :
    (1 - t / v) * (ν₀ : Measure ℝ).quantile v = 0 := by
  have hm : v ≤ (ν₀ : Measure ℝ).real {0} :=
    (le_max_iff.mp hv_le).resolve_left (not_le_of_gt hv_gt)
  have hq_nonpos : (ν₀ : Measure ℝ).quantile v ≤ 0 := by
    rcases le_or_gt 1 v with hv1 | hv1
    · rcases eq_or_lt_of_le hv1 with rfl | hv1'
      · rw [Measure.quantile_def]; apply csInf_le (Measure.bddBelow_setOf_le_cdf _ zero_lt_one)
        change 1 ≤ cdf (ν₀ : Measure ℝ) 0
        rw [ProbabilityTheory.cdf_eq_real, measureReal_Iic_zero_eq_singleton ν₀ hsupp]; exact hm
      · rw [Measure.quantile_of_one_lt _ hv1']
    · rw [Measure.quantile_le_iff _ (lt_trans ht0 hv_gt) hv1, ProbabilityTheory.cdf_eq_real,
        measureReal_Iic_zero_eq_singleton ν₀ hsupp]; exact hm
  simp [le_antisymm hq_nonpos (quantile_nonneg_of_measure_Iio_zero ν₀ hsupp v)]

private lemma unifInterval_real_Ioo {t a b : ℝ} (ht1 : t < 1) (hta : t ≤ a) (hab : a ≤ b)
    (hb1 : b ≤ 1) : (unifInterval ht1 : Measure ℝ).real (Set.Ioo a b) = (b - a) / (1 - t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  rw [unifInterval_toMeasure, Measure.real_def, uniformMeasure_eq_smul, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc hta hb1)),
    Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal h1t.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), inv_mul_eq_div]

private lemma limitingRadialLaw_cdf_map_eq (ν₀ : ProbabilityMeasure ℝ)
    (hsupp : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : max t ((ν₀ : Measure ℝ).real {0}) < u) (hu1 : u < 1) :
    cdf (limitingRadialLaw ν₀ ht1 : Measure ℝ) ((1 - t / u) * (ν₀ : Measure ℝ).quantile u) =
      (u - t) / (1 - t) := by
  set φ : ℝ → ℝ := fun v ↦ (1 - t / v) * (ν₀ : Measure ℝ).quantile v
  let _ : IsProbabilityMeasure (uniformMeasure t 1) := isProbabilityMeasure_uniformMeasure ht1
  rw [limitingRadialLaw_def, ProbabilityMeasure.toMeasure_map, unifInterval_toMeasure,
    Measure.cdf_map _ φ (measurable_limitingRadialMap ν₀ t).aemeasurable]
  have htu : t < u := lt_of_le_of_lt (le_max_left _ _) hu0
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hq_u_pos : 0 < (ν₀ : Measure ℝ).quantile u :=
    quantile_pos_of_measureReal_singleton_lt ν₀ hsupp (lt_of_le_of_lt (le_max_right _ _) hu0) hu1
  have hφu_pos : 0 < φ u :=
    mul_pos (sub_pos.mpr ((div_lt_one (lt_trans ht0 htu)).mpr htu)) hq_u_pos
  have hae : (φ ⁻¹' Set.Iic (φ u) : Set ℝ) =ᵐ[uniformMeasure t 1] Set.Iio u := by
    have hae_iff : ∀ᵐ v ∂uniformMeasure t 1, (v ∈ φ ⁻¹' Set.Iic (φ u)) ↔ (v ∈ Set.Iio u) := by
      rw [uniformMeasure_eq_smul, ae_iff, smul_apply, smul_eq_mul,
        mul_eq_zero, or_iff_right (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top), ← ae_iff]
      have hu_ae : ∀ᵐ v : ℝ, v ≠ u := ae_iff.mpr (by simp)
      have h1_ae : ∀ᵐ v : ℝ, v ≠ (1 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae hu_ae, ae_restrict_of_ae h1_ae] with v hv hvu hv1_ne
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Iio] at hv hvu hv1_ne ⊢
      refine ⟨fun hle ↦ ?_, fun hvu_lt ↦ ?_⟩
      · by_contra! huv
        exact not_lt_of_ge hle (strictMonoOn_limitingRadialMap_Ioo ν₀ hsupp ht0
          ⟨hu0, hu1⟩ ⟨lt_trans hu0 (lt_of_le_of_ne huv hvu.symm), lt_of_le_of_ne hv.2 hv1_ne⟩
          (lt_of_le_of_ne huv hvu.symm))
      · rcases le_or_gt v (max t ((ν₀ : Measure ℝ).real {0})) with hvm | hvm
        · dsimp [φ]
          rw [limitingRadialMap_eq_zero_of_le_max ν₀ hsupp ht0 hv.1 hvm]
          exact hφu_pos.le
        · exact (strictMonoOn_limitingRadialMap_Ioo ν₀ hsupp ht0
            ⟨hvm, lt_trans hvu_lt hu1⟩ ⟨hu0, hu1⟩ hvu_lt).le
    filter_upwards [hae_iff] with v hv
    exact hv
  change (uniformMeasure t 1).real (φ ⁻¹' Set.Iic (φ u)) = (u - t) / (1 - t)
  rw [measureReal_congr hae, measureReal_def, uniformMeasure_Iio ht1 hu1.le,
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr htu.le) h1t_pos.le)]

private lemma limitingRadialLaw_quantile_one (ν₀ : ProbabilityMeasure ℝ)
    (hsupp : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (limitingRadialLaw ν₀ ht1 : Measure ℝ).quantile 1 = (1 - t) * (ν₀ : Measure ℝ).quantile 1 := by
  set φ : ℝ → ℝ := fun v ↦ (1 - t / v) * (ν₀ : Measure ℝ).quantile v
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hcdf_lt1_of_Ioo : ∀ {c z : ℝ}, t < c → c < 1 → (∀ v ∈ Set.Ioo c 1, z < φ v) →
      cdf (limitingRadialLaw ν₀ ht1 : Measure ℝ) z < 1 := by
    intro c z htc hc1 hgt
    have hpos_r : 0 < (unifInterval ht1 : Measure ℝ).real (Set.Ioo c 1) := by
      rw [unifInterval_real_Ioo ht1 htc.le hc1.le le_rfl]; exact div_pos (sub_pos.mpr hc1) h1t_pos
    have hle_compl : (unifInterval ht1 : Measure ℝ).real (Set.Ioo c 1) ≤
        ((limitingRadialLaw ν₀ ht1 : Measure ℝ) (Set.Iic z)ᶜ).toReal := by
      rw [Measure.real_def, limitingRadialLaw_def, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (measurable_limitingRadialMap ν₀ t) measurableSet_Iic.compl]
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono fun v hv ↦ not_le.mpr (hgt v hv))
    have hioi := Measure.measureReal_Ioi_eq_one_sub_cdf (limitingRadialLaw ν₀ ht1 : Measure ℝ) z
    rw [← Set.compl_Iic, Measure.real_def] at hioi; linarith
  by_cases hemp : {y : ℝ | 1 ≤ cdf (ν₀ : Measure ℝ) y}.Nonempty
  · set B : ℝ := (ν₀ : Measure ℝ).quantile 1
    have hB_def : sInf {y : ℝ | 1 ≤ cdf (ν₀ : Measure ℝ) y} = B :=
      (Measure.quantile_def (ν₀ : Measure ℝ) 1).symm
    have hcdfB : 1 ≤ cdf (ν₀ : Measure ℝ) B := by
      have h : 1 ≤ ⨅ r : Set.Ioi B, cdf (ν₀ : Measure ℝ) r := le_ciInf fun r : Set.Ioi B ↦ by
        have hr : sInf {y : ℝ | 1 ≤ cdf (ν₀ : Measure ℝ) y} < r := by rw [hB_def]; exact r.2
        obtain ⟨y, hy, hyr⟩ := exists_lt_of_csInf_lt hemp hr
        exact (show 1 ≤ cdf (ν₀ : Measure ℝ) y from hy).trans (monotone_cdf _ hyr.le)
      rwa [StieltjesFunction.iInf_Ioi_eq] at h
    have hcdf_nt : 1 ≤ cdf (limitingRadialLaw ν₀ ht1 : Measure ℝ) ((1 - t) * B) := by
      rw [ProbabilityTheory.cdf_eq_real]
      have hsub : Set.Ioc t 1 ⊆ φ ⁻¹' Set.Iic ((1 - t) * B) := fun v hv ↦ by
        simp only [Set.mem_preimage, Set.mem_Iic, φ]
        have hv_pos : 0 < v := lt_trans ht0 hv.1
        have hfac_le := sub_le_sub_left
          ((div_one t).symm.trans_le (div_le_div_of_nonneg_left ht0.le hv_pos hv.2)) 1
        have hq_le : (ν₀ : Measure ℝ).quantile v ≤ B := by
          rcases eq_or_lt_of_le hv.2 with rfl | hv1
          · exact le_rfl
          · exact (Measure.quantile_le_iff _ hv_pos hv1).mpr (hv.2.trans hcdfB)
        exact mul_le_mul hfac_le hq_le (quantile_nonneg_of_measure_Iio_zero ν₀ hsupp v) h1t_pos.le
      have hunif : (unifInterval ht1 : Measure ℝ).real (Set.Ioc t 1) = 1 := by
        rw [unifInterval_toMeasure, Measure.real_def, uniformMeasure_eq_smul,
          smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc, Set.inter_self,
          Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal h1t_pos.le, inv_mul_cancel₀ h1t_pos.ne']
      have hmap : (unifInterval ht1 : Measure ℝ).real (φ ⁻¹' Set.Iic ((1 - t) * B)) =
          (limitingRadialLaw ν₀ ht1 : Measure ℝ).real (Set.Iic ((1 - t) * B)) := by
        rw [limitingRadialLaw_def, ProbabilityMeasure.toMeasure_map, Measure.real_def,
          Measure.real_def, Measure.map_apply (measurable_limitingRadialMap ν₀ t) measurableSet_Iic]
      have hle1 : (limitingRadialLaw ν₀ ht1 : Measure ℝ).real (Set.Iic ((1 - t) * B)) ≤ 1 := by
        rw [Measure.real_def]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      linarith [measureReal_mono (μ := (unifInterval ht1 : Measure ℝ)) hsub]
    refine le_antisymm ?_ ?_
    · rw [Measure.quantile_def]
      exact csInf_le (Measure.bddBelow_setOf_le_cdf _ zero_lt_one) hcdf_nt
    rw [Measure.quantile_def]; refine le_csInf ⟨(1 - t) * B, hcdf_nt⟩ fun z hz ↦ ?_
    have hz1 : 1 ≤ cdf (limitingRadialLaw ν₀ ht1 : Measure ℝ) z := hz
    by_contra! hzB
    rcases lt_or_ge z 0 with hz0 | hz0
    · have hcdf0 : cdf (limitingRadialLaw ν₀ ht1 : Measure ℝ) z = 0 := by
        rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
          measure_mono_null (fun w hw ↦ lt_of_le_of_lt hw hz0)
            (limitingRadialLaw_measure_Iio_zero ν₀ hsupp ht0.le ht1), ENNReal.toReal_zero]
      linarith
    · have hB_pos : 0 < B := by
        by_contra! hB0
        rw [le_antisymm hB0 (quantile_nonneg_of_measure_Iio_zero ν₀ hsupp 1), mul_zero] at hzB
        linarith
      set y₀ : ℝ := (z / (1 - t) + B) / 2
      have hdivB : z / (1 - t) < B := (div_lt_iff₀ h1t_pos).mpr (by linarith)
      have hy₀_lt_B : y₀ < B := by dsimp [y₀]; linarith
      have hy₀_pos : 0 < y₀ := by have := div_nonneg hz0 h1t_pos.le; dsimp [y₀]; linarith
      have hz_lt_y₀ : z < (1 - t) * y₀ := by
        have h1 : z < y₀ * (1 - t) := (div_lt_iff₀ h1t_pos).mp (by dsimp [y₀]; linarith); linarith
      have hcdf_y₀ : cdf (ν₀ : Measure ℝ) y₀ < 1 := by
        by_contra! hge1
        have : B ≤ y₀ := hB_def ▸ csInf_le (Measure.bddBelow_setOf_le_cdf _ zero_lt_one) hge1
        linarith
      have h1zy : 0 < 1 - z / y₀ := sub_pos.mpr ((div_lt_one hy₀_pos).mpr (by nlinarith))
      have ht_lt_1zy : t < 1 - z / y₀ := by
        rw [lt_sub_iff_add_lt, ← mul_lt_mul_iff_of_pos_right hy₀_pos]
        have : (t + z / y₀) * y₀ = t * y₀ + z := by field_simp [hy₀_pos.ne']
        linarith
      set c₁ : ℝ := max ((1 + t) / 2)
        (max ((1 + cdf (ν₀ : Measure ℝ) y₀) / 2) ((1 + t / (1 - z / y₀)) / 2))
      have hc₁_lt1 : c₁ < 1 := max_lt (by linarith)
        (max_lt (by linarith) (by linarith [(div_lt_one h1zy).mpr ht_lt_1zy]))
      have hc₁_gt_t : t < c₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hc₁_gt_cdf : cdf (ν₀ : Measure ℝ) y₀ < c₁ :=
        lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
      have hc₁_gt_ratio : t / (1 - z / y₀) < c₁ :=
        lt_of_lt_of_le (by linarith [(div_lt_one h1zy).mpr ht_lt_1zy])
          ((le_max_right _ _).trans (le_max_right _ _))
      have hlt_c₁ := hcdf_lt1_of_Ioo hc₁_gt_t hc₁_lt1 fun v hv ↦ by
        simp only [φ]
        have hv_pos : 0 < v := lt_trans ht0 (lt_trans hc₁_gt_t hv.1)
        have hfac_gt : z / y₀ < 1 - t / v := by
          have h1 : t < c₁ * (1 - z / y₀) := (div_lt_iff₀ h1zy).mp hc₁_gt_ratio
          have h2 : c₁ * (1 - z / y₀) < v * (1 - z / y₀) := mul_lt_mul_of_pos_right hv.1 h1zy
          have h3 : t / v < 1 - z / y₀ := (div_lt_iff₀ hv_pos).mpr (by linarith); linarith
        calc z = (z / y₀) * y₀ := by field_simp [hy₀_pos.ne']
          _ < (1 - t / v) * y₀ := mul_lt_mul_of_pos_right hfac_gt hy₀_pos
          _ ≤ (1 - t / v) * (ν₀ : Measure ℝ).quantile v :=
            mul_le_mul_of_nonneg_left
              ((Measure.lt_quantile_iff _ hv_pos hv.2).mpr (lt_trans hc₁_gt_cdf hv.1)).le
              (lt_of_le_of_lt (div_nonneg hz0 hy₀_pos.le) hfac_gt).le
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [Measure.quantile_def, Measure.quantile_def, hemp, Real.sInf_empty, mul_zero]
    have hemp_nt : {z : ℝ | 1 ≤ cdf (limitingRadialLaw ν₀ ht1 : Measure ℝ) z} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hcdf_lt : ∀ y : ℝ, cdf (ν₀ : Measure ℝ) y < 1 := fun y ↦ by
        by_contra! hy; have : y ∈ {w : ℝ | 1 ≤ cdf (ν₀ : Measure ℝ) w} := hy; rwa [hemp] at this
      set M : ℝ := max z 0 + 1; set v₁ : ℝ := (1 + t) / 2
      have hv₁_gt : t < v₁ := by dsimp [v₁]; linarith
      have hv₁_lt : v₁ < 1 := by dsimp [v₁]; linarith
      have hv₁_pos : 0 < v₁ := lt_trans ht0 hv₁_gt
      have hfac₁_pos : 0 < 1 - t / v₁ := sub_pos.mpr ((div_lt_one hv₁_pos).mpr hv₁_gt)
      set M' : ℝ := M / (1 - t / v₁)
      set v₂ : ℝ := max v₁ ((1 + cdf (ν₀ : Measure ℝ) M') / 2)
      have hv₂_lt1 : v₂ < 1 := max_lt hv₁_lt (by linarith [hcdf_lt M'])
      exact hcdf_lt1_of_Ioo (c := v₂) (lt_of_lt_of_le hv₁_gt (le_max_left _ _)) hv₂_lt1
        fun v hv ↦ by
        simp only [φ]
        have hv_pos : 0 < v :=
          lt_trans ht0 (lt_trans (lt_of_lt_of_le hv₁_gt (le_max_left _ _)) hv.1)
        have hM'_lt_q := (Measure.lt_quantile_iff (ν₀ : Measure ℝ) (x := M') hv_pos hv.2).mpr
          (lt_of_lt_of_le (by linarith [hcdf_lt M'])
            ((le_max_right v₁ ((1 + cdf (ν₀ : Measure ℝ) M') / 2)).trans hv.1.le))
        have hfac_ge := sub_le_sub_left
          (div_le_div_of_nonneg_left ht0.le hv₁_pos ((le_max_left _ _).trans hv.1.le)) 1
        calc z < M := by dsimp [M]; linarith [le_max_left z 0]
          _ = (1 - t / v₁) * M' := by dsimp [M']; field_simp [hfac₁_pos.ne']
          _ < (1 - t / v₁) * (ν₀ : Measure ℝ).quantile v :=
            mul_lt_mul_of_pos_left hM'_lt_q hfac₁_pos
          _ ≤ (1 - t / v) * (ν₀ : Measure ℝ).quantile v :=
            mul_le_mul_of_nonneg_right hfac_ge (quantile_nonneg_of_measure_Iio_zero ν₀ hsupp v)
    rw [hemp_nt, Real.sInf_empty]

private lemma limitingRadialLaw_quantile_interior (ν₀ : ProbabilityMeasure ℝ)
    (hsupp : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hu0 : t < u) (hu1 : u ≤ 1) :
    (limitingRadialLaw ν₀ ht1 : Measure ℝ).quantile ((u - t) / (1 - t)) =
      (1 - t / u) * (ν₀ : Measure ℝ).quantile u := by
  set ν_t : Measure ℝ := (limitingRadialLaw ν₀ ht1 : Measure ℝ)
  set φ : ℝ → ℝ := fun v ↦ (1 - t / v) * (ν₀ : Measure ℝ).quantile v
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  rcases eq_or_lt_of_le hu1 with rfl | hu1_lt
  · dsimp [ν_t]; rw [div_self h1t_pos.ne', div_one]
    exact limitingRadialLaw_quantile_one ν₀ hsupp ht0 ht1
  · have halpha0 : 0 < (u - t) / (1 - t) := div_pos (sub_pos.mpr hu0) h1t_pos
    have halpha1 : (u - t) / (1 - t) < 1 := (div_lt_one h1t_pos).mpr (sub_lt_sub_right hu1_lt t)
    rcases le_or_gt u (max t ((ν₀ : Measure ℝ).real {0})) with hum | hum
    · change ν_t.quantile ((u - t) / (1 - t)) = (1 - t / u) * (ν₀ : Measure ℝ).quantile u
      rw [limitingRadialMap_eq_zero_of_le_max ν₀ hsupp ht0 hu0 hum]
      have hsub : Set.Ioo t u ⊆ φ ⁻¹' Set.Iic 0 := fun v hv ↦ by
        simp only [Set.mem_preimage, Set.mem_Iic, φ]
        rw [limitingRadialMap_eq_zero_of_le_max ν₀ hsupp ht0 hv.1 (hv.2.le.trans hum)]
      have hcdf0 : (u - t) / (1 - t) ≤ cdf ν_t 0 := by
        let _ : IsProbabilityMeasure (uniformMeasure t 1) := isProbabilityMeasure_uniformMeasure ht1
        dsimp [ν_t]
        rw [limitingRadialLaw_def, ProbabilityMeasure.toMeasure_map, unifInterval_toMeasure,
          Measure.cdf_map _ φ (measurable_limitingRadialMap ν₀ t).aemeasurable]
        have h2 := unifInterval_real_Ioo ht1 le_rfl hu0.le hu1_lt.le
        rw [unifInterval_toMeasure] at h2
        linarith [measureReal_mono (μ := uniformMeasure t 1) hsub]
      refine le_antisymm ((Measure.quantile_le_iff ν_t halpha0 halpha1).mpr hcdf0) ?_
      rw [← finiteQuantile_eq_quantile ν_t (limitingRadialLaw_measure_Iio_zero ν₀ hsupp ht0.le ht1)]
      exact finiteQuantile_nonneg ν_t _
    · have hcdf_u := limitingRadialLaw_cdf_map_eq ν₀ hsupp ht0 ht1 hum hu1_lt
      refine le_antisymm ((Measure.quantile_le_iff ν_t halpha0 halpha1).mpr hcdf_u.ge) ?_
      have hleft_φ : ContinuousWithinAt φ (Set.Iio u) u :=
        (continuousAt_const.sub (continuousAt_const.div continuousAt_id
          (lt_trans ht0 hu0).ne')).continuousWithinAt.mul
          (Measure.continuousWithinAt_Iio_quantile (ν₀ : Measure ℝ) hu1_lt)
      refine le_of_tendsto hleft_φ ?_
      filter_upwards [Ioo_mem_nhdsLT hum] with y hy
      exact ((Measure.lt_quantile_iff ν_t halpha0 halpha1).mpr
        ((limitingRadialLaw_cdf_map_eq ν₀ hsupp ht0 ht1 hy.1 (lt_trans hy.2 hu1_lt)).trans_lt
          (div_lt_div_of_pos_right (sub_lt_sub_right hy.2 t) h1t_pos))).le

/-- **Part 2 of Theorem `\label{main}`** (`\eqref{eqquantiles}`): for any initial probability
measure $\nu_0$ supported on $[0, \infty)$ and any $0 \le t < 1$, the quantile function of
$(1 - t)\nu_t$ satisfies
$$q_{(1-t)\nu_t}(x) = \frac{x \, q_{\nu_0}(x + t)}{x + t}$$
for all $0 \le x \le 1 - t$. -/
theorem limitingRadialLaw_scaled_quantile_eq (ν₀ : ProbabilityMeasure ℝ)
    (hsupp : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 - t)) :
    finiteQuantile (ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ)) x =
      x * (ν₀ : Measure ℝ).quantile (x + t) / (x + t) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp
  · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [sub_zero, ENNReal.ofReal_one, one_smul, limitingRadialLaw_eq_self_at_zero ν₀ zero_lt_one,
        finiteQuantile_eq_quantile (ν₀ : Measure ℝ) hsupp x, add_zero,
        mul_div_cancel_left₀ _ hx_pos.ne']
    · rw [finiteQuantile_smul _ h1t_pos x,
        finiteQuantile_eq_quantile (limitingRadialLaw ν₀ ht1 : Measure ℝ)
          (limitingRadialLaw_measure_Iio_zero ν₀ hsupp ht0 ht1) (x / (1 - t)),
        show x / (1 - t) = ((x + t) - t) / (1 - t) by ring,
        limitingRadialLaw_quantile_interior ν₀ hsupp ht_pos ht1 (by linarith) (by linarith [hx.2])]
      have hxt_pos : 0 < x + t := by linarith
      field_simp [hxt_pos.ne']; ring

end QuantileIdentity

/-! ### Part 3: Bijection property and inverse ratio $\Psi_t^{\langle -1 \rangle}(x) / x$ -/

section BijectionAndInverseRatio

private lemma measureReal_Iic_eq_zero_of_nonpos (ν : Measure ℝ)
    (hsupp0 : ν (Set.Iio 0) = 0) (hzero0 : ν {0} = 0) {x : ℝ} (hx : x ≤ 0) :
    ν.real (Set.Iic x) = 0 := by
  have hsub : Set.Iic x ⊆ Set.Iio 0 ∪ {0} := fun y hy ↦ (lt_or_eq_of_le (hy.trans hx)).imp id id
  rw [measureReal_def, measure_mono_null hsub (measure_union_null hsupp0 hzero0),
    ENNReal.toReal_zero]

private lemma measureReal_Iic_eq_one_of_ge (ν : ProbabilityMeasure ℝ) {B x : ℝ}
    (hsuppB : (ν : Measure ℝ) (Set.Ioi B) = 0) (hx : B ≤ x) :
    (ν : Measure ℝ).real (Set.Iic x) = 1 := by
  have hioi := Measure.measureReal_Ioi_eq_one_sub_cdf (ν : Measure ℝ) x
  have hzero : (ν : Measure ℝ).real (Set.Ioi x) = 0 := by
    rw [measureReal_def, measure_mono_null (Set.Ioi_subset_Ioi hx) hsuppB, ENNReal.toReal_zero]
  rw [ProbabilityTheory.cdf_eq_real] at hioi; linarith

private lemma initial_cdf_bij_and_inv (ν₀ : ProbabilityMeasure ℝ) {A : ℝ} (hA : 0 < A)
    (hsupp0 : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) (hzero0 : (ν₀ : Measure ℝ) {0} = 0)
    (hsuppA : (ν₀ : Measure ℝ) (Set.Ioi A) = 0)
    (hcont0 : ContinuousOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A))
    (hmono0 : StrictMonoOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A)) :
    Set.BijOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A) (Set.Icc 0 1) ∧
      Set.BijOn (ν₀ : Measure ℝ).quantile (Set.Icc 0 1) (Set.Icc 0 A) ∧
      StrictMonoOn (ν₀ : Measure ℝ).quantile (Set.Icc 0 1) ∧
      Set.InvOn (ν₀ : Measure ℝ).quantile (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x))
        (Set.Icc 0 A) (Set.Icc 0 1) := by
  set Ψ₀ : ℝ → ℝ := fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)
  set q₀ : ℝ → ℝ := (ν₀ : Measure ℝ).quantile
  have hΨ0 : Ψ₀ 0 = 0 := measureReal_Iic_eq_zero_of_nonpos _ hsupp0 hzero0 le_rfl
  have hΨA : Ψ₀ A = 1 := measureReal_Iic_eq_one_of_ge ν₀ hsuppA le_rfl
  have hmaps : Set.MapsTo Ψ₀ (Set.Icc 0 A) (Set.Icc 0 1) := fun x hx ↦
    ⟨hΨ0 ▸ hmono0.monotoneOn (Set.left_mem_Icc.mpr hA.le) hx hx.1,
     hΨA ▸ hmono0.monotoneOn hx (Set.right_mem_Icc.mpr hA.le) hx.2⟩
  have hsurj : Set.SurjOn Ψ₀ (Set.Icc 0 A) (Set.Icc 0 1) := by
    have hivt := intermediate_value_Icc hA.le hcont0; rwa [hΨ0, hΨA] at hivt
  have hq0 : q₀ 0 = 0 := Measure.quantile_of_nonpos _ le_rfl
  have hqA : q₀ 1 = A := by
    have hcdfA : 1 ≤ cdf (ν₀ : Measure ℝ) A := by rw [ProbabilityTheory.cdf_eq_real]; exact hΨA.ge
    have hqA_le : q₀ 1 ≤ A := by
      dsimp [q₀]; rw [Measure.quantile_def]
      exact csInf_le (Measure.bddBelow_setOf_le_cdf _ zero_lt_one) hcdfA
    refine le_antisymm hqA_le ?_
    dsimp [q₀]; rw [Measure.quantile_def]; refine le_csInf ⟨A, hcdfA⟩ fun y hy ↦ ?_
    have hy1 : 1 ≤ cdf (ν₀ : Measure ℝ) y := hy
    by_contra! hyA
    rcases lt_or_ge y 0 with hy0 | hy0
    · rw [ProbabilityTheory.cdf_eq_real,
        measureReal_Iic_eq_zero_of_nonpos _ hsupp0 hzero0 hy0.le] at hy1; linarith
    · rw [ProbabilityTheory.cdf_eq_real] at hy1
      linarith [hmono0 ⟨hy0, hyA.le⟩ (Set.right_mem_Icc.mpr hA.le) hyA]
  have hright_inv : ∀ α ∈ Set.Icc (0 : ℝ) 1, q₀ α ∈ Set.Icc 0 A ∧ Ψ₀ (q₀ α) = α := by
    intro α hα
    rcases eq_or_lt_of_le hα.1 with rfl | hα0
    · exact ⟨hq0.symm ▸ Set.left_mem_Icc.mpr hA.le, by rw [hq0, hΨ0]⟩
    rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · exact ⟨hqA.symm ▸ Set.right_mem_Icc.mpr hA.le, by rw [hqA, hΨA]⟩
    have hq_nonneg : 0 ≤ q₀ α := quantile_nonneg_of_measure_Iio_zero ν₀ hsupp0 α
    have hq_leA : q₀ α ≤ A := by
      dsimp [q₀]; rw [Measure.quantile_le_iff _ hα0 hα1, ProbabilityTheory.cdf_eq_real]
      exact hα.2.trans hΨA.ge
    have hge : α ≤ Ψ₀ (q₀ α) := by
      dsimp [Ψ₀, q₀]; rw [← ProbabilityTheory.cdf_eq_real]; exact Measure.le_cdf_quantile _ hα1
    have hle : Ψ₀ (q₀ α) ≤ α := by
      by_contra! hgt
      have hivt := intermediate_value_Icc hq_nonneg (hcont0.mono (Set.Icc_subset_Icc_right hq_leA))
      rw [hΨ0] at hivt; obtain ⟨z, hz, hz_eq⟩ := hivt ⟨hα0.le, hgt.le⟩
      have hz_lt : z < q₀ α := by
        by_contra! hqz
        linarith [hmono0.monotoneOn ⟨hq_nonneg, hq_leA⟩ ⟨hz.1, hz.2.trans hq_leA⟩ hqz]
      have hle_z : q₀ α ≤ z := by
        dsimp [q₀]; rw [Measure.quantile_le_iff _ hα0 hα1, ProbabilityTheory.cdf_eq_real]
        exact hz_eq.ge
      linarith
    exact ⟨⟨hq_nonneg, hq_leA⟩, le_antisymm hle hge⟩
  have hleft_inv : ∀ x ∈ Set.Icc 0 A, q₀ (Ψ₀ x) = x := fun x hx ↦
    hmono0.injOn (hright_inv (Ψ₀ x) (hmaps hx)).1 hx (hright_inv (Ψ₀ x) (hmaps hx)).2
  have hmono_q : StrictMonoOn q₀ (Set.Icc 0 1) := fun α₁ hα₁ α₂ hα₂ hlt ↦ by
    by_contra! hge
    have hle_Ψ := hmono0.monotoneOn (hright_inv α₂ hα₂).1 (hright_inv α₁ hα₁).1 hge
    rw [(hright_inv α₁ hα₁).2, (hright_inv α₂ hα₂).2] at hle_Ψ; linarith
  exact ⟨⟨hmaps, hmono0.injOn, hsurj⟩,
    ⟨fun α hα ↦ (hright_inv α hα).1, hmono_q.injOn, fun x hx ↦ ⟨Ψ₀ x, hmaps hx, hleft_inv x hx⟩⟩,
    hmono_q, ⟨hleft_inv, fun α hα ↦ (hright_inv α hα).2⟩⟩

private lemma limitingRadialLaw_nullSingleton_of_strictMonoOn_quantile
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hmono : StrictMonoOn ν.quantile (Set.Ioo 0 1)) :
    NullSingletonClass ν := by
  refine ⟨fun x ↦ ?_⟩; by_contra! hpos
  set a : ℝ := ν.real (Set.Iio x); set b : ℝ := cdf ν x
  have hab : a < b := by
    rw [show b = ν.real (Set.Iic x) from ProbabilityTheory.cdf_eq_real ν x,
      show Set.Iic x = Set.Iio x ∪ {x} from Set.Iio_union_right.symm,
      measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl x))
        (measurableSet_singleton x)]
    have hpos_real : 0 < ν.real {x} := ENNReal.toReal_pos hpos (measure_ne_top ν {x})
    dsimp [a]; linarith
  have hq_eq : ∀ u ∈ Set.Ioo a b, ν.quantile u = x := fun u hu ↦ by
    have hu0 : 0 < u := lt_of_le_of_lt measureReal_nonneg hu.1
    have hu1 : u < 1 := lt_of_lt_of_le hu.2 (cdf_le_one ν x)
    refine le_antisymm ((Measure.quantile_le_iff ν hu0 hu1).mpr hu.2.le) ?_
    by_contra! hlt
    have hle_a : cdf ν (ν.quantile u) ≤ a := by
      rw [ProbabilityTheory.cdf_eq_real]; exact measureReal_mono fun z hz ↦ lt_of_le_of_lt hz hlt
    linarith [Measure.le_cdf_quantile ν hu1, hu.1]
  have ha0 : 0 ≤ a := measureReal_nonneg; have hb1 : b ≤ 1 := cdf_le_one ν x
  linarith [hq_eq ((2 * a + b) / 3) ⟨by linarith, by linarith⟩,
    hq_eq ((a + 2 * b) / 3) ⟨by linarith, by linarith⟩,
    hmono (a := (2 * a + b) / 3) (b := (a + 2 * b) / 3)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)]

private lemma limitingRadialLaw_nullSingleton_of_strictMonoOn (ν₀ : ProbabilityMeasure ℝ)
    (hsupp0 : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hmono_qt : StrictMonoOn
      (finiteQuantile (ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ)))
      (Set.Icc 0 (1 - t))) :
    NullSingletonClass (limitingRadialLaw ν₀ ht1 : Measure ℝ) := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  refine limitingRadialLaw_nullSingleton_of_strictMonoOn_quantile _ fun u₁ hu₁ u₂ hu₂ hlt ↦ ?_
  have hq : ∀ u : ℝ,
      finiteQuantile (ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ))
        (u * (1 - t)) = (limitingRadialLaw ν₀ ht1 : Measure ℝ).quantile u := fun u ↦ by
    rw [finiteQuantile_smul _ h1t_pos, mul_div_cancel_right₀ _ h1t_pos.ne',
      finiteQuantile_eq_quantile _ (limitingRadialLaw_measure_Iio_zero ν₀ hsupp0 ht0 ht1)]
  rw [← hq u₁, ← hq u₂]
  exact hmono_qt ⟨mul_nonneg hu₁.1.le h1t_pos.le, mul_le_of_le_one_left h1t_pos.le hu₁.2.le⟩
    ⟨mul_nonneg hu₂.1.le h1t_pos.le, mul_le_of_le_one_left h1t_pos.le hu₂.2.le⟩
    (mul_lt_mul_of_pos_right hlt h1t_pos)

private lemma limitingRadialLaw_measure_Ioi_mul_eq_zero (ν₀ : ProbabilityMeasure ℝ)
    {A t : ℝ} (hsupp0 : (ν₀ : Measure ℝ) (Set.Iio 0) = 0)
    (hsuppA : (ν₀ : Measure ℝ) (Set.Ioi A) = 0) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (limitingRadialLaw ν₀ ht1 : Measure ℝ) (Set.Ioi (A * (1 - t))) = 0 := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hcdfA : 1 ≤ cdf (ν₀ : Measure ℝ) A := by
    rw [ProbabilityTheory.cdf_eq_real]; exact (measureReal_Iic_eq_one_of_ge ν₀ hsuppA le_rfl).ge
  have hqA : (ν₀ : Measure ℝ).quantile 1 ≤ A := by
    rw [Measure.quantile_def]; exact csInf_le (Measure.bddBelow_setOf_le_cdf _ zero_lt_one) hcdfA
  rw [limitingRadialLaw_def, ProbabilityMeasure.toMeasure_map, unifInterval_toMeasure,
    Measure.map_apply (measurable_limitingRadialMap ν₀ t) measurableSet_Ioi]
  refine measure_mono_null (t := (Set.Ioc t 1)ᶜ) (fun v hv hv_mem ↦ ?_)
    (unifInterval_toMeasure ht1 ▸ unifInterval_compl_Ioc_eq_zero ht1)
  simp only [Set.mem_preimage, Set.mem_Ioi] at hv hv_mem
  have hv_pos : 0 < v := lt_of_le_of_lt ht0 hv_mem.1
  have hfac_le := sub_le_sub_left
    ((div_one t).symm.trans_le (div_le_div_of_nonneg_left ht0 hv_pos hv_mem.2)) 1
  have hq_le : (ν₀ : Measure ℝ).quantile v ≤ A := by
    rcases eq_or_lt_of_le hv_mem.2 with rfl | hv1
    · exact hqA
    · exact (Measure.quantile_le_iff _ hv_pos hv1).mpr (hv_mem.2.trans hcdfA)
  have hmul := mul_le_mul hfac_le hq_le (quantile_nonneg_of_measure_Iio_zero ν₀ hsupp0 v) h1t_pos.le
  linarith

private lemma limitingRadialLaw_measure_singleton_zero (ν₀ : ProbabilityMeasure ℝ)
    (hsupp0 : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) (hzero0 : (ν₀ : Measure ℝ) {0} = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (limitingRadialLaw ν₀ ht1 : Measure ℝ) {0} = 0 := by
  rw [limitingRadialLaw_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_limitingRadialMap ν₀ t) (measurableSet_singleton 0)]
  have h1_null : (unifInterval ht1 : Measure ℝ) {1} = 0 := by
    rw [unifInterval_toMeasure ht1, uniformMeasure_eq_smul, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton 1),
      measure_mono_null Set.inter_subset_left (measure_singleton 1), mul_zero]
  refine measure_mono_null (t := (Set.Ioc t 1)ᶜ ∪ {1}) (fun v hv ↦ ?_)
    (measure_union_null (unifInterval_compl_Ioc_eq_zero ht1) h1_null)
  by_cases hv_mem : v ∈ (Set.Ioc t 1)ᶜ ∪ {1}; · exact hv_mem
  exfalso
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, not_or, not_not] at hv_mem
  have hv_oo : v ∈ Set.Ioo t 1 := ⟨hv_mem.1.1, lt_of_le_of_ne hv_mem.1.2 hv_mem.2⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, mul_eq_zero] at hv
  rcases hv with hfac | hq0
  · linarith [(div_lt_one (lt_of_le_of_lt ht0 hv_oo.1)).mpr hv_oo.1]
  · set u : ℝ := (t + v) / 2
    have hu0 : 0 < u := by dsimp [u]; linarith [hv_oo.1]
    have hu1 : u < 1 := by dsimp [u]; linarith [hv_oo.1, hv_oo.2]
    have hqu : (ν₀ : Measure ℝ).quantile u ≤ 0 := hq0 ▸ Measure.monotoneOn_quantile _
      ⟨hu0, hu1⟩ ⟨lt_of_le_of_lt ht0 hv_oo.1, hv_oo.2⟩ (by dsimp [u]; linarith [hv_oo.1])
    rw [Measure.quantile_le_iff _ hu0 hu1, ProbabilityTheory.cdf_eq_real,
      measureReal_Iic_eq_zero_of_nonpos _ hsupp0 hzero0 le_rfl] at hqu
    linarith

private lemma scaledRadialCdf_endpoints (ν₀ : ProbabilityMeasure ℝ) {A : ℝ}
    (hsupp0 : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) (hzero0 : (ν₀ : Measure ℝ) {0} = 0)
    (hsuppA : (ν₀ : Measure ℝ) (Set.Ioi A) = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    scaledRadialCdf ν₀ ht1 0 = 0 ∧ scaledRadialCdf ν₀ ht1 (A * (1 - t)) = 1 - t := by
  refine ⟨?_, ?_⟩
  · simp only [scaledRadialCdf_apply]
    rw [measureReal_Iic_eq_zero_of_nonpos _ (limitingRadialLaw_measure_Iio_zero ν₀ hsupp0 ht0 ht1)
      (limitingRadialLaw_measure_singleton_zero ν₀ hsupp0 hzero0 ht0 ht1) le_rfl, mul_zero]
  · simp only [scaledRadialCdf_apply]
    rw [measureReal_Iic_eq_one_of_ge (limitingRadialLaw ν₀ ht1)
      (limitingRadialLaw_measure_Ioi_mul_eq_zero ν₀ hsupp0 hsuppA ht0 ht1) le_rfl, mul_one]

/-- **Part 3 of Theorem `\label{main}`** (`\eqref{Psi}`): if the initial distribution function
$\Psi_0(x) = \nu_0([0, x])$ is a continuous, strictly increasing bijection from $[0, A]$ onto
$[0, 1]$ for some $A > 0$, then for every $0 \le t < 1$ the scaled distribution function
$\Psi_t(x) = (1 - t)\nu_t([0, x])$ is a continuous, strictly increasing bijection from
$[0, A(1 - t)]$ onto $[0, 1 - t]$ with inverse $q_{(1-t)\nu_t}$, and
$$\frac{\Psi_t^{\langle -1 \rangle}(x)}{x} = \frac{\Psi_0^{\langle -1 \rangle}(x + t)}{x + t}$$
for all $0 < t < 1$ and $0 < x < 1 - t$. -/
theorem limitingRadialLaw_bijection_and_inverse_ratio (ν₀ : ProbabilityMeasure ℝ)
    {A : ℝ} (hA : 0 < A)
    (hsupp0 : (ν₀ : Measure ℝ) (Set.Iio 0) = 0)
    (hzero0 : (ν₀ : Measure ℝ) {0} = 0)
    (hsuppA : (ν₀ : Measure ℝ) (Set.Ioi A) = 0)
    (hcont0 : ContinuousOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A))
    (hmono0 : StrictMonoOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Set.BijOn (scaledRadialCdf ν₀ ht1) (Set.Icc 0 (A * (1 - t))) (Set.Icc 0 (1 - t)) ∧
      ContinuousOn (scaledRadialCdf ν₀ ht1) (Set.Icc 0 (A * (1 - t))) ∧
      StrictMonoOn (scaledRadialCdf ν₀ ht1) (Set.Icc 0 (A * (1 - t))) ∧
      Set.InvOn
        (finiteQuantile (ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ)))
        (scaledRadialCdf ν₀ ht1) (Set.Icc 0 (A * (1 - t))) (Set.Icc 0 (1 - t)) ∧
      (0 < t → ∀ {x : ℝ}, 0 < x → x < 1 - t →
        finiteQuantile (ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ)) x / x =
          (ν₀ : Measure ℝ).quantile (x + t) / (x + t)) := by
  obtain ⟨hbij0, hbij_q0, hmono_q0, hinv0⟩ :=
    initial_cdf_bij_and_inv ν₀ hA hsupp0 hzero0 hsuppA hcont0 hmono0
  set q₀ : ℝ → ℝ := (ν₀ : Measure ℝ).quantile
  set q_t : ℝ → ℝ :=
    finiteQuantile (ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ))
  set Ψ_t : ℝ → ℝ := scaledRadialCdf ν₀ ht1
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hq0_0 : q₀ 0 = 0 := Measure.quantile_of_nonpos _ le_rfl
  have hq0_1 : q₀ 1 = A := by
    rw [← measureReal_Iic_eq_one_of_ge ν₀ hsuppA le_rfl]
    exact hinv0.1 (Set.right_mem_Icc.mpr hA.le)
  have hqt_formula : ∀ α ∈ Set.Icc (0 : ℝ) (1 - t), q_t α = α * q₀ (α + t) / (α + t) :=
    fun α hα ↦ limitingRadialLaw_scaled_quantile_eq ν₀ hsupp0 ht0 ht1 hα
  have hqt_0 : q_t 0 = 0 := finiteQuantile_of_nonpos _ le_rfl
  have hqt_1t : q_t (1 - t) = A * (1 - t) := by
    rw [hqt_formula (1 - t) (Set.right_mem_Icc.mpr h1t_pos.le), sub_add_cancel, hq0_1]; ring
  have hmono_qt : StrictMonoOn q_t (Set.Icc 0 (1 - t)) := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · intro α₁ hα₁ α₂ hα₂ hlt; rw [hqt_formula α₁ hα₁, hqt_formula α₂ hα₂]
      rcases eq_or_lt_of_le hα₁.1 with rfl | hα₁_pos
      · simp only [zero_mul, zero_div, add_zero, mul_div_cancel_left₀ _ hlt.ne']
        rw [← hq0_0]; exact hmono_q0 (Set.left_mem_Icc.mpr zero_le_one) (by simpa using hα₂) hlt
      · simp only [add_zero, mul_div_cancel_left₀ _ hα₁_pos.ne',
          mul_div_cancel_left₀ _ (lt_trans hα₁_pos hlt).ne']
        exact hmono_q0 (by simpa using hα₁) (by simpa using hα₂) hlt
    · intro α₁ hα₁ α₂ hα₂ hlt; rw [hqt_formula α₁ hα₁, hqt_formula α₂ hα₂]
      have hα₂_pos : 0 < α₂ := lt_of_le_of_lt hα₁.1 hlt
      have hα₂t_pos : 0 < α₂ + t := by linarith
      have hq2_pos : 0 < q₀ (α₂ + t) := hq0_0 ▸
        hmono_q0 (Set.left_mem_Icc.mpr zero_le_one) ⟨hα₂t_pos.le, by linarith [hα₂.2]⟩ hα₂t_pos
      rcases eq_or_lt_of_le hα₁.1 with rfl | hα₁_pos
      · simp only [zero_mul, zero_div]; exact div_pos (mul_pos hα₂_pos hq2_pos) hα₂t_pos
      · have hα₁t_pos : 0 < α₁ + t := by linarith
        have hq1_pos : 0 < q₀ (α₁ + t) := hq0_0 ▸
          hmono_q0 (Set.left_mem_Icc.mpr zero_le_one) ⟨hα₁t_pos.le, by linarith [hα₁.2]⟩ hα₁t_pos
        have hq_lt := hmono_q0
          ⟨hα₁t_pos.le, by linarith [hα₁.2]⟩ ⟨hα₂t_pos.le, by linarith [hα₂.2]⟩ (by linarith)
        have hfac_lt : α₁ / (α₁ + t) < α₂ / (α₂ + t) := by
          rw [div_lt_div_iff₀ hα₁t_pos hα₂t_pos]; nlinarith
        rw [show α₁ * q₀ (α₁ + t) / (α₁ + t) = (α₁ / (α₁ + t)) * q₀ (α₁ + t) by ring,
          show α₂ * q₀ (α₂ + t) / (α₂ + t) = (α₂ / (α₂ + t)) * q₀ (α₂ + t) by ring]
        exact mul_lt_mul'' hfac_lt hq_lt (div_pos hα₁_pos hα₁t_pos).le hq1_pos.le
  have hcont_q0 : ContinuousOn q₀ (Set.Icc 0 1) := by
    let e : Set.Icc (0 : ℝ) A ≃ Set.Icc (0 : ℝ) 1 :=
      { toFun := fun x ↦ ⟨(ν₀ : Measure ℝ).real (Set.Iic x.1), hbij0.mapsTo x.2⟩
        invFun := fun α ↦ ⟨q₀ α.1, hbij_q0.mapsTo α.2⟩
        left_inv := fun x ↦ Subtype.ext (hinv0.1 x.2)
        right_inv := fun α ↦ Subtype.ext (hinv0.2 α.2) }
    let he_homeo : Set.Icc (0 : ℝ) A ≃ₜ Set.Icc (0 : ℝ) 1 :=
      @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _ e
        ((continuousOn_iff_continuous_domRestrict.mp hcont0).subtype_mk fun x ↦ hbij0.mapsTo x.2)
    rw [continuousOn_iff_continuous_domRestrict]
    have hsymm : (Set.Icc (0 : ℝ) 1).domRestrict q₀ = Subtype.val ∘ ⇑he_homeo.symm := by
      ext ⟨α, hα⟩
      have happ := congr_arg Subtype.val (he_homeo.apply_symm_apply ⟨α, hα⟩)
      exact (congr_arg q₀ happ.symm).trans (hinv0.1 (he_homeo.symm ⟨α, hα⟩).2)
    rw [hsymm]; exact continuous_subtype_val.comp he_homeo.symm.continuous
  have hcont_qt : ContinuousOn q_t (Set.Icc 0 (1 - t)) := by
    refine ContinuousOn.congr ?_ hqt_formula
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [sub_zero]; intro α hα
      rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
      · refine (hcont_q0 0 hα).congr_of_eventuallyEq ?_ (by simp [hq0_0])
        filter_upwards [self_mem_nhdsWithin] with y hy
        rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
        · simp [hq0_0]
        · simp [mul_div_cancel_left₀ _ hy_pos.ne']
      · refine (hcont_q0 α hα).congr_of_eventuallyEq ?_
          (by simp [mul_div_cancel_left₀ _ hα_pos.ne'])
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hα_pos)] with y hy
        simp [mul_div_cancel_left₀ _ hy.ne']
    · exact (continuousOn_id.mul (hcont_q0.comp (continuousOn_id.add continuousOn_const)
        fun α hα ↦ by dsimp; exact ⟨by linarith [hα.1], by linarith [hα.2]⟩)).div
        (continuousOn_id.add continuousOn_const) (fun α hα ↦ by dsimp; linarith [hα.1])
  have hbij_qt : Set.BijOn q_t (Set.Icc 0 (1 - t)) (Set.Icc 0 (A * (1 - t))) := by
    have hivt := intermediate_value_Icc h1t_pos.le hcont_qt; rw [hqt_0, hqt_1t] at hivt
    exact ⟨fun α hα ↦ ⟨hqt_0 ▸ hmono_qt.monotoneOn (Set.left_mem_Icc.mpr h1t_pos.le) hα hα.1,
      hqt_1t ▸ hmono_qt.monotoneOn hα (Set.right_mem_Icc.mpr h1t_pos.le) hα.2⟩,
      hmono_qt.injOn, hivt⟩
  have hsupp_nt := limitingRadialLaw_measure_Iio_zero ν₀ hsupp0 ht0 ht1
  have : NullSingletonClass (limitingRadialLaw ν₀ ht1 : Measure ℝ) :=
    limitingRadialLaw_nullSingleton_of_strictMonoOn ν₀ hsupp0 ht0 ht1 hmono_qt
  have hcont_cdf_nt : Continuous (cdf (limitingRadialLaw ν₀ ht1 : Measure ℝ)) :=
    Measure.continuous_cdf_of_noAtoms _
  have hcont_Ψt : Continuous Ψ_t := by
    have heq : Ψ_t = fun x ↦ (1 - t) * cdf (limitingRadialLaw ν₀ ht1 : Measure ℝ) x := by
      ext x; simp [Ψ_t, ProbabilityTheory.cdf_eq_real]
    rw [heq]; exact continuous_const.mul hcont_cdf_nt
  have hright_inv_t : ∀ α ∈ Set.Icc (0 : ℝ) (1 - t), Ψ_t (q_t α) = α := by
    obtain ⟨hΨ0, hΨA⟩ := scaledRadialCdf_endpoints ν₀ hsupp0 hzero0 hsuppA ht0 ht1
    intro α hα
    rcases eq_or_lt_of_le hα.1 with rfl | hα0
    · rw [hqt_0]; simpa [Ψ_t] using hΨ0
    rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · rw [hqt_1t]; simpa [Ψ_t] using hΨA
    · have hqt_eq : q_t α = (limitingRadialLaw ν₀ ht1 : Measure ℝ).quantile (α / (1 - t)) := by
        dsimp [q_t]; rw [finiteQuantile_smul _ h1t_pos, finiteQuantile_eq_quantile _ hsupp_nt]
      simp only [Ψ_t, scaledRadialCdf_apply, ← ProbabilityTheory.cdf_eq_real, hqt_eq,
        Measure.cdf_quantile _ hcont_cdf_nt (div_pos hα0 h1t_pos) ((div_lt_one h1t_pos).mpr hα1)]
      exact mul_div_cancel₀ α h1t_pos.ne'
  have hleft_inv_t : ∀ x ∈ Set.Icc 0 (A * (1 - t)), q_t (Ψ_t x) = x := fun x hx ↦ by
    obtain ⟨α, hα, rfl⟩ := hbij_qt.surjOn hx; rw [hright_inv_t α hα]
  have hmaps_Ψt : Set.MapsTo Ψ_t (Set.Icc 0 (A * (1 - t))) (Set.Icc 0 (1 - t)) := fun x hx ↦ by
    obtain ⟨α, hα, rfl⟩ := hbij_qt.surjOn hx; rwa [hright_inv_t α hα]
  have hmono_Ψt : StrictMonoOn Ψ_t (Set.Icc 0 (A * (1 - t))) := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    by_contra! hge
    have hle_q := hmono_qt.monotoneOn (hmaps_Ψt hx₂) (hmaps_Ψt hx₁) hge
    rw [hleft_inv_t x₁ hx₁, hleft_inv_t x₂ hx₂] at hle_q; linarith
  refine ⟨⟨hmaps_Ψt, hmono_Ψt.injOn, fun α hα ↦ ⟨q_t α, hbij_qt.mapsTo hα, hright_inv_t α hα⟩⟩,
    hcont_Ψt.continuousOn, hmono_Ψt, ⟨hleft_inv_t, hright_inv_t⟩, ?_⟩
  intro _ x hx0 hx1; rw [hqt_formula x ⟨hx0.le, hx1.le⟩]; field_simp [hx0.ne']

end BijectionAndInverseRatio

/-! ### Parts 4 and 5: $C^1$ regularity and evolution PDEs for $\Psi_t$ and $\psi$ -/

section RegularityAndPDEs

private lemma tendsto_prod_left {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (a : α) (b : β) : Tendsto (fun s : α ↦ (s, b)) (𝓝 a) (𝓝 (a, b)) :=
  (nhds_prod_eq (x := a) (y := b)).symm ▸ tendsto_id.prodMk tendsto_const_nhds

private lemma tendsto_prod_right {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (a : α) (b : β) : Tendsto (fun y : β ↦ (a, y)) (𝓝 b) (𝓝 (a, b)) :=
  (nhds_prod_eq (x := a) (y := b)).symm ▸ tendsto_const_nhds.prodMk tendsto_id

private lemma strictMonoOn_scaledQuantile (ν₀ : ProbabilityMeasure ℝ) {A t : ℝ} (hA : 0 < A)
    (hsupp0 : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) (hzero0 : (ν₀ : Measure ℝ) {0} = 0)
    (hsuppA : (ν₀ : Measure ℝ) (Set.Ioi A) = 0)
    (hcont0 : ContinuousOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A))
    (hmono0 : StrictMonoOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A))
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    StrictMonoOn
      (finiteQuantile (ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ)))
      (Set.Icc 0 (1 - t)) := by
  obtain ⟨hbij_Ψt, _, hmono_Ψt, hinv_t, _⟩ :=
    limitingRadialLaw_bijection_and_inverse_ratio ν₀ hA hsupp0 hzero0 hsuppA hcont0 hmono0 ht0 ht1
  intro α₁ hα₁ α₂ hα₂ hlt; by_contra! hge
  obtain ⟨y₁, hy₁, hy₁_eq⟩ := hbij_Ψt.surjOn hα₁; obtain ⟨y₂, hy₂, hy₂_eq⟩ := hbij_Ψt.surjOn hα₂
  have hle_Ψ := hmono_Ψt.monotoneOn hy₂ hy₁
    ((hy₁_eq ▸ hinv_t.1 hy₁) ▸ (hy₂_eq ▸ hinv_t.1 hy₂) ▸ hge)
  rw [hy₁_eq, hy₂_eq] at hle_Ψ; linarith

private lemma contDiffOn_pdeDomain_of_local {A : ℝ} (F : ∀ {s : ℝ}, s < 1 → ℝ → ℝ)
    (hloc : ∀ p₀ ∈ pdeDomain A, ∃ g : ℝ × ℝ → ℝ, ContDiffAt ℝ 1 g p₀ ∧
      ∀ᶠ p in 𝓝 p₀, p ∈ pdeDomain A → ∀ (hs : p.1 < 1), F hs p.2 = g p) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ if h : p.1 < 1 then F h p.2 else 0) (pdeDomain A) := by
  intro p₀ hp₀; obtain ⟨g, hg_cd, hag⟩ := hloc p₀ hp₀
  refine hg_cd.contDiffWithinAt.congr_of_eventuallyEq ?_
    (by simp only [hp₀.1.2, ↓reduceDIte]; exact hag.self_of_nhds hp₀ hp₀.1.2)
  rw [eventuallyEq_nhdsWithin_iff]; filter_upwards [hag] with p hp hp_dom
  simp only [hp_dom.1.2, ↓reduceDIte]; exact hp hp_dom hp_dom.1.2

private lemma hasDerivAt_ratio_quantile {g h q₀ : ℝ → ℝ} {z₀ g' h' α₀ t q₀' : ℝ}
    (hg : HasDerivAt g g' z₀) (hh : HasDerivAt h h' z₀) (hg0 : g z₀ = α₀) (hh0 : h z₀ = t)
    (hw_ne : α₀ + t ≠ 0) (hq : HasDerivAt q₀ q₀' (α₀ + t)) :
    HasDerivAt (fun z ↦ (g z / (g z + h z)) * q₀ (g z + h z))
      (((g' * (α₀ + t) - α₀ * (g' + h')) / (α₀ + t) ^ 2) * q₀ (α₀ + t) +
        (α₀ / (α₀ + t)) * (q₀' * (g' + h'))) z₀ := by
  have hsum : HasDerivAt (fun z ↦ g z + h z) (g' + h') z₀ := hg.add hh
  have hw' : g z₀ + h z₀ ≠ 0 := by rw [hg0, hh0]; exact hw_ne
  have hq' : HasDerivAt q₀ q₀' (g z₀ + h z₀) := by convert hq using 1; rw [hg0, hh0]
  convert (hg.div hsum hw').mul (hq'.comp z₀ hsum) using 1
  · ext z; simp [Pi.div_apply, Pi.mul_apply]
  · simp [Pi.div_apply, hg0, hh0]

private lemma derivWithin_Ici_of_agree_pdeDomain {A t x : ℝ}
    (F : ∀ {s : ℝ}, s < 1 → ℝ → ℝ) (G : ℝ × ℝ → ℝ) {g' : ℝ}
    (hp : (t, x) ∈ pdeDomain A) (ht1 : t < 1) (hg : HasDerivAt (fun s ↦ G (s, x)) g' t)
    (hag : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x), p ∈ pdeDomain A → ∀ (hs : p.1 < 1), F hs p.2 = G p) :
    derivWithin (fun s ↦ if hs : s < 1 then F hs x else 0) (Set.Ici 0) t = g' := by
  have hev_within :
      (fun s ↦ if hs : s < 1 then F hs x else 0) =ᶠ[𝓝[Set.Ici 0] t] fun s ↦ G (s, x) := by
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [(tendsto_prod_left t x).eventually hag,
      ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).tendsto
        (Ioi_mem_nhds hp.2.2)), Iio_mem_nhds ht1] with s hs_ag hxb hs1 hs0
    have hs1' : s < 1 := hs1; simp [hs1', hs_ag ⟨⟨hs0, hs1⟩, ⟨hp.2.1, hxb⟩⟩ hs1]
  exact (hg.hasDerivWithinAt.congr_of_eventuallyEq hev_within
    (by simp [ht1, hag.self_of_nhds hp ht1])).derivWithin (uniqueDiffOn_Ici 0 t hp.1.1)

private lemma withDensity_apply_eq_zero_of_disjoint {S T : Set ℝ} (hS : MeasurableSet S)
    (f : ℝ → ℝ≥0∞) (hdisj : Disjoint S T) : ((volume.restrict T).withDensity f) S = 0 := by
  rw [withDensity_apply _ hS, Measure.restrict_restrict hS, hdisj.inter_eq,
    Measure.restrict_empty, lintegral_zero_measure]

private lemma Iic_inter_Ioc_eq {z B : ℝ} (hz : z ≤ B) : Set.Iic z ∩ Set.Ioc 0 B = Set.Ioc 0 z := by
  ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
  exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hz⟩⟩

private lemma withDensity_Iic_eq_ofReal_integral {f : ℝ → ℝ} {B z : ℝ} (hz : z ≤ B)
    (hint : IntegrableOn f (Set.Ioc 0 B)) (hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 B)] f) :
    ((volume.restrict (Set.Ioc 0 B)).withDensity (fun x ↦ ENNReal.ofReal (f x))) (Set.Iic z) =
      ENNReal.ofReal (∫ u in Set.Ioc 0 z, f u) := by
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioc_eq hz, ← ofReal_integral_eq_lintegral_ofReal
      (hint.mono_set (Set.Ioc_subset_Ioc_right hz))
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hz) hnonneg)]

private lemma density_measure_properties (ν₀ : ProbabilityMeasure ℝ) {A : ℝ} (hA : 0 < A)
    (ψ₀ : ℝ → ℝ) (hψ₀_cont : ContinuousOn ψ₀ (Set.Ioo 0 A))
    (hψ₀_pos : ∀ x ∈ Set.Ioo 0 A, 0 < ψ₀ x) (hψ₀_int : ∫ x in Set.Ioc 0 A, ψ₀ x = 1)
    (hν₀ : (ν₀ : Measure ℝ) =
      (volume.restrict (Set.Ioc 0 A)).withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x))) :
    (ν₀ : Measure ℝ) (Set.Iio 0) = 0 ∧ (ν₀ : Measure ℝ) {0} = 0 ∧
      (ν₀ : Measure ℝ) (Set.Ioi A) = 0 ∧
      ContinuousOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A) ∧
      StrictMonoOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A) ∧
      ∀ x ∈ Set.Ioo 0 A, HasDerivAt (fun y ↦ (ν₀ : Measure ℝ).real (Set.Iic y)) (ψ₀ x) x := by
  have hint0 : IntegrableOn ψ₀ (Set.Ioc 0 A) := by
    by_contra hnot; rw [integral_undef hnot] at hψ₀_int; norm_num at hψ₀_int
  have hint0_iv : IntervalIntegrable ψ₀ volume 0 A :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hA.le).mpr hint0
  have hnonneg0 : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 A)] ψ₀ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ (hψ₀_pos u hu).le
  have hΨ0_eq : ∀ x ∈ Set.Icc 0 A,
      (ν₀ : Measure ℝ).real (Set.Iic x) = ∫ u in (0 : ℝ)..x, ψ₀ u := fun x hx ↦ by
    rw [Measure.real_def, hν₀, withDensity_Iic_eq_ofReal_integral hx.2 hint0 hnonneg0,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae
        (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hx.2) hnonneg0)),
      intervalIntegral.integral_of_le hx.1]
  have hcont0 : ContinuousOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A) := by
    refine ContinuousOn.congr ?_ hΨ0_eq
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      hint0_iv (Set.left_mem_uIcc (a := (0 : ℝ)) (b := A))
    rwa [Set.uIcc_of_le hA.le] at hprim
  have hderiv0 : ∀ x ∈ Set.Ioo 0 A,
      HasDerivAt (fun y ↦ (ν₀ : Measure ℝ).real (Set.Iic y)) (ψ₀ x) x := fun x hx ↦ by
    have hint_x : IntervalIntegrable ψ₀ volume 0 x := hint0_iv.mono_set (by
      rw [Set.uIcc_of_le hx.1.le, Set.uIcc_of_le hA.le]; exact Set.Icc_subset_Icc_right hx.2.le)
    exact (intervalIntegral.integral_hasDerivAt_right hint_x
      (hψ₀_cont.stronglyMeasurableAtFilter isOpen_Ioo (x := x) hx)
      (hψ₀_cont.continuousAt (isOpen_Ioo.mem_nhds (x := x) hx))).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds (x := x) hx] with y hy
          exact hΨ0_eq y ⟨hy.1.le, hy.2.le⟩)
  refine ⟨hν₀ ▸ withDensity_apply_eq_zero_of_disjoint measurableSet_Iio _
      (Set.disjoint_left.mpr fun _ (h1 : _ < 0) h2 ↦ by linarith [h2.1]),
    hν₀ ▸ withDensity_apply_eq_zero_of_disjoint (measurableSet_singleton 0) _
      (Set.disjoint_singleton_left.mpr (by simp)),
    hν₀ ▸ withDensity_apply_eq_zero_of_disjoint measurableSet_Ioi _
      (Set.disjoint_left.mpr fun _ (h1 : A < _) h2 ↦ by linarith [h2.2]),
    hcont0, strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 A) hcont0
      (by rw [interior_Icc]; exact fun x hx ↦ (hderiv0 x hx).hasDerivWithinAt)
      (by rw [interior_Icc]; exact hψ₀_pos), hderiv0⟩

private lemma initial_cdf_contDiffAt_succ (ν₀ : ProbabilityMeasure ℝ) {A : ℝ} (ψ₀ : ℝ → ℝ)
    (hderiv0 : ∀ x ∈ Set.Ioo 0 A,
      HasDerivAt (fun y ↦ (ν₀ : Measure ℝ).real (Set.Iic y)) (ψ₀ x) x)
    {n : ℕ} (hψ₀_cd : ContDiffOn ℝ n ψ₀ (Set.Ioo 0 A)) {x : ℝ} (hx : x ∈ Set.Ioo 0 A) :
    ContDiffAt ℝ (n + 1 : ℕ) (fun y ↦ (ν₀ : Measure ℝ).real (Set.Iic y)) x := by
  rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
  exact ⟨fun y ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ) (ψ₀ y),
    ⟨Set.Ioo 0 A, isOpen_Ioo.mem_nhds hx, fun y hy ↦ (hderiv0 y hy).hasFDerivAt⟩,
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff (n := n)).contDiffAt.comp x
      ((hψ₀_cd x hx).contDiffAt (isOpen_Ioo.mem_nhds hx))⟩

private lemma quantile_inverse_deriv_and_contDiff (ν₀ : ProbabilityMeasure ℝ) {A : ℝ} (hA : 0 < A)
    (ψ₀ : ℝ → ℝ) (hψ₀_pos : ∀ x ∈ Set.Ioo 0 A, 0 < ψ₀ x)
    (hsupp0 : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) (hzero0 : (ν₀ : Measure ℝ) {0} = 0)
    (hsuppA : (ν₀ : Measure ℝ) (Set.Ioi A) = 0)
    (hcont0 : ContinuousOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A))
    (hmono0 : StrictMonoOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A))
    (hderiv0 : ∀ x ∈ Set.Ioo 0 A,
      HasDerivAt (fun y ↦ (ν₀ : Measure ℝ).real (Set.Iic y)) (ψ₀ x) x)
    {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hΨ0_cd : ∀ x ∈ Set.Ioo 0 A,
      ContDiffAt ℝ n (fun y ↦ (ν₀ : Measure ℝ).real (Set.Iic y)) x) :
    ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      (ν₀ : Measure ℝ).quantile α ∈ Set.Ioo 0 A ∧
        HasDerivAt (ν₀ : Measure ℝ).quantile (ψ₀ ((ν₀ : Measure ℝ).quantile α))⁻¹ α ∧
        ContDiffAt ℝ n (ν₀ : Measure ℝ).quantile α := by
  obtain ⟨_, _, hmono_q0, hinv0⟩ := initial_cdf_bij_and_inv ν₀ hA hsupp0 hzero0 hsuppA hcont0 hmono0
  set Ψ₀ : ℝ → ℝ := fun y ↦ (ν₀ : Measure ℝ).real (Set.Iic y)
  set q₀ : ℝ → ℝ := (ν₀ : Measure ℝ).quantile
  have hq0_0 : q₀ 0 = 0 := Measure.quantile_of_nonpos _ le_rfl
  have hq0_1 : q₀ 1 = A := by
    rw [← measureReal_Iic_eq_one_of_ge ν₀ hsuppA le_rfl]
    exact hinv0.1 (Set.right_mem_Icc.mpr hA.le)
  intro α hα
  have hq_mem : q₀ α ∈ Set.Ioo 0 A :=
    ⟨hq0_0 ▸ hmono_q0 (Set.left_mem_Icc.mpr zero_le_one) ⟨hα.1.le, hα.2.le⟩ hα.1,
     hq0_1 ▸ hmono_q0 ⟨hα.1.le, hα.2.le⟩ (Set.right_mem_Icc.mpr zero_le_one) hα.2⟩
  have hΨ_q : Ψ₀ (q₀ α) = α := hinv0.2 ⟨hα.1.le, hα.2.le⟩
  have hψ_ne : ψ₀ (q₀ α) ≠ 0 := (hψ₀_pos (q₀ α) hq_mem).ne'
  have hf' := (hderiv0 (q₀ α) hq_mem).hasFDerivAt_equiv hψ_ne
  set g : ℝ → ℝ := (hΨ0_cd (q₀ α) hq_mem).localInverse hf' hn
  have hsimp := (hΨ0_cd (q₀ α) hq_mem).hasStrictFDerivAt hf' hn
  have hg_cd : ContDiffAt ℝ n g α := hΨ_q ▸ (hΨ0_cd (q₀ α) hq_mem).to_localInverse hf' hn
  have hΨ_g : ∀ᶠ β in 𝓝 α, Ψ₀ (g β) = β := by
    have hri := hsimp.eventually_right_inverse; rwa [hΨ_q] at hri
  have hg_eq_q : g =ᶠ[𝓝 α] q₀ := by
    have hg_α : g α = q₀ α := by
      have h1 := (hΨ0_cd (q₀ α) hq_mem).localInverse_apply_image hf' hn; rwa [hΨ_q] at h1
    filter_upwards [hg_cd.continuousAt.tendsto (isOpen_Ioo.mem_nhds (hg_α.symm ▸ hq_mem)),
      hΨ_g] with β hβ h2
    exact ((congr_arg q₀ h2.symm).trans (hinv0.1 ⟨hβ.1.le, hβ.2.le⟩)).symm
  have hq_cd : ContDiffAt ℝ n q₀ α := hg_cd.congr_of_eventuallyEq hg_eq_q.symm
  refine ⟨hq_mem, HasDerivAt.of_local_left_inverse hq_cd.continuousAt (hderiv0 (q₀ α) hq_mem)
    hψ_ne ?_, hq_cd⟩
  filter_upwards [Ioo_mem_nhds hα.1 hα.2] with β hβ; exact hinv0.2 ⟨hβ.1.le, hβ.2.le⟩

private lemma fixed_time_scaled_cdf_density_properties (ν₀ : ProbabilityMeasure ℝ)
    {A : ℝ} (hA : 0 < A) (ψ₀ : ℝ → ℝ) (hψ₀_pos : ∀ x ∈ Set.Ioo 0 A, 0 < ψ₀ x)
    (hsupp0 : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) (hzero0 : (ν₀ : Measure ℝ) {0} = 0)
    (hsuppA : (ν₀ : Measure ℝ) (Set.Ioi A) = 0)
    (hcont0 : ContinuousOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A))
    (hmono0 : StrictMonoOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A))
    (hq0_prop : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      (ν₀ : Measure ℝ).quantile α ∈ Set.Ioo 0 A ∧
        HasDerivAt (ν₀ : Measure ℝ).quantile (ψ₀ ((ν₀ : Measure ℝ).quantile α))⁻¹ α)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ))
        (Set.Icc 0 (A * (1 - t)))ᶜ = 0 ∧
      Continuous (scaledRadialCdf ν₀ ht1) ∧
      (∀ x ∈ Set.Ioo 0 (A * (1 - t)),
        HasDerivAt (scaledRadialCdf ν₀ ht1) (scaledRadialDensity ν₀ ht1 x) x ∧
          0 < scaledRadialDensity ν₀ ht1 x) ∧
      (volume.restrict (Set.Ioc 0 (A * (1 - t)))).withDensity
          (fun x ↦ ENNReal.ofReal (scaledRadialDensity ν₀ ht1 x)) =
        ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ) := by
  obtain ⟨_, hcont_Ψt, hmono_Ψt, hinv_t, _⟩ :=
    limitingRadialLaw_bijection_and_inverse_ratio ν₀ hA hsupp0 hzero0 hsuppA hcont0 hmono0 ht0 ht1
  have : NullSingletonClass (limitingRadialLaw ν₀ ht1 : Measure ℝ) :=
    limitingRadialLaw_nullSingleton_of_strictMonoOn ν₀ hsupp0 ht0 ht1
      (strictMonoOn_scaledQuantile ν₀ hA hsupp0 hzero0 hsuppA hcont0 hmono0 ht0 ht1)
  set Ψ_t : ℝ → ℝ := scaledRadialCdf ν₀ ht1
  set q₀ : ℝ → ℝ := (ν₀ : Measure ℝ).quantile
  set q_t : ℝ → ℝ :=
    finiteQuantile (ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ))
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hA1t_pos : 0 < A * (1 - t) := mul_pos hA h1t_pos
  have hsupp_nt0 := limitingRadialLaw_measure_Iio_zero ν₀ hsupp0 ht0 ht1
  have hsupp_ntA := limitingRadialLaw_measure_Ioi_mul_eq_zero ν₀ hsupp0 hsuppA ht0 ht1
  have hsupp_cc :
      (ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ))
        (Set.Icc 0 (A * (1 - t)))ᶜ = 0 := by
    have hcompl : (Set.Icc 0 (A * (1 - t)))ᶜ = Set.Iio 0 ∪ Set.Ioi (A * (1 - t)) := by
      ext z; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        not_and_or, not_le]
    rw [hcompl, smul_apply, smul_eq_mul, measure_union_null hsupp_nt0 hsupp_ntA, mul_zero]
  have hcont_Ψt_all : Continuous Ψ_t := by
    have heq : Ψ_t = fun x ↦ (1 - t) * cdf (limitingRadialLaw ν₀ ht1 : Measure ℝ) x := by
      ext x; simp [Ψ_t, ProbabilityTheory.cdf_eq_real]
    rw [heq]; exact continuous_const.mul (Measure.continuous_cdf_of_noAtoms _)
  obtain ⟨hΨ0, hΨA⟩ := scaledRadialCdf_endpoints ν₀ hsupp0 hzero0 hsuppA ht0 ht1
  have hΨ0' : Ψ_t 0 = 0 := hΨ0; have hΨA' : Ψ_t (A * (1 - t)) = 1 - t := hΨA
  have hderiv_Ψt : ∀ x ∈ Set.Ioo 0 (A * (1 - t)),
      HasDerivAt Ψ_t (scaledRadialDensity ν₀ ht1 x) x ∧ 0 < scaledRadialDensity ν₀ ht1 x := by
    intro x hx; set α : ℝ := Ψ_t x
    have hα_mem : α ∈ Set.Ioo 0 (1 - t) :=
      ⟨hΨ0' ▸ hmono_Ψt (Set.left_mem_Icc.mpr hA1t_pos.le) ⟨hx.1.le, hx.2.le⟩ hx.1,
       hΨA' ▸ hmono_Ψt ⟨hx.1.le, hx.2.le⟩ (Set.right_mem_Icc.mpr hA1t_pos.le) hx.2⟩
    have hαt_mem : α + t ∈ Set.Ioo 0 1 := ⟨by linarith [hα_mem.1], by linarith [hα_mem.2]⟩
    obtain ⟨hq0_mem, hq0_deriv⟩ := hq0_prop (α + t) hαt_mem
    set q_t' : ℝ := ((1 * (α + t) - α * (1 + 0)) / (α + t) ^ 2) * q₀ (α + t) +
      (α / (α + t)) * ((ψ₀ (q₀ (α + t)))⁻¹ * (1 + 0))
    have hqt_deriv : HasDerivAt q_t q_t' α :=
      (hasDerivAt_ratio_quantile (hasDerivAt_id α) (hasDerivAt_const α t) rfl rfl
        hαt_mem.1.ne' hq0_deriv).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hα_mem.1 hα_mem.2] with β hβ; dsimp [q_t]
          rw [limitingRadialLaw_scaled_quantile_eq ν₀ hsupp0 ht0 ht1 ⟨hβ.1.le, hβ.2.le⟩]; ring)
    have hqt'_pos : 0 < q_t' := by
      have h1 : 0 ≤ (1 * (α + t) - α * (1 + 0)) / (α + t) ^ 2 := by
        rw [show 1 * (α + t) - α * (1 + 0) = t by ring]; exact div_nonneg ht0 (sq_nonneg _)
      have h2 := mul_pos (div_pos hα_mem.1 hαt_mem.1)
        (mul_pos (inv_pos.mpr (hψ₀_pos (q₀ (α + t)) hq0_mem)) zero_lt_one)
      dsimp [q_t']; linarith [mul_nonneg h1 hq0_mem.1.le]
    have hΨ_deriv : HasDerivAt Ψ_t q_t'⁻¹ x :=
      HasDerivAt.of_local_left_inverse hcont_Ψt_all.continuousAt hqt_deriv hqt'_pos.ne' (by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hinv_t.1 ⟨hy.1.le, hy.2.le⟩)
    rw [show scaledRadialDensity ν₀ ht1 x = q_t'⁻¹ by
      rw [scaledRadialDensity_apply, hΨ_deriv.deriv]]
    exact ⟨hΨ_deriv, inv_pos.mpr hqt'_pos⟩
  have hdens_measure :
      (volume.restrict (Set.Ioc 0 (A * (1 - t)))).withDensity
          (fun x ↦ ENNReal.ofReal (scaledRadialDensity ν₀ ht1 x)) =
        ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ) := by
    have hint_dens : IntegrableOn (scaledRadialDensity ν₀ ht1) (Set.Ioc 0 (A * (1 - t))) :=
      intervalIntegral.integrableOn_deriv_of_nonneg hcont_Ψt
        (fun x hx ↦ (hderiv_Ψt x hx).1) (fun x hx ↦ (hderiv_Ψt x hx).2.le)
    have hnonneg_dens :
        0 ≤ᵐ[volume.restrict (Set.Ioc 0 (A * (1 - t)))] scaledRadialDensity ν₀ ht1 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ (hderiv_Ψt x hx).2.le
    have hfin_L : IsFiniteMeasure ((volume.restrict (Set.Ioc 0 (A * (1 - t)))).withDensity
        (fun x ↦ ENNReal.ofReal (scaledRadialDensity ν₀ ht1 x))) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint_dens hnonneg_dens]; exact ENNReal.ofReal_lt_top⟩
    refine Measure.ext_of_Iic _ _ fun y ↦ ?_
    have hIic_eval : ∀ z ∈ Set.Icc 0 (A * (1 - t)),
        ((volume.restrict (Set.Ioc 0 (A * (1 - t)))).withDensity
            (fun x ↦ ENNReal.ofReal (scaledRadialDensity ν₀ ht1 x))) (Set.Iic z) =
          ENNReal.ofReal (Ψ_t z) := fun z hz ↦ by
      rw [withDensity_Iic_eq_ofReal_integral hz.2 hint_dens hnonneg_dens,
        ← intervalIntegral.integral_of_le hz.1,
        TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hz.1
          (hcont_Ψt.mono (Set.Icc_subset_Icc_right hz.2))
          (fun u hu ↦ (hderiv_Ψt u ⟨hu.1, hu.2.trans_le hz.2⟩).1)
          (fun u hu ↦ (hderiv_Ψt u ⟨hu.1, hu.2.trans_le hz.2⟩).2.le), hΨ0', sub_zero]
    rcases le_or_gt y 0 with hy0 | hy0
    · have hL0 : ((volume.restrict (Set.Ioc 0 (A * (1 - t)))).withDensity
          (fun x ↦ ENNReal.ofReal (scaledRadialDensity ν₀ ht1 x))) (Set.Iic 0) = 0 := by
        rw [hIic_eval 0 (Set.left_mem_Icc.mpr hA1t_pos.le), hΨ0', ENNReal.ofReal_zero]
      have hR0 : (limitingRadialLaw ν₀ ht1 : Measure ℝ) (Set.Iic 0) = 0 := by
        have h0 := measureReal_Iic_eq_zero_of_nonpos _ hsupp_nt0
          (limitingRadialLaw_measure_singleton_zero ν₀ hsupp0 hzero0 ht0 ht1) le_rfl
        rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at h0
        exact h0.resolve_right (measure_ne_top _ _)
      rw [measure_mono_null (Set.Iic_subset_Iic.mpr hy0) hL0, smul_apply, smul_eq_mul,
        measure_mono_null (Set.Iic_subset_Iic.mpr hy0) hR0, mul_zero]
    · rcases le_or_gt y (A * (1 - t)) with hyA | hyA
      · rw [hIic_eval y ⟨hy0.le, hyA⟩, smul_apply, smul_eq_mul]
        dsimp [Ψ_t]; rw [scaledRadialCdf_apply, ENNReal.ofReal_mul h1t_pos.le, Measure.real_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      · have hIic_eq_L : ((volume.restrict (Set.Ioc 0 (A * (1 - t)))).withDensity
            (fun x ↦ ENNReal.ofReal (scaledRadialDensity ν₀ ht1 x))) (Set.Iic y) =
            ENNReal.ofReal (1 - t) := by
          rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
            Set.inter_eq_right.mpr
              (Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr hyA.le)),
            ← Set.inter_eq_right.mpr
              (Set.Ioc_subset_Iic_self (a := (0 : ℝ)) (b := A * (1 - t))),
            ← Measure.restrict_restrict measurableSet_Iic, ← withDensity_apply _ measurableSet_Iic,
            hIic_eval (A * (1 - t)) (Set.right_mem_Icc.mpr hA1t_pos.le), hΨA']
        rw [hIic_eq_L, smul_apply, smul_eq_mul]
        have hr := measureReal_Iic_eq_one_of_ge (limitingRadialLaw ν₀ ht1) hsupp_ntA hyA.le
        rw [Measure.real_def, ENNReal.toReal_eq_one_iff] at hr; rw [hr, mul_one]
  exact ⟨hsupp_cc, hcont_Ψt_all, hderiv_Ψt, hdens_measure⟩

private lemma contDiffAt_implicitFunctionOfProdDomain
    {f : (ℝ × ℝ) × ℝ → ℝ} {f'u : (ℝ × ℝ) × ℝ →L[ℝ] ℝ} {u : (ℝ × ℝ) × ℝ}
    (dfu : HasStrictFDerivAt f f'u u) (if₂u : (f'u ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible)
    {n : WithTop ℕ∞} (hn : n ≠ 0) (hf : ContDiffAt ℝ n f u) :
    ContDiffAt ℝ n (dfu.implicitFunctionOfProdDomain if₂u) u.1 := by
  let φ := dfu.implicitFunctionDataOfProdDomain if₂u
  have hcd := φ.contDiffAt_implicitFunction
    (by rwa [HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain,
      HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain])
    (by rw [HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain,
      HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain]; exact contDiffAt_fst) hn
  have hpt : φ.prodFun φ.pt = (f u, u.1) := by
    simp [φ, ImplicitFunctionData.prodFun_apply,
      HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain,
      HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain,
      HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain]
  rw [hpt] at hcd
  rw [HasStrictFDerivAt.implicitFunctionOfProdDomain_def]
  exact contDiffAt_snd.comp u.1 (hcd.comp u.1 ((contDiffAt_const (c := f u)).prodMk contDiffAt_id))

private lemma local_implicit_cdf_solution (ν₀ : ProbabilityMeasure ℝ) {A : ℝ} (hA : 0 < A)
    (ψ₀ : ℝ → ℝ) (hψ₀_pos : ∀ x ∈ Set.Ioo 0 A, 0 < ψ₀ x)
    (hsupp0 : (ν₀ : Measure ℝ) (Set.Iio 0) = 0) (hzero0 : (ν₀ : Measure ℝ) {0} = 0)
    (hsuppA : (ν₀ : Measure ℝ) (Set.Ioi A) = 0)
    (hcont0 : ContinuousOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A))
    (hmono0 : StrictMonoOn (fun x ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A))
    {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hq0_prop : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      (ν₀ : Measure ℝ).quantile α ∈ Set.Ioo 0 A ∧
        HasDerivAt (ν₀ : Measure ℝ).quantile (ψ₀ ((ν₀ : Measure ℝ).quantile α))⁻¹ α ∧
        ContDiffAt ℝ n (ν₀ : Measure ℝ).quantile α)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ pdeDomain A) :
    ∃ ψ_imp : ℝ × ℝ → ℝ, ContDiffAt ℝ n ψ_imp p₀ ∧
      (∀ᶠ p in 𝓝 p₀, (ψ_imp p + p.1) ∈ Set.Ioo 0 1 ∧
        (ψ_imp p / (ψ_imp p + p.1)) * (ν₀ : Measure ℝ).quantile (ψ_imp p + p.1) = p.2) ∧
      (∀ᶠ p in 𝓝 p₀, p ∈ pdeDomain A →
        ∀ (hs : p.1 < 1), scaledRadialCdf ν₀ hs p.2 = ψ_imp p) := by
  set t : ℝ := p₀.1; set x : ℝ := p₀.2
  have ht0 : 0 ≤ t := hp₀.1.1; have ht1 : t < 1 := hp₀.1.2
  have hA1t_pos : 0 < A * (1 - t) := mul_pos hA (sub_pos.mpr ht1)
  obtain ⟨_, _, hmono_Ψt, hinv_t, _⟩ :=
    limitingRadialLaw_bijection_and_inverse_ratio ν₀ hA hsupp0 hzero0 hsuppA hcont0 hmono0 ht0 ht1
  have hmono_qt := strictMonoOn_scaledQuantile ν₀ hA hsupp0 hzero0 hsuppA hcont0 hmono0 ht0 ht1
  have : NullSingletonClass (limitingRadialLaw ν₀ ht1 : Measure ℝ) :=
    limitingRadialLaw_nullSingleton_of_strictMonoOn ν₀ hsupp0 ht0 ht1 hmono_qt
  set q₀ : ℝ → ℝ := (ν₀ : Measure ℝ).quantile
  set q_t : ℝ → ℝ :=
    finiteQuantile (ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ))
  set α₀ : ℝ := scaledRadialCdf ν₀ ht1 x
  have hα₀_mem : α₀ ∈ Set.Ioo 0 (1 - t) := by
    obtain ⟨hΨ0, hΨA⟩ := scaledRadialCdf_endpoints ν₀ hsupp0 hzero0 hsuppA ht0 ht1
    exact ⟨hΨ0 ▸ hmono_Ψt (Set.left_mem_Icc.mpr hA1t_pos.le) ⟨hp₀.2.1.le, hp₀.2.2.le⟩ hp₀.2.1,
      hΨA ▸ hmono_Ψt ⟨hp₀.2.1.le, hp₀.2.2.le⟩ (Set.right_mem_Icc.mpr hA1t_pos.le) hp₀.2.2⟩
  have hqt_α₀ : q_t α₀ = x := hinv_t.1 ⟨hp₀.2.1.le, hp₀.2.2.le⟩
  have hw₀_mem : α₀ + t ∈ Set.Ioo 0 1 := ⟨by linarith [hα₀_mem.1], by linarith [hα₀_mem.2]⟩
  obtain ⟨hq0_mem, hq0_deriv, hq0_cd⟩ := hq0_prop (α₀ + t) hw₀_mem
  set F_imp : (ℝ × ℝ) × ℝ → ℝ := fun u ↦ (u.2 / (u.2 + u.1.1)) * q₀ (u.2 + u.1.1) - u.1.2
  set u₀ : (ℝ × ℝ) × ℝ := ((t, x), α₀)
  have hF_u₀ : F_imp u₀ = 0 := by
    dsimp [F_imp, u₀, q_t] at hqt_α₀ ⊢
    rw [← hqt_α₀, limitingRadialLaw_scaled_quantile_eq ν₀ hsupp0 ht0 ht1
      ⟨hα₀_mem.1.le, hα₀_mem.2.le⟩]; ring
  set w₀ : ℝ := α₀ + t; set r₀ : ℝ := q₀ w₀; set q₀' : ℝ := (ψ₀ r₀)⁻¹
  let d_s : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let d_y : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let d_α : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  let L : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
    (r₀ / w₀ ^ 2) • (t • d_α - α₀ • d_s) + ((α₀ / w₀) * q₀') • (d_α + d_s) - d_y
  have hw₀_ne : w₀ ≠ 0 := hw₀_mem.1.ne'
  have hF_cd : ContDiffAt ℝ n F_imp u₀ := by
    have hsum : ContDiffAt ℝ n (fun u : (ℝ × ℝ) × ℝ ↦ u.2 + u.1.1) u₀ :=
      contDiffAt_snd.add (contDiffAt_fst.comp u₀ contDiffAt_fst)
    exact ((contDiffAt_snd.div hsum hw₀_ne).mul (hq0_cd.comp u₀ hsum)).sub
      (contDiffAt_snd.comp u₀ contDiffAt_fst)
  have hF_fderiv : HasFDerivAt F_imp L u₀ := by
    have hsum_fd : HasFDerivAt (fun u : (ℝ × ℝ) × ℝ ↦ u.2 + u.1.1) (d_α + d_s) u₀ :=
      hasFDerivAt_snd.add ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp u₀ hasFDerivAt_fst)
    have hαt_ne : α₀ + t ≠ 0 := hw₀_ne
    exact (((hasFDerivAt_snd.mul (((hasDerivAt_id w₀).inv hw₀_ne).comp_hasFDerivAt u₀ hsum_fd)).mul
      (hq0_deriv.comp_hasFDerivAt u₀ hsum_fd)).sub
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp u₀ hasFDerivAt_fst)).congr_fderiv (by
        ext <;> simp [L, d_s, d_y, d_α, u₀, w₀, r₀, q₀, q₀'] <;> field_simp [hαt_ne] <;> ring)
  have dfu : HasStrictFDerivAt F_imp L u₀ := hF_cd.hasStrictFDerivAt hF_fderiv hn
  set c_α : ℝ := (r₀ / w₀ ^ 2) * t + (α₀ / w₀) * q₀'
  have hc_pos : 0 < c_α := by
    dsimp [c_α]
    linarith [mul_nonneg (div_nonneg hq0_mem.1.le (sq_nonneg w₀)) ht0,
      mul_pos (div_pos hα₀_mem.1 hw₀_mem.1) (inv_pos.mpr (hψ₀_pos r₀ hq0_mem))]
  have if₂u : (L ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c_α hc_pos.ne'), ?_⟩
    ext; simp [L, d_s, d_y, d_α, c_α]
  set ψ_imp : ℝ × ℝ → ℝ := dfu.implicitFunctionOfProdDomain if₂u
  refine ⟨ψ_imp, contDiffAt_implicitFunctionOfProdDomain dfu if₂u hn hF_cd, ?_, ?_⟩
  · have hsum_tendsto : Tendsto (fun p : ℝ × ℝ ↦ ψ_imp p + p.1) (𝓝 p₀) (𝓝 w₀) :=
      (dfu.tendsto_implicitFunctionOfProdDomain if₂u).add continuousAt_fst.tendsto
    filter_upwards [dfu.eventually_apply_implicitFunctionOfProdDomain if₂u,
      hsum_tendsto (Ioo_mem_nhds hw₀_mem.1 hw₀_mem.2)] with p hp1 hp2
    exact ⟨hp2, by dsimp [F_imp] at hp1; linarith [hF_u₀]⟩
  · obtain ⟨U, hU_imp, hU_open, hu₀_U⟩ :=
      eventually_nhds_iff.mp (dfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂u)
    obtain ⟨V₁, hV₁, V₂, hV₂, hV_sub⟩ :=
      mem_prod_iff.mp (nhds_prod_eq (x := (t, x)) (y := α₀) ▸ hU_open.mem_nhds hu₀_U)
    obtain ⟨ε₂, _, hball₂⟩ := Metric.mem_nhds_iff.mp hV₂
    set δα : ℝ := min (min (α₀ / 2) ((1 - t - α₀) / 2)) (ε₂ / 2)
    have hδα_pos : 0 < δα :=
      lt_min (lt_min (by linarith [hα₀_mem.1]) (by linarith [hα₀_mem.2])) (by linarith)
    have hδα1 : δα ≤ α₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδα2 : δα ≤ (1 - t - α₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    set α_lo : ℝ := α₀ - δα; set α_hi : ℝ := α₀ + δα
    set f_lo : ℝ → ℝ := fun s ↦ (α_lo / (α_lo + s)) * q₀ (α_lo + s)
    set f_hi : ℝ → ℝ := fun s ↦ (α_hi / (α_hi + s)) * q₀ (α_hi + s)
    have hq_f : ∀ (c s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1), c ∈ Set.Icc (0 : ℝ) (1 - s) →
        finiteQuantile (ENNReal.ofReal (1 - s) • (limitingRadialLaw ν₀ hs1 : Measure ℝ)) c =
          (c / (c + s)) * q₀ (c + s) := fun c s hs0 hs1 hc ↦ by
      dsimp [q₀]; rw [limitingRadialLaw_scaled_quantile_eq ν₀ hsupp0 hs0 hs1 hc]; ring
    have hlo_t : f_lo t < x := by
      have hqt_lo : q_t α_lo = f_lo t := by
        simpa [q_t, f_lo] using hq_f α_lo t ht0 ht1
          ⟨by dsimp [α_lo]; linarith, by dsimp [α_lo]; linarith⟩
      rw [← hqt_α₀, ← hqt_lo]
      exact hmono_qt ⟨by dsimp [α_lo]; linarith, by dsimp [α_lo]; linarith⟩
        ⟨hα₀_mem.1.le, hα₀_mem.2.le⟩ (by dsimp [α_lo]; linarith)
    have hhi_t : x < f_hi t := by
      have hqt_hi : q_t α_hi = f_hi t := by
        simpa [q_t, f_hi] using hq_f α_hi t ht0 ht1
          ⟨by dsimp [α_hi]; linarith, by dsimp [α_hi]; linarith⟩
      rw [← hqt_α₀, ← hqt_hi]
      exact hmono_qt ⟨hα₀_mem.1.le, hα₀_mem.2.le⟩
        ⟨by dsimp [α_hi]; linarith, by dsimp [α_hi]; linarith⟩ (by dsimp [α_hi]; linarith)
    have hcont_f : ∀ (c : ℝ), c + t ∈ Set.Ioo 0 1 →
        ContinuousAt (fun s ↦ (c / (c + s)) * q₀ (c + s)) t := fun c hw ↦
      ((continuousAt_const.div (continuousAt_const.add continuousAt_id) hw.1.ne').mul
        ((hq0_prop _ hw).2.2.continuousAt.comp (continuousAt_const.add continuousAt_id)))
    filter_upwards [hV₁,
      ((hcont_f α_lo ⟨by dsimp [α_lo]; linarith, by dsimp [α_lo]; linarith⟩).comp
        (continuousAt_fst (p := p₀))).tendsto.eventually_lt
        (continuousAt_snd (p := p₀)).tendsto (show (f_lo ∘ Prod.fst) p₀ < p₀.2 from hlo_t),
      (continuousAt_snd (p := p₀)).tendsto.eventually_lt
        ((hcont_f α_hi ⟨by dsimp [α_hi]; linarith, by dsimp [α_hi]; linarith⟩).comp
          (continuousAt_fst (p := p₀))).tendsto (show p₀.2 < (f_hi ∘ Prod.fst) p₀ from hhi_t),
      (continuousAt_const (y := α_hi).add (continuousAt_fst (p := p₀))).tendsto
        (Iio_mem_nhds (a := (1 : ℝ)) (by change α_hi + p₀.1 < 1; dsimp [α_hi]; linarith))] with
      p hpV₁ hlo_p hhi_p htop_p hp_dom hs1
    change α_hi + p.1 < 1 at htop_p
    have hα_lo_pos : 0 < α_lo := by dsimp [α_lo]; linarith
    have hα_hi_lt : α_hi < 1 - p.1 := by linarith
    have hα_lo_le_hi : α_lo ≤ α_hi := by dsimp [α_lo, α_hi]; linarith
    obtain ⟨hbij_Ψs, _, _, hinv_s, _⟩ := limitingRadialLaw_bijection_and_inverse_ratio
      ν₀ hA hsupp0 hzero0 hsuppA hcont0 hmono0 hp_dom.1.1 hs1
    set q_s : ℝ → ℝ :=
      finiteQuantile (ENNReal.ofReal (1 - p.1) • (limitingRadialLaw ν₀ hs1 : Measure ℝ))
    set α : ℝ := scaledRadialCdf ν₀ hs1 p.2
    have hα_mem : α ∈ Set.Icc 0 (1 - p.1) := hbij_Ψs.mapsTo ⟨hp_dom.2.1.le, hp_dom.2.2.le⟩
    have hqs_α : q_s α = p.2 := hinv_s.1 ⟨hp_dom.2.1.le, hp_dom.2.2.le⟩
    have hqs_mono := strictMonoOn_scaledQuantile
      ν₀ hA hsupp0 hzero0 hsuppA hcont0 hmono0 hp_dom.1.1 hs1
    have hα_gt_lo : α_lo < α := by
      by_contra! hle
      have h1 := hqs_mono.monotoneOn hα_mem ⟨hα_lo_pos.le, hα_lo_le_hi.trans hα_hi_lt.le⟩ hle
      change q_s α ≤ q_s α_lo at h1; rw [hqs_α] at h1; dsimp [q_s] at h1
      rw [hq_f α_lo p.1 hp_dom.1.1 hs1 ⟨hα_lo_pos.le, hα_lo_le_hi.trans hα_hi_lt.le⟩] at h1
      exact not_lt_of_ge h1 hlo_p
    have hα_lt_hi : α < α_hi := by
      by_contra! hge
      have h1 := hqs_mono.monotoneOn ⟨hα_lo_pos.le.trans hα_lo_le_hi, hα_hi_lt.le⟩ hα_mem hge
      change q_s α_hi ≤ q_s α at h1; rw [hqs_α] at h1; dsimp [q_s] at h1
      rw [hq_f α_hi p.1 hp_dom.1.1 hs1 ⟨hα_lo_pos.le.trans hα_lo_le_hi, hα_hi_lt.le⟩] at h1
      exact not_lt_of_ge h1 hhi_p
    have hα_V₂ : α ∈ V₂ := by
      apply hball₂; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_right (min (α₀ / 2) ((1 - t - α₀) / 2)) (ε₂ / 2)
      dsimp [δα, α_lo, α_hi] at this hα_gt_lo hα_lt_hi; exact ⟨by linarith, by linarith⟩
    have hF_eq : F_imp (p, α) = F_imp u₀ := by
      rw [hF_u₀]; dsimp [F_imp, q_s] at hqs_α ⊢
      rw [← hqs_α, hq_f α p.1 hp_dom.1.1 hs1 hα_mem]; ring
    exact ((hU_imp (p, α) (hV_sub ⟨hpV₁, hα_V₂⟩)).mp hF_eq).symm

/-- **Part 4 of Theorem `\label{main}`** (`\eqref{equationPsixt}`): if $\nu_0$ is absolutely
continuous on $[0, A]$ ($A > 0$) with a continuous, strictly positive density $\psi_0$ on
$(0, A)$, then for all $t \in [0, 1)$, $(1 - t)\nu_t$ is supported on $[0, A(1 - t)]$, has a
continuous distribution function $\Psi_t$ with strictly positive derivative
$\psi(t, x) = \partial_x \Psi_t(x)$ on $(0, A(1 - t))$ serving as its Lebesgue density,
$(t, x) \mapsto \Psi_t(x)$ is $C^1$ on
$\{(t, x) \in [0, 1) \times \mathbb{R} : 0 < x < A(1 - t)\}$, and
$$\partial_t \Psi_t(x) = \frac{x \, \partial_x \Psi_t(x)}{\Psi_t(x)} - 1.$$ -/
theorem limitingRadialLaw_cdf_contDiff_and_pde (ν₀ : ProbabilityMeasure ℝ)
    {A : ℝ} (hA : 0 < A) (ψ₀ : ℝ → ℝ) (hψ₀_cont : ContinuousOn ψ₀ (Set.Ioo 0 A))
    (hψ₀_pos : ∀ x ∈ Set.Ioo 0 A, 0 < ψ₀ x) (hψ₀_int : ∫ x in Set.Ioc 0 A, ψ₀ x = 1)
    (hν₀ : (ν₀ : Measure ℝ) =
      (volume.restrict (Set.Ioc 0 A)).withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x))) :
    (∀ {t : ℝ}, t ∈ Set.Ico (0 : ℝ) 1 → ∀ (ht1 : t < 1),
      (ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ))
          (Set.Icc 0 (A * (1 - t)))ᶜ = 0 ∧
        Continuous (scaledRadialCdf ν₀ ht1) ∧
        (∀ x ∈ Set.Ioo 0 (A * (1 - t)),
          HasDerivAt (scaledRadialCdf ν₀ ht1) (scaledRadialDensity ν₀ ht1 x) x ∧
            0 < scaledRadialDensity ν₀ ht1 x) ∧
        (volume.restrict (Set.Ioc 0 (A * (1 - t)))).withDensity
            (fun x ↦ ENNReal.ofReal (scaledRadialDensity ν₀ ht1 x)) =
          ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ)) ∧
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ if h : p.1 < 1 then scaledRadialCdf ν₀ h p.2 else 0)
        (pdeDomain A) ∧
      ∀ p ∈ pdeDomain A, ∀ (ht1 : p.1 < 1),
        derivWithin (fun s ↦ if hs : s < 1 then scaledRadialCdf ν₀ hs p.2 else 0) (Set.Ici 0) p.1 =
          p.2 * scaledRadialDensity ν₀ ht1 p.2 / scaledRadialCdf ν₀ ht1 p.2 - 1 := by
  obtain ⟨hsupp0, hzero0, hsuppA, hcont0, hmono0, hderiv0⟩ :=
    density_measure_properties ν₀ hA ψ₀ hψ₀_cont hψ₀_pos hψ₀_int hν₀
  have hq0_prop1 := quantile_inverse_deriv_and_contDiff ν₀ hA ψ₀ hψ₀_pos hsupp0 hzero0 hsuppA
    hcont0 hmono0 hderiv0 one_ne_zero fun _ hx ↦
      initial_cdf_contDiffAt_succ ν₀ ψ₀ hderiv0 (contDiffOn_zero.mpr hψ₀_cont) hx
  refine ⟨fun ht ht1 ↦ fixed_time_scaled_cdf_density_properties ν₀ hA ψ₀ hψ₀_pos hsupp0
      hzero0 hsuppA hcont0 hmono0 (fun α hα ↦ ⟨(hq0_prop1 α hα).1, (hq0_prop1 α hα).2.1⟩)
      ht.1 ht1,
    contDiffOn_pdeDomain_of_local (scaledRadialCdf ν₀) fun p₀ hp₀ ↦ by
      obtain ⟨ψ_imp, hψ_cd, _, hψ_agree⟩ := local_implicit_cdf_solution ν₀ hA ψ₀ hψ₀_pos
        hsupp0 hzero0 hsuppA hcont0 hmono0 one_ne_zero hq0_prop1 hp₀
      exact ⟨ψ_imp, hψ_cd, hψ_agree⟩, ?_⟩
  intro p₀ hp₀ ht1
  obtain ⟨ψ_imp, hψ_cd, hψ_rel, hψ_agree⟩ := local_implicit_cdf_solution ν₀ hA ψ₀ hψ₀_pos
    hsupp0 hzero0 hsuppA hcont0 hmono0 one_ne_zero hq0_prop1 hp₀
  set t : ℝ := p₀.1; set x : ℝ := p₀.2; set α₀ : ℝ := scaledRadialCdf ν₀ ht1 x
  have htx_dom : (t, x) ∈ pdeDomain A := hp₀
  have hψ_agree' : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x),
      p ∈ pdeDomain A → ∀ (hs : p.1 < 1), scaledRadialCdf ν₀ hs p.2 = ψ_imp p :=
    Prod.mk.eta (p := p₀) ▸ hψ_agree
  have hψ_rel' : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x), ψ_imp p + p.1 ∈ Set.Ioo 0 1 ∧
      (ψ_imp p / (ψ_imp p + p.1)) * (ν₀ : Measure ℝ).quantile (ψ_imp p + p.1) = p.2 :=
    Prod.mk.eta (p := p₀) ▸ hψ_rel
  have hα₀_eq : ψ_imp (t, x) = α₀ := (hψ_agree'.self_of_nhds htx_dom ht1).symm
  have hdiff_imp : DifferentiableAt ℝ ψ_imp (t, x) := hψ_cd.differentiableAt one_ne_zero
  set ψ_t : ℝ → ℝ := fun s ↦ ψ_imp (s, x); set ψ_x : ℝ → ℝ := fun y ↦ ψ_imp (t, y)
  have hψ_t_deriv : HasDerivAt ψ_t (deriv ψ_t t) t :=
    (hdiff_imp.comp t (differentiableAt_id.prodMk (differentiableAt_const x))).hasDerivAt
  have hψ_x_deriv : HasDerivAt ψ_x (deriv ψ_x x) x :=
    (hdiff_imp.comp x ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt
  have hderiv_x_eq : deriv ψ_x x = scaledRadialDensity ν₀ ht1 x := by
    rw [scaledRadialDensity_apply]; refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(tendsto_prod_right t x).eventually hψ_agree',
      Ioo_mem_nhds hp₀.2.1 hp₀.2.2] with y hy_ag hy_oo
    exact (hy_ag ⟨hp₀.1, hy_oo⟩ ht1).symm
  have hw₀_mem : α₀ + t ∈ Set.Ioo 0 1 := by
    have h := hψ_rel'.self_of_nhds.1; rwa [hα₀_eq] at h
  have hw₀_ne : α₀ + t ≠ 0 := hw₀_mem.1.ne'
  have hr₀_rel : (α₀ / (α₀ + t)) * (ν₀ : Measure ℝ).quantile (α₀ + t) = x := by
    have h := hψ_rel'.self_of_nhds.2; rwa [hα₀_eq] at h
  have hα₀_pos : 0 < α₀ := by
    by_contra! hle
    have h0 : α₀ = 0 := le_antisymm hle (mul_nonneg (sub_nonneg.mpr ht1.le) measureReal_nonneg)
    rw [h0, zero_div, zero_mul] at hr₀_rel; linarith [hp₀.2.1]
  obtain ⟨_, hq0_deriv, _⟩ := hq0_prop1 (α₀ + t) hw₀_mem
  set r₀ : ℝ := (ν₀ : Measure ℝ).quantile (α₀ + t); set q₀' : ℝ := (ψ₀ r₀)⁻¹
  have heq_t0 := ((hasDerivAt_ratio_quantile hψ_t_deriv (hasDerivAt_id' t) hα₀_eq rfl hw₀_ne
    hq0_deriv).sub_const x |>.congr_of_eventuallyEq (by
      filter_upwards [(tendsto_prod_left t x).eventually hψ_rel'] with s hs
      dsimp [ψ_t]; linarith [hs.2])).unique (hasDerivAt_const t (0 : ℝ))
  have heq_x0 := ((hasDerivAt_ratio_quantile hψ_x_deriv (hasDerivAt_const x t) hα₀_eq rfl hw₀_ne
    hq0_deriv).sub (hasDerivAt_id' x) |>.congr_of_eventuallyEq (by
      filter_upwards [(tendsto_prod_right t x).eventually hψ_rel'] with y hy
      dsimp [ψ_x]; linarith [hy.2])).unique (hasDerivAt_const x (0 : ℝ))
  rw [derivWithin_Ici_of_agree_pdeDomain (scaledRadialCdf ν₀) ψ_imp htx_dom ht1 hψ_t_deriv
    hψ_agree', ← hderiv_x_eq]
  change deriv ψ_t t = x * deriv ψ_x x / α₀ - 1
  have h1 : (deriv ψ_x x) * (t * r₀ + α₀ * (α₀ + t) * q₀') = (α₀ + t) ^ 2 := by
    have hmul := congr_arg (· * (α₀ + t) ^ 2) heq_x0; field_simp [hw₀_ne] at hmul; linarith
  have h2 : (deriv ψ_t t + 1) * (t * r₀ + α₀ * (α₀ + t) * q₀') = (α₀ + t) * r₀ := by
    have hmul := congr_arg (· * (α₀ + t) ^ 2) heq_t0; field_simp [hw₀_ne] at hmul; linarith
  have h3 : (deriv ψ_t t + 1) * (α₀ + t) = (deriv ψ_x x) * r₀ :=
    mul_right_cancel₀ hw₀_ne (by linear_combination (deriv ψ_x x) * h2 - (deriv ψ_t t + 1) * h1)
  rw [eq_sub_iff_add_eq, eq_div_iff hα₀_pos.ne']
  calc (deriv ψ_t t + 1) * α₀ = ((deriv ψ_t t + 1) * (α₀ + t)) * (α₀ / (α₀ + t)) := by
        field_simp [hw₀_ne]
    _ = ((deriv ψ_x x) * r₀) * (α₀ / (α₀ + t)) := by rw [h3]
    _ = x * deriv ψ_x x := by rw [← hr₀_rel]; ring

/-- **Part 5 of Theorem `\label{main}`** (`\eqref{PDErotationalmaintheorem}`): if in addition
$\psi_0$ is continuously differentiable on $(0, A)$, then $(t, x) \mapsto \psi(t, x)$ is
continuously differentiable on $\{(t, x) \in [0, 1) \times \mathbb{R} : 0 < x < A(1 - t)\}$ and
satisfies
$$\frac{\partial \psi}{\partial t}(t, x)
  = \frac{\partial}{\partial x} \left(
      \frac{\psi(t, x)}{\frac{1}{x} \int_0^x \psi(t, y)\,dy}
    \right).$$ -/
theorem limitingRadialLaw_density_contDiff_and_pde (ν₀ : ProbabilityMeasure ℝ)
    {A : ℝ} (hA : 0 < A) (ψ₀ : ℝ → ℝ)
    (hψ₀_contDiff : ContDiffOn ℝ 1 ψ₀ (Set.Ioo 0 A))
    (hψ₀_pos : ∀ x ∈ Set.Ioo 0 A, 0 < ψ₀ x)
    (hψ₀_int : ∫ x in Set.Ioc 0 A, ψ₀ x = 1)
    (hν₀ : (ν₀ : Measure ℝ) =
      (volume.restrict (Set.Ioc 0 A)).withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x))) :
    ContDiffOn ℝ 1
        (fun p : ℝ × ℝ ↦ if h : p.1 < 1 then scaledRadialDensity ν₀ h p.2 else 0)
        (pdeDomain A) ∧
      ∀ p ∈ pdeDomain A, ∀ (ht1 : p.1 < 1),
        derivWithin (fun s ↦ if hs : s < 1 then scaledRadialDensity ν₀ hs p.2 else 0)
          (Set.Ici 0) p.1 =
            deriv (fun y ↦ scaledRadialDensity ν₀ ht1 y /
              ((1 / y) * ∫ u in Set.Ioc 0 y, scaledRadialDensity ν₀ ht1 u)) p.2 := by
  have hψ₀_cont : ContinuousOn ψ₀ (Set.Ioo 0 A) := hψ₀_contDiff.continuousOn
  obtain ⟨hsupp0, hzero0, hsuppA, hcont0, hmono0, hderiv0⟩ :=
    density_measure_properties ν₀ hA ψ₀ hψ₀_cont hψ₀_pos hψ₀_int hν₀
  obtain ⟨hfixed_cdf, _, hpde_cdf⟩ :=
    limitingRadialLaw_cdf_contDiff_and_pde ν₀ hA ψ₀ hψ₀_cont hψ₀_pos hψ₀_int hν₀
  have hq0_prop2 := quantile_inverse_deriv_and_contDiff ν₀ hA ψ₀ hψ₀_pos hsupp0 hzero0 hsuppA
    hcont0 hmono0 hderiv0 (by norm_num) fun _ hx ↦
      initial_cdf_contDiffAt_succ ν₀ ψ₀ hderiv0 hψ₀_contDiff hx
  have hdens_local : ∀ p₀ ∈ pdeDomain A,
      ∃ g_x : ℝ × ℝ → ℝ, ContDiffAt ℝ 1 g_x p₀ ∧
        (∀ᶠ p in 𝓝 p₀, p ∈ pdeDomain A →
          ∀ (hs : p.1 < 1), scaledRadialDensity ν₀ hs p.2 = g_x p) ∧
        ∀ (ht1 : p₀.1 < 1),
          derivWithin (fun s ↦ if hs : s < 1 then scaledRadialDensity ν₀ hs p₀.2 else 0)
            (Set.Ici 0) p₀.1 =
              deriv (fun y ↦ y * scaledRadialDensity ν₀ ht1 y /
                scaledRadialCdf ν₀ ht1 y - 1) p₀.2 := by
    intro p₀ hp₀
    obtain ⟨ψ_imp, hψ_cd2, _, hψ_agree⟩ := local_implicit_cdf_solution ν₀ hA ψ₀ hψ₀_pos hsupp0
      hzero0 hsuppA hcont0 hmono0 (by norm_num) hq0_prop2 hp₀
    set g_x : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ ψ_imp p (0, 1)
    set g_t : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ ψ_imp p (1, 0)
    have hfd_cd1 : ContDiffAt ℝ 1 (fderiv ℝ ψ_imp) p₀ := hψ_cd2.fderiv_right_succ
    have hψ_diff_nhds : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ ψ_imp p :=
      (hψ_cd2.of_le (by norm_num)).eventually_differentiableAt le_rfl
    have hag_nhds : ∀ᶠ p in 𝓝 p₀, p ∈ pdeDomain A →
        ∀ (hs : p.1 < 1), scaledRadialDensity ν₀ hs p.2 = g_x p := by
      filter_upwards [eventually_eventually_nhds.mpr hψ_agree, hψ_diff_nhds] with
        p hp_ag_nhds hp_diff hp_dom hs
      have hp_ag' : ∀ᶠ q : ℝ × ℝ in 𝓝 (p.1, p.2),
          q ∈ pdeDomain A → ∀ (hs : q.1 < 1), scaledRadialCdf ν₀ hs q.2 = ψ_imp q :=
        Prod.mk.eta (p := p) ▸ hp_ag_nhds
      have hev_y : scaledRadialCdf ν₀ hs =ᶠ[𝓝 p.2] fun y ↦ ψ_imp (p.1, y) := by
        filter_upwards [(tendsto_prod_right p.1 p.2).eventually hp_ag',
          Ioo_mem_nhds hp_dom.2.1 hp_dom.2.2] with y hy_ag hy_oo
        exact hy_ag ⟨hp_dom.1, hy_oo⟩ hs
      rw [scaledRadialDensity_apply, hev_y.deriv_eq]
      exact (hp_diff.hasFDerivAt.comp_hasDerivAt p.2
        (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))).deriv
    refine ⟨g_x,
      ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff (n := 1)).contDiffAt.comp p₀
        hfd_cd1, hag_nhds, fun ht1 ↦ ?_⟩
    set t : ℝ := p₀.1; set x : ℝ := p₀.2
    have ht1' : t < 1 := ht1; have htx_dom : (t, x) ∈ pdeDomain A := hp₀
    have hag_nhds' : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x),
        p ∈ pdeDomain A → ∀ (hs : p.1 < 1), scaledRadialDensity ν₀ hs p.2 = g_x p :=
      Prod.mk.eta (p := p₀) ▸ hag_nhds
    have hdt_gx := ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp (t, x)
      (hfd_cd1.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t x))
    have hdx_gt := ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp (t, x)
      (hfd_cd1.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt x
        (HasDerivAt.prodMk (hasDerivAt_const x t) (hasDerivAt_id' x))
    have hrhs_eq : deriv (fun y : ℝ ↦ g_t (t, y)) x =
        deriv (fun y ↦ y * scaledRadialDensity ν₀ ht1 y / scaledRadialCdf ν₀ ht1 y - 1) x := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(tendsto_prod_right t x).eventually hψ_diff_nhds,
        (tendsto_prod_right t x).eventually (eventually_eventually_nhds.mpr hψ_agree),
        Ioo_mem_nhds hp₀.2.1 hp₀.2.2] with y hy_diff hy_ag hy_oo
      have hd_s : HasDerivAt (fun s ↦ ψ_imp (s, y)) (fderiv ℝ ψ_imp (t, y) (1, 0)) t :=
        hy_diff.hasFDerivAt.comp_hasDerivAt t
          (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t y))
      dsimp [g_t]
      rw [← derivWithin_Ici_of_agree_pdeDomain (scaledRadialCdf ν₀) ψ_imp
        (⟨hp₀.1, hy_oo⟩ : (t, y) ∈ pdeDomain A) ht1' hd_s hy_ag,
        hpde_cdf (t, y) ⟨hp₀.1, hy_oo⟩ ht1']
    rw [derivWithin_Ici_of_agree_pdeDomain (scaledRadialDensity ν₀) g_x
      htx_dom ht1' hdt_gx hag_nhds']
    exact ((hψ_cd2.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)).trans
      (hdx_gt.deriv.symm.trans hrhs_eq)
  refine ⟨contDiffOn_pdeDomain_of_local (scaledRadialDensity ν₀) fun p₀ hp₀ ↦ by
      obtain ⟨g_x, hgx_cd1, hag_nhds, _⟩ := hdens_local p₀ hp₀; exact ⟨g_x, hgx_cd1, hag_nhds⟩,
    fun p₀ hp₀ ht1 ↦ ?_⟩
  obtain ⟨_, _, _, hpde_p₀⟩ := hdens_local p₀ hp₀; rw [hpde_p₀ ht1]
  obtain ⟨_, hcont_Ψt, hderiv_Ψt, hdens_meas⟩ := hfixed_cdf hp₀.1 ht1
  have hint_dens : IntegrableOn (scaledRadialDensity ν₀ ht1) (Set.Ioc 0 (A * (1 - p₀.1))) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont_Ψt.continuousOn
      (fun y hy ↦ (hderiv_Ψt y hy).1) (fun y hy ↦ (hderiv_Ψt y hy).2.le)
  have hnonneg_dens :
      0 ≤ᵐ[volume.restrict (Set.Ioc 0 (A * (1 - p₀.1)))] scaledRadialDensity ν₀ ht1 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ (hderiv_Ψt y hy).2.le
  have hev_int :
      (fun y ↦ y * scaledRadialDensity ν₀ ht1 y / scaledRadialCdf ν₀ ht1 y - 1) =ᶠ[𝓝 p₀.2]
        fun y ↦ scaledRadialDensity ν₀ ht1 y /
          ((1 / y) * ∫ u in Set.Ioc 0 y, scaledRadialDensity ν₀ ht1 u) - 1 := by
    filter_upwards [Ioo_mem_nhds hp₀.2.1 hp₀.2.2] with y hy
    have hmeas_y := congr_arg (fun μ : Measure ℝ ↦ (μ (Set.Iic y)).toReal) hdens_meas
    rw [withDensity_Iic_eq_ofReal_integral hy.2.le hint_dens hnonneg_dens,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae
        (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hy.2.le) hnonneg_dens)),
      smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.le),
      ← Measure.real_def, ← scaledRadialCdf_apply] at hmeas_y
    rw [← hmeas_y]; field_simp [hy.1.ne']
  rw [hev_int.deriv_eq, deriv_sub_const]

end RegularityAndPDEs
end Papers.arxiv_2506_06263
