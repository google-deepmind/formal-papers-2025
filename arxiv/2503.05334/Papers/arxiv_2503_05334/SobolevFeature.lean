module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Ye, Josef Dick, Xiaoqun Wang, "A
   median QMC method for unbounded integrands over $$\mathbb {R}^{s}$$ in weighted unanchored
   Sobolev spaces", arXiv:2503.05334, https://arxiv.org/abs/2503.05334, DOI:
   https://doi.org/10.1007/s00211-026-01548-0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_05334.SobolevDerivative

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.PiSystem

/-!
# Explicit `L^2` Feature Space Isomorphism and Smooth Embedding for Weighted Sobolev Spaces

This module constructs the explicit `L^2` feature space `SobolevFeatureSpace` for the weighted
unanchored Sobolev space `WeightedSobolevSpace φ ψ γ` (defined in
`Papers/arxiv-2503.05334/SobolevSpace.lean`), proves density of the reproducing feature vectors
`sobolevFeatureVector φ ψ γ y` via alternating box differences and measure uniqueness, builds
the isometric isomorphism `sobolevFeatureEquiv` between `WeightedSobolevSpace φ ψ γ` and
`SobolevFeatureSpace φ ψ γ`, and combines this isomorphism with the `anova_reproducing` identity
from `Papers/arxiv-2503.05334/SobolevDerivative.lean` to prove exact-norm embedding of smooth
functions into `WeightedSobolevSpace φ ψ γ`.

## Main declarations

- `Papers.«arxiv-2503.05334».SobolevFeatureSpace`,
  `Papers.«arxiv-2503.05334».sobolevFeatureComponent`,
  `Papers.«arxiv-2503.05334».sobolevFeatureVector`,
  `Papers.«arxiv-2503.05334».inner_sobolevFeatureVector_eq_kernel`: explicit direct-sum `L^2`
  feature space, feature map `Φ(t_j) - 1_{y_j ≤ t_j}`, and reproducing kernel inner product.
- `Papers.«arxiv-2503.05334».dense_span_sobolevFeatureVector`: density of the linear span of the
  feature vectors in `SobolevFeatureSpace φ ψ γ`.
- `Papers.«arxiv-2503.05334».sobolevFeatureEquiv`,
  `Papers.«arxiv-2503.05334».sobolevFeatureEquiv_kerFun`,
  `Papers.«arxiv-2503.05334».inner_sobolevFeatureVector_sobolevFeatureEquiv`,
  `Papers.«arxiv-2503.05334».norm_sq_weightedSobolevSpace_eq`: unitary equivalence between
  `WeightedSobolevSpace φ ψ γ` and `SobolevFeatureSpace φ ψ γ`.
- `Papers.«arxiv-2503.05334».exists_weightedSobolevSpace_of_anova_reproducing`: smooth functions
  satisfying `IsMixedSmoothReal`, `IsAnovaIntegrable`, and `L^2` derivative-weight integrability
  belong to `WeightedSobolevSpace φ ψ γ` with `‖F‖^2 = sobolevDerivNormSq φ ψ γ f`.

## References

- Z. Ye, J. Dick, X. Wang, *A median QMC method for unbounded integrands over `ℝ^s` in weighted
  unanchored Sobolev spaces*, arXiv:2503.05334.
- A. D. Gilbert, F. Y. Kuo, I. H. Sloan, *Equivalence between Sobolev spaces of first-order
  dominating mixed smoothness and unanchored ANOVA spaces on `ℝ^d`*, Math. Comp. 91 (2022).
- J. A. Nichols, F. Y. Kuo, *Fast CBC construction of randomly shifted lattice rules achieving
  `O(N^{-1 + δ})` convergence for unbounded integrands over `ℝ^s` in weighted spaces with POD
  weights*, J. Complexity 30 (2014).
-/

public section

noncomputable section

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2503_05334

/-! ### Part 1: Explicit `L^2` Feature Space and Feature Vectors -/

/-- Explicit direct-sum `L^2` feature space `⊕_{u ⊆ Fin s} L^2(ℝ^{|u|}, volume)` representing the
weighted unanchored Sobolev space. -/
@[nolint unusedArguments defsWithUnderscore]
abbrev SobolevFeatureSpace {s : ℕ} (_φ : ℝ → ℝ) (_ψ : Fin s → ℝ → ℝ)
    (_γ : Finset (Fin s) → ℝ) : Type :=
  PiLp 2 (fun u : Finset (Fin s) ↦ Lp ℝ 2 (Measure.pi fun _ : u ↦ (volume : Measure ℝ)))

private def feat1D (φ ψj : ℝ → ℝ) (y t : ℝ) : ℝ :=
  (cdf (densityMeasure φ) t - if y ≤ t then 1 else 0) / ψj t

private lemma measurable_feat1D {φ ψj : ℝ → ℝ} [IsProbDensity φ]
    (hψ : Measurable ψj) (y : ℝ) : Measurable (feat1D φ ψj y) := by
  have hind : Measurable (fun t : ℝ ↦ if y ≤ t then (1 : ℝ) else 0) :=
    measurable_const.ite measurableSet_Ici measurable_const
  exact ((continuous_cdf_densityMeasure φ).measurable.sub hind).div hψ

private lemma memLp_feat1D {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    (j : Fin s) (y : ℝ) : MemLp (feat1D φ (ψ j) y) 2 volume := by
  have hm : AEStronglyMeasurable (feat1D φ (ψ j) y) volume :=
    (measurable_feat1D (IsPositiveWeight.measurable (ψ := ψ) j) y).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  refine (integrable_kernelFactor_sq_div (φ := φ) (ψ := ψ) j y).congr
    (ae_of_all _ fun t ↦ ?_)
  simp [feat1D, div_pow]

lemma memLp_sobolevFeatureComponent {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    (u : Finset (Fin s)) (y : Fin s → ℝ) :
    MemLp (fun t : u → ℝ ↦
        √(γ u) * ∏ j : u,
          (cdf (densityMeasure φ) (t j) - if y j.1 ≤ t j then 1 else 0) / ψ j.1 (t j)) 2
      (Measure.pi fun _ : u ↦ (volume : Measure ℝ)) := by
  let μu : Measure (u → ℝ) := Measure.pi fun _ : u ↦ (volume : Measure ℝ)
  have h1 : ∀ j : u, Integrable (fun r : ℝ ↦ (feat1D φ (ψ j.1) (y j.1) r) ^ 2) :=
    fun j ↦ (memLp_feat1D j.1 (y j.1)).integrable_sq
  have hprod_int : Integrable (fun t : u → ℝ ↦ ∏ j : u, (feat1D φ (ψ j.1) (y j.1) (t j)) ^ 2)
      μu :=
    Integrable.fintype_prod_dep h1
  have hmeas : AEStronglyMeasurable (fun t : u → ℝ ↦
      ∏ j : u, feat1D φ (ψ j.1) (y j.1) (t j)) μu := by
    refine (Finset.measurable_prod Finset.univ fun j _ ↦ ?_).aestronglyMeasurable
    exact (measurable_feat1D (IsPositiveWeight.measurable (ψ := ψ) j.1) (y j.1)).comp
      (measurable_pi_apply j)
  have hprod_mem : MemLp (fun t : u → ℝ ↦ ∏ j : u, feat1D φ (ψ j.1) (y j.1) (t j)) 2 μu := by
    rw [memLp_two_iff_integrable_sq hmeas]
    refine hprod_int.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [Finset.prod_pow (s := Finset.univ) (n := 2)
      (f := fun j : u ↦ feat1D φ (ψ j.1) (y j.1) (t j))]
  exact hprod_mem.const_mul (√(γ u))

/-- The `u`-th `L^2(ℝ^{|u|}, volume)` component of the reproducing feature vector at `y`. -/
@[nolint defsWithUnderscore]
def sobolevFeatureComponent {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    (u : Finset (Fin s)) (y : Fin s → ℝ) :
    Lp ℝ 2 (Measure.pi fun _ : u ↦ (volume : Measure ℝ)) :=
  (memLp_sobolevFeatureComponent φ ψ γ u y).toLp _

lemma sobolevFeatureComponent_coeFn {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    (u : Finset (Fin s)) (y : Fin s → ℝ) :
    (sobolevFeatureComponent φ ψ γ u y : (u → ℝ) → ℝ) =ᵐ[Measure.pi fun _ : u ↦ volume]
      fun t : u → ℝ ↦
        √(γ u) * ∏ j : u,
          (cdf (densityMeasure φ) (t j) - if y j.1 ≤ t j then 1 else 0) / ψ j.1 (t j) :=
  (memLp_sobolevFeatureComponent φ ψ γ u y).coeFn_toLp

/-- The explicit feature vector in `SobolevFeatureSpace φ ψ γ` representing point evaluation
at `y : Fin s → ℝ`. -/
@[nolint defsWithUnderscore]
def sobolevFeatureVector {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    (y : Fin s → ℝ) : SobolevFeatureSpace φ ψ γ :=
  WithLp.toLp 2 (fun u ↦ sobolevFeatureComponent φ ψ γ u y)

lemma sobolevFeatureVector_def {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    (y : Fin s → ℝ) :
    sobolevFeatureVector φ ψ γ y =
      WithLp.toLp 2 (fun u ↦ sobolevFeatureComponent φ ψ γ u y) := by rfl

@[simp]
lemma sobolevFeatureVector_apply {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    (y : Fin s → ℝ) (u : Finset (Fin s)) :
    sobolevFeatureVector φ ψ γ y u = sobolevFeatureComponent φ ψ γ u y := by rfl

/-- Inner product of two explicit feature vectors equals the Nichols--Kuo reproducing kernel
`sobolevKernel φ ψ γ x y`. -/
theorem inner_sobolevFeatureVector_eq_kernel {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ]
    (x y : Fin s → ℝ) :
    ⟪sobolevFeatureVector φ ψ γ x, sobolevFeatureVector φ ψ γ y⟫_ℝ =
      sobolevKernel φ ψ γ x y := by
  rw [PiLp.inner_apply, sobolevKernel_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let μu : Measure (u → ℝ) := Measure.pi fun _ : u ↦ (volume : Measure ℝ)
  rw [sobolevFeatureVector_apply, sobolevFeatureVector_apply, MeasureTheory.L2.inner_def]
  have hx := sobolevFeatureComponent_coeFn φ ψ γ u x
  have hy := sobolevFeatureComponent_coeFn φ ψ γ u y
  have hcongr : (fun t : u → ℝ ↦
      ⟪(sobolevFeatureComponent φ ψ γ u x) t, (sobolevFeatureComponent φ ψ γ u y) t⟫_ℝ) =ᵐ[μu]
      fun t : u → ℝ ↦
        γ u * ∏ j : u, feat1D φ (ψ j.1) (x j.1) (t j) * feat1D φ (ψ j.1) (y j.1) (t j) := by
    filter_upwards [hx, hy] with t hxt hyt
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hxt, hyt]
    have hsqrt : √(γ u) * √(γ u) = γ u := Real.mul_self_sqrt (IsPositiveWeights.pos (γ := γ) u).le
    calc
      (√(γ u) * ∏ j : u,
          (cdf (densityMeasure φ) (t j) - if y j.1 ≤ t j then 1 else 0) / ψ j.1 (t j)) *
        (√(γ u) * ∏ j : u,
          (cdf (densityMeasure φ) (t j) - if x j.1 ≤ t j then 1 else 0) / ψ j.1 (t j))
          = (√(γ u) * √(γ u)) *
              ((∏ j : u, feat1D φ (ψ j.1) (x j.1) (t j)) *
                (∏ j : u, feat1D φ (ψ j.1) (y j.1) (t j))) := by
        simp only [feat1D]; ring
      _ = γ u * ∏ j : u, feat1D φ (ψ j.1) (x j.1) (t j) * feat1D φ (ψ j.1) (y j.1) (t j) := by
        rw [hsqrt, ← Finset.prod_mul_distrib]
  have h_int_eq : (∫ t : u → ℝ,
      ⟪(sobolevFeatureComponent φ ψ γ u x) t, (sobolevFeatureComponent φ ψ γ u y) t⟫_ℝ ∂μu) =
      γ u * ∫ t : u → ℝ,
        ∏ j : u, feat1D φ (ψ j.1) (x j.1) (t j) * feat1D φ (ψ j.1) (y j.1) (t j) ∂μu := by
    rw [integral_congr_ae hcongr, integral_const_mul]
  rw [h_int_eq]
  congr 1
  have hprod : (∫ t : u → ℝ,
      ∏ j : u, feat1D φ (ψ j.1) (x j.1) (t j) * feat1D φ (ψ j.1) (y j.1) (t j) ∂μu) =
      ∏ j : u, ∫ r : ℝ, feat1D φ (ψ j.1) (x j.1) r * feat1D φ (ψ j.1) (y j.1) r :=
    integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ : u ↦ ℝ)
      (μ := fun _ : u ↦ (volume : Measure ℝ))
      (fun j r ↦ feat1D φ (ψ j.1) (x j.1) r * feat1D φ (ψ j.1) (y j.1) r)
  rw [hprod]
  have hattach : (∏ j ∈ u, etaFactor φ (ψ j) (x j) (y j)) =
      ∏ j : u, etaFactor φ (ψ j.1) (x j.1) (y j.1) :=
    (Finset.prod_attach u fun j ↦ etaFactor φ (ψ j) (x j) (y j)).symm
  rw [hattach]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [etaFactor_eq_l2_inner]
  rfl

/-! ### Part 2: Density of the Span of Feature Vectors -/

private lemma lp_coeFn_finset_sum {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    (⇑(∑ i ∈ s, f i) : α → ℝ) =ᵐ[μ] fun t ↦ ∑ i ∈ s, (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 μ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with t hadd hsum
    rw [hadd, Pi.add_apply, hsum]

private lemma piLp_finset_sum_apply {s : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → SobolevFeatureSpace (s := s) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0))
    (u : Finset (Fin s)) :
    (∑ i ∈ S, f i) u = ∑ i ∈ S, f i u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma prod_sub_eq_alternating_sum {s : ℕ} (w : Finset (Fin s)) (A B : w → ℝ) :
    ∏ j : w, (B j - A j) =
      ∑ S ∈ w.powerset, (-1 : ℝ) ^ (w.card - S.card) *
        ∏ j : w, (if j.1 ∈ S then B j else A j) := by
  classical
  let A' : Fin s → ℝ := fun j ↦ if hj : j ∈ w then A ⟨j, hj⟩ else 0
  let B' : Fin s → ℝ := fun j ↦ if hj : j ∈ w then B ⟨j, hj⟩ else 0
  have hLHS : (∏ j : w, (B j - A j)) = ∏ j ∈ w, (B' j + -A' j) := by
    rw [← Finset.prod_coe_sort w]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [A', B', j.2, sub_eq_add_neg]
  rw [hLHS, Finset.prod_add]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSw : S ⊆ w := Finset.mem_powerset.mp hS
  have hneg : (∏ j ∈ w \ S, -A' j) = (-1 : ℝ) ^ (w.card - S.card) * ∏ j ∈ w \ S, A' j := by
    rw [Finset.prod_neg, Finset.card_sdiff_of_subset hSw]
  rw [hneg]
  have hsplit : (∏ j ∈ S, B' j) * (∏ j ∈ w \ S, A' j) =
      ∏ j : w, (if j.1 ∈ S then B j else A j) := by
    have hrw : (∏ j : w, (if j.1 ∈ S then B j else A j)) =
        ∏ j : w, (if j.1 ∈ S then B' j.1 else A' j.1) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hjS : j.1 ∈ S
      · simp [hjS, B', j.2]
      · simp [hjS, A', j.2]
    rw [hrw]
    rw [Finset.prod_coe_sort w (fun j ↦ if j ∈ S then B' j else A' j)]
    have hite : (∏ j ∈ w, if j ∈ S then B' j else A' j) =
        (∏ j ∈ w with j ∈ S, B' j) * (∏ j ∈ w with j ∉ S, A' j) :=
      Finset.prod_ite (s := w) (p := fun j ↦ j ∈ S) B' A'
    rw [hite]
    symm
    congr 1
    · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext x
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hx ↦ hSw hx
    · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext x
      simp [Finset.mem_sdiff]
  rw [← hsplit]
  ring

private lemma feat1D_sub_eq_indicator_Ico {φ ψj : ℝ → ℝ} (a b t : ℝ) (hab : a ≤ b) :
    feat1D φ ψj b t - feat1D φ ψj a t = (Ico a b).indicator (fun r ↦ (ψj r)⁻¹) t := by
  simp only [feat1D]
  by_cases hta : a ≤ t
  · by_cases htb : t < b
    · have hmem : t ∈ Ico a b := ⟨hta, htb⟩
      have hnb : ¬ b ≤ t := not_le.mpr htb
      rw [indicator_of_mem hmem, ite_eq_right_iff.mpr (fun h ↦ absurd h hnb),
        ite_eq_left_iff.mpr (fun h ↦ absurd hta h)]
      ring
    · have hbt : b ≤ t := le_of_not_gt htb
      have hnot : t ∉ Ico a b := fun h ↦ htb h.2
      rw [indicator_of_notMem hnot, ite_eq_left_iff.mpr (fun h ↦ absurd hbt h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hta h)]
      ring
  · have hlt : t < a := lt_of_not_ge hta
    have hnb : ¬ b ≤ t := not_le.mpr (lt_of_lt_of_le hlt hab)
    have hnot : t ∉ Ico a b := fun h ↦ hta h.1
    rw [indicator_of_notMem hnot, ite_eq_right_iff.mpr (fun h ↦ absurd h hnb),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hta)]
    ring

private lemma prod_indicator_Ico_eq_univ_pi {s : ℕ} {w : Finset (Fin s)} (ψ : Fin s → ℝ → ℝ)
    (a b t : w → ℝ) :
    (∏ j : w, (Ico (a j) (b j)).indicator (fun r ↦ (ψ j.1 r)⁻¹) (t j)) =
      (Set.univ.pi (fun j : w ↦ Ico (a j) (b j))).indicator
        (fun x ↦ ∏ j : w, (ψ j.1 (x j))⁻¹) t := by
  by_cases ht : t ∈ Set.univ.pi (fun j : w ↦ Ico (a j) (b j))
  · rw [indicator_of_mem ht]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact indicator_of_mem (f := fun r ↦ (ψ j.1 r)⁻¹) (mem_univ_pi.mp ht j)
  · rw [indicator_of_notMem ht]
    simp only [mem_univ_pi, not_forall] at ht
    obtain ⟨j₀, hj₀⟩ := ht
    exact Finset.prod_eq_zero (Finset.mem_univ j₀)
      (indicator_of_notMem (f := fun r ↦ (ψ j₀.1 r)⁻¹) hj₀)

private lemma sobolevFeature_alternating_not_subset {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    {w u : Finset (Fin s)} (hnot : ¬ w ⊆ u) (a b : w → ℝ) :
    (∑ S ∈ w.powerset, (-1 : ℝ) ^ (w.card - S.card) •
      sobolevFeatureComponent φ ψ γ u
        (fun j ↦ if hj : j ∈ w then if j ∈ S then b ⟨j, hj⟩ else a ⟨j, hj⟩ else 0)) = 0 := by
  classical
  obtain ⟨j₀, hj₀w, hj₀u⟩ := Finset.not_subset.mp hnot
  let pt : Finset (Fin s) → Fin s → ℝ := fun S j ↦
    if hj : j ∈ w then if j ∈ S then b ⟨j, hj⟩ else a ⟨j, hj⟩ else 0
  have hsplit : (∑ S ∈ w.powerset, (-1 : ℝ) ^ (w.card - S.card) •
        sobolevFeatureComponent φ ψ γ u (pt S)) =
      (∑ S ∈ w.powerset.filter (fun S ↦ j₀ ∉ S), (-1 : ℝ) ^ (w.card - S.card) •
        sobolevFeatureComponent φ ψ γ u (pt S)) +
      (∑ S ∈ w.powerset.filter (fun S ↦ j₀ ∈ S), (-1 : ℝ) ^ (w.card - S.card) •
        sobolevFeatureComponent φ ψ γ u (pt S)) :=
    (Finset.sum_filter_add_sum_filter_not w.powerset (fun S ↦ j₀ ∈ S) _).symm.trans
      (add_comm _ _)
  rw [hsplit, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun S _ ↦ insert j₀ S) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact ⟨Finset.insert_subset_iff.mpr ⟨hj₀w, hS.1⟩, Finset.mem_insert_self j₀ S⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 : j₀ ∉ S₁ := (Finset.mem_filter.mp hS₁).2
    have h2 : j₀ ∉ S₂ := (Finset.mem_filter.mp hS₂).2
    have her : (insert j₀ S₁).erase j₀ = (insert j₀ S₂).erase j₀ :=
      congrArg (fun T ↦ T.erase j₀) heq
    rwa [Finset.erase_insert h1, Finset.erase_insert h2] at her
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    refine ⟨T.erase j₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.erase_subset j₀ T).trans hT.1), Finset.notMem_erase j₀ T⟩,
      Finset.insert_erase hT.2⟩
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    have hcomp : sobolevFeatureComponent φ ψ γ u (pt (insert j₀ S)) =
        sobolevFeatureComponent φ ψ γ u (pt S) := by
      refine Lp.ext ?_
      filter_upwards [sobolevFeatureComponent_coeFn φ ψ γ u (pt (insert j₀ S)),
        sobolevFeatureComponent_coeFn φ ψ γ u (pt S)] with t ht1 ht2
      rw [ht1, ht2]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hjne : j.1 ≠ j₀ := fun h ↦ hj₀u (h ▸ j.2)
      have hpt : pt (insert j₀ S) j.1 = pt S j.1 := by
        simp [pt, hjne]
      rw [hpt]
    have hlt : S.card < w.card := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset hS.1]
      exact ⟨j₀, hj₀w, hS.2⟩
    have hcard : (insert j₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hS.2
    have hexp : w.card - S.card = (w.card - (insert j₀ S).card) + 1 := by omega
    rw [hcomp, hexp, pow_succ, mul_neg_one, neg_smul]

private lemma sobolevFeature_alternating_eq_box {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    (w : Finset (Fin s)) {a b : w → ℝ} (hab : ∀ j, a j ≤ b j) :
    (∑ S ∈ w.powerset, (-1 : ℝ) ^ (w.card - S.card) •
      sobolevFeatureComponent φ ψ γ w
        (fun j ↦ if hj : j ∈ w then if j ∈ S then b ⟨j, hj⟩ else a ⟨j, hj⟩ else 0)) =ᵐ[
      Measure.pi fun _ : w ↦ (volume : Measure ℝ)]
      fun t : w → ℝ ↦
        √(γ w) * (Set.univ.pi (fun j : w ↦ Ico (a j) (b j))).indicator
          (fun x ↦ ∏ j : w, (ψ j.1 (x j))⁻¹) t := by
  let μw : Measure (w → ℝ) := Measure.pi fun _ : w ↦ (volume : Measure ℝ)
  let pt : Finset (Fin s) → Fin s → ℝ := fun S j ↦
    if hj : j ∈ w then if j ∈ S then b ⟨j, hj⟩ else a ⟨j, hj⟩ else 0
  have hsum_coe := lp_coeFn_finset_sum w.powerset
    (fun S ↦ (-1 : ℝ) ^ (w.card - S.card) • sobolevFeatureComponent φ ψ γ w (pt S))
  have hmem : ∀ S ∈ w.powerset,
      (⇑((-1 : ℝ) ^ (w.card - S.card) • sobolevFeatureComponent φ ψ γ w (pt S)) : (w → ℝ) → ℝ)
        =ᵐ[μw] fun t : w → ℝ ↦
          (-1 : ℝ) ^ (w.card - S.card) * (√(γ w) *
            ∏ j : w, feat1D φ (ψ j.1) (if j.1 ∈ S then b j else a j) (t j)) := by
    intro S _
    filter_upwards [Lp.coeFn_smul ((-1 : ℝ) ^ (w.card - S.card))
        (sobolevFeatureComponent φ ψ γ w (pt S)),
      sobolevFeatureComponent_coeFn φ ψ γ w (pt S)] with t hsmul hcomp
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hcomp]
    congr 2
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [feat1D, pt, j.2]
  have hsum_all : ∀ᵐ t ∂μw, ∀ S ∈ w.powerset,
      ((-1 : ℝ) ^ (w.card - S.card) • sobolevFeatureComponent φ ψ γ w (pt S)) t =
        (-1 : ℝ) ^ (w.card - S.card) * (√(γ w) *
          ∏ j : w, feat1D φ (ψ j.1) (if j.1 ∈ S then b j else a j) (t j)) :=
    (ae_ball_iff w.powerset.countable_toSet).mpr hmem
  filter_upwards [hsum_coe, hsum_all] with t ht_sum ht_S
  rw [ht_sum]
  calc
    ∑ S ∈ w.powerset, ((-1 : ℝ) ^ (w.card - S.card) •
        sobolevFeatureComponent φ ψ γ w (pt S)) t
        = ∑ S ∈ w.powerset, (-1 : ℝ) ^ (w.card - S.card) * (√(γ w) *
            ∏ j : w, feat1D φ (ψ j.1) (if j.1 ∈ S then b j else a j) (t j)) :=
      Finset.sum_congr rfl fun S hS ↦ ht_S S hS
    _ = √(γ w) * ∑ S ∈ w.powerset, (-1 : ℝ) ^ (w.card - S.card) *
          ∏ j : w, (if j.1 ∈ S then feat1D φ (ψ j.1) (b j) (t j)
            else feat1D φ (ψ j.1) (a j) (t j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hite : (∏ j : w, feat1D φ (ψ j.1) (if j.1 ∈ S then b j else a j) (t j)) =
          ∏ j : w, (if j.1 ∈ S then feat1D φ (ψ j.1) (b j) (t j)
            else feat1D φ (ψ j.1) (a j) (t j)) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hjS : j.1 ∈ S <;> simp [hjS]
      rw [hite]
      ring
    _ = √(γ w) * ∏ j : w, (feat1D φ (ψ j.1) (b j) (t j) - feat1D φ (ψ j.1) (a j) (t j)) := by
      rw [← prod_sub_eq_alternating_sum w
        (fun j ↦ feat1D φ (ψ j.1) (a j) (t j))
        (fun j ↦ feat1D φ (ψ j.1) (b j) (t j))]
    _ = √(γ w) * ∏ j : w, (Ico (a j) (b j)).indicator (fun r ↦ (ψ j.1 r)⁻¹) (t j) := by
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ feat1D_sub_eq_indicator_Ico (a j) (b j) (t j) (hab j)
    _ = √(γ w) * (Set.univ.pi (fun j : w ↦ Ico (a j) (b j))).indicator
          (fun x ↦ ∏ j : w, (ψ j.1 (x j))⁻¹) t := by
      rw [prod_indicator_Ico_eq_univ_pi]

private lemma integrableOn_inv_prod_mul_Lp_box {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsPositiveWeight ψ] [StrongerCondition φ ψ] (w : Finset (Fin s)) (M : ℕ)
    (g : Lp ℝ 2 (Measure.pi fun _ : w ↦ (volume : Measure ℝ))) :
    IntegrableOn (fun t : w → ℝ ↦ (∏ j : w, (ψ j.1 (t j))⁻¹) * g t)
      (Set.univ.pi (fun _ : w ↦ Ico (-M : ℝ) M))
      (Measure.pi fun _ : w ↦ (volume : Measure ℝ)) := by
  let μw : Measure (w → ℝ) := Measure.pi fun _ : w ↦ (volume : Measure ℝ)
  let R₀ : Set (w → ℝ) := Set.univ.pi (fun _ : w ↦ Ico (-M : ℝ) M)
  let invProd : (w → ℝ) → ℝ := fun t ↦ ∏ j : w, (ψ j.1 (t j))⁻¹
  have h1D : ∀ j : w, Integrable (fun r : ℝ ↦ ((ψ j.1 r)⁻¹) ^ 2)
      ((volume : Measure ℝ).restrict (Ico (-M : ℝ) M)) := fun j ↦ by
    have hcc := (integrableOn_inv_sq_Icc (φ := φ) (ψ := ψ) j.1 (-M : ℝ) M).mono_set
      Ico_subset_Icc_self
    refine hcc.congr_fun (fun r _ ↦ ?_) measurableSet_Ico
    simp only [zpow_neg, zpow_two, sq, mul_inv]
  have hprod_int : Integrable (fun t : w → ℝ ↦ ∏ j : w, ((ψ j.1 (t j))⁻¹) ^ 2)
      (μw.restrict R₀) := by
    have hres : μw.restrict R₀ =
        Measure.pi (fun _ : w ↦ (volume : Measure ℝ).restrict (Ico (-M : ℝ) M)) := by
      change (Measure.pi fun _ : w ↦ (volume : Measure ℝ)).restrict R₀ = _
      rw [Measure.restrict_pi_pi]
    rw [hres]
    exact Integrable.fintype_prod_dep h1D
  have hinv_meas : Measurable invProd :=
    Finset.measurable_prod _ fun j _ ↦
      (IsPositiveWeight.measurable (ψ := ψ) j.1).inv.comp (measurable_pi_apply j)
  have hinv_mem : MemLp invProd 2 (μw.restrict R₀) := by
    rw [memLp_two_iff_integrable_sq hinv_meas.aestronglyMeasurable]
    refine hprod_int.congr (ae_of_all _ fun t ↦ ?_)
    dsimp [invProd]
    rw [← Finset.prod_pow]
  have hg_mem : MemLp g 2 (μw.restrict R₀) := (Lp.memLp g).restrict R₀
  have hsum_int : Integrable (fun t : w → ℝ ↦ (invProd t) ^ 2 + (g t) ^ 2) (μw.restrict R₀) :=
    hinv_mem.integrable_sq.add hg_mem.integrable_sq
  have hm : AEStronglyMeasurable (fun t : w → ℝ ↦ invProd t * g t) (μw.restrict R₀) :=
    hinv_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g).restrict
  refine hsum_int.mono' hm (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|invProd t| - |g t|), sq_abs (invProd t), sq_abs (g t),
    abs_mul (invProd t) (g t)]

private lemma ae_eq_zero_of_forall_box_integral_zero {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsPositiveWeight ψ] [StrongerCondition φ ψ] (w : Finset (Fin s))
    (g : Lp ℝ 2 (Measure.pi fun _ : w ↦ (volume : Measure ℝ)))
    (hbox : ∀ a b : w → ℝ,
      ∫ t in Set.univ.pi (fun j : w ↦ Ico (a j) (b j)),
        (∏ j : w, (ψ j.1 (t j))⁻¹) * g t
        ∂(Measure.pi fun _ : w ↦ (volume : Measure ℝ)) = 0) :
    g = 0 := by
  let μw : Measure (w → ℝ) := Measure.pi fun _ : w ↦ (volume : Measure ℝ)
  have hg_box : ∀ M : ℕ,
      (g : (w → ℝ) → ℝ) =ᵐ[μw.restrict (Set.univ.pi (fun _ : w ↦ Ico (-M : ℝ) M))] 0 := by
    intro M
    let R₀ : Set (w → ℝ) := Set.univ.pi (fun _ : w ↦ Ico (-M : ℝ) M)
    let μ₀ : Measure (w → ℝ) := μw.restrict R₀
    have hR₀_meas : MeasurableSet R₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
    have hR₀_fin : μw R₀ ≠ ∞ := by
      have hvol : μw R₀ = ∏ _ : w, (volume : Measure ℝ) (Ico (-M : ℝ) M) := by
        change (Measure.pi fun _ : w ↦ (volume : Measure ℝ)) R₀ = _
        exact Measure.pi_pi _ _
      rw [hvol]
      exact (ENNReal.prod_lt_top fun _ _ ↦ by
        rw [Real.volume_Ico]
        exact ENNReal.ofReal_lt_top).ne
    have hμ₀_fin : IsFiniteMeasure μ₀ := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hR₀_fin.lt_top⟩
    let gm : (w → ℝ) → ℝ := (Lp.aestronglyMeasurable g).mk g
    have hgm_meas : Measurable gm := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
    have hgm_ae : (g : (w → ℝ) → ℝ) =ᵐ[μ₀] gm :=
      ae_restrict_of_ae (Lp.aestronglyMeasurable g).ae_eq_mk
    let H : (w → ℝ) → ℝ := fun t ↦ (∏ j : w, (ψ j.1 (t j))⁻¹) * g t
    let H₀ : (w → ℝ) → ℝ := fun t ↦ (∏ j : w, (ψ j.1 (t j))⁻¹) * gm t
    have hH_meas : Measurable H₀ :=
      (Finset.measurable_prod _ fun j _ ↦
        (IsPositiveWeight.measurable (ψ := ψ) j.1).inv.comp (measurable_pi_apply j)).mul
        hgm_meas
    have hH_ae : H =ᵐ[μ₀] H₀ := by
      filter_upwards [hgm_ae] with t ht
      simp only [H, H₀, ht]
    have hH_int : Integrable H μ₀ := integrableOn_inv_prod_mul_Lp_box (φ := φ) w M g
    have hH₀_int : Integrable H₀ μ₀ := hH_int.congr hH_ae
    let Hpos : (w → ℝ) → ℝ := fun t ↦ max (H₀ t) 0
    let Hneg : (w → ℝ) → ℝ := fun t ↦ max (-H₀ t) 0
    have hHpos_meas : Measurable Hpos := hH_meas.max measurable_const
    have hHneg_meas : Measurable Hneg := hH_meas.neg.max measurable_const
    have hHpos_int : Integrable Hpos μ₀ := by
      refine hH₀_int.norm.mono' hHpos_meas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hHneg_int : Integrable Hneg μ₀ := by
      refine hH₀_int.norm.mono' hHneg_meas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    let μpos : Measure (w → ℝ) := μ₀.withDensity fun t ↦ ENNReal.ofReal (Hpos t)
    let μneg : Measure (w → ℝ) := μ₀.withDensity fun t ↦ ENNReal.ofReal (Hneg t)
    have hμpos_fin : IsFiniteMeasure μpos := by
      refine isFiniteMeasure_withDensity ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hHpos_int (ae_of_all _ fun t ↦ le_max_right _ _)]
      exact ENNReal.ofReal_ne_top
    have h_meas_eq_iff : ∀ S : Set (w → ℝ), MeasurableSet S →
        (μpos S = μneg S ↔ ∫ t in S, H₀ t ∂μ₀ = 0) := by
      intro S hS
      rw [withDensity_apply _ hS, withDensity_apply _ hS,
        ← ofReal_integral_eq_lintegral_ofReal hHpos_int.integrableOn
          (ae_of_all _ fun t ↦ le_max_right _ _),
        ← ofReal_integral_eq_lintegral_ofReal hHneg_int.integrableOn
          (ae_of_all _ fun t ↦ le_max_right _ _),
        ENNReal.ofReal_eq_ofReal_iff
          (setIntegral_nonneg hS fun t _ ↦ le_max_right _ _)
          (setIntegral_nonneg hS fun t _ ↦ le_max_right _ _)]
      have hsub : ∫ t in S, H₀ t ∂μ₀ =
          (∫ t in S, Hpos t ∂μ₀) - ∫ t in S, Hneg t ∂μ₀ := by
        rw [← integral_sub hHpos_int.integrableOn hHneg_int.integrableOn]
        refine setIntegral_congr_fun hS fun t _ ↦ ?_
        dsimp [Hpos, Hneg]
        rcases le_total (H₀ t) 0 with ht | ht
        · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]
          ring
        · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
          ring
      rw [hsub, sub_eq_zero]
    have h_zero_box : ∀ a b : w → ℝ,
        ∫ t in Set.univ.pi (fun j : w ↦ Ico (a j) (b j)), H₀ t ∂μ₀ = 0 := by
      intro a b
      let B : Set (w → ℝ) := Set.univ.pi (fun j : w ↦ Ico (a j) (b j))
      have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
      have hres_eq : μ₀.restrict B = μw.restrict (B ∩ R₀) := by
        dsimp [μ₀]
        rw [Measure.restrict_restrict hB_meas]
      have hcongr_box : ∫ t in B, H₀ t ∂μ₀ = ∫ t in B ∩ R₀, H t ∂μw := by
        rw [← hres_eq]
        exact (integral_congr_ae (ae_restrict_of_ae hH_ae)).symm
      have hinter_box : B ∩ R₀ =
          Set.univ.pi (fun j : w ↦ Ico (max (a j) (-M : ℝ)) (min (b j) M)) := by
        dsimp [B, R₀]
        rw [← Set.pi_inter_distrib]
        congr 1
        ext j t
        simp [Ico_inter_Ico]
      rw [hcongr_box, hinter_box]
      exact hbox (fun j ↦ max (a j) (-M : ℝ)) (fun j ↦ min (b j) M)
    let C : Set (Set ℝ) := {I : Set ℝ | ∃ l u : ℝ, l < u ∧ Ico l u = I}
    have hC_gen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace ℝ) :=
      (borel_eq_generateFrom_Ico ℝ).symm.trans BorelSpace.measurable_eq.symm
    have hC_pi : IsPiSystem C := isPiSystem_Ico (id : ℝ → ℝ) id
    have hC_span : IsCountablySpanning C := by
      refine ⟨fun n : ℕ ↦ Ico (-(n : ℝ) - 1) ((n : ℝ) + 1), fun n ↦
        ⟨-(n : ℝ) - 1, (n : ℝ) + 1, by linarith, rfl⟩, ?_⟩
      refine Set.iUnion_eq_univ_iff.mpr fun r ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt |r|
      have habs := abs_lt.mp hn
      exact ⟨n, by linarith, by linarith⟩
    have hgen_pi : MeasurableSpace.generateFrom (Set.pi univ '' Set.pi univ (fun _ : w ↦ C)) =
        MeasurableSpace.pi :=
      generateFrom_eq_pi (fun _ ↦ hC_gen) (fun _ ↦ hC_span)
    have hpi_sys : IsPiSystem (Set.pi univ '' Set.pi univ (fun _ : w ↦ C)) :=
      IsPiSystem.pi (fun _ ↦ hC_pi)
    have hμ_eq : μpos = μneg := by
      refine ext_of_generate_finite _ hgen_pi.symm hpi_sys ?_ ?_
      · rintro B ⟨s, hs, rfl⟩
        rw [mem_univ_pi] at hs
        have hB_meas : MeasurableSet (Set.univ.pi s) :=
          MeasurableSet.univ_pi fun j ↦ by
            obtain ⟨l, u, _, hlu⟩ := hs j
            rw [← hlu]
            exact measurableSet_Ico
        rw [h_meas_eq_iff _ hB_meas]
        choose l u _ hlu using hs
        have hB_eq : Set.univ.pi s = Set.univ.pi (fun j : w ↦ Ico (l j) (u j)) := by
          congr 1; funext j; exact (hlu j).symm
        rw [hB_eq]
        exact h_zero_box l u
      · rw [h_meas_eq_iff Set.univ MeasurableSet.univ]
        have huniv_int : ∫ t in (Set.univ : Set (w → ℝ)), H₀ t ∂μ₀ = ∫ t in R₀, H t ∂μw := by
          rw [setIntegral_univ]
          exact (integral_congr_ae hH_ae).symm
        rw [huniv_int]
        exact hbox (fun _ ↦ (-M : ℝ)) (fun _ ↦ M)
    have hH₀_ae_zero : H₀ =ᵐ[μ₀] 0 := by
      simpa only [Measure.restrict_univ] using
        ae_eq_zero_restrict_of_forall_setIntegral_eq_zero_real (μ := μ₀)
          (fun _ _ _ ↦ hH₀_int.integrableOn)
          (fun S hS _ ↦ (h_meas_eq_iff S hS).mp (by rw [hμ_eq]))
          MeasurableSet.univ (measure_ne_top μ₀ Set.univ)
    have hH_ae_zero : H =ᵐ[μ₀] 0 := hH_ae.trans hH₀_ae_zero
    filter_upwards [hH_ae_zero] with t ht
    change (∏ j : w, (ψ j.1 (t j))⁻¹) * g t = 0 at ht
    have hprod_ne : (∏ j : w, (ψ j.1 (t j))⁻¹) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero (IsPositiveWeight.pos j.1 (t j)).ne'
    exact (mul_eq_zero.mp ht).resolve_left hprod_ne
  refine Lp.ext ?_
  have hcover : (⋃ M : ℕ, Set.univ.pi (fun _ : w ↦ Ico (-M : ℝ) M)) = Set.univ := by
    refine Set.iUnion_eq_univ_iff.mpr fun t ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (∑ j : w, |t j| + 1)
    refine ⟨M, mem_univ_pi.mpr fun j ↦ ?_⟩
    have hj_lt : |t j| < M := by
      have hle : |t j| ≤ ∑ k : w, |t k| :=
        Finset.single_le_sum (fun k _ ↦ abs_nonneg (t k)) (Finset.mem_univ j)
      linarith
    have habs := abs_lt.mp hj_lt
    exact ⟨habs.1.le, habs.2⟩
  rw [Filter.EventuallyEq, ae_iff]
  have hzero_coe : (0 : Lp ℝ 2 μw) =ᵐ[μw] (0 : (w → ℝ) → ℝ) := Lp.coeFn_zero ℝ 2 μw
  have hsub : {t : w → ℝ | ¬ (g : (w → ℝ) → ℝ) t = (0 : Lp ℝ 2 μw) t} ⊆
      {t : w → ℝ | ¬ (g : (w → ℝ) → ℝ) t = 0} ∪
        {t : w → ℝ | ¬ (0 : Lp ℝ 2 μw) t = (0 : (w → ℝ) → ℝ) t} := by
    intro t ht
    by_cases h0 : (0 : Lp ℝ 2 μw) t = 0
    · exact Or.inl (fun hg ↦ ht (hg.trans h0.symm))
    · exact Or.inr h0
  refine measure_mono_null hsub (measure_union_null ?_ (ae_iff.mp hzero_coe))
  have hcov_null : {t : w → ℝ | ¬ (g : (w → ℝ) → ℝ) t = 0} =
      ⋃ M : ℕ, ({t : w → ℝ | ¬ (g : (w → ℝ) → ℝ) t = 0} ∩
        Set.univ.pi (fun _ : w ↦ Ico (-M : ℝ) M)) := by
    rw [← Set.inter_iUnion, hcover, Set.inter_univ]
  rw [hcov_null]
  refine measure_iUnion_null fun M ↦ ?_
  have hM_meas : MeasurableSet (Set.univ.pi (fun _ : w ↦ Ico (-M : ℝ) M)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  rw [← Measure.restrict_apply' hM_meas]
  exact ae_iff.mp (hg_box M)

/-- Orthogonality criterion in `SobolevFeatureSpace φ ψ γ`: if `G` is orthogonal to every
feature vector `sobolevFeatureVector φ ψ γ y`, then `G = 0`. -/
lemma eq_zero_of_inner_sobolevFeatureVector_eq_zero {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ]
    (G : SobolevFeatureSpace φ ψ γ)
    (hG : ∀ y : Fin s → ℝ, ⟪sobolevFeatureVector φ ψ γ y, G⟫_ℝ = 0) :
    G = 0 := by
  have hcard : ∀ k : ℕ, ∀ w : Finset (Fin s), s - w.card = k → G w = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hwk
      have hIH : ∀ u : Finset (Fin s), w.card < u.card → G u = 0 := by
        intro u hwu
        have hu_le : u.card ≤ s := by
          simpa only [Fintype.card_fin] using Finset.card_le_univ u
        exact ih (s - u.card) (by omega) u rfl
      refine ae_eq_zero_of_forall_box_integral_zero (φ := φ) (ψ := ψ) w (G w) fun a b ↦ ?_
      by_cases hab : ∀ j : w, a j ≤ b j
      · let pt : Finset (Fin s) → Fin s → ℝ := fun S j ↦
          if hj : j ∈ w then if j ∈ S then b ⟨j, hj⟩ else a ⟨j, hj⟩ else 0
        let D : SobolevFeatureSpace φ ψ γ :=
          ∑ S ∈ w.powerset, (-1 : ℝ) ^ (w.card - S.card) • sobolevFeatureVector φ ψ γ (pt S)
        have hDG : ⟪D, G⟫_ℝ = 0 := by
          dsimp [D]
          rw [sum_inner]
          refine Finset.sum_eq_zero fun S _ ↦ ?_
          rw [inner_smul_left, starRingEnd_apply, star_trivial, hG (pt S), mul_zero]
        have hDu : ∀ u : Finset (Fin s),
            D u = ∑ S ∈ w.powerset,
              (-1 : ℝ) ^ (w.card - S.card) • sobolevFeatureComponent φ ψ γ u (pt S) := by
          intro u
          dsimp [D]
          rw [piLp_finset_sum_apply]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [PiLp.smul_apply, sobolevFeatureVector_apply]
        have h_inner_sum : ⟪D, G⟫_ℝ = ⟪D w, G w⟫_ℝ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_eq_single w ?_ ?_
          · intro u _ huw
            by_cases hwu : w ⊆ u
            · have hlt : w.card < u.card :=
                Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hwu, huw.symm⟩)
              rw [hIH u hlt, inner_zero_right]
            · rw [hDu u, sobolevFeature_alternating_not_subset φ ψ γ hwu a b, inner_zero_left]
          · intro hw
            exact absurd (Finset.mem_univ w) hw
        have hDwG : ⟪D w, G w⟫_ℝ = 0 := h_inner_sum.symm.trans hDG
        let μw : Measure (w → ℝ) := Measure.pi fun _ : w ↦ (volume : Measure ℝ)
        let R : Set (w → ℝ) := Set.univ.pi (fun j : w ↦ Ico (a j) (b j))
        have hDw_ae : (D w : (w → ℝ) → ℝ) =ᵐ[μw] fun t : w → ℝ ↦
            √(γ w) * R.indicator (fun x ↦ ∏ j : w, (ψ j.1 (x j))⁻¹) t := by
          rw [hDu w]
          exact sobolevFeature_alternating_eq_box φ ψ γ w hab
        have h_int_eq : ⟪D w, G w⟫_ℝ =
            √(γ w) * ∫ t in R, (∏ j : w, (ψ j.1 (t j))⁻¹) * (G w) t ∂μw := by
          rw [MeasureTheory.L2.inner_def]
          have hcongr : (fun t : w → ℝ ↦ ⟪(D w) t, (G w) t⟫_ℝ) =ᵐ[μw]
              fun t : w → ℝ ↦ √(γ w) * R.indicator
                (fun x ↦ (∏ j : w, (ψ j.1 (x j))⁻¹) * (G w) x) t := by
            filter_upwards [hDw_ae] with t ht
            rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, ht]
            by_cases hmem : t ∈ R
            · simp only [indicator_of_mem hmem]
              ring
            · simp only [indicator_of_notMem hmem, mul_zero]
          rw [integral_congr_ae hcongr, integral_const_mul,
            integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)]
        rw [h_int_eq] at hDwG
        have hsqrt_ne : √(γ w) ≠ 0 := (Real.sqrt_pos.mpr (IsPositiveWeights.pos (γ := γ) w)).ne'
        exact (mul_eq_zero.mp hDwG).resolve_left hsqrt_ne
      · push Not at hab
        obtain ⟨j₀, hj₀⟩ := hab
        have hempty : Set.univ.pi (fun j : w ↦ Ico (a j) (b j)) = ∅ := by
          ext t
          simp only [mem_univ_pi, mem_empty_iff_false, iff_false, not_forall]
          exact ⟨j₀, fun h ↦ absurd (h.1.trans_lt h.2) (not_lt.mpr hj₀.le)⟩
        rw [hempty, setIntegral_empty]
  exact PiLp.ext fun w ↦ hcard (s - w.card) w rfl

/-- Density of the linear span of reproducing feature vectors in `SobolevFeatureSpace φ ψ γ`. -/
theorem dense_span_sobolevFeatureVector {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    Submodule.topologicalClosure
      (Submodule.span ℝ {sobolevFeatureVector φ ψ γ y | y : Fin s → ℝ}) = ⊤ := by
  refine Submodule.orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr fun G hG ↦ ?_)
  refine eq_zero_of_inner_sobolevFeatureVector_eq_zero φ ψ γ G fun y ↦ ?_
  refine Submodule.inner_right_of_mem_orthogonal ?_ hG
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨y, rfl⟩)

/-! ### Part 3: Isometric Isomorphism Between `WeightedSobolevSpace` and `SobolevFeatureSpace` -/

private lemma inner_H0_eq {X : Type*} (K : Matrix X X (ℝ →L[ℝ] ℝ)) [Fact K.PosSemidef]
    (f g : RKHS.H₀ K) :
    ⟪f, g⟫_ℝ = f.sum fun ⟨y, u⟩ z ↦ g.sum fun ⟨x, v⟩ w ↦ star z * w * ⟪K x y u, v⟫_ℝ :=
  rfl

private def toWeightedSobolevH0 {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    RKHS.H₀ (sobolevKernelMatrix φ ψ γ) →ₗᵢ[ℝ] WeightedSobolevSpace φ ψ γ where
  toLinearMap := Finsupp.linearCombination ℝ
    fun xv : (Fin s → ℝ) × ℝ ↦ RKHS.kerFun (WeightedSobolevSpace φ ψ γ) xv.1 xv.2
  norm_map' f := by
    let _ : Fact (sobolevKernelMatrix φ ψ γ).PosSemidef :=
      factPosSemidefSobolevKernelMatrix φ ψ γ
    rw [norm_eq_sqrt_re_inner (𝕜 := ℝ), norm_eq_sqrt_re_inner (𝕜 := ℝ)]
    congr 2
    rw [Finsupp.linearCombination_apply, inner_H0_eq, Finsupp.sum, sum_inner]
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun xv _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun yw _ ↦ ?_
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [← RKHS.kernel_inner, kernel_weightedSobolevSpace]
    ring

private def toSobolevFeatureSpaceH0 {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    RKHS.H₀ (sobolevKernelMatrix φ ψ γ) →ₗᵢ[ℝ] SobolevFeatureSpace φ ψ γ where
  toLinearMap := Finsupp.linearCombination ℝ
    fun xv : (Fin s → ℝ) × ℝ ↦ xv.2 • sobolevFeatureVector φ ψ γ xv.1
  norm_map' f := by
    let _ : Fact (sobolevKernelMatrix φ ψ γ).PosSemidef :=
      factPosSemidefSobolevKernelMatrix φ ψ γ
    rw [norm_eq_sqrt_re_inner (𝕜 := ℝ), norm_eq_sqrt_re_inner (𝕜 := ℝ)]
    congr 2
    rw [Finsupp.linearCombination_apply, inner_H0_eq, Finsupp.sum, sum_inner]
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun xv _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun yw _ ↦ ?_
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [inner_sobolevFeatureVector_eq_kernel, sobolevKernelMatrix_apply,
      RCLike.inner_apply, starRingEnd_apply, star_trivial, sobolevKernel_symm φ ψ γ xv.1 yw.1]
    ring

private def equivFromCompletion {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →ₗᵢ[ℝ] F) (hdense : Dense (Set.range T)) :
    UniformSpace.Completion E ≃ₗᵢ[ℝ] F :=
  LinearIsometryEquiv.ofSurjective T.fromCompletion <| by
    have h_sub : Set.range T ⊆ Set.range ⇑T.fromCompletion := by
      rintro _ ⟨f, rfl⟩
      exact ⟨f, UniformSpace.Completion.extension_coe T.isometry.uniformContinuous f⟩
    rw [← Set.range_eq_univ,
      ← T.fromCompletion.isometry.isClosedEmbedding.isClosed_range.closure_eq,
      (hdense.mono h_sub).closure_eq]

private def equivWeightedSobolev {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    UniformSpace.Completion (RKHS.H₀ (sobolevKernelMatrix φ ψ γ)) ≃ₗᵢ[ℝ]
      WeightedSobolevSpace φ ψ γ :=
  equivFromCompletion (toWeightedSobolevH0 φ ψ γ) <| by
    have hrange : Set.range (toWeightedSobolevH0 φ ψ γ) =
        (Submodule.span ℝ
          {RKHS.kerFun (WeightedSobolevSpace φ ψ γ) x v |
            (x : Fin s → ℝ) (v : ℝ)} : Set (WeightedSobolevSpace φ ψ γ)) := by
      change Set.range (toWeightedSobolevH0 φ ψ γ).toLinearMap = _
      rw [← LinearMap.coe_range]
      simp only [toWeightedSobolevH0, Finsupp.range_linearCombination]
      congr 2
      ext f
      exact ⟨fun ⟨⟨x, v⟩, h⟩ ↦ ⟨x, v, h⟩, fun ⟨x, v, h⟩ ↦ ⟨(x, v), h⟩⟩
    rw [hrange]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (RKHS.kerFun_dense (𝕜 := ℝ) (H := WeightedSobolevSpace φ ψ γ))

private def equivFeatureSpace {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    UniformSpace.Completion (RKHS.H₀ (sobolevKernelMatrix φ ψ γ)) ≃ₗᵢ[ℝ]
      SobolevFeatureSpace φ ψ γ :=
  equivFromCompletion (toSobolevFeatureSpaceH0 φ ψ γ) <| by
    have hspan_eq :
        Submodule.span ℝ (Set.range fun xv : (Fin s → ℝ) × ℝ ↦
          xv.2 • sobolevFeatureVector φ ψ γ xv.1) =
        Submodule.span ℝ {sobolevFeatureVector φ ψ γ y | y : Fin s → ℝ} := by
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨⟨y, v⟩, rfl⟩
        exact Submodule.smul_mem _ v (Submodule.subset_span ⟨y, rfl⟩)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨y, rfl⟩
        refine Submodule.subset_span ⟨(y, 1), ?_⟩
        simp
    have hrange : Set.range (toSobolevFeatureSpaceH0 φ ψ γ) =
        (Submodule.span ℝ {sobolevFeatureVector φ ψ γ y | y : Fin s → ℝ} :
          Set (SobolevFeatureSpace φ ψ γ)) := by
      change Set.range (toSobolevFeatureSpaceH0 φ ψ γ).toLinearMap = _
      rw [← LinearMap.coe_range]
      simp only [toSobolevFeatureSpaceH0, Finsupp.range_linearCombination]
      exact congrArg (SetLike.coe) hspan_eq
    rw [hrange]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (dense_span_sobolevFeatureVector φ ψ γ)

/-- Canonical isometric isomorphism between the weighted unanchored Sobolev space
`WeightedSobolevSpace φ ψ γ` and the explicit `L^2` feature space `SobolevFeatureSpace φ ψ γ`. -/
@[nolint defsWithUnderscore]
def sobolevFeatureEquiv {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    WeightedSobolevSpace φ ψ γ ≃ₗᵢ[ℝ] SobolevFeatureSpace φ ψ γ :=
  (equivWeightedSobolev φ ψ γ).symm.trans (equivFeatureSpace φ ψ γ)

/-- `sobolevFeatureEquiv` sends the RKHS kernel function `RKHS.kerFun` at `(y, v)` to the
scaled explicit feature vector `v • sobolevFeatureVector φ ψ γ y`. -/
theorem sobolevFeatureEquiv_kerFun {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] (y : Fin s → ℝ) (v : ℝ) :
    sobolevFeatureEquiv (RKHS.kerFun (WeightedSobolevSpace φ ψ γ) y v) =
      v • sobolevFeatureVector φ ψ γ y := by
  let x₀ : RKHS.H₀ (sobolevKernelMatrix φ ψ γ) := Finsupp.single (y, v) 1
  have h1 : equivWeightedSobolev φ ψ γ (x₀ : WeightedSobolevSpace φ ψ γ) =
      RKHS.kerFun (WeightedSobolevSpace φ ψ γ) y v := by
    have hext : equivWeightedSobolev φ ψ γ (x₀ : WeightedSobolevSpace φ ψ γ) =
        toWeightedSobolevH0 φ ψ γ x₀ :=
      UniformSpace.Completion.extension_coe
        (toWeightedSobolevH0 φ ψ γ).isometry.uniformContinuous x₀
    rw [hext]
    simp [toWeightedSobolevH0, x₀]
  have h2 : equivFeatureSpace φ ψ γ (x₀ : WeightedSobolevSpace φ ψ γ) =
      v • sobolevFeatureVector φ ψ γ y := by
    have hext : equivFeatureSpace φ ψ γ (x₀ : WeightedSobolevSpace φ ψ γ) =
        toSobolevFeatureSpaceH0 φ ψ γ x₀ :=
      UniformSpace.Completion.extension_coe
        (toSobolevFeatureSpaceH0 φ ψ γ).isometry.uniformContinuous x₀
    rw [hext]
    simp [toSobolevFeatureSpaceH0, x₀]
  rw [sobolevFeatureEquiv, LinearIsometryEquiv.trans_apply, ← h1,
    LinearIsometryEquiv.symm_apply_apply, h2]

/-- Reproducing inner-product identity under `sobolevFeatureEquiv`:
`⟪sobolevFeatureVector φ ψ γ y, sobolevFeatureEquiv f⟫_ℝ = f y`. -/
theorem inner_sobolevFeatureVector_sobolevFeatureEquiv {s : ℕ} {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ]
    (f : WeightedSobolevSpace φ ψ γ) (y : Fin s → ℝ) :
    ⟪sobolevFeatureVector φ ψ γ y, sobolevFeatureEquiv f⟫_ℝ = f y := by
  have hker : sobolevFeatureVector φ ψ γ y =
      sobolevFeatureEquiv (RKHS.kerFun (WeightedSobolevSpace φ ψ γ) y 1) := by
    rw [sobolevFeatureEquiv_kerFun, one_smul]
  rw [hker, LinearIsometryEquiv.inner_map_map, RKHS.kerFun_inner, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, mul_one]

/-- Exact Hilbert-norm decomposition of `f : WeightedSobolevSpace φ ψ γ` across subsets
`u : Finset (Fin s)` in `SobolevFeatureSpace φ ψ γ`. -/
theorem norm_sq_weightedSobolevSpace_eq {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] (f : WeightedSobolevSpace φ ψ γ) :
    ‖f‖ ^ 2 = ∑ u : Finset (Fin s), ‖sobolevFeatureEquiv f u‖ ^ 2 := by
  rw [← (sobolevFeatureEquiv (φ := φ) (ψ := ψ) (γ := γ)).norm_map f,
    PiLp.norm_sq_eq_of_L2]

/-! ### Part 4: Smooth Embedding with Exact Norm Preservation -/

/-- Smooth functions satisfying `IsMixedSmoothReal`, `IsAnovaIntegrable`, and `L^2`
weighted mixed-partial integrability belong to `WeightedSobolevSpace φ ψ γ` with exact
equality `‖F‖^2 = sobolevDerivNormSq φ ψ γ f`. -/
theorem exists_weightedSobolevSpace_of_anova_reproducing {s : ℕ} (φ : ℝ → ℝ)
    (ψ : Fin s → ℝ → ℝ) (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] {f : (Fin s → ℝ) → ℝ}
    (hf_smooth : IsMixedSmoothReal f) (hf_int : IsAnovaIntegrable φ f)
    (hf_meas : ∀ u : Finset (Fin s), AEStronglyMeasurable (sobolevMixedMean φ u f) volume)
    (hf_norm_int : ∀ u : Finset (Fin s),
      Integrable (fun tu : u → ℝ ↦
        (sobolevMixedMean φ u f tu) ^ 2 * ∏ j : u, (ψ j.1 (tu j)) ^ 2)) :
    ∃ F : WeightedSobolevSpace φ ψ γ,
      (∀ y : Fin s → ℝ, F y = f y) ∧ ‖F‖ ^ 2 = sobolevDerivNormSq φ ψ γ f := by
  let μu : ∀ u : Finset (Fin s), Measure (u → ℝ) := fun u ↦
    Measure.pi fun _ : u ↦ (volume : Measure ℝ)
  let g : ∀ u : Finset (Fin s), (u → ℝ) → ℝ := fun u tu ↦
    (√(γ u))⁻¹ * sobolevMixedMean φ u f tu * ∏ j : u, ψ j.1 (tu j)
  have hg_mem : ∀ u : Finset (Fin s), MemLp (g u) 2 (μu u) := by
    intro u
    have hψ_meas : Measurable (fun tu : u → ℝ ↦ ∏ j : u, ψ j.1 (tu j)) :=
      Finset.measurable_prod _ fun j _ ↦
        (IsPositiveWeight.measurable (ψ := ψ) j.1).comp (measurable_pi_apply j)
    have hmeas : AEStronglyMeasurable (g u) (μu u) :=
      (aestronglyMeasurable_const.mul (hf_meas u)).mul hψ_meas.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmeas]
    have hsq_eq : (fun tu : u → ℝ ↦ (g u tu) ^ 2) =
        fun tu : u → ℝ ↦
          (γ u)⁻¹ * ((sobolevMixedMean φ u f tu) ^ 2 * ∏ j : u, (ψ j.1 (tu j)) ^ 2) := by
      ext tu
      dsimp [g]
      have hsqrt : (√(γ u)) ^ 2 = γ u := Real.sq_sqrt (IsPositiveWeights.pos (γ := γ) u).le
      calc
        ((√(γ u))⁻¹ * sobolevMixedMean φ u f tu * ∏ j : u, ψ j.1 (tu j)) ^ 2
            = ((√(γ u))⁻¹) ^ 2 * (sobolevMixedMean φ u f tu) ^ 2 *
                (∏ j : u, ψ j.1 (tu j)) ^ 2 := by ring
        _ = (γ u)⁻¹ * ((sobolevMixedMean φ u f tu) ^ 2 * ∏ j : u, (ψ j.1 (tu j)) ^ 2) := by
          rw [inv_pow, hsqrt, Finset.prod_pow]
          ring
    rw [hsq_eq]
    exact (hf_norm_int u).const_mul (γ u)⁻¹
  let G : SobolevFeatureSpace φ ψ γ := WithLp.toLp 2 (fun u ↦ (hg_mem u).toLp (g u))
  let F : WeightedSobolevSpace φ ψ γ := (sobolevFeatureEquiv (φ := φ) (ψ := ψ) (γ := γ)).symm G
  have hGF : sobolevFeatureEquiv F = G :=
    (sobolevFeatureEquiv (φ := φ) (ψ := ψ) (γ := γ)).apply_symm_apply G
  refine ⟨F, ?_, ?_⟩
  · intro y
    rw [← inner_sobolevFeatureVector_sobolevFeatureEquiv F y, hGF, PiLp.inner_apply]
    have hterm : ∀ u : Finset (Fin s),
        ⟪sobolevFeatureVector φ ψ γ y u, G u⟫_ℝ =
          ∫ tu : u → ℝ, sobolevMixedMean φ u f tu *
            ∏ j : u, (cdf (densityMeasure φ) (tu j) - if y j.1 ≤ tu j then 1 else 0)
            ∂(μu u) := by
      intro u
      rw [sobolevFeatureVector_apply, MeasureTheory.L2.inner_def]
      have hGu : (G u : (u → ℝ) → ℝ) =ᵐ[μu u] g u := (hg_mem u).coeFn_toLp
      have hku : (sobolevFeatureComponent φ ψ γ u y : (u → ℝ) → ℝ) =ᵐ[μu u]
          fun tu : u → ℝ ↦ √(γ u) * ∏ j : u,
            (cdf (densityMeasure φ) (tu j) - if y j.1 ≤ tu j then 1 else 0) / ψ j.1 (tu j) :=
        sobolevFeatureComponent_coeFn φ ψ γ u y
      refine integral_congr_ae ?_
      filter_upwards [hGu, hku] with tu hGtu hktu
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hGtu, hktu]
      have hsqrt_ne : √(γ u) ≠ 0 := (Real.sqrt_pos.mpr (IsPositiveWeights.pos (γ := γ) u)).ne'
      have hprod_cancel :
          (∏ j : u, (cdf (densityMeasure φ) (tu j) - if y j.1 ≤ tu j then 1 else 0) /
              ψ j.1 (tu j)) *
            (∏ j : u, ψ j.1 (tu j)) =
          ∏ j : u, (cdf (densityMeasure φ) (tu j) - if y j.1 ≤ tu j then 1 else 0) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        exact div_mul_cancel₀ _ (IsPositiveWeight.pos (ψ := ψ) j.1 (tu j)).ne'
      dsimp [g]
      calc
        ((√(γ u))⁻¹ * sobolevMixedMean φ u f tu * ∏ j : u, ψ j.1 (tu j)) *
          (√(γ u) * ∏ j : u,
            (cdf (densityMeasure φ) (tu j) - if y j.1 ≤ tu j then 1 else 0) / ψ j.1 (tu j))
            = (√(γ u) * (√(γ u))⁻¹) * sobolevMixedMean φ u f tu *
                ((∏ j : u, (cdf (densityMeasure φ) (tu j) - if y j.1 ≤ tu j then 1 else 0) /
                    ψ j.1 (tu j)) *
                  (∏ j : u, ψ j.1 (tu j))) := by ring
        _ = sobolevMixedMean φ u f tu *
              ∏ j : u, (cdf (densityMeasure φ) (tu j) - if y j.1 ≤ tu j then 1 else 0) := by
          rw [mul_inv_cancel₀ hsqrt_ne, one_mul, hprod_cancel]
    simp_rw [hterm]
    exact (anova_reproducing φ hf_smooth hf_int y).symm
  · rw [norm_sq_weightedSobolevSpace_eq F, hGF, sobolevDerivNormSq_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hnorm : ‖G u‖ ^ 2 = ⟪G u, G u⟫_ℝ := (real_inner_self_eq_norm_sq (G u)).symm
    rw [hnorm, MeasureTheory.L2.inner_def]
    have hGu : (G u : (u → ℝ) → ℝ) =ᵐ[μu u] g u := (hg_mem u).coeFn_toLp
    have hcongr : (fun tu : u → ℝ ↦ ⟪(G u) tu, (G u) tu⟫_ℝ) =ᵐ[μu u]
        fun tu : u → ℝ ↦
          (γ u)⁻¹ * ((sobolevMixedMean φ u f tu) ^ 2 * ∏ j : u, (ψ j.1 (tu j)) ^ 2) := by
      filter_upwards [hGu] with tu hGtu
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hGtu]
      dsimp [g]
      have hsqrt : (√(γ u)) ^ 2 = γ u := Real.sq_sqrt (IsPositiveWeights.pos (γ := γ) u).le
      calc
        ((√(γ u))⁻¹ * sobolevMixedMean φ u f tu * ∏ j : u, ψ j.1 (tu j)) *
          ((√(γ u))⁻¹ * sobolevMixedMean φ u f tu * ∏ j : u, ψ j.1 (tu j))
            = ((√(γ u))⁻¹) ^ 2 * (sobolevMixedMean φ u f tu) ^ 2 *
                (∏ j : u, ψ j.1 (tu j)) ^ 2 := by ring
        _ = (γ u)⁻¹ * ((sobolevMixedMean φ u f tu) ^ 2 * ∏ j : u, (ψ j.1 (tu j)) ^ 2) := by
          rw [inv_pow, hsqrt, Finset.prod_pow]
          ring
    rw [integral_congr_ae hcongr, integral_const_mul]
    rfl

end Papers.arxiv_2503_05334
