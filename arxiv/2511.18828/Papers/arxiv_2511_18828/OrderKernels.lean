module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, "Solving a Research Problem
   in Mathematical Statistics with AI Assistance", arXiv:2511.18828v3,
   https://arxiv.org/abs/2511.18828v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18828.Defs
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Order-`l` Kernels, Taylor Remainder Bounds, and Uniform Hölder Density Sup-Norm Bounds

Analytical building blocks for multivariate KDE (`arXiv:2511.18828`): `kdeEstimator`,
`IsOrderKernel`, `exists_isOrderKernel`, `abs_sub_taylorSum_le_of_isHolderSmooth`,
`holderDensityBound`, `isHolderSmooth_density_le_holderDensityBound`,
`eminimaxRisk_le_holderDensityBound_sq`, and `eminimaxRisk_ne_top`.
-/

public section

namespace Papers.arxiv_2511_18828

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Nat Matrix

/-- The multivariate kernel density estimator (KDE) with kernel `K` and bandwidth `h` evaluated
at `x₀` from observations `X : Fin n → EuclideanSpace ℝ (Fin p)`. -/
noncomputable def kdeEstimator (p n : ℕ) (K : EuclideanSpace ℝ (Fin p) → ℝ) (h : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (x₀ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - X i))

lemma kdeEstimator_def (p n : ℕ) (K : EuclideanSpace ℝ (Fin p) → ℝ) (h : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (x₀ : EuclideanSpace ℝ (Fin p)) :
    kdeEstimator p n K h X x₀ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - X i)) := by rfl

/-- Borel measurability of the multivariate KDE in the sample `X`. -/
lemma measurable_kdeEstimator (p n : ℕ) {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK : Measurable K)
    (h : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦ kdeEstimator p n K h X x₀) := by
  unfold kdeEstimator
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
  exact Measurable.const_mul
    (hK.comp ((measurable_const.sub (measurable_pi_apply i)).const_smul h⁻¹)) _

/-- A kernel `K : EuclideanSpace ℝ (Fin p) → ℝ` is an order-`l` kernel if it is `C^1`,
compactly supported, integrates to `1`, and annihilates every homogeneous multilinear form of
degree `1 ≤ m ≤ l`. -/
@[expose] def IsOrderKernel {p : ℕ} (l : ℕ) (K : EuclideanSpace ℝ (Fin p) → ℝ) : Prop :=
  ContDiff ℝ 1 K ∧ HasCompactSupport K ∧ ∫ u, K u = 1 ∧
    ∀ (m : ℕ), 1 ≤ m → m ≤ l → ∀ (T : EuclideanSpace ℝ (Fin p) [×m]→L[ℝ] ℝ),
      ∫ u, K u * T (fun _ ↦ u) = 0

lemma isOrderKernel_iff {p : ℕ} {l : ℕ} {K : EuclideanSpace ℝ (Fin p) → ℝ} :
    IsOrderKernel l K ↔
      ContDiff ℝ 1 K ∧ HasCompactSupport K ∧ ∫ u, K u = 1 ∧
        ∀ (m : ℕ), 1 ≤ m → m ≤ l → ∀ (T : EuclideanSpace ℝ (Fin p) [×m]→L[ℝ] ℝ),
          ∫ u, K u * T (fun _ ↦ u) = 0 := Iff.rfl

private noncomputable def stdBump1D : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
private noncomputable def stdBumpDensity1D : ℝ → ℝ := stdBump1D.normed volume

private lemma exists_orderKernel_1d (l : ℕ) :
    ∃ k₁ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) k₁ ∧ HasCompactSupport k₁ ∧
      ∫ t : ℝ, k₁ t = 1 ∧ ∀ m : ℕ, 1 ≤ m → m ≤ l → ∫ t : ℝ, k₁ t * t ^ m = 0 := by
  let a : Fin (l + 1) → ℝ := fun j ↦ (j : ℝ) + 1
  have ha_pos : ∀ j, 0 < a j := fun j ↦ by dsimp [a]; positivity
  let V : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ := (Matrix.vandermonde a)ᵀ
  have hV_det : IsUnit V.det := isUnit_iff_ne_zero.mpr <| by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ h ↦ Fin.ext (by simpa [a] using h)
  let rhs : Fin (l + 1) → ℝ := fun m ↦ if (m : ℕ) = 0 then 1 else 0
  let w : Fin (l + 1) → ℝ := V⁻¹ *ᵥ rhs
  have hw_eq : ∀ m : Fin (l + 1), ∑ j, w j * a j ^ (m : ℕ) = rhs m := fun m ↦ by
    have hmul : V *ᵥ w = rhs := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV_det, Matrix.one_mulVec]
    simpa [V, Matrix.mulVec, dotProduct, mul_comm] using congrFun hmul m
  let k₁ : ℝ → ℝ := fun t ↦ ∑ j : Fin (l + 1), w j * ((a j)⁻¹ * stdBumpDensity1D ((a j)⁻¹ * t))
  have hφ_diff : ∀ j, ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ (a j)⁻¹ * stdBumpDensity1D ((a j)⁻¹ * t)) := fun j ↦
    contDiff_const.mul (stdBump1D.contDiff_normed.comp (contDiff_const.mul contDiff_id))
  have hφ_supp : ∀ j, HasCompactSupport (fun t : ℝ ↦ stdBumpDensity1D ((a j)⁻¹ * t)) :=
    fun j ↦ (stdBump1D.hasCompactSupport_normed (μ := volume)).comp_homeomorph
      (Homeomorph.mulLeft₀ (a j)⁻¹ (inv_ne_zero (ha_pos j).ne'))
  have hmom : ∀ m : ℕ, m ≤ l → ∫ t : ℝ, k₁ t * t ^ m =
      (if m = 0 then 1 else 0) * ∫ s : ℝ, stdBumpDensity1D s * s ^ m := fun m hm ↦ by
    have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin (l + 1))),
        Integrable (fun t : ℝ ↦ w j * ((a j)⁻¹ * stdBumpDensity1D ((a j)⁻¹ * t)) * t ^ m) :=
      fun j _ ↦ ((continuous_const.mul (hφ_diff j).continuous).mul
        (continuous_pow m)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hφ_supp j) fun t ht ↦
            subset_tsupport _ (by intro h; apply ht; simp [h]))
    rw [show (fun t : ℝ ↦ k₁ t * t ^ m) =
        fun t ↦ ∑ j, w j * ((a j)⁻¹ * stdBumpDensity1D ((a j)⁻¹ * t)) * t ^ m from
          funext fun t ↦ by simp [k₁, Finset.sum_mul], MeasureTheory.integral_finsetSum _ hint_j]
    have hterm : ∀ j, ∫ t : ℝ, w j * ((a j)⁻¹ * stdBumpDensity1D ((a j)⁻¹ * t)) * t ^ m =
        (w j * a j ^ m) * ∫ s : ℝ, stdBumpDensity1D s * s ^ m := fun j ↦ by
      have ha_ne : (a j)⁻¹ ≠ 0 := inv_ne_zero (ha_pos j).ne'
      let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (a j)⁻¹ ha_ne
      rw [show (fun t : ℝ ↦ w j * ((a j)⁻¹ * stdBumpDensity1D ((a j)⁻¹ * t)) * t ^ m) =
          fun t ↦ (w j * (a j)⁻¹) * (stdBumpDensity1D ((a j)⁻¹ * t) * t ^ m) from
            funext fun _ ↦ by ring, integral_const_mul,
        show ∫ t : ℝ, stdBumpDensity1D ((a j)⁻¹ * t) * t ^ m =
            ∫ s : ℝ, stdBumpDensity1D s * (a j * s) ^ m ∂(volume.map e.toMeasurableEquiv) by
          rw [integral_map_equiv e.toMeasurableEquiv]
          exact integral_congr_ae (ae_of_all _ fun t ↦ by
            change stdBumpDensity1D ((a j)⁻¹ * t) * t ^ m =
              stdBumpDensity1D ((a j)⁻¹ * t) * (a j * ((a j)⁻¹ * t)) ^ m
            congr 2; rw [← mul_assoc, mul_inv_cancel₀ (ha_pos j).ne', one_mul]),
        show volume.map (e.toMeasurableEquiv : ℝ → ℝ) = ENNReal.ofReal |(a j)⁻¹|⁻¹ • volume by
          change volume.map ((a j)⁻¹ • ·) = _
          rw [Measure.map_addHaar_smul volume ha_ne, Module.finrank_self, pow_one, abs_inv],
        integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)),
        abs_of_pos (inv_pos.mpr (ha_pos j)), inv_inv, smul_eq_mul,
        show (∫ s : ℝ, stdBumpDensity1D s * (a j * s) ^ m) =
          a j ^ m * ∫ s : ℝ, stdBumpDensity1D s * s ^ m by
          rw [← integral_const_mul]; exact congrArg _ (funext fun s ↦ by rw [mul_pow]; ring),
        ← mul_assoc, ← mul_assoc, mul_assoc (w j), inv_mul_cancel₀ (ha_pos j).ne', mul_one]
    simp_rw [hterm, ← Finset.sum_mul]
    exact congrArg (· * ∫ s : ℝ, stdBumpDensity1D s * s ^ m) (hw_eq ⟨m, Nat.lt_succ_of_le hm⟩)
  have hk₁_supp : HasCompactSupport k₁ := by
    rw [show k₁ = ∑ j : Fin (l + 1),
        fun t ↦ w j * ((a j)⁻¹ * stdBumpDensity1D ((a j)⁻¹ * t)) from by ext t; simp [k₁]]
    exact HasCompactSupport.finset_sum fun j _ ↦
      HasCompactSupport.of_support_subset_isCompact (hφ_supp j) fun t ht ↦
        subset_tsupport _ fun h ↦ ht (by simp [h])
  refine ⟨k₁, ContDiff.sum fun j _ ↦ contDiff_const.mul (hφ_diff j), hk₁_supp, ?_,
    fun m hm1 hml ↦ by
      rw [hmom m hml, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_mul]⟩
  have h0 := hmom 0 (Nat.zero_le l)
  simp only [pow_zero, mul_one, ite_true, one_mul] at h0
  rw [h0, stdBumpDensity1D, stdBump1D.integral_normed]

private lemma integral_prod_euclideanSpace' {p : ℕ} (g : Fin p → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin p), ∏ i : Fin p, g i (x i) = ∏ i : Fin p, ∫ t : ℝ, g i t := by
  change ∫ x : WithLp 2 (Fin p → ℝ),
    ∏ i, g i ((MeasurableEquiv.toLp 2 (Fin p → ℝ)).symm x i) = ∏ i, ∫ t : ℝ, g i t
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin p)).integral_comp'
    (fun y : Fin p → ℝ ↦ ∏ i : Fin p, g i (y i))]
  exact integral_fintype_prod_volume_eq_prod g

/-- Existence of a `C^1` compactly supported order-`l` kernel on `EuclideanSpace ℝ (Fin p)` for
every dimension `p : ℕ` and integer order `l : ℕ`. -/
theorem exists_isOrderKernel (p l : ℕ) :
    ∃ K : EuclideanSpace ℝ (Fin p) → ℝ, IsOrderKernel l K := by
  obtain ⟨k₁, hk₁_diff, hk₁_supp, hk₁_int, hk₁_mom⟩ := exists_orderKernel_1d l
  let K : EuclideanSpace ℝ (Fin p) → ℝ := fun u ↦ ∏ i : Fin p, k₁ (u i)
  have hK_cd : ContDiff ℝ 1 K :=
    contDiff_prod fun i _ ↦ (hk₁_diff.comp (EuclideanSpace.proj i).contDiff).of_le (by simp)
  have hK_supp : HasCompactSupport K := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hk₁_supp.isBounded
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) (max R 1 * Real.sqrt p)) fun u hu ↦ ?_
    have hcoord : ∀ i : Fin p, ‖u i‖ ≤ max R 1 := fun i ↦ by
      by_contra hlt; push Not at hlt; apply (Function.mem_support.mp hu)
      refine Finset.prod_eq_zero (Finset.mem_univ i) (by_contra fun hne ↦ ?_)
      have hmem := hR (subset_tsupport _ hne); rw [Metric.mem_closedBall, dist_zero_right] at hmem
      linarith [le_max_left R 1]
    have hsq : ‖u‖ ^ 2 ≤ (max R 1 * Real.sqrt p) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
      exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2).trans_eq
        (by simp [mul_comm])
    rw [Metric.mem_closedBall, dist_zero_right]; exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  refine ⟨K, hK_cd, hK_supp,
    by rw [integral_prod_euclideanSpace' (fun _ ↦ k₁)]; simp [hk₁_int], ?_⟩
  intro m hm1 hml T; let e := EuclideanSpace.basisFun (Fin p) ℝ
  have hT_expand : ∀ u : EuclideanSpace ℝ (Fin p), T (fun _ ↦ u) = ∑ idx : Fin m → Fin p,
      (∏ a : Fin m, u (idx a)) * T (fun a : Fin m ↦ e (idx a)) := fun u ↦ by
    conv_lhs => rw [show u = ∑ i : Fin p, u i • e i by
      simpa [e, EuclideanSpace.basisFun_repr] using (e.sum_repr u).symm]
    change T.toMultilinearMap (fun _ : Fin m ↦ ∑ i : Fin p, u.ofLp i • e i) = _
    rw [T.toMultilinearMap.map_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [T.toMultilinearMap.map_smul_univ (fun a ↦ u.ofLp (idx a)) (fun a ↦ e (idx a)),
      smul_eq_mul]; rfl
  have hfiber_fn : ∀ (idx : Fin m → Fin p) (u : EuclideanSpace ℝ (Fin p)),
      K u * ∏ a : Fin m, u (idx a) = ∏ i : Fin p,
        (k₁ (u i) * u i ^ (Finset.univ.filter fun a : Fin m ↦ idx a = i).card) := fun idx u ↦ by
    have hf : ∏ a : Fin m, u (idx a) =
        ∏ i : Fin p, u i ^ (Finset.univ.filter fun a : Fin m ↦ idx a = i).card := by
      rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := idx)
        (fun _ _ ↦ Finset.mem_univ _)]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [Finset.prod_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]),
          Finset.prod_const]
    rw [hf, ← Finset.prod_mul_distrib]
  have hint_idx : ∀ idx ∈ (Finset.univ : Finset (Fin m → Fin p)),
      Integrable (fun u : EuclideanSpace ℝ (Fin p) ↦
        (K u * ∏ a : Fin m, u (idx a)) * T (fun a : Fin m ↦ e (idx a))) := fun idx _ ↦ by
    have hprod_cont : ∀ s : Finset (Fin m),
        Continuous fun u : EuclideanSpace ℝ (Fin p) ↦ ∏ a ∈ s, u (idx a) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
        rw [show (fun u : EuclideanSpace ℝ (Fin p) ↦ ∏ x ∈ Finset.cons a s ha, u (idx x)) =
            fun u ↦ u (idx a) * ∏ x ∈ s, u (idx x) from funext fun _ ↦ Finset.prod_cons ha]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (idx a)).continuous.mul ih
    exact ((hK_cd.continuous.mul (hprod_cont Finset.univ)).mul
      continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK_supp fun u hu ↦
          subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul hu)))
  rw [show (fun u : EuclideanSpace ℝ (Fin p) ↦ K u * T (fun _ ↦ u)) =
      fun u ↦ ∑ idx : Fin m → Fin p,
        (K u * ∏ a : Fin m, u (idx a)) * T (fun a : Fin m ↦ e (idx a)) from funext fun u ↦ by
        rw [hT_expand u, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    MeasureTheory.integral_finsetSum _ hint_idx]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [integral_mul_const, show (fun u : EuclideanSpace ℝ (Fin p) ↦ K u * ∏ a : Fin m, u (idx a)) =
      fun u ↦ ∏ i : Fin p, (k₁ (u i) * u i ^ (Finset.univ.filter fun a : Fin m ↦ idx a = i).card)
      from funext (hfiber_fn idx),
    integral_prod_euclideanSpace'
      (fun i t ↦ k₁ t * t ^ (Finset.univ.filter fun a : Fin m ↦ idx a = i).card)]
  let a₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm1⟩
  have hdeg_pos : 1 ≤ (Finset.univ.filter fun a : Fin m ↦ idx a = idx a₀).card :=
    Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ (idx a₀))
    (hk₁_mom _ hdeg_pos ((Finset.card_filter_le _ _).trans (by simp [hml]))), zero_mul]

/-- One-dimensional Taylor remainder bound along line segments for `IsHolderSmooth s L f`. -/
lemma abs_sub_taylorSum_le_of_isHolderSmooth {p : ℕ} {s L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : IsHolderSmooth s L f)
    (x₀ v : EuclideanSpace ℝ (Fin p)) :
    |f (x₀ + v) - f x₀ -
        ∑ k ∈ Finset.Icc 1 (holderOrder s),
          (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x₀ (fun _ ↦ v)| ≤ L * ‖v‖ ^ s := by
  obtain ⟨hs, hL, hf_cd, hf_hol⟩ := hf; set l : ℕ := holderOrder s
  rcases eq_or_ne v 0 with rfl | hv
  · rw [add_zero, sub_self, Finset.sum_eq_zero (fun k hk ↦ by
      rw [(iteratedFDeriv ℝ k f x₀).map_coord_zero ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one
        (Finset.mem_Icc.mp hk).1⟩ rfl, mul_zero]), sub_zero, abs_zero, norm_zero,
      Real.zero_rpow hs.ne', mul_zero]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rcases Nat.eq_zero_or_pos l with hl0 | hl_pos
  · rw [show ∑ k ∈ Finset.Icc 1 l, (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x₀ (fun _ ↦ v) = 0 by
      simp [hl0], sub_zero]
    have hsub : iteratedFDeriv ℝ 0 (fun z ↦ f z - f x₀) (x₀ + v) =
        iteratedFDeriv ℝ 0 f (x₀ + v) - iteratedFDeriv ℝ 0 f x₀ := by
      ext m; simp [iteratedFDeriv_zero_apply]
    have hh := hf_hol (x₀ + v) x₀
    rw [add_sub_cancel_left, show s - (l : ℝ) = s by simp [hl0], hl0, ← hsub,
      norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hh; exact hh
  · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hl_pos.ne'
    rw [Nat.succ_eq_add_one] at hm_eq
    let g : ℝ → ℝ := fun t ↦ f (x₀ + t • v)
    let ψ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin p) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
    have hψ_apply : ∀ t : ℝ, ψ t = t • v := fun t ↦ by simp [ψ]
    have hg_cd : ContDiff ℝ (m + 1) g := by
      rw [← (by exact_mod_cast hm_eq : (l : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1)]
      exact hf_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hg_deriv : ∀ k ≤ m + 1, ∀ t : ℝ,
        iteratedDeriv k g t = iteratedFDeriv ℝ k f (x₀ + t • v) (fun _ ↦ v) := fun k hk t ↦ by
      let hshift : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦ f (x₀ + z)
      have hshift_cd : ContDiff ℝ (l : WithTop ℕ∞) hshift :=
        hf_cd.comp (contDiff_const.add contDiff_id)
      rw [show g = hshift ∘ ψ from by ext r; simp [g, hshift, hψ_apply],
        iteratedDeriv_eq_iteratedFDeriv, ContinuousLinearMap.iteratedFDeriv_comp_right ψ
          hshift_cd t (by exact_mod_cast (hm_eq ▸ hk)),
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
      simp [hshift, hψ_apply, iteratedFDeriv_comp_add_left]
    obtain ⟨τ, hτ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := g) (x := 1) (x₀ := 0) (n := m) zero_ne_one hg_cd.contDiffOn
    rw [uIoo_of_le zero_le_one] at hτ
    have htaylor : taylorWithinEval g m (uIcc 0 1) 0 1 =
        g 0 + ∑ k ∈ Finset.Icc 1 m, (k ! : ℝ)⁻¹ * iteratedDeriv k g 0 := by
      rw [taylor_within_apply, uIcc_of_le zero_le_one, Finset.sum_congr rfl fun k hk ↦ by
          have hle : (k : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) + 1 := by
            exact_mod_cast Nat.le_succ_of_le (Finset.mem_range_succ_iff.mp hk)
          rw [sub_zero, one_pow, mul_one, smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv
            (uniqueDiffOn_Icc zero_lt_one) (hg_cd.of_le hle).contDiffAt
            (left_mem_Icc.mpr zero_le_one)], Finset.sum_range_succ']
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero, add_comm]
      congr 1
      rw [show Finset.Icc 1 m = (Finset.range m).map ⟨(· + 1), Nat.succ_injective⟩ by
          ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨_, _, h⟩ ↦ by subst h; omega⟩,
        Finset.sum_map]; rfl
    have hrem : f (x₀ + v) - f x₀ -
        ∑ k ∈ Finset.Icc 1 l, (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x₀ (fun _ ↦ v) =
        (iteratedDeriv l g τ - iteratedDeriv l g 0) / (l ! : ℝ) := by
      have hsplit := Finset.sum_Icc_succ_top (f := fun k ↦ (k ! : ℝ)⁻¹ * iteratedDeriv k g 0)
        (Nat.le_add_left 1 m)
      rw [← hm_eq] at hsplit; rw [htaylor, sub_zero, one_pow, mul_one, ← hm_eq] at hlag
      have hsum_eq :
          ∑ k ∈ Finset.Icc 1 l, (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x₀ (fun _ ↦ v) =
            ∑ k ∈ Finset.Icc 1 l, (k ! : ℝ)⁻¹ * iteratedDeriv k g 0 :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [hg_deriv k (hm_eq ▸ (Finset.mem_Icc.mp hk).2) 0, zero_smul, add_zero]
      rw [hsum_eq, show f (x₀ + v) = g 1 from by simp [g],
        show f x₀ = g 0 from by simp [g], hsplit, inv_mul_eq_div, sub_div]
      linarith
    have hdiff_bound : |iteratedDeriv l g τ - iteratedDeriv l g 0| ≤
        (L * ‖v‖ ^ (s - (l : ℝ))) * ‖v‖ ^ l := by
      rw [hg_deriv l (by rw [hm_eq]) τ, hg_deriv l (by rw [hm_eq]) 0, zero_smul, add_zero,
        ← sub_apply]
      have h1 := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ l f (x₀ + τ • v) - iteratedFDeriv ℝ l f x₀) (fun _ ↦ v)
      have h2 := mul_le_mul_of_nonneg_right (hf_hol (x₀ + τ • v) x₀) (pow_nonneg hv_pos.le l)
      have hτ_le := Real.rpow_le_one hτ.1.le hτ.2.le (sub_pos.mpr (holderOrder_lt hs)).le
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hτ.1,
        Real.mul_rpow hτ.1.le hv_pos.le] at h2
      have h3 := mul_le_mul_of_nonneg_right hτ_le (Real.rpow_nonneg hv_pos.le (s - (l : ℝ)))
      rw [one_mul] at h3; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.trans (h2.trans (by gcongr))
    rw [hrem, abs_div, Nat.abs_cast]
    have hle_div : |iteratedDeriv l g τ - iteratedDeriv l g 0| / (l ! : ℝ) ≤
        (L * ‖v‖ ^ s) / (l ! : ℝ) := by
      rw [← show (L * ‖v‖ ^ (s - (l : ℝ))) * ‖v‖ ^ l = L * ‖v‖ ^ s by
        rw [mul_assoc, ← Real.rpow_natCast ‖v‖ l, ← Real.rpow_add hv_pos, sub_add_cancel]]
      exact div_le_div_of_nonneg_right hdiff_bound (by positivity)
    exact hle_div.trans <| (div_le_div_of_nonneg_left (mul_nonneg hL.le
      (Real.rpow_nonneg hv_pos.le _)) zero_lt_one (by exact_mod_cast Nat.factorial_pos l)).trans_eq
      (div_one _)

private noncomputable def polyEval1D {l : ℕ} (c : Fin (l + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (l + 1), c k * t ^ (k : ℕ)
private lemma continuous_polyEval1D {l : ℕ} (c : Fin (l + 1) → ℝ) : Continuous (polyEval1D c) := by
  unfold polyEval1D; fun_prop
private noncomputable def polyL1Norm (l : ℕ) (c : Fin (l + 1) → ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, |polyEval1D c t|

private lemma polyL1Norm_lipschitz (l : ℕ) (c₁ c₂ : Fin (l + 1) → ℝ) :
    |polyL1Norm l c₁ - polyL1Norm l c₂| ≤ ((l : ℝ) + 1) * ‖c₁ - c₂‖ := by
  have hint : ∀ c : Fin (l + 1) → ℝ,
      IntegrableOn (fun t ↦ |polyEval1D c t|) (Icc (0 : ℝ) 1) volume :=
    fun c ↦ (continuous_polyEval1D c).abs.integrableOn_Icc
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      |(|polyEval1D c₁ t| - |polyEval1D c₂ t|)| ≤ ((l : ℝ) + 1) * ‖c₁ - c₂‖ := fun t ht ↦
    (abs_abs_sub_abs_le_abs_sub _ _).trans <| by
      rw [show polyEval1D c₁ t - polyEval1D c₂ t =
          ∑ k : Fin (l + 1), (c₁ k - c₂ k) * t ^ (k : ℕ) by
        simp only [polyEval1D, ← Finset.sum_sub_distrib, ← sub_mul]]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k : Fin (l + 1), |(c₁ k - c₂ k) * t ^ (k : ℕ)|
          ≤ ∑ _k : Fin (l + 1), ‖c₁ - c₂‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, abs_pow, abs_of_nonneg ht.1]
            have hc : |c₁ k - c₂ k| ≤ ‖c₁ - c₂‖ := by
              simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (c₁ - c₂) k
            exact (mul_le_mul hc (pow_le_one₀ ht.1 ht.2) (pow_nonneg ht.1 _)
              (norm_nonneg _)).trans_eq (mul_one _)
        _ = ((l : ℝ) + 1) * ‖c₁ - c₂‖ := by simp [Nat.cast_add]
  have hmono := setIntegral_mono_on ((hint c₁).sub (hint c₂)).abs
    (integrableOn_const (hs := isCompact_Icc.measure_ne_top)) measurableSet_Icc hpt
  rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
    sub_zero, one_smul] at hmono
  rw [polyL1Norm, polyL1Norm, ← integral_sub (hint c₁) (hint c₂)]
  exact abs_integral_le_integral_abs.trans hmono

private lemma polyL1Norm_pos_of_ne_zero (l : ℕ) {c : Fin (l + 1) → ℝ} (hc : c ≠ 0) :
    0 < polyL1Norm l c := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (l + 1), c k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  let P : Polynomial ℝ := ∑ k : Fin (l + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
  have hP_coeff : P.coeff (k₀ : ℕ) = c k₀ := by
    change (Polynomial.lcoeff ℝ (k₀ : ℕ)) P = c k₀; simp only [P, map_sum]
    refine (Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ k₀) h)).trans ?_
    · change (Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).coeff (k₀ : ℕ) = 0
      rw [Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hk
    · change (Polynomial.C (c k₀) * Polynomial.X ^ (k₀ : ℕ)).coeff (k₀ : ℕ) = c k₀
      rw [Polynomial.coeff_C_mul_X_pow]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hP_ne : P ≠ 0 := fun hz ↦ hk₀ (by rw [← hP_coeff, hz, Polynomial.coeff_zero])
  obtain ⟨t₀, ht₀_mem, ht₀_not_root⟩ :=
    (Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).exists_notMem_finset P.roots.toFinset
  have ht₀_ne : polyEval1D c t₀ ≠ 0 := fun hev ↦ ht₀_not_root <|
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr <| by
      simpa only [Polynomial.IsRoot, P, polyEval1D, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using hev)
  have hU_pos : 0 < volume (((fun t ↦ |polyEval1D c t|) ⁻¹' Ioi 0) ∩ Ioo (0 : ℝ) 1) :=
    (((isOpen_Ioi.preimage (continuous_polyEval1D c).abs).inter isOpen_Ioo).measure_pos_iff
      (μ := volume)).2 ⟨t₀, abs_pos.mpr ht₀_ne, ht₀_mem⟩
  exact (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun _ ↦ abs_nonneg _) (continuous_polyEval1D c).abs.integrableOn_Icc).2
    (lt_of_lt_of_le hU_pos (measure_mono fun _ ⟨h1, h2⟩ ↦
      ⟨Function.mem_support.mpr (ne_of_gt h1), Ioo_subset_Icc_self h2⟩))

private lemma exists_polyZeroEvalBound (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : Fin (l + 1) → ℝ, |c 0| ≤ C * polyL1Norm l c := by
  let S : Set (Fin (l + 1) → ℝ) := Metric.sphere 0 1
  let e₀ : Fin (l + 1) → ℝ := fun i ↦ if i = 0 then 1 else 0
  have he₀_norm : ‖e₀‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by dsimp [e₀]; split_ifs <;> norm_num)
    (by simpa [e₀] using norm_le_pi_norm e₀ 0)
  have hcont : Continuous (polyL1Norm l) := Metric.continuous_iff.2 fun c ε hε ↦
    ⟨ε / ((l : ℝ) + 1), by positivity, fun c' hc' ↦ by
      rw [Real.dist_eq]; rw [dist_eq_norm] at hc'
      exact (polyL1Norm_lipschitz l c' c).trans_lt <| (mul_lt_mul_of_pos_left hc'
        (by positivity : (0 : ℝ) < (l : ℝ) + 1)).trans_eq (mul_div_cancel₀ ε (by positivity))⟩
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := (isCompact_sphere 0 1).exists_isMinOn
    ⟨e₀, by simpa [S, Metric.mem_sphere, dist_zero_right] using he₀_norm⟩ hcont.continuousOn
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ by
    have : ‖c₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hc₀_mem
    simp [h] at this
  have hmin_pos : 0 < polyL1Norm l c₀ := polyL1Norm_pos_of_ne_zero l hc₀_ne
  refine ⟨(polyL1Norm l c₀)⁻¹, inv_pos.mpr hmin_pos, fun c ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · rw [Pi.zero_apply, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr hmin_pos.le)
      (setIntegral_nonneg (μ := volume) measurableSet_Icc fun _ _ ↦ abs_nonneg _)
  have hr_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let u : Fin (l + 1) → ℝ := ‖c‖⁻¹ • c
  have hscale : polyL1Norm l u = ‖c‖⁻¹ * polyL1Norm l c := by
    have hfun : (fun t : ℝ ↦ |polyEval1D u t|) = fun t ↦ ‖c‖⁻¹ * |polyEval1D c t| :=
      funext fun t ↦ by
        rw [show polyEval1D u t = ‖c‖⁻¹ * polyEval1D c t by
          simp only [polyEval1D, u, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
    simp only [polyL1Norm, hfun, integral_const_mul]
  have hmin : polyL1Norm l c₀ ≤ polyL1Norm l u :=
    hc₀_min (by simp [u, norm_smul, inv_mul_cancel₀ hr_pos.ne'])
  calc |c 0| ≤ ‖c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c 0
    _ = ‖c‖ * ((polyL1Norm l c₀)⁻¹ * polyL1Norm l c₀) := by
      rw [inv_mul_cancel₀ hmin_pos.ne', mul_one]
    _ ≤ ‖c‖ * ((polyL1Norm l c₀)⁻¹ * polyL1Norm l u) := by gcongr
    _ = (polyL1Norm l c₀)⁻¹ * polyL1Norm l c := by
      rw [hscale]; field_simp [hr_pos.ne', hmin_pos.ne']

private noncomputable def polyZeroEvalBound (l : ℕ) : ℝ :=
  Classical.choose (exists_polyZeroEvalBound l)
private lemma polyZeroEvalBound_pos (l : ℕ) : 0 < polyZeroEvalBound l :=
  (Classical.choose_spec (exists_polyZeroEvalBound l)).1
private lemma abs_zero_le_polyZeroEvalBound_mul_polyL1Norm (l : ℕ) (c : Fin (l + 1) → ℝ) :
    |c 0| ≤ polyZeroEvalBound l * polyL1Norm l c :=
  (Classical.choose_spec (exists_polyZeroEvalBound l)).2 c

private def unitCube (p : ℕ) : Set (Fin p → ℝ) := Set.univ.pi fun _ : Fin p ↦ Icc (0 : ℝ) 1
private lemma isCompact_unitCube (p : ℕ) : IsCompact (unitCube p) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc
private lemma measurableSet_unitCube (p : ℕ) : MeasurableSet (unitCube p) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
private lemma volume_unitCube_toReal (p : ℕ) : (volume (unitCube p)).toReal = 1 := by
  rw [show unitCube p = Icc (fun _ : Fin p ↦ (0 : ℝ)) (fun _ ↦ 1) by
    ext y; simp [unitCube, Pi.le_def], Real.volume_Icc_pi_toReal (fun _ ↦ zero_le_one)]; simp

private lemma multilinear_slice_bound {p l : ℕ}
    (T : ∀ k : Fin (l + 1), (Fin (p + 1) → ℝ) [×(k : ℕ)]→L[ℝ] ℝ) (w : Fin p → ℝ) :
    |∑ k : Fin (l + 1), T k (fun _ ↦ Fin.cons 0 w)| ≤
      polyZeroEvalBound l *
        ∫ t in Icc (0 : ℝ) 1, |∑ k : Fin (l + 1), T k (fun _ ↦ Fin.cons t w)| := by
  let u : Fin (p + 1) → ℝ := Fin.cons 0 w; let e₀ : Fin (p + 1) → ℝ := Fin.cons 1 0
  let c : Fin (l + 1) → ℝ := fun m ↦ ∑ k : Fin (l + 1),
    ∑ s ∈ (Finset.univ : Finset (Finset (Fin (k : ℕ)))).filter (fun s ↦ s.card = (m : ℕ)),
      T k (s.piecewise (fun _ ↦ e₀) (fun _ ↦ u))
  have hpoly_eq : ∀ t : ℝ, ∑ k : Fin (l + 1), T k (fun _ ↦ Fin.cons t w) = polyEval1D c t :=
    fun t ↦ by
    have hterm : ∀ k : Fin (l + 1), T k (fun _ ↦ Fin.cons t w) = ∑ m : Fin (l + 1),
        (∑ s ∈ (Finset.univ : Finset (Finset (Fin (k : ℕ)))).filter (fun s ↦ s.card = (m : ℕ)),
          T k (s.piecewise (fun _ ↦ e₀) (fun _ ↦ u))) * t ^ (m : ℕ) := fun k ↦ by
      rw [show Fin.cons t w = u + t • e₀ by ext i; refine Fin.cases ?_ ?_ i <;> simp [u, e₀],
        show (fun _ : Fin (k : ℕ) ↦ u + t • e₀) =
          (fun _ ↦ t • e₀) + (fun _ ↦ u) from funext fun _ ↦ funext fun _ ↦ add_comm _ _,
        (T k).map_add_univ]
      have hpiece : ∀ s : Finset (Fin (k : ℕ)),
          T k (s.piecewise (fun _ ↦ t • e₀) (fun _ ↦ u)) =
            T k (s.piecewise (fun _ ↦ e₀) (fun _ ↦ u)) * t ^ s.card := fun s ↦ by
        rw [show s.piecewise (fun _ ↦ t • e₀) (fun _ ↦ u) = fun i ↦ (if i ∈ s then t else 1) •
              (s.piecewise (fun _ ↦ e₀) (fun _ ↦ u)) i from by
            ext i j; by_cases hi : i ∈ s <;> simp [hi],
          (T k).map_smul_univ, smul_eq_mul, mul_comm, Finset.prod_ite, Finset.prod_const_one,
          mul_one, Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp_rw [hpiece]
      let g : Finset (Fin (k : ℕ)) → Fin (l + 1) := fun s ↦ ⟨s.card,
        lt_of_le_of_lt (by simpa only [Fintype.card_fin] using Finset.card_le_univ s) k.isLt⟩
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := g)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp only [polyEval1D, c]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_mul]
  have hc0 : c 0 = ∑ k : Fin (l + 1), T k (fun _ ↦ Fin.cons 0 w) := by
    rw [hpoly_eq 0]; simp only [polyEval1D]
    have h0 : ∀ m : Fin (l + 1), c m * (0 : ℝ) ^ (m : ℕ) = if m = 0 then c m else 0 := fun m ↦ by
      by_cases hm : (m : ℕ) = 0
      · have hm0 : m = 0 := Fin.ext hm; simp [hm0]
      · simp [show m ≠ 0 from fun h ↦ hm (congrArg Fin.val h), zero_pow hm]
    simp [h0]
  rw [← hc0]
  simpa only [polyL1Norm, hpoly_eq] using abs_zero_le_polyZeroEvalBound_mul_polyL1Norm l c

private lemma continuous_multilinear_sum {p l : ℕ}
    (T : ∀ k : Fin (l + 1), (Fin p → ℝ) [×(k : ℕ)]→L[ℝ] ℝ) :
    Continuous (fun y : Fin p → ℝ ↦ ∑ k : Fin (l + 1), T k (fun _ ↦ y)) := by
  have hk : ∀ k : Fin (l + 1), Continuous (fun y : Fin p → ℝ ↦ T k (fun _ ↦ y)) :=
    fun k ↦ (T k).cont.comp (continuous_pi fun _ ↦ continuous_id)
  fun_prop (disch := exact fun k _ ↦ hk k)

private lemma abs_eval_zero_le_polyZeroEvalBound_pow_mul_integral (l : ℕ) :
    ∀ (p : ℕ) (T : ∀ k : Fin (l + 1), (Fin p → ℝ) [×(k : ℕ)]→L[ℝ] ℝ),
      |∑ k : Fin (l + 1), T k (fun _ ↦ 0)| ≤
        polyZeroEvalBound l ^ p * ∫ y in unitCube p, |∑ k : Fin (l + 1), T k (fun _ ↦ y)| := by
  intro p; induction p with
  | zero =>
    intro T; have huniv : unitCube 0 = Set.univ := by ext y; simp [unitCube]
    rw [pow_zero, one_mul, huniv,
      show (fun y : Fin 0 → ℝ ↦ |∑ k : Fin (l + 1), T k (fun _ ↦ y)|) =
        fun _ ↦ |∑ k : Fin (l + 1), T k (fun _ ↦ 0)| from
          funext fun y ↦ by rw [Subsingleton.elim y 0],
      setIntegral_univ, integral_const, Measure.real_def,
      show (volume (Set.univ : Set (Fin 0 → ℝ))).toReal = 1 by rw [← huniv, volume_unitCube_toReal],
      smul_eq_mul, one_mul]
  | succ p ih =>
    intro T; let F : (Fin (p + 1) → ℝ) → ℝ := fun y ↦ ∑ k : Fin (l + 1), T k (fun _ ↦ y)
    let L : (Fin p → ℝ) →L[ℝ] (Fin (p + 1) → ℝ) :=
      ⟨{ toFun := fun w ↦ Fin.cons (0 : ℝ) w
         map_add' := fun _ _ ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
         map_smul' := fun _ _ ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp },
        continuous_pi fun i ↦ by cases i using Fin.cases with
          | zero => exact continuous_const | succ j => exact continuous_apply j⟩
    let T' : ∀ k : Fin (l + 1), (Fin p → ℝ) [×(k : ℕ)]→L[ℝ] ℝ :=
      fun k ↦ (T k).compContinuousLinearMap (fun _ ↦ L)
    have hL0 : L 0 = 0 := by ext i; refine Fin.cases ?_ ?_ i <;> simp [L]
    have hIH : |F 0| ≤ polyZeroEvalBound l ^ p * ∫ w in unitCube p, |F (Fin.cons 0 w)| := by
      simpa only [show ∑ k : Fin (l + 1), T' k (fun _ ↦ 0) = F 0 by
          simp [F, T', ContinuousMultilinearMap.compContinuousLinearMap_apply, hL0],
        show (fun w : Fin p → ℝ ↦ |∑ k : Fin (l + 1), T' k (fun _ ↦ w)|) =
          fun w ↦ |F (Fin.cons 0 w)| from funext fun w ↦ by
            simp [F, T', L, ContinuousMultilinearMap.compContinuousLinearMap_apply]] using ih T'
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) ↦ ℝ) 0
    have he_symm : ∀ z : ℝ × (Fin p → ℝ), e.symm z = Fin.cons z.1 z.2 := fun z ↦ by
      ext i; refine Fin.cases (by simp [e]) (fun j ↦ by
        change (e.symm (z.1, z.2)) (Fin.succAbove 0 j) = z.2 j; simp [e]) i
    have hF_cont : Continuous F := continuous_multilinear_sum T
    have hint_prod : Integrable (fun z : ℝ × (Fin p → ℝ) ↦ |F (Fin.cons z.1 z.2)|)
        ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (unitCube p))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_unitCube p))
        (hF_cont.abs.comp (continuous_pi fun i ↦ by cases i using Fin.cases with
          | zero => exact continuous_fst
          | succ j => exact (continuous_apply j).comp continuous_snd)).continuousOn
    have hfubini : ∫ w in unitCube p, ∫ t in Icc (0 : ℝ) 1, |F (Fin.cons t w)| =
        ∫ y in unitCube (p + 1), |F y| := by
      rw [show ∫ w in unitCube p, ∫ t in Icc (0 : ℝ) 1, |F (Fin.cons t w)| =
          ∫ z : ℝ × (Fin p → ℝ) in Icc (0 : ℝ) 1 ×ˢ unitCube p, |F (Fin.cons z.1 z.2)| by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
            exact (MeasureTheory.integral_prod_symm _ hint_prod).symm,
        show ∫ z : ℝ × (Fin p → ℝ) in Icc (0 : ℝ) 1 ×ˢ unitCube p, |F (Fin.cons z.1 z.2)| =
          ∫ z : ℝ × (Fin p → ℝ) in e.symm ⁻¹' unitCube (p + 1), |F (e.symm z)| by
            rw [show e.symm ⁻¹' unitCube (p + 1) = Icc (0 : ℝ) 1 ×ˢ unitCube p by
              ext z; simp only [mem_preimage, he_symm, unitCube, mem_univ_pi, Fin.forall_fin_succ,
                Fin.cons_zero, Fin.cons_succ, mem_prod]]
            exact setIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_unitCube p))
              fun z _ ↦ by rw [he_symm z],
        ← MeasureTheory.setIntegral_map_equiv e.symm (fun y ↦ |F y|) (unitCube (p + 1)),
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) ↦ ℝ) 0).symm.map_eq]
    have hint_mono : ∫ w in unitCube p, |F (Fin.cons 0 w)| ≤
        polyZeroEvalBound l * ∫ y in unitCube (p + 1), |F y| :=
      (setIntegral_mono_on
        ((hF_cont.abs.comp L.continuous).continuousOn.integrableOn_compact (isCompact_unitCube p))
        (hint_prod.integral_prod_right.const_mul _) (measurableSet_unitCube p)
        fun w _ ↦ multilinear_slice_bound T w).trans_eq (by rw [integral_const_mul, hfubini])
    exact hIH.trans <| (mul_le_mul_of_nonneg_left hint_mono
      (pow_nonneg (polyZeroEvalBound_pos l).le p)).trans_eq (by rw [← mul_assoc, ← pow_succ])

private lemma integral_comp_add_smul_euc_le {p : ℕ} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf_dens : IsProbDensity f)
    (x : EuclideanSpace ℝ (Fin p)) :
    ∫ y in unitCube p, f (x + R • (EuclideanSpace.equiv (Fin p) ℝ).symm y) ≤ R ^ (-(p : ℝ)) := by
  let eR :=
    (Homeomorph.smulOfNeZero (α := EuclideanSpace ℝ (Fin p)) R hR.ne').toMeasurableEquiv
  have heR_map : Measure.map (eR : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) volume =
      ENNReal.ofReal (R ^ (-(p : ℝ))) • volume := by
    change Measure.map (R • ·) volume = _
    rw [Measure.map_addHaar_smul volume hR.ne', finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hR p)), Real.rpow_neg hR.le, Real.rpow_natCast]
  have h2_int : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ f (x + R • z)) volume := by
    have hs : Integrable (fun w ↦ f (x + w)) (Measure.map eR volume) := by
      rw [heR_map]; exact (hf_dens.2.1.comp_add_left x).smul_measure ENNReal.ofReal_ne_top
    rwa [integrable_map_equiv eR] at hs
  have h2_eval : ∫ z : EuclideanSpace ℝ (Fin p), f (x + R • z) = R ^ (-(p : ℝ)) := by
    change ∫ z : EuclideanSpace ℝ (Fin p), f (x + eR z) = R ^ (-(p : ℝ))
    rw [← integral_map_equiv eR (fun w ↦ f (x + w)), heR_map, integral_smul_measure,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _), smul_eq_mul,
      integral_add_left_eq_self f x, hf_dens.2.2, mul_one]
  let eLp := MeasurableEquiv.toLp 2 (Fin p → ℝ)
  have hmp_lp : MeasurePreserving eLp volume volume := by
    simpa [eLp, MeasurableEquiv.coe_toLp] using PiLp.volume_preserving_toLp (Fin p)
  exact (setIntegral_le_integral ((hmp_lp.integrable_comp_emb eLp.measurableEmbedding).2 h2_int)
    (ae_of_all _ fun y ↦ hf_dens.1 _)).trans_eq
      ((hmp_lp.integral_comp' (fun z ↦ f (x + R • z))).trans h2_eval)

/-- Explicit uniform upper bound on any `s`-Hölder probability density with constant `L` on
`EuclideanSpace ℝ (Fin p)`. -/
noncomputable def holderDensityBound (p : ℕ) (s L : ℝ) : ℝ :=
  let C := polyZeroEvalBound (holderOrder s)
  max 1 ((2 * C ^ p * (2 * C ^ p * L * (Real.sqrt p) ^ s) ^ ((p : ℝ) / s)) ^
    (s / (s + (p : ℝ))))

lemma holderDensityBound_pos (p : ℕ) {s L : ℝ} (_hs : 0 < s) (_hL : 0 < L) :
    0 < holderDensityBound p s L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- **Uniform sup-norm bound on `s`-Hölder probability densities.** Every `IsProbDensity f`
satisfying `IsHolderSmooth s L f` on `EuclideanSpace ℝ (Fin p)` is bounded above everywhere by
`holderDensityBound p s L`. -/
theorem isHolderSmooth_density_le_holderDensityBound {p : ℕ} {s L : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf_dens : IsProbDensity f)
    (hf_hol : IsHolderSmooth s L f) (x : EuclideanSpace ℝ (Fin p)) :
    f x ≤ holderDensityBound p s L := by
  have ⟨hs, hL, hf_cd, _⟩ := hf_hol
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · have huniv : (volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))).toReal = 1 := by
      have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)).symm
      rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ, preimage_univ,
        show (Set.univ : Set (Fin 0 → ℝ)) = unitCube 0 by ext y; simp [unitCube],
        volume_unitCube_toReal]
    have hfx1 : f x = 1 := by
      have h := hf_dens.2.2
      rwa [show f = fun _ ↦ f x from funext fun z ↦ by rw [Subsingleton.elim z x], integral_const,
        Measure.real_def, huniv, smul_eq_mul, one_mul] at h
    rw [hfx1]; exact le_max_left _ _
  by_cases hfx_pos : 0 < f x
  · set l : ℕ := holderOrder s; set C : ℝ := polyZeroEvalBound l
    have hC_pos : 0 < C := polyZeroEvalBound_pos l
    have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp_pos)
    set A : ℝ := C ^ p * L * (Real.sqrt p) ^ s; have hA_pos : 0 < A := by positivity
    set R : ℝ := (f x / (2 * A)) ^ (1 / s)
    have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
    let ι_euc : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
      (EuclideanSpace.equiv (Fin p) ℝ).symm.toContinuousLinearMap
    let T : ∀ k : Fin (l + 1), (Fin p → ℝ) [×(k : ℕ)]→L[ℝ] ℝ := fun k ↦
      (((k : ℕ)! : ℝ)⁻¹ * R ^ (k : ℕ)) •
        ((iteratedFDeriv ℝ (k : ℕ) f x).compContinuousLinearMap (fun _ ↦ ι_euc))
    have hT0 : ∀ y : Fin p → ℝ, T 0 (fun _ ↦ y) = f x := fun y ↦ by
      dsimp only [T]; rw [Fin.val_zero, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
        mul_one, one_smul, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        iteratedFDeriv_zero_apply]
    have hT_zero : ∑ k : Fin (l + 1), T k (fun _ ↦ 0) = f x := by
      rw [Fin.sum_univ_succ, hT0, Finset.sum_eq_zero (fun k _ ↦ by
        simp only [T, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
          map_zero, smul_eq_mul]
        rw [(iteratedFDeriv ℝ (k.succ : ℕ) f x).map_coord_zero ⟨0, Nat.succ_pos _⟩ rfl, mul_zero]),
        add_zero]
    have hT_apply : ∀ y : Fin p → ℝ, ∑ k : Fin (l + 1), T k (fun _ ↦ y) =
        f x + ∑ k ∈ Finset.Icc 1 l, (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x (fun _ ↦ R • ι_euc y) :=
      fun y ↦ by
      rw [Fin.sum_univ_succ, hT0]; congr 1
      refine Finset.sum_bij (fun (j : Fin l) _ ↦ (j : ℕ) + 1)
        (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h)) (fun k hk ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
          exact ⟨⟨k - 1, Nat.sub_lt_left_of_lt_add h1 (Nat.lt_one_add_iff.mpr h2)⟩,
            Finset.mem_univ _, Nat.sub_add_cancel h1⟩)
        (fun j _ ↦ by
          simp only [Fin.val_succ, T, smul_apply,
            ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_eq_mul]
          rw [(iteratedFDeriv ℝ ((j : ℕ) + 1) f x).map_smul_univ (fun _ ↦ R) (fun _ ↦ ι_euc y)]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring)
    let F : (Fin p → ℝ) → ℝ := fun y ↦ ∑ k : Fin (l + 1), T k (fun _ ↦ y)
    have hpt_cube : ∀ y ∈ unitCube p, |F y| ≤ f (x + R • ι_euc y) + L * (R * Real.sqrt p) ^ s := by
      intro y hy
      have hy_sq : ‖ι_euc y‖ ^ 2 ≤ p := by
        rw [EuclideanSpace.norm_sq_eq]; exact (Finset.sum_le_sum fun i _ ↦ by
          have hi := hy i (mem_univ i); change |y i| ^ 2 ≤ 1
          rw [abs_of_nonneg hi.1]; exact pow_le_one₀ hi.1 hi.2).trans_eq (by simp)
      have hv_norm : ‖R • ι_euc y‖ ≤ R * Real.sqrt p := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
        exact mul_le_mul_of_nonneg_left
          (by rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hy_sq) hR_pos.le
      have hrem := abs_sub_taylorSum_le_of_isHolderSmooth hf_hol x (R • ι_euc y)
      rw [sub_sub, ← hT_apply y] at hrem
      have htri : |F y| ≤ |f (x + R • ι_euc y)| + |f (x + R • ι_euc y) - F y| := by
        calc |F y| = |f (x + R • ι_euc y) - (f (x + R • ι_euc y) - F y)| := by ring_nf
          _ ≤ |f (x + R • ι_euc y)| + |f (x + R • ι_euc y) - F y| := abs_sub _ _
      rw [abs_of_nonneg (hf_dens.1 _)] at htri
      linarith [hrem.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hv_norm hs.le) hL.le)]
    have hint_f : IntegrableOn (fun y ↦ f (x + R • ι_euc y)) (unitCube p) volume :=
      (hf_cd.continuous.comp (continuous_const.add
        (ι_euc.continuous.const_smul R))).continuousOn.integrableOn_compact (isCompact_unitCube p)
    have hint_c : IntegrableOn (fun _y : Fin p → ℝ ↦ L * (R * Real.sqrt p) ^ s)
        (unitCube p) volume := integrableOn_const (hs := (isCompact_unitCube p).measure_ne_top)
    have hcube_int : ∫ y in unitCube p, |F y| ≤ R ^ (-(p : ℝ)) + L * (R * Real.sqrt p) ^ s := by
      have hmono := setIntegral_mono_on
        ((continuous_multilinear_sum T).abs.continuousOn.integrableOn_compact
          (isCompact_unitCube p))
        (hint_f.add hint_c) (measurableSet_unitCube p) hpt_cube
      rw [show (fun y ↦ f (x + R • ι_euc y)) + (fun _y : Fin p → ℝ ↦ L * (R * Real.sqrt p) ^ s) =
            fun y ↦ f (x + R • ι_euc y) + L * (R * Real.sqrt p) ^ s from rfl,
        integral_add hint_f hint_c, setIntegral_const, Measure.real_def,
        volume_unitCube_toReal, smul_eq_mul, one_mul] at hmono
      exact hmono.trans (add_le_add (integral_comp_add_smul_euc_le hR_pos hf_dens x) le_rfl)
    have hfx_bound : f x ≤ C ^ p * (R ^ (-(p : ℝ)) + L * (R * Real.sqrt p) ^ s) := by
      have h0 := abs_eval_zero_le_polyZeroEvalBound_pow_mul_integral l p T
      rw [hT_zero, abs_of_pos hfx_pos] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left hcube_int (pow_nonneg hC_pos.le p))
    have hterm2 : C ^ p * (L * (R * Real.sqrt p) ^ s) = f x / 2 := by
      rw [Real.mul_rpow hR_pos.le hsqrt_pos.le, show R ^ s = f x / (2 * A) by
          dsimp only [R]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne',
            Real.rpow_one],
        show C ^ p * (L * (f x / (2 * A) * Real.sqrt p ^ s)) = A * (f x / (2 * A)) by
          dsimp only [A]; ring]; field_simp [hA_pos.ne']
    have hterm1 : C ^ p * R ^ (-(p : ℝ)) =
        C ^ p * (2 * A) ^ ((p : ℝ) / s) * f x ^ (-((p : ℝ) / s)) := by
      rw [show R ^ (-(p : ℝ)) = (f x / (2 * A)) ^ (-((p : ℝ) / s)) by
          dsimp only [R]; rw [← Real.rpow_mul (by positivity)]; congr 1; ring,
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
        Real.div_rpow (by positivity) hfx_pos.le, Real.rpow_neg hfx_pos.le,
        div_eq_mul_inv, mul_assoc]
    have hhalf : f x / 2 ≤ C ^ p * (2 * A) ^ ((p : ℝ) / s) * f x ^ (-((p : ℝ) / s)) := by
      rw [mul_add, hterm1, hterm2] at hfx_bound; linarith
    have hpow_le : f x ^ ((s + (p : ℝ)) / s) ≤ 2 * C ^ p * (2 * A) ^ ((p : ℝ) / s) := by
      have hmul := mul_le_mul_of_nonneg_right hhalf (by positivity : 0 ≤ 2 * f x ^ ((p : ℝ) / s))
      rw [show (f x / 2) * (2 * f x ^ ((p : ℝ) / s)) = f x ^ (1 : ℝ) * f x ^ ((p : ℝ) / s) by
          rw [Real.rpow_one]; ring, ← Real.rpow_add hfx_pos,
        show (1 : ℝ) + (p : ℝ) / s = (s + (p : ℝ)) / s by field_simp [hs.ne'],
        show (C ^ p * (2 * A) ^ ((p : ℝ) / s) * f x ^ (-((p : ℝ) / s))) *
            (2 * f x ^ ((p : ℝ) / s)) = 2 * C ^ p * (2 * A) ^ ((p : ℝ) / s) *
            (f x ^ (-((p : ℝ) / s)) * f x ^ ((p : ℝ) / s)) by ring,
        ← Real.rpow_add hfx_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul; exact hmul
    have hsp_pos : 0 < s + (p : ℝ) := by positivity
    have hfin : f x ≤ (2 * C ^ p * (2 * A) ^ ((p : ℝ) / s)) ^ (s / (s + (p : ℝ))) := by
      rw [show f x = (f x ^ ((s + (p : ℝ)) / s)) ^ (s / (s + (p : ℝ))) by
        rw [← Real.rpow_mul hfx_pos.le,
          show ((s + (p : ℝ)) / s) * (s / (s + (p : ℝ))) = 1 by field_simp [hs.ne', hsp_pos.ne'],
          Real.rpow_one]]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hfx_pos.le _) hpow_le (by positivity)
    rw [show 2 * A = 2 * C ^ p * L * (Real.sqrt p) ^ s by dsimp only [A]; ring] at hfin
    dsimp only [holderDensityBound, l, C] at hfin ⊢; exact hfin.trans (le_max_right _ _)
  · push Not at hfx_pos; rw [le_antisymm hfx_pos (hf_dens.1 x)]
    exact (holderDensityBound_pos p hs hL).le

/-- **Unconditional upper bound on `eminimaxRisk` (`arXiv:2511.18828`).** Taking the identically
zero estimator shows `eminimaxRisk ≤ ENNReal.ofReal (holderDensityBound p s L ^ 2)` for every
`p, n : ℕ`, `s > 0`, `L > 0`, `M, q, r, ε`, and `x₀`. -/
theorem eminimaxRisk_le_holderDensityBound_sq {p n : ℕ} {s L M : ℝ} (hs : 0 < s) (hL : 0 < L)
    (q : ℝ≥0∞) (r ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) :
    eminimaxRisk p n s L M q r ε x₀ ≤ ENNReal.ofReal (holderDensityBound p s L ^ 2) := by
  refine eminimaxRisk_le_of_estimator (fHat := fun _ ↦ (0 : ℝ)) measurable_const
    (pow_pos (holderDensityBound_pos p hs hL) 2).le ?_
  rintro ⟨⟨f, fTilde⟩, hp⟩
  have : IsProbabilityMeasure (densityMeasure fTilde) :=
    isProbabilityMeasure_densityMeasure hp.2.2.2.1
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ densityMeasure fTilde) :=
    Measure.pi.instIsProbabilityMeasure _
  refine ⟨integrable_const _, ?_⟩
  rw [pointwiseSquaredRisk_def, integral_const, probReal_univ, one_smul, zero_sub, neg_sq]
  exact pow_le_pow_left₀ (hp.2.2.1.1 x₀)
    (isHolderSmooth_density_le_holderDensityBound hp.2.2.1 hp.2.2.2.2.1 x₀) 2

/-- **Unconditional finiteness of `eminimaxRisk` (`arXiv:2511.18828`).** -/
theorem eminimaxRisk_ne_top {p n : ℕ} {s L M : ℝ} (hs : 0 < s) (hL : 0 < L)
    (q : ℝ≥0∞) (r ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) :
    eminimaxRisk p n s L M q r ε x₀ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eminimaxRisk_le_holderDensityBound_sq hs hL q r ε x₀)

/-- **Unconditional upper bound on `holderEminimaxRisk` (`arXiv:2511.18828`).** Since every
`(s', L')`-Hölder probability density is uniformly bounded by `holderDensityBound p s' L'`,
monotonicity reduces `holderEminimaxRisk` to `eminimaxRisk`. -/
theorem holderEminimaxRisk_le_holderDensityBound_sq {p n : ℕ} {s L s' L' : ℝ} (hs : 0 < s)
    (hL : 0 < L) (_hs' : 0 < s') (_hL' : 0 < L') (q : ℝ≥0∞) (r ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    holderEminimaxRisk p n s L s' L' q r ε x₀ ≤ ENNReal.ofReal (holderDensityBound p s L ^ 2) :=
  (holderEminimaxRisk_le_eminimaxRisk (M := holderDensityBound p s' L') fun _ hf_dens hf_hol x ↦
    isHolderSmooth_density_le_holderDensityBound hf_dens hf_hol x).trans
    (eminimaxRisk_le_holderDensityBound_sq hs hL q r ε x₀)

/-- **Unconditional finiteness of `holderEminimaxRisk` (`arXiv:2511.18828`).** -/
theorem holderEminimaxRisk_ne_top {p n : ℕ} {s L s' L' : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs' : 0 < s') (hL' : 0 < L') (q : ℝ≥0∞) (r ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) :
    holderEminimaxRisk p n s L s' L' q r ε x₀ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (holderEminimaxRisk_le_holderDensityBound_sq hs hL hs' hL' q r ε x₀)

end Papers.arxiv_2511_18828
