module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Li, Yunpeng Shi, Gilad Lerman,
   "Cycle-Sync: Robust Global Camera Pose Estimation through Enhanced Cycle-Consistent
   Synchronization", arXiv:2511.02329 (v1), https://arxiv.org/abs/2511.02329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02329.ErdosRenyiComplexity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Papers.arxiv_2511_02329.PoseAndObjective
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gaussian Camera Locations and Clean-Wedge Geometric Lower Bounds

This module develops the geometric clean-wedge lower bounds (`eq:c-well`), the joint Gaussian
camera-location + Erdős–Rényi probability space `gaussianErMeasure`, 1D/3D Gaussian tail and
anti-concentration bounds, and the canonical orthonormal frame + $S^1$ $\epsilon$-net lower
bounds used in `GaussianSampleComplexity.lean` to derive $\mu \ge c_\mu / \sqrt{\log n}$ directly
from i.i.d. standard 3D Gaussian camera locations $\mathbf{t}_i^* \sim \mathcal{N}(0, I_3)$:

1. **Geometric clean-wedge lower bounds (`eq:c-well`)**: `aabInconsistency_ge_inv_pi_abs_inner`,
   `norm_orthProj_eq_sin_pi_angularCorruption`, `two_mul_angularCorruption_le_norm_orthProj`, and
   `aabInconsistency_ge_of_orthProj_neg`.
2. **Gaussian camera-location probability spaces and tails**: `gaussianCameraMeasure`,
   `gaussianErMeasure`, `stdGaussian_norm_gt_le`, `stdGaussian_single_coord_abs_gt_le`,
   `stdGaussian_single_coord_abs_sub_lt_le`, and `stdGaussian_two_coord_norm_gt_le`.
3. **Orthonormal frames and normal-projection bounds**: `pairOrthoBasis`, `rotatedOrthonormalBasis`,
   `unit_perp_net_approx`, `chernoff_half_lower_tail`, `cleanPlaneNormal_orth_cone`, and
   `cleanPlaneNormal_inner_ge`.
-/

public section

namespace Papers.arxiv_2511_02329

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace NNReal

/-! ### 1. Geometric Clean-Wedge Lower Bounds (`eq:c-well`) -/

/-- Unit normal vector to the plane spanned by the clean triangle directions
`groundTruthDir tStar j k` and `groundTruthDir tStar k i`. -/
noncomputable def cleanPlaneNormal {V : Type*} (tStar : V → EuclideanSpace ℝ (Fin 3))
    (i j k : V) : EuclideanSpace ℝ (Fin 3) :=
  let v := (groundTruthDir tStar j k).cross (groundTruthDir tStar k i)
  ‖v‖⁻¹ • v

/-- Definitional unfolding of `cleanPlaneNormal`. -/
theorem cleanPlaneNormal_def {V : Type*} (tStar : V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    cleanPlaneNormal tStar i j k =
      ‖(groundTruthDir tStar j k).cross (groundTruthDir tStar k i)‖⁻¹ •
        ((groundTruthDir tStar j k).cross (groundTruthDir tStar k i)) := by
  unfold cleanPlaneNormal
  rfl

/-- Normal-projection lower bound (`eq:c-well`, corrected for the factor `1 / π`): if `‖n‖ = 1`
is orthogonal to every vector in `aabConeSet b c` (assumed nonempty) and `‖γij‖ = 1`, then
`(1 / Real.pi) * |⟪γij, n⟫_ℝ| ≤ aabInconsistency γij b c`. -/
theorem aabInconsistency_ge_inv_pi_abs_inner
    {γij b c n : EuclideanSpace ℝ (Fin 3)}
    (hγij : ‖γij‖ = 1) (hn : ‖n‖ = 1) (hne : (aabConeSet b c).Nonempty)
    (horth : ∀ γ ∈ aabConeSet b c, ⟪γ, n⟫_ℝ = 0) :
    (1 / Real.pi) * |⟪γij, n⟫_ℝ| ≤ aabInconsistency γij b c := by
  rw [aabInconsistency_def]
  refine le_csInf ?_ ?_
  · rcases hne with ⟨γ₀, hγ₀⟩
    exact ⟨InnerProductGeometry.angle γij γ₀ / Real.pi, γ₀, hγ₀, rfl⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    have hγ_norm : ‖γ‖ = 1 := (mem_aabConeSet_iff.mp hγ).1
    have hγ_orth : ⟪γ, n⟫_ℝ = 0 := horth γ hγ
    have hdiff_inner : |⟪γij, n⟫_ℝ| = |⟪γij - γ, n⟫_ℝ| := by
      rw [inner_sub_left, hγ_orth, sub_zero]
    have hcs : |⟪γij - γ, n⟫_ℝ| ≤ ‖γij - γ‖ := by
      calc |⟪γij - γ, n⟫_ℝ| ≤ ‖γij - γ‖ * ‖n‖ := abs_real_inner_le_norm _ _
        _ = ‖γij - γ‖ := by rw [hn, mul_one]
    have hchord : ‖γij - γ‖ ≤ InnerProductGeometry.angle γij γ := by
      rw [InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle hγij hγ_norm]
      have h0 : 0 ≤ InnerProductGeometry.angle γij γ / 2 :=
        div_nonneg (InnerProductGeometry.angle_nonneg _ _) zero_le_two
      linarith [Real.sin_le h0]
    have hle : |⟪γij, n⟫_ℝ| ≤ InnerProductGeometry.angle γij γ :=
      hdiff_inner ▸ hcs.trans hchord
    calc (1 / Real.pi) * |⟪γij, n⟫_ℝ|
        = |⟪γij, n⟫_ℝ| / Real.pi := by ring
      _ ≤ InnerProductGeometry.angle γij γ / Real.pi :=
          div_le_div_of_nonneg_right hle Real.pi_pos.le

/-- Orthogonal projection norm identity: for unit vectors `γ, γStar`,
`‖γ - ⟪γ, γStar⟫_ℝ • γStar‖ = Real.sin (Real.pi * angularCorruption γ γStar)`. -/
theorem norm_orthProj_eq_sin_pi_angularCorruption
    {γ γStar : EuclideanSpace ℝ (Fin 3)} (hγ : ‖γ‖ = 1) (hγStar : ‖γStar‖ = 1) :
    ‖γ - ⟪γ, γStar⟫_ℝ • γStar‖ = Real.sin (Real.pi * angularCorruption γ γStar) := by
  have hne : γ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hγ; norm_num at hγ
  have hproj := orthProjResidual_norm_eq (u := γ) (γ := γStar) hγStar hne
  rw [hγ, one_mul] at hproj
  rw [angularCorruption_def, mul_div_cancel₀ _ Real.pi_ne_zero]
  exact hproj

/-- Jordan lower bound on the orthogonal projection norm when `angularCorruption γ γStar ≤ 1 / 2`:
`2 * angularCorruption γ γStar ≤ ‖γ - ⟪γ, γStar⟫_ℝ • γStar‖`. -/
theorem two_mul_angularCorruption_le_norm_orthProj
    {γ γStar : EuclideanSpace ℝ (Fin 3)} (hγ : ‖γ‖ = 1) (hγStar : ‖γStar‖ = 1)
    (hs : angularCorruption γ γStar ≤ 1 / 2) :
    2 * angularCorruption γ γStar ≤ ‖γ - ⟪γ, γStar⟫_ℝ • γStar‖ := by
  rw [norm_orthProj_eq_sin_pi_angularCorruption hγ hγStar]
  have hs0 : 0 ≤ angularCorruption γ γStar := angularCorruption_nonneg γ γStar
  have h0 : 0 ≤ Real.pi * angularCorruption γ γStar := mul_nonneg Real.pi_pos.le hs0
  have hpi2 : Real.pi * angularCorruption γ γStar ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin h0 hpi2
  have heq : (2 / Real.pi) * (Real.pi * angularCorruption γ γStar) =
      2 * angularCorruption γ γStar := by
    field_simp [Real.pi_ne_zero]
  linarith

/-- Antipodal-regime clean-wedge inconsistency lower bound (`s̃* > 1/2`, `⟪γij, γijStar⟫ ≤ -√3/2`):
if both wedge rays `γikStar` and `γkjStar` have orthogonal projection norm at least `δ`
relative to `γijStar` while `‖γij - ⟪γij, γijStar⟫ • γijStar‖ ≤ δ / 4`, then
`min (Real.sqrt 3 / 2) (δ / 4) / Real.pi ≤ aabInconsistency γij (-γkjStar) (-γikStar)`. -/
theorem aabInconsistency_ge_of_orthProj_neg
    {γij γijStar γikStar γkjStar : EuclideanSpace ℝ (Fin 3)} {δ : ℝ}
    (hγij : ‖γij‖ = 1) (hγijStar : ‖γijStar‖ = 1)
    (hγikStar : ‖γikStar‖ = 1) (hγkjStar : ‖γkjStar‖ = 1)
    (hcone : γijStar ∈ aabConeSet (-γkjStar) (-γikStar))
    (hneg : ⟪γij, γijStar⟫_ℝ ≤ -(Real.sqrt 3 / 2))
    (hik_δ : δ ≤ ‖γikStar - ⟪γikStar, γijStar⟫_ℝ • γijStar‖)
    (hkj_δ : δ ≤ ‖γkjStar - ⟪γkjStar, γijStar⟫_ℝ • γijStar‖)
    (hij_δ : ‖γij - ⟪γij, γijStar⟫_ℝ • γijStar‖ ≤ δ / 4) :
    min (Real.sqrt 3 / 2) (δ / 4) / Real.pi ≤ aabInconsistency γij (-γkjStar) (-γikStar) := by
  by_cases hδ : δ ≤ 0
  · have hmin_nonpos : min (Real.sqrt 3 / 2) (δ / 4) ≤ 0 :=
      (min_le_right _ _).trans (by linarith)
    exact (div_nonpos_of_nonpos_of_nonneg hmin_nonpos Real.pi_pos.le).trans
      (aabInconsistency_nonneg _ _ _)
  have hδ_nn : 0 ≤ δ := le_of_not_ge hδ
  rw [aabInconsistency_def]
  refine le_csInf ⟨InnerProductGeometry.angle γij γijStar / Real.pi, γijStar, hcone, rfl⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hγ_norm : ‖γ‖ = 1 := (mem_aabConeSet_iff.mp hγ).1
  have hchord : ‖γij - γ‖ ≤ InnerProductGeometry.angle γij γ := by
    rw [InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle hγij hγ_norm]
    have h0 : 0 ≤ InnerProductGeometry.angle γij γ / 2 :=
      div_nonneg (InnerProductGeometry.angle_nonneg _ _) zero_le_two
    linarith [Real.sin_le h0]
  have hmin_le : min (Real.sqrt 3 / 2) (δ / 4) ≤ ‖γij - γ‖ := by
    by_cases hpos : 0 < ⟪γ, γijStar⟫_ℝ
    · have h1 : Real.sqrt 3 / 2 ≤ ‖γij - γ‖ := by
        have hcs : |⟪γij - γ, γijStar⟫_ℝ| ≤ ‖γij - γ‖ := by
          calc |⟪γij - γ, γijStar⟫_ℝ| ≤ ‖γij - γ‖ * ‖γijStar‖ := abs_real_inner_le_norm _ _
            _ = ‖γij - γ‖ := by rw [hγijStar, mul_one]
        have heq : ⟪γij - γ, γijStar⟫_ℝ = ⟪γij, γijStar⟫_ℝ - ⟪γ, γijStar⟫_ℝ := inner_sub_left _ _ _
        have habs : Real.sqrt 3 / 2 ≤ |⟪γij - γ, γijStar⟫_ℝ| := by
          rw [heq, abs_of_nonpos (by linarith [Real.sqrt_nonneg 3])]
          linarith
        exact habs.trans hcs
      exact (min_le_left _ _).trans h1
    · push Not at hpos
      rw [mem_aabConeSet_iff_pos_comb] at hγ hcone
      obtain ⟨_, u, v, hu, hv, hγ_eq⟩ := hγ
      obtain ⟨_, u₀, v₀, hu₀, hv₀, hstar_eq⟩ := hcone
      have hneg_neg : ∀ x : EuclideanSpace ℝ (Fin 3), - -x = x := neg_neg
      simp only [hneg_neg] at hγ_eq hstar_eq
      have hproj_id : ∀ x : EuclideanSpace ℝ (Fin 3),
          ‖x - ⟪x, γijStar⟫_ℝ • γijStar‖ ≤ ‖x‖ := fun x ↦ by
        have horth : ⟪x - ⟪x, γijStar⟫_ℝ • γijStar, ⟪x, γijStar⟫_ℝ • γijStar⟫_ℝ = 0 := by
          simp only [inner_smul_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, hγijStar, one_pow, mul_one, sub_self, mul_zero]
        have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
        have hsum : (x - ⟪x, γijStar⟫_ℝ • γijStar) + ⟪x, γijStar⟫_ℝ • γijStar = x := by abel
        rw [hsum] at hpyth
        have hsq : ‖x - ⟪x, γijStar⟫_ℝ • γijStar‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          nlinarith [sq_nonneg ‖⟪x, γijStar⟫_ℝ • γijStar‖]
        nlinarith [norm_nonneg (x - ⟪x, γijStar⟫_ℝ • γijStar), norm_nonneg x]
      have hproj_sub : ∀ x y : EuclideanSpace ℝ (Fin 3),
          (x - ⟪x, γijStar⟫_ℝ • γijStar) - (y - ⟪y, γijStar⟫_ℝ • γijStar) =
            (x - y) - ⟪x - y, γijStar⟫_ℝ • γijStar := fun x y ↦ by
        rw [inner_sub_left, sub_smul]
        abel
      have hproj_γ_ge : δ / 2 ≤ ‖γ - ⟪γ, γijStar⟫_ℝ • γijStar‖ := by
        by_cases huv : u / u₀ ≤ v / v₀
        · let c : ℝ := u / u₀
          let t : ℝ := v - (u / u₀) * v₀
          have hc : 0 < c := div_pos hu hu₀
          have ht : 0 ≤ t := by
            have hle : (u / u₀) * v₀ ≤ v := by rw [← le_div_iff₀ hv₀]; exact huv
            linarith
          have hγ_decomp : γ = c • γijStar + t • γkjStar := by
            rw [hγ_eq, hstar_eq]
            ext i
            dsimp [c, t]
            field_simp [hu₀.ne']
            ring
          have hinner_γ : c + t * ⟪γkjStar, γijStar⟫_ℝ ≤ 0 := by
            have h1 : ⟪c • γijStar + t • γkjStar, γijStar⟫_ℝ =
                c + t * ⟪γkjStar, γijStar⟫_ℝ := by
              simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
                real_inner_self_eq_norm_sq, hγijStar, one_pow, mul_one]
            rw [← hγ_decomp] at h1
            linarith
          have hcs_kj : -⟪γkjStar, γijStar⟫_ℝ ≤ 1 := by
            have := abs_real_inner_le_norm γkjStar γijStar
            rw [hγkjStar, hγijStar, mul_one] at this
            linarith [neg_le_abs ⟪γkjStar, γijStar⟫_ℝ]
          have hc_le_t : c ≤ t := by
            have hmul : t * (-⟪γkjStar, γijStar⟫_ℝ) ≤ t * 1 :=
              mul_le_mul_of_nonneg_left hcs_kj ht
            linarith
          have hone_le_2t : 1 ≤ 2 * t := by
            calc (1 : ℝ) = ‖γ‖ := hγ_norm.symm
              _ = ‖c • γijStar + t • γkjStar‖ := by rw [hγ_decomp]
              _ ≤ ‖c • γijStar‖ + ‖t • γkjStar‖ := norm_add_le _ _
              _ = c + t := by
                  rw [norm_smul, Real.norm_of_nonneg hc.le, hγijStar, mul_one,
                    norm_smul, Real.norm_of_nonneg ht, hγkjStar, mul_one]
              _ ≤ 2 * t := by linarith
          have hproj_eq : γ - ⟪γ, γijStar⟫_ℝ • γijStar =
              t • (γkjStar - ⟪γkjStar, γijStar⟫_ℝ • γijStar) := by
            rw [hγ_decomp]
            simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
              real_inner_self_eq_norm_sq, hγijStar, one_pow, mul_one, add_smul, smul_sub, smul_smul]
            abel
          rw [hproj_eq, norm_smul, Real.norm_of_nonneg ht]
          calc δ / 2 = (1 / 2) * δ := by ring
            _ ≤ t * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_nn
            _ ≤ t * ‖γkjStar - ⟪γkjStar, γijStar⟫_ℝ • γijStar‖ :=
                mul_le_mul_of_nonneg_left hkj_δ ht
        · push Not at huv
          let c : ℝ := v / v₀
          let t : ℝ := u - (v / v₀) * u₀
          have hc : 0 < c := div_pos hv hv₀
          have ht : 0 ≤ t := by
            have hle : (v / v₀) * u₀ ≤ u := by rw [← le_div_iff₀ hu₀]; exact huv.le
            linarith
          have hγ_decomp : γ = c • γijStar + t • γikStar := by
            rw [hγ_eq, hstar_eq]
            ext i
            dsimp [c, t]
            field_simp [hv₀.ne']
            ring
          have hinner_γ : c + t * ⟪γikStar, γijStar⟫_ℝ ≤ 0 := by
            have h1 : ⟪c • γijStar + t • γikStar, γijStar⟫_ℝ =
                c + t * ⟪γikStar, γijStar⟫_ℝ := by
              simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
                real_inner_self_eq_norm_sq, hγijStar, one_pow, mul_one]
            rw [← hγ_decomp] at h1
            linarith
          have hcs_ik : -⟪γikStar, γijStar⟫_ℝ ≤ 1 := by
            have := abs_real_inner_le_norm γikStar γijStar
            rw [hγikStar, hγijStar, mul_one] at this
            linarith [neg_le_abs ⟪γikStar, γijStar⟫_ℝ]
          have hc_le_t : c ≤ t := by
            have hmul : t * (-⟪γikStar, γijStar⟫_ℝ) ≤ t * 1 :=
              mul_le_mul_of_nonneg_left hcs_ik ht
            linarith
          have hone_le_2t : 1 ≤ 2 * t := by
            calc (1 : ℝ) = ‖γ‖ := hγ_norm.symm
              _ = ‖c • γijStar + t • γikStar‖ := by rw [hγ_decomp]
              _ ≤ ‖c • γijStar‖ + ‖t • γikStar‖ := norm_add_le _ _
              _ = c + t := by
                  rw [norm_smul, Real.norm_of_nonneg hc.le, hγijStar, mul_one,
                    norm_smul, Real.norm_of_nonneg ht, hγikStar, mul_one]
              _ ≤ 2 * t := by linarith
          have hproj_eq : γ - ⟪γ, γijStar⟫_ℝ • γijStar =
              t • (γikStar - ⟪γikStar, γijStar⟫_ℝ • γijStar) := by
            rw [hγ_decomp]
            simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
              real_inner_self_eq_norm_sq, hγijStar, one_pow, mul_one, add_smul, smul_sub, smul_smul]
            abel
          rw [hproj_eq, norm_smul, Real.norm_of_nonneg ht]
          calc δ / 2 = (1 / 2) * δ := by ring
            _ ≤ t * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_nn
            _ ≤ t * ‖γikStar - ⟪γikStar, γijStar⟫_ℝ • γijStar‖ :=
                mul_le_mul_of_nonneg_left hik_δ ht
      have htri : ‖γ - ⟪γ, γijStar⟫_ℝ • γijStar‖ ≤
          ‖γij - ⟪γij, γijStar⟫_ℝ • γijStar‖ + ‖(γ - γij) - ⟪γ - γij, γijStar⟫_ℝ • γijStar‖ := by
        have h := norm_add_le (γij - ⟪γij, γijStar⟫_ℝ • γijStar)
          ((γ - ⟪γ, γijStar⟫_ℝ • γijStar) - (γij - ⟪γij, γijStar⟫_ℝ • γijStar))
        rw [add_sub_cancel, hproj_sub] at h
        exact h
      have hdiff_ge : δ / 4 ≤ ‖γij - γ‖ := by
        have h1 := hproj_id (γ - γij)
        rw [norm_sub_rev γ γij] at h1
        linarith
      exact (min_le_right _ _).trans hdiff_ge
  exact div_le_div_of_nonneg_right (hmin_le.trans hchord) Real.pi_pos.le

/-! ### 2. Gaussian Camera Location Space, Tails, and Anti-Concentration -/

/-- Joint probability measure of `n` i.i.d. standard 3D Gaussian camera locations
`tStar i ~ stdGaussian (EuclideanSpace ℝ (Fin 3))`. -/
noncomputable def gaussianCameraMeasure (n : ℕ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin 3)) :=
  Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin 3))

/-- `gaussianCameraMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureGaussianCamera (n : ℕ) :
    IsProbabilityMeasure (gaussianCameraMeasure n) := by
  unfold gaussianCameraMeasure
  infer_instance

/-- Joint product probability measure on i.i.d. standard 3D Gaussian camera locations and the
Erdős–Rényi + independent edge-corruption sample space `erOmega n`. -/
noncomputable def gaussianErMeasure (n : ℕ) (p q : unitInterval) :
    Measure ((Fin n → EuclideanSpace ℝ (Fin 3)) × erOmega n) :=
  (gaussianCameraMeasure n).prod (erMeasure n p q)

/-- `gaussianCameraMeasure n` equals the `n`-fold product of `stdGaussian`. -/
theorem gaussianCameraMeasure_eq_pi (n : ℕ) :
    gaussianCameraMeasure n =
      Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin 3)) := by
  unfold gaussianCameraMeasure
  rfl

/-- `gaussianErMeasure n p q` is a probability measure. -/
instance instIsProbabilityMeasureGaussianEr (n : ℕ) (p q : unitInterval) :
    IsProbabilityMeasure (gaussianErMeasure n p q) := by
  unfold gaussianErMeasure
  infer_instance

/-- `gaussianErMeasure n p q` equals the product of `gaussianCameraMeasure n` and
`erMeasure n p q`. -/
theorem gaussianErMeasure_eq_prod (n : ℕ) (p q : unitInterval) :
    gaussianErMeasure n p q = (gaussianCameraMeasure n).prod (erMeasure n p q) := by
  unfold gaussianErMeasure
  rfl

private lemma gaussianReal_abs_ge_le {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real {x : ℝ | r ≤ |x|} ≤ 2 * Real.exp (-r ^ 2 / 2) := by
  have hpos : (gaussianReal 0 1).real {x : ℝ | r ≤ x} ≤ Real.exp (-r ^ 2 / 2) := by
    have hmgf := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) r hr
      (integrable_exp_mul_gaussianReal r)
    rw [mgf_id_gaussianReal] at hmgf
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul] at hmgf
    rw [← Real.exp_add] at hmgf
    have hset : {x : ℝ | r ≤ x} = {x : ℝ | r ≤ id x} := rfl
    have hexp : -r * r + r ^ 2 / 2 = -r ^ 2 / 2 := by ring
    rw [hset]
    rw [hexp] at hmgf
    exact hmgf
  have hneg : (gaussianReal 0 1).real {x : ℝ | x ≤ -r} ≤ Real.exp (-r ^ 2 / 2) := by
    have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    have hmeas : MeasurableSet {x : ℝ | r ≤ x} := measurableSet_le measurable_const measurable_id
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' {x : ℝ | r ≤ x} = {x : ℝ | x ≤ -r} := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    have heq : (gaussianReal 0 1).real {x : ℝ | x ≤ -r} =
        (gaussianReal 0 1).real {x : ℝ | r ≤ x} := by
      calc (gaussianReal 0 1).real {x : ℝ | x ≤ -r}
          = ((gaussianReal 0 1).map (fun x : ℝ ↦ -x) {x : ℝ | r ≤ x}).toReal := by
              rw [measureReal_def, Measure.map_apply measurable_neg hmeas, hpre]
        _ = (gaussianReal 0 1).real {x : ℝ | r ≤ x} := by
              rw [hmap, ← measureReal_def]
    rwa [heq]
  have hunion : {x : ℝ | r ≤ |x|} ⊆ {x : ℝ | r ≤ x} ∪ {x : ℝ | x ≤ -r} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rcases le_abs.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  exact (measureReal_mono hunion).trans ((measureReal_union_le _ _).trans (by linarith))

private lemma gaussianReal_abs_sub_lt_le (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (gaussianReal 0 1).real {x : ℝ | |x - c| < δ} ≤ δ := by
  have hset : {x : ℝ | |x - c| < δ} = Set.Ioo (c - δ) (c + δ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, abs_sub_lt_iff]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset, measureReal_def, gaussianReal_apply 0 one_ne_zero]
  have h2pi : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    linarith [Real.pi_gt_three]
  have hpdf_le : ∀ x, gaussianPDF 0 1 x ≤ ENNReal.ofReal (1 / 2 : ℝ) := fun x ↦ by
    rw [gaussianPDF]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hinv : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [NNReal.coe_one, mul_one, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2pi.le
    calc (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
          Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
        ≤ (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ 1 / 2 := by linarith
  have hlint : ∫⁻ x in Set.Ioo (c - δ) (c + δ), gaussianPDF 0 1 x ≤
      ENNReal.ofReal δ := by
    calc ∫⁻ x in Set.Ioo (c - δ) (c + δ), gaussianPDF 0 1 x
        ≤ ∫⁻ _x in Set.Ioo (c - δ) (c + δ), ENNReal.ofReal (1 / 2 : ℝ) :=
          setLIntegral_mono' measurableSet_Ioo fun x _ ↦ hpdf_le x
      _ = ENNReal.ofReal (1 / 2 : ℝ) * volume (Set.Ioo (c - δ) (c + δ)) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal ((c + δ) - (c - δ)) := by
          rw [Real.volume_Ioo]
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * ((c + δ) - (c - δ))) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
      _ = ENNReal.ofReal δ := by
          congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal hδ.le hlint

private lemma stdGaussian_eval_orthonormal_eq
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (j : Fin 3) :
    (stdGaussian (EuclideanSpace ℝ (Fin 3))).map (fun v ↦ ⟪v, b j⟫_ℝ) = gaussianReal 0 1 := by
  have hstd := stdGaussian_eq_map_pi_orthonormalBasis b
  have hrepr_meas : Measurable (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, x i • b i) := by fun_prop
  have hproj_meas : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪v, b j⟫_ℝ) := by fun_prop
  rw [hstd, Measure.map_map hproj_meas hrepr_meas]
  have hcomp : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪v, b j⟫_ℝ) ∘
      (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, x i • b i) = fun x : Fin 3 → ℝ ↦ x j := by
    ext x
    simp only [Function.comp_apply, sum_inner, inner_smul_left, RCLike.conj_to_real]
    rw [Finset.sum_eq_single j]
    · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
    · intro i _ hij
      rw [b.orthonormal.2 hij, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hcomp]
  exact (measurePreserving_eval (fun _ : Fin 3 ↦ gaussianReal 0 1) j).map_eq

/-- Upper-tail norm bound for a standard 3D Gaussian vector:
`P(R < ‖v‖) ≤ 6 * exp (-R^2 / 6)` for `0 ≤ R`. -/
lemma stdGaussian_norm_gt_le {R : ℝ} (hR : 0 ≤ R) :
    (stdGaussian (EuclideanSpace ℝ (Fin 3))).real {v | R < ‖v‖} ≤
      6 * Real.exp (-R ^ 2 / 6) := by
  let b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    EuclideanSpace.basisFun (Fin 3) ℝ
  have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin 3),
      ‖v‖ ^ 2 = ∑ j : Fin 3, ⟪v, b j⟫_ℝ ^ 2 := fun v ↦ by
    have hnorm := b.sum_inner_mul_inner v v
    rw [real_inner_self_eq_norm_sq] at hnorm
    rw [← hnorm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (b j) v, sq]
  have hsub : {v : EuclideanSpace ℝ (Fin 3) | R < ‖v‖} ⊆
      ⋃ j : Fin 3, {v : EuclideanSpace ℝ (Fin 3) | R / Real.sqrt 3 ≤ |⟪v, b j⟫_ℝ|} := by
    intro v hv
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hv ⊢
    by_contra hnone
    push Not at hnone
    have hsq : ∀ j : Fin 3, ⟪v, b j⟫_ℝ ^ 2 < R ^ 2 / 3 := fun j ↦ by
      have h1 := hnone j
      have hsq1 : |⟪v, b j⟫_ℝ| ^ 2 < (R / Real.sqrt 3) ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg ⟪v, b j⟫_ℝ, div_nonneg hR (Real.sqrt_nonneg 3)]) h1
      rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)] at hsq1
      exact hsq1
    have hsum_lt : ∑ j : Fin 3, ⟪v, b j⟫_ℝ ^ 2 < ∑ _j : Fin 3, R ^ 2 / 3 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hsq j
    have hsum_eq : ∑ _j : Fin 3, R ^ 2 / 3 = R ^ 2 := by simp; ring
    have hnorm2 : R ^ 2 < ‖v‖ ^ 2 := sq_lt_sq' (by linarith) hv
    linarith [hnorm_sq v]
  have hterm : ∀ j : Fin 3,
      (stdGaussian (EuclideanSpace ℝ (Fin 3))).real
          {v : EuclideanSpace ℝ (Fin 3) | R / Real.sqrt 3 ≤ |⟪v, b j⟫_ℝ|} ≤
        2 * Real.exp (-R ^ 2 / 6) := fun j ↦ by
    have hmap := stdGaussian_eval_orthonormal_eq b j
    have hf : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪v, b j⟫_ℝ) := by fun_prop
    have hmeas : MeasurableSet {x : ℝ | R / Real.sqrt 3 ≤ |x|} :=
      measurableSet_le measurable_const (by fun_prop)
    have hpre : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪v, b j⟫_ℝ) ⁻¹'
        {x : ℝ | R / Real.sqrt 3 ≤ |x|} =
        {v : EuclideanSpace ℝ (Fin 3) | R / Real.sqrt 3 ≤ |⟪v, b j⟫_ℝ|} := rfl
    have heq : (gaussianReal 0 1).real {x : ℝ | R / Real.sqrt 3 ≤ |x|} =
        (stdGaussian (EuclideanSpace ℝ (Fin 3))).real
          {v : EuclideanSpace ℝ (Fin 3) | R / Real.sqrt 3 ≤ |⟪v, b j⟫_ℝ|} := by
      rw [← hmap, measureReal_def, Measure.map_apply hf hmeas, hpre, ← measureReal_def]
    rw [← heq]
    have hbd := gaussianReal_abs_ge_le (div_nonneg hR (Real.sqrt_nonneg 3))
    have hexp_eq : -(R / Real.sqrt 3) ^ 2 / 2 = -R ^ 2 / 6 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      ring
    rwa [hexp_eq] at hbd
  calc (stdGaussian (EuclideanSpace ℝ (Fin 3))).real {v | R < ‖v‖}
      ≤ (stdGaussian (EuclideanSpace ℝ (Fin 3))).real
          (⋃ j : Fin 3, {v | R / Real.sqrt 3 ≤ |⟪v, b j⟫_ℝ|}) :=
        measureReal_mono hsub
    _ = (stdGaussian (EuclideanSpace ℝ (Fin 3))).real
          (⋃ j ∈ (Finset.univ : Finset (Fin 3)),
            {v : EuclideanSpace ℝ (Fin 3) | R / Real.sqrt 3 ≤ |⟪v, b j⟫_ℝ|}) := by
        simp only [Finset.mem_univ, Set.iUnion_true]
    _ ≤ ∑ j : Fin 3, (stdGaussian (EuclideanSpace ℝ (Fin 3))).real
          {v | R / Real.sqrt 3 ≤ |⟪v, b j⟫_ℝ|} :=
        measureReal_biUnion_finset_le Finset.univ _
    _ ≤ ∑ _j : Fin 3, 2 * Real.exp (-R ^ 2 / 6) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 6 * Real.exp (-R ^ 2 / 6) := by simp; ring

/-- Coordinate upper-tail bound for a standard 3D Gaussian vector along any orthonormal basis
vector: `P(r ≤ |⟪v, b j⟫|) ≤ 2 * exp (-r^2 / 2)`. -/
lemma stdGaussian_single_coord_abs_gt_le
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (j : Fin 3) {r : ℝ} (hr : 0 ≤ r) :
    (stdGaussian (EuclideanSpace ℝ (Fin 3))).real {v | r ≤ |⟪v, b j⟫_ℝ|} ≤
      2 * Real.exp (-r ^ 2 / 2) := by
  have hmap := stdGaussian_eval_orthonormal_eq b j
  have hf : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪v, b j⟫_ℝ) := by fun_prop
  have hmeas : MeasurableSet {x : ℝ | r ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  have heq : (gaussianReal 0 1).real {x : ℝ | r ≤ |x|} =
      (stdGaussian (EuclideanSpace ℝ (Fin 3))).real {v | r ≤ |⟪v, b j⟫_ℝ|} := by
    rw [← hmap, measureReal_def, Measure.map_apply hf hmeas, ← measureReal_def]
    rfl
  rw [← heq]
  exact gaussianReal_abs_ge_le hr

/-- Anti-concentration of a single orthonormal coordinate of a standard 3D Gaussian vector:
`P(|⟪v, b j⟫ - c| < δ) ≤ δ` for `0 < δ`. -/
lemma stdGaussian_single_coord_abs_sub_lt_le
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (j : Fin 3) (c : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussian (EuclideanSpace ℝ (Fin 3))).real {v | |⟪v, b j⟫_ℝ - c| < δ} ≤ δ := by
  have hmap := stdGaussian_eval_orthonormal_eq b j
  have hf : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪v, b j⟫_ℝ) := by fun_prop
  have hmeas : MeasurableSet {x : ℝ | |x - c| < δ} :=
    measurableSet_lt (by fun_prop) measurable_const
  have heq : (gaussianReal 0 1).real {x : ℝ | |x - c| < δ} =
      (stdGaussian (EuclideanSpace ℝ (Fin 3))).real {v | |⟪v, b j⟫_ℝ - c| < δ} := by
    rw [← hmap, measureReal_def, Measure.map_apply hf hmeas, ← measureReal_def]
    rfl
  rw [← heq]
  exact gaussianReal_abs_sub_lt_le c hδ

/-- Two-dimensional perpendicular norm tail bound for a standard 3D Gaussian vector:
`P(4 < √(⟪v, b 1⟫^2 + ⟪v, b 2⟫^2)) ≤ 1 / 12`. -/
lemma stdGaussian_two_coord_norm_gt_le
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    (stdGaussian (EuclideanSpace ℝ (Fin 3))).real
        {v | 4 < Real.sqrt (⟪v, b 1⟫_ℝ ^ 2 + ⟪v, b 2⟫_ℝ ^ 2)} ≤ 1 / 12 := by
  have hsub : {v : EuclideanSpace ℝ (Fin 3) | 4 < Real.sqrt (⟪v, b 1⟫_ℝ ^ 2 + ⟪v, b 2⟫_ℝ ^ 2)} ⊆
      {v | 2 * Real.sqrt 2 ≤ |⟪v, b 1⟫_ℝ|} ∪ {v | 2 * Real.sqrt 2 ≤ |⟪v, b 2⟫_ℝ|} := by
    intro v hv
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hv ⊢
    by_contra hnone
    push Not at hnone
    have hsq1 : ⟪v, b 1⟫_ℝ ^ 2 < 8 := by
      have := sq_lt_sq' (by linarith [abs_nonneg ⟪v, b 1⟫_ℝ, Real.sqrt_nonneg 2]) hnone.1
      rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)] at this
      linarith
    have hsq2 : ⟪v, b 2⟫_ℝ ^ 2 < 8 := by
      have := sq_lt_sq' (by linarith [abs_nonneg ⟪v, b 2⟫_ℝ, Real.sqrt_nonneg 2]) hnone.2
      rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)] at this
      linarith
    have hsq : Real.sqrt (⟪v, b 1⟫_ℝ ^ 2 + ⟪v, b 2⟫_ℝ ^ 2) < 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    linarith
  have h1 := stdGaussian_single_coord_abs_gt_le b 1 (r := 2 * Real.sqrt 2) (by positivity)
  have h2 := stdGaussian_single_coord_abs_gt_le b 2 (r := 2 * Real.sqrt 2) (by positivity)
  have hexp_eq : -(2 * Real.sqrt 2) ^ 2 / 2 = -4 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [hexp_eq] at h1 h2
  have hexp4 : Real.exp (-4 : ℝ) ≤ 1 / 48 := by
    have h27 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (27 / 10 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
      pow_lt_pow_left₀ h27 (by norm_num) (by norm_num)
    have hexp4_eq : Real.exp 1 ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp4_eq] at hpow
    have hge48 : (48 : ℝ) < Real.exp 4 := by linarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hge48.le
  calc (stdGaussian (EuclideanSpace ℝ (Fin 3))).real
        {v | 4 < Real.sqrt (⟪v, b 1⟫_ℝ ^ 2 + ⟪v, b 2⟫_ℝ ^ 2)}
      ≤ (stdGaussian (EuclideanSpace ℝ (Fin 3))).real
          ({v | 2 * Real.sqrt 2 ≤ |⟪v, b 1⟫_ℝ|} ∪ {v | 2 * Real.sqrt 2 ≤ |⟪v, b 2⟫_ℝ|}) :=
        measureReal_mono hsub
    _ ≤ (stdGaussian (EuclideanSpace ℝ (Fin 3))).real {v | 2 * Real.sqrt 2 ≤ |⟪v, b 1⟫_ℝ|} +
        (stdGaussian (EuclideanSpace ℝ (Fin 3))).real {v | 2 * Real.sqrt 2 ≤ |⟪v, b 2⟫_ℝ|} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-4) + 2 * Real.exp (-4) := add_le_add h1 h2
    _ ≤ 1 / 12 := by linarith

/-! ### 3. Orthonormal Frame Construction, $\epsilon$-Net on $S^1$, and Clean-Plane Normals -/

private lemma euc3_std_norm_sq (x y z : ℝ) :
    ‖WithLp.toLp 2 (![x, y, z] : Fin 3 → ℝ)‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma euc3_std_inner (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪WithLp.toLp 2 (![x₁, y₁, z₁] : Fin 3 → ℝ),
      WithLp.toLp 2 (![x₂, y₂, z₂] : Fin 3 → ℝ)⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct,
    Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private noncomputable def mkOrthonormalBasisFin3
    {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫_ℝ = 0) (h13 : ⟪e₁, e₃⟫_ℝ = 0) (h23 : ⟪e₂, e₃⟫_ℝ = 0) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![e₁, e₂, e₃]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, h1, h2, h3, h12, h13, h23, real_inner_comm]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  (basisOfOrthonormalOfCardEqFinrank hv hcard).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hv)

private lemma mkOrthonormalBasisFin3_apply
    {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫_ℝ = 0) (h13 : ⟪e₁, e₃⟫_ℝ = 0) (h23 : ⟪e₂, e₃⟫_ℝ = 0) :
    (mkOrthonormalBasisFin3 h1 h2 h3 h12 h13 h23 0 = e₁) ∧
      (mkOrthonormalBasisFin3 h1 h2 h3 h12 h13 h23 1 = e₂) ∧
      (mkOrthonormalBasisFin3 h1 h2 h3 h12 h13 h23 2 = e₃) := by
  dsimp [mkOrthonormalBasisFin3]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [coe_basisOfOrthonormalOfCardEqFinrank]

/-- Complementary basis vectors `(e₂, e₃)` completing a unit vector `e₁` to an orthonormal
basis of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def pairOrthoBasisVecs (e₁ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let w : EuclideanSpace ℝ (Fin 3) := if e₁.cross x = 0 then y else x
  let e₂ : EuclideanSpace ℝ (Fin 3) := ‖e₁.cross w‖⁻¹ • (e₁.cross w)
  let e₃ : EuclideanSpace ℝ (Fin 3) := e₁.cross e₂
  (e₂, e₃)

/-- Unfolding lemma for `pairOrthoBasisVecs`. -/
theorem pairOrthoBasisVecs_def (e₁ : EuclideanSpace ℝ (Fin 3)) :
    pairOrthoBasisVecs e₁ =
      let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
      let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
      let w : EuclideanSpace ℝ (Fin 3) := if e₁.cross x = 0 then y else x
      let e₂ : EuclideanSpace ℝ (Fin 3) := ‖e₁.cross w‖⁻¹ • (e₁.cross w)
      let e₃ : EuclideanSpace ℝ (Fin 3) := e₁.cross e₂
      (e₂, e₃) := by
  unfold pairOrthoBasisVecs
  rfl

private noncomputable def pairOrthoBasisAux (e₁ : EuclideanSpace ℝ (Fin 3)) (h1 : ‖e₁‖ = 1) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let w : EuclideanSpace ℝ (Fin 3) := if e₁.cross x = 0 then y else x
  let e₂ : EuclideanSpace ℝ (Fin 3) := (pairOrthoBasisVecs e₁).1
  let e₃ : EuclideanSpace ℝ (Fin 3) := (pairOrthoBasisVecs e₁).2
  have hcw : e₁.cross w ≠ 0 := by
    have hx : ‖x‖ = 1 := by nlinarith [euc3_std_norm_sq 1 0 0, norm_nonneg x]
    have hy : ‖y‖ = 1 := by nlinarith [euc3_std_norm_sq 0 1 0, norm_nonneg y]
    have hxy : ⟪x, y⟫_ℝ = 0 := by rw [euc3_std_inner]; ring
    by_cases hcx : e₁.cross x = 0
    · change e₁.cross (if e₁.cross x = 0 then y else x) ≠ 0
      simp only [hcx, ↓reduceIte]
      intro hcy
      have hsqx : ‖e₁.cross x‖ ^ 2 = 1 - ⟪e₁, x⟫_ℝ ^ 2 := by
        rw [EuclideanSpace.norm_sq_cross, h1, hx, one_pow, mul_one]
      have hsqy : ‖e₁.cross y‖ ^ 2 = 1 - ⟪e₁, y⟫_ℝ ^ 2 := by
        rw [EuclideanSpace.norm_sq_cross, h1, hy, one_pow, mul_one]
      rw [hcx, norm_zero, zero_pow two_ne_zero] at hsqx
      rw [hcy, norm_zero, zero_pow two_ne_zero] at hsqy
      have hproj_ge : ⟪e₁, x⟫_ℝ ^ 2 + ⟪e₁, y⟫_ℝ ^ 2 ≤ ‖e₁‖ ^ 2 := by
        have hrem : 0 ≤ ‖e₁ - (⟪e₁, x⟫_ℝ • x + ⟪e₁, y⟫_ℝ • y)‖ ^ 2 := sq_nonneg _
        rw [norm_sub_sq_real, inner_add_right] at hrem
        simp only [inner_smul_right, norm_add_sq_real, inner_smul_left, RCLike.conj_to_real,
          hxy, mul_zero, norm_smul, hx, hy, mul_one, Real.norm_eq_abs, sq_abs] at hrem
        linarith
      rw [h1, one_pow] at hproj_ge
      linarith
    · change e₁.cross (if e₁.cross x = 0 then y else x) ≠ 0
      simp only [hcx, ↓reduceIte]
      exact hcx
  have hcw_pos : 0 < ‖e₁.cross w‖ := norm_pos_iff.mpr hcw
  have h2 : ‖e₂‖ = 1 := by
    dsimp [e₂, pairOrthoBasisVecs]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hcw_pos.ne']
  have h12 : ⟪e₁, e₂⟫_ℝ = 0 := by
    dsimp [e₂, pairOrthoBasisVecs]
    rw [inner_smul_right, EuclideanSpace.inner_self_cross, mul_zero]
  have h3 : ‖e₃‖ = 1 := by
    have hsq : ‖e₃‖ ^ 2 = 1 := by
      change ‖e₁.cross e₂‖ ^ 2 = 1
      rw [EuclideanSpace.norm_sq_cross, h1, h2, h12]
      norm_num
    nlinarith [norm_nonneg e₃]
  have h13 : ⟪e₁, e₃⟫_ℝ = 0 := EuclideanSpace.inner_self_cross e₁ e₂
  have h23 : ⟪e₂, e₃⟫_ℝ = 0 := EuclideanSpace.inner_cross_self e₁ e₂
  mkOrthonormalBasisFin3 h1 h2 h3 h12 h13 h23

/-- Canonical orthonormal basis of `ℝ^3` whose first vector is the normalized difference
`(u - v) / ‖u - v‖` whenever `u ≠ v`. -/
noncomputable def pairOrthoBasis (u v : EuclideanSpace ℝ (Fin 3)) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  if h : u ≠ v then
    pairOrthoBasisAux (‖u - v‖⁻¹ • (u - v))
      (by
        rw [norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_sub_pos_iff.mpr h).ne')
  else EuclideanSpace.basisFun (Fin 3) ℝ

/-- First vector of `pairOrthoBasis u v` when `u ≠ v`. -/
lemma pairOrthoBasis_first {u v : EuclideanSpace ℝ (Fin 3)} (h : u ≠ v) :
    pairOrthoBasis u v 0 = ‖u - v‖⁻¹ • (u - v) := by
  dsimp [pairOrthoBasis]
  split_ifs
  all_goals first
    | contradiction
    | (dsimp [pairOrthoBasisAux]; exact (mkOrthonormalBasisFin3_apply _ _ _ _ _ _).1)

/-- Explicit coordinatewise formula for `pairOrthoBasis u v j`. -/
lemma pairOrthoBasis_apply (u v : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    pairOrthoBasis u v j =
      if u = v then EuclideanSpace.basisFun (Fin 3) ℝ j
      else
        let e₁ := ‖u - v‖⁻¹ • (u - v)
        ![e₁, (pairOrthoBasisVecs e₁).1, (pairOrthoBasisVecs e₁).2] j := by
  by_cases h : u = v
  · dsimp [pairOrthoBasis]
    split_ifs
    rfl
  · dsimp [pairOrthoBasis]
    split_ifs
    dsimp [pairOrthoBasisAux]
    fin_cases j
    · exact (mkOrthonormalBasisFin3_apply _ _ _ _ _ _).1
    · exact (mkOrthonormalBasisFin3_apply _ _ _ _ _ _).2.1
    · exact (mkOrthonormalBasisFin3_apply _ _ _ _ _ _).2.2

/-- Orthonormal basis obtained by rotating `(b 1, b 2)` through angle `φ`. -/
noncomputable def rotatedOrthonormalBasis
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (φ : ℝ) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  let e₁ := b 0
  let e₂ := b 1
  let e₃ := b 2
  let uPerp : EuclideanSpace ℝ (Fin 3) := Real.sin φ • e₂ - Real.cos φ • e₃
  let u : EuclideanSpace ℝ (Fin 3) := Real.cos φ • e₂ + Real.sin φ • e₃
  have h1 : ‖e₁‖ = 1 := b.orthonormal.1 0
  have h2 : ‖e₂‖ = 1 := b.orthonormal.1 1
  have h3 : ‖e₃‖ = 1 := b.orthonormal.1 2
  have h12 : ⟪e₁, e₂⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  have h13 : ⟪e₁, e₃⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  have h23 : ⟪e₂, e₃⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  have huPerp : ‖uPerp‖ = 1 := by
    have hsq : ‖uPerp‖ ^ 2 = 1 := by
      dsimp [uPerp]
      rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, h23, mul_zero, mul_zero,
        norm_smul, norm_smul, h2, h3, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq φ]
    nlinarith [norm_nonneg uPerp]
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      dsimp [u]
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, h23, mul_zero, mul_zero,
        norm_smul, norm_smul, h2, h3, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq φ]
    nlinarith [norm_nonneg u]
  have h1uPerp : ⟪e₁, uPerp⟫_ℝ = 0 := by
    dsimp [uPerp]
    rw [inner_sub_right, inner_smul_right, inner_smul_right, h12, h13, mul_zero, mul_zero, sub_zero]
  have h1u : ⟪e₁, u⟫_ℝ = 0 := by
    dsimp [u]
    rw [inner_add_right, inner_smul_right, inner_smul_right, h12, h13, mul_zero, mul_zero, add_zero]
  have huPerp_u : ⟪uPerp, u⟫_ℝ = 0 := by
    have h32 : ⟪e₃, e₂⟫_ℝ = 0 := by rw [real_inner_comm]; exact h23
    dsimp [uPerp, u]
    simp only [inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, h2, h3, h23, h32,
      one_pow, mul_one, mul_zero]
    ring
  mkOrthonormalBasisFin3 h1 huPerp hu h1uPerp h1u huPerp_u

/-- Basis vectors of `rotatedOrthonormalBasis b φ`. -/
lemma rotatedOrthonormalBasis_apply
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (φ : ℝ) :
    rotatedOrthonormalBasis b φ 0 = b 0 ∧
      rotatedOrthonormalBasis b φ 1 = Real.sin φ • b 1 - Real.cos φ • b 2 ∧
      rotatedOrthonormalBasis b φ 2 = Real.cos φ • b 1 + Real.sin φ • b 2 := by
  dsimp [rotatedOrthonormalBasis]
  exact mkOrthonormalBasisFin3_apply _ _ _ _ _ _

/-- Uniform `π / N`-net approximation on the unit circle in `span {b 1, b 2}`. -/
lemma unit_perp_net_approx
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {N : ℕ} (hN : 1 ≤ N) {c₂ c₃ : ℝ} (hc : c₂ ^ 2 + c₃ ^ 2 = 1) :
    ∃ ℓ : Fin N,
      ‖(c₂ • b 1 + c₃ • b 2) -
        (Real.cos (2 * Real.pi * (ℓ : ℝ) / (N : ℝ)) • b 1 +
          Real.sin (2 * Real.pi * (ℓ : ℝ) / (N : ℝ)) • b 2)‖ ≤
        Real.pi / (N : ℝ) := by
  let z : ℂ := (c₂ : ℂ) + (c₃ : ℂ) * Complex.I
  have hz_norm : ‖z‖ = 1 := by
    have hnsq : Complex.normSq z = 1 := by
      simp only [z, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      linarith
    rw [Complex.norm_def, hnsq, Real.sqrt_one]
  have hz_eq := Complex.norm_mul_exp_arg_mul_I z
  rw [hz_norm, Complex.ofReal_one, one_mul] at hz_eq
  let θ : ℝ := Complex.arg z
  have hz_eq' : (c₂ : ℂ) + (c₃ : ℂ) * Complex.I =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    calc (c₂ : ℂ) + (c₃ : ℂ) * Complex.I = Complex.exp ((θ : ℂ) * Complex.I) := hz_eq.symm
      _ = Complex.cos θ + Complex.sin θ * Complex.I := Complex.exp_mul_I θ
      _ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
          rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hc₂ : c₂ = Real.cos θ := by
    have hre := congr_arg Complex.re hz_eq'
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at hre
    exact hre
  have hc₃ : c₃ = Real.sin θ := by
    have him := congr_arg Complex.im hz_eq'
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at him
    exact him
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let t : ℝ := θ * (N : ℝ) / (2 * Real.pi)
  let k : ℤ := round t
  have hk_bound : |t - (k : ℝ)| ≤ 1 / 2 := abs_sub_round t
  let kMod : ℤ := k % (N : ℤ)
  have hkMod_nn : 0 ≤ kMod := Int.emod_nonneg k (by exact_mod_cast hN_pos.ne')
  have hkMod_lt : kMod < (N : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hN_pos)
  let ℓ : Fin N := ⟨kMod.toNat, by omega⟩
  have hℓ_eq : (ℓ : ℝ) = (kMod : ℝ) := by
    change ((kMod.toNat : ℤ) : ℝ) = (kMod : ℝ)
    rw [Int.toNat_of_nonneg hkMod_nn]
  have hdiv : ∃ q : ℤ, k = (N : ℤ) * q + kMod :=
    ⟨k / (N : ℤ), (Int.mul_ediv_add_emod k (N : ℤ)).symm⟩
  obtain ⟨q, hq⟩ := hdiv
  let φk : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
  let φℓ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
  have hφ_shift : φk = φℓ + (q : ℝ) * (2 * Real.pi) := by
    dsimp [φk, φℓ]
    rw [hℓ_eq]
    have hqR : (k : ℝ) = (N : ℝ) * (q : ℝ) + (kMod : ℝ) := by exact_mod_cast hq
    rw [hqR]
    field_simp [hN_pos.ne']
    ring
  have hcos_eq : Real.cos φℓ = Real.cos φk := by
    rw [hφ_shift, Real.cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin φℓ = Real.sin φk := by
    rw [hφ_shift, Real.sin_add_int_mul_two_pi]
  have hθ_sub : |θ - φk| ≤ Real.pi / (N : ℝ) := by
    have heq : θ - φk = (2 * Real.pi / (N : ℝ)) * (t - (k : ℝ)) := by
      dsimp [t, φk]
      field_simp [hN_pos.ne', Real.pi_ne_zero]
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    calc (2 * Real.pi / (N : ℝ)) * |t - (k : ℝ)|
        ≤ (2 * Real.pi / (N : ℝ)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hk_bound (by positivity)
      _ = Real.pi / (N : ℝ) := by ring
  have h2 : ‖b 1‖ = 1 := b.orthonormal.1 1
  have h3 : ‖b 2‖ = 1 := b.orthonormal.1 2
  have h23 : ⟪b 1, b 2⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  have hdiff_sq :
      ‖(c₂ • b 1 + c₃ • b 2) - (Real.cos φℓ • b 1 + Real.sin φℓ • b 2)‖ ^ 2 =
        (Real.cos θ - Real.cos φk) ^ 2 + (Real.sin θ - Real.sin φk) ^ 2 := by
    rw [hc₂, hc₃, hcos_eq, hsin_eq]
    have hrew : (Real.cos θ • b 1 + Real.sin θ • b 2) - (Real.cos φk • b 1 + Real.sin φk • b 2) =
        (Real.cos θ - Real.cos φk) • b 1 + (Real.sin θ - Real.sin φk) • b 2 := by
      rw [sub_smul, sub_smul]; abel
    rw [hrew, norm_add_sq_real]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, h23, mul_zero,
      norm_smul, h2, h3, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have htrig_id : (Real.cos θ - Real.cos φk) ^ 2 + (Real.sin θ - Real.sin φk) ^ 2 =
      4 * Real.sin ((θ - φk) / 2) ^ 2 := by
    have hcos_sub := Real.cos_sub θ φk
    have hsin_sq : 2 * Real.sin ((θ - φk) / 2) ^ 2 = 1 - Real.cos (θ - φk) := by
      have := Real.cos_two_mul ((θ - φk) / 2)
      rw [show 2 * ((θ - φk) / 2) = θ - φk by ring] at this
      nlinarith [Real.sin_sq_add_cos_sq ((θ - φk) / 2)]
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φk]
  have hsin_bd : |Real.sin ((θ - φk) / 2)| ≤ |θ - φk| / 2 := by
    have h1 := Real.abs_sin_le_abs (x := (θ - φk) / 2)
    rwa [abs_div, abs_two] at h1
  have hnorm_le : ‖(c₂ • b 1 + c₃ • b 2) - (Real.cos φℓ • b 1 + Real.sin φℓ • b 2)‖ ≤
      |θ - φk| := by
    have hsq_le :
        ‖(c₂ • b 1 + c₃ • b 2) - (Real.cos φℓ • b 1 + Real.sin φℓ • b 2)‖ ^ 2 ≤
          |θ - φk| ^ 2 := by
      rw [hdiff_sq, htrig_id]
      have h2_bd : (2 * |Real.sin ((θ - φk) / 2)|) ^ 2 ≤ |θ - φk| ^ 2 := by
        have hle : 2 * |Real.sin ((θ - φk) / 2)| ≤ |θ - φk| := by linarith
        exact sq_le_sq'
          (by linarith [abs_nonneg (Real.sin ((θ - φk) / 2)), abs_nonneg (θ - φk)]) hle
      linarith [sq_abs (Real.sin ((θ - φk) / 2))]
    nlinarith [norm_nonneg ((c₂ • b 1 + c₃ • b 2) - (Real.cos φℓ • b 1 + Real.sin φℓ • b 2)),
      abs_nonneg (θ - φk)]
  exact ⟨ℓ, hnorm_le.trans hθ_sub⟩

/-- Multiplicative Chernoff lower-tail bound for independent `[0, 1]`-valued variables with
individual means at least `1 / 2`: `P(∑_{i ∈ s} X_i ≤ |s| / 4) ≤ exp (-|s| / 16)`. -/
lemma chernoff_half_lower_tail {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i ∈ s, (1 / 2 : ℝ) ≤ μ[X i]) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (s.card : ℝ) / 4} ≤ Real.exp (-(s.card : ℝ) / 16) := by
  have hm_ge : (s.card : ℝ) / 2 ≤ ∑ i ∈ s, μ[X i] := by
    calc (s.card : ℝ) / 2 = ∑ _i ∈ s, (1 / 2 : ℝ) := by simp; ring
      _ ≤ ∑ i ∈ s, μ[X i] := Finset.sum_le_sum hmean
  have hsub : {ω | ∑ i ∈ s, X i ω ≤ (s.card : ℝ) / 4} ⊆
      {ω | ∑ i ∈ s, X i ω ≤ (1 - (1 / 2 : ℝ)) * (∑ i ∈ s, μ[X i])} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  have hch := h_indep.measureReal_sum_le_one_sub_mul_le_exp hX h01 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hexp_le : Real.exp (-(∑ i ∈ s, μ[X i]) * (1 / 2 : ℝ) ^ 2 / 2) ≤
      Real.exp (-(s.card : ℝ) / 16) := by
    rw [Real.exp_le_exp]
    linarith
  exact (measureReal_mono hsub).trans (hch.trans hexp_le)

private lemma cross_norm_orthProj_eq {e₁ w : EuclideanSpace ℝ (Fin 3)} (he₁ : ‖e₁‖ = 1) :
    ‖e₁.cross w‖ = ‖w - ⟪w, e₁⟫_ℝ • e₁‖ := by
  have h1 : ‖e₁.cross w‖ ^ 2 = ‖w‖ ^ 2 - ⟪w, e₁⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.norm_sq_cross, he₁, one_pow, one_mul, real_inner_comm]
  have h2 : ‖w - ⟪w, e₁⟫_ℝ • e₁‖ ^ 2 = ‖w‖ ^ 2 - ⟪w, e₁⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real]
    simp only [inner_smul_right, norm_smul, he₁, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (e₁.cross w), norm_nonneg (w - ⟪w, e₁⟫_ℝ • e₁)]

/-- Unit normal `cleanPlaneNormal tStar i j k` is orthogonal to `groundTruthDir tStar i j`
and every vector in `aabConeSet (groundTruthDir tStar j k) (groundTruthDir tStar k i)`. -/
lemma cleanPlaneNormal_orth_cone {V : Type*}
    {tStar : V → EuclideanSpace ℝ (Fin 3)} {i j k : V}
    (hcross : (groundTruthDir tStar j k).cross (groundTruthDir tStar k i) ≠ 0) :
    ‖cleanPlaneNormal tStar i j k‖ = 1 ∧
      ⟪groundTruthDir tStar i j, cleanPlaneNormal tStar i j k⟫_ℝ = 0 ∧
      ∀ γ ∈ aabConeSet (groundTruthDir tStar j k) (groundTruthDir tStar k i),
        ⟪γ, cleanPlaneNormal tStar i j k⟫_ℝ = 0 := by
  let v := (groundTruthDir tStar j k).cross (groundTruthDir tStar k i)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hcross
  have hn_norm : ‖cleanPlaneNormal tStar i j k‖ = 1 := by
    rw [cleanPlaneNormal_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  have horth_jk : ⟪groundTruthDir tStar j k, cleanPlaneNormal tStar i j k⟫_ℝ = 0 := by
    rw [cleanPlaneNormal_def, inner_smul_right, EuclideanSpace.inner_self_cross, mul_zero]
  have horth_ki : ⟪groundTruthDir tStar k i, cleanPlaneNormal tStar i j k⟫_ℝ = 0 := by
    rw [cleanPlaneNormal_def, inner_smul_right, EuclideanSpace.inner_cross_self, mul_zero]
  have horth_cone : ∀ γ ∈ aabConeSet (groundTruthDir tStar j k) (groundTruthDir tStar k i),
      ⟪γ, cleanPlaneNormal tStar i j k⟫_ℝ = 0 := by
    intro γ hγ
    rw [mem_aabConeSet_iff] at hγ
    obtain ⟨_, a, b, c, ha, _, _, habc⟩ := hγ
    have hzero : ⟪a • γ + b • groundTruthDir tStar j k + c • groundTruthDir tStar k i,
        cleanPlaneNormal tStar i j k⟫_ℝ = 0 := by
      rw [habc, inner_zero_left]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, horth_jk, horth_ki,
      mul_zero, add_zero] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left ha.ne'
  have hmem : groundTruthDir tStar i j ∈
      aabConeSet (groundTruthDir tStar j k) (groundTruthDir tStar k i) := by
    have hij : tStar i ≠ tStar j := by
      intro heq
      have hjk_ki : groundTruthDir tStar j k = -groundTruthDir tStar k i := by
        rw [← groundTruthDir_symm tStar k i, groundTruthDir_def, groundTruthDir_def, heq]
      have : v = 0 := by
        dsimp [v]
        rw [hjk_ki, ← neg_one_smul ℝ (groundTruthDir tStar k i),
          EuclideanSpace.cross_smul_left, EuclideanSpace.cross_self, smul_zero]
      exact hcross this
    have hjk : tStar j ≠ tStar k := by
      intro heq
      have h0 : groundTruthDir tStar j k = 0 := by
        rw [groundTruthDir_def, heq, sub_self, norm_zero, inv_zero, zero_smul]
      have : v = 0 := by
        dsimp [v]
        conv_lhs =>
          rw [h0, ← zero_smul ℝ (groundTruthDir tStar k i),
            EuclideanSpace.cross_smul_left, zero_smul]
      exact hcross this
    have hki : tStar k ≠ tStar i := by
      intro heq
      have h0 : groundTruthDir tStar k i = 0 := by
        rw [groundTruthDir_def, heq, sub_self, norm_zero, inv_zero, zero_smul]
      have : v = 0 := by
        dsimp [v]
        conv_lhs =>
          rw [h0, ← zero_smul ℝ (groundTruthDir tStar j k),
            EuclideanSpace.cross_smul_right, zero_smul]
      exact hcross this
    exact groundTruthDir_mem_aabConeSet hij hjk hki
  exact ⟨hn_norm, horth_cone _ hmem, horth_cone⟩

private lemma basis_cross_inner_sq_eq_one
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    ⟪(b 1).cross (b 0), b 2⟫_ℝ ^ 2 = 1 ∧
      (b 1).cross (b 0) = ⟪(b 1).cross (b 0), b 2⟫_ℝ • b 2 ∧
      (b 2).cross (b 0) = (-⟪(b 1).cross (b 0), b 2⟫_ℝ) • b 1 := by
  let w₁ : EuclideanSpace ℝ (Fin 3) := (b 1).cross (b 0)
  let w₂ : EuclideanSpace ℝ (Fin 3) := (b 2).cross (b 0)
  have h1 : ‖b 1‖ = 1 := b.orthonormal.1 1
  have h0 : ‖b 0‖ = 1 := b.orthonormal.1 0
  have h2 : ‖b 2‖ = 1 := b.orthonormal.1 2
  have h10 : ⟪b 1, b 0⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  have h20 : ⟪b 2, b 0⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  have hw₁_norm : ‖w₁‖ ^ 2 = 1 := by
    dsimp [w₁]
    rw [EuclideanSpace.norm_sq_cross, h1, h0, h10]
    norm_num
  have hw₂_norm : ‖w₂‖ ^ 2 = 1 := by
    dsimp [w₂]
    rw [EuclideanSpace.norm_sq_cross, h2, h0, h20]
    norm_num
  have hw₁_eq : w₁ = ⟪w₁, b 2⟫_ℝ • b 2 := by
    have hsum := (b.sum_repr' w₁).symm
    rw [Fin.sum_univ_three] at hsum
    have c0 : ⟪b 0, w₁⟫_ℝ = 0 := EuclideanSpace.inner_cross_self (b 1) (b 0)
    have c1 : ⟪b 1, w₁⟫_ℝ = 0 := EuclideanSpace.inner_self_cross (b 1) (b 0)
    have h2w : ⟪b 2, w₁⟫_ℝ = ⟪w₁, b 2⟫_ℝ := real_inner_comm _ _
    rw [c0, c1, h2w, zero_smul, zero_smul, zero_add, zero_add] at hsum
    exact hsum
  have hs_sq : ⟪w₁, b 2⟫_ℝ ^ 2 = 1 := by
    have h := hw₁_norm
    rw [hw₁_eq, norm_smul, h2, mul_one, Real.norm_eq_abs, sq_abs] at h
    exact h
  have hw₂_coeff : ⟪w₂, b 1⟫_ℝ = -⟪w₁, b 2⟫_ℝ := by
    dsimp [w₁, w₂]
    have hc1 : ⟪(b 2).cross (b 0), b 1⟫_ℝ = ⟪b 1, (b 2).cross (b 0)⟫_ℝ := real_inner_comm _ _
    have hc2 : ⟪(b 1).cross (b 0), b 2⟫_ℝ = ⟪b 2, (b 1).cross (b 0)⟫_ℝ := real_inner_comm _ _
    rw [hc1, hc2]
    change EuclideanSpace.tripleProd (b 1) (b 2) (b 0) =
      -EuclideanSpace.tripleProd (b 2) (b 1) (b 0)
    rw [EuclideanSpace.tripleProd_cyclic (b 1) (b 2) (b 0),
      EuclideanSpace.tripleProd_swap_last]
  have hw₂_eq : w₂ = (-⟪w₁, b 2⟫_ℝ) • b 1 := by
    have hsum := (b.sum_repr' w₂).symm
    rw [Fin.sum_univ_three] at hsum
    have c0 : ⟪b 0, w₂⟫_ℝ = 0 := EuclideanSpace.inner_cross_self (b 2) (b 0)
    have c2 : ⟪b 2, w₂⟫_ℝ = 0 := EuclideanSpace.inner_self_cross (b 2) (b 0)
    have h1w : ⟪b 1, w₂⟫_ℝ = ⟪w₂, b 1⟫_ℝ := real_inner_comm _ _
    rw [c0, c2, h1w, hw₂_coeff, zero_smul, zero_smul, add_zero, zero_add] at hsum
    exact hsum
  exact ⟨hs_sq, hw₁_eq, hw₂_eq⟩

/-- Normal-projection lower bound for a well-centered witness `k`:
`1 / (4 * (δ + 4)) ≤ |⟪u, cleanPlaneNormal tStar i j k⟫|`. -/
lemma cleanPlaneNormal_inner_ge {n : ℕ}
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {tStar : Fin n → EuclideanSpace ℝ (Fin 3)} {i j k : Fin n}
    (hij : tStar i ≠ tStar j) (hb0 : b 0 = groundTruthDir tStar i j)
    {φ : ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hk_perp : Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) ≤ 4)
    (hi_perp : Real.sqrt (⟪tStar i, b 1⟫_ℝ ^ 2 + ⟪tStar i, b 2⟫_ℝ ^ 2) ≤ δ)
    (hk_anti : 1 / 4 ≤ |⟪tStar k - tStar i,
      Real.sin φ • b 1 - Real.cos φ • b 2⟫_ℝ|) :
    let u := Real.cos φ • b 1 + Real.sin φ • b 2
    tStar i ≠ tStar k ∧ tStar j ≠ tStar k ∧
      (groundTruthDir tStar j k).cross (groundTruthDir tStar k i) ≠ 0 ∧
      1 / (4 * (δ + 4)) ≤ |⟪u, cleanPlaneNormal tStar i j k⟫_ℝ| := by
  intro u
  let e₁ := groundTruthDir tStar i j
  let uPerp := Real.sin φ • b 1 - Real.cos φ • b 2
  have he₁_norm : ‖e₁‖ = 1 := norm_groundTruthDir_of_ne hij
  have h12 : ⟪b 1, b 2⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  have huPerp_norm : ‖uPerp‖ = 1 := by
    have h1 := b.orthonormal.1 1
    have h2 := b.orthonormal.1 2
    have hsq : ‖uPerp‖ ^ 2 = 1 := by
      dsimp [uPerp]
      rw [norm_sub_sq_real]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, h12, mul_zero,
        norm_smul, h1, h2, mul_one, Real.norm_eq_abs, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq φ]
    nlinarith [norm_nonneg uPerp]
  have hik : tStar i ≠ tStar k := by
    intro heq
    have h0 : ⟪tStar k - tStar i, uPerp⟫_ℝ = 0 := by simp [heq]
    rw [h0, abs_zero] at hk_anti
    linarith
  have hdiff_ij_orth : ⟪tStar i - tStar j, uPerp⟫_ℝ = 0 := by
    have hij_smul : tStar i - tStar j = ‖tStar i - tStar j‖ • b 0 := by
      rw [hb0, groundTruthDir_def, smul_smul,
        mul_inv_cancel₀ (norm_sub_pos_iff.mpr hij).ne', one_smul]
    rw [hij_smul, inner_smul_left]
    have h01 : ⟪b 0, b 1⟫_ℝ = 0 := b.orthonormal.2 (by decide)
    have h02 : ⟪b 0, b 2⟫_ℝ = 0 := b.orthonormal.2 (by decide)
    have h0u : ⟪b 0, uPerp⟫_ℝ = 0 := by
      dsimp [uPerp]
      rw [inner_sub_right, inner_smul_right, inner_smul_right, h01, h02, mul_zero, mul_zero,
        sub_zero]
    rw [h0u, mul_zero]
  have hjk : tStar j ≠ tStar k := by
    intro heq
    have heq2 : ⟪tStar k - tStar j, uPerp⟫_ℝ = 0 := by simp [heq]
    have hsub : tStar k - tStar j = (tStar k - tStar i) + (tStar i - tStar j) := by abel
    rw [hsub, inner_add_left, hdiff_ij_orth, add_zero] at heq2
    rw [heq2, abs_zero] at hk_anti
    linarith
  let v := (tStar k - tStar i) - ⟪tStar k - tStar i, e₁⟫_ℝ • e₁
  have hv_orth : ⟪v, e₁⟫_ℝ = 0 := by
    dsimp [v]
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      he₁_norm, one_pow, mul_one, sub_self]
  have hv_inner_uPerp : ⟪v, uPerp⟫_ℝ = ⟪tStar k - tStar i, uPerp⟫_ℝ := by
    dsimp [v]
    have he1u : ⟪e₁, uPerp⟫_ℝ = 0 := by
      change ⟪groundTruthDir tStar i j, uPerp⟫_ℝ = 0
      rw [← hb0]
      dsimp [uPerp]
      rw [inner_sub_right, inner_smul_right, inner_smul_right, b.orthonormal.2 (by decide),
        b.orthonormal.2 (by decide), mul_zero, mul_zero, sub_zero]
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, he1u, mul_zero, sub_zero]
  have hv_ge : 1 / 4 ≤ ‖v‖ := by
    have hcs : |⟪v, uPerp⟫_ℝ| ≤ ‖v‖ * ‖uPerp‖ := abs_real_inner_le_norm v uPerp
    rw [huPerp_norm, mul_one, hv_inner_uPerp] at hcs
    exact hk_anti.trans hcs
  have hv_pos : 0 < ‖v‖ := by linarith
  have hw_eq : ‖e₁.cross (tStar k - tStar i)‖ = ‖v‖ := cross_norm_orthProj_eq he₁_norm
  have hw_ne : e₁.cross (tStar k - tStar i) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw_eq
    linarith
  have hij_pos : 0 < ‖tStar i - tStar j‖ := norm_sub_pos_iff.mpr hij
  have hik_pos : 0 < ‖tStar k - tStar i‖ := norm_sub_pos_iff.mpr hik.symm
  have hjk_pos : 0 < ‖tStar j - tStar k‖ := norm_sub_pos_iff.mpr hjk
  have hdiff_eq : tStar k - tStar j = (tStar k - tStar i) + ‖tStar i - tStar j‖ • e₁ := by
    have he1_smul : ‖tStar i - tStar j‖ • e₁ = tStar i - tStar j := by
      dsimp [e₁]
      rw [groundTruthDir_def, smul_smul, mul_inv_cancel₀ hij_pos.ne', one_smul]
    rw [he1_smul]
    abel
  have hcross_raw : (tStar k - tStar j).cross (tStar k - tStar i) =
      ‖tStar i - tStar j‖ • (e₁.cross (tStar k - tStar i)) := by
    rw [hdiff_eq, EuclideanSpace.cross_add_left, EuclideanSpace.cross_self, zero_add,
      EuclideanSpace.cross_smul_left]
  let c₀ : ℝ := (-(‖tStar j - tStar k‖⁻¹)) * ‖tStar k - tStar i‖⁻¹ * ‖tStar i - tStar j‖
  have hc₀_ne : c₀ ≠ 0 := by
    dsimp [c₀]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hjk_pos.ne'))
      (inv_ne_zero hik_pos.ne')) hij_pos.ne'
  have hdir_cross : (groundTruthDir tStar j k).cross (groundTruthDir tStar k i) =
      c₀ • (e₁.cross (tStar k - tStar i)) := by
    have hj_neg : groundTruthDir tStar j k = (-(‖tStar j - tStar k‖⁻¹)) • (tStar k - tStar j) := by
      rw [groundTruthDir_def, norm_sub_rev (tStar j) (tStar k), ← neg_sub (tStar k) (tStar j),
        smul_neg, neg_smul]
    have hk_eq : groundTruthDir tStar k i = ‖tStar k - tStar i‖⁻¹ • (tStar k - tStar i) :=
      groundTruthDir_def tStar k i
    rw [hj_neg, hk_eq, EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right,
      hcross_raw, smul_smul, smul_smul]
  have hcross_ne : (groundTruthDir tStar j k).cross (groundTruthDir tStar k i) ≠ 0 := by
    rw [hdir_cross]
    exact smul_ne_zero hc₀_ne hw_ne
  have hnorm_clean :
      |⟪u, cleanPlaneNormal tStar i j k⟫_ℝ| =
        |⟪u, e₁.cross (tStar k - tStar i)⟫_ℝ| / ‖e₁.cross (tStar k - tStar i)‖ := by
    rw [cleanPlaneNormal_def, hdir_cross, norm_smul, Real.norm_eq_abs, inner_smul_right,
      inner_smul_right]
    simp only [abs_mul, abs_inv, abs_norm, abs_abs]
    have habs_ne : |c₀| ≠ 0 := abs_ne_zero.mpr hc₀_ne
    have hwn_ne : ‖e₁.cross (tStar k - tStar i)‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    field_simp [habs_ne, hwn_ne]
  obtain ⟨hs_sq, hw₁_eq, hw₂_eq⟩ := basis_cross_inner_sq_eq_one b
  let s : ℝ := ⟪(b 1).cross (b 0), b 2⟫_ℝ
  have hu_cross : u.cross e₁ = (-s) • uPerp := by
    change u.cross (groundTruthDir tStar i j) = (-s) • uPerp
    rw [← hb0]
    have hb10 : (b 1).cross (b 0) = s • b 2 := hw₁_eq
    have hb20 : (b 2).cross (b 0) = (-s) • b 1 := hw₂_eq
    dsimp [u, uPerp]
    rw [EuclideanSpace.cross_add_left, EuclideanSpace.cross_smul_left,
      EuclideanSpace.cross_smul_left, hb10, hb20]
    ext idx
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have htriple : ⟪u, e₁.cross (tStar k - tStar i)⟫_ℝ = ⟪tStar k - tStar i, u.cross e₁⟫_ℝ := by
    change EuclideanSpace.tripleProd u e₁ (tStar k - tStar i) =
      EuclideanSpace.tripleProd (tStar k - tStar i) u e₁
    rw [EuclideanSpace.tripleProd_cyclic u e₁ (tStar k - tStar i),
      EuclideanSpace.tripleProd_cyclic e₁ (tStar k - tStar i) u]
  have hnum_eq : |⟪u, e₁.cross (tStar k - tStar i)⟫_ℝ| = |⟪tStar k - tStar i, uPerp⟫_ℝ| := by
    rw [htriple, hu_cross, inner_smul_right, abs_mul, abs_neg]
    have hs_abs : |s| = 1 := by
      have : |s| ^ 2 = 1 ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg s]
    rw [hs_abs, one_mul]
  have hv_le : ‖v‖ ≤ δ + 4 := by
    have hv_decomp : v = (⟪tStar k - tStar i, b 1⟫_ℝ) • b 1 +
        (⟪tStar k - tStar i, b 2⟫_ℝ) • b 2 := by
      have hsum := (b.sum_repr' v).symm
      rw [Fin.sum_univ_three] at hsum
      have c0 : ⟪b 0, v⟫_ℝ = 0 := by rw [real_inner_comm, hb0]; exact hv_orth
      have c1 : ⟪b 1, v⟫_ℝ = ⟪tStar k - tStar i, b 1⟫_ℝ := by
        dsimp [v]
        rw [real_inner_comm, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
        change ⟪tStar k - tStar i, b 1⟫_ℝ -
          ⟪tStar k - tStar i, groundTruthDir tStar i j⟫_ℝ * ⟪groundTruthDir tStar i j, b 1⟫_ℝ =
          ⟪tStar k - tStar i, b 1⟫_ℝ
        rw [← hb0, b.orthonormal.2 (by decide), mul_zero, sub_zero]
      have c2 : ⟪b 2, v⟫_ℝ = ⟪tStar k - tStar i, b 2⟫_ℝ := by
        dsimp [v]
        rw [real_inner_comm, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
        change ⟪tStar k - tStar i, b 2⟫_ℝ -
          ⟪tStar k - tStar i, groundTruthDir tStar i j⟫_ℝ * ⟪groundTruthDir tStar i j, b 2⟫_ℝ =
          ⟪tStar k - tStar i, b 2⟫_ℝ
        rw [← hb0, b.orthonormal.2 (by decide), mul_zero, sub_zero]
      rw [c0, c1, c2, zero_smul, zero_add] at hsum
      exact hsum
    have hv_norm_eq : ‖v‖ =
        Real.sqrt (⟪tStar k - tStar i, b 1⟫_ℝ ^ 2 + ⟪tStar k - tStar i, b 2⟫_ℝ ^ 2) := by
      have hsq : ‖v‖ ^ 2 =
          ⟪tStar k - tStar i, b 1⟫_ℝ ^ 2 + ⟪tStar k - tStar i, b 2⟫_ℝ ^ 2 := by
        rw [hv_decomp, norm_add_sq_real]
        simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, h12, mul_zero,
          norm_smul, b.orthonormal.1 1, b.orthonormal.1 2, mul_one, Real.norm_eq_abs, sq_abs]
        ring
      rw [← Real.sqrt_sq (norm_nonneg v), hsq]
    have htri2 :
        Real.sqrt (⟪tStar k - tStar i, b 1⟫_ℝ ^ 2 + ⟪tStar k - tStar i, b 2⟫_ℝ ^ 2) ≤
          Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) +
          Real.sqrt (⟪tStar i, b 1⟫_ℝ ^ 2 + ⟪tStar i, b 2⟫_ℝ ^ 2) := by
      let pk := ⟪tStar k, b 1⟫_ℝ • b 1 + ⟪tStar k, b 2⟫_ℝ • b 2
      let pi := ⟪tStar i, b 1⟫_ℝ • b 1 + ⟪tStar i, b 2⟫_ℝ • b 2
      have hpk : ‖pk‖ = Real.sqrt (⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2) := by
        have hsq : ‖pk‖ ^ 2 = ⟪tStar k, b 1⟫_ℝ ^ 2 + ⟪tStar k, b 2⟫_ℝ ^ 2 := by
          dsimp [pk]
          rw [norm_add_sq_real]
          simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, h12, mul_zero,
            norm_smul, b.orthonormal.1 1, b.orthonormal.1 2, mul_one, Real.norm_eq_abs, sq_abs]
          ring
        rw [← Real.sqrt_sq (norm_nonneg pk), hsq]
      have hpi : ‖pi‖ = Real.sqrt (⟪tStar i, b 1⟫_ℝ ^ 2 + ⟪tStar i, b 2⟫_ℝ ^ 2) := by
        have hsq : ‖pi‖ ^ 2 = ⟪tStar i, b 1⟫_ℝ ^ 2 + ⟪tStar i, b 2⟫_ℝ ^ 2 := by
          dsimp [pi]
          rw [norm_add_sq_real]
          simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, h12, mul_zero,
            norm_smul, b.orthonormal.1 1, b.orthonormal.1 2, mul_one, Real.norm_eq_abs, sq_abs]
          ring
        rw [← Real.sqrt_sq (norm_nonneg pi), hsq]
      have hsub_eq : pk - pi = v := by
        dsimp [pk, pi]
        rw [hv_decomp]
        ext idx
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          inner_sub_left]
        ring
      rw [← hpk, ← hpi, ← hv_norm_eq, ← hsub_eq]
      exact norm_sub_le pk pi
    linarith
  have hfinal : 1 / (4 * (δ + 4)) ≤ |⟪u, cleanPlaneNormal tStar i j k⟫_ℝ| := by
    rw [hnorm_clean, hnum_eq, hw_eq]
    have hnum_ge : (1 / 4 : ℝ) ≤ |⟪tStar k - tStar i, uPerp⟫_ℝ| := hk_anti
    have hdiv1 : (1 / 4 : ℝ) / (δ + 4) ≤ |⟪tStar k - tStar i, uPerp⟫_ℝ| / (δ + 4) :=
      div_le_div_of_nonneg_right hnum_ge (by linarith)
    have hdiv2 : |⟪tStar k - tStar i, uPerp⟫_ℝ| / (δ + 4) ≤
        |⟪tStar k - tStar i, uPerp⟫_ℝ| / ‖v‖ :=
      div_le_div_of_nonneg_left (abs_nonneg _) hv_pos hv_le
    calc 1 / (4 * (δ + 4)) = (1 / 4 : ℝ) / (δ + 4) := by
          rw [div_div, mul_comm 4 (δ + 4)]
      _ ≤ |⟪tStar k - tStar i, uPerp⟫_ℝ| / ‖v‖ := hdiv1.trans hdiv2
  exact ⟨hik, hjk, hcross_ne, hfinal⟩

end Papers.arxiv_2511_02329

end
