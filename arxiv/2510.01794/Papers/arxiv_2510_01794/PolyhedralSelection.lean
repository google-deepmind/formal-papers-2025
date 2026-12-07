module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Schildbach, "Robust MPC for
   Large-scale Linear Systems", arXiv:2510.01794, https://arxiv.org/abs/2510.01794. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.RobustDuality

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Polyhedral Linear Selection Bounds

Formalization of Hoffman-type linear norm selection bounds for projections of polyhedral cones and
polyhedra containing the origin, supporting the global $\mathcal{K}_\infty$ value-function upper
bound in Theorem 17 of Georg Schildbach, *Robust MPC for Large-scale
Linear Systems* (`arXiv:2510.01794v2`).

## Main declarations

- `Papers.arxiv_2510_01794.exists_cone_matrix_linear_selection`: linear norm selection bound
  `‖w‖ ≤ C * ‖y‖` for projecting a polyhedral cone `{w | A *ᵥ w ≤ 0}` through `P`.
- `Papers.arxiv_2510_01794.exists_matrixPolyhedron_linear_selection`: linear norm selection
  bound `‖w‖ ≤ C * ‖y‖` for projecting a polyhedron `Matrix.matrixPolyhedron A b` containing `0`
  through `P`, obtained by splitting zero/positive right-hand sides near `0` and homogenizing far
  from `0`.
- `Papers.arxiv_2510_01794.exists_matrixPolyhedron_fst_linear_selection`: coordinate-projection
  corollary selecting an input vector `u_vec` with `Sum.elim x u_vec ∈ Matrix.matrixPolyhedron G h`
  and `‖u_vec‖ ≤ C * ‖x‖`.

## Source correspondence

Compiled source `RMPCforLSLinear_vs.tex` (`arXiv:2510.01794v2`):
- Section 4.3, Theorem 17 (`RMPCforLSLinear_vs.tex:553`, linear selection
  for feasible MPC trajectories in `Matrix.matrixPolyhedron` containing the origin):
  `exists_cone_matrix_linear_selection`, `exists_matrixPolyhedron_linear_selection`,
  `exists_matrixPolyhedron_fst_linear_selection`.
-/

public section

namespace Papers.arxiv_2510_01794

open scoped Matrix

section PolyhedralSelection

private def coneActiveSubmodule {s d : Type*} [Fintype d]
    (A : Matrix s d ℝ) (J : Finset s) : Submodule ℝ (EuclideanSpace ℝ d) where
  carrier := {w | ∀ j ∈ J, (A *ᵥ w.ofLp) j = 0}
  zero_mem' := by simp [Matrix.mulVec_zero]
  add_mem' {x y} hx hy j hj := by
    change (A *ᵥ (x.ofLp + y.ofLp)) j = 0
    rw [Matrix.mulVec_add, Pi.add_apply, hx j hj, hy j hj, add_zero]
  smul_mem' c {x} hx j hj := by
    change (A *ᵥ (c • x.ofLp)) j = 0
    rw [Matrix.mulVec_smul, Pi.smul_apply, hx j hj, smul_zero]

private def coneKernelSubmodule {s d k : Type*} [Fintype d]
    (A : Matrix s d ℝ) (P : Matrix k d ℝ) (J : Finset s) :
    Submodule ℝ (EuclideanSpace ℝ d) where
  carrier := {v | P *ᵥ v.ofLp = 0 ∧ ∀ j ∈ J, (A *ᵥ v.ofLp) j = 0}
  zero_mem' := by simp [Matrix.mulVec_zero]
  add_mem' {x y} hx hy := ⟨by
    change P *ᵥ (x.ofLp + y.ofLp) = 0
    rw [Matrix.mulVec_add, hx.1, hy.1, add_zero], fun j hj ↦ by
    change (A *ᵥ (x.ofLp + y.ofLp)) j = 0
    rw [Matrix.mulVec_add, Pi.add_apply, hx.2 j hj, hy.2 j hj, add_zero]⟩
  smul_mem' c {x} hx := ⟨by
    change P *ᵥ (c • x.ofLp) = 0
    rw [Matrix.mulVec_smul, hx.1, smul_zero], fun j hj ↦ by
    change (A *ᵥ (c • x.ofLp)) j = 0
    rw [Matrix.mulVec_smul, Pi.smul_apply, hx.2 j hj, smul_zero]⟩

private def coneProjLinearMap {s d k : Type*} [Fintype d]
    (A : Matrix s d ℝ) (P : Matrix k d ℝ) (J : Finset s) :
    (coneActiveSubmodule A J ⊓ (coneKernelSubmodule A P J)ᗮ :
      Submodule ℝ (EuclideanSpace ℝ d)) →ₗ[ℝ] (k → ℝ) where
  toFun w := P *ᵥ w.1.ofLp
  map_add' x y := Matrix.mulVec_add P x.1.ofLp y.1.ofLp
  map_smul' c x := Matrix.mulVec_smul P c x.1.ofLp

private lemma ker_coneProjLinearMap_eq_bot {s d k : Type*} [Fintype d]
    (A : Matrix s d ℝ) (P : Matrix k d ℝ) (J : Finset s) :
    LinearMap.ker (coneProjLinearMap A P J) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  rw [LinearMap.mem_ker] at hw
  have hw_act : w.1 ∈ coneActiveSubmodule A J := w.2.1
  have hw_orth : w.1 ∈ (coneKernelSubmodule A P J)ᗮ := w.2.2
  have hw_ker : w.1 ∈ coneKernelSubmodule A P J := ⟨(hw : P *ᵥ w.1.ofLp = 0), hw_act⟩
  have hinner : inner ℝ w.1 w.1 = 0 :=
    (Submodule.mem_orthogonal (coneKernelSubmodule A P J) w.1).mp hw_orth w.1 hw_ker
  exact Subtype.ext (inner_self_eq_zero.mp hinner)

private lemma exists_coneActiveOrth_bound {s d k : Type*} [Fintype d] [Fintype k]
    (A : Matrix s d ℝ) (P : Matrix k d ℝ) (J : Finset s) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : EuclideanSpace ℝ d,
      w ∈ coneActiveSubmodule A J → w ∈ (coneKernelSubmodule A P J)ᗮ →
      ‖w‖ ≤ K * ‖P *ᵥ w.ofLp‖ := by
  obtain ⟨K, hK_pos, hK⟩ :=
    (coneProjLinearMap A P J).exists_antilipschitzWith (ker_coneProjLinearMap_eq_bot A P J)
  refine ⟨(K : ℝ), hK_pos, fun w hw_act hw_orth ↦ ?_⟩
  have hanti := hK.le_mul_dist (⟨w, ⟨hw_act, hw_orth⟩⟩) 0
  rw [map_zero, dist_zero_right, dist_zero_right] at hanti
  exact hanti

private lemma convex_coneFiber {s d k : Type*} [Fintype d]
    (A : Matrix s d ℝ) (P : Matrix k d ℝ) (y : k → ℝ) :
    Convex ℝ {w : EuclideanSpace ℝ d | A *ᵥ w.ofLp ≤ 0 ∧ P *ᵥ w.ofLp = y} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨fun j ↦ ?_, ?_⟩
  · change (A *ᵥ (a • w₁.ofLp + b • w₂.ofLp)) j ≤ 0
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 : a * (A *ᵥ w₁.ofLp) j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (hw₁.1 j)
    have h2 : b * (A *ᵥ w₂.ofLp) j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hw₂.1 j)
    linarith
  · change P *ᵥ (a • w₁.ofLp + b • w₂.ofLp) = y
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hw₁.2, hw₂.2,
      ← add_smul, hab, one_smul]

private lemma isClosed_coneFiber {s d k : Type*} [Fintype d]
    (A : Matrix s d ℝ) (P : Matrix k d ℝ) (y : k → ℝ) :
    IsClosed {w : EuclideanSpace ℝ d | A *ᵥ w.ofLp ≤ 0 ∧ P *ᵥ w.ofLp = y} := by
  have hof : Continuous (fun w : EuclideanSpace ℝ d ↦ w.ofLp) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : d ↦ ℝ)).continuous
  have hA : Continuous (fun w : EuclideanSpace ℝ d ↦ A *ᵥ w.ofLp) :=
    (Matrix.mulVecLin A).continuous_of_finiteDimensional.comp hof
  have hP : Continuous (fun w : EuclideanSpace ℝ d ↦ P *ᵥ w.ofLp) :=
    (Matrix.mulVecLin P).continuous_of_finiteDimensional.comp hof
  have hset : {w : EuclideanSpace ℝ d | A *ᵥ w.ofLp ≤ 0 ∧ P *ᵥ w.ofLp = y} =
      (⋂ j : s, {w : EuclideanSpace ℝ d | (A *ᵥ w.ofLp) j ≤ 0}) ∩
        {w : EuclideanSpace ℝ d | P *ᵥ w.ofLp = y} := by
    ext w
    simp [Pi.le_def]
  rw [hset]
  refine IsClosed.inter (isClosed_iInter fun j ↦ ?_) (isClosed_eq hP continuous_const)
  exact isClosed_le ((continuous_apply j).comp hA) continuous_const

private lemma cone_min_norm_orth {s d k : Type*} [Fintype s] [Fintype d]
    (A : Matrix s d ℝ) (P : Matrix k d ℝ) (y : k → ℝ)
    (wStar : EuclideanSpace ℝ d)
    (hwStar : wStar ∈ {w : EuclideanSpace ℝ d | A *ᵥ w.ofLp ≤ 0 ∧ P *ᵥ w.ofLp = y})
    (hmin : ∀ w ∈ {w : EuclideanSpace ℝ d | A *ᵥ w.ofLp ≤ 0 ∧ P *ᵥ w.ofLp = y},
      ‖wStar‖ ≤ ‖w‖) :
    wStar ∈ (coneKernelSubmodule A P
      (Finset.univ.filter fun j ↦ (A *ᵥ wStar.ofLp) j = 0))ᗮ := by
  classical
  let J : Finset s := Finset.univ.filter fun j ↦ (A *ᵥ wStar.ofLp) j = 0
  rw [Submodule.mem_orthogonal]
  intro v hv
  let q : s → ℝ := fun j ↦
    if (A *ᵥ wStar.ofLp) j = 0 then 0
    else (|(A *ᵥ v.ofLp) j| + 1) / (-(A *ᵥ wStar.ofLp) j)
  have hq_nonneg : ∀ j : s, 0 ≤ q j := by
    intro j
    dsimp [q]
    split_ifs with hj0
    · exact le_rfl
    · have hj_lt : (A *ᵥ wStar.ofLp) j < 0 := lt_of_le_of_ne (hwStar.1 j) hj0
      exact div_nonneg (by positivity) (neg_pos.mpr hj_lt).le
  let δ : ℝ := (1 + ∑ j : s, q j)⁻¹
  have hdenom_pos : 0 < 1 + ∑ j : s, q j := by
    have hsum_nonneg : 0 ≤ ∑ j : s, q j := Finset.sum_nonneg fun j _ ↦ hq_nonneg j
    linarith
  have hδ_pos : 0 < δ := inv_pos.mpr hdenom_pos
  have hpert : ∀ t : ℝ, |t| < δ →
      wStar + t • v ∈ {w : EuclideanSpace ℝ d | A *ᵥ w.ofLp ≤ 0 ∧ P *ᵥ w.ofLp = y} := by
    intro t ht
    refine ⟨fun j ↦ ?_, ?_⟩
    · change (A *ᵥ (wStar.ofLp + t • v.ofLp)) j ≤ 0
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj0 : (A *ᵥ wStar.ofLp) j = 0
      · have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
        rw [hj0, hv.2 j hjJ, mul_zero, add_zero]
      · have hj_lt : (A *ᵥ wStar.ofLp) j < 0 := lt_of_le_of_ne (hwStar.1 j) hj0
        have hneg_pos : 0 < -(A *ᵥ wStar.ofLp) j := neg_pos.mpr hj_lt
        have hqj_le : q j ≤ ∑ i : s, q i :=
          Finset.single_le_sum (fun i _ ↦ hq_nonneg i) (Finset.mem_univ j)
        have hqj_lt : q j < 1 + ∑ i : s, q i := by linarith
        have hmul_lt : δ * q j < 1 := by
          dsimp [δ]
          rw [inv_mul_lt_iff₀ hdenom_pos]
          linarith
        have hq_eq : q j = (|(A *ᵥ v.ofLp) j| + 1) / (-(A *ᵥ wStar.ofLp) j) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hj0
        have hδ_bound : δ * (|(A *ᵥ v.ofLp) j| + 1) < -(A *ᵥ wStar.ofLp) j := by
          rw [hq_eq, ← mul_div_assoc, div_lt_one hneg_pos] at hmul_lt
          exact hmul_lt
        have ht_bound : t * (A *ᵥ v.ofLp) j ≤ |t| * |(A *ᵥ v.ofLp) j| := by
          rw [← abs_mul]
          exact le_abs_self _
        have hstep1 : |t| * |(A *ᵥ v.ofLp) j| ≤ δ * (|(A *ᵥ v.ofLp) j| + 1) := by
          nlinarith [abs_nonneg t, abs_nonneg ((A *ᵥ v.ofLp) j)]
        linarith
    · change P *ᵥ (wStar.ofLp + t • v.ofLp) = y
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hwStar.2, hv.1, smul_zero, add_zero]
  have hquad : ∀ t : ℝ, |t| < δ → 0 ≤ 2 * t * inner ℝ v wStar + t ^ 2 * ‖v‖ ^ 2 := by
    intro t ht
    have hnorm_le := hmin (wStar + t • v) (hpert t ht)
    have hsq_le : ‖wStar‖ ^ 2 ≤ ‖wStar + t • v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm] at hsq_le
    linarith
  by_contra hne
  let c : ℝ := inner ℝ v wStar
  have hc_abs_pos : 0 < |c| := abs_pos.mpr hne
  let denom : ℝ := 2 * (‖v‖ ^ 2 + 1)
  have hdenom_v_pos : 0 < denom := by positivity
  let t₀ : ℝ := min (δ / 2) (|c| / denom)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ_pos) (div_pos hc_abs_pos hdenom_v_pos)
  have ht₀_lt_δ : t₀ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have ht₀_le_ratio : t₀ ≤ |c| / denom := min_le_right _ _
  let t : ℝ := if 0 < c then -t₀ else t₀
  have ht_abs : |t| = t₀ := by
    dsimp [t]
    split_ifs <;> simp [abs_of_pos ht₀_pos]
  have htc : t * c = -(t₀ * |c|) := by
    dsimp [t]
    split_ifs with hc_pos
    · rw [abs_of_pos hc_pos]; ring
    · have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hne
      rw [abs_of_neg hc_neg]; ring
  have htsq : t ^ 2 * ‖v‖ ^ 2 ≤ t₀ * |c| / 2 := by
    have ht_sq_eq : t ^ 2 = t₀ ^ 2 := by
      rw [← sq_abs t, ht_abs]
    rw [ht_sq_eq]
    have h1 : t₀ * denom ≤ |c| := (le_div_iff₀ hdenom_v_pos).mp ht₀_le_ratio
    have h2 : t₀ * ‖v‖ ^ 2 ≤ |c| / 2 := by
      dsimp [denom] at h1
      nlinarith [sq_nonneg ‖v‖]
    nlinarith
  have hquad_t := hquad t (ht_abs.symm ▸ ht₀_lt_δ)
  have hquad_t' : 0 ≤ 2 * (t * c) + t ^ 2 * ‖v‖ ^ 2 := by
    change 0 ≤ 2 * t * c + t ^ 2 * ‖v‖ ^ 2 at hquad_t
    linarith
  rw [htc] at hquad_t'
  have hprod_pos : 0 < t₀ * |c| := mul_pos ht₀_pos hc_abs_pos
  linarith

/-- **Polyhedral cone linear projection bound**: for any matrix `A : Matrix s d ℝ` and linear
projection `P : Matrix k d ℝ`, there exists `C > 0` such that every `y` in the image `P(K)` of the
polyhedral cone `K = {w | A *ᵥ w ≤ 0}` admits a preimage `w ∈ K` with `P *ᵥ w = y` and
`‖w‖ ≤ C * ‖y‖`. -/
theorem exists_cone_matrix_linear_selection {s d k : Type*} [Finite s] [Fintype d] [Fintype k]
    (A : Matrix s d ℝ) (P : Matrix k d ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : k → ℝ, (∃ w ∈ ({w : d → ℝ | A *ᵥ w ≤ 0} : Set (d → ℝ)), P *ᵥ w = y) →
      ∃ w ∈ ({w : d → ℝ | A *ᵥ w ≤ 0} : Set (d → ℝ)), P *ᵥ w = y ∧ ‖w‖ ≤ C * ‖y‖ := by
  classical
  let _ : Fintype s := Fintype.ofFinite s
  let e : EuclideanSpace ℝ d ≃L[ℝ] (d → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : d ↦ ℝ)
  let M₁ : ℝ := ‖(e : EuclideanSpace ℝ d →L[ℝ] (d → ℝ))‖
  have hM₁_nonneg : 0 ≤ M₁ := norm_nonneg _
  let K_sub : Finset s → ℝ := fun J ↦ Classical.choose (exists_coneActiveOrth_bound A P J)
  have hK_sub_pos : ∀ J : Finset s, 0 < K_sub J := fun J ↦
    (Classical.choose_spec (exists_coneActiveOrth_bound A P J)).1
  have hK_sub_bound : ∀ (J : Finset s) (w : EuclideanSpace ℝ d),
      w ∈ coneActiveSubmodule A J → w ∈ (coneKernelSubmodule A P J)ᗮ →
      ‖w‖ ≤ K_sub J * ‖P *ᵥ w.ofLp‖ := fun J ↦
    (Classical.choose_spec (exists_coneActiveOrth_bound A P J)).2
  let K_max : ℝ := ∑ J ∈ (Finset.univ : Finset (Finset s)), K_sub J
  have hK_max_nonneg : 0 ≤ K_max :=
    Finset.sum_nonneg fun J _ ↦ (hK_sub_pos J).le
  let C : ℝ := max 1 (M₁ * K_max)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 (M₁ * K_max))
  refine ⟨C, hC_pos, fun y ⟨w₀, hw₀_cone, hw₀_proj⟩ ↦ ?_⟩
  let F_y : Set (EuclideanSpace ℝ d) :=
    {w : EuclideanSpace ℝ d | A *ᵥ w.ofLp ≤ 0 ∧ P *ᵥ w.ofLp = y}
  have hFy_ne : F_y.Nonempty := ⟨WithLp.toLp 2 w₀, hw₀_cone, hw₀_proj⟩
  obtain ⟨wStar, hwStar_mem, hwStar_inf⟩ :=
    exists_norm_eq_iInf_of_complete_convex hFy_ne (isClosed_coneFiber A P y).isComplete
      (convex_coneFiber A P y) (0 : EuclideanSpace ℝ d)
  have hwStar_min : ∀ w ∈ F_y, ‖wStar‖ ≤ ‖w‖ := by
    intro w hw
    have hbdd : BddBelow (Set.range fun z : F_y ↦ ‖(0 : EuclideanSpace ℝ d) -
      (z : EuclideanSpace ℝ d)‖) :=
      ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩
    have hle := ciInf_le hbdd ⟨w, hw⟩
    rw [← hwStar_inf] at hle
    simpa only [zero_sub, norm_neg] using hle
  let J : Finset s := Finset.univ.filter fun j ↦ (A *ᵥ wStar.ofLp) j = 0
  have hwStar_act : wStar ∈ coneActiveSubmodule A J := fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hwStar_orth : wStar ∈ (coneKernelSubmodule A P J)ᗮ :=
    cone_min_norm_orth A P y wStar hwStar_mem hwStar_min
  have hwStar_norm_J : ‖wStar‖ ≤ K_sub J * ‖P *ᵥ wStar.ofLp‖ :=
    hK_sub_bound J wStar hwStar_act hwStar_orth
  rw [hwStar_mem.2] at hwStar_norm_J
  have hKJ_le : K_sub J ≤ K_max :=
    Finset.single_le_sum (fun J' _ ↦ (hK_sub_pos J').le) (Finset.mem_univ J)
  have hwStar_norm : ‖wStar‖ ≤ K_max * ‖y‖ :=
    hwStar_norm_J.trans (mul_le_mul_of_nonneg_right hKJ_le (norm_nonneg y))
  refine ⟨wStar.ofLp, hwStar_mem.1, hwStar_mem.2, ?_⟩
  have he_norm : ‖wStar.ofLp‖ ≤ M₁ * ‖wStar‖ := by
    have he_eq : e wStar = wStar.ofLp := rfl
    rw [← he_eq]
    exact (e : EuclideanSpace ℝ d →L[ℝ] (d → ℝ)).le_opNorm wStar
  calc ‖wStar.ofLp‖
      ≤ M₁ * ‖wStar‖ := he_norm
    _ ≤ M₁ * (K_max * ‖y‖) := mul_le_mul_of_nonneg_left hwStar_norm hM₁_nonneg
    _ = (M₁ * K_max) * ‖y‖ := by ring
    _ ≤ C * ‖y‖ := mul_le_mul_of_nonneg_right (le_max_right 1 (M₁ * K_max)) (norm_nonneg y)

private def homConstraintMatrix {s d : Type*} (A : Matrix s d ℝ) (b : s → ℝ) :
    Matrix (Unit ⊕ s) (Unit ⊕ d) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl (), Sum.inl () => -1
    | Sum.inl (), Sum.inr _ => 0
    | Sum.inr j, Sum.inl () => -b j
    | Sum.inr j, Sum.inr i => A j i

private def homProjMatrix {k d : Type*} (P : Matrix k d ℝ) :
    Matrix (Unit ⊕ k) (Unit ⊕ d) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl (), Sum.inl () => 1
    | Sum.inl (), Sum.inr _ => 0
    | Sum.inr _, Sum.inl () => 0
    | Sum.inr r', Sum.inr i => P r' i

private lemma homConstraintMatrix_mulVec_elim {s d : Type*} [Fintype d]
    (A : Matrix s d ℝ) (b : s → ℝ) (t : ℝ) (w : d → ℝ) :
    homConstraintMatrix A b *ᵥ Sum.elim (fun _ : Unit ↦ t) w =
      Sum.elim (fun _ : Unit ↦ -t) (fun j ↦ -b j * t + (A *ᵥ w) j) := by
  ext r
  rcases r with ⟨⟩ | j
  · simp [homConstraintMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [homConstraintMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma homProjMatrix_mulVec_elim {k d : Type*} [Fintype d]
    (P : Matrix k d ℝ) (t : ℝ) (w : d → ℝ) :
    homProjMatrix P *ᵥ Sum.elim (fun _ : Unit ↦ t) w =
      Sum.elim (fun _ : Unit ↦ t) (P *ᵥ w) := by
  ext r
  rcases r with ⟨⟩ | r'
  · simp [homProjMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [homProjMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- **Polyhedral linear projection bound with `0 ∈ P`**: for any matrix `A : Matrix s d ℝ` and
vector `b : s → ℝ` such that `(0 : d → ℝ) ∈ Matrix.matrixPolyhedron A b` (equivalently `0 ≤ b`),
and any projection matrix `P : Matrix k d ℝ`, there exists `C > 0` such that every `y` in the
image `P(Matrix.matrixPolyhedron A b)` admits `w ∈ Matrix.matrixPolyhedron A b` with `P *ᵥ w = y`
and `‖w‖ ≤ C * ‖y‖`. -/
theorem exists_matrixPolyhedron_linear_selection {s d k : Type*} [Finite s] [Fintype d] [Fintype k]
    (A : Matrix s d ℝ) (b : s → ℝ) (h0 : (0 : d → ℝ) ∈ Matrix.matrixPolyhedron A b)
    (P : Matrix k d ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : k → ℝ, (∃ w ∈ Matrix.matrixPolyhedron A b, P *ᵥ w = y) →
      ∃ w ∈ Matrix.matrixPolyhedron A b, P *ᵥ w = y ∧ ‖w‖ ≤ C * ‖y‖ := by
  classical
  let _ : Fintype s := Fintype.ofFinite s
  have hb0 : 0 ≤ b := Matrix.zero_mem_matrixPolyhedron_iff.mp h0
  let s_zero := {j : s // b j = 0}
  let s_pos := {j : s // 0 < b j}
  let A_zero : Matrix s_zero d ℝ := Matrix.of fun j i ↦ A j.1 i
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_cone_matrix_linear_selection A_zero P
  let rowSlope : s_pos → ℝ := fun j ↦ (∑ i : d, |A j.1 i|) / b j.1
  have hrowSlope_nonneg : ∀ j : s_pos, 0 ≤ rowSlope j := fun j ↦
    div_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) j.2.le
  let r₀ : ℝ := (1 + C₀ * ∑ j : s_pos, rowSlope j)⁻¹
  have hr₀_denom_pos : 0 < 1 + C₀ * ∑ j : s_pos, rowSlope j := by
    have hsum : 0 ≤ ∑ j : s_pos, rowSlope j := Finset.sum_nonneg fun j _ ↦ hrowSlope_nonneg j
    nlinarith
  have hr₀_pos : 0 < r₀ := inv_pos.mpr hr₀_denom_pos
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_cone_matrix_linear_selection (homConstraintMatrix A b) (homProjMatrix P)
  let C_far : ℝ := C₁ * (1 + r₀⁻¹)
  have hC_far_pos : 0 < C_far := by positivity
  refine ⟨max C₀ C_far, lt_of_lt_of_le hC₀_pos (le_max_left C₀ C_far), fun y ⟨w_in, hw_in,
    hPy⟩ ↦ ?_⟩
  by_cases hsmall : ‖y‖ ≤ r₀
  · have hw_in_zero : A_zero *ᵥ w_in ≤ 0 := by
      intro j
      have hj := (Matrix.mem_matrixPolyhedron_iff.mp hw_in) j.1
      simpa [A_zero, Matrix.mulVec, dotProduct, j.2] using hj
    obtain ⟨w₀, hw₀_zero, hw₀_proj, hw₀_norm⟩ := hC₀ y ⟨w_in, hw_in_zero, hPy⟩
    have hw₀_poly : w₀ ∈ Matrix.matrixPolyhedron A b := by
      rw [Matrix.mem_matrixPolyhedron_iff]
      intro j
      rcases eq_or_lt_of_le (hb0 j) with hbj0 | hbj_pos
      · have hj := hw₀_zero ⟨j, hbj0.symm⟩
        simpa [A_zero, Matrix.mulVec, dotProduct, hbj0.symm] using hj
      · let jp : s_pos := ⟨j, hbj_pos⟩
        have habs_row : |(A *ᵥ w₀) j| ≤ (∑ i : d, |A j i|) * ‖w₀‖ := by
          calc |(A *ᵥ w₀) j|
              = |∑ i : d, A j i * w₀ i| := rfl
            _ ≤ ∑ i : d, |A j i * w₀ i| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i : d, |A j i| * |w₀ i| := by
                refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
            _ ≤ ∑ i : d, |A j i| * ‖w₀‖ := by
                refine Finset.sum_le_sum fun i _ ↦
                  mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                simpa [Real.norm_eq_abs] using norm_le_pi_norm w₀ i
            _ = (∑ i : d, |A j i|) * ‖w₀‖ := (Finset.sum_mul _ _ _).symm
        have hslope_le : rowSlope jp ≤ ∑ j' : s_pos, rowSlope j' :=
          Finset.single_le_sum (fun j' _ ↦ hrowSlope_nonneg j') (Finset.mem_univ jp)
        have hr₀_mul : r₀ * (C₀ * rowSlope jp) ≤ 1 := by
          dsimp [r₀]
          rw [inv_mul_le_iff₀ hr₀_denom_pos]
          nlinarith
        have hrow_le_bj : (∑ i : d, |A j i|) * ‖w₀‖ ≤ b j := by
          have hw₀_le : ‖w₀‖ ≤ C₀ * r₀ :=
            hw₀_norm.trans (mul_le_mul_of_nonneg_left hsmall hC₀_pos.le)
          have hsum_nonneg : 0 ≤ ∑ i : d, |A j i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
          have hdiv_eq : (∑ i : d, |A j i|) = b j * rowSlope jp := by
            dsimp [rowSlope, jp]
            rw [mul_div_cancel₀ _ hbj_pos.ne']
          calc (∑ i : d, |A j i|) * ‖w₀‖
              ≤ (∑ i : d, |A j i|) * (C₀ * r₀) := mul_le_mul_of_nonneg_left hw₀_le hsum_nonneg
            _ = b j * (r₀ * (C₀ * rowSlope jp)) := by rw [hdiv_eq]; ring
            _ ≤ b j * 1 := mul_le_mul_of_nonneg_left hr₀_mul hbj_pos.le
            _ = b j := mul_one _
        exact (le_abs_self _).trans (habs_row.trans hrow_le_bj)
    exact ⟨w₀, hw₀_poly, hw₀_proj,
      hw₀_norm.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ C_far) (norm_nonneg y))⟩
  · have hfar : r₀ < ‖y‖ := not_le.mp hsmall
    let Y : Unit ⊕ k → ℝ := Sum.elim (fun _ : Unit ↦ (1 : ℝ)) y
    let z_in : Unit ⊕ d → ℝ := Sum.elim (fun _ : Unit ↦ (1 : ℝ)) w_in
    have hz_in_cone : homConstraintMatrix A b *ᵥ z_in ≤ 0 := by
      rw [homConstraintMatrix_mulVec_elim]
      intro r
      rcases r with ⟨⟩ | j
      · simp
      · have hj := (Matrix.mem_matrixPolyhedron_iff.mp hw_in) j
        simp only [Sum.elim_inr, Pi.zero_apply]
        linarith
    have hz_in_proj : homProjMatrix P *ᵥ z_in = Y := by
      rw [homProjMatrix_mulVec_elim, hPy]
    obtain ⟨z₁, hz₁_cone, hz₁_proj, hz₁_norm⟩ := hC₁ Y ⟨z_in, hz_in_cone, hz_in_proj⟩
    let w₁ : d → ℝ := fun i ↦ z₁ (Sum.inr i)
    have hz₁_elim : z₁ = Sum.elim (fun _ : Unit ↦ z₁ (Sum.inl ())) w₁ := by
      ext c
      rcases c with ⟨⟩ | i <;> rfl
    have hz₁_inl : z₁ (Sum.inl ()) = 1 := by
      have h0_eq := congrFun hz₁_proj (Sum.inl ())
      rw [hz₁_elim, homProjMatrix_mulVec_elim] at h0_eq
      simpa [Y] using h0_eq
    have hw₁_proj : P *ᵥ w₁ = y := by
      ext r
      have hr_eq := congrFun hz₁_proj (Sum.inr r)
      rw [hz₁_elim, homProjMatrix_mulVec_elim] at hr_eq
      simpa [Y] using hr_eq
    have hw₁_poly : w₁ ∈ Matrix.matrixPolyhedron A b := by
      rw [Matrix.mem_matrixPolyhedron_iff]
      intro j
      have hj := hz₁_cone (Sum.inr j)
      rw [hz₁_elim, homConstraintMatrix_mulVec_elim] at hj
      simp only [Sum.elim_inr, Pi.zero_apply, hz₁_inl, mul_one] at hj
      linarith
    have hw₁_le_z₁ : ‖w₁‖ ≤ ‖z₁‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg z₁)]
      intro i
      exact norm_le_pi_norm z₁ (Sum.inr i)
    have hY_norm : ‖Y‖ ≤ (1 + r₀⁻¹) * ‖y‖ := by
      have hr₀_inv_y : 1 ≤ r₀⁻¹ * ‖y‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ hr₀_pos]
        linarith
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro r
      rcases r with ⟨⟩ | r'
      · simp only [Y, Sum.elim_inl, norm_one]
        nlinarith [norm_nonneg y]
      · simp only [Y, Sum.elim_inr]
        have hr'_le : ‖y r'‖ ≤ ‖y‖ := norm_le_pi_norm y r'
        have hr₀_inv_nonneg : 0 ≤ r₀⁻¹ := inv_nonneg.mpr hr₀_pos.le
        nlinarith [norm_nonneg y]
    refine ⟨w₁, hw₁_poly, hw₁_proj, ?_⟩
    calc ‖w₁‖
        ≤ ‖z₁‖ := hw₁_le_z₁
      _ ≤ C₁ * ‖Y‖ := hz₁_norm
      _ ≤ C₁ * ((1 + r₀⁻¹) * ‖y‖) := mul_le_mul_of_nonneg_left hY_norm hC₁_pos.le
      _ = C_far * ‖y‖ := by dsimp [C_far]; ring
      _ ≤ max C₀ C_far * ‖y‖ := mul_le_mul_of_nonneg_right (le_max_right C₀ C_far) (norm_nonneg y)

/-- **Coordinate-projection linear selection for polyhedra containing `0`**: if
`0 ∈ Matrix.matrixPolyhedron G h`, there exists `C > 0` such that whenever `x` is the first-block
projection of some `Sum.elim x u_vec₀ ∈ Matrix.matrixPolyhedron G h`, there exists `u_vec` with
`Sum.elim x u_vec ∈ Matrix.matrixPolyhedron G h` and `‖u_vec‖ ≤ C * ‖x‖`. -/
theorem exists_matrixPolyhedron_fst_linear_selection {s n u : Type*}
    [Finite s] [Fintype n] [Fintype u]
    (G : Matrix s (n ⊕ u) ℝ) (h : s → ℝ) (h0 : (0 : n ⊕ u → ℝ) ∈ Matrix.matrixPolyhedron G h) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : n → ℝ,
      (∃ u_vec : u → ℝ, Sum.elim x u_vec ∈ Matrix.matrixPolyhedron G h) →
      ∃ u_vec : u → ℝ, Sum.elim x u_vec ∈ Matrix.matrixPolyhedron G h ∧ ‖u_vec‖ ≤ C * ‖x‖ := by
  classical
  let _ : Fintype s := Fintype.ofFinite s
  let P : Matrix n (n ⊕ u) ℝ := Matrix.of fun i j ↦ match j with
    | Sum.inl i' => if i = i' then 1 else 0
    | Sum.inr _ => 0
  have hP_mulVec : ∀ w : n ⊕ u → ℝ, P *ᵥ w = fun i ↦ w (Sum.inl i) := by
    intro w
    ext i
    simp [P, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  obtain ⟨C, hC_pos, hC⟩ := exists_matrixPolyhedron_linear_selection G h h0 P
  refine ⟨C, hC_pos, fun x ⟨u_vec₀, hu₀⟩ ↦ ?_⟩
  have hP₀ : P *ᵥ Sum.elim x u_vec₀ = x := by
    rw [hP_mulVec]
    rfl
  obtain ⟨w, hw_poly, hw_proj, hw_norm⟩ := hC x ⟨Sum.elim x u_vec₀, hu₀, hP₀⟩
  let u_vec : u → ℝ := fun j ↦ w (Sum.inr j)
  have hw_eq : Sum.elim x u_vec = w := by
    ext c
    rcases c with i | j
    · have hi := congrFun hw_proj i
      rw [hP_mulVec] at hi
      exact hi.symm
    · rfl
  refine ⟨u_vec, hw_eq.symm ▸ hw_poly, ?_⟩
  have hu_le_w : ‖u_vec‖ ≤ ‖w‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
    intro j
    exact norm_le_pi_norm w (Sum.inr j)
  exact hu_le_w.trans hw_norm

end PolyhedralSelection

end Papers.arxiv_2510_01794
