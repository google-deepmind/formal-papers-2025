module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaegeun Song, Zhong Zheng, Bing Li,
   Lingzhou Xue, "Collapsing Categories for Regression with Mixed Predictors", arXiv:2511.06542
   (v1), https://arxiv.org/abs/2511.06542. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06542.Basic
public import Mathlib.Analysis.Convex.Strong

import PaperLib.Optimization.FirstOrder.PolyakStepsize
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Convex.Strong

/-!
# Inexact Proximal Gradient Subproblem and Abstract Convergence

Strong convexity and unique solvability of the block-diagonal quadratic proximal subproblem,
Lipschitz continuity and fixed-point optimality characterization of the exact proximal gradient
operator, and abstract cluster-point convergence of the Inexact Proximal Gradient (IPG) method
under relative subproblem accuracy.

## Main declarations

- **Quadratic subproblem & exact proximal gradient map**: `pvfSubproblem`, `pvfSubproblem_def`,
  `continuous_pvfSubproblem`, `strongConvexOn_pvfSubproblem`,
  `existsUnique_isMinOn_pvfSubproblem`, `exactProxGradMap`, `exactProxGradMap_def`,
  `exactProxGradMap_spec`, `isMinOn_pvfSubproblem_iff_eq_exactProxGradMap`,
  `pvfSubproblem_add_quad_le`, `lipschitzWith_exactProxGradMap_of_bounds`,
  `lipschitzWith_exactProxGradMap`, `pvfSubproblem_sub_base_eq`,
  `exactProxGradMap_grad_eq_self_iff_isMinOn_on`, `exactProxGradMap_grad_eq_self_iff_isMinOn`.
- **Inexact proximal gradient step & abstract convergence**: `IsInexactProxGradStep`,
  `isInexactProxGradStep_def`, `isInexactProxGradStep_iff`,
  `ipg_subproblem_decrease_and_step_bound`, `ipg_step_decrease`,
  `ipg_clusterPt_isMinOn_of_continuousAt`, `ipg_clusterPt_isMinOn`, `ipg_clusterPt_isMinOn_univ`.

## Source correspondence

Formalizes Section 4 of `arXiv:2511.06542`
(`Collapsing_Categories_for_Regression_with_Mixed_Predictors.tex`):
- Eqs. `(9)`, `(10)`, `(11)`, `(12)`, and Algorithm 1 (Section 4.1);
- Fixed-point optimality remark (`exactProxGradMap_grad_eq_self_iff_isMinOn`).
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2511_06542

/-! ### Private helpers -/

section PrivateHelpers

private lemma convex_comb_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (hab : a + b = 1) :
    a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  have h1 : a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    rw [hab]; ring
  linarith [show a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 -
    (a ^ 2 * ‖x‖ ^ 2 + 2 * (a * (b * ⟪x, y⟫_ℝ)) + b ^ 2 * ‖y‖ ^ 2) =
    a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) by ring]

private lemma convex_comb_shift_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y c : E) {a b : ℝ} (hab : a + b = 1) :
    ‖(a • x + b • y) - c‖ ^ 2 + a * b * ‖x - y‖ ^ 2 = a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 := by
  have hshift : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hid := convex_comb_norm_sq (x - c) (y - c) hab
  rw [← hshift, show (x - c) - (y - c) = x - y by abel] at hid; linarith

private lemma sum_inv_bound_hi {m : ℕ} {α : Fin m → ℝ} (hα : ∀ u, 0 < α u) (u : Fin m) :
    α u ≤ 1 + ∑ v : Fin m, α v := by
  linarith [Finset.single_le_sum (fun v _ ↦ (hα v).le) (Finset.mem_univ u)]

private lemma sum_inv_bound_lo {m : ℕ} {α : Fin m → ℝ} (hα : ∀ u, 0 < α u) (u : Fin m) :
    (1 + ∑ v : Fin m, (α v)⁻¹)⁻¹ ≤ α u := by
  have hle : (α u)⁻¹ ≤ ∑ v : Fin m, (α v)⁻¹ :=
    Finset.single_le_sum (fun v _ ↦ inv_nonneg.2 (hα v).le) (Finset.mem_univ u)
  simpa using inv_anti₀ (inv_pos.2 (hα u)) (by linarith : (α u)⁻¹ ≤ 1 + ∑ v : Fin m, (α v)⁻¹)

private lemma tendsto_sub_zero_of_antitone_bddBelow {f : ℕ → ℝ} (hant : ∀ t, f (t + 1) ≤ f t)
    {B : ℝ} (hbdd : ∀ t, B ≤ f t) :
    Tendsto (fun t ↦ f t - f (t + 1)) atTop (𝓝 0) :=
  (summable_of_sum_range_le (fun t ↦ sub_nonneg.2 (hant t)) (c := f 0 - B) fun n ↦ by
    rw [Finset.sum_range_sub' f n]; linarith [hbdd n]).tendsto_atTop_zero

private lemma pairPenalty_lipschitz_const {m p : ℕ} {lam : Fin m → Fin m → ℝ}
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) (x y : BlockVec m p) :
    |pairPenalty lam x - pairPenalty lam y| ≤
      (∑ q ∈ orderedPairs m, 2 * lam q.1 q.2) * ‖x - y‖ := by
  have hlam_all : ∀ i j : Fin m, 0 ≤ if i < j then lam i j else 0 := fun i j ↦ by
    split_ifs with hij; exacts [hlam i j hij, le_rfl]
  have hpen_eq : ∀ z : BlockVec m p, pairPenalty lam z =
      pairPenalty (fun i j ↦ if i < j then lam i j else 0) z := fun z ↦ by
    rw [pairPenalty_def, pairPenalty_def]
    exact Finset.sum_congr rfl fun q hq ↦ by rw [ite_eq_left (mem_orderedPairs.1 hq)]
  have h0 := (lipschitzWith_pairPenalty (p := p) hlam_all).dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm, ← hpen_eq x, ← hpen_eq y] at h0
  have hsum_eq : (↑(∑ q ∈ orderedPairs m,
      (2 * ⟨if q.1 < q.2 then lam q.1 q.2 else 0, hlam_all q.1 q.2⟩ :
        NNReal)) : ℝ) =
      ∑ q ∈ orderedPairs m, 2 * (if q.1 < q.2 then lam q.1 q.2 else 0) := by
    push_cast; rfl
  refine h0.trans_eq (congrArg (· * ‖x - y‖) (hsum_eq.trans ?_))
  exact Finset.sum_congr rfl fun q hq ↦ by rw [ite_eq_left (mem_orderedPairs.1 hq)]

private lemma inv_le_half_inv_of_le_inv {c α : ℝ} (hc : 0 ≤ c) (hα : 0 < α) (hle : α ≤ c⁻¹) :
    c / 2 ≤ (2 * α)⁻¹ := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [inv_nonneg.2 hα.le]
  · have hinv := inv_anti₀ hα hle; rw [inv_inv] at hinv
    linarith [mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 1 / 2),
      (by field_simp [hα.ne'] : (1 / 2 : ℝ) * α⁻¹ = (2 * α)⁻¹)]

private lemma quad_inv_lower_bound {m p : ℕ} {α : Fin m → ℝ} {c : ℝ}
    (hα : ∀ u, 0 < α u) (hle : ∀ u, α u ≤ c) (z : BlockVec m p) :
    (2 * c)⁻¹ * ‖z‖ ^ 2 ≤ ∑ u : Fin m, (2 * α u)⁻¹ * ‖z u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right
    (inv_anti₀ (mul_pos two_pos (hα u)) (by linarith [hle u])) (sq_nonneg _)

end PrivateHelpers

/-! ### 1. Quadratic subproblem and exact proximal gradient operator -/

section SubproblemAndProxMap

/-- Quadratic proximal gradient subproblem
`L_t(β) = ∑_u (2 α_u)⁻¹ ‖β_u - βHat_u‖² + ∑_{i < j} λ_{ij} ‖β_i - β_j‖`. -/
noncomputable def pvfSubproblem {m p : ℕ} (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ)
    (βHat : BlockVec m p) (β : BlockVec m p) : ℝ :=
  (∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - βHat u‖ ^ 2) + pairPenalty lam β

/-- Definitional unfolding of `pvfSubproblem`. -/
theorem pvfSubproblem_def {m p : ℕ} (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ)
    (βHat : BlockVec m p) (β : BlockVec m p) :
    pvfSubproblem α lam βHat β =
      (∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - βHat u‖ ^ 2) + pairPenalty lam β := by rfl

/-- Continuity of `pvfSubproblem α lam βHat` on `BlockVec m p`. -/
theorem continuous_pvfSubproblem {m p : ℕ} (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ)
    (βHat : BlockVec m p) : Continuous (pvfSubproblem α lam βHat) := by
  have h1 : Continuous (fun β : BlockVec m p ↦ ∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - βHat u‖ ^ 2) := by
    fun_prop
  exact h1.add (continuous_pairPenalty lam)

/-- Global `c`-strong convexity of `pvfSubproblem α lam βHat` when `0 < c`,
`∀ u, 0 < α u ∧ α u ≤ c⁻¹`, and `∀ i j, i < j → 0 ≤ lam i j` (valid for all `m : ℕ`). -/
theorem strongConvexOn_pvfSubproblem {m p : ℕ} {α : Fin m → ℝ} {lam : Fin m → Fin m → ℝ}
    {c : ℝ} (hc : 0 < c) (hα : ∀ u, 0 < α u ∧ α u ≤ c⁻¹)
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) (βHat : BlockVec m p) :
    StrongConvexOn Set.univ c (pvfSubproblem α lam βHat) := by
  rw [strongConvexOn_iff_convex]
  have hpen := convexOn_pairPenalty (p := p) hlam
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [pvfSubproblem_def, pvfSubproblem_def, pvfSubproblem_def,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hquad :
      (∑ u : Fin m, (2 * α u)⁻¹ * ‖(a • β₁ + b • β₂) u - βHat u‖ ^ 2) -
        c / 2 * ∑ u : Fin m, ‖(a • β₁ + b • β₂) u‖ ^ 2 ≤
      a * (∑ u : Fin m, (2 * α u)⁻¹ * ‖β₁ u - βHat u‖ ^ 2) +
        b * (∑ u : Fin m, (2 * α u)⁻¹ * ‖β₂ u - βHat u‖ ^ 2) -
        (a * (c / 2 * ∑ u : Fin m, ‖β₁ u‖ ^ 2) + b * (c / 2 * ∑ u : Fin m, ‖β₂ u‖ ^ 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hnonneg : 0 ≤ ((2 * α u)⁻¹ - c / 2) * (a * b * ‖β₁ u - β₂ u‖ ^ 2) :=
      mul_nonneg (sub_nonneg.2 (inv_le_half_inv_of_le_inv hc.le (hα u).1 (hα u).2)) (by positivity)
    have hid1 := convex_comb_shift_norm_sq (β₁ u) (β₂ u) (βHat u) hab
    have hid2 := convex_comb_norm_sq (β₁ u) (β₂ u) hab
    have hcomb : (a • β₁ + b • β₂) u = a • β₁ u + b • β₂ u := rfl
    rw [hcomb]
    have hs1 := congrArg ((2 * α u)⁻¹ * ·) hid1
    have hs2 := congrArg ((c / 2) * ·) hid2
    linarith
  have hpen_le := hpen.2 (Set.mem_univ β₁) (Set.mem_univ β₂) ha hb hab
  simp only [smul_eq_mul] at hpen_le ⊢
  linarith

/-- Existence and uniqueness of the global minimizer of `pvfSubproblem α lam βHat`. -/
theorem existsUnique_isMinOn_pvfSubproblem {m p : ℕ} (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ)
    (hα : ∀ u, 0 < α u) (hlam : ∀ i j, i < j → 0 ≤ lam i j) (βHat : BlockVec m p) :
    ∃! βStar, IsMinOn (pvfSubproblem α lam βHat) Set.univ βStar := by
  let c : ℝ := (1 + ∑ u : Fin m, α u)⁻¹
  have hc_pos : 0 < c :=
    inv_pos.2 (by linarith [Finset.sum_nonneg (s := Finset.univ) (fun u _ ↦ (hα u).le)])
  have hαc : ∀ u, 0 < α u ∧ α u ≤ c⁻¹ := fun u ↦
    ⟨hα u, (sum_inv_bound_hi hα u).trans_eq (inv_inv _).symm⟩
  have hsc := strongConvexOn_pvfSubproblem hc_pos hαc hlam βHat
  have hcoerc : ∀ β : BlockVec m p, c / 2 * ‖β - βHat‖ ^ 2 ≤ pvfSubproblem α lam βHat β :=
    fun β ↦ by
      rw [pvfSubproblem_def, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      have hsum_le : ∑ u : Fin m, c / 2 * ‖β u - βHat u‖ ^ 2 ≤
          ∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - βHat u‖ ^ 2 :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right
          (inv_le_half_inv_of_le_inv hc_pos.le (hα u) (hαc u).2) (sq_nonneg _)
      simp only [PiLp.sub_apply]
      linarith [pairPenalty_nonneg (p := p) hlam β]
  let R : ℝ := 2 * pvfSubproblem α lam βHat βHat / c + 1
  have hβHat_nonneg : 0 ≤ pvfSubproblem α lam βHat βHat := by
    have h0 := hcoerc βHat; simpa using h0
  have hR_le : (1 : ℝ) ≤ R := by
    dsimp [R]; linarith [show 0 ≤ 2 * pvfSubproblem α lam βHat βHat / c by positivity]
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_le
  obtain ⟨βStar, _, hβStar_min⟩ := (isCompact_closedBall βHat R).exists_isMinOn
    ⟨βHat, Metric.mem_closedBall_self hR_pos.le⟩ (continuous_pvfSubproblem α lam βHat).continuousOn
  have hβStar_glob : IsMinOn (pvfSubproblem α lam βHat) Set.univ βStar := fun β _ ↦ by
    by_cases hβK : β ∈ Metric.closedBall βHat R
    · exact hβStar_min hβK
    · have hdist : R < ‖β - βHat‖ :=
        lt_of_not_ge fun hle ↦ hβK (Metric.mem_closedBall.2 (by rwa [dist_eq_norm]))
      exact (calc pvfSubproblem α lam βHat βStar
          ≤ pvfSubproblem α lam βHat βHat := hβStar_min (Metric.mem_closedBall_self hR_pos.le)
        _ < pvfSubproblem α lam βHat βHat + c / 2 := lt_add_of_pos_right _ (half_pos hc_pos)
        _ = c / 2 * R := by dsimp [R]; field_simp [hc_pos.ne']
        _ < c / 2 * ‖β - βHat‖ ^ 2 :=
            mul_lt_mul_of_pos_left (by nlinarith : R < ‖β - βHat‖ ^ 2) (half_pos hc_pos)
        _ ≤ pvfSubproblem α lam βHat β := hcoerc β).le
  refine ⟨βStar, hβStar_glob, fun y hy ↦ ?_⟩
  have hmid := hsc.2 (Set.mem_univ y) (Set.mem_univ βStar) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hle1 : pvfSubproblem α lam βHat y ≤
      pvfSubproblem α lam βHat ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • βStar) := hy (Set.mem_univ _)
  have hle2 : pvfSubproblem α lam βHat βStar ≤
      pvfSubproblem α lam βHat ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • βStar) :=
    hβStar_glob (Set.mem_univ _)
  rcases eq_or_lt_of_le (norm_nonneg (y - βStar)) with h0 | hpos
  · exact sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
  · have hpos_term : 0 < 1 / 2 * (1 / 2) * (c / 2 * ‖y - βStar‖ ^ 2) :=
      mul_pos (by norm_num) (mul_pos (half_pos hc_pos) (sq_pos_of_pos hpos))
    linarith

/-- Exact proximal gradient operator `S(βHat) = argmin_β pvfSubproblem α lam βHat β`. -/
noncomputable def exactProxGradMap {m p : ℕ} (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ)
    (hα : ∀ u, 0 < α u) (hlam : ∀ i j, i < j → 0 ≤ lam i j)
    (βHat : BlockVec m p) : BlockVec m p :=
  Classical.choose (existsUnique_isMinOn_pvfSubproblem α lam hα hlam βHat)

/-- Definitional unfolding of `exactProxGradMap`. -/
theorem exactProxGradMap_def {m p : ℕ} (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ)
    (hα : ∀ u, 0 < α u) (hlam : ∀ i j, i < j → 0 ≤ lam i j) (βHat : BlockVec m p) :
    exactProxGradMap α lam hα hlam βHat =
      Classical.choose (existsUnique_isMinOn_pvfSubproblem α lam hα hlam βHat) := by rfl

/-- `exactProxGradMap α lam hα hlam βHat` minimizes `pvfSubproblem α lam βHat` globally. -/
theorem exactProxGradMap_spec {m p : ℕ} (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ)
    (hα : ∀ u, 0 < α u) (hlam : ∀ i j, i < j → 0 ≤ lam i j) (βHat : BlockVec m p) :
    IsMinOn (pvfSubproblem α lam βHat) Set.univ (exactProxGradMap α lam hα hlam βHat) :=
  (Classical.choose_spec (existsUnique_isMinOn_pvfSubproblem α lam hα hlam βHat)).1

/-- Uniqueness characterization of the subproblem minimizer via `exactProxGradMap`. -/
theorem isMinOn_pvfSubproblem_iff_eq_exactProxGradMap {m p : ℕ} (α : Fin m → ℝ)
    (lam : Fin m → Fin m → ℝ) (hα : ∀ u, 0 < α u) (hlam : ∀ i j, i < j → 0 ≤ lam i j)
    (βHat βStar : BlockVec m p) :
    IsMinOn (pvfSubproblem α lam βHat) Set.univ βStar ↔
      βStar = exactProxGradMap α lam hα hlam βHat := by
  have hspec := Classical.choose_spec (existsUnique_isMinOn_pvfSubproblem α lam hα hlam βHat)
  exact ⟨fun h ↦ hspec.2 βStar h, fun h ↦ h ▸ hspec.1⟩

/-- Weighted quadratic growth around the exact subproblem minimizer `exactProxGradMap`. -/
theorem pvfSubproblem_add_quad_le {m p : ℕ} (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ)
    (hα : ∀ u, 0 < α u) (hlam : ∀ i j, i < j → 0 ≤ lam i j) (βHat β : BlockVec m p) :
    pvfSubproblem α lam βHat (exactProxGradMap α lam hα hlam βHat) +
      (∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - exactProxGradMap α lam hα hlam βHat u‖ ^ 2) ≤
      pvfSubproblem α lam βHat β := by
  let zStar := exactProxGradMap α lam hα hlam βHat
  let f := pvfSubproblem α lam βHat
  have hpen := convexOn_pairPenalty (p := p) hlam
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      f zStar + (1 - t) * (∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - zStar u‖ ^ 2) ≤ f β := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    let w : BlockVec m p := (1 - t) • zStar + t • β
    have hmw : f zStar ≤ f w := exactProxGradMap_spec α lam hα hlam βHat (Set.mem_univ w)
    have hquad_w : (∑ u : Fin m, (2 * α u)⁻¹ * ‖w u - βHat u‖ ^ 2) +
        (1 - t) * t * (∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - zStar u‖ ^ 2) =
        (1 - t) * (∑ u : Fin m, (2 * α u)⁻¹ * ‖zStar u - βHat u‖ ^ 2) +
          t * (∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - βHat u‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hid := convex_comb_shift_norm_sq (zStar u) (β u) (βHat u) (sub_add_cancel 1 t)
      rw [norm_sub_rev (zStar u) (β u)] at hid
      have hwu : w u = (1 - t) • zStar u + t • β u := rfl
      rw [hwu]; linear_combination (2 * α u)⁻¹ * hid
    have hpen_w := hpen.2 (Set.mem_univ zStar) (Set.mem_univ β) (sub_nonneg.2 ht1.le) ht0.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hpen_w
    have hfw : f w + (1 - t) * t * (∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - zStar u‖ ^ 2) ≤
        (1 - t) * f zStar + t * f β := by
      dsimp [f]; rw [pvfSubproblem_def, pvfSubproblem_def, pvfSubproblem_def]; linarith
    exact le_of_mul_le_mul_left (by linarith :
      t * (f zStar + (1 - t) * (∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - zStar u‖ ^ 2)) ≤ t * f β) ht0
  have hlim : Continuous (fun t : ℝ ↦
      f zStar + (1 - t) * (∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - zStar u‖ ^ 2)) := by fun_prop
  simpa using le_of_tendsto hlim.continuousWithinAt hev

/-- Global Lipschitz continuity of `exactProxGradMap` with explicit step-size bounds. -/
theorem lipschitzWith_exactProxGradMap_of_bounds {m p : ℕ} (α : Fin m → ℝ)
    (lam : Fin m → Fin m → ℝ) (hα : ∀ u, 0 < α u) (hlam : ∀ i j, i < j → 0 ≤ lam i j)
    {cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hbounds : ∀ u, cLo ≤ α u ∧ α u ≤ cHi) :
    LipschitzWith (Real.toNNReal (Real.sqrt (cHi / cLo)))
      (exactProxGradMap (p := p) α lam hα hlam) := by
  refine LipschitzWith.of_dist_le_mul fun βHat₁ βHat₂ ↦ ?_
  let z₁ := exactProxGradMap α lam hα hlam βHat₁
  let z₂ := exactProxGradMap α lam hα hlam βHat₂
  have h1 := pvfSubproblem_add_quad_le α lam hα hlam βHat₁ z₂
  have h2 := pvfSubproblem_add_quad_le α lam hα hlam βHat₂ z₁
  let A : ℝ := ∑ u : Fin m, (2 * α u)⁻¹ * ‖z₂ u - z₁ u‖ ^ 2
  let B : ℝ := ∑ u : Fin m, (2 * α u)⁻¹ * ‖βHat₂ u - βHat₁ u‖ ^ 2
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun u _ ↦ by positivity [hα u]
  have hsum_ineq : A ≤ ∑ u : Fin m, (2 * α u)⁻¹ * ‖βHat₂ u - βHat₁ u‖ * ‖z₂ u - z₁ u‖ := by
    rw [pvfSubproblem_def, pvfSubproblem_def] at h1 h2
    have hadd := add_le_add h1 h2
    have heq_l : (∑ u : Fin m, (2 * α u)⁻¹ * (‖z₁ u - βHat₁ u‖ ^ 2 + ‖z₂ u - z₁ u‖ ^ 2 +
          ‖z₂ u - βHat₂ u‖ ^ 2 + ‖z₁ u - z₂ u‖ ^ 2)) =
        (∑ u : Fin m, (2 * α u)⁻¹ * ‖z₁ u - βHat₁ u‖ ^ 2) +
        (∑ u : Fin m, (2 * α u)⁻¹ * ‖z₂ u - z₁ u‖ ^ 2) +
        (∑ u : Fin m, (2 * α u)⁻¹ * ‖z₂ u - βHat₂ u‖ ^ 2) +
        (∑ u : Fin m, (2 * α u)⁻¹ * ‖z₁ u - z₂ u‖ ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    have heq_r : (∑ u : Fin m, (2 * α u)⁻¹ * (‖z₂ u - βHat₁ u‖ ^ 2 + ‖z₁ u - βHat₂ u‖ ^ 2)) =
        (∑ u : Fin m, (2 * α u)⁻¹ * ‖z₂ u - βHat₁ u‖ ^ 2) +
        (∑ u : Fin m, (2 * α u)⁻¹ * ‖z₁ u - βHat₂ u‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    have hsum_le : (∑ u : Fin m, (2 * α u)⁻¹ * (‖z₁ u - βHat₁ u‖ ^ 2 + ‖z₂ u - z₁ u‖ ^ 2 +
          ‖z₂ u - βHat₂ u‖ ^ 2 + ‖z₁ u - z₂ u‖ ^ 2)) ≤
        ∑ u : Fin m, (2 * α u)⁻¹ * (‖z₂ u - βHat₁ u‖ ^ 2 + ‖z₁ u - βHat₂ u‖ ^ 2) := by linarith
    let I : ℝ := ∑ u : Fin m, (2 * α u)⁻¹ * ⟪βHat₂ u - βHat₁ u, z₂ u - z₁ u⟫_ℝ
    have hid_sum : (∑ u : Fin m, (2 * α u)⁻¹ * (‖z₂ u - βHat₁ u‖ ^ 2 + ‖z₁ u - βHat₂ u‖ ^ 2)) -
        (∑ u : Fin m, (2 * α u)⁻¹ * (‖z₁ u - βHat₁ u‖ ^ 2 + ‖z₂ u - z₁ u‖ ^ 2 +
          ‖z₂ u - βHat₂ u‖ ^ 2 + ‖z₁ u - z₂ u‖ ^ 2)) =
        2 * I - 2 * A := by
      dsimp only [A, I]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsq1 := norm_add_sq_real (z₁ u - βHat₁ u) (z₂ u - z₁ u)
      have hsq2 := norm_add_sq_real (z₂ u - βHat₂ u) (z₁ u - z₂ u)
      rw [show (z₁ u - βHat₁ u) + (z₂ u - z₁ u) = z₂ u - βHat₁ u by abel] at hsq1
      rw [show (z₂ u - βHat₂ u) + (z₁ u - z₂ u) = z₁ u - βHat₂ u by abel] at hsq2
      have hin : ⟪z₁ u - βHat₁ u, z₂ u - z₁ u⟫_ℝ + ⟪z₂ u - βHat₂ u, z₁ u - z₂ u⟫_ℝ =
          ⟪βHat₂ u - βHat₁ u, z₂ u - z₁ u⟫_ℝ - ‖z₂ u - z₁ u‖ ^ 2 := by
        rw [show z₁ u - z₂ u = -(z₂ u - z₁ u) by abel, inner_neg_right,
          show ⟪z₁ u - βHat₁ u, z₂ u - z₁ u⟫_ℝ + -⟪z₂ u - βHat₂ u, z₂ u - z₁ u⟫_ℝ =
            ⟪z₁ u - βHat₁ u, z₂ u - z₁ u⟫_ℝ - ⟪z₂ u - βHat₂ u, z₂ u - z₁ u⟫_ℝ by ring,
          ← inner_sub_left,
          show (z₁ u - βHat₁ u) - (z₂ u - βHat₂ u) = (βHat₂ u - βHat₁ u) - (z₂ u - z₁ u) by abel,
          inner_sub_left, real_inner_self_eq_norm_sq]
      rw [hsq1, hsq2, norm_sub_rev (z₁ u) (z₂ u)]
      linear_combination (2 * α u)⁻¹ * (2 * hin)
    have hcs_sum : I ≤
        ∑ u : Fin m, (2 * α u)⁻¹ * ‖βHat₂ u - βHat₁ u‖ * ‖z₂ u - z₁ u‖ :=
      Finset.sum_le_sum fun u _ ↦ by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (inv_nonneg.2 (by linarith [hα u]))
    have hdiff0 := sub_nonneg.2 hsum_le
    rw [hid_sum] at hdiff0
    linarith
  have hcs : A ^ 2 ≤ B * A := by
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun u ↦ Real.sqrt (2 * α u)⁻¹ * ‖βHat₂ u - βHat₁ u‖)
      (fun u ↦ Real.sqrt (2 * α u)⁻¹ * ‖z₂ u - z₁ u‖)
    have hprod : ∑ u : Fin m, (Real.sqrt (2 * α u)⁻¹ * ‖βHat₂ u - βHat₁ u‖) *
        (Real.sqrt (2 * α u)⁻¹ * ‖z₂ u - z₁ u‖) =
        ∑ u : Fin m, (2 * α u)⁻¹ * ‖βHat₂ u - βHat₁ u‖ * ‖z₂ u - z₁ u‖ :=
      Finset.sum_congr rfl fun u _ ↦ by
        calc Real.sqrt (2 * α u)⁻¹ * ‖βHat₂ u - βHat₁ u‖ *
              (Real.sqrt (2 * α u)⁻¹ * ‖z₂ u - z₁ u‖)
            = (Real.sqrt (2 * α u)⁻¹ * Real.sqrt (2 * α u)⁻¹) *
              (‖βHat₂ u - βHat₁ u‖ * ‖z₂ u - z₁ u‖) := by ring
          _ = _ := by
              rw [Real.mul_self_sqrt (inv_nonneg.2 (by linarith [hα u])), mul_assoc]
    have hsqB : ∑ u : Fin m, (Real.sqrt (2 * α u)⁻¹ * ‖βHat₂ u - βHat₁ u‖) ^ 2 = B :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 (by linarith [hα u]))]
    have hsqA : ∑ u : Fin m, (Real.sqrt (2 * α u)⁻¹ * ‖z₂ u - z₁ u‖) ^ 2 = A :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 (by linarith [hα u]))]
    rw [hprod, hsqB, hsqA] at h2
    exact (pow_le_pow_left₀ hA_nonneg hsum_ineq 2).trans h2
  have hAB : A ≤ B := by
    rcases eq_or_lt_of_le hA_nonneg with hA0 | hApos
    · rw [← hA0]; exact Finset.sum_nonneg fun u _ ↦ by positivity [hα u]
    · exact le_of_mul_le_mul_right (by simpa [sq] using hcs) hApos
  have hA_lo : (2 * cHi)⁻¹ * ‖z₁ - z₂‖ ^ 2 ≤ A := by
    rw [norm_sub_rev z₁ z₂]; exact quad_inv_lower_bound hα (fun u ↦ (hbounds u).2) (z₂ - z₁)
  have hB_hi : B ≤ (2 * cLo)⁻¹ * ‖βHat₁ - βHat₂‖ ^ 2 := by
    rw [norm_sub_rev βHat₁ βHat₂, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact inv_anti₀ (mul_pos two_pos hcLo) (by linarith [(hbounds u).1])
  have hnorm_sq : ‖z₁ - z₂‖ ^ 2 ≤ (cHi / cLo) * ‖βHat₁ - βHat₂‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hA_lo.trans (hAB.trans hB_hi))
      (by positivity : 0 ≤ 2 * cHi)
    linarith [(by field_simp [hcHi.ne'] : 2 * cHi * ((2 * cHi)⁻¹ * ‖z₁ - z₂‖ ^ 2) = ‖z₁ - z₂‖ ^ 2),
      (by field_simp [hcLo.ne'] :
        2 * cHi * ((2 * cLo)⁻¹ * ‖βHat₁ - βHat₂‖ ^ 2) = (cHi / cLo) * ‖βHat₁ - βHat₂‖ ^ 2)]
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hnorm_sq.trans_eq
    (by rw [mul_pow, Real.sq_sqrt (div_nonneg hcHi.le hcLo.le)]))

/-- Global Lipschitz continuity of `exactProxGradMap α lam hα hlam` for arbitrary positive
step sizes `α`. -/
theorem lipschitzWith_exactProxGradMap {m p : ℕ} (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ)
    (hα : ∀ u, 0 < α u) (hlam : ∀ i j, i < j → 0 ≤ lam i j) :
    ∃ K : ℝ≥0, LipschitzWith K (exactProxGradMap (p := p) α lam hα hlam) := by
  let cLo : ℝ := (1 + ∑ u : Fin m, (α u)⁻¹)⁻¹
  let cHi : ℝ := 1 + ∑ u : Fin m, α u
  exact ⟨Real.toNNReal (Real.sqrt (cHi / cLo)), lipschitzWith_exactProxGradMap_of_bounds
    α lam hα hlam (inv_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun u _ ↦ inv_nonneg.2 (hα u).le)))
    (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun u _ ↦ (hα u).le))
    (fun u ↦ ⟨sum_inv_bound_lo hα u, sum_inv_bound_hi hα u⟩)⟩

/-- Exact difference expansion of `pvfSubproblem α lam βHat` around the base point `βCurr` when
`βHat u = βCurr u - α u • g u`. -/
theorem pvfSubproblem_sub_base_eq {m p : ℕ} (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ)
    (hα : ∀ u, 0 < α u) (βCurr g β : BlockVec m p) :
    let βHat : BlockVec m p := WithLp.toLp 2 (fun u ↦ βCurr u - α u • g u)
    pvfSubproblem α lam βHat β - pvfSubproblem α lam βHat βCurr =
      ⟪g, β - βCurr⟫_ℝ + (∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - βCurr u‖ ^ 2) +
        (pairPenalty lam β - pairPenalty lam βCurr) := by
  intro βHat
  rw [pvfSubproblem_def, pvfSubproblem_def, PiLp.inner_apply]
  have hsum : (∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - βHat u‖ ^ 2) -
      (∑ u : Fin m, (2 * α u)⁻¹ * ‖βCurr u - βHat u‖ ^ 2) =
      (∑ u : Fin m, ⟪g u, (β - βCurr) u⟫_ℝ) +
        (∑ u : Fin m, (2 * α u)⁻¹ * ‖β u - βCurr u‖ ^ 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdiff1 : β u - βHat u = (β u - βCurr u) + α u • g u := by dsimp [βHat]; abel
    have hdiff2 : βCurr u - βHat u = α u • g u := by dsimp [βHat]; abel
    rw [hdiff1, hdiff2, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (hα u).le,
      real_inner_smul_right, real_inner_comm, PiLp.sub_apply]
    field_simp [(hα u).ne']; ring
  linarith

/-- Fixed-point optimality characterization on an open convex set `X_set`: for a convex smooth
function `L₁` on `X_set`, `x ∈ X_set` is a fixed point of the exact proximal gradient step iff `x`
minimizes `L₁ + pairPenalty lam` over `X_set`. -/
theorem exactProxGradMap_grad_eq_self_iff_isMinOn_on {m p : ℕ} {X_set : Set (BlockVec m p)}
    (hopen : IsOpen X_set) {L₁ : BlockVec m p → ℝ}
    (hL₁ : ConvexOn ℝ X_set L₁) {x g : BlockVec m p} (hx : x ∈ X_set) (hg : HasGradientAt L₁ g x)
    (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ) (hα : ∀ u, 0 < α u)
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) :
    exactProxGradMap α lam hα hlam (WithLp.toLp 2 (fun u ↦ x u - α u • g u)) = x ↔
      IsMinOn (fun z ↦ L₁ z + pairPenalty lam z) X_set x := by
  let βHat : BlockVec m p := WithLp.toLp 2 (fun u ↦ x u - α u • g u)
  have hpen := convexOn_pairPenalty (p := p) hlam
  constructor
  · intro hfix y hy
    have hmin_sub : IsMinOn (pvfSubproblem α lam βHat) Set.univ x := by
      rw [isMinOn_pvfSubproblem_iff_eq_exactProxGradMap]; exact hfix.symm
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ ⟪g, y - x⟫_ℝ + (pairPenalty lam y - pairPenalty lam x) +
          t * (∑ u : Fin m, (2 * α u)⁻¹ * ‖y u - x u‖ ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      let z : BlockVec m p := (1 - t) • x + t • y
      have hz_sub : z - x = t • (y - x) := by dsimp [z]; module
      have hsub_ge := sub_nonneg.2 (hmin_sub (Set.mem_univ z))
      rw [pvfSubproblem_sub_base_eq α lam hα x g z, hz_sub, real_inner_smul_right] at hsub_ge
      have hquad_z : (∑ u : Fin m, (2 * α u)⁻¹ * ‖z u - x u‖ ^ 2) =
          t ^ 2 * (∑ u : Fin m, (2 * α u)⁻¹ * ‖y u - x u‖ ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hzu : z.ofLp u - x.ofLp u = t • (y.ofLp u - x.ofLp u) :=
          congrFun (congrArg WithLp.ofLp hz_sub) u
        rw [hzu, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow]; ring
      have hpen_z := hpen.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.2 ht1.le) ht0.le
        (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hpen_z
      refine nonneg_of_mul_nonneg_right ?_ ht0
      rw [hquad_z] at hsub_ge; linarith [show t * (⟪g, y - x⟫_ℝ +
        (pairPenalty lam y - pairPenalty lam x) +
        t * (∑ u : Fin m, (2 * α u)⁻¹ * ‖y u - x u‖ ^ 2)) =
        t * ⟪g, y - x⟫_ℝ + t ^ 2 * (∑ u : Fin m, (2 * α u)⁻¹ * ‖y u - x u‖ ^ 2) +
        t * (pairPenalty lam y - pairPenalty lam x) by ring]
    have htan := ge_of_tendsto (by fun_prop : Continuous fun t : ℝ ↦ ⟪g, y - x⟫_ℝ +
      (pairPenalty lam y - pairPenalty lam x) +
      t * (∑ u : Fin m, (2 * α u)⁻¹ * ‖y u - x u‖ ^ 2)).continuousWithinAt hev
    have hconv_L₁ := (strongConvexOn_zero.2 hL₁).add_add_le_of_hasFDerivWithinAt hx hy
      hg.hasFDerivAt.hasFDerivWithinAt
    simp only [InnerProductSpace.toDual_apply_apply, zero_div, zero_mul, add_zero] at htan hconv_L₁
    change L₁ x + pairPenalty lam x ≤ L₁ y + pairPenalty lam y; linarith
  · intro hmin
    rw [eq_comm, ← isMinOn_pvfSubproblem_iff_eq_exactProxGradMap]
    intro w _
    have hmem_nhds : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • (w - x) ∈ X_set :=
      ((by fun_prop : Continuous fun t : ℝ ↦ x + t • (w - x)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds) (hopen.mem_nhds (by simpa using hx))
    have hslope_tendsto :
        Tendsto (fun t : ℝ ↦ t⁻¹ • (L₁ (x + t • (w - x)) - L₁ (x + (0 : ℝ) • (w - x))))
          (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, w - x⟫_ℝ) := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • (w - x)) (w - x) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - x)).const_add x
      have hg0 : HasFDerivAt L₁ (InnerProductSpace.toDual ℝ (BlockVec m p) g)
          (x + (0 : ℝ) • (w - x)) := by simpa using hg.hasFDerivAt
      have hd : HasDerivAt (fun t : ℝ ↦ L₁ (x + t • (w - x))) ⟪g, w - x⟫_ℝ (0 : ℝ) := by
        simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          hg0.comp_hasDerivAt (0 : ℝ) hline
      simpa only [zero_add] using hd.tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ t⁻¹ • (L₁ (x + t • (w - x)) - L₁ (x + (0 : ℝ) • (w - x))) +
          (pairPenalty lam w - pairPenalty lam x) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hmem_nhds] with t ⟨ht0, ht1⟩ hxt
      have hmin_t : L₁ x + pairPenalty lam x ≤
          L₁ (x + t • (w - x)) + pairPenalty lam (x + t • (w - x)) := hmin hxt
      have hpen_t := hpen.2 (Set.mem_univ x) (Set.mem_univ w) (sub_nonneg.2 ht1.le) ht0.le
        (sub_add_cancel 1 t)
      rw [show (1 - t) • x + t • w = x + t • (w - x) by module] at hpen_t
      simp only [smul_eq_mul, zero_smul, add_zero] at hpen_t ⊢
      refine nonneg_of_mul_nonneg_right ?_ ht0
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]; linarith
    have hvi := ge_of_tendsto (hslope_tendsto.add tendsto_const_nhds) hev
    have hquad_nonneg : 0 ≤ ∑ u : Fin m, (2 * α u)⁻¹ * ‖w u - x u‖ ^ 2 :=
      Finset.sum_nonneg fun u _ ↦ by positivity [hα u]
    have hdiff := pvfSubproblem_sub_base_eq α lam hα x g w
    change pvfSubproblem α lam βHat w - pvfSubproblem α lam βHat x = _ at hdiff
    change pvfSubproblem α lam βHat x ≤ pvfSubproblem α lam βHat w; linarith

/-- Global fixed-point optimality characterization: `exactProxGradMap` at `x - α ⊙ ∇ L₁(x)`
equals `x` if and only if `x` is a global minimizer of `L₁ + pairPenalty lam`. -/
theorem exactProxGradMap_grad_eq_self_iff_isMinOn {m p : ℕ} {L₁ : BlockVec m p → ℝ}
    (hL₁ : ConvexOn ℝ Set.univ L₁) {g x : BlockVec m p} (hg : HasGradientAt L₁ g x)
    (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ) (hα : ∀ u, 0 < α u)
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) :
    exactProxGradMap α lam hα hlam (WithLp.toLp 2 (fun u ↦ x u - α u • g u)) = x ↔
      IsMinOn (fun z ↦ L₁ z + pairPenalty lam z) Set.univ x :=
  exactProxGradMap_grad_eq_self_iff_isMinOn_on isOpen_univ hL₁ (Set.mem_univ x) hg
    α lam hα hlam

end SubproblemAndProxMap

/-! ### 2. Inexact proximal gradient step criterion and abstract convergence -/

section AbstractIPG

/-- Relative subproblem accuracy condition for an inexact proximal gradient step. -/
def IsInexactProxGradStep {m p : ℕ} (G : BlockVec m p → BlockVec m p)
    (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ) (hα : ∀ u, 0 < α u)
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) (τ : ℝ) (βCurr βNext : BlockVec m p) : Prop :=
  let βHat : BlockVec m p := WithLp.toLp 2 (fun u ↦ βCurr u - α u • G βCurr u)
  let βStar : BlockVec m p := exactProxGradMap α lam hα hlam βHat
  pvfSubproblem α lam βHat βNext - pvfSubproblem α lam βHat βStar ≤
    τ * (pvfSubproblem α lam βHat βCurr - pvfSubproblem α lam βHat βNext)

/-- Definitional unfolding of `IsInexactProxGradStep`. -/
theorem isInexactProxGradStep_def {m p : ℕ} (G : BlockVec m p → BlockVec m p)
    (α : Fin m → ℝ) (lam : Fin m → Fin m → ℝ) (hα : ∀ u, 0 < α u)
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) (τ : ℝ) (βCurr βNext : BlockVec m p) :
    IsInexactProxGradStep G α lam hα hlam τ βCurr βNext =
      (let βHat : BlockVec m p := WithLp.toLp 2 (fun u ↦ βCurr u - α u • G βCurr u)
       let βStar : BlockVec m p := exactProxGradMap α lam hα hlam βHat
       pvfSubproblem α lam βHat βNext - pvfSubproblem α lam βHat βStar ≤
         τ * (pvfSubproblem α lam βHat βCurr - pvfSubproblem α lam βHat βNext)) := by rfl

/-- Characterization of `IsInexactProxGradStep`. -/
@[simp, grind =]
theorem isInexactProxGradStep_iff {m p : ℕ} {G : BlockVec m p → BlockVec m p}
    {α : Fin m → ℝ} {lam : Fin m → Fin m → ℝ} {hα : ∀ u, 0 < α u}
    {hlam : ∀ i j, i < j → 0 ≤ lam i j} {τ : ℝ} {βCurr βNext : BlockVec m p} :
    IsInexactProxGradStep G α lam hα hlam τ βCurr βNext ↔
      pvfSubproblem α lam (WithLp.toLp 2 (fun u ↦ βCurr u - α u • G βCurr u)) βNext -
        pvfSubproblem α lam (WithLp.toLp 2 (fun u ↦ βCurr u - α u • G βCurr u))
          (exactProxGradMap α lam hα hlam (WithLp.toLp 2 (fun u ↦ βCurr u - α u • G βCurr u))) ≤
      τ * (pvfSubproblem α lam (WithLp.toLp 2 (fun u ↦ βCurr u - α u • G βCurr u)) βCurr -
        pvfSubproblem α lam (WithLp.toLp 2 (fun u ↦ βCurr u - α u • G βCurr u)) βNext) :=
          by exact Iff.rfl

/-- One-step subproblem decrease and step-norm bound implied by `IsInexactProxGradStep`. -/
theorem ipg_subproblem_decrease_and_step_bound {m p : ℕ} {G : BlockVec m p → BlockVec m p}
    {α : Fin m → ℝ} {lam : Fin m → Fin m → ℝ} {hα : ∀ u, 0 < α u}
    {hlam : ∀ i j, i < j → 0 ≤ lam i j} {τ : ℝ} (hτ : 0 < τ)
    {βCurr βNext : BlockVec m p}
    (hstep : IsInexactProxGradStep G α lam hα hlam τ βCurr βNext)
    {αHi : ℝ} (hαHi_pos : 0 < αHi) (hαHi : ∀ u, α u ≤ αHi) :
    let βHat : BlockVec m p := WithLp.toLp 2 (fun u ↦ βCurr u - α u • G βCurr u)
    let βStar : BlockVec m p := exactProxGradMap α lam hα hlam βHat
    0 ≤ pvfSubproblem α lam βHat βCurr - pvfSubproblem α lam βHat βNext ∧
      (∑ u : Fin m, (2 * α u)⁻¹ * ‖βCurr u - βStar u‖ ^ 2) ≤
        (1 + τ) * (pvfSubproblem α lam βHat βCurr - pvfSubproblem α lam βHat βNext) ∧
      (∑ u : Fin m, (2 * α u)⁻¹ * ‖βNext u - βStar u‖ ^ 2) ≤
        τ * (pvfSubproblem α lam βHat βCurr - pvfSubproblem α lam βHat βNext) ∧
      ‖βNext - βCurr‖ ≤ 2 * αHi * (‖G βCurr‖ + ∑ q ∈ orderedPairs m, 2 * lam q.1 q.2) := by
  intro βHat βStar
  have hnonneg_gap : 0 ≤ pvfSubproblem α lam βHat βNext - pvfSubproblem α lam βHat βStar :=
    sub_nonneg.2 (exactProxGradMap_spec α lam hα hlam βHat (Set.mem_univ βNext))
  have hstep' : pvfSubproblem α lam βHat βNext - pvfSubproblem α lam βHat βStar ≤
      τ * (pvfSubproblem α lam βHat βCurr - pvfSubproblem α lam βHat βNext) := hstep
  have hdec := nonneg_of_mul_nonneg_right (hnonneg_gap.trans hstep') hτ
  have hq_curr := pvfSubproblem_add_quad_le α lam hα hlam βHat βCurr
  have hq_next := pvfSubproblem_add_quad_le α lam hα hlam βHat βNext
  have hstep_norm : ‖βNext - βCurr‖ ≤
      2 * αHi * (‖G βCurr‖ + ∑ q ∈ orderedPairs m, 2 * lam q.1 q.2) := by
    have hsub_diff := pvfSubproblem_sub_base_eq α lam hα βCurr (G βCurr) βNext
    dsimp only at hsub_diff
    have hquad_lo := quad_inv_lower_bound hα hαHi (βNext - βCurr)
    simp only [PiLp.sub_apply] at hquad_lo
    have hpen_lip := pairPenalty_lipschitz_const hlam βCurr βNext
    rw [abs_sub_comm, norm_sub_rev βCurr βNext] at hpen_lip
    have hcs := real_inner_le_norm (-G βCurr) (βNext - βCurr)
    rw [inner_neg_left, norm_neg] at hcs
    have hquad_bound : (2 * αHi)⁻¹ * ‖βNext - βCurr‖ ^ 2 ≤
        (‖G βCurr‖ + ∑ q ∈ orderedPairs m, 2 * lam q.1 q.2) * ‖βNext - βCurr‖ := by
      rw [add_mul]; linarith [(abs_le.1 hpen_lip).1]
    rcases eq_or_lt_of_le (norm_nonneg (βNext - βCurr)) with h0 | hpos
    · rw [← h0]; positivity [Finset.sum_nonneg (s := orderedPairs m) fun q hq ↦
        mul_nonneg zero_le_two (hlam q.1 q.2 (mem_orderedPairs.1 hq))]
    · have hdiv_norm : (2 * αHi)⁻¹ * ‖βNext - βCurr‖ ≤
          ‖G βCurr‖ + ∑ q ∈ orderedPairs m, 2 * lam q.1 q.2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hdiv_norm (by positivity : 0 ≤ 2 * αHi)
      linarith [(by field_simp [hαHi_pos.ne'] :
        2 * αHi * ((2 * αHi)⁻¹ * ‖βNext - βCurr‖) = ‖βNext - βCurr‖)]
  exact ⟨hdec, by linarith, by linarith, hstep_norm⟩

/-- One-step objective decrease under `IsInexactProxGradStep` and quadratic majorization of `L₁`. -/
theorem ipg_step_decrease {m p : ℕ} {L₁ : BlockVec m p → ℝ} {G : BlockVec m p → BlockVec m p}
    {α : Fin m → ℝ} {lam : Fin m → Fin m → ℝ} {hα : ∀ u, 0 < α u}
    {hlam : ∀ i j, i < j → 0 ≤ lam i j} {τ : ℝ} (hτ : 0 < τ)
    {βCurr βNext : BlockVec m p}
    (hstep : IsInexactProxGradStep G α lam hα hlam τ βCurr βNext)
    (hmaj : L₁ βNext ≤ L₁ βCurr + ⟪G βCurr, βNext - βCurr⟫_ℝ +
      ∑ u : Fin m, (2 * α u)⁻¹ * ‖βNext u - βCurr u‖ ^ 2) :
    let βHat : BlockVec m p := WithLp.toLp 2 (fun u ↦ βCurr u - α u • G βCurr u)
    let βStar : BlockVec m p := exactProxGradMap α lam hα hlam βHat
    let L : BlockVec m p → ℝ := fun z ↦ L₁ z + pairPenalty lam z
    L βNext ≤ L βCurr ∧
      (∑ u : Fin m, (2 * α u)⁻¹ * ‖βCurr u - βStar u‖ ^ 2) ≤ (1 + τ) * (L βCurr - L βNext) ∧
      (∑ u : Fin m, (2 * α u)⁻¹ * ‖βNext u - βStar u‖ ^ 2) ≤ τ * (L βCurr - L βNext) := by
  intro βHat βStar L
  have hsub := ipg_subproblem_decrease_and_step_bound hτ hstep
    (by linarith [Finset.sum_nonneg (s := Finset.univ) (fun u _ ↦ (hα u).le)])
    (fun u ↦ sum_inv_bound_hi hα u)
  have hdiff := pvfSubproblem_sub_base_eq α lam hα βCurr (G βCurr) βNext
  have hL_gap : pvfSubproblem α lam βHat βCurr - pvfSubproblem α lam βHat βNext ≤
      L βCurr - L βNext := by dsimp [L, βHat] at hdiff ⊢; linarith
  exact ⟨by linarith [hsub.1],
    hsub.2.1.trans (mul_le_mul_of_nonneg_left hL_gap (by linarith)),
    hsub.2.2.1.trans (mul_le_mul_of_nonneg_left hL_gap hτ.le)⟩

/-- Cluster-point convergence on an open convex set `X_set` when `G` is continuous at `βStar`. -/
theorem ipg_clusterPt_isMinOn_of_continuousAt {m p : ℕ} {X_set : Set (BlockVec m p)}
    (hopen : IsOpen X_set) (_hconv : Convex ℝ X_set) {L₁ : BlockVec m p → ℝ}
    {G : BlockVec m p → BlockVec m p} (hL₁ : ConvexOn ℝ X_set L₁)
    (hgrad : ∀ x ∈ X_set, HasGradientAt L₁ (G x) x)
    {α : Fin m → ℝ} {lam : Fin m → Fin m → ℝ}
    (hα : ∀ u, 0 < α u) (hlam : ∀ i j, i < j → 0 ≤ lam i j) {τ : ℝ} (hτ : 0 < τ)
    {β : ℕ → BlockVec m p}
    (hstep : ∀ t, IsInexactProxGradStep G α lam hα hlam τ (β t) (β (t + 1)))
    (hmaj : ∀ t, L₁ (β (t + 1)) ≤ L₁ (β t) + ⟪G (β t), β (t + 1) - β t⟫_ℝ +
      ∑ u : Fin m, (2 * α u)⁻¹ * ‖β (t + 1) u - β t u‖ ^ 2)
    (hbdd : ∃ B : ℝ, ∀ t, B ≤ L₁ (β t) + pairPenalty lam (β t)) :
    let L : BlockVec m p → ℝ := fun z ↦ L₁ z + pairPenalty lam z
    (∀ t, L (β (t + 1)) ≤ L (β t)) ∧
      Tendsto (fun t ↦ ‖β (t + 1) - β t‖) atTop (𝓝 0) ∧
      ∀ βStar ∈ X_set, ContinuousAt G βStar → MapClusterPt βStar atTop β →
        IsMinOn L X_set βStar := by
  intro L
  let T : BlockVec m p → BlockVec m p := fun z ↦
    exactProxGradMap α lam hα hlam (WithLp.toLp 2 (fun u ↦ z u - α u • G z u))
  have hdec : ∀ t, L (β (t + 1)) ≤ L (β t) := fun t ↦ (ipg_step_decrease hτ (hstep t) (hmaj t)).1
  obtain ⟨B, hB⟩ := hbdd
  have hL_diff_zero := tendsto_sub_zero_of_antitone_bddBelow hdec hB
  let αHi : ℝ := 1 + ∑ u : Fin m, α u
  have hαHi_pos : 0 < αHi := by
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun u _ ↦ (hα u).le)]
  have htend_zero : ∀ (f : ℕ → BlockVec m p) (C : ℝ),
      (∀ t, ∑ u : Fin m, (2 * α u)⁻¹ * ‖f t u‖ ^ 2 ≤ C * (L (β t) - L (β (t + 1)))) →
      Tendsto (fun t ↦ ‖f t‖) atTop (𝓝 0) := fun f C hC ↦ by
    dsimp only [L] at hC
    have h_rhs : Tendsto (fun t ↦ 2 * αHi * (C * (L₁ (β t) + pairPenalty lam (β t) -
        (L₁ (β (t + 1)) + pairPenalty lam (β (t + 1)))))) atTop (𝓝 0) := by
      simpa only [mul_zero, mul_assoc] using hL_diff_zero.const_mul (2 * αHi * C)
    have hsq : Tendsto (fun t ↦ ‖f t‖ ^ 2) atTop (𝓝 0) := squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun t ↦ by
        have hlo := quad_inv_lower_bound hα (sum_inv_bound_hi hα) (f t)
        have hmul := mul_le_mul_of_nonneg_left (hlo.trans (hC t)) (by positivity : 0 ≤ 2 * αHi)
        linarith [(by field_simp [hαHi_pos.ne'] :
          2 * αHi * ((2 * αHi)⁻¹ * ‖f t‖ ^ 2) = ‖f t‖ ^ 2)]) h_rhs
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have hnorm_curr := htend_zero (fun t ↦ β t - T (β t)) (1 + τ)
    fun t ↦ (ipg_step_decrease hτ (hstep t) (hmaj t)).2.1
  have hnorm_next := htend_zero (fun t ↦ β (t + 1) - T (β t)) τ
    fun t ↦ (ipg_step_decrease hτ (hstep t) (hmaj t)).2.2
  have hstep_zero : Tendsto (fun t ↦ ‖β (t + 1) - β t‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ by
      simpa [sub_sub_sub_cancel_right] using norm_sub_le (β (t + 1) - T (β t)) (β t - T (β t)))
      (by simpa using hnorm_next.add hnorm_curr)
  refine ⟨hdec, hstep_zero, fun βStar hβStar_mem hG_at hclust ↦ ?_⟩
  let F : Filter ℕ := atTop ⊓ comap β (𝓝 βStar)
  have : F.NeBot := Filter.neBot_iff.2 fun hbot ↦ by
    obtain ⟨U, hU, W, hW, hdisj⟩ := Filter.inf_eq_bot_iff.1 hbot
    obtain ⟨V, hV, hVW⟩ := Filter.mem_comap.1 hW
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 hU
    obtain ⟨t, htV, htN⟩ := ((hclust.frequently hV).and_eventually (eventually_ge_atTop N)).exists
    exact Set.eq_empty_iff_forall_notMem.1 hdisj t ⟨hN t htN, hVW htV⟩
  have hβ_F : Tendsto β F (𝓝 βStar) := tendsto_comap.mono_left inf_le_right
  have hdiff_zero : Tendsto (fun t ↦ T (β t) - β t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simpa only [norm_sub_rev] using hnorm_curr
  obtain ⟨K_T, hK_T⟩ := lipschitzWith_exactProxGradMap (p := p) α lam hα hlam
  have hT_cont : ContinuousAt T βStar := hK_T.continuous.continuousAt.comp
    ((PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun u ↦
      (PiLp.continuous_apply 2 _ u).continuousAt.sub
        ((continuousAt_const (y := α u)).smul
          ((PiLp.continuous_apply 2 _ u).continuousAt.comp hG_at))))
  exact (exactProxGradMap_grad_eq_self_iff_isMinOn_on hopen hL₁ hβStar_mem
    (hgrad βStar hβStar_mem) α lam hα hlam).1
    (tendsto_nhds_unique (hT_cont.tendsto.comp hβ_F)
      (by simpa using (hdiff_zero.mono_left inf_le_left).add hβ_F :
        Tendsto (fun t ↦ T (β t)) F (𝓝 βStar)))

/-- Abstract IPG convergence theorem on an open convex set `X_set`: monotone objective descent,
vanishing step norms `‖β (t + 1) - β t‖ → 0`, and global optimality on `X_set` of every cluster
point `βStar ∈ X_set`. -/
theorem ipg_clusterPt_isMinOn {m p : ℕ} {X_set : Set (BlockVec m p)} (hopen : IsOpen X_set)
    (hconv : Convex ℝ X_set) {L₁ : BlockVec m p → ℝ} {G : BlockVec m p → BlockVec m p}
    (hL₁ : ConvexOn ℝ X_set L₁) (hgrad : ∀ x ∈ X_set, HasGradientAt L₁ (G x) x)
    (hG_cont : ContinuousOn G X_set) {α : Fin m → ℝ} {lam : Fin m → Fin m → ℝ}
    (hα : ∀ u, 0 < α u) (hlam : ∀ i j, i < j → 0 ≤ lam i j) {τ : ℝ} (hτ : 0 < τ)
    {β : ℕ → BlockVec m p}
    (hstep : ∀ t, IsInexactProxGradStep G α lam hα hlam τ (β t) (β (t + 1)))
    (hmaj : ∀ t, L₁ (β (t + 1)) ≤ L₁ (β t) + ⟪G (β t), β (t + 1) - β t⟫_ℝ +
      ∑ u : Fin m, (2 * α u)⁻¹ * ‖β (t + 1) u - β t u‖ ^ 2)
    (hbdd : ∃ B : ℝ, ∀ t, B ≤ L₁ (β t) + pairPenalty lam (β t)) :
    let L : BlockVec m p → ℝ := fun z ↦ L₁ z + pairPenalty lam z
    (∀ t, L (β (t + 1)) ≤ L (β t)) ∧
      Tendsto (fun t ↦ ‖β (t + 1) - β t‖) atTop (𝓝 0) ∧
      ∀ βStar ∈ X_set, MapClusterPt βStar atTop β → IsMinOn L X_set βStar := by
  have h := ipg_clusterPt_isMinOn_of_continuousAt hopen hconv hL₁ hgrad hα hlam hτ hstep hmaj hbdd
  exact ⟨h.1, h.2.1, fun βStar hmem hclust ↦
    h.2.2 βStar hmem (hG_cont.continuousAt (hopen.mem_nhds hmem)) hclust⟩

/-- Abstract IPG convergence theorem on `Set.univ`. -/
theorem ipg_clusterPt_isMinOn_univ {m p : ℕ} {L₁ : BlockVec m p → ℝ}
    {G : BlockVec m p → BlockVec m p} (hL₁ : ConvexOn ℝ Set.univ L₁)
    (hgrad : ∀ x, HasGradientAt L₁ (G x) x) (hG_cont : Continuous G)
    {α : Fin m → ℝ} {lam : Fin m → Fin m → ℝ} (hα : ∀ u, 0 < α u)
    (hlam : ∀ i j, i < j → 0 ≤ lam i j) {τ : ℝ} (hτ : 0 < τ) {β : ℕ → BlockVec m p}
    (hstep : ∀ t, IsInexactProxGradStep G α lam hα hlam τ (β t) (β (t + 1)))
    (hmaj : ∀ t, L₁ (β (t + 1)) ≤ L₁ (β t) + ⟪G (β t), β (t + 1) - β t⟫_ℝ +
      ∑ u : Fin m, (2 * α u)⁻¹ * ‖β (t + 1) u - β t u‖ ^ 2)
    (hbdd : ∃ B : ℝ, ∀ t, B ≤ L₁ (β t) + pairPenalty lam (β t)) :
    let L : BlockVec m p → ℝ := fun z ↦ L₁ z + pairPenalty lam z
    (∀ t, L (β (t + 1)) ≤ L (β t)) ∧
      Tendsto (fun t ↦ ‖β (t + 1) - β t‖) atTop (𝓝 0) ∧
      ∀ βStar, MapClusterPt βStar atTop β → IsMinOn L Set.univ βStar := by
  have h := ipg_clusterPt_isMinOn isOpen_univ convex_univ hL₁ (fun x _ ↦ hgrad x)
    hG_cont.continuousOn hα hlam hτ hstep hmaj hbdd
  exact ⟨h.1, h.2.1, fun βStar hclust ↦ h.2.2 βStar (Set.mem_univ βStar) hclust⟩

end AbstractIPG

end Papers.arxiv_2511_06542
