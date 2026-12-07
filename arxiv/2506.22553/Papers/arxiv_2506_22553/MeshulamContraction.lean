module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Tran Thanh Tung, "On a
   result by Meshulam", arXiv:2506.22553v2, https://arxiv.org/abs/2506.22553v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22553.Defs
public import Papers.arxiv_2506_22553.MeshulamBounds

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Single-Step Norm Bounds and Terminal Contraction for Meshulam's Induction

This module isolates the single-step affine relaxed-projection norm estimates
(`step_norm_le_add_two_mul`) and the terminal-step contraction estimate along a unit direction
(`terminal_step_contract_of_approx`) used in the inductive proof of Meshulam's theorem
(`Papers.arxiv_2506_22553.fact_meshulam`).

## Main declarations

- `Papers.arxiv_2506_22553.step_norm_le_add_two_mul`
- `Papers.arxiv_2506_22553.terminal_step_contract_of_approx`

## Source correspondence

- `revision.tex`: Section 1 (Fact 1).

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2506_22553

section MeshulamContraction

theorem step_norm_le_add_two_mul
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [FiniteDimensional ℝ X] {A : AffineSubspace ℝ X} {p₀ x : X} (hp₀ : p₀ ∈ A)
    {lam μ : ℝ} (hμ0 : 0 ≤ μ) (hμlam : μ ≤ lam) (hlam2 : lam < 2) :
    ‖relaxedProj (A : Set X) μ x - x‖ ≤ μ * (‖x‖ + ‖p₀‖) ∧
      ‖relaxedProj (A : Set X) μ x‖ ≤ ‖x‖ + 2 * (‖x‖ + ‖p₀‖) := by
  have hdiff : relaxedProj (A : Set X) μ x - x =
      -(μ • (x - Optimization.metricProj (A : Set X) x)) := by
    simp only [relaxedProj_apply]
    module
  have hproj_le : ‖x - Optimization.metricProj (A : Set X) x‖ ≤ ‖x‖ + ‖p₀‖ := by
    have hne : (A : Set X).Nonempty := ⟨p₀, hp₀⟩
    have hmp : Optimization.metricProj (A : Set X) x =
        p₀ + A.direction.starProjection (x - p₀) := by
      symm
      rw [Optimization.eq_metricProj_iff hne A.isClosed_of_finiteDimensional A.convex]
      refine ⟨?_, fun y hy ↦ ?_⟩
      · simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction
          (A.direction.starProjection_apply_mem (x - p₀)) hp₀
      · have hyq : y - (p₀ + A.direction.starProjection (x - p₀)) ∈ A.direction := by
          have : y - (p₀ + A.direction.starProjection (x - p₀)) =
              (y - p₀) - A.direction.starProjection (x - p₀) := by abel
          rw [this]
          exact A.direction.sub_mem (AffineSubspace.vsub_mem_direction hy hp₀)
            (A.direction.starProjection_apply_mem (x - p₀))
        have hxq : x - (p₀ + A.direction.starProjection (x - p₀)) ∈ A.directionᗮ := by
          have : x - (p₀ + A.direction.starProjection (x - p₀)) =
              (x - p₀) - A.direction.starProjection (x - p₀) := by abel
          rw [this]
          exact A.direction.sub_starProjection_mem_orthogonal (x - p₀)
        rw [real_inner_comm, Submodule.inner_right_of_mem_orthogonal hyq hxq]
    rw [hmp]
    have hsub : x - (p₀ + A.direction.starProjection (x - p₀)) =
        A.directionᗮ.starProjection (x - p₀) := by
      have : x - (p₀ + A.direction.starProjection (x - p₀)) =
          (x - p₀) - A.direction.starProjection (x - p₀) := by abel
      rw [this]
      exact sub_eq_of_eq_add'
        (A.direction.starProjection_add_starProjection_orthogonal (x - p₀)).symm
    rw [hsub]
    calc ‖A.directionᗮ.starProjection (x - p₀)‖
        ≤ ‖A.directionᗮ.starProjection‖ * ‖x - p₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x - p₀‖ := by gcongr; exact Submodule.starProjection_norm_le _
      _ = ‖x - p₀‖ := one_mul _
      _ ≤ ‖x‖ + ‖p₀‖ := norm_sub_le x p₀
  have h1 : ‖relaxedProj (A : Set X) μ x - x‖ ≤ μ * (‖x‖ + ‖p₀‖) := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ0]
    exact mul_le_mul_of_nonneg_left hproj_le hμ0
  have h2 : ‖relaxedProj (A : Set X) μ x‖ ≤ ‖x‖ + 2 * (‖x‖ + ‖p₀‖) := by
    have htri : ‖relaxedProj (A : Set X) μ x‖ ≤ ‖x‖ + ‖relaxedProj (A : Set X) μ x - x‖ := by
      simpa [add_sub_cancel] using norm_add_le x (relaxedProj (A : Set X) μ x - x)
    have hμ2 : μ ≤ 2 := by linarith
    have hnn : 0 ≤ ‖x‖ + ‖p₀‖ := by positivity
    nlinarith
  exact ⟨h1, h2⟩

private theorem terminal_step_prefix_bounds
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [FiniteDimensional ℝ X] [DecidableEq (AffineSubspace ℝ X)]
    {𝒜 S₀ : Finset (AffineSubspace ℝ X)}
    {p : AffineSubspace ℝ X → X}
    (hp : ∀ A ∈ 𝒜, p A ∈ A) {M₀ : ℝ} (hM₀ : ∀ A ∈ 𝒜, ‖p A‖ ≤ M₀) (hM₀0 : 0 ≤ M₀)
    {lam δ C_drop K_orth : ℝ} (hlam0 : 0 ≤ lam) (hlam2 : lam < 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hCd1 : 1 ≤ C_drop) (hKo1 : 1 ≤ K_orth)
    {z_star : X} (hS₀_sub : S₀ ⊆ 𝒜) (hS₀ : ∀ B ∈ 𝒜, B ∈ S₀ ↔ z_star ∈ B.direction)
    (hS_orth : ∀ A ∈ 𝒜, z_star ∉ A.direction → δ ≤ ‖A.directionᗮ.starProjection z_star‖)
    {x : ℕ → X} {A : ℕ → AffineSubspace ℝ X} {μ : ℕ → ℝ} {a t : ℕ}
    (hat : a < t) (htraj : IsPerturbedAffineTraj 𝒜 lam x (fun _ ↦ 0) A μ a t)
    (hdrop_b : ∀ n ∈ Finset.Icc a (t - 1), ‖x n‖ ≤ C_drop * (‖x a‖ + 1))
    (horth_b : ∀ n ∈ Finset.Icc a (t - 1),
      ‖(⨅ B ∈ S₀, B.direction)ᗮ.starProjection (x n)‖ ≤
        K_orth * (‖(⨅ B ∈ S₀, B.direction)ᗮ.starProjection (x a)‖ + 1 +
          ∑ k ∈ Finset.Ico a n, if A k ∈ S₀ then (0 : ℝ) else μ k * (‖x k‖ + M₀)))
    (hW_pref : (∑ k ∈ Finset.Ico a (t - 1), if A k ∈ S₀ then (0 : ℝ) else μ k) <
      (2 - lam) * δ ^ 2 / (1024 * ((K_orth + 1) * (2 * C_drop + 1)) ^ 2))
    (hz_approx : ‖x a - ‖x a‖ • z_star‖ ≤
      ((2 - lam) * δ ^ 2 / (1024 * ((K_orth + 1) * (2 * C_drop + 1)) ^ 2)) * ‖x a‖)
    (hR_large : max 1 (max ((32 * ((K_orth + 1) * (M₀ + 1) + M₀)) / ((2 - lam) * δ))
      (((K_orth + 1) * (M₀ + 1) * 256 * ((K_orth + 1) * (2 * C_drop + 1))) /
        ((2 - lam) * δ ^ 2))) ≤ ‖x a‖) :
    (∀ k ∈ Finset.Icc a (t - 1),
      ‖(⨅ B ∈ S₀, B.direction)ᗮ.starProjection (x k)‖ ≤
        (((K_orth + 1) * (2 * C_drop + 1)) *
          ((2 - lam) * δ ^ 2 / (1024 * ((K_orth + 1) * (2 * C_drop + 1)) ^ 2))) * ‖x a‖ +
          (K_orth + 1) * (M₀ + 1)) ∧
    (∀ k ∈ Finset.Icc a (t - 1), A k ∉ S₀ →
      (δ / 2) * ‖x a‖ ≤
        ‖x k - Optimization.metricProj ((A k : AffineSubspace ℝ X) : Set X) (x k)‖) := by
  set c_lam : ℝ := 2 - lam
  set L_err : ℝ := (K_orth + 1) * (2 * C_drop + 1)
  set eps_star : ℝ := c_lam * δ ^ 2 / (1024 * L_err ^ 2)
  set E_const : ℝ := (K_orth + 1) * (M₀ + 1)
  set R : ℝ := ‖x a‖
  set W₀ : Submodule ℝ X := ⨅ B ∈ S₀, B.direction
  have hc_eq : c_lam = 2 - lam := rfl
  have hL_eq_def : L_err = (K_orth + 1) * (2 * C_drop + 1) := rfl
  have heps_eq : eps_star = c_lam * δ ^ 2 / (1024 * L_err ^ 2) := rfl
  have hE_eq_def : E_const = (K_orth + 1) * (M₀ + 1) := rfl
  have hR_eq : R = ‖x a‖ := rfl
  have hc_pos : 0 < c_lam := by dsimp only [c_lam]; linarith
  have hc_le2 : c_lam ≤ 2 := by dsimp only [c_lam]; linarith
  have hL_ge6 : 6 ≤ L_err := by dsimp only [L_err]; nlinarith
  have heps_pos : 0 < eps_star := by dsimp only [eps_star]; positivity
  have heps_le1 : eps_star ≤ 1 := by
    dsimp only [eps_star]
    rw [div_le_one (by positivity)]
    have h1 : c_lam * δ ^ 2 ≤ 2 := by nlinarith
    nlinarith
  have hR_ge1 : 1 ≤ R := le_trans (le_max_left _ _) hR_large
  have hR_pos : 0 < R := by linarith
  have hE_ge1 : 1 ≤ E_const := by dsimp only [E_const]; nlinarith
  have hL_eps_le : L_err * eps_star ≤ c_lam * δ / 32 := by
    have h1 : L_err * eps_star = c_lam * δ ^ 2 / (1024 * L_err) := by
      dsimp only [eps_star]; field_simp [show L_err ≠ 0 by linarith]
    rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hcd : 0 ≤ c_lam * δ := by positivity
    have h2 : δ * 32 ≤ 1024 * L_err := by nlinarith
    calc c_lam * δ ^ 2 * 32 = (c_lam * δ) * (δ * 32) := by ring
      _ ≤ (c_lam * δ) * (1024 * L_err) := mul_le_mul_of_nonneg_left h2 hcd
      _ = c_lam * δ * (1024 * L_err) := by ring
  have hEM_le : E_const + M₀ ≤ (c_lam * δ / 32) * R := by
    have h1 : (32 * (E_const + M₀)) / (c_lam * δ) ≤ R :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR_large
    have h2 := (div_le_iff₀ (by positivity : 0 < c_lam * δ)).mp h1
    linarith
  have hz_mem_W₀ : z_star ∈ W₀ := by
    rw [Submodule.mem_iInf]; intro B; rw [Submodule.mem_iInf]; intro hB
    exact (hS₀ B (hS₀_sub hB)).mp hB
  have hW₀_le : ∀ B ∈ S₀, W₀ ≤ B.direction := fun B hB ↦ biInf_le AffineSubspace.direction hB
  clear_value c_lam L_err eps_star E_const R W₀
  set m : ℕ := t - 1
  have ham : a ≤ m := by omega
  have hmt : m + 1 = t := by omega
  have hx_2C : ∀ k ∈ Finset.Icc a m, ‖x k‖ ≤ 2 * C_drop * R := fun k hk ↦ by
    have h1 := hdrop_b k hk
    nlinarith
  have hW₀_z : W₀.starProjection (R • z_star) = R • z_star :=
    W₀.starProjection_eq_self_iff.mpr (W₀.smul_mem R hz_mem_W₀)
  have hW₀orth_z : W₀ᗮ.starProjection (R • z_star) = 0 := by
    have hval := W₀.starProjection_orthogonal_val (R • z_star)
    rw [hW₀_z, sub_self] at hval
    exact hval
  have hp_norm : ∀ v : X, ‖W₀.starProjection v‖ ≤ ‖v‖ := fun v ↦
    le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_of_le_one_left (norm_nonneg _) (Submodule.starProjection_norm_le W₀))
  have hporth_norm : ∀ v : X, ‖W₀ᗮ.starProjection v‖ ≤ ‖v‖ := fun v ↦
    le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_of_le_one_left (norm_nonneg _) (Submodule.starProjection_norm_le W₀ᗮ))
  have hxa_orth : ‖W₀ᗮ.starProjection (x a)‖ ≤ eps_star * R := by
    have h1 : W₀ᗮ.starProjection (x a) = W₀ᗮ.starProjection (x a - R • z_star) := by
      rw [map_sub, hW₀orth_z, sub_zero]
    rw [h1]
    exact le_trans (hporth_norm _) hz_approx
  have hxa_W₀ : ‖W₀.starProjection (x a) - R • z_star‖ ≤ eps_star * R := by
    rw [← hW₀_z, ← map_sub]
    exact le_trans (hp_norm _) hz_approx
  have hE_pref_le : ∀ k ∈ Finset.Icc a m,
      (∑ j ∈ Finset.Ico a k, if A j ∈ S₀ then (0 : ℝ) else μ j * (‖x j‖ + M₀)) ≤
        eps_star * (2 * C_drop * R + M₀) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hsub_w : (∑ j ∈ Finset.Ico a k, if A j ∈ S₀ then (0 : ℝ) else μ j) ≤ eps_star := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hk.2)
        fun j hj _ ↦ ?_) (le_of_lt hW_pref)
      rcases (isPerturbedAffineTraj_iff.mp htraj) j
        (Finset.Ico_subset_Ico_right (by omega : m ≤ t) hj) with ⟨_, hμ0, _, _⟩
      split_ifs <;> linarith
    calc ∑ j ∈ Finset.Ico a k, (if A j ∈ S₀ then (0 : ℝ) else μ j * (‖x j‖ + M₀))
        ≤ ∑ j ∈ Finset.Ico a k,
            (if A j ∈ S₀ then (0 : ℝ) else μ j) * (2 * C_drop * R + M₀) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          by_cases hjS : A j ∈ S₀
          · simp [hjS]
          · simp only [hjS, ↓reduceIte]
            have hxj := hx_2C j (Finset.mem_Icc.mpr ⟨hj.1, le_trans (le_of_lt hj.2) hk.2⟩)
            have hμ0 := ((isPerturbedAffineTraj_iff.mp htraj) j
              (Finset.mem_Ico.mpr ⟨hj.1, lt_of_lt_of_le hj.2 (by omega)⟩)).2.1
            exact mul_le_mul_of_nonneg_left (by linarith) hμ0
      _ = (∑ j ∈ Finset.Ico a k, (if A j ∈ S₀ then (0 : ℝ) else μ j)) *
            (2 * C_drop * R + M₀) := by rw [← Finset.sum_mul]
      _ ≤ eps_star * (2 * C_drop * R + M₀) :=
          mul_le_mul_of_nonneg_right hsub_w (by positivity)
  have hk_orth : ∀ k ∈ Finset.Icc a m,
      ‖W₀ᗮ.starProjection (x k)‖ ≤ (L_err * eps_star) * R + E_const := by
    intro k hk
    have hb := horth_b k hk
    have hEp := hE_pref_le k hk
    have heps_M₀ : eps_star * M₀ ≤ M₀ := mul_le_of_le_one_left hM₀0 heps_le1
    have h1 : ‖W₀ᗮ.starProjection (x a)‖ + 1 + eps_star * (2 * C_drop * R + M₀) ≤
        (2 * C_drop + 1) * eps_star * R + (1 + M₀) := by
      have hexp : eps_star * (2 * C_drop * R + M₀) =
          2 * C_drop * eps_star * R + eps_star * M₀ := by ring
      linarith [hxa_orth]
    have hKo0 : 0 ≤ K_orth := by linarith
    have hL_eq : K_orth * ((2 * C_drop + 1) * eps_star * R) ≤ (L_err * eps_star) * R := by
      rw [hL_eq_def]
      have hsub : K_orth * (2 * C_drop + 1) ≤ (K_orth + 1) * (2 * C_drop + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc K_orth * ((2 * C_drop + 1) * eps_star * R)
          = (K_orth * (2 * C_drop + 1)) * (eps_star * R) := by ring
        _ ≤ ((K_orth + 1) * (2 * C_drop + 1)) * (eps_star * R) :=
            mul_le_mul_of_nonneg_right hsub (by positivity)
        _ = ((K_orth + 1) * (2 * C_drop + 1) * eps_star) * R := by ring
    have hE_eq : K_orth * (1 + M₀) ≤ E_const := by
      rw [hE_eq_def]
      calc K_orth * (1 + M₀) = K_orth * (M₀ + 1) := by ring
        _ ≤ (K_orth + 1) * (M₀ + 1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc ‖W₀ᗮ.starProjection (x k)‖
        ≤ K_orth * (‖W₀ᗮ.starProjection (x a)‖ + 1 +
            ∑ j ∈ Finset.Ico a k, if A j ∈ S₀ then (0 : ℝ) else μ j * (‖x j‖ + M₀)) := hb
      _ ≤ K_orth * ((2 * C_drop + 1) * eps_star * R + (1 + M₀)) :=
            mul_le_mul_of_nonneg_left (by linarith) hKo0
      _ = K_orth * ((2 * C_drop + 1) * eps_star * R) + K_orth * (1 + M₀) := mul_add _ _ _
      _ ≤ (L_err * eps_star) * R + E_const := add_le_add hL_eq hE_eq
  have hk_W₀_shift : ∀ k ∈ Finset.Icc a m,
      ‖W₀.starProjection (x k) - W₀.starProjection (x a)‖ ≤
        ∑ j ∈ Finset.Ico a k, if A j ∈ S₀ then (0 : ℝ) else μ j * (‖x j‖ + M₀) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    induction k, hk.1 using Nat.le_induction with
    | base => simp
    | succ j haj ih =>
      have hjm : j ≤ m := Nat.le_of_succ_le hk.2
      have hj_in : j ∈ Finset.Ico a t := Finset.mem_Ico.mpr ⟨haj, by omega⟩
      rcases (isPerturbedAffineTraj_iff.mp htraj) j hj_in with ⟨hAj, hμ0, hμlam, hstep⟩
      rw [Finset.sum_Ico_succ_top haj]
      by_cases hjS : A j ∈ S₀
      · have hfix : W₀.starProjection (x (j + 1)) = W₀.starProjection (x j) := by
          rw [hstep, add_zero,
            starProjection_relaxedProj_eq_of_le (hW₀_le (A j) hjS) ⟨p (A j), hp (A j) hAj⟩]
        rw [hfix, ite_eq_left_iff.mpr (fun h ↦ absurd hjS h), add_zero]
        exact ih ⟨haj, hjm⟩
      · have hnot : (if A j ∈ S₀ then (0 : ℝ) else μ j * (‖x j‖ + M₀)) =
            μ j * (‖x j‖ + M₀) := ite_eq_right_iff.mpr (fun h ↦ absurd h hjS)
        have hdiff := (step_norm_le_add_two_mul (x := x j) (hp (A j) hAj) hμ0 hμlam hlam2).1
        have hstep_norm : ‖W₀.starProjection (x (j + 1)) - W₀.starProjection (x j)‖ ≤
            μ j * (‖x j‖ + M₀) := by
          rw [hstep, add_zero, ← map_sub]
          have hp_le := hM₀ (A j) hAj
          exact le_trans (hp_norm _)
            (le_trans hdiff (mul_le_mul_of_nonneg_left (by linarith) hμ0))
        have htri : ‖W₀.starProjection (x (j + 1)) - W₀.starProjection (x a)‖ ≤
            ‖W₀.starProjection (x j) - W₀.starProjection (x a)‖ +
              ‖W₀.starProjection (x (j + 1)) - W₀.starProjection (x j)‖ := by
          have hsp : W₀.starProjection (x (j + 1)) - W₀.starProjection (x a) =
              (W₀.starProjection (x j) - W₀.starProjection (x a)) +
                (W₀.starProjection (x (j + 1)) - W₀.starProjection (x j)) := by abel
          rw [hsp]; exact norm_add_le _ _
        rw [hnot]
        exact le_trans htri (add_le_add (ih ⟨haj, hjm⟩) hstep_norm)
  have hk_approx : ∀ k ∈ Finset.Icc a m, ‖x k - R • z_star‖ ≤ (δ / 4) * R := by
    intro k hk
    have h1 : x k - R • z_star =
        (W₀.starProjection (x k) - R • z_star) + W₀ᗮ.starProjection (x k) := by
      have hdecomp := W₀.starProjection_add_starProjection_orthogonal (x k)
      calc x k - R • z_star
          = (W₀.starProjection (x k) + W₀ᗮ.starProjection (x k)) - R • z_star := by
            rw [hdecomp]
        _ = (W₀.starProjection (x k) - R • z_star) + W₀ᗮ.starProjection (x k) := by abel
    have h2 : ‖W₀.starProjection (x k) - R • z_star‖ ≤
        ‖W₀.starProjection (x k) - W₀.starProjection (x a)‖ +
          ‖W₀.starProjection (x a) - R • z_star‖ := by
      have hsp : W₀.starProjection (x k) - R • z_star =
          (W₀.starProjection (x k) - W₀.starProjection (x a)) +
            (W₀.starProjection (x a) - R • z_star) := by abel
      rw [hsp]; exact norm_add_le _ _
    have h3 : ‖W₀.starProjection (x k) - W₀.starProjection (x a)‖ ≤
        eps_star * (2 * C_drop * R + M₀) :=
      le_trans (hk_W₀_shift k hk) (hE_pref_le k hk)
    have h4 : ‖W₀ᗮ.starProjection (x k)‖ ≤ (L_err * eps_star) * R + E_const := hk_orth k hk
    have htri := norm_add_le (W₀.starProjection (x k) - R • z_star) (W₀ᗮ.starProjection (x k))
    rw [h1]
    have hcd : c_lam * δ ≤ 2 * δ := mul_le_mul_of_nonneg_right hc_le2 hδ0.le
    have hL1 : 2 * (L_err * eps_star) ≤ c_lam * δ / 16 := by linarith
    have hL2 : c_lam * δ / 16 ≤ δ / 8 := by linarith
    have hL3 : (2 * (L_err * eps_star)) * R ≤ (δ / 8) * R :=
      mul_le_mul_of_nonneg_right (le_trans hL1 hL2) (le_of_lt hR_pos)
    have hE1 : E_const ≤ (c_lam * δ / 32) * R := by linarith
    have hE2 : (c_lam * δ / 32) * R ≤ (δ / 16) * R :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hR_pos)
    have hM1 : M₀ * eps_star ≤ E_const := by
      have hMle : M₀ * eps_star ≤ M₀ := mul_le_of_le_one_right hM₀0 heps_le1
      have hME : M₀ ≤ E_const := by
        rw [hE_eq_def]
        calc M₀ ≤ 1 * (M₀ + 1) := by linarith
          _ ≤ (K_orth + 1) * (M₀ + 1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hL4 : (2 * C_drop + 1) * eps_star ≤ L_err * eps_star := by
      rw [hL_eq_def]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (by linarith)) (le_of_lt heps_pos)
    have hL4R : ((2 * C_drop + 1) * eps_star) * R ≤ (L_err * eps_star) * R :=
      mul_le_mul_of_nonneg_right hL4 (le_of_lt hR_pos)
    have hexp : eps_star * (2 * C_drop * R + M₀) + eps_star * R =
        ((2 * C_drop + 1) * eps_star) * R + M₀ * eps_star := by ring
    linarith
  have hd_lower : ∀ k ∈ Finset.Icc a m, A k ∉ S₀ →
      (δ / 2) * R ≤ ‖x k - Optimization.metricProj ((A k : AffineSubspace ℝ X) : Set X) (x k)‖ := by
    intro k hk hkS
    rw [Finset.mem_Icc] at hk
    have hAk := ((isPerturbedAffineTraj_iff.mp htraj) k (Finset.mem_Ico.mpr ⟨hk.1, by omega⟩)).1
    have hzA : z_star ∉ (A k).direction := fun h ↦ hkS ((hS₀ (A k) hAk).mpr h)
    have hsub_proj : x k - Optimization.metricProj ((A k : AffineSubspace ℝ X) : Set X) (x k) =
        (A k).directionᗮ.starProjection (x k - p (A k)) := by
      have hpk := hp (A k) hAk
      have hne : ((A k : AffineSubspace ℝ X) : Set X).Nonempty := ⟨p (A k), hpk⟩
      have hmp : Optimization.metricProj ((A k : AffineSubspace ℝ X) : Set X) (x k) =
          p (A k) + (A k).direction.starProjection (x k - p (A k)) := by
        symm
        rw [Optimization.eq_metricProj_iff hne (A k).isClosed_of_finiteDimensional (A k).convex]
        refine ⟨?_, fun y hy ↦ ?_⟩
        · simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction
            ((A k).direction.starProjection_apply_mem (x k - p (A k))) hpk
        · have hyq : y - (p (A k) + (A k).direction.starProjection (x k - p (A k))) ∈
              (A k).direction := by
            have : y - (p (A k) + (A k).direction.starProjection (x k - p (A k))) =
                (y - p (A k)) - (A k).direction.starProjection (x k - p (A k)) := by abel
            rw [this]
            exact (A k).direction.sub_mem (AffineSubspace.vsub_mem_direction hy hpk)
              ((A k).direction.starProjection_apply_mem (x k - p (A k)))
          have hxq : x k - (p (A k) + (A k).direction.starProjection (x k - p (A k))) ∈
              (A k).directionᗮ := by
            have : x k - (p (A k) + (A k).direction.starProjection (x k - p (A k))) =
                (x k - p (A k)) - (A k).direction.starProjection (x k - p (A k)) := by abel
            rw [this]
            exact (A k).direction.sub_starProjection_mem_orthogonal (x k - p (A k))
          rw [real_inner_comm, Submodule.inner_right_of_mem_orthogonal hyq hxq]
      rw [hmp]
      have hsp : x k - (p (A k) + (A k).direction.starProjection (x k - p (A k))) =
          (x k - p (A k)) - (A k).direction.starProjection (x k - p (A k)) := by abel
      rw [hsp]
      exact sub_eq_of_eq_add'
        ((A k).direction.starProjection_add_starProjection_orthogonal (x k - p (A k))).symm
    rw [hsub_proj]
    have hsplit : (A k).directionᗮ.starProjection (R • z_star) =
        (A k).directionᗮ.starProjection (x k - p (A k)) +
          (A k).directionᗮ.starProjection (R • z_star - x k) +
          (A k).directionᗮ.starProjection (p (A k)) := by
      rw [← map_add, ← map_add]; congr 1; abel
    have hA_norm : ∀ v : X, ‖(A k).directionᗮ.starProjection v‖ ≤ ‖v‖ := fun v ↦
      le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_of_le_one_left (norm_nonneg _) (Submodule.starProjection_norm_le _))
    have htri1 := norm_add_le
      ((A k).directionᗮ.starProjection (x k - p (A k)) +
        (A k).directionᗮ.starProjection (R • z_star - x k))
      ((A k).directionᗮ.starProjection (p (A k)))
    have htri2 := norm_add_le
      ((A k).directionᗮ.starProjection (x k - p (A k)))
      ((A k).directionᗮ.starProjection (R • z_star - x k))
    rw [← hsplit] at htri1
    have hz_proj : δ * R ≤ ‖(A k).directionᗮ.starProjection (R • z_star)‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hR_pos), mul_comm δ R]
      exact mul_le_mul_of_nonneg_left (hS_orth (A k) hAk hzA) (le_of_lt hR_pos)
    have hdiff_xk : ‖(A k).directionᗮ.starProjection (R • z_star - x k)‖ ≤ (δ / 4) * R := by
      calc _ ≤ ‖R • z_star - x k‖ := hA_norm _
        _ = ‖x k - R • z_star‖ := norm_sub_rev _ _
        _ ≤ (δ / 4) * R := hk_approx k (Finset.mem_Icc.mpr hk)
    have hcd : c_lam * δ ≤ 2 * δ := mul_le_mul_of_nonneg_right hc_le2 hδ0.le
    have hp_k : ‖(A k).directionᗮ.starProjection (p (A k))‖ ≤ (δ / 16) * R := by
      calc _ ≤ ‖p (A k)‖ := hA_norm _
        _ ≤ M₀ := hM₀ (A k) hAk
        _ ≤ (c_lam * δ / 32) * R := by linarith
        _ ≤ (δ / 16) * R := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hR_pos)
    have hs1 : (δ / 4) * R = (1 / 4) * (δ * R) := by ring
    have hs2 : (δ / 16) * R = (1 / 16) * (δ * R) := by ring
    have hs3 : (δ / 2) * R = (1 / 2) * (δ * R) := by ring
    rw [hs1] at hdiff_xk
    rw [hs2] at hp_k
    rw [hs3]
    have hcoeff_sum : (1 / 2 : ℝ) * (δ * R) + (1 / 4 : ℝ) * (δ * R) + (1 / 16 : ℝ) * (δ * R) ≤
        δ * R := by
      have hnn : 0 ≤ δ * R := mul_nonneg hδ0.le hR_pos.le
      calc (1 / 2 : ℝ) * (δ * R) + (1 / 4 : ℝ) * (δ * R) + (1 / 16 : ℝ) * (δ * R)
          = (13 / 16 : ℝ) * (δ * R) := by ring
        _ ≤ 1 * (δ * R) := mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = δ * R := one_mul _
    linarith
  exact ⟨hk_orth, hd_lower⟩

theorem terminal_step_contract_of_approx
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [FiniteDimensional ℝ X] [DecidableEq (AffineSubspace ℝ X)]
    {𝒜 S₀ : Finset (AffineSubspace ℝ X)}
    {p : AffineSubspace ℝ X → X}
    (hp : ∀ A ∈ 𝒜, p A ∈ A) {M₀ : ℝ} (hM₀ : ∀ A ∈ 𝒜, ‖p A‖ ≤ M₀) (hM₀0 : 0 ≤ M₀)
    {lam δ C_drop K_orth : ℝ} (hlam0 : 0 ≤ lam) (hlam2 : lam < 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hCd1 : 1 ≤ C_drop) (hKo1 : 1 ≤ K_orth)
    {z_star : X} (hS₀_sub : S₀ ⊆ 𝒜) (hS₀ : ∀ B ∈ 𝒜, B ∈ S₀ ↔ z_star ∈ B.direction)
    (hS_orth : ∀ A ∈ 𝒜, z_star ∉ A.direction → δ ≤ ‖A.directionᗮ.starProjection z_star‖)
    {x : ℕ → X} {A : ℕ → AffineSubspace ℝ X} {μ : ℕ → ℝ} {a t : ℕ}
    (hat : a < t) (htraj : IsPerturbedAffineTraj 𝒜 lam x (fun _ ↦ 0) A μ a t)
    (hdrop_b : ∀ n ∈ Finset.Icc a (t - 1), ‖x n‖ ≤ C_drop * (‖x a‖ + 1))
    (horth_b : ∀ n ∈ Finset.Icc a (t - 1),
      ‖(⨅ B ∈ S₀, B.direction)ᗮ.starProjection (x n)‖ ≤
        K_orth * (‖(⨅ B ∈ S₀, B.direction)ᗮ.starProjection (x a)‖ + 1 +
          ∑ k ∈ Finset.Ico a n, if A k ∈ S₀ then (0 : ℝ) else μ k * (‖x k‖ + M₀)))
    (hW_pref : (∑ k ∈ Finset.Ico a (t - 1), if A k ∈ S₀ then (0 : ℝ) else μ k) <
      (2 - lam) * δ ^ 2 / (1024 * ((K_orth + 1) * (2 * C_drop + 1)) ^ 2))
    (hW_tot : (2 - lam) * δ ^ 2 / (1024 * ((K_orth + 1) * (2 * C_drop + 1)) ^ 2) ≤
      ∑ k ∈ Finset.Ico a t, if A k ∈ S₀ then (0 : ℝ) else μ k)
    (hz_approx : ‖x a - ‖x a‖ • z_star‖ ≤
      ((2 - lam) * δ ^ 2 / (1024 * ((K_orth + 1) * (2 * C_drop + 1)) ^ 2)) * ‖x a‖)
    (hR_large : max 1 (max ((32 * ((K_orth + 1) * (M₀ + 1) + M₀)) / ((2 - lam) * δ))
      (((K_orth + 1) * (M₀ + 1) * 256 * ((K_orth + 1) * (2 * C_drop + 1))) /
        ((2 - lam) * δ ^ 2))) ≤ ‖x a‖) :
    ‖x t‖ ≤ (1 - min (1 / 2) (((2 - lam) * δ ^ 2 / 16) *
      ((2 - lam) * δ ^ 2 / (1024 * ((K_orth + 1) * (2 * C_drop + 1)) ^ 2)))) * ‖x a‖ := by
  obtain ⟨hk_orth_raw, hd_lower_raw⟩ :=
    terminal_step_prefix_bounds hp hM₀ hM₀0 hlam0 hlam2 hδ0 hδ1 hCd1 hKo1
      hS₀_sub hS₀ hS_orth hat htraj hdrop_b horth_b hW_pref hz_approx hR_large
  set c_lam : ℝ := 2 - lam
  set L_err : ℝ := (K_orth + 1) * (2 * C_drop + 1)
  set eps_star : ℝ := c_lam * δ ^ 2 / (1024 * L_err ^ 2)
  set E_const : ℝ := (K_orth + 1) * (M₀ + 1)
  set R : ℝ := ‖x a‖
  set W₀ : Submodule ℝ X := ⨅ B ∈ S₀, B.direction
  have hc_eq : c_lam = 2 - lam := rfl
  have hL_eq_def : L_err = (K_orth + 1) * (2 * C_drop + 1) := rfl
  have heps_eq : eps_star = c_lam * δ ^ 2 / (1024 * L_err ^ 2) := rfl
  have hE_eq_def : E_const = (K_orth + 1) * (M₀ + 1) := rfl
  have hR_eq : R = ‖x a‖ := rfl
  have hc_pos : 0 < c_lam := by dsimp only [c_lam]; linarith
  have hL_ge6 : 6 ≤ L_err := by dsimp only [L_err]; nlinarith
  have heps_pos : 0 < eps_star := by dsimp only [eps_star]; positivity
  have hR_ge1 : 1 ≤ R := le_trans (le_max_left _ _) hR_large
  have hR_pos : 0 < R := by linarith
  have hE_ge1 : 1 ≤ E_const := by dsimp only [E_const]; nlinarith
  have hL_eps_sq : (L_err * eps_star) ^ 2 ≤ (c_lam * δ ^ 2 / 1024) * eps_star := by
    have h1 : (L_err * eps_star) ^ 2 = (L_err ^ 2 * eps_star) * eps_star := by ring
    have h2 : L_err ^ 2 * eps_star = c_lam * δ ^ 2 / 1024 := by
      dsimp only [eps_star]; field_simp [show L_err ≠ 0 by linarith]
    rw [h1, h2]
  have hEM_le : E_const + M₀ ≤ (c_lam * δ / 32) * R := by
    have h1 : (32 * (E_const + M₀)) / (c_lam * δ) ≤ R :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR_large
    have h2 := (div_le_iff₀ (by positivity : 0 < c_lam * δ)).mp h1
    linarith
  have hE_le_eps : E_const ≤ 4 * (L_err * eps_star) * R := by
    have h1 : (E_const * 256 * L_err) / (c_lam * δ ^ 2) ≤ R :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR_large
    have h2 : E_const * 256 * L_err ≤ (c_lam * δ ^ 2) * R := by
      linarith [(div_le_iff₀ (by positivity : 0 < c_lam * δ ^ 2)).mp h1]
    have h3 : 4 * (L_err * eps_star) * R = (c_lam * δ ^ 2 * R) / (256 * L_err) := by
      dsimp only [eps_star]; field_simp [show L_err ≠ 0 by linarith]; ring
    rw [h3, le_div_iff₀ (by positivity)]
    linarith
  have hW₀_le : ∀ B ∈ S₀, W₀ ≤ B.direction := fun B hB ↦ biInf_le AffineSubspace.direction hB
  have hk_orth : ∀ k ∈ Finset.Icc a (t - 1),
      ‖W₀ᗮ.starProjection (x k)‖ ≤ (L_err * eps_star) * R + E_const := hk_orth_raw
  have hd_lower : ∀ k ∈ Finset.Icc a (t - 1), A k ∉ S₀ →
      (δ / 2) * R ≤ ‖x k - Optimization.metricProj ((A k : AffineSubspace ℝ X) : Set X) (x k)‖ :=
    hd_lower_raw
  clear_value c_lam L_err eps_star E_const R W₀
  set m : ℕ := t - 1
  have ham : a ≤ m := by omega
  have hmt : m + 1 = t := by omega
  have hp_norm : ∀ v : X, ‖W₀.starProjection v‖ ≤ ‖v‖ := fun v ↦
    le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_of_le_one_left (norm_nonneg _) (Submodule.starProjection_norm_le W₀))
  have hW₀_pref_sq : ‖W₀.starProjection (x m)‖ ^ 2 ≤
      ‖W₀.starProjection (x a)‖ ^ 2 -
        (∑ k ∈ Finset.Ico a m, if A k ∈ S₀ then (0 : ℝ) else μ k) *
          (3 * c_lam * δ ^ 2 / 16) * R ^ 2 := by
    have hind : ∀ n, a ≤ n → n ≤ m →
        ‖W₀.starProjection (x n)‖ ^ 2 ≤
          ‖W₀.starProjection (x a)‖ ^ 2 -
            (∑ k ∈ Finset.Ico a n, if A k ∈ S₀ then (0 : ℝ) else μ k) *
              (3 * c_lam * δ ^ 2 / 16) * R ^ 2 := by
      intro n han
      induction n, han using Nat.le_induction with
      | base => intro _; simp
      | succ k hak ih =>
        intro hk1
        have hkm : k ≤ m := Nat.le_of_succ_le hk1
        have hk_in : k ∈ Finset.Ico a t := Finset.mem_Ico.mpr ⟨hak, by omega⟩
        rcases (isPerturbedAffineTraj_iff.mp htraj) k hk_in with ⟨hAk, hμ0, hμlam, hstep⟩
        rw [Finset.sum_Ico_succ_top hak]
        by_cases hkS : A k ∈ S₀
        · have hfix : W₀.starProjection (x (k + 1)) = W₀.starProjection (x k) := by
            rw [hstep, add_zero,
              starProjection_relaxedProj_eq_of_le (hW₀_le (A k) hkS) ⟨p (A k), hp (A k) hAk⟩]
          rw [hfix, ite_eq_left_iff.mpr (fun h ↦ absurd hkS h), add_zero]
          exact ih hkm
        · have hnot : (if A k ∈ S₀ then (0 : ℝ) else μ k) = μ k :=
            ite_eq_right_iff.mpr (fun h ↦ absurd h hkS)
          rw [hnot]
          set uk := W₀.starProjection (x k)
          set vk := x k - Optimization.metricProj ((A k : AffineSubspace ℝ X) : Set X) (x k)
          set dk := ‖vk‖
          have hstep_u : W₀.starProjection (x (k + 1)) = uk - μ k • W₀.starProjection vk := by
            have hsp : x (k + 1) = x k - μ k • vk := by
              rw [hstep, add_zero, relaxedProj_apply]; dsimp only [vk]; module
            rw [hsp, map_sub, map_smul]
          have hinner_uv : ⟪uk, W₀.starProjection vk⟫ =
              dk ^ 2 + ⟪p (A k) - W₀ᗮ.starProjection (x k), vk⟫ := by
            have h1 : ⟪uk, W₀.starProjection vk⟫ = ⟪uk, vk⟫ := by
              have horth := W₀.sub_starProjection_mem_orthogonal vk
              have h0 : ⟪uk, vk - W₀.starProjection vk⟫ = 0 :=
                Submodule.inner_right_of_mem_orthogonal (W₀.starProjection_apply_mem (x k)) horth
              rw [inner_sub_right, sub_eq_zero] at h0
              exact h0.symm
            have h2 : uk = (x k - p (A k)) + (p (A k) - W₀ᗮ.starProjection (x k)) := by
              have hdecomp := W₀.starProjection_add_starProjection_orthogonal (x k)
              dsimp only [uk]
              calc W₀.starProjection (x k)
                  = (W₀.starProjection (x k) + W₀ᗮ.starProjection (x k)) -
                      W₀ᗮ.starProjection (x k) := by abel
                _ = x k - W₀ᗮ.starProjection (x k) := by rw [hdecomp]
                _ = (x k - p (A k)) + (p (A k) - W₀ᗮ.starProjection (x k)) := by abel
            have h3 : ⟪x k - p (A k), vk⟫ = dk ^ 2 := by
              have hne : ((A k : AffineSubspace ℝ X) : Set X).Nonempty := ⟨p (A k), hp (A k) hAk⟩
              have hmp : Optimization.metricProj ((A k : AffineSubspace ℝ X) : Set X) (x k) =
                  p (A k) + (A k).direction.starProjection (x k - p (A k)) := by
                symm
                rw [Optimization.eq_metricProj_iff hne (A k).isClosed_of_finiteDimensional
                  (A k).convex]
                refine ⟨?_, fun y hy ↦ ?_⟩
                · simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction
                    ((A k).direction.starProjection_apply_mem (x k - p (A k))) (hp (A k) hAk)
                · have hyq : y - (p (A k) + (A k).direction.starProjection (x k - p (A k))) ∈
                      (A k).direction := by
                    have : y - (p (A k) + (A k).direction.starProjection (x k - p (A k))) =
                        (y - p (A k)) - (A k).direction.starProjection (x k - p (A k)) := by abel
                    rw [this]
                    exact (A k).direction.sub_mem
                      (AffineSubspace.vsub_mem_direction hy (hp (A k) hAk))
                      ((A k).direction.starProjection_apply_mem (x k - p (A k)))
                  have hxq : x k - (p (A k) + (A k).direction.starProjection (x k - p (A k))) ∈
                      (A k).directionᗮ := by
                    have : x k - (p (A k) + (A k).direction.starProjection (x k - p (A k))) =
                        (x k - p (A k)) - (A k).direction.starProjection (x k - p (A k)) := by abel
                    rw [this]
                    exact (A k).direction.sub_starProjection_mem_orthogonal (x k - p (A k))
                  rw [real_inner_comm, Submodule.inner_right_of_mem_orthogonal hyq hxq]
              have hvk_dir : x k - p (A k) =
                  (A k).direction.starProjection (x k - p (A k)) + vk := by
                dsimp only [vk]; rw [hmp]; abel
              have hvk_orth : vk ∈ (A k).directionᗮ := by
                have hsp : vk = (x k - p (A k)) -
                    (A k).direction.starProjection (x k - p (A k)) := by
                  dsimp only [vk]; rw [hmp]; abel
                rw [hsp]; exact (A k).direction.sub_starProjection_mem_orthogonal (x k - p (A k))
              calc ⟪x k - p (A k), vk⟫
                  = ⟪(A k).direction.starProjection (x k - p (A k)) + vk, vk⟫ := by
                    rw [← hvk_dir]
                _ = ⟪(A k).direction.starProjection (x k - p (A k)), vk⟫ + ⟪vk, vk⟫ :=
                    inner_add_left _ _ _
                _ = 0 + dk ^ 2 := by
                    rw [Submodule.inner_right_of_mem_orthogonal
                      ((A k).direction.starProjection_apply_mem _) hvk_orth,
                      real_inner_self_eq_norm_sq]
                _ = dk ^ 2 := zero_add _
            rw [h1, h2, inner_add_left, h3]
          have hcross : -(M₀ + ‖W₀ᗮ.starProjection (x k)‖) * dk ≤
              ⟪p (A k) - W₀ᗮ.starProjection (x k), vk⟫ := by
            have h1 : |⟪p (A k) - W₀ᗮ.starProjection (x k), vk⟫| ≤
                (M₀ + ‖W₀ᗮ.starProjection (x k)‖) * dk := by
              calc |⟪p (A k) - W₀ᗮ.starProjection (x k), vk⟫|
                  ≤ ‖p (A k) - W₀ᗮ.starProjection (x k)‖ * dk := abs_real_inner_le_norm _ _
                _ ≤ (‖p (A k)‖ + ‖W₀ᗮ.starProjection (x k)‖) * dk :=
                    mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
                _ ≤ (M₀ + ‖W₀ᗮ.starProjection (x k)‖) * dk :=
                    mul_le_mul_of_nonneg_right (add_le_add_left (hM₀ (A k) hAk) _) (norm_nonneg _)
            linarith [(abs_le.mp h1).1]
          have hdk_lo : (δ / 2) * R ≤ dk := hd_lower k (Finset.mem_Icc.mpr ⟨hak, hkm⟩) hkS
          have hcoeff_le : M₀ + ‖W₀ᗮ.starProjection (x k)‖ ≤ (c_lam / 8) * dk := by
            have hko := hk_orth k (Finset.mem_Icc.mpr ⟨hak, hkm⟩)
            have hL_eps : L_err * eps_star ≤ c_lam * δ / 32 := by
              have h1 : L_err * eps_star = c_lam * δ ^ 2 / (1024 * L_err) := by
                rw [heps_eq]; field_simp [show L_err ≠ 0 by linarith]
              rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
              have hcd : 0 ≤ c_lam * δ := by positivity
              have h2 : δ * 32 ≤ 1024 * L_err := by nlinarith
              calc c_lam * δ ^ 2 * 32 = (c_lam * δ) * (δ * 32) := by ring
                _ ≤ (c_lam * δ) * (1024 * L_err) := mul_le_mul_of_nonneg_left h2 hcd
                _ = c_lam * δ * (1024 * L_err) := by ring
            have hLR : (L_err * eps_star) * R ≤ (c_lam * δ / 32) * R :=
              mul_le_mul_of_nonneg_right hL_eps (le_of_lt hR_pos)
            have h1 : M₀ + ‖W₀ᗮ.starProjection (x k)‖ ≤ (c_lam * δ / 16) * R := by linarith
            have h2 : (c_lam * δ / 16) * R = (c_lam / 8) * ((δ / 2) * R) := by ring
            calc M₀ + ‖W₀ᗮ.starProjection (x k)‖
                ≤ (c_lam / 8) * ((δ / 2) * R) := by linarith
              _ ≤ (c_lam / 8) * dk := mul_le_mul_of_nonneg_left hdk_lo (by positivity)
          have hWvk : ‖W₀.starProjection vk‖ ^ 2 ≤ dk ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hp_norm vk) 2
          have hstep_sq : ‖W₀.starProjection (x (k + 1))‖ ^ 2 ≤
              ‖uk‖ ^ 2 - μ k * (3 * c_lam * δ ^ 2 / 16) * R ^ 2 := by
            rw [hstep_u, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hμ0,
              mul_pow, hinner_uv]
            have h1 : μ k ^ 2 * ‖W₀.starProjection vk‖ ^ 2 ≤ μ k ^ 2 * dk ^ 2 :=
              mul_le_mul_of_nonneg_left hWvk (sq_nonneg _)
            have h2 : μ k * c_lam * dk ^ 2 ≤ μ k * (2 - μ k) * dk ^ 2 := by
              have hcl : c_lam ≤ 2 - μ k := by linarith [hc_eq]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcl hμ0) (sq_nonneg dk)
            have h3 : 2 * μ k * ((M₀ + ‖W₀ᗮ.starProjection (x k)‖) * dk) ≤
                μ k * (c_lam / 4) * dk ^ 2 := by
              have hc1 : (M₀ + ‖W₀ᗮ.starProjection (x k)‖) * dk ≤ ((c_lam / 8) * dk) * dk :=
                mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg vk)
              calc 2 * μ k * ((M₀ + ‖W₀ᗮ.starProjection (x k)‖) * dk)
                  ≤ (2 * μ k) * (((c_lam / 8) * dk) * dk) :=
                    mul_le_mul_of_nonneg_left hc1 (by positivity)
                _ = μ k * (c_lam / 4) * dk ^ 2 := by ring
            have h4 : μ k * (3 * c_lam * δ ^ 2 / 16) * R ^ 2 ≤
                μ k * (3 * c_lam / 4) * dk ^ 2 := by
              have hdk_sq : ((δ / 2) * R) ^ 2 ≤ dk ^ 2 :=
                pow_le_pow_left₀ (by positivity) hdk_lo 2
              calc μ k * (3 * c_lam * δ ^ 2 / 16) * R ^ 2
                  = (μ k * (3 * c_lam / 4)) * (((δ / 2) * R) ^ 2) := by ring
                _ ≤ (μ k * (3 * c_lam / 4)) * dk ^ 2 :=
                    mul_le_mul_of_nonneg_left hdk_sq (by positivity)
            have hcross_mul : -(2 * μ k * ((M₀ + ‖W₀ᗮ.starProjection (x k)‖) * dk)) ≤
                2 * μ k * ⟪p (A k) - W₀ᗮ.starProjection (x k), vk⟫ := by
              have h2u : -(2 * μ k * ((M₀ + ‖W₀ᗮ.starProjection (x k)‖) * dk)) =
                  (2 * μ k) * (-(M₀ + ‖W₀ᗮ.starProjection (x k)‖) * dk) := by ring
              rw [h2u]
              exact mul_le_mul_of_nonneg_left hcross (by positivity)
            calc ‖uk‖ ^ 2 -
                  2 * (μ k * (dk ^ 2 + ⟪p (A k) - W₀ᗮ.starProjection (x k), vk⟫)) +
                  μ k ^ 2 * ‖W₀.starProjection vk‖ ^ 2
                = ‖uk‖ ^ 2 - 2 * μ k * dk ^ 2 -
                    2 * μ k * ⟪p (A k) - W₀ᗮ.starProjection (x k), vk⟫ +
                    μ k ^ 2 * ‖W₀.starProjection vk‖ ^ 2 := by ring
              _ ≤ ‖uk‖ ^ 2 - 2 * μ k * dk ^ 2 +
                    2 * μ k * ((M₀ + ‖W₀ᗮ.starProjection (x k)‖) * dk) + μ k ^ 2 * dk ^ 2 := by
                  linarith [h1, hcross_mul]
              _ = ‖uk‖ ^ 2 - μ k * (2 - μ k) * dk ^ 2 +
                    2 * μ k * ((M₀ + ‖W₀ᗮ.starProjection (x k)‖) * dk) := by ring
              _ ≤ ‖uk‖ ^ 2 - μ k * c_lam * dk ^ 2 + μ k * (c_lam / 4) * dk ^ 2 := by
                  linarith [h2, h3]
              _ = ‖uk‖ ^ 2 - μ k * (3 * c_lam / 4) * dk ^ 2 := by ring
              _ ≤ ‖uk‖ ^ 2 - μ k * (3 * c_lam * δ ^ 2 / 16) * R ^ 2 := by
                  linarith [h4]
          have hih := ih hkm
          linarith
    exact hind m ham le_rfl
  rcases (isPerturbedAffineTraj_iff.mp htraj) m (Finset.mem_Ico.mpr ⟨ham, by omega⟩) with
    ⟨hAm, hμm0, hμmlam, hstep_m⟩
  have hmS : A m ∉ S₀ := by
    intro hm_in
    have hlast_zero : (if A m ∈ S₀ then (0 : ℝ) else μ m) = 0 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hm_in h
    have hsplit_sum := Finset.sum_Ico_consecutive
      (fun k ↦ if A k ∈ S₀ then (0 : ℝ) else μ k) ham (by omega : m ≤ m + 1)
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton, hlast_zero, add_zero, hmt] at hsplit_sum
    linarith [hW_pref, hW_tot]
  have hlast_val : (if A m ∈ S₀ then (0 : ℝ) else μ m) = μ m :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hmS
  have hW_sum_split : (∑ k ∈ Finset.Ico a m, if A k ∈ S₀ then (0 : ℝ) else μ k) + μ m =
      ∑ k ∈ Finset.Ico a t, if A k ∈ S₀ then (0 : ℝ) else μ k := by
    have hsp := Finset.sum_Ico_consecutive
      (fun k ↦ if A k ∈ S₀ then (0 : ℝ) else μ k) ham (by omega : m ≤ m + 1)
    rwa [Nat.Ico_succ_singleton, Finset.sum_singleton, hlast_val, hmt] at hsp
  have hxm_quad : ‖x t‖ ^ 2 ≤
      ‖x m‖ ^ 2 - μ m * (3 * c_lam * δ ^ 2 / 16) * R ^ 2 := by
    set dm := ‖x m - Optimization.metricProj ((A m : AffineSubspace ℝ X) : Set X) (x m)‖
    have hdm0 : 0 ≤ dm := norm_nonneg _
    have hne : ((A m : AffineSubspace ℝ X) : Set X).Nonempty := ⟨p (A m), hp (A m) hAm⟩
    have hdist := norm_sub_relaxedProj_sq_le_of_mem hne (A m).isClosed_of_finiteDimensional
      (A m).convex (hp (A m) hAm) hμm0 (x m)
    set y := relaxedProj ((A m : AffineSubspace ℝ X) : Set X) (μ m) (x m)
    have hydiff : y - x m =
        -(μ m • (x m - Optimization.metricProj ((A m : AffineSubspace ℝ X) : Set X) (x m))) := by
      simp only [y, relaxedProj_apply]; module
    have hnorm_y : ‖y‖ ^ 2 = ‖y - p (A m)‖ ^ 2 + 2 * ⟪y - p (A m), p (A m)⟫ + ‖p (A m)‖ ^ 2 := by
      have : y = (y - p (A m)) + p (A m) := by abel
      calc ‖y‖ ^ 2 = ‖(y - p (A m)) + p (A m)‖ ^ 2 := by rw [← this]
        _ = ‖y - p (A m)‖ ^ 2 + 2 * ⟪y - p (A m), p (A m)⟫ + ‖p (A m)‖ ^ 2 := norm_add_sq_real _ _
    have hnorm_x :
        ‖x m‖ ^ 2 = ‖x m - p (A m)‖ ^ 2 + 2 * ⟪x m - p (A m), p (A m)⟫ + ‖p (A m)‖ ^ 2 := by
      have : x m = (x m - p (A m)) + p (A m) := by abel
      calc ‖x m‖ ^ 2 = ‖(x m - p (A m)) + p (A m)‖ ^ 2 := by rw [← this]
        _ = ‖x m - p (A m)‖ ^ 2 + 2 * ⟪x m - p (A m), p (A m)⟫ + ‖p (A m)‖ ^ 2 :=
            norm_add_sq_real _ _
    have hinner_diff : ⟪y - p (A m), p (A m)⟫ - ⟪x m - p (A m), p (A m)⟫ =
        ⟪y - x m, p (A m)⟫ := by
      have : (y - p (A m)) - (x m - p (A m)) = y - x m := by abel
      rw [← inner_sub_left, this]
    have hinner_bnd : ⟪y - x m, p (A m)⟫ ≤ M₀ * (μ m * dm) := by
      calc ⟪y - x m, p (A m)⟫ ≤ ‖y - x m‖ * ‖p (A m)‖ := real_inner_le_norm _ _
        _ = (μ m * dm) * ‖p (A m)‖ := by
              rw [hydiff, norm_neg, norm_smul, Real.norm_of_nonneg hμm0]
        _ ≤ M₀ * (μ m * dm) := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right (hM₀ (A m) hAm) (mul_nonneg hμm0 hdm0)
    have hquad_m : μ m * c_lam * dm ^ 2 ≤ μ m * (2 - μ m) * dm ^ 2 := by
      have hcl : c_lam ≤ 2 - μ m := by linarith [hc_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcl hμm0) (sq_nonneg dm)
    have hdm_lo : (δ / 2) * R ≤ dm := hd_lower m (Finset.mem_Icc.mpr ⟨ham, le_rfl⟩) hmS
    have hM_le_dm : 2 * M₀ ≤ (c_lam / 4) * dm := by
      have hM_eq : (c_lam * δ / 32) * R = (c_lam / 16) * ((δ / 2) * R) := by ring
      have hM_lo : M₀ ≤ (c_lam / 16) * dm :=
        le_trans (by linarith) (mul_le_mul_of_nonneg_left hdm_lo (by positivity))
      linarith
    have hxt_eq : x t = y := by
      rw [← hmt, hstep_m, add_zero]
    rw [hxt_eq]
    have h1 : ‖y‖ ^ 2 ≤ ‖x m‖ ^ 2 - μ m * c_lam * dm ^ 2 + 2 * M₀ * (μ m * dm) := by linarith
    have h2 : 2 * M₀ * (μ m * dm) ≤ μ m * (c_lam / 4) * dm ^ 2 := by
      calc 2 * M₀ * (μ m * dm) = (2 * M₀) * (μ m * dm) := by ring
        _ ≤ ((c_lam / 4) * dm) * (μ m * dm) :=
            mul_le_mul_of_nonneg_right hM_le_dm (mul_nonneg hμm0 hdm0)
        _ = μ m * (c_lam / 4) * dm ^ 2 := by ring
    have h3 : μ m * (3 * c_lam * δ ^ 2 / 16) * R ^ 2 ≤ μ m * (3 * c_lam / 4) * dm ^ 2 := by
      have hdm_sq : ((δ / 2) * R) ^ 2 ≤ dm ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdm_lo 2
      calc μ m * (3 * c_lam * δ ^ 2 / 16) * R ^ 2
          = (μ m * (3 * c_lam / 4)) * (((δ / 2) * R) ^ 2) := by ring
        _ ≤ (μ m * (3 * c_lam / 4)) * dm ^ 2 :=
            mul_le_mul_of_nonneg_left hdm_sq (by positivity)
    linarith
  have hxm_pyth : ‖x m‖ ^ 2 = ‖W₀.starProjection (x m)‖ ^ 2 + ‖W₀ᗮ.starProjection (x m)‖ ^ 2 := by
    have hdecomp := W₀.starProjection_add_starProjection_orthogonal (x m)
    have horth := Submodule.inner_right_of_mem_orthogonal
      (W₀.starProjection_apply_mem (x m)) (W₀ᗮ.starProjection_apply_mem (x m))
    calc ‖x m‖ ^ 2 = ‖W₀.starProjection (x m) + W₀ᗮ.starProjection (x m)‖ ^ 2 := by rw [hdecomp]
      _ = ‖W₀.starProjection (x m)‖ ^ 2 + ‖W₀ᗮ.starProjection (x m)‖ ^ 2 := by
          rw [norm_add_sq_real, horth]; ring
  have hxa_W₀_le : ‖W₀.starProjection (x a)‖ ^ 2 ≤ R ^ 2 := by
    rw [hR_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hp_norm (x a)) 2
  have horth_m_sq : ‖W₀ᗮ.starProjection (x m)‖ ^ 2 ≤
      (c_lam * δ ^ 2 / 16) * eps_star * R ^ 2 := by
    have h1 := hk_orth m (Finset.mem_Icc.mpr ⟨ham, le_rfl⟩)
    set A₁ : ℝ := (L_err * eps_star) * R
    set B₀ : ℝ := (c_lam * δ ^ 2) * eps_star * R ^ 2
    have hB_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
    have hE_ge0 : 0 ≤ E_const := by linarith
    have h2 : ‖W₀ᗮ.starProjection (x m)‖ ^ 2 ≤ 2 * A₁ ^ 2 + 2 * E_const ^ 2 := by
      have hsq : ‖W₀ᗮ.starProjection (x m)‖ ^ 2 ≤ (A₁ + E_const) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hdiff_sq : 0 ≤ (A₁ - E_const) ^ 2 := sq_nonneg _
      linarith [show (A₁ + E_const) ^ 2 + (A₁ - E_const) ^ 2 = 2 * A₁ ^ 2 + 2 * E_const ^ 2 by ring]
    have h3 : 2 * A₁ ^ 2 ≤ B₀ / 512 := by
      have hA_eq : 2 * A₁ ^ 2 = 2 * (L_err * eps_star) ^ 2 * R ^ 2 := by dsimp [A₁]; ring
      have hB_eq : B₀ / 512 = 2 * (c_lam * δ ^ 2 / 1024 * eps_star) * R ^ 2 := by
        dsimp [B₀]; ring
      rw [hA_eq, hB_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)
    have h4 : 2 * E_const ^ 2 ≤ B₀ / 32 := by
      have hsq : E_const ^ 2 ≤ (4 * A₁) ^ 2 := by
        have hE' : E_const ≤ 4 * A₁ := by dsimp [A₁]; linarith
        exact pow_le_pow_left₀ hE_ge0 hE' 2
      have hE_eq : 2 * (4 * A₁) ^ 2 = 32 * (L_err * eps_star) ^ 2 * R ^ 2 := by dsimp [A₁]; ring
      have hB_eq : B₀ / 32 = 32 * (c_lam * δ ^ 2 / 1024 * eps_star) * R ^ 2 := by
        dsimp [B₀]; ring
      have hmul2 : 2 * E_const ^ 2 ≤ 32 * (L_err * eps_star) ^ 2 * R ^ 2 := by linarith
      rw [hB_eq]
      exact le_trans hmul2 (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R))
    have hB16 : (c_lam * δ ^ 2 / 16) * eps_star * R ^ 2 = B₀ / 16 := by
      dsimp [B₀]; ring
    rw [hB16]
    linarith
  have hxt_sq : ‖x t‖ ^ 2 ≤ (1 - (c_lam * δ ^ 2 / 8) * eps_star) * R ^ 2 := by
    have htot_ge : eps_star ≤
        (∑ k ∈ Finset.Ico a m, if A k ∈ S₀ then (0 : ℝ) else μ k) + μ m := by
      rw [hW_sum_split]; exact hW_tot
    set c_rate : ℝ := (3 * c_lam * δ ^ 2 / 16) * R ^ 2
    have hcr_nn : 0 ≤ c_rate := by dsimp [c_rate]; positivity
    have hdrop_tot : eps_star * c_rate ≤
        ((∑ k ∈ Finset.Ico a m, if A k ∈ S₀ then (0 : ℝ) else μ k) + μ m) * c_rate :=
      mul_le_mul_of_nonneg_right htot_ge hcr_nn
    have h1 : eps_star * c_rate = eps_star * (3 * c_lam * δ ^ 2 / 16) * R ^ 2 := by
      dsimp [c_rate]; ring
    have h2 : ((∑ k ∈ Finset.Ico a m, if A k ∈ S₀ then (0 : ℝ) else μ k) + μ m) * c_rate =
        (∑ k ∈ Finset.Ico a m, if A k ∈ S₀ then (0 : ℝ) else μ k) *
          (3 * c_lam * δ ^ 2 / 16) * R ^ 2 + μ m * (3 * c_lam * δ ^ 2 / 16) * R ^ 2 := by
      dsimp [c_rate]; ring
    linarith
  set c_con : ℝ := min (1 / 2) ((c_lam * δ ^ 2 / 16) * eps_star)
  have hc_con0 : 0 ≤ c_con := le_min (by norm_num) (by positivity)
  have hc_con_half : c_con ≤ 1 / 2 := min_le_left _ _
  have hc_con_le : 2 * c_con ≤ (c_lam * δ ^ 2 / 8) * eps_star := by
    have : c_con ≤ (c_lam * δ ^ 2 / 16) * eps_star := min_le_right _ _
    linarith
  have hsq_con : 1 - (c_lam * δ ^ 2 / 8) * eps_star ≤ (1 - c_con) ^ 2 := by
    have hsq0 : 0 ≤ c_con ^ 2 := sq_nonneg c_con
    have hring : (1 - c_con) ^ 2 = 1 - 2 * c_con + c_con ^ 2 := by ring
    linarith
  have hxt_sq' : ‖x t‖ ^ 2 ≤ ((1 - c_con) * R) ^ 2 := by
    have hring : ((1 - c_con) * R) ^ 2 = (1 - c_con) ^ 2 * R ^ 2 := by ring
    rw [hring]
    exact le_trans hxt_sq (mul_le_mul_of_nonneg_right hsq_con (sq_nonneg R))
  have hxt_bnd : ‖x t‖ ≤ (1 - c_con) * R := by
    have hnonneg : 0 ≤ (1 - c_con) * R := mul_nonneg (by linarith) hR_pos.le
    by_contra hlt; push Not at hlt
    have hgt : ((1 - c_con) * R) ^ 2 < ‖x t‖ ^ 2 :=
      pow_lt_pow_left₀ hlt hnonneg (by norm_num)
    linarith
  simpa only [c_con, heps_eq, hL_eq_def, hc_eq, hR_eq] using hxt_bnd

end MeshulamContraction

end Papers.arxiv_2506_22553
