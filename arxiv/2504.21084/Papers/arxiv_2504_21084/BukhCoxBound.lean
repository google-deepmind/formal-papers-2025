module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Roca-Jerat, Juan Román-Roche, "A
   genetic algorithm to generate maximally orthogonal frames in complex space", arXiv:2504.21084
   (v2), https://arxiv.org/abs/2504.21084v2, DOI: https://doi.org/10.1088/2632-2153/adf53d.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21084.BukhCoxPerron

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Bukh–Cox Coherence Lower Bound

This module formalizes the Bukh–Cox lower bound on the coherence of unit-norm vector
configurations in complex space (`arXiv:2504.21084v2` / `main_v2.tex`, Section 2.2.5, Eq. (12),
`eq:bukh`), together with its Grassmannian bound-saturation corollary (`main_v2.tex:269`), all
proved under standard Lean axioms.

## Source correspondence (`arXiv:2504.21084v2` / `main_v2.tex`)

- Section 2.2.5, Eq. (12) (`eq:bukh`, `main_v2.tex:255-257`): `bukh_cox_bound`.
- Section 2.2.5 (`main_v2.tex:269`): `isGrassmannianFrame_of_coherence_eq_bukh_cox`.
-/

public section

namespace Papers.arxiv_2504_21084

open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-- Bukh–Cox coherence lower bound: for `d < n` and unit-norm vectors `Φ : Fin n → ℂ^d`,
`(n - d)^2 / (n (1 + (n - d - 1) √(n - d + 1)) - (n - d)^2) ≤ μ(Φ)`. -/
theorem bukh_cox_bound {d n : ℕ} (hdn : d < n) {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) :
    ((n : ℝ) - (d : ℝ)) ^ 2 /
      ((n : ℝ) * (1 + (((n : ℝ) - (d : ℝ)) - 1) * Real.sqrt ((n : ℝ) - (d : ℝ) + 1)) -
        ((n : ℝ) - (d : ℝ)) ^ 2) ≤ coherence Φ := by
  classical
  have hd : 1 ≤ d := d_pos_of_lt_unitNorm hdn hΦ
  let k : ℕ := n - d
  have hk_pos : 1 ≤ k := by omega
  have hnk : (n : ℝ) - (d : ℝ) = (k : ℝ) := by dsimp [k]; rw [Nat.cast_sub hdn.le]
  have hk_real_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsqrt_ge_one : 1 ≤ Real.sqrt ((k : ℝ) + 1) := by
    rw [Real.le_sqrt zero_le_one hk1_pos.le]; linarith
  have hdenom_pos :
      0 < (n : ℝ) * (1 + ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1)) - (k : ℝ) ^ 2 := by
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hn_gt_k : (k : ℝ) < n := by linarith
    have h1 : (k : ℝ) ≤ 1 + ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hsqrt_ge_one (by linarith : 0 ≤ (k : ℝ) - 1)]
    nlinarith
  by_cases hk1_eq : k = 1
  · have hwr := welch_rankin_bound hdn hΦ
    rw [hnk, hk1_eq]
    have hd_eq : (d : ℝ) = (n : ℝ) - 1 := by rw [hk1_eq, Nat.cast_one] at hnk; linarith
    rw [hd_eq] at hwr
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    have hwr_simp :
        Real.sqrt (((n : ℝ) - ((n : ℝ) - 1)) / (((n : ℝ) - 1) * ((n : ℝ) - 1))) =
          1 / ((n : ℝ) - 1) := by
      have h1 : ((n : ℝ) - ((n : ℝ) - 1)) / (((n : ℝ) - 1) * ((n : ℝ) - 1)) =
          (1 / ((n : ℝ) - 1)) ^ 2 := by field_simp; ring
      rw [h1, Real.sqrt_sq (by positivity)]
    rw [hwr_simp] at hwr
    have hbc_simp :
        ((1 : ℕ) : ℝ) ^ 2 /
          ((n : ℝ) * (1 + (((1 : ℕ) : ℝ) - 1) * Real.sqrt (((1 : ℕ) : ℝ) + 1)) -
            ((1 : ℕ) : ℝ) ^ 2) = 1 / ((n : ℝ) - 1) := by push_cast; ring
    rwa [hbc_simp]
  · have hk2_ge : 2 ≤ k := by omega
    set μ : ℝ := coherence Φ
    have hμ_nn : 0 ≤ μ := coherence_nonneg Φ
    set C : ℝ := 1 + ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1)
    rw [show ((n : ℝ) - (d : ℝ)) ^ 2 /
        ((n : ℝ) * (1 + (((n : ℝ) - (d : ℝ)) - 1) * Real.sqrt ((n : ℝ) - (d : ℝ) + 1)) -
          ((n : ℝ) - (d : ℝ)) ^ 2) ≤ μ ↔ (k : ℝ) ^ 2 ≤ μ * ((n : ℝ) * C - (k : ℝ) ^ 2) by
      rw [hnk]; exact div_le_iff₀ hdenom_pos]
    by_cases hnk_le : n ≤ k ^ 2
    · have hwr := welch_rankin_bound hdn hΦ
      have hd_eq : (d : ℝ) = (n : ℝ) - (k : ℝ) := by linarith [hnk]
      have hd_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by rw [← hd_eq]; exact_mod_cast hd
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
        linarith
      have hwr' : Real.sqrt ((k : ℝ) / (((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 1))) ≤ μ := by
        rw [hnk, hd_eq] at hwr; exact hwr
      have hsq :
          ((k : ℝ) ^ 2 / ((n : ℝ) * C - (k : ℝ) ^ 2)) ^ 2 ≤
            (k : ℝ) / (((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 1)) := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hdenom_pos) (mul_pos hd_pos hn1_pos)]
        set s : ℝ := Real.sqrt ((k : ℝ) + 1)
        have hs_sq : s ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt hk1_pos.le
        have hnk_cast : (n : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hnk_le
        have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2_ge
        have hn_nn : (0 : ℝ) ≤ n := by positivity
        have hid :
            ((n : ℝ) * C - (k : ℝ) ^ 2) ^ 2 -
              (k : ℝ) ^ 3 * (((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 1)) =
              (n : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) ^ 2 - (n : ℝ)) * (s - 1) ^ 2 := by
          dsimp [C]
          linear_combination
            ((n : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2 -
              (n : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) ^ 2 - (n : ℝ))) * hs_sq
        have hdiff_nn : 0 ≤ ((n : ℝ) * C - (k : ℝ) ^ 2) ^ 2 -
            (k : ℝ) ^ 3 * (((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 1)) := by
          rw [hid]; exact mul_nonneg (mul_nonneg (mul_nonneg hn_nn (by linarith)) (by linarith))
            (sq_nonneg _)
        nlinarith [sq_nonneg (k : ℝ)]
      have hle_wr :
          (k : ℝ) ^ 2 / ((n : ℝ) * C - (k : ℝ) ^ 2) ≤
            Real.sqrt ((k : ℝ) / (((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 1))) := by
        rw [Real.le_sqrt (div_nonneg (sq_nonneg _) hdenom_pos.le)
          (div_nonneg hk_real_pos.le (mul_pos hd_pos hn1_pos).le)]; exact hsq
      exact (div_le_iff₀ hdenom_pos).mp (hle_wr.trans hwr')
    · have hnk_gt : k ^ 2 < n := Nat.lt_of_not_ge hnk_le
      let A_lin : ComplexSpace n →ₗ[ℂ] ComplexSpace d :=
        { toFun := fun c => ∑ i : Fin n, c i • Φ i
          map_add' := fun c1 c2 => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum] }
      let K_sub : Submodule ℂ (ComplexSpace n) := LinearMap.ker A_lin
      have hdim_K : k ≤ Module.finrank ℂ K_sub := by
        have hrn := LinearMap.finrank_range_add_finrank_ker A_lin
        have hrange_le : Module.finrank ℂ (LinearMap.range A_lin) ≤ d := by
          simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (LinearMap.range A_lin)
        rw [finrank_euclideanSpace_fin] at hrn; dsimp [k, K_sub]; omega
      let r_dim : ℕ := Module.finrank ℂ K_sub
      let bK : OrthonormalBasis (Fin r_dim) ℂ K_sub := stdOrthonormalBasis ℂ K_sub
      let ψ : Fin n → ComplexSpace k := fun i =>
        WithLp.toLp 2 fun s => star ((bK ⟨s.1, by omega⟩).1 i)
      have hψ_sum_zero : ∀ j : Fin n, ∑ i : Fin n, ⟪Φ i, Φ j⟫_ℂ • ψ i = 0 := fun j => by
        ext s
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          WithLp.ofLp_zero, Pi.zero_apply, ψ]
        have hinner0 : ⟪Φ j, ∑ i : Fin n, (bK ⟨s.1, by omega⟩).1 i • Φ i⟫_ℂ = 0 := by
          have hker : ∑ i : Fin n, (bK ⟨s.1, by omega⟩).1 i • Φ i = 0 :=
            LinearMap.mem_ker.mp (bK ⟨s.1, by omega⟩).2
          rw [hker, inner_zero_right]
        rw [inner_sum] at hinner0
        have hconj := congrArg star hinner0
        simp only [star_sum, inner_smul_right, star_mul', star_zero, Complex.star_def] at hconj
        rw [← hconj]
        exact Finset.sum_congr rfl fun i _ => by
          rw [← inner_conj_symm (Φ j) (Φ i), Complex.star_def, mul_comm, starRingEnd_self_apply]
      have hψ_trace : ∑ i : Fin n, ‖ψ i‖ ^ 2 = (k : ℝ) := by
        simp only [EuclideanSpace.norm_sq_eq, ψ, norm_star]; rw [Finset.sum_comm]
        have hunit : ∀ s : Fin k, ∑ i : Fin n, ‖(bK ⟨s.1, by omega⟩).1 i‖ ^ 2 = 1 := fun s => by
          rw [← EuclideanSpace.norm_sq_eq, Submodule.norm_coe,
            bK.norm_eq_one ⟨s.1, by omega⟩, one_pow]
        simp only [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
      have hψ_bessel : ∀ w : ComplexSpace k,
          ∑ i : Fin n, ‖⟪w, ψ i⟫_ℂ‖ ^ 2 = ‖w‖ ^ 2 := fun w => by
        let uK : K_sub := ∑ s : Fin k, w s • bK ⟨s.1, by omega⟩
        have hnorm_uK : ‖(uK : ComplexSpace n)‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [Submodule.norm_coe, EuclideanSpace.norm_sq_eq]
          have hc : ((∑ s : Fin k, ‖w s‖ ^ 2 : ℝ) : ℂ) = ⟪uK, uK⟫_ℂ := by
            simp only [uK, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
              orthonormal_iff_ite.mp bK.orthonormal, Fin.ext_iff, mul_ite, mul_one, mul_zero,
              Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            have hsum_x : (∑ x : Fin k,
                if (x : ℕ) = (s : ℕ) then starRingEnd ℂ (w x) else 0) =
                starRingEnd ℂ (w s) := by
              rw [Finset.sum_eq_single s]
              · simp
              · intro x _ hxs; simp [Fin.val_ne_of_ne hxs]
              · exact fun hs => False.elim (hs (Finset.mem_univ _))
            rw [hsum_x, Complex.mul_conj, Complex.sq_norm]
          have hre := congrArg Complex.re hc
          simp only [Complex.ofReal_re, inner_self_eq_norm_sq_to_K,
            RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at hre
          exact hre.symm
        have hcoord_uK : ∀ i : Fin n, (uK : ComplexSpace n) i = ⟪ψ i, w⟫_ℂ := fun i => by
          simp only [uK, Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum,
            Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun s _ => by
            simp only [ψ, RCLike.inner_apply, starRingEnd_apply, star_star]
        rw [← hnorm_uK, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by rw [hcoord_uK i, norm_inner_symm]
      have hrow_eq : ∀ i : Fin n,
          (‖ψ i‖ ^ 2 : ℝ) ≤ μ * ∑ j ∈ Finset.univ.erase i, ‖⟪ψ i, ψ j⟫_ℂ‖ := fun i => by
        have h0 := congrArg (fun v => ⟪ψ i, v⟫_ℂ) (hψ_sum_zero i)
        simp only [inner_zero_right, inner_sum, inner_smul_right] at h0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hΦ.inner_self_eq_one i, one_mul,
          inner_self_eq_norm_sq_to_K] at h0
        have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left h0)
        rw [norm_pow, RCLike.norm_ofReal, abs_norm, norm_neg] at hnorm
        calc
          ‖ψ i‖ ^ 2 = ‖∑ j ∈ Finset.univ.erase i, ⟪Φ j, Φ i⟫_ℂ * ⟪ψ i, ψ j⟫_ℂ‖ := hnorm
          _ ≤ ∑ j ∈ Finset.univ.erase i, ‖⟪Φ j, Φ i⟫_ℂ * ⟪ψ i, ψ j⟫_ℂ‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.univ.erase i, μ * ‖⟪ψ i, ψ j⟫_ℂ‖ :=
              Finset.sum_le_sum fun j hj => by
                rw [norm_mul, ← overlap_def]
                exact mul_le_mul_of_nonneg_right
                  (overlap_le_coherence Φ (Finset.ne_of_mem_erase hj)) (norm_nonneg _)
          _ = μ * ∑ j ∈ Finset.univ.erase i, ‖⟪ψ i, ψ j⟫_ℂ‖ := by rw [← Finset.mul_sum]
      have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2_ge
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      let h : Fin n → ℝ := fun i => ‖ψ i‖ ^ 2
      have hh_nn : ∀ i, 0 ≤ h i := fun i => sq_nonneg _
      have hh_le_one : ∀ i, h i ≤ 1 := fun i => by
        have hb := hψ_bessel (ψ i)
        have hle := Finset.single_le_sum (f := fun j : Fin n => ‖⟪ψ i, ψ j⟫_ℂ‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        rw [hb, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at hle
        dsimp [h]; nlinarith [norm_nonneg (ψ i)]
      have hS2_lb : (k : ℝ) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, h i ^ 2 := by
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := h)
        rw [Finset.card_univ, Fintype.card_fin, hψ_trace] at hcs; exact hcs
      have hS2_pos : 0 < ∑ i : Fin n, h i ^ 2 := by nlinarith [sq_pos_of_pos hk_real_pos]
      have hoff_sq_sum : ∀ i : Fin n,
          ∑ j ∈ Finset.univ.erase i, ‖⟪ψ i, ψ j⟫_ℂ‖ ^ 2 = h i * (1 - h i) := fun i => by
        have hb := hψ_bessel (ψ i)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), inner_self_eq_norm_sq_to_K,
          norm_pow, RCLike.norm_ofReal, abs_norm] at hb
        dsimp [h]; linarith
      set S2 : ℝ := ∑ i : Fin n, h i ^ 2
      have hdenom_gt : (n : ℝ) * ((k : ℝ) - 1) * Real.sqrt ((k : ℝ) + 1) <
          (n : ℝ) * C - (k : ℝ) ^ 2 := by
        have : (k : ℝ) ^ 2 < n := by exact_mod_cast hnk_gt
        dsimp [C]; nlinarith
      by_cases hS2_big :
          (k : ℝ) ^ 5 / ((n : ℝ) * ((k : ℝ) - 1) ^ 2 * ((k : ℝ) + 1)) ≤ S2
      · have hS2_le_mul :
            S2 ≤ μ * ∑ i : Fin n, h i * ∑ j ∈ Finset.univ.erase i, ‖⟪ψ i, ψ j⟫_ℂ‖ := by
          dsimp [S2]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
          exact (sq (h i)).trans_le ((mul_le_mul_of_nonneg_left (hrow_eq i) (hh_nn i)).trans_eq
            (by ring))
        have hcs_off :
            (∑ i : Fin n, h i * ∑ j ∈ Finset.univ.erase i, ‖⟪ψ i, ψ j⟫_ℂ‖) ^ 2 ≤
              (n : ℝ) * (k : ℝ) * S2 := by
          let P := Finset.univ.sigma (fun i : Fin n => Finset.univ.erase i)
          rw [show (∑ i : Fin n, h i * ∑ j ∈ Finset.univ.erase i, ‖⟪ψ i, ψ j⟫_ℂ‖) =
              ∑ p ∈ P, h p.1 * ‖⟪ψ p.1, ψ p.2⟫_ℂ‖ by
            rw [Finset.sum_sigma]
            exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq P
            (fun p => h p.1) (fun p => ‖⟪ψ p.1, ψ p.2⟫_ℂ‖)
          have hsum1 : ∑ p ∈ P, h p.1 ^ 2 = ((n : ℝ) - 1) * S2 := by
            rw [Finset.sum_sigma]
            simp only [Finset.sum_const, nsmul_eq_mul, card_erase_real (by omega : 1 ≤ n),
              mul_comm ((n : ℝ) - 1), ← Finset.sum_mul]; rfl
          have hsum2 : ∑ p ∈ P, ‖⟪ψ p.1, ψ p.2⟫_ℂ‖ ^ 2 = (k : ℝ) - S2 := by
            rw [Finset.sum_sigma]
            simp only [hoff_sq_sum, mul_sub, mul_one, Finset.sum_sub_distrib, ← sq]
            dsimp only [S2]
            rw [← hψ_trace]
          rw [hsum1, hsum2] at hcs
          have hS2_le_k : S2 ≤ (k : ℝ) :=
            (Finset.sum_le_sum fun i _ =>
              (by nlinarith [hh_nn i, hh_le_one i] : h i ^ 2 ≤ h i)).trans_eq hψ_trace
          have h1 : ((n : ℝ) - 1) * S2 ≤ (n : ℝ) * S2 := by nlinarith
          have h2 : (k : ℝ) - S2 ≤ (k : ℝ) := by linarith
          have h2_nn : 0 ≤ (k : ℝ) - S2 := by linarith
          exact hcs.trans ((mul_le_mul h1 h2 h2_nn (by positivity)).trans_eq (by ring))
        have hμ_sq : (k : ℝ) ^ 4 ≤ μ ^ 2 * ((n : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2 * ((k : ℝ) + 1)) := by
          have h1 : S2 * S2 ≤ (μ ^ 2 * ((n : ℝ) * (k : ℝ))) * S2 := by
            have hp := (pow_le_pow_left₀ hS2_pos.le hS2_le_mul 2).trans
              ((mul_pow μ _ 2).le.trans (mul_le_mul_of_nonneg_left hcs_off (sq_nonneg _)))
            nlinarith
          have h2 := hS2_big.trans (le_of_mul_le_mul_right h1 hS2_pos)
          rw [div_le_iff₀ (mul_pos (mul_pos hn_pos (sq_pos_of_pos (by linarith))) hk1_pos)] at h2
          exact le_of_mul_le_mul_left (by nlinarith) hk_real_pos
        have hrhs_sq : ((k : ℝ) ^ 2) ^ 2 ≤ (μ * ((n : ℝ) * C - (k : ℝ) ^ 2)) ^ 2 := by
          have hsq_lt := pow_le_pow_left₀
            (mul_nonneg (mul_nonneg hn_pos.le (by linarith)) (Real.sqrt_nonneg _)) hdenom_gt.le 2
          rw [mul_pow, mul_pow, Real.sq_sqrt hk1_pos.le] at hsq_lt
          calc
            ((k : ℝ) ^ 2) ^ 2 = (k : ℝ) ^ 4 := by ring
            _ ≤ μ ^ 2 * ((n : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2 * ((k : ℝ) + 1)) := hμ_sq
            _ ≤ μ ^ 2 * ((n : ℝ) * C - (k : ℝ) ^ 2) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq_lt (sq_nonneg _)
            _ = (μ * ((n : ℝ) * C - (k : ℝ) ^ 2)) ^ 2 := by ring
        have h_abs := sq_le_sq.mp hrhs_sq
        rwa [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg hμ_nn hdenom_pos.le)] at h_abs
      · exact bukh_cox_subcase2b hk2_ge hnk_gt hμ_nn ψ hψ_trace hψ_bessel hoff_sq_sum hrow_eq

/-- Saturation of the Bukh–Cox lower bound (`main_v2.tex:269`): any unit-norm configuration
`Φ : Fin n → ℂ^d` with `d < n` whose coherence equals
`(n - d)^2 / (n (1 + (n - d - 1) √(n - d + 1)) - (n - d)^2)` is a Grassmannian frame. -/
theorem isGrassmannianFrame_of_coherence_eq_bukh_cox {d n : ℕ} (hdn : d < n)
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ)
    (heq : coherence Φ =
      ((n : ℝ) - (d : ℝ)) ^ 2 /
        ((n : ℝ) * (1 + (((n : ℝ) - (d : ℝ)) - 1) * Real.sqrt ((n : ℝ) - (d : ℝ) + 1)) -
          ((n : ℝ) - (d : ℝ)) ^ 2)) :
    IsGrassmannianFrame Φ :=
  isGrassmannianFrame_iff.mpr ⟨hΦ, fun _ hΨ => heq.le.trans (bukh_cox_bound hdn hΨ)⟩

end Papers.arxiv_2504_21084
