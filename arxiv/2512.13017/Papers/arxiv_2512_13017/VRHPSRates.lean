module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Rajoriya, Prateek Priyaranjan
   Pradhan, Ketan Rajawat, "Hinge-Proximal Stochastic Gradient Methods for Convex Optimization
   with Functional Constraints", arXiv:2512.13017, https://arxiv.org/abs/2512.13017. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13017.VRHPS

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance-Reduced Hinge-Proximal SGD (VR-HPS): Lyapunov Contraction and Convergence Rates

Single-step Lyapunov contraction, `O((m^2 + m + n) / T^2)` convergence rates (with explicit KKT
dual subgradients and under Slater's condition), and `O(n + (m + √(m + n)) / √ε)` stochastic
first-order oracle (SFO) complexity for VR-HPS in Rajoriya, Pradhan, and Rajawat,
*Hinge-Proximal Stochastic Gradient Methods for Convex Optimization with Functional Constraints*
(`arXiv:2512.13017`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_13017.vrhpsStep_lyapunov_le`: single-step Lyapunov contraction of
  `‖x - xStar‖ ^ 2 + η ^ 2 * vrhpsLyapunovPhi ...` by `1 - (2 * μ * Lf / (μ + Lf)) * η`.
* `Papers.arxiv_2512_13017.vrhpsRateConst`, `Papers.arxiv_2512_13017.vrhpsRateConst_def`,
  `Papers.arxiv_2512_13017.vrhpsRateConst_nonneg`: explicit `O(m^2 + m + n)` convergence-rate
  numerator constant.
* `Papers.arxiv_2512_13017.vrhps_expected_sq_dist_le`,
  `Papers.arxiv_2512_13017.vrhps_expected_sq_dist_le_of_slater`,
  `Papers.arxiv_2512_13017.vrhps_sfo_complexity_of_kkt`,
  `Papers.arxiv_2512_13017.vrhps_sfo_complexity`: `O((m^2 + m + n) / T^2)` convergence rates
  and `O(n + (m + √(m + n)) / √ε)` SFO complexity.

## Source correspondence

Read against `arxiv15.tex` (`arXiv:2512.13017`):

* Theorem `\ref{vrhps-thm}` (`\eqref{vrhps-proof1}`–`\eqref{vr-rate}`, lines 554–621):
  `vrhpsStep_lyapunov_le`, `vrhpsRateConst`, `vrhps_expected_sq_dist_le`,
  `vrhps_expected_sq_dist_le_of_slater`, `vrhps_sfo_complexity_of_kkt`, `vrhps_sfo_complexity`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2512_13017

/-! ### Lyapunov Contraction, `O(1 / T^2)` Convergence Rates, and SFO Complexity -/

section LyapunovAndRates

/-- **Single-step Lyapunov contraction (`\eqref{vrhps-proof1}`–`\eqref{mainrec-vr}`):** for
`0 < n`, `0 < m`, `0 < μ`, `0 < Lf`, `0 ≤ Lg`, `0 ≤ γ`, and `0 < η ≤ (vrhpsCheckL γ Lg μ Lf)⁻¹`,
one stochastic step of VR-HPS contracts `‖x - xStar‖ ^ 2 + η ^ 2 * vrhpsLyapunovPhi ...` by
`1 - (2 * μ * Lf / (μ + Lf)) * η`. -/
theorem vrhpsStep_lyapunov_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {μ Lf Lg γ : ℝ}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hγ : 0 ≤ γ)
    {f : Fin n → H → ℝ} {df : Fin n → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {η : ℝ≥0} (hη : 0 < η)
    (hη_le : (η : ℝ) ≤ (vrhpsCheckL γ Lg μ Lf)⁻¹)
    (hf_sc : ∀ i : Fin n, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xStar : H} (hxStar_top : h xStar ≠ ⊤) {yStarComp : Fin m → H}
    (hyStar_sub : ∀ j : Fin m,
      yStarComp j ∈ TauCeti.subdifferential (innerₗ H) (penaltyComponent h γ g j) xStar)
    (hkkt : (n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j = 0)
    (state : H × H × (Fin m → H)) :
    let pStep := vrhpsStepPMF hn hm
    let Φ := vrhpsLyapunovPhi df xStar yStarComp
    ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
        (‖(vrhpsStep df h γ g dg η state ijb).1 - xStar‖ ^ 2 +
          (η : ℝ) ^ 2 * Φ (vrhpsStep df h γ g dg η state ijb).2.1
            (vrhpsStep df h γ g dg η state ijb).2.2) ≤
      (1 - (2 * μ * Lf / (μ + Lf)) * (η : ℝ)) * ‖state.1 - xStar‖ ^ 2 +
        (η : ℝ) ^ 2 * Φ state.2.1 state.2.2 := by
  intro pStep Φ
  have hLg : 0 ≤ Lg := (hg_smooth ⟨0, hm⟩).1
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hμLf : 0 < μ + Lf := add_pos hμ hLf
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  set x : H := state.1
  set xBar : H := state.2.1
  set yComp : Fin m → H := state.2.2
  set yAvg : H := (m : ℝ)⁻¹ • ∑ k : Fin m, yComp k
  set st' : Fin n × Fin m × Fin n → H × H × (Fin m → H) := vrhpsStep df h γ g dg η state
  have hprimal_pt (ijb : Fin n × Fin m × Fin n) :
      ‖(st' ijb).1 - xStar‖ ^ 2 ≤
        ‖x - xStar‖ ^ 2 - (1 - (η : ℝ) * γ * Lg) * ‖(st' ijb).1 - x‖ ^ 2 +
          2 * (η : ℝ) *
            ⟪vrhpsGradEst df x xBar ijb.1 + yAvg - yComp ijb.2.1 + yStarComp ijb.2.1,
              xStar - x⟫_ℝ +
          2 * (η : ℝ) *
            ⟪vrhpsGradEst df x xBar ijb.1 + yAvg - yComp ijb.2.1 + yStarComp ijb.2.1,
              x - (st' ijb).1⟫_ℝ := by
    let j := ijb.2.1
    let v := vrhpsGradEst df x xBar ijb.1
    let z := x - (η : ℝ) • v - (η : ℝ) • yAvg + (η : ℝ) • yComp j
    have h3pt := hingeProx_three_point_ineq hh_prop hh_conv hh_lsc hγ hη
      (hg_conv j) (hg_smooth j) hxStar_top x z
    dsimp only at h3pt
    have hw_eq : hingeProxStep h γ g dg j η x z = (st' ijb).1 := rfl
    rw [hw_eq] at h3pt
    have hxz : x - z = (η : ℝ) • (v + yAvg - yComp j) := by dsimp only [z]; module
    have hw_top : h (st' ijb).1 ≠ ⊤ := h_vrhpsStep_ne_top hh_prop hh_conv hh_lsc hγ hη state ijb
    have hsub_ineq := penaltyComponent_toReal_sub_le_inner (hyStar_sub j) hw_top
    have hsplit_ref :
        ⟪yStarComp j, xStar - (st' ijb).1⟫_ℝ =
          ⟪yStarComp j, xStar - x⟫_ℝ + ⟪yStarComp j, x - (st' ijb).1⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    have hsplit_xz :
        ⟪x - z, xStar - (st' ijb).1⟫_ℝ =
          (η : ℝ) * ⟪v + yAvg - yComp j, xStar - x⟫_ℝ +
            (η : ℝ) * ⟪v + yAvg - yComp j, x - (st' ijb).1⟫_ℝ := by
      have hdiff : xStar - (st' ijb).1 = (xStar - x) + (x - (st' ijb).1) := by abel
      rw [hxz, real_inner_smul_left, hdiff, inner_add_right]; ring
    have hinner_add1 :
        ⟪v + yAvg - yComp j, xStar - x⟫_ℝ + ⟪yStarComp j, xStar - x⟫_ℝ =
          ⟪v + yAvg - yComp j + yStarComp j, xStar - x⟫_ℝ := by rw [← inner_add_left]
    have hinner_add2 :
        ⟪v + yAvg - yComp j, x - (st' ijb).1⟫_ℝ + ⟪yStarComp j, x - (st' ijb).1⟫_ℝ =
          ⟪v + yAvg - yComp j + yStarComp j, x - (st' ijb).1⟫_ℝ := by rw [← inner_add_left]
    dsimp only [v, j] at hsplit_xz hinner_add1 hinner_add2
    nlinarith
  have hsum_primal :
      ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal * ‖(st' ijb).1 - xStar‖ ^ 2 ≤
        ‖x - xStar‖ ^ 2 -
          (1 - (η : ℝ) * γ * Lg) * (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
            ‖x - (st' ijb).1‖ ^ 2) +
          2 * (η : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪df i x - df i xStar, xStar - x⟫_ℝ) +
          2 * (η : ℝ) * (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
            ⟪vrhpsGradEst df x xBar ijb.1 + yAvg - yComp ijb.2.1 + yStarComp ijb.2.1,
              x - (st' ijb).1⟫_ℝ) := by
    have hsum := Finset.sum_le_sum fun ijb (_ : ijb ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hprimal_pt ijb) (ENNReal.toReal_nonneg : 0 ≤ (pStep ijb).toReal)
    have hp1 : ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal = 1 := by
      have hconst := sum_vrhpsStepPMF_const_jb hn hm (fun _ : Fin n ↦ (1 : ℝ))
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel₀ hn_ne] at hconst
      exact hconst
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, mul_left_comm (pStep _).toReal, ← Finset.mul_sum, hp1, one_mul,
      norm_sub_rev _ x] at hsum
    rw [vrhps_gradEst_unbiased hn hm df hkkt x xBar yComp] at hsum
    exact hsum
  have hdual :
      2 * (η : ℝ) ^ 2 *
          (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
            ∑ k : Fin m, ‖(st' ijb).2.2 k - yStarComp k‖ ^ 2) -
        2 * (η : ℝ) ^ 2 * ∑ k : Fin m, ‖yComp k - yStarComp k‖ ^ 2 ≤
      2⁻¹ * (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal * ‖x - (st' ijb).1‖ ^ 2) +
        2 * (η : ℝ) ^ 2 *
          (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
            ‖vrhpsGradEst df x xBar ijb.1 - (n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar‖ ^ 2) -
        2 * (η : ℝ) *
          (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
            ⟪vrhpsGradEst df x xBar ijb.1 + yAvg - yComp ijb.2.1 + yStarComp ijb.2.1,
              x - (st' ijb).1⟫_ℝ) :=
    vrhps_yComp_step_sum_norm_sq_le hn hm df h γ g dg hη hkkt state
  have hpStep_v :
      ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          ‖vrhpsGradEst df x xBar ijb.1 - (n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar‖ ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖vrhpsGradEst df x xBar i - (n : ℝ)⁻¹ • ∑ k : Fin n, df k xStar‖ ^ 2 :=
    sum_vrhpsStepPMF_const_jb hn hm
      (fun i : Fin n ↦ ‖vrhpsGradEst df x xBar i - (n : ℝ)⁻¹ • ∑ k : Fin n, df k xStar‖ ^ 2)
  rw [hpStep_v] at hdual
  have hchk := vrhps_checkpoint_rec hn df x xBar xStar
  have hpStep_chk :
      ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          (4 * (η : ℝ) ^ 2 * ∑ i : Fin n, ‖df i (st' ijb).2.1 - df i xStar‖ ^ 2) =
        2 * (η : ℝ) ^ 2 * (2 * ((n : ℝ)⁻¹ * ∑ b : Fin n, ∑ i : Fin n,
          ‖df i (if b.val = 0 then x else xBar) - df i xStar‖ ^ 2)) := by
    have h1 := sum_vrhpsStepPMF_const_ij hn hm
      (fun b : Fin n ↦
        4 * (η : ℝ) ^ 2 * ∑ i : Fin n, ‖df i (if b.val = 0 then x else xBar) - df i xStar‖ ^ 2)
    change ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
        (4 * (η : ℝ) ^ 2 * ∑ i : Fin n,
          ‖df i (if ijb.2.2.val = 0 then x else xBar) - df i xStar‖ ^ 2) = _
    rw [h1, ← Finset.mul_sum]; ring
  have hcoco_avg :
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪df i x - df i xStar, xStar - x⟫_ℝ ≤
        -((μ * Lf) / (μ + Lf)) * ‖x - xStar‖ ^ 2 -
          (1 / (μ + Lf)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2) := by
    have hterm (i : Fin n) :
        ⟪df i x - df i xStar, xStar - x⟫_ℝ ≤
          -((μ * Lf) / (μ + Lf)) * ‖x - xStar‖ ^ 2 -
            (1 / (μ + Lf)) * ‖df i x - df i xStar‖ ^ 2 := by
      have hc := extended_cocoercivity hμ hLf (hf_sc i) (hf_smooth i) x xStar
      have hneg : xStar - x = -(x - xStar) := by abel
      rw [hneg, inner_neg_right]; linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (n : ℝ)⁻¹)
    have hcancel : (n : ℝ)⁻¹ * ((n : ℝ) * (-((μ * Lf) / (μ + Lf)) * ‖x - xStar‖ ^ 2)) =
        -((μ * Lf) / (μ + Lf)) * ‖x - xStar‖ ^ 2 := by field_simp [hn_pos.ne']
    rw [mul_sub, hcancel] at hmul; linarith
  have hη_γLg : (η : ℝ) * γ * Lg ≤ 2⁻¹ := by
    have hmax : 2 * (γ * Lg) ≤ vrhpsCheckL γ Lg μ Lf := by
      rw [vrhpsCheckL_def]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hη_le (mul_nonneg hγ hLg)
    have h2 : (vrhpsCheckL γ Lg μ Lf)⁻¹ * (γ * Lg) ≤ 2⁻¹ := by
      rw [inv_mul_le_iff₀ (vrhpsCheckL_pos γ Lg hμLf)]; linarith
    linarith
  have hη_4 : 4 * (η : ℝ) ≤ (μ + Lf)⁻¹ := by
    have hmax : 4 * (μ + Lf) ≤ vrhpsCheckL γ Lg μ Lf := by
      rw [vrhpsCheckL_def]
      linarith [mul_le_mul_of_nonneg_left
        (le_max_right (γ * Lg) (2 * (μ + Lf))) (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (η : ℝ) ≤ (4 * (μ + Lf))⁻¹ := hη_le.trans (inv_anti₀ (by positivity) hmax)
    have h3 : (η : ℝ) * (4 * (μ + Lf)) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 4 * (μ + Lf))
      rwa [inv_mul_cancel₀ (by positivity : 4 * (μ + Lf) ≠ 0)] at hm
    rw [inv_eq_one_div, le_div_iff₀ hμLf]; linarith
  have hdrop1 :
      0 ≤ 2⁻¹ * (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal * ‖x - (st' ijb).1‖ ^ 2) -
        (η : ℝ) * γ * Lg *
          (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal * ‖x - (st' ijb).1‖ ^ 2) := by
    have hsum_nn :
        0 ≤ ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal * ‖x - (st' ijb).1‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hnn := mul_nonneg (by linarith : 0 ≤ 2⁻¹ - (η : ℝ) * γ * Lg) hsum_nn
    rw [sub_mul] at hnn; exact hnn
  have hdrop2 :
      0 ≤ 2 * (η : ℝ) * ((μ + Lf)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2)) -
        8 * (η : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2) := by
    have hsum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hnn := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * (η : ℝ))
        (by linarith : 0 ≤ (μ + Lf)⁻¹ - 4 * (η : ℝ))) hsum_nn
    rw [mul_sub, sub_mul] at hnn
    linarith [
      show 2 * (η : ℝ) * (4 * (η : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2) =
        8 * (η : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2) by ring,
      show 2 * (η : ℝ) * (μ + Lf)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2) =
        2 * (η : ℝ) * ((μ + Lf)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2)) by ring]
  have hlyap_expand :
      ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          (‖(st' ijb).1 - xStar‖ ^ 2 + (η : ℝ) ^ 2 * Φ (st' ijb).2.1 (st' ijb).2.2) =
        (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal * ‖(st' ijb).1 - xStar‖ ^ 2) +
          2 * (η : ℝ) ^ 2 * (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
            ∑ j : Fin m, ‖(st' ijb).2.2 j - yStarComp j‖ ^ 2) +
          ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
            (4 * (η : ℝ) ^ 2 * ∑ i : Fin n, ‖df i (st' ijb).2.1 - df i xStar‖ ^ 2) := by
    have hm2 :
        2 * (η : ℝ) ^ 2 * (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
            ∑ j : Fin m, ‖(st' ijb).2.2 j - yStarComp j‖ ^ 2) =
          ∑ ijb : Fin n × Fin m × Fin n, 2 * (η : ℝ) ^ 2 *
            ((pStep ijb).toReal * ∑ j : Fin m, ‖(st' ijb).2.2 j - yStarComp j‖ ^ 2) :=
      Finset.mul_sum _ _ _
    simp only [Φ, vrhpsLyapunovPhi_def, mul_add, Finset.sum_add_distrib, hm2, ← add_assoc]
    refine congrArg₂ (· + ·)
      (congrArg₂ (· + ·) rfl
        (Finset.sum_congr rfl fun (ijb : Fin n × Fin m × Fin n) _ ↦ by ring))
      (Finset.sum_congr rfl fun (ijb : Fin n × Fin m × Fin n) _ ↦ by ring)
  rw [hlyap_expand, hpStep_chk]
  have hchk_mul :
      2 * (η : ℝ) ^ 2 * (2 * ((n : ℝ)⁻¹ * ∑ b : Fin n, ∑ i : Fin n,
          ‖df i (if b.val = 0 then x else xBar) - df i xStar‖ ^ 2)) +
        2 * (η : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖vrhpsGradEst df x xBar i - (n : ℝ)⁻¹ • ∑ k : Fin n, df k xStar‖ ^ 2) ≤
      2 * (η : ℝ) ^ 2 * (2 * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2) +
        8 * (η : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hchk (by positivity : 0 ≤ 2 * (η : ℝ) ^ 2)
    linarith [show 2 * (η : ℝ) ^ 2 *
        (2 * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2 +
          (4 / (n : ℝ)) * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2) =
      2 * (η : ℝ) ^ 2 * (2 * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2) +
        8 * (η : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2) by ring]
  have hcoco_mul := mul_le_mul_of_nonneg_left hcoco_avg (by positivity : 0 ≤ 2 * (η : ℝ))
  have h1_div : 1 / (μ + Lf) = (μ + Lf)⁻¹ := one_div _
  rw [h1_div, mul_sub] at hcoco_mul
  have hprimal_sub :
      (1 - (η : ℝ) * γ * Lg) *
          (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal * ‖x - (st' ijb).1‖ ^ 2) =
        (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal * ‖x - (st' ijb).1‖ ^ 2) -
          (η : ℝ) * γ * Lg *
            (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal * ‖x - (st' ijb).1‖ ^ 2) := by
    rw [sub_mul, one_mul]
  have ha_ring :
      (1 - 2 * μ * Lf / (μ + Lf) * (η : ℝ)) * ‖x - xStar‖ ^ 2 =
        ‖x - xStar‖ ^ 2 + 2 * (η : ℝ) * (-((μ * Lf) / (μ + Lf)) * ‖x - xStar‖ ^ 2) := by ring
  have hphi_ring :
      (η : ℝ) ^ 2 *
          (2 * ∑ j : Fin m, ‖yComp j - yStarComp j‖ ^ 2 +
            4 * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2) =
        2 * (η : ℝ) ^ 2 * ∑ j : Fin m, ‖yComp j - yStarComp j‖ ^ 2 +
          2 * (η : ℝ) ^ 2 * (2 * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2) := by ring
  dsimp only [Φ, vrhpsLyapunovPhi_def]; linarith

/-- Explicit convergence-rate numerator constant in Theorem `\ref{vrhps-thm}` (`\eqref{vr-rate}`):
`(Ľ ^ 2 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2)) * (Bx + 2 * (m * By + 2 * n * Lf ^ 2 * Bx) / Ľ ^ 2)`.
-/
@[expose] def vrhpsRateConst (γ Lg μ Lf Bx By : ℝ) (n m : ℕ) : ℝ :=
  ((vrhpsCheckL γ Lg μ Lf) ^ 2 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2)) *
    (Bx + 2 * ((m : ℝ) * By + 2 * (n : ℝ) * Lf ^ 2 * Bx) / (vrhpsCheckL γ Lg μ Lf) ^ 2)

/-- Defining formula for `vrhpsRateConst`. -/
theorem vrhpsRateConst_def (γ Lg μ Lf Bx By : ℝ) (n m : ℕ) :
    vrhpsRateConst γ Lg μ Lf Bx By n m =
      ((vrhpsCheckL γ Lg μ Lf) ^ 2 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2)) *
        (Bx + 2 * ((m : ℝ) * By + 2 * (n : ℝ) * Lf ^ 2 * Bx) / (vrhpsCheckL γ Lg μ Lf) ^ 2) := rfl

/-- `vrhpsRateConst` is nonnegative whenever `0 < μ`, `0 < Lf`, `0 ≤ Bx`, and `0 ≤ By`. -/
theorem vrhpsRateConst_nonneg (γ Lg : ℝ) {μ Lf Bx By : ℝ}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hBx : 0 ≤ Bx) (hBy : 0 ≤ By) (n m : ℕ) :
    0 ≤ vrhpsRateConst γ Lg μ Lf Bx By n m := by
  rw [vrhpsRateConst_def]
  have hchk : 0 < vrhpsCheckL γ Lg μ Lf := vrhpsCheckL_pos γ Lg (add_pos hμ hLf)
  positivity

/-- **Theorem `\ref{vrhps-thm}` (`\eqref{vr-rate}`):** under componentwise `μ`-strong convexity
and `Lf`-smoothness of `f_i`, convexity and `Lg`-smoothness of `g_j`, properness, lower
semicontinuity, and epigraph convexity of `h`, and KKT stationarity at `xStar` with dual
subgradients `yStarComp j ∈ ∂φ_j(xStar)`, VR-HPS with step size
`η_t = (μ + Lf) / (μ * Lf * t + Ľ * (μ + Lf))` achieves the `O((m^2 + m + n) / T^2)` rate:
`𝔼[‖x_T - xStar‖ ^ 2] ≤ (Ľ ^ 2 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2 * T ^ 2)) *
  (Bx + 2 * (m * By + 2 * n * Lf ^ 2 * Bx) / Ľ ^ 2)`. -/
theorem vrhps_expected_sq_dist_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {μ Lf Lg γ Bx By : ℝ}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hγ : 0 ≤ γ)
    {f : Fin n → H → ℝ} {df : Fin n → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    (hf_sc : ∀ i : Fin n, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {x₁ y₁ xStar : H} (hxStar_top : h xStar ≠ ⊤) {yStarComp : Fin m → H}
    (hyStar_sub : ∀ j : Fin m,
      yStarComp j ∈ TauCeti.subdifferential (innerₗ H) (penaltyComponent h γ g j) xStar)
    (hkkt : (n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j = 0)
    (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hy₁_bound : ∀ j : Fin m, ‖y₁ - yStarComp j‖ ^ 2 ≤ By)
    {T : ℕ} (hT : 1 ≤ T) :
    let pStep := vrhpsStepPMF hn hm
    let η := vrhpsStepsizeNN γ Lg μ Lf
    let st := vrhpsTraj df h γ g dg η x₁ x₁ (fun _ ↦ y₁)
    ∫ ω, ‖(st (T - 1) ω).1 - xStar‖ ^ 2 ∂Measure.pi (fun _ : Fin (T - 1) ↦ pStep.toMeasure) ≤
      ((vrhpsCheckL γ Lg μ Lf) ^ 2 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2 * (T : ℝ) ^ 2)) *
        (Bx + 2 * ((m : ℝ) * By + 2 * (n : ℝ) * Lf ^ 2 * Bx) / (vrhpsCheckL γ Lg μ Lf) ^ 2) := by
  intro pStep η st
  have hLg : 0 ≤ Lg := (hg_smooth ⟨0, hm⟩).1
  have hμLf : 0 < μ + Lf := add_pos hμ hLf
  set a : ℝ := 2 * μ * Lf / (μ + Lf)
  set L : ℝ := vrhpsCheckL γ Lg μ Lf
  have ha_pos : 0 < a := by positivity
  have hL_pos : 0 < L := vrhpsCheckL_pos γ Lg hμLf
  have haL : a ≤ 2 * L := by
    have h4 : 4 * (μ + Lf) ≤ 2 * L := by
      dsimp only [L]; rw [vrhpsCheckL_def]
      linarith [mul_le_mul_of_nonneg_left
        (le_max_right (γ * Lg) (2 * (μ + Lf))) (by norm_num : (0 : ℝ) ≤ 2)]
    have ha_le : a ≤ μ + Lf := by
      dsimp only [a]; rw [div_le_iff₀ hμLf]; nlinarith [sq_nonneg (μ - Lf)]
    linarith
  set Φ := vrhpsLyapunovPhi df xStar yStarComp
  set X : ℕ → ℝ := fun t ↦ ∫ ω, ‖(st (t - 1) ω).1 - xStar‖ ^ 2
    ∂Measure.pi (fun _ : Fin (t - 1) ↦ pStep.toMeasure)
  set Y : ℕ → ℝ := fun t ↦ ∫ ω, Φ (st (t - 1) ω).2.1 (st (t - 1) ω).2.2
    ∂Measure.pi (fun _ : Fin (t - 1) ↦ pStep.toMeasure)
  have hX_nonneg (t : ℕ) : 0 ≤ X t := by
    dsimp only [X]; rw [integral_pi_toMeasure_eq_sum]
    exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (sq_nonneg _)
  have hY_nonneg (t : ℕ) : 0 ≤ Y t := by
    dsimp only [Y]; rw [integral_pi_toMeasure_eq_sum]
    exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (vrhpsLyapunovPhi_nonneg _ _ _ _ _)
  have hrec (t : ℕ) (ht1 : 1 ≤ t) (_ : t < T) :
      X (t + 1) + (reclemStepsize a L t) ^ 2 * Y (t + 1) ≤
        (1 - a * reclemStepsize a L t) * X t + (reclemStepsize a L t) ^ 2 * Y t := by
    have hsub1 : t + 1 - 1 = t := Nat.add_sub_cancel t 1
    set k : ℕ := t - 1
    have hk_succ : k + 1 = t := Nat.sub_add_cancel ht1
    have hη_eq : (η t : ℝ) = reclemStepsize a L t := by
      dsimp only [η, a, L]
      rw [coe_vrhpsStepsizeNN γ Lg hμ hLf t, vrhpsStepsize_eq_reclemStepsize γ Lg hμLf t]
    have hη_pos : 0 < η t := vrhpsStepsizeNN_pos γ Lg hμ hLf t
    have hη_le : (η t : ℝ) ≤ (vrhpsCheckL γ Lg μ Lf)⁻¹ := by
      dsimp only [η]; rw [coe_vrhpsStepsizeNN γ Lg hμ hLf t]
      exact vrhpsStepsize_le_inv γ Lg hμ hLf t
    have hX_succ :
        X (t + 1) =
          ∫ ω, ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
            ‖(vrhpsStep df h γ g dg (η (k + 1)) (st k ω) ijb).1 - xStar‖ ^ 2
            ∂Measure.pi (fun _ : Fin k ↦ pStep.toMeasure) := by
      dsimp only [X]; rw [hsub1, ← hk_succ, integral_pi_toMeasure_succ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      exact Finset.sum_congr rfl fun ijb _ ↦ by simp [st]
    have hY_succ :
        Y (t + 1) =
          ∫ ω, ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
            Φ (vrhpsStep df h γ g dg (η (k + 1)) (st k ω) ijb).2.1
              (vrhpsStep df h γ g dg (η (k + 1)) (st k ω) ijb).2.2
            ∂Measure.pi (fun _ : Fin k ↦ pStep.toMeasure) := by
      dsimp only [Y]; rw [hsub1, ← hk_succ, integral_pi_toMeasure_succ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      exact Finset.sum_congr rfl fun ijb _ ↦ by simp [st]
    have hstep_ω (ω : Fin k → Fin n × Fin m × Fin n) :
        ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
            (‖(vrhpsStep df h γ g dg (η (k + 1)) (st k ω) ijb).1 - xStar‖ ^ 2 +
              (η (k + 1) : ℝ) ^ 2 *
                Φ (vrhpsStep df h γ g dg (η (k + 1)) (st k ω) ijb).2.1
                  (vrhpsStep df h γ g dg (η (k + 1)) (st k ω) ijb).2.2) ≤
          (1 - a * (η (k + 1) : ℝ)) * ‖(st k ω).1 - xStar‖ ^ 2 +
            (η (k + 1) : ℝ) ^ 2 * Φ (st k ω).2.1 (st k ω).2.2 :=
      vrhpsStep_lyapunov_le hn hm hμ hLf hγ (hk_succ ▸ hη_pos) (hk_succ ▸ hη_le)
        hf_sc hf_smooth hh_prop hh_conv hh_lsc hg_conv hg_smooth hxStar_top hyStar_sub hkkt
        (st k ω)
    have hmono := integral_pi_toMeasure_mono pStep k hstep_ω
    have hX_t : X t = ∫ ω, ‖(st k ω).1 - xStar‖ ^ 2
      ∂Measure.pi (fun _ : Fin k ↦ pStep.toMeasure) := rfl
    have hY_t : Y t = ∫ ω, Φ (st k ω).2.1 (st k ω).2.2
      ∂Measure.pi (fun _ : Fin k ↦ pStep.toMeasure) := rfl
    have h_lhs_split (ω : Fin k → Fin n × Fin m × Fin n) :
        ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
            (‖(vrhpsStep df h γ g dg (η (k + 1)) (st k ω) ijb).1 - xStar‖ ^ 2 +
              (η (k + 1) : ℝ) ^ 2 *
                Φ (vrhpsStep df h γ g dg (η (k + 1)) (st k ω) ijb).2.1
                  (vrhpsStep df h γ g dg (η (k + 1)) (st k ω) ijb).2.2) =
          (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
            ‖(vrhpsStep df h γ g dg (η (k + 1)) (st k ω) ijb).1 - xStar‖ ^ 2) +
          (η (k + 1) : ℝ) ^ 2 * (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
            Φ (vrhpsStep df h γ g dg (η (k + 1)) (st k ω) ijb).2.1
              (vrhpsStep df h γ g dg (η (k + 1)) (st k ω) ijb).2.2) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    simp_rw [h_lhs_split] at hmono
    rw [hX_succ, hY_succ, hX_t, hY_t, ← hη_eq, show (η t : ℝ) = (η (k + 1) : ℝ) by rw [hk_succ]]
    rw [integral_pi_toMeasure_add, integral_pi_toMeasure_const_mul,
      integral_pi_toMeasure_add, integral_pi_toMeasure_const_mul,
      integral_pi_toMeasure_const_mul] at hmono
    exact hmono
  have hrec_bound :=
    reclem_bound_zero_B ha_pos hL_pos haL hT (fun t _ _ ↦ hX_nonneg t) (hY_nonneg T) hrec
  have hT0 : T ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hX1 : X 1 ≤ Bx := by
    dsimp only [X]; rw [Nat.sub_self, integral_pi_toMeasure_zero]; exact hx₁_bound
  have hY1 : Y 1 ≤ 2 * ((m : ℝ) * By + 2 * (n : ℝ) * Lf ^ 2 * Bx) := by
    dsimp only [Y]; rw [Nat.sub_self, integral_pi_toMeasure_zero]
    dsimp only [st, vrhpsTraj_zero, Φ, vrhpsLyapunovPhi_def]
    have hy_sum : ∑ j : Fin m, ‖y₁ - yStarComp j‖ ^ 2 ≤ (m : ℝ) * By := by
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hy₁_bound j
    have hf_sum : ∑ i : Fin n, ‖df i x₁ - df i xStar‖ ^ 2 ≤ (n : ℝ) * Lf ^ 2 * Bx := by
      have hterm (i : Fin n) : ‖df i x₁ - df i xStar‖ ^ 2 ≤ Lf ^ 2 * Bx := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) ((hf_smooth i).2.2 x₁ xStar) 2
        have hmul := mul_le_mul_of_nonneg_left hx₁_bound (sq_nonneg Lf)
        linarith [show (Lf * ‖x₁ - xStar‖) ^ 2 = Lf ^ 2 * ‖x₁ - xStar‖ ^ 2 by ring]
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith
    linarith
  have hbracket :
      X 1 + Y 1 / L ^ 2 ≤ Bx + 2 * ((m : ℝ) * By + 2 * (n : ℝ) * Lf ^ 2 * Bx) / L ^ 2 :=
    add_le_add hX1 (div_le_div_of_nonneg_right hY1 (sq_nonneg L))
  have hcoeff_eq :
      4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2) =
        L ^ 2 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2 * (T : ℝ) ^ 2) := by
    dsimp only [a]; field_simp [hμ.ne', hLf.ne', hμLf.ne', Nat.cast_ne_zero.2 hT0]; ring
  refine hrec_bound.trans ?_
  rw [hcoeff_eq]
  exact mul_le_mul_of_nonneg_left hbracket (by positivity)

/-- **Slater-condition instantiation of Theorem `\ref{vrhps-thm}` (`\eqref{vr-rate}`):** under
Slater's condition (`g j xTil ≤ -ν < 0` with optimality gap `≤ Btilde`), setting
`γ = vrhpsPenaltyParam m Btilde ν = 2 * m * Btilde / ν` yields dual KKT subgradients via
`exists_kkt_penaltyComponent_subgradients_slater` and establishes the `O((m^2 + m + n) / T^2)` rate.
-/
theorem vrhps_expected_sq_dist_le_of_slater {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {μ Lf Lg ν Btilde Bx By : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf)
    (hν : 0 < ν) (hBtilde : 0 ≤ Btilde)
    {f : Fin n → H → ℝ} {df : Fin n → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    (hf_sc : ∀ i : Fin n, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xTil xStar x₁ y₁ : H} (hxTil_top : h xTil ≠ ⊤)
    (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z) h)
      (feasibleSet g) xStar)
    (hgap : (n : ℝ)⁻¹ * ∑ i : Fin n, f i xTil + (h xTil).toReal -
      (n : ℝ)⁻¹ * ∑ i : Fin n, f i xStar - (h xStar).toReal ≤ Btilde)
    (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hy₁_bound : ∀ lamStar : Fin m → ℝ,
      (∀ k : Fin m, 0 ≤ lamStar k) → (∀ k : Fin m, lamStar k * g k xStar = 0) →
      (∑ k : Fin m, lamStar k ≤ Btilde / ν) →
      let vh := -((n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar) - ∑ k : Fin m, lamStar k • dg k xStar
      vh ∈ TauCeti.subdifferential (innerₗ H) h xStar →
      ∀ j : Fin m, ‖y₁ - (vh + ((m : ℝ) * lamStar j) • dg j xStar)‖ ^ 2 ≤ By)
    {T : ℕ} (hT : 1 ≤ T) :
    let γ := vrhpsPenaltyParam m Btilde ν
    let pStep := vrhpsStepPMF hn hm
    let η := vrhpsStepsizeNN γ Lg μ Lf
    let st := vrhpsTraj df h γ g dg η x₁ x₁ (fun _ ↦ y₁)
    ∫ ω, ‖(st (T - 1) ω).1 - xStar‖ ^ 2 ∂Measure.pi (fun _ : Fin (T - 1) ↦ pStep.toMeasure) ≤
      vrhpsRateConst γ Lg μ Lf Bx By n m / (T : ℝ) ^ 2 := by
  intro γ pStep η st
  let fAvg : H → ℝ := fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z
  let dfAvg : H → H := fun z ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, df i z
  have hfAvg_conv : ConvexOn ℝ univ fAvg := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [fAvg, smul_eq_mul]
    have hsum : ∑ i : Fin n, f i (a • x + b • y) ≤ ∑ i : Fin n, (a * f i x + b * f i y) :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa only [smul_eq_mul] using
          (strongConvexOn_zero.1 ((hf_sc i).mono hμ.le)).2 (mem_univ x) (mem_univ y) ha hb hab
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (n : ℝ)⁻¹)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hmul; linarith
  have hdfAvg : HasFDerivAt fAvg (innerSL ℝ (dfAvg xStar)) xStar := by
    refine ((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (hf_smooth i).hasFDerivAt xStar).const_mul (n : ℝ)⁻¹).congr_fderiv ?_
    ext v; simp only [dfAvg, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, sum_inner]
  obtain ⟨lamStar, hlam_nn, hcompl, hlam_sum, hvh, hy_sub, hkkt⟩ :=
    exists_kkt_penaltyComponent_subgradients_slater hm hfAvg_conv hh_prop hh_conv hg_conv hν
      hxTil_top hxTil_slater hxStar_feas hxStar_top hmin hgap
      (mul_div_le_vrhpsPenaltyParam m hBtilde hν) hdfAvg (fun j ↦ (hg_smooth j).hasFDerivAt xStar)
  have hmain := vrhps_expected_sq_dist_le hn hm hμ hLf
    (vrhpsPenaltyParam_nonneg m hBtilde hν.le) hf_sc hf_smooth hh_prop hh_conv hh_lsc
    hg_conv hg_smooth hxStar_top hy_sub hkkt hx₁_bound
    (hy₁_bound lamStar hlam_nn hcompl hlam_sum hvh) hT
  dsimp only [vrhpsRateConst]; convert hmain using 1; ring

/-- **SFO complexity of VR-HPS with fixed KKT dual subgradients:** for any
`0 ≤ γ`, KKT family `yStarComp j ∈ ∂φ_j(xStar)`, and `0 < ε`, setting
`T = max 1 (Nat.ceil (Real.sqrt (vrhpsRateConst γ Lg μ Lf Bx By n m / ε)))` ensures
`𝔼[‖x_T - xStar‖ ^ 2] ≤ ε` with expected SFO count `n + 3 * (T - 1) = O(n + (γ + √(m + n)) / √ε)`.
-/
theorem vrhps_sfo_complexity_of_kkt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {μ Lf Lg γ Bx By ε : ℝ}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hγ : 0 ≤ γ) (hBx : 0 ≤ Bx) (hBy : 0 ≤ By) (hε : 0 < ε)
    {f : Fin n → H → ℝ} {df : Fin n → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    (hf_sc : ∀ i : Fin n, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {x₁ y₁ xStar : H} (hxStar_top : h xStar ≠ ⊤) {yStarComp : Fin m → H}
    (hyStar_sub : ∀ j : Fin m,
      yStarComp j ∈ TauCeti.subdifferential (innerₗ H) (penaltyComponent h γ g j) xStar)
    (hkkt : (n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j = 0)
    (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hy₁_bound : ∀ j : Fin m, ‖y₁ - yStarComp j‖ ^ 2 ≤ By) :
    let C := vrhpsRateConst γ Lg μ Lf Bx By n m
    let T := max 1 (Nat.ceil (Real.sqrt (C / ε)))
    let pStep := vrhpsStepPMF hn hm
    let η := vrhpsStepsizeNN γ Lg μ Lf
    let st := vrhpsTraj df h γ g dg η x₁ x₁ (fun _ ↦ y₁)
    (∫ ω, ‖(st (T - 1) ω).1 - xStar‖ ^ 2 ∂Measure.pi (fun _ : Fin (T - 1) ↦ pStep.toMeasure) ≤ ε) ∧
      ((n : ℝ) + 3 * ((T - 1 : ℕ) : ℝ) ≤
        (n : ℝ) +
          (6 * (μ + Lf) * γ * Lg * Real.sqrt Bx / (μ * Lf) +
            (3 * (μ + Lf) * Real.sqrt (2 * By + 4 * Lf ^ 2 * Bx) / (μ * Lf)) *
              Real.sqrt ((m : ℝ) + (n : ℝ)) +
            12 * (μ + Lf) ^ 2 * Real.sqrt Bx / (μ * Lf)) / Real.sqrt ε + 6) := by
  intro C T pStep η st
  have hLg : 0 ≤ Lg := (hg_smooth ⟨0, hm⟩).1
  have hT_ge1 : 1 ≤ T := le_max_left 1 _
  have hC_nn : 0 ≤ C := vrhpsRateConst_nonneg γ Lg hμ hLf hBx hBy n m
  have hT_sqrt : Real.sqrt (C / ε) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
  refine ⟨?_, ?_⟩
  · have hrate := vrhps_expected_sq_dist_le hn hm hμ hLf hγ hf_sc hf_smooth hh_prop hh_conv
      hh_lsc hg_conv hg_smooth hxStar_top hyStar_sub hkkt hx₁_bound hy₁_bound hT_ge1
    have hrate' :
        ∫ ω, ‖(st (T - 1) ω).1 - xStar‖ ^ 2 ∂Measure.pi (fun _ : Fin (T - 1) ↦ pStep.toMeasure) ≤
          C / (T : ℝ) ^ 2 := by
      dsimp only [C, vrhpsRateConst]; convert hrate using 1; ring
    exact hrate'.trans (div_sq_le_of_ge hε hC_nn hT_ge1 hT_sqrt)
  · have hμLf : 0 < μ + Lf := add_pos hμ hLf
    set L := vrhpsCheckL γ Lg μ Lf
    have hL_pos : 0 < L := vrhpsCheckL_pos γ Lg hμLf
    have hC_rew :
        C = ((μ + Lf) / (μ * Lf)) ^ 2 *
          (L ^ 2 * Bx + 2 * (m : ℝ) * By + 4 * (n : ℝ) * Lf ^ 2 * Bx) := by
      have hL_ne : vrhpsCheckL γ Lg μ Lf ≠ 0 := hL_pos.ne'
      dsimp only [C, vrhpsRateConst]
      field_simp [hL_ne, hμ.ne', hLf.ne']; ring
    have hsqrt_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
        Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v]⟩
    have hsqrt_C :
        Real.sqrt C ≤
          ((μ + Lf) / (μ * Lf)) *
            (L * Real.sqrt Bx +
              Real.sqrt (2 * By + 4 * Lf ^ 2 * Bx) * Real.sqrt ((m : ℝ) + (n : ℝ))) := by
      rw [hC_rew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hadd1 := hsqrt_add (by positivity : 0 ≤ L ^ 2 * Bx)
        (by positivity : 0 ≤ 2 * (m : ℝ) * By + 4 * (n : ℝ) * Lf ^ 2 * Bx)
      have hterm1 : Real.sqrt (L ^ 2 * Bx) = L * Real.sqrt Bx := by
        rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL_pos.le]
      have hterm2 :
          Real.sqrt (2 * (m : ℝ) * By + 4 * (n : ℝ) * Lf ^ 2 * Bx) ≤
            Real.sqrt (2 * By + 4 * Lf ^ 2 * Bx) * Real.sqrt ((m : ℝ) + (n : ℝ)) := by
        have hle :
            2 * (m : ℝ) * By + 4 * (n : ℝ) * Lf ^ 2 * Bx ≤
              (2 * By + 4 * Lf ^ 2 * Bx) * ((m : ℝ) + (n : ℝ)) := by
          have h1 : 0 ≤ 2 * (n : ℝ) * By := by positivity
          have h2 : 0 ≤ 4 * (m : ℝ) * Lf ^ 2 * Bx := by positivity
          linarith [show (2 * By + 4 * Lf ^ 2 * Bx) * ((m : ℝ) + (n : ℝ)) =
            2 * (m : ℝ) * By + 4 * (n : ℝ) * Lf ^ 2 * Bx +
              2 * (n : ℝ) * By + 4 * (m : ℝ) * Lf ^ 2 * Bx by ring]
        exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_mul (by positivity) _)
      rw [show L ^ 2 * Bx + 2 * (m : ℝ) * By + 4 * (n : ℝ) * Lf ^ 2 * Bx =
        L ^ 2 * Bx + (2 * (m : ℝ) * By + 4 * (n : ℝ) * Lf ^ 2 * Bx) by ring]; linarith
    have hL_ub : L ≤ 2 * γ * Lg + 4 * (μ + Lf) := by
      dsimp only [L]; rw [vrhpsCheckL_def]
      have hmax : max (γ * Lg) (2 * (μ + Lf)) ≤ γ * Lg + 2 * (μ + Lf) :=
        max_le (le_add_of_le_of_nonneg le_rfl (by positivity))
          (le_add_of_nonneg_of_le (by positivity) le_rfl)
      linarith [mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 2)]
    have hT_ub : ((T - 1 : ℕ) : ℝ) ≤ Real.sqrt C / Real.sqrt ε + 2 := by
      have hsub_le : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (Nat.sub_le T 1)
      have hceil_le : (T : ℝ) ≤ Real.sqrt (C / ε) + 2 := by
        dsimp only [T]
        rcases le_total (Nat.ceil (Real.sqrt (C / ε))) 1 with hle1 | hge1
        · rw [max_eq_left hle1, Nat.cast_one]; linarith [Real.sqrt_nonneg (C / ε)]
        · rw [max_eq_right hge1]; linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (C / ε))]
      rw [Real.sqrt_div hC_nn] at hceil_le; linarith
    have hdiv_ub :
        3 * (Real.sqrt C / Real.sqrt ε) ≤
          (6 * (μ + Lf) * γ * Lg * Real.sqrt Bx / (μ * Lf) +
            (3 * (μ + Lf) * Real.sqrt (2 * By + 4 * Lf ^ 2 * Bx) / (μ * Lf)) *
              Real.sqrt ((m : ℝ) + (n : ℝ)) +
            12 * (μ + Lf) ^ 2 * Real.sqrt Bx / (μ * Lf)) / Real.sqrt ε := by
      rw [show 3 * (Real.sqrt C / Real.sqrt ε) = (3 * Real.sqrt C) / Real.sqrt ε by ring]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_pos.2 hε).le
      have h1 := mul_le_mul_of_nonneg_left hsqrt_C (by norm_num : (0 : ℝ) ≤ 3)
      have h2 := mul_le_mul_of_nonneg_right hL_ub (Real.sqrt_nonneg Bx)
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * ((μ + Lf) / (μ * Lf)))
      have hident :
          3 * ((μ + Lf) / (μ * Lf)) *
              ((2 * γ * Lg + 4 * (μ + Lf)) * Real.sqrt Bx +
                Real.sqrt (2 * By + 4 * Lf ^ 2 * Bx) * Real.sqrt ((m : ℝ) + (n : ℝ))) =
            6 * (μ + Lf) * γ * Lg * Real.sqrt Bx / (μ * Lf) +
              (3 * (μ + Lf) * Real.sqrt (2 * By + 4 * Lf ^ 2 * Bx) / (μ * Lf)) *
                Real.sqrt ((m : ℝ) + (n : ℝ)) +
              12 * (μ + Lf) ^ 2 * Real.sqrt Bx / (μ * Lf) := by ring
      linarith
    linarith

/-- **SFO complexity of VR-HPS (`\label{vrhps-thm}`, `O(n + (m + √(m + n)) / √ε)`):** with
`γ = vrhpsPenaltyParam m Btilde ν = 2 * m * Btilde / ν` and
`T = max 1 (Nat.ceil (Real.sqrt (vrhpsRateConst γ Lg μ Lf Bx By n m / ε)))`, the output `x_T`
satisfies `𝔼[‖x_T - xStar‖ ^ 2] ≤ ε` and the expected SFO evaluation count `n + 3 * (T - 1)` is
bounded by `n + (C₁ * m + C₂ * √(m + n) + C₃) / √ε + 6`. -/
theorem vrhps_sfo_complexity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {μ Lf Lg ν Btilde Bx By ε : ℝ}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hν : 0 < ν) (hBtilde : 0 ≤ Btilde)
    (hBx : 0 ≤ Bx) (hBy : 0 ≤ By) (hε : 0 < ε)
    {f : Fin n → H → ℝ} {df : Fin n → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    (hf_sc : ∀ i : Fin n, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xTil xStar x₁ y₁ : H} (hxTil_top : h xTil ≠ ⊤)
    (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z) h)
      (feasibleSet g) xStar)
    (hgap : (n : ℝ)⁻¹ * ∑ i : Fin n, f i xTil + (h xTil).toReal -
      (n : ℝ)⁻¹ * ∑ i : Fin n, f i xStar - (h xStar).toReal ≤ Btilde)
    (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hy₁_bound : ∀ lamStar : Fin m → ℝ,
      (∀ k : Fin m, 0 ≤ lamStar k) → (∀ k : Fin m, lamStar k * g k xStar = 0) →
      (∑ k : Fin m, lamStar k ≤ Btilde / ν) →
      let vh := -((n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar) - ∑ k : Fin m, lamStar k • dg k xStar
      vh ∈ TauCeti.subdifferential (innerₗ H) h xStar →
      ∀ j : Fin m, ‖y₁ - (vh + ((m : ℝ) * lamStar j) • dg j xStar)‖ ^ 2 ≤ By) :
    let γ := vrhpsPenaltyParam m Btilde ν
    let C := vrhpsRateConst γ Lg μ Lf Bx By n m
    let T := max 1 (Nat.ceil (Real.sqrt (C / ε)))
    let pStep := vrhpsStepPMF hn hm
    let η := vrhpsStepsizeNN γ Lg μ Lf
    let st := vrhpsTraj df h γ g dg η x₁ x₁ (fun _ ↦ y₁)
    (∫ ω, ‖(st (T - 1) ω).1 - xStar‖ ^ 2 ∂Measure.pi (fun _ : Fin (T - 1) ↦ pStep.toMeasure) ≤ ε) ∧
      ((n : ℝ) + 3 * ((T - 1 : ℕ) : ℝ) ≤
        (n : ℝ) +
          ((12 * (μ + Lf) * Btilde * Lg * Real.sqrt Bx / (μ * Lf * ν)) * (m : ℝ) +
            (3 * (μ + Lf) * Real.sqrt (2 * By + 4 * Lf ^ 2 * Bx) / (μ * Lf)) *
              Real.sqrt ((m : ℝ) + (n : ℝ)) +
            12 * (μ + Lf) ^ 2 * Real.sqrt Bx / (μ * Lf)) / Real.sqrt ε + 6) := by
  intro γ C T pStep η st
  let fAvg : H → ℝ := fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z
  let dfAvg : H → H := fun z ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, df i z
  have hfAvg_conv : ConvexOn ℝ univ fAvg := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [fAvg, smul_eq_mul]
    have hsum : ∑ i : Fin n, f i (a • x + b • y) ≤ ∑ i : Fin n, (a * f i x + b * f i y) :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa only [smul_eq_mul] using
          (strongConvexOn_zero.1 ((hf_sc i).mono hμ.le)).2 (mem_univ x) (mem_univ y) ha hb hab
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (n : ℝ)⁻¹)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hmul; linarith
  have hdfAvg : HasFDerivAt fAvg (innerSL ℝ (dfAvg xStar)) xStar := by
    refine ((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (hf_smooth i).hasFDerivAt xStar).const_mul (n : ℝ)⁻¹).congr_fderiv ?_
    ext v; simp only [dfAvg, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, sum_inner]
  obtain ⟨lamStar, hlam_nn, hcompl, hlam_sum, hvh, hy_sub, hkkt⟩ :=
    exists_kkt_penaltyComponent_subgradients_slater hm hfAvg_conv hh_prop hh_conv hg_conv hν
      hxTil_top hxTil_slater hxStar_feas hxStar_top hmin hgap
      (mul_div_le_vrhpsPenaltyParam m hBtilde hν) hdfAvg (fun j ↦ (hg_smooth j).hasFDerivAt xStar)
  have hmain := vrhps_sfo_complexity_of_kkt hn hm hμ hLf
    (vrhpsPenaltyParam_nonneg m hBtilde hν.le) hBx hBy hε hf_sc hf_smooth hh_prop hh_conv
    hh_lsc hg_conv hg_smooth hxStar_top hy_sub hkkt hx₁_bound
    (hy₁_bound lamStar hlam_nn hcompl hlam_sum hvh)
  refine ⟨hmain.1, hmain.2.trans_eq ?_⟩
  rw [vrhpsPenaltyParam_def]; ring_nf

end LyapunovAndRates

end Papers.arxiv_2512_13017

end
