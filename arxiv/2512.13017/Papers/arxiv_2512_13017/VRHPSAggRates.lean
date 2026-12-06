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
# Variance-Reduced Hinge-Proximal SGD (VR-HPS): Aggregate Strong-Convexity Rates

Single-step Lyapunov contraction, `O((m^2 + m + n) / T^2)` convergence rates, and
`O(n + (m + √(m + n)) / √ε)` SFO complexity for VR-HPS under aggregate-only `μ`-strong convexity
and componentwise convexity and `Lf`-smoothness in Rajoriya, Pradhan, and Rajawat, *Hinge-Proximal
Stochastic Gradient Methods for Convex Optimization with Functional Constraints*
(`arXiv:2512.13017`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_13017.vrhpsAggCheckL`, `Papers.arxiv_2512_13017.vrhpsAggStepsize`,
  `Papers.arxiv_2512_13017.vrhpsAggStepsizeNN`, `Papers.arxiv_2512_13017.vrhpsAggRateConst`
* `Papers.arxiv_2512_13017.vrhpsStep_lyapunov_le_of_aggregate_strongConvexOn`,
  `Papers.arxiv_2512_13017.vrhps_expected_sq_dist_le_of_aggregate_strongConvexOn`,
  `Papers.arxiv_2512_13017.vrhps_expected_sq_dist_le_of_slater_of_aggregate_strongConvexOn`,
  `Papers.arxiv_2512_13017.vrhps_sfo_complexity_of_kkt_of_aggregate_strongConvexOn`,
  `Papers.arxiv_2512_13017.vrhps_sfo_complexity_of_aggregate_strongConvexOn`

## Source correspondence

Read against `arxiv15.tex` (`arXiv:2512.13017`), Assumption
`\ref{sc}` (line 353), `\eqref{xcoco}` (lines 988–992), and Theorem `\ref{vrhps-thm}`
(`\eqref{vrhps-proof1}`–`\eqref{vr-rate}`, lines 554–621). Using
`aggregate_strongConvex_smooth_interpolation` (`θ = 1/2`) and `vrhpsAggCheckL` recovers the
`O((m^2 + m + n) / T^2)` rate and `O(n + (m + √(m + n)) / √ε)` SFO complexity for `μ ≤ 16 * Lf`.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2512_13017

/-! ### Section 1: Aggregate-Only Smoothness Threshold and Step-Size Schedule -/

section AggregateSchedule

/-- Effective smoothness threshold `2 * max (γ * Lg) (4 * Lf)` under aggregate strong convexity. -/
def vrhpsAggCheckL (γ Lg Lf : ℝ) : ℝ := 2 * max (γ * Lg) (4 * Lf)

/-- Defining formula for `vrhpsAggCheckL`. -/
theorem vrhpsAggCheckL_def (γ Lg Lf : ℝ) :
    vrhpsAggCheckL γ Lg Lf = 2 * max (γ * Lg) (4 * Lf) := by rfl

/-- `vrhpsAggCheckL γ Lg Lf` is strictly positive whenever `0 < Lf`. -/
theorem vrhpsAggCheckL_pos (γ Lg : ℝ) {Lf : ℝ} (hLf : 0 < Lf) : 0 < vrhpsAggCheckL γ Lg Lf := by
  rw [vrhpsAggCheckL_def]; exact mul_pos zero_lt_two (lt_max_of_lt_right (by positivity))

/-- Diminishing step-size schedule `reclemStepsize μ (vrhpsAggCheckL γ Lg Lf) t` for VR-HPS under
aggregate-only strong convexity. -/
def vrhpsAggStepsize (γ Lg μ Lf : ℝ) (t : ℕ) : ℝ :=
  reclemStepsize μ (vrhpsAggCheckL γ Lg Lf) t

/-- Defining formula for `vrhpsAggStepsize`. -/
theorem vrhpsAggStepsize_def (γ Lg μ Lf : ℝ) (t : ℕ) :
    vrhpsAggStepsize γ Lg μ Lf t = reclemStepsize μ (vrhpsAggCheckL γ Lg Lf) t := by rfl

/-- For `0 ≤ μ` and `0 < Lf`, `vrhpsAggStepsize γ Lg μ Lf t` is strictly positive for all `t`. -/
theorem vrhpsAggStepsize_pos (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 ≤ μ) (hLf : 0 < Lf) (t : ℕ) :
    0 < vrhpsAggStepsize γ Lg μ Lf t := by
  rw [vrhpsAggStepsize_def]; exact reclemStepsize_pos hμ (vrhpsAggCheckL_pos γ Lg hLf) t

/-- For `0 ≤ μ` and `0 < Lf`, `vrhpsAggStepsize γ Lg μ Lf t ≤ (vrhpsAggCheckL γ Lg Lf)⁻¹`. -/
theorem vrhpsAggStepsize_le_inv (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 ≤ μ) (hLf : 0 < Lf) (t : ℕ) :
    vrhpsAggStepsize γ Lg μ Lf t ≤ (vrhpsAggCheckL γ Lg Lf)⁻¹ := by
  rw [vrhpsAggStepsize_def]; exact reclemStepsize_le_inv hμ (vrhpsAggCheckL_pos γ Lg hLf) t

/-- Nonnegative-real step-size schedule `vrhpsAggStepsizeNN` for `vrhpsTraj`. -/
def vrhpsAggStepsizeNN (γ Lg μ Lf : ℝ) (t : ℕ) : ℝ≥0 :=
  Real.toNNReal (vrhpsAggStepsize γ Lg μ Lf t)

/-- Defining formula for `vrhpsAggStepsizeNN`. -/
theorem vrhpsAggStepsizeNN_def (γ Lg μ Lf : ℝ) (t : ℕ) :
    vrhpsAggStepsizeNN γ Lg μ Lf t = Real.toNNReal (vrhpsAggStepsize γ Lg μ Lf t) := by rfl

/-- Real coercion of `vrhpsAggStepsizeNN` when `0 ≤ μ` and `0 < Lf`. -/
theorem coe_vrhpsAggStepsizeNN (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 ≤ μ) (hLf : 0 < Lf) (t : ℕ) :
    (vrhpsAggStepsizeNN γ Lg μ Lf t : ℝ) = vrhpsAggStepsize γ Lg μ Lf t := by
  rw [vrhpsAggStepsizeNN_def]; exact Real.coe_toNNReal _ (vrhpsAggStepsize_pos γ Lg hμ hLf t).le

/-- Positivity of `vrhpsAggStepsizeNN` when `0 ≤ μ` and `0 < Lf`. -/
theorem vrhpsAggStepsizeNN_pos (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 ≤ μ) (hLf : 0 < Lf) (t : ℕ) :
    0 < vrhpsAggStepsizeNN γ Lg μ Lf t :=
  NNReal.coe_pos.1
    ((coe_vrhpsAggStepsizeNN γ Lg hμ hLf t).symm ▸ vrhpsAggStepsize_pos γ Lg hμ hLf t)

end AggregateSchedule

/-! ### Section 2: Single-Step Lyapunov Contraction and Convergence Rates -/

section AggregateLyapunovAndRates

/-- **Single-step Lyapunov contraction under aggregate-only strong convexity:** when each `f_i` is
convex and `Lf`-smooth while `(n : ℝ)⁻¹ * ∑ i, f i z` is `μ`-strongly convex, for
`0 < η ≤ (vrhpsAggCheckL γ Lg Lf)⁻¹`, one stochastic step of VR-HPS contracts
`‖x - xStar‖ ^ 2 + η ^ 2 * vrhpsLyapunovPhi ...` by `1 - μ * η`. -/
theorem vrhpsStep_lyapunov_le_of_aggregate_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {μ Lf Lg γ : ℝ} (hLf : 0 < Lf) (hγ : 0 ≤ γ) {f : Fin n → H → ℝ}
    {df : Fin n → H → H} {h : H → EReal} {g : Fin m → H → ℝ} {dg : Fin m → H → H} {η : ℝ≥0}
    (hη : 0 < η) (hη_le : (η : ℝ) ≤ (vrhpsAggCheckL γ Lg Lf)⁻¹)
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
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
      (1 - μ * (η : ℝ)) * ‖state.1 - xStar‖ ^ 2 + (η : ℝ) ^ 2 * Φ state.2.1 state.2.2 := by
  intro pStep Φ
  have hLg : 0 ≤ Lg := (hg_smooth ⟨0, hm⟩).1
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  set x : H := state.1; set xBar : H := state.2.1; set yComp : Fin m → H := state.2.2
  set yAvg : H := (m : ℝ)⁻¹ • ∑ k : Fin m, yComp k
  set st' : Fin n × Fin m × Fin n → H × H × (Fin m → H) := vrhpsStep df h γ g dg η state
  set S : ℝ := ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal * ‖x - (st' ijb).1‖ ^ 2
  set Gx : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2
  have hprimal_pt (ijb : Fin n × Fin m × Fin n) : ‖(st' ijb).1 - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - (1 - (η : ℝ) * γ * Lg) * ‖(st' ijb).1 - x‖ ^ 2 +
        2 * (η : ℝ) * ⟪vrhpsGradEst df x xBar ijb.1 + yAvg - yComp ijb.2.1 + yStarComp ijb.2.1,
          xStar - x⟫_ℝ +
        2 * (η : ℝ) * ⟪vrhpsGradEst df x xBar ijb.1 + yAvg - yComp ijb.2.1 + yStarComp ijb.2.1,
          x - (st' ijb).1⟫_ℝ := by
    let j := ijb.2.1; let v := vrhpsGradEst df x xBar ijb.1
    let z := x - (η : ℝ) • v - (η : ℝ) • yAvg + (η : ℝ) • yComp j
    have h3pt := hingeProx_three_point_ineq hh_prop hh_conv hh_lsc hγ hη (hg_conv j) (hg_smooth j)
      hxStar_top x z
    dsimp only at h3pt; rw [(vrhpsStep_fst df h γ g dg η state ijb).symm] at h3pt
    have hw_top : h (st' ijb).1 ≠ ⊤ := h_vrhpsStep_ne_top hh_prop hh_conv hh_lsc hγ hη state ijb
    have hsub := penaltyComponent_toReal_sub_le_inner (hyStar_sub j) hw_top
    have hsplit :
        ⟪x - z, xStar - (st' ijb).1⟫_ℝ + (η : ℝ) * ⟪yStarComp j, xStar - (st' ijb).1⟫_ℝ =
          (η : ℝ) * ⟪v + yAvg - yComp j + yStarComp j, xStar - x⟫_ℝ +
            (η : ℝ) * ⟪v + yAvg - yComp j + yStarComp j, x - (st' ijb).1⟫_ℝ := by
      have hxz : x - z = (η : ℝ) • (v + yAvg - yComp j) := by dsimp only [z]; module
      have hdiff : xStar - (st' ijb).1 = (xStar - x) + (x - (st' ijb).1) := by abel
      rw [hxz, real_inner_smul_left, hdiff]; simp only [inner_add_right, inner_add_left]; ring
    dsimp only [v, j] at hsplit; nlinarith
  have hsum_primal : ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
        ‖(st' ijb).1 - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - (1 - (η : ℝ) * γ * Lg) * S +
        2 * (η : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪df i x - df i xStar, xStar - x⟫_ℝ) +
        2 * (η : ℝ) * (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          ⟪vrhpsGradEst df x xBar ijb.1 + yAvg - yComp ijb.2.1 + yStarComp ijb.2.1,
            x - (st' ijb).1⟫_ℝ) := by
    have hsum := Finset.sum_le_sum fun ijb (_ : ijb ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hprimal_pt ijb) (ENNReal.toReal_nonneg : 0 ≤ (pStep ijb).toReal)
    have hp1 : ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal = 1 := by
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel₀ hn_pos.ne'] using sum_vrhpsStepPMF_const_jb hn hm (fun _ : Fin n ↦ (1 : ℝ))
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      mul_left_comm (pStep _).toReal, ← Finset.mul_sum, hp1, one_mul, norm_sub_rev _ x] at hsum
    rwa [vrhps_gradEst_unbiased hn hm df hkkt x xBar yComp] at hsum
  have hdual := vrhps_yComp_step_sum_norm_sq_le hn hm df h γ g dg hη hkkt state
  dsimp only at hdual
  rw [sum_vrhpsStepPMF_const_jb hn hm (fun i : Fin n ↦
    ‖vrhpsGradEst df x xBar i - (n : ℝ)⁻¹ • ∑ k : Fin n, df k xStar‖ ^ 2)] at hdual
  have hchk := vrhps_checkpoint_rec hn df x xBar xStar
  have hpStep_chk : ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
        (4 * (η : ℝ) ^ 2 * ∑ i : Fin n, ‖df i (st' ijb).2.1 - df i xStar‖ ^ 2) =
      2 * (η : ℝ) ^ 2 * (2 * ((n : ℝ)⁻¹ * ∑ b : Fin n, ∑ i : Fin n,
        ‖df i (if b.val = 0 then x else xBar) - df i xStar‖ ^ 2)) := by
    have h1 := sum_vrhpsStepPMF_const_ij hn hm (fun b : Fin n ↦ 4 * (η : ℝ) ^ 2 *
      ∑ i : Fin n, ‖df i (if b.val = 0 then x else xBar) - df i xStar‖ ^ 2)
    simp only [st', vrhpsStep_snd_fst]; rw [h1, ← Finset.mul_sum]; ring
  have hinterp_avg : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪df i x - df i xStar, xStar - x⟫_ℝ ≤
      -(μ / 2) * ‖x - xStar‖ ^ 2 - (2 * Lf)⁻¹ * Gx := by
    have hf_agg_eq :
        (fun z ↦ ∑ i : Fin n, (@PMF.uniformFintype (Fin n) _ ⟨⟨0, hn⟩⟩ i).toReal * f i z) =
        (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z) := by
      ext z; simp_rw [@uniformFintype_fin_apply_toReal n ⟨⟨0, hn⟩⟩, ← Finset.mul_sum]
    have hinterp := aggregate_strongConvex_smooth_interpolation
      (@PMF.uniformFintype (Fin n) _ ⟨⟨0, hn⟩⟩) hLf
      hf_conv hf_smooth (hf_agg_eq.symm ▸ hf_agg_sc) (θ := 1 / 2) ⟨by norm_num, by norm_num⟩
      x xStar
    simp_rw [@uniformFintype_fin_apply_toReal n ⟨⟨0, hn⟩⟩, ← Finset.mul_sum] at hinterp
    have hneg : ∑ i : Fin n, ⟪df i x - df i xStar, xStar - x⟫_ℝ =
        -∑ i : Fin n, ⟪df i x - df i xStar, x - xStar⟫_ℝ := by
      simp_rw [← neg_sub x xStar, inner_neg_right, Finset.sum_neg_distrib]
    rw [hneg, mul_neg]; rw [show (1 - (1 / 2 : ℝ)) / Lf = (2 * Lf)⁻¹ by ring] at hinterp; linarith
  have hη_γLg : (η : ℝ) * γ * Lg ≤ 2⁻¹ := by
    have hmax : 2 * (γ * Lg) ≤ vrhpsAggCheckL γ Lg Lf := by
      rw [vrhpsAggCheckL_def]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    have h2 : (vrhpsAggCheckL γ Lg Lf)⁻¹ * (γ * Lg) ≤ 2⁻¹ :=
      (inv_mul_le_iff₀ (vrhpsAggCheckL_pos γ Lg hLf)).2 (by linarith)
    linarith [mul_le_mul_of_nonneg_right hη_le (mul_nonneg hγ hLg)]
  have hη_8Lf : 8 * (η : ℝ) ≤ Lf⁻¹ := by
    have hmax : 8 * Lf ≤ vrhpsAggCheckL γ Lg Lf := by
      rw [vrhpsAggCheckL_def]; linarith [le_max_right (γ * Lg) (4 * Lf)]
    have hm := mul_le_mul_of_nonneg_right (hη_le.trans (inv_anti₀ (by positivity) hmax))
      (by positivity : 0 ≤ 8 * Lf)
    rw [inv_mul_cancel₀ (by positivity : 8 * Lf ≠ 0)] at hm
    rw [inv_eq_one_div, le_div_iff₀ hLf]; linarith
  have hdrop1 : 0 ≤ 2⁻¹ * S - (η : ℝ) * γ * Lg * S := by
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    simpa [sub_mul] using mul_nonneg (by linarith : 0 ≤ 2⁻¹ - (η : ℝ) * γ * Lg) hS
  have hdrop2 : 0 ≤ 2 * (η : ℝ) * ((2 * Lf)⁻¹ * Gx) - 8 * (η : ℝ) ^ 2 * Gx := by
    have hGx : 0 ≤ Gx := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hnn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_8Lf hη_pos.le) hGx
    rw [show (η : ℝ) * Lf⁻¹ = 2 * (η : ℝ) * (2 * Lf)⁻¹ by field_simp [hLf.ne']] at hnn
    linarith [show (η : ℝ) * (8 * (η : ℝ)) * Gx = 8 * (η : ℝ) ^ 2 * Gx by ring]
  have hlyap_expand : ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
        (‖(st' ijb).1 - xStar‖ ^ 2 + (η : ℝ) ^ 2 * Φ (st' ijb).2.1 (st' ijb).2.2) =
      (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal * ‖(st' ijb).1 - xStar‖ ^ 2) +
        2 * (η : ℝ) ^ 2 * (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          ∑ j : Fin m, ‖(st' ijb).2.2 j - yStarComp j‖ ^ 2) +
        ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          (4 * (η : ℝ) ^ 2 * ∑ i : Fin n, ‖df i (st' ijb).2.1 - df i xStar‖ ^ 2) := by
    simp only [Φ, vrhpsLyapunovPhi_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ ↦ by ring))
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hlyap_expand, hpStep_chk]
  have hm_chk := mul_le_mul_of_nonneg_left hchk (by positivity : 0 ≤ 2 * (η : ℝ) ^ 2)
  rw [mul_add, mul_add] at hm_chk
  have hchk_gx : 2 * (η : ℝ) ^ 2 * ((4 / (n : ℝ)) * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2) =
      8 * (η : ℝ) ^ 2 * Gx := by dsimp only [Gx]; ring
  have hinterp_mul := mul_le_mul_of_nonneg_left hinterp_avg (by positivity : 0 ≤ 2 * (η : ℝ))
  rw [mul_sub] at hinterp_mul
  dsimp only [Φ, vrhpsLyapunovPhi_def]
  linarith [show (1 - (η : ℝ) * γ * Lg) * S = S - (η : ℝ) * γ * Lg * S by ring,
    show (1 - μ * (η : ℝ)) * ‖x - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 + 2 * (η : ℝ) * (-(μ / 2) * ‖x - xStar‖ ^ 2) by ring,
    show (η : ℝ) ^ 2 * (2 * ∑ j : Fin m, ‖yComp j - yStarComp j‖ ^ 2 +
        4 * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2) =
      2 * (η : ℝ) ^ 2 * ∑ j : Fin m, ‖yComp j - yStarComp j‖ ^ 2 +
        2 * (η : ℝ) ^ 2 * (2 * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2) by ring]

/-- Explicit convergence-rate numerator constant under aggregate-only strong convexity:
`(4 * Ľ_agg ^ 2 / μ ^ 2) * (Bx + 2 * (m * By + 2 * n * Lf ^ 2 * Bx) / Ľ_agg ^ 2)`. -/
def vrhpsAggRateConst (γ Lg μ Lf Bx By : ℝ) (n m : ℕ) : ℝ :=
  (4 * (vrhpsAggCheckL γ Lg Lf) ^ 2 / μ ^ 2) *
    (Bx + 2 * ((m : ℝ) * By + 2 * (n : ℝ) * Lf ^ 2 * Bx) / (vrhpsAggCheckL γ Lg Lf) ^ 2)

/-- Defining formula for `vrhpsAggRateConst`. -/
theorem vrhpsAggRateConst_def (γ Lg μ Lf Bx By : ℝ) (n m : ℕ) :
    vrhpsAggRateConst γ Lg μ Lf Bx By n m =
      (4 * (vrhpsAggCheckL γ Lg Lf) ^ 2 / μ ^ 2) *
        (Bx + 2 * ((m : ℝ) * By + 2 * (n : ℝ) * Lf ^ 2 * Bx) /
          (vrhpsAggCheckL γ Lg Lf) ^ 2) := by rfl

/-- `vrhpsAggRateConst` is nonnegative whenever `0 < μ`, `0 < Lf`, `0 ≤ Bx`, and `0 ≤ By`. -/
theorem vrhpsAggRateConst_nonneg (γ Lg : ℝ) {μ Lf Bx By : ℝ}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hBx : 0 ≤ Bx) (hBy : 0 ≤ By) (n m : ℕ) :
    0 ≤ vrhpsAggRateConst γ Lg μ Lf Bx By n m := by
  rw [vrhpsAggRateConst_def]; have hchk := vrhpsAggCheckL_pos γ Lg hLf; positivity

/-- **Multi-step convergence rate of VR-HPS under aggregate-only strong convexity:** when each
`f_i` is convex and `Lf`-smooth and `(n : ℝ)⁻¹ * ∑ i, f i z` is `μ`-strongly convex with
`μ ≤ 16 * Lf`, VR-HPS with `vrhpsAggStepsizeNN γ Lg μ Lf` attains the
`O((m^2 + m + n) / T^2)` rate. -/
theorem vrhps_expected_sq_dist_le_of_aggregate_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {μ Lf Lg γ Bx By : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ 16 * Lf)
    (hγ : 0 ≤ γ) {f : Fin n → H → ℝ} {df : Fin n → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} (hf_conv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {x₁ y₁ xStar : H} (hxStar_top : h xStar ≠ ⊤) {yStarComp : Fin m → H}
    (hyStar_sub : ∀ j : Fin m,
      yStarComp j ∈ TauCeti.subdifferential (innerₗ H) (penaltyComponent h γ g j) xStar)
    (hkkt : (n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j = 0)
    (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hy₁_bound : ∀ j : Fin m, ‖y₁ - yStarComp j‖ ^ 2 ≤ By) {T : ℕ} (hT : 1 ≤ T) :
    let pStep := vrhpsStepPMF hn hm
    let η := vrhpsAggStepsizeNN γ Lg μ Lf
    let st := vrhpsTraj df h γ g dg η x₁ x₁ (fun _ ↦ y₁)
    ∫ ω, ‖(st (T - 1) ω).1 - xStar‖ ^ 2 ∂Measure.pi (fun _ : Fin (T - 1) ↦ pStep.toMeasure) ≤
      (4 * (vrhpsAggCheckL γ Lg Lf) ^ 2 / (μ ^ 2 * (T : ℝ) ^ 2)) *
        (Bx + 2 * ((m : ℝ) * By + 2 * (n : ℝ) * Lf ^ 2 * Bx) /
          (vrhpsAggCheckL γ Lg Lf) ^ 2) := by
  intro pStep η st
  have hLg : 0 ≤ Lg := (hg_smooth ⟨0, hm⟩).1
  set L : ℝ := vrhpsAggCheckL γ Lg Lf
  have hL_pos : 0 < L := vrhpsAggCheckL_pos γ Lg hLf
  have haL : μ ≤ 2 * L := by
    dsimp only [L]; rw [vrhpsAggCheckL_def]; linarith [le_max_right (γ * Lg) (4 * Lf)]
  set Φ := vrhpsLyapunovPhi df xStar yStarComp
  set X : ℕ → ℝ := fun t ↦ ∫ ω, ‖(st (t - 1) ω).1 - xStar‖ ^ 2
    ∂Measure.pi (fun _ : Fin (t - 1) ↦ pStep.toMeasure)
  set Y : ℕ → ℝ := fun t ↦ ∫ ω, Φ (st (t - 1) ω).2.1 (st (t - 1) ω).2.2
    ∂Measure.pi (fun _ : Fin (t - 1) ↦ pStep.toMeasure)
  have hnn_int {F : H × H × (Fin m → H) → ℝ} (hF : ∀ s, 0 ≤ F s) (t : ℕ) :
      0 ≤ ∫ ω, F (st (t - 1) ω) ∂Measure.pi (fun _ : Fin (t - 1) ↦ pStep.toMeasure) := by
    rw [integral_pi_toMeasure_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (hF _)
  have hX_nn (t : ℕ) : 0 ≤ X t :=
    hnn_int (F := fun s ↦ ‖s.1 - xStar‖ ^ 2) (fun _ ↦ sq_nonneg _) t
  have hY_nn : 0 ≤ Y T :=
    hnn_int (F := fun s ↦ Φ s.2.1 s.2.2) (fun _ ↦ vrhpsLyapunovPhi_nonneg _ _ _ _ _) T
  have hrec (t : ℕ) (ht1 : 1 ≤ t) (_ : t < T) :
      X (t + 1) + (reclemStepsize μ L t) ^ 2 * Y (t + 1) ≤
        (1 - μ * reclemStepsize μ L t) * X t + (reclemStepsize μ L t) ^ 2 * Y t := by
    set k : ℕ := t - 1; have hk_succ : k + 1 = t := Nat.sub_add_cancel ht1
    have hη_eq : (η t : ℝ) = reclemStepsize μ L t := by
      dsimp only [η, L]; rw [coe_vrhpsAggStepsizeNN γ Lg hμ.le hLf t, vrhpsAggStepsize_def]
    have hη_pos : 0 < η t := vrhpsAggStepsizeNN_pos γ Lg hμ.le hLf t
    have hη_le : (η t : ℝ) ≤ L⁻¹ := hη_eq ▸ reclemStepsize_le_inv hμ.le hL_pos t
    set stepFn : (Fin k → Fin n × Fin m × Fin n) → Fin n × Fin m × Fin n →
        H × H × (Fin m → H) := fun ω ijb ↦ vrhpsStep df h γ g dg (η (k + 1)) (st k ω) ijb
    have hX_succ : X (t + 1) = ∫ ω, ∑ ijb : Fin n × Fin m × Fin n,
        (pStep ijb).toReal * ‖(stepFn ω ijb).1 - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin k ↦ pStep.toMeasure) := by
      dsimp only [X]; rw [Nat.add_sub_cancel t 1, ← hk_succ, integral_pi_toMeasure_succ]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        Finset.sum_congr rfl fun ijb _ ↦ by simp [st, stepFn])
    have hY_succ : Y (t + 1) = ∫ ω, ∑ ijb : Fin n × Fin m × Fin n,
        (pStep ijb).toReal * Φ (stepFn ω ijb).2.1 (stepFn ω ijb).2.2
        ∂Measure.pi (fun _ : Fin k ↦ pStep.toMeasure) := by
      dsimp only [Y]; rw [Nat.add_sub_cancel t 1, ← hk_succ, integral_pi_toMeasure_succ]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        Finset.sum_congr rfl fun ijb _ ↦ by simp [st, stepFn])
    have hstep_ω (ω : Fin k → Fin n × Fin m × Fin n) :
        (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal * ‖(stepFn ω ijb).1 - xStar‖ ^ 2) +
          (η (k + 1) : ℝ) ^ 2 * (∑ ijb : Fin n × Fin m × Fin n,
            (pStep ijb).toReal * Φ (stepFn ω ijb).2.1 (stepFn ω ijb).2.2) ≤
          (1 - μ * (η (k + 1) : ℝ)) * ‖(st k ω).1 - xStar‖ ^ 2 +
            (η (k + 1) : ℝ) ^ 2 * Φ (st k ω).2.1 (st k ω).2.2 := by
      have h0 := vrhpsStep_lyapunov_le_of_aggregate_strongConvexOn hn hm hLf hγ
        (hk_succ ▸ hη_pos) (hk_succ ▸ hη_le) hf_conv hf_smooth hf_agg_sc hh_prop hh_conv hh_lsc
        hg_conv hg_smooth hxStar_top hyStar_sub hkkt (st k ω)
      simpa only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm] using h0
    have hmono := integral_pi_toMeasure_mono pStep k hstep_ω
    have hXt : (∫ ω, ‖(st k ω).1 - xStar‖ ^ 2
      ∂Measure.pi (fun _ : Fin k ↦ pStep.toMeasure)) = X t := rfl
    have hYt : (∫ ω, Φ (st k ω).2.1 (st k ω).2.2
      ∂Measure.pi (fun _ : Fin k ↦ pStep.toMeasure)) = Y t := rfl
    rwa [integral_pi_toMeasure_add, integral_pi_toMeasure_const_mul, integral_pi_toMeasure_add,
      integral_pi_toMeasure_const_mul, integral_pi_toMeasure_const_mul, ← hX_succ, ← hY_succ,
      hXt, hYt, hk_succ, hη_eq] at hmono
  have hrec_bound := reclem_bound_zero_B hμ hL_pos haL hT (fun t _ _ ↦ hX_nn t) hY_nn hrec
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
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) ((hf_smooth i).2.2 x₁ xStar) 2, sq_nonneg Lf]
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    linarith
  exact hrec_bound.trans (mul_le_mul_of_nonneg_left
    (add_le_add hX1 (div_le_div_of_nonneg_right hY1 (sq_nonneg L))) (by positivity))

/-- **Slater-condition instantiation of VR-HPS under aggregate-only strong convexity:** under
Slater's condition (`g j xTil ≤ -ν < 0` with optimality gap `≤ Btilde`), setting
`γ = vrhpsPenaltyParam m Btilde ν = 2 * m * Btilde / ν` yields dual KKT subgradients via
`exists_kkt_penaltyComponent_subgradients_slater` and establishes the `O((m^2 + m + n) / T^2)` rate.
-/
theorem vrhps_expected_sq_dist_le_of_slater_of_aggregate_strongConvexOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) {μ Lf Lg ν Btilde Bx By : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ 16 * Lf)
    (hν : 0 < ν) (hBtilde : 0 ≤ Btilde) {f : Fin n → H → ℝ} {df : Fin n → H → H}
    {h : H → EReal} {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xTil xStar x₁ y₁ : H} (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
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
    let η := vrhpsAggStepsizeNN γ Lg μ Lf
    let st := vrhpsTraj df h γ g dg η x₁ x₁ (fun _ ↦ y₁)
    ∫ ω, ‖(st (T - 1) ω).1 - xStar‖ ^ 2 ∂Measure.pi (fun _ : Fin (T - 1) ↦ pStep.toMeasure) ≤
      vrhpsAggRateConst γ Lg μ Lf Bx By n m / (T : ℝ) ^ 2 := by
  intro γ pStep η st
  let fAvg : H → ℝ := fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z
  let dfAvg : H → H := fun z ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, df i z
  have hfAvg_conv : ConvexOn ℝ univ fAvg := strongConvexOn_zero.1 (hf_agg_sc.mono hμ.le)
  have hdfAvg : HasFDerivAt fAvg (innerSL ℝ (dfAvg xStar)) xStar := by
    refine ((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (hf_smooth i).hasFDerivAt xStar).const_mul (n : ℝ)⁻¹).congr_fderiv ?_
    ext v; simp only [dfAvg, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, sum_inner]
  obtain ⟨lamStar, hlam_nn, hcompl, hlam_sum, hvh, hy_sub, hkkt⟩ :=
    exists_kkt_penaltyComponent_subgradients_slater hm hfAvg_conv hh_prop hh_conv hg_conv hν
      hxTil_top hxTil_slater hxStar_feas hxStar_top hmin hgap
      (mul_div_le_vrhpsPenaltyParam m hBtilde hν) hdfAvg (fun j ↦ (hg_smooth j).hasFDerivAt xStar)
  have hmain := vrhps_expected_sq_dist_le_of_aggregate_strongConvexOn hn hm hμ hLf hμLf
    (vrhpsPenaltyParam_nonneg m hBtilde hν.le) hf_conv hf_smooth hf_agg_sc hh_prop hh_conv hh_lsc
    hg_conv hg_smooth hxStar_top hy_sub hkkt hx₁_bound
    (hy₁_bound lamStar hlam_nn hcompl hlam_sum hvh) hT
  rw [vrhpsAggRateConst_def]; convert hmain using 1; ring

/-- **SFO complexity of VR-HPS with fixed KKT dual subgradients under aggregate-only strong
convexity:** for any `0 ≤ γ`, KKT family `yStarComp j ∈ ∂φ_j(xStar)`, and `0 < ε`, setting
`T = max 1 (Nat.ceil (Real.sqrt (vrhpsAggRateConst γ Lg μ Lf Bx By n m / ε)))` achieves
`𝔼[‖x_T - xStar‖ ^ 2] ≤ ε` and SFO count `n + 3 * (T - 1) = O(n + (γ + √(m + n)) / √ε)`. -/
theorem vrhps_sfo_complexity_of_kkt_of_aggregate_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {μ Lf Lg γ Bx By ε : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ 16 * Lf)
    (hγ : 0 ≤ γ) (hBx : 0 ≤ Bx) (hBy : 0 ≤ By) (hε : 0 < ε)
    {f : Fin n → H → ℝ} {df : Fin n → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} (hf_conv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {x₁ y₁ xStar : H} (hxStar_top : h xStar ≠ ⊤) {yStarComp : Fin m → H}
    (hyStar_sub : ∀ j : Fin m,
      yStarComp j ∈ TauCeti.subdifferential (innerₗ H) (penaltyComponent h γ g j) xStar)
    (hkkt : (n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j = 0)
    (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hy₁_bound : ∀ j : Fin m, ‖y₁ - yStarComp j‖ ^ 2 ≤ By) :
    let C := vrhpsAggRateConst γ Lg μ Lf Bx By n m
    let T := max 1 (Nat.ceil (Real.sqrt (C / ε)))
    let pStep := vrhpsStepPMF hn hm
    let η := vrhpsAggStepsizeNN γ Lg μ Lf
    let st := vrhpsTraj df h γ g dg η x₁ x₁ (fun _ ↦ y₁)
    (∫ ω, ‖(st (T - 1) ω).1 - xStar‖ ^ 2 ∂Measure.pi (fun _ : Fin (T - 1) ↦ pStep.toMeasure) ≤ ε) ∧
      ((n : ℝ) + 3 * ((T - 1 : ℕ) : ℝ) ≤
        (n : ℝ) + (12 * γ * Lg * Real.sqrt Bx / μ +
          (6 * Real.sqrt (2 * By + 4 * Lf ^ 2 * Bx) / μ) * Real.sqrt ((m : ℝ) + (n : ℝ)) +
          48 * Lf * Real.sqrt Bx / μ) / Real.sqrt ε + 6) := by
  intro C T pStep η st
  have hLg : 0 ≤ Lg := (hg_smooth ⟨0, hm⟩).1
  have hT_ge1 : 1 ≤ T := le_max_left 1 _
  have hC_nn : 0 ≤ C := vrhpsAggRateConst_nonneg γ Lg hμ hLf hBx hBy n m
  have hT_sqrt : Real.sqrt (C / ε) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
  refine ⟨?_, ?_⟩
  · have hrate := vrhps_expected_sq_dist_le_of_aggregate_strongConvexOn hn hm hμ hLf hμLf hγ
      hf_conv hf_smooth hf_agg_sc hh_prop hh_conv hh_lsc hg_conv hg_smooth hxStar_top hyStar_sub
      hkkt hx₁_bound hy₁_bound hT_ge1
    have hrate' :
        ∫ ω, ‖(st (T - 1) ω).1 - xStar‖ ^ 2 ∂Measure.pi (fun _ : Fin (T - 1) ↦ pStep.toMeasure) ≤
          C / (T : ℝ) ^ 2 := by
      dsimp only [C, vrhpsAggRateConst]; convert hrate using 1; ring
    exact hrate'.trans (div_sq_le_of_ge hε hC_nn hT_ge1 hT_sqrt)
  · set L := vrhpsAggCheckL γ Lg Lf
    set M := 2 * (m : ℝ) * By + 4 * (n : ℝ) * Lf ^ 2 * Bx
    have hL_pos : 0 < L := vrhpsAggCheckL_pos γ Lg hLf
    have hC_rew : C = (2 / μ) ^ 2 * (L ^ 2 * Bx + M) := by
      dsimp only [C]; rw [vrhpsAggRateConst_def]; dsimp only [L, M]
      field_simp [(vrhpsAggCheckL_pos γ Lg hLf).ne', hμ.ne']; ring
    have hsqrt_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
        Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := Real.sqrt_le_iff.2 ⟨by positivity, by
      nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v]⟩
    have hsqrt_C : Real.sqrt C ≤ (2 / μ) * (L * Real.sqrt Bx +
        Real.sqrt (2 * By + 4 * Lf ^ 2 * Bx) * Real.sqrt ((m : ℝ) + (n : ℝ))) := by
      rw [hC_rew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hadd1 := hsqrt_add (by positivity : 0 ≤ L ^ 2 * Bx) (by positivity : 0 ≤ M)
      have hterm1 : Real.sqrt (L ^ 2 * Bx) = L * Real.sqrt Bx := by
        rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL_pos.le]
      have hle : M ≤ (2 * By + 4 * Lf ^ 2 * Bx) * ((m : ℝ) + (n : ℝ)) := by
        dsimp only [M]
        nlinarith [mul_nonneg (Nat.cast_nonneg n) hBy, mul_nonneg (Nat.cast_nonneg m)
          (mul_nonneg (sq_nonneg Lf) hBx)]
      have hterm2 := (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_mul (by positivity) _)
      linarith
    have hL_ub : L ≤ 2 * γ * Lg + 8 * Lf := by
      dsimp only [L]; rw [vrhpsAggCheckL_def]
      have hm_le : max (γ * Lg) (4 * Lf) ≤ γ * Lg + 4 * Lf :=
        max_le (le_add_of_le_of_nonneg le_rfl (by positivity))
          (le_add_of_nonneg_of_le (by positivity) le_rfl)
      linarith [mul_le_mul_of_nonneg_left hm_le (by norm_num : (0 : ℝ) ≤ 2)]
    have hT_ub : ((T - 1 : ℕ) : ℝ) ≤ Real.sqrt C / Real.sqrt ε + 2 := by
      have hsub_le : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (Nat.sub_le T 1)
      have hceil_le : (T : ℝ) ≤ Real.sqrt C / Real.sqrt ε + 2 := by
        dsimp only [T]; rw [← Real.sqrt_div hC_nn]
        rcases le_total (Nat.ceil (Real.sqrt (C / ε))) 1 with h1 | h1
        · rw [max_eq_left h1, Nat.cast_one]; linarith [Real.sqrt_nonneg (C / ε)]
        · rw [max_eq_right h1]; linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (C / ε))]
      linarith
    have hdiv_ub : 3 * (Real.sqrt C / Real.sqrt ε) ≤
        (12 * γ * Lg * Real.sqrt Bx / μ +
          (6 * Real.sqrt (2 * By + 4 * Lf ^ 2 * Bx) / μ) * Real.sqrt ((m : ℝ) + (n : ℝ)) +
          48 * Lf * Real.sqrt Bx / μ) / Real.sqrt ε := by
      rw [show 3 * (Real.sqrt C / Real.sqrt ε) = (3 * Real.sqrt C) / Real.sqrt ε by ring]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_pos.2 hε).le
      have h1 := mul_le_mul_of_nonneg_left hsqrt_C (by norm_num : (0 : ℝ) ≤ 3)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL_ub (Real.sqrt_nonneg Bx))
        (by positivity : 0 ≤ 3 * (2 / μ))
      linarith [show 3 * (2 / μ) * ((2 * γ * Lg + 8 * Lf) * Real.sqrt Bx +
            Real.sqrt (2 * By + 4 * Lf ^ 2 * Bx) * Real.sqrt ((m : ℝ) + (n : ℝ))) =
          12 * γ * Lg * Real.sqrt Bx / μ +
            (6 * Real.sqrt (2 * By + 4 * Lf ^ 2 * Bx) / μ) * Real.sqrt ((m : ℝ) + (n : ℝ)) +
            48 * Lf * Real.sqrt Bx / μ by ring]
    linarith

/-- **SFO complexity of VR-HPS under aggregate-only strong convexity
(`O(n + (m + √(m + n)) / √ε)`):** with `γ = vrhpsPenaltyParam m Btilde ν = 2 * m * Btilde / ν` and
`T = max 1 (Nat.ceil (Real.sqrt (vrhpsAggRateConst γ Lg μ Lf Bx By n m / ε)))`, the output `x_T`
satisfies `𝔼[‖x_T - xStar‖ ^ 2] ≤ ε` and the expected SFO count `n + 3 * (T - 1)` is bounded by
`n + (C₁ * m + C₂ * √(m + n) + C₃) / √ε + 6`. -/
theorem vrhps_sfo_complexity_of_aggregate_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {μ Lf Lg ν Btilde Bx By ε : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ 16 * Lf)
    (hν : 0 < ν) (hBtilde : 0 ≤ Btilde) (hBx : 0 ≤ Bx) (hBy : 0 ≤ By)
    (hε : 0 < ε) {f : Fin n → H → ℝ} {df : Fin n → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} (hf_conv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xTil xStar x₁ y₁ : H} (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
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
    let C := vrhpsAggRateConst γ Lg μ Lf Bx By n m
    let T := max 1 (Nat.ceil (Real.sqrt (C / ε)))
    let pStep := vrhpsStepPMF hn hm
    let η := vrhpsAggStepsizeNN γ Lg μ Lf
    let st := vrhpsTraj df h γ g dg η x₁ x₁ (fun _ ↦ y₁)
    (∫ ω, ‖(st (T - 1) ω).1 - xStar‖ ^ 2 ∂Measure.pi (fun _ : Fin (T - 1) ↦ pStep.toMeasure) ≤ ε) ∧
      ((n : ℝ) + 3 * ((T - 1 : ℕ) : ℝ) ≤
        (n : ℝ) + ((24 * Btilde * Lg * Real.sqrt Bx / (μ * ν)) * (m : ℝ) +
          (6 * Real.sqrt (2 * By + 4 * Lf ^ 2 * Bx) / μ) * Real.sqrt ((m : ℝ) + (n : ℝ)) +
          48 * Lf * Real.sqrt Bx / μ) / Real.sqrt ε + 6) := by
  intro γ C T pStep η st
  let fAvg : H → ℝ := fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z
  let dfAvg : H → H := fun z ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, df i z
  have hfAvg_conv : ConvexOn ℝ univ fAvg := strongConvexOn_zero.1 (hf_agg_sc.mono hμ.le)
  have hdfAvg : HasFDerivAt fAvg (innerSL ℝ (dfAvg xStar)) xStar := by
    refine ((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (hf_smooth i).hasFDerivAt xStar).const_mul (n : ℝ)⁻¹).congr_fderiv ?_
    ext v; simp only [dfAvg, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, sum_inner]
  obtain ⟨lamStar, hlam_nn, hcompl, hlam_sum, hvh, hy_sub, hkkt⟩ :=
    exists_kkt_penaltyComponent_subgradients_slater hm hfAvg_conv hh_prop hh_conv hg_conv hν
      hxTil_top hxTil_slater hxStar_feas hxStar_top hmin hgap
      (mul_div_le_vrhpsPenaltyParam m hBtilde hν) hdfAvg (fun j ↦ (hg_smooth j).hasFDerivAt xStar)
  have hmain := vrhps_sfo_complexity_of_kkt_of_aggregate_strongConvexOn hn hm hμ hLf hμLf
    (vrhpsPenaltyParam_nonneg m hBtilde hν.le) hBx hBy hε hf_conv hf_smooth hf_agg_sc hh_prop
    hh_conv hh_lsc hg_conv hg_smooth hxStar_top hy_sub hkkt hx₁_bound
    (hy₁_bound lamStar hlam_nn hcompl hlam_sum hvh)
  refine ⟨hmain.1, hmain.2.trans_eq ?_⟩
  rw [vrhpsPenaltyParam_def]; ring_nf

end AggregateLyapunovAndRates

end Papers.arxiv_2512_13017

end
