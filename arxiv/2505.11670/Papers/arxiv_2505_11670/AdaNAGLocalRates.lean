module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaewook J. Suh, Shiqian Ma, "An Adaptive
   and Parameter-Free Nesterov's Accelerated Gradient Method for Convex Optimization",
   arXiv:2505.11670, https://arxiv.org/abs/2505.11670v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11670.AdaNAGLocal
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Boundedness and Convergence Rates of Relaxed AdaNAG on Locally Smooth Functions

Formalizes iterate boundedness (`prop:adanag_boundedness_locally`, `prop:adanag_boundedness`),
step-size lower bounds (`lemma:stepsize_lowerbound_locally_smooth`,
`lemma:stepsize_constant_lowerbound_locally_smooth`), and the repaired locally smooth convergence
results (`prop:adanag_local_smooth`, `thm:adanag_local_smooth`) from Appendix B.3
(`appendix/appendix_sec4_adanag_additional.tex`, lines 90–408) of Suh and Ma
(`arXiv:2505.11670v1`) on real inner product spaces:

* `adaNAGRadiusSeq`, `adaNAGRelaxed_boundedness_locally`: radius sequence `R_k`, finite limit
  `Rbar ≥ 0`, and iterate boundedness `x_k ∈ closedBall xStar Rbar` for relaxed AdaNAG
  (`3 ≤ N`, `0 < ε`).
* `adaNAG_boundedness`: iterate boundedness of unrelaxed AdaNAG for globally `L`-smooth convex
  functions (`prop:adanag_boundedness`).
* `adaNAGLocalRegion`, `adaNAGRelaxed_stepsize_lowerbound`,
  `adaNAGRelaxed_stepsize_constant_lowerbound`,
  `adaNAGRelaxed_stepsize_constant_lowerbound_proper`: repaired step-size lower bounds using
  `adaNAGConstTight = α₁² α₂ / (α₂ + α₁²)` for all `k ≥ 1`.
* `AdaNAGRates`, `adaNAGRelaxed_local_smooth*`, `adaNAG_thm_local_smooth*`: repaired
  `O(L / k^2)` and `O(L^2 / k^3)` rates (`6.375, 25.5, 163, 1956` and `adaNAGRExact` /
  `adaNAGRRep`) in both space-general and `[ProperSpace E]` forms.

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

open Asymptotics Filter Finset Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2505_11670

section NormedRadius

variable {E : Type*} [NormedAddCommGroup E]

/-- Monotone radius sequence `R_k = √(2 * V_{-1}) + ∑_{i=0}^{k-1} s_i ‖g (x_i)‖` from
`prop:adanag_boundedness_locally` (the source paper's display at
`appendix_sec4_adanag_additional.tex:264` has a typographical subscript `s_k` inside the sum,
whereas lines 286 and 296 of the proof use `s_i` and `R_k + s_k ‖g x_k‖ = R_{k+1}`). -/
def adaNAGRadiusSeq (g : E → E) (x₀ xStar : E) (s₀ : ℝ) (x : ℕ → E) (s : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * adaNAGLyapM1 g x₀ s₀ xStar) + ∑ i ∈ Finset.range k, s i * ‖g (x i)‖

/-- Definitional unfolding of `adaNAGRadiusSeq`. -/
theorem adaNAGRadiusSeq_def (g : E → E) (x₀ xStar : E) (s₀ : ℝ) (x : ℕ → E) (s : ℕ → ℝ) (k : ℕ) :
    adaNAGRadiusSeq g x₀ xStar s₀ x s k =
      Real.sqrt (2 * adaNAGLyapM1 g x₀ s₀ xStar) + ∑ i ∈ Finset.range k, s i * ‖g (x i)‖ := by rfl

/-- At `k = 0`, `adaNAGRadiusSeq ... 0 = √(2 * V_{-1})`. -/
@[simp] theorem adaNAGRadiusSeq_zero (g : E → E) (x₀ xStar : E) (s₀ : ℝ) (x : ℕ → E)
    (s : ℕ → ℝ) :
    adaNAGRadiusSeq g x₀ xStar s₀ x s 0 = Real.sqrt (2 * adaNAGLyapM1 g x₀ s₀ xStar) := by
  simp [adaNAGRadiusSeq_def]

/-- Step recurrence `R_{k+1} = R_k + s_k ‖g (x_k)‖`. -/
theorem adaNAGRadiusSeq_succ (g : E → E) (x₀ xStar : E) (s₀ : ℝ) (x : ℕ → E) (s : ℕ → ℝ)
    (k : ℕ) :
    adaNAGRadiusSeq g x₀ xStar s₀ x s (k + 1) =
      adaNAGRadiusSeq g x₀ xStar s₀ x s k + s k * ‖g (x k)‖ := by
  rw [adaNAGRadiusSeq_def, adaNAGRadiusSeq_def, Finset.sum_range_succ, add_assoc]

private theorem norm_x0_sq_le_two_lyapM1 (g : E → E) (x₀ xStar : E) (s₀ : ℝ) :
    ‖x₀ - xStar‖ ^ 2 ≤ 2 * adaNAGLyapM1 g x₀ s₀ xStar := by
  rw [adaNAGLyapM1_def]
  have hsum : 0 < alphaTilde0 + alphaSeq 0 :=
    add_pos (lt_trans (by norm_num) alphaTilde0_bounds.1) (alphaSeq_pos 0)
  have ha0 := alphaSeq_pos 0; have hth2 := thetaSeq_pos 2
  have hnn : 0 ≤ s₀ ^ 2 * (alphaTilde0 + alphaSeq 0) * alphaSeq 0 * thetaSeq 2 ^ 2 * ‖g x₀‖ ^ 2 :=
    by positivity
  linarith

end NormedRadius

section Boundedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem summable_of_shift_nonneg {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hshift : Summable (fun i : ℕ ↦ u (i + 1))) : Summable u := by
  refine summable_of_sum_range_le hu (c := u 0 + ∑' i, u (i + 1)) fun n ↦ ?_
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact add_nonneg (hu 0) (tsum_nonneg fun i ↦ hu (i + 1))
  | succ m =>
    rw [Finset.sum_range_succ', add_comm]
    exact add_le_add_right (hshift.sum_le_tsum (Finset.range m) fun i _ ↦ hu (i + 1)) (u 0)

private theorem boundedness_of_summable_sq_mul {g : E → E} {x₀ xStar : E} {s₀ : ℝ}
    {x z : ℕ → E} {s : ℕ → ℝ}
    (hx0 : x 0 = x₀) (hs_pos : ∀ k, 0 < s k)
    (hx_succ : ∀ k, x (k + 1) =
      (1 - 1 / thetaSeq (k + 3)) • (x k - s k • g (x k)) +
        (1 / thetaSeq (k + 3)) • z (k + 1))
    (hz_bd : ∀ k, ‖z (k + 1) - xStar‖ ^ 2 ≤ 2 * adaNAGLyapM1 g x₀ s₀ xStar)
    (hsum_sq : Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ 2 * s (i + 1) ^ 2 * ‖g (x (i + 1))‖ ^ 2)) :
    ∃ Rbar ≥ 0,
      Tendsto (adaNAGRadiusSeq g x₀ xStar s₀ x s) atTop (𝓝 Rbar) ∧
      ∀ k : ℕ, x k ∈ closedBall xStar Rbar := by
  have hsum_inv : Summable (fun i : ℕ ↦ 1 / ((i : ℝ) + 1) ^ 2) := by
    have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    exact (hbase.comp_injective (add_left_injective (1 : ℕ))).congr fun i ↦ by simp [one_div]
  have hsum_shift : Summable (fun i : ℕ ↦ s (i + 1) * ‖g (x (i + 1))‖) := by
    have hdom : Summable (fun i : ℕ ↦
        (1 / 2 : ℝ) * (1 / ((i : ℝ) + 1) ^ 2 +
          ((i : ℝ) + 1) ^ 2 * s (i + 1) ^ 2 * ‖g (x (i + 1))‖ ^ 2)) :=
      (hsum_inv.add hsum_sq).mul_left (1 / 2 : ℝ)
    refine hdom.of_nonneg_of_le
        (fun i ↦ mul_nonneg (hs_pos (i + 1)).le (norm_nonneg _)) fun i ↦ ?_
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    set a : ℝ := 1 / ((i : ℝ) + 1); set b : ℝ := ((i : ℝ) + 1) * s (i + 1) * ‖g (x (i + 1))‖
    have hab : a * b = s (i + 1) * ‖g (x (i + 1))‖ := by dsimp [a, b]; field_simp [hi.ne']
    have ha2 : a ^ 2 = 1 / ((i : ℝ) + 1) ^ 2 := by dsimp [a]; field_simp [hi.ne']
    have hb2 : b ^ 2 = ((i : ℝ) + 1) ^ 2 * s (i + 1) ^ 2 * ‖g (x (i + 1))‖ ^ 2 := by
      dsimp [b]; ring
    nlinarith [sq_nonneg (a - b)]
  have hu_nn : ∀ i : ℕ, 0 ≤ s i * ‖g (x i)‖ := fun i ↦ mul_nonneg (hs_pos i).le (norm_nonneg _)
  have hsum : Summable (fun i : ℕ ↦ s i * ‖g (x i)‖) := summable_of_shift_nonneg hu_nn hsum_shift
  let Rbar : ℝ := Real.sqrt (2 * adaNAGLyapM1 g x₀ s₀ xStar) + ∑' i, s i * ‖g (x i)‖
  have hRbar_nn : 0 ≤ Rbar := add_nonneg (Real.sqrt_nonneg _) (tsum_nonneg hu_nn)
  have htend : Tendsto (adaNAGRadiusSeq g x₀ xStar s₀ x s) atTop (𝓝 Rbar) := by
    have ht := (hasSum_iff_tendsto_nat_of_nonneg hu_nn (∑' i, s i * ‖g (x i)‖)).mp hsum.hasSum
    exact tendsto_const_nhds.add ht
  have hx_Rk : ∀ k : ℕ, x k ∈ closedBall xStar (adaNAGRadiusSeq g x₀ xStar s₀ x s k) := by
    intro k
    induction k with
    | zero =>
      rw [mem_closedBall_iff_norm, hx0, adaNAGRadiusSeq_zero]
      exact Real.le_sqrt_of_sq_le (norm_x0_sq_le_two_lyapM1 g x₀ xStar s₀)
    | succ m ih =>
      rw [mem_closedBall_iff_norm] at ih ⊢
      have hy_bd : ‖(x m - s m • g (x m)) - xStar‖ ≤
          adaNAGRadiusSeq g x₀ xStar s₀ x s (m + 1) := by
        rw [adaNAGRadiusSeq_succ, show (x m - s m • g (x m)) - xStar =
          (x m - xStar) - s m • g (x m) by abel]
        have htr := norm_sub_le (x m - xStar) (s m • g (x m))
        rw [norm_smul, Real.norm_of_nonneg (hs_pos m).le] at htr; linarith
      have hz_Rk : ‖z (m + 1) - xStar‖ ≤ adaNAGRadiusSeq g x₀ xStar s₀ x s (m + 1) := by
        have h1 := Real.le_sqrt_of_sq_le (hz_bd m)
        have h2 : 0 ≤ ∑ i ∈ Finset.range (m + 1), s i * ‖g (x i)‖ :=
          Finset.sum_nonneg fun i _ ↦ hu_nn i
        rw [adaNAGRadiusSeq_def]; linarith
      have hth_pos := thetaSeq_pos (m + 3)
      have hth_gt := one_lt_thetaSeq_of_pos (show 1 ≤ m + 3 by omega)
      have h1_nn : 0 ≤ 1 - 1 / thetaSeq (m + 3) :=
        sub_nonneg.mpr ((div_le_one hth_pos).mpr hth_gt.le)
      have h2_nn : 0 ≤ 1 / thetaSeq (m + 3) := one_div_nonneg.mpr hth_pos.le
      rw [show x (m + 1) - xStar = (1 - 1 / thetaSeq (m + 3)) • ((x m - s m • g (x m)) - xStar) +
          (1 / thetaSeq (m + 3)) • (z (m + 1) - xStar) by rw [hx_succ m]; module]
      calc
        ‖(1 - 1 / thetaSeq (m + 3)) • ((x m - s m • g (x m)) - xStar) +
            (1 / thetaSeq (m + 3)) • (z (m + 1) - xStar)‖
            ≤ ‖(1 - 1 / thetaSeq (m + 3)) • ((x m - s m • g (x m)) - xStar)‖ +
              ‖(1 / thetaSeq (m + 3)) • (z (m + 1) - xStar)‖ := norm_add_le _ _
        _ = (1 - 1 / thetaSeq (m + 3)) * ‖(x m - s m • g (x m)) - xStar‖ +
            (1 / thetaSeq (m + 3)) * ‖z (m + 1) - xStar‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1_nn, Real.norm_of_nonneg h2_nn]
        _ ≤ (1 - 1 / thetaSeq (m + 3)) * adaNAGRadiusSeq g x₀ xStar s₀ x s (m + 1) +
            (1 / thetaSeq (m + 3)) * adaNAGRadiusSeq g x₀ xStar s₀ x s (m + 1) := by gcongr
        _ = adaNAGRadiusSeq g x₀ xStar s₀ x s (m + 1) := by ring
  refine ⟨Rbar, hRbar_nn, htend, fun k ↦ ?_⟩
  have hle : adaNAGRadiusSeq g x₀ xStar s₀ x s k ≤ Rbar := by
    rw [adaNAGRadiusSeq_def]
    exact add_le_add_right (hsum.sum_le_tsum (Finset.range k) fun i _ ↦ hu_nn i) _
  exact closedBall_subset_closedBall hle (hx_Rk k)

/-- **Proposition B.3 (`prop:adanag_boundedness_locally`)**: For `3 ≤ N`, `0 < ε`, and any
locally smooth convex function `f` with global minimizer `xStar`, the relaxed AdaNAG radius
sequence `R_k` converges to a finite limit `Rbar ≥ 0` and every iterate satisfies
`x_k ∈ closedBall xStar Rbar`. -/
theorem adaNAGRelaxed_boundedness_locally {N : ℕ} (hN : 3 ≤ N) {ε : ℝ} (hε : 0 < ε)
    {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g)
    (x₀ : E) {xStar : E} (hmin : IsMinOn f univ xStar) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ Rbar ≥ 0,
      Tendsto (adaNAGRadiusSeq g x₀ xStar s₀ (adaNAGRelaxedX N ε f g x₀ s₀)
          (adaNAGRelaxedS N ε f g x₀ s₀)) atTop (𝓝 Rbar) ∧
      ∀ k : ℕ, adaNAGRelaxedX N ε f g x₀ s₀ k ∈ closedBall xStar Rbar := by
  obtain ⟨δ, hδ, hstep⟩ := adaNAGRelaxed_lyapunov_locally hN hε hconv hf x₀ hmin hs₀
  let u : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) ^ 2 * adaNAGRelaxedS N ε f g x₀ s₀ (i + 1) ^ 2 *
    ‖g (adaNAGRelaxedX N ε f g x₀ s₀ (i + 1))‖ ^ 2
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ by dsimp [u]; positivity
  have htel : ∀ n : ℕ, ∑ i ∈ Finset.range n,
      (adaNAGRelaxedLyap N ε f g x₀ s₀ xStar (N + i + 1) -
        adaNAGRelaxedLyap N ε f g x₀ s₀ xStar (N + i + 2)) =
      adaNAGRelaxedLyap N ε f g x₀ s₀ xStar (N + 1) -
        adaNAGRelaxedLyap N ε f g x₀ s₀ xStar (N + n + 1) := by
    intro n; induction n with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm, show N + m + 2 = N + (m + 1) + 1 by omega]; ring
  have htail_bd : ∀ n : ℕ, ∑ i ∈ Finset.range n, u (N + i) ≤
      (4 / alphaSeq 1 ^ 2) * (2 / δ) * adaNAGRelaxedLyap N ε f g x₀ s₀ xStar (N + 1) := by
    intro n
    have hV_sum : ∑ i ∈ Finset.range n,
        (δ / 2) * adaNAGRelaxedS N ε f g x₀ s₀ (N + i + 1) ^ 2 * adaNAGB (N + i + 1) *
          ‖g (adaNAGRelaxedX N ε f g x₀ s₀ (N + i + 1))‖ ^ 2 ≤
        adaNAGRelaxedLyap N ε f g x₀ s₀ xStar (N + 1) := by
      have hle : ∑ i ∈ Finset.range n,
          (δ / 2) * adaNAGRelaxedS N ε f g x₀ s₀ (N + i + 1) ^ 2 * adaNAGB (N + i + 1) *
            ‖g (adaNAGRelaxedX N ε f g x₀ s₀ (N + i + 1))‖ ^ 2 ≤
          ∑ i ∈ Finset.range n,
            (adaNAGRelaxedLyap N ε f g x₀ s₀ xStar (N + i + 1) -
              adaNAGRelaxedLyap N ε f g x₀ s₀ xStar (N + i + 2)) :=
        Finset.sum_le_sum fun i _ ↦ by linarith [hstep (N + i + 1) (by omega)]
      have hVn_nn := adaNAGRelaxedLyap_nonneg N hε.le hconv hf x₀ hmin hs₀ (N + n + 1)
      linarith [htel n]
    have hterm : ∀ i : ℕ, u (N + i) ≤ (4 / alphaSeq 1 ^ 2) * (2 / δ) *
        ((δ / 2) * adaNAGRelaxedS N ε f g x₀ s₀ (N + i + 1) ^ 2 * adaNAGB (N + i + 1) *
          ‖g (adaNAGRelaxedX N ε f g x₀ s₀ (N + i + 1))‖ ^ 2) := by
      intro i
      set sj := adaNAGRelaxedS N ε f g x₀ s₀ (N + i + 1)
      set gj := g (adaNAGRelaxedX N ε f g x₀ s₀ (N + i + 1))
      change (((N + i : ℕ) : ℝ) + 1) ^ 2 * sj ^ 2 * ‖gj‖ ^ 2 ≤
        (4 / alphaSeq 1 ^ 2) * (2 / δ) * ((δ / 2) * sj ^ 2 * adaNAGB (N + i + 1) * ‖gj‖ ^ 2)
      rw [adaNAGB_succ (N + i)]
      have ha_lb := alphaSeq_mono_of_pos (show 1 ≤ 1 by omega) (show 1 ≤ N + i + 1 by omega)
      have ha1_pos := alphaSeq_pos 1
      have hth_lb : (((N + i : ℕ) : ℝ) + 1) / 2 ≤ thetaSeq (N + i + 3) := by
        have h := half_add_two_le_thetaSeq (N + i + 3); push_cast at h ⊢; linarith
      have ha_sq : alphaSeq 1 ^ 2 ≤ alphaSeq (N + i + 1) ^ 2 := by nlinarith
      have hth_sq : (((N + i : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * thetaSeq (N + i + 3) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (((N + i : ℕ) : ℝ) + 1) / 2) hth_lb 2
        linarith [show ((((N + i : ℕ) : ℝ) + 1) / 2) ^ 2 =
          (((N + i : ℕ) : ℝ) + 1) ^ 2 / 4 by ring]
      have hcoeff : (((N + i : ℕ) : ℝ) + 1) ^ 2 ≤
          (4 / alphaSeq 1 ^ 2) * (alphaSeq (N + i + 1) ^ 2 * thetaSeq (N + i + 3) ^ 2) := by
        have h1 : 1 ≤ alphaSeq (N + i + 1) ^ 2 / alphaSeq 1 ^ 2 :=
          (one_le_div (sq_pos_of_pos ha1_pos)).mpr ha_sq
        have h2 := mul_le_mul_of_nonneg_right h1
          (by positivity : 0 ≤ 4 * thetaSeq (N + i + 3) ^ 2)
        have h3 : alphaSeq (N + i + 1) ^ 2 / alphaSeq 1 ^ 2 * (4 * thetaSeq (N + i + 3) ^ 2) =
            (4 / alphaSeq 1 ^ 2) * (alphaSeq (N + i + 1) ^ 2 * thetaSeq (N + i + 3) ^ 2) := by
          field_simp [ha1_pos.ne']
        linarith
      have hδ_id : (4 / alphaSeq 1 ^ 2) * (2 / δ) *
          ((δ / 2) * sj ^ 2 * (alphaSeq (N + i + 1) ^ 2 * thetaSeq (N + i + 3) ^ 2) * ‖gj‖ ^ 2) =
          (4 / alphaSeq 1 ^ 2) * (alphaSeq (N + i + 1) ^ 2 * thetaSeq (N + i + 3) ^ 2) *
            (sj ^ 2 * ‖gj‖ ^ 2) := by field_simp [hδ.ne']
      rw [hδ_id, mul_assoc ((((N + i : ℕ) : ℝ) + 1) ^ 2)]
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    calc
      ∑ i ∈ Finset.range n, u (N + i)
          ≤ ∑ i ∈ Finset.range n, (4 / alphaSeq 1 ^ 2) * (2 / δ) *
              ((δ / 2) * adaNAGRelaxedS N ε f g x₀ s₀ (N + i + 1) ^ 2 * adaNAGB (N + i + 1) *
                ‖g (adaNAGRelaxedX N ε f g x₀ s₀ (N + i + 1))‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (4 / alphaSeq 1 ^ 2) * (2 / δ) * ∑ i ∈ Finset.range n,
              ((δ / 2) * adaNAGRelaxedS N ε f g x₀ s₀ (N + i + 1) ^ 2 * adaNAGB (N + i + 1) *
                ‖g (adaNAGRelaxedX N ε f g x₀ s₀ (N + i + 1))‖ ^ 2) := by rw [Finset.mul_sum]
      _ ≤ (4 / alphaSeq 1 ^ 2) * (2 / δ) * adaNAGRelaxedLyap N ε f g x₀ s₀ xStar (N + 1) :=
        mul_le_mul_of_nonneg_left hV_sum (by have := alphaSeq_pos 1; positivity)
  have hsum_sq : Summable u := by
    refine summable_of_sum_range_le hu_nn (c := (∑ j ∈ Finset.range N, u j) +
      (4 / alphaSeq 1 ^ 2) * (2 / δ) * adaNAGRelaxedLyap N ε f g x₀ s₀ xStar (N + 1)) fun m ↦ ?_
    by_cases hm : m ≤ N
    · have hsub :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun i _ _ ↦ hu_nn i
      have hV_nn := adaNAGRelaxedLyap_nonneg N hε.le hconv hf x₀ hmin hs₀ (N + 1)
      have hc_nn : 0 ≤ (4 / alphaSeq 1 ^ 2) * (2 / δ) *
          adaNAGRelaxedLyap N ε f g x₀ s₀ xStar (N + 1) := by
        have := alphaSeq_pos 1; positivity
      linarith
    · rw [show m = N + (m - N) by omega, Finset.sum_range_add]
      exact add_le_add_right (htail_bd (m - N)) _
  refine boundedness_of_summable_sq_mul (adaNAGRelaxedX_zero ..)
    (adaNAGRelaxedS_pos N hε.le hconv hf x₀ hs₀)
    (fun k ↦ by rw [← adaNAGRelaxedY_def]; exact adaNAGRelaxedX_succ N ε f g x₀ s₀ k)
    (fun k ↦ ?_) hsum_sq
  have hVk : (1 / 2 : ℝ) * ‖adaNAGRelaxedZ N ε f g x₀ s₀ (k + 1) - xStar‖ ^ 2 ≤
      adaNAGRelaxedLyap N ε f g x₀ s₀ xStar k := by
    rw [adaNAGRelaxedLyap_def]
    have hs1 := adaNAGRelaxedS_pos N hε.le hconv hf x₀ hs₀ (k + 1)
    have hA := adaNAGA_pos k; have hB := adaNAGB_pos k
    have hfmin : 0 ≤ f (adaNAGRelaxedX N ε f g x₀ s₀ k) - f xStar :=
      sub_nonneg.mpr (hmin (mem_univ _))
    linarith [show 0 ≤ adaNAGRelaxedS N ε f g x₀ s₀ (k + 1) * adaNAGA k *
        (f (adaNAGRelaxedX N ε f g x₀ s₀ k) - f xStar) by positivity,
      show 0 ≤ (1 / 2 : ℝ) * adaNAGRelaxedS N ε f g x₀ s₀ k ^ 2 * adaNAGB k *
        ‖g (adaNAGRelaxedX N ε f g x₀ s₀ k)‖ ^ 2 by positivity]
  have hanti := adaNAGRelaxed_lyapunov_antitone N hε.le hconv hf x₀ hmin hs₀ (Nat.zero_le k)
  have h0 : adaNAGRelaxedLyap N ε f g x₀ s₀ xStar 0 ≤ adaNAGLyapM1 g x₀ s₀ xStar := by
    rw [adaNAGRelaxedLyap_zero_eq]
    exact adaNAG_lyapunov_k0_le_lyapM1 (x₀ := x₀) hconv hf hmin hs₀
  linarith

/-- **Lemma B.6 (`prop:adanag_boundedness`)**: Under global `L`-smoothness (`0 < L`), the
unrelaxed AdaNAG radius sequence `R_k` converges to a finite limit `Rbar ≥ 0` and every iterate
satisfies `adaNAGX f g x₀ s₀ k ∈ closedBall xStar Rbar`. -/
theorem adaNAG_boundedness {f : E → ℝ} {g : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde)
    {s₀ : ℝ} (hs₀_ge : adaNAGR0 / initialGuessL0 g x₀ x₀Tilde ≤ s₀) :
    ∃ Rbar ≥ 0,
      Tendsto (adaNAGRadiusSeq g x₀ xStar s₀ (adaNAGX f g x₀ s₀) (adaNAGS f g x₀ s₀))
        atTop (𝓝 Rbar) ∧
      ∀ k : ℕ, adaNAGX f g x₀ s₀ k ∈ closedBall xStar Rbar := by
  have hf := IsLocallySmooth.of_hasLipschitzGrad hsmooth
  have hs₀ : 0 < s₀ := lt_of_lt_of_le (div_pos adaNAGR0_pos hL₀) hs₀_ge
  let u : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) ^ 2 * adaNAGS f g x₀ s₀ (i + 1) ^ 2 *
    ‖g (adaNAGX f g x₀ s₀ (i + 1))‖ ^ 2
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ by dsimp [u]; positivity
  have hsum_sq : Summable u := by
    refine summable_of_sum_range_le hu_nn
      (c := 4 * adaNAGS f g x₀ s₀ 1 ^ 2 *
        (L ^ 2 * (1 / adaNAGConstTight) ^ 2 * adaNAGRExact g x₀ s₀ L xStar)) fun n ↦ ?_
    have hterm : ∀ i : ℕ, u i ≤ 4 * adaNAGS f g x₀ s₀ 1 ^ 2 *
        (thetaSeq ((i + 1) + 3) * (thetaSeq ((i + 1) + 3) - 1) *
          ‖g (adaNAGX f g x₀ s₀ (i + 1))‖ ^ 2) := by
      intro i; dsimp [u]
      have hs_le := adaNAGS_antitone hconv hf x₀ hs₀ (by omega : 1 ≤ i + 1)
      have hs_pos := adaNAGS_pos hconv hf x₀ hs₀ (i + 1)
      have hs_sq : adaNAGS f g x₀ s₀ (i + 1) ^ 2 ≤ adaNAGS f g x₀ s₀ 1 ^ 2 := by nlinarith
      have hth_lb : ((i : ℝ) + 1) / 2 ≤ thetaSeq (i + 3) := by
        have h := half_add_two_le_thetaSeq (i + 3); push_cast at h ⊢; linarith
      have hth_sq : ((i : ℝ) + 1) ^ 2 ≤ 4 * thetaSeq (i + 3) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((i : ℝ) + 1) / 2) hth_lb 2
        linarith [show (((i : ℝ) + 1) / 2) ^ 2 = ((i : ℝ) + 1) ^ 2 / 4 by ring]
      rw [show (i + 1) + 3 = (i + 3) + 1 by omega, thetaSeq_mul_sub_one (i + 3)]
      have hmul := mul_le_mul hth_sq hs_sq (sq_nonneg _) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖g (adaNAGX f g x₀ s₀ (i + 1))‖)
      linarith
    have hshift_eq : ∀ m : ℕ,
        ∑ i ∈ Finset.range m, thetaSeq ((i + 1) + 3) * (thetaSeq ((i + 1) + 3) - 1) *
            ‖g (adaNAGX f g x₀ s₀ (i + 1))‖ ^ 2 =
          ∑ j ∈ Finset.Icc 1 m, thetaSeq (j + 3) * (thetaSeq (j + 3) - 1) *
            ‖g (adaNAGX f g x₀ s₀ j)‖ ^ 2 := fun m ↦ by
      induction m with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1), ihr]
    calc
      ∑ i ∈ Finset.range n, u i
          ≤ ∑ i ∈ Finset.range n, 4 * adaNAGS f g x₀ s₀ 1 ^ 2 *
              (thetaSeq ((i + 1) + 3) * (thetaSeq ((i + 1) + 3) - 1) *
                ‖g (adaNAGX f g x₀ s₀ (i + 1))‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 4 * adaNAGS f g x₀ s₀ 1 ^ 2 * ∑ j ∈ Finset.Icc 1 n, thetaSeq (j + 3) *
            (thetaSeq (j + 3) - 1) * ‖g (adaNAGX f g x₀ s₀ j)‖ ^ 2 := by
        rw [← Finset.mul_sum, hshift_eq n]
      _ ≤ 4 * adaNAGS f g x₀ s₀ 1 ^ 2 *
            (L ^ 2 * (1 / adaNAGConstTight) ^ 2 * adaNAGRExact g x₀ s₀ L xStar) :=
        mul_le_mul_of_nonneg_left
          (adaNAG_grad_norm_sum_bound hconv hsmooth hL hmin hL₀ hs₀_ge n) (by positivity)
  refine boundedness_of_summable_sq_mul (adaNAGX_zero ..) (adaNAGS_pos hconv hf x₀ hs₀)
    (fun k ↦ by rw [← adaNAGY_def]; exact adaNAGX_succ f g x₀ s₀ k) (fun k ↦ ?_) hsum_sq
  have hVk : (1 / 2 : ℝ) * ‖adaNAGZ f g x₀ s₀ (k + 1) - xStar‖ ^ 2 ≤
      adaNAGLyap f g x₀ s₀ xStar k := by
    rw [adaNAGLyap_def]
    have hs1 := adaNAGS_pos hconv hf x₀ hs₀ (k + 1)
    have hA := adaNAGA_pos k; have hB := adaNAGB_pos k
    have hfmin : 0 ≤ f (adaNAGX f g x₀ s₀ k) - f xStar := sub_nonneg.mpr (hmin (mem_univ _))
    linarith [show 0 ≤ adaNAGS f g x₀ s₀ (k + 1) * adaNAGA k *
        (f (adaNAGX f g x₀ s₀ k) - f xStar) by positivity,
      show 0 ≤ (1 / 2 : ℝ) * adaNAGS f g x₀ s₀ k ^ 2 * adaNAGB k *
        ‖g (adaNAGX f g x₀ s₀ k)‖ ^ 2 by positivity]
  have hanti := adaNAG_lyapunov_antitone hconv hf x₀ hmin hs₀ (Nat.zero_le k)
  have h0 := adaNAG_lyapunov_k0_le_lyapM1 (x₀ := x₀) hconv hf hmin hs₀
  have hle : (1 / 2 : ℝ) * ‖adaNAGZ f g x₀ s₀ (k + 1) - xStar‖ ^ 2 ≤
      adaNAGLyapM1 g x₀ s₀ xStar := hVk.trans (hanti.trans h0)
  linarith [hle]

end Boundedness

section LocalRegion

variable {E : Type*} [NormedAddCommGroup E]

/-- Relaxed local region `closedBall xStar (3 * Rbar) ∪ closedBall xStar (3 * ‖x₀Tilde - xStar‖)`
from `thm:adanag_local_smooth` (`appendix_sec4:108`). -/
def adaNAGLocalRegion (x₀Tilde xStar : E) (Rbar : ℝ) : Set E :=
  closedBall xStar (3 * Rbar) ∪ closedBall xStar (3 * ‖x₀Tilde - xStar‖)

/-- Definitional unfolding of `adaNAGLocalRegion`. -/
theorem adaNAGLocalRegion_def (x₀Tilde xStar : E) (Rbar : ℝ) :
    adaNAGLocalRegion x₀Tilde xStar Rbar =
      closedBall xStar (3 * Rbar) ∪ closedBall xStar (3 * ‖x₀Tilde - xStar‖) := by rfl

end LocalRegion

section StepsizeAndRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem relaxed_coeff_antitone_eps {k : ℕ} {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    alphaSeq k ^ 2 * alphaSeq (k + 1) / (alphaSeq (k + 1) + alphaSeq k ^ 2 * (1 + ε₂)) ≤
      alphaSeq k ^ 2 * alphaSeq (k + 1) / (alphaSeq (k + 1) + alphaSeq k ^ 2 * (1 + ε₁)) := by
  have ha1 := alphaSeq_pos k; have ha2 := alphaSeq_pos (k + 1)
  refine div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) ha2.le)
    (add_pos ha2 (mul_pos (sq_pos_of_pos ha1) (by linarith))) ?_
  gcongr

/-- First-step lower bound for relaxed AdaNAG: `s₁ ≥ (adaNAGConst / α₁) * S₁` whenever
`s₀ ≥ adaNAGR0 / L₀` (`0 < L₀`). -/
theorem adaNAGRelaxedS_one_ge_adaNAGConst (N : ℕ) (ε : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E)
    {s₀ L₀ : ℝ} (hL₀ : 0 < L₀) (hs₀ : adaNAGR0 / L₀ ≤ s₀) :
    (adaNAGConst / alphaSeq 1) * adaNAGRelaxedBigS N ε f g x₀ s₀ L₀ 1 ≤
      adaNAGRelaxedS N ε f g x₀ s₀ 1 := by
  rw [adaNAGRelaxedS_one, adaNAGRelaxedBigS_succ, adaNAGRelaxedBigS_zero]
  have hc_pos : 0 < adaNAGConst / alphaSeq 1 := div_pos adaNAGConst_pos (alphaSeq_pos 1)
  refine le_adaMinInv_of_le ?_ (fun hne ↦ ?_)
  · have hS1 : adaMinInv L₀⁻¹ 1 (adaNAGRelaxedL N ε f g x₀ s₀ 0) ≤ L₀⁻¹ := adaMinInv_le_left _ _ _
    have hth3 : 0 < thetaSeq 3 * (thetaSeq 3 - 1) := by
      rw [thetaSeq_mul_sub_one 2]; exact sq_pos_of_pos (thetaSeq_pos 2)
    have hcoeff_pos : 0 < (alphaSeq 0 / alphaSeq 1) *
        (thetaSeq 2 / (thetaSeq 3 * (thetaSeq 3 - 1))) :=
      mul_pos (div_pos (alphaSeq_pos 0) (alphaSeq_pos 1)) (div_pos (thetaSeq_pos 2) hth3)
    have hid : (adaNAGConst / alphaSeq 1) * L₀⁻¹ =
        (alphaSeq 0 / alphaSeq 1) * (thetaSeq 2 / (thetaSeq 3 * (thetaSeq 3 - 1))) *
          (adaNAGR0 / L₀) := by
      rw [adaNAGR0_def, thetaSeq_mul_sub_one 2]
      field_simp [(alphaSeq_pos 0).ne', (alphaSeq_pos 1).ne', (thetaSeq_pos 2).ne', hL₀.ne']
      rw [mul_div_mul_right _ _ (thetaSeq_pos 2).ne']
    exact ((mul_le_mul_of_nonneg_left hS1 hc_pos.le).trans_eq hid).trans
      (mul_le_mul_of_nonneg_left hs₀ hcoeff_pos.le)
  · have hdiv := adaMinInv_le_div (opt₁ := L₀⁻¹) (c := (1 : ℝ)) hne
    linarith [mul_le_mul_of_nonneg_left hdiv hc_pos.le,
      show (adaNAGConst / alphaSeq 1) * (1 / adaNAGRelaxedL N ε f g x₀ s₀ 0) =
        (adaNAGConst / alphaSeq 1) / adaNAGRelaxedL N ε f g x₀ s₀ 0 by ring]

/-- **Repaired Lemma B.4 (`lemma:stepsize_lowerbound_locally_smooth`)**:
For `3 ≤ N`, `0 ≤ ε ≤ barEpsilon N`, and `s₀ ≥ adaNAGR0 / L₀` (`0 < L₀`), relaxed AdaNAG
satisfies `s_k ≥ (adaNAGConstTight / α_k) * S_k` for all `k ≥ 1`. -/
theorem adaNAGRelaxed_stepsize_lowerbound {N : ℕ} (hN : 3 ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεb : ε ≤ barEpsilon N) {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) (x₀ : E) {s₀ L₀ : ℝ} (hL₀ : 0 < L₀)
    (hs₀ : adaNAGR0 / L₀ ≤ s₀) {k : ℕ} (hk : 1 ≤ k) :
    (adaNAGConstTight / alphaSeq k) * adaNAGRelaxedBigS N ε f g x₀ s₀ L₀ k ≤
      adaNAGRelaxedS N ε f g x₀ s₀ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hc : adaNAGConstTight / alphaSeq 1 ≤ adaNAGConst / alphaSeq 1 :=
      div_le_div_of_nonneg_right adaNAGConstTight_lt_adaNAGConst.le (alphaSeq_pos 1).le
    exact (mul_le_mul_of_nonneg_right hc
      (adaNAGRelaxedBigS_pos N ε hconv hf x₀ s₀ hL₀ 1).le).trans
      (adaNAGRelaxedS_one_ge_adaNAGConst N ε f g x₀ hL₀ hs₀)
  | succ m hm ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have ha1 := alphaSeq_pos (n + 1); have ha2 := alphaSeq_pos (n + 2)
    have hc_pos : 0 < adaNAGConstTight / alphaSeq (n + 2) := div_pos adaNAGConstTight_pos ha2
    have hS_le : adaNAGRelaxedBigS N ε f g x₀ s₀ L₀ (n + 2) ≤
        adaNAGRelaxedBigS N ε f g x₀ s₀ L₀ (n + 1) := by
      rw [adaNAGRelaxedBigS_succ]; exact adaMinInv_le_left _ _ _
    have heq : (adaNAGConstTight / alphaSeq (n + 2)) *
          adaNAGRelaxedBigS N ε f g x₀ s₀ L₀ (n + 1) =
        (alphaSeq (n + 1) / alphaSeq (n + 2)) *
          ((adaNAGConstTight / alphaSeq (n + 1)) *
            adaNAGRelaxedBigS N ε f g x₀ s₀ L₀ (n + 1)) := by
      field_simp [ha1.ne', ha2.ne']
    have hleft : (adaNAGConstTight / alphaSeq (n + 2)) *
          adaNAGRelaxedBigS N ε f g x₀ s₀ L₀ (n + 2) ≤
        (alphaSeq (n + 1) / alphaSeq (n + 2)) * adaNAGRelaxedS N ε f g x₀ s₀ (n + 1) :=
      (mul_le_mul_of_nonneg_left hS_le hc_pos.le).trans
        (heq ▸ mul_le_mul_of_nonneg_left ih (div_nonneg ha1.le ha2.le))
    have hcoeff_ge : ∀ cEps : ℝ, 0 ≤ cEps → cEps ≤ barEpsilon N →
        (n + 1 < N → cEps = 0) →
        adaNAGConstTight / alphaSeq (n + 2) ≤
          alphaSeq (n + 1) ^ 2 / (alphaSeq (n + 2) + alphaSeq (n + 1) ^ 2 * (1 + cEps)) := by
      intro cEps hc0 hcb hlt0
      have hC_le : adaNAGConstTight ≤ alphaSeq (n + 1) ^ 2 * alphaSeq (n + 2) /
          (alphaSeq (n + 2) + alphaSeq (n + 1) ^ 2 * (1 + cEps)) := by
        by_cases hlt : n + 1 < N
        · rw [hlt0 hlt, add_zero, mul_one]
          cases n with
          | zero => rw [adaNAGConstTight_def]
          | succ r =>
            have hmono := adaNAG_step_coeff_mono (le_refl 0) (by omega : 2 ≤ 2)
              (by omega : 2 ≤ r + 2)
            simp only [add_zero, mul_one] at hmono
            exact adaNAGConstTight_lt_adaNAGConst.le.trans
              (by simpa [adaNAGConst_def] using hmono)
        · exact adaNAGConstTight_lt_adaNAGConst.le.trans
            (adaNAGConst_le_relaxed_coeff hN hc0 hcb (not_lt.mp hlt))
      have hden : alphaSeq (n + 2) + alphaSeq (n + 1) ^ 2 * (1 + cEps) ≠ 0 := by positivity
      have hid : (alphaSeq (n + 1) ^ 2 * alphaSeq (n + 2) /
          (alphaSeq (n + 2) + alphaSeq (n + 1) ^ 2 * (1 + cEps))) / alphaSeq (n + 2) =
          alphaSeq (n + 1) ^ 2 / (alphaSeq (n + 2) + alphaSeq (n + 1) ^ 2 * (1 + cEps)) := by
        field_simp [ha2.ne', hden]
      linarith [div_le_div_of_nonneg_right hC_le ha2.le]
    by_cases hlt : n + 1 < N
    · rw [adaNAGRelaxedS_succ_succ_of_lt ε f g x₀ s₀ hlt]
      refine le_adaMinInv_of_le hleft fun hne ↦ ?_
      have hS_div : adaNAGRelaxedBigS N ε f g x₀ s₀ L₀ (n + 2) ≤
          1 / adaNAGRelaxedL N ε f g x₀ s₀ (n + 1) := by
        rw [adaNAGRelaxedBigS_succ]; exact adaMinInv_le_div hne
      have hL_pos :=
        lt_of_le_of_ne (adaNAGRelaxedL_nonneg N ε hconv hf x₀ s₀ (n + 1)) (Ne.symm hne)
      have hc := hcoeff_ge 0 le_rfl (barEpsilon_pos hN).le (fun _ ↦ rfl)
      simp only [add_zero, mul_one] at hc
      have h1 := mul_le_mul_of_nonneg_left hS_div hc_pos.le
      have h2 := div_le_div_of_nonneg_right hc hL_pos.le
      linarith [show (adaNAGConstTight / alphaSeq (n + 2)) *
          (1 / adaNAGRelaxedL N ε f g x₀ s₀ (n + 1)) =
          (adaNAGConstTight / alphaSeq (n + 2)) / adaNAGRelaxedL N ε f g x₀ s₀ (n + 1) by ring]
    · rw [adaNAGRelaxedS_succ_succ_of_ge ε f g x₀ s₀ (not_lt.mp hlt)]
      refine le_adaMinInv_of_le hleft fun hne ↦ ?_
      have hS_div : adaNAGRelaxedBigS N ε f g x₀ s₀ L₀ (n + 2) ≤
          1 / adaNAGRelaxedL N ε f g x₀ s₀ (n + 1) := by
        rw [adaNAGRelaxedBigS_succ]; exact adaMinInv_le_div hne
      have hL_pos :=
        lt_of_le_of_ne (adaNAGRelaxedL_nonneg N ε hconv hf x₀ s₀ (n + 1)) (Ne.symm hne)
      have hc := hcoeff_ge ε hε0 hεb (fun h ↦ absurd h hlt)
      have h1 := mul_le_mul_of_nonneg_left hS_div hc_pos.le
      have h2 := div_le_div_of_nonneg_right hc hL_pos.le
      linarith [show (adaNAGConstTight / alphaSeq (n + 2)) *
          (1 / adaNAGRelaxedL N ε f g x₀ s₀ (n + 1)) =
          (adaNAGConstTight / alphaSeq (n + 2)) / adaNAGRelaxedL N ε f g x₀ s₀ (n + 1) by ring]

/-- Lower bound `1 / L ≤ adaNAGRelaxedBigS ... k` from local `L`-smoothness on
`adaNAGLocalRegion x₀Tilde xStar Rbar`. -/
theorem one_div_le_adaNAGRelaxedBigS_of_ball {N : ℕ} {ε : ℝ} {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) {x₀ x₀Tilde xStar : E}
    {s₀ Rbar L : ℝ} (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) (hL : 0 < L)
    (hx_ball : ∀ j : ℕ, adaNAGRelaxedX N ε f g x₀ s₀ j ∈ closedBall xStar Rbar)
    (hlip : ∀ u ∈ adaNAGLocalRegion x₀Tilde xStar Rbar,
      ∀ v ∈ adaNAGLocalRegion x₀Tilde xStar Rbar, ‖g u - g v‖ ≤ L * ‖u - v‖) (k : ℕ) :
    1 / L ≤ adaNAGRelaxedBigS N ε f g x₀ s₀ (initialGuessL0 g x₀ x₀Tilde) k := by
  have hx0_ball : x₀ ∈ closedBall xStar (3 * Rbar) :=
    closedBall_subset_closedBall (by linarith [nonneg_of_mem_closedBall (hx_ball 0)])
      (by simpa [adaNAGRelaxedX_zero] using hx_ball 0)
  have hx0T_ball : x₀Tilde ∈ closedBall xStar (3 * ‖x₀Tilde - xStar‖) := by
    rw [mem_closedBall, dist_eq_norm]; linarith [norm_nonneg (x₀Tilde - xStar)]
  have hL₀_le : initialGuessL0 g x₀ x₀Tilde ≤ L :=
    initialGuessL0_le_of_lipschitzOn hL.le hlip (Or.inl hx0_ball) (Or.inr hx0T_ball)
  rw [adaNAGRelaxedBigS_def]
  refine one_div_le_recInvMin (by rw [adaNAGRelaxedLSeq_zero]; exact hL₀) hL k
    (fun j _ ↦ match j with
      | 0 => by rw [adaNAGRelaxedLSeq_zero]; exact hL₀.le
      | m + 1 => by rw [adaNAGRelaxedLSeq_succ]; exact adaNAGRelaxedL_nonneg N ε hconv hf x₀ s₀ m)
    (fun j _ ↦ match j with
      | 0 => by rw [adaNAGRelaxedLSeq_zero]; exact hL₀_le
      | m + 1 => by
        rw [adaNAGRelaxedLSeq_succ, adaNAGRelaxedL_def]
        exact stepLipEst_le_of_closedBall hconv hf hL
          (fun u hu v hv ↦ hlip u (Or.inl hu) v (Or.inl hv)) (hx_ball m) (hx_ball (m + 1)))

/-- **Repaired Corollary B.5 (`lemma:stepsize_constant_lowerbound_locally_smooth`,
space-general)**: given any `Rbar` containing all relaxed iterates and a smoothness parameter
`L > 0` on `adaNAGLocalRegion x₀Tilde xStar Rbar`, `s_k ≥ (adaNAGConstTight / α_k) * (1 / L)` for
all `k ≥ 1`. -/
theorem adaNAGRelaxed_stepsize_constant_lowerbound {N : ℕ} (hN : 3 ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεb : ε ≤ barEpsilon N) {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) {x₀ x₀Tilde xStar : E} (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde)
    {s₀ Rbar L : ℝ} (hs₀_ge : adaNAGR0 / initialGuessL0 g x₀ x₀Tilde ≤ s₀) (hL : 0 < L)
    (hx_ball : ∀ k : ℕ, adaNAGRelaxedX N ε f g x₀ s₀ k ∈ closedBall xStar Rbar)
    (hlip : ∀ u ∈ adaNAGLocalRegion x₀Tilde xStar Rbar,
      ∀ v ∈ adaNAGLocalRegion x₀Tilde xStar Rbar, ‖g u - g v‖ ≤ L * ‖u - v‖)
    {k : ℕ} (hk : 1 ≤ k) :
    (adaNAGConstTight / alphaSeq k) * (1 / L) ≤ adaNAGRelaxedS N ε f g x₀ s₀ k :=
  (mul_le_mul_of_nonneg_left
    (one_div_le_adaNAGRelaxedBigS_of_ball hconv hf hL₀ hL hx_ball hlip k)
    (div_nonneg adaNAGConstTight_pos.le (alphaSeq_pos k).le)).trans
    (adaNAGRelaxed_stepsize_lowerbound hN hε0 hεb hconv hf x₀ hL₀ hs₀_ge hk)

/-- **Repaired Corollary B.5 (`lemma:stepsize_constant_lowerbound_locally_smooth`,
`[ProperSpace E]`)**: in a proper inner product space, there exist `Rbar > 0` and `L > 0` on
`adaNAGLocalRegion x₀Tilde xStar Rbar` with `s_k ≥ (adaNAGConstTight / α_k) * (1 / L)` for all
`k ≥ 1`. -/
theorem adaNAGRelaxed_stepsize_constant_lowerbound_proper [ProperSpace E]
    {N : ℕ} (hN : 3 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hεb : ε ≤ barEpsilon N)
    {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) {s₀ : ℝ}
    (hs₀_ge : adaNAGR0 / initialGuessL0 g x₀ x₀Tilde ≤ s₀) :
    ∃ (Rbar L : ℝ), 0 < Rbar ∧ 0 < L ∧
      (∀ k : ℕ, adaNAGRelaxedX N ε f g x₀ s₀ k ∈ closedBall xStar Rbar) ∧
      (∀ u ∈ adaNAGLocalRegion x₀Tilde xStar Rbar,
        ∀ v ∈ adaNAGLocalRegion x₀Tilde xStar Rbar, ‖g u - g v‖ ≤ L * ‖u - v‖) ∧
      (∀ k : ℕ, 1 ≤ k → (adaNAGConstTight / alphaSeq k) * (1 / L) ≤
        adaNAGRelaxedS N ε f g x₀ s₀ k) := by
  have hs₀ := lt_of_lt_of_le (div_pos adaNAGR0_pos hL₀) hs₀_ge
  obtain ⟨R0, _, _, hx_ball0⟩ :=
    adaNAGRelaxed_boundedness_locally hN hε0 hconv hf x₀ hmin hs₀
  let Rbar : ℝ := max R0 1
  have hRbar_pos : 0 < Rbar := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  have hx_ball : ∀ k : ℕ, adaNAGRelaxedX N ε f g x₀ s₀ k ∈ closedBall xStar Rbar :=
    fun k ↦ closedBall_subset_closedBall (le_max_left R0 1) (hx_ball0 k)
  obtain ⟨L, hL_pos, hlip⟩ := hf.exists_lipschitz_on_union_closedBall
    xStar (3 * Rbar) xStar (3 * ‖x₀Tilde - xStar‖)
  refine ⟨Rbar, L, hRbar_pos, hL_pos, hx_ball, hlip, fun k hk ↦
    adaNAGRelaxed_stepsize_constant_lowerbound hN hε0.le hεb hconv hf hL₀ hs₀_ge hL_pos
      hx_ball hlip hk⟩

end StepsizeAndRates

section NormedRates

variable {E : Type*} [NormedAddCommGroup E]

/-- Bundled convergence-rate inequalities for an iterate sequence `x` with local smoothness `L`
and initial energy constant `R` (`eq:adanag_convergence_rate`, `appendix_sec4:112-120`). -/
def AdaNAGRates (f : E → ℝ) (g : E → E) (x : ℕ → E) (xStar : E) (L R : ℝ) : Prop :=
  (∀ k : ℕ, f (x k) - f xStar ≤ (6.375 * L / thetaSeq (k + 2) ^ 2) * R ∧
    (6.375 * L / thetaSeq (k + 2) ^ 2) * R ≤ (25.5 * L / ((k : ℝ) + 4) ^ 2) * R) ∧
  (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ L / (k : ℝ) ^ 2) ∧
  (∀ k : ℕ, ∀ hk : 0 < k,
    (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) (fun i ↦ ‖g (x i)‖ ^ 2) ≤
      (163 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * R ∧
    (163 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * R ≤
      (1956 * L ^ 2 / ((k : ℝ) * ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 47))) * R) ∧
  (fun k : ℕ ↦ adaNAGMinGradSq g x k) =O[atTop] (fun k : ℕ ↦ L ^ 2 / (k : ℝ) ^ 3)

/-- Definitional unfolding of `AdaNAGRates`. -/
theorem adaNAGRates_def (f : E → ℝ) (g : E → E) (x : ℕ → E) (xStar : E) (L R : ℝ) :
    AdaNAGRates f g x xStar L R =
      ((∀ k : ℕ, f (x k) - f xStar ≤ (6.375 * L / thetaSeq (k + 2) ^ 2) * R ∧
          (6.375 * L / thetaSeq (k + 2) ^ 2) * R ≤ (25.5 * L / ((k : ℝ) + 4) ^ 2) * R) ∧
        (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ L / (k : ℝ) ^ 2) ∧
        (∀ k : ℕ, ∀ hk : 0 < k,
          (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) (fun i ↦ ‖g (x i)‖ ^ 2) ≤
            (163 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * R ∧
          (163 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * R ≤
            (1956 * L ^ 2 / ((k : ℝ) * ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 47))) * R) ∧
        (fun k : ℕ ↦ adaNAGMinGradSq g x k) =O[atTop] (fun k : ℕ ↦ L ^ 2 / (k : ℝ) ^ 3)) := by rfl

private theorem adaNAGRates_mono_R {f : E → ℝ} {g : E → E} {x : ℕ → E} {xStar : E}
    {L R₁ R₂ : ℝ} (hL : 0 < L) (hR12 : R₁ ≤ R₂) (hR1 : 0 ≤ R₁)
    (h1 : AdaNAGRates f g x xStar L R₁) : AdaNAGRates f g x xStar L R₂ := by
  obtain ⟨hsub, hf_o, hgrad, hg_o⟩ := h1
  have hR2 : 0 ≤ R₂ := hR1.trans hR12
  refine ⟨fun k ↦ ?_, hf_o, fun k hk ↦ ?_, hg_o⟩
  · have := thetaSeq_pos (k + 2)
    have hth_lb : ((k : ℝ) + 4) / 2 ≤ thetaSeq (k + 2) := by
      have := half_add_two_le_thetaSeq (k + 2); push_cast at this; linarith
    have h4th : ((k : ℝ) + 4) ^ 2 ≤ 4 * thetaSeq (k + 2) ^ 2 := by
      linarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 4) / 2) hth_lb 2,
        show (((k : ℝ) + 4) / 2) ^ 2 = ((k : ℝ) + 4) ^ 2 / 4 by ring]
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 25.5 * L)
      (by positivity : (0 : ℝ) < ((k : ℝ) + 4) ^ 2) h4th
    rw [show 25.5 * L / (4 * thetaSeq (k + 2) ^ 2) = 6.375 * L / thetaSeq (k + 2) ^ 2 by ring]
      at hdiv
    exact ⟨(hsub k).1.trans (mul_le_mul_of_nonneg_left hR12 (by positivity)),
      mul_le_mul_of_nonneg_right hdiv hR2⟩
  · have hsum_pos : 0 < ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, sq_pos_of_pos (thetaSeq_pos _)⟩
    have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1956 * L ^ 2)
      (by positivity : 0 < (k : ℝ) * ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 47))
      (show (k : ℝ) * ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 47) ≤
        12 * ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 by
          linarith [poly_le_sum_Icc_thetaSeq_sq k])
    rw [show 1956 * L ^ 2 / (12 * ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) =
      163 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 by ring] at hdiv
    exact ⟨(hgrad k hk).1.trans (mul_le_mul_of_nonneg_left hR12 (by positivity)),
      mul_le_mul_of_nonneg_right hdiv hR2⟩

end NormedRates

section StepsizeAndRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem adaNAGRelaxed_rates_of_ball {N : ℕ} (hN : 3 ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεb : ε ≤ barEpsilon N) {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) {Rbar L : ℝ}
    (hx_ball : ∀ k : ℕ, adaNAGRelaxedX N ε f g x₀ (0.4255 / initialGuessL0 g x₀ x₀Tilde) k ∈
      closedBall xStar Rbar)
    (hL : 0 < L)
    (hlip : ∀ u ∈ adaNAGLocalRegion x₀Tilde xStar Rbar,
      ∀ v ∈ adaNAGLocalRegion x₀Tilde xStar Rbar, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    let s₀ := 0.4255 / L₀
    let x := adaNAGRelaxedX N ε f g x₀ s₀
    0 ≤ adaNAGRExact g x₀ s₀ L xStar ∧
      AdaNAGRates f g x xStar L (adaNAGRExact g x₀ s₀ L xStar) := by
  intro L₀ s₀ x
  have hs₀_ge : adaNAGR0 / L₀ ≤ s₀ := div_le_div_of_nonneg_right adaNAGR0_lt.le hL₀.le
  have hs₀ : 0 < s₀ := div_pos (by norm_num) hL₀
  have hL_ball : ∀ u ∈ closedBall xStar (3 * ‖x₀ - xStar‖),
      ∀ v ∈ closedBall xStar (3 * ‖x₀ - xStar‖), ‖g u - g v‖ ≤ L * ‖u - v‖ := by
    have hx0_norm : ‖x₀ - xStar‖ ≤ Rbar := by
      have h0 := hx_ball 0; rw [adaNAGRelaxedX_zero, mem_closedBall, dist_eq_norm] at h0; exact h0
    have hsub : closedBall xStar (3 * ‖x₀ - xStar‖) ⊆ adaNAGLocalRegion x₀Tilde xStar Rbar :=
      (closedBall_subset_closedBall (by linarith)).trans subset_union_left
    exact fun u hu v hv ↦ hlip u (hsub hu) v (hsub hv)
  let R := adaNAGRExact g x₀ s₀ L xStar
  have hV0_le : adaNAGRelaxedLyap N ε f g x₀ s₀ xStar 0 ≤ (1 / 2) * R := by
    have h0 := adaNAGRelaxed_lyapunov_k0_of_ball N ε hconv hf hmin hs₀ hL
      (mem_closedBall_iff_norm.mpr le_rfl) hL_ball
    dsimp only [R]; rw [adaNAGRExact_def]; linarith
  have hR_nn : 0 ≤ R := by
    have := adaNAGRelaxedLyap_nonneg N hε0 hconv hf x₀ hmin hs₀ 0; linarith
  have hs_lb : ∀ j : ℕ, 1 ≤ j →
      (adaNAGConstTight / alphaSeq j) * (1 / L) ≤ adaNAGRelaxedS N ε f g x₀ s₀ j :=
    fun j hj ↦ adaNAGRelaxed_stepsize_constant_lowerbound hN hε0 hεb hconv hf hL₀ hs₀_ge hL
      hx_ball hlip hj
  have hsub_all : ∀ k : ℕ,
      f (x k) - f xStar ≤ (6.375 * L / thetaSeq (k + 2) ^ 2) * R ∧
      (6.375 * L / thetaSeq (k + 2) ^ 2) * R ≤ (25.5 * L / ((k : ℝ) + 4) ^ 2) * R := by
    intro k
    have hVk := (adaNAGRelaxed_lyapunov_antitone N hε0 hconv hf x₀ hmin hs₀
      (Nat.zero_le k)).trans hV0_le
    have hVk_lb : adaNAGRelaxedS N ε f g x₀ s₀ (k + 1) * adaNAGA k * (f (x k) - f xStar) ≤
        adaNAGRelaxedLyap N ε f g x₀ s₀ xStar k := by
      rw [adaNAGRelaxedLyap_def]
      have := adaNAGRelaxedS_pos N hε0 hconv hf x₀ hs₀ k; have := adaNAGB_pos k
      linarith [show 0 ≤ (1 / 2 : ℝ) * adaNAGRelaxedS N ε f g x₀ s₀ k ^ 2 * adaNAGB k *
          ‖g (x k)‖ ^ 2 by positivity,
        show 0 ≤ (1 / 2 : ℝ) * ‖adaNAGRelaxedZ N ε f g x₀ s₀ (k + 1) - xStar‖ ^ 2 by positivity]
    have ha1 := alphaSeq_pos (k + 1); have hA := adaNAGA_pos k
    have hth2 := thetaSeq_pos (k + 2); have hC1 := adaNAGConstTight_pos
    have hf_nn : 0 ≤ f (x k) - f xStar := sub_nonneg.mpr (hmin (mem_univ _))
    have hden_lb : adaNAGConstTight / L * thetaSeq (k + 2) ^ 2 ≤
        adaNAGRelaxedS N ε f g x₀ s₀ (k + 1) * adaNAGA k := by
      have hm := mul_le_mul_of_nonneg_right (hs_lb (k + 1) (by omega)) hA.le
      have hid : (adaNAGConstTight / alphaSeq (k + 1)) * (1 / L) * adaNAGA k =
          adaNAGConstTight / L * thetaSeq (k + 2) ^ 2 := by
        rw [adaNAGA_def, mul_assoc (alphaSeq (k + 1)), thetaSeq_mul_sub_one (k + 2)]
        field_simp [ha1.ne', hL.ne']
      linarith
    have hprod : adaNAGConstTight / L * thetaSeq (k + 2) ^ 2 * (f (x k) - f xStar) ≤
        (1 / 2) * R := (mul_le_mul_of_nonneg_right hden_lb hf_nn).trans (hVk_lb.trans hVk)
    have hf_le :
        f (x k) - f xStar ≤ (1 / (2 * adaNAGConstTight)) * (L / thetaSeq (k + 2) ^ 2) * R := by
      have hp : 0 < adaNAGConstTight / L * thetaSeq (k + 2) ^ 2 := by positivity
      exact ((le_div_iff₀' hp).mpr hprod).trans_eq (by field_simp [hC1.ne', hL.ne', hth2.ne'])
    have hlt := one_div_two_mul_adaNAGConstTight_lt
    have hsub1 : f (x k) - f xStar ≤ (6.375 * L / thetaSeq (k + 2) ^ 2) * R :=
      hf_le.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlt.le (by positivity)) hR_nn).trans_eq (by ring))
    have hth_lb : ((k : ℝ) + 4) / 2 ≤ thetaSeq (k + 2) := by
      have := half_add_two_le_thetaSeq (k + 2); push_cast at this; linarith
    have h4th : ((k : ℝ) + 4) ^ 2 ≤ 4 * thetaSeq (k + 2) ^ 2 := by
      linarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 4) / 2) hth_lb 2,
        show (((k : ℝ) + 4) / 2) ^ 2 = ((k : ℝ) + 4) ^ 2 / 4 by ring]
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 25.5 * L)
      (by positivity : (0 : ℝ) < ((k : ℝ) + 4) ^ 2) h4th
    rw [show 25.5 * L / (4 * thetaSeq (k + 2) ^ 2) = 6.375 * L / thetaSeq (k + 2) ^ 2 by ring]
      at hdiv
    exact ⟨hsub1, mul_le_mul_of_nonneg_right hdiv hR_nn⟩
  have hf_bigO : (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ L / (k : ℝ) ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (25.5 * R) (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 25.5 * L)
      (by positivity : (0 : ℝ) < (k : ℝ) ^ 2) (by nlinarith : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 4) ^ 2)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hmin (mem_univ _))),
      Real.norm_of_nonneg (by positivity : 0 ≤ L / (k : ℝ) ^ 2)]
    exact ((hsub_all k).1.trans (hsub_all k).2).trans
      ((mul_le_mul_of_nonneg_right hdiv hR_nn).trans_eq (by ring))
  have hgrad_sum : ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 * ‖g (x i)‖ ^ 2 ≤
      L ^ 2 * (1 / adaNAGConstTight) ^ 2 * R := by
    intro k
    have hsa : ∀ j, 1 ≤ j →
        adaNAGConstTight / L ≤ adaNAGRelaxedS N ε f g x₀ s₀ j * alphaSeq j := fun j hj ↦ by
      have h := mul_le_mul_of_nonneg_right (hs_lb j hj) (alphaSeq_pos j).le
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ (alphaSeq_pos j).ne', mul_one_div] at h
    have hstep : ∀ i, 1 ≤ i →
        (1 / 2 : ℝ) * (adaNAGConstTight ^ 2 / L ^ 2) * thetaSeq (i + 2) ^ 2 * ‖g (x i)‖ ^ 2 ≤
          adaNAGRelaxedLyap N ε f g x₀ s₀ xStar i -
            adaNAGRelaxedLyap N ε f g x₀ s₀ xStar (i + 1) := by
      intro i hi
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hV := adaNAGRelaxed_lyapunov_analysis N hε0 hconv hf x₀ hmin hs₀ (m + 1)
      have hsa_i := hsa (m + 1) (by omega); have hsa_ip1 := hsa (m + 2) (by omega)
      have hC1 := adaNAGConstTight_pos; have hC1_lt := adaNAGConstTight_lt_one
      have hth_nn : 0 ≤ thetaSeq (m + 3) ^ 2 := sq_nonneg _
      have hbranch1 : (adaNAGConstTight ^ 2 / L ^ 2) * thetaSeq (m + 3) ^ 2 ≤
          adaNAGRelaxedS N ε f g x₀ s₀ (m + 1) ^ 2 * adaNAGB (m + 1) := by
        have hsq : (adaNAGConstTight / L) ^ 2 ≤
            (adaNAGRelaxedS N ε f g x₀ s₀ (m + 1) * alphaSeq (m + 1)) ^ 2 := by
          nlinarith [div_nonneg hC1.le hL.le]
        rw [adaNAGB_succ]
        exact ((mul_le_mul_of_nonneg_right hsq hth_nn).trans_eq (by ring)).trans_eq' (by ring)
      have hcoeff_le : (adaNAGConstTight ^ 2 / L ^ 2) * thetaSeq (m + 3) ^ 2 ≤
          if adaNAGRelaxedL N ε f g x₀ s₀ (m + 1) = 0 then
            adaNAGRelaxedS N ε f g x₀ s₀ (m + 1) ^ 2 * adaNAGB (m + 1)
          else min (adaNAGRelaxedS N ε f g x₀ s₀ (m + 1) ^ 2 * adaNAGB (m + 1))
            ((adaNAGRelaxedS N ε f g x₀ s₀ (m + 2) /
              adaNAGRelaxedL N ε f g x₀ s₀ (m + 1)) * adaNAGA (m + 1)) := by
        split_ifs with hL0
        · exact hbranch1
        · refine le_min hbranch1 ?_
          have hL_pos := lt_of_le_of_ne
            (adaNAGRelaxedL_nonneg N ε hconv hf x₀ s₀ (m + 1)) (Ne.symm hL0)
          have hL_ub : adaNAGRelaxedL N ε f g x₀ s₀ (m + 1) ≤ L := by
            rw [adaNAGRelaxedL_def]
            exact stepLipEst_le_of_closedBall hconv hf hL
              (fun u hu v hv ↦ hlip u (Or.inl hu) v (Or.inl hv))
              (hx_ball (m + 1)) (hx_ball (m + 2))
          have hdiv_ge := div_le_div₀
            (mul_nonneg (adaNAGRelaxedS_pos N hε0 hconv hf x₀ hs₀ (m + 2)).le
              (alphaSeq_pos (m + 2)).le)
            hsa_ip1 hL_pos hL_ub
          have hC_sq : adaNAGConstTight ^ 2 / L ^ 2 ≤ (adaNAGConstTight / L) / L := by
            rw [div_div, ← sq]; exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg L)
          rw [adaNAGA_def, mul_assoc (alphaSeq (m + 2)),
            show m + 1 + 3 = (m + 3) + 1 by omega, thetaSeq_mul_sub_one (m + 3)]
          exact (mul_le_mul_of_nonneg_right (hC_sq.trans hdiv_ge) hth_nn).trans_eq (by ring)
      nlinarith [mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg ‖g (x (m + 1))‖)]
    have hsum_le : (1 / 2 : ℝ) * (adaNAGConstTight ^ 2 / L ^ 2) *
        ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 * ‖g (x i)‖ ^ 2 ≤
        adaNAGRelaxedLyap N ε f g x₀ s₀ xStar 1 -
          adaNAGRelaxedLyap N ε f g x₀ s₀ xStar (k + 1) := by
      rw [Finset.mul_sum]
      have hbd : ∑ i ∈ Finset.Icc 1 k, (1 / 2 : ℝ) * (adaNAGConstTight ^ 2 / L ^ 2) *
          (thetaSeq (i + 2) ^ 2 * ‖g (x i)‖ ^ 2) ≤
          ∑ i ∈ Finset.Icc 1 k, (adaNAGRelaxedLyap N ε f g x₀ s₀ xStar i -
            adaNAGRelaxedLyap N ε f g x₀ s₀ xStar (i + 1)) :=
        Finset.sum_le_sum fun i hi ↦ by linarith [hstep i (Finset.mem_Icc.mp hi).1]
      refine hbd.trans_eq ?_; clear hbd
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        cases m with | zero => simp | succ r => linarith [ihm]
    have hV1_le : adaNAGRelaxedLyap N ε f g x₀ s₀ xStar 1 ≤ (1 / 2) * R :=
      (adaNAGRelaxed_lyapunov_antitone N hε0 hconv hf x₀ hmin hs₀
        (show 0 ≤ 1 by omega)).trans hV0_le
    have hVk_nn := adaNAGRelaxedLyap_nonneg N hε0 hconv hf x₀ hmin hs₀ (k + 1)
    have hden : (0 : ℝ) < (1 / 2 : ℝ) * (adaNAGConstTight ^ 2 / L ^ 2) := by
      have := adaNAGConstTight_pos; positivity
    have hres : ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 * ‖g (x i)‖ ^ 2 ≤
        ((1 / 2 : ℝ) * R) / ((1 / 2 : ℝ) * (adaNAGConstTight ^ 2 / L ^ 2)) :=
      (le_div_iff₀' hden).mpr (by linarith)
    exact hres.trans_eq (by field_simp [hL.ne', adaNAGConstTight_pos.ne'])
  have hgrad_all : ∀ k : ℕ, ∀ hk : 0 < k,
      (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) (fun i ↦ ‖g (x i)‖ ^ 2) ≤
        (163 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * R ∧
      (163 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * R ≤
        (1956 * L ^ 2 / ((k : ℝ) * ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 47))) * R := by
    intro k hk
    have hsum_pos : 0 < ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, sq_pos_of_pos (thetaSeq_pos _)⟩
    have hm_sum : (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) (fun i ↦ ‖g (x i)‖ ^ 2) *
        ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 ≤
        ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 * ‖g (x i)‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hi) (sq_nonneg _)
    have hmin_bd : (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) (fun i ↦ ‖g (x i)‖ ^ 2) ≤
        (L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * (1 / adaNAGConstTight) ^ 2 * R :=
      ((le_div_iff₀ hsum_pos).mpr (hm_sum.trans (hgrad_sum k))).trans_eq (by ring)
    have hC1_sq : (1 / adaNAGConstTight) ^ 2 ≤ 163 := by
      rw [show (1 / adaNAGConstTight) ^ 2 = 1 / adaNAGConstTight ^ 2 by ring]
      exact one_div_adaNAGConstTight_sq_lt.le
    have h1_step :
        (L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * (1 / adaNAGConstTight) ^ 2 * R ≤
          (163 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * R := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC1_sq (div_nonneg (sq_nonneg L) hsum_pos.le)) hR_nn
      linarith [show (L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * 163 * R =
        (163 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * R by ring]
    have h1 : (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) (fun i ↦ ‖g (x i)‖ ^ 2) ≤
        (163 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * R :=
      hmin_bd.trans h1_step
    have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1956 * L ^ 2)
      (by positivity : 0 < (k : ℝ) * ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 47))
      (show (k : ℝ) * ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 47) ≤
        12 * ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 by
          linarith [poly_le_sum_Icc_thetaSeq_sq k])
    rw [show 1956 * L ^ 2 / (12 * ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) =
      163 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 by ring] at hdiv
    exact ⟨h1, mul_le_mul_of_nonneg_right hdiv hR_nn⟩
  have hg_bigO : (fun k : ℕ ↦ adaNAGMinGradSq g x k) =O[atTop]
      (fun k : ℕ ↦ L ^ 2 / (k : ℝ) ^ 3) := by
    refine Asymptotics.IsBigO.of_bound (1956 * R) (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    rw [adaNAGMinGradSq_of_pos g x hk]
    have hmin_nn : 0 ≤ (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
        (fun i ↦ ‖g (x i)‖ ^ 2) := Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _
    have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1956 * L ^ 2)
      (by positivity : 0 < (k : ℝ) ^ 3)
      (by nlinarith : (k : ℝ) ^ 3 ≤ (k : ℝ) * ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 47))
    rw [Real.norm_of_nonneg hmin_nn,
      Real.norm_of_nonneg (by positivity : 0 ≤ L ^ 2 / (k : ℝ) ^ 3)]
    exact ((hgrad_all k hk).1.trans (hgrad_all k hk).2).trans
      ((mul_le_mul_of_nonneg_right hdiv hR_nn).trans_eq (by ring))
  exact ⟨hR_nn, hsub_all, hf_bigO, hgrad_all, hg_bigO⟩

/-- **Repaired Proposition B.2 (`prop:adanag_local_smooth`, space-general exact)**:
for any `N ≥ 3`, `ε ∈ [0, barEpsilon N]`, iterate radius `Rbar` containing all iterates, and
local smoothness constant `L > 0` on `adaNAGLocalRegion x₀Tilde xStar Rbar`, relaxed AdaNAG
satisfies `AdaNAGRates` with `adaNAGRExact`. -/
theorem adaNAGRelaxed_local_smooth {N : ℕ} (hN : 3 ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεb : ε ≤ barEpsilon N) {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) {Rbar L : ℝ} (hL : 0 < L)
    (hx_ball : ∀ k : ℕ, adaNAGRelaxedX N ε f g x₀ (0.4255 / initialGuessL0 g x₀ x₀Tilde) k ∈
      closedBall xStar Rbar)
    (hlip : ∀ u ∈ adaNAGLocalRegion x₀Tilde xStar Rbar,
      ∀ v ∈ adaNAGLocalRegion x₀Tilde xStar Rbar, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    let s₀ := 0.4255 / L₀
    AdaNAGRates f g (adaNAGRelaxedX N ε f g x₀ s₀) xStar L (adaNAGRExact g x₀ s₀ L xStar) :=
  (adaNAGRelaxed_rates_of_ball hN hε0 hεb hconv hf hmin hL₀ hx_ball hL hlip).2

/-- **Repaired Proposition B.2 (`prop:adanag_local_smooth`, space-general rounded)**:
rounded `0.31, 1.4` version of `adaNAGRelaxed_local_smooth`. -/
theorem adaNAGRelaxed_local_smooth_rounded {N : ℕ} (hN : 3 ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεb : ε ≤ barEpsilon N) {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) {Rbar L : ℝ} (hL : 0 < L)
    (hx_ball : ∀ k : ℕ, adaNAGRelaxedX N ε f g x₀ (0.4255 / initialGuessL0 g x₀ x₀Tilde) k ∈
      closedBall xStar Rbar)
    (hlip : ∀ u ∈ adaNAGLocalRegion x₀Tilde xStar Rbar,
      ∀ v ∈ adaNAGLocalRegion x₀Tilde xStar Rbar, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    let s₀ := 0.4255 / L₀
    AdaNAGRates f g (adaNAGRelaxedX N ε f g x₀ s₀) xStar L (adaNAGRRep g x₀ L₀ L xStar) := by
  obtain ⟨hR_nn, hrates⟩ :=
    adaNAGRelaxed_rates_of_ball hN hε0 hεb hconv hf hmin hL₀ hx_ball hL hlip
  exact adaNAGRates_mono_R hL (adaNAGRExact_le_adaNAGRRep g x₀ hL₀ hL xStar) hR_nn hrates

/-- **Repaired Proposition B.2 (`prop:adanag_local_smooth`, `[ProperSpace E]`, exact)**:
for `3 ≤ N` and `0 < ε ≤ barEpsilon N` in a proper inner product space, relaxed AdaNAG iterates
stay in `closedBall xStar Rbar` (`0 < Rbar`), and for a local smoothness constant `L > 0` on
`adaNAGLocalRegion x₀Tilde xStar Rbar`, `AdaNAGRates` holds with `adaNAGRExact`. -/
theorem adaNAGRelaxed_local_smooth_proper [ProperSpace E] {N : ℕ} (hN : 3 ≤ N) {ε : ℝ}
    (hε0 : 0 < ε) (hεb : ε ≤ barEpsilon N) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) {x₀ x₀Tilde xStar : E}
    (hmin : IsMinOn f univ xStar) (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    let s₀ := 0.4255 / L₀
    let x := adaNAGRelaxedX N ε f g x₀ s₀
    ∃ (Rbar L : ℝ), 0 < Rbar ∧ 0 < L ∧
      (∀ k : ℕ, x k ∈ closedBall xStar Rbar) ∧
      (∀ u ∈ adaNAGLocalRegion x₀Tilde xStar Rbar,
        ∀ v ∈ adaNAGLocalRegion x₀Tilde xStar Rbar, ‖g u - g v‖ ≤ L * ‖u - v‖) ∧
      AdaNAGRates f g x xStar L (adaNAGRExact g x₀ s₀ L xStar) := by
  intro L₀ s₀ x
  have hs₀ : 0 < s₀ := div_pos (by norm_num) hL₀
  obtain ⟨R0, _, _, hx_ball0⟩ :=
    adaNAGRelaxed_boundedness_locally hN hε0 hconv hf x₀ hmin hs₀
  let Rbar : ℝ := max R0 1
  have hRbar_pos : 0 < Rbar := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  have hx_ball : ∀ k : ℕ, x k ∈ closedBall xStar Rbar :=
    fun k ↦ closedBall_subset_closedBall (le_max_left R0 1) (hx_ball0 k)
  obtain ⟨L, hL_pos, hlip⟩ := hf.exists_lipschitz_on_union_closedBall
    xStar (3 * Rbar) xStar (3 * ‖x₀Tilde - xStar‖)
  exact ⟨Rbar, L, hRbar_pos, hL_pos, hx_ball, hlip,
    adaNAGRelaxed_local_smooth hN hε0.le hεb hconv hf hmin hL₀ hL_pos hx_ball hlip⟩

/-- **Repaired Proposition B.2 (`prop:adanag_local_smooth`, `[ProperSpace E]`, rounded)**:
rounded `0.31, 1.4` version of `adaNAGRelaxed_local_smooth_proper`. -/
theorem adaNAGRelaxed_local_smooth_rounded_proper [ProperSpace E] {N : ℕ} (hN : 3 ≤ N) {ε : ℝ}
    (hε0 : 0 < ε) (hεb : ε ≤ barEpsilon N) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) {x₀ x₀Tilde xStar : E}
    (hmin : IsMinOn f univ xStar) (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    let s₀ := 0.4255 / L₀
    let x := adaNAGRelaxedX N ε f g x₀ s₀
    ∃ (Rbar L : ℝ), 0 < Rbar ∧ 0 < L ∧
      (∀ k : ℕ, x k ∈ closedBall xStar Rbar) ∧
      (∀ u ∈ adaNAGLocalRegion x₀Tilde xStar Rbar,
        ∀ v ∈ adaNAGLocalRegion x₀Tilde xStar Rbar, ‖g u - g v‖ ≤ L * ‖u - v‖) ∧
      AdaNAGRates f g x xStar L (adaNAGRRep g x₀ L₀ L xStar) := by
  intro L₀ s₀ x
  obtain ⟨Rbar, L, hRbar_pos, hL_pos, hx_ball, hlip, _⟩ :=
    adaNAGRelaxed_local_smooth_proper hN hε0 hεb hconv hf hmin hL₀
  exact ⟨Rbar, L, hRbar_pos, hL_pos, hx_ball, hlip,
    adaNAGRelaxed_local_smooth_rounded hN hε0.le hεb hconv hf hmin hL₀ hL_pos
      hx_ball hlip⟩

/-- **Repaired Theorem B.1 (`thm:adanag_local_smooth`, space-general exact)**:
specialization of `adaNAGRelaxed_local_smooth` to `N = 3` and `ε = 10⁻⁶`. -/
theorem adaNAG_thm_local_smooth {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) {x₀ x₀Tilde xStar : E}
    (hmin : IsMinOn f univ xStar) (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) {Rbar L : ℝ}
    (hL : 0 < L)
    (hx_ball : ∀ k : ℕ,
      adaNAGRelaxedX 3 (1e-6 : ℝ) f g x₀ (0.4255 / initialGuessL0 g x₀ x₀Tilde) k ∈
        closedBall xStar Rbar)
    (hlip : ∀ u ∈ adaNAGLocalRegion x₀Tilde xStar Rbar,
      ∀ v ∈ adaNAGLocalRegion x₀Tilde xStar Rbar, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    let s₀ := 0.4255 / L₀
    AdaNAGRates f g (adaNAGRelaxedX 3 (1e-6 : ℝ) f g x₀ s₀) xStar L
      (adaNAGRExact g x₀ s₀ L xStar) :=
  adaNAGRelaxed_local_smooth le_rfl (by norm_num)
    ((by norm_num : (1e-6 : ℝ) ≤ 0.3).trans barEpsilon_three_gt.le)
    hconv hf hmin hL₀ hL hx_ball hlip

/-- **Repaired Theorem B.1 (`thm:adanag_local_smooth`, space-general rounded)**:
specialization of `adaNAGRelaxed_local_smooth_rounded` to `N = 3` and `ε = 10⁻⁶`. -/
theorem adaNAG_thm_local_smooth_rounded {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) {x₀ x₀Tilde xStar : E}
    (hmin : IsMinOn f univ xStar) (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) {Rbar L : ℝ}
    (hL : 0 < L)
    (hx_ball : ∀ k : ℕ,
      adaNAGRelaxedX 3 (1e-6 : ℝ) f g x₀ (0.4255 / initialGuessL0 g x₀ x₀Tilde) k ∈
        closedBall xStar Rbar)
    (hlip : ∀ u ∈ adaNAGLocalRegion x₀Tilde xStar Rbar,
      ∀ v ∈ adaNAGLocalRegion x₀Tilde xStar Rbar, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    let s₀ := 0.4255 / L₀
    AdaNAGRates f g (adaNAGRelaxedX 3 (1e-6 : ℝ) f g x₀ s₀) xStar L
      (adaNAGRRep g x₀ L₀ L xStar) :=
  adaNAGRelaxed_local_smooth_rounded le_rfl (by norm_num)
    ((by norm_num : (1e-6 : ℝ) ≤ 0.3).trans barEpsilon_three_gt.le)
    hconv hf hmin hL₀ hL hx_ball hlip

/-- **Repaired Theorem B.1 (`thm:adanag_local_smooth`, `[ProperSpace E]`, exact)**:
specialization of `adaNAGRelaxed_local_smooth_proper` to `N = 3` and `ε = 10⁻⁶`. -/
theorem adaNAG_thm_local_smooth_proper [ProperSpace E] {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) {x₀ x₀Tilde xStar : E}
    (hmin : IsMinOn f univ xStar) (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    let s₀ := 0.4255 / L₀
    let x := adaNAGRelaxedX 3 (1e-6 : ℝ) f g x₀ s₀
    ∃ (Rbar L : ℝ), 0 < Rbar ∧ 0 < L ∧
      (∀ k : ℕ, x k ∈ closedBall xStar Rbar) ∧
      (∀ u ∈ adaNAGLocalRegion x₀Tilde xStar Rbar,
        ∀ v ∈ adaNAGLocalRegion x₀Tilde xStar Rbar, ‖g u - g v‖ ≤ L * ‖u - v‖) ∧
      AdaNAGRates f g x xStar L (adaNAGRExact g x₀ s₀ L xStar) :=
  adaNAGRelaxed_local_smooth_proper le_rfl (by norm_num)
    ((by norm_num : (1e-6 : ℝ) ≤ 0.3).trans barEpsilon_three_gt.le) hconv hf hmin hL₀

/-- **Repaired Theorem B.1 (`thm:adanag_local_smooth`, `[ProperSpace E]`, rounded)**:
specialization of `adaNAGRelaxed_local_smooth_rounded_proper` to `N = 3` and `ε = 10⁻⁶`. -/
theorem adaNAG_thm_local_smooth_rounded_proper [ProperSpace E] {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) {x₀ x₀Tilde xStar : E}
    (hmin : IsMinOn f univ xStar) (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    let s₀ := 0.4255 / L₀
    let x := adaNAGRelaxedX 3 (1e-6 : ℝ) f g x₀ s₀
    ∃ (Rbar L : ℝ), 0 < Rbar ∧ 0 < L ∧
      (∀ k : ℕ, x k ∈ closedBall xStar Rbar) ∧
      (∀ u ∈ adaNAGLocalRegion x₀Tilde xStar Rbar,
        ∀ v ∈ adaNAGLocalRegion x₀Tilde xStar Rbar, ‖g u - g v‖ ≤ L * ‖u - v‖) ∧
      AdaNAGRates f g x xStar L (adaNAGRRep g x₀ L₀ L xStar) :=
  adaNAGRelaxed_local_smooth_rounded_proper le_rfl (by norm_num)
    ((by norm_num : (1e-6 : ℝ) ≤ 0.3).trans barEpsilon_three_gt.le) hconv hf hmin hL₀

end StepsizeAndRates

section ConditionalMainTight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Conditional `lemma:stepsize_lowerbound`**: whenever the `k = 2` step-size condition
`s₂ ≥ (adaNAGConst / α₂) * S₂` holds, the paper's `adaNAGConst = α₂² α₃ / (α₃ + α₂²)` step-size
lower bound `s_k ≥ (adaNAGConst / α_k) * S_k` holds for all `k ≥ 1`. -/
theorem adaNAG_stepsize_lowerbound_of_step2 {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) (x₀ : E) {s₀ L₀ : ℝ}
    (hL₀ : 0 < L₀) (hs₀ : adaNAGR0 / L₀ ≤ s₀)
    (hstep2 : (adaNAGConst / alphaSeq 2) * adaNAGBigS f g x₀ s₀ L₀ 2 ≤ adaNAGS f g x₀ s₀ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    (adaNAGConst / alphaSeq k) * adaNAGBigS f g x₀ s₀ L₀ k ≤ adaNAGS f g x₀ s₀ k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact adaNAGS_one_ge_adaNAGConst f g x₀ hL₀ hs₀
  · have hk_ge2 : 2 ≤ k := hk2
    clear hk hk2
    induction k, hk_ge2 using Nat.le_induction with
    | base => exact hstep2
    | succ m hm ih =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
      have ha2 := alphaSeq_pos (n + 2)
      have ha3 := alphaSeq_pos (n + 3)
      have hc_pos : 0 < adaNAGConst / alphaSeq (n + 3) := div_pos adaNAGConst_pos ha3
      rw [show 2 + n + 1 = (n + 1) + 2 by omega, adaNAGS_succ_succ]
      refine le_adaMinInv_of_le ?_ (fun hne ↦ ?_)
      · have hS_le : adaNAGBigS f g x₀ s₀ L₀ (n + 3) ≤ adaNAGBigS f g x₀ s₀ L₀ (n + 2) := by
          rw [show n + 3 = (n + 2) + 1 by omega, adaNAGBigS_succ]; exact adaMinInv_le_left _ _ _
        have heq : (adaNAGConst / alphaSeq (n + 3)) * adaNAGBigS f g x₀ s₀ L₀ (n + 2) =
            (alphaSeq (n + 2) / alphaSeq (n + 3)) *
              ((adaNAGConst / alphaSeq (n + 2)) * adaNAGBigS f g x₀ s₀ L₀ (n + 2)) := by
          field_simp [ha2.ne', ha3.ne']
        have h1 : (adaNAGConst / alphaSeq (n + 3)) * adaNAGBigS f g x₀ s₀ L₀ (n + 3) ≤
            (adaNAGConst / alphaSeq (n + 3)) * adaNAGBigS f g x₀ s₀ L₀ (n + 2) :=
          mul_le_mul_of_nonneg_left hS_le hc_pos.le
        have ih' : (adaNAGConst / alphaSeq (n + 2)) * adaNAGBigS f g x₀ s₀ L₀ (n + 2) ≤
            adaNAGS f g x₀ s₀ (n + 2) := by
          simpa only [show 2 + n = n + 2 by omega] using ih
        have h2 : (adaNAGConst / alphaSeq (n + 3)) * adaNAGBigS f g x₀ s₀ L₀ (n + 2) ≤
            (alphaSeq (n + 2) / alphaSeq (n + 3)) * adaNAGS f g x₀ s₀ (n + 2) :=
          heq ▸ mul_le_mul_of_nonneg_left ih' (div_nonneg ha2.le ha3.le)
        simpa only [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega] using
          h1.trans h2
      · have hS_div : adaNAGBigS f g x₀ s₀ L₀ (n + 3) ≤ 1 / adaNAGL f g x₀ s₀ (n + 2) := by
          rw [show n + 3 = (n + 2) + 1 by omega, adaNAGBigS_succ]; exact adaMinInv_le_div hne
        have hL_pos := lt_of_le_of_ne (adaNAGL_nonneg hconv hf x₀ s₀ (n + 2)) (Ne.symm hne)
        have hmono := adaNAG_step_coeff_mono (le_refl 0) (by omega : 2 ≤ 2) (by omega : 2 ≤ n + 2)
        simp only [add_zero, mul_one] at hmono
        have hC_le : adaNAGConst ≤ alphaSeq (n + 2) ^ 2 * alphaSeq (n + 3) /
            (alphaSeq (n + 3) + alphaSeq (n + 2) ^ 2) := by
          simpa [adaNAGConst_def] using hmono
        have hden : alphaSeq (n + 3) + alphaSeq (n + 2) ^ 2 ≠ 0 := by positivity
        have hid : (alphaSeq (n + 2) ^ 2 * alphaSeq (n + 3) /
            (alphaSeq (n + 3) + alphaSeq (n + 2) ^ 2)) / alphaSeq (n + 3) =
            alphaSeq (n + 2) ^ 2 / (alphaSeq (n + 3) + alphaSeq (n + 2) ^ 2) := by
          field_simp [ha3.ne', hden]
        have hcoeff : adaNAGConst / alphaSeq (n + 3) ≤
            alphaSeq (n + 2) ^ 2 / (alphaSeq (n + 3) + alphaSeq (n + 2) ^ 2) := by
          linarith [div_le_div_of_nonneg_right hC_le ha3.le]
        have h1 := mul_le_mul_of_nonneg_left hS_div hc_pos.le
        have h2 := div_le_div_of_nonneg_right hcoeff hL_pos.le
        have h3 : (adaNAGConst / alphaSeq (n + 3)) * (1 / adaNAGL f g x₀ s₀ (n + 2)) =
            (adaNAGConst / alphaSeq (n + 3)) / adaNAGL f g x₀ s₀ (n + 2) := by ring
        simpa only [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega] using
          h1.trans (h3.symm ▸ h2)

private theorem div_thetaSeq_add_two_sq_le {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    (c / 4) / thetaSeq (k + 2) ^ 2 ≤ c / ((k : ℝ) + 4) ^ 2 := by
  have hth := half_add_two_le_thetaSeq (k + 2)
  have hsq : ((k : ℝ) + 4) ^ 2 ≤ 4 * thetaSeq (k + 2) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (((k + 2 : ℕ) : ℝ) + 2) / 2) hth 2
    push_cast at hpow; linarith
  exact (div_le_div_of_nonneg_left hc (by positivity) hsq).trans_eq' (by ring)

/-- **Conditional `thm:main_tight` with paper's exact constants `5.5 / 22 / 120 / 1440`**:
whenever `s₂ ≥ (adaNAGConst / α₂) * S₂` holds (the sole step where `adaNAGConst` fails in
general), all four bounds of `thm:main_tight` hold with `adaNAGRExact` and the paper's stated
rate constants `5.5`, `22`, `120`, `1440`. -/
theorem adaNAG_main_tight_exact_of_step2 {f : E → ℝ} {g : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde)
    {s₀ : ℝ} (hs₀_ge : adaNAGR0 / initialGuessL0 g x₀ x₀Tilde ≤ s₀)
    (hstep2 : (adaNAGConst / alphaSeq 2) *
      adaNAGBigS f g x₀ s₀ (initialGuessL0 g x₀ x₀Tilde) 2 ≤ adaNAGS f g x₀ s₀ 2) :
    let R := adaNAGRExact g x₀ s₀ L xStar
    (∀ k : ℕ, f (adaNAGX f g x₀ s₀ k) - f xStar ≤ (5.5 * L / thetaSeq (k + 2) ^ 2) * R ∧
      (5.5 * L / thetaSeq (k + 2) ^ 2) * R ≤ (22 * L / ((k : ℝ) + 4) ^ 2) * R) ∧
    (fun k : ℕ ↦ f (adaNAGX f g x₀ s₀ k) - f xStar) =O[atTop] (fun k : ℕ ↦ L / (k : ℝ) ^ 2) ∧
    (∀ k : ℕ, ∀ hk : 0 < k,
      (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
          (fun i ↦ ‖g (adaNAGX f g x₀ s₀ i)‖ ^ 2) ≤
        (120 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * R ∧
      (120 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * R ≤
        (1440 * L ^ 2 / ((k : ℝ) * ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 47))) * R) ∧
    (fun k : ℕ ↦ adaNAGMinGradSq g (adaNAGX f g x₀ s₀) k) =O[atTop]
      (fun k : ℕ ↦ L ^ 2 / (k : ℝ) ^ 3) := by
  intro R
  let L₀ := initialGuessL0 g x₀ x₀Tilde
  have hf := IsLocallySmooth.of_hasLipschitzGrad hsmooth
  have hs₀ : 0 < s₀ := lt_of_lt_of_le (div_pos adaNAGR0_pos hL₀) hs₀_ge
  have hL₀_le := initialGuessL0_le_of_hasLipschitzGrad hsmooth x₀ x₀Tilde
  have hR_nn : 0 ≤ R :=
    adaNAGRExact_nonneg hconv hf x₀ hmin hs₀ hL fun u _ v _ ↦ hsmooth.lipschitz u v
  have hV0_le : adaNAGLyap f g x₀ s₀ xStar 0 ≤ (1 / 2) * R := by
    have := adaNAG_lyapunov_k0_of_hasLipschitzGrad hconv hsmooth x₀ hmin hs₀ hL
    dsimp only [R]; rw [adaNAGRExact_def]; linarith
  have hs_lb : ∀ j : ℕ, 1 ≤ j → (adaNAGConst / alphaSeq j) * (1 / L) ≤ adaNAGS f g x₀ s₀ j :=
    fun j hj ↦ (mul_le_mul_of_nonneg_left
      (one_div_le_adaNAGBigS_of_hasLipschitzGrad hconv hsmooth hL x₀ s₀ hL₀ hL₀_le j)
      (div_nonneg adaNAGConst_pos.le (alphaSeq_pos j).le)).trans
      (adaNAG_stepsize_lowerbound_of_step2 hconv hf x₀ hL₀ hs₀_ge hstep2 hj)
  have hsub_all : ∀ k : ℕ,
      f (adaNAGX f g x₀ s₀ k) - f xStar ≤ (5.5 * L / thetaSeq (k + 2) ^ 2) * R ∧
      (5.5 * L / thetaSeq (k + 2) ^ 2) * R ≤ (22 * L / ((k : ℝ) + 4) ^ 2) * R := by
    intro k
    have hVk := (adaNAG_lyapunov_antitone hconv hf x₀ hmin hs₀ (Nat.zero_le k)).trans hV0_le
    have hVk_lb : adaNAGS f g x₀ s₀ (k + 1) * adaNAGA k * (f (adaNAGX f g x₀ s₀ k) - f xStar) ≤
        adaNAGLyap f g x₀ s₀ xStar k := by
      rw [adaNAGLyap_def]
      have := adaNAGS_pos hconv hf x₀ hs₀ k; have := adaNAGB_pos k
      linarith [show 0 ≤ (1 / 2 : ℝ) * adaNAGS f g x₀ s₀ k ^ 2 * adaNAGB k *
          ‖g (adaNAGX f g x₀ s₀ k)‖ ^ 2 by positivity,
        show 0 ≤ (1 / 2 : ℝ) * ‖adaNAGZ f g x₀ s₀ (k + 1) - xStar‖ ^ 2 by positivity]
    have ha1 := alphaSeq_pos (k + 1); have hA := adaNAGA_pos k
    have hth2 := thetaSeq_pos (k + 2); have hC := adaNAGConst_pos
    have hf_nn : 0 ≤ f (adaNAGX f g x₀ s₀ k) - f xStar := sub_nonneg.mpr (hmin (mem_univ _))
    have hden_lb : adaNAGConst / L * thetaSeq (k + 2) ^ 2 ≤
        adaNAGS f g x₀ s₀ (k + 1) * adaNAGA k := by
      have hm := mul_le_mul_of_nonneg_right (hs_lb (k + 1) (by omega)) hA.le
      have hid : (adaNAGConst / alphaSeq (k + 1)) * (1 / L) * adaNAGA k =
          adaNAGConst / L * thetaSeq (k + 2) ^ 2 := by
        rw [adaNAGA_def, mul_assoc (alphaSeq (k + 1)), thetaSeq_mul_sub_one (k + 2)]
        field_simp [ha1.ne', hL.ne']
      linarith
    have hprod : adaNAGConst / L * thetaSeq (k + 2) ^ 2 * (f (adaNAGX f g x₀ s₀ k) - f xStar) ≤
        (1 / 2) * R := (mul_le_mul_of_nonneg_right hden_lb hf_nn).trans (hVk_lb.trans hVk)
    have hf_le :
        f (adaNAGX f g x₀ s₀ k) - f xStar ≤
          (1 / (2 * adaNAGConst)) * (L / thetaSeq (k + 2) ^ 2) * R := by
      have hp : 0 < adaNAGConst / L * thetaSeq (k + 2) ^ 2 := by positivity
      exact ((le_div_iff₀' hp).mpr hprod).trans_eq (by field_simp [hC.ne', hL.ne', hth2.ne'])
    have hsub1 : f (adaNAGX f g x₀ s₀ k) - f xStar ≤ (5.5 * L / thetaSeq (k + 2) ^ 2) * R :=
      hf_le.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right one_div_two_mul_adaNAGConst_lt.le (by positivity))
        hR_nn).trans_eq (by ring))
    have hdiv : 5.5 * L / thetaSeq (k + 2) ^ 2 ≤ 22 * L / ((k : ℝ) + 4) ^ 2 := by
      simpa only [show (22 * L : ℝ) / 4 = 5.5 * L by ring] using
        div_thetaSeq_add_two_sq_le (by positivity : 0 ≤ 22 * L) k
    exact ⟨hsub1, mul_le_mul_of_nonneg_right hdiv hR_nn⟩
  have hf_bigO : (fun k : ℕ ↦ f (adaNAGX f g x₀ s₀ k) - f xStar) =O[atTop]
      (fun k : ℕ ↦ L / (k : ℝ) ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (22 * R) (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 22 * L)
      (by positivity : (0 : ℝ) < (k : ℝ) ^ 2) (by nlinarith : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 4) ^ 2)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hmin (mem_univ _))),
      Real.norm_of_nonneg (by positivity : 0 ≤ L / (k : ℝ) ^ 2)]
    exact ((hsub_all k).1.trans (hsub_all k).2).trans
      ((mul_le_mul_of_nonneg_right hdiv hR_nn).trans_eq (by ring))
  have hgrad_sum : ∀ k : ℕ,
      ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 * ‖g (adaNAGX f g x₀ s₀ i)‖ ^ 2 ≤
        L ^ 2 * (1 / adaNAGConst) ^ 2 * R := by
    intro k
    have hsa : ∀ j, 1 ≤ j → adaNAGConst / L ≤ adaNAGS f g x₀ s₀ j * alphaSeq j := fun j hj ↦ by
      have h := mul_le_mul_of_nonneg_right (hs_lb j hj) (alphaSeq_pos j).le
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ (alphaSeq_pos j).ne', mul_one_div] at h
    have hstep : ∀ i, 1 ≤ i →
        (1 / 2 : ℝ) * (adaNAGConst ^ 2 / L ^ 2) * thetaSeq (i + 2) ^ 2 *
            ‖g (adaNAGX f g x₀ s₀ i)‖ ^ 2 ≤
          adaNAGLyap f g x₀ s₀ xStar i - adaNAGLyap f g x₀ s₀ xStar (i + 1) := by
      intro i hi
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hV := adaNAG_lyapunov_analysis hconv hf x₀ hmin hs₀ (m + 1)
      have hsa_i := hsa (m + 1) (by omega); have hsa_ip1 := hsa (m + 2) (by omega)
      have hC := adaNAGConst_pos; have hC_lt := adaNAGConst_lt_one
      have hth_nn : 0 ≤ thetaSeq (m + 3) ^ 2 := sq_nonneg _
      have hbranch1 : (adaNAGConst ^ 2 / L ^ 2) * thetaSeq (m + 3) ^ 2 ≤
          adaNAGS f g x₀ s₀ (m + 1) ^ 2 * adaNAGB (m + 1) := by
        have hsq : (adaNAGConst / L) ^ 2 ≤ (adaNAGS f g x₀ s₀ (m + 1) * alphaSeq (m + 1)) ^ 2 := by
          nlinarith [div_nonneg hC.le hL.le]
        rw [adaNAGB_succ]
        exact ((mul_le_mul_of_nonneg_right hsq hth_nn).trans_eq (by ring)).trans_eq' (by ring)
      have hcoeff_le : (adaNAGConst ^ 2 / L ^ 2) * thetaSeq (m + 3) ^ 2 ≤
          if adaNAGL f g x₀ s₀ (m + 1) = 0 then adaNAGS f g x₀ s₀ (m + 1) ^ 2 * adaNAGB (m + 1)
          else min (adaNAGS f g x₀ s₀ (m + 1) ^ 2 * adaNAGB (m + 1))
            ((adaNAGS f g x₀ s₀ (m + 2) / adaNAGL f g x₀ s₀ (m + 1)) * adaNAGA (m + 1)) := by
        split_ifs with hL_eq
        · exact hbranch1
        · refine le_min hbranch1 ?_
          have hL_pos := lt_of_le_of_ne (adaNAGL_nonneg hconv hf x₀ s₀ (m + 1)) (Ne.symm hL_eq)
          have hdiv_ge := div_le_div₀
            (mul_nonneg (adaNAGS_pos hconv hf x₀ hs₀ (m + 2)).le (alphaSeq_pos (m + 2)).le)
            hsa_ip1 hL_pos ((adaNAGL_def ..).trans_le
              (stepLipEst_le_of_hasLipschitzGrad hL hconv hsmooth _ _))
          have hC_sq : adaNAGConst ^ 2 / L ^ 2 ≤ (adaNAGConst / L) / L := by
            rw [div_div, ← sq]; exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg L)
          rw [adaNAGA_def, mul_assoc (alphaSeq (m + 2)),
            show m + 1 + 3 = (m + 3) + 1 by omega, thetaSeq_mul_sub_one (m + 3)]
          exact (mul_le_mul_of_nonneg_right (hC_sq.trans hdiv_ge) hth_nn).trans_eq (by ring)
      nlinarith [mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg ‖g (adaNAGX f g x₀ s₀ (m + 1))‖)]
    have hsum_le : (1 / 2 : ℝ) * (adaNAGConst ^ 2 / L ^ 2) *
        ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 * ‖g (adaNAGX f g x₀ s₀ i)‖ ^ 2 ≤
        adaNAGLyap f g x₀ s₀ xStar 1 - adaNAGLyap f g x₀ s₀ xStar (k + 1) := by
      rw [Finset.mul_sum]
      have hbd : ∑ i ∈ Finset.Icc 1 k, (1 / 2 : ℝ) * (adaNAGConst ^ 2 / L ^ 2) *
          (thetaSeq (i + 2) ^ 2 * ‖g (adaNAGX f g x₀ s₀ i)‖ ^ 2) ≤
          ∑ i ∈ Finset.Icc 1 k,
            (adaNAGLyap f g x₀ s₀ xStar i - adaNAGLyap f g x₀ s₀ xStar (i + 1)) :=
        Finset.sum_le_sum fun i hi ↦ by linarith [hstep i (Finset.mem_Icc.mp hi).1]
      refine hbd.trans_eq ?_; clear hbd
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        cases m with | zero => simp | succ r => linarith [ihm]
    have hV1_le : adaNAGLyap f g x₀ s₀ xStar 1 ≤ (1 / 2) * R :=
      (adaNAG_lyapunov_antitone hconv hf x₀ hmin hs₀ (show 0 ≤ 1 by omega)).trans hV0_le
    have hVk_nn := adaNAGLyap_nonneg hconv hf x₀ hmin hs₀ (k + 1)
    have hden : (0 : ℝ) < (1 / 2 : ℝ) * (adaNAGConst ^ 2 / L ^ 2) := by
      have := adaNAGConst_pos; positivity
    have hres : ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 * ‖g (adaNAGX f g x₀ s₀ i)‖ ^ 2 ≤
        ((1 / 2 : ℝ) * R) / ((1 / 2 : ℝ) * (adaNAGConst ^ 2 / L ^ 2)) :=
      (le_div_iff₀' hden).mpr (by linarith)
    exact hres.trans_eq (by field_simp [hL.ne', adaNAGConst_pos.ne'])
  have hgrad_all : ∀ k : ℕ, ∀ hk : 0 < k,
      (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
          (fun i ↦ ‖g (adaNAGX f g x₀ s₀ i)‖ ^ 2) ≤
        (120 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * R ∧
      (120 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * R ≤
        (1440 * L ^ 2 / ((k : ℝ) * ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 47))) * R := by
    intro k hk
    have hsum_pos : 0 < ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, sq_pos_of_pos (thetaSeq_pos _)⟩
    have hm_sum : (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
          (fun i ↦ ‖g (adaNAGX f g x₀ s₀ i)‖ ^ 2) *
        ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 ≤
        ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 * ‖g (adaNAGX f g x₀ s₀ i)‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hi) (sq_nonneg _)
    have hmin_bd : (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
          (fun i ↦ ‖g (adaNAGX f g x₀ s₀ i)‖ ^ 2) ≤
        (L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * (1 / adaNAGConst) ^ 2 * R :=
      ((le_div_iff₀ hsum_pos).mpr (hm_sum.trans (hgrad_sum k))).trans_eq (by ring)
    have hC_sq : (1 / adaNAGConst) ^ 2 ≤ 120 := by
      rw [show (1 / adaNAGConst) ^ 2 = 1 / adaNAGConst ^ 2 by ring]
      exact one_div_adaNAGConst_sq_lt.le
    have h1_step :
        (L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * (1 / adaNAGConst) ^ 2 * R ≤
          (120 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * R := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC_sq (div_nonneg (sq_nonneg L) hsum_pos.le)) hR_nn
      linarith [show (L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * 120 * R =
        (120 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) * R by ring]
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1440 * L ^ 2)
      (by positivity : 0 < (k : ℝ) * ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 47))
      (show (k : ℝ) * ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 47) ≤
        12 * ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 by linarith [poly_le_sum_Icc_thetaSeq_sq k])
    rw [show 1440 * L ^ 2 / (12 * ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2) =
      120 * L ^ 2 / ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 by ring] at hdiv
    exact ⟨hmin_bd.trans h1_step, mul_le_mul_of_nonneg_right hdiv hR_nn⟩
  have hg_bigO : (fun k : ℕ ↦ adaNAGMinGradSq g (adaNAGX f g x₀ s₀) k) =O[atTop]
      (fun k : ℕ ↦ L ^ 2 / (k : ℝ) ^ 3) := by
    refine Asymptotics.IsBigO.of_bound (1440 * R) (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    rw [adaNAGMinGradSq_of_pos g (adaNAGX f g x₀ s₀) hk]
    have hmin_nn : 0 ≤ (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
        (fun i ↦ ‖g (adaNAGX f g x₀ s₀ i)‖ ^ 2) := Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _
    have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1440 * L ^ 2)
      (by positivity : (0 : ℝ) < (k : ℝ) ^ 3)
      (by nlinarith : (k : ℝ) ^ 3 ≤ (k : ℝ) * ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 47))
    rw [Real.norm_of_nonneg hmin_nn,
      Real.norm_of_nonneg (by positivity : 0 ≤ L ^ 2 / (k : ℝ) ^ 3)]
    exact ((hgrad_all k hk).1.trans (hgrad_all k hk).2).trans
      ((mul_le_mul_of_nonneg_right hdiv hR_nn).trans_eq (by ring))
  exact ⟨hsub_all, hf_bigO, hgrad_all, hg_bigO⟩

end ConditionalMainTight

end Papers.arxiv_2505_11670
