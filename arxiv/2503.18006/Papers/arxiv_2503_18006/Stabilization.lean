module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   "On classical solutions in the stabilization problem for nonholonomic control systems with
   time-varying feedback laws", arXiv:2503.18006 (v2), https://arxiv.org/abs/2503.18006, DOI:
   https://doi.org/10.1109/CDC57313.2025.11312233. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18006.ChenFliess
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Basic.Real.Sign
import TauCeti.Analysis.ODE.Gronwall.Interior
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stabilization Theorems for Nonholonomic Systems with Oscillatory Feedback

Main asymptotic stabilization results from Section 2 of `arXiv:2503.18006v2`:

* `Papers.arxiv_2503_18006.oscillatingInput_sum_bound`: uniform `O(ε^{-1/2})` bound on the
  oscillatory basis sum `∑_{I ∈ S} ∑_{k=1}^m |φ_k^{I, ε}(t)| ≤ c_φ ε^{-1/2}` with
  `c_φ = 2 √(2π) ∑_{I ∈ S} √(κ_I)`.
* `Papers.arxiv_2503_18006.apriori_trajectory_bound`: a priori linear growth `(2.11)` and
  Grönwall trajectory bound `(2.12)`.
* `asymptotic_stabilization_closedLoop`: **Theorem 1**, proving local asymptotic convergence
  `‖x(t)‖ → 0` as `t → +∞` of
  classical solutions to `(2.5)` for sufficiently small `ε > 0`.
* `Papers.arxiv_2503_18006.negDef_lyapunovMainPart_of_ratio_bdd`: **Lemma 2**, giving a
  sufficient ratio condition for choosing `γ > 0` so that `W(x)` in `(2.10)` is negative definite.
* `Papers.arxiv_2503_18006.inverseControlBracket_identity` and
  `Papers.arxiv_2503_18006.asymptotic_stabilization_inverseFeedback`: **Theorem 2**,
  inverse-matrix feedback stabilization `(2.13)`–`(2.15)` (including the repaired `1/2` factor in
  `Φ(x, γ)`).
-/

@[expose] public section

noncomputable section

open Set Real Filter VectorField
open scoped Topology

namespace Papers.arxiv_2503_18006

/-! ### 1. A Priori Oscillatory Input and Grönwall Trajectory Bounds `(2.11)`–`(2.12)` -/

/-- The constant `c_φ = 2 √(2π) ∑_{I ∈ S} √(κ_I)` appearing in the oscillatory input bound. -/
def oscInputBoundConst {m : ℕ} (S : Finset (Fin m × Fin m)) (κ : Fin m × Fin m → ℕ) : ℝ :=
  2 * Real.sqrt (2 * Real.pi) * ∑ I ∈ S, Real.sqrt (κ I : ℝ)

lemma oscInputBoundConst_nonneg {m : ℕ} (S : Finset (Fin m × Fin m)) (κ : Fin m × Fin m → ℕ) :
    0 ≤ oscInputBoundConst S κ := by
  unfold oscInputBoundConst
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)

/-- Elementary bound `|cos θ| + |sin θ| ≤ √2`. -/
private lemma abs_cos_add_abs_sin_le_sqrt_two (θ : ℝ) :
    |Real.cos θ| + |Real.sin θ| ≤ Real.sqrt 2 := by
  have hsq : (|Real.cos θ| + |Real.sin θ|) ^ 2 ≤ 2 := by
    have h1 : (|Real.cos θ| - |Real.sin θ|) ^ 2 ≥ 0 := sq_nonneg _
    have h2 : |Real.cos θ| ^ 2 + |Real.sin θ| ^ 2 = 1 := by
      rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith
  have hnonneg : 0 ≤ |Real.cos θ| + |Real.sin θ| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  calc |Real.cos θ| + |Real.sin θ|
      = Real.sqrt ((|Real.cos θ| + |Real.sin θ|) ^ 2) := (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hsq

/-- Uniform bound `∑_{I ∈ S} ∑_{k=1}^m |φ_k^{I, ε}(t)| ≤ c_φ / √ε` for `ε > 0`. -/
lemma oscillatingInput_sum_bound {m : ℕ} (S : Finset (Fin m × Fin m))
    (hS_ne : ∀ I ∈ S, I.1 ≠ I.2) (κ : Fin m × Fin m → ℕ) (ε t : ℝ) :
    (∑ I ∈ S, ∑ k : Fin m, |oscillatingInput m κ I ε k t|) ≤
      oscInputBoundConst S κ / Real.sqrt ε := by
  have hpair : ∀ I ∈ S, (∑ k : Fin m, |oscillatingInput m κ I ε k t|) ≤
      2 * Real.sqrt (2 * Real.pi) * Real.sqrt (κ I : ℝ) / Real.sqrt ε := by
    intro I hI
    have hne : I.1 ≠ I.2 := hS_ne I hI
    have hsum_k : (∑ k : Fin m, |oscillatingInput m κ I ε k t|) =
        |oscillatingInput m κ I ε I.1 t| + |oscillatingInput m κ I ε I.2 t| := by
      have hsplit : (∑ k : Fin m, |oscillatingInput m κ I ε k t|) =
          |oscillatingInput m κ I ε I.1 t| +
            ∑ k ∈ Finset.univ.erase I.1, |oscillatingInput m κ I ε k t| :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ I.1)).symm
      rw [hsplit]
      congr 1
      have hmem2 : I.2 ∈ Finset.univ.erase I.1 :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ I.2⟩
      rw [← Finset.add_sum_erase _ _ hmem2]
      have hrest :
          ∑ k ∈ (Finset.univ.erase I.1).erase I.2, |oscillatingInput m κ I ε k t| = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk2 : k ≠ I.2 := (Finset.mem_erase.mp hk).1
        have hk1 : k ≠ I.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [oscillatingInput_of_ne κ I ε hk1 hk2 t]
      rw [hrest, add_zero]
    rw [hsum_k, oscillatingInput_fst, oscillatingInput_snd κ I hne]
    set A := 2 * Real.sqrt ((κ I : ℝ) * Real.pi / ε)
    have hA_nonneg : 0 ≤ A := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    set θ := (κ I : ℝ) * (2 * Real.pi / ε) * t
    have habs : |A * Real.cos θ| + |A * Real.sin θ| = A * (|Real.cos θ| + |Real.sin θ|) := by
      simp only [A, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      ring
    rw [habs]
    have hroot :
        A * Real.sqrt 2 = 2 * Real.sqrt (2 * Real.pi) * Real.sqrt (κ I : ℝ) / Real.sqrt ε := by
      dsimp only [A]
      have hk_nonneg : (0 : ℝ) ≤ (κ I : ℝ) := Nat.cast_nonneg _
      have hpi_nonneg : (0 : ℝ) ≤ Real.pi := Real.pi_nonneg
      rw [Real.sqrt_div (mul_nonneg hk_nonneg hpi_nonneg), Real.sqrt_mul hk_nonneg]
      have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
        Real.sqrt_mul (by norm_num) Real.pi
      rw [h2pi]
      ring
    rw [← hroot]
    exact mul_le_mul_of_nonneg_left (abs_cos_add_abs_sin_le_sqrt_two θ) hA_nonneg
  calc (∑ I ∈ S, ∑ k : Fin m, |oscillatingInput m κ I ε k t|)
      ≤ ∑ I ∈ S, (2 * Real.sqrt (2 * Real.pi) * Real.sqrt (κ I : ℝ) / Real.sqrt ε) :=
        Finset.sum_le_sum hpair
    _ = oscInputBoundConst S κ / Real.sqrt ε := by
        unfold oscInputBoundConst
        simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]

/-- **A priori estimates `(2.11)`–`(2.12)`.**
On a convex ball `Metric.closedBall 0 R ⊆ D` where `g_0(0) = 0`, `g_k^I(0) = 0`, and the Fréchet
derivatives satisfy `‖Dg_0(y)‖ ≤ L_0` and `‖Dg_k^I(y)‖ ≤ L_g`, any classical solution `x`
remaining in `Metric.closedBall 0 R` on `[0, τ]` (`0 ≤ τ ≤ ε`) satisfies
`‖x(t)‖ ≤ ‖x(0)‖ exp(L_0 ε + |γ| L_g c_φ √ε)` for all `t ∈ [0, τ]`. -/
theorem apriori_trajectory_bound {m n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {S : Finset (Fin m × Fin m)} (hS_ne : ∀ I ∈ S, I.1 ≠ I.2)
    {κ : Fin m × Fin m → ℕ}
    {g0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg0 : ContDiffOn ℝ 1 g0 D)
    (hgI : ∀ I ∈ S, ∀ k : Fin m, ContDiffOn ℝ 1 (gI I k) D)
    (hg0_zero : g0 0 = 0)
    (hgI_zero : ∀ I ∈ S, ∀ k : Fin m, gI I k 0 = 0)
    {R L0 Lg γ ε τ : ℝ} (hR : 0 < R) (hL0 : 0 ≤ L0) (hLg : 0 ≤ Lg)
    (hε : 0 < ε) (hτ0 : 0 ≤ τ) (hτε : τ ≤ ε)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ⊆ D)
    (hDg0 : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ‖fderiv ℝ g0 y‖ ≤ L0)
    (hDgI : ∀ I ∈ S, ∀ k : Fin m,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ‖fderiv ℝ (gI I k) y‖ ≤ Lg)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_ball : ∀ t ∈ Icc 0 τ, x t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hx_deriv : ∀ t ∈ Icc 0 τ,
      HasDerivAt x (closedLoopField S κ g0 gI γ ε (x t) t) t) :
    ∀ t ∈ Icc 0 τ,
      ‖x t‖ ≤ ‖x 0‖ *
        Real.exp (L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε) := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  have hconv : Convex ℝ B := convex_closedBall 0 R
  have h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ B := Metric.mem_closedBall_self hR.le
  have hg0_bound : ∀ y ∈ B, ‖g0 y‖ ≤ L0 * ‖y‖ := by
    intro y hy
    have hdiff : ∀ z ∈ B, HasFDerivWithinAt g0 (fderiv ℝ g0 z) B z := fun z hz ↦
      ((hg0.differentiableOn one_ne_zero z (hball hz)).differentiableAt
        (hD.mem_nhds (hball hz))).hasFDerivAt.hasFDerivWithinAt
    have hlip := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hDg0 h0B hy
    simpa only [hg0_zero, sub_zero] using hlip
  have hgI_bound : ∀ I ∈ S, ∀ k : Fin m, ∀ y ∈ B, ‖gI I k y‖ ≤ Lg * ‖y‖ := by
    intro I hI k y hy
    have hdiff : ∀ z ∈ B, HasFDerivWithinAt (gI I k) (fderiv ℝ (gI I k) z) B z := fun z hz ↦
      (((hgI I hI k).differentiableOn one_ne_zero z (hball hz)).differentiableAt
        (hD.mem_nhds (hball hz))).hasFDerivAt.hasFDerivWithinAt
    have hlip := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff (hDgI I hI k) h0B hy
    simpa only [hgI_zero I hI k, sub_zero] using hlip
  let K_gron := L0 + |γ| * Lg * oscInputBoundConst S κ / Real.sqrt ε
  have hK_nonneg : 0 ≤ K_gron :=
    add_nonneg hL0 (div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hLg)
      (oscInputBoundConst_nonneg S κ)) (Real.sqrt_nonneg _))
  have hrhs_bound : ∀ t ∈ Icc 0 τ,
      ‖closedLoopField S κ g0 gI γ ε (x t) t‖ ≤ K_gron * ‖x t‖ + 0 := by
    intro t ht
    rw [add_zero]
    have hxt : x t ∈ B := hx_ball t ht
    have hosc_sum :
        ‖∑ I ∈ S, ∑ k : Fin m, oscillatingInput m κ I ε k t • gI I k (x t)‖ ≤
          (oscInputBoundConst S κ / Real.sqrt ε) * (Lg * ‖x t‖) := by
      calc ‖∑ I ∈ S, ∑ k : Fin m, oscillatingInput m κ I ε k t • gI I k (x t)‖
          ≤ ∑ I ∈ S, ‖∑ k : Fin m, oscillatingInput m κ I ε k t • gI I k (x t)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ I ∈ S, ∑ k : Fin m, |oscillatingInput m κ I ε k t| * (Lg * ‖x t‖) := by
            refine Finset.sum_le_sum fun I hI ↦ (norm_sum_le _ _).trans ?_
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hgI_bound I hI k (x t) hxt) (abs_nonneg _)
        _ = (∑ I ∈ S, ∑ k : Fin m, |oscillatingInput m κ I ε k t|) * (Lg * ‖x t‖) := by
            simp only [Finset.sum_mul]
        _ ≤ (oscInputBoundConst S κ / Real.sqrt ε) * (Lg * ‖x t‖) :=
            mul_le_mul_of_nonneg_right (oscillatingInput_sum_bound S hS_ne κ ε t)
              (mul_nonneg hLg (norm_nonneg _))
    calc ‖closedLoopField S κ g0 gI γ ε (x t) t‖
        ≤ ‖g0 (x t)‖ + ‖γ • ∑ I ∈ S, ∑ k : Fin m,
            oscillatingInput m κ I ε k t • gI I k (x t)‖ := norm_add_le _ _
      _ = ‖g0 (x t)‖ + |γ| * ‖∑ I ∈ S, ∑ k : Fin m,
            oscillatingInput m κ I ε k t • gI I k (x t)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ L0 * ‖x t‖ + |γ| * ((oscInputBoundConst S κ / Real.sqrt ε) * (Lg * ‖x t‖)) :=
          add_le_add (hg0_bound (x t) hxt)
            (mul_le_mul_of_nonneg_left hosc_sum (abs_nonneg _))
      _ = K_gron * ‖x t‖ := by
          dsimp only [K_gron]
          ring
  have hx_cont : ContinuousOn x (Icc 0 τ) := fun t ht ↦
    (hx_deriv t ht).continuousAt.continuousWithinAt
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (t₀ := 0) ⟨le_rfl, hτ0⟩ hx_cont (fun t ht ↦ hx_deriv t (Ioo_subset_Icc_self ht))
    le_rfl (fun t ht ↦ hrhs_bound t (Ioo_subset_Icc_self ht))
  intro t ht
  have hg_t := hgron t ht
  rw [sub_zero, abs_of_nonneg ht.1] at hg_t
  have hgron_le : gronwallBound ‖x 0‖ K_gron 0 t ≤ ‖x 0‖ * Real.exp (K_gron * t) := by
    unfold gronwallBound
    split_ifs with hK0
    · simp [hK0]
    · ring_nf
      exact le_rfl
  have hKt_le : K_gron * t ≤ L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε := by
    have h1 : K_gron * t ≤ K_gron * ε :=
      mul_le_mul_of_nonneg_left (ht.2.trans hτε) hK_nonneg
    have hsqrt_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    have h2 : K_gron * ε = L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε := by
      dsimp only [K_gron]
      calc (L0 + |γ| * Lg * oscInputBoundConst S κ / Real.sqrt ε) * ε
          = L0 * ε + |γ| * Lg * oscInputBoundConst S κ * (ε / Real.sqrt ε) := by ring
        _ = L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε := by
            congr 2
            rw [div_eq_iff hsqrt_ne, hsq]
    linarith
  exact hg_t.trans (hgron_le.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKt_le) (norm_nonneg _)))

/-! ### 2. Main Asymptotic Stabilization Theorem (`\label{prop_general}`, Theorem 1) -/

/-- **Theorem 1.**
Let `V : D → ℝ` and `g_0, g_k^I : D → ℝⁿ` (`k ∈ {1, ..., m}`, `I ∈ S`) be `C²` on an open
domain `D ⊆ ℝⁿ`, let `γ` be a constant, and let `D' ⊆ D` be a compact domain with
`0 ∈ interior D'` such that:
1. `V` is positive definite on `D'`;
2. `W(x)` from `(2.10)` is negative definite on `D'`;
3. there exist `ε̄ > 0` and `c_r > 0` such that along every classical solution on `[0, ε]`
   (`0 < ε ≤ ε̄`) starting at `x⁰ ∈ D'`, the remainder `r` in `(2.9)` satisfies
   `|r| ≤ -c_r W(x⁰)`;
4. `g_0(0) = 0` and `g_k^I(0) = 0` for all `k, I`.

Then there exist `δ > 0` and `ε₂ > 0` such that for every `ε ∈ (0, ε₂)`, every global classical
solution `x(t)` (`t ≥ 0`) of `(2.5)` with `x(0) ∈ B_δ(0) ⊆ D'` converges to `0` as `t → +∞`. -/
theorem asymptotic_stabilization_closedLoop {m n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {S : Finset (Fin m × Fin m)} (hS_ne : ∀ I ∈ S, I.1 ≠ I.2)
    {κ : Fin m × Fin m → ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 2 V D)
    {g0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg0 : ContDiffOn ℝ 2 g0 D)
    (hgI : ∀ I ∈ S, ∀ k : Fin m, ContDiffOn ℝ 2 (gI I k) D)
    {γ : ℝ}
    {D' : Set (EuclideanSpace ℝ (Fin n))} (hD'D : D' ⊆ D)
    (h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior D')
    (hV_pos : IsPositiveDefiniteOn V D')
    (hW_neg : IsNegativeDefiniteOn (lyapunovMainPart S g0 gI V γ) D')
    {ε_bar c_r : ℝ} (hε_bar : 0 < ε_bar) (hc_r : 0 < c_r)
    (hrem : ∀ x0 ∈ D', ∀ ε ∈ Ioc 0 ε_bar, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x0 →
      IsClassicalSolutionOn (closedLoopField S κ g0 gI γ ε) D' (Icc 0 ε) x →
      |((V (x ε) - V x0) / ε - lyapunovMainPart S g0 gI V γ x0) / Real.sqrt ε| ≤
        -c_r * lyapunovMainPart S g0 gI V γ x0)
    (hg0_zero : g0 0 = 0)
    (hgI_zero : ∀ I ∈ S, ∀ k : Fin m, gI I k 0 = 0) :
    ∃ δ > 0, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D' ∧
      ∃ ε₂ > 0, ∀ ε ∈ Ioo 0 ε₂, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        x 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ →
        IsClassicalSolutionOn (closedLoopField S κ g0 gI γ ε) D (Ici 0) x →
        Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨r₀, hr₀, hball₀⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (mem_interior_iff_mem_nhds.mp h0_int)
    refine ⟨r₀, hr₀, hball₀, 1, zero_lt_one, fun ε _ x _ _ ↦ ?_⟩
    have hzero : ∀ t : ℝ, x t = 0 := fun t ↦ Subsingleton.elim (x t) 0
    simp [hzero]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨r_int, hr_int, hball_int⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp h0_int)
  let B_out := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r_int
  have hB_out_D' : B_out ⊆ D' := hball_int
  have hB_out_D : B_out ⊆ D := hB_out_D'.trans hD'D
  have hV_cont : ContinuousOn V D' := hV.continuousOn.mono hD'D
  have hW_cont : ContinuousOn (lyapunovMainPart S g0 gI V γ) D' := by
    have hDV : ContinuousOn (fderiv ℝ V) D :=
      (hV.of_le one_le_two).continuousOn_fderiv_of_isOpen hD le_rfl
    have h1 : ContinuousOn (lieDeriv g0 V) D := hDV.clm_apply hg0.continuousOn
    have h2 : ContinuousOn
        (fun x ↦ ∑ I ∈ S, lieDeriv (VectorField.lieBracket ℝ (gI I I.1) (gI I I.2)) V x) D := by
      have haux : ∀ T : Finset (Fin m × Fin m),
          (∀ I ∈ T, ∀ k : Fin m, ContDiffOn ℝ 2 (gI I k) D) →
          ContinuousOn
            (fun x ↦ ∑ I ∈ T, lieDeriv (VectorField.lieBracket ℝ (gI I I.1) (gI I I.2)) V x) D := by
        classical
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simpa using continuousOn_const
        | insert I T' hI ih =>
          intro hT
          simp only [Finset.sum_insert hI]
          refine ContinuousOn.add ?_ (ih fun J hJ ↦ hT J (Finset.mem_insert_of_mem hJ))
          have hI' := hT I (Finset.mem_insert_self I T')
          have hbr : ContinuousOn (VectorField.lieBracket ℝ (gI I I.1) (gI I I.2)) D := by
            have hd1 : ContinuousOn (fun x ↦ fderiv ℝ (gI I I.2) x (gI I I.1 x)) D :=
              ((hI' I.2).of_le one_le_two |>.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply
                (hI' I.1).continuousOn
            have hd2 : ContinuousOn (fun x ↦ fderiv ℝ (gI I I.1) x (gI I I.2 x)) D :=
              ((hI' I.1).of_le one_le_two |>.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply
                (hI' I.2).continuousOn
            exact hd1.sub hd2
          exact hDV.clm_apply hbr
      exact haux S hgI
    exact (h1.add (continuousOn_const.mul h2)).mono hD'D
  have hsph_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r_int).Nonempty :=
    NormedSpace.sphere_nonempty.mpr hr_int.le
  obtain ⟨y_sph, hy_sph_mem, hy_sph_min⟩ := (isCompact_sphere 0 r_int).exists_isMinOn hsph_ne
    (hV_cont.mono (Metric.sphere_subset_closedBall.trans hB_out_D'))
  have hm_sph_pos : 0 < V y_sph := by
    refine hV_pos.2 y_sph (hB_out_D' (Metric.sphere_subset_closedBall hy_sph_mem)) ?_
    intro hy0
    rw [Metric.mem_sphere, hy0, dist_self] at hy_sph_mem
    linarith
  let d := V y_sph / 2
  have hd_pos : 0 < d := half_pos hm_sph_pos
  let L_d : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ B_out | V y ≤ d}
  have hLd_Bout : L_d ⊆ B_out := fun _ hy ↦ hy.1
  have hLd_D' : L_d ⊆ D' := hLd_Bout.trans hB_out_D'
  have h0_Ld : (0 : EuclideanSpace ℝ (Fin n)) ∈ L_d := by
    refine ⟨Metric.mem_closedBall_self hr_int.le, ?_⟩
    rw [hV_pos.1]
    exact hd_pos.le
  have hLd_compact : IsCompact L_d := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r_int).of_isClosed_subset ?_
      hLd_Bout
    have hV_Bout_cont : ContinuousOn V B_out := hV_cont.mono hB_out_D'
    exact hV_Bout_cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic
  have hLd_strict : ∀ y ∈ L_d, ‖y‖ < r_int := by
    intro y hy
    have hle : ‖y‖ ≤ r_int := by simpa [B_out] using hy.1
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hsph : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r_int := by simpa using heq
    have hmin : V y_sph ≤ V y := hy_sph_min hsph
    have hV_le_d : V y ≤ d := hy.2
    dsimp only [d] at hV_le_d
    linarith
  obtain ⟨y_max, hy_max_mem, hy_max_isMax⟩ :=
    hLd_compact.exists_isMaxOn ⟨0, h0_Ld⟩ continuous_norm.continuousOn
  let r_max := ‖y_max‖
  have hr_max_lt : r_max < r_int := hLd_strict y_max hy_max_mem
  let r_mid := (r_max + r_int) / 2
  have hr_max_lt_mid : r_max < r_mid := by dsimp [r_mid]; linarith
  have hr_mid_lt_int : r_mid < r_int := by dsimp [r_mid]; linarith
  have hr_mid_pos : 0 < r_mid := lt_of_le_of_lt (norm_nonneg y_max) hr_max_lt_mid
  have hV_cont_0 : ContinuousAt V 0 :=
    (hV_cont 0 (hB_out_D' (Metric.mem_closedBall_self hr_int.le))).continuousAt
      (mem_interior_iff_mem_nhds.mp h0_int)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_V⟩ :=
    Metric.nhds_basis_ball.eventually_iff.mp (Metric.tendsto_nhds.mp hV_cont_0 d hd_pos)
  let δ := min δ₀ r_int
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hr_int
  have hball_Ld : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ L_d := by
    intro y hy
    have hy1 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ₀ :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _))
    have hy2 : dist y 0 < r_int := (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
    have hVy : V y ≤ d := by
      have hdist := hδ₀_V hy1
      rw [Real.dist_eq, hV_pos.1, sub_zero] at hdist
      exact (le_abs_self _).trans hdist.le
    exact ⟨Metric.mem_closedBall.mpr hy2.le, hVy⟩
  obtain ⟨_, hDg0_max⟩ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r_int).image_of_continuousOn
      ((hg0.of_le one_le_two).continuousOn_fderiv_of_isOpen hD le_rfl |>.mono
        hB_out_D).norm).bddAbove
  let L0 := max 0 (sSup ((fun y ↦ ‖fderiv ℝ g0 y‖) '' B_out))
  have hL0_nonneg : 0 ≤ L0 := le_max_left _ _
  have hDg0_bound : ∀ y ∈ B_out, ‖fderiv ℝ g0 y‖ ≤ L0 := fun y hy ↦
    (le_csSup ⟨_, hDg0_max⟩ ⟨y, hy, rfl⟩).trans (le_max_right _ _)
  have hDgI_ex : ∀ I ∈ S, ∀ k : Fin m,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ B_out, ‖fderiv ℝ (gI I k) y‖ ≤ C := by
    intro I hI k
    obtain ⟨M, hM⟩ :=
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r_int).image_of_continuousOn
        (((hgI I hI k).of_le one_le_two).continuousOn_fderiv_of_isOpen hD le_rfl |>.mono
          hB_out_D).norm).bddAbove
    refine ⟨max 0 M, le_max_left _ _, fun y hy ↦ ?_⟩
    exact (hM ⟨y, hy, rfl⟩).trans (le_max_right _ _)
  choose L_Ik hL_Ik_nonneg hL_Ik_bound using hDgI_ex
  let Lg := ∑ I ∈ S.attach, ∑ k : Fin m, L_Ik I.1 I.2 k
  have hLg_nonneg : 0 ≤ Lg :=
    Finset.sum_nonneg fun I _ ↦ Finset.sum_nonneg fun k _ ↦ hL_Ik_nonneg I.1 I.2 k
  have hDgI_bound : ∀ I ∈ S, ∀ k : Fin m, ∀ y ∈ B_out, ‖fderiv ℝ (gI I k) y‖ ≤ Lg := by
    intro I hI k y hy
    refine (hL_Ik_bound I hI k y hy).trans ?_
    have hk_le : L_Ik I hI k ≤ ∑ k' : Fin m, L_Ik I hI k' :=
      Finset.single_le_sum (fun k' _ ↦ hL_Ik_nonneg I hI k') (Finset.mem_univ k)
    exact hk_le.trans (Finset.single_le_sum
      (fun I' _ ↦ Finset.sum_nonneg fun k' _ ↦ hL_Ik_nonneg I'.1 I'.2 k')
      (Finset.mem_attach S ⟨I, hI⟩))
  let K_exp := L0 + |γ| * Lg * oscInputBoundConst S κ
  have hK_exp_nonneg : 0 ≤ K_exp :=
    add_nonneg hL0_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hLg_nonneg)
      (oscInputBoundConst_nonneg S κ))
  let ratio := r_int / r_mid
  have hratio_gt_one : 1 < ratio := (one_lt_div hr_mid_pos).mpr hr_mid_lt_int
  let ε₁ := min 1 ((Real.log ratio / (K_exp + 1)) ^ 2)
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one
    (sq_pos_of_pos (div_pos (Real.log_pos hratio_gt_one) (by linarith)))
  have hexp_le_ratio : ∀ ε ∈ Ioc 0 ε₁,
      Real.exp (L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε) ≤ ratio := by
    intro ε hε
    have hε_le1 : ε ≤ 1 := hε.2.trans (min_le_left _ _)
    have hsqrt_le1 : Real.sqrt ε ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hε_le1
    have hε_le_sqrt : ε ≤ Real.sqrt ε := by
      calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε.1.le).symm
        _ ≤ 1 * Real.sqrt ε := mul_le_mul_of_nonneg_right hsqrt_le1 (Real.sqrt_nonneg _)
        _ = Real.sqrt ε := one_mul _
    have hε_bound : L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε ≤ Real.log ratio := by
      have hε_sq : ε ≤ (Real.log ratio / (K_exp + 1)) ^ 2 := hε.2.trans (min_le_right _ _)
      have hratio_nonneg : 0 ≤ Real.log ratio / (K_exp + 1) :=
        div_nonneg (Real.log_nonneg hratio_gt_one.le) (by linarith)
      have hsqrt_log : Real.sqrt ε ≤ Real.log ratio / (K_exp + 1) := by
        calc Real.sqrt ε ≤ Real.sqrt ((Real.log ratio / (K_exp + 1)) ^ 2) := Real.sqrt_le_sqrt hε_sq
          _ = Real.log ratio / (K_exp + 1) := Real.sqrt_sq hratio_nonneg
      have hmul : Real.sqrt ε * (K_exp + 1) ≤ Real.log ratio :=
        (le_div_iff₀ (by linarith)).mp hsqrt_log
      dsimp only [K_exp] at hmul ⊢
      have hL0_le : L0 * ε ≤ L0 * Real.sqrt ε := mul_le_mul_of_nonneg_left hε_le_sqrt hL0_nonneg
      nlinarith [hL0_le, Real.sqrt_nonneg ε]
    calc Real.exp (L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε)
        ≤ Real.exp (Real.log ratio) := Real.exp_le_exp.mpr hε_bound
      _ = ratio := Real.exp_log (lt_trans zero_lt_one hratio_gt_one)
  let ε₂ := min ε₁ (min ε_bar (1 / (2 * c_r) ^ 2))
  have hε₂_pos : 0 < ε₂ :=
    lt_min hε₁_pos (lt_min hε_bar (div_pos zero_lt_one (sq_pos_of_pos (by linarith))))
  refine ⟨δ, hδ_pos, hball_Ld.trans hLd_D', ε₂, hε₂_pos, fun ε hε x hx0 hsol ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le1 : ε ≤ ε₁ := hε.2.le.trans (min_le_left _ _)
  have hε_le_bar : ε ≤ ε_bar := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsqrt_cr : Real.sqrt ε * c_r ≤ 1 / 2 := by
    have hε_cr : ε ≤ 1 / (2 * c_r) ^ 2 :=
      hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : Real.sqrt ε ≤ 1 / (2 * c_r) := by
      calc Real.sqrt ε ≤ Real.sqrt (1 / (2 * c_r) ^ 2) := Real.sqrt_le_sqrt hε_cr
        _ = 1 / (2 * c_r) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by linarith)]
    calc Real.sqrt ε * c_r ≤ (1 / (2 * c_r)) * c_r := mul_le_mul_of_nonneg_right hsq hc_r.le
      _ = 1 / 2 := by field_simp [hc_r.ne']
  have hone_step : ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
      y 0 ∈ L_d →
      IsClassicalSolutionOn (closedLoopField S κ g0 gI γ ε) D (Icc 0 ε) y →
      (∀ t ∈ Icc 0 ε, y t ∈ B_out ∧ ‖y t‖ ≤ ratio * ‖y 0‖) ∧
        y ε ∈ L_d ∧
        V (y ε) ≤ V (y 0) + (ε / 2) * lyapunovMainPart S g0 gI V γ (y 0) := by
    intro y hy0 hysol
    have hy0_lt_mid : ‖y 0‖ < r_mid := (hy_max_isMax hy0).trans_lt hr_max_lt_mid
    have hy_cont : ContinuousOn y (Icc 0 ε) := fun t ht ↦
      (hysol t ht).2.continuousAt.continuousWithinAt
    have hy_in_Bout : ∀ t ∈ Icc 0 ε, y t ∈ B_out := by
      by_contra hnot
      push Not at hnot
      obtain ⟨t₁, ht₁, ht₁_out⟩ := hnot
      have hr_lt : r_int < ‖y t₁‖ := by simpa [B_out] using ht₁_out
      let T_bad := {t ∈ Icc 0 ε | r_int ≤ ‖y t‖}
      have hT_ne : T_bad.Nonempty := ⟨t₁, ht₁, hr_lt.le⟩
      have hT_bdd : BddBelow T_bad := ⟨0, fun _ ht ↦ ht.1.1⟩
      let t_star := sInf T_bad
      have ht_star_mem : t_star ∈ T_bad := by
        have hclosed : IsClosed T_bad :=
          hy_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        exact hclosed.csInf_mem hT_ne hT_bdd
      have ht_star_pos : 0 < t_star := by
        refine lt_of_le_of_ne ht_star_mem.1.1 fun h0 ↦ ?_
        have h0_bad : r_int ≤ ‖y 0‖ := h0 ▸ ht_star_mem.2
        linarith
      have hbefore : ∀ t ∈ Icc 0 t_star, y t ∈ B_out := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · by_contra hnot_star
          have hgt : r_int < ‖y t_star‖ := by simpa [B_out] using hnot_star
          obtain ⟨δt, hδt_pos, hδt_ball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
            (Metric.tendsto_nhds.mp (hy_cont.norm t_star ht_star_mem.1)
              (‖y t_star‖ - r_int) (sub_pos.mpr hgt))
          let t' := max 0 (t_star - δt / 2)
          have ht'_lt : t' < t_star := max_lt ht_star_pos (by linarith)
          have ht'_mem : t' ∈ Icc 0 ε :=
            ⟨le_max_left _ _, (max_le ht_star_mem.1.1 (by linarith)).trans ht_star_mem.1.2⟩
          have ht'_dist : dist t' t_star < δt := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
            have : t_star - δt / 2 ≤ t' := le_max_right _ _
            linarith
          have ht'_ge : r_int ≤ ‖y t'‖ := by
            have hdist := hδt_ball ⟨ht'_dist, ht'_mem⟩
            rw [Real.dist_eq] at hdist
            linarith [(neg_le_abs (‖y t'‖ - ‖y t_star‖))]
          exact not_lt_of_ge (csInf_le hT_bdd ⟨ht'_mem, ht'_ge⟩) ht'_lt
        · by_contra hnot_t
          have hge : r_int ≤ ‖y t‖ := le_of_lt (by simpa [B_out] using hnot_t)
          have ht_mem : t ∈ Icc 0 ε := ⟨ht.1, ht.2.trans ht_star_mem.1.2⟩
          exact not_lt_of_ge (csInf_le hT_bdd ⟨ht_mem, hge⟩) hlt
      have hap := apriori_trajectory_bound hD hS_ne
        (hg0.of_le one_le_two) (fun I hI k ↦ (hgI I hI k).of_le one_le_two)
        hg0_zero hgI_zero hr_int hL0_nonneg hLg_nonneg hε_pos ht_star_mem.1.1 ht_star_mem.1.2
        hB_out_D hDg0_bound hDgI_bound hbefore
        (fun t ht ↦ (hysol t ⟨ht.1, ht.2.trans ht_star_mem.1.2⟩).2) t_star
        ⟨ht_star_mem.1.1, le_rfl⟩
      have hlt_rint : ‖y t_star‖ < r_int := by
        calc ‖y t_star‖
            ≤ ‖y 0‖ * Real.exp (L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε) := hap
          _ ≤ ‖y 0‖ * ratio := mul_le_mul_of_nonneg_left (hexp_le_ratio ε ⟨hε_pos, hε_le1⟩)
              (norm_nonneg _)
          _ < r_mid * ratio := mul_lt_mul_of_pos_right hy0_lt_mid
              (lt_trans zero_lt_one hratio_gt_one)
          _ = r_int := mul_div_cancel₀ r_int hr_mid_pos.ne'
      linarith [ht_star_mem.2]
    have hnorm_ratio : ∀ t ∈ Icc 0 ε, ‖y t‖ ≤ ratio * ‖y 0‖ := by
      intro t ht
      have hap := apriori_trajectory_bound hD hS_ne
        (hg0.of_le one_le_two) (fun I hI k ↦ (hgI I hI k).of_le one_le_two)
        hg0_zero hgI_zero hr_int hL0_nonneg hLg_nonneg hε_pos hε_pos.le le_rfl
        hB_out_D hDg0_bound hDgI_bound hy_in_Bout (fun s hs ↦ (hysol s hs).2) t ht
      calc ‖y t‖
          ≤ ‖y 0‖ * Real.exp (L0 * ε + |γ| * Lg * oscInputBoundConst S κ * Real.sqrt ε) := hap
        _ ≤ ‖y 0‖ * ratio := mul_le_mul_of_nonneg_left (hexp_le_ratio ε ⟨hε_pos, hε_le1⟩)
            (norm_nonneg _)
        _ = ratio * ‖y 0‖ := mul_comm _ _
    have hysol_D' : IsClassicalSolutionOn (closedLoopField S κ g0 gI γ ε) D' (Icc 0 ε) y :=
      fun t ht ↦ ⟨hB_out_D' (hy_in_Bout t ht), (hysol t ht).2⟩
    have hr_bound := hrem (y 0) (hLd_D' hy0) ε ⟨hε_pos, hε_le_bar⟩ y rfl hysol_D'
    set W0 := lyapunovMainPart S g0 gI V γ (y 0)
    have hW0_nonpos : W0 ≤ 0 := by
      by_cases hy00 : y 0 = 0
      · simp [W0, hy00, hW_neg.1]
      · exact le_of_lt (hW_neg.2 (y 0) (hLd_D' hy0) hy00)
    have hV_decr : V (y ε) ≤ V (y 0) + (ε / 2) * W0 := by
      have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
      have hr_le : ((V (y ε) - V (y 0)) / ε - W0) / Real.sqrt ε ≤ -c_r * W0 :=
        (le_abs_self _).trans hr_bound
      have h1 : (V (y ε) - V (y 0)) / ε - W0 ≤ Real.sqrt ε * (-c_r * W0) := by
        rw [div_le_iff₀ hsqrt_pos] at hr_le
        linarith
      have h2 : V (y ε) - V (y 0) ≤ ε * (W0 * (1 - Real.sqrt ε * c_r)) := by
        have h1' : (V (y ε) - V (y 0)) / ε ≤ W0 * (1 - Real.sqrt ε * c_r) := by linarith
        rwa [div_le_iff₀ hε_pos, mul_comm] at h1'
      have h3 : W0 * (1 - Real.sqrt ε * c_r) ≤ W0 * (1 / 2) :=
        mul_le_mul_of_nonpos_left (by linarith) hW0_nonpos
      nlinarith
    have hV_ye_le_d : V (y ε) ≤ d := by nlinarith [hy0.2]
    exact ⟨fun t ht ↦ ⟨hy_in_Bout t ht, hnorm_ratio t ht⟩,
      ⟨hy_in_Bout ε ⟨hε_pos.le, le_rfl⟩, hV_ye_le_d⟩, hV_decr⟩
  have hshift : ∀ j : ℕ, IsClassicalSolutionOn (closedLoopField S κ g0 gI γ ε) D (Icc 0 ε)
      (fun s ↦ x (s + (j : ℝ) * ε)) := by
    intro j s hs
    have hsj : s + (j : ℝ) * ε ∈ Ici 0 :=
      add_nonneg hs.1 (mul_nonneg (Nat.cast_nonneg j) hε_pos.le)
    refine ⟨(hsol _ hsj).1, ?_⟩
    have hd : HasDerivAt (fun t : ℝ ↦ t + (j : ℝ) * ε) 1 s := (hasDerivAt_id s).add_const _
    have hcomp := (hsol _ hsj).2.scomp s hd
    rw [one_smul, closedLoopField_add_nat_mul S κ g0 gI γ hε_pos.ne'] at hcomp
    exact hcomp
  have hiter : ∀ j : ℕ,
      x ((j : ℝ) * ε) ∈ L_d ∧
        (∀ s ∈ Icc 0 ε, ‖x (s + (j : ℝ) * ε)‖ ≤ ratio * ‖x ((j : ℝ) * ε)‖) ∧
        V (x (((j + 1 : ℕ) : ℝ) * ε)) ≤
          V (x ((j : ℝ) * ε)) + (ε / 2) * lyapunovMainPart S g0 gI V γ (x ((j : ℝ) * ε)) := by
    intro j
    induction j with
    | zero =>
      have hx0_Ld : (fun s ↦ x (s + (0 : ℕ) * ε)) 0 ∈ L_d := by simpa using hball_Ld hx0
      obtain ⟨hbnd, hnext, hdecr⟩ := hone_step (fun s ↦ x (s + (0 : ℕ) * ε)) hx0_Ld (hshift 0)
      refine ⟨by simpa using hx0_Ld, fun s hs ↦ by simpa using (hbnd s hs).2, ?_⟩
      simpa using hdecr
    | succ j ih =>
      obtain ⟨hj_Ld, _, hj_decr⟩ := ih
      have hj1_Ld : (fun s ↦ x (s + ((j + 1 : ℕ) : ℝ) * ε)) 0 ∈ L_d := by
        have hW_nonpos : lyapunovMainPart S g0 gI V γ (x ((j : ℝ) * ε)) ≤ 0 := by
          by_cases h0 : x ((j : ℝ) * ε) = 0
          · simp [h0, hW_neg.1]
          · exact le_of_lt (hW_neg.2 _ (hLd_D' hj_Ld) h0)
        have hV_le : V (x (((j + 1 : ℕ) : ℝ) * ε)) ≤ d := by nlinarith [hj_Ld.2]
        have hj1_Bout : x (((j + 1 : ℕ) : ℝ) * ε) ∈ B_out := by
          have heq : ((j + 1 : ℕ) : ℝ) * ε = ε + (j : ℝ) * ε := by push_cast; ring
          rw [heq]
          exact ((hone_step (fun s ↦ x (s + (j : ℝ) * ε))
            (by simpa using hj_Ld) (hshift j)).1 ε ⟨hε_pos.le, le_rfl⟩).1
        simp only [zero_add]
        exact ⟨hj1_Bout, hV_le⟩
      obtain ⟨hbnd, _, hdecr⟩ :=
        hone_step (fun s ↦ x (s + ((j + 1 : ℕ) : ℝ) * ε)) hj1_Ld (hshift (j + 1))
      have heq2 : ε + ((j + 1 : ℕ) : ℝ) * ε = ((j + 1 + 1 : ℕ) : ℝ) * ε := by
        push_cast
        ring
      refine ⟨by simpa using hj1_Ld, fun s hs ↦ by simpa using (hbnd s hs).2, ?_⟩
      simpa only [zero_add, heq2] using hdecr
  let vseq : ℕ → ℝ := fun j ↦ V (x ((j : ℝ) * ε))
  have hvseq_nonneg : ∀ j, 0 ≤ vseq j := by
    intro j
    by_cases h0 : x ((j : ℝ) * ε) = 0
    · simp [vseq, h0, hV_pos.1]
    · exact le_of_lt (hV_pos.2 _ (hLd_D' (hiter j).1) h0)
  have hvseq_anti : Antitone vseq := by
    refine antitone_nat_of_succ_le fun j ↦ ?_
    have hW_nonpos : lyapunovMainPart S g0 gI V γ (x ((j : ℝ) * ε)) ≤ 0 := by
      by_cases h0 : x ((j : ℝ) * ε) = 0
      · simp [h0, hW_neg.1]
      · exact le_of_lt (hW_neg.2 _ (hLd_D' (hiter j).1) h0)
    have hdecr := (hiter j).2.2
    dsimp only [vseq]
    nlinarith
  have hvseq_bdd : BddBelow (range vseq) := ⟨0, by rintro _ ⟨j, rfl⟩; exact hvseq_nonneg j⟩
  have hvseq_tendsto : Tendsto vseq atTop (𝓝 (⨅ j, vseq j)) :=
    tendsto_atTop_ciInf hvseq_anti hvseq_bdd
  have hvdiff_tendsto : Tendsto (fun j ↦ vseq (j + 1) - vseq j) atTop (𝓝 0) := by
    simpa using (hvseq_tendsto.comp (tendsto_add_atTop_nat 1)).sub hvseq_tendsto
  have hW_tendsto :
      Tendsto (fun j : ℕ ↦ lyapunovMainPart S g0 gI V γ (x ((j : ℝ) * ε))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ (2 / ε) * (vseq (j + 1) - vseq j)) atTop (𝓝 0) := by
      simpa using hvdiff_tendsto.const_mul (2 / ε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds ?_ ?_
    · intro j
      have hdecr := (hiter j).2.2
      dsimp only [vseq]
      have : vseq (j + 1) - vseq j ≤ (ε / 2) * lyapunovMainPart S g0 gI V γ (x ((j : ℝ) * ε)) := by
        dsimp only [vseq]; linarith
      have hmul : (2 / ε) * (vseq (j + 1) - vseq j) ≤
          (2 / ε) * ((ε / 2) * lyapunovMainPart S g0 gI V γ (x ((j : ℝ) * ε))) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      have hcancel : (2 / ε) * ((ε / 2) * lyapunovMainPart S g0 gI V γ (x ((j : ℝ) * ε))) =
          lyapunovMainPart S g0 gI V γ (x ((j : ℝ) * ε)) := by
        field_simp [hε_pos.ne']
      linarith
    · intro j
      by_cases h0 : x ((j : ℝ) * ε) = 0
      · simp [h0, hW_neg.1]
      · exact le_of_lt (hW_neg.2 _ (hLd_D' (hiter j).1) h0)
  have hx_seq_tendsto : Tendsto (fun j : ℕ ↦ ‖x ((j : ℝ) * ε)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let K_η := L_d \ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η
    by_cases hK_ne : K_η.Nonempty
    · have hK_compact : IsCompact K_η := hLd_compact.diff Metric.isOpen_ball
      obtain ⟨y_w, hy_w_mem, hy_w_max⟩ :=
        hK_compact.exists_isMaxOn hK_ne (hW_cont.mono (sdiff_subset.trans hLd_D'))
      have hw_neg : lyapunovMainPart S g0 gI V γ y_w < 0 := by
        refine hW_neg.2 y_w (hLd_D' hy_w_mem.1) fun hy0 ↦ hy_w_mem.2 ?_
        rw [hy0]
        exact Metric.mem_ball_self hη
      have hev := Metric.tendsto_nhds.mp hW_tendsto
        (-lyapunovMainPart S g0 gI V γ y_w) (neg_pos.mpr hw_neg)
      refine hev.mono fun j hj ↦ ?_
      rw [Real.dist_eq, sub_zero] at hj ⊢
      rw [abs_of_nonneg (norm_nonneg _)]
      by_contra hge
      push Not at hge
      have hj_K : x ((j : ℝ) * ε) ∈ K_η := ⟨(hiter j).1, by simpa [Metric.mem_ball] using hge⟩
      have hle_yw : lyapunovMainPart S g0 gI V γ (x ((j : ℝ) * ε)) ≤
          lyapunovMainPart S g0 gI V γ y_w := hy_w_max hj_K
      have habs_ge : -lyapunovMainPart S g0 gI V γ y_w ≤
          |lyapunovMainPart S g0 gI V γ (x ((j : ℝ) * ε))| :=
        le_trans (neg_le_neg hle_yw) (neg_le_abs _)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
      refine Eventually.of_forall fun j ↦ ?_
      have hj_ball : x ((j : ℝ) * ε) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η := by
        by_contra hnot
        have : x ((j : ℝ) * ε) ∈ K_η := ⟨(hiter j).1, hnot⟩
        rw [hK_ne] at this
        exact this
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      simpa [Metric.mem_ball] using hj_ball
  rw [Metric.tendsto_nhds]
  intro η hη
  have hη_ratio : 0 < η / ratio := div_pos hη (lt_trans zero_lt_one hratio_gt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx_seq_tendsto (η / ratio) hη_ratio)
  refine eventually_atTop.mpr ⟨(N : ℝ) * ε, fun t ht ↦ ?_⟩
  have ht_nonneg : 0 ≤ t := le_trans (mul_nonneg (Nat.cast_nonneg N) hε_pos.le) ht
  let j := ⌊t / ε⌋₊
  have hj_ge_N : N ≤ j := by
    rw [Nat.le_floor_iff (div_nonneg ht_nonneg hε_pos.le)]
    exact (le_div_iff₀ hε_pos).mpr ht
  have hj_le : (j : ℝ) * ε ≤ t := by
    have h1 : (j : ℝ) ≤ t / ε := Nat.floor_le (div_nonneg ht_nonneg hε_pos.le)
    exact (le_div_iff₀ hε_pos).mp h1
  have hj_lt : t < ((j : ℝ) + 1) * ε := by
    have h1 : t / ε < (j : ℝ) + 1 := Nat.lt_floor_add_one (t / ε)
    exact (div_lt_iff₀ hε_pos).mp h1
  let s := t - (j : ℝ) * ε
  have hs_mem : s ∈ Icc 0 ε := ⟨by linarith, by linarith⟩
  have hxt_eq : x t = x (s + (j : ℝ) * ε) := by
    congr 1
    dsimp only [s]
    ring
  have hnorm_j := hN j hj_ge_N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hnorm_j
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hxt_eq]
  calc ‖x (s + (j : ℝ) * ε)‖
      ≤ ratio * ‖x ((j : ℝ) * ε)‖ := (hiter j).2.1 s hs_mem
    _ < ratio * (η / ratio) :=
        mul_lt_mul_of_pos_left hnorm_j (lt_trans zero_lt_one hratio_gt_one)
    _ = η := mul_div_cancel₀ η (lt_trans zero_lt_one hratio_gt_one).ne'

/-! ### 3. Lemma 2: Sufficient Ratio Condition for Negative Definiteness of `W(x)` -/

/-- **Lemma 2.** Let `V : D → ℝ` be differentiable at `0 ∈ D` with `DV(0) = 0`. Suppose:
* (a) `α(x) := L_{g_0} V(x) ≤ 0` for all `x ∈ D`;
* (b) `β(x) := ∑_{I ∈ S} L_{[g_{I.1}^I, g_{I.2}^I]} V(x) < 0` for all `x ∈ D \ {0}` with `α(x) = 0`;
* (c) `sup_{x ∈ D \ M_0} (-β(x) / α(x)) < ∞` (i.e., bounded above on `{x ∈ D | α(x) ≠ 0}`).

Then there exists `γ > 0` such that `W(x) = α(x) + γ² β(x)` from `(2.10)` is negative definite on
`D`. -/
theorem negDef_lyapunovMainPart_of_ratio_bdd {m n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {S : Finset (Fin m × Fin m)}
    {g0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {gI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hDV0 : fderiv ℝ V 0 = 0)
    (ha : ∀ x ∈ D, lieDeriv g0 V x ≤ 0)
    (hb : ∀ x ∈ D, x ≠ 0 → lieDeriv g0 V x = 0 →
      (∑ I ∈ S, lieDeriv (VectorField.lieBracket ℝ (gI I I.1) (gI I I.2)) V x) < 0)
    (hc : ∃ C : ℝ, ∀ x ∈ D, lieDeriv g0 V x ≠ 0 →
      -(∑ I ∈ S, lieDeriv (VectorField.lieBracket ℝ (gI I I.1) (gI I I.2)) V x) /
        lieDeriv g0 V x ≤ C) :
    ∃ γ > 0, IsNegativeDefiniteOn (lyapunovMainPart S g0 gI V γ) D := by
  obtain ⟨C, hC⟩ := hc
  let C₀ := max C 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let γ := 1 / Real.sqrt (2 * C₀)
  have hγ_pos : 0 < γ := div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith))
  have hγ_sq : γ ^ 2 = 1 / (2 * C₀) := by
    dsimp only [γ]
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
  refine ⟨γ, hγ_pos, ?_, ?_⟩
  · simp [lyapunovMainPart_def, lieDeriv_def, hDV0]
  · intro x hx hx0
    set α := lieDeriv g0 V x
    set β := ∑ I ∈ S, lieDeriv (VectorField.lieBracket ℝ (gI I I.1) (gI I I.2)) V x
    change α + γ ^ 2 * β < 0
    by_cases hα0 : α = 0
    · rw [hα0, zero_add]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hγ_pos) (hb x hx hx0 hα0)
    · have hα_neg : α < 0 := lt_of_le_of_ne (ha x hx) hα0
      have hratio : -β / α ≤ C₀ := (hC x hx hα0).trans (le_max_left C 1)
      have hβ_le : β ≤ -C₀ * α := by
        have hpos : 0 < -α := neg_pos.mpr hα_neg
        have h1 : β / (-α) ≤ C₀ := by
          have : -β / α = β / (-α) := by ring
          rwa [this] at hratio
        rw [div_le_iff₀ hpos] at h1
        linarith
      have hγC : γ ^ 2 * C₀ = 1 / 2 := by
        rw [hγ_sq]
        field_simp [hC₀_pos.ne']
      calc α + γ ^ 2 * β
          ≤ α + γ ^ 2 * (-C₀ * α) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hβ_le (sq_nonneg γ)) α
        _ = (1 - γ ^ 2 * C₀) * α := by ring
        _ = (1 / 2) * α := by rw [hγC]; ring
        _ < 0 := mul_neg_of_pos_of_neg (by norm_num) hα_neg

/-! ### 4. Theorem 2: Inverse-Matrix Feedback Control `(2.13)`–`(2.15)` -/

/-- The correction vector field `Φ(x, γ)` in `(2.13)` (with the exact `1/2` factor arising from
differentiating `v_i^I(x) = √|ṽ^I(x)|` and `v_j^I(x) = √|ṽ^I(x)| sign(ṽ^I(x))`). -/
def inverseFeedbackCorrection {m n : ℕ} (S : Finset (Fin m × Fin m))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (vTilde : Fin m × Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ I ∈ S,
    (((γ ^ 2 - 1) * vTilde I x) • VectorField.lieBracket ℝ (f I.1) (f I.2) x +
      ((1 / 2) * γ ^ 2 * Real.sign (vTilde I x) *
        fderiv ℝ (fun y ↦ |vTilde I y|) x (f I.1 x)) • f I.2 x -
      ((1 / 2) * γ ^ 2 * Real.sign (vTilde I x) *
        fderiv ℝ (fun y ↦ |vTilde I y|) x (f I.2 x)) • f I.1 x)

lemma inverseFeedbackCorrection_def {m n : ℕ} (S : Finset (Fin m × Fin m))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (vTilde : Fin m × Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    inverseFeedbackCorrection S f vTilde γ x =
      ∑ I ∈ S,
        (((γ ^ 2 - 1) * vTilde I x) • VectorField.lieBracket ℝ (f I.1) (f I.2) x +
          ((1 / 2) * γ ^ 2 * Real.sign (vTilde I x) *
            fderiv ℝ (fun y ↦ |vTilde I y|) x (f I.1 x)) • f I.2 x -
          ((1 / 2) * γ ^ 2 * Real.sign (vTilde I x) *
            fderiv ℝ (fun y ↦ |vTilde I y|) x (f I.2 x)) • f I.1 x) := rfl

/-- Derivative identity for `u ↦ √|u|`: at any `u ≠ 0`,
`HasDerivAt (fun t ↦ √|t|) (sign u / (2 √|u|)) u`. -/
private lemma hasDerivAt_sqrt_abs {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt |t|) (Real.sign u / (2 * Real.sqrt |u|)) u := by
  have habs_pos : 0 < |u| := abs_pos.mpr hu
  have h1 : HasDerivAt (fun t : ℝ ↦ |t|) (Real.sign u) u := by
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · rw [Real.sign_of_neg hlt]
      refine ((hasDerivAt_id u).neg).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact abs_of_neg ht
    · exact absurd rfl hu
    · rw [Real.sign_of_pos hgt]
      refine (hasDerivAt_id u).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact abs_of_pos ht
  have h2 := (Real.hasDerivAt_sqrt habs_pos.ne').comp u h1
  convert h2 using 1 <;> [rfl; ring]

/-- Algebraic and differential identity `(2.14)` for the inverse-matrix feedback law `(2.12)`:
when `F(x) ṽ(x) = -∇V(x)`, the principal Lyapunov drift satisfies
`W(x) = -‖∇V(x)‖² + DV(x)(Φ(x, γ))`. -/
theorem inverseControlBracket_identity {m n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {S : Finset (Fin m × Fin m)}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ k : Fin m, ContDiffOn ℝ 1 (f k) D)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 1 V D)
    {v0 : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {vTilde : Fin m × Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {vI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hvI_diff : ∀ I ∈ S, ∀ k : Fin m, ContDiffOn ℝ 1 (vI I k) D)
    (hvI_def : ∀ I ∈ S, ∀ x ∈ D,
      vI I I.1 x = Real.sqrt |vTilde I x| ∧
      vI I I.2 x = Real.sqrt |vTilde I x| * Real.sign (vTilde I x))
    (hF_inv : ∀ x ∈ D,
      ∑ k : Fin m, v0 k x • f k x +
        ∑ I ∈ S, vTilde I x • VectorField.lieBracket ℝ (f I.1) (f I.2) x =
      -gradient V x)
    (γ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    lyapunovMainPart S (closedLoopDrift f v0) (closedLoopOscField f vI) V γ x =
      -‖gradient V x‖ ^ 2 + fderiv ℝ V x (inverseFeedbackCorrection S f vTilde γ x) := by
  have hD_nhds : D ∈ 𝓝 x := hD.mem_nhds hx
  have habs_sign : ∀ u : ℝ, |u| * Real.sign u = u := by
    intro u
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; ring
    · simp
    · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; ring
  have hvTilde_eq : ∀ I ∈ S, ∀ y ∈ D, vTilde I y = vI I I.1 y * vI I I.2 y := by
    intro I hI y hy
    obtain ⟨h1, h2⟩ := hvI_def I hI y hy
    rw [h1, h2]
    calc vTilde I y
        = |vTilde I y| * Real.sign (vTilde I y) := (habs_sign (vTilde I y)).symm
      _ = (Real.sqrt |vTilde I y| * Real.sqrt |vTilde I y|) * Real.sign (vTilde I y) := by
          rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ = Real.sqrt |vTilde I y| * (Real.sqrt |vTilde I y| * Real.sign (vTilde I y)) := by ring
  have hpair : ∀ I ∈ S,
      γ ^ 2 • VectorField.lieBracket ℝ
          (closedLoopOscField f vI I I.1) (closedLoopOscField f vI I I.2) x =
        vTilde I x • VectorField.lieBracket ℝ (f I.1) (f I.2) x +
        (((γ ^ 2 - 1) * vTilde I x) • VectorField.lieBracket ℝ (f I.1) (f I.2) x +
          ((1 / 2) * γ ^ 2 * Real.sign (vTilde I x) *
            fderiv ℝ (fun y ↦ |vTilde I y|) x (f I.1 x)) • f I.2 x -
          ((1 / 2) * γ ^ 2 * Real.sign (vTilde I x) *
            fderiv ℝ (fun y ↦ |vTilde I y|) x (f I.2 x)) • f I.1 x) := by
    intro I hI
    have hv1_diff : DifferentiableAt ℝ (vI I I.1) x :=
      ((hvI_diff I hI I.1).differentiableOn one_ne_zero x hx).differentiableAt hD_nhds
    have hv2_diff : DifferentiableAt ℝ (vI I I.2) x :=
      ((hvI_diff I hI I.2).differentiableOn one_ne_zero x hx).differentiableAt hD_nhds
    have hf1_diff : DifferentiableAt ℝ (f I.1) x :=
      ((hf I.1).differentiableOn one_ne_zero x hx).differentiableAt hD_nhds
    have hf2_diff : DifferentiableAt ℝ (f I.2) x :=
      ((hf I.2).differentiableOn one_ne_zero x hx).differentiableAt hD_nhds
    have hbr := lieBracket_smul_vecField hv1_diff hv2_diff hf1_diff hf2_diff
    change γ ^ 2 • VectorField.lieBracket ℝ (fun y ↦ vI I I.1 y • f I.1 y)
      (fun y ↦ vI I I.2 y • f I.2 y) x = _
    rw [hbr]
    by_cases hv0_eq : vTilde I x = 0
    · obtain ⟨h1, h2⟩ := hvI_def I hI x hx
      have hv1_0 : vI I I.1 x = 0 := by simp [h1, hv0_eq]
      have hv2_0 : vI I I.2 x = 0 := by simp [h2, hv0_eq]
      simp [hv0_eq, hv1_0, hv2_0]
    · have hvT_diff : DifferentiableAt ℝ (vTilde I) x := by
        refine (hv1_diff.mul hv2_diff).congr_of_eventuallyEq ?_
        filter_upwards [hD_nhds] with y hy
        exact hvTilde_eq I hI y hy
      have hsign_sq : Real.sign (vTilde I x) ^ 2 = 1 := by
        rcases lt_trichotomy (vTilde I x) 0 with hlt | heq0 | hgt
        · rw [Real.sign_of_neg hlt]; norm_num
        · exact absurd heq0 hv0_eq
        · rw [Real.sign_of_pos hgt]; norm_num
      have habs_deriv : fderiv ℝ (fun y ↦ |vTilde I y|) x =
          Real.sign (vTilde I x) • fderiv ℝ (vTilde I) x := by
        have habs_at : HasDerivAt (fun t : ℝ ↦ |t|) (Real.sign (vTilde I x)) (vTilde I x) := by
          rcases lt_trichotomy (vTilde I x) 0 with hlt | heq0 | hgt
          · rw [Real.sign_of_neg hlt]
            exact ((hasDerivAt_id _).neg).congr_of_eventuallyEq
              (by filter_upwards [Iio_mem_nhds hlt] with t ht; exact abs_of_neg ht)
          · exact absurd heq0 hv0_eq
          · rw [Real.sign_of_pos hgt]
            exact (hasDerivAt_id _).congr_of_eventuallyEq
              (by filter_upwards [Ioi_mem_nhds hgt] with t ht; exact abs_of_pos ht)
        have hcomp : HasFDerivAt (fun y ↦ |vTilde I y|)
            ((Real.sign (vTilde I x)) • fderiv ℝ (vTilde I) x) x := by
          convert habs_at.comp_hasFDerivAt x hvT_diff.hasFDerivAt using 1
          ext w
          simp
        exact hcomp.fderiv
      have hv1_deriv : fderiv ℝ (vI I I.1) x =
          (Real.sign (vTilde I x) / (2 * Real.sqrt |vTilde I x|)) • fderiv ℝ (vTilde I) x := by
        have hcomp : HasFDerivAt (fun y ↦ Real.sqrt |vTilde I y|)
            ((Real.sign (vTilde I x) / (2 * Real.sqrt |vTilde I x|)) •
              fderiv ℝ (vTilde I) x) x := by
          convert (hasDerivAt_sqrt_abs hv0_eq).comp_hasFDerivAt x hvT_diff.hasFDerivAt using 1
          ext w
          simp
        have heq : vI I I.1 =ᶠ[𝓝 x] fun y ↦ Real.sqrt |vTilde I y| := by
          filter_upwards [hD_nhds] with y hy
          exact (hvI_def I hI y hy).1
        rw [heq.fderiv_eq]
        exact hcomp.fderiv
      have hv2_deriv : fderiv ℝ (vI I I.2) x =
          (1 / (2 * Real.sqrt |vTilde I x|)) • fderiv ℝ (vTilde I) x := by
        have hsign_const :
            (fun y ↦ Real.sign (vTilde I y)) =ᶠ[𝓝 x] fun _ ↦ Real.sign (vTilde I x) := by
          rcases lt_trichotomy (vTilde I x) 0 with hlt | heq0 | hgt
          · filter_upwards [hvT_diff.continuousAt.eventually (Iio_mem_nhds hlt)] with y hy
            rw [Real.sign_of_neg hy, Real.sign_of_neg hlt]
          · exact absurd heq0 hv0_eq
          · filter_upwards [hvT_diff.continuousAt.eventually (Ioi_mem_nhds hgt)] with y hy
            rw [Real.sign_of_pos hy, Real.sign_of_pos hgt]
        have heq : vI I I.2 =ᶠ[𝓝 x] fun y ↦ Real.sign (vTilde I x) * vI I I.1 y := by
          filter_upwards [hD_nhds, hsign_const] with y hy hsy
          obtain ⟨h1, h2⟩ := hvI_def I hI y hy
          rw [h1, h2, hsy, mul_comm]
        rw [heq.fderiv_eq, fderiv_const_mul hv1_diff, hv1_deriv, smul_smul]
        congr 1
        calc Real.sign (vTilde I x) * (Real.sign (vTilde I x) / (2 * Real.sqrt |vTilde I x|))
            = Real.sign (vTilde I x) ^ 2 / (2 * Real.sqrt |vTilde I x|) := by ring
          _ = 1 / (2 * Real.sqrt |vTilde I x|) := by rw [hsign_sq]
      obtain ⟨h1, h2⟩ := hvI_def I hI x hx
      have hsqrt_ne : Real.sqrt |vTilde I x| ≠ 0 :=
        (Real.sqrt_pos.mpr (abs_pos.mpr hv0_eq)).ne'
      have hc0 : vI I I.1 x * vI I I.2 x = vTilde I x := (hvTilde_eq I hI x hx).symm
      have hc1 : vI I I.1 x * fderiv ℝ (vI I I.2) x (f I.1 x) =
          (1 / 2) * Real.sign (vTilde I x) * fderiv ℝ (fun y ↦ |vTilde I y|) x (f I.1 x) := by
        rw [h1, hv2_deriv, habs_deriv]
        simp only [smul_apply, smul_eq_mul]
        calc Real.sqrt |vTilde I x| *
              (1 / (2 * Real.sqrt |vTilde I x|) * fderiv ℝ (vTilde I) x (f I.1 x))
            = (1 / 2) * 1 * fderiv ℝ (vTilde I) x (f I.1 x) := by
                field_simp [hsqrt_ne]
          _ = (1 / 2) * (Real.sign (vTilde I x) ^ 2) * fderiv ℝ (vTilde I) x (f I.1 x) := by
                rw [hsign_sq]
          _ = (1 / 2) * Real.sign (vTilde I x) *
                (Real.sign (vTilde I x) * fderiv ℝ (vTilde I) x (f I.1 x)) := by ring
      have hc2 : vI I I.2 x * fderiv ℝ (vI I I.1) x (f I.2 x) =
          (1 / 2) * Real.sign (vTilde I x) * fderiv ℝ (fun y ↦ |vTilde I y|) x (f I.2 x) := by
        rw [h2, hv1_deriv, habs_deriv]
        simp only [smul_apply, smul_eq_mul]
        have hfac : Real.sqrt |vTilde I x| *
            (Real.sign (vTilde I x) / (2 * Real.sqrt |vTilde I x|)) =
            (1 / 2) * Real.sign (vTilde I x) := by
          field_simp [hsqrt_ne]
        calc Real.sqrt |vTilde I x| * Real.sign (vTilde I x) *
              (Real.sign (vTilde I x) / (2 * Real.sqrt |vTilde I x|) *
                fderiv ℝ (vTilde I) x (f I.2 x))
            = (Real.sqrt |vTilde I x| *
                (Real.sign (vTilde I x) / (2 * Real.sqrt |vTilde I x|))) *
                (Real.sign (vTilde I x) * fderiv ℝ (vTilde I) x (f I.2 x)) := by ring
          _ = (1 / 2) * Real.sign (vTilde I x) *
                (Real.sign (vTilde I x) * fderiv ℝ (vTilde I) x (f I.2 x)) := by rw [hfac]
      rw [hc0, hc1, hc2]
      simp only [smul_add, smul_sub, smul_smul]
      module
  have hvec :
      closedLoopDrift f v0 x +
        γ ^ 2 • ∑ I ∈ S, VectorField.lieBracket ℝ
          (closedLoopOscField f vI I I.1) (closedLoopOscField f vI I I.2) x =
      -gradient V x + inverseFeedbackCorrection S f vTilde γ x := by
    rw [Finset.smul_sum, Finset.sum_congr rfl fun I hI ↦ hpair I hI, Finset.sum_add_distrib,
      closedLoopDrift_def, inverseFeedbackCorrection_def]
    have hinv := hF_inv x hx
    calc (∑ k : Fin m, v0 k x • f k x) +
          ((∑ I ∈ S, vTilde I x • VectorField.lieBracket ℝ (f I.1) (f I.2) x) +
            ∑ I ∈ S,
              (((γ ^ 2 - 1) * vTilde I x) • VectorField.lieBracket ℝ (f I.1) (f I.2) x +
                ((1 / 2) * γ ^ 2 * Real.sign (vTilde I x) *
                  fderiv ℝ (fun y ↦ |vTilde I y|) x (f I.1 x)) • f I.2 x -
                ((1 / 2) * γ ^ 2 * Real.sign (vTilde I x) *
                  fderiv ℝ (fun y ↦ |vTilde I y|) x (f I.2 x)) • f I.1 x))
        = (∑ k : Fin m, v0 k x • f k x +
            ∑ I ∈ S, vTilde I x • VectorField.lieBracket ℝ (f I.1) (f I.2) x) +
          ∑ I ∈ S,
            (((γ ^ 2 - 1) * vTilde I x) • VectorField.lieBracket ℝ (f I.1) (f I.2) x +
              ((1 / 2) * γ ^ 2 * Real.sign (vTilde I x) *
                fderiv ℝ (fun y ↦ |vTilde I y|) x (f I.1 x)) • f I.2 x -
              ((1 / 2) * γ ^ 2 * Real.sign (vTilde I x) *
                fderiv ℝ (fun y ↦ |vTilde I y|) x (f I.2 x)) • f I.1 x) := by
          abel
      _ = -gradient V x + _ := by rw [hinv]
  have hgrad_norm : fderiv ℝ V x (-gradient V x) = -‖gradient V x‖ ^ 2 := by
    have hV_diff : HasFDerivAt V (fderiv ℝ V x) x :=
      ((hV.differentiableOn one_ne_zero x hx).differentiableAt hD_nhds).hasFDerivAt
    have hg : gradient V x =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ V x) :=
      hV_diff.hasGradientAt.gradient
    have hinner :
        fderiv ℝ V x (-gradient V x) = inner (𝕜 := ℝ) (gradient V x) (-gradient V x) := by
      rw [hg, InnerProductSpace.toDual_symm_apply]
    rw [hinner, inner_neg_right, real_inner_self_eq_norm_sq]
  have hW_eq : lyapunovMainPart S (closedLoopDrift f v0) (closedLoopOscField f vI) V γ x =
      fderiv ℝ V x (closedLoopDrift f v0 x +
        γ ^ 2 • ∑ I ∈ S, VectorField.lieBracket ℝ
          (closedLoopOscField f vI I I.1) (closedLoopOscField f vI I I.2) x) := by
    simp only [lyapunovMainPart_def, lieDeriv_def, map_add, map_smul, map_sum, smul_eq_mul]
  rw [hW_eq, hvec, map_add, hgrad_norm]

/-- **Theorem 2.**
Given a `C²` positive definite Lyapunov candidate `V` on `D` with `∇V(x) = 0` iff `x = 0`,
under the inverse-matrix feedback law `(2.11)`–`(2.12)` and conditions:
* `c1)`: `∃ σ < 1` such that `DV(x)(Φ(x, γ)) ≤ σ ‖∇V(x)‖²` for all `x ∈ D' \ {0}` (with the
  repaired `1/2` factor in `Φ(x, γ)` from `inverseFeedbackCorrection`);
* `c2)`: `∃ c̃_r > 0, ε̄ > 0` such that along every classical solution on `[0, ε]` (`0 < ε ≤ ε̄`)
  starting at `x⁰ ∈ D'`, the remainder `r` in `(2.9)` satisfies `|r| ≤ c̃_r ‖∇V(x⁰)‖²`;

every global classical solution `x(t)` with `x(0) ∈ B_δ(0) ⊆ D'` converges to `0` as `t → +∞`
for sufficiently small `ε > 0`. -/
theorem asymptotic_stabilization_inverseFeedback {m n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {S : Finset (Fin m × Fin m)} (hS_ne : ∀ I ∈ S, I.1 ≠ I.2)
    {κ : Fin m × Fin m → ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ k : Fin m, ContDiffOn ℝ 2 (f k) D)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 2 V D)
    {v0 : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv0 : ∀ k : Fin m, ContDiffOn ℝ 2 (v0 k) D)
    {vTilde : Fin m × Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {vI : Fin m × Fin m → Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hvI : ∀ I ∈ S, ∀ k : Fin m, ContDiffOn ℝ 2 (vI I k) D)
    (hvI_def : ∀ I ∈ S, ∀ x ∈ D,
      vI I I.1 x = Real.sqrt |vTilde I x| ∧
      vI I I.2 x = Real.sqrt |vTilde I x| * Real.sign (vTilde I x) ∧
      ∀ k : Fin m, k ≠ I.1 → k ≠ I.2 → vI I k x = 0)
    (hF_inv : ∀ x ∈ D,
      ∑ k : Fin m, v0 k x • f k x +
        ∑ I ∈ S, vTilde I x • VectorField.lieBracket ℝ (f I.1) (f I.2) x =
      -gradient V x)
    {γ : ℝ}
    {D' : Set (EuclideanSpace ℝ (Fin n))} (hD'D : D' ⊆ D)
    (h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior D')
    (hV_pos : IsPositiveDefiniteOn V D')
    (hgrad_ne : ∀ x ∈ D', x ≠ 0 → gradient V x ≠ 0)
    (hgrad_zero : gradient V 0 = 0)
    {σ : ℝ} (hσ : σ < 1)
    (hc1 : ∀ x ∈ D', x ≠ 0 →
      fderiv ℝ V x (inverseFeedbackCorrection S f vTilde γ x) ≤ σ * ‖gradient V x‖ ^ 2)
    {ε_bar c_tilde_r : ℝ} (hε_bar : 0 < ε_bar) (hc_tilde_r : 0 < c_tilde_r)
    (hc2 : ∀ x0 ∈ D', ∀ ε ∈ Ioc 0 ε_bar, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x0 →
      IsClassicalSolutionOn
        (closedLoopField S κ (closedLoopDrift f v0) (closedLoopOscField f vI) γ ε) D'
        (Icc 0 ε) x →
      |((V (x ε) - V x0) / ε -
          lyapunovMainPart S (closedLoopDrift f v0) (closedLoopOscField f vI) V γ x0) /
          Real.sqrt ε| ≤
        c_tilde_r * ‖gradient V x0‖ ^ 2)
    (hv0_zero : ∀ k : Fin m, v0 k 0 = 0)
    (hvTilde_zero : ∀ I ∈ S, vTilde I 0 = 0) :
    ∃ δ > 0, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ D' ∧
      ∃ ε₂ > 0, ∀ ε ∈ Ioo 0 ε₂, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        x 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ →
        IsClassicalSolutionOn
          (closedLoopField S κ (closedLoopDrift f v0) (closedLoopOscField f vI) γ ε) D
          (Ici 0) x →
        Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) := by
  have h0D : (0 : EuclideanSpace ℝ (Fin n)) ∈ D := hD'D (interior_subset h0_int)
  have hg0_C2 : ContDiffOn ℝ 2 (closedLoopDrift f v0) D :=
    ContDiffOn.sum fun k _ ↦ (hv0 k).smul (hf k)
  have hgI_C2 : ∀ I ∈ S, ∀ k : Fin m, ContDiffOn ℝ 2 (closedLoopOscField f vI I k) D :=
    fun I hI k ↦ (hvI I hI k).smul (hf k)
  have hW_id : ∀ x ∈ D',
      lyapunovMainPart S (closedLoopDrift f v0) (closedLoopOscField f vI) V γ x =
        -‖gradient V x‖ ^ 2 + fderiv ℝ V x (inverseFeedbackCorrection S f vTilde γ x) :=
    fun x hx ↦ inverseControlBracket_identity hD (fun k ↦ (hf k).of_le one_le_two)
      (hV.of_le one_le_two) (fun I hI k ↦ (hvI I hI k).of_le one_le_two)
      (fun I hI y hy ↦ ⟨(hvI_def I hI y hy).1, (hvI_def I hI y hy).2.1⟩)
      hF_inv γ (hD'D hx)
  have hW_neg : IsNegativeDefiniteOn
      (lyapunovMainPart S (closedLoopDrift f v0) (closedLoopOscField f vI) V γ) D' := by
    refine ⟨?_, ?_⟩
    · rw [hW_id 0 (interior_subset h0_int), hgrad_zero]
      have hcorr0 : inverseFeedbackCorrection S f vTilde γ 0 = 0 := by
        refine Finset.sum_eq_zero fun I hI ↦ ?_
        simp [hvTilde_zero I hI]
      simp [hcorr0]
    · intro x hx hx0
      rw [hW_id x hx]
      have h1 := hc1 x hx hx0
      have hgn : 0 < ‖gradient V x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hgrad_ne x hx hx0))
      nlinarith
  have h1mσ_pos : 0 < 1 - σ := sub_pos.mpr hσ
  let c_r := c_tilde_r / (1 - σ)
  have hc_r_pos : 0 < c_r := div_pos hc_tilde_r h1mσ_pos
  have hrem : ∀ x0 ∈ D', ∀ ε ∈ Ioc 0 ε_bar, ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x0 →
      IsClassicalSolutionOn
        (closedLoopField S κ (closedLoopDrift f v0) (closedLoopOscField f vI) γ ε) D'
        (Icc 0 ε) x →
      |((V (x ε) - V x0) / ε -
          lyapunovMainPart S (closedLoopDrift f v0) (closedLoopOscField f vI) V γ x0) /
          Real.sqrt ε| ≤
        -c_r * lyapunovMainPart S (closedLoopDrift f v0) (closedLoopOscField f vI) V γ x0 := by
    intro x0 hx0 ε hε x hx0_eq hsol
    refine (hc2 x0 hx0 ε hε x hx0_eq hsol).trans ?_
    by_cases hx00 : x0 = 0
    · rw [hx00, hgrad_zero, hW_neg.1]
      simp
    · have hW_le : lyapunovMainPart S (closedLoopDrift f v0) (closedLoopOscField f vI) V γ x0 ≤
          -(1 - σ) * ‖gradient V x0‖ ^ 2 := by
        rw [hW_id x0 hx0]
        linarith [hc1 x0 hx0 hx00]
      have hgrad_le : ‖gradient V x0‖ ^ 2 ≤
          -lyapunovMainPart S (closedLoopDrift f v0) (closedLoopOscField f vI) V γ x0 /
            (1 - σ) := by
        rw [le_div_iff₀ h1mσ_pos]
        nlinarith
      calc c_tilde_r * ‖gradient V x0‖ ^ 2
          ≤ c_tilde_r *
              (-lyapunovMainPart S (closedLoopDrift f v0) (closedLoopOscField f vI) V γ x0 /
                (1 - σ)) :=
            mul_le_mul_of_nonneg_left hgrad_le hc_tilde_r.le
        _ = -c_r *
              lyapunovMainPart S (closedLoopDrift f v0) (closedLoopOscField f vI) V γ x0 := by
            dsimp only [c_r]
            ring
  have hg0_zero : closedLoopDrift f v0 0 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hv0_zero k]
  have hgI_zero : ∀ I ∈ S, ∀ k : Fin m, closedLoopOscField f vI I k 0 = 0 := by
    intro I hI k
    obtain ⟨h1, h2, h3⟩ := hvI_def I hI 0 h0D
    rw [closedLoopOscField_def]
    by_cases hk1 : k = I.1
    · rw [hk1, h1, hvTilde_zero I hI]; simp
    · by_cases hk2 : k = I.2
      · rw [hk2, h2, hvTilde_zero I hI]; simp
      · rw [h3 k hk1 hk2, zero_smul]
  exact asymptotic_stabilization_closedLoop hD hS_ne hV hg0_C2 hgI_C2 hD'D h0_int hV_pos
    hW_neg hε_bar hc_r_pos hrem hg0_zero hgI_zero

end Papers.arxiv_2503_18006
