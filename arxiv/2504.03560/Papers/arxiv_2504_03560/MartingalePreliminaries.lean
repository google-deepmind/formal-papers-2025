module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Martingale, Step-Size, and Active-Set Preliminaries (`arXiv:2504.03560`)

This module formalizes the technical preliminaries on polynomial step-size schedules,
Robbins–Siegmund almost-supermartingale convergence, finite-time polyhedral active-constraint
identification, and Hilbert-space martingale strong laws of large numbers for
*Stochastic Optimization with Optimal Importance Sampling* (`arXiv:2504.03560v3`), under standard
Lean axioms.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Papers.arxiv_2504_03560

/-! ### 1. Polynomial Step-Size Schedule and Cumulative Clock -/

/-- Polynomial step-size schedule $\alpha_n = \alpha / n^\gamma$ ($n \ge 1$, $\alpha_0 = 0$). -/
noncomputable def ndaStepSize (α γ : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else α / (n : ℝ) ^ γ

/-- Unapplied definitional expansion of `ndaStepSize`. -/
theorem ndaStepSize_def (α γ : ℝ) :
    ndaStepSize α γ = fun n : ℕ ↦ if n = 0 then 0 else α / (n : ℝ) ^ γ := by rfl

/-- At `n = 0`, `ndaStepSize α γ 0` vanishes. -/
@[local simp] theorem ndaStepSize_zero (α γ : ℝ) : ndaStepSize α γ 0 = 0 := by simp [ndaStepSize]

/-- At `n = k + 1`, `ndaStepSize α γ (k + 1) = α / (k + 1) ^ γ`. -/
@[local simp] theorem ndaStepSize_succ (α γ : ℝ) (k : ℕ) :
    ndaStepSize α γ (k + 1) = α / ((k : ℝ) + 1) ^ γ := by simp [ndaStepSize]

/-- Shifting `ndaStepSize α γ` by `1` coincides with `ProbabilityTheory.polyStepSize α 1 γ`. -/
theorem ndaStepSize_succ_eq_polyStepSize (α γ : ℝ) (k : ℕ) :
    ndaStepSize α γ (k + 1) = ProbabilityTheory.polyStepSize α 1 γ k := by
  rw [ndaStepSize_succ, ProbabilityTheory.polyStepSize_apply]

/-- Cumulative step-size clock $b_n = \sum_{k=0}^{n-1} \alpha_{k+1}$. -/
noncomputable def ndaStepClock (α γ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ndaStepSize α γ (k + 1)

/-- Unapplied definitional expansion of `ndaStepClock`. -/
theorem ndaStepClock_def (α γ : ℝ) :
    ndaStepClock α γ = fun n : ℕ ↦ ∑ k ∈ Finset.range n, ndaStepSize α γ (k + 1) := by rfl

/-- At `n = 0`, `ndaStepClock α γ 0` vanishes. -/
@[local simp] theorem ndaStepClock_zero (α γ : ℝ) : ndaStepClock α γ 0 = 0 := by
  simp [ndaStepClock]

/-- One-step recurrence for `ndaStepClock`. -/
@[local simp] theorem ndaStepClock_succ (α γ : ℝ) (n : ℕ) :
    ndaStepClock α γ (n + 1) = ndaStepClock α γ n + ndaStepSize α γ (n + 1) := by
  simp [ndaStepClock, Finset.sum_range_succ]

/-- `ndaStepClock α γ` coincides with `ProbabilityTheory.stepClock` of the shifted step sizes. -/
theorem ndaStepClock_eq_stepClock (α γ : ℝ) (n : ℕ) :
    ndaStepClock α γ n = ProbabilityTheory.stepClock (fun k ↦ ndaStepSize α γ (k + 1)) n := by
  rw [ndaStepClock_def, ProbabilityTheory.stepClock_def]

/-- Positive initial scale `0 < α` makes every positive-index step size strictly positive. -/
theorem ndaStepSize_succ_pos {α : ℝ} (hα : 0 < α) (γ : ℝ) (k : ℕ) :
    0 < ndaStepSize α γ (k + 1) := by
  rw [ndaStepSize_succ_eq_polyStepSize]; exact ProbabilityTheory.polyStepSize_pos hα zero_lt_one k

/-- Nonnegative initial scale `0 ≤ α` makes `ndaStepSize α γ` pointwise nonnegative. -/
theorem ndaStepSize_nonneg {α : ℝ} (hα : 0 ≤ α) (γ : ℝ) (n : ℕ) : 0 ≤ ndaStepSize α γ n := by
  cases n with
  | zero => simp
  | succ k => rw [ndaStepSize_succ_eq_polyStepSize]
              exact ProbabilityTheory.polyStepSize_nonneg hα zero_lt_one k

/-- For `0 < α`, `ndaStepClock α γ` is strictly increasing. -/
theorem ndaStepClock_strictMono {α : ℝ} (hα : 0 < α) (γ : ℝ) : StrictMono (ndaStepClock α γ) := by
  rw [funext (ndaStepClock_eq_stepClock α γ)]
  exact ProbabilityTheory.stepClock_strictMono (ndaStepSize_succ_pos hα γ)

/-- For `0 < α`, `ndaStepClock α γ (n + 1)` is strictly positive for all `n`. -/
theorem ndaStepClock_succ_pos {α : ℝ} (hα : 0 < α) (γ : ℝ) (n : ℕ) :
    0 < ndaStepClock α γ (n + 1) := by simpa using ndaStepClock_strictMono hα γ (Nat.succ_pos n)

/-- For `0 < α` and `1 / 2 < γ ≤ 1`, `k ↦ ndaStepSize α γ (k + 1)` is a Robbins–Monro schedule. -/
theorem isRobbinsMonroStepSize_ndaStepSize_succ {α γ : ℝ} (hα : 0 < α) (hγ₁ : 1 / 2 < γ)
    (hγ₂ : γ ≤ 1) :
    ProbabilityTheory.IsRobbinsMonroStepSize (fun k ↦ ndaStepSize α γ (k + 1)) := by
  simp_rw [ndaStepSize_succ_eq_polyStepSize]
  exact (ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff hα zero_lt_one).mpr ⟨hγ₁, hγ₂⟩

/-- For `0 < α` and `γ ≤ 1`, the cumulative clock `ndaStepClock α γ` diverges to `+∞`. -/
theorem tendsto_ndaStepClock_atTop {α γ : ℝ} (hα : 0 < α) (hγ : γ ≤ 1) :
    Tendsto (ndaStepClock α γ) atTop atTop := by
  have heq : ndaStepClock α γ =
      ProbabilityTheory.stepClock (ProbabilityTheory.polyStepSize α 1 γ) := by
    ext n; rw [ndaStepClock_eq_stepClock]; simp_rw [ndaStepSize_succ_eq_polyStepSize]
  rw [heq, ProbabilityTheory.tendsto_stepClock_atTop_iff_not_summable
    (ProbabilityTheory.polyStepSize_nonneg hα.le zero_lt_one),
    ProbabilityTheory.summable_polyStepSize_iff hα zero_lt_one]
  exact not_lt.mpr hγ

/-- For `1 / 2 < γ`, the squared step sizes `(ndaStepSize α γ (k + 1)) ^ 2` are summable. -/
theorem summable_ndaStepSize_succ_sq (α : ℝ) {γ : ℝ} (hγ : 1 / 2 < γ) :
    Summable (fun k ↦ ndaStepSize α γ (k + 1) ^ 2) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · have heq : (fun k : ℕ ↦ ndaStepSize α γ (k + 1) ^ 2) =
        ProbabilityTheory.polyStepSize (α ^ 2) 1 (2 * γ) := by
      ext k; rw [ndaStepSize_succ, ProbabilityTheory.polyStepSize_apply, div_pow,
        ← Real.rpow_natCast (((k : ℝ) + 1) ^ γ) 2, ← Real.rpow_mul (by positivity)]; ring_nf
    rw [heq, ProbabilityTheory.summable_polyStepSize_iff (sq_pos_of_ne_zero hα) zero_lt_one]
    linarith

/-- For `0 < α` and `0 < γ ≤ 1`, `ndaStepSize α γ (k + 1) / ndaStepClock α γ (k + 1)` diverges. -/
theorem not_summable_ndaStepSize_div_ndaStepClock {α γ : ℝ} (hα : 0 < α) (hγ₀ : 0 < γ)
    (hγ₁ : γ ≤ 1) :
    ¬ Summable (fun k ↦ ndaStepSize α γ (k + 1) / ndaStepClock α γ (k + 1)) := fun hsum ↦ by
  let a (k : ℕ) := ndaStepSize α γ (k + 1); let b := ndaStepClock α γ
  have ha_pos := ndaStepSize_succ_pos hα γ
  have htel (n : ℕ) (hn : 1 ≤ n) :
      Real.log (b n) - Real.log (b 1) ≤ 2 * ∑ k ∈ Finset.range n, a k / b (k + 1) := by
    rw [← Finset.sum_Ico_sub (fun k ↦ Real.log (b k)) hn, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) fun k _ _ ↦
      mul_nonneg zero_le_two (div_nonneg (ha_pos k).le (ndaStepClock_succ_pos hα γ k).le))
    have h1le : a 0 ≤ b k := by
      simpa [b, a] using (ndaStepClock_strictMono hα γ).monotone (Finset.mem_Ico.mp hk).1
    have hbk := (ha_pos 0).trans_le h1le; have hbk1 := ndaStepClock_succ_pos hα γ k
    have hak : a k ≤ a 0 := by simpa [a, ndaStepSize_succ_eq_polyStepSize] using
      ProbabilityTheory.polyStepSize_antitone hα.le zero_lt_one hγ₀.le (Nat.zero_le k)
    have hlog : Real.log (b (k + 1)) - Real.log (b k) ≤ a k / b k := by
      rw [← Real.log_div hbk1.ne' hbk.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hbk1 hbk)).trans_eq ?_
      rw [ndaStepClock_succ, add_div, div_self hbk.ne', add_sub_cancel_left]
    have hdiv := div_le_div_of_nonneg_left (ha_pos k).le hbk1
      (by linarith [ndaStepClock_succ α γ k, hak.trans h1le] : b (k + 1) ≤ 2 * b k)
    linarith [show a k / b k = 2 * (a k / (2 * b k)) by field_simp]
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' atTop
    ((eventually_ge_atTop 1).mono htel) ((Real.tendsto_log_atTop.comp
      (tendsto_ndaStepClock_atTop hα hγ₁)).atTop_add tendsto_const_nhds))
    _ (tendsto_const_nhds.mul hsum.hasSum.tendsto_sum_nat)

/-- Nonnegative `w` with `¬ Summable w` and `Summable (w * u)` (`u ≥ 0`) yield `u (φ i) → 0`. -/
theorem exists_subseq_tendsto_zero_of_summable_mul {w u : ℕ → ℝ} (hw_nn : ∀ k, 0 ≤ w k)
    (hw_ns : ¬ Summable w) (hu_nn : ∀ k, 0 ≤ u k) (hwu : Summable (fun k ↦ w k * u k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i ↦ u (φ i)) atTop (𝓝 0) := by
  have h_inf (N : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ k ≥ N, u k < ε := by
    by_contra! hge
    have hcmp : Summable (fun k ↦ ε * w (k + N)) := Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg hε.le (hw_nn _)) (fun k ↦ by
        linarith [mul_le_mul_of_nonneg_left (hge _ (Nat.le_add_left N k)) (hw_nn (k + N))])
      ((summable_nat_add_iff N).mpr hwu)
    exact hw_ns ((summable_nat_add_iff N).mp (by
      simpa [inv_mul_cancel_left₀ hε.ne'] using hcmp.mul_left ε⁻¹))
  let step (i p : ℕ) :=
    Classical.choose (h_inf (p + 1) (by positivity : (0 : ℝ) < 1 / ((i : ℝ) + 1)))
  let φ : ℕ → ℕ := Nat.rec (step 0 0) fun j acc ↦ step (j + 1) acc
  refine ⟨φ, strictMono_nat_of_lt_succ fun i ↦ Nat.lt_of_succ_le (Classical.choose_spec
    (h_inf (φ i + 1) (by positivity : (0 : ℝ) < 1 / ((i + 1 : ℕ) + 1)))).1,
    squeeze_zero (fun i ↦ hu_nn (φ i)) (fun | 0 => ?_ | j + 1 => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat⟩
  · exact (Classical.choose_spec (h_inf 1 (by positivity : (0 : ℝ) < 1 / ((0 : ℕ) + 1)))).2.le
  · exact (Classical.choose_spec
      (h_inf (φ j + 1) (by positivity : (0 : ℝ) < 1 / ((j + 1 : ℕ) + 1)))).2.le

/-- For `0 < α` and `1 / 2 < γ`, `∑ k, 1 / (ndaStepSize α γ (k + 1) * √(k + 1))` diverges. -/
theorem not_summable_inv_ndaStepSize_mul_sqrt {α γ : ℝ} (hα : 0 < α) (hγ : 1 / 2 < γ) :
    ¬ Summable (fun k : ℕ ↦ 1 / (ndaStepSize α γ (k + 1) * √((k : ℝ) + 1))) := fun hsum ↦ by
  refine absurd (ge_of_tendsto hsum.tendsto_atTop_zero (.of_forall fun k ↦
    one_div_le_one_div_of_le
      (mul_pos (ndaStepSize_succ_pos hα γ k) (Real.sqrt_pos.mpr (by positivity))) ?_))
    (not_le.mpr (one_div_pos.mpr hα))
  rw [ndaStepSize_succ, div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) γ),
    Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hγ.le) hα.le

/-- Shifted-index companion: `∑ k, 1 / (ndaStepSize α γ (k + 2) * √(k + 1))` diverges. -/
theorem not_summable_inv_ndaStepSize_succ_mul_sqrt {α γ : ℝ} (hα : 0 < α) (hγ : 1 / 2 < γ) :
    ¬ Summable (fun k : ℕ ↦ 1 / (ndaStepSize α γ (k + 2) * √((k : ℝ) + 1))) := fun hsum ↦ by
  refine absurd (ge_of_tendsto hsum.tendsto_atTop_zero (.of_forall fun k ↦
    one_div_le_one_div_of_le
      (mul_pos (ndaStepSize_succ_pos hα γ (k + 1)) (Real.sqrt_pos.mpr (by positivity))) ?_))
    (not_le.mpr (one_div_pos.mpr hα))
  change ndaStepSize α γ ((k + 1) + 1) * √((k : ℝ) + 1) ≤ α
  rw [ndaStepSize_succ, Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div,
    div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) γ), Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hγ.le).trans
      (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))) hα.le

/-! ### 2. Robbins–Siegmund Almost-Supermartingale Convergence -/

/-- **Robbins–Siegmund almost-supermartingale convergence**: for nonnegative adapted real processes
`R`, `A`, `B`, `C` on a finite measure space with `P[R (n+1) | ℱ n] ≤ (1+A n) R n + B n - C n` a.s.,
on `{∑ A n < ∞, ∑ B n < ∞}` one has `∑ C n < ∞` and `R n → r ≥ 0` almost surely. -/
theorem robbins_siegmund_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {R A B C : ℕ → Ω → ℝ}
    (hR_adp : StronglyAdapted ℱ R) (hA_adp : StronglyAdapted ℱ A)
    (hB_adp : StronglyAdapted ℱ B) (hC_adp : StronglyAdapted ℱ C)
    (hR_int : ∀ n, Integrable (R n) P) (hR_nn : ∀ n, 0 ≤ᵐ[P] R n) (hA_nn : ∀ n, 0 ≤ᵐ[P] A n)
    (hB_nn : ∀ n, 0 ≤ᵐ[P] B n) (hC_nn : ∀ n, 0 ≤ᵐ[P] C n)
    (hrec : ∀ n, P[R (n + 1) | ℱ n] ≤ᵐ[P] fun ω ↦ (1 + A n ω) * R n ω + B n ω - C n ω) :
    ∀ᵐ ω ∂P, Summable (fun n ↦ A n ω) → Summable (fun n ↦ B n ω) →
      Summable (fun n ↦ C n ω) ∧ ∃ r ≥ 0, Tendsto (fun n ↦ R n ω) atTop (𝓝 r) :=
  (MeasureTheory.isAlmostSupermartingale_iff.mpr
    ⟨hR_adp, hA_adp, hC_adp, hB_adp, hR_int, hR_nn, hA_nn, hC_nn, hB_nn,
      fun n ↦ (hrec n).mono fun _ hω ↦ by linarith⟩).ae_summable_and_exists_tendsto_on_event

/-! ### 3. Duchi–Ruan Finite-Time Active Constraint Identification -/

/-- **Duchi–Ruan finite-time active and inactive constraint identification**: if `A_a xStar = b_a`,
`A_i xStar < b_i`, `g = -A_aᵀ λ` (`λ > 0`), and `x n → xStar` minimizes the perturbed quadratic
objective over `{z | A_a z ≤ b_a ∧ A_i z ≤ b_i}` with `δ n > 0`, `δ n → 0`, and `v n → 0`, then
eventually `A_a (x n) = b_a` and `A_i (x n) < b_i`. -/
theorem duchi_active_constraint_identification {ιA ιI : Type*} [Fintype ιA] [DecidableEq ιA]
    [Finite ιI] {s : ℕ} {A_a : Matrix ιA (Fin s) ℝ} {b_a : ιA → ℝ}
    {A_i : Matrix ιI (Fin s) ℝ} {b_i : ιI → ℝ} {xStar x₀ g : EuclideanSpace ℝ (Fin s)}
    {lam : ιA → ℝ} {v : ℕ → EuclideanSpace ℝ (Fin s)} {δ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin s)} (hact : ∀ j, (A_a *ᵥ xStar.ofLp) j = b_a j)
    (hinact : ∀ j, (A_i *ᵥ xStar.ofLp) j < b_i j) (hlam : ∀ j, 0 < lam j)
    (hg : g = -A_a.transpose.toEuclideanLin (WithLp.toLp 2 lam)) (hδ_pos : ∀ n, 0 < δ n)
    (hx_feas : ∀ n, (∀ j, (A_a *ᵥ (x n).ofLp) j ≤ b_a j) ∧ (∀ j, (A_i *ᵥ (x n).ofLp) j ≤ b_i j))
    (hx_opt : ∀ n (z : EuclideanSpace ℝ (Fin s)),
      (∀ j, (A_a *ᵥ z.ofLp) j ≤ b_a j) → (∀ j, (A_i *ᵥ z.ofLp) j ≤ b_i j) →
      ⟪g, x n⟫ + ⟪v n, x n⟫ + (δ n / 2) * ‖x n - x₀‖ ^ 2 ≤
        ⟪g, z⟫ + ⟪v n, z⟫ + (δ n / 2) * ‖z - x₀‖ ^ 2)
    (hδ_lim : Tendsto δ atTop (𝓝 0)) (hv_lim : Tendsto v atTop (𝓝 0))
    (hx_lim : Tendsto x atTop (𝓝 xStar)) :
    ∃ N : ℕ, ∀ n ≥ N, (∀ j, (A_a *ᵥ (x n).ofLp) j = b_a j) ∧
      (∀ j, (A_i *ᵥ (x n).ofLp) j < b_i j) := by
  let L := A_a.toEuclideanLin; let K := LinearMap.ker L
  let dPerp (n : ℕ) := Kᗮ.starProjection (xStar - x n)
  have hL_dPerp (n : ℕ) (j : ιA) : (A_a *ᵥ (dPerp n).ofLp) j = b_a j - (A_a *ᵥ (x n).ofLp) j := by
    have hsp := Submodule.starProjection_add_starProjection_orthogonal (K := K) (xStar - x n)
    have hker : L (K.starProjection (xStar - x n)) = 0 :=
      LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem _ _)
    have h1 : L (dPerp n) = L (xStar - x n) := by rw [← hsp, map_add, hker, zero_add]
    simpa [L, Matrix.toLpLin_apply, hact j] using
      congr_fun (congrArg WithLp.ofLp (h1.trans (map_sub L xStar (x n)))) j
  have hrow (j : ιI) : Continuous (fun z : EuclideanSpace ℝ (Fin s) ↦ (A_i *ᵥ z.ofLp) j) := by
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hinact_ev : ∀ᶠ n in atTop, ∀ j, (A_i *ᵥ (x n).ofLp) j < b_i j :=
    eventually_all.mpr fun j ↦ (((hrow j).tendsto xStar).comp hx_lim).eventually
      (gt_mem_nhds (hinact j))
  rcases subsingleton_or_nontrivial Kᗮ with hsub | hnt
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hinact_ev
    refine ⟨N, fun n hn ↦ ⟨fun j ↦ ?_, hN n hn⟩⟩
    have hd0 : dPerp n = 0 := congrArg Subtype.val
      (Subsingleton.elim (⟨dPerp n, Submodule.starProjection_apply_mem _ _⟩ : Kᗮ) 0)
    have hj := hL_dPerp n j; simp [hd0] at hj; linarith
  · have hιA : Nonempty ιA := by
      by_contra h_e; rw [not_nonempty_iff] at h_e; obtain ⟨u, hu⟩ := exists_ne (0 : Kᗮ)
      exact hu (Subtype.ext (inner_self_eq_zero.mp
        (u.2 u.1 (LinearMap.mem_ker.mpr (by ext j; exact h_e.elim j)))))
    let lamMin := Finset.univ.inf' Finset.univ_nonempty lam
    have hlamMin : 0 < lamMin := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hlam j
    obtain ⟨cK, hcK, hanti⟩ := (L ∘ₗ Kᗮ.subtype).exists_antilipschitzWith
      ((Submodule.eq_bot_iff _).mpr fun u hu ↦ Subtype.ext (inner_self_eq_zero.mp (u.2 u.1 hu)))
    let σMin : ℝ := (cK : ℝ)⁻¹; have hσMin : 0 < σMin := inv_pos.mpr hcK
    have hg_bd (n : ℕ) : ⟪g, dPerp n⟫ ≤ -(lamMin * σMin) * ‖dPerp n‖ := by
      have hadj : A_a.transpose.toEuclideanLin = L.adjoint := by
        simpa [L] using Matrix.toEuclideanLin_conjTranspose_eq_adjoint A_a
      rw [hg, hadj, inner_neg_left, LinearMap.adjoint_inner_left]
      have hr_nn (j : ιA) : 0 ≤ L (dPerp n) j := by
        change 0 ≤ (A_a *ᵥ (dPerp n).ofLp) j; linarith [hL_dPerp n j, (hx_feas n).1 j]
      have hnorm_sum : ‖L (dPerp n)‖ ≤ ∑ j, L (dPerp n) j := by
        rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun j _ ↦ hr_nn j)]
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun j _ ↦ hr_nn j
      have hco : σMin * ‖dPerp n‖ ≤ ‖L (dPerp n)‖ := by
        simpa [σMin, inv_mul_le_iff₀ (show (0 : ℝ) < cK from hcK)] using
          hanti.le_mul_norm_sub ⟨dPerp n, Submodule.starProjection_apply_mem _ _⟩ 0
      have hin : lamMin * σMin * ‖dPerp n‖ ≤ ⟪WithLp.toLp 2 lam, L (dPerp n)⟫ :=
        calc lamMin * σMin * ‖dPerp n‖
            ≤ lamMin * ∑ j, L (dPerp n) j := by nlinarith [mul_le_mul_of_nonneg_left hco hlamMin.le]
          _ = ∑ j, lamMin * L (dPerp n) j := Finset.mul_sum _ _ _
          _ ≤ ∑ j, lam j * L (dPerp n) j := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ j)) (hr_nn j)
          _ = _ := by simp [PiLp.inner_apply, mul_comm]
      linarith
    have hd_lim : Tendsto dPerp atTop (𝓝 0) := by
      have hc := (Kᗮ.starProjection.continuous.tendsto 0).comp
        (by simpa using (tendsto_const_nhds (x := xStar)).sub hx_lim :
          Tendsto (fun n ↦ xStar - x n) atTop (𝓝 0))
      rwa [map_zero] at hc
    let y (n : ℕ) := x n + dPerp n
    have hy_ev : ∀ᶠ n in atTop, ∀ j, (A_i *ᵥ (y n).ofLp) j < b_i j :=
      eventually_all.mpr fun j ↦ (((hrow j).tendsto xStar).comp
        (by simpa [y] using hx_lim.add hd_lim)).eventually (gt_mem_nhds (hinact j))
    let err (n : ℕ) := ‖v n‖ + δ n * ‖x n - x₀‖ + (δ n / 2) * ‖dPerp n‖
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      simpa [err] using (hv_lim.norm.add (hδ_lim.mul (hx_lim.sub tendsto_const_nhds).norm)).add
        ((hδ_lim.div_const 2).mul hd_lim.norm)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hinact_ev.and
      (hy_ev.and (herr_lim.eventually (gt_mem_nhds (mul_pos hlamMin hσMin)))))
    refine ⟨N, fun n hn ↦ ⟨fun j ↦ ?_, (hN n hn).1⟩⟩
    obtain ⟨_, hyn, herr⟩ := hN n hn
    have hopt := hx_opt n (y n) (fun i ↦ by
      simp only [y, WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply, hL_dPerp n i]; linarith)
      fun i ↦ (hyn i).le
    have hquad : ‖y n - x₀‖ ^ 2 - ‖x n - x₀‖ ^ 2 ≤ (2 * ‖x n - x₀‖ + ‖dPerp n‖) * ‖dPerp n‖ := by
      rw [show y n - x₀ = (x n - x₀) + dPerp n by simp [y, add_sub_right_comm], norm_add_sq_real]
      nlinarith [real_inner_le_norm (x n - x₀) (dPerp n)]
    have hcomb : 0 ≤ (err n - lamMin * σMin) * ‖dPerp n‖ := by
      dsimp only [err]
      linarith [hopt, inner_add_right (𝕜 := ℝ) g (x n) (dPerp n),
        inner_add_right (𝕜 := ℝ) (v n) (x n) (dPerp n), hg_bd n,
        mul_le_mul_of_nonneg_left hquad (by linarith [hδ_pos n] : 0 ≤ δ n / 2),
        real_inner_le_norm (v n) (dPerp n)]
    have hd0 : dPerp n = 0 := norm_eq_zero.mp <| by
      by_contra hne; linarith [mul_neg_of_neg_of_pos (sub_neg.mpr herr)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))]
    have hj := hL_dPerp n j; simp [hd0] at hj; linarith

/-! ### 4. Martingale Strong Law of Large Numbers -/

/-- **Hilbert-space martingale strong law of large numbers**: for an $L^2$-difference martingale `M`
on a finite measure space and positive monotone `d → +∞`, `(d n)⁻¹ • M n ω → 0` a.s. on
`{ω | Summable (fun n ↦ (d (n + 1))⁻¹ ^ 2 * P[‖M (n + 1) - M n‖^2 | ℱ n] ω)}`. -/
theorem martingale_inv_smul_ae_tendsto_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P] {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hdiff_L2 : ∀ n, MemLp (fun ω ↦ M (n + 1) ω - M n ω) 2 P)
    {d : ℕ → ℝ} (hd_pos : ∀ n, 0 < d n) (hd_mono : Monotone d) (hd_top : Tendsto d atTop atTop) :
    ∀ᵐ ω ∂P,
      Summable (fun n ↦ (d (n + 1))⁻¹ ^ 2 * P[fun ω' ↦ ‖M (n + 1) ω' - M n ω'‖ ^ 2 | ℱ n] ω) →
      Tendsto (fun n ↦ (d n)⁻¹ • M n ω) atTop (𝓝 0) := by
  let ΔM (n : ℕ) (ω : Ω) := M (n + 1) ω - M n ω
  have hmd : MeasureTheory.IsMartingaleDifference ΔM ℱ P := hM.isMartingaleDifference_sub
  have hb_top : Tendsto (fun n ↦ d (n + 1)) atTop atTop := hd_top.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hmd.ae_tendsto_inv_smul_martingaleSum_zero_on_event hdiff_L2
    (fun n ↦ hd_pos (n + 1)) (fun _ _ hij ↦ hd_mono (Nat.add_le_add_right hij 1)) hb_top,
    hmd.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event hdiff_L2
      (fun k ↦ (d (k + 1))⁻¹)] with ω hkron hconv hsum
  obtain ⟨s, hs⟩ := hconv hsum
  have h1 := hkron (hsum.congr fun n ↦ by dsimp only [ΔM]; rw [inv_pow, one_div])
  have hterm : Tendsto (fun n ↦ (d (n + 1))⁻¹ • ΔM n ω) atTop (𝓝 0) := by
    simpa [MeasureTheory.weightedNoiseSum_succ] using (hs.comp (tendsto_add_atTop_nat 1)).sub hs
  have hM0 : Tendsto (fun n ↦ (d (n + 1))⁻¹ • M 0 ω) atTop (𝓝 0) := by
    simpa using hb_top.inv_tendsto_atTop.smul_const (M 0 ω)
  have htel (n : ℕ) : M 0 ω + MeasureTheory.martingaleSum ΔM n ω + ΔM n ω = M (n + 1) ω := by
    induction n with
    | zero => simp [ΔM]
    | succ k ih => rw [MeasureTheory.martingaleSum_succ, ← add_assoc, ih]; simp [ΔM]
  exact (tendsto_add_atTop_iff_nat 1).mp <|
    (by simpa using (hM0.add h1).add hterm : Tendsto (fun n ↦ (d (n + 1))⁻¹ • M 0 ω +
      (d (n + 1))⁻¹ • MeasureTheory.martingaleSum ΔM n ω +
        (d (n + 1))⁻¹ • ΔM n ω) atTop (𝓝 0)).congr
      fun n ↦ by rw [← smul_add, ← smul_add, htel n]

end Papers.arxiv_2504_03560
