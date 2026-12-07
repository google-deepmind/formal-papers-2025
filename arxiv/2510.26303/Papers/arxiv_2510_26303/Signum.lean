module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beomhan Baek, Minhak Song, Chulhee Yun,
   "Implicit Bias of Per-sample Adam on Separable Data: Departure from the Full-batch Regime",
   arXiv:2510.26303 (v3), https://arxiv.org/abs/2510.26303. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2510_26303.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Papers.arxiv_2510_26303.TechnicalLemmas

/-!
# Implicit Bias of Mini-Batch Incremental Signum (`Inc-Signum`)

Formalization of the mini-batch `Inc-Signum` convergence and $\ell_\infty$-max-margin implicit
bias analysis from `arXiv:2510.26303v3`, proved completely under standard Lean axioms.

## Main declarations

- **Mini-batch partitioning helpers**: `incSignumBatch_card`, `incSignumBatch_periodic`,
  `incSignumBatch_mod`, `empGrad_eq_avg_incSignumBatchGrad`, `lOneNorm_incSignumBatchGrad_le`,
  `incSignumM_eq_sum`, `lInfNorm_incSignumW_sub_le`.
- **Descent & misalignment bounds**: `signumHessianConst`, `lemma_descent_inequality`,
  `signumBiasConst`, `lemma_ema_misalign`, `cor_descent_inequality`.
- **Convergence & implicit bias**: `prop_loss_converge`, `prop_unnormalized_margin`,
  `signumEps`, `signumEps_pos`, `thm_signum_eventually_sharp`, `thm_signum_eventually`,
  `thm_signum`.

## Source correspondence

Anchored to `arXiv:2510.26303v3` (`0_main_iclr2026.tex`, `1_appendix.tex`):
- Section 5 (`0_main_iclr2026.tex:429-451`) & Appendix G (`1_appendix.tex:837-1111`):
  `lemma:descent_inequality`, `lemma:ema_misalign`, `cor:descent_inequality`,
  `prop:loss_converge`, `prop:unnormalized_margin`, and Theorem `thm:signum`.

## Formalization Notes

In `prop:unnormalized_margin` (`1_appendix.tex:1056`), the printed inequality direction `\leq` is
reversed relative to the proof in lines 1076–1079; `prop_unnormalized_margin` below establishes
the true lower bound `\geq` (see `Papers/arxiv_2510_26303/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2510_26303

open Filter Topology
open scoped InnerProductSpace

/-! ### 1. Mini-Batch Partitioning and Recursion Helpers -/

private theorem l1DataRadius_nonneg {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : 0 ≤ l1DataRadius x :=
  (lOneNorm_nonneg (x ⟨0, NeZero.pos N⟩)).trans (lOneNorm_le_l1DataRadius x _)

private theorem one_sub_mul_geom_sum (r : ℝ) (n : ℕ) :
    (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private theorem sum_range_nat_real (m : ℕ) :
    ∑ k ∈ Finset.range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

/-- Each cyclic mini-batch $\mathcal{B}_t$ has exact cardinality $b$ when $b \mid N$. -/
theorem incSignumBatch_card {N b : ℕ} [NeZero N] (hb_dvd : b ∣ N) (t : ℕ) :
    (incSignumBatch N b t).card = b := by
  have hb_le : b ≤ N := Nat.le_of_dvd (NeZero.pos N) hb_dvd
  rw [incSignumBatch_def, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hi' : i < N := lt_of_lt_of_le (Finset.mem_range.mp hi) hb_le
  have hj' : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hb_le
  have hmod : (t * b + i) % N = (t * b + j) % N := by
    simpa [Fin.ext_iff, Fin.val_ofNat] using hij
  have hmeq : i ≡ j [MOD N] := Nat.ModEq.add_left_cancel' (t * b) hmod
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hmeq

/-- Cyclic mini-batches are periodic with period $m = N / b$. -/
theorem incSignumBatch_periodic {N b : ℕ} [NeZero N] (hb_dvd : b ∣ N) (t : ℕ) :
    incSignumBatch N b (t + N / b) = incSignumBatch N b t := by
  have hmb : N / b * b = N := Nat.div_mul_cancel hb_dvd
  rw [incSignumBatch_def, incSignumBatch_def]
  refine Finset.image_congr fun i _ ↦ Fin.ext ?_
  simp only [Fin.val_ofNat]; rw [add_mul, hmb, add_right_comm, Nat.add_mod_right]

/-- Reducing the iteration index modulo $m = N / b$ leaves the mini-batch unchanged. -/
theorem incSignumBatch_mod {N b : ℕ} [NeZero N] (hb_dvd : b ∣ N) (t : ℕ) :
    incSignumBatch N b t = incSignumBatch N b (t % (N / b)) := by
  have hmb : N / b * b = N := Nat.div_mul_cancel hb_dvd
  rw [incSignumBatch_def, incSignumBatch_def]
  refine Finset.image_congr fun i _ ↦ Fin.ext ?_
  simp only [Fin.val_ofNat]
  have hdecomp : t * b + i = (t % (N / b) * b + i) + (t / (N / b)) * N := by
    have hdiv := Nat.div_add_mod t (N / b)
    calc t * b + i = (N / b * (t / (N / b)) + t % (N / b)) * b + i := by rw [hdiv]
      _ = (t % (N / b) * b + i) + (t / (N / b)) * (N / b * b) := by ring
      _ = (t % (N / b) * b + i) + (t / (N / b)) * N := by rw [hmb]
  rw [hdecomp, Nat.add_mul_mod_self_right]

/-- The full-batch empirical gradient equals the average of the $N / b$ mini-batch gradients. -/
theorem empGrad_eq_avg_incSignumBatchGrad {N d b : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (hb_pos : 0 < b) (hb_dvd : b ∣ N)
    (w : EuclideanSpace ℝ (Fin d)) :
    empGrad ℓ x w =
      ((N / b : ℕ) : ℝ)⁻¹ • ∑ j : Fin (N / b), incSignumBatchGrad ℓ x b j.val w := by
  set m : ℕ := N / b
  have hmb : m * b = N := Nat.div_mul_cancel hb_dvd
  have hmem : ∀ (j : Fin m) (k : Fin N), k ∈ incSignumBatch N b j.val ↔ k.val / b = j.val := by
    intro j k; rw [incSignumBatch_def, Finset.mem_image]; constructor
    · rintro ⟨i, hi, rfl⟩
      have hi_lt : i < b := Finset.mem_range.mp hi
      have h1 : j.val * b + b ≤ m * b := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right b j.isLt
      have hlt : j.val * b + i < N := by omega
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
      rw [mul_comm j.val b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hi_lt, add_zero]
    · intro hdiv
      refine ⟨k.val % b, Finset.mem_range.mpr (Nat.mod_lt k.val hb_pos), Fin.ext ?_⟩
      simp only [Fin.val_ofNat]
      have hrec : j.val * b + k.val % b = k.val := by
        rw [← hdiv, mul_comm]; exact Nat.div_add_mod k.val b
      rw [hrec, Nat.mod_eq_of_lt k.isLt]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
      (fun j : Fin m ↦ incSignumBatch N b j.val) := fun j₁ _ j₂ _ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro k hk₁ hk₂
    exact hne (Fin.ext (by rw [← (hmem j₁ k).mp hk₁, (hmem j₂ k).mp hk₂]))
  have hunion : (Finset.univ : Finset (Fin m)).biUnion
      (fun j : Fin m ↦ incSignumBatch N b j.val) = Finset.univ := by
    ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hlt : k.val / b < m := by rw [Nat.div_lt_iff_lt_mul hb_pos, hmb]; exact k.isLt
    exact ⟨⟨k.val / b, hlt⟩, (hmem ⟨k.val / b, hlt⟩ k).mpr rfl⟩
  have hsum : ∑ j : Fin m, ∑ i ∈ incSignumBatch N b j.val, sampleGrad ℓ x i w =
      ∑ k : Fin N, sampleGrad ℓ x k w := by rw [← Finset.sum_biUnion hdisj, hunion]
  rw [empGrad_def]; simp_rw [incSignumBatchGrad_def]
  rw [← Finset.smul_sum, smul_smul, hsum]; congr 1
  have hcast : (N : ℝ) = (m : ℝ) * (b : ℝ) := by exact_mod_cast hmb.symm
  rw [hcast, mul_inv, mul_comm]

/-- Uniform $\ell_1$-norm upper bound on every mini-batch gradient in terms of
$\mathcal{G}(w)$. -/
theorem lOneNorm_incSignumBatchGrad_le {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (b t : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    lOneNorm (incSignumBatchGrad ℓ x b t w) ≤
      l1DataRadius x * ((N : ℝ) / b) * proxyFn ℓ x w := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hb_nn : (0 : ℝ) ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg b)
  rw [incSignumBatchGrad_def, lOneNorm_smul, abs_of_nonneg hb_nn]
  calc (b : ℝ)⁻¹ * lOneNorm (∑ i ∈ incSignumBatch N b t, sampleGrad ℓ x i w)
      ≤ (b : ℝ)⁻¹ * ∑ i ∈ incSignumBatch N b t, |ℓ.deriv ⟪w, x i⟫_ℝ| * lOneNorm (x i) :=
        mul_le_mul_of_nonneg_left ((lOneNorm_sum_le _ _).trans_eq
          (Finset.sum_congr rfl fun i _ ↦ by rw [sampleGrad_def, lOneNorm_smul])) hb_nn
    _ ≤ (b : ℝ)⁻¹ * ∑ i : Fin N, |ℓ.deriv ⟪w, x i⟫_ℝ| * l1DataRadius x :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (lOneNorm_le_l1DataRadius x i) (abs_nonneg _)).trans
          (Finset.sum_le_univ_sum_of_nonneg fun i ↦
            mul_nonneg (abs_nonneg _) (l1DataRadius_nonneg x))) hb_nn
    _ = l1DataRadius x * ((N : ℝ) / b) * proxyFn ℓ x w := by
        rw [proxyFn_eq_inv_mul_sum_abs, ← Finset.sum_mul]; field_simp [hN.ne']

/-- Closed-form exponential moving average expansion of the `Inc-Signum` momentum iterate. -/
theorem incSignumM_eq_sum {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β : ℝ) (b : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    incSignumM ℓ x η β b w₀ t =
      (1 - β) • ∑ τ ∈ Finset.range (t + 1),
        β ^ τ • incSignumBatchGrad ℓ x b (t - τ) (incSignumW ℓ x η β b w₀ (t - τ)) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [incSignumM_succ, ih, smul_comm, Finset.smul_sum, ← smul_add]; congr 1
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_smul, pow_succ', ← smul_smul, add_comm]
    congr 1; refine Finset.sum_congr rfl fun τ _ ↦ by rw [Nat.add_sub_add_right]

/-- Step-wise $\ell_\infty$ displacement bound for `Inc-Signum` weight iterates. -/
theorem lInfNorm_incSignumW_sub_le {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {η : ℕ → ℝ} (hη : ∀ s, 0 ≤ η s)
    (β : ℝ) (b : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (t τ : ℕ) (hτ : τ ≤ t) :
    lInfNorm (incSignumW ℓ x η β b w₀ t - incSignumW ℓ x η β b w₀ (t - τ)) ≤
      ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ') := by
  induction τ with
  | zero => simp
  | succ k ih =>
    have hstep : t - k = (t - (k + 1)) + 1 := by omega
    have hdiff : incSignumW ℓ x η β b w₀ (t - k) - incSignumW ℓ x η β b w₀ (t - (k + 1)) =
        -(η (t - (k + 1)) • entrySign (incSignumM ℓ x η β b w₀ (t - (k + 1)))) := by
      rw [hstep, incSignumW_succ]; abel
    have hnorm_step :
        lInfNorm (incSignumW ℓ x η β b w₀ (t - k) - incSignumW ℓ x η β b w₀ (t - (k + 1))) ≤
          η (t - (k + 1)) := by
      rw [hdiff, lInfNorm_neg, lInfNorm_smul, abs_of_nonneg (hη _)]
      simpa using mul_le_mul_of_nonneg_left (lInfNorm_entrySign_le_one _) (hη _)
    have hsplit : incSignumW ℓ x η β b w₀ t - incSignumW ℓ x η β b w₀ (t - (k + 1)) =
        (incSignumW ℓ x η β b w₀ t - incSignumW ℓ x η β b w₀ (t - k)) +
          (incSignumW ℓ x η β b w₀ (t - k) - incSignumW ℓ x η β b w₀ (t - (k + 1))) := by abel
    have hIcc : ∑ τ' ∈ Finset.Icc 1 (k + 1), η (t - τ') =
        (∑ τ' ∈ Finset.Icc 1 k, η (t - τ')) + η (t - (k + 1)) := by
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_comm]
    rw [hsplit, hIcc]
    exact (lInfNorm_add_le _ _).trans (add_le_add (ih (Nat.le_of_succ_le hτ)) hnorm_step)

private theorem lInfNorm_incSignumW_le_sum_range {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {η : ℕ → ℝ} (hη : ∀ s, 0 ≤ η s)
    (β : ℝ) (b : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    lInfNorm (incSignumW ℓ x η β b w₀ t) ≤ lInfNorm w₀ + ∑ τ ∈ Finset.range t, η τ := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [incSignumW_succ, Finset.sum_range_succ, sub_eq_add_neg]
    have hstep : lInfNorm (-(η k • entrySign (incSignumM ℓ x η β b w₀ k))) ≤ η k := by
      rw [lInfNorm_neg, lInfNorm_smul, abs_of_nonneg (hη k)]
      simpa using mul_le_mul_of_nonneg_left (lInfNorm_entrySign_le_one _) (hη k)
    linarith [lInfNorm_add_le (incSignumW ℓ x η β b w₀ k)
      (-(η k • entrySign (incSignumM ℓ x η β b w₀ k)))]

/-! ### 2. Descent Inequality (`lemma:descent_inequality`) -/

/-- Second-order smoothness constant $C_H = \frac{1}{2} D^2 e^{\eta_0 D}$ for `Inc-Signum`. -/
noncomputable def signumHessianConst {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (l1DataRadius x) ^ 2 * Real.exp (η 0 * l1DataRadius x)

theorem signumHessianConst_def {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) :
    signumHessianConst x η =
      (1 / 2 : ℝ) * (l1DataRadius x) ^ 2 * Real.exp (η 0 * l1DataRadius x) := by rfl

private theorem signumHessianConst_nonneg {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) : 0 ≤ signumHessianConst x η := by
  rw [signumHessianConst_def]; positivity

/-- One-step quadratic descent inequality for `Inc-Signum` iterates under a nonnegative
nonincreasing learning rate schedule. -/
theorem lemma_descent_inequality {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {η : ℕ → ℝ}
    (hη_nonneg : ∀ s, 0 ≤ η s) (hη_anti : Antitone η)
    (β : ℝ) (b : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    empLoss ℓ x (incSignumW ℓ x η β b w₀ (t + 1)) ≤
      empLoss ℓ x (incSignumW ℓ x η β b w₀ t) -
        η t * ⟪empGrad ℓ x (incSignumW ℓ x η β b w₀ t),
          entrySign (incSignumM ℓ x η β b w₀ t)⟫_ℝ +
        signumHessianConst x η * (η t) ^ 2 * proxyFn ℓ x (incSignumW ℓ x η β b w₀ t) := by
  set w := incSignumW ℓ x η β b w₀ t; set Δ := entrySign (incSignumM ℓ x η β b w₀ t)
  set h := η t; set D := l1DataRadius x
  set M := D ^ 2 * Real.exp (η 0 * D) * h ^ 2 * proxyFn ℓ x w
  let φ : ℝ → ℝ := fun s ↦ empLoss ℓ x (w - (s * h) • Δ)
  let φ' : ℝ → ℝ := fun s ↦
    (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv (⟪w, x i⟫_ℝ - s * (h * ⟪Δ, x i⟫_ℝ)) * (-(h * ⟪Δ, x i⟫_ℝ))
  let φ'' : ℝ → ℝ := fun s ↦
    (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv2 (⟪w, x i⟫_ℝ - s * (h * ⟪Δ, x i⟫_ℝ)) * (h * ⟪Δ, x i⟫_ℝ) ^ 2
  have haff : ∀ (i : Fin N) (s : ℝ),
      HasDerivAt (fun u : ℝ ↦ ⟪w, x i⟫_ℝ - u * (h * ⟪Δ, x i⟫_ℝ)) (-(h * ⟪Δ, x i⟫_ℝ)) s :=
    fun i s ↦ by
      simpa using (hasDerivAt_const s ⟪w, x i⟫_ℝ).fun_sub
        ((hasDerivAt_id s).mul_const (h * ⟪Δ, x i⟫_ℝ))
  have hφ_eq : φ = fun s ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.eval (⟪w, x i⟫_ℝ - s * (h * ⟪Δ, x i⟫_ℝ)) := funext fun s ↦ by
    dsimp [φ]; rw [empLoss_def]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [sampleLoss_def, inner_sub_left, real_inner_smul_left, mul_assoc]
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
    rw [hφ_eq]
    exact HasDerivAt.const_mul (N : ℝ)⁻¹ (HasDerivAt.fun_sum fun i _ ↦
      (ℓ.hasDerivAt_eval _).comp s (haff i s))
  have hφ'_deriv : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s := fun s ↦
    HasDerivAt.const_mul (N : ℝ)⁻¹ (HasDerivAt.fun_sum fun i _ ↦
      (((ℓ.hasDerivAt_deriv _).comp s (haff i s)).mul_const _).congr_deriv (by ring))
  have hφ''_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ'' s ≤ M := fun s hs ↦ by
    set u := w - (s * h) • Δ
    have hc_sq : ∀ i : Fin N, (h * ⟪Δ, x i⟫_ℝ) ^ 2 ≤ h ^ 2 * D ^ 2 := fun i ↦ by
      have habs : |⟪Δ, x i⟫_ℝ| ≤ D := (abs_inner_le_lInfNorm_mul_lOneNorm Δ (x i)).trans
        ((mul_le_mul (lInfNorm_entrySign_le_one _) (lOneNorm_le_l1DataRadius x i)
          (lOneNorm_nonneg _) zero_le_one).trans_eq (one_mul D))
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left
        ((sq_abs ⟪Δ, x i⟫_ℝ).symm ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg h)
    have hstep1 : φ'' s ≤ D ^ 2 * h ^ 2 * proxyFn ℓ x u := by
      dsimp [φ'']
      calc (N : ℝ)⁻¹ * ∑ i : Fin N,
            ℓ.deriv2 (⟪w, x i⟫_ℝ - s * (h * ⟪Δ, x i⟫_ℝ)) * (h * ⟪Δ, x i⟫_ℝ) ^ 2
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv2 ⟪u, x i⟫_ℝ * (h ^ 2 * D ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
              rw [show ⟪u, x i⟫_ℝ = ⟪w, x i⟫_ℝ - s * (h * ⟪Δ, x i⟫_ℝ) by
                dsimp [u]; rw [inner_sub_left, real_inner_smul_left, mul_assoc]]
              exact mul_le_mul_of_nonneg_left (hc_sq i) (ℓ.deriv2_pos _).le)
              (inv_nonneg.mpr (Nat.cast_nonneg N))
        _ = D ^ 2 * h ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv2 ⟪u, x i⟫_ℝ) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ D ^ 2 * h ^ 2 * proxyFn ℓ x u :=
            mul_le_mul_of_nonneg_left (lemma_proxy_c ℓ x u) (by positivity)
    have hdist : lInfNorm (u - w) ≤ η 0 := by
      rw [show u - w = -((s * h) • Δ) by dsimp [u]; abel, lInfNorm_neg, lInfNorm_smul,
        abs_of_nonneg (mul_nonneg hs.1 (hη_nonneg t))]
      calc s * h * lInfNorm Δ ≤ 1 * h * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hs.2 (hη_nonneg t))
              (lInfNorm_entrySign_le_one _) (lInfNorm_nonneg _) (by linarith [hη_nonneg t])
        _ ≤ η 0 := by simpa [h] using hη_anti (Nat.zero_le t)
    have hG_le : proxyFn ℓ x u ≤ Real.exp (η 0 * D) * proxyFn ℓ x w :=
      (proxyFn_le_exp_l1DataRadius_mul_lInfNorm ℓ x w u).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hdist
          (l1DataRadius_nonneg x)).trans_eq (mul_comm D (η 0)))) (proxyFn_pos ℓ x w).le)
    exact (hstep1.trans (mul_le_mul_of_nonneg_left hG_le (by positivity))).trans_eq
      (by dsimp [M]; ring)
  let ψ : ℝ → ℝ := fun s ↦ φ 0 + φ' 0 * s + (1 / 2 : ℝ) * M * s ^ 2 - φ s
  let ψ' : ℝ → ℝ := fun s ↦ φ' 0 + M * s - φ' s
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ φ 0 + φ' 0 * u) (φ' 0) s := by
      simpa using (hasDerivAt_const s (φ 0)).fun_add ((hasDerivAt_id s).const_mul (φ' 0))
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * M * u ^ 2) (M * s) s :=
      ((hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * M)).congr_deriv (by ring)
    exact (h1.fun_add h2).fun_sub (hφ_deriv s)
  have hψ'_deriv : ∀ s : ℝ, HasDerivAt ψ' (M - φ'' s) s := fun s ↦
    (by simpa using (hasDerivAt_const s (φ' 0)).fun_add ((hasDerivAt_id s).const_mul M) :
      HasDerivAt (fun u : ℝ ↦ φ' 0 + M * u) M s).fun_sub (hφ'_deriv s)
  have hψ'_mono : MonotoneOn ψ' (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ ↦ (hψ'_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ'_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hψ'_deriv s).deriv]; linarith [hφ''_le s (interior_subset hs)])
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hψ_deriv s).deriv]
        have h0 := hψ'_mono (Set.left_mem_Icc.mpr zero_le_one) (interior_subset hs)
          (interior_subset hs).1
        dsimp [ψ'] at h0 ⊢; linarith)
  have hψ1 : 0 ≤ ψ 1 := by
    have h0 := hψ_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_le_one
    dsimp [ψ] at h0 ⊢; linarith
  have hφ'0 : φ' 0 = -h * ⟪empGrad ℓ x w, Δ⟫_ℝ := by
    dsimp [φ']
    rw [empGrad_def, real_inner_smul_left, sum_inner, show -h * ((N : ℝ)⁻¹ * ∑ i : Fin N,
      ⟪sampleGrad ℓ x i w, Δ⟫_ℝ) = (N : ℝ)⁻¹ * ∑ i : Fin N, (-(h * ⟪sampleGrad ℓ x i w, Δ⟫_ℝ))
      by rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sampleGrad_def, real_inner_smul_left, real_inner_comm Δ (x i), zero_mul, sub_zero]; ring
  dsimp [ψ] at hψ1
  rw [show φ 0 = empLoss ℓ x w by dsimp [φ]; simp,
    show φ 1 = empLoss ℓ x (incSignumW ℓ x η β b w₀ (t + 1)) by
      dsimp [φ, w, Δ, h]; rw [incSignumW_succ, one_mul], hφ'0] at hψ1
  rw [signumHessianConst_def]; dsimp [M, D, h, w, Δ] at hψ1 ⊢; linarith

/-! ### 3. EMA Misalignment Bound (`lemma:ema_misalign`) -/

/-- Mini-batch periodic bias constant $C_0 = D \frac{N}{b} \left(\frac{N}{b} - 1\right)$
for `Inc-Signum`. Vanishes identically in the full-batch case $b = N$. -/
noncomputable def signumBiasConst {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (b : ℕ) : ℝ :=
  l1DataRadius x * ((N : ℝ) / b) * ((N : ℝ) / b - 1)

theorem signumBiasConst_def {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (b : ℕ) :
    signumBiasConst x b = l1DataRadius x * ((N : ℝ) / b) * ((N : ℝ) / b - 1) := by rfl

private theorem signumBiasConst_pos_of_lt {N d b : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hb_pos : 0 < b) (hb_dvd : b ∣ N) (hlt : b < N) :
    2 ≤ N / b ∧ ((N / b : ℕ) : ℝ) = (N : ℝ) / b ∧ 0 < signumBiasConst x b := by
  have hγ_pos : 0 < lInfMaxMargin x := lInfMaxMargin_pos_of_isLinearlySeparable hsep
  have hD_pos : 0 < l1DataRadius x := hγ_pos.trans_le (lInfMaxMargin_le_l1DataRadius x)
  have hb_rpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have hmb : N / b * b = N := Nat.div_mul_cancel hb_dvd
  have hm_ge2 : 2 ≤ N / b := by
    by_contra h
    have hm_le1 : N / b ≤ 1 := by omega
    have hN_le : N ≤ b := (hmb.symm.trans_le (Nat.mul_le_mul_right b hm_le1)).trans_eq (one_mul b)
    omega
  have hm_eq : ((N / b : ℕ) : ℝ) = (N : ℝ) / b := by
    rw [eq_div_iff hb_rpos.ne']; exact_mod_cast hmb
  have hm_rge2 : (2 : ℝ) ≤ ((N / b : ℕ) : ℝ) := by exact_mod_cast hm_ge2
  refine ⟨hm_ge2, hm_eq, ?_⟩
  rw [signumBiasConst_def, ← hm_eq]
  exact mul_pos (mul_pos hD_pos (by linarith)) (by linarith)

private theorem signumBiasConst_eq_zero_of_not_lt {N d b : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (hb_dvd : b ∣ N) (hnlt : ¬b < N) :
    b = N ∧ signumBiasConst x b = 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hb_eq : b = N := le_antisymm (Nat.le_of_dvd (NeZero.pos N) hb_dvd) (Nat.le_of_not_lt hnlt)
  refine ⟨hb_eq, ?_⟩
  rw [signumBiasConst_def, hb_eq, div_self hN_pos.ne', sub_self, mul_zero]

private theorem one_sub_pow_le_mul {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (k : ℕ) :
    1 - β ^ k ≤ (k : ℝ) * (1 - β) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hpow : β ^ n ≤ 1 := pow_le_one₀ hβ0 hβ1
    push_cast; rw [pow_succ]; nlinarith

private theorem abs_periodic_ema_diff_le {m : ℕ} (hm : 0 < m) {β : ℝ}
    (hβ_lo : 1 - ((m : ℝ))⁻¹ < β) (hβ_hi : β < 1) (t : ℕ) (j : Fin m) :
    |(1 - β) * ((∑ τ ∈ (Finset.range (t + 1)).filter (fun τ ↦ (t - τ) % m = j.val), β ^ τ) -
        (m : ℝ)⁻¹ * ∑ τ ∈ Finset.range (t + 1), β ^ τ)| ≤
      (((m : ℝ) - 1) / m) * (1 - β) + (2 / (m : ℝ)) * β ^ t := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hβ0 : 0 < β := by
    have : ((m : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm); linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ_hi
  set r : ℕ := (t + m - j.val) % m
  have hr_lt : r < m := Nat.mod_lt _ hm
  have hfilter_eq :
      (Finset.range (t + 1)).filter (fun τ ↦ (t - τ) % m = j.val) =
        (Finset.range (t + 1)).filter (fun τ ↦ τ % m = r) := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_range]; refine and_congr_right fun hτ ↦ ?_
    have hj_lt : j.val < m := j.isLt; constructor
    · intro hmod
      have hdiv := Nat.div_add_mod (t - τ) m; rw [hmod] at hdiv
      have hmul : m * ((t - τ) / m + 1) = m * ((t - τ) / m) + m := Nat.mul_succ m _
      have heq : t + m - j.val = m * ((t - τ) / m + 1) + τ := by omega
      dsimp [r]; rw [heq, Nat.mul_add_mod]
    · intro hmod
      have hdiv1 := Nat.div_add_mod τ m; rw [hmod] at hdiv1
      have hdiv2 : m * ((t + m - j.val) / m) + r = t + m - j.val := Nat.div_add_mod _ m
      have hq : τ / m + 1 ≤ (t + m - j.val) / m := by
        by_contra hlt; push Not at hlt
        have h2 := Nat.mul_le_mul_left m (Nat.lt_succ_iff.mp hlt); omega
      have hmul1 : m * ((t + m - j.val) / m - (τ / m + 1)) + m * (τ / m + 1) =
          m * ((t + m - j.val) / m) := by rw [← Nat.mul_add, Nat.sub_add_cancel hq]
      have hmul2 : m * (τ / m + 1) = m * (τ / m) + m := Nat.mul_succ m _
      have heq : t - τ = m * ((t + m - j.val) / m - (τ / m + 1)) + j.val := by omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
  set k_r : ℕ := (t + m - r) / m
  have himage_eq :
      (Finset.range (t + 1)).filter (fun τ ↦ τ % m = r) =
        (Finset.range k_r).image (fun k ↦ k * m + r) := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]; constructor
    · rintro ⟨hτ, hmod⟩
      refine ⟨τ / m, ?_, by rw [mul_comm, ← hmod]; exact Nat.div_add_mod τ m⟩
      have hdiv := Nat.div_add_mod τ m
      exact (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.succ_mul, mul_comm (τ / m) m]; omega)
    · rintro ⟨k, hk, rfl⟩
      have hle : (k + 1) * m ≤ t + m - r :=
        (Nat.mul_le_mul_right m hk).trans (Nat.div_mul_le_self _ _)
      have hmul : (k + 1) * m = k * m + m := Nat.succ_mul k m
      exact ⟨by omega, Nat.mul_add_mod_of_lt hr_lt⟩
  have hinj : Set.InjOn (fun k : ℕ ↦ k * m + r) (Finset.range k_r : Set ℕ) :=
    fun _ _ _ _ hab ↦ Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel hab)
  have hS_sum :
      ∑ τ ∈ (Finset.range (t + 1)).filter (fun τ ↦ (t - τ) % m = j.val), β ^ τ =
        β ^ r * ∑ k ∈ Finset.range k_r, (β ^ m) ^ k := by
    rw [hfilter_eq, himage_eq, Finset.sum_image hinj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add, mul_comm (β ^ r), mul_comm k m, pow_mul]
  set S_m : ℝ := ∑ k ∈ Finset.range m, β ^ k
  have hSm_mul : (1 - β) * S_m = 1 - β ^ m := one_sub_mul_geom_sum β m
  have hSm_pos : 0 < S_m := Finset.sum_pos (fun k _ ↦ pow_pos hβ0 k)
    (Finset.nonempty_range_iff.mpr hm.ne')
  set u : ℕ := m * k_r + r
  have hu_ge : t + 1 ≤ u := by
    have hdiv := Nat.div_add_mod (t + m - r) m; have hmod_lt := Nat.mod_lt (t + m - r) hm
    dsimp [u, k_r]; omega
  have hSr_closed :
      (1 - β) * (∑ τ ∈ (Finset.range (t + 1)).filter (fun τ ↦ (t - τ) % m = j.val), β ^ τ) =
        (β ^ r - β ^ u) / S_m := by
    rw [hS_sum, eq_div_iff hSm_pos.ne']
    have hgeom : (1 - β ^ m) * ∑ k ∈ Finset.range k_r, (β ^ m) ^ k = 1 - β ^ (m * k_r) := by
      rw [one_sub_mul_geom_sum, ← pow_mul]
    calc (1 - β) * (β ^ r * ∑ k ∈ Finset.range k_r, (β ^ m) ^ k) * S_m
        = β ^ r * (((1 - β) * S_m) * ∑ k ∈ Finset.range k_r, (β ^ m) ^ k) := by ring
      _ = β ^ r * (1 - β ^ (m * k_r)) := by rw [hSm_mul, hgeom]
      _ = β ^ r - β ^ u := by rw [mul_sub, mul_one, ← pow_add, add_comm r]
  have hfull_closed :
      (1 - β) * ((m : ℝ)⁻¹ * ∑ τ ∈ Finset.range (t + 1), β ^ τ) =
        (1 - β ^ (t + 1)) / (m : ℝ) := by
    rw [← mul_assoc, mul_comm (1 - β) (m : ℝ)⁻¹, mul_assoc, one_sub_mul_geom_sum, div_eq_inv_mul]
  have hdecomp :
      (1 - β) * ((∑ τ ∈ (Finset.range (t + 1)).filter (fun τ ↦ (t - τ) % m = j.val), β ^ τ) -
          (m : ℝ)⁻¹ * ∑ τ ∈ Finset.range (t + 1), β ^ τ) =
        ((m : ℝ) * β ^ r - S_m) / ((m : ℝ) * S_m) + (β ^ (t + 1) / (m : ℝ) - β ^ u / S_m) := by
    rw [mul_sub, hSr_closed, hfull_closed]; field_simp [hSm_pos.ne', hm_pos.ne']; ring
  have hm_sub_Sm : (m : ℝ) - S_m ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2) * (1 - β) := by
    rw [show (m : ℝ) - S_m = ∑ k ∈ Finset.range m, (1 - β ^ k) by
      rw [Finset.sum_sub_distrib]; simp [S_m]]
    calc ∑ k ∈ Finset.range m, (1 - β ^ k)
        ≤ ∑ k ∈ Finset.range m, (k : ℝ) * (1 - β) :=
          Finset.sum_le_sum fun k _ ↦ one_sub_pow_le_mul hβ0.le hβ_hi.le k
      _ = ((m : ℝ) * ((m : ℝ) - 1) / 2) * (1 - β) := by
          rw [← Finset.sum_mul, sum_range_nat_real]
  have hSm_sub_m : S_m - (m : ℝ) * β ^ (m - 1) ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2) * (1 - β) := by
    rw [show S_m - (m : ℝ) * β ^ (m - 1) = ∑ k ∈ Finset.range m, (β ^ k - β ^ (m - 1)) by
      rw [Finset.sum_sub_distrib]; simp [S_m]]
    calc ∑ k ∈ Finset.range m, (β ^ k - β ^ (m - 1))
        ≤ ∑ k ∈ Finset.range m, ((m - 1 - k : ℕ) : ℝ) * (1 - β) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk_lt : k < m := Finset.mem_range.mp hk
            rw [show β ^ k - β ^ (m - 1) = β ^ k * (1 - β ^ (m - 1 - k)) by
              rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (by omega)]]
            have h1 := one_sub_pow_le_mul hβ0.le hβ_hi.le (m - 1 - k)
            have h2 : β ^ k ≤ 1 := pow_le_one₀ hβ0.le hβ_hi.le
            have h3 : 0 ≤ 1 - β ^ (m - 1 - k) := sub_nonneg.mpr (pow_le_one₀ hβ0.le hβ_hi.le)
            nlinarith
      _ = ((m : ℝ) * ((m : ℝ) - 1) / 2) * (1 - β) := by
          rw [← Finset.sum_mul, Finset.sum_range_reflect (fun k : ℕ ↦ (k : ℝ)) m,
            sum_range_nat_real]
  have hSm_ge_half : (m : ℝ) / 2 ≤ S_m := by
    have hm1β : (m : ℝ) * (1 - β) < 1 := by
      have h2 := mul_lt_mul_of_pos_left (show 1 - β < (m : ℝ)⁻¹ by linarith) hm_pos
      rwa [mul_inv_cancel₀ hm_pos.ne'] at h2
    have hmul : ((m : ℝ) * ((m : ℝ) - 1) / 2) * (1 - β) ≤ (m : ℝ) / 2 := by
      rw [show ((m : ℝ) * ((m : ℝ) - 1) / 2) * (1 - β) =
        ((m : ℝ) / 2) * (((m : ℝ) - 1) * (1 - β)) by ring]; nlinarith
    linarith
  have hnum_abs : |(m : ℝ) * β ^ r - S_m| ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2) * (1 - β) := by
    have hr1 : β ^ r ≤ 1 := pow_le_one₀ hβ0.le hβ_hi.le
    have hr2 : β ^ (m - 1) ≤ β ^ r := pow_le_pow_of_le_one hβ0.le hβ_hi.le (by omega)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hP_le : |((m : ℝ) * β ^ r - S_m) / ((m : ℝ) * S_m)| ≤ (((m : ℝ) - 1) / m) * (1 - β) := by
    rw [abs_div, abs_of_pos (mul_pos hm_pos hSm_pos)]
    have hm1_le : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
    refine (div_le_div₀ (by positivity) hnum_abs (by positivity)
      (mul_le_mul_of_nonneg_left hSm_ge_half hm_pos.le)).trans_eq ?_
    field_simp [hm_pos.ne']
  have hT_le : |β ^ (t + 1) / (m : ℝ) - β ^ u / S_m| ≤ (2 / (m : ℝ)) * β ^ t := by
    have hβ_t1 : β ^ (t + 1) ≤ β ^ t := pow_le_pow_of_le_one hβ0.le hβ_hi.le (Nat.le_succ t)
    have hβ_u : β ^ u ≤ β ^ t :=
      pow_le_pow_of_le_one hβ0.le hβ_hi.le ((Nat.le_succ t).trans hu_ge)
    have hA_nn : 0 ≤ β ^ (t + 1) / (m : ℝ) := div_nonneg (pow_nonneg hβ0.le _) hm_pos.le
    have hB_nn : 0 ≤ β ^ u / S_m := div_nonneg (pow_nonneg hβ0.le _) hSm_pos.le
    have hA_le : β ^ (t + 1) / (m : ℝ) ≤ (2 / (m : ℝ)) * β ^ t := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hβ0.le t]) hm_pos.le
    have hB_le : β ^ u / S_m ≤ (2 / (m : ℝ)) * β ^ t :=
      (div_le_div₀ (pow_nonneg hβ0.le t) hβ_u (by positivity) hSm_ge_half).trans_eq
        (by field_simp [hm_pos.ne'])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hdecomp]; exact (abs_add_le _ _).trans (add_le_add hP_le hT_le)

/-- Exponential moving average misalignment bound for `Inc-Signum`: the $\ell_1$-error
$\|m_t - \nabla \mathcal{L}(w_t)\|_1$ splits into the mini-batch periodic bias term
$(1 - \beta) C_0 \mathcal{G}(w_t)$, a vanishing step-size term $C_1 \eta_t \mathcal{G}(w_t)$,
and an exponentially decaying initialization term $C_2 \beta^t \mathcal{G}(w_t)$. -/
theorem lemma_ema_misalign {N d b : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (hb_pos : 0 < b) (hb_dvd : b ∣ N)
    {η : ℕ → ℝ} (hη : IsAdmissibleLR η) {β : ℝ}
    (hβ_lo : ((N : ℝ) - b) / N < β) (hβ_hi : β < 1) :
    ∃ t₀ : ℕ, ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (w₀ : EuclideanSpace ℝ (Fin d)), ∀ t ≥ t₀,
        lOneNorm (incSignumM ℓ x η β b w₀ t - empGrad ℓ x (incSignumW ℓ x η β b w₀ t)) ≤
          ((1 - β) * signumBiasConst x b + C₁ * η t + C₂ * β ^ t) *
            proxyFn ℓ x (incSignumW ℓ x η β b w₀ t) := by
  rw [isAdmissibleLR_def] at hη; obtain ⟨hη_pos, _, _, _, hη_ema⟩ := hη
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hb_rpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  set m : ℕ := N / b; have hmb : m * b = N := Nat.div_mul_cancel hb_dvd
  have hm_pos_nat : 0 < m := Nat.pos_of_ne_zero fun h ↦ NeZero.ne N (by rw [← hmb, h, zero_mul])
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos_nat
  have hm_eq : (m : ℝ) = (N : ℝ) / b := by rw [eq_div_iff hb_rpos.ne']; exact_mod_cast hmb
  have hβ_m : 1 - (m : ℝ)⁻¹ < β := by
    have hrew : ((N : ℝ) - b) / N = 1 - (m : ℝ)⁻¹ := by
      rw [hm_eq]; field_simp [hN_pos.ne', hb_rpos.ne']
    rwa [← hrew]
  have hβ_pos : 0 < β := by
    have : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm_pos_nat); linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ_hi
  set D : ℝ := l1DataRadius x; have hD_nn : 0 ≤ D := l1DataRadius_nonneg x
  obtain ⟨t₁, c₂, hc₂_pos, hc₂_bound⟩ := hη_ema β ⟨hβ_pos, hβ_hi⟩ (D + 1) (by linarith)
  set C₁ : ℝ := (1 - β) * D * ((N : ℝ) / b) * c₂ + 1
  set C₂ : ℝ := 2 * D * (m : ℝ) + β * D + 1
  refine ⟨t₁, C₁, C₂, by positivity, by positivity, fun w₀ t ht ↦ ?_⟩
  set w := incSignumW ℓ x η β b w₀
  let A_vec := (1 - β) • ∑ τ ∈ Finset.range (t + 1),
    β ^ τ • (incSignumBatchGrad ℓ x b (t - τ) (w (t - τ)) -
      incSignumBatchGrad ℓ x b (t - τ) (w t))
  let B_vec := (1 - β) • ∑ τ ∈ Finset.range (t + 1),
    β ^ τ • (incSignumBatchGrad ℓ x b (t - τ) (w t) - empGrad ℓ x (w t))
  let C_vec := β ^ (t + 1) • empGrad ℓ x (w t)
  have hdecomp : incSignumM ℓ x η β b w₀ t - empGrad ℓ x (w t) = A_vec + B_vec - C_vec := by
    have hgrad_id : empGrad ℓ x (w t) =
        (1 - β) • (∑ τ ∈ Finset.range (t + 1), β ^ τ • empGrad ℓ x (w t)) + C_vec := by
      dsimp [C_vec]
      rw [← Finset.sum_smul, smul_smul, one_sub_mul_geom_sum, ← add_smul, sub_add_cancel,
        one_smul]
    rw [incSignumM_eq_sum]
    change (1 - β) • ∑ τ ∈ Finset.range (t + 1),
        β ^ τ • incSignumBatchGrad ℓ x b (t - τ) (w (t - τ)) - empGrad ℓ x (w t) =
      A_vec + B_vec - C_vec
    nth_rw 1 [hgrad_id]; dsimp [A_vec, B_vec]
    simp_rw [smul_sub, Finset.sum_sub_distrib, smul_sub]; abel
  have htri : lOneNorm (incSignumM ℓ x η β b w₀ t - empGrad ℓ x (w t)) ≤
      lOneNorm A_vec + lOneNorm B_vec + lOneNorm C_vec := by
    rw [hdecomp, sub_eq_add_neg]
    calc lOneNorm (A_vec + B_vec + -C_vec)
        ≤ lOneNorm (A_vec + B_vec) + lOneNorm (-C_vec) := lOneNorm_add_le _ _
      _ ≤ lOneNorm A_vec + lOneNorm B_vec + lOneNorm C_vec := by
          rw [lOneNorm_neg]; linarith [lOneNorm_add_le A_vec B_vec]
  -- Term (A): weight movement
  have hA_le : lOneNorm A_vec ≤
      (1 - β) * D * ((N : ℝ) / b) * c₂ * η t * proxyFn ℓ x (w t) := by
    have hterm : ∀ τ ∈ Finset.range (t + 1),
        lOneNorm (incSignumBatchGrad ℓ x b (t - τ) (w (t - τ)) -
            incSignumBatchGrad ℓ x b (t - τ) (w t)) ≤
          D * ((N : ℝ) / b) * proxyFn ℓ x (w t) *
            (Real.exp ((D + 1) * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ')) - 1) := fun τ hτ ↦ by
      have hτ_le : τ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ)
      set E := Real.exp ((D + 1) * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ')) - 1
      have hS_nn : 0 ≤ ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ') :=
        Finset.sum_nonneg fun _ _ ↦ (hη_pos _).le
      have hE_nn : 0 ≤ E := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by linarith) hS_nn))
      have hsub : incSignumBatchGrad ℓ x b (t - τ) (w (t - τ)) -
            incSignumBatchGrad ℓ x b (t - τ) (w t) =
          (b : ℝ)⁻¹ • ∑ i ∈ incSignumBatch N b (t - τ),
            (ℓ.deriv ⟪w (t - τ), x i⟫_ℝ - ℓ.deriv ⟪w t, x i⟫_ℝ) • x i := by
        rw [incSignumBatchGrad_def, incSignumBatchGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]
        exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by
          rw [sampleGrad_def, sampleGrad_def, ← sub_smul])
      have hratio : ∀ i : Fin N,
          |ℓ.deriv ⟪w (t - τ), x i⟫_ℝ - ℓ.deriv ⟪w t, x i⟫_ℝ| ≤
            |ℓ.deriv ⟪w t, x i⟫_ℝ| * E := fun i ↦ by
        rw [show ℓ.deriv ⟪w (t - τ), x i⟫_ℝ - ℓ.deriv ⟪w t, x i⟫_ℝ =
          ℓ.deriv ⟪w t, x i⟫_ℝ * (ℓ.deriv ⟪w (t - τ), x i⟫_ℝ / ℓ.deriv ⟪w t, x i⟫_ℝ - 1) by
          field_simp [(ℓ.deriv_neg _).ne], abs_mul]
        refine mul_le_mul_of_nonneg_left ((lemma_losses_prop ℓ _ _).trans ?_) (abs_nonneg _)
        dsimp [E]; gcongr
        calc |⟪w (t - τ), x i⟫_ℝ - ⟪w t, x i⟫_ℝ|
            = |⟪w t - w (t - τ), x i⟫_ℝ| := by
              rw [← inner_sub_left, ← neg_sub (w t), inner_neg_left, abs_neg]
          _ ≤ lInfNorm (w t - w (t - τ)) * lOneNorm (x i) :=
              abs_inner_le_lInfNorm_mul_lOneNorm _ _
          _ ≤ (∑ τ' ∈ Finset.Icc 1 τ, η (t - τ')) * D :=
              mul_le_mul (lInfNorm_incSignumW_sub_le ℓ x (fun s ↦ (hη_pos s).le) β b w₀ t τ hτ_le)
                (lOneNorm_le_l1DataRadius x i) (lOneNorm_nonneg _) hS_nn
          _ ≤ (D + 1) * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ') := by nlinarith
      rw [hsub, lOneNorm_smul, abs_of_pos (inv_pos.mpr hb_rpos)]
      calc (b : ℝ)⁻¹ * lOneNorm (∑ i ∈ incSignumBatch N b (t - τ),
              (ℓ.deriv ⟪w (t - τ), x i⟫_ℝ - ℓ.deriv ⟪w t, x i⟫_ℝ) • x i)
          ≤ (b : ℝ)⁻¹ * ∑ i ∈ incSignumBatch N b (t - τ), (|ℓ.deriv ⟪w t, x i⟫_ℝ| * E) * D :=
            mul_le_mul_of_nonneg_left ((lOneNorm_sum_le _ _).trans
              (Finset.sum_le_sum fun i _ ↦ by
                rw [lOneNorm_smul]
                exact mul_le_mul (hratio i) (lOneNorm_le_l1DataRadius x i) (lOneNorm_nonneg _)
                  (mul_nonneg (abs_nonneg _) hE_nn))) (inv_pos.mpr hb_rpos).le
        _ ≤ (b : ℝ)⁻¹ * ∑ i : Fin N, (|ℓ.deriv ⟪w t, x i⟫_ℝ| * E) * D :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun i ↦
              mul_nonneg (mul_nonneg (abs_nonneg _) hE_nn) hD_nn) (inv_pos.mpr hb_rpos).le
        _ = D * ((N : ℝ) / b) * proxyFn ℓ x (w t) * E := by
            rw [proxyFn_eq_inv_mul_sum_abs]; simp_rw [mul_assoc, ← Finset.sum_mul]
            field_simp [hN_pos.ne', hb_rpos.ne']
    dsimp [A_vec]; rw [lOneNorm_smul, abs_of_pos h1β]
    calc (1 - β) * lOneNorm (∑ τ ∈ Finset.range (t + 1),
            β ^ τ • (incSignumBatchGrad ℓ x b (t - τ) (w (t - τ)) -
              incSignumBatchGrad ℓ x b (t - τ) (w t)))
        ≤ (1 - β) * ∑ τ ∈ Finset.range (t + 1),
            β ^ τ * (D * ((N : ℝ) / b) * proxyFn ℓ x (w t) *
              (Real.exp ((D + 1) * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ')) - 1)) :=
          mul_le_mul_of_nonneg_left ((lOneNorm_sum_le _ _).trans
            (Finset.sum_le_sum fun τ hτ ↦ by
              rw [lOneNorm_smul, abs_of_pos (pow_pos hβ_pos τ)]
              exact mul_le_mul_of_nonneg_left (hterm τ hτ) (pow_nonneg hβ_pos.le τ))) h1β.le
      _ = (1 - β) * D * ((N : ℝ) / b) * proxyFn ℓ x (w t) *
            ∑ τ ∈ Finset.range (t + 1),
              β ^ τ * (Real.exp ((D + 1) * ∑ τ' ∈ Finset.Icc 1 τ, η (t - τ')) - 1) := by
          rw [Finset.mul_sum]; simp_rw [← mul_assoc]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (1 - β) * D * ((N : ℝ) / b) * proxyFn ℓ x (w t) * (c₂ * η t) :=
          mul_le_mul_of_nonneg_left (hc₂_bound t ht)
            (mul_nonneg (mul_nonneg (mul_nonneg h1β.le hD_nn) (div_nonneg hN_pos.le hb_rpos.le))
              (proxyFn_pos ℓ x (w t)).le)
      _ = (1 - β) * D * ((N : ℝ) / b) * c₂ * η t * proxyFn ℓ x (w t) := by ring
  -- Term (B): mini-batch periodic oscillation
  have hB_le : lOneNorm B_vec ≤
      ((1 - β) * signumBiasConst x b + 2 * D * (m : ℝ) * β ^ t) * proxyFn ℓ x (w t) := by
    let g : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦ incSignumBatchGrad ℓ x b j.val (w t)
    let coef : Fin m → ℝ := fun j ↦
      (1 - β) * ((∑ τ ∈ (Finset.range (t + 1)).filter (fun τ ↦ (t - τ) % m = j.val), β ^ τ) -
        (m : ℝ)⁻¹ * ∑ τ ∈ Finset.range (t + 1), β ^ τ)
    have hB_eq : B_vec = ∑ j : Fin m, coef j • g j := by
      have hgrad : empGrad ℓ x (w t) = (m : ℝ)⁻¹ • ∑ j : Fin m, g j :=
        empGrad_eq_avg_incSignumBatchGrad ℓ x hb_pos hb_dvd (w t)
      have hbatch_mod : ∀ τ : ℕ,
          incSignumBatchGrad ℓ x b (t - τ) (w t) = g ⟨(t - τ) % m, Nat.mod_lt _ hm_pos_nat⟩ :=
        fun τ ↦ by
          dsimp [g]
          rw [incSignumBatchGrad_def, incSignumBatchGrad_def, incSignumBatch_mod hb_dvd]
      have hfib : ∑ τ ∈ Finset.range (t + 1),
            β ^ τ • incSignumBatchGrad ℓ x b (t - τ) (w t) =
          ∑ j : Fin m,
            (∑ τ ∈ (Finset.range (t + 1)).filter (fun τ ↦ (t - τ) % m = j.val), β ^ τ) • g j := by
        rw [Finset.sum_congr rfl fun τ _ ↦ by rw [hbatch_mod τ]]
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun τ ↦ (⟨(t - τ) % m, Nat.mod_lt _ hm_pos_nat⟩ : Fin m))
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr (by ext τ; simp [Fin.ext_iff]) fun τ hτ ↦ ?_
        rw [show (⟨(t - τ) % m, Nat.mod_lt _ hm_pos_nat⟩ : Fin m) = j from
          Fin.ext (Finset.mem_filter.mp hτ).2]
      dsimp [B_vec, coef]
      simp_rw [smul_sub, Finset.sum_sub_distrib, hfib, ← Finset.sum_smul, hgrad,
        smul_smul, Finset.smul_sum, smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [smul_smul, smul_smul, ← sub_smul, ← mul_sub, mul_comm _ (m : ℝ)⁻¹]
    rw [hB_eq]
    calc lOneNorm (∑ j : Fin m, coef j • g j)
        ≤ ∑ _j : Fin m, ((((m : ℝ) - 1) / m) * (1 - β) + (2 / (m : ℝ)) * β ^ t) *
            (D * (m : ℝ) * proxyFn ℓ x (w t)) :=
          (lOneNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [lOneNorm_smul]
            have hm1_le : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos_nat
            have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
            exact mul_le_mul (abs_periodic_ema_diff_le hm_pos_nat hβ_m hβ_hi t j)
              (by simpa [g, D, hm_eq] using lOneNorm_incSignumBatchGrad_le ℓ x b j.val (w t))
              (lOneNorm_nonneg _) (by positivity))
      _ = ((1 - β) * signumBiasConst x b + 2 * D * (m : ℝ) * β ^ t) * proxyFn ℓ x (w t) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            signumBiasConst_def, ← hm_eq]; dsimp [D]; field_simp [hm_pos.ne']
  -- Term (C): initial zero-momentum bias
  have hC_le : lOneNorm C_vec ≤ β * D * β ^ t * proxyFn ℓ x (w t) := by
    dsimp [C_vec]; rw [lOneNorm_smul, abs_of_pos (pow_pos hβ_pos (t + 1)), pow_succ']
    exact (mul_le_mul_of_nonneg_left (lOneNorm_empGrad_le_l1DataRadius_mul_proxyFn ℓ x (w t))
      (by positivity)).trans_eq (by ring)
  have hηt_nn : 0 ≤ η t * proxyFn ℓ x (w t) := mul_nonneg (hη_pos t).le (proxyFn_pos ℓ x (w t)).le
  have hβt_nn : 0 ≤ β ^ t * proxyFn ℓ x (w t) :=
    mul_nonneg (pow_nonneg hβ_pos.le t) (proxyFn_pos ℓ x (w t)).le
  dsimp [C₁, C₂, w] at htri hA_le hB_le hC_le ⊢; linarith

/-! ### 4. Descent Corollary, Loss Convergence, and Unnormalized Margin -/

/-- Combined one-step empirical loss descent inequality for `Inc-Signum` incorporating the
EMA misalignment bound. -/
theorem cor_descent_inequality {N d b : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (hb_pos : 0 < b) (hb_dvd : b ∣ N)
    {η : ℕ → ℝ} (hη : IsAdmissibleLR η) {β : ℝ}
    (hβ_lo : ((N : ℝ) - b) / N < β) (hβ_hi : β < 1) :
    ∃ t₀ : ℕ, ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (w₀ : EuclideanSpace ℝ (Fin d)), ∀ t ≥ t₀,
        empLoss ℓ x (incSignumW ℓ x η β b w₀ (t + 1)) ≤
          empLoss ℓ x (incSignumW ℓ x η β b w₀ t) -
            η t * (lInfMaxMargin x - 2 * (1 - β) * signumBiasConst x b -
              (2 * C₁ + signumHessianConst x η) * η t - 2 * C₂ * β ^ t) *
            proxyFn ℓ x (incSignumW ℓ x η β b w₀ t) := by
  obtain ⟨t₀, C₁, C₂, hC₁, hC₂, hema⟩ := lemma_ema_misalign ℓ x hb_pos hb_dvd hη hβ_lo hβ_hi
  rw [isAdmissibleLR_def] at hη; obtain ⟨hη_pos, hη_anti, _, _, _⟩ := hη
  refine ⟨t₀, C₁, C₂, hC₁, hC₂, fun w₀ t ht ↦ ?_⟩
  set w := incSignumW ℓ x η β b w₀ t; set m := incSignumM ℓ x η β b w₀ t
  set g := empGrad ℓ x w; set e := m - g; set Δ := entrySign m
  have hinner_ge : lInfMaxMargin x * proxyFn ℓ x w - 2 * lOneNorm e ≤ ⟪g, Δ⟫_ℝ := by
    have h1 : ⟪g, Δ⟫_ℝ = lOneNorm m - ⟪e, Δ⟫_ℝ := by
      rw [show g = m - e by dsimp [e]; abel, inner_sub_left, inner_entrySign_eq_lOneNorm]
    have h2 : ⟪e, Δ⟫_ℝ ≤ lOneNorm e := by
      calc ⟪e, Δ⟫_ℝ = ⟪Δ, e⟫_ℝ := real_inner_comm Δ e
        _ ≤ lInfNorm Δ * lOneNorm e :=
            (le_abs_self _).trans (abs_inner_le_lInfNorm_mul_lOneNorm _ _)
        _ ≤ lOneNorm e := by
            simpa using mul_le_mul_of_nonneg_right
              (lInfNorm_entrySign_le_one m) (lOneNorm_nonneg e)
    have h3 : lOneNorm g - lOneNorm e ≤ lOneNorm m := by
      have hle := lOneNorm_add_le m (-e)
      rw [show m + -e = g by dsimp [e]; abel, lOneNorm_neg] at hle; linarith
    linarith [lInfMaxMargin_mul_proxyFn_le_lOneNorm_empGrad ℓ x w]
  have hdesc := lemma_descent_inequality ℓ x (fun s ↦ (hη_pos s).le) hη_anti β b w₀ t
  have hmul1 := mul_le_mul_of_nonneg_left hinner_ge (hη_pos t).le
  have hmul2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hema w₀ t ht) zero_le_two) (hη_pos t).le
  dsimp [w, m, g, e, Δ] at hdesc hmul1 hmul2 ⊢; linarith

private theorem beta_bounds_of_signum_cond {N d b : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hb_pos : 0 < b) (hb_dvd : b ∣ N) {β : ℝ}
    (hβ : if b < N then
        1 - lInfMaxMargin x / (4 * signumBiasConst x b) < β ∧ β < 1
      else 0 < β ∧ β < 1) :
    ((N : ℝ) - b) / N < β ∧ β < 1 ∧
      2 * signumBiasConst x b * (1 - β) < lInfMaxMargin x / 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hb_rpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have hγ_pos : 0 < lInfMaxMargin x := lInfMaxMargin_pos_of_isLinearlySeparable hsep
  have hγ_le_D : lInfMaxMargin x ≤ l1DataRadius x := lInfMaxMargin_le_l1DataRadius x
  by_cases hlt : b < N
  · simp only [hlt, ↓reduceIte] at hβ
    obtain ⟨hm_ge2, hm_eq, hC0_pos⟩ := signumBiasConst_pos_of_lt hsep hb_pos hb_dvd hlt
    set m : ℕ := N / b
    have hm_rge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
    have h1β_lt : 1 - β < lInfMaxMargin x / (4 * signumBiasConst x b) := by linarith [hβ.1]
    have h2C0 : 2 * signumBiasConst x b * (1 - β) < lInfMaxMargin x / 2 :=
      (mul_lt_mul_of_pos_left h1β_lt (by linarith)).trans_eq
        (by field_simp [hC0_pos.ne']; ring)
    have hβ_lo : ((N : ℝ) - b) / N < β := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have h1 : lInfMaxMargin x / (4 * signumBiasConst x b) ≤ (m : ℝ)⁻¹ := by
        rw [div_le_iff₀ (by linarith), signumBiasConst_def, ← hm_eq]
        have hcancel : (m : ℝ)⁻¹ * (4 * (l1DataRadius x * (m : ℝ) * ((m : ℝ) - 1))) =
            4 * ((m : ℝ) - 1) * l1DataRadius x := by field_simp [hm_pos.ne']
        rw [hcancel]; nlinarith
      have hrew : ((N : ℝ) - b) / N = 1 - (m : ℝ)⁻¹ := by
        have hmb_r : (m : ℝ) * (b : ℝ) = N := by exact_mod_cast Nat.div_mul_cancel hb_dvd
        field_simp [hN_pos.ne', hb_rpos.ne', hm_pos.ne']
        linarith
      linarith
    exact ⟨hβ_lo, hβ.2, h2C0⟩
  · simp only [hlt, ↓reduceIte] at hβ
    obtain ⟨hb_eq, hC0⟩ := signumBiasConst_eq_zero_of_not_lt x hb_dvd hlt
    rw [show ((N : ℝ) - b) / N = 0 by rw [hb_eq, sub_self, zero_div], hC0]
    exact ⟨hβ.1, hβ.2, by linarith⟩

/-- Empirical risk of `Inc-Signum` converges to $0$ when momentum is sufficiently close to $1$
for any mini-batch size $b \mid N$. -/
theorem prop_loss_converge {N d b : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hb_pos : 0 < b) (hb_dvd : b ∣ N)
    {η : ℕ → ℝ} (hη : IsAdmissibleLR η) {β : ℝ}
    (hβ : if b < N then
        1 - lInfMaxMargin x / (4 * signumBiasConst x b) < β ∧ β < 1
      else 0 < β ∧ β < 1)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t ↦ empLoss ℓ x (incSignumW ℓ x η β b w₀ t)) atTop (𝓝 0) := by
  obtain ⟨hβ_lo, hβ_hi, h2C0⟩ := beta_bounds_of_signum_cond hsep hb_pos hb_dvd hβ
  have hβ_pos : 0 < β := by
    have hb_le : (b : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd (NeZero.pos N) hb_dvd
    linarith [div_nonneg (sub_nonneg.mpr hb_le) (Nat.cast_nonneg (α := ℝ) N)]
  obtain ⟨t₀, C₁, C₂, hC₁, hC₂, hdesc⟩ :=
    cor_descent_inequality ℓ x hb_pos hb_dvd hη hβ_lo hβ_hi
  rw [isAdmissibleLR_def] at hη; obtain ⟨hη_pos, _, hη_div, hη_zero, _⟩ := hη
  have hγ_pos : 0 < lInfMaxMargin x := lInfMaxMargin_pos_of_isLinearlySeparable hsep
  have herr_zero :
      Tendsto (fun t : ℕ ↦ (2 * C₁ + signumHessianConst x η) * η t + 2 * C₂ * β ^ t)
        atTop (𝓝 0) := by
    simpa using (hη_zero.const_mul (2 * C₁ + signumHessianConst x η)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ_pos.le hβ_hi).const_mul (2 * C₂))
  obtain ⟨t₁', ht₁'⟩ := eventually_atTop.mp (herr_zero.eventually
    (Iio_mem_nhds (show 0 < lInfMaxMargin x / 4 by linarith)))
  set t₁ : ℕ := max t₀ t₁'; set w := incSignumW ℓ x η β b w₀
  have hstep : ∀ t ≥ t₁,
      (lInfMaxMargin x / 4) * η t * proxyFn ℓ x (w t) ≤
        empLoss ℓ x (w t) - empLoss ℓ x (w (t + 1)) := fun t ht ↦ by
    have h1 := hdesc w₀ t (le_trans (le_max_left _ _) ht)
    have h2 := ht₁' t (le_trans (le_max_right _ _) ht)
    have hmul := mul_le_mul_of_nonneg_right
      (show lInfMaxMargin x / 4 ≤ lInfMaxMargin x - 2 * (1 - β) * signumBiasConst x b -
        (2 * C₁ + signumHessianConst x η) * η t - 2 * C₂ * β ^ t by linarith)
      (mul_nonneg (hη_pos t).le (proxyFn_pos ℓ x (w t)).le)
    dsimp [w] at h1 ⊢; linarith
  have hanti : ∀ {s t : ℕ}, t₁ ≤ s → s ≤ t → empLoss ℓ x (w t) ≤ empLoss ℓ x (w s) := by
    intro s t hs hst
    induction t, hst using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have h1 := hstep k (hs.trans hk)
      have hnn : 0 ≤ (lInfMaxMargin x / 4) * η k * proxyFn ℓ x (w k) := by
        have := hη_pos k; have := proxyFn_pos ℓ x (w k); positivity
      linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set δ : ℝ := min (ε / 2) (1 / (4 * (N : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hex : ∃ T ≥ t₁, proxyFn ℓ x (w T) < δ := by
    by_contra hno; push Not at hno
    set B := (∑ t ∈ Finset.range t₁, η t) + empLoss ℓ x (w t₁) / ((lInfMaxMargin x / 4) * δ)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hη_div.eventually_gt_atTop B)
    set K := max K₀ t₁; have hK_ge : t₁ ≤ K := le_max_right _ _
    have htel : (lInfMaxMargin x / 4) * δ * ∑ t ∈ Finset.Ico t₁ K, η t ≤
        empLoss ℓ x (w t₁) := by
      calc (lInfMaxMargin x / 4) * δ * ∑ t ∈ Finset.Ico t₁ K, η t
          = ∑ t ∈ Finset.Ico t₁ K, (lInfMaxMargin x / 4) * η t * δ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ t ∈ Finset.Ico t₁ K, (empLoss ℓ x (w t) - empLoss ℓ x (w (t + 1))) :=
            Finset.sum_le_sum fun t ht ↦
              (mul_le_mul_of_nonneg_left (hno t (Finset.mem_Ico.mp ht).1)
                (mul_nonneg (by linarith) (hη_pos t).le)).trans (hstep t (Finset.mem_Ico.mp ht).1)
        _ ≤ empLoss ℓ x (w t₁) := by
            rw [sum_Ico_sub_succ _ hK_ge]; linarith [empLoss_pos ℓ x (w K)]
    have hIco_le := (le_div_iff₀' (show 0 < (lInfMaxMargin x / 4) * δ by positivity)).mpr htel
    have hsplit : ∑ t ∈ Finset.range K, η t =
        (∑ t ∈ Finset.range t₁, η t) + ∑ t ∈ Finset.Ico t₁ K, η t := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le t₁) hK_ge]
    linarith [hK₀ K (le_max_left _ _)]
  obtain ⟨T, hT_ge, hGT⟩ := hex
  have hGT_small : proxyFn ℓ x (w T) < 1 / (2 * (N : ℝ)) := by
    have h2 : 1 / (4 * (N : ℝ)) < 1 / (2 * (N : ℝ)) := by
      rw [one_div, one_div]; exact inv_strictAnti₀ (by positivity) (by linarith)
    linarith [min_le_right (ε / 2) (1 / (4 * (N : ℝ)))]
  have hLT : empLoss ℓ x (w T) < ε := by
    have hm := lemma_small_loss_linsep ℓ x (w T) (Or.inl hGT_small)
    linarith [empLoss_le_two_mul_proxyFn_of_nonneg_margins ℓ x (w T) fun i ↦ (hm i).le,
      min_le_left (ε / 2) (1 / (4 * (N : ℝ)))]
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (empLoss_pos ℓ x (w t))]
  exact (hanti hT_ge ht).trans_lt hLT

private theorem exp_neg_minMargin_le_of_empLoss_le {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
    (hL : empLoss ℓ x w ≤ Real.log 2 / (N : ℝ)) :
    Real.exp (-minMargin x w) ≤ (N : ℝ) * empLoss ℓ x w / Real.log 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j : Fin N ↦ ⟪w, x j⟫_ℝ
  rw [minMargin_def, hi]
  have hsample_le : ℓ.eval ⟪w, x i⟫_ℝ ≤ (N : ℝ) * empLoss ℓ x w := by
    rw [empLoss_def, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]; simp_rw [sampleLoss_def]
    exact Finset.single_le_sum (f := fun j ↦ ℓ.eval ⟪w, x j⟫_ℝ)
      (fun j _ ↦ (ℓ.eval_pos _).le) (Finset.mem_univ i)
  have hsample_log2 : ℓ.eval ⟪w, x i⟫_ℝ ≤ Real.log 2 :=
    hsample_le.trans ((mul_le_mul_of_nonneg_left hL hN_pos.le).trans_eq
      (mul_div_cancel₀ _ hN_pos.ne'))
  cases ℓ with
  | exp =>
    rw [SurrogateLoss.eval_exp] at hsample_le
    rw [le_div_iff₀ hlog2_pos]; nlinarith [Real.exp_pos (-⟪w, x i⟫_ℝ)]
  | log =>
    rw [SurrogateLoss.eval_log] at hsample_le hsample_log2
    set u := Real.exp (-⟪w, x i⟫_ℝ); have hu_pos : 0 < u := Real.exp_pos _
    have hu_le1 : u ≤ 1 := by
      have := (Real.log_le_log_iff (by linarith) (by norm_num : (0 : ℝ) < 2)).mp hsample_log2
      linarith
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2
      (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num) (show (2 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
      (show 0 ≤ 1 - u by linarith) hu_pos.le (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
    rw [show (1 - u) * 1 + u * 2 = 1 + u by ring] at hconc
    rw [le_div_iff₀ hlog2_pos]; linarith

private theorem unnormalized_margin_of_descent {N d b : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {η : ℕ → ℝ} (hη : IsAdmissibleLR η)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_hi : β < 1) (w₀ : EuclideanSpace ℝ (Fin d))
    {t₀ t_s : ℕ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hts_ge : t₀ ≤ t_s)
    (hL_le : ∀ t ≥ t_s, empLoss ℓ x (incSignumW ℓ x η β b w₀ t) ≤ Real.log 2 / (N : ℝ))
    (hdesc : ∀ t ≥ t₀,
      empLoss ℓ x (incSignumW ℓ x η β b w₀ (t + 1)) ≤
        empLoss ℓ x (incSignumW ℓ x η β b w₀ t) -
          η t * (lInfMaxMargin x - 2 * (1 - β) * signumBiasConst x b -
            (2 * C₁ + signumHessianConst x η) * η t - 2 * C₂ * β ^ t) *
          proxyFn ℓ x (incSignumW ℓ x η β b w₀ t)) :
    ∀ t ≥ t_s,
      (lInfMaxMargin x - 2 * signumBiasConst x b * (1 - β)) *
          ∑ τ ∈ Finset.Ico t_s t,
            η τ * (proxyFn ℓ x (incSignumW ℓ x η β b w₀ τ) /
              empLoss ℓ x (incSignumW ℓ x η β b w₀ τ)) -
        (2 * C₁ + signumHessianConst x η) * ∑ τ ∈ Finset.Ico t_s t, (η τ) ^ 2 -
        2 * C₂ * η 0 / (1 - β) ≤
      minMargin x (incSignumW ℓ x η β b w₀ t) := by
  rw [isAdmissibleLR_def] at hη; obtain ⟨hη_pos, hη_anti, _, _, _⟩ := hη
  set w := incSignumW ℓ x η β b w₀
  set A := lInfMaxMargin x - 2 * signumBiasConst x b * (1 - β)
  set K := 2 * C₁ + signumHessianConst x η
  have hK_pos : 0 < K := by linarith [signumHessianConst_nonneg x η]
  have h1β : 0 < 1 - β := sub_pos.mpr hβ_hi
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep_exp : ∀ τ ≥ t₀,
      empLoss ℓ x (w (τ + 1)) ≤
        empLoss ℓ x (w τ) *
          Real.exp (-A * (η τ * (proxyFn ℓ x (w τ) / empLoss ℓ x (w τ))) +
            K * (η τ) ^ 2 + 2 * C₂ * β ^ τ * η τ) := fun τ hτ ↦ by
    have hLpos : 0 < empLoss ℓ x (w τ) := empLoss_pos ℓ x (w τ)
    have hG_le_L : proxyFn ℓ x (w τ) ≤ empLoss ℓ x (w τ) :=
      (div_le_one hLpos).mp (lemma_proxy_b ℓ x (w τ)).2
    have h1 := hdesc τ hτ
    have herr_le : (K * (η τ) ^ 2 + 2 * C₂ * β ^ τ * η τ) * proxyFn ℓ x (w τ) ≤
        (K * (η τ) ^ 2 + 2 * C₂ * β ^ τ * η τ) * empLoss ℓ x (w τ) :=
      mul_le_mul_of_nonneg_left hG_le_L (by have := hη_pos τ; positivity)
    set z := -A * (η τ * (proxyFn ℓ x (w τ) / empLoss ℓ x (w τ))) +
      K * (η τ) ^ 2 + 2 * C₂ * β ^ τ * η τ
    have hlin : empLoss ℓ x (w (τ + 1)) ≤ empLoss ℓ x (w τ) * (1 + z) := by
      rw [show empLoss ℓ x (w τ) * (1 + z) = empLoss ℓ x (w τ) - A * η τ * proxyFn ℓ x (w τ) +
        (K * (η τ) ^ 2 + 2 * C₂ * β ^ τ * η τ) * empLoss ℓ x (w τ) by
        dsimp [z]; field_simp [hLpos.ne']; ring]
      dsimp [A, K, w] at h1 herr_le ⊢; linarith
    exact hlin.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp z]) hLpos.le)
  have hprod : ∀ t ≥ t_s,
      empLoss ℓ x (w t) ≤
        empLoss ℓ x (w t_s) *
          Real.exp (-A * ∑ τ ∈ Finset.Ico t_s t, η τ * (proxyFn ℓ x (w τ) / empLoss ℓ x (w τ)) +
            K * ∑ τ ∈ Finset.Ico t_s t, (η τ) ^ 2 +
            2 * C₂ * ∑ τ ∈ Finset.Ico t_s t, β ^ τ * η τ) := fun t ht ↦ by
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      refine ((hstep_exp k (hts_ge.trans hk)).trans
        (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]; congr 2
      rw [Finset.sum_Ico_succ_top hk, Finset.sum_Ico_succ_top hk,
        Finset.sum_Ico_succ_top hk]; ring
  intro t ht
  have hgeo_le : ∑ τ ∈ Finset.Ico t_s t, β ^ τ * η τ ≤ η 0 / (1 - β) := by
    calc ∑ τ ∈ Finset.Ico t_s t, β ^ τ * η τ
        ≤ η 0 * ∑ τ ∈ Finset.Ico t_s t, β ^ τ := by
          rw [mul_comm, Finset.sum_mul]
          exact Finset.sum_le_sum fun τ _ ↦
            mul_le_mul_of_nonneg_left (hη_anti (Nat.zero_le τ)) (pow_nonneg hβ_pos.le τ)
      _ ≤ η 0 * ∑ τ ∈ Finset.range t, β ^ τ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun τ hτ ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hτ).2)
            (fun τ _ _ ↦ pow_nonneg hβ_pos.le τ)) (hη_pos 0).le
      _ = η 0 * ((1 - β ^ t) / (1 - β)) := by
          congr 1; rw [eq_div_iff h1β.ne', mul_comm, one_sub_mul_geom_sum]
      _ ≤ η 0 / (1 - β) := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right
            (by nlinarith [pow_nonneg hβ_pos.le t, hη_pos 0]) h1β.le
  have hL_bound : empLoss ℓ x (w t) ≤
      (Real.log 2 / (N : ℝ)) *
        Real.exp (-A * ∑ τ ∈ Finset.Ico t_s t, η τ * (proxyFn ℓ x (w τ) / empLoss ℓ x (w τ)) +
          K * ∑ τ ∈ Finset.Ico t_s t, (η τ) ^ 2 + 2 * C₂ * η 0 / (1 - β)) :=
    (hprod t ht).trans (mul_le_mul (hL_le t_s le_rfl) (Real.exp_le_exp.mpr (by
      have hmul := mul_le_mul_of_nonneg_left hgeo_le (show 0 ≤ 2 * C₂ by linarith)
      rw [← mul_div_assoc] at hmul; linarith)) (Real.exp_pos _).le
      (div_nonneg hlog2_pos.le hN_pos.le))
  have hexp_le :
      Real.exp (-minMargin x (w t)) ≤
        Real.exp (-A * ∑ τ ∈ Finset.Ico t_s t, η τ * (proxyFn ℓ x (w τ) / empLoss ℓ x (w τ)) +
          K * ∑ τ ∈ Finset.Ico t_s t, (η τ) ^ 2 + 2 * C₂ * η 0 / (1 - β)) :=
    (exp_neg_minMargin_le_of_empLoss_le ℓ x (w t) (hL_le t ht)).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL_bound hN_pos.le)
        hlog2_pos.le).trans_eq (by field_simp [hN_pos.ne', hlog2_pos.ne']))
  have hle := Real.exp_le_exp.mp hexp_le
  dsimp [A, K, w] at hle ⊢; linarith

/-- Unnormalized minimum-margin lower bound for `Inc-Signum` iterates (establishing the true
lower-bound direction). -/
theorem prop_unnormalized_margin {N d b : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hb_pos : 0 < b) (hb_dvd : b ∣ N)
    {η : ℕ → ℝ} (hη : IsAdmissibleLR η) {β : ℝ}
    (hβ : if b < N then
        1 - lInfMaxMargin x / (4 * signumBiasConst x b) < β ∧ β < 1
      else 0 < β ∧ β < 1)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ t_s : ℕ, ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ t ≥ t_s,
        (lInfMaxMargin x - 2 * signumBiasConst x b * (1 - β)) *
            ∑ τ ∈ Finset.Ico t_s t,
              η τ * (proxyFn ℓ x (incSignumW ℓ x η β b w₀ τ) /
                empLoss ℓ x (incSignumW ℓ x η β b w₀ τ)) -
          (2 * C₁ + signumHessianConst x η) * ∑ τ ∈ Finset.Ico t_s t, (η τ) ^ 2 -
          2 * C₂ * η 0 / (1 - β) ≤
        minMargin x (incSignumW ℓ x η β b w₀ t) := by
  obtain ⟨hβ_lo, hβ_hi, _⟩ := beta_bounds_of_signum_cond hsep hb_pos hb_dvd hβ
  have hβ_pos : 0 < β := by
    have hb_le : (b : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd (NeZero.pos N) hb_dvd
    linarith [div_nonneg (sub_nonneg.mpr hb_le) (Nat.cast_nonneg (α := ℝ) N)]
  obtain ⟨t₀, C₁, C₂, hC₁, hC₂, hdesc⟩ :=
    cor_descent_inequality ℓ x hb_pos hb_dvd hη hβ_lo hβ_hi
  have hconv := prop_loss_converge ℓ hsep hb_pos hb_dvd hη hβ w₀
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (hconv.eventually (Iio_mem_nhds
    (div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (Nat.cast_pos.mpr (NeZero.pos N)))))
  exact ⟨max t₀ t₁, C₁, C₂, hC₁, hC₂, unnormalized_margin_of_descent ℓ x hη hβ_pos hβ_hi w₀
    hC₁ hC₂ (le_max_left _ _) (fun t ht ↦ (ht₁ t (le_trans (le_max_right _ _) ht)).le)
    (hdesc w₀)⟩

/-! ### 5. Implicit Bias of Mini-Batch `Inc-Signum` (`thm:signum`) -/

/-- Momentum proximity threshold $\epsilon$ ensuring $\delta$-accurate $\ell_\infty$-max-margin
implicit bias for `Inc-Signum` with mini-batch size $b$. -/
noncomputable def signumEps {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (b : ℕ) (δ : ℝ) : ℝ :=
  if b < N then (2 * signumBiasConst x b)⁻¹ * min δ (lInfMaxMargin x / 2) else 1

theorem signumEps_def {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (b : ℕ) (δ : ℝ) :
    signumEps x b δ =
      if b < N then (2 * signumBiasConst x b)⁻¹ * min δ (lInfMaxMargin x / 2) else 1 := by rfl

/-- Positivity of the momentum threshold `signumEps` on linearly separable data. -/
theorem signumEps_pos {N d b : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hb_pos : 0 < b) (hb_dvd : b ∣ N) {δ : ℝ} (hδ : 0 < δ) :
    0 < signumEps x b δ := by
  rw [signumEps_def]
  split_ifs with hlt
  · obtain ⟨_, _, hC0_pos⟩ := signumBiasConst_pos_of_lt hsep hb_pos hb_dvd hlt
    have hγ_pos := lInfMaxMargin_pos_of_isLinearlySeparable hsep
    exact mul_pos (inv_pos.mpr (by linarith)) (lt_min hδ (by linarith))
  · exact zero_lt_one

private theorem signum_cond_of_eps {N d b : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hb_pos : 0 < b) (hb_dvd : b ∣ N) {δ β : ℝ} (hδ : 0 < δ)
    (hβ_lo : 1 - signumEps x b δ < β) (hβ_hi : β < 1) :
    (if b < N then
        1 - lInfMaxMargin x / (4 * signumBiasConst x b) < β ∧ β < 1
      else 0 < β ∧ β < 1) ∧
      2 * signumBiasConst x b * (1 - β) < δ := by
  rw [signumEps_def] at hβ_lo
  by_cases hlt : b < N
  · simp only [hlt, ↓reduceIte] at hβ_lo ⊢
    obtain ⟨_, _, hC0_pos⟩ := signumBiasConst_pos_of_lt hsep hb_pos hb_dvd hlt
    have hmul : 2 * signumBiasConst x b * (1 - β) < min δ (lInfMaxMargin x / 2) := by
      have h := mul_lt_mul_of_pos_left (show 1 - β <
        (2 * signumBiasConst x b)⁻¹ * min δ (lInfMaxMargin x / 2) by linarith)
        (show 0 < 2 * signumBiasConst x b by linarith)
      rwa [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at h
    have hlt_γ := hmul.trans_le (min_le_right _ _)
    have hβ_gt : 1 - lInfMaxMargin x / (4 * signumBiasConst x b) < β := by
      have h1 : 1 - β < lInfMaxMargin x / (4 * signumBiasConst x b) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      linarith
    exact ⟨⟨hβ_gt, hβ_hi⟩, hmul.trans_le (min_le_left _ _)⟩
  · simp only [hlt, ↓reduceIte] at hβ_lo ⊢
    obtain ⟨_, hC0⟩ := signumBiasConst_eq_zero_of_not_lt x hb_dvd hlt
    rw [hC0]; exact ⟨⟨by linarith, hβ_hi⟩, by linarith⟩

/-- Sharp eventual $\ell_\infty$-normalized margin lower bound for mini-batch `Inc-Signum`,
retaining the explicit bias term $2 C_0 (1 - \beta)$. -/
theorem thm_signum_eventually_sharp {N d b : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hb_pos : 0 < b) (hb_dvd : b ∣ N)
    {η : ℕ → ℝ} (hη : IsAdmissibleLR η) {δ β : ℝ} (hδ : 0 < δ)
    (hβ_lo : 1 - signumEps x b δ < β) (hβ_hi : β < 1)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ ε > 0, ∀ᶠ t in atTop,
      lInfMaxMargin x - 2 * signumBiasConst x b * (1 - β) - ε ≤
        minMargin x (incSignumW ℓ x η β b w₀ t) / lInfNorm (incSignumW ℓ x η β b w₀ t) := by
  obtain ⟨hβ_cond, _⟩ := signum_cond_of_eps hsep hb_pos hb_dvd hδ hβ_lo hβ_hi
  obtain ⟨hβ_lo', _, h2C0⟩ := beta_bounds_of_signum_cond hsep hb_pos hb_dvd hβ_cond
  have hβ_pos : 0 < β := by
    have hb_le : (b : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd (NeZero.pos N) hb_dvd
    linarith [div_nonneg (sub_nonneg.mpr hb_le) (Nat.cast_nonneg (α := ℝ) N)]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hγ_pos : 0 < lInfMaxMargin x := lInfMaxMargin_pos_of_isLinearlySeparable hsep
  obtain ⟨t₀, C₁, C₂, hC₁, hC₂, hdesc⟩ :=
    cor_descent_inequality ℓ x hb_pos hb_dvd hη hβ_lo' hβ_hi
  have hconv := prop_loss_converge ℓ hsep hb_pos hb_dvd hη hβ_cond w₀
  have hη_raw := hη; rw [isAdmissibleLR_def] at hη
  obtain ⟨hη_pos, _, hη_div, hη_zero, _⟩ := hη
  set w := incSignumW ℓ x η β b w₀
  set A := lInfMaxMargin x - 2 * signumBiasConst x b * (1 - β)
  set K := 2 * C₁ + signumHessianConst x η
  have hA_gt : lInfMaxMargin x / 2 < A := by dsimp [A]; linarith
  have hA_pos : 0 < A := by linarith
  have hK_pos : 0 < K := by dsimp [K]; linarith [signumHessianConst_nonneg x η]
  have herr_zero : Tendsto (fun t : ℕ ↦ K * η t + 2 * C₂ * β ^ t) atTop (𝓝 0) := by
    simpa using (hη_zero.const_mul K).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ_pos.le hβ_hi).const_mul (2 * C₂))
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
    (herr_zero.eventually (Iio_mem_nhds (show 0 < lInfMaxMargin x / 8 by linarith)))
  obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp
    (hconv.eventually (Iio_mem_nhds (div_pos hlog2_pos hN_pos)))
  set t_star : ℕ := max t₀ (max t₁ t₂)
  have hL_le : ∀ t ≥ t_star, empLoss ℓ x (w t) ≤ Real.log 2 / (N : ℝ) := fun t ht ↦
    (ht₂ t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)).le
  have herr_lt : ∀ t ≥ t_star, K * η t + 2 * C₂ * β ^ t < lInfMaxMargin x / 8 := fun t ht ↦
    ht₁ t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)
  have hL_decay : ∀ t ≥ t_star,
      empLoss ℓ x (w t) ≤
        (Real.log 2 / (N : ℝ)) *
          Real.exp (-(lInfMaxMargin x / 8) * ∑ τ ∈ Finset.Ico t_star t, η τ) := by
    have hstep : ∀ τ ≥ t_star,
        empLoss ℓ x (w (τ + 1)) ≤
          empLoss ℓ x (w τ) * Real.exp (-(lInfMaxMargin x / 8) * η τ) := fun τ hτ ↦ by
      have hLpos : 0 < empLoss ℓ x (w τ) := empLoss_pos ℓ x (w τ)
      have hratio_ge : (1 / 2 : ℝ) ≤ proxyFn ℓ x (w τ) / empLoss ℓ x (w τ) := by
        have hNL : (N : ℝ) * empLoss ℓ x (w τ) ≤ Real.log 2 :=
          (mul_le_mul_of_nonneg_left (hL_le τ hτ) hN_pos.le).trans_eq
            (mul_div_cancel₀ _ hN_pos.ne')
        linarith [(lemma_proxy_b ℓ x (w τ)).1]
      have hG_le_L : proxyFn ℓ x (w τ) ≤ empLoss ℓ x (w τ) :=
        (div_le_one hLpos).mp (lemma_proxy_b ℓ x (w τ)).2
      have h1 := hdesc w₀ τ (le_trans (le_max_left _ _) hτ)
      have herr_le : (K * (η τ) ^ 2 + 2 * C₂ * β ^ τ * η τ) * proxyFn ℓ x (w τ) ≤
          (K * (η τ) ^ 2 + 2 * C₂ * β ^ τ * η τ) * empLoss ℓ x (w τ) :=
        mul_le_mul_of_nonneg_left hG_le_L (by have := hη_pos τ; positivity)
      have hmain : (lInfMaxMargin x / 4) * η τ * empLoss ℓ x (w τ) ≤
          A * η τ * proxyFn ℓ x (w τ) := by
        have hmul1 := mul_le_mul hA_gt.le ((le_div_iff₀ hLpos).mp hratio_ge)
          (by positivity) hA_pos.le
        linarith [mul_le_mul_of_nonneg_left hmul1 (hη_pos τ).le]
      have herr_strict : (K * (η τ) ^ 2 + 2 * C₂ * β ^ τ * η τ) * empLoss ℓ x (w τ) ≤
          (lInfMaxMargin x / 8) * η τ * empLoss ℓ x (w τ) := by
        rw [show K * (η τ) ^ 2 + 2 * C₂ * β ^ τ * η τ = (K * η τ + 2 * C₂ * β ^ τ) * η τ by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (herr_lt τ hτ).le (hη_pos τ).le) hLpos.le
      have hlin : empLoss ℓ x (w (τ + 1)) ≤
          empLoss ℓ x (w τ) * (1 - (lInfMaxMargin x / 8) * η τ) := by
        dsimp [A, K, w] at h1 herr_le hmain herr_strict ⊢; linarith
      exact hlin.trans (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (-(lInfMaxMargin x / 8) * η τ)]) hLpos.le)
    intro t ht
    have hprod : empLoss ℓ x (w t) ≤
        empLoss ℓ x (w t_star) *
          Real.exp (-(lInfMaxMargin x / 8) * ∑ τ ∈ Finset.Ico t_star t, η τ) := by
      induction t, ht using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        refine ((hstep k hk).trans
          (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)).trans_eq ?_
        rw [mul_assoc, ← Real.exp_add, Finset.sum_Ico_succ_top hk, mul_add]
    exact hprod.trans (mul_le_mul_of_nonneg_right (hL_le t_star le_rfl) (Real.exp_pos _).le)
  have hratio_decay : ∀ t ≥ t_star,
      1 - Real.exp (-(lInfMaxMargin x / 8) * ∑ τ ∈ Finset.Ico t_star t, η τ) ≤
        proxyFn ℓ x (w t) / empLoss ℓ x (w t) := fun t ht ↦ by
    have hNL : (N : ℝ) * empLoss ℓ x (w t) ≤
        Real.log 2 * Real.exp (-(lInfMaxMargin x / 8) * ∑ τ ∈ Finset.Ico t_star t, η τ) := by
      have h1 := mul_le_mul_of_nonneg_left (hL_decay t ht) hN_pos.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hN_pos.ne'] at h1
    nlinarith [(lemma_proxy_b ℓ x (w t)).1,
      Real.exp_pos (-(lInfMaxMargin x / 8) * ∑ τ ∈ Finset.Ico t_star t, η τ)]
  have hmargin := unnormalized_margin_of_descent ℓ x hη_raw hβ_pos hβ_hi w₀
    hC₁ hC₂ (le_max_left _ _) hL_le (hdesc w₀)
  let Den : ℕ → ℝ := fun t ↦ lInfNorm w₀ + ∑ τ ∈ Finset.range t, η τ
  have hDen_mono : StrictMono Den := strictMono_nat_of_lt_succ fun t ↦ by
    dsimp [Den]; rw [Finset.sum_range_succ]; linarith [hη_pos t]
  have hDen_top : Tendsto Den atTop atTop :=
    tendsto_atTop_add_const_left atTop (lInfNorm w₀) hη_div
  let a₁ : ℕ → ℝ := fun t ↦ ∑ τ ∈ Finset.Ico t_star t, (η τ) ^ 2
  let a₂ : ℕ → ℝ := fun t ↦
    ∑ τ ∈ Finset.Ico t_star t,
      η τ * Real.exp (-(lInfMaxMargin x / 8) * ∑ s ∈ Finset.Ico t_star τ, η s)
  have ha₁_lim : Tendsto (fun t ↦ a₁ t / Den t) atTop (𝓝 0) :=
    stolz_cesaro_real hDen_mono hDen_top (hη_zero.congr' (by
      filter_upwards [eventually_ge_atTop t_star] with t ht
      dsimp [a₁, Den]
      rw [Finset.sum_Ico_succ_top ht, Finset.sum_range_succ, add_sub_cancel_left,
        ← add_assoc, add_sub_cancel_left, sq, mul_div_cancel_right₀ _ (hη_pos t).ne']))
  have ha₂_lim : Tendsto (fun t ↦ a₂ t / Den t) atTop (𝓝 0) := by
    refine stolz_cesaro_real hDen_mono hDen_top ?_
    have hIco_top : Tendsto (fun t ↦ ∑ s ∈ Finset.Ico t_star t, η s) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-(∑ s ∈ Finset.range t_star, η s)) hη_div).congr' (by
        filter_upwards [eventually_ge_atTop t_star] with t ht
        have hsplit : ∑ s ∈ Finset.range t, η s =
            (∑ s ∈ Finset.range t_star, η s) + ∑ s ∈ Finset.Ico t_star t, η s := by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
            Finset.sum_Ico_consecutive _ (Nat.zero_le t_star) ht]
        linarith)
    refine (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
      (show -(lInfMaxMargin x / 8) < 0 by linarith) hIco_top)).congr' ?_
    filter_upwards [eventually_ge_atTop t_star] with t ht
    dsimp [a₂, Den]
    rw [Finset.sum_Ico_succ_top ht, Finset.sum_range_succ, add_sub_cancel_left,
      ← add_assoc, add_sub_cancel_left, mul_div_cancel_left₀ _ (hη_pos t).ne']
  set Cconst := A * (lInfNorm w₀ + ∑ τ ∈ Finset.range t_star, η τ) + 2 * C₂ * η 0 / (1 - β)
  let Err : ℕ → ℝ := fun t ↦ (Cconst + A * a₂ t + K * a₁ t) / Den t
  have hErr_zero : Tendsto Err atTop (𝓝 0) := by
    have hconst_lim : Tendsto (fun t ↦ Cconst / Den t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hDen_top.inv_tendsto_atTop.const_mul Cconst
    have hsum := (hconst_lim.add (ha₂_lim.const_mul A)).add (ha₁_lim.const_mul K)
    simp only [mul_zero, add_zero] at hsum
    exact hsum.congr fun t ↦ by dsimp [Err]; ring
  intro ε hε
  filter_upwards [eventually_ge_atTop t_star,
    (tendsto_minMargin_atTop_of_tendsto_empLoss_zero ℓ x hconv).eventually_ge_atTop (0 : ℝ),
    (tendsto_lInfNorm_atTop_of_tendsto_empLoss_zero ℓ x hconv).eventually_gt_atTop (0 : ℝ),
    hErr_zero.eventually (Iio_mem_nhds hε)] with t ht hm_nn hnorm_pos herr_lt_ε
  have hDen_ge : lInfNorm (w t) ≤ Den t :=
    lInfNorm_incSignumW_le_sum_range ℓ x (fun s ↦ (hη_pos s).le) β b w₀ t
  have hDen_pos : 0 < Den t := hnorm_pos.trans_le hDen_ge
  have hsum_ge :
      (∑ τ ∈ Finset.Ico t_star t, η τ) - a₂ t ≤
        ∑ τ ∈ Finset.Ico t_star t, η τ * (proxyFn ℓ x (w τ) / empLoss ℓ x (w τ)) := by
    dsimp [a₂]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun τ hτ ↦ by
      linarith [mul_le_mul_of_nonneg_left (hratio_decay τ (Finset.mem_Ico.mp hτ).1) (hη_pos τ).le]
  have hIco_split : ∑ τ ∈ Finset.Ico t_star t, η τ =
      Den t - (lInfNorm w₀ + ∑ τ ∈ Finset.range t_star, η τ) := by
    have hsplit : ∑ τ ∈ Finset.range t, η τ =
        (∑ τ ∈ Finset.range t_star, η τ) + ∑ τ ∈ Finset.Ico t_star t, η τ := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le t_star) ht]
    dsimp [Den]; linarith
  have hmin_ge : A * Den t - (Cconst + A * a₂ t + K * a₁ t) ≤ minMargin x (w t) := by
    have hm1 : A * ∑ τ ∈ Finset.Ico t_star t, η τ * (proxyFn ℓ x (w τ) / empLoss ℓ x (w τ)) -
        K * a₁ t - 2 * C₂ * η 0 / (1 - β) ≤ minMargin x (w t) := hmargin t ht
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hA_pos.le
    rw [hIco_split] at hmul
    have hlin : A * (Den t - (lInfNorm w₀ + ∑ τ ∈ Finset.range t_star, η τ) - a₂ t) =
        A * Den t - Cconst - A * a₂ t + 2 * C₂ * η 0 / (1 - β) := by
      dsimp [Cconst]; ring
    linarith
  have hdiv_ge : A - Err t ≤ minMargin x (w t) / lInfNorm (w t) := by
    calc A - Err t = (A * Den t - (Cconst + A * a₂ t + K * a₁ t)) / Den t := by
          dsimp [Err]; field_simp [hDen_pos.ne']
      _ ≤ minMargin x (w t) / Den t := div_le_div_of_nonneg_right hmin_ge hDen_pos.le
      _ ≤ minMargin x (w t) / lInfNorm (w t) :=
          div_le_div_of_nonneg_left hm_nn hnorm_pos hDen_ge
  dsimp [A, w] at hdiv_ge ⊢; linarith

/-- Eventual $\delta$-approximate $\ell_\infty$-max-margin lower bound for mini-batch
`Inc-Signum`. -/
theorem thm_signum_eventually {N d b : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hb_pos : 0 < b) (hb_dvd : b ∣ N)
    {η : ℕ → ℝ} (hη : IsAdmissibleLR η) {δ β : ℝ} (hδ : 0 < δ)
    (hβ_lo : 1 - signumEps x b δ < β) (hβ_hi : β < 1)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ ε > 0, ∀ᶠ t in atTop,
      lInfMaxMargin x - δ - ε ≤
        minMargin x (incSignumW ℓ x η β b w₀ t) / lInfNorm (incSignumW ℓ x η β b w₀ t) := by
  obtain ⟨_, h2C0_lt_δ⟩ := signum_cond_of_eps hsep hb_pos hb_dvd hδ hβ_lo hβ_hi
  intro ε hε
  filter_upwards [thm_signum_eventually_sharp ℓ hsep hb_pos hb_dvd hη hδ hβ_lo hβ_hi w₀ ε hε]
    with t ht
  linarith

/-- Implicit bias of mini-batch incremental Signum (`Inc-Signum`): for any batch size $b \mid N$
and any tolerance $\delta > 0$, choosing momentum $\beta \in (1 - \epsilon, 1)$ ensures that the
normalized $\ell_\infty$-margin of the iterates has limit inferior at least
$\gamma_\infty - \delta$. -/
theorem thm_signum {N d b : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hb_pos : 0 < b) (hb_dvd : b ∣ N)
    {η : ℕ → ℝ} (hη : IsAdmissibleLR η) {δ β : ℝ} (hδ : 0 < δ)
    (hβ_lo : 1 - signumEps x b δ < β) (hβ_hi : β < 1)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    IsCoboundedUnder (· ≥ ·) atTop
        (fun t ↦ minMargin x (incSignumW ℓ x η β b w₀ t) /
          lInfNorm (incSignumW ℓ x η β b w₀ t)) ∧
      IsBoundedUnder (· ≤ ·) atTop
        (fun t ↦ minMargin x (incSignumW ℓ x η β b w₀ t) /
          lInfNorm (incSignumW ℓ x η β b w₀ t)) ∧
      lInfMaxMargin x - δ ≤
        Filter.liminf
          (fun t ↦ minMargin x (incSignumW ℓ x η β b w₀ t) /
            lInfNorm (incSignumW ℓ x η β b w₀ t)) atTop := by
  set f : ℕ → ℝ := fun t ↦
    minMargin x (incSignumW ℓ x η β b w₀ t) / lInfNorm (incSignumW ℓ x η β b w₀ t)
  have hγ_pos : 0 < lInfMaxMargin x := lInfMaxMargin_pos_of_isLinearlySeparable hsep
  have hf_le : ∀ t : ℕ, f t ≤ lInfMaxMargin x := fun t ↦ by
    dsimp [f]; set w := incSignumW ℓ x η β b w₀ t
    by_cases hw : w = 0
    · simp [hw, hγ_pos.le]
    · have hwn : 0 < lInfNorm w := lInfNorm_pos_iff.mpr hw
      have hu : lInfNorm ((lInfNorm w)⁻¹ • w) ≤ 1 := by
        rw [lInfNorm_smul, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
      have hle := minMargin_le_lInfMaxMargin x hu
      rwa [minMargin_smul_of_nonneg x (inv_pos.mpr hwn).le, ← div_eq_inv_mul] at hle
  have hbdd : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨lInfMaxMargin x, eventually_map.mpr (Eventually.of_forall hf_le)⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop f := hbdd.isCoboundedUnder_ge
  have hliminf : lInfMaxMargin x - δ ≤ Filter.liminf f atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle := Filter.le_liminf_of_le hcobdd
      (thm_signum_eventually ℓ hsep hb_pos hb_dvd hη hδ hβ_lo hβ_hi w₀ ε hε)
    linarith
  exact ⟨hcobdd, hbdd, hliminf⟩

end Papers.arxiv_2510_26303
