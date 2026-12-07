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

public import Papers.arxiv_2510_26303.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Sequences
import Papers.arxiv_2510_26303.TechnicalLemmas

/-!
# Loss Convergence and Steepest-Descent Characterization of `AdamProxy`

Part 1 of the `AdamProxy` formalization from `arXiv:2510.26303v3`: steepest-descent
characterization and uniform Mahalanobis norm equivalence (`lemma:AdamProxy_property`), loss
minimization (`prop:AdamProxyMinimizesLoss`), and Assumption 4 (`ass:adamproxy`,
`IsAdamProxyAssump`). Directional implicit bias, `thm:fixed_pt` part (d) and full assembly,
and Scaled Rademacher convergence continue in `Papers.arxiv_2510_26303.AdamProxyBias`. All
results are proved under standard Lean axioms.

## Source correspondence
- `0_main_iclr2026.tex:301-340`; `1_appendix.tex:543-620`.
- `1_appendix.tex:549` writes $\mathrm{Prx}(w) =
  \arg\min_{\|v\|_{P(w)}=1}\langle\nabla\mathcal{L}(w), v\rangle$, omitting a minus sign:
  $+\mathrm{Prx}(w)$ maximizes the inner product while $-\mathrm{Prx}(w)$ minimizes it
  (`lemma_AdamProxy_property_a` states both).
-/

public section

namespace Papers.arxiv_2510_26303

open Filter Topology
open scoped InnerProductSpace

/-! ### 1. Diagonal Preconditioner and Steepest-Descent Property (`lemma:AdamProxy_property`) -/

/-- Unnormalized diagonal preconditioner entries
$\tilde{P}(w)_{k,k} = \sqrt{\sum_{i \in [N]} \nabla \mathcal{L}_i(w)[k]^2}$ for `AdamProxy`. -/
noncomputable def adamProxyTildeDiag {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) : ℝ :=
  Real.sqrt (∑ i : Fin N, (sampleGrad ℓ x i w k) ^ 2)

theorem adamProxyTildeDiag_def {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    adamProxyTildeDiag ℓ x w k = Real.sqrt (∑ i : Fin N, (sampleGrad ℓ x i w k) ^ 2) := by rfl

/-- Squared $\tilde{P}(w)^{-1}$-norm of the empirical gradient,
$\|\nabla \mathcal{L}(w)\|_{\tilde{P}(w)^{-1}}^2$. -/
noncomputable def adamProxyNormSqInv {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, (empGrad ℓ x w k) ^ 2 / adamProxyTildeDiag ℓ x w k

theorem adamProxyNormSqInv_def {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    adamProxyNormSqInv ℓ x w =
      ∑ k : Fin d, (empGrad ℓ x w k) ^ 2 / adamProxyTildeDiag ℓ x w k := by rfl

/-- Normalized diagonal preconditioner entries
$P(w)_{k,k} = \tilde{P}(w)_{k,k} / \|\nabla \mathcal{L}(w)\|_{\tilde{P}(w)^{-1}}^2$. -/
noncomputable def adamProxyPDiag {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) : ℝ :=
  adamProxyTildeDiag ℓ x w k / adamProxyNormSqInv ℓ x w

theorem adamProxyPDiag_def {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    adamProxyPDiag ℓ x w k = adamProxyTildeDiag ℓ x w k / adamProxyNormSqInv ℓ x w := by rfl

private theorem sum_finset_smul_euclidean_apply {α : Type*} (s : Finset α) (a : α → ℝ)
    {d : ℕ} (v : α → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∑ i ∈ s, a i • v i) k = ∑ i ∈ s, a i * v i k := by
  change (WithLp.ofLp (∑ i ∈ s, a i • v i)) k = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

private theorem empGrad_apply {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    empGrad ℓ x w k = (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv ⟪w, x i⟫_ℝ * x i k := by
  rw [empGrad_def, PiLp.smul_apply, smul_eq_mul]
  have h1 := sum_finset_smul_euclidean_apply Finset.univ (fun _ ↦ (1 : ℝ))
    (fun i ↦ sampleGrad ℓ x i w) k
  simp only [one_smul, one_mul, sampleGrad_apply] at h1; exact congr_arg _ h1

private theorem mahalanobisNormSq_nonneg {d : ℕ} {m : Fin d → ℝ} (hm : ∀ k, 0 ≤ m k)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ mahalanobisNormSq m v :=
  mahalanobisNormSq_def m v ▸ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hm k) (sq_nonneg _)

private theorem sq_mahalanobisNorm {d : ℕ} {m : Fin d → ℝ} (hm : ∀ k, 0 ≤ m k)
    (v : EuclideanSpace ℝ (Fin d)) : (mahalanobisNorm m v) ^ 2 = mahalanobisNormSq m v :=
  mahalanobisNorm_def m v ▸ Real.sq_sqrt (mahalanobisNormSq_nonneg hm v)

private theorem mahalanobisNorm_smul {d : ℕ} (m : Fin d → ℝ) (a : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : mahalanobisNorm m (a • v) = |a| * mahalanobisNorm m v := by
  rw [mahalanobisNorm_def, mahalanobisNorm_def]
  have hsq : mahalanobisNormSq m (a • v) = a ^ 2 * mahalanobisNormSq m v := by
    simp only [mahalanobisNormSq_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

private theorem mahalanobisNorm_neg {d : ℕ} (m : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : mahalanobisNorm m (-v) = mahalanobisNorm m v := by
  rw [mahalanobisNorm_def, mahalanobisNorm_def]; congr 1; simp [mahalanobisNormSq_def]

private theorem sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  have h1 : ∀ i ∈ s, (f i) ^ 2 ≤ f i * ∑ j ∈ s, f j := fun i hi ↦
    (sq (f i)).symm ▸ mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)
  exact (Finset.sum_le_sum h1).trans_eq (by rw [← Finset.sum_mul, sq])

private noncomputable def coordMinAbs {N d : ℕ} [NeZero N] [NeZero d]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × Fin d ↦ |x p.1 p.2|

private noncomputable def coordMaxAbs {N d : ℕ} [NeZero N] [NeZero d]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin d ↦ |x p.1 p.2|

private noncomputable def maxDataNorm {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦ ‖x i‖

private theorem coordMinAbs_le {N d : ℕ} [NeZero N] [NeZero d]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (k : Fin d) : coordMinAbs x ≤ |x i k| :=
  Finset.inf'_le (fun p : Fin N × Fin d ↦ |x p.1 p.2|) (Finset.mem_univ (i, k))

private theorem abs_coord_le_coordMaxAbs {N d : ℕ} [NeZero N] [NeZero d]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (k : Fin d) : |x i k| ≤ coordMaxAbs x :=
  Finset.le_sup' (fun p : Fin N × Fin d ↦ |x p.1 p.2|) (Finset.mem_univ (i, k))

private theorem coordMinAbs_pos {N d : ℕ} [NeZero N] [NeZero d]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) : 0 < coordMinAbs x :=
  (Finset.lt_inf'_iff _).mpr fun p _ ↦ abs_pos.mpr ((hasNonzeroCoords_iff x).mp hnz p.1 p.2)

private theorem coordMaxAbs_pos {N d : ℕ} [NeZero N] [NeZero d]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) : 0 < coordMaxAbs x :=
  lt_of_lt_of_le (abs_pos.mpr ((hasNonzeroCoords_iff x).mp hnz 0 0))
    (abs_coord_le_coordMaxAbs x 0 0)

private theorem maxDataNorm_pos {N d : ℕ} [NeZero N] [NeZero d]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) : 0 < maxDataNorm x :=
  lt_of_lt_of_le (lt_of_lt_of_le (abs_pos.mpr ((hasNonzeroCoords_iff x).mp hnz 0 0))
      ((abs_coord_le_lInfNorm (x 0) 0).trans (lInfNorm_le_norm (x 0))))
    (Finset.le_sup' (fun i : Fin N ↦ ‖x i‖) (Finset.mem_univ 0))

/-- Each unnormalized diagonal preconditioner entry $\tilde{P}(w)_{k,k}$ is strictly positive. -/
theorem adamProxyTildeDiag_pos {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x)
    (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) : 0 < adamProxyTildeDiag ℓ x w k := by
  rw [adamProxyTildeDiag_def, Real.sqrt_pos]
  refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _, ?_⟩
  rw [sampleGrad_apply]
  exact sq_pos_of_ne_zero (mul_ne_zero (ℓ.deriv_neg _).ne ((hasNonzeroCoords_iff x).mp hnz _ k))

/-- The inverse preconditioner norm squared $\|\nabla \mathcal{L}(w)\|_{\tilde{P}(w)^{-1}}^2$ is
strictly positive under linear separability and nonzero data coordinates. -/
theorem adamProxyNormSqInv_pos {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (w : EuclideanSpace ℝ (Fin d)) :
    0 < adamProxyNormSqInv ℓ x w := by
  have hgrad_ne : empGrad ℓ x w ≠ 0 := fun h0 ↦ by
    have hlow := l2MaxMargin_mul_proxyFn_le_norm_empGrad ℓ x w
    have hpos := mul_pos (l2MaxMargin_pos_of_isLinearlySeparable hsep) (proxyFn_pos ℓ x w)
    rw [h0, norm_zero] at hlow; linarith
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin d, empGrad ℓ x w k ≠ 0 := by
    by_contra h; push Not at h; exact hgrad_ne (by ext k; exact h k)
  rw [adamProxyNormSqInv_def]
  exact Finset.sum_pos' (fun k _ ↦ div_nonneg (sq_nonneg _) (adamProxyTildeDiag_pos ℓ hnz w k).le)
    ⟨k₀, Finset.mem_univ _, div_pos (sq_pos_of_ne_zero hk₀) (adamProxyTildeDiag_pos ℓ hnz w k₀)⟩

/-- Every normalized diagonal preconditioner entry $P(w)_{k,k}$ is strictly positive. -/
theorem adamProxyPDiag_pos {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    0 < adamProxyPDiag ℓ x w k :=
  adamProxyPDiag_def ℓ x w k ▸
    div_pos (adamProxyTildeDiag_pos ℓ hnz w k) (adamProxyNormSqInv_pos ℓ hsep hnz w)

private theorem adamProxyUpdate_apply_tildeDiag {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    adamProxyUpdate ℓ x w k = empGrad ℓ x w k / adamProxyTildeDiag ℓ x w k := by
  rw [adamProxyUpdate_apply, adamProxyTildeDiag_def]

private theorem inner_empGrad_adamProxyUpdate {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    ⟪empGrad ℓ x w, adamProxyUpdate ℓ x w⟫_ℝ = adamProxyNormSqInv ℓ x w := by
  rw [inner_eq_sum, adamProxyNormSqInv_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [adamProxyUpdate_apply_tildeDiag]; ring

private theorem mahalanobisNormSq_adamProxyUpdate {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (w : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNormSq (adamProxyPDiag ℓ x w) (adamProxyUpdate ℓ x w) = 1 := by
  have hα := (adamProxyNormSqInv_pos ℓ hsep hnz w).ne'; rw [mahalanobisNormSq_def]
  have hsum : ∑ k : Fin d, adamProxyPDiag ℓ x w k * (adamProxyUpdate ℓ x w k) ^ 2 =
      (adamProxyNormSqInv ℓ x w)⁻¹ *
        ∑ k : Fin d, (empGrad ℓ x w k) ^ 2 / adamProxyTildeDiag ℓ x w k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htilde := (adamProxyTildeDiag_pos ℓ hnz w k).ne'
    rw [adamProxyPDiag_def, adamProxyUpdate_apply_tildeDiag]; field_simp [htilde, hα]
  rw [hsum, ← adamProxyNormSqInv_def, inv_mul_cancel₀ hα]

/-- Steepest-descent characterization of `AdamProxy`: $-\mathrm{Prx}(w)$ is the unique minimizer
of $\langle \nabla \mathcal{L}(w), v \rangle$ over the unit $P(w)$-sphere
$\{v : \|v\|_{P(w)} = 1\}$, and equivalently $+\mathrm{Prx}(w)$ is the unique maximizer. -/
theorem lemma_AdamProxy_property_a {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (w : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNorm (adamProxyPDiag ℓ x w) (-adamProxyUpdate ℓ x w) = 1 ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        mahalanobisNorm (adamProxyPDiag ℓ x w) v = 1 →
          ⟪empGrad ℓ x w, -adamProxyUpdate ℓ x w⟫_ℝ ≤ ⟪empGrad ℓ x w, v⟫_ℝ ∧
          (⟪empGrad ℓ x w, -adamProxyUpdate ℓ x w⟫_ℝ = ⟪empGrad ℓ x w, v⟫_ℝ ↔
            v = -adamProxyUpdate ℓ x w)) ∧
      mahalanobisNorm (adamProxyPDiag ℓ x w) (adamProxyUpdate ℓ x w) = 1 ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        mahalanobisNorm (adamProxyPDiag ℓ x w) v = 1 →
          ⟪empGrad ℓ x w, v⟫_ℝ ≤ ⟪empGrad ℓ x w, adamProxyUpdate ℓ x w⟫_ℝ ∧
          (⟪empGrad ℓ x w, v⟫_ℝ = ⟪empGrad ℓ x w, adamProxyUpdate ℓ x w⟫_ℝ ↔
            v = adamProxyUpdate ℓ x w)) := by
  let P := adamProxyPDiag ℓ x w; let u := adamProxyUpdate ℓ x w
  let α := adamProxyNormSqInv ℓ x w
  have hP_pos := adamProxyPDiag_pos ℓ hsep hnz w
  have hα_pos := adamProxyNormSqInv_pos ℓ hsep hnz w
  have hu_sq := mahalanobisNormSq_adamProxyUpdate ℓ hsep hnz w
  have hu_norm : mahalanobisNorm P u = 1 := by rw [mahalanobisNorm_def, hu_sq, Real.sqrt_one]
  have hident : ∀ v : EuclideanSpace ℝ (Fin d), mahalanobisNorm P v = 1 →
      ⟪empGrad ℓ x w, v⟫_ℝ - ⟪empGrad ℓ x w, -u⟫_ℝ =
        (α / 2) * mahalanobisNormSq P (v - (-u)) := fun v hv ↦ by
    have hv_sq : mahalanobisNormSq P v = 1 := by
      rw [← sq_mahalanobisNorm (fun k ↦ (hP_pos k).le) v, hv, one_pow]
    have hcross : ∑ k : Fin d, P k * (v k * u k) = α⁻¹ * ⟪empGrad ℓ x w, v⟫_ℝ := by
      rw [inner_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have htilde := (adamProxyTildeDiag_pos ℓ hnz w k).ne'
      change adamProxyPDiag ℓ x w k * (v k * adamProxyUpdate ℓ x w k) = _
      rw [adamProxyPDiag_def, adamProxyUpdate_apply_tildeDiag]
      change (adamProxyTildeDiag ℓ x w k / α) * (v k * (empGrad ℓ x w k /
        adamProxyTildeDiag ℓ x w k)) = _
      field_simp [htilde, hα_pos.ne']
    have hdiff_sq : mahalanobisNormSq P (v - (-u)) =
        mahalanobisNormSq P v + mahalanobisNormSq P u + 2 * ∑ k : Fin d, P k * (v k * u k) := by
      simp only [mahalanobisNormSq_def, sub_neg_eq_add, PiLp.add_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiff_sq, hv_sq, hu_sq, hcross, inner_neg_right, inner_empGrad_adamProxyUpdate]
    have hα_ne := hα_pos.ne'
    have hid : (α / 2) * (1 + 1 + 2 * (α⁻¹ * ⟪empGrad ℓ x w, v⟫_ℝ)) =
        ⟪empGrad ℓ x w, v⟫_ℝ + α := by
      rw [mul_add, mul_add, mul_one,
        show (α / 2) * (2 * (α⁻¹ * ⟪empGrad ℓ x w, v⟫_ℝ)) =
          (α * α⁻¹) * ⟪empGrad ℓ x w, v⟫_ℝ by ring, mul_inv_cancel₀ hα_ne, one_mul]; ring
    linarith
  have hmin : ∀ v : EuclideanSpace ℝ (Fin d), mahalanobisNorm P v = 1 →
      ⟪empGrad ℓ x w, -u⟫_ℝ ≤ ⟪empGrad ℓ x w, v⟫_ℝ ∧
      (⟪empGrad ℓ x w, -u⟫_ℝ = ⟪empGrad ℓ x w, v⟫_ℝ ↔ v = -u) := fun v hv ↦ by
    have hid := hident v hv
    have hnn := mahalanobisNormSq_nonneg (fun k ↦ (hP_pos k).le) (v - (-u))
    refine ⟨by nlinarith, ⟨fun heq ↦ ?_, fun hvu ↦ hvu ▸ rfl⟩⟩
    have hsq0 : mahalanobisNormSq P (v - (-u)) = 0 := (mul_eq_zero.mp
      (by linarith : (α / 2) * mahalanobisNormSq P (v - (-u)) = 0)).resolve_left (by positivity)
    exact sub_eq_zero.mp ((mahalanobisNorm_eq_zero_iff hP_pos).mp
      (by rw [mahalanobisNorm_def, hsq0, Real.sqrt_zero]))
  have hmax : ∀ v : EuclideanSpace ℝ (Fin d), mahalanobisNorm P v = 1 →
      ⟪empGrad ℓ x w, v⟫_ℝ ≤ ⟪empGrad ℓ x w, u⟫_ℝ ∧
      (⟪empGrad ℓ x w, v⟫_ℝ = ⟪empGrad ℓ x w, u⟫_ℝ ↔ v = u) := fun v hv ↦ by
    have hneg := hmin (-v) (by rwa [mahalanobisNorm_neg])
    rw [inner_neg_right, inner_neg_right, neg_le_neg_iff, neg_inj, neg_eq_iff_eq_neg,
      neg_neg] at hneg
    exact ⟨hneg.1, eq_comm.trans hneg.2⟩
  exact ⟨(mahalanobisNorm_neg P u).trans hu_norm, hmin, hu_norm, hmax⟩

/-- Explicit lower and upper bounds on every diagonal entry $P(w)_{k,k}$ depending only on the
dataset $\{x_i\}$: $c_1^2 \le P(w)_{k,k} \le c_2^2$. -/
theorem adamProxyPDiag_bounds {N d : ℕ} [NeZero N] [NeZero d] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    let b1 : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × Fin d ↦ |x p.1 p.2|
    let b2 : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin d ↦ |x p.1 p.2|
    let c1 : ℝ := Real.sqrt ((N : ℝ) * b1 ^ 2 / ((d : ℝ) * b2 ^ 2))
    let c2 : ℝ := (N : ℝ) * b2 / l2MaxMargin x
    c1 ^ 2 ≤ adamProxyPDiag ℓ x w k ∧ adamProxyPDiag ℓ x w k ≤ c2 ^ 2 := by
  intro b1 b2 c1 c2
  have hb1_pos : 0 < b1 := coordMinAbs_pos hnz; have hb2_pos : 0 < b2 := coordMaxAbs_pos hnz
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hγ_pos : 0 < l2MaxMargin x := l2MaxMargin_pos_of_isLinearlySeparable hsep
  let r : Fin N → ℝ := fun i ↦ |ℓ.deriv ⟪w, x i⟫_ℝ|
  have hr_pos : ∀ i, 0 < r i := fun i ↦ abs_pos.mpr (ℓ.deriv_neg _).ne
  let S₁ : ℝ := ∑ i : Fin N, r i; let S₂ : ℝ := ∑ i : Fin N, (r i) ^ 2
  have hS₁_pos : 0 < S₁ := Finset.sum_pos (fun i _ ↦ hr_pos i) Finset.univ_nonempty
  have hS₂_pos : 0 < S₂ := Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hr_pos i)) Finset.univ_nonempty
  have hsqrtS₂_pos : 0 < Real.sqrt S₂ := Real.sqrt_pos.mpr hS₂_pos
  have htilde_lo : ∀ j : Fin d, b1 * Real.sqrt S₂ ≤ adamProxyTildeDiag ℓ x w j := fun j ↦ by
    rw [adamProxyTildeDiag_def, ← Real.sqrt_sq hb1_pos.le, ← Real.sqrt_mul (sq_nonneg b1)]
    refine Real.sqrt_le_sqrt (by
      dsimp only [S₂]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [sampleGrad_apply, mul_pow, ← sq_abs (x i j), ← sq_abs (ℓ.deriv ⟪w, x i⟫_ℝ)]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb1_pos.le (coordMinAbs_le x i j) 2)
        (sq_nonneg _)).trans_eq (mul_comm _ _))
  have htilde_hi : ∀ j : Fin d, adamProxyTildeDiag ℓ x w j ≤ b2 * Real.sqrt S₂ := fun j ↦ by
    rw [adamProxyTildeDiag_def, ← Real.sqrt_sq hb2_pos.le, ← Real.sqrt_mul (sq_nonneg b2)]
    refine Real.sqrt_le_sqrt (by
      dsimp only [S₂]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [sampleGrad_apply, mul_pow, ← sq_abs (x i j), ← sq_abs (ℓ.deriv ⟪w, x i⟫_ℝ)]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_coordMaxAbs x i j) 2)
        (sq_nonneg _)).trans_eq (mul_comm _ _))
  have hα_pos := adamProxyNormSqInv_pos ℓ hsep hnz w
  have hc1_sq : c1 ^ 2 = (N : ℝ) * b1 ^ 2 / ((d : ℝ) * b2 ^ 2) := Real.sq_sqrt (by positivity)
  have hlow : c1 ^ 2 ≤ adamProxyPDiag ℓ x w k := by
    have hgrad_sq : ∀ j : Fin d, (empGrad ℓ x w j) ^ 2 ≤ (b2 / (N : ℝ) * S₁) ^ 2 := fun j ↦ by
      have habs : |empGrad ℓ x w j| ≤ b2 / (N : ℝ) * S₁ := by
        rw [empGrad_apply, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
        have hsum : |∑ i : Fin N, ℓ.deriv ⟪w, x i⟫_ℝ * x i j| ≤ ∑ i : Fin N, r i * b2 :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_coord_le_coordMaxAbs x i j)
              (hr_pos i).le)
        rw [← Finset.sum_mul] at hsum
        exact (mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hN_pos).le).trans_eq
          (by dsimp only [S₁]; ring)
      exact (sq_abs (empGrad ℓ x w j)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hnorm_ub : adamProxyNormSqInv ℓ x w ≤
        (d : ℝ) * ((b2 / (N : ℝ) * S₁) ^ 2 / (b1 * Real.sqrt S₂)) :=
      adamProxyNormSqInv_def ℓ x w ▸ (Finset.sum_le_sum fun j _ ↦ div_le_div₀ (by positivity)
        (hgrad_sq j) (mul_pos hb1_pos hsqrtS₂_pos) (htilde_lo j)).trans_eq (by simp)
    have hcs : S₁ ^ 2 ≤ (N : ℝ) * S₂ := by
      simpa [S₁, S₂] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := r)
    rw [adamProxyPDiag_def, le_div_iff₀ hα_pos]
    refine (mul_le_mul_of_nonneg_left hnorm_ub (sq_nonneg c1)).trans ?_; rw [hc1_sq]
    have h1 : ((N : ℝ) * b1 ^ 2 / ((d : ℝ) * b2 ^ 2)) *
        ((d : ℝ) * ((b2 / (N : ℝ) * S₁) ^ 2 / (b1 * Real.sqrt S₂))) =
        b1 * (S₁ ^ 2 / ((N : ℝ) * Real.sqrt S₂)) := by
      field_simp [hb1_pos.ne', hb2_pos.ne', hN_pos.ne', hd_pos.ne', hsqrtS₂_pos.ne']
    have hS2_div : S₂ / Real.sqrt S₂ = Real.sqrt S₂ :=
      (div_eq_iff hsqrtS₂_pos.ne').mpr (Real.mul_self_sqrt hS₂_pos.le).symm
    have h2 : b1 * ((N : ℝ) * S₂ / ((N : ℝ) * Real.sqrt S₂)) = b1 * Real.sqrt S₂ := by
      rw [mul_div_mul_left _ _ hN_pos.ne', hS2_div]
    exact (h1.trans_le (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcs
      (by positivity)) hb1_pos.le)).trans (h2.trans_le (htilde_lo k))
  have hhigh : adamProxyPDiag ℓ x w k ≤ c2 ^ 2 := by
    obtain ⟨u, hu, _⟩ := existsUnique_isL2MaxMarginDir hsep
    have hunorm := norm_eq_one_of_isL2MaxMarginDir hsep hu
    have humin : minMargin x u = l2MaxMargin x := ((isL2MaxMarginDir_iff x u).mp hu).2
    have hinner_ge : (l2MaxMargin x / (N : ℝ)) * S₁ ≤ ⟪u, -empGrad ℓ x w⟫_ℝ := by
      rw [inner_neg_right, empGrad_def, real_inner_smul_right, inner_sum, ← mul_neg,
        ← Finset.sum_neg_distrib]
      have hterm : ∑ i : Fin N, (-⟪u, sampleGrad ℓ x i w⟫_ℝ) = ∑ i : Fin N, r i * ⟪u, x i⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [sampleGrad_def, real_inner_smul_right]; dsimp only [r]
          rw [abs_of_neg (ℓ.deriv_neg _)]; ring
      rw [hterm, show (l2MaxMargin x / (N : ℝ)) * S₁ =
          (N : ℝ)⁻¹ * ∑ i : Fin N, r i * l2MaxMargin x from by
        dsimp only [S₁]; rw [← Finset.sum_mul]; ring]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (humin ▸ minMargin_le x u i) (hr_pos i).le)
        (inv_pos.mpr hN_pos).le
    have htilde_pos := adamProxyTildeDiag_pos ℓ hnz w
    have hnorm_u_sq : mahalanobisNormSq (adamProxyTildeDiag ℓ x w) u ≤ b2 * Real.sqrt S₂ := by
      rw [mahalanobisNormSq_def]
      exact (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (htilde_hi j)
        (sq_nonneg _)).trans_eq (by rw [← Finset.mul_sum, ← norm_sq_eq_sum, hunorm, one_pow,
          mul_one])
    have hnorm_g_sq :
        mahalanobisNormSq (fun j ↦ (adamProxyTildeDiag ℓ x w j)⁻¹) (-empGrad ℓ x w) =
          adamProxyNormSqInv ℓ x w := by
      rw [mahalanobisNormSq_def, adamProxyNormSqInv_def]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.neg_apply, neg_sq]; ring
    have hcs_sq : ((l2MaxMargin x / (N : ℝ)) * S₁) ^ 2 ≤
        (b2 * Real.sqrt S₂) * adamProxyNormSqInv ℓ x w := by
      have h1 := pow_le_pow_left₀ (by positivity) (hinner_ge.trans ((le_abs_self _).trans
        (abs_inner_le_mahalanobisNorm_mul htilde_pos u (-empGrad ℓ x w)))) 2
      rw [mul_pow (mahalanobisNorm (adamProxyTildeDiag ℓ x w) u),
        sq_mahalanobisNorm (fun j ↦ (htilde_pos j).le),
        sq_mahalanobisNorm (fun j ↦ inv_nonneg.mpr (htilde_pos j).le), hnorm_g_sq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hnorm_u_sq hα_pos.le)
    have hS2_le : S₂ ≤ S₁ ^ 2 := by
      simpa [S₁, S₂] using sum_sq_le_sq_sum_of_nonneg Finset.univ fun i _ ↦ (hr_pos i).le
    have hprod : adamProxyTildeDiag ℓ x w k * ((l2MaxMargin x / (N : ℝ)) * S₁) ^ 2 ≤
        c2 ^ 2 * adamProxyNormSqInv ℓ x w * ((l2MaxMargin x / (N : ℝ)) * S₁) ^ 2 := by
      have h1 := mul_le_mul (htilde_hi k) hcs_sq (by positivity) (by positivity)
      have h2 : (b2 * Real.sqrt S₂) * ((b2 * Real.sqrt S₂) * adamProxyNormSqInv ℓ x w) =
          b2 ^ 2 * S₂ * adamProxyNormSqInv ℓ x w := by
        rw [show (b2 * Real.sqrt S₂) * ((b2 * Real.sqrt S₂) * adamProxyNormSqInv ℓ x w) =
          b2 ^ 2 * (Real.sqrt S₂ * Real.sqrt S₂) * adamProxyNormSqInv ℓ x w by ring,
          Real.mul_self_sqrt hS₂_pos.le]
      have h3 : b2 ^ 2 * S₂ * adamProxyNormSqInv ℓ x w ≤
          c2 ^ 2 * adamProxyNormSqInv ℓ x w * ((l2MaxMargin x / (N : ℝ)) * S₁) ^ 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS2_le (sq_nonneg _))
          hα_pos.le).trans_eq (by dsimp only [c2]; field_simp [hN_pos.ne', hγ_pos.ne'])
      exact h1.trans (h2 ▸ h3)
    rw [adamProxyPDiag_def, div_le_iff₀ hα_pos]
    exact le_of_mul_le_mul_right hprod (by positivity : 0 < ((l2MaxMargin x / (N : ℝ)) * S₁) ^ 2)
  exact ⟨hlow, hhigh⟩

/-- Explicit Mahalanobis norm equivalence with constants $c_1, c_2$. -/
theorem mahalanobisNorm_adamProxyPDiag_bounds {N d : ℕ} [NeZero N] [NeZero d] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (v w : EuclideanSpace ℝ (Fin d)) :
    let b1 : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × Fin d ↦ |x p.1 p.2|
    let b2 : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin d ↦ |x p.1 p.2|
    let c1 : ℝ := Real.sqrt ((N : ℝ) * b1 ^ 2 / ((d : ℝ) * b2 ^ 2))
    let c2 : ℝ := (N : ℝ) * b2 / l2MaxMargin x
    c1 * ‖v‖ ≤ mahalanobisNorm (adamProxyPDiag ℓ x w) v ∧
      mahalanobisNorm (adamProxyPDiag ℓ x w) v ≤ c2 * ‖v‖ := by
  intro b1 b2 c1 c2
  have hc2_nn : 0 ≤ c2 := div_nonneg (mul_nonneg (Nat.cast_nonneg N) (coordMaxAbs_pos hnz).le)
    (l2MaxMargin_pos_of_isLinearlySeparable hsep).le
  have hsq_lo : (c1 * ‖v‖) ^ 2 ≤ mahalanobisNormSq (adamProxyPDiag ℓ x w) v := by
    rw [mul_pow, norm_sq_eq_sum, mahalanobisNormSq_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (adamProxyPDiag_bounds ℓ hsep hnz w k).1 (sq_nonneg _)
  have hsq_hi : mahalanobisNormSq (adamProxyPDiag ℓ x w) v ≤ (c2 * ‖v‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_sum, mahalanobisNormSq_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (adamProxyPDiag_bounds ℓ hsep hnz w k).2 (sq_nonneg _)
  rw [mahalanobisNorm_def]
  exact ⟨(Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).symm ▸
      Real.sqrt_le_sqrt hsq_lo,
    (Real.sqrt_sq (mul_nonneg hc2_nn (norm_nonneg v))).symm ▸ Real.sqrt_le_sqrt hsq_hi⟩

/-- Uniform norm equivalence between the `AdamProxy` preconditioner norm $\|\cdot\|_{P(w)}$
and the Euclidean norm $\|\cdot\|_2$ with constants depending only on $\{x_i\}$. -/
theorem lemma_AdamProxy_property_b {N d : ℕ} [NeZero N] [NeZero d]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (ℓ : SurrogateLoss) (v w : EuclideanSpace ℝ (Fin d)),
        c₁ * ‖v‖ ≤ mahalanobisNorm (adamProxyPDiag ℓ x w) v ∧
        mahalanobisNorm (adamProxyPDiag ℓ x w) v ≤ c₂ * ‖v‖ := by
  have hb1 : 0 < coordMinAbs x := coordMinAbs_pos hnz
  have hb2 : 0 < coordMaxAbs x := coordMaxAbs_pos hnz
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hγ := l2MaxMargin_pos_of_isLinearlySeparable hsep
  exact ⟨Real.sqrt ((N : ℝ) * coordMinAbs x ^ 2 / ((d : ℝ) * coordMaxAbs x ^ 2)),
    (N : ℝ) * coordMaxAbs x / l2MaxMargin x,
    Real.sqrt_pos.mpr (by positivity), div_pos (mul_pos hN hb2) hγ,
    fun ℓ v w ↦ mahalanobisNorm_adamProxyPDiag_bounds ℓ hsep hnz v w⟩

/-- Uniform positive lower bound $\|\mathrm{Prx}(w)\|_2 \ge 1 / c_2$ on the `AdamProxy` update. -/
theorem norm_adamProxyUpdate_ge {N d : ℕ} [NeZero N] [NeZero d] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (w : EuclideanSpace ℝ (Fin d)) :
    let b2 : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin d ↦ |x p.1 p.2|
    let c2 : ℝ := (N : ℝ) * b2 / l2MaxMargin x
    1 / c2 ≤ ‖adamProxyUpdate ℓ x w‖ := by
  intro b2 c2
  have hc2_pos : 0 < c2 := div_pos
    (mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) (coordMaxAbs_pos hnz))
    (l2MaxMargin_pos_of_isLinearlySeparable hsep)
  have hle := (mahalanobisNorm_adamProxyPDiag_bounds ℓ hsep hnz (adamProxyUpdate ℓ x w) w).2
  rw [(lemma_AdamProxy_property_a ℓ hsep hnz w).2.2.1] at hle
  rwa [one_div, inv_le_iff_one_le_mul₀' hc2_pos]

/-! ### 2. Loss Convergence (`prop:AdamProxyMinimizesLoss`) -/

/-- Strict positivity of the explicit step-size bound `adamProxyStepBound x`. -/
theorem adamProxyStepBound_pos {N d : ℕ} [NeZero N] [NeZero d]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) : 0 < adamProxyStepBound x := by
  rw [adamProxyStepBound_def]
  have hb1 := coordMinAbs_pos hnz; have hb2 := coordMaxAbs_pos hnz
  have hr := maxDataNorm_pos hnz; have hγ := l2MaxMargin_pos_of_isLinearlySeparable hsep
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  change 0 < min (1 / (maxDataNorm x / Real.sqrt ((N : ℝ) * coordMinAbs x ^ 2 /
    ((d : ℝ) * coordMaxAbs x ^ 2)))) ((l2MaxMargin x /
      ((N : ℝ) * coordMaxAbs x / l2MaxMargin x)) /
    ((maxDataNorm x / Real.sqrt ((N : ℝ) * coordMinAbs x ^ 2 /
      ((d : ℝ) * coordMaxAbs x ^ 2))) ^ 2 * Real.exp 1))
  exact lt_min (by positivity) (by positivity)

private theorem empLoss_directional_taylor_le {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w u : EuclideanSpace ℝ (Fin d)) {M : ℝ}
    (hM : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv2 ⟪w + θ • u, x i⟫_ℝ * (⟪u, x i⟫_ℝ) ^ 2 ≤ M) :
    empLoss ℓ x (w + u) ≤ empLoss ℓ x w + ⟪empGrad ℓ x w, u⟫_ℝ + M / 2 := by
  have hanti_Icc : ∀ (h h' : ℝ → ℝ), (∀ s, HasDerivAt h (h' s) s) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, h' s ≤ 0) → ∀ s ∈ Set.Icc (0 : ℝ) 1, h s ≤ h 0 :=
    fun h h' hd hle s hs ↦ antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn
      (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t ht ↦ hle t (interior_subset ht))
      ⟨le_rfl, zero_le_one⟩ hs hs.1
  let f : ℝ → ℝ := fun θ ↦ empLoss ℓ x (w + θ • u)
  let f' : ℝ → ℝ := fun θ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv ⟪w + θ • u, x i⟫_ℝ * ⟪u, x i⟫_ℝ
  let f'' : ℝ → ℝ := fun θ ↦
    (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv2 ⟪w + θ • u, x i⟫_ℝ * (⟪u, x i⟫_ℝ) ^ 2
  have hlin : ∀ (i : Fin N) (θ : ℝ),
      HasDerivAt (fun s : ℝ ↦ ⟪w + s • u, x i⟫_ℝ) ⟪u, x i⟫_ℝ θ := fun i θ ↦ by
    rw [show (fun s : ℝ ↦ ⟪w + s • u, x i⟫_ℝ) = fun s ↦ ⟪w, x i⟫_ℝ + s * ⟪u, x i⟫_ℝ from
      funext fun s ↦ by rw [inner_add_left, real_inner_smul_left]]
    simpa using ((hasDerivAt_id θ).mul_const ⟪u, x i⟫_ℝ).const_add ⟪w, x i⟫_ℝ
  have hf_deriv : ∀ θ : ℝ, HasDerivAt f (f' θ) θ := fun θ ↦ by
    rw [show f = fun s ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.eval ⟪w + s • u, x i⟫_ℝ from
      funext fun s ↦ by simp only [f, empLoss_def, sampleLoss_def]]
    exact (HasDerivAt.fun_sum fun i _ ↦ (ℓ.hasDerivAt_eval _).comp θ (hlin i θ)).const_mul _
  have hf'_deriv : ∀ θ : ℝ, HasDerivAt f' (f'' θ) θ := fun θ ↦
    (HasDerivAt.fun_sum fun i _ ↦ by
      simpa [sq, mul_assoc] using
        ((ℓ.hasDerivAt_deriv _).comp θ (hlin i θ)).mul_const ⟪u, x i⟫_ℝ).const_mul (N : ℝ)⁻¹
  let g' : ℝ → ℝ := fun θ ↦ f' θ - f' 0 - M * θ
  have hg'_nonpos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, g' θ ≤ 0 := fun θ hθ ↦
    (by simp [g'] : g' 0 = 0) ▸ hanti_Icc g' (fun s ↦ f'' s - M)
      (fun s ↦ ((hf'_deriv s).sub_const (f' 0)).sub
        (by simpa using (hasDerivAt_id s).const_mul M))
      (fun s hs ↦ sub_nonpos.mpr (hM s hs)) θ hθ
  let g : ℝ → ℝ := fun θ ↦ f θ - f 0 - θ * f' 0 - (1 / 2 : ℝ) * M * θ ^ 2
  have hg1 : g 1 ≤ g 0 := hanti_Icc g g' (fun θ ↦ ((hf_deriv θ).sub_const (f 0)).sub
      (by simpa using (hasDerivAt_id θ).mul_const (f' 0)) |>.sub (by
        convert (hasDerivAt_pow 2 θ).const_mul ((1 / 2 : ℝ) * M) using 1; norm_num; ring))
    hg'_nonpos 1 ⟨zero_le_one, le_rfl⟩
  have hf'0 : f' 0 = ⟪empGrad ℓ x w, u⟫_ℝ := by
    rw [empGrad_def, real_inner_smul_left, sum_inner]
    exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by
      rw [zero_smul, add_zero, sampleGrad_def, real_inner_smul_left, real_inner_comm (x i) u])
  dsimp only [g, f] at hg1
  simp only [one_smul, zero_smul, add_zero, one_mul, one_pow, mul_one, sub_self, zero_mul] at hg1
  linarith

private theorem mahalanobisNorm_inv_empGrad_eq {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) (w : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNorm (fun k ↦ (adamProxyPDiag ℓ x w k)⁻¹) (empGrad ℓ x w) =
      adamProxyNormSqInv ℓ x w := by
  rw [mahalanobisNorm_def, show mahalanobisNormSq (fun k ↦ (adamProxyPDiag ℓ x w k)⁻¹)
      (empGrad ℓ x w) = (adamProxyNormSqInv ℓ x w) ^ 2 from by
    rw [mahalanobisNormSq_def, sq]; nth_rw 2 [adamProxyNormSqInv_def]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [adamProxyPDiag_def, inv_div]; ring]
  exact Real.sqrt_sq (adamProxyNormSqInv_pos ℓ hsep hnz w).le

/-- Explicit loss convergence guarantee for `AdamProxy` under `adamProxyStepBound x`. -/
theorem prop_AdamProxyMinimizesLoss_explicit {N d : ℕ} [NeZero N] [NeZero d]
    (ℓ : SurrogateLoss) {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsep : IsLinearlySeparable x) (hnz : HasNonzeroCoords x)
    {η : ℕ → ℝ} (hη_nn : ∀ t, 0 ≤ η t) (hη_ub : ∀ t, η t ≤ adamProxyStepBound x)
    (hη_sum : Tendsto (fun T ↦ ∑ t ∈ Finset.range T, η t) atTop atTop)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t ↦ empLoss ℓ x (adamProxyW ℓ x η w₀ t)) atTop (𝓝 0) := by
  let b1 := coordMinAbs x; let b2 := coordMaxAbs x; let rMax := maxDataNorm x
  let c1 : ℝ := Real.sqrt ((N : ℝ) * b1 ^ 2 / ((d : ℝ) * b2 ^ 2))
  let c2 : ℝ := (N : ℝ) * b2 / l2MaxMargin x
  let dP : ℝ := rMax / c1; let gInf : ℝ := l2MaxMargin x / c2
  have hb1_pos : 0 < b1 := coordMinAbs_pos hnz; have hb2_pos : 0 < b2 := coordMaxAbs_pos hnz
  have hrMax_pos : 0 < rMax := maxDataNorm_pos hnz
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hγ_pos : 0 < l2MaxMargin x := l2MaxMargin_pos_of_isLinearlySeparable hsep
  have hc1_pos : 0 < c1 := Real.sqrt_pos.mpr (by positivity)
  have hc2_pos : 0 < c2 := div_pos (mul_pos hN_pos hb2_pos) hγ_pos
  have hdP_pos : 0 < dP := div_pos hrMax_pos hc1_pos
  have hgInf_pos : 0 < gInf := div_pos hγ_pos hc2_pos
  have hstep_eq : adamProxyStepBound x = min (1 / dP) (gInf / (dP ^ 2 * Real.exp 1)) :=
    adamProxyStepBound_def x
  have hη_dP : ∀ t, η t * dP ≤ 1 := fun t ↦
    (mul_le_mul_of_nonneg_right ((hη_ub t).trans (hstep_eq ▸ min_le_left _ _))
      hdP_pos.le).trans_eq (by field_simp [hdP_pos.ne'])
  have hη_gInf : ∀ t, η t * dP ^ 2 * Real.exp 1 ≤ gInf := fun t ↦ by
    have h2 := mul_le_mul_of_nonneg_right ((hη_ub t).trans (hstep_eq ▸ min_le_right _ _))
      (mul_nonneg (sq_nonneg dP) (Real.exp_pos 1).le)
    rw [div_mul_cancel₀ _ (by positivity)] at h2; linarith
  obtain ⟨uStar, huStar, _⟩ := existsUnique_isL2MaxMarginDir hsep
  have huStar_norm := norm_eq_one_of_isL2MaxMarginDir hsep huStar
  have huStar_margin : minMargin x uStar = l2MaxMargin x :=
    ((isL2MaxMarginDir_iff x uStar).mp huStar).2
  have hdescent : ∀ t : ℕ,
      empLoss ℓ x (adamProxyW ℓ x η w₀ (t + 1)) ≤
        empLoss ℓ x (adamProxyW ℓ x η w₀ t) -
          (η t / 2) * adamProxyNormSqInv ℓ x (adamProxyW ℓ x η w₀ t) ∧
      gInf * proxyFn ℓ x (adamProxyW ℓ x η w₀ t) ≤
        adamProxyNormSqInv ℓ x (adamProxyW ℓ x η w₀ t) := fun t ↦ by
    let wt := adamProxyW ℓ x η w₀ t; let m := adamProxyPDiag ℓ x wt
    have hm_pos : ∀ k, 0 < m k := adamProxyPDiag_pos ℓ hsep hnz wt
    have hr_le : ∀ i : Fin N, mahalanobisNorm (fun k ↦ (m k)⁻¹) (x i) ≤ dP := fun i ↦ by
      rw [mahalanobisNorm_def, ← Real.sqrt_sq hdP_pos.le]; refine Real.sqrt_le_sqrt ?_
      rw [mahalanobisNormSq_def]
      calc ∑ k : Fin d, (m k)⁻¹ * (x i k) ^ 2
          ≤ ∑ k : Fin d, (c1 ^ 2)⁻¹ * (x i k) ^ 2 := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hc1_pos)
              (adamProxyPDiag_bounds ℓ hsep hnz wt k).1) (sq_nonneg _)
        _ = (c1 ^ 2)⁻¹ * ‖x i‖ ^ 2 := by rw [← Finset.mul_sum, ← norm_sq_eq_sum]
        _ ≤ (c1 ^ 2)⁻¹ * rMax ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
            (Finset.le_sup' (fun j : Fin N ↦ ‖x j‖) (Finset.mem_univ i)) 2) (by positivity)
        _ = dP ^ 2 := by dsimp only [dP]; ring
    have hrad_le : mahalanobisDataRadius m x ≤ dP :=
      mahalanobisDataRadius_def m x ▸ Finset.sup'_le _ _ fun i _ ↦ hr_le i
    have hg_le : gInf ≤ mahalanobisMaxMargin m x := by
      let v₀ : EuclideanSpace ℝ (Fin d) := c2⁻¹ • uStar
      have hv₀_norm : mahalanobisNorm m v₀ ≤ 1 := by
        have h1 := (mahalanobisNorm_adamProxyPDiag_bounds ℓ hsep hnz v₀ wt).2
        change mahalanobisNorm m v₀ ≤ c2 * ‖v₀‖ at h1
        have hv₀_eucl : ‖v₀‖ = c2⁻¹ := by
          dsimp only [v₀]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc2_pos), huStar_norm, mul_one]
        rwa [hv₀_eucl, mul_inv_cancel₀ hc2_pos.ne'] at h1
      have hmin_v₀ : minMargin x v₀ = gInf := by
        dsimp only [v₀, gInf]
        rw [minMargin_smul_of_nonneg x (inv_pos.mpr hc2_pos).le, huStar_margin]; ring
      have hle_max := minMargin_le_normMaxMargin (mahalanobisSeminorm m)
        (fun w hw ↦ (mahalanobisNorm_eq_zero_iff hm_pos).mp
          ((mahalanobisSeminorm_apply (fun k ↦ (hm_pos k).le) w) ▸ hw))
        x (by rwa [mahalanobisSeminorm_apply (fun k ↦ (hm_pos k).le)])
      have hset : {u | mahalanobisSeminorm m u ≤ 1} = {u | mahalanobisNorm m u ≤ 1} := by
        ext u; simp [mahalanobisSeminorm_apply (fun k ↦ (hm_pos k).le)]
      rw [normMaxMargin_def, hset, ← mahalanobisMaxMargin_def] at hle_max; linarith
    have hgInf_bound : gInf * proxyFn ℓ x wt ≤ adamProxyNormSqInv ℓ x wt := by
      have h1 := mahalanobisMaxMargin_mul_proxyFn_le_mahalanobisNorm_empGrad ℓ hm_pos x wt
      rw [mahalanobisNorm_inv_empGrad_eq ℓ hsep hnz wt] at h1
      exact (mul_le_mul_of_nonneg_right hg_le (proxyFn_pos ℓ x wt).le).trans h1
    let step : EuclideanSpace ℝ (Fin d) := -(η t • adamProxyUpdate ℓ x wt)
    have hstep_norm1 := (lemma_AdamProxy_property_a ℓ hsep hnz wt).2.2.1
    have hM_bound : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv2 ⟪wt + θ • step, x i⟫_ℝ * (⟪step, x i⟫_ℝ) ^ 2 ≤
          η t ^ 2 * dP ^ 2 * Real.exp 1 * proxyFn ℓ x wt := fun θ hθ ↦ by
      have hinner_sq : ∀ i : Fin N, (⟪step, x i⟫_ℝ) ^ 2 ≤ (η t * dP) ^ 2 := fun i ↦ by
        have habs : |⟪step, x i⟫_ℝ| ≤ η t * dP := by
          dsimp only [step]
          rw [inner_neg_left, real_inner_smul_left, abs_neg, abs_mul, abs_of_nonneg (hη_nn t)]
          have hcs := abs_inner_le_mahalanobisNorm_mul hm_pos (adamProxyUpdate ℓ x wt) (x i)
          rw [hstep_norm1, one_mul] at hcs
          exact mul_le_mul_of_nonneg_left (hcs.trans (hr_le i)) (hη_nn t)
        exact (sq_abs ⟪step, x i⟫_ℝ).symm ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hpert : proxyFn ℓ x (wt + θ • step) ≤ Real.exp 1 * proxyFn ℓ x wt := by
        have h1 := proxyFn_le_exp_mahalanobisDataRadius_mul_mahalanobisNorm ℓ hm_pos x wt
          (wt + θ • step)
        have hdiff_norm : mahalanobisNorm m ((wt + θ • step) - wt) ≤ η t := by
          rw [add_sub_cancel_left]; dsimp only [step]
          rw [smul_neg, mahalanobisNorm_neg, mahalanobisNorm_smul, mahalanobisNorm_smul,
            hstep_norm1, mul_one, abs_of_nonneg hθ.1, abs_of_nonneg (hη_nn t)]
          exact mul_le_of_le_one_left (hη_nn t) hθ.2
        have hexp : mahalanobisDataRadius m x * mahalanobisNorm m ((wt + θ • step) - wt) ≤ 1 :=
          ((mul_le_mul hrad_le hdiff_norm (mahalanobisNorm_nonneg _ _) hdP_pos.le).trans_eq
            (mul_comm _ _)).trans (hη_dP t)
        exact h1.trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr hexp) (proxyFn_pos ℓ x wt).le)
      calc (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv2 ⟪wt + θ • step, x i⟫_ℝ * (⟪step, x i⟫_ℝ) ^ 2
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv2 ⟪wt + θ • step, x i⟫_ℝ * (η t * dP) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hinner_sq i) (ℓ.deriv2_pos _).le) (inv_pos.mpr hN_pos).le
        _ = (η t * dP) ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv2 ⟪wt + θ • step, x i⟫_ℝ) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ (η t * dP) ^ 2 * proxyFn ℓ x (wt + θ • step) :=
            mul_le_mul_of_nonneg_left (lemma_proxy_c ℓ x (wt + θ • step)) (sq_nonneg _)
        _ ≤ (η t * dP) ^ 2 * (Real.exp 1 * proxyFn ℓ x wt) :=
            mul_le_mul_of_nonneg_left hpert (sq_nonneg _)
        _ = η t ^ 2 * dP ^ 2 * Real.exp 1 * proxyFn ℓ x wt := by ring
    have htay := empLoss_directional_taylor_le ℓ x wt step hM_bound
    have hgrad_step : ⟪empGrad ℓ x wt, step⟫_ℝ = -η t * adamProxyNormSqInv ℓ x wt := by
      dsimp only [step]; rw [inner_neg_right, real_inner_smul_right, inner_empGrad_adamProxyUpdate]
      ring
    have hquad_le : (η t ^ 2 * dP ^ 2 * Real.exp 1 * proxyFn ℓ x wt) / 2 ≤
        (η t / 2) * adamProxyNormSqInv ℓ x wt := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hη_gInf t) (hη_nn t))
        (proxyFn_pos ℓ x wt).le
      have h2 := mul_le_mul_of_nonneg_left hgInf_bound (hη_nn t); linarith
    rw [show adamProxyW ℓ x η w₀ (t + 1) = wt + step from by rw [adamProxyW_succ, sub_eq_add_neg]]
    exact ⟨by linarith [htay, hgrad_step, hquad_le], hgInf_bound⟩
  have hanti : Antitone (fun t ↦ empLoss ℓ x (adamProxyW ℓ x η w₀ t)) :=
    antitone_nat_of_succ_le fun t ↦ by
      have hnn := mul_nonneg (div_nonneg (hη_nn t) zero_le_two)
        (adamProxyNormSqInv_pos ℓ hsep hnz (adamProxyW ℓ x η w₀ t)).le
      linarith [(hdescent t).1]
  have hsum_ub : ∀ T : ℕ,
      (gInf / 2) * ∑ t ∈ Finset.range T, η t * proxyFn ℓ x (adamProxyW ℓ x η w₀ t) ≤
        empLoss ℓ x w₀ := fun T ↦ by
    have hterm : ∀ t : ℕ, (gInf / 2) * (η t * proxyFn ℓ x (adamProxyW ℓ x η w₀ t)) ≤
        empLoss ℓ x (adamProxyW ℓ x η w₀ t) - empLoss ℓ x (adamProxyW ℓ x η w₀ (t + 1)) :=
      fun t ↦ by
        have hd := hdescent t; have := mul_le_mul_of_nonneg_left hd.2 (hη_nn t); linarith [hd.1]
    rw [Finset.mul_sum]
    have htel := (Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hterm t).trans_eq
      (Finset.sum_range_sub' (fun t ↦ empLoss ℓ x (adamProxyW ℓ x η w₀ t)) T)
    have hpos_T := empLoss_pos ℓ x (adamProxyW ℓ x η w₀ T); rw [adamProxyW_zero] at htel; linarith
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := min (ε / 2) (1 / (4 * (N : ℝ)))
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by positivity)
  have hex_small : ∃ t₀ : ℕ, proxyFn ℓ x (adamProxyW ℓ x η w₀ t₀) < δ := by
    by_contra h; push Not at h
    have hsum_le : ∀ T : ℕ, δ * ∑ t ∈ Finset.range T, η t ≤
        ∑ t ∈ Finset.range T, η t * proxyFn ℓ x (adamProxyW ℓ x η w₀ t) := fun T ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h t) (hη_nn t)
    obtain ⟨T, hT⟩ := (tendsto_atTop_atTop.mp hη_sum) ((empLoss ℓ x w₀ + 1) / ((gInf / 2) * δ))
    have hc : 0 < (gInf / 2) * δ := mul_pos (half_pos hgInf_pos) hδ_pos
    have hlow : (gInf / 2) * δ * ∑ t ∈ Finset.range T, η t ≤ empLoss ℓ x w₀ := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hsum_le T) (half_pos hgInf_pos).le).trans (hsum_ub T)
    have hcontr := (div_le_iff₀' hc).mp (hT T le_rfl); linarith
  obtain ⟨t₀, ht₀⟩ := hex_small
  have ht₀_small : proxyFn ℓ x (adamProxyW ℓ x η w₀ t₀) < 1 / (2 * (N : ℝ)) :=
    ht₀.trans_le ((min_le_right _ _).trans
      (one_div_lt_one_div_of_lt (by positivity) (by linarith)).le)
  have hm_pos : ∀ i : Fin N, 0 ≤ ⟪adamProxyW ℓ x η w₀ t₀, x i⟫_ℝ := fun i ↦
    (lemma_small_loss_linsep ℓ x (adamProxyW ℓ x η w₀ t₀) (Or.inl ht₀_small) i).le
  have hloss_t₀ : empLoss ℓ x (adamProxyW ℓ x η w₀ t₀) < ε := by
    have h1 := empLoss_le_two_mul_proxyFn_of_nonneg_margins ℓ x (adamProxyW ℓ x η w₀ t₀) hm_pos
    linarith [min_le_left (ε / 2) (1 / (4 * (N : ℝ)))]
  refine ⟨t₀, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (empLoss_pos ℓ x _)]
  exact (hanti ht).trans_lt hloss_t₀

/-- Existence of a dataset-dependent step-size threshold guaranteeing that `AdamProxy` drives the
empirical risk to zero. -/
theorem prop_AdamProxyMinimizesLoss {N d : ℕ} [NeZero N] [NeZero d]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (hnz : HasNonzeroCoords x) :
    ∃ η_max > 0, ∀ (ℓ : SurrogateLoss) (η : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)),
      (∀ t, 0 ≤ η t) → (∀ t, η t ≤ η_max) →
      Tendsto (fun T ↦ ∑ t ∈ Finset.range T, η t) atTop atTop →
      Tendsto (fun t ↦ empLoss ℓ x (adamProxyW ℓ x η w₀ t)) atTop (𝓝 0) :=
  ⟨adamProxyStepBound x, adamProxyStepBound_pos hsep hnz, fun ℓ _ w₀ hη_nn hη_ub hη_sum ↦
    prop_AdamProxyMinimizesLoss_explicit ℓ hsep hnz hη_nn hη_ub hη_sum w₀⟩

/-! ### 3. Directional-Convergence Assumption and Limit-Point Lemma -/

/-- Directional-convergence assumption for `AdamProxy`: nonnegative step sizes bounded by
`adamProxyStepBound x` with divergent sum, together with convergent normalized weights and
normalized updates. -/
def IsAdamProxyAssump {N d : ℕ} [NeZero N] [NeZero d] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (w₀ wHat deltaHat : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t, 0 ≤ η t) ∧ (∀ t, η t ≤ adamProxyStepBound x) ∧
  Tendsto (fun T ↦ ∑ t ∈ Finset.range T, η t) atTop atTop ∧
  Tendsto (fun t ↦ ‖adamProxyW ℓ x η w₀ t‖⁻¹ • adamProxyW ℓ x η w₀ t) atTop (𝓝 wHat) ∧
  Tendsto (fun t ↦ ‖adamProxyUpdate ℓ x (adamProxyW ℓ x η w₀ t)‖⁻¹ •
    adamProxyUpdate ℓ x (adamProxyW ℓ x η w₀ t)) atTop (𝓝 deltaHat)

theorem isAdamProxyAssump_def {N d : ℕ} [NeZero N] [NeZero d] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (w₀ wHat deltaHat : EuclideanSpace ℝ (Fin d)) :
    IsAdamProxyAssump ℓ x η w₀ wHat deltaHat =
      ((∀ t, 0 ≤ η t) ∧ (∀ t, η t ≤ adamProxyStepBound x) ∧
        Tendsto (fun T ↦ ∑ t ∈ Finset.range T, η t) atTop atTop ∧
        Tendsto (fun t ↦ ‖adamProxyW ℓ x η w₀ t‖⁻¹ • adamProxyW ℓ x η w₀ t) atTop (𝓝 wHat) ∧
        Tendsto (fun t ↦ ‖adamProxyUpdate ℓ x (adamProxyW ℓ x η w₀ t)‖⁻¹ •
          adamProxyUpdate ℓ x (adamProxyW ℓ x η w₀ t)) atTop (𝓝 deltaHat)) := by rfl

@[simp, grind =]
theorem isAdamProxyAssump_iff {N d : ℕ} [NeZero N] [NeZero d] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (w₀ wHat deltaHat : EuclideanSpace ℝ (Fin d)) :
    IsAdamProxyAssump ℓ x η w₀ wHat deltaHat ↔
      ((∀ t, 0 ≤ η t) ∧ (∀ t, η t ≤ adamProxyStepBound x) ∧
        Tendsto (fun T ↦ ∑ t ∈ Finset.range T, η t) atTop atTop ∧
        Tendsto (fun t ↦ ‖adamProxyW ℓ x η w₀ t‖⁻¹ • adamProxyW ℓ x η w₀ t) atTop (𝓝 wHat) ∧
        Tendsto (fun t ↦ ‖adamProxyUpdate ℓ x (adamProxyW ℓ x η w₀ t)‖⁻¹ •
          adamProxyUpdate ℓ x (adamProxyW ℓ x η w₀ t)) atTop (𝓝 deltaHat)) :=
  Iff.rfl

end Papers.arxiv_2510_26303
