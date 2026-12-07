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

public import Papers.arxiv_2510_26303.ApproxAdam
public import Papers.arxiv_2510_26303.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Papers.arxiv_2510_26303.IncAdamApprox
import Papers.arxiv_2510_26303.TechnicalLemmas

/-!
# Implicit Bias of Per-Sample Adam on Scaled Rademacher Data

Epoch-wise weighted normalized gradient-descent approximation for `Inc-Adam` on Scaled Rademacher
(SR) datasets, existence and uniqueness of the $\ell_2$-norm-constrained weighted regularized
solution, uniform convergence of the weighted regularization path to the $\ell_2$-max-margin
direction, the large-norm comparison bound, and directional convergence of `Inc-Adam` to the
unique $\ell_2$-max-margin classifier under polynomial decaying step sizes $\eta_t = (t+2)^{-a}$
for $a \in (2/3, 1]$.

All results are proved under standard Lean axioms.

## Main declarations

- **Weighted normalized GD approximation**: `srWeight`, `srWeight_def`,
  `incAdamEpochTerm_eq_weightedGrad_srWeight`, `cor_approxGRdata`, `cor_approxGRdata_polyLR`.
- **Weighted regularized solution**: `weightedRegSet`, `weightedRegSet_def`,
  `mem_weightedRegSet_iff`, `existsUnique_mem_weightedRegSet`, `weightedRegSol`,
  `weightedRegSol_mem`, `weightedRegSol_norm_le`, `weightedRegSol_le`.
- **Regularization path & comparison**: `lemma_reg_path_uniform`, `lemma_reg_path`, `lemma_rho`.
- **Directional convergence on SR data**: `thm_GR_data`.

## Source correspondence

Anchored to `arXiv:2510.26303v3` (`0_main_iclr2026.tex`, `1_appendix.tex`):
- Section 3 (`0_main_iclr2026.tex:245-277`): `cor:approxGRdata`, `thm:GR_data`.
- Appendix E (`1_appendix.tex:347-517`): proof of `cor:approxGRdata`, regularized solution
  $\bar{w}^{\mathbf{a}}(B)$, `lemma:reg_path`, `lemma:rho`, and proof of `thm:GR_data`.
  See `Papers/arxiv_2510_26303/README.md` (`## Formalization Notes`) and
  `Papers/arxiv_2510_26303/Errata.lean` for the explicit `0 < β₂` hypothesis; `IsAdmissibleLR η`
  alone suffices without `HasAsymptoticLRRatio η`.
-/

public section

namespace Papers.arxiv_2510_26303

open Filter Topology
open scoped InnerProductSpace

/-! ### Auxiliary Helpers -/

private theorem euclid_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)

private theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ ↦ (1 : ℝ))
  simpa [mul_comm] using h

private theorem incAdamConst_pos {N : ℕ} [NeZero N] {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (hβ₂1 : β₂ < 1) :
    0 < incAdamConst N β₁ β₂ := by
  have hβ₁1 : β₁ < 1 := lt_of_le_of_lt h12 hβ₂1
  have hβ₂0 : 0 ≤ β₂ := hβ₁.trans h12
  rw [incAdamConst_def]
  exact mul_pos
    (div_pos (sub_pos.mpr hβ₁1) (sub_pos.mpr (pow_lt_one₀ hβ₁ hβ₁1 (NeZero.ne N))))
    (Real.sqrt_pos.mpr
      (div_pos (sub_pos.mpr (pow_lt_one₀ hβ₂0 hβ₂1 (NeZero.ne N))) (sub_pos.mpr hβ₂1)))

private theorem sr_coord_sq_eq {N d : ℕ} [NeZero d]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsr : IsScaledRademacher x)
    (l : Fin N) (k : Fin d) :
    (x l k) ^ 2 = (x l ⟨0, NeZero.pos d⟩) ^ 2 := by
  rw [← sq_abs (x l k), ← sq_abs (x l ⟨0, NeZero.pos d⟩),
    ((isScaledRademacher_iff x).mp hsr).1 l k ⟨0, NeZero.pos d⟩]

private theorem sr_norm_eq {N d : ℕ} [NeZero d]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsr : IsScaledRademacher x) (l : Fin N) :
    ‖x l‖ = Real.sqrt d * |x l ⟨0, NeZero.pos d⟩| := by
  have hsq : ‖x l‖ ^ 2 = (Real.sqrt d * |x l ⟨0, NeZero.pos d⟩|) ^ 2 := by
    rw [norm_sq_eq_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), sq_abs]
    simp_rw [sr_coord_sq_eq hsr l]
    simp
  have hrhs : 0 ≤ Real.sqrt d * |x l ⟨0, NeZero.pos d⟩| :=
    mul_nonneg (Real.sqrt_nonneg d) (abs_nonneg _)
  nlinarith [norm_nonneg (x l), hrhs]

private theorem norm_empGrad_pos {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    (w : EuclideanSpace ℝ (Fin d)) : 0 < ‖empGrad ℓ x w‖ :=
  (mul_pos (l2MaxMargin_pos_of_isLinearlySeparable hsep) (proxyFn_pos ℓ x w)).trans_le
    (l2MaxMargin_mul_proxyFn_le_norm_empGrad ℓ x w)

private theorem sr_denom_pos {N d : ℕ} [NeZero d] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsr : IsScaledRademacher x)
    {β₂ : ℝ} (hβ₂ : 0 ≤ β₂) (i : Fin N) (w : EuclideanSpace ℝ (Fin d)) :
    0 < ∑ l : Fin N, β₂ ^ cyclicDiff i l *
      (ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l ⟨0, NeZero.pos d⟩) ^ 2 := by
  have hnz := (hasNonzeroCoords_iff x).mp ((isScaledRademacher_iff x).mp hsr).2.1
  have hi : 0 < β₂ ^ cyclicDiff i i * (ℓ.deriv ⟪w, x i⟫_ℝ) ^ 2 * (x i ⟨0, NeZero.pos d⟩) ^ 2 := by
    rw [cyclicDiff_self, pow_zero, one_mul]
    exact mul_pos (sq_pos_of_ne_zero (ℓ.deriv_neg _).ne)
      (sq_pos_of_ne_zero (hnz i ⟨0, NeZero.pos d⟩))
  exact hi.trans_le (Finset.single_le_sum
    (f := fun l : Fin N ↦ β₂ ^ cyclicDiff i l *
      (ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l ⟨0, NeZero.pos d⟩) ^ 2)
    (fun _ _ ↦ by positivity) (Finset.mem_univ i))

private theorem sr_base_sum_pos {N d : ℕ} [NeZero N] [NeZero d] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsr : IsScaledRademacher x)
    (w : EuclideanSpace ℝ (Fin d)) :
    0 < ∑ l : Fin N, (ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l ⟨0, NeZero.pos d⟩) ^ 2 := by
  have hnz := (hasNonzeroCoords_iff x).mp ((isScaledRademacher_iff x).mp hsr).2.1
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  have hi : 0 < (ℓ.deriv ⟪w, x i₀⟫_ℝ) ^ 2 * (x i₀ ⟨0, NeZero.pos d⟩) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero (ℓ.deriv_neg _).ne)
      (sq_pos_of_ne_zero (hnz i₀ ⟨0, NeZero.pos d⟩))
  exact hi.trans_le (Finset.single_le_sum
    (f := fun l : Fin N ↦ (ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l ⟨0, NeZero.pos d⟩) ^ 2)
    (fun _ _ ↦ by positivity) (Finset.mem_univ i₀))

private theorem data_radius_pos {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x) :
    0 < Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ ‖x i‖) := by
  obtain ⟨v, hv⟩ := (isLinearlySeparable_iff x).mp hsep
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  have hxi : 0 < ‖x i₀‖ := norm_pos_iff.mpr fun h0 ↦ by
    have := hv i₀; rw [h0, inner_zero_right] at this; exact lt_irrefl 0 this
  exact hxi.trans_le (Finset.le_sup' (f := fun i : Fin N ↦ ‖x i‖) (Finset.mem_univ i₀))

/-! ### Weighted Normalized GD Approximation on SR Data -/

/-- Effective sample weight $a_j(w)$ in the epoch-wise weighted normalized gradient-descent
representation of `Inc-Adam` on Scaled Rademacher data, including the `incAdamConst` factor. -/
noncomputable def srWeight {N d : ℕ} [NeZero d] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₁ β₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (j : Fin N) : ℝ :=
  incAdamConst N β₁ β₂ * ‖empGrad ℓ x w‖ *
    ∑ i : Fin N, β₁ ^ cyclicDiff i j /
      Real.sqrt (∑ l : Fin N, β₂ ^ cyclicDiff i l *
        (ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l ⟨0, NeZero.pos d⟩) ^ 2)

theorem srWeight_def {N d : ℕ} [NeZero d] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (β₁ β₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    srWeight ℓ x β₁ β₂ w j =
      incAdamConst N β₁ β₂ * ‖empGrad ℓ x w‖ *
        ∑ i : Fin N, β₁ ^ cyclicDiff i j /
          Real.sqrt (∑ l : Fin N, β₂ ^ cyclicDiff i l *
            (ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l ⟨0, NeZero.pos d⟩) ^ 2) := by
  rfl

/-- On Scaled Rademacher data, the leading epoch-wise update direction `incAdamEpochTerm`
equals the normalized weighted gradient with weights `srWeight`. -/
theorem incAdamEpochTerm_eq_weightedGrad_srWeight {N d : ℕ} [NeZero N] [NeZero d]
    (ℓ : SurrogateLoss) {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsr : IsScaledRademacher x)
    (β₁ β₂ : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    incAdamEpochTerm ℓ x β₁ β₂ w =
      ‖empGrad ℓ x w‖⁻¹ • weightedGrad ℓ x (srWeight ℓ x β₁ β₂ w) w := by
  have hsep := ((isScaledRademacher_iff x).mp hsr).2.2
  have hgn : ‖empGrad ℓ x w‖ ≠ 0 := (norm_empGrad_pos ℓ hsep w).ne'
  ext k
  rw [incAdamEpochTerm_apply, PiLp.smul_apply, smul_eq_mul, weightedGrad_def, euclid_sum_apply]
  set D : Fin N → ℝ := fun i ↦ Real.sqrt (∑ l : Fin N, β₂ ^ cyclicDiff i l *
    (ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l ⟨0, NeZero.pos d⟩) ^ 2)
  have hden : ∀ i : Fin N,
      Real.sqrt (∑ l : Fin N, β₂ ^ cyclicDiff i l * (sampleGrad ℓ x l w k) ^ 2) = D i := by
    intro i; dsimp [D]; congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sampleGrad_apply, mul_pow, sr_coord_sq_eq hsr l k, ← mul_assoc]
    have h0 : (⟨0, NeZero.pos d⟩ : Fin d) = 0 := Fin.ext rfl
    rw [h0]
  simp_rw [hden, PiLp.smul_apply, smul_eq_mul, srWeight_def, div_eq_inv_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  calc ∑ i : Fin N, incAdamConst N β₁ β₂ *
        ((D i)⁻¹ * ∑ j : Fin N, β₁ ^ cyclicDiff i j * sampleGrad ℓ x j w k)
      = ∑ i : Fin N, ∑ j : Fin N,
          incAdamConst N β₁ β₂ * (β₁ ^ cyclicDiff i j * (D i)⁻¹) * sampleGrad ℓ x j w k := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin N, ∑ i : Fin N,
          incAdamConst N β₁ β₂ * (β₁ ^ cyclicDiff i j * (D i)⁻¹) * sampleGrad ℓ x j w k :=
        Finset.sum_comm
    _ = ∑ j : Fin N, ‖empGrad ℓ x w‖⁻¹ *
          (incAdamConst N β₁ β₂ * ‖empGrad ℓ x w‖ *
            (∑ i : Fin N, (D i)⁻¹ * β₁ ^ cyclicDiff i j) * sampleGrad ℓ x j w k) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul, ← mul_assoc]
        congr 1
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hgn]

private theorem exists_srWeight_bounds {N d : ℕ} [NeZero N] [NeZero d] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsr : IsScaledRademacher x)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (w : EuclideanSpace ℝ (Fin d)) (j : Fin N),
        c₁ ≤ srWeight ℓ x β₁ β₂ w j ∧ srWeight ℓ x β₁ β₂ w j ≤ c₂ := by
  have hnz := (hasNonzeroCoords_iff x).mp ((isScaledRademacher_iff x).mp hsr).2.1
  have hsep := ((isScaledRademacher_iff x).mp hsr).2.2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hC_pos : 0 < incAdamConst N β₁ β₂ := incAdamConst_pos hβ₁ h12 hβ₂1
  have hγ_pos : 0 < l2MaxMargin x := l2MaxMargin_pos_of_isLinearlySeparable hsep
  let k₀ : Fin d := ⟨0, NeZero.pos d⟩
  set xMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun l : Fin N ↦ |x l k₀|)
  have hxMax_pos : 0 < xMax :=
    (abs_pos.mpr (hnz ⟨0, NeZero.pos N⟩ k₀)).trans_le
      (Finset.le_sup' (f := fun l : Fin N ↦ |x l k₀|) (Finset.mem_univ ⟨0, NeZero.pos N⟩))
  have hβ₂pow_pos : 0 < Real.sqrt (β₂ ^ (N - 1)) := Real.sqrt_pos.mpr (pow_pos hβ₂0 (N - 1))
  set c₁ : ℝ := incAdamConst N β₁ β₂ * l2MaxMargin x / ((N : ℝ) * xMax)
  set c₂ : ℝ := incAdamConst N β₁ β₂ * (Real.sqrt d * Real.sqrt N) / Real.sqrt (β₂ ^ (N - 1))
  refine ⟨c₁, c₂, by positivity, by positivity, fun w j ↦ ?_⟩
  set S : ℝ := Real.sqrt (∑ l : Fin N, (ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l k₀) ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (sr_base_sum_pos ℓ hsr w)
  set D : Fin N → ℝ := fun i ↦ Real.sqrt (∑ l : Fin N, β₂ ^ cyclicDiff i l *
    (ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l k₀) ^ 2)
  have hD_pos : ∀ i, 0 < D i := fun i ↦ Real.sqrt_pos.mpr (sr_denom_pos ℓ hsr hβ₂0.le i w)
  have hD_le : ∀ i, D i ≤ S := fun i ↦ Real.sqrt_le_sqrt <|
    Finset.sum_le_sum fun l _ ↦ by
      have h1 : β₂ ^ cyclicDiff i l ≤ 1 := pow_le_one₀ hβ₂0.le hβ₂1.le
      have hnn : 0 ≤ (ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l k₀) ^ 2 := by positivity
      calc β₂ ^ cyclicDiff i l * (ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l k₀) ^ 2
          = β₂ ^ cyclicDiff i l * ((ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l k₀) ^ 2) := by ring
        _ ≤ 1 * ((ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l k₀) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 hnn
        _ = (ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l k₀) ^ 2 := one_mul _
  have hD_ge : ∀ i, Real.sqrt (β₂ ^ (N - 1)) * S ≤ D i := fun i ↦ by
    rw [← Real.sqrt_mul (pow_nonneg hβ₂0.le (N - 1)), Finset.mul_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ ↦ ?_)
    have hpow : β₂ ^ (N - 1) ≤ β₂ ^ cyclicDiff i l :=
      pow_le_pow_of_le_one hβ₂0.le hβ₂1.le (Nat.le_sub_one_of_lt (cyclicDiff_lt i l))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)) (sq_nonneg _)
  rw [srWeight_def]
  constructor
  · have hsum_ge : S⁻¹ ≤ ∑ i : Fin N, β₁ ^ cyclicDiff i j / D i := by
      have hterm : β₁ ^ cyclicDiff j j / D j ≤ ∑ i : Fin N, β₁ ^ cyclicDiff i j / D i :=
        Finset.single_le_sum (f := fun i : Fin N ↦ β₁ ^ cyclicDiff i j / D i)
          (fun i _ ↦ div_nonneg (pow_nonneg hβ₁ _) (hD_pos i).le) (Finset.mem_univ j)
      rw [cyclicDiff_self, pow_zero, one_div] at hterm
      exact (inv_anti₀ (hD_pos j) (hD_le j)).trans hterm
    have hS_le : S ≤ xMax * ((N : ℝ) * proxyFn ℓ x w) := by
      have hsq : ∑ l : Fin N, (ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l k₀) ^ 2 ≤
          (xMax * ∑ l : Fin N, |ℓ.deriv ⟪w, x l⟫_ℝ|) ^ 2 := by
        calc ∑ l : Fin N, (ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * (x l k₀) ^ 2
            ≤ ∑ l : Fin N, (ℓ.deriv ⟪w, x l⟫_ℝ) ^ 2 * xMax ^ 2 :=
              Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (by
                rw [← sq_abs (x l k₀)]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (Finset.le_sup' (f := fun m : Fin N ↦ |x m k₀|) (Finset.mem_univ l)) 2)
                (sq_nonneg _)
          _ = xMax ^ 2 * ∑ l : Fin N, |ℓ.deriv ⟪w, x l⟫_ℝ| ^ 2 := by
              rw [← Finset.sum_mul, mul_comm]; congr 1
              exact Finset.sum_congr rfl fun l _ ↦ (sq_abs _).symm
          _ ≤ xMax ^ 2 * (∑ l : Fin N, |ℓ.deriv ⟪w, x l⟫_ℝ|) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (sum_sq_le_sq_sum Finset.univ fun l _ ↦ abs_nonneg _) (sq_nonneg _)
          _ = (xMax * ∑ l : Fin N, |ℓ.deriv ⟪w, x l⟫_ℝ|) ^ 2 := (mul_pow _ _ 2).symm
      have hsum_eq : (N : ℝ) * proxyFn ℓ x w = ∑ l : Fin N, |ℓ.deriv ⟪w, x l⟫_ℝ| := by
        rw [proxyFn_eq_inv_mul_sum_abs, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
      rw [hsum_eq]
      exact (Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (mul_nonneg hxMax_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
    have hgn_ge := l2MaxMargin_mul_proxyFn_le_norm_empGrad ℓ x w
    have hG_pos : 0 < proxyFn ℓ x w := proxyFn_pos ℓ x w
    have hratio : l2MaxMargin x / ((N : ℝ) * xMax) ≤ ‖empGrad ℓ x w‖ * S⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (mul_pos hN_pos hxMax_pos) hS_pos]
      calc l2MaxMargin x * S
          ≤ l2MaxMargin x * (xMax * ((N : ℝ) * proxyFn ℓ x w)) :=
            mul_le_mul_of_nonneg_left hS_le hγ_pos.le
        _ = (l2MaxMargin x * proxyFn ℓ x w) * ((N : ℝ) * xMax) := by ring
        _ ≤ ‖empGrad ℓ x w‖ * ((N : ℝ) * xMax) :=
            mul_le_mul_of_nonneg_right hgn_ge (mul_pos hN_pos hxMax_pos).le
    calc c₁ = incAdamConst N β₁ β₂ * (l2MaxMargin x / ((N : ℝ) * xMax)) := by dsimp [c₁]; ring
      _ ≤ incAdamConst N β₁ β₂ * (‖empGrad ℓ x w‖ * S⁻¹) :=
          mul_le_mul_of_nonneg_left hratio hC_pos.le
      _ = incAdamConst N β₁ β₂ * ‖empGrad ℓ x w‖ * S⁻¹ := (mul_assoc _ _ _).symm
      _ ≤ incAdamConst N β₁ β₂ * ‖empGrad ℓ x w‖ * ∑ i : Fin N, β₁ ^ cyclicDiff i j / D i :=
          mul_le_mul_of_nonneg_left hsum_ge (mul_nonneg hC_pos.le (norm_nonneg _))
  · have hsum_le : ∑ i : Fin N, β₁ ^ cyclicDiff i j / D i ≤
        (N : ℝ) / (Real.sqrt (β₂ ^ (N - 1)) * S) := by
      have hterm : ∀ i ∈ Finset.univ,
          β₁ ^ cyclicDiff i j / D i ≤ 1 / (Real.sqrt (β₂ ^ (N - 1)) * S) := fun i _ ↦
        div_le_div₀ zero_le_one (pow_le_one₀ hβ₁ (h12.trans hβ₂1.le))
          (mul_pos hβ₂pow_pos hS_pos) (hD_ge i)
      calc ∑ i : Fin N, β₁ ^ cyclicDiff i j / D i
          ≤ ∑ _i : Fin N, 1 / (Real.sqrt (β₂ ^ (N - 1)) * S) := Finset.sum_le_sum hterm
        _ = (N : ℝ) / (Real.sqrt (β₂ ^ (N - 1)) * S) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    have hgn_le : ‖empGrad ℓ x w‖ ≤ (N : ℝ)⁻¹ * (Real.sqrt d * Real.sqrt N * S) := by
      have hcs : ∑ l : Fin N, |ℓ.deriv ⟪w, x l⟫_ℝ| * |x l k₀| ≤ Real.sqrt N * S := by
        have hsq := sq_sum_le_card_mul_sum_sq Finset.univ
          (fun l : Fin N ↦ |ℓ.deriv ⟪w, x l⟫_ℝ| * |x l k₀|)
        rw [Finset.card_univ, Fintype.card_fin] at hsq
        have hsum_eq : ∑ l : Fin N, (|ℓ.deriv ⟪w, x l⟫_ℝ| * |x l k₀|) ^ 2 = S ^ 2 := by
          rw [Real.sq_sqrt (sr_base_sum_pos ℓ hsr w).le]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_pow, sq_abs, sq_abs]
        rw [hsum_eq] at hsq
        have hnn : 0 ≤ ∑ l : Fin N, |ℓ.deriv ⟪w, x l⟫_ℝ| * |x l k₀| :=
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
        have hsq' : (∑ l : Fin N, |ℓ.deriv ⟪w, x l⟫_ℝ| * |x l k₀|) ^ 2 ≤
            (Real.sqrt N * S) ^ 2 := by
          rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
        nlinarith [mul_nonneg (Real.sqrt_nonneg N) hS_pos.le]
      rw [empGrad_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hN_pos).le
      calc ‖∑ l : Fin N, sampleGrad ℓ x l w‖
          ≤ ∑ l : Fin N, ‖sampleGrad ℓ x l w‖ := norm_sum_le _ _
        _ = ∑ l : Fin N, |ℓ.deriv ⟪w, x l⟫_ℝ| * (Real.sqrt d * |x l k₀|) :=
            Finset.sum_congr rfl fun l _ ↦ by
              rw [sampleGrad_def, norm_smul, Real.norm_eq_abs, sr_norm_eq hsr l]
        _ = Real.sqrt d * ∑ l : Fin N, |ℓ.deriv ⟪w, x l⟫_ℝ| * |x l k₀| := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ ≤ Real.sqrt d * (Real.sqrt N * S) :=
            mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg d)
        _ = Real.sqrt d * Real.sqrt N * S := (mul_assoc _ _ _).symm
    have hprod : ‖empGrad ℓ x w‖ * ∑ i : Fin N, β₁ ^ cyclicDiff i j / D i ≤
        Real.sqrt d * Real.sqrt N / Real.sqrt (β₂ ^ (N - 1)) := by
      have h1 := mul_le_mul hgn_le hsum_le
        (Finset.sum_nonneg fun i _ ↦ div_nonneg (pow_nonneg hβ₁ _) (hD_pos i).le)
        (by positivity)
      refine h1.trans_eq ?_
      field_simp [hN_pos.ne', hS_pos.ne', hβ₂pow_pos.ne']
    calc incAdamConst N β₁ β₂ * ‖empGrad ℓ x w‖ * ∑ i : Fin N, β₁ ^ cyclicDiff i j / D i
        = incAdamConst N β₁ β₂ * (‖empGrad ℓ x w‖ * ∑ i : Fin N, β₁ ^ cyclicDiff i j / D i) :=
          mul_assoc _ _ _
      _ ≤ incAdamConst N β₁ β₂ * (Real.sqrt d * Real.sqrt N / Real.sqrt (β₂ ^ (N - 1))) :=
          mul_le_mul_of_nonneg_left hprod hC_pos.le
      _ = c₂ := by dsimp [c₂]; ring

private theorem exists_lr_step_ratio_lower {η : ℕ → ℝ} (hη : IsAdmissibleLR η) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ t : ℕ, θ * η t ≤ η (t + 1) := by
  rw [isAdmissibleLR_def] at hη; obtain ⟨hη_pos, _, _, _, hη_ema⟩ := hη
  obtain ⟨t₁, c₂, hc₂, hbound⟩ := hη_ema (1 / 2) ⟨by norm_num, by norm_num⟩ 1 zero_lt_one
  have htail : ∀ u ≥ t₁, (1 / (2 * c₂)) * η u ≤ η (u + 1) := fun u hu ↦ by
    have h1 := (Finset.single_le_sum (fun τ _ ↦ mul_nonneg (by positivity) (sub_nonneg.mpr
      (Real.one_le_exp (by linarith [Finset.sum_nonneg fun τ' (_ : τ' ∈ Finset.Icc 1 τ) ↦
        (hη_pos (u + 1 - τ')).le])))) (Finset.mem_range.mpr (by omega : 1 < u + 1 + 1))).trans
      (hbound (u + 1) (by omega))
    simp only [pow_one, one_mul, Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel] at h1
    have hhalf : (1 / 2 : ℝ) * η u ≤ c₂ * η (u + 1) :=
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (η u)]) (by norm_num)).trans h1
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  have hne : (Finset.range (t₁ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  set m : ℝ := (Finset.range (t₁ + 1)).inf' hne (fun u ↦ η (u + 1) / η u)
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff hne).mpr fun u _ ↦ div_pos (hη_pos (u + 1)) (hη_pos u)
  set θ : ℝ := min 1 (min (1 / (2 * c₂)) m)
  refine ⟨θ, lt_min zero_lt_one (lt_min (by positivity) hm_pos), min_le_left _ _, fun t ↦ ?_⟩
  rcases lt_or_ge t t₁ with ht | ht
  · exact (mul_le_mul_of_nonneg_right (((min_le_right _ _).trans (min_le_right _ _)).trans
      (Finset.inf'_le (fun u ↦ η (u + 1) / η u) (Finset.mem_range.mpr (by omega))))
      (hη_pos t).le).trans_eq (div_mul_cancel₀ _ (hη_pos t).ne')
  · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (hη_pos t).le).trans (htail t ht)

private theorem incAdam_epoch_telescope {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    incAdamW ℓ x η β₁ β₂ w₀ ((r + 1) * N) - incAdamW ℓ x η β₁ β₂ w₀ (r * N) =
      -∑ s : Fin N, η (r * N + s.val) •
        entryDivSqrt (incAdamM ℓ x η β₁ β₂ w₀ (r * N + s.val))
          (incAdamV ℓ x η β₁ β₂ w₀ (r * N + s.val)) := by
  have h : ∀ n : ℕ, incAdamW ℓ x η β₁ β₂ w₀ (r * N + n) - incAdamW ℓ x η β₁ β₂ w₀ (r * N) =
      -∑ s ∈ Finset.range n, η (r * N + s) •
        entryDivSqrt (incAdamM ℓ x η β₁ β₂ w₀ (r * N + s))
          (incAdamV ℓ x η β₁ β₂ w₀ (r * N + s)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, incAdamW_succ, Finset.sum_range_succ, neg_add, sub_right_comm, ih,
        sub_eq_add_neg]
  rw [add_mul, one_mul, h N]; congr 1
  exact (Fin.sum_univ_eq_sum_range (fun s ↦ η (r * N + s) •
    entryDivSqrt (incAdamM ℓ x η β₁ β₂ w₀ (r * N + s))
      (incAdamV ℓ x η β₁ β₂ w₀ (r * N + s))) N).symm

private theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have h1 : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b :=
    abs_sub_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg b], by linarith [Real.sqrt_nonneg a]⟩
  have h2 : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)), ← abs_mul,
      show (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) =
        Real.sqrt a ^ 2 - Real.sqrt b ^ 2 by ring, Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [← Real.sqrt_sq (abs_nonneg _)]
  exact Real.sqrt_le_sqrt
    (by rw [sq]; exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq h2)

private theorem abs_div_sub_div_le_of_half {a b a' b' : ℝ} (hb : 0 < b)
    (hdiff : |b' - b| ≤ b / 2) :
    |a' / b' - a / b| ≤ 2 * (|a' - a| / b + |a / b| * (|b' - b| / b)) := by
  have hb'_ge : b / 2 ≤ b' := by linarith [(abs_le.mp hdiff).1]
  have hb'_pos : 0 < b' := by linarith
  rw [show a' / b' - a / b = ((a' - a) - (a / b) * (b' - b)) / b' by
    field_simp [hb.ne', hb'_pos.ne']; ring, abs_div, abs_of_pos hb'_pos]
  exact ((div_le_div_of_nonneg_right ((abs_sub _ _).trans (by rw [abs_mul])) hb'_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by linarith) hb'_ge)).trans_eq (by ring)

private theorem cyclic_ratio_abs_le_sqrt_pos {N : ℕ} {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (s : Fin N)
    (g : Fin N → ℝ) :
    |∑ j : Fin N, β₁ ^ cyclicDiff s j * g j| ≤
      Real.sqrt N * Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff s j * (g j) ^ 2) := by
  set a : Fin N → ℝ := fun j ↦ Real.sqrt (β₂ ^ cyclicDiff s j) * |g j|
  set b : Fin N → ℝ := fun j ↦ β₁ ^ cyclicDiff s j / Real.sqrt (β₂ ^ cyclicDiff s j)
  have hsum : |∑ j : Fin N, β₁ ^ cyclicDiff s j * g j| ≤ ∑ j : Fin N, a j * b j :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hβ₁ _)]; dsimp [a, b]
      field_simp [(Real.sqrt_pos.mpr (pow_pos hβ₂0 (cyclicDiff s j))).ne']
  have ha : ∑ j : Fin N, a j ^ 2 = ∑ j : Fin N, β₂ ^ cyclicDiff s j * (g j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp [a]; rw [mul_pow, Real.sq_sqrt (pow_nonneg hβ₂0.le _), sq_abs]
  have hb : ∑ j : Fin N, b j ^ 2 ≤ N := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])
    dsimp [b]
    rw [div_pow, Real.sq_sqrt (pow_nonneg hβ₂0.le _), ← pow_mul, mul_comm (cyclicDiff s j) 2,
      pow_mul, ← div_pow]
    exact pow_le_one₀ (div_nonneg (sq_nonneg _) hβ₂0.le) ((div_le_one hβ₂0).mpr (by nlinarith))
  have hv : 0 ≤ ∑ j : Fin N, β₂ ^ cyclicDiff s j * (g j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsq : |∑ j : Fin N, β₁ ^ cyclicDiff s j * g j| ^ 2 ≤
      (Real.sqrt N * Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff s j * (g j) ^ 2)) ^ 2 :=
    (pow_le_pow_left₀ (abs_nonneg _) hsum 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq _ a b).trans
      (by rw [ha]; exact (mul_le_mul_of_nonneg_left hb hv).trans_eq (by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt hv, mul_comm])))
  nlinarith [abs_nonneg (∑ j : Fin N, β₁ ^ cyclicDiff s j * g j),
    mul_nonneg (Real.sqrt_nonneg N)
      (Real.sqrt_nonneg (∑ j : Fin N, β₂ ^ cyclicDiff s j * g j ^ 2))]

private noncomputable def srStepErr (N : ℕ) (η : ℕ → ℝ) (β s K c : ℝ) (r : ℕ) : ℝ :=
  s * (1 - β) * Real.exp (K * η (r * N)) * c * η (r * N) +
    s * (Real.exp (K * η (r * N)) - 1) + β ^ (r * N + 1)

private theorem srStepErr_nonneg {N : ℕ} {η : ℕ → ℝ} {β s K c : ℝ} {r : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hs : 0 ≤ s) (hK : 0 ≤ K) (hc : 0 ≤ c) (hη : 0 ≤ η (r * N)) :
    0 ≤ srStepErr N η β s K c r := by
  have hexp : 0 ≤ Real.exp (K * η (r * N)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK hη))
  unfold srStepErr; have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1; positivity

private theorem srStepErr_mono {N : ℕ} {η : ℕ → ℝ} {β s K c : ℝ} {r t : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hs : 0 ≤ s) (hc : 0 ≤ c) (hη : η t ≤ η (r * N))
    (ht : r * N ≤ t) :
    s * (1 - β) * Real.exp (K * η (r * N)) * c * η t +
      s * (Real.exp (K * η (r * N)) - 1) + β ^ (t + 1) ≤ srStepErr N η β s K c r := by
  unfold srStepErr; have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have h1 := mul_le_mul_of_nonneg_left hη (by positivity :
    0 ≤ s * (1 - β) * Real.exp (K * η (r * N)) * c)
  have h2 : β ^ (t + 1) ≤ β ^ (r * N + 1) :=
    pow_le_pow_of_le_one hβ0 hβ1 (Nat.add_le_add_right ht 1)
  linarith

private theorem tendsto_srStepErr {N : ℕ} [NeZero N] {η : ℕ → ℝ} {β s K c : ℝ}
    (hη : Tendsto η atTop (𝓝 0)) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Tendsto (srStepErr N η β s K c) atTop (𝓝 0) := by
  have hmul : Tendsto (fun r : ℕ ↦ r * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by have := NeZero.pos N; nlinarith⟩
  have hηr : Tendsto (fun r : ℕ ↦ η (r * N)) atTop (𝓝 0) := hη.comp hmul
  have hKη : Tendsto (fun r : ℕ ↦ K * η (r * N)) atTop (𝓝 0) := by simpa using hηr.const_mul K
  have hexp : Tendsto (fun r : ℕ ↦ Real.exp (K * η (r * N))) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hKη
  unfold srStepErr
  simpa using (((((hexp.const_mul (s * (1 - β))).mul_const c).mul hηr).add
    ((hexp.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul s)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).comp ((tendsto_add_atTop_nat 1).comp hmul)))

/-- On Scaled Rademacher data, epoch-wise `Inc-Adam` updates are asymptotically approximated by
weighted normalized gradient descent with uniformly bounded positive weights (depending only on
$\beta_1, \beta_2, \eta$, and the dataset) under `IsAdmissibleLR η` alone. -/
theorem cor_approxGRdata {N d : ℕ} [NeZero N] [NeZero d] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsr : IsScaledRademacher x) {η : ℕ → ℝ}
    (hη : IsAdmissibleLR η) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      ∀ w₀ : EuclideanSpace ℝ (Fin d),
        ∃ (a : ℕ → Fin N → ℝ) (ε : ℕ → EuclideanSpace ℝ (Fin d)),
          (∀ r i, c₁ ≤ a r i ∧ a r i ≤ c₂) ∧
          Tendsto ε atTop (𝓝 0) ∧
          ∀ r, incAdamW ℓ x η β₁ β₂ w₀ ((r + 1) * N) - incAdamW ℓ x η β₁ β₂ w₀ (r * N) =
            -η (r * N) •
              ((‖empGrad ℓ x (incAdamW ℓ x η β₁ β₂ w₀ (r * N))‖⁻¹ •
                weightedGrad ℓ x (a r) (incAdamW ℓ x η β₁ β₂ w₀ (r * N))) + ε r) := by
  have hnz := ((isScaledRademacher_iff x).mp hsr).2.1
  have hsep := ((isScaledRademacher_iff x).mp hsr).2.2
  obtain ⟨θ, hθ0, hθ1, hθ_step⟩ := exists_lr_step_ratio_lower hη
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := exists_srWeight_bounds ℓ hsr hβ₁ h12 hβ₂0 hβ₂1
  obtain ⟨t₁, c₂m, c₂v, hc₂m, hc₂v, hmom⟩ :=
    lemma_approx_momentums ℓ hnz hη hβ₁ h12 hβ₂0 hβ₂1
  refine ⟨θ ^ (N - 1) * c₁, c₂, mul_pos (pow_pos hθ0 _) hc₁, hc₂, fun w₀ ↦ ?_⟩
  rw [isAdmissibleLR_def] at hη
  obtain ⟨hη_pos, hη_anti, _, hη_zero, _⟩ := hη
  have hθ_pow : ∀ r k : ℕ, θ ^ k * η r ≤ η (r + k) := fun r k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ← add_assoc]
      exact (mul_le_mul_of_nonneg_left ih hθ0.le).trans (hθ_step (r + k))
  have hρ_lo : ∀ r (s : Fin N), θ ^ (N - 1) ≤ η (r * N + s.val) / η (r * N) := fun r s ↦ by
    rw [le_div_iff₀ (hη_pos (r * N))]
    have hpow : θ ^ (N - 1) ≤ θ ^ s.val :=
      pow_le_pow_of_le_one hθ0.le hθ1 (Nat.le_sub_one_of_lt s.isLt)
    exact (mul_le_mul_of_nonneg_right hpow (hη_pos (r * N)).le).trans (hθ_pow (r * N) s.val)
  have hρ_hi : ∀ r (s : Fin N), η (r * N + s.val) / η (r * N) ≤ 1 := fun r s ↦
    (div_le_one (hη_pos (r * N))).mpr (hη_anti (Nat.le_add_right _ _))
  set w := incAdamW ℓ x η β₁ β₂ w₀
  set m := incAdamM ℓ x η β₁ β₂ w₀
  set v := incAdamV ℓ x η β₁ β₂ w₀
  set D : EuclideanSpace ℝ (Fin d) → Fin N → ℝ := fun u s ↦
    Real.sqrt (∑ l : Fin N, β₂ ^ cyclicDiff s l *
      (ℓ.deriv ⟪u, x l⟫_ℝ) ^ 2 * (x l ⟨0, NeZero.pos d⟩) ^ 2)
  let a : ℕ → Fin N → ℝ := fun r j ↦
    incAdamConst N β₁ β₂ * ‖empGrad ℓ x (w (r * N))‖ *
      ∑ s : Fin N, (η (r * N + s.val) / η (r * N)) * (β₁ ^ cyclicDiff s j / D (w (r * N)) s)
  let pVec : ℕ → Fin N → EuclideanSpace ℝ (Fin d) := fun r s ↦
    WithLp.toLp 2 (fun k ↦ incAdamConst N β₁ β₂ *
      (∑ j : Fin N, β₁ ^ cyclicDiff s j * sampleGrad ℓ x j (w (r * N)) k) /
        Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff s j * (sampleGrad ℓ x j (w (r * N)) k) ^ 2))
  let ε : ℕ → EuclideanSpace ℝ (Fin d) := fun r ↦
    ∑ s : Fin N, (η (r * N + s.val) / η (r * N)) •
      (entryDivSqrt (m (r * N + s.val)) (v (r * N + s.val)) - pVec r s)
  have hC_pos : 0 < incAdamConst N β₁ β₂ := incAdamConst_pos hβ₁ h12 hβ₂1
  have ha_bounds : ∀ r j, θ ^ (N - 1) * c₁ ≤ a r j ∧ a r j ≤ c₂ := fun r j ↦ by
    have hfac_nn : 0 ≤ incAdamConst N β₁ β₂ * ‖empGrad ℓ x (w (r * N))‖ :=
      mul_nonneg hC_pos.le (norm_nonneg _)
    have hterm_nn : ∀ s : Fin N, 0 ≤ β₁ ^ cyclicDiff s j / D (w (r * N)) s := fun s ↦
      div_nonneg (pow_nonneg hβ₁ _) (Real.sqrt_nonneg _)
    have hlo : θ ^ (N - 1) * srWeight ℓ x β₁ β₂ (w (r * N)) j ≤ a r j := by
      rw [srWeight_def]
      dsimp [a]
      rw [mul_left_comm, Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hρ_lo r s) (hterm_nn s)) hfac_nn
    have hhi : a r j ≤ srWeight ℓ x β₁ β₂ (w (r * N)) j := by
      rw [srWeight_def]
      dsimp [a]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun s _ ↦
          (mul_le_mul_of_nonneg_right (hρ_hi r s) (hterm_nn s)).trans_eq (one_mul _)) hfac_nn
    exact ⟨(mul_le_mul_of_nonneg_left (hbd (w (r * N)) j).1 (pow_nonneg hθ0.le _)).trans hlo,
      hhi.trans (hbd (w (r * N)) j).2⟩
  have hwg_eq : ∀ r,
      ‖empGrad ℓ x (w (r * N))‖⁻¹ • weightedGrad ℓ x (a r) (w (r * N)) =
        ∑ s : Fin N, (η (r * N + s.val) / η (r * N)) • pVec r s := fun r ↦ by
    have hgn : ‖empGrad ℓ x (w (r * N))‖ ≠ 0 := (norm_empGrad_pos ℓ hsep (w (r * N))).ne'
    ext k
    rw [PiLp.smul_apply, smul_eq_mul, weightedGrad_def, euclid_sum_apply, euclid_sum_apply]
    have hden : ∀ s : Fin N,
        Real.sqrt (∑ l : Fin N, β₂ ^ cyclicDiff s l * (sampleGrad ℓ x l (w (r * N)) k) ^ 2) =
          D (w (r * N)) s := fun s ↦ by
      dsimp [D]; congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [sampleGrad_apply, mul_pow, sr_coord_sq_eq hsr l k, ← mul_assoc]
      have h0 : (⟨0, NeZero.pos d⟩ : Fin d) = 0 := Fin.ext rfl
      rw [h0]
    simp_rw [PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    calc ∑ j : Fin N, ‖empGrad ℓ x (w (r * N))‖⁻¹ * (a r j * sampleGrad ℓ x j (w (r * N)) k)
        = ∑ j : Fin N, ∑ s : Fin N,
            (η (r * N + s.val) / η (r * N)) * incAdamConst N β₁ β₂ *
              (β₁ ^ cyclicDiff s j / D (w (r * N)) s) * sampleGrad ℓ x j (w (r * N)) k := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [a]
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          field_simp [hgn]
      _ = ∑ s : Fin N, ∑ j : Fin N,
            (η (r * N + s.val) / η (r * N)) * incAdamConst N β₁ β₂ *
              (β₁ ^ cyclicDiff s j / D (w (r * N)) s) * sampleGrad ℓ x j (w (r * N)) k :=
          Finset.sum_comm
      _ = ∑ s : Fin N, (η (r * N + s.val) / η (r * N)) * pVec r s k := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          change ∑ j : Fin N, (η (r * N + s.val) / η (r * N)) * incAdamConst N β₁ β₂ *
              (β₁ ^ cyclicDiff s j / D (w (r * N)) s) * sampleGrad ℓ x j (w (r * N)) k =
            (η (r * N + s.val) / η (r * N)) * (incAdamConst N β₁ β₂ *
              (∑ j : Fin N, β₁ ^ cyclicDiff s j * sampleGrad ℓ x j (w (r * N)) k) /
              Real.sqrt (∑ l : Fin N, β₂ ^ cyclicDiff s l *
                (sampleGrad ℓ x l (w (r * N)) k) ^ 2))
          rw [hden s, mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hupd : ∀ r, w ((r + 1) * N) - w (r * N) =
      -η (r * N) • (‖empGrad ℓ x (w (r * N))‖⁻¹ • weightedGrad ℓ x (a r) (w (r * N)) + ε r) := by
    intro r
    rw [hwg_eq r, incAdam_epoch_telescope]
    dsimp [ε]
    rw [← Finset.sum_add_distrib, neg_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← smul_add, add_sub_cancel, smul_smul, mul_div_cancel₀ _ (hη_pos (r * N)).ne']
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
    have h1β₂N : 0 < 1 - β₂ ^ N := sub_pos.mpr (pow_lt_one₀ hβ₂0.le hβ₂1 (NeZero.ne N))
    have hsq : β₁ ^ 2 < β₂ := by nlinarith
    set α := adamUpdateBoundConst β₁ β₂
    set drad := l1DataRadius x
    set K := α * (N : ℝ) * drad
    set c_b := Real.sqrt (((1 - β₂) / (1 - β₂ ^ N)) * β₂ ^ N)
    set C_p := incAdamConst N β₁ β₂ * Real.sqrt N
    have hcb_pos : 0 < c_b := Real.sqrt_pos.mpr (mul_pos (div_pos h1β₂ h1β₂N) (pow_pos hβ₂0 N))
    have hCp_pos : 0 < C_p := mul_pos hC_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
    have hα_pos : 0 < α := adamUpdateBoundConst_pos hβ₁ hsq hβ₂1
    have hdrad0 : 0 ≤ drad :=
      (lOneNorm_nonneg _).trans (lOneNorm_le_l1DataRadius x ⟨0, NeZero.pos N⟩)
    have hK0 : 0 ≤ K := by positivity
    have hEm := tendsto_srStepErr (N := N) (s := 1) (K := K) (c := c₂m) hη_zero hβ₁
      (lt_of_le_of_lt h12 hβ₂1)
    have hEv := tendsto_srStepErr (N := N) (s := 3) (K := 2 * K) (c := c₂v) hη_zero hβ₂0.le hβ₂1
    have hsq_lim : Tendsto (fun r ↦ Real.sqrt (srStepErr N η β₂ 3 (2 * K) c₂v r) / c_b)
        atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp hEv).div_const c_b
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
      (hsq_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    refine squeeze_zero_norm' ?_ (by
      simpa using ((((hEm.div_const c_b).add (hsq_lim.const_mul C_p)).const_mul 2).const_mul
        (N : ℝ)).const_mul (Real.sqrt d) :
      Tendsto (fun r ↦ Real.sqrt d * ((N : ℝ) * (2 * (srStepErr N η β₁ 1 K c₂m r / c_b +
        C_p * (Real.sqrt (srStepErr N η β₂ 3 (2 * K) c₂v r) / c_b))))) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (max (t₁ + 1) R₂)] with r hr
    have hηr0 : 0 < η (r * N) := hη_pos (r * N)
    have hEm_nn : 0 ≤ srStepErr N η β₁ 1 K c₂m r :=
      srStepErr_nonneg hβ₁ (h12.trans hβ₂1.le) zero_le_one hK0 hc₂m.le hηr0.le
    have hEv_nn : 0 ≤ srStepErr N η β₂ 3 (2 * K) c₂v r :=
      srStepErr_nonneg hβ₂0.le hβ₂1.le (by norm_num) (mul_nonneg zero_le_two hK0) hc₂v.le hηr0.le
    refine (norm_le_sqrt_mul_lInfNorm (ε r)).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg d))
    rw [lInfNorm_le_iff (by positivity)]
    intro k
    have hεk : ε r k = ∑ s : Fin N, (η (r * N + s.val) / η (r * N)) *
        (m (r * N + s.val) k / Real.sqrt (v (r * N + s.val) k) - pVec r s k) := by
      dsimp [ε]
      rw [euclid_sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, entryDivSqrt_apply]
    rw [hεk]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    set t := r * N + s.val
    obtain ⟨hm_b, hv_b⟩ := hmom w₀ r s k (by
      have := le_trans (le_max_left _ _) hr; have := NeZero.pos N; nlinarith)
    set M_0 := Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin N ↦ |sampleGrad ℓ x j (w (r * N)) k|)
    have hsg_ne : sampleGrad ℓ x s (w (r * N)) k ≠ 0 := by
      rw [sampleGrad_apply]
      exact mul_ne_zero (ℓ.deriv_neg _).ne ((hasNonzeroCoords_iff x).mp hnz s k)
    have hM0_pos : 0 < M_0 := lt_of_lt_of_le (abs_pos.mpr hsg_ne)
      (Finset.le_sup' (f := fun j : Fin N ↦ |sampleGrad ℓ x j (w (r * N)) k|) (Finset.mem_univ s))
    set a_app := incAdamApproxM ℓ x β₁ s (w (r * N)) k
    set b_app := Real.sqrt (incAdamApproxV ℓ x β₂ s (w (r * N)) k)
    have hcbM : c_b * M_0 ≤ b_app := by
      rw [← le_div_iff₀' hcb_pos]
      refine Finset.sup'_le _ _ fun j _ ↦ (le_div_iff₀' hcb_pos).mpr ?_
      rw [show c_b * |sampleGrad ℓ x j (w (r * N)) k| =
        Real.sqrt (((1 - β₂) / (1 - β₂ ^ N)) * β₂ ^ N * (sampleGrad ℓ x j (w (r * N)) k) ^ 2) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]]
      refine Real.sqrt_le_sqrt ?_
      rw [incAdamApproxV_apply, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hβ₂0.le hβ₂1.le (cyclicDiff_lt s j).le) (sq_nonneg _)).trans
        (Finset.single_le_sum (f := fun i : Fin N ↦ β₂ ^ cyclicDiff s i *
          (sampleGrad ℓ x i (w (r * N)) k) ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ j)))
        (div_pos h1β₂ h1β₂N).le
    have hb_pos : 0 < b_app := lt_of_lt_of_le (mul_pos hcb_pos hM0_pos) hcbM
    have hab_eq : a_app / b_app = pVec r s k := by
      dsimp [a_app, b_app, pVec]
      rw [incAdamApproxM_apply, incAdamApproxV_apply, incAdamConst_def,
        Real.sqrt_mul (div_pos h1β₂ h1β₂N).le, Real.sqrt_div h1β₂.le, Real.sqrt_div h1β₂N.le]
      field_simp [(Real.sqrt_pos.mpr h1β₂).ne', (Real.sqrt_pos.mpr h1β₂N).ne']
    have hp_le : |pVec r s k| ≤ C_p := by
      have hden_pos : 0 < Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff s j *
          (sampleGrad ℓ x j (w (r * N)) k) ^ 2) := by
        refine Real.sqrt_pos.mpr (lt_of_lt_of_le ?_ (Finset.single_le_sum
          (f := fun j : Fin N ↦ β₂ ^ cyclicDiff s j * (sampleGrad ℓ x j (w (r * N)) k) ^ 2)
          (fun _ _ ↦ by positivity) (Finset.mem_univ s)))
        rw [cyclicDiff_self, pow_zero, one_mul]
        exact sq_pos_of_ne_zero hsg_ne
      dsimp [pVec, C_p]
      rw [mul_div_assoc, abs_mul, abs_div, abs_of_pos hC_pos, abs_of_pos hden_pos]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hden_pos).mpr
        (cyclic_ratio_abs_le_sqrt_pos hβ₁ h12 hβ₂0 hβ₂1 s _)) hC_pos.le
    have hη_le : η t ≤ η (r * N) := hη_anti (Nat.le_add_right _ _)
    have hεm_le := srStepErr_mono (N := N) (K := K) hβ₁ (h12.trans hβ₂1.le) zero_le_one hc₂m.le
      hη_le (Nat.le_add_right _ _)
    have hεv_le := srStepErr_mono (N := N) (K := 2 * K) hβ₂0.le hβ₂1.le
      (by norm_num : (0 : ℝ) ≤ 3) hc₂v.le hη_le (Nat.le_add_right _ _)
    rw [one_mul, one_mul] at hεm_le
    dsimp only at hv_b
    rw [show 2 * α * (N : ℝ) * drad * η (r * N) = 2 * K * η (r * N) by dsimp [K]; ring] at hv_b
    have hm_div : |m t k - a_app| / b_app ≤ srStepErr N η β₁ 1 K c₂m r / c_b :=
      (div_le_div₀ (mul_nonneg hEm_nn hM0_pos.le)
        (hm_b.trans (mul_le_mul_of_nonneg_right hεm_le hM0_pos.le))
        (mul_pos hcb_pos hM0_pos) hcbM).trans_eq (mul_div_mul_right _ _ hM0_pos.ne')
    have hv_div : |Real.sqrt (v t k) - b_app| / b_app ≤
        Real.sqrt (srStepErr N η β₂ 3 (2 * K) c₂v r) / c_b := by
      have hM20_le : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦
          |sampleGrad ℓ x j (w (r * N)) k| ^ 2) ≤ M_0 ^ 2 := Finset.sup'_le _ _ fun j _ ↦
        pow_le_pow_left₀ (abs_nonneg _)
          (Finset.le_sup' (f := fun i : Fin N ↦ |sampleGrad ℓ x i (w (r * N)) k|)
            (Finset.mem_univ j)) 2
      have h1 : |Real.sqrt (v t k) - b_app| ≤
          Real.sqrt (srStepErr N η β₂ 3 (2 * K) c₂v r) * M_0 :=
        (abs_sqrt_sub_sqrt_le (incAdamV_pos ℓ hnz η hβ₂0.le hβ₂1 w₀ t k).le (by
          rw [incAdamApproxV_apply]; exact mul_nonneg (div_pos h1β₂ h1β₂N).le
            (Finset.sum_nonneg fun _ _ ↦ by positivity))).trans
          <| (Real.sqrt_le_sqrt (hv_b.trans (mul_le_mul hεv_le hM20_le
            ((sq_nonneg _).trans (Finset.le_sup' (f := fun j : Fin N ↦
              |sampleGrad ℓ x j (w (r * N)) k| ^ 2) (Finset.mem_univ s))) hEv_nn))).trans_eq
            (by rw [Real.sqrt_mul hEv_nn, Real.sqrt_sq hM0_pos.le])
      exact (div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) hM0_pos.le) h1
        (mul_pos hcb_pos hM0_pos) hcbM).trans_eq (mul_div_mul_right _ _ hM0_pos.ne')
    have hrat_err : |m t k / Real.sqrt (v t k) - pVec r s k| ≤
        2 * (srStepErr N η β₁ 1 K c₂m r / c_b +
          C_p * (Real.sqrt (srStepErr N η β₂ 3 (2 * K) c₂v r) / c_b)) := by
      rw [← hab_eq]
      have h1 := abs_div_sub_div_le_of_half (a := a_app) (a' := m t k) hb_pos
        (((div_le_iff₀ hb_pos).mp hv_div).trans
          ((mul_le_mul_of_nonneg_right
            (hR₂ r (le_trans (le_max_right _ _) hr)) hb_pos.le).trans_eq (by ring)))
      have h2 : |a_app / b_app| * (|Real.sqrt (v t k) - b_app| / b_app) ≤
          C_p * (Real.sqrt (srStepErr N η β₂ 3 (2 * K) c₂v r) / c_b) := by
        rw [hab_eq]; exact mul_le_mul hp_le hv_div (by positivity) hCp_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hm_div h2) zero_le_two)
    have hlr1 : |η t / η (r * N)| ≤ 1 := by
      rw [abs_of_pos (div_pos (hη_pos t) hηr0)]; exact hρ_hi r s
    rw [abs_mul]
    exact (mul_le_mul hlr1 hrat_err (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact ⟨a, ε, ha_bounds, hε_lim, hupd⟩

/-- Quantitative weighted normalized gradient-descent approximation for `Inc-Adam` on Scaled
Rademacher data under polynomial learning rates $\eta_t = (t + 2)^{-p}$ for $p \in (0, 1]$,
achieving error $\|\varepsilon_r\|_\infty = \mathcal{O}(r^{-p/2})$ with weight bounds $c_1, c_2$
depending only on $\beta_1, \beta_2$, and the dataset. -/
theorem cor_approxGRdata_polyLR {N d : ℕ} [NeZero N] [NeZero d] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsr : IsScaledRademacher x) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      ∀ w₀ : EuclideanSpace ℝ (Fin d),
        ∃ (a : ℕ → Fin N → ℝ) (ε : ℕ → EuclideanSpace ℝ (Fin d)),
          (∀ r i, c₁ ≤ a r i ∧ a r i ≤ c₂) ∧
          Tendsto ε atTop (𝓝 0) ∧
          (∀ r, incAdamW ℓ x (polyLR p) β₁ β₂ w₀ ((r + 1) * N) -
              incAdamW ℓ x (polyLR p) β₁ β₂ w₀ (r * N) =
            -polyLR p (r * N) •
              ((‖empGrad ℓ x (incAdamW ℓ x (polyLR p) β₁ β₂ w₀ (r * N))‖⁻¹ •
                weightedGrad ℓ x (a r) (incAdamW ℓ x (polyLR p) β₁ β₂ w₀ (r * N))) + ε r)) ∧
          ∃ C : ℝ, 0 < C ∧ ∃ R : ℕ, ∀ r ≥ R, lInfNorm (ε r) ≤ C * ((r : ℝ) ^ (-p / 2)) := by
  have hnz := ((isScaledRademacher_iff x).mp hsr).2.1
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := exists_srWeight_bounds ℓ hsr hβ₁ h12 hβ₂0 hβ₂1
  refine ⟨c₁, c₂, hc₁, hc₂, fun w₀ ↦ ?_⟩
  obtain ⟨ε, hε_lim, hupd, hrate⟩ := prop_approxAdam_polyLR ℓ hnz hp0 hp1 hβ₁ h12 hβ₂1 w₀
  refine ⟨fun r ↦ srWeight ℓ x β₁ β₂ (incAdamW ℓ x (polyLR p) β₁ β₂ w₀ (r * N)), ε,
    fun r i ↦ hbd _ i, hε_lim, fun r ↦ ?_, hrate⟩
  rw [hupd r, incAdamEpochTerm_eq_weightedGrad_srWeight ℓ hsr]

/-! ### Weighted Regularized Solution -/

/-- Set of $\ell_2$-ball-constrained minimizers of the weighted loss $\mathcal{L}^{\mathbf{a}}$
on $\{w : \|w\|_2 \le B\}$. -/
def weightedRegSet {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) (B : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ‖w‖ ≤ B ∧ ∀ u, ‖u‖ ≤ B → weightedLoss ℓ x a w ≤ weightedLoss ℓ x a u}

theorem weightedRegSet_def {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) (B : ℝ) :
    weightedRegSet ℓ x a B =
      {w | ‖w‖ ≤ B ∧ ∀ u, ‖u‖ ≤ B → weightedLoss ℓ x a w ≤ weightedLoss ℓ x a u} := by
  rfl

@[simp, grind =]
theorem mem_weightedRegSet_iff {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) (B : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    w ∈ weightedRegSet ℓ x a B ↔
      ‖w‖ ≤ B ∧ ∀ u, ‖u‖ ≤ B → weightedLoss ℓ x a w ≤ weightedLoss ℓ x a u :=
  Iff.rfl

private theorem continuous_weightedLoss {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) :
    Continuous (weightedLoss ℓ x a) :=
  continuous_iff_continuousAt.mpr fun w ↦
    (hasGradientAt_weightedLoss ℓ x a w).hasFDerivAt.continuousAt

private theorem weightedRegSet_nonempty {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    (weightedRegSet ℓ x a B).Nonempty := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 B := by
    simp [Metric.mem_closedBall, hB]
  obtain ⟨w, hw, hmin⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) B).exists_isMinOn ⟨0, h0⟩
      (continuous_weightedLoss ℓ x a).continuousOn
  refine ⟨w, (mem_weightedRegSet_iff ℓ x a B w).mpr ⟨?_, fun u hu ↦ hmin ?_⟩⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hw
  · simpa [Metric.mem_closedBall, dist_zero_right] using hu

/-- On linearly separable data with strictly positive weights and radius $B > 0$, the
$\ell_2$-ball-constrained minimizer of $\mathcal{L}^{\mathbf{a}}$ exists and is unique. -/
theorem existsUnique_mem_weightedRegSet {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    {a : Fin N → ℝ} (ha : ∀ i, 0 < a i) {B : ℝ} (hB : 0 < B) :
    ∃! w : EuclideanSpace ℝ (Fin d), w ∈ weightedRegSet ℓ x a B := by
  obtain ⟨w₁, hw₁⟩ := weightedRegSet_nonempty ℓ x a hB.le
  refine ⟨w₁, hw₁, fun w₂ hw₂ ↦ ?_⟩
  by_contra hne
  rw [mem_weightedRegSet_iff] at hw₁ hw₂
  have hloss_eq : weightedLoss ℓ x a w₂ = weightedLoss ℓ x a w₁ :=
    le_antisymm (hw₂.2 w₁ hw₁.1) (hw₁.2 w₂ hw₂.1)
  set w₃ : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (w₁ + w₂)
  have hdiff_pos : 0 < ‖w₁ - w₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hw₃_lt : ‖w₃‖ < B := by
    have hpara := parallelogram_law_with_norm ℝ w₁ w₂
    have hsq1 : ‖w₁‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw₁.1 2
    have hsq2 : ‖w₂‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw₂.1 2
    have hsum_sq : ‖w₁ + w₂‖ ^ 2 < (2 * B) ^ 2 := by nlinarith [sq_pos_of_pos hdiff_pos]
    have hsum_lt : ‖w₁ + w₂‖ < 2 * B := by nlinarith [norm_nonneg (w₁ + w₂)]
    have hnorm3 : ‖w₃‖ = (1 / 2 : ℝ) * ‖w₁ + w₂‖ := by
      dsimp [w₃]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hw₃_loss : weightedLoss ℓ x a w₃ ≤ weightedLoss ℓ x a w₁ := by
    have hconv : weightedLoss ℓ x a w₃ ≤
        (1 / 2 : ℝ) * weightedLoss ℓ x a w₁ + (1 / 2 : ℝ) * weightedLoss ℓ x a w₂ := by
      rw [weightedLoss_def, weightedLoss_def, weightedLoss_def, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [sampleLoss_def]
      have hinner : ⟪w₃, x i⟫_ℝ = (1 / 2 : ℝ) * ⟪w₁, x i⟫_ℝ + (1 / 2 : ℝ) * ⟪w₂, x i⟫_ℝ := by
        dsimp [w₃]; rw [real_inner_smul_left, inner_add_left]; ring
      have hc := ℓ.convexOn_eval.2 (Set.mem_univ ⟪w₁, x i⟫_ℝ) (Set.mem_univ ⟪w₂, x i⟫_ℝ)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hc
      rw [hinner]
      nlinarith [ha i]
    linarith
  obtain ⟨v, hv⟩ := (isLinearlySeparable_iff x).mp hsep
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ by
    have := hv ⟨0, NeZero.pos N⟩; rw [h0, inner_zero_left] at this; exact lt_irrefl 0 this
  set δ : ℝ := (B - ‖w₃‖) / ‖v‖
  have hδ : 0 < δ := div_pos (sub_pos.mpr hw₃_lt) hv_pos
  set w₄ : EuclideanSpace ℝ (Fin d) := w₃ + δ • v
  have hδv : ‖δ • v‖ = δ * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  have hw₄_norm : ‖w₄‖ ≤ B := by
    calc ‖w₃ + δ • v‖ ≤ ‖w₃‖ + ‖δ • v‖ := norm_add_le _ _
      _ = ‖w₃‖ + δ * ‖v‖ := by rw [hδv]
      _ = B := by dsimp [δ]; rw [div_mul_cancel₀ _ hv_pos.ne']; ring
  have hw₄_loss : weightedLoss ℓ x a w₄ < weightedLoss ℓ x a w₃ := by
    rw [weightedLoss_def, weightedLoss_def]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    simp only [sampleLoss_def]
    have hgt : ⟪w₃, x i⟫_ℝ < ⟪w₄, x i⟫_ℝ := by
      have hadd : ⟪w₄, x i⟫_ℝ = ⟪w₃, x i⟫_ℝ + δ * ⟪v, x i⟫_ℝ := by
        change ⟪w₃ + δ • v, x i⟫_ℝ = ⟪w₃, x i⟫_ℝ + δ * ⟪v, x i⟫_ℝ
        rw [inner_add_left, real_inner_smul_left (x := v)]
      linarith [mul_pos hδ (hv i)]
    exact mul_lt_mul_of_pos_left (ℓ.strictAnti_eval hgt) (ha i)
  linarith [hw₁.2 w₄ hw₄_norm]

/-- Canonical $\ell_2$-regularized minimizer
$\bar{w}^{\mathbf{a}}(B) \in \arg\min_{\|w\|_2 \le B} \mathcal{L}^{\mathbf{a}}(w)$. -/
noncomputable def weightedRegSol {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) (B : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  Classical.epsilon (· ∈ weightedRegSet ℓ x a B)

/-- For any $B \ge 0$, `weightedRegSol ℓ x a B` belongs to `weightedRegSet ℓ x a B`. -/
theorem weightedRegSol_mem {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    weightedRegSol ℓ x a B ∈ weightedRegSet ℓ x a B :=
  Classical.epsilon_spec (weightedRegSet_nonempty ℓ x a hB)

/-- Norm bound $\|\bar{w}^{\mathbf{a}}(B)\|_2 \le B$ for $B \ge 0$. -/
theorem weightedRegSol_norm_le {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ‖weightedRegSol ℓ x a B‖ ≤ B :=
  ((mem_weightedRegSet_iff ℓ x a B _).mp (weightedRegSol_mem ℓ x a hB)).1

/-- Optimality of `weightedRegSol ℓ x a B` among all vectors with $\|u\|_2 \le B$. -/
theorem weightedRegSol_le {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) {B : ℝ} (hB : 0 ≤ B)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ B) :
    weightedLoss ℓ x a (weightedRegSol ℓ x a B) ≤ weightedLoss ℓ x a u :=
  ((mem_weightedRegSet_iff ℓ x a B _).mp (weightedRegSol_mem ℓ x a hB)).2 u hu

/-! ### Uniform Convergence of the Weighted Regularization Path -/

private theorem exists_margin_gap_of_isL2MaxMarginDir {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    {uHat : EuclideanSpace ℝ (Fin d)} (huHat : IsL2MaxMarginDir x uHat)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : EuclideanSpace ℝ (Fin d),
      ‖u‖ ≤ 1 → l2MaxMargin x - δ < minMargin x u → ‖u - uHat‖ < ε := by
  set K : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ {u | ε ≤ ‖u - uHat‖}
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨1, zero_lt_one, fun u hu _ ↦ ?_⟩
    by_contra hle; push Not at hle
    have huK : u ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hu, hle⟩
    rw [hK_empty] at huK; exact huK
  · obtain ⟨v, hvK, hv_max⟩ := hK_comp.exists_isMaxOn hK_ne (continuous_minMargin x).continuousOn
    have hv_norm : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hvK.1
    have hv_lt : minMargin x v < l2MaxMargin x := by
      refine lt_of_le_of_ne (minMargin_le_l2MaxMargin x hv_norm) fun heq ↦ ?_
      have hv_dir : IsL2MaxMarginDir x v := (isL2MaxMarginDir_iff x v).mpr ⟨hv_norm, heq⟩
      obtain ⟨_, _, huniq⟩ := existsUnique_isL2MaxMarginDir hsep
      have hvu : v = uHat := (huniq v hv_dir).trans (huniq uHat huHat).symm
      have hge : ε ≤ ‖v - uHat‖ := hvK.2
      rw [hvu, sub_self, norm_zero] at hge
      linarith
    refine ⟨l2MaxMargin x - minMargin x v, sub_pos.mpr hv_lt, fun u hu hmargin ↦ ?_⟩
    by_contra hle; push Not at hle
    have huK : u ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hu, hle⟩
    have hle_max : minMargin x u ≤ minMargin x v := hv_max huK
    linarith

/-- Uniform directional convergence of the weighted regularization path
$B^{-1} \bar{w}^{\mathbf{a}}(B) \to \hat{u}$ over all weight vectors $\mathbf{a} \in [c_1, c_2]^N$
for both exponential and logistic surrogate losses. -/
theorem lemma_reg_path_uniform {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    {uHat : EuclideanSpace ℝ (Fin d)} (huHat : IsL2MaxMarginDir x uHat)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∀ ε > 0, ∃ M > 0, ∀ B > M, ∀ a : Fin N → ℝ,
      (∀ i, c₁ ≤ a i ∧ a i ≤ c₂) →
        ‖B⁻¹ • weightedRegSol ℓ x a B - uHat‖ < ε := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hγ_pos : 0 < l2MaxMargin x := l2MaxMargin_pos_of_isLinearlySeparable hsep
  have huHat_norm : ‖uHat‖ = 1 := norm_eq_one_of_isL2MaxMarginDir hsep huHat
  have huHat_margin : minMargin x uHat = l2MaxMargin x :=
    ((isL2MaxMarginDir_iff x uHat).mp huHat).2
  intro ε hε
  obtain ⟨δ, hδ, hgap⟩ := exists_margin_gap_of_isL2MaxMarginDir hsep huHat hε
  set K : ℝ := (N : ℝ) * c₂ / c₁ + 1
  have hK_gt : 1 < K := by
    have : 0 < (N : ℝ) * c₂ / c₁ := div_pos (mul_pos hN_pos (hc₁.trans_le hc₁₂)) hc₁
    linarith
  have hdom : ∀ B > 0, ∀ a : Fin N → ℝ, (∀ i, c₁ ≤ a i ∧ a i ≤ c₂) →
      ℓ.eval (minMargin x (weightedRegSol ℓ x a B)) ≤
        K * ℓ.eval (B * l2MaxMargin x) := fun B hB a ha ↦ by
    set wB := weightedRegSol ℓ x a B
    have hBu_norm : ‖B • uHat‖ ≤ B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hB, huHat_norm, mul_one]
    have hmin_le : weightedLoss ℓ x a wB ≤ weightedLoss ℓ x a (B • uHat) :=
      weightedRegSol_le ℓ x a hB.le hBu_norm
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ ⟪wB, x i⟫_ℝ)
    have hlo : c₁ * ℓ.eval (minMargin x wB) ≤ weightedLoss ℓ x a wB := by
      rw [weightedLoss_def, minMargin_def, hi₀]
      simp_rw [sampleLoss_def]
      calc c₁ * ℓ.eval ⟪wB, x i₀⟫_ℝ
          ≤ a i₀ * ℓ.eval ⟪wB, x i₀⟫_ℝ :=
            mul_le_mul_of_nonneg_right (ha i₀).1 (ℓ.eval_pos _).le
        _ ≤ ∑ i : Fin N, a i * ℓ.eval ⟪wB, x i⟫_ℝ :=
            Finset.single_le_sum (f := fun i : Fin N ↦ a i * ℓ.eval ⟪wB, x i⟫_ℝ)
              (fun i _ ↦ mul_nonneg (hc₁.trans_le (ha i).1).le (ℓ.eval_pos _).le)
              (Finset.mem_univ i₀)
    have hhi : weightedLoss ℓ x a (B • uHat) ≤
        (N : ℝ) * c₂ * ℓ.eval (B * l2MaxMargin x) := by
      rw [weightedLoss_def]
      calc ∑ i : Fin N, a i * sampleLoss ℓ x i (B • uHat)
          ≤ ∑ _i : Fin N, c₂ * ℓ.eval (B * l2MaxMargin x) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [sampleLoss_def]
            have hm : B * l2MaxMargin x ≤ ⟪B • uHat, x i⟫_ℝ := by
              rw [real_inner_smul_left, ← huHat_margin]
              exact mul_le_mul_of_nonneg_left (minMargin_le x uHat i) hB.le
            exact mul_le_mul (ha i).2 (ℓ.strictAnti_eval.antitone hm) (ℓ.eval_pos _).le
              (hc₁.trans_le hc₁₂).le
        _ = (N : ℝ) * c₂ * ℓ.eval (B * l2MaxMargin x) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hdiv : ℓ.eval (minMargin x wB) ≤ ((N : ℝ) * c₂ / c₁) * ℓ.eval (B * l2MaxMargin x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁, mul_comm]
      exact hlo.trans (hmin_le.trans hhi)
    have hK_le : ((N : ℝ) * c₂ / c₁) * ℓ.eval (B * l2MaxMargin x) ≤
        K * ℓ.eval (B * l2MaxMargin x) :=
      mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (ℓ.eval_pos _).le
    exact hdiv.trans hK_le
  cases ℓ with
  | exp =>
    have hlogK : 0 < Real.log K := Real.log_pos hK_gt
    refine ⟨max 1 (Real.log K / δ), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun B hB a ha ↦ ?_⟩
    have hB_pos : 0 < B := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hB.le
    have hB_gt : Real.log K / δ < B := lt_of_le_of_lt (le_max_right _ _) hB
    set wB := weightedRegSol .exp x a B
    have hunit : ‖B⁻¹ • wB‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB_pos)]
      exact (mul_le_mul_of_nonneg_left (weightedRegSol_norm_le .exp x a hB_pos.le)
        (inv_pos.mpr hB_pos).le).trans_eq (inv_mul_cancel₀ hB_pos.ne')
    have hle := hdom B hB_pos a ha
    rw [SurrogateLoss.eval_exp, SurrogateLoss.eval_exp] at hle
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp, Real.log_mul (by linarith : K ≠ 0) (Real.exp_pos _).ne',
      Real.log_exp] at hlog
    have hmargin : l2MaxMargin x - δ < minMargin x (B⁻¹ • wB) := by
      rw [minMargin_smul_of_nonneg x (inv_pos.mpr hB_pos).le]
      have hdiv_lt : Real.log K / B < δ := (div_lt_iff₀ hB_pos).mpr
        (by rwa [div_lt_iff₀ hδ, mul_comm] at hB_gt)
      have h1 : B * l2MaxMargin x - Real.log K ≤ minMargin x wB := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hB_pos).le
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hB_pos.ne', one_mul, inv_mul_eq_div] at h2
      linarith
    exact hgap (B⁻¹ • wB) hunit hmargin
  | log =>
    have h2K : 1 < (2 : ℝ) ^ K - 1 := by
      have : (2 : ℝ) < (2 : ℝ) ^ K := by
        simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          hK_gt
      linarith
    have hlog2K : 0 < Real.log ((2 : ℝ) ^ K - 1) := Real.log_pos h2K
    set M : ℝ := max 1 (Real.log ((2 : ℝ) ^ K - 1) / δ)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨M, hM_pos, fun B hB a ha ↦ ?_⟩
    have hB_pos : 0 < B := hM_pos.trans hB
    have hB_gt : Real.log ((2 : ℝ) ^ K - 1) / δ < B :=
      lt_of_le_of_lt (le_max_right _ _) hB
    set wB := weightedRegSol .log x a B
    have hunit : ‖B⁻¹ • wB‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB_pos)]
      exact (mul_le_mul_of_nonneg_left (weightedRegSol_norm_le .log x a hB_pos.le)
        (inv_pos.mpr hB_pos).le).trans_eq (inv_mul_cancel₀ hB_pos.ne')
    have hle := hdom B hB_pos a ha
    have hlog := lemma_logistic hK_gt (mul_pos hB_pos hγ_pos) hle
    have hmargin : l2MaxMargin x - δ < minMargin x (B⁻¹ • wB) := by
      rw [minMargin_smul_of_nonneg x (inv_pos.mpr hB_pos).le]
      have hdiv_lt : Real.log ((2 : ℝ) ^ K - 1) / B < δ := (div_lt_iff₀ hB_pos).mpr
        (by rwa [div_lt_iff₀ hδ, mul_comm] at hB_gt)
      have h2 := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hB_pos).le
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hB_pos.ne', one_mul, inv_mul_eq_div] at h2
      linarith
    exact hgap (B⁻¹ • wB) hunit hmargin

/-- For any fixed weight vector $\mathbf{a} \in [c_1, c_2]^N$, the normalized regularized
solution $B^{-1} \bar{w}^{\mathbf{a}}(B)$ converges to the $\ell_2$-max-margin direction
$\hat{u}$ as $B \to \infty$. -/
theorem lemma_reg_path {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    {uHat : EuclideanSpace ℝ (Fin d)} (huHat : IsL2MaxMarginDir x uHat)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    {a : Fin N → ℝ} (ha : ∀ i, c₁ ≤ a i ∧ a i ≤ c₂) :
    Tendsto (fun B : ℝ ↦ B⁻¹ • weightedRegSol ℓ x a B) atTop (𝓝 uHat) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, _, hM⟩ := lemma_reg_path_uniform ℓ hsep huHat hc₁ hc₁₂ ε hε
  refine ⟨M + 1, fun B hB ↦ ?_⟩
  rw [dist_eq_norm]
  exact hM B (by linarith) a ha

/-! ### Large-Norm Weighted Loss Comparison -/

/-- For any $\alpha > 0$, there exists a radius $\rho > 0$ such that every vector $w$ with
$\|w\|_2 > \rho$ has weighted loss at least that of $(1 + \alpha)\|w\|_2 \hat{u}$, uniformly
over all weight vectors $\mathbf{a} \in [c_1, c_2]^N$. -/
theorem lemma_rho {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    {uHat : EuclideanSpace ℝ (Fin d)} (huHat : IsL2MaxMarginDir x uHat)
    {α c₁ c₂ : ℝ} (hα : 0 < α) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ ρ > 0, ∀ w : EuclideanSpace ℝ (Fin d), ρ < ‖w‖ →
      ∀ a : Fin N → ℝ, (∀ i, c₁ ≤ a i ∧ a i ≤ c₂) →
        weightedLoss ℓ x a (((1 + α) * ‖w‖) • uHat) ≤ weightedLoss ℓ x a w := by
  set rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ ‖x i‖)
  have hrMax_pos : 0 < rMax := data_radius_pos hsep
  have hγ_pos : 0 < l2MaxMargin x := l2MaxMargin_pos_of_isLinearlySeparable hsep
  have huHat_margin : minMargin x uHat = l2MaxMargin x :=
    ((isL2MaxMarginDir_iff x uHat).mp huHat).2
  obtain ⟨ρ, hρ, hreg⟩ := lemma_reg_path_uniform ℓ hsep huHat hc₁ hc₁₂
    (α * l2MaxMargin x / rMax) (div_pos (mul_pos hα hγ_pos) hrMax_pos)
  refine ⟨ρ, hρ, fun w hw a ha ↦ ?_⟩
  have hwn_pos : 0 < ‖w‖ := hρ.trans hw
  set wB := weightedRegSol ℓ x a ‖w‖
  have hdist : ‖wB - ‖w‖ • uHat‖ ≤ α * l2MaxMargin x / rMax * ‖w‖ := by
    have hsmul : wB - ‖w‖ • uHat = ‖w‖ • (‖w‖⁻¹ • wB - uHat) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hwn_pos.ne', one_smul]
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos hwn_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right (hreg ‖w‖ hw a ha).le hwn_pos.le
  have hloss_le : weightedLoss ℓ x a (((1 + α) * ‖w‖) • uHat) ≤ weightedLoss ℓ x a wB := by
    rw [weightedLoss_def, weightedLoss_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [sampleLoss_def]
    have hmargin_le : ⟪wB, x i⟫_ℝ ≤ ⟪((1 + α) * ‖w‖) • uHat, x i⟫_ℝ := by
      have h1 : ⟪wB, x i⟫_ℝ = ⟪wB - ‖w‖ • uHat, x i⟫_ℝ + ⟪‖w‖ • uHat, x i⟫_ℝ := by
        rw [inner_sub_left]; ring
      have h2 : ⟪wB - ‖w‖ • uHat, x i⟫_ℝ ≤ α * l2MaxMargin x * ‖w‖ := by
        calc ⟪wB - ‖w‖ • uHat, x i⟫_ℝ
            ≤ ‖wB - ‖w‖ • uHat‖ * ‖x i‖ := real_inner_le_norm _ _
          _ ≤ (α * l2MaxMargin x / rMax * ‖w‖) * rMax :=
              mul_le_mul hdist (Finset.le_sup' (f := fun j : Fin N ↦ ‖x j‖) (Finset.mem_univ i))
                (norm_nonneg _) (by positivity)
          _ = α * l2MaxMargin x * ‖w‖ := by field_simp [hrMax_pos.ne']
      have h3 : l2MaxMargin x ≤ ⟪uHat, x i⟫_ℝ := by
        rw [← huHat_margin]; exact minMargin_le x uHat i
      rw [h1, real_inner_smul_left, real_inner_smul_left]
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hα.le) hwn_pos.le]
    exact mul_le_mul_of_nonneg_left (ℓ.strictAnti_eval.antitone hmargin_le)
      (hc₁.trans_le (ha i).1).le
  exact hloss_le.trans (weightedRegSol_le ℓ x a (norm_nonneg w) le_rfl)

/-! ### Directional Convergence of `Inc-Adam` on Scaled Rademacher Data -/

private theorem incAdamW_within_epoch_norm_le {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {η : ℕ → ℝ}
    (hη_pos : ∀ t, 0 < η t) (hη_anti : Antitone η)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (w₀ : EuclideanSpace ℝ (Fin d)) (r s : ℕ) (hs : s ≤ N) :
    ‖incAdamW ℓ x η β₁ β₂ w₀ (r * N + s) - incAdamW ℓ x η β₁ β₂ w₀ (r * N)‖ ≤
      Real.sqrt d * (N : ℝ) * adamUpdateBoundConst β₁ β₂ * η (r * N) := by
  have hsq : β₁ ^ 2 < β₂ := by nlinarith
  have hα_pos : 0 < adamUpdateBoundConst β₁ β₂ := adamUpdateBoundConst_pos hβ₁ hsq hβ₂1
  have hlinf : lInfNorm (incAdamW ℓ x η β₁ β₂ w₀ (r * N + s) -
      incAdamW ℓ x η β₁ β₂ w₀ (r * N)) ≤ (s : ℝ) * adamUpdateBoundConst β₁ β₂ * η (r * N) := by
    induction s with
    | zero => simp
    | succ k ih =>
      have hk : k ≤ N := Nat.le_of_succ_le hs
      have hsplit : incAdamW ℓ x η β₁ β₂ w₀ (r * N + (k + 1)) -
            incAdamW ℓ x η β₁ β₂ w₀ (r * N) =
          (incAdamW ℓ x η β₁ β₂ w₀ (r * N + k + 1) - incAdamW ℓ x η β₁ β₂ w₀ (r * N + k)) +
            (incAdamW ℓ x η β₁ β₂ w₀ (r * N + k) - incAdamW ℓ x η β₁ β₂ w₀ (r * N)) := by
        rw [← add_assoc]; abel
      rw [hsplit]
      have hstep := incAdamW_step_lInfNorm_le ℓ x η hβ₁ hsq hβ₂1 w₀ (hη_pos (r * N + k)).le
      have hmono : adamUpdateBoundConst β₁ β₂ * η (r * N + k) ≤
          adamUpdateBoundConst β₁ β₂ * η (r * N) :=
        mul_le_mul_of_nonneg_left (hη_anti (Nat.le_add_right _ _)) hα_pos.le
      calc lInfNorm _ ≤ lInfNorm (incAdamW ℓ x η β₁ β₂ w₀ (r * N + k + 1) -
              incAdamW ℓ x η β₁ β₂ w₀ (r * N + k)) +
            lInfNorm (incAdamW ℓ x η β₁ β₂ w₀ (r * N + k) -
              incAdamW ℓ x η β₁ β₂ w₀ (r * N)) := lInfNorm_add_le _ _
        _ ≤ adamUpdateBoundConst β₁ β₂ * η (r * N) +
              (k : ℝ) * adamUpdateBoundConst β₁ β₂ * η (r * N) :=
            add_le_add (hstep.trans hmono) (ih hk)
        _ = ((k + 1 : ℕ) : ℝ) * adamUpdateBoundConst β₁ β₂ * η (r * N) := by push_cast; ring
  have hsN : (s : ℝ) ≤ N := by exact_mod_cast hs
  calc ‖incAdamW ℓ x η β₁ β₂ w₀ (r * N + s) - incAdamW ℓ x η β₁ β₂ w₀ (r * N)‖
      ≤ Real.sqrt d * lInfNorm (incAdamW ℓ x η β₁ β₂ w₀ (r * N + s) -
          incAdamW ℓ x η β₁ β₂ w₀ (r * N)) := norm_le_sqrt_mul_lInfNorm _
    _ ≤ Real.sqrt d * ((N : ℝ) * adamUpdateBoundConst β₁ β₂ * η (r * N)) :=
        mul_le_mul_of_nonneg_left (hlinf.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsN hα_pos.le) (hη_pos _).le))
          (Real.sqrt_nonneg d)
    _ = Real.sqrt d * (N : ℝ) * adamUpdateBoundConst β₁ β₂ * η (r * N) := by ring

private theorem norm_unit_sub_unit_le {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖v - u‖ / ‖v‖ := by
  have hsplit : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = (‖u‖⁻¹ - ‖v‖⁻¹) • u + ‖v‖⁻¹ • (u - v) := by
    rw [sub_smul, smul_sub]; abel
  rw [hsplit]
  have h1 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ = |‖v‖ - ‖u‖| / ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) by
      field_simp [hu.ne', hv.ne'], abs_div, abs_of_pos (mul_pos hu hv)]
    field_simp [hu.ne', hv.ne']
  have h2 : ‖‖v‖⁻¹ • (u - v)‖ = ‖v - u‖ / ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), norm_sub_rev, inv_mul_eq_div]
  calc ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u + ‖v‖⁻¹ • (u - v)‖
      ≤ ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ + ‖‖v‖⁻¹ • (u - v)‖ := norm_add_le _ _
    _ = |‖v‖ - ‖u‖| / ‖v‖ + ‖v - u‖ / ‖v‖ := by rw [h1, h2]
    _ ≤ ‖v - u‖ / ‖v‖ + ‖v - u‖ / ‖v‖ :=
        add_le_add_left (div_le_div_of_nonneg_right (abs_norm_sub_norm_le v u) hv.le) _
    _ = 2 * ‖v - u‖ / ‖v‖ := by ring

private theorem polyLR_epoch_le_rpow {a : ℝ} (ha0 : 0 < a) (N : ℕ) [NeZero N]
    {r : ℕ} (hr : 1 ≤ r) :
    polyLR a (r * N) ≤ (r : ℝ) ^ (-a) := by
  rw [polyLR_apply]
  refine Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) ?_ (by linarith)
  have h1 : (r : ℝ) ≤ ((r * N : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right r (NeZero.pos N)
  linarith

private theorem telescope_ge_of_step {f g e : ℕ → ℝ} {r₀ : ℕ}
    (hstep : ∀ r ≥ r₀, f (r + 1) - f r ≥ g (r + 1) - g r - e r) :
    ∀ r ≥ r₀, f r - f r₀ ≥ g r - g r₀ - ∑ s ∈ Finset.Ico r₀ r, e s := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    linarith [hstep k hk]

/-- Directional convergence of `Inc-Adam` on Scaled Rademacher data: under $\beta_1 \le \beta_2$
with $0 < \beta_2 < 1$, vanishing empirical loss $\mathcal{L}(w_t) \to 0$, and polynomial step
sizes $\eta_t = (t + 2)^{-a}$ for $a \in (2/3, 1]$, the normalized iterates converge to the
unique $\ell_2$-max-margin classifier $\hat{u}$. -/
theorem thm_GR_data {N d : ℕ} [NeZero N] [NeZero d] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsr : IsScaledRademacher x)
    {uHat : EuclideanSpace ℝ (Fin d)} (huHat : IsL2MaxMarginDir x uHat)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    {a : ℝ} (ha0 : 2 / 3 < a) (ha1 : a ≤ 1) (w₀ : EuclideanSpace ℝ (Fin d))
    (hloss : Tendsto (fun t ↦ empLoss ℓ x (incAdamW ℓ x (polyLR a) β₁ β₂ w₀ t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖incAdamW ℓ x (polyLR a) β₁ β₂ w₀ t‖⁻¹ •
      incAdamW ℓ x (polyLR a) β₁ β₂ w₀ t) atTop (𝓝 uHat) := by
  have hsep : IsLinearlySeparable x := ((isScaledRademacher_iff x).mp hsr).2.2
  have ha_pos : 0 < a := by linarith
  have hη_adm := isAdmissibleLR_polyLR ha_pos ha1
  rw [isAdmissibleLR_def] at hη_adm
  obtain ⟨hη_pos, hη_anti, _, hη_zero, _⟩ := hη_adm
  set w : ℕ → EuclideanSpace ℝ (Fin d) := incAdamW ℓ x (polyLR a) β₁ β₂ w₀
  set W : ℕ → EuclideanSpace ℝ (Fin d) := fun r ↦ w (r * N)
  have huHat_norm : ‖uHat‖ = 1 := norm_eq_one_of_isL2MaxMarginDir hsep huHat
  have hnorm_top : Tendsto (fun t ↦ ‖w t‖) atTop atTop :=
    tendsto_norm_atTop_of_tendsto_empLoss_zero ℓ x hloss
  have hmul_top : Tendsto (fun r : ℕ ↦ r * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by have := NeZero.pos N; nlinarith⟩
  have hW_top : Tendsto (fun r ↦ ‖W r‖) atTop atTop := hnorm_top.comp hmul_top
  obtain ⟨c₁, c₂, hc₁, _, hGR⟩ :=
    cor_approxGRdata_polyLR ℓ hsr ha_pos ha1 hβ₁ h12 hβ₂0 hβ₂1
  obtain ⟨aw, ε, haw, _, hupd, Cε, hCε, Rε, hRε⟩ := hGR w₀
  have hc₁₂ : c₁ ≤ c₂ := (haw 0 ⟨0, NeZero.pos N⟩).1.trans (haw 0 ⟨0, NeZero.pos N⟩).2
  set Cstep : ℝ := Real.sqrt d * (N : ℝ) * adamUpdateBoundConst β₁ β₂
  have hsq : β₁ ^ 2 < β₂ := by nlinarith
  have hCstep_nn : 0 ≤ Cstep := by
    have := (adamUpdateBoundConst_pos hβ₁ hsq hβ₂1).le; dsimp [Cstep]; positivity
  have hW_step : ∀ r : ℕ, ‖W (r + 1) - W r‖ ≤ Cstep * polyLR a (r * N) := fun r ↦ by
    have h := incAdamW_within_epoch_norm_le ℓ x hη_pos hη_anti hβ₁ h12 hβ₂0 hβ₂1 w₀ r N le_rfl
    simpa [W, w, Cstep, add_mul, one_mul] using h
  have hsum2a : Summable (fun r : ℕ ↦ (r : ℝ) ^ (-(2 * a))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsum3a : Summable (fun r : ℕ ↦ (r : ℝ) ^ (-(3 * a / 2))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hW_dir : Tendsto (fun r ↦ ‖W r‖⁻¹ • W r) atTop (𝓝 uHat) := by
    rw [Metric.tendsto_atTop]
    intro η_tol hη_tol
    set δ : ℝ := min (1 / 2) (η_tol ^ 2 / 8)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set α : ℝ := δ / (1 - δ)
    have hα : 0 < α := div_pos hδ0 (sub_pos.mpr hδ1)
    have h1α_inv : (1 + α)⁻¹ = 1 - δ := by
      dsimp [α]; field_simp [(sub_pos.mpr hδ1).ne']; ring
    obtain ⟨ρ, hρ, hrho⟩ := lemma_rho ℓ hsep huHat hα hc₁ hc₁₂
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hW_top.eventually_gt_atTop (max ρ 1))
    set r₀ : ℕ := max (max R₁ Rε) 1
    set C₃ : ℝ := Cstep ^ 2 / 2
    set C₄ : ℝ := 2 * (Real.sqrt d * Cε)
    have hC₃_nn : 0 ≤ C₃ := by positivity
    have hC₄_nn : 0 ≤ C₄ := by positivity
    have hstep_ineq : ∀ r ≥ r₀,
        ⟪W (r + 1), uHat⟫_ℝ - ⟪W r, uHat⟫_ℝ ≥
          (1 - δ) * (‖W (r + 1)‖ - ‖W r‖) -
            (C₃ * (r : ℝ) ^ (-(2 * a)) + C₄ * (r : ℝ) ^ (-(3 * a / 2))) := fun r hr ↦ by
      have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
      have hr_R1 : R₁ ≤ r := ((le_max_left R₁ Rε).trans (le_max_left _ _)).trans hr
      have hr_Rε : Rε ≤ r := ((le_max_right R₁ Rε).trans (le_max_left _ _)).trans hr
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      have hWr_gt : max ρ 1 < ‖W r‖ := hR₁ r hr_R1
      have hWr_ρ : ρ < ‖W r‖ := (le_max_left ρ 1).trans_lt hWr_gt
      have hWr_1 : 1 < ‖W r‖ := (le_max_right ρ 1).trans_lt hWr_gt
      have hWr_pos : 0 < ‖W r‖ := zero_lt_one.trans hWr_1
      have hgn_pos : 0 < ‖empGrad ℓ x (W r)‖ := norm_empGrad_pos ℓ hsep (W r)
      have hconv : (1 + α) * ‖W r‖ * ⟪weightedGrad ℓ x (aw r) (W r), uHat⟫_ℝ ≤
          ⟪weightedGrad ℓ x (aw r) (W r), W r⟫_ℝ := by
        have h0 := hrho (W r) hWr_ρ (aw r) (haw r)
        have h1 := weightedLoss_sub_le_inner_weightedGrad ℓ x
          (fun i ↦ (hc₁.trans_le (haw r i).1).le) (W r) (((1 + α) * ‖W r‖) • uHat)
        rw [inner_sub_right, real_inner_smul_right] at h1
        linarith
      set dr : EuclideanSpace ℝ (Fin d) :=
        -polyLR a (r * N) • (‖empGrad ℓ x (W r)‖⁻¹ • weightedGrad ℓ x (aw r) (W r))
      have hfac_pos : 0 < polyLR a (r * N) * ‖empGrad ℓ x (W r)‖⁻¹ :=
        mul_pos (hη_pos (r * N)) (inv_pos.mpr hgn_pos)
      have hdr_ineq : ((1 + α) * ‖W r‖)⁻¹ * ⟪dr, W r⟫_ℝ ≤ ⟪dr, uHat⟫_ℝ := by
        have h1 : ⟪weightedGrad ℓ x (aw r) (W r), uHat⟫_ℝ ≤
            ((1 + α) * ‖W r‖)⁻¹ * ⟪weightedGrad ℓ x (aw r) (W r), W r⟫_ℝ := by
          rw [inv_mul_eq_div, le_div_iff₀ (mul_pos (by linarith) hWr_pos)]
          linarith
        have h2 := mul_le_mul_of_nonpos_left h1 (neg_nonpos.mpr hfac_pos.le)
        have hdu : ⟪dr, uHat⟫_ℝ =
            -(polyLR a (r * N) * ‖empGrad ℓ x (W r)‖⁻¹) *
              ⟪weightedGrad ℓ x (aw r) (W r), uHat⟫_ℝ := by
          dsimp [dr]; rw [real_inner_smul_left, real_inner_smul_left]; ring
        have hdw : ⟪dr, W r⟫_ℝ =
            -(polyLR a (r * N) * ‖empGrad ℓ x (W r)‖⁻¹) *
              ⟪weightedGrad ℓ x (aw r) (W r), W r⟫_ℝ := by
          dsimp [dr]; rw [real_inner_smul_left, real_inner_smul_left]; ring
        rw [hdu, hdw]; linarith
      have hdiff_eq : W (r + 1) - W r = dr - polyLR a (r * N) • ε r := by
        have h := hupd r
        change W (r + 1) - W r =
          -polyLR a (r * N) • (‖empGrad ℓ x (W r)‖⁻¹ • weightedGrad ℓ x (aw r) (W r) + ε r) at h
        rw [h, smul_add, neg_smul, neg_smul, ← sub_eq_add_neg]; dsimp [dr]; rw [neg_smul]
      have hdr_eq : dr = (W (r + 1) - W r) + polyLR a (r * N) • ε r := by
        rw [hdiff_eq, sub_add_cancel]
      have hmain : ⟪W (r + 1) - W r, uHat⟫_ℝ ≥
          ((1 + α) * ‖W r‖)⁻¹ * ⟪W (r + 1) - W r, W r⟫_ℝ -
            polyLR a (r * N) * ⟪ε r, uHat - ((1 + α) * ‖W r‖)⁻¹ • W r⟫_ℝ := by
        have hlhs : ⟪W (r + 1) - W r, uHat⟫_ℝ =
            ⟪dr, uHat⟫_ℝ - polyLR a (r * N) * ⟪ε r, uHat⟫_ℝ := by
          rw [hdiff_eq, inner_sub_left, real_inner_smul_left (x := ε r)]
        have hrhs : ⟪dr, W r⟫_ℝ =
            ⟪W (r + 1) - W r, W r⟫_ℝ + polyLR a (r * N) * ⟪ε r, W r⟫_ℝ := by
          rw [hdr_eq, inner_add_left, real_inner_smul_left (x := ε r)]
        rw [hlhs, inner_sub_right, real_inner_smul_right]
        rw [hrhs] at hdr_ineq
        linarith
      have hinner_id : ⟪W (r + 1) - W r, W r⟫_ℝ =
          (‖W (r + 1)‖ ^ 2 - ‖W r‖ ^ 2 - ‖W (r + 1) - W r‖ ^ 2) / 2 := by
        have h := norm_add_sq_real (W r) (W (r + 1) - W r)
        rw [add_sub_cancel, real_inner_comm (W (r + 1) - W r) (W r)] at h
        linarith
      have hquad : (‖W (r + 1)‖ ^ 2 - ‖W r‖ ^ 2) / (2 * ‖W r‖) ≥ ‖W (r + 1)‖ - ‖W r‖ := by
        rw [ge_iff_le, le_div_iff₀ (mul_pos zero_lt_two hWr_pos)]
        nlinarith [sq_nonneg (‖W (r + 1)‖ - ‖W r‖)]
      have hterm1 : ((1 + α) * ‖W r‖)⁻¹ * ⟪W (r + 1) - W r, W r⟫_ℝ ≥
          (1 - δ) * (‖W (r + 1)‖ - ‖W r‖) - C₃ * (r : ℝ) ^ (-(2 * a)) := by
        have hsplit1 : ((1 + α) * ‖W r‖)⁻¹ * ⟪W (r + 1) - W r, W r⟫_ℝ =
            (1 + α)⁻¹ * ((‖W (r + 1)‖ ^ 2 - ‖W r‖ ^ 2) / (2 * ‖W r‖)) -
              ‖W (r + 1) - W r‖ ^ 2 / (2 * (1 + α) * ‖W r‖) := by
          rw [hinner_id]; field_simp [(by linarith : (0 : ℝ) < 1 + α).ne', hWr_pos.ne']
        have hstep_sq : ‖W (r + 1) - W r‖ ^ 2 / (2 * (1 + α) * ‖W r‖) ≤
            C₃ * (r : ℝ) ^ (-(2 * a)) := by
          have hden_ge : (2 : ℝ) ≤ 2 * (1 + α) * ‖W r‖ := by nlinarith
          have h1 : ‖W (r + 1) - W r‖ ^ 2 / (2 * (1 + α) * ‖W r‖) ≤
              ‖W (r + 1) - W r‖ ^ 2 / 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two hden_ge
          have h2 : ‖W (r + 1) - W r‖ ≤ Cstep * (r : ℝ) ^ (-a) :=
            (hW_step r).trans (mul_le_mul_of_nonneg_left (polyLR_epoch_le_rpow ha_pos N hr1)
              hCstep_nn)
          have h3 : ‖W (r + 1) - W r‖ ^ 2 ≤ Cstep ^ 2 * (r : ℝ) ^ (-(2 * a)) := by
            refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq ?_
            rw [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ (-a)) 2, ← Real.rpow_mul hr_pos.le]
            congr 2; push_cast; ring
          have h4 : ‖W (r + 1) - W r‖ ^ 2 / 2 ≤ C₃ * (r : ℝ) ^ (-(2 * a)) := by
            dsimp [C₃]; linarith
          exact h1.trans h4
        rw [hsplit1, h1α_inv]
        have hq := mul_le_mul_of_nonneg_left hquad (sub_pos.mpr hδ1).le
        linarith
      have hterm2 : polyLR a (r * N) * ⟪ε r, uHat - ((1 + α) * ‖W r‖)⁻¹ • W r⟫_ℝ ≤
          C₄ * (r : ℝ) ^ (-(3 * a / 2)) := by
        have hvec_le : ‖uHat - ((1 + α) * ‖W r‖)⁻¹ • W r‖ ≤ 2 := by
          have h2 : ‖((1 + α) * ‖W r‖)⁻¹ • W r‖ = (1 + α)⁻¹ := by
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (mul_pos (by linarith) hWr_pos)), mul_inv, mul_assoc,
              inv_mul_cancel₀ hWr_pos.ne', mul_one]
          calc ‖uHat - ((1 + α) * ‖W r‖)⁻¹ • W r‖
              ≤ ‖uHat‖ + ‖((1 + α) * ‖W r‖)⁻¹ • W r‖ := norm_sub_le _ _
            _ = 1 + (1 - δ) := by rw [huHat_norm, h2, h1α_inv]
            _ ≤ 2 := by linarith
        have hinner_le : ⟪ε r, uHat - ((1 + α) * ‖W r‖)⁻¹ • W r⟫_ℝ ≤ 2 * ‖ε r‖ :=
          (real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left hvec_le (norm_nonneg _)).trans_eq (mul_comm _ _))
        have hε_le : ‖ε r‖ ≤ (Real.sqrt d * Cε) * (r : ℝ) ^ (-a / 2) :=
          (norm_le_sqrt_mul_lInfNorm (ε r)).trans
            ((mul_le_mul_of_nonneg_left (hRε r hr_Rε) (Real.sqrt_nonneg d)).trans_eq
              (mul_assoc _ _ _).symm)
        have hη_le : polyLR a (r * N) ≤ (r : ℝ) ^ (-a) := polyLR_epoch_le_rpow ha_pos N hr1
        calc polyLR a (r * N) * ⟪ε r, uHat - ((1 + α) * ‖W r‖)⁻¹ • W r⟫_ℝ
            ≤ polyLR a (r * N) * (2 * ‖ε r‖) :=
              mul_le_mul_of_nonneg_left hinner_le (hη_pos _).le
          _ ≤ (r : ℝ) ^ (-a) * (2 * ((Real.sqrt d * Cε) * (r : ℝ) ^ (-a / 2))) :=
              mul_le_mul hη_le (mul_le_mul_of_nonneg_left hε_le zero_le_two)
                (by positivity) (by positivity)
          _ = C₄ * ((r : ℝ) ^ (-a) * (r : ℝ) ^ (-a / 2)) := by dsimp [C₄]; ring
          _ = C₄ * (r : ℝ) ^ (-(3 * a / 2)) := by
              rw [← Real.rpow_add hr_pos]; congr 2; ring
      rw [← inner_sub_left]
      linarith
    set C₅ : ℝ := C₃ * (∑' s : ℕ, (s : ℝ) ^ (-(2 * a))) +
      C₄ * (∑' s : ℕ, (s : ℝ) ^ (-(3 * a / 2)))
    have htel : ∀ r ≥ r₀, ⟪W r, uHat⟫_ℝ ≥
        (1 - δ) * ‖W r‖ + (⟪W r₀, uHat⟫_ℝ - (1 - δ) * ‖W r₀‖ - C₅) := fun r hr ↦ by
      have ht := telescope_ge_of_step
        (f := fun k ↦ ⟪W k, uHat⟫_ℝ) (g := fun k ↦ (1 - δ) * ‖W k‖)
        (e := fun k ↦ C₃ * (k : ℝ) ^ (-(2 * a)) + C₄ * (k : ℝ) ^ (-(3 * a / 2)))
        (fun k hk ↦ by
          have := hstep_ineq k hk
          linarith [show (1 - δ) * ‖W (k + 1)‖ - (1 - δ) * ‖W k‖ =
            (1 - δ) * (‖W (k + 1)‖ - ‖W k‖) by ring]) r hr
      have hsum_bd : ∑ s ∈ Finset.Ico r₀ r,
          (C₃ * (s : ℝ) ^ (-(2 * a)) + C₄ * (s : ℝ) ^ (-(3 * a / 2))) ≤ C₅ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 : ∑ s ∈ Finset.Ico r₀ r, (s : ℝ) ^ (-(2 * a)) ≤
            ∑' s : ℕ, (s : ℝ) ^ (-(2 * a)) :=
          hsum2a.sum_le_tsum (Finset.Ico r₀ r) fun s _ ↦ Real.rpow_nonneg (Nat.cast_nonneg s) _
        have h2 : ∑ s ∈ Finset.Ico r₀ r, (s : ℝ) ^ (-(3 * a / 2)) ≤
            ∑' s : ℕ, (s : ℝ) ^ (-(3 * a / 2)) :=
          hsum3a.sum_le_tsum (Finset.Ico r₀ r) fun s _ ↦ Real.rpow_nonneg (Nat.cast_nonneg s) _
        dsimp [C₅]
        exact add_le_add
          (mul_le_mul_of_nonneg_left h1 hC₃_nn) (mul_le_mul_of_nonneg_left h2 hC₄_nn)
      linarith
    set K₀ : ℝ := ⟪W r₀, uHat⟫_ℝ - (1 - δ) * ‖W r₀‖ - C₅
    have hK₀_lim : Tendsto (fun r ↦ K₀ / ‖W r‖) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (hW_top.inv_tendsto_atTop).const_mul K₀
    obtain ⟨R₂, hR₂⟩ :=
      eventually_atTop.mp (hK₀_lim.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hδ0)))
    refine ⟨max r₀ R₂, fun r hr ↦ ?_⟩
    have hr_r0 : r₀ ≤ r := (le_max_left _ _).trans hr
    have hr_R1 : R₁ ≤ r := ((le_max_left R₁ Rε).trans (le_max_left _ _)).trans hr_r0
    have hWr_pos : 0 < ‖W r‖ := zero_lt_one.trans ((le_max_right ρ 1).trans_lt (hR₁ r hr_R1))
    have hinner_ge : 1 - 2 * δ < ⟪‖W r‖⁻¹ • W r, uHat⟫_ℝ := by
      rw [real_inner_smul_left, inv_mul_eq_div]
      have h1 : (1 - δ) + K₀ / ‖W r‖ ≤ ⟪W r, uHat⟫_ℝ / ‖W r‖ := by
        rw [le_div_iff₀ hWr_pos, add_mul, div_mul_cancel₀ _ hWr_pos.ne']
        exact htel r hr_r0
      have h2 : -δ < K₀ / ‖W r‖ := hR₂ r ((le_max_right _ _).trans hr)
      linarith
    have hunit_norm : ‖‖W r‖⁻¹ • W r‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hWr_pos),
        inv_mul_cancel₀ hWr_pos.ne']
    have hdist_sq : ‖‖W r‖⁻¹ • W r - uHat‖ ^ 2 < η_tol ^ 2 := by
      have hsq_eq : ‖‖W r‖⁻¹ • W r - uHat‖ ^ 2 = 2 - 2 * ⟪‖W r‖⁻¹ • W r, uHat⟫_ℝ := by
        rw [norm_sub_sq_real, hunit_norm, huHat_norm]; ring
      have hδ_le : δ ≤ η_tol ^ 2 / 8 := min_le_right _ _
      rw [hsq_eq]; linarith
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (‖W r‖⁻¹ • W r - uHat)]
  have hdiv_top : Tendsto (fun t : ℕ ↦ t / N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b * N, fun t ht ↦ (Nat.le_div_iff_mul_le (NeZero.pos N)).mpr ht⟩
  have hW_div_dir : Tendsto (fun t : ℕ ↦ ‖W (t / N)‖⁻¹ • W (t / N)) atTop (𝓝 uHat) :=
    hW_dir.comp hdiv_top
  have hdiff_zero : Tendsto (fun t : ℕ ↦ ‖w t‖⁻¹ • w t - ‖W (t / N)‖⁻¹ • W (t / N))
      atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun t : ℕ ↦ 2 * Cstep * polyLR a ((t / N) * N)) atTop (𝓝 0) := by
      simpa using (hη_zero.comp (hmul_top.comp hdiv_top)).const_mul (2 * Cstep)
    refine squeeze_zero_norm' ?_ hbound_lim
    filter_upwards [hnorm_top.eventually_ge_atTop (1 : ℝ),
      (hW_top.comp hdiv_top).eventually_gt_atTop (0 : ℝ)] with t hwt hWt
    have hdecomp : t = (t / N) * N + t % N := by
      rw [mul_comm]; exact (Nat.div_add_mod t N).symm
    have hstep_t : ‖w t - W (t / N)‖ ≤ Cstep * polyLR a ((t / N) * N) := by
      have h := incAdamW_within_epoch_norm_le ℓ x hη_pos hη_anti hβ₁ h12 hβ₂0 hβ₂1 w₀
        (t / N) (t % N) (Nat.mod_lt t (NeZero.pos N)).le
      simpa [w, W, Cstep, ← hdecomp] using h
    have h1 : ‖‖w t‖⁻¹ • w t - ‖W (t / N)‖⁻¹ • W (t / N)‖ ≤
        2 * ‖w t - W (t / N)‖ / ‖w t‖ := by
      rw [norm_sub_rev]
      exact norm_unit_sub_unit_le hWt (lt_of_lt_of_le zero_lt_one hwt)
    have h2 : 2 * ‖w t - W (t / N)‖ / ‖w t‖ ≤ 2 * ‖w t - W (t / N)‖ :=
      div_le_self (by positivity) hwt
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hstep_t zero_le_two).trans_eq
      (mul_assoc _ _ _).symm))
  have heq : (fun t : ℕ ↦ ‖w t‖⁻¹ • w t) =
      fun t : ℕ ↦ (‖w t‖⁻¹ • w t - ‖W (t / N)‖⁻¹ • W (t / N)) +
        ‖W (t / N)‖⁻¹ • W (t / N) := funext fun t ↦ by abel
  rw [heq]
  simpa using hdiff_zero.add hW_div_dir

end Papers.arxiv_2510_26303
