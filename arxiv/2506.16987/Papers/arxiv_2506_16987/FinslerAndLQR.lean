module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Holroyd, Radu Cimpeanu, Susana N.
   Gomes, "Non-linear estimators for the observation and stabilisation of falling liquid films",
   arXiv:2506.16987 (v1), https://arxiv.org/abs/2506.16987v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2506_16987.HurwitzLyapunov

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Finsler's Lemma, Static Output-Feedback LQR, CARE Reduction, and Duality

This module formalizes Finsler's lemma, the first-order static output-feedback LQR optimality
conditions (`eqn:cond1`–`eqn:cond3`), the collapse to the continuous algebraic Riccati equation
(CARE, `eqn:care`) at `C = 1` alongside the printed CARE discrepancy witness (`article-arxiv.tex`
line 306), and stabilizability–detectability transpose duality (`article-arxiv.tex:351`) for
Oscar Holroyd, Radu Cimpeanu, and Susana N. Gomes, *Non-linear estimators for the observation and
stabilisation of falling liquid films* (`arXiv:2506.16987v1`), in Lean with standard Lean axioms.

## Main declarations

- `posDef_sub_smul_transpose_mul_of_neg_on_ker`: Finsler's lemma on finite-dimensional real
  inner-product spaces.
- `SatisfiesStaticOutputFeedback`, `SatisfiesCARE`, `lqrGain`: static output-feedback LQR
  optimality equations `(4.1)`–`(4.3)`, continuous algebraic Riccati equation, and LQR feedback
  gain `K = -R⁻¹ Bᵀ P`.
- `trace_eq_trace_mul_of_lyapunov`, `staticOutputFeedback_id_iff_care`: cyclic trace-cost
  identity and equivalence between full-state static output feedback (`C = 1`) and CARE.
- `printedCAREResidual`, `printedCAREResidual_eq_of_satisfiesCARE`,
  `printedCAREResidual_ne_zero`, `printedCAREResidual_thinFilm_fin_one_ne_zero`: analysis and
  1D thin-film counterexample for the printed CARE expression in `article-arxiv.tex:306`.
- `IsStabilizable`, `IsDetectable`, `isDetectable_iff_isStabilizable_transpose`: stabilizability,
  detectability, and transpose duality.

## Source correspondence (`article-arxiv.tex`, Sections 4–4.1, lines 298–351)

- `sec:restricted_observations` (equations `(4.1)`–`(4.4)`): `SatisfiesStaticOutputFeedback`,
  `SatisfiesCARE`, `lqrGain`, `staticOutputFeedback_id_iff_care`.
- `sub:observation_and_estimation` (equation `(4.10)`, line 351): `IsStabilizable`,
  `IsDetectable`, `isDetectable_iff_isStabilizable_transpose`.

## Formalization Notes

In Section 4, equation `(4.4)` (`article-arxiv.tex`, line 306) prints
`0 = Aᵀ P + P A_c + - P B R⁻¹ Bᵀ P` when specializing `(4.1)`–`(4.3)` to `C = I`. Because
`A_c = A + B K` with `K = -R⁻¹ Bᵀ P` already contributes `-P B R⁻¹ Bᵀ P` inside `P A_c`, and the
state-cost term `Q` from `(4.1)` is omitted, the printed expression evaluates to
`-(Q + P B R⁻¹ Bᵀ P)` rather than `0` (`printedCAREResidual_ne_zero`,
`printedCAREResidual_thinFilm_fin_one_ne_zero`).
-/

public section

noncomputable section

open Topology
open scoped Matrix

namespace Papers.arxiv_2506_16987

/-! ### 1. Finsler's Lemma -/

section FinslerLemma

variable {n p : Type*}

private lemma real_dotProduct_self_nonneg {k : Type*} [Fintype k] (w : k → ℝ) :
    0 ≤ dotProduct w w :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)

private lemma real_dotProduct_self_eq_zero {k : Type*} [Fintype k] {w : k → ℝ}
    (hw : dotProduct w w = 0) : w = 0 := by
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (w j)).mp hw i
    (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

private lemma exists_pos_finsler_sphere [Fintype n] [Nonempty n] [Fintype p]
    {S_A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hker : ∀ x : n → ℝ, x ≠ 0 → C.mulVec x = 0 → dotProduct x (S_A.mulVec x) < 0) :
    ∃ α : ℝ, 0 < α ∧
      ∀ u : n → ℝ, ∑ i : n, |u i| = 1 →
        0 < -dotProduct u (S_A.mulVec u) + α * dotProduct (C.mulVec u) (C.mulVec u) := by
  let f : (n → ℝ) → ℝ := fun u ↦ -dotProduct u (S_A.mulVec u)
  let g : (n → ℝ) → ℝ := fun u ↦ dotProduct (C.mulVec u) (C.mulVec u)
  let l1 : (n → ℝ) → ℝ := fun u ↦ ∑ i : n, |u i|
  have hf_cont : Continuous f :=
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).neg
  have hg_cont : Continuous g :=
    (continuous_const.matrix_mulVec continuous_id).dotProduct
      (continuous_const.matrix_mulVec continuous_id)
  have hl1_cont : Continuous l1 := by
    dsimp [l1]
    fun_prop
  let S1 : Set (n → ℝ) := {u | l1 u = 1}
  have hS1_closed : IsClosed S1 := isClosed_eq hl1_cont continuous_const
  have hS1_sub : S1 ⊆ Metric.closedBall (0 : n → ℝ) 1 := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    have hi : |u i| ≤ ∑ j : n, |u j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (u j)) (Finset.mem_univ i)
    have hl1 : ∑ j : n, |u j| = 1 := hu
    simpa only [Real.norm_eq_abs, hl1] using hi
  have hS1_compact : IsCompact S1 := (isCompact_closedBall (0 : n → ℝ) 1).of_isClosed_subset
    hS1_closed hS1_sub
  let Kset : Set (n → ℝ) := S1 ∩ {u | f u ≤ 0}
  have hK_compact : IsCompact Kset :=
    hS1_compact.inter_right (isClosed_le hf_cont continuous_const)
  have hg_pos_on_K : ∀ u ∈ Kset, 0 < g u := by
    rintro u ⟨huS, hfu⟩
    have hl1_eq : ∑ i : n, |u i| = 1 := huS
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0] at hl1_eq
      simp at hl1_eq
    have hCu_ne : C.mulVec u ≠ 0 := by
      intro hCu
      have hlt := hker u hu_ne hCu
      have hfu' : -dotProduct u (S_A.mulVec u) ≤ 0 := hfu
      linarith
    exact lt_of_le_of_ne (real_dotProduct_self_nonneg _)
      (fun h0 ↦ hCu_ne (real_dotProduct_self_eq_zero h0.symm))
  rcases Kset.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, one_pos, fun u huS ↦ ?_⟩
    have hu_not : u ∉ Kset := by simp [hK_emp]
    have hfu_pos : 0 < f u := lt_of_not_ge fun hle ↦ hu_not ⟨huS, hle⟩
    have hgu_nn : 0 ≤ g u := real_dotProduct_self_nonneg _
    change 0 < f u + 1 * g u
    linarith
  · obtain ⟨u_min, hu_min_mem, hu_min_le⟩ :=
      hK_compact.exists_isMinOn hK_ne hg_cont.continuousOn
    have hS1_ne : S1.Nonempty := by
      classical
      let i₀ : n := Classical.arbitrary n
      refine ⟨Pi.single i₀ 1, ?_⟩
      change ∑ i : n, |(Pi.single i₀ (1 : ℝ) : n → ℝ) i| = 1
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
    obtain ⟨u_lo, _, hu_lo_le⟩ := hS1_compact.exists_isMinOn hS1_ne hf_cont.continuousOn
    let m₀ : ℝ := g u_min
    have hm₀_pos : 0 < m₀ := hg_pos_on_K u_min hu_min_mem
    let M : ℝ := max (-f u_lo) 0 + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨M / m₀, div_pos hM_pos hm₀_pos, fun u huS ↦ ?_⟩
    change 0 < f u + (M / m₀) * g u
    by_cases hfu : f u ≤ 0
    · have huK : u ∈ Kset := ⟨huS, hfu⟩
      have hgu_ge : m₀ ≤ g u := hu_min_le huK
      have hfu_ge : -M < f u := by
        have h1 : f u_lo ≤ f u := hu_lo_le huS
        have h2 : -f u_lo ≤ max (-f u_lo) 0 := le_max_left _ _
        have hM_eq : M = max (-f u_lo) 0 + 1 := rfl
        linarith
      have hprod : M ≤ (M / m₀) * g u := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm₀_pos]
        exact mul_le_mul_of_nonneg_left hgu_ge hM_pos.le
      linarith
    · have hfu_pos : 0 < f u := lt_of_not_ge hfu
      have hgu_nn : 0 ≤ g u := real_dotProduct_self_nonneg _
      have hprod_nn : 0 ≤ (M / m₀) * g u := mul_nonneg (div_nonneg hM_pos.le hm₀_pos.le) hgu_nn
      linarith

/-- **Finsler's Lemma.** If `S_A : Matrix n n ℝ` is symmetric (`S_A.IsSymm`) and strictly negative
on all nonzero vectors in `ker C` (`x ≠ 0 → C.mulVec x = 0 → x ⬝ᵥ S_A.mulVec x < 0`), then there
exists `α > 0` such that `-(S_A - α • (Cᵀ * C))` is positive definite. -/
theorem posDef_sub_smul_transpose_mul_of_neg_on_ker [Fintype n] [Fintype p]
    {S_A : Matrix n n ℝ} (hSA : S_A.IsSymm) (C : Matrix p n ℝ)
    (hker : ∀ x : n → ℝ, x ≠ 0 → C.mulVec x = 0 → dotProduct x (S_A.mulVec x) < 0) :
    ∃ α : ℝ, 0 < α ∧ (-(S_A - α • (Cᵀ * C))).PosDef := by
  by_cases hn : Nonempty n
  · have : Nonempty n := hn
    obtain ⟨α, hα_pos, hS1_pos⟩ := exists_pos_finsler_sphere hker
    have hsymm : (-(S_A - α • (Cᵀ * C))).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_neg,
        Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hSA.eq]
    refine ⟨α, hα_pos, Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_⟩
    rw [star_trivial]
    let r : ℝ := ∑ i : n, |x i|
    have hr_nn : 0 ≤ r := Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)
    have hr_ne : r ≠ 0 := by
      intro hr0
      apply hx
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (x j)).mp hr0 i
        (Finset.mem_univ i)
      exact abs_eq_zero.mp hi
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nn hr_ne.symm
    let u : n → ℝ := r⁻¹ • x
    have hu_S1 : ∑ i : n, |u i| = 1 := by
      have hterm : ∀ i : n, |u i| = r⁻¹ * |x i| := fun i ↦ by
        change |r⁻¹ * x i| = r⁻¹ * |x i|
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
      simp_rw [hterm, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hr_ne
    have hu_pos := hS1_pos u hu_S1
    have hxx : x = r • u := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
    have hCTC : dotProduct x ((Cᵀ * C).mulVec x) = dotProduct (C.mulVec x) (C.mulVec x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hquad_S : dotProduct x (S_A.mulVec x) = r ^ 2 * dotProduct u (S_A.mulVec u) := by
      conv_lhs => rw [hxx]
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hquad_C : dotProduct (C.mulVec x) (C.mulVec x) =
        r ^ 2 * dotProduct (C.mulVec u) (C.mulVec u) := by
      conv_lhs => rw [hxx]
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hquad_eq : dotProduct x ((-(S_A - α • (Cᵀ * C))).mulVec x) =
        r ^ 2 * (-dotProduct u (S_A.mulVec u) + α * dotProduct (C.mulVec u) (C.mulVec u)) := by
      rw [neg_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hCTC, hquad_S, hquad_C]
      ring
    rw [hquad_eq]
    exact mul_pos (sq_pos_of_pos hr_pos) hu_pos
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hsymm : (-(S_A - (1 : ℝ) • (Cᵀ * C))).IsHermitian := by
      ext i j
      exact IsEmpty.elim ‹IsEmpty n› i
    exact ⟨1, one_pos, Matrix.PosDef.of_dotProduct_mulVec_pos hsymm
      fun x hx ↦ False.elim (hx (Subsingleton.elim x 0))⟩

end FinslerLemma

/-! ### 2. Static Output-Feedback LQR, CARE Reduction, and Transpose Duality -/

section StaticOutputFeedbackAndCARE

variable {n m p : Type*}

/-- First-order static output-feedback LQR optimality system `(4.1)`–`(4.3)` for `(P, S, K)` with
closed-loop matrix `A_c = matrixClosedLoop A B K C = A + B * K * C`:
1. `A_cᵀ * P + P * A_c + Cᵀ * Kᵀ * R * K * C + Q = 0`,
2. `A_c * S + S * A_cᵀ + 1 = 0`,
3. `R * K * C * S * Cᵀ + Bᵀ * P * S * Cᵀ = 0`. -/
def SatisfiesStaticOutputFeedback [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (P S : Matrix n n ℝ) (K : Matrix m p ℝ) : Prop :=
  let A_c := matrixClosedLoop A B K C
  A_cᵀ * P + P * A_c + Cᵀ * Kᵀ * R * K * C + Q = 0 ∧
    A_c * S + S * A_cᵀ + 1 = 0 ∧
    R * K * C * S * Cᵀ + Bᵀ * P * S * Cᵀ = 0

theorem satisfiesStaticOutputFeedback_def [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (P S : Matrix n n ℝ) (K : Matrix m p ℝ) :
    SatisfiesStaticOutputFeedback A B C Q R P S K =
      ((matrixClosedLoop A B K C)ᵀ * P + P * matrixClosedLoop A B K C +
          Cᵀ * Kᵀ * R * K * C + Q = 0 ∧
        matrixClosedLoop A B K C * S + S * (matrixClosedLoop A B K C)ᵀ + 1 = 0 ∧
        R * K * C * S * Cᵀ + Bᵀ * P * S * Cᵀ = 0) := by
  rfl

@[simp, grind =]
theorem satisfiesStaticOutputFeedback_iff [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {P S : Matrix n n ℝ} {K : Matrix m p ℝ} :
    SatisfiesStaticOutputFeedback A B C Q R P S K ↔
      (matrixClosedLoop A B K C)ᵀ * P + P * matrixClosedLoop A B K C +
          Cᵀ * Kᵀ * R * K * C + Q = 0 ∧
        matrixClosedLoop A B K C * S + S * (matrixClosedLoop A B K C)ᵀ + 1 = 0 ∧
        R * K * C * S * Cᵀ + Bᵀ * P * S * Cᵀ = 0 := by
  rfl

/-- Continuous-time algebraic Riccati equation (CARE)
`Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P = 0`. -/
def SatisfiesCARE [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) : Prop :=
  Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P = 0

theorem satisfiesCARE_def [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) :
    SatisfiesCARE A B Q R P = (Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P = 0) := by
  rfl

@[simp, grind =]
theorem satisfiesCARE_iff [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} :
    SatisfiesCARE A B Q R P ↔ Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P = 0 := by
  rfl

/-- Full-state LQR feedback gain `K = -(R⁻¹ * Bᵀ * P)`. -/
def lqrGain [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) : Matrix m n ℝ :=
  -(R⁻¹ * Bᵀ * P)

theorem lqrGain_def [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    lqrGain B R P = -(R⁻¹ * Bᵀ * P) := by
  rfl

@[simp, grind =]
theorem lqrGain_apply [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) (i : m) (j : n) :
    lqrGain B R P i j = -(R⁻¹ * Bᵀ * P) i j := by
  rfl

/-- **Trace-cost identity along dual Lyapunov equations.** If `A_cᵀ * P + P * A_c + M = 0` and
`A_c * S + S * A_cᵀ + 1 = 0`, then `P.trace = (M * S).trace`. -/
theorem trace_eq_trace_mul_of_lyapunov [Fintype n] [DecidableEq n]
    {A_c P S M : Matrix n n ℝ}
    (hP : A_cᵀ * P + P * A_c + M = 0) (hS : A_c * S + S * A_cᵀ + 1 = 0) :
    P.trace = (M * S).trace := by
  have h1 : P = -(P * (A_c * S + S * A_cᵀ)) := by
    have hS' : A_c * S + S * A_cᵀ = -1 := eq_neg_of_add_eq_zero_left hS
    rw [hS', Matrix.mul_neg, Matrix.mul_one, neg_neg]
  have hM : M = -(A_cᵀ * P + P * A_c) := by
    exact eq_neg_of_add_eq_zero_right (by simpa only [add_comm] using hP)
  rw [h1, hM, Matrix.mul_add, Matrix.trace_neg, Matrix.trace_add, Matrix.neg_mul, Matrix.add_mul,
    Matrix.trace_neg, Matrix.trace_add]
  have hc1 : (P * (A_c * S)).trace = (P * A_c * S).trace := by rw [Matrix.mul_assoc]
  have hc2 : (P * (S * A_cᵀ)).trace = (A_cᵀ * P * S).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (P * S) A_cᵀ, ← Matrix.mul_assoc]
  rw [hc1, hc2, add_comm]

/-- **Reduction of static output feedback `(4.1)`–`(4.3)` to CARE at `C = 1`.** Suppose `R.PosDef`,
`P.IsSymm`, and `S` is invertible (`IsUnit S`). Then `(P, S, K)` satisfies
`SatisfiesStaticOutputFeedback A B 1 Q R P S K` if and only if `K = lqrGain B R P`,
`(A + B * K) * S + S * (A + B * K)ᵀ + 1 = 0`, and `SatisfiesCARE A B Q R P`. -/
theorem staticOutputFeedback_id_iff_care [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P S : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hR : R.PosDef) (hP : P.IsSymm) (hS : IsUnit S) :
    SatisfiesStaticOutputFeedback A B (1 : Matrix n n ℝ) Q R P S K ↔
      K = lqrGain B R P ∧
        (A + B * K) * S + S * (A + B * K)ᵀ + 1 = 0 ∧
        SatisfiesCARE A B Q R P := by
  have hR_unit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hRinvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_unit
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_unit
  have hRinv_symm : R⁻¹.IsSymm := hR.isHermitian.isSymm.inv
  obtain ⟨uS, huS⟩ := hS
  have hS_cancel : ∀ X : Matrix m n ℝ, X * S = 0 ↔ X = 0 := fun X ↦ by
    refine ⟨fun hX ↦ ?_, fun hX ↦ by rw [hX, Matrix.zero_mul]⟩
    calc X = X * (uS.val * uS.inv) := by rw [uS.val_inv, Matrix.mul_one]
      _ = (X * S) * uS.inv := by rw [huS, Matrix.mul_assoc]
      _ = 0 := by rw [hX, Matrix.zero_mul]
  have hK_iff :
      R * K * (1 : Matrix n n ℝ) * S * (1 : Matrix n n ℝ)ᵀ +
          Bᵀ * P * S * (1 : Matrix n n ℝ)ᵀ = 0 ↔
        K = lqrGain B R P := by
    simp only [Matrix.mul_one, Matrix.transpose_one]
    have hfact : R * K * S + Bᵀ * P * S = (R * K + Bᵀ * P) * S := by
      rw [Matrix.add_mul]
    rw [hfact, hS_cancel]
    constructor
    · intro hRK
      have h1 : R * K = -(Bᵀ * P) := eq_neg_of_add_eq_zero_left hRK
      calc K = (R⁻¹ * R) * K := by rw [hRinvR, Matrix.one_mul]
        _ = R⁻¹ * (R * K) := by rw [Matrix.mul_assoc]
        _ = -(R⁻¹ * Bᵀ * P) := by rw [h1, Matrix.mul_neg, Matrix.mul_assoc]
        _ = lqrGain B R P := rfl
    · intro hK
      rw [hK, lqrGain_def, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRRinv,
        Matrix.one_mul, neg_add_cancel]
  have hcare_subst : ∀ (hK : K = lqrGain B R P),
      (matrixClosedLoop A B K (1 : Matrix n n ℝ))ᵀ * P +
          P * matrixClosedLoop A B K (1 : Matrix n n ℝ) +
          (1 : Matrix n n ℝ)ᵀ * Kᵀ * R * K * (1 : Matrix n n ℝ) + Q =
        Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P := fun hK ↦ by
    rw [matrixClosedLoop_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hK,
      lqrGain_def]
    have hKt : (-(R⁻¹ * Bᵀ * P))ᵀ = -(P * B * R⁻¹) := by
      rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hP.eq, hRinv_symm.eq, Matrix.mul_assoc]
    have h1 : (A + B * -(R⁻¹ * Bᵀ * P))ᵀ * P = Aᵀ * P - P * B * R⁻¹ * Bᵀ * P := by
      rw [Matrix.transpose_add, Matrix.transpose_mul, hKt, Matrix.neg_mul, Matrix.add_mul,
        Matrix.neg_mul, ← sub_eq_add_neg]
    have h2 : P * (A + B * -(R⁻¹ * Bᵀ * P)) = P * A - P * B * R⁻¹ * Bᵀ * P := by
      rw [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_neg, ← sub_eq_add_neg]
      simp only [Matrix.mul_assoc]
    have h3 : (-(R⁻¹ * Bᵀ * P))ᵀ * R * -(R⁻¹ * Bᵀ * P) = P * B * R⁻¹ * Bᵀ * P := by
      rw [hKt, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      calc P * B * R⁻¹ * R * (R⁻¹ * Bᵀ * P)
          = P * B * (R⁻¹ * R) * (R⁻¹ * Bᵀ * P) := by simp only [Matrix.mul_assoc]
        _ = P * B * R⁻¹ * Bᵀ * P := by rw [hRinvR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, h2, h3]
    abel
  rw [satisfiesStaticOutputFeedback_iff]
  constructor
  · rintro ⟨heq1, heq2, heq3⟩
    have hK : K = lqrGain B R P := hK_iff.mp heq3
    rw [matrixClosedLoop_one] at heq2
    refine ⟨hK, heq2, ?_⟩
    rw [satisfiesCARE_iff, ← hcare_subst hK]
    exact heq1
  · rintro ⟨hK, heq2, hcare⟩
    refine ⟨?_, ?_, hK_iff.mpr hK⟩
    · rw [hcare_subst hK]
      exact satisfiesCARE_iff.mp hcare
    · rwa [matrixClosedLoop_one]

/-- Literal printed right-hand side `Aᵀ * P + P * A_c - P * B * R⁻¹ * Bᵀ * P` of equation `(4.4)`
in `arXiv:2506.16987v1` (line 306), where `A_c = A + B * lqrGain B R P`. -/
def printedCAREResidual [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    Matrix n n ℝ :=
  Aᵀ * P + P * (A + B * lqrGain B R P) - P * B * R⁻¹ * Bᵀ * P

theorem printedCAREResidual_def [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    printedCAREResidual A B R P =
      Aᵀ * P + P * (A + B * lqrGain B R P) - P * B * R⁻¹ * Bᵀ * P := by
  rfl

/-- Algebraic simplification of `printedCAREResidual`: along any CARE solution `P`, the printed
expression in equation `(4.4)` equals `-(Q + P * B * R⁻¹ * Bᵀ * P)`. -/
theorem printedCAREResidual_eq_of_satisfiesCARE [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hcare : SatisfiesCARE A B Q R P) :
    printedCAREResidual A B R P = -(Q + P * B * R⁻¹ * Bᵀ * P) := by
  have h0 : Aᵀ * P + P * A = P * B * R⁻¹ * Bᵀ * P - Q := by
    have hc := satisfiesCARE_iff.mp hcare
    exact eq_sub_of_add_eq (sub_eq_zero.mp hc)
  have hPAc : P * (A + B * lqrGain B R P) = P * A - P * B * R⁻¹ * Bᵀ * P := by
    rw [lqrGain_def, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_neg, ← sub_eq_add_neg]
    simp only [Matrix.mul_assoc]
  rw [printedCAREResidual_def, hPAc]
  have hexp : Aᵀ * P + (P * A - P * B * R⁻¹ * Bᵀ * P) - P * B * R⁻¹ * Bᵀ * P =
      (Aᵀ * P + P * A) - P * B * R⁻¹ * Bᵀ * P - P * B * R⁻¹ * Bᵀ * P := by abel
  rw [hexp, h0]
  abel

/-- **Discrepancy of the literal printed CARE `(4.4)`.** On any nonempty state space
(`[Nonempty n]`), when `Q.PosDef`, `R.PosDef`, and `P.IsSymm` solves the CARE
`SatisfiesCARE A B Q R P`, the printed expression `printedCAREResidual A B R P` is strictly
negative definite and hence nonzero. -/
theorem printedCAREResidual_ne_zero [Fintype n] [Nonempty n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.IsSymm)
    (hcare : SatisfiesCARE A B Q R P) :
    printedCAREResidual A B R P ≠ 0 := by
  rw [printedCAREResidual_eq_of_satisfiesCARE hcare]
  have hRinv_pd : R⁻¹.PosDef := hR.inv
  have hquad_psd : (P * B * R⁻¹ * Bᵀ * P).PosSemidef := by
    have hBT_P : (Bᵀ * P)ᵀ * R⁻¹ * (Bᵀ * P) = P * B * R⁻¹ * Bᵀ * P := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq]
      simp only [Matrix.mul_assoc]
    rw [← hBT_P, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hRinv_pd.posSemidef.conjTranspose_mul_mul_same (Bᵀ * P)
  have hsum_pd : (Q + P * B * R⁻¹ * Bᵀ * P).PosDef := hQ.add_posSemidef hquad_psd
  intro hneg0
  have hsum0 : Q + P * B * R⁻¹ * Bᵀ * P = 0 := neg_eq_zero.mp hneg0
  classical
  let i₀ : n := Classical.arbitrary n
  let e : n → ℝ := Pi.single i₀ 1
  have he_ne : e ≠ 0 :=
    fun h0 ↦ (one_ne_zero (α := ℝ)) (by simpa [e] using congrFun h0 i₀)
  have hpos : 0 < dotProduct e ((Q + P * B * R⁻¹ * Bᵀ * P).mulVec e) := by
    simpa only [star_trivial] using hsum_pd.dotProduct_mulVec_pos he_ne
  rw [hsum0, Matrix.zero_mulVec, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Concrete 1D thin-film counterexample to the literal printed equation `(4.4)`: with `n = m =
Fin 1`, `A = -1`, `B = 1`, `Q = thinFilmStateWeight 1 1 (Fin 1) = 1`, and `R = 1`, the stabilizing
positive-definite CARE solution `P = (√2 - 1) • 1` satisfies `(4.1)`–`(4.3)` at `C = 1`, whereas
`printedCAREResidual A B R P ≠ 0`. -/
theorem printedCAREResidual_thinFilm_fin_one_ne_zero :
    let A : Matrix (Fin 1) (Fin 1) ℝ := -1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := thinFilmStateWeight 1 1 (Fin 1)
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := (Real.sqrt 2 - 1) • 1
    Q.PosDef ∧ R.PosDef ∧ P.PosDef ∧ SatisfiesCARE A B Q R P ∧
      IsHurwitz (A + B * lqrGain B R P) ∧ printedCAREResidual A B R P ≠ 0 := by
  intro A B Q R P
  have hQ_eq : Q = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [Q, thinFilmStateWeight_def]
  have hQ_pd : Q.PosDef := posDef_thinFilmStateWeight (Fin 1) one_pos one_pos
  have hR_pd : R.PosDef := Matrix.PosDef.one
  have hsqrt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hP_pd : P.PosDef := Matrix.PosDef.one.smul (sub_pos.mpr hsqrt)
  have hcare : SatisfiesCARE A B Q R P := by
    rw [satisfiesCARE_iff, hQ_eq]
    ext i j
    fin_cases i; fin_cases j
    simp [A, B, R, P]
    nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
  have hcl_eq : A + B * lqrGain B R P = -(Real.sqrt 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, B, R, P, lqrGain_def]
    ring
  have hcl_hurw : IsHurwitz (A + B * lqrGain B R P) := by
    rw [hcl_eq]
    refine isHurwitz_of_lyapunov Matrix.PosDef.one ?_
    have hlyap : -((-(Real.sqrt 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ * 1 +
        1 * (-(Real.sqrt 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
        (2 * Real.sqrt 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp; ring
    rw [hlyap]
    exact Matrix.PosDef.one.smul (by positivity)
  exact ⟨hQ_pd, hR_pd, hP_pd, hcare, hcl_hurw,
    printedCAREResidual_ne_zero hQ_pd hR_pd hP_pd.isHermitian.isSymm hcare⟩

/-! #### Stabilizability, Detectability, and Transpose Duality -/

/-- A pair `(A, B)` is **stabilizable** if there exists a feedback matrix `K : Matrix m n ℝ` such
that `A + B * K` is Hurwitz (`IsHurwitz (A + B * K)`). -/
def IsStabilizable [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  ∃ K : Matrix m n ℝ, IsHurwitz (A + B * K)

theorem isStabilizable_def [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsStabilizable A B = ∃ K : Matrix m n ℝ, IsHurwitz (A + B * K) := by
  rfl

theorem isStabilizable_iff [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsStabilizable A B ↔ ∃ K : Matrix m n ℝ, IsHurwitz (A + B * K) := by
  rfl

/-- Every Hurwitz matrix `A` is stabilizable with any input matrix `B` via `K = 0`. -/
theorem IsHurwitz.isStabilizable [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : IsHurwitz A) (B : Matrix n m ℝ) :
    IsStabilizable A B :=
  ⟨0, by simpa using hA⟩

/-- A pair `(A, C)` is **detectable** if there exists an observer gain `L : Matrix n p ℝ` such that
`A - L * C` is Hurwitz (`IsHurwitz (A - L * C)`), matching equation `(4.10)` in Section 4.1. -/
def IsDetectable [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) : Prop :=
  ∃ L : Matrix n p ℝ, IsHurwitz (A - L * C)

theorem isDetectable_def [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsDetectable A C = ∃ L : Matrix n p ℝ, IsHurwitz (A - L * C) := by
  rfl

theorem isDetectable_iff [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsDetectable A C ↔ ∃ L : Matrix n p ℝ, IsHurwitz (A - L * C) := by
  rfl

/-- Every Hurwitz matrix `A` is detectable with any output matrix `C` via `L = 0`. -/
theorem IsHurwitz.isDetectable [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} (hA : IsHurwitz A) (C : Matrix p n ℝ) :
    IsDetectable A C :=
  ⟨0, by simpa using hA⟩

/-- **Detectability–stabilizability transpose duality.** `(A, C)` is detectable if and only if
`(Aᵀ, Cᵀ)` is stabilizable. -/
theorem isDetectable_iff_isStabilizable_transpose [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsDetectable A C ↔ IsStabilizable Aᵀ Cᵀ := by
  rw [isDetectable_iff, isStabilizable_iff]
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨-Lᵀ, ?_⟩, fun ⟨K, hK⟩ ↦ ⟨-Kᵀ, ?_⟩⟩
  · have htr := hL.transpose
    rwa [Matrix.transpose_sub, Matrix.transpose_mul, sub_eq_add_neg, ← Matrix.mul_neg] at htr
  · have htr := hK.transpose
    simpa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_neg, sub_eq_add_neg] using htr

end StaticOutputFeedbackAndCARE

end Papers.arxiv_2506_16987
