module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Brosch, Jan Schwiddessen, Angelika
   Wiegele, "The Augmented Mixing Method: Computing High-Accuracy Primal-Dual Solutions to
   Large-Scale SDPs via Column Updates", arXiv:2507.20386, https://arxiv.org/abs/2507.20386,
   DOI: https://doi.org/10.1080/10556788.2026.2683647. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.WithBot
public import Papers.arxiv_2507_20386.MixedSDP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual and Penalty Parameter Updates, Scaling, Column Orders, and Solver Parameters

Formalization of Sections 3.4, 4.1, 4.2, and 4.7 of Brosch, Schwiddessen, and Wiegele
(`arXiv:2507.20386`) under standard Lean axioms, downstream of `MixedSDP`:

1. **Dual variable updates (Section 3.4)**: `dualEqUpdate`, `dualIneqUpdate`, nonnegativity,
   and KKT fixed-point equivalences (`dualUpdate_fixed_iff_isKktTriple`).
2. **Active inequality projection, penalty ratio, contraction, and update (Section 3.4)**:
   `activeDualIneqSet`, `projActive`, `penaltyNumSq`, `penaltyDenSq`, `penaltyRatio`,
   `residual_contraction_of_collinear`, and `penaltyUpdate`.
3. **Data scaling (Section 4.1)**: `MixedSdp.scaleWith` (`scaleDualEq`, `scaleDualIneq`),
   positive row/cost and uniform RHS scaling invariance, and Frobenius/$\ell_2$ scaling
   `MixedSdp.scaleSdp` (exact KKT invariance when `‖ā‖₂ = ‖b̄‖₂` or `mₐ = 0`/`m_b = 0`, plus
   `scaleSdp_ratio_shift_counterexample` when `‖ā‖₂ ≠ ‖b̄‖₂`).
4. **Column update orders (Section 4.2)**: `cyclicOrder`, `shuffledOrder`, `doubleSweepOrder`,
   and `columnSweepOrder` with membership, count, and length lemmas.
5. **Solver parameters (Section 4.7, `table:parameters`)**: `AugMixingParams`, `default`,
   `IsWellFormed`, and `isWellFormed_default`.
6. **Concrete witness**: `dualPenaltyScaling_fin2_witness` on a strictly Slater-feasible `Fin 2`
   mixed SDP.

## Main declarations

`dualEqUpdate`, `dualIneqUpdate`, `dualUpdate_fixed_iff_isKktTriple`, `activeDualIneqSet`,
`projActive`, `penaltyNumSq`, `penaltyDenSq`, `penaltyRatio`, `residual_contraction_of_collinear`,
`penaltyUpdate`, `MixedSdp.scaleWith`, `MixedSdp.scaleDualEq`, `MixedSdp.scaleDualIneq`,
`MixedSdp.scaleWith_isKktTriple_iff`, `MixedSdp.scaleSdp`, `MixedSdp.scaleSdp_isKktTriple_iff`,
`scaleSdp_ratio_shift_counterexample`, `cyclicOrder`, `shuffledOrder`, `doubleSweepOrder`,
`columnSweepOrder`, `AugMixingParams`, `AugMixingParams.default`, `AugMixingParams.IsWellFormed`,
`dualPenaltyScaling_fin2_witness`.

## Source correspondence

- Section 3.4 (`eq:dual_update`, `I`, `P_I`, `eq:penalty_ratio`, `eq:penalty_update`): Sections 1–2.
- Section 4.1 (`sec:scaling`): Section 3 and `scaleSdp_ratio_shift_counterexample`.
- Section 4.2 (`sec:order_of_updates`): Section 4; Section 4.7 (`sec:parameters`): Section 5.

## Formalization Notes

- In `arXiv:2507.20386` Section 4.1 (`sec:scaling`, `main.tex` lines 450–467), normalizing $\bar{a}$
  and $\bar{b}$ separately to unit $\ell_2$-norm need not preserve optimal solutions when both
  equality and inequality constraints are present and $\|\bar{a}\|_2 \ne \|\bar{b}\|_2$
  (`scaleSdp_ratio_shift_counterexample`; see `README.md#formalization-notes`).
-/

public section

open Matrix Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_20386

/-! ### 1. Dual variable updates -/

section DualUpdates

variable {n mₐ m_b k : ℕ}

/-- Augmented Lagrangian update of the equality dual multipliers
$y^a \leftarrow y^a + p \mu (a - \mathcal{A}(V^\top V))$. -/
@[expose] noncomputable def dualEqUpdate (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (p μ : ℝ) (V : Matrix (Fin k) (Fin n) ℝ) : EuclideanSpace ℝ (Fin mₐ) :=
  yₐ + (p * μ) • (WithLp.toLp 2 P.a - P.eqOp (bmFactor V))

lemma dualEqUpdate_def (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (p μ : ℝ) (V : Matrix (Fin k) (Fin n) ℝ) :
    dualEqUpdate P yₐ p μ V = yₐ + (p * μ) • (WithLp.toLp 2 P.a - P.eqOp (bmFactor V)) := rfl
@[simp, grind =] lemma dualEqUpdate_apply (P : MixedSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (p μ : ℝ) (V : Matrix (Fin k) (Fin n) ℝ) (i : Fin mₐ) :
    (dualEqUpdate P yₐ p μ V).ofLp i =
      yₐ.ofLp i + p * μ * (P.a i - (P.eqOp (bmFactor V)).ofLp i) := rfl

/-- Fixed-point characterization of `dualEqUpdate` whenever `p * μ ≠ 0`. -/
theorem dualEqUpdate_eq_self_iff_of_mul_ne_zero (P : MixedSdp n mₐ m_b)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) {p μ : ℝ} (hpm : p * μ ≠ 0)
    (V : Matrix (Fin k) (Fin n) ℝ) :
    dualEqUpdate P yₐ p μ V = yₐ ↔ P.eqOp (bmFactor V) = WithLp.toLp 2 P.a := by
  rw [dualEqUpdate_def, add_eq_left, smul_eq_zero, sub_eq_zero]; simp [hpm, eq_comm]

/-- Fixed-point characterization of `dualEqUpdate` for positive `p` and `μ`. -/
theorem dualEqUpdate_eq_self_iff (P : MixedSdp n mₐ m_b) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    {p μ : ℝ} (hp : 0 < p) (hμ : 0 < μ) (V : Matrix (Fin k) (Fin n) ℝ) :
    dualEqUpdate P yₐ p μ V = yₐ ↔ P.eqOp (bmFactor V) = WithLp.toLp 2 P.a :=
  dualEqUpdate_eq_self_iff_of_mul_ne_zero P yₐ (mul_pos hp hμ).ne' V

/-- Projected augmented Lagrangian update of the inequality dual multipliers
$y^b \leftarrow [y^b + p \mu (b - \mathcal{B}(V^\top V))]_+$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dualIneqUpdate (P : MixedSdp n mₐ m_b) (y_b : EuclideanSpace ℝ (Fin m_b))
    (p μ : ℝ) (V : Matrix (Fin k) (Fin n) ℝ) : EuclideanSpace ℝ (Fin m_b) :=
  WithLp.toLp 2 fun j ↦ max (y_b.ofLp j + p * μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0

lemma dualIneqUpdate_def (P : MixedSdp n mₐ m_b) (y_b : EuclideanSpace ℝ (Fin m_b))
    (p μ : ℝ) (V : Matrix (Fin k) (Fin n) ℝ) :
    dualIneqUpdate P y_b p μ V = WithLp.toLp 2 fun j ↦
      max (y_b.ofLp j + p * μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0 := rfl
@[simp, grind =] lemma dualIneqUpdate_apply (P : MixedSdp n mₐ m_b)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (p μ : ℝ) (V : Matrix (Fin k) (Fin n) ℝ) (j : Fin m_b) :
    (dualIneqUpdate P y_b p μ V).ofLp j =
      max (y_b.ofLp j + p * μ * (P.b j - (P.ineqOp (bmFactor V)).ofLp j)) 0 := rfl

/-- `dualIneqUpdate` coincides with metric projection onto `ProperCone.nonnegOrthant (Fin m_b)`. -/
theorem dualIneqUpdate_eq_nonnegOrthant_proj (P : MixedSdp n mₐ m_b)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (p μ : ℝ) (V : Matrix (Fin k) (Fin n) ℝ) :
    dualIneqUpdate P y_b p μ V =
      (ProperCone.nonnegOrthant (Fin m_b)).proj
        (y_b + (p * μ) • (WithLp.toLp 2 P.b - P.ineqOp (bmFactor V))) := by
  ext j; rw [dualIneqUpdate_apply, ProperCone.nonnegOrthant_proj_apply]; rfl

theorem dualIneqUpdate_nonneg (P : MixedSdp n mₐ m_b) (y_b : EuclideanSpace ℝ (Fin m_b))
    (p μ : ℝ) (V : Matrix (Fin k) (Fin n) ℝ) (j : Fin m_b) :
    0 ≤ (dualIneqUpdate P y_b p μ V).ofLp j := by rw [dualIneqUpdate_apply]; exact le_max_right _ _

theorem dualIneqUpdate_mem_nonnegOrthant (P : MixedSdp n mₐ m_b) (y_b : EuclideanSpace ℝ (Fin m_b))
    (p μ : ℝ) (V : Matrix (Fin k) (Fin n) ℝ) :
    dualIneqUpdate P y_b p μ V ∈ ProperCone.nonnegOrthant (Fin m_b) :=
  ProperCone.mem_nonnegOrthant_iff.mpr (dualIneqUpdate_nonneg P y_b p μ V)

private lemma max_add_mul_eq_self_iff {y r c : ℝ} (hc : 0 < c) :
    max (y + c * r) 0 = y ↔ 0 ≤ y ∧ r ≤ 0 ∧ y * (-r) = 0 := by
  constructor
  · intro h; have hy0 : 0 ≤ y := h ▸ le_max_right _ _
    have hle : y + c * r ≤ y := (le_max_left (y + c * r) 0).trans_eq h
    refine ⟨hy0, nonpos_of_mul_nonpos_right (by linarith) hc, ?_⟩
    rcases eq_or_lt_of_le hy0 with rfl | _
    · simp
    · have hnn : 0 ≤ y + c * r := by
        by_contra hlt; push Not at hlt; rw [max_eq_right hlt.le] at h; linarith
      simp [(mul_eq_zero.mp (by linarith [max_eq_left hnn] : c * r = 0)).resolve_left hc.ne']
  · rintro ⟨hy0, hr0, hcomp⟩; rcases eq_or_lt_of_le hy0 with rfl | hypos
    · rw [max_eq_right (by nlinarith : 0 + c * r ≤ 0)]
    · simp [neg_eq_zero.mp ((mul_eq_zero.mp hcomp).resolve_left hypos.ne'), max_eq_left hy0]

/-- Complete fixed-point characterization of `dualIneqUpdate` without prior sign assumption. -/
theorem dualIneqUpdate_eq_self_iff_nonneg (P : MixedSdp n mₐ m_b)
    (y_b : EuclideanSpace ℝ (Fin m_b)) {p μ : ℝ} (hp : 0 < p) (hμ : 0 < μ)
    (V : Matrix (Fin k) (Fin n) ℝ) :
    dualIneqUpdate P y_b p μ V = y_b ↔
      (∀ j, 0 ≤ y_b.ofLp j) ∧ (∀ j, P.b j ≤ (P.ineqOp (bmFactor V)).ofLp j) ∧
        (∀ j, y_b.ofLp j * ((P.ineqOp (bmFactor V)).ofLp j - P.b j) = 0) := by
  rw [WithLp.ext_iff, funext_iff, ← forall_and, ← forall_and]
  exact forall_congr' fun j ↦ by
    rw [dualIneqUpdate_apply, max_add_mul_eq_self_iff (mul_pos hp hμ), sub_nonpos, neg_sub]

/-- Fixed-point characterization of `dualIneqUpdate` under dual nonnegativity `0 ≤ y_b.ofLp j`. -/
theorem dualIneqUpdate_eq_self_iff (P : MixedSdp n mₐ m_b)
    (y_b : EuclideanSpace ℝ (Fin m_b)) {p μ : ℝ} (hp : 0 < p) (hμ : 0 < μ)
    (hy_b : ∀ j, 0 ≤ y_b.ofLp j) (V : Matrix (Fin k) (Fin n) ℝ) :
    dualIneqUpdate P y_b p μ V = y_b ↔
      (∀ j, P.b j ≤ (P.ineqOp (bmFactor V)).ofLp j) ∧
        (∀ j, y_b.ofLp j * ((P.ineqOp (bmFactor V)).ofLp j - P.b j) = 0) := by
  rw [dualIneqUpdate_eq_self_iff_nonneg P y_b hp hμ V]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hy_b, h⟩⟩

/-- Combined KKT equivalence for the dual updates given dual feasibility and matrix
complementary slackness $\langle V^\top V, Z \rangle = 0$. -/
theorem dualUpdate_fixed_iff_isKktTriple (P : MixedSdp n mₐ m_b)
    {yₐ : EuclideanSpace ℝ (Fin mₐ)} {y_b : EuclideanSpace ℝ (Fin m_b)}
    {p μ : ℝ} (hp : 0 < p) (hμ : 0 < μ) (V : Matrix (Fin k) (Fin n) ℝ)
    (hdual : P.IsDualFeasible yₐ y_b)
    (hmat : inner ℝ (bmFactor V) (P.dualSlack yₐ y_b) = 0) :
    (dualEqUpdate P yₐ p μ V = yₐ ∧ dualIneqUpdate P y_b p μ V = y_b) ↔
      P.IsKktTriple (bmFactor V) yₐ y_b := by
  rw [dualEqUpdate_eq_self_iff P yₐ hp hμ V, dualIneqUpdate_eq_self_iff P y_b hp hμ hdual.1 V,
    MixedSdp.isKktTriple_iff, MixedSdp.isPrimalFeasible_iff]
  exact ⟨fun ⟨heq, hineq, hcomp⟩ ↦ ⟨⟨bmFactor_mem_psdCone V, heq, hineq⟩, hdual, hmat, hcomp⟩,
    fun ⟨⟨_, heq, hineq⟩, _, _, hcomp⟩ ↦ ⟨heq, hineq, hcomp⟩⟩
end DualUpdates

/-! ### 2. Active inequality projection, penalty ratio, geometric contraction, and `μ` update -/

section PenaltyUpdateAndContraction

variable {n mₐ m_b k : ℕ}

/-- Active inequality index set
$\mathcal{I} = \{j \in [m_b] : b_j - \langle B_j, V_{\mathrm{new}}^\top V_{\mathrm{new}} \rangle
\ge 0 \text{ or } y_j^b > 0\}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def activeDualIneqSet (P : MixedSdp n mₐ m_b)
    (Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) : Finset (Fin m_b) :=
  Finset.univ.filter fun j ↦
    0 ≤ P.b j - (P.ineqOp (bmFactor Vnew)).ofLp j ∨ 0 < y_b.ofLp j

lemma activeDualIneqSet_def (P : MixedSdp n mₐ m_b) (Vnew : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) :
    activeDualIneqSet P Vnew y_b = Finset.univ.filter (fun j ↦
      0 ≤ P.b j - (P.ineqOp (bmFactor Vnew)).ofLp j ∨ 0 < y_b.ofLp j) := rfl
@[simp, grind =] lemma mem_activeDualIneqSet_iff (P : MixedSdp n mₐ m_b)
    (Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) (j : Fin m_b) :
    j ∈ activeDualIneqSet P Vnew y_b ↔
      0 ≤ P.b j - (P.ineqOp (bmFactor Vnew)).ofLp j ∨ 0 < y_b.ofLp j := by
  rw [activeDualIneqSet_def, Finset.mem_filter]; simp

/-- Coordinate restriction $P_{\mathcal{I}} \colon \mathbb{R}^{m_b} \to
\mathbb{R}^{\mathcal{I}}$. -/
@[expose] def projActive (I : Finset (Fin m_b)) (u : EuclideanSpace ℝ (Fin m_b)) :
    EuclideanSpace ℝ {j : Fin m_b // j ∈ I} := WithLp.toLp 2 fun j ↦ u.ofLp j.1

lemma projActive_def (I : Finset (Fin m_b)) (u : EuclideanSpace ℝ (Fin m_b)) :
    projActive I u = WithLp.toLp 2 fun j : {j : Fin m_b // j ∈ I} ↦ u.ofLp j.1 := rfl
@[simp, grind =] lemma projActive_apply (I : Finset (Fin m_b)) (u : EuclideanSpace ℝ (Fin m_b))
    (j : {j : Fin m_b // j ∈ I}) : (projActive I u).ofLp j = u.ofLp j.1 := rfl
@[simp] lemma projActive_zero (I : Finset (Fin m_b)) :
    projActive I (0 : EuclideanSpace ℝ (Fin m_b)) = 0 := by ext j; simp
lemma projActive_add (I : Finset (Fin m_b)) (u v : EuclideanSpace ℝ (Fin m_b)) :
    projActive I (u + v) = projActive I u + projActive I v := by ext j; simp
lemma projActive_neg (I : Finset (Fin m_b)) (u : EuclideanSpace ℝ (Fin m_b)) :
    projActive I (-u) = -projActive I u := by ext j; simp
lemma projActive_sub (I : Finset (Fin m_b)) (u v : EuclideanSpace ℝ (Fin m_b)) :
    projActive I (u - v) = projActive I u - projActive I v := by ext j; simp
lemma projActive_smul (I : Finset (Fin m_b)) (c : ℝ) (u : EuclideanSpace ℝ (Fin m_b)) :
    projActive I (c • u) = c • projActive I u := by ext j; simp

/-- Squared Euclidean norm of `projActive I u` equals $\sum_{j \in I} u_j^2$. -/
theorem norm_sq_projActive (I : Finset (Fin m_b)) (u : EuclideanSpace ℝ (Fin m_b)) :
    ‖projActive I u‖ ^ 2 = ∑ j ∈ I, (u.ofLp j) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp only [projActive_apply, Real.norm_eq_abs, sq_abs]
  exact (Finset.sum_subtype I (fun _ ↦ Iff.rfl) (fun j ↦ (u.ofLp j) ^ 2)).symm

/-- The projection `projActive I` does not increase Euclidean norm. -/
theorem norm_projActive_le (I : Finset (Fin m_b)) (u : EuclideanSpace ℝ (Fin m_b)) :
    ‖projActive I u‖ ≤ ‖u‖ := by
  have hsq : ‖projActive I u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_projActive, PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun j _ _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (projActive I u), norm_nonneg u]

/-- Squared numerator of the penalty ratio:
$\|a - \mathcal{A}(X_{\mathrm{new}})\|_2^2 +
\|P_{\mathcal{I}}(b - \mathcal{B}(X_{\mathrm{new}}))\|_2^2$. -/
@[expose, nolint defsWithUnderscore] noncomputable def penaltyNumSq (P : MixedSdp n mₐ m_b)
    (Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) : ℝ :=
  ‖WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew)‖ ^ 2 +
    ‖projActive (activeDualIneqSet P Vnew y_b)
      (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew))‖ ^ 2

lemma penaltyNumSq_def (P : MixedSdp n mₐ m_b) (Vnew : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) :
    penaltyNumSq P Vnew y_b = ‖WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew)‖ ^ 2 +
      ‖projActive (activeDualIneqSet P Vnew y_b)
        (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew))‖ ^ 2 := rfl
@[simp, grind =] lemma penaltyNumSq_apply (P : MixedSdp n mₐ m_b)
    (Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    penaltyNumSq P Vnew y_b = ‖WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew)‖ ^ 2 +
      ‖projActive (activeDualIneqSet P Vnew y_b)
        (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew))‖ ^ 2 := rfl

/-- Squared unscaled step norm in the denominator of the penalty ratio. -/
@[expose, nolint defsWithUnderscore] noncomputable def penaltyDenSq (P : MixedSdp n mₐ m_b)
    (Vold Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) : ℝ :=
  ‖P.eqOp (bmFactor Vnew - bmFactor Vold)‖ ^ 2 +
    ‖projActive (activeDualIneqSet P Vnew y_b)
      (P.ineqOp (bmFactor Vnew - bmFactor Vold))‖ ^ 2

lemma penaltyDenSq_def (P : MixedSdp n mₐ m_b) (Vold Vnew : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) :
    penaltyDenSq P Vold Vnew y_b = ‖P.eqOp (bmFactor Vnew - bmFactor Vold)‖ ^ 2 +
      ‖projActive (activeDualIneqSet P Vnew y_b)
        (P.ineqOp (bmFactor Vnew - bmFactor Vold))‖ ^ 2 := rfl
@[simp, grind =] lemma penaltyDenSq_apply (P : MixedSdp n mₐ m_b)
    (Vold Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    penaltyDenSq P Vold Vnew y_b = ‖P.eqOp (bmFactor Vnew - bmFactor Vold)‖ ^ 2 +
      ‖projActive (activeDualIneqSet P Vnew y_b)
        (P.ineqOp (bmFactor Vnew - bmFactor Vold))‖ ^ 2 := rfl

/-- Dynamic penalty ratio comparing active primal residual norm to $\mu$ times active step norm. -/
@[expose, nolint defsWithUnderscore] noncomputable def penaltyRatio (P : MixedSdp n mₐ m_b)
    (Vold Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) : ℝ :=
  Real.sqrt (penaltyNumSq P Vnew y_b) / (μ * Real.sqrt (penaltyDenSq P Vold Vnew y_b))

lemma penaltyRatio_def (P : MixedSdp n mₐ m_b) (Vold Vnew : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    penaltyRatio P Vold Vnew y_b μ =
      Real.sqrt (penaltyNumSq P Vnew y_b) / (μ * Real.sqrt (penaltyDenSq P Vold Vnew y_b)) := rfl
@[simp, grind =] lemma penaltyRatio_apply (P : MixedSdp n mₐ m_b)
    (Vold Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    penaltyRatio P Vold Vnew y_b μ =
      Real.sqrt (penaltyNumSq P Vnew y_b) / (μ * Real.sqrt (penaltyDenSq P Vold Vnew y_b)) := rfl

private lemma norm_sq_prodLp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : E) (y : F) :
    ‖WithLp.toLp 2 (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  simp only [real_inner_self_eq_norm_sq]

theorem penaltyNumSq_nonneg (P : MixedSdp n mₐ m_b) (Vnew : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) : 0 ≤ penaltyNumSq P Vnew y_b := by
  rw [penaltyNumSq_apply]; positivity
theorem penaltyDenSq_nonneg (P : MixedSdp n mₐ m_b) (Vold Vnew : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) : 0 ≤ penaltyDenSq P Vold Vnew y_b := by
  rw [penaltyDenSq_apply]; positivity
theorem penaltyRatio_nonneg (P : MixedSdp n mₐ m_b) (Vold Vnew : Matrix (Fin k) (Fin n) ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 ≤ penaltyRatio P Vold Vnew y_b μ := by
  rw [penaltyRatio_apply]
  exact div_nonneg (Real.sqrt_nonneg _) (mul_nonneg hμ (Real.sqrt_nonneg _))

theorem penaltyNumSq_eq_norm_sq_prodLp (P : MixedSdp n mₐ m_b)
    (Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    penaltyNumSq P Vnew y_b =
      ‖WithLp.toLp 2 (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew),
        projActive (activeDualIneqSet P Vnew y_b)
          (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew)))‖ ^ 2 := by
  rw [penaltyNumSq_apply, norm_sq_prodLp]
theorem penaltyDenSq_eq_norm_sq_prodLp (P : MixedSdp n mₐ m_b)
    (Vold Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    penaltyDenSq P Vold Vnew y_b =
      ‖WithLp.toLp 2 (P.eqOp (bmFactor Vnew - bmFactor Vold),
        projActive (activeDualIneqSet P Vnew y_b)
          (P.ineqOp (bmFactor Vnew - bmFactor Vold)))‖ ^ 2 := by
  rw [penaltyDenSq_apply, norm_sq_prodLp]
theorem penaltyRatio_eq_div_prodLp_norm (P : MixedSdp n mₐ m_b)
    (Vold Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) (μ : ℝ) :
    penaltyRatio P Vold Vnew y_b μ =
      ‖WithLp.toLp 2 (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew),
        projActive (activeDualIneqSet P Vnew y_b)
          (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew)))‖ /
      (μ * ‖WithLp.toLp 2 (P.eqOp (bmFactor Vnew - bmFactor Vold),
        projActive (activeDualIneqSet P Vnew y_b)
          (P.ineqOp (bmFactor Vnew - bmFactor Vold)))‖) := by
  rw [penaltyRatio_apply, penaltyNumSq_eq_norm_sq_prodLp, penaltyDenSq_eq_norm_sq_prodLp,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Vanishing of `penaltyNumSq` characterizes equality satisfaction and active-set tightness. -/
theorem penaltyNumSq_eq_zero_iff (P : MixedSdp n mₐ m_b)
    (Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    penaltyNumSq P Vnew y_b = 0 ↔ P.eqOp (bmFactor Vnew) = WithLp.toLp 2 P.a ∧
      ∀ j ∈ activeDualIneqSet P Vnew y_b, (P.ineqOp (bmFactor Vnew)).ofLp j = P.b j := by
  rw [penaltyNumSq_apply, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm (b := WithLp.toLp 2 P.a)]
  refine and_congr_right fun _ ↦ ?_; rw [WithLp.ext_iff, funext_iff]
  exact ⟨fun h j hj ↦ by
      have hj' := h ⟨j, hj⟩
      simp only [projActive_apply, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_zero,
        Pi.zero_apply, sub_eq_zero] at hj'; exact hj'.symm,
    fun h ⟨j, hj⟩ ↦ by
      simp only [projActive_apply, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_zero,
        Pi.zero_apply, sub_eq_zero]; exact (h j hj).symm⟩

/-- For dual nonnegative `y_b`, `penaltyNumSq = 0` iff `Vnew` is BM feasible and complementary. -/
theorem penaltyNumSq_eq_zero_iff_bmFeas_and_compl (P : MixedSdp n mₐ m_b)
    (Vnew : Matrix (Fin k) (Fin n) ℝ) {y_b : EuclideanSpace ℝ (Fin m_b)}
    (hy_b : ∀ j, 0 ≤ y_b.ofLp j) :
    penaltyNumSq P Vnew y_b = 0 ↔ P.IsBmPrimalFeasible Vnew ∧
      ∀ j, y_b.ofLp j * ((P.ineqOp (bmFactor Vnew)).ofLp j - P.b j) = 0 := by
  rw [penaltyNumSq_eq_zero_iff, MixedSdp.isBmPrimalFeasible_iff]
  constructor
  · rintro ⟨heq, hact⟩; refine ⟨⟨heq, fun j ↦ ?_⟩, fun j ↦ ?_⟩
    · by_cases hm : j ∈ activeDualIneqSet P Vnew y_b
      · exact (hact j hm).ge
      · rw [mem_activeDualIneqSet_iff] at hm; push Not at hm; linarith [hm.1]
    · by_cases hp : 0 < y_b.ofLp j
      · rw [hact j ((mem_activeDualIneqSet_iff P Vnew y_b j).mpr (Or.inr hp)), sub_self, mul_zero]
      · rw [le_antisymm (not_lt.mp hp) (hy_b j), zero_mul]
  · rintro ⟨⟨heq, hineq⟩, hcomp⟩; refine ⟨heq, fun j hj ↦ ?_⟩
    rcases (mem_activeDualIneqSet_iff P Vnew y_b j).mp hj with hge | hypos
    · exact le_antisymm (by linarith) (hineq j)
    · exact eq_of_sub_eq_zero ((mul_eq_zero.mp (hcomp j)).resolve_left hypos.ne')

/-- Algebraic step-residual identity for collinear feasibility steps. -/
theorem residual_old_eq_one_add_smul_new_of_collinear (P : MixedSdp n mₐ m_b)
    (Vold Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) (α : ℝ)
    (heq : P.eqOp (bmFactor Vnew - bmFactor Vold) =
      α • (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew)))
    (hineq : projActive (activeDualIneqSet P Vnew y_b)
        (P.ineqOp (bmFactor Vnew - bmFactor Vold)) =
      α • projActive (activeDualIneqSet P Vnew y_b)
        (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew))) :
    WithLp.toLp 2 P.a - P.eqOp (bmFactor Vold) =
      (1 + α) • (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew)) ∧
    projActive (activeDualIneqSet P Vnew y_b) (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vold)) =
      (1 + α) • projActive (activeDualIneqSet P Vnew y_b)
        (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew)) := by
  refine ⟨?_, ?_⟩
  · rw [add_smul, one_smul, ← heq, MixedSdp.eqOp_sub]; abel
  · rw [add_smul, one_smul, ← hineq, MixedSdp.ineqOp_sub, ← projActive_add]; congr 1; abel

/-- For collinear steps with factor `α`, `penaltyDenSq` equals `α ^ 2 * penaltyNumSq`. -/
theorem penaltyDenSq_eq_sq_mul_penaltyNumSq_of_collinear (P : MixedSdp n mₐ m_b)
    (Vold Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) (α : ℝ)
    (heq : P.eqOp (bmFactor Vnew - bmFactor Vold) =
      α • (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew)))
    (hineq : projActive (activeDualIneqSet P Vnew y_b)
        (P.ineqOp (bmFactor Vnew - bmFactor Vold)) =
      α • projActive (activeDualIneqSet P Vnew y_b)
        (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew))) :
    penaltyDenSq P Vold Vnew y_b = α ^ 2 * penaltyNumSq P Vnew y_b := by
  rw [penaltyDenSq_apply, penaltyNumSq_apply, heq, hineq, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]; ring

/-- Exact `penaltyRatio` value `(μ * α)⁻¹` for a nonzero collinear feasibility step with `0 < α`. -/
theorem penaltyRatio_eq_inv_of_collinear (P : MixedSdp n mₐ m_b)
    (Vold Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ α : ℝ}
    (hα : 0 < α) (hnum : penaltyNumSq P Vnew y_b ≠ 0)
    (heq : P.eqOp (bmFactor Vnew - bmFactor Vold) =
      α • (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew)))
    (hineq : projActive (activeDualIneqSet P Vnew y_b)
        (P.ineqOp (bmFactor Vnew - bmFactor Vold)) =
      α • projActive (activeDualIneqSet P Vnew y_b)
        (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew))) :
    penaltyDenSq P Vold Vnew y_b ≠ 0 ∧ penaltyRatio P Vold Vnew y_b μ = (μ * α)⁻¹ := by
  have hden := penaltyDenSq_eq_sq_mul_penaltyNumSq_of_collinear P Vold Vnew y_b α heq hineq
  have hden_ne : penaltyDenSq P Vold Vnew y_b ≠ 0 := by
    rw [hden]; exact mul_ne_zero (pow_ne_zero 2 hα.ne') hnum
  have hsp : 0 < Real.sqrt (penaltyNumSq P Vnew y_b) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (penaltyNumSq_nonneg P Vnew y_b) hnum.symm)
  refine ⟨hden_ne, ?_⟩
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  · rw [penaltyRatio_apply, hden, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
    field_simp [hμ0, hα.ne', hsp.ne']

/-- General geometric contraction theorem for collinear feasibility steps with positive ratio
`penaltyRatio = r`: the active primal residual contracts by `1 - (μ * r + 1)⁻¹ ∈ (0, 1)`. -/
theorem residual_contraction_of_collinear_ratio (P : MixedSdp n mₐ m_b)
    (Vold Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ α r : ℝ}
    (hμ : 0 < μ) (hα : 0 ≤ α) (hr : 0 < r)
    (heq : P.eqOp (bmFactor Vnew - bmFactor Vold) =
      α • (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew)))
    (hineq : projActive (activeDualIneqSet P Vnew y_b)
        (P.ineqOp (bmFactor Vnew - bmFactor Vold)) =
      α • projActive (activeDualIneqSet P Vnew y_b)
        (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew)))
    (hratio : penaltyRatio P Vold Vnew y_b μ = r) :
    let I := activeDualIneqSet P Vnew y_b
    let rOld := WithLp.toLp 2 (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vold),
      projActive I (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vold)))
    let rNew := WithLp.toLp 2 (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew),
      projActive I (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew)))
    α = (μ * r)⁻¹ ∧ 0 < penaltyNumSq P Vnew y_b ∧ 0 < penaltyDenSq P Vold Vnew y_b ∧
      rNew = (1 - (μ * r + 1)⁻¹) • rOld ∧ ‖rNew‖ = (1 - (μ * r + 1)⁻¹) * ‖rOld‖ ∧
      1 - (μ * r + 1)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp only; set I := activeDualIneqSet P Vnew y_b
  set rOld := WithLp.toLp 2 (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vold),
    projActive I (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vold)))
  set rNew := WithLp.toLp 2 (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew),
    projActive I (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew)))
  have hden_ne : penaltyDenSq P Vold Vnew y_b ≠ 0 := fun h0 ↦ by
    rw [penaltyRatio_apply, h0, Real.sqrt_zero, mul_zero, div_zero] at hratio; linarith
  have hnum_ne : penaltyNumSq P Vnew y_b ≠ 0 := fun h0 ↦ by
    rw [penaltyRatio_apply, h0, Real.sqrt_zero, zero_div] at hratio; linarith
  have hden_eq := penaltyDenSq_eq_sq_mul_penaltyNumSq_of_collinear P Vold Vnew y_b α heq hineq
  have hα_pos : 0 < α := lt_of_le_of_ne hα fun h0 ↦ by
    rw [← h0, zero_pow (by decide : 2 ≠ 0), zero_mul] at hden_eq; exact hden_ne hden_eq
  have hinv := (penaltyRatio_eq_inv_of_collinear (μ := μ) P Vold Vnew y_b hα_pos hnum_ne
    heq hineq).2.symm.trans hratio
  have hα_eq : α = (μ * r)⁻¹ := by
    have hm : μ * α = r⁻¹ := by rw [← hinv, inv_inv]
    calc α = μ⁻¹ * (μ * α) := by rw [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
      _ = (μ * r)⁻¹ := by rw [hm, _root_.mul_inv_rev, mul_comm]
  have ⟨hres_eq, hres_ineq⟩ :=
    residual_old_eq_one_add_smul_new_of_collinear P Vold Vnew y_b α heq hineq
  have hvec_old : rOld = (1 + α) • rNew := (WithLp.equiv 2 _).injective (Prod.ext hres_eq hres_ineq)
  have hμr1 : 0 < μ * r + 1 := by positivity
  have hfactor : (1 + α) * (1 - (μ * r + 1)⁻¹) = 1 := by
    rw [hα_eq]; field_simp [(mul_pos hμ hr).ne', hμr1.ne']; ring
  have hfactor_pos : 0 < 1 - (μ * r + 1)⁻¹ := by
    rw [sub_pos, inv_lt_one_iff₀]; right; linarith [mul_pos hμ hr]
  have hvec_new : rNew = (1 - (μ * r + 1)⁻¹) • rOld := by
    rw [hvec_old, smul_smul, mul_comm (1 - _), hfactor, one_smul]
  refine ⟨hα_eq, lt_of_le_of_ne (penaltyNumSq_nonneg P Vnew y_b) hnum_ne.symm,
    lt_of_le_of_ne (penaltyDenSq_nonneg P Vold Vnew y_b) hden_ne.symm, hvec_new, ?_,
    hfactor_pos, sub_lt_self _ (inv_pos.mpr hμr1)⟩
  rw [hvec_new, norm_smul, Real.norm_of_nonneg hfactor_pos.le]

/-- **Geometric contraction at unit ratio**: when iterates move directly towards feasibility
and `penaltyRatio = 1`, each sweep contracts the active primal residual norm by
$1 - (\mu + 1)^{-1} \in (0, 1)$. -/
theorem residual_contraction_of_collinear (P : MixedSdp n mₐ m_b)
    (Vold Vnew : Matrix (Fin k) (Fin n) ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) {μ α : ℝ}
    (hμ : 0 < μ) (hα : 0 ≤ α)
    (heq : P.eqOp (bmFactor Vnew - bmFactor Vold) =
      α • (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew)))
    (hineq : projActive (activeDualIneqSet P Vnew y_b)
        (P.ineqOp (bmFactor Vnew - bmFactor Vold)) =
      α • projActive (activeDualIneqSet P Vnew y_b)
        (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew)))
    (hratio : penaltyRatio P Vold Vnew y_b μ = 1) :
    let I := activeDualIneqSet P Vnew y_b
    let rOld := WithLp.toLp 2 (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vold),
      projActive I (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vold)))
    let rNew := WithLp.toLp 2 (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew),
      projActive I (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew)))
    α = μ⁻¹ ∧ rNew = (1 - (μ + 1)⁻¹) • rOld ∧ ‖rNew‖ = (1 - (μ + 1)⁻¹) * ‖rOld‖ ∧
      1 - (μ + 1)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm :=
    residual_contraction_of_collinear_ratio P Vold Vnew y_b hμ hα zero_lt_one heq hineq hratio
  have h1 := hm.1; have h4 := hm.2.2.2.1; have h5 := hm.2.2.2.2.1; have h6 := hm.2.2.2.2.2
  rw [mul_one] at h1 h4 h5 h6; exact ⟨h1, h4, h5, h6⟩

theorem residual_contraction_bounds_of_collinear_mem_Icc {μ r ratMin ratMax : ℝ}
    (hμ : 0 < μ) (hmin : 0 < ratMin) (hlo : ratMin ≤ r) (hhi : r ≤ ratMax) :
    1 - (μ * r + 1)⁻¹ ∈ Set.Icc (1 - (μ * ratMin + 1)⁻¹) (1 - (μ * ratMax + 1)⁻¹) := by
  have h1 := inv_anti₀ (by positivity : 0 < μ * ratMin + 1) (by nlinarith : _ ≤ μ * r + 1)
  have h2 := inv_anti₀ (by nlinarith : 0 < μ * r + 1) (by nlinarith : _ ≤ μ * ratMax + 1)
  exact ⟨by linarith, by linarith⟩

/-- Dynamic multiplicative update rule for the penalty parameter $\mu$ based on `ratio`. -/
@[expose] noncomputable def penaltyUpdate (μ ratio ratMin ratMax tau : ℝ) : ℝ :=
  if ratMax < ratio then tau * μ else if ratio < ratMin then μ / tau else μ
lemma penaltyUpdate_def (μ ratio ratMin ratMax tau : ℝ) :
    penaltyUpdate μ ratio ratMin ratMax tau =
      if ratMax < ratio then tau * μ else if ratio < ratMin then μ / tau else μ := rfl
@[simp, grind =] lemma penaltyUpdate_apply (μ ratio ratMin ratMax tau : ℝ) :
    penaltyUpdate μ ratio ratMin ratMax tau =
      if ratMax < ratio then tau * μ else if ratio < ratMin then μ / tau else μ := rfl
lemma penaltyUpdate_of_gt {μ ratio ratMin ratMax tau : ℝ} (h : ratMax < ratio) :
    penaltyUpdate μ ratio ratMin ratMax tau = tau * μ := by
  rw [penaltyUpdate_apply, ite_eq_left_iff]; exact fun hnot ↦ False.elim (hnot h)
lemma penaltyUpdate_of_lt {μ ratio ratMin ratMax tau : ℝ}
    (hle : ratMin ≤ ratMax) (h : ratio < ratMin) :
    penaltyUpdate μ ratio ratMin ratMax tau = μ / tau := by
  rw [penaltyUpdate_apply]; split_ifs with hgt <;> [linarith; rfl]
lemma penaltyUpdate_of_mem_Icc {μ ratio ratMin ratMax tau : ℝ}
    (hlo : ratMin ≤ ratio) (hhi : ratio ≤ ratMax) :
    penaltyUpdate μ ratio ratMin ratMax tau = μ := by
  rw [penaltyUpdate_apply]; split_ifs <;> linarith
theorem penaltyUpdate_pos {μ ratio ratMin ratMax tau : ℝ} (hμ : 0 < μ) (htau : 0 < tau) :
    0 < penaltyUpdate μ ratio ratMin ratMax tau := by
  rw [penaltyUpdate_apply]; split_ifs <;> positivity
theorem penaltyUpdate_bounds {μ ratio ratMin ratMax tau : ℝ} (hμ : 0 ≤ μ) (htau : 1 ≤ tau) :
    μ / tau ≤ penaltyUpdate μ ratio ratMin ratMax tau ∧
      penaltyUpdate μ ratio ratMin ratMax tau ≤ tau * μ := by
  have hle_mul : μ ≤ tau * μ := by nlinarith
  have hdiv_le : μ / tau ≤ μ := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  rw [penaltyUpdate_apply]; split_ifs
  · exact ⟨hdiv_le.trans hle_mul, le_rfl⟩
  · exact ⟨le_rfl, hdiv_le.trans hle_mul⟩
  · exact ⟨hdiv_le, hle_mul⟩
theorem penaltyUpdate_gt_of_gt {μ ratio ratMin ratMax tau : ℝ}
    (hμ : 0 < μ) (htau : 1 < tau) (h : ratMax < ratio) :
    μ < penaltyUpdate μ ratio ratMin ratMax tau := by rw [penaltyUpdate_of_gt h]; nlinarith
theorem penaltyUpdate_lt_of_lt {μ ratio ratMin ratMax tau : ℝ}
    (hμ : 0 < μ) (htau : 1 < tau) (hle : ratMin ≤ ratMax) (h : ratio < ratMin) :
    penaltyUpdate μ ratio ratMin ratMax tau < μ := by
  rw [penaltyUpdate_of_lt hle h, div_lt_iff₀ (by linarith)]; nlinarith
end PenaltyUpdateAndContraction

/-! ### 3. Problem data scaling and KKT invariance -/

namespace MixedSdp

section Scaling

variable {n mₐ m_b : ℕ}

/-- Scale a `MixedSdp n mₐ m_b` by constraint factors `αA`, `αB`, cost factor `αC`, and
right-hand side factors `αa`, `αb`. -/
@[expose] noncomputable def scaleWith (P : MixedSdp n mₐ m_b) (αA : Fin mₐ → ℝ) (αB : Fin m_b → ℝ)
    (αC αa αb : ℝ) : MixedSdp n mₐ m_b where
  C := αC⁻¹ • P.C
  A i := (αA i)⁻¹ • P.A i
  B j := (αB j)⁻¹ • P.B j
  a i := αa⁻¹ * ((αA i)⁻¹ * P.a i)
  b j := αb⁻¹ * ((αB j)⁻¹ * P.b j)

lemma scaleWith_def (P : MixedSdp n mₐ m_b) (αA : Fin mₐ → ℝ) (αB : Fin m_b → ℝ)
    (αC αa αb : ℝ) :
    P.scaleWith αA αB αC αa αb =
      { C := αC⁻¹ • P.C, A := fun i ↦ (αA i)⁻¹ • P.A i, B := fun j ↦ (αB j)⁻¹ • P.B j,
        a := fun i ↦ αa⁻¹ * ((αA i)⁻¹ * P.a i), b := fun j ↦ αb⁻¹ * ((αB j)⁻¹ * P.b j) } := rfl
@[simp, grind =] lemma scaleWith_C (P : MixedSdp n mₐ m_b) (αA : Fin mₐ → ℝ) (αB : Fin m_b → ℝ)
    (αC αa αb : ℝ) : (P.scaleWith αA αB αC αa αb).C = αC⁻¹ • P.C := rfl
@[simp, grind =] lemma scaleWith_A (P : MixedSdp n mₐ m_b) (αA : Fin mₐ → ℝ) (αB : Fin m_b → ℝ)
    (αC αa αb : ℝ) (i : Fin mₐ) : (P.scaleWith αA αB αC αa αb).A i = (αA i)⁻¹ • P.A i := rfl
@[simp, grind =] lemma scaleWith_B (P : MixedSdp n mₐ m_b) (αA : Fin mₐ → ℝ) (αB : Fin m_b → ℝ)
    (αC αa αb : ℝ) (j : Fin m_b) : (P.scaleWith αA αB αC αa αb).B j = (αB j)⁻¹ • P.B j := rfl
@[simp, grind =] lemma scaleWith_a (P : MixedSdp n mₐ m_b) (αA : Fin mₐ → ℝ) (αB : Fin m_b → ℝ)
    (αC αa αb : ℝ) (i : Fin mₐ) :
    (P.scaleWith αA αB αC αa αb).a i = αa⁻¹ * ((αA i)⁻¹ * P.a i) := rfl
@[simp, grind =] lemma scaleWith_b (P : MixedSdp n mₐ m_b) (αA : Fin mₐ → ℝ) (αB : Fin m_b → ℝ)
    (αC αa αb : ℝ) (j : Fin m_b) :
    (P.scaleWith αA αB αC αa αb).b j = αb⁻¹ * ((αB j)⁻¹ * P.b j) := rfl

/-- Rescaling of equality dual multipliers `(yₐ)_i ↦ (αA i / γ) * (yₐ)_i`. -/
@[expose] noncomputable def scaleDualEq (αA : Fin mₐ → ℝ) (γ : ℝ) (yₐ : EuclideanSpace ℝ (Fin mₐ)) :
    EuclideanSpace ℝ (Fin mₐ) := WithLp.toLp 2 fun i ↦ (αA i / γ) * yₐ.ofLp i
lemma scaleDualEq_def (αA : Fin mₐ → ℝ) (γ : ℝ) (yₐ : EuclideanSpace ℝ (Fin mₐ)) :
    scaleDualEq αA γ yₐ = WithLp.toLp 2 fun i ↦ (αA i / γ) * yₐ.ofLp i := rfl
@[simp, grind =] lemma scaleDualEq_apply (αA : Fin mₐ → ℝ) (γ : ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (i : Fin mₐ) :
    (scaleDualEq αA γ yₐ).ofLp i = (αA i / γ) * yₐ.ofLp i := rfl

/-- Rescaling of inequality dual multipliers `(y_b)_j ↦ (αB j / γ) * (y_b)_j`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def scaleDualIneq (αB : Fin m_b → ℝ) (γ : ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    EuclideanSpace ℝ (Fin m_b) := WithLp.toLp 2 fun j ↦ (αB j / γ) * y_b.ofLp j
lemma scaleDualIneq_def (αB : Fin m_b → ℝ) (γ : ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    scaleDualIneq αB γ y_b = WithLp.toLp 2 fun j ↦ (αB j / γ) * y_b.ofLp j := rfl
@[simp, grind =] lemma scaleDualIneq_apply (αB : Fin m_b → ℝ) (γ : ℝ)
    (y_b : EuclideanSpace ℝ (Fin m_b)) (j : Fin m_b) :
    (scaleDualIneq αB γ y_b).ofLp j = (αB j / γ) * y_b.ofLp j := rfl

theorem scaleWith_eqOp_apply (P : MixedSdp n mₐ m_b) (αA : Fin mₐ → ℝ) (αB : Fin m_b → ℝ)
    (γ δ : ℝ) (X : Matrix.SymmFrobenius (Fin n)) (i : Fin mₐ) :
    ((P.scaleWith αA αB γ δ δ).eqOp (δ⁻¹ • X)).ofLp i =
      δ⁻¹ * ((αA i)⁻¹ * (P.eqOp X).ofLp i) := by
  rw [eqOp_apply, scaleWith_A, eqOp_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]; ring
theorem scaleWith_ineqOp_apply (P : MixedSdp n mₐ m_b) (αA : Fin mₐ → ℝ) (αB : Fin m_b → ℝ)
    (γ δ : ℝ) (X : Matrix.SymmFrobenius (Fin n)) (j : Fin m_b) :
    ((P.scaleWith αA αB γ δ δ).ineqOp (δ⁻¹ • X)).ofLp j =
      δ⁻¹ * ((αB j)⁻¹ * (P.ineqOp X).ofLp j) := by
  rw [ineqOp_apply, scaleWith_B, ineqOp_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]; ring
theorem scaleWith_eqAdjoint (P : MixedSdp n mₐ m_b) {αA : Fin mₐ → ℝ} (hA : ∀ i, αA i ≠ 0)
    (αB : Fin m_b → ℝ) (γ αa αb : ℝ) (yₐ : EuclideanSpace ℝ (Fin mₐ)) :
    (P.scaleWith αA αB γ αa αb).eqAdjoint (scaleDualEq αA γ yₐ) = γ⁻¹ • P.eqAdjoint yₐ := by
  rw [eqAdjoint_def, eqAdjoint_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [scaleWith_A, scaleDualEq_apply, smul_smul, smul_smul]; congr 1; field_simp [hA i]
theorem scaleWith_ineqAdjoint (P : MixedSdp n mₐ m_b) (αA : Fin mₐ → ℝ) {αB : Fin m_b → ℝ}
    (hB : ∀ j, αB j ≠ 0) (γ αa αb : ℝ) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    (P.scaleWith αA αB γ αa αb).ineqAdjoint (scaleDualIneq αB γ y_b) =
      γ⁻¹ • P.ineqAdjoint y_b := by
  rw [ineqAdjoint_def, ineqAdjoint_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [scaleWith_B, scaleDualIneq_apply, smul_smul, smul_smul]; congr 1; field_simp [hB j]
theorem scaleWith_dualSlack (P : MixedSdp n mₐ m_b) {αA : Fin mₐ → ℝ} (hA : ∀ i, αA i ≠ 0)
    {αB : Fin m_b → ℝ} (hB : ∀ j, αB j ≠ 0) (γ αa αb : ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    (P.scaleWith αA αB γ αa αb).dualSlack (scaleDualEq αA γ yₐ) (scaleDualIneq αB γ y_b) =
      γ⁻¹ • P.dualSlack yₐ y_b := by
  rw [dualSlack_apply, dualSlack_apply, scaleWith_C, P.scaleWith_eqAdjoint hA αB γ αa αb yₐ,
    P.scaleWith_ineqAdjoint αA hB γ αa αb y_b, smul_sub, smul_sub]
theorem scaleWith_primalObj (P : MixedSdp n mₐ m_b) (αA : Fin mₐ → ℝ) (αB : Fin m_b → ℝ)
    (γ δ αa αb : ℝ) (X : Matrix.SymmFrobenius (Fin n)) :
    (P.scaleWith αA αB γ αa αb).primalObj (δ⁻¹ • X) = (γ * δ)⁻¹ * P.primalObj X := by
  rw [primalObj_apply, scaleWith_C, primalObj_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, _root_.mul_inv_rev, mul_comm δ⁻¹ γ⁻¹, mul_assoc]
theorem scaleWith_dualObj (P : MixedSdp n mₐ m_b) {αA : Fin mₐ → ℝ} (hA : ∀ i, αA i ≠ 0)
    {αB : Fin m_b → ℝ} (hB : ∀ j, αB j ≠ 0) (γ δ : ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    (P.scaleWith αA αB γ δ δ).dualObj (scaleDualEq αA γ yₐ) (scaleDualIneq αB γ y_b) =
      (γ * δ)⁻¹ * P.dualObj yₐ y_b := by
  rw [dualObj_apply, dualObj_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    PiLp.inner_apply, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, scaleWith_a, scaleDualEq_apply]
      field_simp [hA i]
  · exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, scaleWith_b, scaleDualIneq_apply]
      field_simp [hB j]

private lemma smul_mem_psdCone_iff {n : ℕ} {c : ℝ} (hc : 0 < c)
    {X : Matrix.SymmFrobenius (Fin n)} :
    c • X ∈ ProperCone.psdCone (Fin n) ↔ X ∈ ProperCone.psdCone (Fin n) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (ProperCone.psdCone (Fin n)).smul_mem h hc.le⟩
  have hinv := (ProperCone.psdCone (Fin n)).smul_mem h (inv_pos.mpr hc).le
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hinv

/-- Positive scaling preserves primal feasibility with `X ↦ δ⁻¹ • X`. -/
theorem scaleWith_isPrimalFeasible_iff (P : MixedSdp n mₐ m_b)
    {αA : Fin mₐ → ℝ} (hA : ∀ i, 0 < αA i) {αB : Fin m_b → ℝ} (hB : ∀ j, 0 < αB j)
    (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (X : Matrix.SymmFrobenius (Fin n)) :
    (P.scaleWith αA αB γ δ δ).IsPrimalFeasible (δ⁻¹ • X) ↔ P.IsPrimalFeasible X := by
  rw [isPrimalFeasible_iff, isPrimalFeasible_iff, smul_mem_psdCone_iff (inv_pos.mpr hδ)]
  simp only [WithLp.ext_iff, funext_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall_congr' fun i ↦ ?_
    rw [P.scaleWith_eqOp_apply αA αB γ δ X i, WithLp.ofLp_toLp, WithLp.ofLp_toLp, scaleWith_a,
      mul_left_cancel_iff_of_pos (inv_pos.mpr hδ), mul_left_cancel_iff_of_pos (inv_pos.mpr (hA i))]
  · refine forall_congr' fun j ↦ ?_
    rw [P.scaleWith_ineqOp_apply αA αB γ δ X j, scaleWith_b,
      mul_le_mul_iff_right₀ (inv_pos.mpr hδ), mul_le_mul_iff_right₀ (inv_pos.mpr (hB j))]

/-- Positive scaling preserves Burer–Monteiro feasibility with `V ↦ (Real.sqrt δ)⁻¹ • V`. -/
theorem scaleWith_isBmPrimalFeasible_iff {k : ℕ} (P : MixedSdp n mₐ m_b)
    {αA : Fin mₐ → ℝ} (hA : ∀ i, 0 < αA i) {αB : Fin m_b → ℝ} (hB : ∀ j, 0 < αB j)
    (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (V : Matrix (Fin k) (Fin n) ℝ) :
    (P.scaleWith αA αB γ δ δ).IsBmPrimalFeasible ((Real.sqrt δ)⁻¹ • V) ↔
      P.IsBmPrimalFeasible V := by
  have hbm : bmFactor ((Real.sqrt δ)⁻¹ • V) = δ⁻¹ • bmFactor V := by
    apply Matrix.SymmFrobenius.toMatrix_injective; ext i j
    simp only [toMatrix_bmFactor_apply, Matrix.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    calc (Real.sqrt δ)⁻¹ * V q i * ((Real.sqrt δ)⁻¹ * V q j)
        = ((Real.sqrt δ)⁻¹ * (Real.sqrt δ)⁻¹) * (V q i * V q j) := by ring
      _ = δ⁻¹ * (V q i * V q j) := by rw [← _root_.mul_inv, Real.mul_self_sqrt hδ.le]
  rw [← bmFactor_mem_primalFeasible_iff, ← bmFactor_mem_primalFeasible_iff, hbm]
  exact P.scaleWith_isPrimalFeasible_iff hA hB γ hδ (bmFactor V)

/-- Positive scaling preserves dual feasibility under `(scaleDualEq, scaleDualIneq)`. -/
theorem scaleWith_isDualFeasible_iff (P : MixedSdp n mₐ m_b)
    {αA : Fin mₐ → ℝ} (hA : ∀ i, 0 < αA i) {αB : Fin m_b → ℝ} (hB : ∀ j, 0 < αB j)
    {γ : ℝ} (hγ : 0 < γ) (αa αb : ℝ)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    (P.scaleWith αA αB γ αa αb).IsDualFeasible (scaleDualEq αA γ yₐ) (scaleDualIneq αB γ y_b) ↔
      P.IsDualFeasible yₐ y_b := by
  rw [isDualFeasible_iff, isDualFeasible_iff,
    P.scaleWith_dualSlack (fun i ↦ (hA i).ne') (fun j ↦ (hB j).ne') γ αa αb yₐ y_b,
    smul_mem_psdCone_iff (inv_pos.mpr hγ)]
  exact and_congr_left fun _ ↦ forall_congr' fun j ↦ by
    rw [scaleDualIneq_apply, mul_nonneg_iff_of_pos_left (div_pos (hB j) hγ)]

/-- Positive scaling preserves KKT optimality under `X ↦ δ⁻¹ • X` and
`(yₐ, y_b) ↦ (scaleDualEq αA γ yₐ, scaleDualIneq αB γ y_b)`. -/
theorem scaleWith_isKktTriple_iff (P : MixedSdp n mₐ m_b)
    {αA : Fin mₐ → ℝ} (hA : ∀ i, 0 < αA i) {αB : Fin m_b → ℝ} (hB : ∀ j, 0 < αB j)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    (P.scaleWith αA αB γ δ δ).IsKktTriple (δ⁻¹ • X)
        (scaleDualEq αA γ yₐ) (scaleDualIneq αB γ y_b) ↔ P.IsKktTriple X yₐ y_b := by
  rw [isKktTriple_iff, isKktTriple_iff, P.scaleWith_isPrimalFeasible_iff hA hB γ hδ X,
    P.scaleWith_isDualFeasible_iff hA hB hγ δ δ yₐ y_b,
    P.scaleWith_dualSlack (fun i ↦ (hA i).ne') (fun j ↦ (hB j).ne') γ δ δ yₐ y_b,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
    mul_eq_zero_iff_left (mul_ne_zero (inv_ne_zero hδ.ne') (inv_ne_zero hγ.ne'))]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun j ↦ ?_
  rw [scaleDualIneq_apply, P.scaleWith_ineqOp_apply αA αB γ δ X j, scaleWith_b]
  have hf : ((αB j / γ) * y_b.ofLp j) *
      (δ⁻¹ * ((αB j)⁻¹ * (P.ineqOp X).ofLp j) - δ⁻¹ * ((αB j)⁻¹ * P.b j)) =
      (γ * δ)⁻¹ * (y_b.ofLp j * ((P.ineqOp X).ofLp j - P.b j)) := by field_simp [(hB j).ne']
  rw [hf, mul_eq_zero_iff_left (inv_ne_zero (mul_pos hγ hδ).ne')]

/-- Positive scaling preserves global primal minimality of `δ⁻¹ • X`. -/
theorem scaleWith_isMinOn_primalObj_iff (P : MixedSdp n mₐ m_b)
    {αA : Fin mₐ → ℝ} (hA : ∀ i, 0 < αA i) {αB : Fin m_b → ℝ} (hB : ∀ j, 0 < αB j)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (X : Matrix.SymmFrobenius (Fin n)) :
    IsMinOn (P.scaleWith αA αB γ δ δ).primalObj
        {X' | (P.scaleWith αA αB γ δ δ).IsPrimalFeasible X'} (δ⁻¹ • X) ↔
      IsMinOn P.primalObj {X' | P.IsPrimalFeasible X'} X := by
  have hinv : 0 < (γ * δ)⁻¹ := inv_pos.mpr (mul_pos hγ hδ)
  refine ⟨fun hm X' hX' ↦ ?_, fun hm X' hX' ↦ ?_⟩
  · have hle := hm ((P.scaleWith_isPrimalFeasible_iff hA hB γ hδ X').mpr hX')
    change (P.scaleWith αA αB γ δ δ).primalObj (δ⁻¹ • X) ≤
      (P.scaleWith αA αB γ δ δ).primalObj (δ⁻¹ • X') at hle
    rwa [P.scaleWith_primalObj, P.scaleWith_primalObj, mul_le_mul_iff_right₀ hinv] at hle
  · have hle := hm (by
      change P.IsPrimalFeasible (δ • X')
      rw [← P.scaleWith_isPrimalFeasible_iff hA hB γ hδ (δ • X'),
        smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]; exact hX')
    have hsc : (P.scaleWith αA αB γ δ δ).primalObj X' = (γ * δ)⁻¹ * P.primalObj (δ • X') := by
      conv_lhs => rw [show X' = δ⁻¹ • (δ • X') by rw [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]]
      exact P.scaleWith_primalObj αA αB γ δ δ δ (δ • X')
    change (P.scaleWith αA αB γ δ δ).primalObj (δ⁻¹ • X) ≤
      (P.scaleWith αA αB γ δ δ).primalObj X'
    rw [P.scaleWith_primalObj, hsc, mul_le_mul_iff_right₀ hinv]; exact hle

private lemma smul_mem_interior_psdCone_iff {n : ℕ} {c : ℝ} (hc : 0 < c)
    (X : Matrix.SymmFrobenius (Fin n)) :
    c • X ∈ interior (ProperCone.psdCone (Fin n) : Set _) ↔
      X ∈ interior (ProperCone.psdCone (Fin n) : Set _) := by
  let e : Matrix.SymmFrobenius (Fin n) ≃ₜ Matrix.SymmFrobenius (Fin n) :=
    Homeomorph.smulOfNeZero c hc.ne'
  have himg : e ⁻¹' (ProperCone.psdCone (Fin n) : Set _) = ProperCone.psdCone (Fin n) := by
    ext Y; exact smul_mem_psdCone_iff hc
  change e X ∈ interior (ProperCone.psdCone (Fin n) : Set _) ↔ _
  rw [← Set.mem_preimage, e.preimage_interior, himg]

/-- Positive scaling preserves primal Slater strict feasibility. -/
theorem scaleWith_isPrimalSlater_iff (P : MixedSdp n mₐ m_b)
    {αA : Fin mₐ → ℝ} (hA : ∀ i, 0 < αA i) {αB : Fin m_b → ℝ} (hB : ∀ j, 0 < αB j)
    (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (P.scaleWith αA αB γ δ δ).IsPrimalSlater ↔ P.IsPrimalSlater := by
  rw [isPrimalSlater_iff, isPrimalSlater_iff]; constructor
  · rintro ⟨X, hX_int, hX_eq, hX_lt⟩
    refine ⟨δ • X, (smul_mem_interior_psdCone_iff (inv_pos.mpr hδ) (δ • X)).mp (by
      simpa only [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul] using hX_int), ?_, fun j ↦ ?_⟩
    · ext i; have hi := congrFun (congrArg WithLp.ofLp hX_eq) i; simp only [scaleWith_a] at hi
      have hs := P.scaleWith_eqOp_apply αA αB γ δ (δ • X) i
      rw [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul, hi, WithLp.ofLp_toLp] at hs
      rw [WithLp.ofLp_toLp]
      exact (mul_left_cancel₀ (inv_ne_zero (hA i).ne')
        (mul_left_cancel₀ (inv_ne_zero hδ.ne') hs)).symm
    · have hj := hX_lt j; have hs := P.scaleWith_ineqOp_apply αA αB γ δ (δ • X) j
      rw [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul] at hs
      rwa [scaleWith_b, hs, mul_lt_mul_iff_right₀ (inv_pos.mpr hδ),
        mul_lt_mul_iff_right₀ (inv_pos.mpr (hB j))] at hj
  · rintro ⟨X, hX_int, hX_eq, hX_lt⟩
    refine ⟨δ⁻¹ • X, (smul_mem_interior_psdCone_iff (inv_pos.mpr hδ) X).mpr hX_int,
      by ext i; rw [P.scaleWith_eqOp_apply, congrFun (congrArg WithLp.ofLp hX_eq) i]
         simp only [scaleWith_a],
      fun j ↦ by rw [P.scaleWith_ineqOp_apply, scaleWith_b, mul_lt_mul_iff_right₀
        (inv_pos.mpr hδ), mul_lt_mul_iff_right₀ (inv_pos.mpr (hB j))]; exact hX_lt j⟩

/-- Positive scaling preserves dual Slater strict feasibility. -/
theorem scaleWith_isDualSlater_iff (P : MixedSdp n mₐ m_b)
    {αA : Fin mₐ → ℝ} (hA : ∀ i, 0 < αA i) {αB : Fin m_b → ℝ} (hB : ∀ j, 0 < αB j)
    {γ : ℝ} (hγ : 0 < γ) (αa αb : ℝ) :
    (P.scaleWith αA αB γ αa αb).IsDualSlater ↔ P.IsDualSlater := by
  rw [isDualSlater_iff, isDualSlater_iff]; constructor
  · rintro ⟨yₐ, y_b, hy_pos, hZ_int⟩
    let yₐ' : EuclideanSpace ℝ (Fin mₐ) := WithLp.toLp 2 fun i ↦ (γ / αA i) * yₐ.ofLp i
    let y_b' : EuclideanSpace ℝ (Fin m_b) := WithLp.toLp 2 fun j ↦ (γ / αB j) * y_b.ofLp j
    have hyₐ : scaleDualEq αA γ yₐ' = yₐ := by
      ext i; rw [scaleDualEq_apply]; change (αA i / γ) * ((γ / αA i) * yₐ.ofLp i) = yₐ.ofLp i
      field_simp [(hA i).ne', hγ.ne']
    have hy_b : scaleDualIneq αB γ y_b' = y_b := by
      ext j; rw [scaleDualIneq_apply]; change (αB j / γ) * ((γ / αB j) * y_b.ofLp j) = y_b.ofLp j
      field_simp [(hB j).ne', hγ.ne']
    rw [← hyₐ, ← hy_b,
      P.scaleWith_dualSlack (fun i ↦ (hA i).ne') (fun j ↦ (hB j).ne') γ αa αb yₐ' y_b',
      smul_mem_interior_psdCone_iff (inv_pos.mpr hγ)] at hZ_int
    exact ⟨yₐ', y_b', fun j ↦ mul_pos (div_pos hγ (hB j)) (hy_pos j), hZ_int⟩
  · rintro ⟨yₐ, y_b, hy_pos, hZ_int⟩
    refine ⟨scaleDualEq αA γ yₐ, scaleDualIneq αB γ y_b,
      fun j ↦ by rw [scaleDualIneq_apply]; exact mul_pos (div_pos (hB j) hγ) (hy_pos j), ?_⟩
    rw [P.scaleWith_dualSlack (fun i ↦ (hA i).ne') (fun j ↦ (hB j).ne') γ αa αb yₐ y_b,
      smul_mem_interior_psdCone_iff (inv_pos.mpr hγ)]; exact hZ_int

theorem scaleWith_row_isPrimalFeasible_iff (P : MixedSdp n mₐ m_b)
    {αA : Fin mₐ → ℝ} (hA : ∀ i, 0 < αA i) {αB : Fin m_b → ℝ} (hB : ∀ j, 0 < αB j)
    (γ : ℝ) (X : Matrix.SymmFrobenius (Fin n)) :
    (P.scaleWith αA αB γ 1 1).IsPrimalFeasible X ↔ P.IsPrimalFeasible X := by
  simpa only [inv_one, one_smul] using P.scaleWith_isPrimalFeasible_iff hA hB γ one_pos X
theorem scaleWith_row_isKktTriple_iff (P : MixedSdp n mₐ m_b)
    {αA : Fin mₐ → ℝ} (hA : ∀ i, 0 < αA i) {αB : Fin m_b → ℝ} (hB : ∀ j, 0 < αB j)
    {γ : ℝ} (hγ : 0 < γ) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    (P.scaleWith αA αB γ 1 1).IsKktTriple X
        (scaleDualEq αA γ yₐ) (scaleDualIneq αB γ y_b) ↔ P.IsKktTriple X yₐ y_b := by
  simpa only [inv_one, one_smul] using P.scaleWith_isKktTriple_iff hA hB hγ one_pos X yₐ y_b
theorem scaleWith_rhs_isPrimalFeasible_iff (P : MixedSdp n mₐ m_b)
    (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (X : Matrix.SymmFrobenius (Fin n)) :
    (P.scaleWith (fun _ ↦ 1) (fun _ ↦ 1) γ δ δ).IsPrimalFeasible (δ⁻¹ • X) ↔
      P.IsPrimalFeasible X :=
  P.scaleWith_isPrimalFeasible_iff (fun _ ↦ one_pos) (fun _ ↦ one_pos) γ hδ X
theorem scaleWith_rhs_isKktTriple_iff (P : MixedSdp n mₐ m_b)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    (P.scaleWith (fun _ ↦ 1) (fun _ ↦ 1) γ δ δ).IsKktTriple (δ⁻¹ • X)
        (γ⁻¹ • yₐ) (γ⁻¹ • y_b) ↔ P.IsKktTriple X yₐ y_b := by
  have heq : scaleDualEq (fun _ : Fin mₐ ↦ (1 : ℝ)) γ yₐ = γ⁻¹ • yₐ := by ext i; simp [one_div]
  have hineq : scaleDualIneq (fun _ : Fin m_b ↦ (1 : ℝ)) γ y_b = γ⁻¹ • y_b := by
    ext j; simp [one_div]
  rw [← heq, ← hineq]
  exact P.scaleWith_isKktTriple_iff (fun _ ↦ one_pos) (fun _ ↦ one_pos) hγ hδ X yₐ y_b

/-- Intermediate equality RHS vector $\bar{a}_i = a_i / \|A_i\|_F$. -/
@[expose] noncomputable def scaledEqRhs (P : MixedSdp n mₐ m_b) : EuclideanSpace ℝ (Fin mₐ) :=
  WithLp.toLp 2 fun i ↦ P.a i / ‖P.A i‖
lemma scaledEqRhs_def (P : MixedSdp n mₐ m_b) :
    P.scaledEqRhs = WithLp.toLp 2 fun i ↦ P.a i / ‖P.A i‖ := rfl
@[simp, grind =] lemma scaledEqRhs_apply (P : MixedSdp n mₐ m_b) (i : Fin mₐ) :
    P.scaledEqRhs.ofLp i = P.a i / ‖P.A i‖ := rfl

/-- Intermediate inequality RHS vector $\bar{b}_j = b_j / \|B_j\|_F$. -/
@[expose] noncomputable def scaledIneqRhs (P : MixedSdp n mₐ m_b) : EuclideanSpace ℝ (Fin m_b) :=
  WithLp.toLp 2 fun j ↦ P.b j / ‖P.B j‖
lemma scaledIneqRhs_def (P : MixedSdp n mₐ m_b) :
    P.scaledIneqRhs = WithLp.toLp 2 fun j ↦ P.b j / ‖P.B j‖ := rfl
@[simp, grind =] lemma scaledIneqRhs_apply (P : MixedSdp n mₐ m_b) (j : Fin m_b) :
    P.scaledIneqRhs.ofLp j = P.b j / ‖P.B j‖ := rfl

/-- Automatic data scaling normalizing each matrix $A_i, B_j, C$ by its Frobenius norm and each
intermediate RHS vector $\bar{a}, \bar{b}$ independently by its $\ell_2$ norm. -/
@[expose] noncomputable def scaleSdp (P : MixedSdp n mₐ m_b) : MixedSdp n mₐ m_b :=
  P.scaleWith (fun i ↦ ‖P.A i‖) (fun j ↦ ‖P.B j‖) ‖P.C‖ ‖P.scaledEqRhs‖ ‖P.scaledIneqRhs‖
lemma scaleSdp_def (P : MixedSdp n mₐ m_b) :
    P.scaleSdp = P.scaleWith (fun i ↦ ‖P.A i‖) (fun j ↦ ‖P.B j‖) ‖P.C‖
      ‖P.scaledEqRhs‖ ‖P.scaledIneqRhs‖ := rfl
@[simp, grind =] lemma scaleSdp_C (P : MixedSdp n mₐ m_b) : P.scaleSdp.C = ‖P.C‖⁻¹ • P.C := rfl
@[simp, grind =] lemma scaleSdp_A (P : MixedSdp n mₐ m_b) (i : Fin mₐ) :
    P.scaleSdp.A i = ‖P.A i‖⁻¹ • P.A i := rfl
@[simp, grind =] lemma scaleSdp_B (P : MixedSdp n mₐ m_b) (j : Fin m_b) :
    P.scaleSdp.B j = ‖P.B j‖⁻¹ • P.B j := rfl
@[simp, grind =] lemma scaleSdp_a (P : MixedSdp n mₐ m_b) (i : Fin mₐ) :
    P.scaleSdp.a i = ‖P.scaledEqRhs‖⁻¹ * (‖P.A i‖⁻¹ * P.a i) := rfl
@[simp, grind =] lemma scaleSdp_b (P : MixedSdp n mₐ m_b) (j : Fin m_b) :
    P.scaleSdp.b j = ‖P.scaledIneqRhs‖⁻¹ * (‖P.B j‖⁻¹ * P.b j) := rfl

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  have hn := norm_pos_iff.mpr hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
theorem norm_scaleSdp_C {P : MixedSdp n mₐ m_b} (hC : P.C ≠ 0) : ‖P.scaleSdp.C‖ = 1 :=
  norm_inv_norm_smul hC
theorem norm_scaleSdp_A {P : MixedSdp n mₐ m_b} {i : Fin mₐ} (hA : P.A i ≠ 0) :
    ‖P.scaleSdp.A i‖ = 1 := norm_inv_norm_smul hA
theorem norm_scaleSdp_B {P : MixedSdp n mₐ m_b} {j : Fin m_b} (hB : P.B j ≠ 0) :
    ‖P.scaleSdp.B j‖ = 1 := norm_inv_norm_smul hB
theorem norm_scaleSdp_a {P : MixedSdp n mₐ m_b} (ha : P.scaledEqRhs ≠ 0) :
    ‖WithLp.toLp 2 P.scaleSdp.a‖ = 1 := by
  have heq : WithLp.toLp 2 P.scaleSdp.a = ‖P.scaledEqRhs‖⁻¹ • P.scaledEqRhs := by
    ext i; simp [div_eq_mul_inv, mul_comm]
  rw [heq]; exact norm_inv_norm_smul ha
theorem norm_scaleSdp_b {P : MixedSdp n mₐ m_b} (hb : P.scaledIneqRhs ≠ 0) :
    ‖WithLp.toLp 2 P.scaleSdp.b‖ = 1 := by
  have heq : WithLp.toLp 2 P.scaleSdp.b = ‖P.scaledIneqRhs‖⁻¹ • P.scaledIneqRhs := by
    ext j; simp [div_eq_mul_inv, mul_comm]
  rw [heq]; exact norm_inv_norm_smul hb

private lemma scaleSdp_eq_scaleWith_of_compat (P : MixedSdp n mₐ m_b)
    (hA : ∀ i, P.A i ≠ 0) (hB : ∀ j, P.B j ≠ 0) {δ : ℝ}
    (ha : P.scaledEqRhs = 0 ∨ ‖P.scaledEqRhs‖ = δ)
    (hb : P.scaledIneqRhs = 0 ∨ ‖P.scaledIneqRhs‖ = δ) :
    P.scaleSdp = P.scaleWith (fun i ↦ ‖P.A i‖) (fun j ↦ ‖P.B j‖) ‖P.C‖ δ δ := by
  refine MixedSdp.ext rfl rfl rfl (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · simp only [scaleSdp_a, scaleWith_a]
    rcases ha with ha0 | hnorm
    · have hai : P.a i / ‖P.A i‖ = 0 := congrFun (congrArg WithLp.ofLp ha0) i
      simp [(div_eq_zero_iff.mp hai).resolve_right (norm_ne_zero_iff.mpr (hA i))]
    · rw [hnorm]
  · simp only [scaleSdp_b, scaleWith_b]
    rcases hb with hb0 | hnorm
    · have hbj : P.b j / ‖P.B j‖ = 0 := congrFun (congrArg WithLp.ofLp hb0) j
      simp [(div_eq_zero_iff.mp hbj).resolve_right (norm_ne_zero_iff.mpr (hB j))]
    · rw [hnorm]

/-- Exact primal feasibility equivalence for `MixedSdp.scaleSdp` (Section 4.1,
`main.tex:450-467`) under RHS norm compatibility (sharp by
`scaleSdp_ratio_shift_counterexample`). -/
theorem scaleSdp_isPrimalFeasible_iff (P : MixedSdp n mₐ m_b)
    (hA : ∀ i, P.A i ≠ 0) (hB : ∀ j, P.B j ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (ha : P.scaledEqRhs = 0 ∨ ‖P.scaledEqRhs‖ = δ)
    (hb : P.scaledIneqRhs = 0 ∨ ‖P.scaledIneqRhs‖ = δ)
    (X : Matrix.SymmFrobenius (Fin n)) :
    P.scaleSdp.IsPrimalFeasible (δ⁻¹ • X) ↔ P.IsPrimalFeasible X := by
  rw [scaleSdp_eq_scaleWith_of_compat P hA hB ha hb]
  exact P.scaleWith_isPrimalFeasible_iff (fun i ↦ norm_pos_iff.mpr (hA i))
    (fun j ↦ norm_pos_iff.mpr (hB j)) ‖P.C‖ hδ X

/-- Exact KKT equivalence for `MixedSdp.scaleSdp` (Section 4.1, `main.tex:450-467`) under RHS
norm compatibility (sharp by `scaleSdp_ratio_shift_counterexample`). -/
theorem scaleSdp_isKktTriple_iff (P : MixedSdp n mₐ m_b)
    (hC : P.C ≠ 0) (hA : ∀ i, P.A i ≠ 0) (hB : ∀ j, P.B j ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (ha : P.scaledEqRhs = 0 ∨ ‖P.scaledEqRhs‖ = δ)
    (hb : P.scaledIneqRhs = 0 ∨ ‖P.scaledIneqRhs‖ = δ)
    (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.scaleSdp.IsKktTriple (δ⁻¹ • X)
        (scaleDualEq (fun i ↦ ‖P.A i‖) ‖P.C‖ yₐ)
        (scaleDualIneq (fun j ↦ ‖P.B j‖) ‖P.C‖ y_b) ↔ P.IsKktTriple X yₐ y_b := by
  rw [scaleSdp_eq_scaleWith_of_compat P hA hB ha hb]
  exact P.scaleWith_isKktTriple_iff (fun i ↦ norm_pos_iff.mpr (hA i))
    (fun j ↦ norm_pos_iff.mpr (hB j)) (norm_pos_iff.mpr hC) hδ X yₐ y_b

/-- Exact primal optimality equivalence for `MixedSdp.scaleSdp` (Section 4.1,
`main.tex:450-467`) under RHS norm compatibility (sharp by
`scaleSdp_ratio_shift_counterexample`). -/
theorem scaleSdp_isMinOn_primalObj_iff (P : MixedSdp n mₐ m_b)
    (hC : P.C ≠ 0) (hA : ∀ i, P.A i ≠ 0) (hB : ∀ j, P.B j ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (ha : P.scaledEqRhs = 0 ∨ ‖P.scaledEqRhs‖ = δ)
    (hb : P.scaledIneqRhs = 0 ∨ ‖P.scaledIneqRhs‖ = δ)
    (X : Matrix.SymmFrobenius (Fin n)) :
    IsMinOn P.scaleSdp.primalObj {X' | P.scaleSdp.IsPrimalFeasible X'} (δ⁻¹ • X) ↔
      IsMinOn P.primalObj {X' | P.IsPrimalFeasible X'} X := by
  rw [scaleSdp_eq_scaleWith_of_compat P hA hB ha hb]
  exact P.scaleWith_isMinOn_primalObj_iff (fun i ↦ norm_pos_iff.mpr (hA i))
    (fun j ↦ norm_pos_iff.mpr (hB j)) (norm_pos_iff.mpr hC) hδ X

theorem scaleSdp_isKktTriple_iff_pureEq (P : MixedSdp n mₐ 0)
    (hC : P.C ≠ 0) (hA : ∀ i, P.A i ≠ 0) (ha : P.scaledEqRhs ≠ 0)
    (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin 0)) :
    P.scaleSdp.IsKktTriple (‖P.scaledEqRhs‖⁻¹ • X)
        (scaleDualEq (fun i ↦ ‖P.A i‖) ‖P.C‖ yₐ)
        (scaleDualIneq (fun j ↦ ‖P.B j‖) ‖P.C‖ y_b) ↔ P.IsKktTriple X yₐ y_b :=
  P.scaleSdp_isKktTriple_iff hC hA (fun j ↦ Fin.elim0 j) (norm_pos_iff.mpr ha) (Or.inr rfl)
    (Or.inl (Subsingleton.elim _ _)) X yₐ y_b
theorem scaleSdp_isKktTriple_iff_pureIneq (P : MixedSdp n 0 m_b)
    (hC : P.C ≠ 0) (hB : ∀ j, P.B j ≠ 0) (hb : P.scaledIneqRhs ≠ 0)
    (X : Matrix.SymmFrobenius (Fin n))
    (yₐ : EuclideanSpace ℝ (Fin 0)) (y_b : EuclideanSpace ℝ (Fin m_b)) :
    P.scaleSdp.IsKktTriple (‖P.scaledIneqRhs‖⁻¹ • X)
        (scaleDualEq (fun i ↦ ‖P.A i‖) ‖P.C‖ yₐ)
        (scaleDualIneq (fun j ↦ ‖P.B j‖) ‖P.C‖ y_b) ↔ P.IsKktTriple X yₐ y_b :=
  P.scaleSdp_isKktTriple_iff hC (fun i ↦ Fin.elim0 i) hB (norm_pos_iff.mpr hb)
    (Or.inl (Subsingleton.elim _ _)) (Or.inr rfl) X yₐ y_b

/-- Ratio-shift identity for `MixedSdp.scaleSdp`. -/
theorem scaleSdp_feasible_rescaled_constraints (P : MixedSdp n mₐ m_b)
    (hA : ∀ i, P.A i ≠ 0) (hB : ∀ j, P.B j ≠ 0)
    (ha : P.scaledEqRhs ≠ 0) (hb : P.scaledIneqRhs ≠ 0)
    {Xtilde : Matrix.SymmFrobenius (Fin n)} (hX : P.scaleSdp.IsPrimalFeasible Xtilde) :
    P.eqOp (‖P.scaledEqRhs‖ • Xtilde) = WithLp.toLp 2 P.a ∧
      ∀ j, P.b j ≤ (P.ineqOp (‖P.scaledIneqRhs‖ • Xtilde)).ofLp j := by
  have hca : 0 < ‖P.scaledEqRhs‖ := norm_pos_iff.mpr ha
  have hcb : 0 < ‖P.scaledIneqRhs‖ := norm_pos_iff.mpr hb
  refine ⟨?_, fun j ↦ ?_⟩
  · ext i; have hi := congrFun (congrArg WithLp.ofLp hX.2.1) i
    rw [eqOp_apply, scaleSdp_A, inner_smul_left, RCLike.conj_to_real, WithLp.ofLp_toLp,
      scaleSdp_a, mul_left_comm ‖P.scaledEqRhs‖⁻¹] at hi
    rw [eqOp_apply, inner_smul_right, WithLp.ofLp_toLp,
      mul_left_cancel₀ (inv_ne_zero (norm_pos_iff.mpr (hA i)).ne') hi]; field_simp [hca.ne']
  · have hj := hX.2.2 j
    rw [ineqOp_apply, scaleSdp_B, inner_smul_left, RCLike.conj_to_real, scaleSdp_b,
      mul_left_comm ‖P.scaledIneqRhs‖⁻¹] at hj
    have hle := (mul_le_mul_iff_right₀ (inv_pos.mpr (norm_pos_iff.mpr (hB j)))).mp hj
    rw [ineqOp_apply, inner_smul_right, ← mul_le_mul_iff_right₀ hcb]
    calc ‖P.scaledIneqRhs‖ * P.b j
        = ‖P.scaledIneqRhs‖ * (‖P.scaledIneqRhs‖ * (‖P.scaledIneqRhs‖⁻¹ * P.b j)) := by
          field_simp [hcb.ne']
      _ ≤ ‖P.scaledIneqRhs‖ * (‖P.scaledIneqRhs‖ * inner ℝ (P.B j) Xtilde) := by gcongr

end Scaling

end MixedSdp

private lemma fin2_sq_pos {x : Fin 2 → ℝ} (hx : x ≠ 0) : 0 < x 0 ^ 2 + x 1 ^ 2 := by
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> simp [h0, h1])
    nlinarith [sq_pos_of_ne_zero h1]
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]

private lemma norm_eq_of_sq {E : Type*} [SeminormedAddGroup E] {x : E} {c : ℝ}
    (hc : 0 ≤ c) (h : ‖x‖ ^ 2 = c ^ 2) : ‖x‖ = c := by nlinarith [norm_nonneg x]

/-- **Independent RHS norm shift counterexample**: on a Slater-strictly-feasible, linearly
independent `Fin 2` `MixedSdp 2 1 1` with `‖ā‖₂ = 2 ≠ 1 = ‖b̄‖₂`, `I_2` optimizes `scaleSdp P`,
yet for every primal optimal solution `X'` of `scaleSdp P`, no scalar multiple `δ • X'` is
primal feasible and optimal for `P`. -/
theorem scaleSdp_ratio_shift_counterexample :
    let A0 := Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0
    let B0 := Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1
    let C := Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one
    let P : MixedSdp 2 1 1 :=
      { C := C, A := fun _ ↦ A0, B := fun _ ↦ B0, a := fun _ ↦ 2, b := fun _ ↦ 1 }
    let XoptScaled := Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one
    P.IsPrimalSlater ∧ P.IsDualSlater ∧ LinearIndependent ℝ ![A0, B0] ∧
      ‖P.scaledEqRhs‖ = 2 ∧ ‖P.scaledIneqRhs‖ = 1 ∧
      IsMinOn P.scaleSdp.primalObj {X' | P.scaleSdp.IsPrimalFeasible X'} XoptScaled ∧
      ∀ X', P.scaleSdp.IsPrimalFeasible X' →
        P.scaleSdp.primalObj X' = P.scaleSdp.primalObj XoptScaled →
        ∀ δ : ℝ, ¬ (P.IsPrimalFeasible (δ • X') ∧
          IsMinOn P.primalObj {Y | P.IsPrimalFeasible Y} (δ • X')) := by
  intro A0 B0 C P XoptScaled
  have hA0_00 : A0.toMatrix = Matrix.single 0 0 (1 : ℝ) := by
    simpa [A0] using Matrix.SymmFrobenius.toMatrix_symmSingle_self (0 : Fin 2)
  have hB0_11 : B0.toMatrix = Matrix.single 1 1 (1 : ℝ) := by
    simpa [B0] using Matrix.SymmFrobenius.toMatrix_symmSingle_self (1 : Fin 2)
  have hA0_norm : ‖A0‖ = 1 := norm_eq_of_sq zero_le_one (by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, hA0_00]; simp)
  have hB0_norm : ‖B0‖ = 1 := norm_eq_of_sq zero_le_one (by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, hB0_11]; simp)
  have hC_norm : ‖C‖ = Real.sqrt 2 := by
    rw [Matrix.SymmFrobenius.norm_eq_sqrt_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two]; simp [C]
    norm_num
  have ha_norm : ‖P.scaledEqRhs‖ = 2 :=
    norm_eq_of_sq (by norm_num) (by rw [PiLp.norm_sq_eq_of_L2]; simp [P, hA0_norm])
  have hb_norm : ‖P.scaledIneqRhs‖ = 1 :=
    norm_eq_of_sq zero_le_one (by rw [PiLp.norm_sq_eq_of_L2]; simp [P, hB0_norm])
  have hinner_A0 : ∀ X : Matrix.SymmFrobenius (Fin 2), inner ℝ A0 X = X.toMatrix 0 0 := fun X ↦ by
    rw [Matrix.SymmFrobenius.inner_eq_sum, hA0_00, Fin.sum_univ_two, Fin.sum_univ_two]; simp
  have hinner_B0 : ∀ X : Matrix.SymmFrobenius (Fin 2), inner ℝ B0 X = X.toMatrix 1 1 := fun X ↦ by
    rw [Matrix.SymmFrobenius.inner_eq_sum, hB0_11, Fin.sum_univ_two, Fin.sum_univ_two]; simp
  have hsc : ∀ X', P.scaleSdp.IsPrimalFeasible X' →
      X'.toMatrix 0 0 = 1 ∧ 1 ≤ X'.toMatrix 1 1 := fun X' hX' ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp hX'.2.1) 0; have h1 := hX'.2.2 0
    simp only [MixedSdp.eqOp_apply, MixedSdp.ineqOp_apply, MixedSdp.scaleSdp_A,
      MixedSdp.scaleSdp_B, MixedSdp.scaleSdp_a, MixedSdp.scaleSdp_b, P, hA0_norm, hB0_norm,
      ha_norm, hb_norm, inv_one, one_smul, hinner_A0, hinner_B0] at h0 h1
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ha_norm, hb_norm, ?_, ?_⟩
  · let Xs := Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal ![2, 2])
      (Matrix.isSymm_diagonal ![2, 2])
    exact ⟨Xs, ProperCone.mem_interior_psdCone_iff.mpr (by simp [Xs]),
      by ext i; fin_cases i; simp [P, hinner_A0, Xs],
      fun j ↦ by fin_cases j; simp [P, hinner_B0, Xs]⟩
  · let yₐ0 : EuclideanSpace ℝ (Fin 1) := 0
    let y_b1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    have hZ : (P.dualSlack yₐ0 y_b1).toMatrix = Matrix.diagonal ![1, (1 / 2 : ℝ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, C, yₐ0, y_b1, hB0_11]; norm_num
    exact ⟨yₐ0, y_b1, fun j ↦ by fin_cases j; simp [y_b1],
      ProperCone.mem_interior_psdCone_iff.mpr
        (by rw [hZ]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num)⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc i
    have h00 := congrArg (fun M : Matrix.SymmFrobenius (Fin 2) ↦ M.toMatrix 0 0) hc
    have h11 := congrArg (fun M : Matrix.SymmFrobenius (Fin 2) ↦ M.toMatrix 1 1) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      map_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, hA0_00, hB0_11,
      Matrix.single_apply, Fin.isValue, ↓reduceIte, mul_one, Fin.reduceEq, and_self, mul_zero,
      add_zero, zero_add] at h00 h11
    fin_cases i <;> [exact h00; exact h11]
  · intro X' hX'; obtain ⟨h00, h11⟩ := hsc X' hX'
    change P.scaleSdp.primalObj XoptScaled ≤ P.scaleSdp.primalObj X'
    simp only [MixedSdp.primalObj_apply, MixedSdp.scaleSdp_C, hC_norm, inner_smul_left,
      RCLike.conj_to_real, P, C, XoptScaled, Matrix.SymmFrobenius.inner_eq_sum,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Fin.sum_univ_two, Matrix.one_apply]
    rw [mul_le_mul_iff_right₀ (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))]; norm_num; linarith
  · rintro X' hX' hval δ ⟨hfeas, hmin⟩; obtain ⟨h00, h11_ge⟩ := hsc X' hX'
    simp only [MixedSdp.primalObj_apply, MixedSdp.scaleSdp_C, hC_norm, inner_smul_left,
      RCLike.conj_to_real, P, C, XoptScaled, Matrix.SymmFrobenius.inner_eq_sum,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Fin.sum_univ_two, Matrix.one_apply] at hval
    have htr := mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne') hval
    norm_num at htr; have h11 : X'.toMatrix 1 1 = 1 := by linarith
    have h0 := congrFun (congrArg WithLp.ofLp hfeas.2.1) 0
    simp only [MixedSdp.eqOp_apply, hinner_A0, map_smul, Matrix.smul_apply, smul_eq_mul, h00,
      mul_one, P] at h0
    have heq_δ : δ = 2 := by simpa using h0
    let Xgood := Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal ![2, 1])
      (Matrix.isSymm_diagonal ![2, 1])
    have hg : P.IsPrimalFeasible Xgood :=
      ⟨ProperCone.mem_psdCone_iff.mpr (Matrix.PosSemidef.diagonal (fun i ↦ by
        fin_cases i <;> norm_num)), by ext i; fin_cases i; simp [P, hinner_A0, Xgood],
        fun j ↦ by fin_cases j; simp [P, hinner_B0, Xgood]⟩
    have hle := hmin hg
    simp only [MixedSdp.primalObj_apply, P, C, Xgood, heq_δ, Matrix.SymmFrobenius.inner_eq_sum,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_smul, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.one_apply] at hle
    norm_num [h00, h11] at hle

/-! ### 4. Column update orders -/

section ColumnOrders

/-- Default cyclic column sweep order `[0, 1, ..., n - 1]`. -/
@[expose, nolint defsWithUnderscore] def cyclicOrder (n : ℕ) : List (Fin n) := List.finRange n
lemma cyclicOrder_def (n : ℕ) : cyclicOrder n = List.finRange n := rfl
@[simp, grind =] lemma cyclicOrder_apply (n : ℕ) : cyclicOrder n = List.finRange n := rfl

/-- Shuffled column sweep order `List.ofFn σ` generated by `σ : Equiv.Perm (Fin n)`. -/
@[expose] def shuffledOrder {n : ℕ} (σ : Equiv.Perm (Fin n)) : List (Fin n) := List.ofFn σ
lemma shuffledOrder_def {n : ℕ} (σ : Equiv.Perm (Fin n)) : shuffledOrder σ = List.ofFn σ := rfl
@[simp, grind =] lemma shuffledOrder_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    shuffledOrder σ = List.ofFn σ := rfl

theorem cyclicOrder_eq_shuffledOrder_refl (n : ℕ) :
    cyclicOrder n = shuffledOrder (Equiv.refl (Fin n)) :=
  List.ext_getElem (by simp) fun i _ _ ↦ by simp

/-- Double-sweep column order performing a forward pass followed by a reverse pass. -/
@[expose, nolint defsWithUnderscore]
def doubleSweepOrder (n : ℕ) : List (Fin n) := List.finRange n ++ (List.finRange n).reverse
lemma doubleSweepOrder_def (n : ℕ) :
    doubleSweepOrder n = List.finRange n ++ (List.finRange n).reverse := rfl
@[simp, grind =] lemma doubleSweepOrder_apply (n : ℕ) :
    doubleSweepOrder n = List.finRange n ++ (List.finRange n).reverse := rfl

/-- Unified column update order controlled by `shuffling`, `doubleSweep`, and permutation `σ`. -/
@[expose, nolint defsWithUnderscore] def columnSweepOrder {n : ℕ} (shuffling doubleSweep : Bool)
    (σ : Equiv.Perm (Fin n)) : List (Fin n) :=
  let base := if shuffling then shuffledOrder σ else cyclicOrder n
  if doubleSweep then base ++ base.reverse else base
lemma columnSweepOrder_def {n : ℕ} (shuffling doubleSweep : Bool) (σ : Equiv.Perm (Fin n)) :
    columnSweepOrder shuffling doubleSweep σ =
      let base := if shuffling then shuffledOrder σ else cyclicOrder n
      if doubleSweep then base ++ base.reverse else base := rfl
@[simp, grind =] lemma columnSweepOrder_apply {n : ℕ} (shuffling doubleSweep : Bool)
    (σ : Equiv.Perm (Fin n)) :
    columnSweepOrder shuffling doubleSweep σ =
      let base := if shuffling then shuffledOrder σ else cyclicOrder n
      if doubleSweep then base ++ base.reverse else base := rfl

private lemma nodup_count_eq_one {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {a : α} (ha : a ∈ l) : l.count a = 1 := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd; rw [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · rw [List.count_cons_self, List.count_eq_zero.mpr hnd.1]
    · have hne : x ≠ a := fun h ↦ hnd.1 (h ▸ hmem)
      simp only [List.count_cons, beq_iff_eq, hne, ↓reduceIte, Nat.add_zero]; exact ih hnd.2 hmem

theorem mem_cyclicOrder {n : ℕ} (i : Fin n) : i ∈ cyclicOrder n := by
  rw [cyclicOrder_apply]; exact List.mem_finRange i
theorem nodup_cyclicOrder (n : ℕ) : (cyclicOrder n).Nodup := by
  rw [cyclicOrder_apply]; exact List.nodup_finRange n
theorem length_cyclicOrder (n : ℕ) : (cyclicOrder n).length = n := by
  rw [cyclicOrder_apply, List.length_finRange]
theorem mem_shuffledOrder {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : i ∈ shuffledOrder σ := by
  rw [shuffledOrder_apply, List.mem_ofFn]; exact ⟨σ.symm i, σ.apply_symm_apply i⟩
theorem nodup_shuffledOrder {n : ℕ} (σ : Equiv.Perm (Fin n)) : (shuffledOrder σ).Nodup := by
  rw [shuffledOrder_apply, List.nodup_ofFn]; exact σ.injective
theorem length_shuffledOrder {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (shuffledOrder σ).length = n := by rw [shuffledOrder_apply, List.length_ofFn]
theorem count_shuffledOrder {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (shuffledOrder σ).count i = 1 :=
  nodup_count_eq_one (nodup_shuffledOrder σ) (mem_shuffledOrder σ i)
theorem mem_doubleSweepOrder {n : ℕ} (i : Fin n) : i ∈ doubleSweepOrder n := by
  rw [doubleSweepOrder_apply, List.mem_append]; exact Or.inl (List.mem_finRange i)
theorem length_doubleSweepOrder (n : ℕ) : (doubleSweepOrder n).length = 2 * n := by
  rw [doubleSweepOrder_apply, List.length_append, List.length_reverse, List.length_finRange]; ring
theorem count_doubleSweepOrder {n : ℕ} (i : Fin n) : (doubleSweepOrder n).count i = 2 := by
  rw [doubleSweepOrder_apply, List.count_append, List.count_reverse]
  have hc := nodup_count_eq_one (List.nodup_finRange n) (List.mem_finRange i); omega
theorem doubleSweepOrder_forward_getElem {n : ℕ} (i : Fin n) :
    (doubleSweepOrder n)[i.1]'(by rw [length_doubleSweepOrder]; omega) = i := by
  have hi : i.1 < (List.finRange n).length := by rw [List.length_finRange]; exact i.2
  simp only [doubleSweepOrder_apply]; rw [List.getElem_append_left hi, List.getElem_finRange]
  exact Fin.ext rfl
theorem doubleSweepOrder_backward_getElem {n : ℕ} (i : Fin n) :
    (doubleSweepOrder n)[2 * n - 1 - i.1]'(by rw [length_doubleSweepOrder]; omega) = i := by
  have hi_ge : (List.finRange n).length ≤ 2 * n - 1 - i.1 := by rw [List.length_finRange]; omega
  simp only [doubleSweepOrder_apply]; rw [List.getElem_append_right hi_ge, List.getElem_reverse]
  have hidx : (List.finRange n).length - 1 - (2 * n - 1 - i.1 - (List.finRange n).length) =
      i.1 := by rw [List.length_finRange]; omega
  simp only [List.getElem_finRange, hidx]; exact Fin.ext rfl
theorem mem_columnSweepOrder {n : ℕ} (shuffling doubleSweep : Bool)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : i ∈ columnSweepOrder shuffling doubleSweep σ := by
  rw [columnSweepOrder_apply]; cases shuffling <;> cases doubleSweep <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, mem_cyclicOrder, mem_shuffledOrder,
      true_or]
theorem count_columnSweepOrder {n : ℕ} (shuffling doubleSweep : Bool)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (columnSweepOrder shuffling doubleSweep σ).count i = if doubleSweep then 2 else 1 := by
  rw [columnSweepOrder_apply]; cases shuffling <;> cases doubleSweep <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.count_append, List.count_reverse]
  · exact nodup_count_eq_one (nodup_cyclicOrder n) (mem_cyclicOrder i)
  · have h1 := nodup_count_eq_one (nodup_cyclicOrder n) (mem_cyclicOrder i); omega
  · exact count_shuffledOrder σ i
  · have h1 := count_shuffledOrder σ i; omega
theorem length_columnSweepOrder {n : ℕ} (shuffling doubleSweep : Bool)
    (σ : Equiv.Perm (Fin n)) :
    (columnSweepOrder shuffling doubleSweep σ).length = if doubleSweep then 2 * n else n := by
  rw [columnSweepOrder_apply]; cases shuffling <;> cases doubleSweep <;> simp [two_mul]

end ColumnOrders

/-! ### 5. Configurable solver parameters -/

/-- Configurable parameters of the Augmented Mixing Method (`tol`, `muStart`, `timeLimit`,
`maxIters`, `itersZ`, `scaling`, `shuffling`, `doubleSweep`, `p`, `delta`, `epsilon`, `maxEvals`,
`tau`, `ratMin`, `ratMax`). -/
structure AugMixingParams where
  /-- Outer stopping tolerance on `maxError`. -/ tol : ℝ
  /-- Initial penalty parameter $\mu_0$. -/ muStart : ℝ
  /-- Wall-clock time limit (`⊤` for unlimited). -/ timeLimit : WithTop ℝ
  /-- Maximum outer iterations (`⊤` for unlimited). -/ maxIters : WithTop ℕ
  /-- Outer-iteration frequency for projecting $Z$. -/ itersZ : ℕ
  /-- Whether automatic data scaling is enabled. -/ scaling : Bool
  /-- Whether column order is shuffled each sweep. -/ shuffling : Bool
  /-- Whether double-sweep column order is used. -/ doubleSweep : Bool
  /-- Dual step size multiplier $p > 0$. -/ p : ℝ
  /-- Relative subproblem gradient tolerance $\delta$. -/ delta : ℝ
  /-- Absolute subproblem gradient tolerance $\varepsilon$. -/ epsilon : ℝ
  /-- Max function/gradient evaluations per subproblem. -/ maxEvals : ℕ
  /-- Penalty update multiplier $\tau > 1$. -/ tau : ℝ
  /-- Lower `penaltyRatio` threshold (`< ratMin` divides $\mu$ by $\tau$). -/ ratMin : ℝ
  /-- Upper `penaltyRatio` threshold (`> ratMax` multiplies $\mu$ by $\tau$). -/ ratMax : ℝ

namespace AugMixingParams

/-- Default parameter configuration parameterized by the maximum block size `nMax`. -/
@[expose, nolint defsWithUnderscore] noncomputable def default (nMax : ℕ) : AugMixingParams where
  tol := (10 : ℝ) ^ (-12 : ℤ)
  muStart := Real.sqrt (nMax : ℝ)
  timeLimit := ⊤
  maxIters := ⊤
  itersZ := 50
  scaling := true
  shuffling := false
  doubleSweep := false
  p := 1
  delta := 1 / 100
  epsilon := 1 / 100
  maxEvals := 1000
  tau := 103 / 100
  ratMin := 4 / 5
  ratMax := 6 / 5
lemma default_def (nMax : ℕ) : default nMax =
    { tol := (10 : ℝ) ^ (-12 : ℤ), muStart := Real.sqrt (nMax : ℝ), timeLimit := ⊤,
      maxIters := ⊤, itersZ := 50, scaling := true, shuffling := false, doubleSweep := false,
      p := 1, delta := 1 / 100, epsilon := 1 / 100, maxEvals := 1000, tau := 103 / 100,
      ratMin := 4 / 5, ratMax := 6 / 5 } := rfl
@[simp, grind =] lemma default_tol (nMax : ℕ) : (default nMax).tol = (10 : ℝ) ^ (-12 : ℤ) := rfl
@[simp, grind =] lemma default_muStart (nMax : ℕ) : (default nMax).muStart = Real.sqrt nMax := rfl
@[simp, grind =] lemma default_timeLimit (nMax : ℕ) : (default nMax).timeLimit = ⊤ := rfl
@[simp, grind =] lemma default_maxIters (nMax : ℕ) : (default nMax).maxIters = ⊤ := rfl
@[simp, grind =] lemma default_itersZ (nMax : ℕ) : (default nMax).itersZ = 50 := rfl
@[simp, grind =] lemma default_scaling (nMax : ℕ) : (default nMax).scaling = true := rfl
@[simp, grind =] lemma default_shuffling (nMax : ℕ) : (default nMax).shuffling = false := rfl
@[simp, grind =] lemma default_doubleSweep (nMax : ℕ) : (default nMax).doubleSweep = false := rfl
@[simp, grind =] lemma default_p (nMax : ℕ) : (default nMax).p = 1 := rfl
@[simp, grind =] lemma default_delta (nMax : ℕ) : (default nMax).delta = 1 / 100 := rfl
@[simp, grind =] lemma default_epsilon (nMax : ℕ) : (default nMax).epsilon = 1 / 100 := rfl
@[simp, grind =] lemma default_maxEvals (nMax : ℕ) : (default nMax).maxEvals = 1000 := rfl
@[simp, grind =] lemma default_tau (nMax : ℕ) : (default nMax).tau = 103 / 100 := rfl
@[simp, grind =] lemma default_ratMin (nMax : ℕ) : (default nMax).ratMin = 4 / 5 := rfl
@[simp, grind =] lemma default_ratMax (nMax : ℕ) : (default nMax).ratMax = 6 / 5 := rfl

/-- Well-formedness predicate ensuring tolerances, limits, step sizes, and thresholds are valid. -/
@[expose, nolint defsWithUnderscore] def IsWellFormed (params : AugMixingParams) : Prop :=
  0 < params.tol ∧ 0 < params.muStart ∧ 0 < params.timeLimit ∧ 0 < params.maxIters ∧
  0 < params.itersZ ∧ 0 < params.p ∧ 0 < params.delta ∧ 0 < params.epsilon ∧
  0 < params.maxEvals ∧ 1 < params.tau ∧ 0 < params.ratMin ∧ params.ratMin ≤ params.ratMax
lemma isWellFormed_def (params : AugMixingParams) : params.IsWellFormed =
    (0 < params.tol ∧ 0 < params.muStart ∧ 0 < params.timeLimit ∧ 0 < params.maxIters ∧
      0 < params.itersZ ∧ 0 < params.p ∧ 0 < params.delta ∧ 0 < params.epsilon ∧
      0 < params.maxEvals ∧ 1 < params.tau ∧ 0 < params.ratMin ∧
      params.ratMin ≤ params.ratMax) := rfl
@[simp, grind =] lemma isWellFormed_iff (params : AugMixingParams) : params.IsWellFormed ↔
    0 < params.tol ∧ 0 < params.muStart ∧ 0 < params.timeLimit ∧ 0 < params.maxIters ∧
      0 < params.itersZ ∧ 0 < params.p ∧ 0 < params.delta ∧ 0 < params.epsilon ∧
      0 < params.maxEvals ∧ 1 < params.tau ∧ 0 < params.ratMin ∧
      params.ratMin ≤ params.ratMax := Iff.rfl
theorem isWellFormed_default (nMax : ℕ) (hn : 1 ≤ nMax) : (default nMax).IsWellFormed :=
  ⟨by norm_num, Real.sqrt_pos.mpr (by exact_mod_cast hn), WithTop.coe_lt_top (0 : ℝ),
    WithTop.coe_lt_top (0 : ℕ), by simp, by norm_num, by norm_num, by norm_num, by simp,
    by norm_num, by norm_num, by norm_num⟩
theorem default_one_mem_ratBand (nMax : ℕ) :
    (default nMax).ratMin < 1 ∧ 1 < (default nMax).ratMax := by simp; norm_num

/-- Penalty parameter update driven by the thresholds and factor stored in `params`. -/
@[expose] noncomputable def penaltyStep (params : AugMixingParams) (μ ratio : ℝ) : ℝ :=
  penaltyUpdate μ ratio params.ratMin params.ratMax params.tau
lemma penaltyStep_def (params : AugMixingParams) (μ ratio : ℝ) : params.penaltyStep μ ratio =
    penaltyUpdate μ ratio params.ratMin params.ratMax params.tau := rfl
@[simp, grind =] lemma penaltyStep_apply (params : AugMixingParams) (μ ratio : ℝ) :
    params.penaltyStep μ ratio = penaltyUpdate μ ratio params.ratMin params.ratMax params.tau := rfl
theorem penaltyStep_pos_of_isWellFormed {params : AugMixingParams} (hp : params.IsWellFormed)
    {μ : ℝ} (hμ : 0 < μ) (ratio : ℝ) : 0 < params.penaltyStep μ ratio :=
  penaltyUpdate_pos hμ (lt_trans zero_lt_one hp.2.2.2.2.2.2.2.2.2.1)
attribute [nolint defsWithUnderscore] tol muStart timeLimit maxIters itersZ scaling shuffling
  doubleSweep p delta epsilon maxEvals tau ratMin ratMax penaltyStep
end AugMixingParams

/-! ### 6. Concrete non-degenerate `Fin 2` witness -/

section Fin2Witness

/-- Concrete non-degenerate `Fin 2` witness for `MixedSdp 2 1 1` with $C = \mathrm{diag}(3, 4)$,
$A_0 = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ ($a_0 = 4$), and
$B_0 = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ ($b_0 = 4$), verifying Slater strict
feasibility, KKT fixed points of `dualEqUpdate`/`dualIneqUpdate`, a collinear contraction step
with `penaltyRatio = 1`, `AugMixingParams.default 2` penalty invariance, and exact
`MixedSdp.scaleSdp` invariance (`‖ā‖₂ = 2 = ‖b̄‖₂`). -/
theorem dualPenaltyScaling_fin2_witness :
    let Cmat : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 3 | 1, 1 => 4 | _, _ => 0
    let Amat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let Bmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
    let C := Matrix.SymmFrobenius.ofIsSymm Cmat (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let A0 := Matrix.SymmFrobenius.ofIsSymm Amat (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let B0 := Matrix.SymmFrobenius.ofIsSymm Bmat (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    let P : MixedSdp 2 1 1 :=
      { C := C, A := fun _ ↦ A0, B := fun _ ↦ B0, a := fun _ ↦ 4, b := fun _ ↦ 4 }
    let Vstar : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun q i ↦ match q, i with | 0, 0 => 2 | _, _ => 0
    let yₐstar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 / 2 : ℝ)
    let y_bstar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 / 2 : ℝ)
    let Vold : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Vnew : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y0 : EuclideanSpace ℝ (Fin 1) := 0
    let cfg := AugMixingParams.default 2
    P.IsPrimalSlater ∧ P.IsDualSlater ∧ cfg.IsWellFormed ∧
      P.IsKktTriple (bmFactor Vstar) yₐstar y_bstar ∧
      dualEqUpdate P yₐstar cfg.p 1 Vstar = yₐstar ∧
      dualIneqUpdate P y_bstar cfg.p 1 Vstar = y_bstar ∧
      (0 : Fin 1) ∈ activeDualIneqSet P Vnew y0 ∧
      penaltyNumSq P Vnew y0 = 8 ∧ penaltyDenSq P Vold Vnew y0 = 8 ∧
      penaltyRatio P Vold Vnew y0 1 = 1 ∧
      cfg.penaltyStep 1 (penaltyRatio P Vold Vnew y0 1) = 1 ∧
      dualEqUpdate P y0 cfg.p 1 Vnew = WithLp.toLp 2 (fun _ ↦ (2 : ℝ)) ∧
      dualIneqUpdate P y0 cfg.p 1 Vnew = WithLp.toLp 2 (fun _ ↦ (2 : ℝ)) ∧
      ‖WithLp.toLp 2 (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew),
        projActive (activeDualIneqSet P Vnew y0)
          (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew)))‖ =
        (1 - (1 + (1 : ℝ))⁻¹) *
          ‖WithLp.toLp 2 (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vold),
            projActive (activeDualIneqSet P Vnew y0)
              (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vold)))‖ ∧
      ‖P.scaledEqRhs‖ = 2 ∧ ‖P.scaledIneqRhs‖ = 2 ∧
      ‖P.scaleSdp.C‖ = 1 ∧ ‖P.scaleSdp.A 0‖ = 1 ∧ ‖P.scaleSdp.B 0‖ = 1 ∧
      P.scaleSdp.IsKktTriple (bmFactor ((Real.sqrt 2)⁻¹ • Vstar))
        (MixedSdp.scaleDualEq (fun i ↦ ‖P.A i‖) ‖P.C‖ yₐstar)
        (MixedSdp.scaleDualIneq (fun j ↦ ‖P.B j‖) ‖P.C‖ y_bstar) := by
  intro Cmat Amat Bmat C A0 B0 P Vstar yₐstar y_bstar Vold Vnew y0 cfg
  have hVs_feas : P.IsBmPrimalFeasible Vstar :=
    ⟨by ext i; fin_cases i; simp [P, A0, Amat, Vstar, Matrix.SymmFrobenius.inner_eq_sum,
        Fin.sum_univ_two]; norm_num,
     fun j ↦ by fin_cases j; simp [P, B0, Bmat, Vstar, Matrix.SymmFrobenius.inner_eq_sum,
        Fin.sum_univ_two]; norm_num⟩
  have hYstar_feas : P.IsDualFeasible yₐstar y_bstar := by
    refine ⟨fun j ↦ by fin_cases j; simp [y_bstar]; norm_num, ProperCone.mem_psdCone_iff.mpr ?_⟩
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    have hZ : (P.dualSlack yₐstar y_bstar).toMatrix = Matrix.vecMulVec v (star v) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [v, P, C, Cmat, A0, Amat, B0, Bmat, yₐstar, y_bstar, Matrix.vecMulVec_apply] <;>
        norm_num
    change (P.dualSlack yₐstar y_bstar).toMatrix.PosSemidef
    rw [hZ]; exact Matrix.posSemidef_vecMulVec_self_star v
  have hkkt : P.IsKktTriple (bmFactor Vstar) yₐstar y_bstar :=
    (P.zero_gap_iff_kkt ((P.bmFactor_mem_primalFeasible_iff Vstar).mpr hVs_feas) hYstar_feas).mp
      (by simp [P, C, Cmat, Vstar, yₐstar, y_bstar, Matrix.SymmFrobenius.inner_eq_sum,
        PiLp.inner_apply, Fin.sum_univ_two]; norm_num)
  have hVnew_eq : ∀ i : Fin 1, (P.eqOp (bmFactor Vnew)).ofLp i = 2 := fun i ↦ by
    rw [Subsingleton.elim i 0]
    simp [P, A0, Amat, Vnew, Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_two]; norm_num
  have hVnew_ineq : ∀ j : Fin 1, (P.ineqOp (bmFactor Vnew)).ofLp j = 2 := fun j ↦ by
    rw [Subsingleton.elim j 0]
    simp [P, B0, Bmat, Vnew, Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_two]; norm_num
  have hbm0 : bmFactor Vold = 0 := by ext i j; simp [Vold]
  have hVold_eq : ∀ i : Fin 1, (P.eqOp (bmFactor Vold)).ofLp i = 0 :=
    fun _ ↦ by rw [hbm0, MixedSdp.eqOp_zero]; simp
  have hVold_ineq : ∀ j : Fin 1, (P.ineqOp (bmFactor Vold)).ofLp j = 0 :=
    fun _ ↦ by rw [hbm0, MixedSdp.ineqOp_zero]; simp
  have h0_mem : (0 : Fin 1) ∈ activeDualIneqSet P Vnew y0 := by
    rw [mem_activeDualIneqSet_iff, hVnew_ineq 0]; left; change (0 : ℝ) ≤ 4 - 2; norm_num
  have hact_univ : activeDualIneqSet P Vnew y0 = Finset.univ := by
    ext j; rw [Subsingleton.elim j 0]; simp [h0_mem]
  have hnum8 : penaltyNumSq P Vnew y0 = 8 := by
    rw [penaltyNumSq_apply, PiLp.norm_sq_eq_of_L2, norm_sq_projActive, hact_univ,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, hVnew_eq, hVnew_ineq]
    change (P.a 0 - 2) ^ 2 + (P.b 0 - 2) ^ 2 = 8; simp [P]; norm_num
  have hden8 : penaltyDenSq P Vold Vnew y0 = 8 := by
    rw [penaltyDenSq_apply, PiLp.norm_sq_eq_of_L2, norm_sq_projActive, hact_univ,
      Fin.sum_univ_one, Fin.sum_univ_one, MixedSdp.eqOp_sub, MixedSdp.ineqOp_sub]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
      hVnew_eq, hVnew_ineq, hVold_eq, hVold_ineq]; norm_num
  have hratio1 : penaltyRatio P Vold Vnew y0 1 = 1 := by
    rw [penaltyRatio_apply, hnum8, hden8, one_mul, div_self (Real.sqrt_pos.mpr (by norm_num)).ne']
  have hcoll_eq : P.eqOp (bmFactor Vnew - bmFactor Vold) =
      (1 : ℝ) • (WithLp.toLp 2 P.a - P.eqOp (bmFactor Vnew)) := by
    ext i; rw [MixedSdp.eqOp_sub]; simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hVnew_eq i, hVold_eq i]; simp [P]; norm_num
  have hcoll_ineq : projActive (activeDualIneqSet P Vnew y0)
        (P.ineqOp (bmFactor Vnew - bmFactor Vold)) = (1 : ℝ) • projActive
        (activeDualIneqSet P Vnew y0) (WithLp.toLp 2 P.b - P.ineqOp (bmFactor Vnew)) := by
    ext ⟨j, hj⟩; rw [projActive_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      projActive_apply, MixedSdp.ineqOp_sub]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, hVnew_ineq j, hVold_ineq j]; simp [P]; norm_num
  have hC_norm : ‖P.C‖ = 5 := norm_eq_of_sq (by norm_num) (by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [P, C, Cmat]; norm_num)
  have hA0_norm : ‖P.A 0‖ = 2 := norm_eq_of_sq (by norm_num) (by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [P, A0, Amat]; norm_num)
  have hB0_norm : ‖P.B 0‖ = 2 := norm_eq_of_sq (by norm_num) (by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [P, B0, Bmat]; norm_num)
  have haBar_norm : ‖P.scaledEqRhs‖ = 2 :=
    norm_eq_of_sq (by norm_num) (by rw [PiLp.norm_sq_eq_of_L2]; simp [P, hA0_norm]; norm_num)
  have hbBar_norm : ‖P.scaledIneqRhs‖ = 2 :=
    norm_eq_of_sq (by norm_num) (by rw [PiLp.norm_sq_eq_of_L2]; simp [P, hB0_norm]; norm_num)
  have hC_ne : P.C ≠ 0 := norm_ne_zero_iff.mp (by rw [hC_norm]; norm_num)
  have hA_ne : ∀ i : Fin 1, P.A i ≠ 0 :=
    fun i ↦ Subsingleton.elim i 0 ▸ norm_ne_zero_iff.mp (by rw [hA0_norm]; norm_num)
  have hB_ne : ∀ j : Fin 1, P.B j ≠ 0 :=
    fun j ↦ Subsingleton.elim j 0 ▸ norm_ne_zero_iff.mp (by rw [hB0_norm]; norm_num)
  refine ⟨?_, ?_, AugMixingParams.isWellFormed_default 2 (by decide), hkkt,
    (dualEqUpdate_eq_self_iff P yₐstar (by simp [cfg]) one_pos Vstar).mpr hVs_feas.1,
    (dualIneqUpdate_eq_self_iff P y_bstar (by simp [cfg]) one_pos hYstar_feas.1 Vstar).mpr
      ⟨hVs_feas.2, hkkt.2.2.2⟩,
    h0_mem, hnum8, hden8, hratio1, ?_, ?_, ?_,
    (residual_contraction_of_collinear P Vold Vnew y0 one_pos zero_le_one
      hcoll_eq hcoll_ineq hratio1).2.2.1,
    haBar_norm, hbBar_norm, MixedSdp.norm_scaleSdp_C hC_ne, MixedSdp.norm_scaleSdp_A (hA_ne 0),
    MixedSdp.norm_scaleSdp_B (hB_ne 0), ?_⟩
  · let Xs := Matrix.SymmFrobenius.ofIsSymm
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (3 : ℝ) else -1)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    have hXs : ∀ i j, Xs.toMatrix i j = if i = j then (3 : ℝ) else -1 := fun _ _ ↦ rfl
    refine ⟨Xs, ProperCone.mem_interior_psdCone_iff.mpr (Matrix.PosDef.of_dotProduct_mulVec_pos
      Xs.isHermitian_toMatrix fun x hx ↦ by
        have hq : star x ⬝ᵥ Xs.toMatrix *ᵥ x = (x 0 - x 1) ^ 2 + 2 * (x 0 ^ 2 + x 1 ^ 2) := by
          simp [dotProduct, mulVec, Fin.sum_univ_two, hXs]; ring
        rw [hq]; nlinarith [fin2_sq_pos hx, sq_nonneg (x 0 - x 1)]),
      by ext i; fin_cases i; simp [P, A0, Amat, Matrix.SymmFrobenius.inner_eq_sum,
        Fin.sum_univ_two, hXs]; norm_num,
      fun j ↦ by fin_cases j; simp [P, B0, Bmat, Matrix.SymmFrobenius.inner_eq_sum,
        Fin.sum_univ_two, hXs]; norm_num⟩
  · let yₐd : EuclideanSpace ℝ (Fin 1) := 0
    let y_bd : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    refine ⟨yₐd, y_bd, fun j ↦ by fin_cases j; simp [y_bd], ProperCone.mem_interior_psdCone_iff.mpr
      (Matrix.PosDef.of_dotProduct_mulVec_pos (P.dualSlack yₐd y_bd).isHermitian_toMatrix
        fun x hx ↦ by
          have hq : star x ⬝ᵥ (P.dualSlack yₐd y_bd).toMatrix *ᵥ x =
              (x 0 + x 1) ^ 2 + x 0 ^ 2 + 2 * x 1 ^ 2 := by
            simp [P, C, Cmat, B0, Bmat, yₐd, y_bd, dotProduct, mulVec, Fin.sum_univ_two]; ring
          rw [hq]; nlinarith [fin2_sq_pos hx, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)])⟩
  · rw [hratio1, AugMixingParams.penaltyStep_apply]
    exact penaltyUpdate_of_mem_Icc (by simp [cfg]; norm_num) (by simp [cfg]; norm_num)
  · ext i; rw [dualEqUpdate_apply, hVnew_eq i]; simp [y0, cfg, P]; norm_num
  · ext j; rw [dualIneqUpdate_apply, hVnew_ineq j]; simp [y0, cfg, P]; norm_num
  · have hbm : bmFactor ((Real.sqrt 2)⁻¹ • Vstar) = (2 : ℝ)⁻¹ • bmFactor Vstar := by
      apply Matrix.SymmFrobenius.toMatrix_injective; ext i j
      simp only [toMatrix_bmFactor_apply, Matrix.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      calc (Real.sqrt 2)⁻¹ * Vstar q i * ((Real.sqrt 2)⁻¹ * Vstar q j)
          = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (Vstar q i * Vstar q j) := by ring
        _ = (2 : ℝ)⁻¹ * (Vstar q i * Vstar q j) := by
            rw [← _root_.mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [hbm]
    exact (P.scaleSdp_isKktTriple_iff hC_ne hA_ne hB_ne (by norm_num) (Or.inr haBar_norm)
      (Or.inr hbBar_norm) (bmFactor Vstar) yₐstar y_bstar).mpr hkkt

end Fin2Witness
attribute [nolint defsWithUnderscore] dualEqUpdate projActive penaltyUpdate MixedSdp.scaleWith
  MixedSdp.scaleDualEq MixedSdp.scaledEqRhs MixedSdp.scaledIneqRhs MixedSdp.scaleSdp shuffledOrder
end Papers.arxiv_2507_20386
