module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyi Huang, Xianchao Xiu, "Federated
   Structured Sparse PCA for Anomaly Detection in IoT Networks", arXiv:2503.23981 (v3),
   https://arxiv.org/abs/2503.23981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23981.Model
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Federated Structured Sparse PCA (FedSSP): PAM Subproblems and Convergence

Formalization under standard Lean axioms of the proximal alternating minimization (PAM)
subproblem solutions and descent convergence analysis from Section 2 (Subsections 2.2–2.4 and
Algorithm 1) of Chenyi Huang and Xianchao Xiu, *"Federated Structured Sparse PCA for Anomaly
Detection in IoT Networks"* (`arXiv:2503.23981v3`).

## Main declarations

- **Subsection 2.2 ($U_t$-subproblem and scalar $\ell_q$ proximal characterization)**:
  `uSubproblemObj`, `uSubproblemObj_def`, `uSubproblemCenter`, `uSubproblemCenter_def`,
  `scalarLqProxSelect`, `scalarLqProxSelect_def`, `uSubproblemUpdate`, `uSubproblemUpdate_def`,
  `scalarLqProxSelect_mem`, `lemma1_prox_iff`, `lemma1_threshold_exponent_witness`,
  `uSubproblemObj_eq_fedSSPLocalPenaltyObj_sub`, `uSubproblemObj_eq_scaled_prox`,
  `isMinOn_uSubproblem_of_mem`, `isMinOn_uSubproblemUpdate`.
- **Subsection 2.3 ($V_t$-subproblem and row-wise $\ell_{2,p}$ proximal update)**:
  `vSubproblemObj`, `vSubproblemObj_def`, `vSubproblemCenter`, `vSubproblemCenter_def`,
  `vSubproblemUpdate`, `vSubproblemUpdate_def`, `vSubproblemObj_eq_fedSSPLocalPenaltyObj_sub`,
  `vSubproblemObj_eq_scaled_prox`, `isMinOn_vSubproblem_of_mem`, `isMinOn_vSubproblemUpdate`.
- **Subsection 2.4 ($Z$-subproblem closed-form unique global minimizer)**:
  `zSubproblemObj`, `zSubproblemObj_def`, `zSubproblemUpdate`, `zSubproblemUpdate_def`,
  `zSubproblemObj_eq_fedSSPPenaltyObj_sub`, `zSubproblemObj_eq_min_add_sq`,
  `isMinOn_zSubproblemUpdate`, `existsUnique_isMinOn_zSubproblem`.
- **Algorithm 1 (PAM iteration, existence, sufficient decrease, and step-norm convergence)**:
  `IsPAMStep`, `isPAMStep_iff`, `exists_isPAMStep`, `exists_pamSequence`,
  `pamStep_sufficient_decrease`, `pamSequence_antitone_and_summable`.

## Source correspondence

Anchored to `FedSSP.tex` (`arXiv:2503.23981v3`):

- **Subsection 2.2**: $U_t$-subproblem objective (`uSubproblemObj`), proximal center
  (`uSubproblemCenter`), scalar $\ell_q$ proximal characterization (`lemma1_prox_iff`),
  deterministic threshold selection (`scalarLqProxSelect`), and global optimality of
  `uSubproblemUpdate` (`isMinOn_uSubproblemUpdate`).
- **Subsection 2.3**: $V_t$-subproblem objective (`vSubproblemObj`), proximal center
  (`vSubproblemCenter`), row-wise $\ell_{2,p}$ radial shrinkage (`vSubproblemUpdate`), and global
  optimality (`isMinOn_vSubproblem_of_mem`, `isMinOn_vSubproblemUpdate`).
- **Subsection 2.4**: $Z$-subproblem quadratic objective (`zSubproblemObj`), closed-form
  consensus average (`zSubproblemUpdate`), strong convexity identity
  (`zSubproblemObj_eq_min_add_sq`), and unique global minimizer
  (`existsUnique_isMinOn_zSubproblem`).
- **Algorithm 1**: four-block PAM optimality predicate (`IsPAMStep`), one-step and sequence
  existence (`exists_isPAMStep`, `exists_pamSequence`), sufficient decrease
  (`pamStep_sufficient_decrease`), objective monotonicity, squared-step summability, and
  step-norm convergence to zero (`pamSequence_antitone_and_summable`).

## Formalization notes

- **Subsection 2.2 (threshold exponent in Lemma 2.1 of `arXiv:2503.23981v3`)**: The compiled
  source writes $\kappa(\lambda, q) = (2 - q)\lambda^{1/(2-q)}(2(1-q))^{(q+1)/(q-2)}$ in the
  threshold formula, whereas equating the scalar proximal objective at $0$ and
  $c(\lambda, q) = (2\lambda(1-q))^{1/(2-q)}$ yields exponent $(1 - q)/(q - 2)$
  (`Optimization.nonconvexLqThreshold`, verified at $\lambda = 1, q = 1/3$ in
  `lemma1_threshold_exponent_witness`). Furthermore, at $|a| = \kappa(\lambda, q)$ the minimizer
  set $\{0, \mathrm{sgn}(a)c(\lambda, q)\}$ is two-valued and for $q \in (0, 1)$ the stationary
  equation has two positive roots; `lemma1_prox_iff` and `scalarLqProxSelect` formalize the exact
  set-valued characterization and upper-root selection.
-/

@[expose] public section

namespace Papers.arxiv_2503_23981

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

private lemma frobenius_quad_add_quad_eq {d m : ℕ} {a b : ℝ} (hab : a + b ≠ 0)
    (X Y Z : Matrix (Fin d) (Fin m) ℝ) :
    (a / 2) * ‖X - Y‖ ^ 2 + (b / 2) * ‖X - Z‖ ^ 2 =
      ((a + b) / 2) * ‖X - ((a / (a + b)) • Y + (b / (a + b)) • Z)‖ ^ 2 +
        (a * b / (2 * (a + b))) * ‖Y - Z‖ ^ 2 := by
  set C : Matrix (Fin d) (Fin m) ℝ := (a / (a + b)) • Y + (b / (a + b)) • Z
  have hC_in : ∀ W : Matrix (Fin d) (Fin m) ℝ,
      ⟪W, C⟫_ℝ = (a / (a + b)) * ⟪W, Y⟫_ℝ + (b / (a + b)) * ⟪W, Z⟫_ℝ := fun W ↦ by
    rw [inner_add_right, real_inner_comm ((a / (a + b)) • Y) W,
      Matrix.frobenius_inner_smul_left, real_inner_comm W Y,
      real_inner_comm ((b / (a + b)) • Z) W, Matrix.frobenius_inner_smul_left,
      real_inner_comm W Z]
    simp only [starRingEnd_apply, star_trivial]
  have hC_sq : ‖C‖ ^ 2 =
      (a / (a + b)) ^ 2 * ‖Y‖ ^ 2 +
        2 * (a * b / (a + b) ^ 2) * ⟪Y, Z⟫_ℝ +
        (b / (a + b)) ^ 2 * ‖Z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq C, hC_in C, real_inner_comm Y C, hC_in Y,
      real_inner_comm Z C, hC_in Z, real_inner_self_eq_norm_sq Y,
      real_inner_self_eq_norm_sq Z, real_inner_comm Z Y]
    field_simp [hab]
    ring
  simp_rw [norm_sub_sq_real]
  rw [hC_in X, hC_sq]
  field_simp [hab]
  ring

private lemma eq_of_frobenius_norm_eq_zero {d m : ℕ} {A B : Matrix (Fin d) (Fin m) ℝ}
    (h : ‖A - B‖ = 0) : A = B := by
  have h1 : ‖A - B‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin m, (A i j - B i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply]
    ring
  have hsq : ∑ i : Fin d, ∑ j : Fin m, (A i j - B i j) ^ 2 = 0 := by
    rw [← h1, h, zero_pow two_ne_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _] at hsq
  ext i j
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (hsq i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)

/-! ### 1. $U_t$-subproblem and scalar $\ell_q$ proximal update -/

section USubproblem

/-- Proximal alternating minimization $U_t$-subproblem objective:
$\lambda_2 \|U\|_q^q + \frac{\beta_1}{2} \|U - W_{k+1}\|_{\mathrm{F}}^2 +
\frac{\tau_2}{2} \|U - U_k\|_{\mathrm{F}}^2$. -/
noncomputable def uSubproblemObj {d m : ℕ} (lam2 q beta1 tau2 : ℝ)
    (Wk1 Uk U : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  lam2 * U.nonconvexEntryLqPenalty q +
    (beta1 / 2) * ‖U - Wk1‖ ^ 2 + (tau2 / 2) * ‖U - Uk‖ ^ 2

/-- Definitional unfolding of `uSubproblemObj`. -/
theorem uSubproblemObj_def {d m : ℕ} (lam2 q beta1 tau2 : ℝ)
    (Wk1 Uk U : Matrix (Fin d) (Fin m) ℝ) :
    uSubproblemObj lam2 q beta1 tau2 Wk1 Uk U =
      lam2 * U.nonconvexEntryLqPenalty q +
        (beta1 / 2) * ‖U - Wk1‖ ^ 2 + (tau2 / 2) * ‖U - Uk‖ ^ 2 := rfl

/-- Proximal center matrix $\frac{\beta_1}{\beta_1 + \tau_2} W_{k+1} +
\frac{\tau_2}{\beta_1 + \tau_2} U_k$ for the $U_t$-subproblem. -/
noncomputable def uSubproblemCenter {d m : ℕ} (beta1 tau2 : ℝ)
    (Wk1 Uk : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  (beta1 / (beta1 + tau2)) • Wk1 + (tau2 / (beta1 + tau2)) • Uk

/-- Definitional unfolding of `uSubproblemCenter`. -/
theorem uSubproblemCenter_def {d m : ℕ} (beta1 tau2 : ℝ)
    (Wk1 Uk : Matrix (Fin d) (Fin m) ℝ) :
    uSubproblemCenter beta1 tau2 Wk1 Uk =
      (beta1 / (beta1 + tau2)) • Wk1 + (tau2 / (beta1 + tau2)) • Uk := rfl

/-- Deterministic scalar selection from the nonconvex $\ell_q$ proximal minimizer set,
selecting $\mathrm{sgn}(a) c(\lambda, q)$ at the threshold $|a| = \kappa(\lambda, q)$. -/
noncomputable def scalarLqProxSelect (lam q a : ℝ) : ℝ :=
  if |a| < Optimization.nonconvexLqThreshold lam q then 0
  else if |a| = Optimization.nonconvexLqThreshold lam q then
    Real.sign a * Optimization.nonconvexLqJumpValue lam q
  else Real.sign a * Optimization.nonconvexLqStationaryRoot lam q |a|

/-- Definitional unfolding of `scalarLqProxSelect`. -/
theorem scalarLqProxSelect_def (lam q a : ℝ) :
    scalarLqProxSelect lam q a =
      if |a| < Optimization.nonconvexLqThreshold lam q then 0
      else if |a| = Optimization.nonconvexLqThreshold lam q then
        Real.sign a * Optimization.nonconvexLqJumpValue lam q
      else Real.sign a * Optimization.nonconvexLqStationaryRoot lam q |a| := rfl

/-- Closed-form entrywise update matrix for the $U_t$-subproblem. -/
noncomputable def uSubproblemUpdate {d m : ℕ} (lam2 q beta1 tau2 : ℝ)
    (Wk1 Uk : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    scalarLqProxSelect (lam2 / (beta1 + tau2)) q (uSubproblemCenter beta1 tau2 Wk1 Uk i j)

/-- Definitional unfolding of `uSubproblemUpdate`. -/
theorem uSubproblemUpdate_def {d m : ℕ} (lam2 q beta1 tau2 : ℝ)
    (Wk1 Uk : Matrix (Fin d) (Fin m) ℝ) :
    uSubproblemUpdate lam2 q beta1 tau2 Wk1 Uk =
      Matrix.of fun i j ↦
        scalarLqProxSelect (lam2 / (beta1 + tau2)) q
          (uSubproblemCenter beta1 tau2 Wk1 Uk i j) := rfl

/-- For `0 < lam` and `0 ≤ q < 1`, `scalarLqProxSelect lam q a` belongs to
`Optimization.nonconvexLqProxSet lam q a`. -/
theorem scalarLqProxSelect_mem {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (a : ℝ) :
    scalarLqProxSelect lam q a ∈ Optimization.nonconvexLqProxSet lam q a := by
  rw [Optimization.mem_nonconvexLqProxSet_iff hlam hq0 hq1, scalarLqProxSelect_def]
  split_ifs
  · rfl
  · exact Or.inr rfl
  · rfl

/-- Three-regime characterization of global minimizers for the scalar nonconvex $\ell_q$
($0 \le q < 1$) proximal operator. -/
theorem lemma1_prox_iff {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (a x : ℝ) :
    x ∈ Optimization.nonconvexLqProxSet lam q a ↔
      if |a| < Optimization.nonconvexLqThreshold lam q then x = 0
      else if |a| = Optimization.nonconvexLqThreshold lam q then
        x = 0 ∨ x = Real.sign a * Optimization.nonconvexLqJumpValue lam q
      else x = Real.sign a * Optimization.nonconvexLqStationaryRoot lam q |a| :=
  Optimization.mem_nonconvexLqProxSet_iff hlam hq0 hq1 a x

/-- Witness at `lam = 1`, `q = 1 / 3` separating the threshold exponent `(1 - q) / (q - 2)`
from `(q + 1) / (q - 2)`: at the value given by `(q + 1) / (q - 2)`, `0` is the unique
global minimizer and the nonzero jump candidate is strictly suboptimal. -/
theorem lemma1_threshold_exponent_witness :
    let aWrong : ℝ :=
      (2 - (1 / 3 : ℝ)) * (1 : ℝ) ^ (1 / (2 - (1 / 3 : ℝ))) *
        (2 * (1 - (1 / 3 : ℝ))) ^ (((1 / 3 : ℝ) + 1) / ((1 / 3 : ℝ) - 2))
    aWrong < Optimization.nonconvexLqThreshold 1 (1 / 3) ∧
      Real.sign aWrong * Optimization.nonconvexLqJumpValue 1 (1 / 3) ∉
        Optimization.nonconvexLqProxSet 1 (1 / 3) aWrong := by
  intro aWrong
  have hlt : aWrong < Optimization.nonconvexLqThreshold 1 (1 / 3) := by
    rw [Optimization.nonconvexLqThreshold_def]
    have haW : aWrong = (5 / 3 : ℝ) * (4 / 3 : ℝ) ^ (-4 / 5 : ℝ) := by
      simp only [aWrong, Real.one_rpow, mul_one]; norm_num
    have hkap : (2 - (1 / 3 : ℝ)) * (1 : ℝ) ^ (1 / (2 - (1 / 3 : ℝ))) *
        (2 * (1 - (1 / 3 : ℝ))) ^ ((1 - (1 / 3 : ℝ)) / ((1 / 3 : ℝ) - 2)) =
        (5 / 3 : ℝ) * (4 / 3 : ℝ) ^ (-2 / 5 : ℝ) := by
      rw [Real.one_rpow, mul_one]; norm_num
    rw [haW, hkap]
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)) (by norm_num)
  refine ⟨hlt, fun hmem ↦ ?_⟩
  have ha_pos : 0 < aWrong := by positivity
  have habs : |aWrong| < Optimization.nonconvexLqThreshold 1 (1 / 3) := by
    rwa [abs_of_pos ha_pos]
  rw [lemma1_prox_iff zero_lt_one (by norm_num) (by norm_num)] at hmem
  simp only [habs, ↓reduceIte, Real.sign_of_pos ha_pos, one_mul] at hmem
  exact (Optimization.nonconvexLqJumpValue_pos zero_lt_one (by norm_num)).ne' hmem

/-- Relation between `uSubproblemObj` and `fedSSPLocalPenaltyObj` up to $U$-independent
terms. -/
theorem uSubproblemObj_eq_fedSSPLocalPenaltyObj_sub {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ) (lam1 lam2 p q beta1 beta2 beta3 tau2 : ℝ)
    (Wk1 Uk Vk Z U : Matrix (Fin d) (Fin m) ℝ) :
    uSubproblemObj lam2 q beta1 tau2 Wk1 Uk U =
      fedSSPLocalPenaltyObj Xt lam1 lam2 p q beta1 beta2 beta3 Wk1 U Vk Z +
        (tau2 / 2) * ‖U - Uk‖ ^ 2 -
        (‖(1 - Wk1 * Wk1ᵀ) * Xt‖ ^ 2 + lam1 * Vk.nonconvexRowL2pPenalty p +
          (beta2 / 2) * ‖Wk1 - Vk‖ ^ 2 + (beta3 / 2) * ‖Wk1 - Z‖ ^ 2) := by
  rw [uSubproblemObj_def, fedSSPLocalPenaltyObj_def, norm_sub_rev Wk1 U]
  ring

/-- Completing-the-square equivalence reducing `uSubproblemObj` to the canonical matrix
$\ell_q$ proximal objective centered at `uSubproblemCenter`. -/
theorem uSubproblemObj_eq_scaled_prox {d m : ℕ} (lam2 q : ℝ) {beta1 tau2 : ℝ}
    (hbt : beta1 + tau2 ≠ 0) (Wk1 Uk U : Matrix (Fin d) (Fin m) ℝ) :
    uSubproblemObj lam2 q beta1 tau2 Wk1 Uk U =
      (beta1 + tau2) * ((lam2 / (beta1 + tau2)) * U.nonconvexEntryLqPenalty q +
        (1 / 2 : ℝ) * ‖U - uSubproblemCenter beta1 tau2 Wk1 Uk‖ ^ 2) +
        (beta1 * tau2 / (2 * (beta1 + tau2))) * ‖Wk1 - Uk‖ ^ 2 := by
  rw [uSubproblemObj_def, uSubproblemCenter_def, add_assoc,
    frobenius_quad_add_quad_eq hbt U Wk1 Uk]
  field_simp [hbt]
  ring

/-- Any matrix whose entries lie in the scalar $\ell_q$ proximal minimizer sets centered at
`uSubproblemCenter` globally minimizes `uSubproblemObj`. -/
theorem isMinOn_uSubproblem_of_mem {d m : ℕ} (lam2 q : ℝ) {beta1 tau2 : ℝ}
    (hbt : 0 < beta1 + tau2) (Wk1 Uk U : Matrix (Fin d) (Fin m) ℝ)
    (hU : ∀ i j, U i j ∈ Optimization.nonconvexLqProxSet (lam2 / (beta1 + tau2)) q
      (uSubproblemCenter beta1 tau2 Wk1 Uk i j)) :
    IsMinOn (uSubproblemObj lam2 q beta1 tau2 Wk1 Uk) Set.univ U := by
  have hmin := Matrix.isMinOn_nonconvexEntryLqProxObj_of_mem
    (uSubproblemCenter beta1 tau2 Wk1 Uk) U hU
  rw [isMinOn_univ_iff] at hmin ⊢
  intro W
  rw [uSubproblemObj_eq_scaled_prox lam2 q hbt.ne' Wk1 Uk U,
    uSubproblemObj_eq_scaled_prox lam2 q hbt.ne' Wk1 Uk W]
  exact add_le_add (mul_le_mul_of_nonneg_left (hmin W) hbt.le) le_rfl

/-- Global optimality of `uSubproblemUpdate` for `uSubproblemObj`. -/
theorem isMinOn_uSubproblemUpdate {d m : ℕ} {lam2 q beta1 tau2 : ℝ}
    (hlam2 : 0 < lam2) (hq0 : 0 ≤ q) (hq1 : q < 1) (hbt : 0 < beta1 + tau2)
    (Wk1 Uk : Matrix (Fin d) (Fin m) ℝ) :
    IsMinOn (uSubproblemObj lam2 q beta1 tau2 Wk1 Uk) Set.univ
      (uSubproblemUpdate lam2 q beta1 tau2 Wk1 Uk) := by
  rw [uSubproblemUpdate_def]
  exact isMinOn_uSubproblem_of_mem lam2 q hbt Wk1 Uk _
    fun i j ↦ scalarLqProxSelect_mem (div_pos hlam2 hbt) hq0 hq1 _

end USubproblem

/-! ### 2. $V_t$-subproblem and row-wise $\ell_{2,p}$ proximal update -/

section VSubproblem

/-- Proximal alternating minimization $V_t$-subproblem objective:
$\lambda_1 \|V\|_{2,p}^p + \frac{\beta_2}{2} \|V - W_{k+1}\|_{\mathrm{F}}^2 +
\frac{\tau_3}{2} \|V - V_k\|_{\mathrm{F}}^2$. -/
noncomputable def vSubproblemObj {d m : ℕ} (lam1 p beta2 tau3 : ℝ)
    (Wk1 Vk V : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  lam1 * V.nonconvexRowL2pPenalty p +
    (beta2 / 2) * ‖V - Wk1‖ ^ 2 + (tau3 / 2) * ‖V - Vk‖ ^ 2

/-- Definitional unfolding of `vSubproblemObj`. -/
theorem vSubproblemObj_def {d m : ℕ} (lam1 p beta2 tau3 : ℝ)
    (Wk1 Vk V : Matrix (Fin d) (Fin m) ℝ) :
    vSubproblemObj lam1 p beta2 tau3 Wk1 Vk V =
      lam1 * V.nonconvexRowL2pPenalty p +
        (beta2 / 2) * ‖V - Wk1‖ ^ 2 + (tau3 / 2) * ‖V - Vk‖ ^ 2 := rfl

/-- Proximal center matrix $\frac{\beta_2}{\beta_2 + \tau_3} W_{k+1} +
\frac{\tau_3}{\beta_2 + \tau_3} V_k$ for the $V_t$-subproblem. -/
noncomputable def vSubproblemCenter {d m : ℕ} (beta2 tau3 : ℝ)
    (Wk1 Vk : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  (beta2 / (beta2 + tau3)) • Wk1 + (tau3 / (beta2 + tau3)) • Vk

/-- Definitional unfolding of `vSubproblemCenter`. -/
theorem vSubproblemCenter_def {d m : ℕ} (beta2 tau3 : ℝ)
    (Wk1 Vk : Matrix (Fin d) (Fin m) ℝ) :
    vSubproblemCenter beta2 tau3 Wk1 Vk =
      (beta2 / (beta2 + tau3)) • Wk1 + (tau3 / (beta2 + tau3)) • Vk := rfl

/-- Closed-form row-wise radial shrinkage update for the $V_t$-subproblem. -/
noncomputable def vSubproblemUpdate {d m : ℕ} (lam1 p beta2 tau3 : ℝ)
    (Wk1 Vk : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  let B := vSubproblemCenter beta2 tau3 Wk1 Vk
  let rho := lam1 / (beta2 + tau3)
  Matrix.of fun i ↦
    if B i = 0 then 0 else (scalarLqProxSelect rho p (B.rowL2Norm i) / B.rowL2Norm i) • B i

/-- Definitional unfolding of `vSubproblemUpdate`. -/
theorem vSubproblemUpdate_def {d m : ℕ} (lam1 p beta2 tau3 : ℝ)
    (Wk1 Vk : Matrix (Fin d) (Fin m) ℝ) :
    vSubproblemUpdate lam1 p beta2 tau3 Wk1 Vk =
      let B := vSubproblemCenter beta2 tau3 Wk1 Vk
      let rho := lam1 / (beta2 + tau3)
      Matrix.of fun i ↦
        if B i = 0 then 0
        else (scalarLqProxSelect rho p (B.rowL2Norm i) / B.rowL2Norm i) • B i := rfl

/-- Relation between `vSubproblemObj` and `fedSSPLocalPenaltyObj` up to $V$-independent
terms. -/
theorem vSubproblemObj_eq_fedSSPLocalPenaltyObj_sub {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ) (lam1 lam2 p q beta1 beta2 beta3 tau3 : ℝ)
    (Wk1 Uk1 Vk Z V : Matrix (Fin d) (Fin m) ℝ) :
    vSubproblemObj lam1 p beta2 tau3 Wk1 Vk V =
      fedSSPLocalPenaltyObj Xt lam1 lam2 p q beta1 beta2 beta3 Wk1 Uk1 V Z +
        (tau3 / 2) * ‖V - Vk‖ ^ 2 -
        (‖(1 - Wk1 * Wk1ᵀ) * Xt‖ ^ 2 + lam2 * Uk1.nonconvexEntryLqPenalty q +
          (beta1 / 2) * ‖Wk1 - Uk1‖ ^ 2 + (beta3 / 2) * ‖Wk1 - Z‖ ^ 2) := by
  rw [vSubproblemObj_def, fedSSPLocalPenaltyObj_def, norm_sub_rev Wk1 V]
  ring

/-- Completing-the-square equivalence reducing `vSubproblemObj` to the canonical matrix
row-wise $\ell_{2,p}$ proximal objective centered at `vSubproblemCenter`. -/
theorem vSubproblemObj_eq_scaled_prox {d m : ℕ} (lam1 p : ℝ) {beta2 tau3 : ℝ}
    (hbt : beta2 + tau3 ≠ 0) (Wk1 Vk V : Matrix (Fin d) (Fin m) ℝ) :
    vSubproblemObj lam1 p beta2 tau3 Wk1 Vk V =
      (beta2 + tau3) * ((lam1 / (beta2 + tau3)) * V.nonconvexRowL2pPenalty p +
        (1 / 2 : ℝ) * ‖V - vSubproblemCenter beta2 tau3 Wk1 Vk‖ ^ 2) +
        (beta2 * tau3 / (2 * (beta2 + tau3))) * ‖Wk1 - Vk‖ ^ 2 := by
  rw [vSubproblemObj_def, vSubproblemCenter_def, add_assoc,
    frobenius_quad_add_quad_eq hbt V Wk1 Vk]
  field_simp [hbt]
  ring

/-- Global optimality for `vSubproblemObj` of any row-wise radial shrinkage matrix built from
scalar proximal minimizers of the row $\ell_2$ norms of `vSubproblemCenter`. -/
theorem isMinOn_vSubproblem_of_mem {d m : ℕ} {lam1 p beta2 tau3 : ℝ}
    (hlam1 : 0 < lam1) (hp0 : 0 ≤ p) (hp1 : p < 1) (hbt : 0 < beta2 + tau3)
    (Wk1 Vk : Matrix (Fin d) (Fin m) ℝ) (r : Fin d → ℝ)
    (hr : ∀ i, r i ∈ Optimization.nonconvexLqProxSet (lam1 / (beta2 + tau3)) p
      ((vSubproblemCenter beta2 tau3 Wk1 Vk).rowL2Norm i)) :
    let B := vSubproblemCenter beta2 tau3 Wk1 Vk
    IsMinOn (vSubproblemObj lam1 p beta2 tau3 Wk1 Vk) Set.univ
      (Matrix.of fun i ↦ if B i = 0 then 0 else (r i / B.rowL2Norm i) • B i) := by
  intro B
  let dec : ∀ i, Decidable (B i = 0) := fun i ↦ inferInstance
  have hmin := @Matrix.isMinOn_nonconvexRowL2pProxObj_of_mem
    (Fin d) (Fin m) _ _ (lam1 / (beta2 + tau3)) p (div_pos hlam1 hbt) hp0 hp1 B r hr dec
  rw [isMinOn_univ_iff] at hmin ⊢
  intro W
  rw [vSubproblemObj_eq_scaled_prox lam1 p hbt.ne' Wk1 Vk _,
    vSubproblemObj_eq_scaled_prox lam1 p hbt.ne' Wk1 Vk W]
  exact add_le_add (mul_le_mul_of_nonneg_left (hmin W) hbt.le) le_rfl

/-- Global optimality of `vSubproblemUpdate` for `vSubproblemObj`. -/
theorem isMinOn_vSubproblemUpdate {d m : ℕ} {lam1 p beta2 tau3 : ℝ}
    (hlam1 : 0 < lam1) (hp0 : 0 ≤ p) (hp1 : p < 1) (hbt : 0 < beta2 + tau3)
    (Wk1 Vk : Matrix (Fin d) (Fin m) ℝ) :
    IsMinOn (vSubproblemObj lam1 p beta2 tau3 Wk1 Vk) Set.univ
      (vSubproblemUpdate lam1 p beta2 tau3 Wk1 Vk) := by
  rw [vSubproblemUpdate_def]
  exact isMinOn_vSubproblem_of_mem hlam1 hp0 hp1 hbt Wk1 Vk _
    fun i ↦ scalarLqProxSelect_mem (div_pos hlam1 hbt) hp0 hp1 _

end VSubproblem

/-! ### 3. $Z$-subproblem closed-form unique global minimizer -/

section ZSubproblem

/-- Proximal alternating minimization $Z$-subproblem objective:
$\sum_{t=1}^N \frac{\beta_3}{2} \|Z - W_t^{k+1}\|_{\mathrm{F}}^2 +
\frac{\tau_4}{2} \|Z - Z^k\|_{\mathrm{F}}^2$. -/
noncomputable def zSubproblemObj {N d m : ℕ} (beta3 tau4 : ℝ)
    (Wk1 : Fin N → Matrix (Fin d) (Fin m) ℝ) (Zk Z : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ∑ t : Fin N, (beta3 / 2) * ‖Z - Wk1 t‖ ^ 2 + (tau4 / 2) * ‖Z - Zk‖ ^ 2

/-- Definitional unfolding of `zSubproblemObj`. -/
theorem zSubproblemObj_def {N d m : ℕ} (beta3 tau4 : ℝ)
    (Wk1 : Fin N → Matrix (Fin d) (Fin m) ℝ) (Zk Z : Matrix (Fin d) (Fin m) ℝ) :
    zSubproblemObj beta3 tau4 Wk1 Zk Z =
      ∑ t : Fin N, (beta3 / 2) * ‖Z - Wk1 t‖ ^ 2 + (tau4 / 2) * ‖Z - Zk‖ ^ 2 := rfl

/-- Closed-form consensus average update for the $Z$-subproblem:
$\frac{1}{N \beta_3 + \tau_4} \bigl(\sum_{t=1}^N \beta_3 W_t^{k+1} + \tau_4 Z^k\bigr)$. -/
noncomputable def zSubproblemUpdate {N d m : ℕ} (beta3 tau4 : ℝ)
    (Wk1 : Fin N → Matrix (Fin d) (Fin m) ℝ) (Zk : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  ((N : ℝ) * beta3 + tau4)⁻¹ • (∑ t : Fin N, beta3 • Wk1 t + tau4 • Zk)

/-- Definitional unfolding of `zSubproblemUpdate`. -/
theorem zSubproblemUpdate_def {N d m : ℕ} (beta3 tau4 : ℝ)
    (Wk1 : Fin N → Matrix (Fin d) (Fin m) ℝ) (Zk : Matrix (Fin d) (Fin m) ℝ) :
    zSubproblemUpdate beta3 tau4 Wk1 Zk =
      ((N : ℝ) * beta3 + tau4)⁻¹ • (∑ t : Fin N, beta3 • Wk1 t + tau4 • Zk) := rfl

/-- Relation between `zSubproblemObj` and `fedSSPPenaltyObj` up to $Z$-independent terms. -/
theorem zSubproblemObj_eq_fedSSPPenaltyObj_sub {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ) (lam1 lam2 p q beta1 beta2 beta3 tau4 : ℝ)
    (Wk1 Uk1 Vk1 : Fin N → Matrix (Fin d) (Fin m) ℝ) (Zk Z : Matrix (Fin d) (Fin m) ℝ) :
    zSubproblemObj beta3 tau4 Wk1 Zk Z =
      fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 Wk1 Uk1 Vk1 Z +
        (tau4 / 2) * ‖Z - Zk‖ ^ 2 -
        ∑ t : Fin N, (‖(1 - Wk1 t * (Wk1 t)ᵀ) * X t‖ ^ 2 +
          lam1 * (Vk1 t).nonconvexRowL2pPenalty p + lam2 * (Uk1 t).nonconvexEntryLqPenalty q +
          (beta1 / 2) * ‖Wk1 t - Uk1 t‖ ^ 2 + (beta2 / 2) * ‖Wk1 t - Vk1 t‖ ^ 2) := by
  rw [zSubproblemObj_def, fedSSPPenaltyObj_def]
  simp_rw [fedSSPLocalPenaltyObj_def, norm_sub_rev (Wk1 _) Z, Finset.sum_add_distrib]
  ring

private lemma norm_sub_sq_gap {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w : E) :
    ‖u - w‖ ^ 2 - ‖v - w‖ ^ 2 = ‖u - v‖ ^ 2 + 2 * ⟪u - v, v - w⟫_ℝ := by
  have h : u - w = (u - v) + (v - w) := by abel
  rw [h, norm_add_sq_real]
  ring

/-- Quadratic strong-convexity expansion of `zSubproblemObj` around `zSubproblemUpdate`. -/
theorem zSubproblemObj_eq_min_add_sq {N d m : ℕ} {beta3 tau4 : ℝ}
    (hbt : (N : ℝ) * beta3 + tau4 ≠ 0)
    (Wk1 : Fin N → Matrix (Fin d) (Fin m) ℝ) (Zk Z : Matrix (Fin d) (Fin m) ℝ) :
    zSubproblemObj beta3 tau4 Wk1 Zk Z =
      zSubproblemObj beta3 tau4 Wk1 Zk (zSubproblemUpdate beta3 tau4 Wk1 Zk) +
        (((N : ℝ) * beta3 + tau4) / 2) *
          ‖Z - zSubproblemUpdate beta3 tau4 Wk1 Zk‖ ^ 2 := by
  set Zs := zSubproblemUpdate beta3 tau4 Wk1 Zk
  set c : ℝ := (N : ℝ) * beta3 + tau4
  have hc_smul : c • Zs = ∑ t : Fin N, beta3 • Wk1 t + tau4 • Zk := by
    change c • zSubproblemUpdate beta3 tau4 Wk1 Zk = _
    rw [zSubproblemUpdate_def, smul_smul, mul_inv_cancel₀ hbt, one_smul]
  have hgrad : ∑ t : Fin N, beta3 • (Zs - Wk1 t) + tau4 • (Zs - Zk) = 0 := by
    have hsum : ∑ t : Fin N, beta3 • (Zs - Wk1 t) =
        ((N : ℝ) * beta3) • Zs - ∑ t : Fin N, beta3 • Wk1 t := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [hsum, smul_sub]
    have hcomb : ((N : ℝ) * beta3) • Zs - ∑ t : Fin N, beta3 • Wk1 t +
        (tau4 • Zs - tau4 • Zk) = c • Zs - (∑ t : Fin N, beta3 • Wk1 t + tau4 • Zk) := by
      change ((N : ℝ) * beta3) • Zs - ∑ t : Fin N, beta3 • Wk1 t + (tau4 • Zs - tau4 • Zk) =
        ((N : ℝ) * beta3 + tau4) • Zs - (∑ t : Fin N, beta3 • Wk1 t + tau4 • Zk)
      rw [add_smul]
      abel
    rw [hcomb, hc_smul, sub_self]
  have hterm : ∀ W : Matrix (Fin d) (Fin m) ℝ, ∀ a : ℝ,
      (a / 2) * ‖Z - W‖ ^ 2 - (a / 2) * ‖Zs - W‖ ^ 2 =
        (a / 2) * ‖Z - Zs‖ ^ 2 + ⟪Z - Zs, a • (Zs - W)⟫_ℝ := fun W a ↦ by
    have hsm : ⟪Z - Zs, a • (Zs - W)⟫_ℝ = a * ⟪Z - Zs, Zs - W⟫_ℝ := by
      rw [real_inner_comm, Matrix.frobenius_inner_smul_left, real_inner_comm]
      simp only [starRingEnd_apply, star_trivial]
    rw [← mul_sub, norm_sub_sq_gap Z Zs W, hsm]
    ring
  have hdiff : zSubproblemObj beta3 tau4 Wk1 Zk Z - zSubproblemObj beta3 tau4 Wk1 Zk Zs =
      (c / 2) * ‖Z - Zs‖ ^ 2 := by
    rw [zSubproblemObj_def, zSubproblemObj_def, ← sub_add_sub_comm, ← Finset.sum_sub_distrib]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsum_in : ⟪Z - Zs, ∑ t : Fin N, beta3 • (Zs - Wk1 t)⟫_ℝ =
        ∑ t : Fin N, ⟪Z - Zs, beta3 • (Zs - Wk1 t)⟫_ℝ := by
      refine Finset.induction_on Finset.univ (by simp) fun a s has ih ↦ ?_
      simp only [Finset.sum_insert has, inner_add_right, ih]
    have hin : ∑ t : Fin N, ⟪Z - Zs, beta3 • (Zs - Wk1 t)⟫_ℝ +
        ⟪Z - Zs, tau4 • (Zs - Zk)⟫_ℝ = 0 := by
      rw [← hsum_in, ← inner_add_right, hgrad, inner_zero_right]
    have hcoeff : (N : ℝ) * ((beta3 / 2) * ‖Z - Zs‖ ^ 2) + (tau4 / 2) * ‖Z - Zs‖ ^ 2 =
        (c / 2) * ‖Z - Zs‖ ^ 2 := by
      change (N : ℝ) * ((beta3 / 2) * ‖Z - Zs‖ ^ 2) + (tau4 / 2) * ‖Z - Zs‖ ^ 2 =
        (((N : ℝ) * beta3 + tau4) / 2) * ‖Z - Zs‖ ^ 2
      ring
    linarith
  linarith

/-- Global optimality of `zSubproblemUpdate` for `zSubproblemObj`. -/
theorem isMinOn_zSubproblemUpdate {N d m : ℕ} {beta3 tau4 : ℝ}
    (hbt : 0 < (N : ℝ) * beta3 + tau4)
    (Wk1 : Fin N → Matrix (Fin d) (Fin m) ℝ) (Zk : Matrix (Fin d) (Fin m) ℝ) :
    IsMinOn (zSubproblemObj beta3 tau4 Wk1 Zk) Set.univ
      (zSubproblemUpdate beta3 tau4 Wk1 Zk) := by
  rw [isMinOn_univ_iff]
  intro Z
  rw [zSubproblemObj_eq_min_add_sq hbt.ne' Wk1 Zk Z]
  have hq : 0 ≤ (((N : ℝ) * beta3 + tau4) / 2) *
      ‖Z - zSubproblemUpdate beta3 tau4 Wk1 Zk‖ ^ 2 := by positivity
  linarith

/-- Existence and uniqueness of the global minimizer of `zSubproblemObj`. -/
theorem existsUnique_isMinOn_zSubproblem {N d m : ℕ} {beta3 tau4 : ℝ}
    (hbt : 0 < (N : ℝ) * beta3 + tau4)
    (Wk1 : Fin N → Matrix (Fin d) (Fin m) ℝ) (Zk : Matrix (Fin d) (Fin m) ℝ) :
    ∃! Z : Matrix (Fin d) (Fin m) ℝ, IsMinOn (zSubproblemObj beta3 tau4 Wk1 Zk) Set.univ Z := by
  refine ⟨zSubproblemUpdate beta3 tau4 Wk1 Zk, isMinOn_zSubproblemUpdate hbt Wk1 Zk,
    fun Z hZ ↦ ?_⟩
  have hle : zSubproblemObj beta3 tau4 Wk1 Zk Z ≤
      zSubproblemObj beta3 tau4 Wk1 Zk (zSubproblemUpdate beta3 tau4 Wk1 Zk) := hZ trivial
  rw [zSubproblemObj_eq_min_add_sq hbt.ne' Wk1 Zk Z] at hle
  have hsq_le : ‖Z - zSubproblemUpdate beta3 tau4 Wk1 Zk‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith) (half_pos hbt)
  exact eq_of_frobenius_norm_eq_zero
    (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))

end ZSubproblem

/-! ### 4. Proximal alternating minimization (PAM) iteration and convergence -/

section PAMConvergence

/-- Four-block proximal alternating minimization (PAM) step predicate:
`(W', U', V', Z')` satisfies the sequential block optimality conditions from `(W, U, V, Z)`
with proximal weights `(tau1, tau2, tau3, tau4)`. -/
def IsPAMStep {N d m n : ℕ} (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (lam1 lam2 p q beta1 beta2 beta3 tau1 tau2 tau3 tau4 : ℝ)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ) (Z : Matrix (Fin d) (Fin m) ℝ)
    (W' U' V' : Fin N → Matrix (Fin d) (Fin m) ℝ) (Z' : Matrix (Fin d) (Fin m) ℝ) : Prop :=
  ((∀ t, W' t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)) ∧
    ∀ t, IsMinOn
      (fun Wt ↦ fedSSPLocalPenaltyObj (X t) lam1 lam2 p q beta1 beta2 beta3 Wt (U t) (V t) Z +
        (tau1 / 2) * ‖Wt - W t‖ ^ 2)
      (Matrix.stiefelMatrixSet (Fin d) (Fin m)) (W' t)) ∧
  (∀ t, IsMinOn
    (fun Ut ↦ fedSSPLocalPenaltyObj (X t) lam1 lam2 p q beta1 beta2 beta3 (W' t) Ut (V t) Z +
      (tau2 / 2) * ‖Ut - U t‖ ^ 2)
    Set.univ (U' t)) ∧
  (∀ t, IsMinOn
    (fun Vt ↦ fedSSPLocalPenaltyObj (X t) lam1 lam2 p q beta1 beta2 beta3 (W' t) (U' t) Vt Z +
      (tau3 / 2) * ‖Vt - V t‖ ^ 2)
    Set.univ (V' t)) ∧
  IsMinOn
    (fun Z_cand ↦ fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W' U' V' Z_cand +
      (tau4 / 2) * ‖Z_cand - Z‖ ^ 2)
    Set.univ Z'

/-- Characterization of `IsPAMStep`. -/
theorem isPAMStep_iff {N d m n : ℕ} (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    (lam1 lam2 p q beta1 beta2 beta3 tau1 tau2 tau3 tau4 : ℝ)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ) (Z : Matrix (Fin d) (Fin m) ℝ)
    (W' U' V' : Fin N → Matrix (Fin d) (Fin m) ℝ) (Z' : Matrix (Fin d) (Fin m) ℝ) :
    IsPAMStep X lam1 lam2 p q beta1 beta2 beta3 tau1 tau2 tau3 tau4 W U V Z W' U' V' Z' ↔
      ((∀ t, W' t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)) ∧
        ∀ t, IsMinOn
          (fun Wt ↦ fedSSPLocalPenaltyObj (X t) lam1 lam2 p q beta1 beta2 beta3 Wt (U t) (V t) Z +
            (tau1 / 2) * ‖Wt - W t‖ ^ 2)
          (Matrix.stiefelMatrixSet (Fin d) (Fin m)) (W' t)) ∧
      (∀ t, IsMinOn
        (fun Ut ↦ fedSSPLocalPenaltyObj (X t) lam1 lam2 p q beta1 beta2 beta3 (W' t) Ut (V t) Z +
          (tau2 / 2) * ‖Ut - U t‖ ^ 2)
        Set.univ (U' t)) ∧
      (∀ t, IsMinOn
        (fun Vt ↦ fedSSPLocalPenaltyObj (X t) lam1 lam2 p q beta1 beta2 beta3 (W' t) (U' t) Vt Z +
          (tau3 / 2) * ‖Vt - V t‖ ^ 2)
        Set.univ (V' t)) ∧
      IsMinOn
        (fun Z_cand ↦ fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W' U' V' Z_cand +
          (tau4 / 2) * ‖Z_cand - Z‖ ^ 2)
        Set.univ Z' := Iff.rfl

private lemma continuous_wSubproblem_local {d m n : ℕ} (Xt : Matrix (Fin d) (Fin n) ℝ)
    (lam1 lam2 p q beta1 beta2 beta3 tau1 : ℝ) (Wt Ut Vt Z : Matrix (Fin d) (Fin m) ℝ) :
    Continuous (fun W : Matrix (Fin d) (Fin m) ℝ ↦
      fedSSPLocalPenaltyObj Xt lam1 lam2 p q beta1 beta2 beta3 W Ut Vt Z +
        (tau1 / 2) * ‖W - Wt‖ ^ 2) := by
  simp_rw [fedSSPLocalPenaltyObj_def]
  have hrec : Continuous fun W : Matrix (Fin d) (Fin m) ℝ ↦ ‖(1 - W * Wᵀ) * Xt‖ ^ 2 :=
    ((continuous_const.sub (continuous_id.matrix_mul continuous_id.matrix_transpose)).matrix_mul
      continuous_const).norm.pow 2
  have hq : ∀ (c : ℝ) (M : Matrix (Fin d) (Fin m) ℝ),
      Continuous fun W : Matrix (Fin d) (Fin m) ℝ ↦ c * ‖W - M‖ ^ 2 := fun c M ↦
    continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  exact (((((hrec.add continuous_const).add continuous_const).add
    (hq (beta1 / 2) Ut)).add (hq (beta2 / 2) Vt)).add
    (hq (beta3 / 2) Z)).add (hq (tau1 / 2) Wt)

private lemma isMinOn_univ_of_sub_const {α : Type*} {f g : α → ℝ} {c : ℝ} {x : α}
    (hmin : IsMinOn g Set.univ x) (hsub : ∀ y, g y = f y - c) :
    IsMinOn f Set.univ x := by
  rw [isMinOn_univ_iff] at hmin ⊢
  intro y
  have hle := hmin y
  rw [hsub x, hsub y] at hle
  linarith

/-- Existence of a valid PAM update step `(W', U', V', Z')` from any state `(W, U, V, Z)` when
`m ≤ d`, `0 < lam1, lam2`, `0 ≤ p, q < 1`, `0 < beta1 + tau2`, `0 < beta2 + tau3`, and
`0 < (N : ℝ) * beta3 + tau4`. -/
theorem exists_isPAMStep {N d m n : ℕ} (hmd : m ≤ d)
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    {lam1 lam2 p q beta1 beta2 beta3 tau1 tau2 tau3 tau4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbt2 : 0 < beta1 + tau2) (hbt3 : 0 < beta2 + tau3)
    (hbt4 : 0 < (N : ℝ) * beta3 + tau4)
    (W U V : Fin N → Matrix (Fin d) (Fin m) ℝ) (Z : Matrix (Fin d) (Fin m) ℝ) :
    ∃ (W' U' V' : Fin N → Matrix (Fin d) (Fin m) ℝ) (Z' : Matrix (Fin d) (Fin m) ℝ),
      IsPAMStep X lam1 lam2 p q beta1 beta2 beta3 tau1 tau2 tau3 tau4
        W U V Z W' U' V' Z' := by
  classical
  have hst_ne : (Matrix.stiefelMatrixSet (Fin d) (Fin m)).Nonempty :=
    (Matrix.stiefelMatrixSet_nonempty_iff (Fin d) (Fin m)).mpr (by simpa using hmd)
  have hst_cmp : IsCompact (Matrix.stiefelMatrixSet (Fin d) (Fin m)) :=
    Matrix.isCompact_stiefelMatrixSet (Fin d) (Fin m)
  have hW_ex : ∀ t : Fin N, ∃ Wt ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m),
      IsMinOn (fun Wc ↦
        fedSSPLocalPenaltyObj (X t) lam1 lam2 p q beta1 beta2 beta3 Wc (U t) (V t) Z +
          (tau1 / 2) * ‖Wc - W t‖ ^ 2)
        (Matrix.stiefelMatrixSet (Fin d) (Fin m)) Wt := fun t ↦
    hst_cmp.exists_isMinOn hst_ne
      (continuous_wSubproblem_local (X t) lam1 lam2 p q beta1 beta2 beta3 tau1
        (W t) (U t) (V t) Z).continuousOn
  let W' : Fin N → Matrix (Fin d) (Fin m) ℝ := fun t ↦ Classical.choose (hW_ex t)
  let U' : Fin N → Matrix (Fin d) (Fin m) ℝ :=
    fun t ↦ uSubproblemUpdate lam2 q beta1 tau2 (W' t) (U t)
  let V' : Fin N → Matrix (Fin d) (Fin m) ℝ :=
    fun t ↦ vSubproblemUpdate lam1 p beta2 tau3 (W' t) (V t)
  let Z' : Matrix (Fin d) (Fin m) ℝ := zSubproblemUpdate beta3 tau4 W' Z
  refine ⟨W', U', V', Z', ⟨fun t ↦ (Classical.choose_spec (hW_ex t)).1,
    fun t ↦ (Classical.choose_spec (hW_ex t)).2⟩, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · exact isMinOn_univ_of_sub_const
      (isMinOn_uSubproblemUpdate hlam2 hq0 hq1 hbt2 (W' t) (U t))
      fun Uc ↦ uSubproblemObj_eq_fedSSPLocalPenaltyObj_sub
        (X t) lam1 lam2 p q beta1 beta2 beta3 tau2 (W' t) (U t) (V t) Z Uc
  · exact isMinOn_univ_of_sub_const
      (isMinOn_vSubproblemUpdate hlam1 hp0 hp1 hbt3 (W' t) (V t))
      fun Vc ↦ vSubproblemObj_eq_fedSSPLocalPenaltyObj_sub
        (X t) lam1 lam2 p q beta1 beta2 beta3 tau3 (W' t) (U' t) (V t) Z Vc
  · exact isMinOn_univ_of_sub_const (isMinOn_zSubproblemUpdate hbt4 W' Z)
      fun Zc ↦ zSubproblemObj_eq_fedSSPPenaltyObj_sub
        X lam1 lam2 p q beta1 beta2 beta3 tau4 W' U' V' Z Zc

/-- Existence of an infinite PAM iterate sequence starting from any Stiefel-feasible
initialization `(W₀, U₀, V₀, Z₀)`. -/
theorem exists_pamSequence {N d m n : ℕ} (hmd : m ≤ d)
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    {lam1 lam2 p q beta1 beta2 beta3 tau1 tau2 tau3 tau4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbt2 : 0 < beta1 + tau2) (hbt3 : 0 < beta2 + tau3)
    (hbt4 : 0 < (N : ℝ) * beta3 + tau4)
    (W₀ U₀ V₀ : Fin N → Matrix (Fin d) (Fin m) ℝ) (Z₀ : Matrix (Fin d) (Fin m) ℝ)
    (hW₀ : ∀ t, W₀ t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)) :
    ∃ (W U V : ℕ → Fin N → Matrix (Fin d) (Fin m) ℝ)
      (Z : ℕ → Matrix (Fin d) (Fin m) ℝ),
      W 0 = W₀ ∧ U 0 = U₀ ∧ V 0 = V₀ ∧ Z 0 = Z₀ ∧
      (∀ k t, W k t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)) ∧
      ∀ k, IsPAMStep X lam1 lam2 p q beta1 beta2 beta3 tau1 tau2 tau3 tau4
        (W k) (U k) (V k) (Z k) (W (k + 1)) (U (k + 1)) (V (k + 1)) (Z (k + 1)) := by
  let State := (Fin N → Matrix (Fin d) (Fin m) ℝ) ×
    (Fin N → Matrix (Fin d) (Fin m) ℝ) ×
    (Fin N → Matrix (Fin d) (Fin m) ℝ) ×
    Matrix (Fin d) (Fin m) ℝ
  have hex : ∀ s : State, ∃ s' : State,
      IsPAMStep X lam1 lam2 p q beta1 beta2 beta3 tau1 tau2 tau3 tau4
        s.1 s.2.1 s.2.2.1 s.2.2.2 s'.1 s'.2.1 s'.2.2.1 s'.2.2.2 := by
    rintro ⟨W, U, V, Z⟩
    obtain ⟨W', U', V', Z', hstep⟩ := exists_isPAMStep hmd X hlam1 hlam2 hp0 hp1 hq0 hq1
      hbt2 hbt3 hbt4 W U V Z
    exact ⟨(W', U', V', Z'), hstep⟩
  let seq : ℕ → State := Nat.rec (W₀, U₀, V₀, Z₀) fun _ s ↦ Classical.choose (hex s)
  have hstep : ∀ k, IsPAMStep X lam1 lam2 p q beta1 beta2 beta3 tau1 tau2 tau3 tau4
      (seq k).1 (seq k).2.1 (seq k).2.2.1 (seq k).2.2.2
      (seq (k + 1)).1 (seq (k + 1)).2.1 (seq (k + 1)).2.2.1 (seq (k + 1)).2.2.2 :=
    fun k ↦ Classical.choose_spec (hex (seq k))
  exact ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2.1, fun k ↦ (seq k).2.2.2,
    rfl, rfl, rfl, rfl, Nat.rec hW₀ fun k _ ↦ (hstep k).1.1, hstep⟩

private lemma le_of_isMinOn_prox {E : Type*} [SeminormedAddCommGroup E]
    (f : E → ℝ) {S : Set E} (tau : ℝ) {x y : E} (hx : x ∈ S)
    (hmin : IsMinOn (fun z ↦ f z + (tau / 2) * ‖z - x‖ ^ 2) S y) :
    f y + (tau / 2) * ‖y - x‖ ^ 2 ≤ f x := by
  have h0 : f y + (tau / 2) * ‖y - x‖ ^ 2 ≤ f x + (tau / 2) * ‖x - x‖ ^ 2 := hmin hx
  rwa [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h0

private lemma sum_local_step_le {N : ℕ} {f g : Fin N → ℝ} {tau : ℝ} {d : Fin N → ℝ}
    (h : ∀ t, f t + (tau / 2) * d t ≤ g t) :
    ∑ t : Fin N, f t + (tau / 2) * ∑ t : Fin N, d t ≤ ∑ t : Fin N, g t := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ ↦ h t

/-- One-step sufficient decrease inequality for `fedSSPPenaltyObj` under `IsPAMStep`. -/
theorem pamStep_sufficient_decrease {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    {lam1 lam2 p q beta1 beta2 beta3 tau1 tau2 tau3 tau4 : ℝ}
    {W U V : Fin N → Matrix (Fin d) (Fin m) ℝ} {Z : Matrix (Fin d) (Fin m) ℝ}
    {W' U' V' : Fin N → Matrix (Fin d) (Fin m) ℝ} {Z' : Matrix (Fin d) (Fin m) ℝ}
    (hW : ∀ t, W t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m))
    (hstep : IsPAMStep X lam1 lam2 p q beta1 beta2 beta3 tau1 tau2 tau3 tau4
      W U V Z W' U' V' Z') :
    fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W' U' V' Z' +
        (tau1 / 2) * ∑ t : Fin N, ‖W' t - W t‖ ^ 2 +
        (tau2 / 2) * ∑ t : Fin N, ‖U' t - U t‖ ^ 2 +
        (tau3 / 2) * ∑ t : Fin N, ‖V' t - V t‖ ^ 2 +
        (tau4 / 2) * ‖Z' - Z‖ ^ 2 ≤
      fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W U V Z := by
  rcases hstep with ⟨⟨_, hWmin⟩, hUmin, hVmin, hZmin⟩
  have h1 : fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W' U V Z +
      (tau1 / 2) * ∑ t : Fin N, ‖W' t - W t‖ ^ 2 ≤
      fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W U V Z := by
    rw [fedSSPPenaltyObj_def, fedSSPPenaltyObj_def]
    exact sum_local_step_le fun t ↦ le_of_isMinOn_prox
      (fun Wt ↦ fedSSPLocalPenaltyObj (X t) lam1 lam2 p q beta1 beta2 beta3 Wt (U t) (V t) Z)
      tau1 (hW t) (hWmin t)
  have h2 : fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W' U' V Z +
      (tau2 / 2) * ∑ t : Fin N, ‖U' t - U t‖ ^ 2 ≤
      fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W' U V Z := by
    rw [fedSSPPenaltyObj_def, fedSSPPenaltyObj_def]
    exact sum_local_step_le fun t ↦ le_of_isMinOn_prox
      (fun Ut ↦ fedSSPLocalPenaltyObj (X t) lam1 lam2 p q beta1 beta2 beta3 (W' t) Ut (V t) Z)
      tau2 trivial (hUmin t)
  have h3 : fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W' U' V' Z +
      (tau3 / 2) * ∑ t : Fin N, ‖V' t - V t‖ ^ 2 ≤
      fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W' U' V Z := by
    rw [fedSSPPenaltyObj_def, fedSSPPenaltyObj_def]
    exact sum_local_step_le fun t ↦ le_of_isMinOn_prox
      (fun Vt ↦ fedSSPLocalPenaltyObj (X t) lam1 lam2 p q beta1 beta2 beta3 (W' t) (U' t) Vt Z)
      tau3 trivial (hVmin t)
  have h4 := le_of_isMinOn_prox
    (fun Zc ↦ fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 W' U' V' Zc)
    tau4 trivial hZmin
  linarith

private lemma summable_of_scaled_sq_le_obj_sub {obj d : ℕ → ℝ} {tau : ℝ}
    (htau : 0 < tau) (hobj : ∀ k, 0 ≤ obj k) (hd : ∀ k, 0 ≤ d k)
    (hle : ∀ k, (tau / 2) * d k ≤ obj k - obj (k + 1)) :
    Summable d := by
  refine summable_of_sum_range_le (c := obj 0 / (tau / 2)) hd fun K ↦ ?_
  have hsum : (tau / 2) * ∑ k ∈ Finset.range K, d k ≤ obj 0 := by
    rw [Finset.mul_sum]
    calc
      ∑ k ∈ Finset.range K, (tau / 2) * d k
        ≤ ∑ k ∈ Finset.range K, (obj k - obj (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ hle k
      _ = obj 0 - obj K := Finset.sum_range_sub' obj K
      _ ≤ obj 0 := sub_le_self (obj 0) (hobj K)
  exact (le_div_iff₀' (half_pos htau)).mpr hsum

private lemma tendsto_norm_of_summable_sq {E : Type*} [SeminormedAddCommGroup E]
    {f : ℕ → E} (hf : Summable fun k ↦ ‖f k‖ ^ 2) :
    Filter.Tendsto (fun k ↦ ‖f k‖) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun k ↦ ‖f k‖ ^ 2) Filter.atTop (nhds 0) :=
    hf.tendsto_atTop_zero
  have hsqrt : Filter.Tendsto (fun k ↦ Real.sqrt (‖f k‖ ^ 2)) Filter.atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Monotonicity of `fedSSPPenaltyObj`, summability of squared step norms across all four
blocks, and convergence of step norms to zero along any PAM iterate sequence with positive
proximal weights `tau1, tau2, tau3, tau4 > 0`. -/
theorem pamSequence_antitone_and_summable {N d m n : ℕ}
    (X : Fin N → Matrix (Fin d) (Fin n) ℝ)
    {lam1 lam2 p q beta1 beta2 beta3 tau1 tau2 tau3 tau4 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hb1 : 0 ≤ beta1) (hb2 : 0 ≤ beta2) (hb3 : 0 ≤ beta3)
    (htau1 : 0 < tau1) (htau2 : 0 < tau2) (htau3 : 0 < tau3) (htau4 : 0 < tau4)
    (W U V : ℕ → Fin N → Matrix (Fin d) (Fin m) ℝ)
    (Z : ℕ → Matrix (Fin d) (Fin m) ℝ)
    (hW₀ : ∀ t, W 0 t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m))
    (hstep : ∀ k, IsPAMStep X lam1 lam2 p q beta1 beta2 beta3 tau1 tau2 tau3 tau4
      (W k) (U k) (V k) (Z k) (W (k + 1)) (U (k + 1)) (V (k + 1)) (Z (k + 1))) :
    Antitone (fun k ↦
      fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 (W k) (U k) (V k) (Z k)) ∧
    Summable (fun k ↦ ∑ t : Fin N, ‖W (k + 1) t - W k t‖ ^ 2) ∧
    Summable (fun k ↦ ∑ t : Fin N, ‖U (k + 1) t - U k t‖ ^ 2) ∧
    Summable (fun k ↦ ∑ t : Fin N, ‖V (k + 1) t - V k t‖ ^ 2) ∧
    Summable (fun k ↦ ‖Z (k + 1) - Z k‖ ^ 2) ∧
    Filter.Tendsto (fun k ↦ ‖Z (k + 1) - Z k‖) Filter.atTop (nhds 0) ∧
    ∀ t : Fin N, Filter.Tendsto (fun k ↦ ‖W (k + 1) t - W k t‖) Filter.atTop (nhds 0) := by
  have hW : ∀ k t, W k t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m) :=
    Nat.rec hW₀ fun k _ ↦ (hstep k).1.1
  let obj : ℕ → ℝ := fun k ↦
    fedSSPPenaltyObj X lam1 lam2 p q beta1 beta2 beta3 (W k) (U k) (V k) (Z k)
  let dW : ℕ → ℝ := fun k ↦ ∑ t : Fin N, ‖W (k + 1) t - W k t‖ ^ 2
  let dU : ℕ → ℝ := fun k ↦ ∑ t : Fin N, ‖U (k + 1) t - U k t‖ ^ 2
  let dV : ℕ → ℝ := fun k ↦ ∑ t : Fin N, ‖V (k + 1) t - V k t‖ ^ 2
  let dZ : ℕ → ℝ := fun k ↦ ‖Z (k + 1) - Z k‖ ^ 2
  have hdW_nn : ∀ k, 0 ≤ dW k := fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdU_nn : ∀ k, 0 ≤ dU k := fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdV_nn : ∀ k, 0 ≤ dV k := fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdZ_nn : ∀ k, 0 ≤ dZ k := fun k ↦ sq_nonneg _
  have hq : ∀ {tau r : ℝ}, 0 < tau → 0 ≤ r → 0 ≤ (tau / 2) * r :=
    fun ht hr ↦ mul_nonneg (half_pos ht).le hr
  have hdec : ∀ k, obj (k + 1) + (tau1 / 2) * dW k + (tau2 / 2) * dU k +
      (tau3 / 2) * dV k + (tau4 / 2) * dZ k ≤ obj k :=
    fun k ↦ pamStep_sufficient_decrease X (hW k) (hstep k)
  have hobj_nn : ∀ k, 0 ≤ obj k := fun k ↦
    fedSSPPenaltyObj_nonneg X hlam1 hlam2 p q hb1 hb2 hb3 (W k) (U k) (V k) (Z k)
  have hanti : Antitone obj := antitone_nat_of_succ_le fun k ↦ by
    linarith [hdec k, hq htau1 (hdW_nn k), hq htau2 (hdU_nn k),
      hq htau3 (hdV_nn k), hq htau4 (hdZ_nn k)]
  have hdW_sum : Summable dW := summable_of_scaled_sq_le_obj_sub htau1 hobj_nn hdW_nn fun k ↦ by
    linarith [hdec k, hq htau2 (hdU_nn k), hq htau3 (hdV_nn k), hq htau4 (hdZ_nn k)]
  have hdU_sum : Summable dU := summable_of_scaled_sq_le_obj_sub htau2 hobj_nn hdU_nn fun k ↦ by
    linarith [hdec k, hq htau1 (hdW_nn k), hq htau3 (hdV_nn k), hq htau4 (hdZ_nn k)]
  have hdV_sum : Summable dV := summable_of_scaled_sq_le_obj_sub htau3 hobj_nn hdV_nn fun k ↦ by
    linarith [hdec k, hq htau1 (hdW_nn k), hq htau2 (hdU_nn k), hq htau4 (hdZ_nn k)]
  have hdZ_sum : Summable dZ := summable_of_scaled_sq_le_obj_sub htau4 hobj_nn hdZ_nn fun k ↦ by
    linarith [hdec k, hq htau1 (hdW_nn k), hq htau2 (hdU_nn k), hq htau3 (hdV_nn k)]
  have hdW_comp : ∀ t : Fin N, Summable fun k ↦ ‖W (k + 1) t - W k t‖ ^ 2 := fun t ↦
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ Finset.single_le_sum (f := fun s : Fin N ↦ ‖W (k + 1) s - W k s‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ t))
      hdW_sum
  exact ⟨hanti, hdW_sum, hdU_sum, hdV_sum, hdZ_sum,
    tendsto_norm_of_summable_sq hdZ_sum, fun t ↦ tendsto_norm_of_summable_sq (hdW_comp t)⟩

end PAMConvergence

end Papers.arxiv_2503_23981
