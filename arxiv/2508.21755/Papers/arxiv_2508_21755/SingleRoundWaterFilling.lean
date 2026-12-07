module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Siheng Xiong, Faramarz
   Fekri, "Analysis of Semantic Communication for Logic-based Hypothesis Deduction",
   arXiv:2508.21755 (v2), https://arxiv.org/abs/2508.21755v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2508_21755.PosteriorDistribution

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Round Semantic Communication, Symmetric KKT Stationarity, and Truncated Water-Filling

Formalizes Section V of Saz, Xiong, and Fekri, *Analysis of Semantic Communication for
Logic-based Hypothesis Deduction* (`arXiv:2508.21755v2`):

- **Equation (14) (KL divergence and cross-entropy, `main.tex:310-317`)**:
  `widthCrossEntropy`, `widthShannonEntropy`,
  `widthKLDiv_eq_widthCrossEntropy_sub_widthShannonEntropy`,
  `widthKLDiv_le_iff_widthCrossEntropy_le`,
  and `widthCrossEntropy_alignmentObjective_discrepancy`.
- **Equations (15)–(19) and Remark 5 (`main.tex:315-336, 355-357`)**:
  `alignmentObjective`, `IsIntegerAllocationFeasible`, `IsContinuousAllocationFeasible`,
  `alignmentLagrangian`, permutation invariance, `coordDeriv`, coordinate differentiability
  (`differentiableAt_approxPosterior`, `differentiableAt_alignmentObjective`),
  `kkt_stationary_symmetricAllocation`, `isContinuousAllocationFeasible_symmetricAllocation_iff`,
  `symmetricAllocation_not_global_max_counterexample`, and
  `kkt_stationary_asymmetric_counterexample`.
- **Truncated water-filling, box projection, and optimality (`main.tex:338`)**:
  `waterFillAtLevel`, `waterFillLevel`, `continuousWaterFill`, `exists_waterFillLevel`,
  `continuousWaterFill_eq_of_sum_eq`, `continuousWaterFill_eq_boxSimplexProj_symmetricAllocation`,
  `isMinOn_half_norm_sq_continuousWaterFill`, `waterFillLevel_mono_budget`,
  `continuousWaterFill_mono_budget`, `prod_le_prod_continuousWaterFill`,
  `prod_le_symmetricAllocation_pow`, `alignmentObjective_le_symmetricAllocation_of_eq_f`, and
  `alignmentObjective_le_continuousWaterFill_of_eq_f`.
- **Lemma 1 (Rounding Error Bound, Eqs. 20–21, `main.tex:340-353`)**:
  `IsRoundedAllocation`, `exists_isRoundedAllocation`, `lemma1_rounding_coord_bound`,
  `lemma1_rounding_linf_bound`, `lemma1_rounding_l1_bound`,
  and `exists_lemma1_waterFill_rounding`.

## Main declarations

- `Papers.arxiv_2508_21755.widthCrossEntropy`,
  `Papers.arxiv_2508_21755.widthCrossEntropy_alignmentObjective_discrepancy`,
  `Papers.arxiv_2508_21755.alignmentObjective`,
  `Papers.arxiv_2508_21755.kkt_stationary_symmetricAllocation`,
  `Papers.arxiv_2508_21755.symmetricAllocation_not_global_max_counterexample`,
  `Papers.arxiv_2508_21755.kkt_stationary_asymmetric_counterexample`
- `Papers.arxiv_2508_21755.continuousWaterFill`,
  `Papers.arxiv_2508_21755.continuousWaterFill_eq_boxSimplexProj_symmetricAllocation`,
  `Papers.arxiv_2508_21755.prod_le_prod_continuousWaterFill`,
  `Papers.arxiv_2508_21755.alignmentObjective_le_continuousWaterFill_of_eq_f`,
  `Papers.arxiv_2508_21755.exists_lemma1_waterFill_rounding`
-/

public section

namespace Papers.arxiv_2508_21755

open scoped BigOperators

section KLAndCrossEntropy

/-- Cross-entropy $\mathbb{C}(p_t, p_r) = -\sum_{w=f}^K p_t(w) \log p_r(w)$ over compatible
constituent widths $f \le w \le K$ (Eq. 14, `main.tex:310-314`). -/
noncomputable def widthCrossEntropy (f K : ℕ) (p_t p_r : ℕ → ℝ) : ℝ :=
  ∑ w ∈ Finset.Icc f K, -(p_t w * Real.log (p_r w))

/-- Definitional unfolding of `widthCrossEntropy`. -/
theorem widthCrossEntropy_def (f K : ℕ) (p_t p_r : ℕ → ℝ) :
    widthCrossEntropy f K p_t p_r = ∑ w ∈ Finset.Icc f K, -(p_t w * Real.log (p_r w)) := by rfl

/-- Shannon entropy $\mathbb{H}(p_t) = -\sum_{w=f}^K p_t(w) \log p_t(w)$ over compatible
constituent widths $f \le w \le K$ (Eq. 14, `main.tex:310-314`). -/
noncomputable def widthShannonEntropy (f K : ℕ) (p_t : ℕ → ℝ) : ℝ :=
  ∑ w ∈ Finset.Icc f K, -(p_t w * Real.log (p_t w))

/-- Definitional unfolding of `widthShannonEntropy`. -/
theorem widthShannonEntropy_def (f K : ℕ) (p_t : ℕ → ℝ) :
    widthShannonEntropy f K p_t = ∑ w ∈ Finset.Icc f K, -(p_t w * Real.log (p_t w)) := by rfl

/-- **Equation (14) (KL divergence decomposition into cross-entropy and Shannon entropy,
`main.tex:310-314`)**:
$$\mathcal{L}_{\mathrm{KL}} = \mathrm{D}_{\mathrm{KL}}(p_t \Vert p_r) =
\mathbb{C}(p_t, p_r) - \mathbb{H}(p_t).$$ -/
theorem widthKLDiv_eq_widthCrossEntropy_sub_widthShannonEntropy {f K : ℕ}
    {p_t p_r : ℕ → ℝ} (hpr : ∀ w ∈ Finset.Icc f K, p_r w ≠ 0) :
    widthKLDiv f K p_t p_r = widthCrossEntropy f K p_t p_r - widthShannonEntropy f K p_t := by
  simp only [widthKLDiv_def, widthCrossEntropy_def, widthShannonEntropy_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  by_cases hpt : p_t w = 0
  · simp [hpt]
  · rw [Real.log_div hpt (hpr w hw)]
    ring

/-- Since $\mathbb{H}(p_t)$ is constant with respect to the transmission (`main.tex:314`),
minimizing $\mathrm{D}_{\mathrm{KL}}(p_t \Vert p_r)$ over $p_r$ is equivalent to minimizing
the cross-entropy $\mathbb{C}(p_t, p_r)$. -/
theorem widthKLDiv_le_iff_widthCrossEntropy_le {f K : ℕ}
    {p_t p_r₁ p_r₂ : ℕ → ℝ}
    (hpr₁ : ∀ w ∈ Finset.Icc f K, p_r₁ w ≠ 0)
    (hpr₂ : ∀ w ∈ Finset.Icc f K, p_r₂ w ≠ 0) :
    widthKLDiv f K p_t p_r₁ ≤ widthKLDiv f K p_t p_r₂ ↔
      widthCrossEntropy f K p_t p_r₁ ≤ widthCrossEntropy f K p_t p_r₂ := by
  rw [widthKLDiv_eq_widthCrossEntropy_sub_widthShannonEntropy hpr₁,
    widthKLDiv_eq_widthCrossEntropy_sub_widthShannonEntropy hpr₂, sub_le_sub_iff_right]

end KLAndCrossEntropy

section SymmetryAndKKT

/-- **Equation (15) (Single-round distribution-alignment objective, `main.tex:315-317`)**:
$\sum_{w=f}^K p_t(w) \cdot p_r(w)$. -/
noncomputable def alignmentObjective {f : ℕ} (K : ℕ) (α lam : ℝ)
    (p_t : ℕ → ℝ) (n' : Fin f → ℝ) : ℝ :=
  ∑ w ∈ Finset.Icc f K, p_t w * approxPosterior K α lam n' w

/-- Definitional unfolding of `alignmentObjective`. -/
theorem alignmentObjective_def {f : ℕ} (K : ℕ) (α lam : ℝ)
    (p_t : ℕ → ℝ) (n' : Fin f → ℝ) :
    alignmentObjective K α lam p_t n' =
      ∑ w ∈ Finset.Icc f K, p_t w * approxPosterior K α lam n' w := by rfl

/-- **Equation (16) (Integer budget and capacity feasibility, `main.tex:318-320`)**:
$\sum_{j=1}^f n_j' = B$ and $0 \le n_j' \le n_j$ with $n_j' \in \mathbb{Z}_{\ge 0}$. -/
def IsIntegerAllocationFeasible {f : ℕ} (n : Fin f → ℕ) (B : ℕ) (n' : Fin f → ℕ) : Prop :=
  (∑ j : Fin f, n' j = B) ∧ ∀ j : Fin f, n' j ≤ n j

/-- Definitional unfolding of `IsIntegerAllocationFeasible`. -/
theorem isIntegerAllocationFeasible_iff {f : ℕ} (n : Fin f → ℕ) (B : ℕ) (n' : Fin f → ℕ) :
    IsIntegerAllocationFeasible n B n' ↔
      (∑ j : Fin f, n' j = B) ∧ ∀ j : Fin f, n' j ≤ n j :=
  Iff.rfl

/-- Continuous relaxation feasibility respecting capacities $0 \le n_j' \le n_j$ and budget
$\sum_{j=1}^f n_j' = B$ (`main.tex:319, 338`). -/
def IsContinuousAllocationFeasible {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (n' : Fin f → ℝ) : Prop :=
  (∑ j : Fin f, n' j = B) ∧ ∀ j : Fin f, 0 ≤ n' j ∧ n' j ≤ n j

/-- Definitional unfolding of `IsContinuousAllocationFeasible`. -/
theorem isContinuousAllocationFeasible_iff {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (n' : Fin f → ℝ) :
    IsContinuousAllocationFeasible n B n' ↔
      (∑ j : Fin f, n' j = B) ∧ ∀ j : Fin f, 0 ≤ n' j ∧ n' j ≤ n j :=
  Iff.rfl

/-- Bridge to `BoxProjection.IsBoxSimplexFeasible` in
`PaperLib.Optimization.BoxProjection.Basic`: `IsContinuousAllocationFeasible n B n'` is
equivalent to `BoxProjection.IsBoxSimplexFeasible 0 n B (WithLp.toLp 2 n')`. -/
theorem isContinuousAllocationFeasible_iff_isBoxSimplexFeasible {f : ℕ}
    (n : Fin f → ℝ) (B : ℝ) (n' : Fin f → ℝ) :
    IsContinuousAllocationFeasible n B n' ↔
      BoxProjection.IsBoxSimplexFeasible (0 : Fin f → ℝ) n B (WithLp.toLp 2 n') := by
  rw [isContinuousAllocationFeasible_iff, BoxProjection.isBoxSimplexFeasible_iff, and_comm]
  rfl

/-- **Equation (18) (Lagrangian of the continuous relaxation, `main.tex:329-331`)**:
$\mathcal{L}(\{n_j'\}, \mu) = \sum_{w=f}^K p_t(w) \cdot p_r(w) - \mu (\sum_{j=1}^f n_j' - B)$. -/
noncomputable def alignmentLagrangian {f : ℕ} (K : ℕ) (α lam : ℝ)
    (p_t : ℕ → ℝ) (B : ℝ) (n' : Fin f → ℝ) (μ : ℝ) : ℝ :=
  alignmentObjective K α lam p_t n' - μ * ((∑ j : Fin f, n' j) - B)

/-- Definitional unfolding of `alignmentLagrangian`. -/
theorem alignmentLagrangian_def {f : ℕ} (K : ℕ) (α lam : ℝ)
    (p_t : ℕ → ℝ) (B : ℝ) (n' : Fin f → ℝ) (μ : ℝ) :
    alignmentLagrangian K α lam p_t B n' μ =
      alignmentObjective K α lam p_t n' - μ * ((∑ j : Fin f, n' j) - B) := by rfl

/-- **Symmetry of `approxPosterior` (`main.tex:325`)**: since $\beta_i(w)$ is independent of the
constituent type index $j$, `approxPosterior` is invariant under every coordinate permutation
$\sigma \in \mathrm{Equiv.Perm}(\mathrm{Fin}\, f)$. -/
theorem approxPosterior_comp_perm {f : ℕ} (K : ℕ) (α lam : ℝ)
    (n' : Fin f → ℝ) (σ : Equiv.Perm (Fin f)) (w : ℕ) :
    approxPosterior K α lam (n' ∘ σ) w = approxPosterior K α lam n' w := by
  rw [approxPosterior_def, approxPosterior_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  exact Equiv.prod_comp σ fun j ↦ (n' j) ^ (approxExponent f lam w i)

/-- **Symmetry of the alignment objective (Eq. 15, `main.tex:325`)**: `alignmentObjective` is
invariant under every coordinate permutation $\sigma$ of $\mathrm{Fin}\, f$. -/
theorem alignmentObjective_comp_perm {f : ℕ} (K : ℕ) (α lam : ℝ)
    (p_t : ℕ → ℝ) (n' : Fin f → ℝ) (σ : Equiv.Perm (Fin f)) :
    alignmentObjective K α lam p_t (n' ∘ σ) = alignmentObjective K α lam p_t n' := by
  unfold alignmentObjective
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [approxPosterior_comp_perm]

/-- **Symmetry of the Lagrangian (Eq. 18, `main.tex:330-332`)**: `alignmentLagrangian` is
invariant under every coordinate permutation $\sigma$ of $\mathrm{Fin}\, f$. -/
theorem alignmentLagrangian_comp_perm {f : ℕ} (K : ℕ) (α lam : ℝ)
    (p_t : ℕ → ℝ) (B : ℝ) (n' : Fin f → ℝ) (μ : ℝ) (σ : Equiv.Perm (Fin f)) :
    alignmentLagrangian K α lam p_t B (n' ∘ σ) μ =
      alignmentLagrangian K α lam p_t B n' μ := by
  unfold alignmentLagrangian
  rw [alignmentObjective_comp_perm]
  simp only [Function.comp_apply, Equiv.sum_comp σ n']

/-- Partial derivative $\frac{\partial F}{\partial n_k'}(n')$ of
$F : (\mathrm{Fin}\, f \to \mathbb{R}) \to \mathbb{R}$ along coordinate $k$. -/
noncomputable def coordDeriv {f : ℕ} (F : (Fin f → ℝ) → ℝ) (n' : Fin f → ℝ) (k : Fin f) : ℝ :=
  deriv (fun t : ℝ ↦ F (Function.update n' k t)) (n' k)

/-- Definitional unfolding of `coordDeriv`. -/
theorem coordDeriv_def {f : ℕ} (F : (Fin f → ℝ) → ℝ) (n' : Fin f → ℝ) (k : Fin f) :
    coordDeriv F n' k = deriv (fun t : ℝ ↦ F (Function.update n' k t)) (n' k) := by rfl

private lemma update_const_comp_swap {f : ℕ} (c : ℝ) (k₁ k₂ : Fin f) (t : ℝ) :
    Function.update (fun _ : Fin f ↦ c) k₁ t ∘ Equiv.swap k₁ k₂ =
      Function.update (fun _ : Fin f ↦ c) k₂ t := by
  ext j
  simp only [Function.comp_apply, Function.update_apply]
  by_cases hj : j = k₂
  · subst hj; simp
  · have hne : Equiv.swap k₁ k₂ j ≠ k₁ :=
      fun hEq ↦ hj (by simpa using congrArg (Equiv.swap k₁ k₂) hEq)
    simp [hj, hne]

/-- For any permutation-invariant function $F : (\mathrm{Fin}\, f \to \mathbb{R}) \to \mathbb{R}$,
all coordinate partial derivatives $\frac{\partial F}{\partial n_k'}$ coincide at every symmetric
point $n' = (c, \dots, c)$. -/
theorem coordDeriv_const_eq {f : ℕ} {F : (Fin f → ℝ) → ℝ}
    (hSymm : ∀ (x : Fin f → ℝ) (σ : Equiv.Perm (Fin f)), F (x ∘ σ) = F x)
    (c : ℝ) (k₁ k₂ : Fin f) :
    coordDeriv F (fun _ ↦ c) k₁ = coordDeriv F (fun _ ↦ c) k₂ := by
  unfold coordDeriv
  rw [show (fun t : ℝ ↦ F (Function.update (fun _ : Fin f ↦ c) k₁ t)) =
      (fun t : ℝ ↦ F (Function.update (fun _ : Fin f ↦ c) k₂ t)) from
    funext fun t ↦ by rw [← update_const_comp_swap c k₁ k₂ t, hSymm]]

/-- Coordinate derivative of the Lagrangian $\mathcal{L}(n', \mu)$ along coordinate $k$, when the
objective $J$ is differentiable along coordinate $k$. -/
theorem coordDeriv_alignmentLagrangian {f : ℕ} (K : ℕ) (α lam : ℝ)
    (p_t : ℕ → ℝ) (B : ℝ) (n' : Fin f → ℝ) (μ : ℝ) (k : Fin f)
    (hDiff : DifferentiableAt ℝ
      (fun t : ℝ ↦ alignmentObjective K α lam p_t (Function.update n' k t)) (n' k)) :
    coordDeriv (fun x ↦ alignmentLagrangian K α lam p_t B x μ) n' k =
      coordDeriv (alignmentObjective K α lam p_t) n' k - μ := by
  unfold coordDeriv alignmentLagrangian
  have hSum : ∀ t : ℝ, (∑ j : Fin f, Function.update n' k t j) - B =
      t + ((∑ j ∈ Finset.univ.erase k, n' j) - B) := fun t ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self,
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) t n',
      add_sub_assoc]
  simp_rw [hSum]
  have hLin : HasDerivAt
      (fun t : ℝ ↦ μ * (t + ((∑ j ∈ Finset.univ.erase k, n' j) - B))) μ (n' k) := by
    simpa using ((hasDerivAt_id (n' k)).add_const
      ((∑ j ∈ Finset.univ.erase k, n' j) - B)).const_mul μ
  exact (hDiff.hasDerivAt.sub hLin).deriv

/-- **Equation (19) (Symmetric KKT allocation, `main.tex:333-335`)**:
$n_j'^* = B / f$ for all $j = 1, \dots, f$. -/
noncomputable def symmetricAllocation (f : ℕ) (B : ℝ) : Fin f → ℝ :=
  fun _ ↦ B / (f : ℝ)

/-- Definitional unfolding of `symmetricAllocation`. -/
theorem symmetricAllocation_def (f : ℕ) (B : ℝ) (j : Fin f) :
    symmetricAllocation f B j = B / (f : ℝ) := by rfl

/-- The symmetric allocation $n_j'^* = B / f$ satisfies the budget constraint
$\sum_{j=1}^f n_j'^* = B$ for $f \ge 1$. -/
theorem sum_symmetricAllocation {f : ℕ} (hf : 1 ≤ f) (B : ℝ) :
    ∑ j : Fin f, symmetricAllocation f B j = B := by
  unfold symmetricAllocation
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hf_ne : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_div_cancel₀ B hf_ne

/-- Coordinatewise differentiability of `approxPosterior K α lam · w` on strictly positive
allocations: for $1 \le f \le K$, $1 \le w$, $\alpha > 0$, $\lambda > 0$, and $n'_j > 0$ for all
$j$, $t \mapsto \mathrm{approxPosterior}(K, \alpha, \lambda, \mathrm{update}\, n'\, k\, t, w)$
is differentiable at $n'_k$. -/
theorem differentiableAt_approxPosterior {f K w : ℕ} {α lam : ℝ}
    (hf : 1 ≤ f) (hfK : f ≤ K) (hw : 1 ≤ w) (hα : 0 < α) (hlam : 0 < lam)
    {n' : Fin f → ℝ} (hn' : ∀ j : Fin f, 0 < n' j) (k : Fin f) :
    DifferentiableAt ℝ
      (fun t : ℝ ↦ approxPosterior K α lam (Function.update n' k t) w) (n' k) := by
  have hProd : ∀ (t e : ℝ), (∏ j : Fin f, (Function.update n' k t j) ^ e) =
      t ^ e * ∏ j ∈ Finset.univ.erase k, (n' j) ^ e := fun t e ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [show (fun t : ℝ ↦ approxPosterior K α lam (Function.update n' k t) w) =
      (fun t : ℝ ↦ (∑ i ∈ Finset.range (K - f + 1), approxCoeff f K α lam w i *
        (t ^ approxExponent f lam w i *
          ∏ j ∈ Finset.univ.erase k, (n' j) ^ approxExponent f lam w i))⁻¹) from
    funext fun t ↦ by
      rw [approxPosterior_def]
      exact congrArg Inv.inv (Finset.sum_congr rfl fun i _ ↦ by rw [hProd])]
  have hDenDiff : DifferentiableAt ℝ (fun t : ℝ ↦ ∑ i ∈ Finset.range (K - f + 1),
      approxCoeff f K α lam w i * (t ^ approxExponent f lam w i *
        ∏ j ∈ Finset.univ.erase k, (n' j) ^ approxExponent f lam w i)) (n' k) :=
    DifferentiableAt.fun_sum fun i _ ↦
      ((Real.differentiableAt_rpow_const_of_ne (approxExponent f lam w i)
        (hn' k).ne').mul_const _).const_mul _
  have hDenPos : 0 < ∑ i ∈ Finset.range (K - f + 1), approxCoeff f K α lam w i *
      ((n' k) ^ approxExponent f lam w i *
        ∏ j ∈ Finset.univ.erase k, (n' j) ^ approxExponent f lam w i) :=
    Finset.sum_pos (fun i hi ↦ mul_pos
      (approxCoeff_pos hf hfK hw (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hα hlam)
      (mul_pos (Real.rpow_pos_of_pos (hn' k) _)
        (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hn' j) _)))
      ⟨0, Finset.mem_range.mpr (by omega)⟩
  exact hDenDiff.inv hDenPos.ne'

/-- Coordinatewise differentiability of `alignmentObjective K α lam p_t` on strictly positive
allocations when $1 \le f \le K$, $\alpha > 0$, and $\lambda > 0$. -/
theorem differentiableAt_alignmentObjective {f K : ℕ} {α lam : ℝ}
    (hf : 1 ≤ f) (hfK : f ≤ K) (hα : 0 < α) (hlam : 0 < lam)
    (p_t : ℕ → ℝ) {n' : Fin f → ℝ} (hn' : ∀ j : Fin f, 0 < n' j) (k : Fin f) :
    DifferentiableAt ℝ
      (fun t : ℝ ↦ alignmentObjective K α lam p_t (Function.update n' k t)) (n' k) := by
  rw [show (fun t : ℝ ↦ alignmentObjective K α lam p_t (Function.update n' k t)) =
      (fun t : ℝ ↦ ∑ w ∈ Finset.Icc f K,
        p_t w * approxPosterior K α lam (Function.update n' k t) w) from
    funext fun t ↦ alignmentObjective_def K α lam p_t _]
  exact DifferentiableAt.fun_sum fun w hw ↦ (differentiableAt_approxPosterior hf hfK
    (le_trans hf (Finset.mem_Icc.mp hw).1) hα hlam hn' k).const_mul (p_t w)

/-- **KKT stationarity of the symmetric allocation $n_j'^* = B / f$ (Eq. 19,
`main.tex:332-336`)**: for $1 \le f \le K$, $\alpha > 0$, $\lambda > 0$, and $B > 0$, all partial
derivatives $\frac{\partial J}{\partial n_k'}(n'^*)$ exist and coincide at a common value
$\mu^*$, so $n_j'^* = B / f$ satisfies $\sum_{j=1}^f n_j'^* = B$ and the KKT stationarity
equations $\frac{\partial \mathcal{L}}{\partial n_k'}(n'^*, \mu^*) = 0$ for all $k$. -/
theorem kkt_stationary_symmetricAllocation {f : ℕ} (hf : 1 ≤ f) (K : ℕ) (hfK : f ≤ K)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (p_t : ℕ → ℝ) {B : ℝ} (hB : 0 < B) :
    (∑ j : Fin f, symmetricAllocation f B j = B) ∧
      ∃ μStar : ℝ, ∀ k : Fin f,
        coordDeriv (fun x ↦ alignmentLagrangian K α lam p_t B x μStar)
          (symmetricAllocation f B) k = 0 := by
  have hSymPos : ∀ j : Fin f, 0 < symmetricAllocation f B j := fun _ ↦
    div_pos hB (Nat.cast_pos.mpr (by omega))
  refine ⟨sum_symmetricAllocation hf B, ?_⟩
  let k₀ : Fin f := ⟨0, by omega⟩
  refine ⟨coordDeriv (alignmentObjective K α lam p_t) (symmetricAllocation f B) k₀, fun k ↦ ?_⟩
  have hDiff := differentiableAt_alignmentObjective hf hfK hα hlam p_t hSymPos k
  rw [coordDeriv_alignmentLagrangian K α lam p_t B (symmetricAllocation f B) _ k hDiff]
  have hEq :
      coordDeriv (alignmentObjective K α lam p_t) (symmetricAllocation f B) k =
        coordDeriv (alignmentObjective K α lam p_t) (symmetricAllocation f B) k₀ :=
    coordDeriv_const_eq (alignmentObjective_comp_perm K α lam p_t) (B / (f : ℝ)) k k₀
  linarith

/-- **Remark 5 (Feasibility of the symmetric allocation under capacity bounds,
`main.tex:355-357`)**:
for $f \ge 1$ and $B \ge 0$, the symmetric stationary point $n_j'^* = B / f$ lies in the
capacity-constrained feasible set `IsContinuousAllocationFeasible n B` if and only if
$B / f \le n_j$ for all $j = 1, \dots, f$. -/
theorem isContinuousAllocationFeasible_symmetricAllocation_iff {f : ℕ} (hf : 1 ≤ f)
    {B : ℝ} (hB : 0 ≤ B) (n : Fin f → ℝ) :
    IsContinuousAllocationFeasible n B (symmetricAllocation f B) ↔
      ∀ j : Fin f, B / (f : ℝ) ≤ n j := by
  rw [isContinuousAllocationFeasible_iff, sum_symmetricAllocation hf B]
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnn : 0 ≤ B / (f : ℝ) := div_nonneg hB hf_pos.le
  simp [symmetricAllocation, hnn]

end SymmetryAndKKT

section TruncatedWaterFilling

/-- Truncated water-filling allocation at water level $\theta$:
$n_j^{\mathrm{cont}}(\theta) = \min(\theta, n_j)$ (`main.tex:338`). -/
def waterFillAtLevel {f : ℕ} (n : Fin f → ℝ) (θ : ℝ) (j : Fin f) : ℝ :=
  min θ (n j)

/-- Definitional unfolding of `waterFillAtLevel`. -/
theorem waterFillAtLevel_def {f : ℕ} (n : Fin f → ℝ) (θ : ℝ) (j : Fin f) :
    waterFillAtLevel n θ j = min θ (n j) := by rfl

/-- When $0 \le \theta$ and $0 \le n_j$, `waterFillAtLevel n θ j` satisfies the capacity bounds
$0 \le \min(\theta, n_j) \le n_j$. -/
theorem waterFillAtLevel_bounds {f : ℕ} {n : Fin f → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hn : ∀ j : Fin f, 0 ≤ n j) (j : Fin f) :
    0 ≤ waterFillAtLevel n θ j ∧ waterFillAtLevel n θ j ≤ n j :=
  ⟨le_min hθ (hn j), min_le_right θ (n j)⟩

/-- For $0 \le \theta$ and $0 \le n_j$, `waterFillAtLevel n θ` agrees with
`BoxProjection.waterFillVec 0 n 0 (-θ)` from `PaperLib.Optimization.BoxProjection.Basic`. -/
theorem waterFillAtLevel_eq_boxProjection_waterFillVec {f : ℕ} {n : Fin f → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hn : ∀ j : Fin f, 0 ≤ n j) (j : Fin f) :
    waterFillAtLevel n θ j =
      BoxProjection.waterFillVec (0 : Fin f → ℝ) n 0 (-θ) j := by
  rw [waterFillAtLevel_def, BoxProjection.waterFillVec_apply]
  have h0 : (0 : EuclideanSpace ℝ (Fin f)) j = 0 := by rfl
  rw [h0, Pi.zero_apply, zero_sub, neg_neg, min_comm (n j) θ]
  exact (max_eq_right (le_min hθ (hn j))).symm

/-- Canonical water level $\theta$ solving $\sum_{j=1}^f \min(\theta, n_j) = B$ via the dual root
`BoxProjection.waterFillDualRoot` (`main.tex:338`). -/
noncomputable def waterFillLevel {f : ℕ} (n : Fin f → ℝ) (B : ℝ) : ℝ :=
  max 0 (-BoxProjection.waterFillDualRoot (0 : Fin f → ℝ) n 0 B)

/-- Definitional unfolding of `waterFillLevel`. -/
theorem waterFillLevel_def {f : ℕ} (n : Fin f → ℝ) (B : ℝ) :
    waterFillLevel n B = max 0 (-BoxProjection.waterFillDualRoot (0 : Fin f → ℝ) n 0 B) := by rfl

/-- Nonnegativity of `waterFillLevel n B`. -/
theorem waterFillLevel_nonneg {f : ℕ} (n : Fin f → ℝ) (B : ℝ) :
    0 ≤ waterFillLevel n B :=
  le_max_left 0 _

/-- Continuous truncated water-filling allocation $n_j^{\mathrm{cont}} = \min(\theta, n_j)$ for
capacities $n$ and budget $B$ (`main.tex:338`). -/
noncomputable def continuousWaterFill {f : ℕ} (n : Fin f → ℝ) (B : ℝ) : Fin f → ℝ :=
  waterFillAtLevel n (waterFillLevel n B)

/-- Definitional unfolding of `continuousWaterFill`. -/
theorem continuousWaterFill_def {f : ℕ} (n : Fin f → ℝ) (B : ℝ) (j : Fin f) :
    continuousWaterFill n B j = min (waterFillLevel n B) (n j) := by rfl

/-- For $0 \le n_j$ and $0 \le B \le \sum_{j=1}^f n_j$, `continuousWaterFill n B` coincides
pointwise with `BoxProjection.waterFillVec 0 n 0 (BoxProjection.waterFillDualRoot 0 n 0 B)`. -/
theorem continuousWaterFill_eq_waterFillVec_dualRoot {f : ℕ} {n : Fin f → ℝ}
    (hn : ∀ j : Fin f, 0 ≤ n j) (j : Fin f) (B : ℝ) :
    continuousWaterFill n B j =
      BoxProjection.waterFillVec (0 : Fin f → ℝ) n 0
        (BoxProjection.waterFillDualRoot (0 : Fin f → ℝ) n 0 B) j := by
  rw [continuousWaterFill_def, waterFillLevel_def, BoxProjection.waterFillVec_apply]
  have h0 : (0 : EuclideanSpace ℝ (Fin f)) j = 0 := by rfl
  rw [h0, Pi.zero_apply, zero_sub]
  set x : ℝ := -BoxProjection.waterFillDualRoot (0 : Fin f → ℝ) n 0 B
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, min_comm, max_eq_right (le_min (hn j) hx)]
  · rw [max_eq_left hx, min_eq_left (hn j),
      max_eq_left (le_trans (min_le_right (n j) x) hx)]

/-- **Truncated Water-Filling Feasibility and Budget Identity (`main.tex:338`)**:
given capacities $n_j \ge 0$ and budget $0 \le B \le \sum_{j=1}^f n_j$, the water level
$\theta = \mathrm{waterFillLevel}\, n\, B \ge 0$ satisfies $\sum_{j=1}^f \min(\theta, n_j) = B$
and $0 \le n_j^{\mathrm{cont}} \le n_j$ for all $j$. -/
theorem isContinuousAllocationFeasible_continuousWaterFill {f : ℕ} {n : Fin f → ℝ} {B : ℝ}
    (hn : ∀ j : Fin f, 0 ≤ n j) (hB₀ : 0 ≤ B) (hBu : B ≤ ∑ j : Fin f, n j) :
    IsContinuousAllocationFeasible n B (continuousWaterFill n B) := by
  refine ⟨?_, fun j ↦ waterFillAtLevel_bounds (waterFillLevel_nonneg n B) hn j⟩
  have hSum := BoxProjection.waterFillSum_waterFillDualRoot
    (l := (0 : Fin f → ℝ)) (u := n) (B := B)
    (fun i ↦ hn i) (by simp [hB₀]) hBu 0
  rw [BoxProjection.waterFillSum_def] at hSum
  calc
    ∑ j : Fin f, continuousWaterFill n B j =
        ∑ j : Fin f, BoxProjection.waterFillVec (0 : Fin f → ℝ) n 0
          (BoxProjection.waterFillDualRoot (0 : Fin f → ℝ) n 0 B) j :=
      Finset.sum_congr rfl fun j _ ↦ continuousWaterFill_eq_waterFillVec_dualRoot hn j B
    _ = B := hSum

/-- Existence of a nonnegative water level $\theta \ge 0$ achieving
$\sum_{j=1}^f \min(\theta, n_j) = B$ (`main.tex:338`). -/
theorem exists_waterFillLevel {f : ℕ} (n : Fin f → ℝ) (B : ℝ)
    (hn : ∀ j : Fin f, 0 ≤ n j) (hB₀ : 0 ≤ B) (hBu : B ≤ ∑ j : Fin f, n j) :
    ∃ θ : ℝ, 0 ≤ θ ∧ (∑ j : Fin f, min θ (n j) = B) ∧
      ∀ j : Fin f, 0 ≤ min θ (n j) ∧ min θ (n j) ≤ n j :=
  ⟨waterFillLevel n B, waterFillLevel_nonneg n B,
    (isContinuousAllocationFeasible_continuousWaterFill hn hB₀ hBu).1,
    (isContinuousAllocationFeasible_continuousWaterFill hn hB₀ hBu).2⟩

/-- **Primal uniqueness of truncated water-filling (`main.tex:338`)**: any nonnegative water level
$\theta \ge 0$ satisfying $\sum_{j=1}^f \min(\theta, n_j) = B$ yields the exact same allocation
vector `continuousWaterFill n B`. -/
theorem continuousWaterFill_eq_of_sum_eq {f : ℕ} {n : Fin f → ℝ} {θ B : ℝ}
    (hθ : 0 ≤ θ) (hn : ∀ j : Fin f, 0 ≤ n j) (hSum : ∑ j : Fin f, min θ (n j) = B) :
    ∀ j : Fin f, min θ (n j) = continuousWaterFill n B j := by
  have hB₀ : 0 ≤ B := by
    rw [← hSum]
    exact Finset.sum_nonneg fun j _ ↦ le_min hθ (hn j)
  have hBu : B ≤ ∑ j : Fin f, n j := by
    rw [← hSum]
    exact Finset.sum_le_sum fun j _ ↦ min_le_right θ (n j)
  have h₁ : BoxProjection.waterFillSum (0 : Fin f → ℝ) n 0 (-θ) = B := by
    rw [BoxProjection.waterFillSum_def, ← hSum]
    exact Finset.sum_congr rfl fun j _ ↦
      (waterFillAtLevel_eq_boxProjection_waterFillVec hθ hn j).symm
  have h₂ : BoxProjection.waterFillSum (0 : Fin f → ℝ) n 0
      (BoxProjection.waterFillDualRoot (0 : Fin f → ℝ) n 0 B) = B :=
    BoxProjection.waterFillSum_waterFillDualRoot (l := (0 : Fin f → ℝ)) hn (by simp [hB₀]) hBu 0
  have hVec := BoxProjection.waterFillVec_eq_of_waterFillSum_eq (l := (0 : Fin f → ℝ)) hn h₁ h₂
  intro j
  rw [← waterFillAtLevel_def, waterFillAtLevel_eq_boxProjection_waterFillVec hθ hn j,
    continuousWaterFill_eq_waterFillVec_dualRoot hn j B]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin f) ↦ v j) hVec

/-- **Euclidean box-simplex projection equivalence (`main.tex:338, 355-357`)**:
`continuousWaterFill n B` is the Euclidean projection of the unconstrained symmetric allocation
$B / f$ onto `BoxProjection.boxSimplexSet 0 n B`. -/
theorem continuousWaterFill_eq_boxSimplexProj_symmetricAllocation {f : ℕ} (hf : 1 ≤ f)
    {n : Fin f → ℝ} {B : ℝ} (hn : ∀ j : Fin f, 0 ≤ n j) (hB₀ : 0 ≤ B)
    (hBu : B ≤ ∑ j : Fin f, n j) :
    WithLp.toLp 2 (continuousWaterFill n B) =
      BoxProjection.boxSimplexProj (0 : Fin f → ℝ) n B
        (WithLp.toLp 2 (symmetricAllocation f B)) := by
  let gHat : EuclideanSpace ℝ (Fin f) := WithLp.toLp 2 (symmetricAllocation f B)
  let lam : ℝ := (∑ i : Fin f, symmetricAllocation f B i) / (f : ℝ) +
    BoxProjection.waterFillDualRoot (0 : Fin f → ℝ) n 0 B
  have hVec : BoxProjection.waterFillVec (0 : Fin f → ℝ) n gHat lam =
      WithLp.toLp 2 (continuousWaterFill n B) := by
    ext j
    rw [BoxProjection.waterFillVec_apply]
    change max 0 (min (n j) (B / (f : ℝ) -
        ((∑ i : Fin f, symmetricAllocation f B i) / (f : ℝ) +
          BoxProjection.waterFillDualRoot (0 : Fin f → ℝ) n 0 B))) =
      continuousWaterFill n B j
    rw [sum_symmetricAllocation hf B, continuousWaterFill_eq_waterFillVec_dualRoot hn j B,
      BoxProjection.waterFillVec_apply]
    have h0 : (0 : EuclideanSpace ℝ (Fin f)) j = 0 := by rfl
    rw [h0, Pi.zero_apply]
    congr 2; ring
  have hSum : BoxProjection.waterFillSum (0 : Fin f → ℝ) n gHat lam = B := by
    rw [BoxProjection.waterFillSum_def,
      Finset.sum_congr rfl fun j _ ↦ congrArg (fun v : EuclideanSpace ℝ (Fin f) ↦ v j) hVec]
    exact (isContinuousAllocationFeasible_continuousWaterFill hn hB₀ hBu).1
  rw [← hVec]
  exact BoxProjection.waterFillVec_eq_boxSimplexProj hn hSum

/-- `continuousWaterFill n B` minimizes the squared Euclidean distance
$\frac{1}{2} \lVert y - (B / f, \dots, B / f) \rVert_2^2$ over
`BoxProjection.boxSimplexSet 0 n B`. -/
theorem isMinOn_half_norm_sq_continuousWaterFill {f : ℕ} (hf : 1 ≤ f) {n : Fin f → ℝ} {B : ℝ}
    (hn : ∀ j : Fin f, 0 ≤ n j) (hB₀ : 0 ≤ B) (hBu : B ≤ ∑ j : Fin f, n j) :
    IsMinOn
      (fun y : EuclideanSpace ℝ (Fin f) ↦
        (1 / 2 : ℝ) * ‖y - WithLp.toLp 2 (symmetricAllocation f B)‖ ^ 2)
      (BoxProjection.boxSimplexSet (0 : Fin f → ℝ) n B)
      (WithLp.toLp 2 (continuousWaterFill n B)) := by
  have hne : (BoxProjection.boxSimplexSet (0 : Fin f → ℝ) n B).Nonempty :=
    BoxProjection.boxSimplexSet_nonempty_iff.mpr ⟨hn, by simp [hB₀], hBu⟩
  rw [continuousWaterFill_eq_boxSimplexProj_symmetricAllocation hf hn hB₀ hBu]
  exact BoxProjection.isMinOn_half_norm_sq_boxSimplexProj hne _

/-- Monotonicity of `waterFillLevel n B` in the budget $B$. -/
theorem waterFillLevel_mono_budget {f : ℕ} {n : Fin f → ℝ} {B₁ B₂ : ℝ}
    (hn : ∀ j : Fin f, 0 ≤ n j) (hB₁ : 0 ≤ B₁) (hB₁₂ : B₁ ≤ B₂)
    (hB₂u : B₂ ≤ ∑ j : Fin f, n j) :
    waterFillLevel n B₁ ≤ waterFillLevel n B₂ := by
  rcases eq_or_lt_of_le hB₁₂ with rfl | hlt
  · exact le_rfl
  · by_contra hNot
    have hgt : waterFillLevel n B₂ < waterFillLevel n B₁ := lt_of_not_ge hNot
    have h1 := (isContinuousAllocationFeasible_continuousWaterFill hn hB₁ (hB₁₂.trans hB₂u)).1
    have h2 := (isContinuousAllocationFeasible_continuousWaterFill hn (hB₁.trans hB₁₂) hB₂u).1
    have hLe : B₂ ≤ B₁ := by
      rw [← h2, ← h1]; exact Finset.sum_le_sum fun j _ ↦ min_le_min_right (n j) hgt.le
    linarith

/-- Coordinatewise monotonicity of `continuousWaterFill n B` in the budget $B$. -/
theorem continuousWaterFill_mono_budget {f : ℕ} {n : Fin f → ℝ} {B₁ B₂ : ℝ}
    (hn : ∀ j : Fin f, 0 ≤ n j) (hB₁ : 0 ≤ B₁) (hB₁₂ : B₁ ≤ B₂)
    (hB₂u : B₂ ≤ ∑ j : Fin f, n j) (j : Fin f) :
    continuousWaterFill n B₁ j ≤ continuousWaterFill n B₂ j :=
  min_le_min_right (n j) (waterFillLevel_mono_budget hn hB₁ hB₁₂ hB₂u)

end TruncatedWaterFilling

section GlobalOptimalityAndCounterexamples

/-- **Product optimality of truncated water-filling (`main.tex:338`)**: for $f \ge 1$, capacities
$n_j \ge 0$, budget $0 \le B \le \sum_{j=1}^f n_j$, and every continuous feasible allocation $n'$,
the coordinate product $\prod_{j=1}^f n'_j$ is maximized by `continuousWaterFill n B`. -/
theorem prod_le_prod_continuousWaterFill {f : ℕ} (hf : 1 ≤ f) {n : Fin f → ℝ} {B : ℝ}
    (hn : ∀ j : Fin f, 0 ≤ n j) (hB₀ : 0 ≤ B) (hBu : B ≤ ∑ j : Fin f, n j)
    {n' : Fin f → ℝ} (hn' : IsContinuousAllocationFeasible n B n') :
    ∏ j : Fin f, n' j ≤ ∏ j : Fin f, continuousWaterFill n B j := by
  have hCont := isContinuousAllocationFeasible_continuousWaterFill hn hB₀ hBu
  by_cases hZero : ∃ j : Fin f, n' j = 0
  · rcases hZero with ⟨j₀, hj₀⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀]
    exact Finset.prod_nonneg fun j _ ↦ (hCont.2 j).1
  · push Not at hZero
    have hn'_pos : ∀ j : Fin f, 0 < n' j :=
      fun j ↦ lt_of_le_of_ne (hn'.2 j).1 (Ne.symm (hZero j))
    have hB_pos : 0 < B :=
      hn'.1 ▸ Finset.sum_pos (fun j _ ↦ hn'_pos j) ⟨⟨0, hf⟩, Finset.mem_univ _⟩
    set θ : ℝ := waterFillLevel n B
    have hθ_pos : 0 < θ := by
      by_contra hLe
      have hθ0 : θ = 0 := le_antisymm (le_of_not_gt hLe) (waterFillLevel_nonneg n B)
      have hSum0 : ∑ j : Fin f, continuousWaterFill n B j = 0 := Finset.sum_eq_zero fun j _ ↦ by
        rw [continuousWaterFill_def, show waterFillLevel n B = θ from rfl, hθ0,
          min_eq_left (hn j)]
      linarith [hCont.1]
    have hCont_pos : ∀ j : Fin f, 0 < continuousWaterFill n B j := fun j ↦
      lt_min hθ_pos (lt_of_lt_of_le (hn'_pos j) (hn'.2 j).2)
    have hLogSum : ∑ j : Fin f, Real.log (n' j / continuousWaterFill n B j) ≤ 0 := calc
      ∑ j : Fin f, Real.log (n' j / continuousWaterFill n B j)
          ≤ ∑ j : Fin f, (n' j / continuousWaterFill n B j - 1) := Finset.sum_le_sum fun j _ ↦
            Real.log_le_sub_one_of_pos (div_pos (hn'_pos j) (hCont_pos j))
      _ ≤ ∑ j : Fin f, (n' j - continuousWaterFill n B j) / θ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [show n' j / continuousWaterFill n B j - 1 =
            (n' j - continuousWaterFill n B j) / continuousWaterFill n B j by
              rw [sub_div, div_self (hCont_pos j).ne']]
          rcases le_total θ (n j) with hle | hlt
          · rw [show continuousWaterFill n B j = θ from min_eq_left hle]
          · rw [show continuousWaterFill n B j = n j from min_eq_right hlt,
              div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonpos_left
              ((inv_le_inv₀ hθ_pos (lt_of_lt_of_le (hn'_pos j) (hn'.2 j).2)).mpr hlt)
              (sub_nonpos.mpr (hn'.2 j).2)
      _ = 0 := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, hn'.1, hCont.1, sub_self, zero_div]
    have hProd_pos : 0 < ∏ j : Fin f, (n' j / continuousWaterFill n B j) :=
      Finset.prod_pos fun j _ ↦ div_pos (hn'_pos j) (hCont_pos j)
    have hProd_le : ∏ j : Fin f, (n' j / continuousWaterFill n B j) ≤ 1 :=
      (Real.log_nonpos_iff hProd_pos.le).mp
        (by rwa [Real.log_prod fun j _ ↦ (div_pos (hn'_pos j) (hCont_pos j)).ne'])
    rwa [Finset.prod_div_distrib, div_le_one (Finset.prod_pos fun j _ ↦ hCont_pos j)] at hProd_le

/-- **AM–GM product optimality of the symmetric allocation (`main.tex:332-336`)**:
for $f \ge 1$, $B \ge 0$, and any nonnegative allocation $n'$ with $\sum_{j=1}^f n'_j = B$,
$\prod_{j=1}^f n'_j \le (B / f)^f$. -/
theorem prod_le_symmetricAllocation_pow {f : ℕ} (hf : 1 ≤ f) {B : ℝ} (hB : 0 ≤ B)
    {n' : Fin f → ℝ} (hn' : ∀ j : Fin f, 0 ≤ n' j) (hSum : ∑ j : Fin f, n' j = B) :
    ∏ j : Fin f, n' j ≤ (B / (f : ℝ)) ^ f := by
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have h0 : n' ⟨0, hf⟩ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hn' j).mp hSum ⟨0, hf⟩ (Finset.mem_univ _)
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hf⟩) h0]
    positivity
  · have hc : 0 < B / (f : ℝ) := div_pos hB_pos hf_pos
    have hGM := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin f ↦ (1 : ℝ) / (f : ℝ)) (fun j ↦ n' j / (B / (f : ℝ)))
      (fun _ _ ↦ by positivity) (by simp [hf_pos.ne'])
      (fun j _ ↦ div_nonneg (hn' j) hc.le)
    rw [show (∑ j : Fin f, (1 : ℝ) / (f : ℝ) * (n' j / (B / (f : ℝ)))) = 1 by
      rw [← Finset.mul_sum, ← Finset.sum_div, hSum]; field_simp [hf_pos.ne', hB_pos.ne']] at hGM
    have hPow := pow_le_pow_left₀
      (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (div_nonneg (hn' j) hc.le) _) hGM f
    rw [one_pow, ← Finset.prod_pow, Finset.prod_congr rfl fun j _ ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hn' j) hc.le),
        one_div_mul_cancel hf_pos.ne', Real.rpow_one], Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_fin] at hPow
    exact (div_le_one (pow_pos hc f)).mp hPow

private lemma approxPosterior_le_of_prod_le {f K : ℕ} {α lam : ℝ} (hf : 1 ≤ f) (hfK : f ≤ K)
    (hα : 0 < α) (hlam : 0 < lam) {x y : Fin f → ℝ}
    (hx : ∀ j : Fin f, 0 < x j) (hy : ∀ j : Fin f, 0 < y j)
    (hProd : ∏ j : Fin f, x j ≤ ∏ j : Fin f, y j) :
    approxPosterior K α lam x f ≤ approxPosterior K α lam y f := by
  rw [approxPosterior_def, approxPosterior_def]
  have hDenY : 0 < ∑ i ∈ Finset.range (K - f + 1),
      approxCoeff f K α lam f i * ∏ j : Fin f, (y j) ^ (approxExponent f lam f i) :=
    Finset.sum_pos (fun i hi ↦ mul_pos
      (approxCoeff_pos hf hfK hf (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hα hlam)
      (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hy j) _))
      ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine inv_anti₀ hDenY (Finset.sum_le_sum fun i hi ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_
    (approxCoeff_pos hf hfK hf (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hα hlam).le
  rw [Real.finsetProd_rpow Finset.univ x (fun j _ ↦ (hx j).le),
    Real.finsetProd_rpow Finset.univ y (fun j _ ↦ (hy j).le)]
  have hExp : approxExponent f lam f i ≤ 0 := by
    rw [approxExponent_def]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast Nat.le_add_right f i))) hlam.le
  exact Real.rpow_le_rpow_of_nonpos (Finset.prod_pos fun j _ ↦ hx j) hProd hExp

private lemma alignmentObjective_eq_mul_of_eq_f {f K : ℕ} (hfK : f ≤ K) (α lam : ℝ)
    {p_t : ℕ → ℝ} (hp : ∀ w ∈ Finset.Icc f K, w ≠ f → p_t w = 0) (x : Fin f → ℝ) :
    alignmentObjective K α lam p_t x = p_t f * approxPosterior K α lam x f :=
  Finset.sum_eq_single_of_mem f (Finset.mem_Icc.mpr ⟨le_rfl, hfK⟩)
    fun w hw hne ↦ by rw [hp w hw hne, zero_mul]

/-- **Exact-regime global optimality of `symmetricAllocation` (`main.tex:332-336`)**:
when $1 \le f \le K$, $\alpha > 0$, $\lambda > 0$, $B > 0$, and $p_t$ is supported exclusively on
width $w = f$ with $p_t(f) \ge 0$, `symmetricAllocation f B` globally maximizes
`alignmentObjective K α lam p_t` over all positive allocations summing to $B$. -/
theorem alignmentObjective_le_symmetricAllocation_of_eq_f {f K : ℕ} (hf : 1 ≤ f) (hfK : f ≤ K)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {p_t : ℕ → ℝ} (hp_nn : 0 ≤ p_t f)
    (hp_supp : ∀ w ∈ Finset.Icc f K, w ≠ f → p_t w = 0) {B : ℝ} (hB : 0 < B)
    {n' : Fin f → ℝ} (hn'_pos : ∀ j : Fin f, 0 < n' j) (hSum : ∑ j : Fin f, n' j = B) :
    alignmentObjective K α lam p_t n' ≤
      alignmentObjective K α lam p_t (symmetricAllocation f B) := by
  rw [alignmentObjective_eq_mul_of_eq_f hfK α lam hp_supp,
    alignmentObjective_eq_mul_of_eq_f hfK α lam hp_supp]
  refine mul_le_mul_of_nonneg_left (approxPosterior_le_of_prod_le hf hfK hα hlam hn'_pos
    (fun _ ↦ div_pos hB (Nat.cast_pos.mpr (by omega))) ?_) hp_nn
  rw [show (∏ j : Fin f, symmetricAllocation f B j) = (B / (f : ℝ)) ^ f by
    simp [symmetricAllocation, ← div_pow]]
  exact prod_le_symmetricAllocation_pow hf hB.le (fun j ↦ (hn'_pos j).le) hSum

private lemma continuousWaterFill_pos_and_approxPosterior_le {f K : ℕ} (hf : 1 ≤ f) (hfK : f ≤ K)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {n : Fin f → ℝ} {B : ℝ} (hB : 0 < B)
    {n' : Fin f → ℝ} (hn' : IsContinuousAllocationFeasible n B n')
    (hn'_pos : ∀ j : Fin f, 0 < n' j) :
    (∀ j : Fin f, 0 < continuousWaterFill n B j) ∧
      approxPosterior K α lam n' f ≤ approxPosterior K α lam (continuousWaterFill n B) f := by
  have hn : ∀ j : Fin f, 0 ≤ n j := fun j ↦ le_trans (hn'_pos j).le (hn'.2 j).2
  have hBu : B ≤ ∑ j : Fin f, n j := hn'.1 ▸ Finset.sum_le_sum fun j _ ↦ (hn'.2 j).2
  have hCont := isContinuousAllocationFeasible_continuousWaterFill hn hB.le hBu
  have hθ_pos : 0 < waterFillLevel n B := by
    by_contra hLe
    have hθ0 : waterFillLevel n B = 0 :=
      le_antisymm (le_of_not_gt hLe) (waterFillLevel_nonneg n B)
    have hSum0 : ∑ j : Fin f, continuousWaterFill n B j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [continuousWaterFill_def, hθ0, min_eq_left (hn j)]
    linarith [hCont.1]
  have hCont_pos : ∀ j : Fin f, 0 < continuousWaterFill n B j := fun j ↦
    lt_min hθ_pos (lt_of_lt_of_le (hn'_pos j) (hn'.2 j).2)
  exact ⟨hCont_pos, approxPosterior_le_of_prod_le hf hfK hα hlam hn'_pos hCont_pos
    (prod_le_prod_continuousWaterFill hf hn hB.le hBu hn')⟩

/-- **Exact-regime global optimality of `continuousWaterFill` (`main.tex:338`)**:
when $1 \le f \le K$, $\alpha > 0$, $\lambda > 0$, $B > 0$, and $p_t$ is supported exclusively on
width $w = f$ with $p_t(f) \ge 0$, `continuousWaterFill n B` globally maximizes
`alignmentObjective K α lam p_t` over all positive capacity-feasible allocations. -/
theorem alignmentObjective_le_continuousWaterFill_of_eq_f {f K : ℕ} (hf : 1 ≤ f) (hfK : f ≤ K)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {p_t : ℕ → ℝ} (hp_nn : 0 ≤ p_t f)
    (hp_supp : ∀ w ∈ Finset.Icc f K, w ≠ f → p_t w = 0) {n : Fin f → ℝ} {B : ℝ} (hB : 0 < B)
    {n' : Fin f → ℝ} (hn' : IsContinuousAllocationFeasible n B n')
    (hn'_pos : ∀ j : Fin f, 0 < n' j) :
    alignmentObjective K α lam p_t n' ≤
      alignmentObjective K α lam p_t (continuousWaterFill n B) := by
  have hPost := (continuousWaterFill_pos_and_approxPosterior_le hf hfK hα hlam hB hn' hn'_pos).2
  rw [alignmentObjective_eq_mul_of_eq_f hfK α lam hp_supp,
    alignmentObjective_eq_mul_of_eq_f hfK α lam hp_supp]
  exact mul_le_mul_of_nonneg_left hPost hp_nn

private lemma widthCrossEntropy_eq_neg_mul_log_of_eq_f {f K : ℕ} (hfK : f ≤ K)
    {p_t : ℕ → ℝ} (hp : ∀ w ∈ Finset.Icc f K, w ≠ f → p_t w = 0) (p_r : ℕ → ℝ) :
    widthCrossEntropy f K p_t p_r = -(p_t f * Real.log (p_r f)) := by
  rw [widthCrossEntropy_def]
  exact Finset.sum_eq_single_of_mem f (Finset.mem_Icc.mpr ⟨le_rfl, hfK⟩)
    fun w hw hne ↦ by rw [hp w hw hne, zero_mul, neg_zero]

/-- **Exact-regime cross-entropy optimality of `continuousWaterFill` (Eq. 14, `main.tex:310-314,
338`)**: when $1 \le f \le K$, $\alpha > 0$, $\lambda > 0$, $B > 0$, and $p_t$ is supported
exclusively on width $w = f$ with $p_t(f) \ge 0$, `continuousWaterFill n B` globally minimizes
`widthCrossEntropy f K p_t (approxPosterior K α lam ·)` over all positive capacity-feasible
allocations. -/
theorem widthCrossEntropy_continuousWaterFill_le_of_eq_f {f K : ℕ} (hf : 1 ≤ f) (hfK : f ≤ K)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {p_t : ℕ → ℝ} (hp_nn : 0 ≤ p_t f)
    (hp_supp : ∀ w ∈ Finset.Icc f K, w ≠ f → p_t w = 0) {n : Fin f → ℝ} {B : ℝ} (hB : 0 < B)
    {n' : Fin f → ℝ} (hn' : IsContinuousAllocationFeasible n B n')
    (hn'_pos : ∀ j : Fin f, 0 < n' j) :
    widthCrossEntropy f K p_t (approxPosterior K α lam (continuousWaterFill n B)) ≤
      widthCrossEntropy f K p_t (approxPosterior K α lam n') := by
  have hPost_pos : 0 < approxPosterior K α lam n' f :=
    approxPosterior_pos hf hfK hf hα hlam hn'_pos
  have hPost_le := (continuousWaterFill_pos_and_approxPosterior_le hf hfK hα hlam hB hn' hn'_pos).2
  rw [widthCrossEntropy_eq_neg_mul_log_of_eq_f hfK hp_supp,
    widthCrossEntropy_eq_neg_mul_log_of_eq_f hfK hp_supp]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log hPost_pos hPost_le) hp_nn)

/-- **Exact-regime KL-divergence optimality of `continuousWaterFill` (Eq. 14, `main.tex:310-314,
338`)**: in the minimal-width ($w = f$) regime, `continuousWaterFill n B` globally minimizes
`widthKLDiv f K p_t (approxPosterior K α lam ·)` over all positive capacity-feasible
allocations. -/
theorem widthKLDiv_continuousWaterFill_le_of_eq_f {f K : ℕ} (hf : 1 ≤ f) (hfK : f ≤ K)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {p_t : ℕ → ℝ} (hp_nn : 0 ≤ p_t f)
    (hp_supp : ∀ w ∈ Finset.Icc f K, w ≠ f → p_t w = 0) {n : Fin f → ℝ} {B : ℝ} (hB : 0 < B)
    {n' : Fin f → ℝ} (hn' : IsContinuousAllocationFeasible n B n')
    (hn'_pos : ∀ j : Fin f, 0 < n' j) :
    widthKLDiv f K p_t (approxPosterior K α lam (continuousWaterFill n B)) ≤
      widthKLDiv f K p_t (approxPosterior K α lam n') := by
  have hCont_pos :=
    (continuousWaterFill_pos_and_approxPosterior_le hf hfK hα hlam hB hn' hn'_pos).1
  rw [widthKLDiv_le_iff_widthCrossEntropy_le
    (fun w hw ↦ (approxPosterior_pos hf hfK (le_trans hf (Finset.mem_Icc.mp hw).1)
      hα hlam hCont_pos).ne')
    (fun w hw ↦ (approxPosterior_pos hf hfK (le_trans hf (Finset.mem_Icc.mp hw).1)
      hα hlam hn'_pos).ne')]
  exact widthCrossEntropy_continuousWaterFill_le_of_eq_f hf hfK hα hlam hp_nn hp_supp hB hn'
    hn'_pos

/-- **Counterexample to KL/cross-entropy vs. inner-product equivalence (`main.tex:314-317`)**:
for $f = 2$, $K = 3$, $p_t = (2/3, 1/3)$, $p_{r,A} = (2/3, 1/3)$, and $p_{r,B} = (9/10, 1/10)$,
both $p_{r,A}$ and $p_{r,B}$ are valid positive distributions on $[2, 3]$ with strictly smaller KL
divergence and cross-entropy at $p_{r,A}$, yet strictly larger inner product
$\sum_{w=2}^3 p_t(w) p_r(w)$ at $p_{r,B}$. -/
theorem widthCrossEntropy_alignmentObjective_discrepancy :
    let p_t : ℕ → ℝ := fun w ↦ if w = 2 then 2 / 3 else if w = 3 then 1 / 3 else 0
    let p_rA : ℕ → ℝ := p_t
    let p_rB : ℕ → ℝ := fun w ↦ if w = 2 then 9 / 10 else if w = 3 then 1 / 10 else 0
    (∀ w ∈ Finset.Icc 2 3, 0 < p_t w) ∧ (∑ w ∈ Finset.Icc 2 3, p_t w = 1) ∧
    (∀ w ∈ Finset.Icc 2 3, 0 < p_rA w) ∧ (∑ w ∈ Finset.Icc 2 3, p_rA w = 1) ∧
    (∀ w ∈ Finset.Icc 2 3, 0 < p_rB w) ∧ (∑ w ∈ Finset.Icc 2 3, p_rB w = 1) ∧
    widthKLDiv 2 3 p_t p_rA < widthKLDiv 2 3 p_t p_rB ∧
    widthCrossEntropy 2 3 p_t p_rA < widthCrossEntropy 2 3 p_t p_rB ∧
    ∑ w ∈ Finset.Icc 2 3, p_t w * p_rA w < ∑ w ∈ Finset.Icc 2 3, p_t w * p_rB w := by
  intro p_t p_rA p_rB
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  have hpt_pos : ∀ w ∈ Finset.Icc 2 3, 0 < p_t w := fun w hw ↦ by
    rcases (by simpa [hIcc] using hw : w = 2 ∨ w = 3) with rfl | rfl <;> simp [p_t]
  have hprB_pos : ∀ w ∈ Finset.Icc 2 3, 0 < p_rB w := fun w hw ↦ by
    rcases (by simpa [hIcc] using hw : w = 2 ∨ w = 3) with rfl | rfl <;> simp [p_rB]
  have hSum_t : ∑ w ∈ Finset.Icc 2 3, p_t w = 1 := by
    rw [hIcc, Finset.sum_pair (by decide)]; simp [p_t]; norm_num
  have hSum_B : ∑ w ∈ Finset.Icc 2 3, p_rB w = 1 := by
    rw [hIcc, Finset.sum_pair (by decide)]; simp [p_rB]; norm_num
  have hKL : widthKLDiv 2 3 p_t p_rA < widthKLDiv 2 3 p_t p_rB := by
    rw [show widthKLDiv 2 3 p_t p_rA = 0 from widthKLDiv_self 2 3 p_t, widthKLDiv_def, hIcc,
      Finset.sum_pair (by decide)]
    have hSimp : p_t 2 * Real.log (p_t 2 / p_rB 2) + p_t 3 * Real.log (p_t 3 / p_rB 3) =
        (1 / 3 : ℝ) * Real.log (4000 / 2187) := by
      have h2 : p_t 2 / p_rB 2 = 20 / 27 := by simp [p_t, p_rB]; norm_num
      have h3 : p_t 3 / p_rB 3 = 10 / 3 := by simp [p_t, p_rB]; norm_num
      rw [h2, h3, show p_t 2 = 2 / 3 by simp [p_t], show p_t 3 = 1 / 3 by simp [p_t],
        show (2 / 3 : ℝ) * Real.log (20 / 27) =
          (1 / 3 : ℝ) * ((2 : ℕ) * Real.log (20 / 27)) by norm_num; ring,
        ← Real.log_pow, ← mul_add, ← Real.log_mul (by positivity) (by positivity)]
      norm_num
    rw [hSimp]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hCE : widthCrossEntropy 2 3 p_t p_rA < widthCrossEntropy 2 3 p_t p_rB := by
    have hA := widthKLDiv_eq_widthCrossEntropy_sub_widthShannonEntropy (f := 2) (K := 3)
      (p_t := p_t) (fun w hw ↦ (hpt_pos w hw).ne')
    have hB := widthKLDiv_eq_widthCrossEntropy_sub_widthShannonEntropy (f := 2) (K := 3)
      (p_t := p_t) (fun w hw ↦ (hprB_pos w hw).ne')
    linarith
  have hDot : ∑ w ∈ Finset.Icc 2 3, p_t w * p_rA w < ∑ w ∈ Finset.Icc 2 3, p_t w * p_rB w := by
    rw [hIcc, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp [p_t, p_rA, p_rB]; norm_num
  exact ⟨hpt_pos, hSum_t, hpt_pos, hSum_t, hprB_pos, hSum_B, hKL, hCE, hDot⟩

private lemma approxPosterior_f2_K3_lam6 {α_r : ℝ} (hα : 0 < α_r) {x : Fin 2 → ℝ}
    (hx : ∀ j : Fin 2, 0 < x j) :
    let c : ℝ := approxCoeff 2 3 α_r 6 2 1
    let P : ℝ := x 0 * x 1
    0 < c ∧ approxPosterior 3 α_r 6 x 2 = P / (P + c) ∧
      approxPosterior 3 α_r 6 x 3 = c / (P + c) := by
  intro c P
  have hc_pos : 0 < c := approxCoeff_pos (f := 2) (K := 3) (w := 2) (i := 1) (lam := 6)
    (by omega) (by omega) (by omega) (by omega) hα (by norm_num)
  have hP_pos : 0 < P := mul_pos (hx 0) (hx 1)
  have hPc_pos : 0 < P + c := add_pos hP_pos hc_pos
  have hSwap : c * approxCoeff 2 3 α_r 6 3 0 = 1 := by
    simpa [c] using approxCoeff_mul_swap (f := 2) (K := 3) (lam := 6)
      (by omega) (by omega) hα (by norm_num) 0 1
  have hA30 : approxCoeff 2 3 α_r 6 3 0 = c⁻¹ := eq_inv_of_mul_eq_one_right hSwap
  have hA20 : approxCoeff 2 3 α_r 6 2 0 = 1 :=
    approxCoeff_first_eq_one (by omega) (by omega) α_r (by norm_num)
  have hA31 : approxCoeff 2 3 α_r 6 3 1 = 1 :=
    approxCoeff_last_eq_one (by omega) (by omega) α_r (by norm_num)
  have he20 : approxExponent 2 6 2 0 = 0 := approxExponent_self 2 6 0
  have he21 : approxExponent 2 6 2 1 = -1 := by rw [approxExponent_def]; norm_num
  have he30 : approxExponent 2 6 3 0 = 1 := by rw [approxExponent_def]; norm_num
  have he31 : approxExponent 2 6 3 1 = 0 := by rw [approxExponent_def]; norm_num
  refine ⟨hc_pos, ?_, ?_⟩
  · rw [approxPosterior_def, Finset.sum_range_succ, Finset.sum_range_one, hA20, he20, he21]
    simp only [Real.rpow_zero, Finset.prod_const_one, mul_one, Fin.prod_univ_two,
      Real.rpow_neg_one, ← mul_inv]
    change (1 + c * P⁻¹)⁻¹ = P / (P + c)
    field_simp [hP_pos.ne', hPc_pos.ne']
  · rw [approxPosterior_def, Finset.sum_range_succ, Finset.sum_range_one,
      hA30, hA31, he30, he31]
    simp only [Real.rpow_one, Fin.prod_univ_two, Real.rpow_zero, Finset.prod_const_one, mul_one]
    change (c⁻¹ * P + 1)⁻¹ = c / (P + c)
    field_simp [hc_pos.ne', hPc_pos.ne']

/-- **Counterexample to global optimality of the symmetric KKT point (`main.tex:332-336`)**:
for $f = 2$, $K = 3$, $\lambda = 6$, $\alpha_t = 3 \ge 1$, transmitter counts $n = (1, 1)$
($n_j \ge 1$) giving $p_t = \mathrm{hintikkaPosterior}\, 3\, 3\, 6\, ![1, 1]$
($p_t(2) = 45/101 < 56/101 = p_t(3)$), the exact same symmetric capacities $n = (1, 1)$, budget
$B = 1 \ge 1$, and any $\alpha_r > 0$, the symmetric allocation $(1/2, 1/2)$ achieves a strictly
smaller alignment objective than the asymmetric feasible allocation $(1/4, 3/4)$. -/
theorem symmetricAllocation_not_global_max_counterexample {α_r : ℝ} (hα : 0 < α_r) :
    let p_t : ℕ → ℝ := hintikkaPosterior 3 3 6 ![1, 1]
    let n : Fin 2 → ℝ := ![1, 1]
    let nAsym : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    p_t 2 = 45 / 101 ∧ p_t 3 = 56 / 101 ∧ p_t 2 < p_t 3 ∧
    IsContinuousAllocationFeasible n 1 (symmetricAllocation 2 1) ∧
    IsContinuousAllocationFeasible n 1 nAsym ∧
    (∀ j : Fin 2, 0 < nAsym j) ∧
    alignmentObjective 3 α_r 6 p_t (symmetricAllocation 2 1) <
      alignmentObjective 3 α_r 6 p_t nAsym := by
  intro p_t n nAsym
  have hPoch : ∀ x : ℝ, 0 < x → realPochhammer ((3 : ℕ) : ℝ) x = pochhammer 3 x := fun x _ ↦
    realPochhammer_natCast_eq_pochhammer 3 fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hW2 : hintikkaUnnormWeight 3 3 6 ![1, 1] 2 = 1080 := by
    rw [hintikkaUnnormWeight_def, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      hPoch _ (by norm_num), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pochhammer_succ, pochhammer_zero]
    norm_num
  have hW3 : hintikkaUnnormWeight 3 3 6 ![1, 1] 3 = 1344 := by
    rw [hintikkaUnnormWeight_def, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      hPoch _ (by norm_num), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pochhammer_succ, pochhammer_zero]
    norm_num
  have hDen : hintikkaNormDenom 3 3 6 ![1, 1] = 2424 := by
    rw [hintikkaNormDenom_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, add_zero]
    rw [hW2, hW3]; norm_num
  have hp2 : p_t 2 = 45 / 101 := by
    change hintikkaPosterior 3 3 6 ![1, 1] 2 = 45 / 101
    rw [hintikkaPosterior_def, hW2, hDen]; norm_num
  have hp3 : p_t 3 = 56 / 101 := by
    change hintikkaPosterior 3 3 6 ![1, 1] 3 = 56 / 101
    rw [hintikkaPosterior_def, hW3, hDen]; norm_num
  have hSymFeas : IsContinuousAllocationFeasible n 1 (symmetricAllocation 2 1) :=
    (isContinuousAllocationFeasible_symmetricAllocation_iff (by omega) (by norm_num) n).mpr
      fun j ↦ by fin_cases j <;> simp [n] <;> norm_num
  have hAsymFeas : IsContinuousAllocationFeasible n 1 nAsym :=
    ⟨by simp [Fin.sum_univ_two, nAsym]; norm_num,
     fun j ↦ by fin_cases j <;> simp [n, nAsym] <;> norm_num⟩
  have hSymPos : ∀ j : Fin 2, 0 < symmetricAllocation 2 1 j := fun _ ↦ by
    simp [symmetricAllocation]
  have hAsymPos : ∀ j : Fin 2, 0 < nAsym j := fun j ↦ by fin_cases j <;> simp [nAsym]
  rcases approxPosterior_f2_K3_lam6 hα hSymPos with ⟨hc_pos, hSym2, hSym3⟩
  rcases approxPosterior_f2_K3_lam6 hα hAsymPos with ⟨_, hAsym2, hAsym3⟩
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [show symmetricAllocation 2 1 0 * symmetricAllocation 2 1 1 = 1 / 4 by
    simp [symmetricAllocation]; norm_num] at hSym2 hSym3
  rw [show nAsym 0 * nAsym 1 = 3 / 16 by simp [nAsym]; norm_num] at hAsym2 hAsym3
  refine ⟨hp2, hp3, by linarith, hSymFeas, hAsymFeas, hAsymPos, ?_⟩
  rw [alignmentObjective_def, alignmentObjective_def, hIcc, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), hp2, hp3, hSym2, hSym3, hAsym2, hAsym3]
  set c : ℝ := approxCoeff 2 3 α_r 6 2 1
  have h14c : 0 < 1 / 4 + c := by linarith
  have h316c : 0 < 3 / 16 + c := by linarith
  rw [show (45 / 101 : ℝ) * ((1 / 4) / (1 / 4 + c)) + (56 / 101) * (c / (1 / 4 + c)) =
      (45 / 4 + 56 * c) / (101 * (1 / 4 + c)) by field_simp,
    show (45 / 101 : ℝ) * ((3 / 16) / (3 / 16 + c)) + (56 / 101) * (c / (3 / 16 + c)) =
      (135 / 16 + 56 * c) / (101 * (3 / 16 + c)) by field_simp; ring,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Counterexample to uniqueness of symmetric KKT points (`main.tex:332-336`)**:
for $f = 2$, $K = 3$, $\lambda = 6$, $B = 2 \ge 1$, any $\alpha_r > 0$, $\alpha_t = 5 \ge 1$,
and transmitter counts $n_t = (1, 4)$ ($n_{t,j} \ge 1$, $B \le \sum_j n_{t,j}$), the Hintikka
posterior $p_t = \mathrm{hintikkaPosterior}\, 3\, 5\, 6\, ![1, 4]$ is uniform on $[2, 3]$
($p_t(2) = p_t(3) = 1/2$). Consequently, `alignmentObjective` is identically $1/2$ on all positive
allocations, so the asymmetric allocation `nAsym := ![1 / 2, 3 / 2]` (feasible under both the
symmetric capacity box `![2, 2]` and the transmitter counts `![1, 4]`) satisfies all KKT
stationarity equations with multiplier $\mu = 0$. -/
theorem kkt_stationary_asymmetric_counterexample {α_r : ℝ} (hα : 0 < α_r) :
    let p_t : ℕ → ℝ := fun w ↦ if w = 2 ∨ w = 3 then 1 / 2 else 0
    let nAsym : Fin 2 → ℝ := ![1 / 2, 3 / 2]
    (∀ w ∈ Finset.Icc 2 3, hintikkaPosterior 3 5 6 ![1, 4] w = p_t w) ∧
    IsContinuousAllocationFeasible ![2, 2] 2 nAsym ∧
    IsContinuousAllocationFeasible ![1, 4] 2 nAsym ∧
    nAsym ≠ symmetricAllocation 2 2 ∧
    (∑ j : Fin 2, nAsym j = 2) ∧
    ∀ k : Fin 2, coordDeriv (fun x ↦ alignmentLagrangian 3 α_r 6 p_t 2 x 0) nAsym k = 0 := by
  intro p_t nAsym
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  have hPoch : ∀ x : ℝ, 0 < x → realPochhammer ((5 : ℕ) : ℝ) x = pochhammer 5 x := fun x _ ↦
    realPochhammer_natCast_eq_pochhammer 5 fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hW2 : hintikkaUnnormWeight 3 5 6 ![1, 4] 2 = 7257600 := by
    rw [hintikkaUnnormWeight_def, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      hPoch _ (by norm_num), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pochhammer_succ, pochhammer_zero]
    norm_num
  have hW3 : hintikkaUnnormWeight 3 5 6 ![1, 4] 3 = 7257600 := by
    rw [hintikkaUnnormWeight_def, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      hPoch _ (by norm_num), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pochhammer_succ, pochhammer_zero]
    norm_num
  have hDen : hintikkaNormDenom 3 5 6 ![1, 4] = 14515200 := by
    rw [hintikkaNormDenom_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, add_zero]
    rw [hW2, hW3]; norm_num
  have hHint : ∀ w ∈ Finset.Icc 2 3, hintikkaPosterior 3 5 6 ![1, 4] w = p_t w := fun w hw ↦ by
    rcases (by simpa [hIcc] using hw : w = 2 ∨ w = 3) with rfl | rfl
    · rw [hintikkaPosterior_def, hW2, hDen]; simp [p_t]; norm_num
    · rw [hintikkaPosterior_def, hW3, hDen]; simp [p_t]; norm_num
  have hAsymFeas : IsContinuousAllocationFeasible ![2, 2] 2 nAsym :=
    ⟨by simp [Fin.sum_univ_two, nAsym]; norm_num,
     fun j ↦ by fin_cases j <;> simp [nAsym] <;> norm_num⟩
  have hAsymFeasNt : IsContinuousAllocationFeasible ![1, 4] 2 nAsym :=
    ⟨hAsymFeas.1, fun j ↦ by fin_cases j <;> simp [nAsym] <;> norm_num⟩
  have hNe : nAsym ≠ symmetricAllocation 2 2 := fun hEq ↦ by
    have h0 := congrFun hEq 0
    simp [nAsym, symmetricAllocation] at h0
  have hObjConst : ∀ x : Fin 2 → ℝ, (∀ j : Fin 2, 0 < x j) →
      alignmentObjective 3 α_r 6 p_t x = 1 / 2 := fun x hx ↦ by
    rcases approxPosterior_f2_K3_lam6 hα hx with ⟨hc_pos, hx2, hx3⟩
    have hPc : x 0 * x 1 + approxCoeff 2 3 α_r 6 2 1 ≠ 0 :=
      (add_pos (mul_pos (hx 0) (hx 1)) hc_pos).ne'
    rw [alignmentObjective_def, hIcc, Finset.sum_pair (by decide), hx2, hx3]
    simp only [p_t, or_true, true_or, ↓reduceIte]
    field_simp [hPc]
  refine ⟨hHint, hAsymFeas, hAsymFeasNt, hNe, hAsymFeas.1, fun k ↦ ?_⟩
  have hAsymPos : ∀ j : Fin 2, 0 < nAsym j := fun j ↦ by fin_cases j <;> simp [nAsym]
  have hEv : (fun t : ℝ ↦
      alignmentLagrangian 3 α_r 6 p_t 2 (Function.update nAsym k t) 0) =ᶠ[nhds (nAsym k)]
      fun _ ↦ (1 / 2 : ℝ) := by
    filter_upwards [Ioi_mem_nhds (hAsymPos k)] with t ht
    rw [alignmentLagrangian_def, zero_mul, sub_zero]
    refine hObjConst _ fun j ↦ ?_
    by_cases hj : j = k
    · subst hj; simpa using ht
    · simpa [hj] using hAsymPos j
  rw [coordDeriv_def, hEv.deriv_eq, deriv_const]

end GlobalOptimalityAndCounterexamples

section RoundingErrorBound

/-- A vector $n'^* : \mathrm{Fin}\, f \to \mathbb{Z}$ is a sum-preserving componentwise integer
rounding of $n^{\mathrm{cont}} : \mathrm{Fin}\, f \to \mathbb{R}$ for budget $B \in \mathbb{Z}$ if
$\sum_{j=1}^f n_j'^* = B$ and $\lfloor n_j^{\mathrm{cont}} \rfloor \le n_j'^* \le
\lceil n_j^{\mathrm{cont}} \rceil$ for every $j$ (`main.tex:338-353`). -/
def IsRoundedAllocation {f : ℕ} (nCont : Fin f → ℝ) (B : ℤ) (nInt : Fin f → ℤ) : Prop :=
  (∑ j : Fin f, nInt j = B) ∧
    ∀ j : Fin f, ⌊nCont j⌋ ≤ nInt j ∧ nInt j ≤ ⌈nCont j⌉

/-- Definitional unfolding of `IsRoundedAllocation`. -/
theorem isRoundedAllocation_iff {f : ℕ} (nCont : Fin f → ℝ) (B : ℤ) (nInt : Fin f → ℤ) :
    IsRoundedAllocation nCont B nInt ↔
      (∑ j : Fin f, nInt j = B) ∧
        ∀ j : Fin f, ⌊nCont j⌋ ≤ nInt j ∧ nInt j ≤ ⌈nCont j⌉ :=
  Iff.rfl

/-- Any componentwise rounding $\lfloor n_j^{\mathrm{cont}} \rfloor \le n_j'^* \le
\lceil n_j^{\mathrm{cont}} \rceil$ of a vector satisfying integer bounds
$0 \le n_j^{\mathrm{cont}} \le n_j$ automatically respects the integer capacity constraints
$0 \le n_j'^* \le n_j$ (`main.tex:338`). -/
theorem isRoundedAllocation_respects_capacities {f : ℕ} {nCont : Fin f → ℝ} {B : ℤ}
    {nInt : Fin f → ℤ} {nCap : Fin f → ℤ}
    (hRound : IsRoundedAllocation nCont B nInt)
    (hBounds : ∀ j : Fin f, 0 ≤ nCont j ∧ nCont j ≤ (nCap j : ℝ)) (j : Fin f) :
    0 ≤ nInt j ∧ nInt j ≤ nCap j := by
  have hj := hRound.2 j
  have hb := hBounds j
  refine ⟨le_trans (Int.floor_nonneg.mpr hb.1) hj.1,
    le_trans hj.2 (Int.ceil_le.mpr hb.2)⟩

private lemma exists_int_between_sum_floor_ceil :
    ∀ (f : ℕ) (low high : Fin f → ℤ) (B : ℤ),
      (∀ j : Fin f, low j ≤ high j) →
      ∑ j : Fin f, low j ≤ B →
      B ≤ ∑ j : Fin f, high j →
      ∃ nInt : Fin f → ℤ, (∑ j : Fin f, nInt j = B) ∧
        ∀ j : Fin f, low j ≤ nInt j ∧ nInt j ≤ high j
  | 0, low, high, B, _, hLow, hHigh => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hLow hHigh
    have hB : B = 0 := le_antisymm hHigh hLow
    subst hB
    exact ⟨Fin.elim0, by simp, fun j ↦ Fin.elim0 j⟩
  | f + 1, low, high, B, hle, hLow, hHigh => by
    rw [Fin.sum_univ_castSucc] at hLow hHigh
    let low' : Fin f → ℤ := fun j ↦ low j.castSucc
    let high' : Fin f → ℤ := fun j ↦ high j.castSucc
    let xLast : ℤ := min (high (Fin.last f)) (B - ∑ j : Fin f, low' j)
    have hxLast_low : low (Fin.last f) ≤ xLast := le_min (hle (Fin.last f)) (by linarith)
    have hB'_low : ∑ j : Fin f, low' j ≤ B - xLast := by
      have : xLast ≤ B - ∑ j : Fin f, low' j := min_le_right _ _
      linarith
    have hB'_high : B - xLast ≤ ∑ j : Fin f, high' j := by
      have hSumLe : ∑ j : Fin f, low' j ≤ ∑ j : Fin f, high' j :=
        Finset.sum_le_sum fun j _ ↦ hle j.castSucc
      rcases min_cases (high (Fin.last f)) (B - ∑ j : Fin f, low' j) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        linarith [show xLast = min (high (Fin.last f)) (B - ∑ j : Fin f, low' j) from rfl]
    rcases exists_int_between_sum_floor_ceil f low' high' (B - xLast)
        (fun j ↦ hle j.castSucc) hB'_low hB'_high with ⟨nInt', hSum', hBounds'⟩
    refine ⟨Fin.snoc nInt' xLast, ?_, Fin.lastCases ?_ fun i ↦ ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      linarith
    · simpa only [Fin.snoc_last] using ⟨hxLast_low, min_le_left _ _⟩
    · simpa only [Fin.snoc_castSucc] using hBounds' i

/-- **Existence of a sum-preserving componentwise integer rounding (`main.tex:338, 340-349`)**:
for any continuous allocation $n^{\mathrm{cont}} : \mathrm{Fin}\, f \to \mathbb{R}$ summing to
an integer $B$, there exists $n'^* : \mathrm{Fin}\, f \to \mathbb{Z}$ satisfying
`IsRoundedAllocation nCont B nInt`. -/
theorem exists_isRoundedAllocation {f : ℕ} (nCont : Fin f → ℝ) (B : ℤ)
    (hSum : ∑ j : Fin f, nCont j = (B : ℝ)) :
    ∃ nInt : Fin f → ℤ, IsRoundedAllocation nCont B nInt := by
  have hLow : (∑ j : Fin f, (⌊nCont j⌋ : ℝ)) ≤ (B : ℝ) :=
    hSum ▸ Finset.sum_le_sum fun j _ ↦ Int.floor_le (nCont j)
  have hHigh : (B : ℝ) ≤ ∑ j : Fin f, (⌈nCont j⌉ : ℝ) :=
    hSum ▸ Finset.sum_le_sum fun j _ ↦ Int.le_ceil (nCont j)
  rw [← Int.cast_sum, Int.cast_le] at hLow hHigh
  exact exists_int_between_sum_floor_ceil f (fun j ↦ ⌊nCont j⌋) (fun j ↦ ⌈nCont j⌉) B
    (fun j ↦ Int.floor_le_ceil (nCont j)) hLow hHigh

/-- **Lemma 1, Equation (20) (Componentwise $\ell_\infty$ rounding error bound,
`main.tex:340-344`)**:
for any componentwise rounded integer allocation $\{n_j'^*\}$,
$$|n_j'^* - n_j^{\mathrm{cont}}| \le 1 \quad \text{for all } j = 1, \dots, f.$$ -/
theorem lemma1_rounding_coord_bound {f : ℕ} {nCont : Fin f → ℝ} {B : ℤ} {nInt : Fin f → ℤ}
    (hRound : IsRoundedAllocation nCont B nInt) (j : Fin f) :
    |(nInt j : ℝ) - nCont j| ≤ 1 := by
  rcases hRound.2 j with ⟨hFloor, hCeil⟩
  have hFloorR : (⌊nCont j⌋ : ℝ) ≤ (nInt j : ℝ) := Int.cast_le.mpr hFloor
  have hCeilR : (nInt j : ℝ) ≤ (⌈nCont j⌉ : ℝ) := Int.cast_le.mpr hCeil
  rw [abs_le]
  constructor <;> linarith [Int.sub_one_lt_floor (nCont j), Int.ceil_lt_add_one (nCont j)]

/-- **Lemma 1, Equation (20) (Supremum $\ell_\infty$ rounding error bound, `main.tex:342-344`)**:
$$\max_{j=1,\dots,f} |n_j'^* - n_j^{\mathrm{cont}}| \le 1.$$ -/
theorem lemma1_rounding_linf_bound {f : ℕ} [NeZero f] {nCont : Fin f → ℝ} {B : ℤ}
    {nInt : Fin f → ℤ} (hRound : IsRoundedAllocation nCont B nInt) :
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin f ↦ |(nInt j : ℝ) - nCont j|) ≤ 1 :=
  Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ lemma1_rounding_coord_bound hRound j

/-- **Lemma 1, Equation (21) (Cumulative $\ell_1$ rounding error bound, `main.tex:345-349`)**:
$$\|\mathbf{n}'^* - \mathbf{n}^{\mathrm{cont}}\|_1 =
\sum_{j=1}^f |n_j'^* - n_j^{\mathrm{cont}}| \le f.$$ -/
theorem lemma1_rounding_l1_bound {f : ℕ} {nCont : Fin f → ℝ} {B : ℤ} {nInt : Fin f → ℤ}
    (hRound : IsRoundedAllocation nCont B nInt) :
    ∑ j : Fin f, |(nInt j : ℝ) - nCont j| ≤ (f : ℝ) := by
  calc
    ∑ j : Fin f, |(nInt j : ℝ) - nCont j| ≤ ∑ _j : Fin f, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ lemma1_rounding_coord_bound hRound j
    _ = (f : ℝ) := by simp

/-- **End-to-end Lemma 1 on natural capacities and budget (`main.tex:338-353`)**:
for $f \ge 1$, natural capacities $n : \mathrm{Fin}\, f \to \mathbb{N}$, and natural budget
$B \le \sum_{j=1}^f n_j$, rounding the truncated water-filling allocation
$n^{\mathrm{cont}} = \mathrm{continuousWaterFill}\, n\, B$ produces an integer-feasible allocation
$n'^* : \mathrm{Fin}\, f \to \mathbb{N}$ satisfying `IsIntegerAllocationFeasible n B nInt`,
`IsRoundedAllocation nCont B (fun j ↦ (nInt j : ℤ))`, $\ell_\infty$ deviation $\le 1$, and
$\ell_1$ deviation $\le f$. -/
theorem exists_lemma1_waterFill_rounding {f : ℕ} [NeZero f] (n : Fin f → ℕ) (B : ℕ)
    (hB : B ≤ ∑ j : Fin f, n j) :
    let nCont : Fin f → ℝ := continuousWaterFill (fun j ↦ (n j : ℝ)) (B : ℝ)
    ∃ nInt : Fin f → ℕ,
      IsIntegerAllocationFeasible n B nInt ∧
      IsRoundedAllocation nCont (B : ℤ) (fun j ↦ (nInt j : ℤ)) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin f ↦ |(nInt j : ℝ) - nCont j|) ≤ 1 ∧
      ∑ j : Fin f, |(nInt j : ℝ) - nCont j| ≤ (f : ℝ) := by
  intro nCont
  have hBu : (B : ℝ) ≤ ∑ j : Fin f, (n j : ℝ) := by exact_mod_cast hB
  have hFeas := isContinuousAllocationFeasible_continuousWaterFill
    (fun j ↦ Nat.cast_nonneg (n j)) (Nat.cast_nonneg B) hBu
  have hSumZ : ∑ j : Fin f, nCont j = ((B : ℤ) : ℝ) := by rw [hFeas.1]; norm_cast
  rcases exists_isRoundedAllocation nCont (B : ℤ) hSumZ with ⟨nZ, hRoundZ⟩
  have hCapZ : ∀ j : Fin f, 0 ≤ nZ j ∧ nZ j ≤ (n j : ℤ) :=
    isRoundedAllocation_respects_capacities hRoundZ
      (fun k ↦ ⟨(hFeas.2 k).1, by rw [Int.cast_natCast]; exact (hFeas.2 k).2⟩)
  let nInt : Fin f → ℕ := fun j ↦ (nZ j).toNat
  have hEqZ : (fun j : Fin f ↦ (nInt j : ℤ)) = nZ :=
    funext fun j ↦ Int.toNat_of_nonneg (hCapZ j).1
  have hRoundN : IsRoundedAllocation nCont (B : ℤ) (fun j ↦ (nInt j : ℤ)) := hEqZ ▸ hRoundZ
  have hIntFeas : IsIntegerAllocationFeasible n B nInt :=
    ⟨Int.ofNat.inj (by simpa using hRoundN.1),
      fun j ↦ Int.ofNat_le.mp (congrFun hEqZ j ▸ (hCapZ j).2)⟩
  have hEqR : ∀ j : Fin f, ((nInt j : ℕ) : ℝ) = (nZ j : ℝ) := fun j ↦ by
    exact_mod_cast congrFun hEqZ j
  exact ⟨nInt, hIntFeas, hRoundN, by simpa only [hEqR] using lemma1_rounding_linf_bound hRoundZ,
    by simpa only [hEqR] using lemma1_rounding_l1_bound hRoundZ⟩

end RoundingErrorBound

end Papers.arxiv_2508_21755

end
