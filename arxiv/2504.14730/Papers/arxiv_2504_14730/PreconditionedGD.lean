module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Juan Felipe Gomez, Shahab
   Asoodeh, Flavio P. Calmon, Oliver Kosut, Lalitha Sankar, "Optimizing Noise Distributions for
   Differential Privacy", arXiv:2504.14730 (v1), https://arxiv.org/abs/2504.14730. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2504_14730.ConstraintPreconditioning
public import Papers.arxiv_2504_14730.ConvexOptimization
public import Papers.arxiv_2504_14730.GaussianInit

/-!
# Preconditioned Gradient Descent and End-to-End Optimal Noise Algorithm

This module formalizes the projected gradient operator, positivity step-size upper bound
$\mu^{\mathrm{ub}}$, dyadic backtracking line search, and $K$-iteration invariants of Algorithm 3
(`alg:one-step-GD`) in Section 4, together with the end-to-end optimal noise algorithm
pipeline of Algorithm 1 (`alg:optimal_noise`) in Section 1 of Gilani et al.
(`arXiv:2504.14730v1`).

## Main declarations

- `Papers.arxiv_2504_14730.precondGrad`, `projectedGrad`, `pgdCandidate`,
  `mulVec_pgdCandidate_eq`, `dotProduct_grad_pgdCandidate_sub`, `posIndices`, `stepSizeUB`,
  `exists_pos_of_row0_pos_of_ne_zero`, `pgdCandidate_nonneg`, `pgdCandidate_pos`,
  `exists_pgdCandidate_eq_zero_at_stepSizeUB`: projected gradient, affine constraint preservation,
  first-order descent, positivity bound $\mu^{\mathrm{ub}}$, and strict interior preservation.
- `Papers.arxiv_2504_14730.dyadicStepGrid`, `backtrackingStep`, `algOneStepGD`, `algGDLoop`,
  `algGDLoop_pos`, `mulVec_algGDLoop_eq`, `contConstraint_invariant_algGDLoop`,
  `discConstraint_invariant_algGDLoop`, `obj_backtrackingStep_le`,
  `exists_strict_descent_algGDLoop_witness`: Algorithm 3 loop, $K$-step invariants, and witness.
- `Papers.arxiv_2504_14730.worstCaseShiftIndex`, `rdpFiniteObj`, `rdpFiniteGrad`,
  `rdpAlphaUpdate`, `noiseConstraintMatrix`, `algOptimalNoise`,
  `algOptimalNoise_invariants`, `algOptimalNoise_continuous_dp`, `algOptimalNoise_discrete_dp`:
  Algorithm 1 end-to-end optimal noise distribution pipeline, feasibility/variance preservation,
  and $(\varepsilon, \delta)$-DP composition guarantees.

## Source correspondence

From `main.tex` (`arXiv:2504.14730v1`):
- Algorithm 1 (`alg:optimal_noise`, `main.tex:159-178, 684`): `algOptimalNoise`,
  `algOptimalNoise_invariants`, `algOptimalNoise_continuous_dp`, `algOptimalNoise_discrete_dp`.
- Projected gradient, $\mu^{\mathrm{ub}}$, and Algorithm 3 (`alg:one-step-GD`,
  `main.tex:595-664, 876-884`): `precondGrad`, `projectedGrad`, `mulVec_projectedGrad`,
  `dotProduct_projectedGrad_right`, `pgdCandidate`, `mulVec_pgdCandidate_eq`,
  `dotProduct_grad_pgdCandidate_sub`, `exists_pos_of_row0_pos_of_ne_zero`, `posIndices`,
  `stepSizeUB`, `pgdCandidate_nonneg`, `pgdCandidate_pos`,
  `exists_pgdCandidate_eq_zero_at_stepSizeUB`, `dyadicStepGrid`, `backtrackingStep`,
  `obj_backtrackingStep_le`, `algOneStepGD`, `algGDLoop`, `algGDLoop_pos`, `mulVec_algGDLoop_eq`,
  `worstCaseShiftIndex`, `rdpFiniteObj`, `rdpFiniteGrad`, `rdpAlphaUpdate`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2504_14730

section ProjectedGradientAndStepBound

/-- Preconditioned gradient $\mathbf{g} = \mathbf{M}^{-1}\nabla_{\mathbf{p}} f$ in scaled
coordinates. -/
@[nolint defsWithUnderscore]
noncomputable def precondGrad {N : ℕ} (p grad : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  precondInvMatrix p *ᵥ grad

/-- Orthogonal projection
$\mathbf{g}^{\mathrm{proj}} = \mathbf{g} - \mathbf{B}^+\mathbf{B}\mathbf{g}$ onto
$\ker(\mathbf{B})$. -/
@[nolint defsWithUnderscore]
noncomputable def projectedGrad {N : ℕ} (B : Matrix (Fin 2) (Fin (N + 1)) ℝ)
    (g : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  g - (moorePenroseRightInverse B * B) *ᵥ g

/-- Candidate iterate $\hat{\mathbf{p}}(\mu) = \mathbf{M}^{-1}(\mathbf{1} - \mu\mathbf{v})$ along
direction $\mathbf{v}$ with step size $\mu$. -/
@[nolint defsWithUnderscore]
noncomputable def pgdCandidate {N : ℕ} (p v : Fin (N + 1) → ℝ) (μ : ℝ) : Fin (N + 1) → ℝ :=
  precondInvMatrix p *ᵥ ((fun _ ↦ (1 : ℝ)) - μ • v)

@[simp] lemma precondGrad_apply {N : ℕ} (p grad : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    precondGrad p grad i = p i * grad i := by simp [precondGrad]

lemma projectedGrad_def {N : ℕ} (B : Matrix (Fin 2) (Fin (N + 1)) ℝ) (g : Fin (N + 1) → ℝ) :
    projectedGrad B g = g - (moorePenroseRightInverse B * B) *ᵥ g := by rfl

private lemma projectedGrad_eq_one_sub_mulVec {N : ℕ} (B : Matrix (Fin 2) (Fin (N + 1)) ℝ)
    (g : Fin (N + 1) → ℝ) : projectedGrad B g = (1 - moorePenroseRightInverse B * B) *ᵥ g := by
  rw [projectedGrad_def, sub_mulVec, one_mulVec]

@[simp] lemma pgdCandidate_apply {N : ℕ} (p v : Fin (N + 1) → ℝ) (μ : ℝ) (i : Fin (N + 1)) :
    pgdCandidate p v μ i = p i * (1 - μ * v i) := by simp [pgdCandidate]

@[simp] lemma pgdCandidate_zero {N : ℕ} (p v : Fin (N + 1) → ℝ) : pgdCandidate p v 0 = p := by
  ext i; simp

/-- Nullspace membership $\mathbf{B}\mathbf{g}^{\mathrm{proj}} = 0$ whenever
$\det(\mathbf{B}\mathbf{B}^T)$ is invertible. -/
theorem mulVec_projectedGrad {N : ℕ} {B : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    (hdet : IsUnit (B * Bᵀ).det) (g : Fin (N + 1) → ℝ) : B *ᵥ projectedGrad B g = 0 := by
  rw [projectedGrad_def, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
    moorePenroseRightInverse_mul_left hdet, Matrix.one_mul, sub_self]

/-- Idempotence of `projectedGrad` when $\det(\mathbf{B}\mathbf{B}^T)$ is invertible. -/
theorem projectedGrad_idempotent {N : ℕ} {B : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    (hdet : IsUnit (B * Bᵀ).det) (g : Fin (N + 1) → ℝ) :
    projectedGrad B (projectedGrad B g) = projectedGrad B g := by
  rw [projectedGrad_eq_one_sub_mulVec, projectedGrad_eq_one_sub_mulVec, mulVec_mulVec]
  congr 1
  rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one,
    moorePenroseRightInverse_mul_idempotent hdet, sub_self, sub_zero]

/-- Self-adjoint idempotence identity
$\langle \mathbf{g}, \mathbf{g}^{\mathrm{proj}} \rangle =
\langle \mathbf{g}^{\mathrm{proj}}, \mathbf{g}^{\mathrm{proj}} \rangle$ when
$\det(\mathbf{B}\mathbf{B}^T)$ is invertible. -/
theorem dotProduct_projectedGrad_right {N : ℕ} {B : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    (hdet : IsUnit (B * Bᵀ).det) (g : Fin (N + 1) → ℝ) :
    g ⬝ᵥ projectedGrad B g = projectedGrad B g ⬝ᵥ projectedGrad B g := by
  let P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := 1 - moorePenroseRightInverse B * B
  have hPt : Pᵀ = P := by
    dsimp only [P]; rw [transpose_sub, transpose_one, transpose_moorePenroseRightInverse_mul]
  have hP2 : P * P = P := by
    dsimp only [P]; rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one,
      moorePenroseRightInverse_mul_idempotent hdet, sub_self, sub_zero]
  calc g ⬝ᵥ projectedGrad B g
      = g ⬝ᵥ ((P * P) *ᵥ g) := by rw [projectedGrad_eq_one_sub_mulVec, hP2]
    _ = g ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ g)) := by rw [hPt, mulVec_mulVec]
    _ = (g ᵥ* Pᵀ) ⬝ᵥ (P *ᵥ g) := dotProduct_mulVec g Pᵀ (P *ᵥ g)
    _ = projectedGrad B g ⬝ᵥ projectedGrad B g := by
        rw [vecMul_transpose, ← projectedGrad_eq_one_sub_mulVec]

/-- Exact linear constraint preservation: if $\mathbf{A}\mathbf{p} = \mathbf{b}$ and
$\det(\mathbf{B}\mathbf{B}^T)$ is invertible for $\mathbf{B} = \mathbf{A}\mathbf{M}^{-1}$, then
$\mathbf{A}\hat{\mathbf{p}}(\mu) = \mathbf{b}$ for every step size $\mu \in \mathbb{R}$. -/
theorem mulVec_pgdCandidate_eq {N : ℕ} {A : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    {p : Fin (N + 1) → ℝ} {b : Fin 2 → ℝ} (hp_eq : A *ᵥ p = b)
    (hdet : IsUnit (transformedConstraintMatrix A p * (transformedConstraintMatrix A p)ᵀ).det)
    (g : Fin (N + 1) → ℝ) (μ : ℝ) :
    A *ᵥ pgdCandidate p (projectedGrad (transformedConstraintMatrix A p) g) μ = b := by
  rw [pgdCandidate, mulVec_mulVec, ← transformedConstraintMatrix_def, mulVec_sub, mulVec_smul,
    transformedConstraintMatrix_mulVec_ones, mulVec_projectedGrad hdet g, hp_eq, smul_zero,
    sub_zero]

/-- First-order directional descent identity
$\langle \nabla f(\mathbf{p}), \hat{\mathbf{p}}(\mu) - \mathbf{p} \rangle =
-\mu \|\mathbf{g}^{\mathrm{proj}}\|_2^2$. -/
theorem dotProduct_grad_pgdCandidate_sub {N : ℕ} {B : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    (hdet : IsUnit (B * Bᵀ).det) (p grad : Fin (N + 1) → ℝ) (μ : ℝ) :
    grad ⬝ᵥ (pgdCandidate p (projectedGrad B (precondGrad p grad)) μ - p) =
      -μ * (projectedGrad B (precondGrad p grad) ⬝ᵥ projectedGrad B (precondGrad p grad)) := by
  set g_proj := projectedGrad B (precondGrad p grad)
  have hsub : grad ⬝ᵥ (pgdCandidate p g_proj μ - p) = -μ * (precondGrad p grad ⬝ᵥ g_proj) := by
    simp only [dotProduct, Pi.sub_apply, pgdCandidate_apply, precondGrad_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub, dotProduct_projectedGrad_right hdet (precondGrad p grad)]

/-- Strict first-order directional descent whenever $\mu > 0$ and the projected preconditioned
gradient is nonzero. -/
theorem dotProduct_grad_pgdCandidate_sub_lt_zero {N : ℕ} {B : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    (hdet : IsUnit (B * Bᵀ).det) (p grad : Fin (N + 1) → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hne : projectedGrad B (precondGrad p grad) ≠ 0) :
    grad ⬝ᵥ (pgdCandidate p (projectedGrad B (precondGrad p grad)) μ - p) < 0 := by
  rw [dotProduct_grad_pgdCandidate_sub hdet p grad μ]
  set g_proj := projectedGrad B (precondGrad p grad)
  have hpos : 0 < g_proj ⬝ᵥ g_proj :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (g_proj i))
      (Ne.symm (dotProduct_self_eq_zero.not.mpr hne))
  nlinarith

/-- Any nonzero vector in $\ker(\mathbf{B})$ has at least one strictly positive coordinate whenever
row $0$ of $\mathbf{A}$ and $\mathbf{p}$ are coordinatewise strictly positive. -/
theorem exists_pos_of_row0_pos_of_ne_zero {N : ℕ} {A : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    (hA0 : ∀ i, 0 < A 0 i) {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i)
    {v : Fin (N + 1) → ℝ} (hv0 : transformedConstraintMatrix A p *ᵥ v = 0) (hv_ne : v ≠ 0) :
    ∃ i, 0 < v i := by
  by_contra hno; push Not at hno
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have hrow0 : ∑ i : Fin (N + 1), (A 0 i * p i) * v i = 0 := by
    simpa [mulVec, dotProduct] using congrFun hv0 0
  have hsum_neg : ∑ i : Fin (N + 1), (A 0 i * p i) * v i < 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact add_lt_of_lt_of_nonpos
      (mul_neg_of_pos_of_neg (mul_pos (hA0 i₀) (hp i₀)) (lt_of_le_of_ne (hno i₀) hi₀))
      (Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos
        (mul_pos (hA0 i) (hp i)).le (hno i))
  exact hsum_neg.ne hrow0

/-- Finite index set $\{i \in \{0, \dots, N\} \mid v_i > 0\}$ of strictly positive coordinates. -/
@[nolint defsWithUnderscore]
noncomputable def posIndices {N : ℕ} (v : Fin (N + 1) → ℝ) : Finset (Fin (N + 1)) :=
  have _ := Classical.propDecidable
  Finset.univ.filter fun i ↦ 0 < v i

@[simp] lemma mem_posIndices {N : ℕ} {v : Fin (N + 1) → ℝ} {i : Fin (N + 1)} :
    i ∈ posIndices v ↔ 0 < v i := by simp [posIndices]

lemma nonempty_posIndices_iff {N : ℕ} {v : Fin (N + 1) → ℝ} :
    (posIndices v).Nonempty ↔ ∃ i, 0 < v i := by simp [Finset.Nonempty]

lemma posIndices_eq_empty_iff {N : ℕ} {v : Fin (N + 1) → ℝ} :
    posIndices v = ∅ ↔ ∀ i, v i ≤ 0 := by simp [Finset.eq_empty_iff_forall_notMem]

/-- Positivity step-size upper bound $\mu^{\mathrm{ub}} = \min_{v_i > 0} \frac{1}{v_i}$,
defaulting to $1$ when $v$ has no strictly positive coordinates. -/
@[nolint defsWithUnderscore]
noncomputable def stepSizeUB {N : ℕ} (v : Fin (N + 1) → ℝ) : ℝ :=
  if h : (posIndices v).Nonempty then (posIndices v).inf' h fun i ↦ 1 / v i else 1

/-- `stepSizeUB v` is strictly positive when `posIndices v` is nonempty. -/
theorem stepSizeUB_pos_of_nonempty {N : ℕ} {v : Fin (N + 1) → ℝ}
    (h : (posIndices v).Nonempty) : 0 < stepSizeUB v := by
  rw [stepSizeUB, dite_eq_left_of_eq_true (eq_true h), Finset.lt_inf'_iff]
  exact fun i hi ↦ one_div_pos.mpr (mem_posIndices.mp hi)

/-- `stepSizeUB v` is strictly positive for every vector $v$. -/
theorem stepSizeUB_pos {N : ℕ} (v : Fin (N + 1) → ℝ) : 0 < stepSizeUB v := by
  by_cases h : (posIndices v).Nonempty
  · exact stepSizeUB_pos_of_nonempty h
  · rw [stepSizeUB, dite_eq_right_of_eq_false (eq_false h)]; exact zero_lt_one

lemma stepSizeUB_le_one_div {N : ℕ} {v : Fin (N + 1) → ℝ} {i : Fin (N + 1)} (hi : 0 < v i) :
    stepSizeUB v ≤ 1 / v i := by
  have hmem : i ∈ posIndices v := mem_posIndices.mpr hi
  rw [stepSizeUB, dite_eq_left_of_eq_true (eq_true ⟨i, hmem⟩)]
  exact Finset.inf'_le (fun j ↦ 1 / v j) hmem

/-- Nonnegativity of $\hat{\mathbf{p}}(\mu)$ for all $0 \le \mu \le \mu^{\mathrm{ub}}$ whenever
$p \ge 0$ coordinatewise. -/
theorem pgdCandidate_nonneg {N : ℕ} {p v : Fin (N + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ_le : μ ≤ stepSizeUB v) (i : Fin (N + 1)) :
    0 ≤ pgdCandidate p v μ i := by
  rw [pgdCandidate_apply]; refine mul_nonneg (hp i) (sub_nonneg.mpr ?_)
  rcases le_or_gt (v i) 0 with hvi | hvi
  · exact (mul_nonpos_of_nonneg_of_nonpos hμ0 hvi).trans zero_le_one
  · exact (mul_le_mul_of_nonneg_right (hμ_le.trans (stepSizeUB_le_one_div hvi)) hvi.le).trans_eq
      (one_div_mul_cancel hvi.ne')

/-- When $v$ has no strictly positive coordinates, $\hat{\mathbf{p}}(\mu) \ge 0$ for all
$\mu \ge 0$ whenever $p \ge 0$. -/
theorem pgdCandidate_nonneg_of_posIndices_eq_empty {N : ℕ} {p v : Fin (N + 1) → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hempty : posIndices v = ∅) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (i : Fin (N + 1)) : 0 ≤ pgdCandidate p v μ i := by
  rw [pgdCandidate_apply]
  exact mul_nonneg (hp i) (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hμ0
    (posIndices_eq_empty_iff.mp hempty i)).trans zero_le_one))

/-- Strict positivity (interior feasibility) of $\hat{\mathbf{p}}(\mu)$ for all
$0 \le \mu < \mu^{\mathrm{ub}}$ whenever $p > 0$ coordinatewise. -/
theorem pgdCandidate_pos {N : ℕ} {p v : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ_lt : μ < stepSizeUB v) (i : Fin (N + 1)) :
    0 < pgdCandidate p v μ i := by
  rw [pgdCandidate_apply]; refine mul_pos (hp i) (sub_pos.mpr ?_)
  rcases le_or_gt (v i) 0 with hvi | hvi
  · exact (mul_nonpos_of_nonneg_of_nonpos hμ0 hvi).trans_lt zero_lt_one
  · exact (mul_lt_mul_of_pos_right (hμ_lt.trans_le (stepSizeUB_le_one_div hvi)) hvi).trans_eq
      (one_div_mul_cancel hvi.ne')

/-- When $v$ has no strictly positive coordinates, $\hat{\mathbf{p}}(\mu) > 0$ for all
$\mu \ge 0$ whenever $p > 0$. -/
theorem pgdCandidate_pos_of_posIndices_eq_empty {N : ℕ} {p v : Fin (N + 1) → ℝ}
    (hp : ∀ i, 0 < p i) (hempty : posIndices v = ∅) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (i : Fin (N + 1)) : 0 < pgdCandidate p v μ i := by
  rw [pgdCandidate_apply]
  exact mul_pos (hp i) (sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hμ0
    (posIndices_eq_empty_iff.mp hempty i)).trans_lt zero_lt_one))

/-- Every halved dyadic step size $\mu^{\mathrm{ub}} / 2^m$ with $m \ge 1$ preserves strict
positivity $\hat{\mathbf{p}}(\mu^{\mathrm{ub}} / 2^m) > 0$ whenever $p > 0$. -/
theorem pgdCandidate_pos_div_two_pow {N : ℕ} {p v : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i)
    {m : ℕ} (hm : 1 ≤ m) (i : Fin (N + 1)) :
    0 < pgdCandidate p v (stepSizeUB v / (2 : ℝ) ^ m) i := by
  have hub : 0 < stepSizeUB v := stepSizeUB_pos v
  have hpow : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ one_lt_two (Nat.one_le_iff_ne_zero.mp hm)
  exact pgdCandidate_pos hp (div_nonneg hub.le (zero_lt_one.trans hpow).le)
    (div_lt_self hub hpow) i

/-- Boundary attainment at $\mu = \mu^{\mathrm{ub}}$: whenever `posIndices v` is nonempty, at least
one coordinate of $\hat{\mathbf{p}}(\mu^{\mathrm{ub}})$ hits zero. -/
theorem exists_pgdCandidate_eq_zero_at_stepSizeUB {N : ℕ} (p : Fin (N + 1) → ℝ)
    {v : Fin (N + 1) → ℝ} (h : (posIndices v).Nonempty) :
    ∃ i, pgdCandidate p v (stepSizeUB v) i = 0 := by
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_inf' h fun j ↦ 1 / v j
  refine ⟨i, ?_⟩
  rw [pgdCandidate_apply, stepSizeUB, dite_eq_left_of_eq_true (eq_true h), hi_eq,
    one_div_mul_cancel (mem_posIndices.mp hi_mem).ne', sub_self, mul_zero]

end ProjectedGradientAndStepBound

section BacktrackingAndGDLoop

/-- Eleven-point dyadic backtracking step-size grid
$[\mu^{\mathrm{ub}}, \mu^{\mathrm{ub}}/2, \dots, \mu^{\mathrm{ub}}/2^{10}]$. -/
@[nolint defsWithUnderscore]
noncomputable def dyadicStepGrid (μ_ub : ℝ) : List ℝ :=
  (List.range 11).map fun m ↦ μ_ub / (2 : ℝ) ^ m

private noncomputable def btFoldStep {N : ℕ} (obj : (Fin (N + 1) → ℝ) → ℝ)
    (p g_proj : Fin (N + 1) → ℝ) (acc : (Fin (N + 1) → ℝ) × ℝ) (μ : ℝ) :
    (Fin (N + 1) → ℝ) × ℝ :=
  have _ := Classical.propDecidable
  let p_hat := pgdCandidate p g_proj μ
  if (∀ i, 0 < p_hat i) ∧ obj p_hat < acc.2 then (p_hat, obj p_hat) else acc

/-- Backtracking line search step selecting the strictly positive dyadic candidate achieving the
smallest objective value below `obj p`, or retaining `p` if none improves. -/
@[nolint defsWithUnderscore]
noncomputable def backtrackingStep {N : ℕ} (obj : (Fin (N + 1) → ℝ) → ℝ)
    (p g_proj : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  ((dyadicStepGrid (stepSizeUB g_proj)).foldl (btFoldStep obj p g_proj) (p, obj p)).1

/-- One iteration of preconditioned projected gradient descent with dyadic backtracking line search
and periodic parameter update whenever `k % T = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def algOneStepGD {N : ℕ} (A : Matrix (Fin 2) (Fin (N + 1)) ℝ)
    (obj : ℝ → (Fin (N + 1) → ℝ) → ℝ)
    (gradObj : ℝ → (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ))
    (alphaUpdate : (Fin (N + 1) → ℝ) → ℝ → ℝ)
    (T k : ℕ) (p : Fin (N + 1) → ℝ) (α : ℝ) : (Fin (N + 1) → ℝ) × ℝ :=
  let g_proj := projectedGrad (transformedConstraintMatrix A p) (precondGrad p (gradObj α p))
  let p_next := backtrackingStep (obj α) p g_proj
  (p_next, if k % T = 0 then alphaUpdate p_next α else α)

/-- $K$-iteration loop of preconditioned projected gradient descent executing steps
$k = 1, \dots, K$ from initial pair $(p_0, \alpha_0)$. -/
@[nolint defsWithUnderscore]
noncomputable def algGDLoop {N : ℕ} (A : Matrix (Fin 2) (Fin (N + 1)) ℝ)
    (obj : ℝ → (Fin (N + 1) → ℝ) → ℝ)
    (gradObj : ℝ → (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ))
    (alphaUpdate : (Fin (N + 1) → ℝ) → ℝ → ℝ)
    (T : ℕ) : ℕ → (Fin (N + 1) → ℝ) → ℝ → (Fin (N + 1) → ℝ) × ℝ
  | 0, p₀, α₀ => (p₀, α₀)
  | K + 1, p₀, α₀ =>
    let prev := algGDLoop A obj gradObj alphaUpdate T K p₀ α₀
    algOneStepGD A obj gradObj alphaUpdate T (K + 1) prev.1 prev.2

lemma dyadicStepGrid_def (μ_ub : ℝ) :
    dyadicStepGrid μ_ub = (List.range 11).map fun m ↦ μ_ub / (2 : ℝ) ^ m := by rfl

lemma algOneStepGD_def {N : ℕ} (A : Matrix (Fin 2) (Fin (N + 1)) ℝ)
    (obj : ℝ → (Fin (N + 1) → ℝ) → ℝ) (gradObj : ℝ → (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ))
    (alphaUpdate : (Fin (N + 1) → ℝ) → ℝ → ℝ) (T k : ℕ) (p : Fin (N + 1) → ℝ) (α : ℝ) :
    algOneStepGD A obj gradObj alphaUpdate T k p α =
      let g_proj := projectedGrad (transformedConstraintMatrix A p) (precondGrad p (gradObj α p))
      let p_next := backtrackingStep (obj α) p g_proj
      (p_next, if k % T = 0 then alphaUpdate p_next α else α) := by rfl

@[simp] lemma algGDLoop_zero {N : ℕ} (A : Matrix (Fin 2) (Fin (N + 1)) ℝ)
    (obj : ℝ → (Fin (N + 1) → ℝ) → ℝ) (gradObj : ℝ → (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ))
    (alphaUpdate : (Fin (N + 1) → ℝ) → ℝ → ℝ) (T : ℕ) (p₀ : Fin (N + 1) → ℝ) (α₀ : ℝ) :
    algGDLoop A obj gradObj alphaUpdate T 0 p₀ α₀ = (p₀, α₀) := by rfl

@[simp] lemma algGDLoop_succ {N : ℕ} (A : Matrix (Fin 2) (Fin (N + 1)) ℝ)
    (obj : ℝ → (Fin (N + 1) → ℝ) → ℝ) (gradObj : ℝ → (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ))
    (alphaUpdate : (Fin (N + 1) → ℝ) → ℝ → ℝ) (T K : ℕ) (p₀ : Fin (N + 1) → ℝ) (α₀ : ℝ) :
    algGDLoop A obj gradObj alphaUpdate T (K + 1) p₀ α₀ =
      algOneStepGD A obj gradObj alphaUpdate T (K + 1)
        (algGDLoop A obj gradObj alphaUpdate T K p₀ α₀).1
        (algGDLoop A obj gradObj alphaUpdate T K p₀ α₀).2 := by rfl

private lemma foldl_btFoldStep_invariant {N : ℕ} (obj : (Fin (N + 1) → ℝ) → ℝ)
    (p g_proj : Fin (N + 1) → ℝ) :
    ∀ (L : List ℝ) (acc : (Fin (N + 1) → ℝ) × ℝ), acc.2 = obj acc.1 →
      (acc.1 = p ∨ ∃ μ, acc.1 = pgdCandidate p g_proj μ ∧ ∀ i, 0 < acc.1 i) →
      let res := L.foldl (btFoldStep obj p g_proj) acc
      res.2 = obj res.1 ∧ res.2 ≤ acc.2 ∧
        (res.1 = p ∨ ∃ μ, res.1 = pgdCandidate p g_proj μ ∧ ∀ i, 0 < res.1 i) ∧
        (∀ μ ∈ L, (∀ i, 0 < pgdCandidate p g_proj μ i) → res.2 ≤ obj (pgdCandidate p g_proj μ))
  | [], acc, hval, hform =>
    ⟨hval, le_rfl, hform, fun _ hmem _ ↦ False.elim (List.not_mem_nil hmem)⟩
  | μ :: L, acc, hval, hform => by
    let acc' := btFoldStep obj p g_proj acc μ
    have hstep : acc'.2 = obj acc'.1 ∧ acc'.2 ≤ acc.2 ∧
        (acc'.1 = p ∨ ∃ μ', acc'.1 = pgdCandidate p g_proj μ' ∧ ∀ i, 0 < acc'.1 i) ∧
        ((∀ i, 0 < pgdCandidate p g_proj μ i) → acc'.2 ≤ obj (pgdCandidate p g_proj μ)) := by
      dsimp only [acc', btFoldStep]; split_ifs with hcond
      · exact ⟨rfl, hcond.2.le, Or.inr ⟨μ, rfl, hcond.1⟩, fun _ ↦ le_rfl⟩
      · exact ⟨hval, le_rfl, hform, fun hpos ↦ by
          by_contra hlt; exact hcond ⟨hpos, lt_of_not_ge hlt⟩⟩
    obtain ⟨ih_val, ih_le, ih_form, ih_mem⟩ :=
      foldl_btFoldStep_invariant obj p g_proj L acc' hstep.1 hstep.2.2.1
    refine ⟨ih_val, ih_le.trans hstep.2.1, ih_form, fun ν hν hν_pos ↦ ?_⟩
    rcases List.mem_cons.mp hν with rfl | hνL
    · exact ih_le.trans (hstep.2.2.2 hν_pos)
    · exact ih_mem ν hνL hν_pos

/-- Single-step objective monotonicity: `backtrackingStep` never increases `obj`. -/
theorem obj_backtrackingStep_le {N : ℕ} (obj : (Fin (N + 1) → ℝ) → ℝ)
    (p g_proj : Fin (N + 1) → ℝ) : obj (backtrackingStep obj p g_proj) ≤ obj p := by
  obtain ⟨hval, hle, _, _⟩ :=
    foldl_btFoldStep_invariant obj p g_proj (dyadicStepGrid (stepSizeUB g_proj)) (p, obj p) rfl
      (Or.inl rfl)
  simpa [backtrackingStep, hval] using hle

/-- Optimality of `backtrackingStep` over all strictly positive candidates in `dyadicStepGrid`. -/
theorem obj_backtrackingStep_le_of_mem_dyadicStepGrid {N : ℕ} (obj : (Fin (N + 1) → ℝ) → ℝ)
    (p g_proj : Fin (N + 1) → ℝ) {μ : ℝ} (hμ : μ ∈ dyadicStepGrid (stepSizeUB g_proj))
    (hpos : ∀ i, 0 < pgdCandidate p g_proj μ i) :
    obj (backtrackingStep obj p g_proj) ≤ obj (pgdCandidate p g_proj μ) := by
  obtain ⟨hval, _, _, hmem⟩ :=
    foldl_btFoldStep_invariant obj p g_proj (dyadicStepGrid (stepSizeUB g_proj)) (p, obj p) rfl
      (Or.inl rfl)
  simpa [backtrackingStep, hval] using hmem μ hμ hpos

/-- Strict coordinatewise positivity is preserved by `backtrackingStep`. -/
theorem backtrackingStep_pos {N : ℕ} (obj : (Fin (N + 1) → ℝ) → ℝ)
    {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i) (g_proj : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    0 < backtrackingStep obj p g_proj i := by
  obtain ⟨_, _, hform, _⟩ :=
    foldl_btFoldStep_invariant obj p g_proj (dyadicStepGrid (stepSizeUB g_proj)) (p, obj p) rfl
      (Or.inl rfl)
  rcases hform with heq | ⟨_, _, hpos⟩
  · simpa [backtrackingStep, heq] using hp i
  · exact hpos i

/-- Exact linear constraints $\mathbf{A}\mathbf{p} = \mathbf{b}$ are preserved by
`backtrackingStep` along the projected gradient direction. -/
theorem mulVec_backtrackingStep_eq {N : ℕ} {A : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    (obj : (Fin (N + 1) → ℝ) → ℝ) {p : Fin (N + 1) → ℝ} {b : Fin 2 → ℝ} (hp_eq : A *ᵥ p = b)
    (hdet : IsUnit (transformedConstraintMatrix A p * (transformedConstraintMatrix A p)ᵀ).det)
    (g : Fin (N + 1) → ℝ) :
    A *ᵥ backtrackingStep obj p (projectedGrad (transformedConstraintMatrix A p) g) = b := by
  set g_proj := projectedGrad (transformedConstraintMatrix A p) g
  obtain ⟨_, _, hform, _⟩ :=
    foldl_btFoldStep_invariant obj p g_proj (dyadicStepGrid (stepSizeUB g_proj)) (p, obj p) rfl
      (Or.inl rfl)
  rcases hform with heq | ⟨μ, hcand, _⟩
  · simpa [backtrackingStep, heq] using hp_eq
  · simpa [backtrackingStep, hcand] using mulVec_pgdCandidate_eq hp_eq hdet g μ

section LoopInvariants

variable {N : ℕ} (obj : ℝ → (Fin (N + 1) → ℝ) → ℝ)
  (gradObj : ℝ → (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ))
  (alphaUpdate : (Fin (N + 1) → ℝ) → ℝ → ℝ)

/-- One step of `algOneStepGD` preserves coordinatewise strict positivity. -/
theorem algOneStepGD_pos (A : Matrix (Fin 2) (Fin (N + 1)) ℝ) (T k : ℕ)
    {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i) (α : ℝ) (i : Fin (N + 1)) :
    0 < (algOneStepGD A obj gradObj alphaUpdate T k p α).1 i :=
  backtrackingStep_pos (obj α) hp _ i

/-- One step of `algOneStepGD` preserves $\mathbf{A}\mathbf{p} = \mathbf{b}$ whenever
`A.mulVecLin` is surjective and $p > 0$ coordinatewise. -/
theorem mulVec_algOneStepGD_eq {A : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    (hA : Function.Surjective A.mulVecLin) (T k : ℕ) {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i)
    {b : Fin 2 → ℝ} (hp_eq : A *ᵥ p = b) (α : ℝ) :
    A *ᵥ (algOneStepGD A obj gradObj alphaUpdate T k p α).1 = b :=
  mulVec_backtrackingStep_eq (obj α) hp_eq
    (isUnit_det_transformedConstraintMatrix_mul_transpose hA hp) _

/-- All $K$ iterations of `algGDLoop` preserve strict coordinatewise positivity $p_K > 0$ from any
strictly positive initialization $p_0 > 0$. -/
theorem algGDLoop_pos (A : Matrix (Fin 2) (Fin (N + 1)) ℝ) (T K : ℕ)
    {p₀ : Fin (N + 1) → ℝ} (hp₀ : ∀ i, 0 < p₀ i) (α₀ : ℝ) (i : Fin (N + 1)) :
    0 < (algGDLoop A obj gradObj alphaUpdate T K p₀ α₀).1 i := by
  induction K generalizing i with
  | zero => exact hp₀ i
  | succ K ih => exact algOneStepGD_pos obj gradObj alphaUpdate A T (K + 1) ih _ i

/-- All $K$ iterations of `algGDLoop` preserve exact linear constraints
$\mathbf{A}\mathbf{p}_K = \mathbf{b}$ whenever `A.mulVecLin` is surjective and $p_0 > 0$
satisfies $\mathbf{A}\mathbf{p}_0 = \mathbf{b}$. -/
theorem mulVec_algGDLoop_eq {A : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    (hA : Function.Surjective A.mulVecLin) (T K : ℕ) {p₀ : Fin (N + 1) → ℝ}
    (hp₀ : ∀ i, 0 < p₀ i) {b : Fin 2 → ℝ} (hp₀_eq : A *ᵥ p₀ = b) (α₀ : ℝ) :
    A *ᵥ (algGDLoop A obj gradObj alphaUpdate T K p₀ α₀).1 = b := by
  induction K with
  | zero => exact hp₀_eq
  | succ K ih =>
    exact mulVec_algOneStepGD_eq obj gradObj alphaUpdate hA T (K + 1)
      (algGDLoop_pos obj gradObj alphaUpdate A T K hp₀ α₀) ih _

/-- Continuous-family $K$-step invariant: from any strictly positive normalized initialization
$p_0 > 0$ with continuous variance $\sigma^2$, `algGDLoop` with `contConstraintMatrix N r Δ`
preserves strict positivity, probability normalization, and exact variance $\sigma^2$. -/
theorem contConstraint_invariant_algGDLoop (hN : 0 < N) {r Δ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hΔ : 0 < Δ) (T K : ℕ)
    {p₀ : Fin (N + 1) → ℝ} (hp₀ : ∀ i, 0 < p₀ i) (hp₀_norm : IsNormalizedWeights N r p₀)
    {σ : ℝ} (hp₀_var : variance (id : ℝ → ℝ) (continuousNoiseMeasure N r Δ p₀) = σ ^ 2)
    (α₀ : ℝ) :
    (∀ i, 0 < (algGDLoop (contConstraintMatrix N r Δ) obj gradObj alphaUpdate T K p₀ α₀).1 i) ∧
      IsNormalizedWeights N r
        (algGDLoop (contConstraintMatrix N r Δ) obj gradObj alphaUpdate T K p₀ α₀).1 ∧
      variance (id : ℝ → ℝ) (continuousNoiseMeasure N r Δ
        (algGDLoop (contConstraintMatrix N r Δ) obj gradObj alphaUpdate T K p₀ α₀).1) =
        σ ^ 2 := by
  have hpK_pos := algGDLoop_pos obj gradObj alphaUpdate (contConstraintMatrix N r Δ) T K hp₀ α₀
  have hp₀_eq := (contConstraintMatrix_mulVec_eq_iff hN hr0 hr1 hΔ (fun i ↦ (hp₀ i).le) σ).mpr
    ⟨hp₀_norm, hp₀_var⟩
  have hpK_eq := mulVec_algGDLoop_eq obj gradObj alphaUpdate
    (surjective_contConstraintMatrix hN hr0 hr1 hΔ) T K hp₀ hp₀_eq α₀
  exact ⟨hpK_pos, (contConstraintMatrix_mulVec_eq_iff hN hr0 hr1 hΔ
    (fun i ↦ (hpK_pos i).le) σ).mp hpK_eq⟩

/-- Discrete-family $K$-step invariant: from any strictly positive normalized initialization
$p_0 > 0$ with discrete variance $\sigma^2$, `algGDLoop` with `discConstraintMatrix N r` preserves
strict positivity, probability normalization, and exact variance $\sigma^2$. -/
theorem discConstraint_invariant_algGDLoop (hN : 0 < N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (T K : ℕ) {p₀ : Fin (N + 1) → ℝ} (hp₀ : ∀ i, 0 < p₀ i)
    (hp₀_norm : IsNormalizedWeights N r p₀)
    {σ : ℝ} (hp₀_var : variance (Int.cast : ℤ → ℝ) (discreteNoiseMeasure N r p₀) = σ ^ 2)
    (α₀ : ℝ) :
    (∀ i, 0 < (algGDLoop (discConstraintMatrix N r) obj gradObj alphaUpdate T K p₀ α₀).1 i) ∧
      IsNormalizedWeights N r
        (algGDLoop (discConstraintMatrix N r) obj gradObj alphaUpdate T K p₀ α₀).1 ∧
      variance (Int.cast : ℤ → ℝ) (discreteNoiseMeasure N r
        (algGDLoop (discConstraintMatrix N r) obj gradObj alphaUpdate T K p₀ α₀).1) = σ ^ 2 := by
  have hpK_pos := algGDLoop_pos obj gradObj alphaUpdate (discConstraintMatrix N r) T K hp₀ α₀
  have hp₀_eq := (discConstraintMatrix_mulVec_eq_iff hN hr0 hr1 (fun i ↦ (hp₀ i).le) σ).mpr
    ⟨hp₀_norm, hp₀_var⟩
  have hpK_eq := mulVec_algGDLoop_eq obj gradObj alphaUpdate
    (surjective_discConstraintMatrix hN hr0 hr1) T K hp₀ hp₀_eq α₀
  exact ⟨hpK_pos, (discConstraintMatrix_mulVec_eq_iff hN hr0 hr1
    (fun i ↦ (hpK_pos i).le) σ).mp hpK_eq⟩

end LoopInvariants

/-- Intended-domain non-vacuity witness: for $N = 2$, $r = 1/2$, and strictly positive normalized
initial weights $p_0 = (1/4, 1/4, 1/16)$ with discrete variance $13/4$, the projected
preconditioned gradient of $f(p) = p_0$ is nonzero, and one step of `algGDLoop` produces a
strictly positive normalized weight vector $p_1$ with identical variance $13/4$ and strictly
smaller objective $p_1(0) < p_0(0)$. -/
theorem exists_strict_descent_algGDLoop_witness :
    let A := discConstraintMatrix 2 (1 / 2)
    let obj : ℝ → (Fin 3 → ℝ) → ℝ := fun _ p ↦ p 0
    let gradObj : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ _ ↦ ![1, 0, 0]
    let alphaUpdate : (Fin 3 → ℝ) → ℝ → ℝ := fun _ α ↦ α
    ∃ p₀ p₁ : Fin 3 → ℝ,
      p₁ = (algGDLoop A obj gradObj alphaUpdate 1 1 p₀ 2).1 ∧
      (∀ j, 0 < p₀ j) ∧ IsNormalizedWeights 2 (1 / 2) p₀ ∧
      variance (Int.cast : ℤ → ℝ) (discreteNoiseMeasure 2 (1 / 2) p₀) = 13 / 4 ∧
      projectedGrad (transformedConstraintMatrix A p₀) (precondGrad p₀ (gradObj 2 p₀)) ≠ 0 ∧
      (∀ j, 0 < p₁ j) ∧ IsNormalizedWeights 2 (1 / 2) p₁ ∧
      variance (Int.cast : ℤ → ℝ) (discreteNoiseMeasure 2 (1 / 2) p₁) = 13 / 4 ∧
      p₁ 0 < p₀ 0 := by
  dsimp only
  let A := discConstraintMatrix 2 (1 / 2)
  let p₀ : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 16]
  let grad : Fin 3 → ℝ := ![1, 0, 0]
  let obj : ℝ → (Fin 3 → ℝ) → ℝ := fun _ p ↦ p 0
  let gradObj : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ _ ↦ grad
  let alphaUpdate : (Fin 3 → ℝ) → ℝ → ℝ := fun _ α ↦ α
  have hp₀_pos : ∀ j : Fin 3, 0 < p₀ j := fun j ↦ by fin_cases j <;> norm_num [p₀]
  have hp₀_nn : ∀ j : Fin 3, 0 ≤ p₀ j := fun j ↦ (hp₀_pos j).le
  have hp₀_norm : IsNormalizedWeights 2 (1 / 2) p₀ := by
    rw [isNormalizedWeights_iff, Fin.sum_univ_two]; simp [p₀]; norm_num
  have hp₀_var : variance (Int.cast : ℤ → ℝ) (discreteNoiseMeasure 2 (1 / 2) p₀) = 13 / 4 := by
    rw [variance_discreteNoiseMeasure (by decide) (by norm_num) (by norm_num) hp₀_nn,
      tailSqMoment_def, Fin.sum_univ_two]
    simp [p₀]; norm_num
  have hσ2 : (Real.sqrt (13 / 4)) ^ 2 = 13 / 4 := Real.sq_sqrt (by norm_num)
  obtain ⟨hp₁_pos, hp₁_norm, hp₁_var⟩ :=
    discConstraint_invariant_algGDLoop obj gradObj alphaUpdate (by decide) (by norm_num)
      (by norm_num) 1 1 hp₀_pos hp₀_norm (σ := Real.sqrt (13 / 4)) (by rw [hσ2]; exact hp₀_var) 2
  rw [hσ2] at hp₁_var
  set p₁ := (algGDLoop A obj gradObj alphaUpdate 1 1 p₀ 2).1
  let B := transformedConstraintMatrix A p₀
  let g_proj := projectedGrad B (precondGrad p₀ grad)
  have hdet : IsUnit (B * Bᵀ).det :=
    isUnit_det_transformedConstraintMatrix_mul_transpose
      (surjective_discConstraintMatrix (by decide) (by norm_num) (by norm_num)) hp₀_pos
  have hg_ne : g_proj ≠ 0 := by
    intro hg0
    let v_null : Fin 3 → ℝ := ![-40, 22, -1]
    have hvA : A *ᵥ v_null = 0 := by
      ext i; rw [mulVec, dotProduct, Fin.sum_univ_three]
      fin_cases i <;> simp [A, v_null, tailSqMoment_def] <;> norm_num
    let w : Fin 3 → ℝ := precondMatrix p₀ *ᵥ v_null
    have hBw : B *ᵥ w = 0 := by
      dsimp only [B, w]
      rwa [← mulVec_eq_iff_transformedConstraintMatrix_mulVec_eq A
        (fun i ↦ (hp₀_pos i).ne') v_null 0]
    have hproj_w : g_proj ⬝ᵥ w = precondGrad p₀ grad ⬝ᵥ w := by
      dsimp only [g_proj]; rw [projectedGrad_def, sub_dotProduct, sub_eq_self]
      calc ((moorePenroseRightInverse B * B) *ᵥ precondGrad p₀ grad) ⬝ᵥ w
          = (precondGrad p₀ grad ᵥ* (moorePenroseRightInverse B * B)) ⬝ᵥ w := by
            rw [← vecMul_transpose, transpose_moorePenroseRightInverse_mul]
        _ = precondGrad p₀ grad ⬝ᵥ ((moorePenroseRightInverse B * B) *ᵥ w) :=
            (dotProduct_mulVec _ _ w).symm
        _ = precondGrad p₀ grad ⬝ᵥ (moorePenroseRightInverse B *ᵥ (B *ᵥ w)) := by
            rw [← Matrix.mulVec_mulVec (v := w)]
        _ = 0 := by rw [hBw, mulVec_zero, dotProduct_zero]
    have hgw_zero : precondGrad p₀ grad ⬝ᵥ w = 0 := by rw [← hproj_w, hg0, zero_dotProduct]
    have hgw_val : precondGrad p₀ grad ⬝ᵥ w = -40 := by
      rw [dotProduct, Fin.sum_univ_three]
      simp only [w, precondGrad_apply, precondMatrix_mulVec]; norm_num [p₀, grad, v_null]
    linarith
  refine ⟨p₀, p₁, rfl, hp₀_pos, hp₀_norm, hp₀_var, hg_ne, hp₁_pos, hp₁_norm, hp₁_var, ?_⟩
  let μ₁ := stepSizeUB g_proj / (2 : ℝ) ^ (1 : ℕ)
  have hμ₁_pos : 0 < μ₁ := div_pos (stepSizeUB_pos g_proj) (by norm_num)
  have hμ₁_mem : μ₁ ∈ dyadicStepGrid (stepSizeUB g_proj) := by
    simp only [dyadicStepGrid, List.mem_map]; exact ⟨1, by decide, rfl⟩
  have hbt_le : obj 2 p₁ ≤ obj 2 (pgdCandidate p₀ g_proj μ₁) :=
    obj_backtrackingStep_le_of_mem_dyadicStepGrid (obj 2) p₀ g_proj hμ₁_mem
      (pgdCandidate_pos_div_two_pow hp₀_pos le_rfl)
  have hcand_lt : obj 2 (pgdCandidate p₀ g_proj μ₁) < obj 2 p₀ := by
    have hdesc := dotProduct_grad_pgdCandidate_sub_lt_zero hdet p₀ grad hμ₁_pos hg_ne
    have hgrad_dot : grad ⬝ᵥ (pgdCandidate p₀ g_proj μ₁ - p₀) =
        pgdCandidate p₀ g_proj μ₁ 0 - p₀ 0 := by simp [grad, dotProduct, Fin.sum_univ_three]
    dsimp only [obj]; linarith
  exact hbt_le.trans_lt hcand_lt

end BacktrackingAndGDLoop

section OptimalNoiseAlgorithm

/-- Finite-dimensional worst-case Hellinger objective
$\max_{t \in \{1, \dots, M\}} g_\alpha(\mathbf{p}, t)$ over positive integer shifts. -/
@[nolint defsWithUnderscore]
noncomputable def rdpFiniteObj (N : ℕ) {M : ℕ} (hM : 1 ≤ M) (r α : ℝ)
    (p : Fin (N + 1) → ℝ) : ℝ :=
  (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM) (gObjUnrestricted N r α p)

/-- Inner-maximization shift $t^* \in \{1, \dots, M\}$ attaining `rdpFiniteObj`. -/
@[nolint defsWithUnderscore]
noncomputable def worstCaseShiftIndex (N : ℕ) {M : ℕ} (hM : 1 ≤ M) (r α : ℝ)
    (p : Fin (N + 1) → ℝ) : ℕ :=
  Classical.choose (Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hM)
    (gObjUnrestricted N r α p))

/-- Membership $t^* \in \{1, \dots, M\}$ and attainment $g_\alpha(\mathbf{p}, t^*) =
\mathrm{rdpFiniteObj}$. -/
theorem worstCaseShiftIndex_spec (N : ℕ) {M : ℕ} (hM : 1 ≤ M) (r α : ℝ)
    (p : Fin (N + 1) → ℝ) :
    worstCaseShiftIndex N hM r α p ∈ Finset.Icc 1 M ∧
      rdpFiniteObj N hM r α p =
        gObjUnrestricted N r α p (worstCaseShiftIndex N hM r α p) :=
  Classical.choose_spec (Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hM)
    (gObjUnrestricted N r α p))

/-- Coordinate gradient of $q \mapsto g_\alpha(q, t^*)$ at the active worst-case shift $t^*$. -/
@[nolint defsWithUnderscore]
noncomputable def rdpFiniteGrad (N : ℕ) {M : ℕ} (hM : 1 ≤ M) (r α : ℝ)
    (p : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  let t_star := worstCaseShiftIndex N hM r α p
  deriv (fun x ↦ gObjUnrestricted N r α (Function.update p i x) t_star) (p i)

/-- Periodic Newton $\alpha$-update on the moments accountant objective
$\alpha \mapsto \frac{N_c}{\alpha - 1} \log g_\alpha(\mathbf{p}) +
\frac{\log(1/\delta)}{\alpha - 1}$. -/
@[nolint defsWithUnderscore]
noncomputable def rdpAlphaUpdate (N : ℕ) {M : ℕ} (hM : 1 ≤ M) (r : ℝ) (N_c : ℕ) (δ : ℝ)
    (p : Fin (N + 1) → ℝ) (α : ℝ) : ℝ :=
  newtonAlphaStep (fun a ↦ momentsAccountantAlphaObj (rdpFiniteObj N hM r a p) N_c δ a) α

/-- Domain-dispatched linear constraint matrix $\mathbf{A}$ for continuous or discrete noise. -/
@[nolint defsWithUnderscore]
noncomputable def noiseConstraintMatrix (kind : NoiseDomainType) (N : ℕ) (r Δ : ℝ) :
    Matrix (Fin 2) (Fin (N + 1)) ℝ := match kind with
  | .continuous => contConstraintMatrix N r Δ | .discrete => discConstraintMatrix N r

/-- End-to-end optimal noise distribution algorithm combining Gaussian CDF variance bisection
initialization with $K$ iterations of preconditioned projected gradient descent and periodic
Newton $\alpha$-updates. -/
@[nolint defsWithUnderscore]
noncomputable def algOptimalNoise (kind : NoiseDomainType) (N : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (r Δ σ : ℝ) (N_c : ℕ) (δ : ℝ) (k_init T K : ℕ) : (Fin (N + 1) → ℝ) × ℝ :=
  let p₀ := algInitWeights kind N r Δ σ k_init
  let s := match kind with | .continuous => (M : ℝ) * Δ | .discrete => (M : ℝ)
  let α₀ := optimalGaussianAlpha s σ N_c δ
  algGDLoop (noiseConstraintMatrix kind N r Δ) (rdpFiniteObj N hM r)
    (rdpFiniteGrad N hM r) (rdpAlphaUpdate N hM r N_c δ) T K p₀ α₀

/-- Structural invariants of `algOptimalNoise`: for $N \ge 1$, $0 < r < 1$, $\Delta > 0$, and
$\sigma > 0$, the output weight vector $p^*$ is strictly positive, satisfies probability
normalization, and preserves the exact variance of the initialized distribution across all $K$
iterations. -/
theorem algOptimalNoise_invariants (kind : NoiseDomainType) {N M : ℕ} (hN : 0 < N) (hM : 1 ≤ M)
    {r Δ σ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hΔ : 0 < Δ) (hσ : 0 < σ)
    (N_c : ℕ) (δ : ℝ) (k_init T K : ℕ) :
    let p₀ := algInitWeights kind N r Δ σ k_init
    let p_star := (algOptimalNoise kind N hM r Δ σ N_c δ k_init T K).1
    (∀ i, 0 < p_star i) ∧ IsNormalizedWeights N r p_star ∧
      initNoiseVariance kind N r Δ p_star = initNoiseVariance kind N r Δ p₀ := by
  classical
  dsimp only [algOptimalNoise]
  set p₀ := algInitWeights kind N r Δ σ k_init
  have hp₀_pos : ∀ i, 0 < p₀ i := algInitWeights_pos kind hr1 hΔ hσ k_init
  have hp₀_nn : ∀ i, 0 ≤ p₀ i := fun i ↦ (hp₀_pos i).le
  have hp₀_norm : IsNormalizedWeights N r p₀ :=
    isNormalizedWeights_algInitWeights kind hN hr1.ne Δ σ k_init
  have hsurj : Function.Surjective (noiseConstraintMatrix kind N r Δ).mulVecLin := by
    cases kind
    · exact surjective_contConstraintMatrix hN hr0.le hr1 hΔ
    · exact surjective_discConstraintMatrix hN hr0.le hr1
  set res := algGDLoop (noiseConstraintMatrix kind N r Δ) (rdpFiniteObj N hM r)
    (rdpFiniteGrad N hM r) (rdpAlphaUpdate N hM r N_c δ) T K p₀ _
  have hp_pos : ∀ i, 0 < res.1 i := algGDLoop_pos _ _ _ _ T K hp₀_pos _
  have hp_nn : ∀ i, 0 ≤ res.1 i := fun i ↦ (hp_pos i).le
  have hmul : noiseConstraintMatrix kind N r Δ *ᵥ res.1 =
      noiseConstraintMatrix kind N r Δ *ᵥ p₀ :=
    mulVec_algGDLoop_eq _ _ _ hsurj T K hp₀_pos rfl _
  have hrow0 : (discConstraintMatrix N r *ᵥ res.1) 0 = 1 := by
    have h0 := congrFun hmul 0
    cases kind <;> dsimp only [noiseConstraintMatrix] at h0
    · rw [contConstraintMatrix_mulVec_zero, contConstraintMatrix_mulVec_zero] at h0
      rw [h0, discConstraintMatrix_mulVec_zero hN]; exact isNormalizedWeights_iff.mp hp₀_norm
    · rw [h0, discConstraintMatrix_mulVec_zero hN]; exact isNormalizedWeights_iff.mp hp₀_norm
  have hp_norm : IsNormalizedWeights N r res.1 := by
    rw [isNormalizedWeights_iff, ← discConstraintMatrix_mulVec_zero hN]; exact hrow0
  refine ⟨hp_pos, hp_norm, ?_⟩
  have h1 := congrFun hmul 1
  cases kind <;> dsimp only [noiseConstraintMatrix] at h1
  · rw [initNoiseVariance_continuous_eq_variance hN hr0.le hr1 hΔ hp_nn hp_norm,
      initNoiseVariance_continuous_eq_variance hN hr0.le hr1 hΔ hp₀_nn hp₀_norm,
      variance_continuousNoiseMeasure hN hr0.le hr1 hΔ hp_nn hp_norm,
      variance_continuousNoiseMeasure hN hr0.le hr1 hΔ hp₀_nn hp₀_norm]
    rw [contConstraintMatrix_mulVec_one, contConstraintMatrix_mulVec_one, hrow0,
      show (discConstraintMatrix N r *ᵥ p₀) 0 = 1 from by
        rw [discConstraintMatrix_mulVec_zero hN]; exact isNormalizedWeights_iff.mp hp₀_norm,
      discConstraintMatrix_mulVec_one hN, discConstraintMatrix_mulVec_one hN] at h1
    have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
    nlinarith
  · rw [initNoiseVariance_discrete_eq_variance hN hr0.le hr1 Δ hp_nn,
      initNoiseVariance_discrete_eq_variance hN hr0.le hr1 Δ hp₀_nn,
      variance_discreteNoiseMeasure hN hr0.le hr1 hp_nn,
      variance_discreteNoiseMeasure hN hr0.le hr1 hp₀_nn]
    rw [discConstraintMatrix_mulVec_one hN, discConstraintMatrix_mulVec_one hN] at h1
    exact h1

/-- End-to-end $(\varepsilon, \delta)$-DP guarantee for continuous additive noise output by
`algOptimalNoise`: for any query $q : \mathcal{D} \to \mathbb{R}$ of sensitivity $s = M\Delta$
($M \ge 1$), any $\alpha > 1$, and any $\delta > 0$, the $N_c$-fold independent composition of
$d \mapsto q(d) + Z^*$ is $(\gamma(\alpha), \delta)$-differentially private. -/
theorem algOptimalNoise_continuous_dp {D : Type*} {Adj : D → D → Prop} {q : D → ℝ}
    {N M : ℕ} (hN : 0 < N) (hM : 1 ≤ M) {r Δ σ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hΔ : 0 < Δ) (hσ : 0 < σ) (hs : HasQuerySensitivity Adj q ((M : ℝ) * Δ))
    (N_c : ℕ) {δ α : ℝ} (hδ : 0 < δ) (hα : 1 < α) (k_init T K : ℕ) :
    let p_star := (algOptimalNoise .continuous N hM r Δ σ N_c δ k_init T K).1
    let P_star := continuousNoiseMeasure N r Δ p_star
    IsEpsilonDeltaDP Adj
      (fun d ↦ Measure.pi fun _ : Fin N_c ↦ additiveMechanism q P_star d)
      (momentsAccountantAlphaObj (rdpFiniteObj N hM r α p_star) N_c δ α) δ := by
  obtain ⟨hp_pos, hp_norm, _⟩ :=
    algOptimalNoise_invariants .continuous hN hM hr0 hr1 hΔ hσ N_c δ k_init T K
  set p_star := (algOptimalNoise .continuous N hM r Δ σ N_c δ k_init T K).1
  set P_star := continuousNoiseMeasure N r Δ p_star
  have : IsProbabilityMeasure P_star :=
    isProbabilityMeasure_continuousNoiseMeasure hN hr0.le hr1 hΔ (fun i ↦ (hp_pos i).le) hp_norm
  have hset : {t : ℝ | ‖t‖ ≤ (M : ℝ) * Δ} = contShiftSet ((M : ℝ) * Δ) := by
    ext t; simp [contShiftSet_def, Real.norm_eq_abs, abs_le]
  have hgMax_eq : gMax α (contShiftSet ((M : ℝ) * Δ)) P_star =
      ENNReal.ofReal (rdpFiniteObj N hM r α p_star) := by
    rw [gMax_continuousNoiseMeasure_eq_iSup hN hr0 hr1 hΔ hα hp_pos hp_norm hM]
    obtain ⟨ht₀, hsup⟩ := worstCaseShiftIndex_spec N hM r α p_star
    refine le_antisymm (iSup₂_le fun t ht ↦ ENNReal.ofReal_le_ofReal
      (Finset.le_sup' (gObjUnrestricted N r α p_star) ht)) ?_
    rw [hsup]
    exact le_iSup₂ (f := fun t _ ↦ ENNReal.ofReal (gObjUnrestricted N r α p_star t)) _ ht₀
  have h1le : 1 ≤ rdpFiniteObj N hM r α p_star := by
    have hle1 : (1 : ℝ≥0∞) ≤ gMax α (contShiftSet ((M : ℝ) * Δ)) P_star := by
      refine (one_le_gPointwise hα P_star ((M : ℝ) * Δ)).trans ?_
      exact le_iSup₂ (f := fun t _ ↦ gPointwise α P_star t) ((M : ℝ) * Δ)
        (by rw [mem_contShiftSet]; refine ⟨?_, le_rfl⟩; linarith [mul_nonneg (M.cast_nonneg) hΔ.le])
    rw [hgMax_eq, ← ENNReal.ofReal_one] at hle1
    have hpos : 0 < rdpFiniteObj N hM r α p_star := by
      obtain ⟨_, hsup⟩ := worstCaseShiftIndex_spec N hM r α p_star
      rw [hsup]; exact gObjUnrestricted_pos hr0 hr1 α hp_pos _
    exact (ENNReal.ofReal_le_ofReal_iff hpos.le).mp hle1
  exact isEpsilonDeltaDP_pi_of_momentsAccountantAlphaObj hs P_star hα h1le hδ
    (by rw [hset, hgMax_eq]) N_c

/-- End-to-end $(\varepsilon, \delta)$-DP guarantee for discrete additive noise output by
`algOptimalNoise`: for any integer query $q : \mathcal{D} \to \mathbb{Z}$ of sensitivity $M \ge 1$,
any $\alpha > 1$, and any $\delta > 0$, the $N_c$-fold independent composition of
$d \mapsto q(d) + Z^*$ is $(\gamma(\alpha), \delta)$-differentially private. -/
theorem algOptimalNoise_discrete_dp {D : Type*} {Adj : D → D → Prop} {q : D → ℤ}
    {N M : ℕ} (hN : 0 < N) (hM : 1 ≤ M) {r Δ σ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hΔ : 0 < Δ) (hσ : 0 < σ) (hs : HasQuerySensitivity Adj q (M : ℝ))
    (N_c : ℕ) {δ α : ℝ} (hδ : 0 < δ) (hα : 1 < α) (k_init T K : ℕ) :
    let p_star := (algOptimalNoise .discrete N hM r Δ σ N_c δ k_init T K).1
    let P_star := discreteNoiseMeasure N r p_star
    IsEpsilonDeltaDP Adj
      (fun d ↦ Measure.pi fun _ : Fin N_c ↦ additiveMechanism q P_star d)
      (momentsAccountantAlphaObj (rdpFiniteObj N hM r α p_star) N_c δ α) δ := by
  obtain ⟨hp_pos, hp_norm, _⟩ :=
    algOptimalNoise_invariants .discrete hN hM hr0 hr1 hΔ hσ N_c δ k_init T K
  set p_star := (algOptimalNoise .discrete N hM r Δ σ N_c δ k_init T K).1
  set P_star := discreteNoiseMeasure N r p_star
  have : IsProbabilityMeasure P_star :=
    isProbabilityMeasure_discreteNoiseMeasure hN hr0.le hr1 (fun i ↦ (hp_pos i).le) hp_norm
  have hset : {t : ℤ | ‖t‖ ≤ (M : ℝ)} = discShiftSet (M : ℤ) := by
    ext t; rw [Set.mem_ofPred_eq, Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_natCast, Int.cast_le,
      abs_le, mem_discShiftSet]
  have hgMax_eq : gMax α (discShiftSet (M : ℤ)) P_star =
      ENNReal.ofReal (rdpFiniteObj N hM r α p_star) := by
    rw [gMax_discreteNoiseMeasure_eq_iSup hN hr0 hr1 hα hp_pos hp_norm hM]
    obtain ⟨ht₀, hsup⟩ := worstCaseShiftIndex_spec N hM r α p_star
    refine le_antisymm (iSup₂_le fun t ht ↦ ENNReal.ofReal_le_ofReal
      (Finset.le_sup' (gObjUnrestricted N r α p_star) ht)) ?_
    rw [hsup]
    exact le_iSup₂ (f := fun t _ ↦ ENNReal.ofReal (gObjUnrestricted N r α p_star t)) _ ht₀
  have h1le : 1 ≤ rdpFiniteObj N hM r α p_star := by
    have hle1 : (1 : ℝ≥0∞) ≤ gMax α (discShiftSet (M : ℤ)) P_star := by
      refine (one_le_gPointwise hα P_star (M : ℤ)).trans ?_
      exact le_iSup₂ (f := fun t _ ↦ gPointwise α P_star t) (M : ℤ)
        (by rw [mem_discShiftSet]; omega)
    rw [hgMax_eq, ← ENNReal.ofReal_one] at hle1
    have hpos : 0 < rdpFiniteObj N hM r α p_star := by
      obtain ⟨_, hsup⟩ := worstCaseShiftIndex_spec N hM r α p_star
      rw [hsup]; exact gObjUnrestricted_pos hr0 hr1 α hp_pos _
    exact (ENNReal.ofReal_le_ofReal_iff hpos.le).mp hle1
  exact isEpsilonDeltaDP_pi_of_momentsAccountantAlphaObj hs P_star hα h1le hδ
    (by rw [hset, hgMax_eq]) N_c

end OptimalNoiseAlgorithm

end Papers.arxiv_2504_14730
