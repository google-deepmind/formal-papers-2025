module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Juan Felipe Gomez, Shahab
   Asoodeh, Flavio P. Calmon, Oliver Kosut, Lalitha Sankar, "Optimizing Noise Distributions for
   Differential Privacy", arXiv:2504.14730 (v2), https://arxiv.org/abs/2504.14730. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2504_14730.CostAndVariance
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

/-!
# Linear Constraint Matrices, Diagonal Preconditioning, and Moore–Penrose Right Inverse

This module formalizes the active linear constraint matrices $\mathbf{A}\mathbf{p} = \mathbf{b}$
encoding probability normalization and quadratic variance, the diagonal preconditioning
transformation $\mathbf{M} = \mathrm{diag}(\mathbf{p})^{-1}$, positive-definiteness and
invertibility of $\mathbf{B}\mathbf{B}^T$ for $\mathbf{B} = \mathbf{A}\mathbf{M}^{-1}$, and the
Moore–Penrose right inverse $\mathbf{B}^+ = \mathbf{B}^T (\mathbf{B}\mathbf{B}^T)^{-1}$ in
Section 4 of Gilani et al. (`arXiv:2504.14730v2`).

## Main declarations

- `Papers.arxiv_2504_14730.contConstraintMatrix`, `contConstraintRHS`, `discConstraintMatrix`,
  `discConstraintRHS`, `contConstraintMatrix_mulVec_eq_iff`, `discConstraintMatrix_mulVec_eq_iff`,
  `surjective_contConstraintMatrix`, `surjective_discConstraintMatrix`: matrix encoding
  $\mathbf{A}\mathbf{p} = \mathbf{b}$ of normalization and variance constraints and full row rank.
- `Papers.arxiv_2504_14730.precondMatrix`, `precondInvMatrix`, `transformedConstraintMatrix`,
  `moorePenroseRightInverse`, `posDef_transformedConstraintMatrix_mul_transpose`,
  `moorePenroseRightInverse_mul_left`, `isMoorePenroseInverse_moorePenroseRightInverse`:
  diagonal preconditioner $\mathbf{M} = \mathrm{diag}(\mathbf{p})^{-1}$, transformed matrix
  $\mathbf{B} = \mathbf{A}\mathbf{M}^{-1}$, positive-definiteness of $\mathbf{B}\mathbf{B}^T$,
  and canonical `LinearMap.IsMoorePenroseInverse` proof for $\mathbf{B}^+$.

## Source correspondence

From `main.tex` (`arXiv:2504.14730v2`):
- Notation (`main.tex:231`): `precondMatrix`, `precondInvMatrix`, `moorePenroseRightInverse`,
  `isMoorePenroseInverse_moorePenroseRightInverse`.
- Constraint system $\mathbf{A}\mathbf{p} = \mathbf{b}$ (`eq:cost-norm-cons1`,
  `main.tex:616, 841-845`): `contConstraintMatrix`, `contConstraintRHS`, `discConstraintMatrix`,
  `discConstraintRHS`, `contConstraintMatrix_mulVec_eq_iff`, `discConstraintMatrix_mulVec_eq_iff`,
  `surjective_contConstraintMatrix`, `surjective_discConstraintMatrix`.
- Preconditioning $\mathbf{M}$, $\mathbf{B}$, and Moore–Penrose right inverse $\mathbf{B}^+$
  (`main.tex:626-633, 868-878`): `precondMatrix_mul_precondInvMatrix`,
  `precondInvMatrix_mul_precondMatrix`, `precondMatrix_mulVec_self`,
  `mulVec_eq_iff_transformedConstraintMatrix_mulVec_eq`,
  `posDef_transformedConstraintMatrix_mul_transpose`, `moorePenroseRightInverse_mul_left`,
  `isMoorePenroseInverse_moorePenroseRightInverse`, `toEuclideanLin_moorePenroseRightInverse_eq`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace Papers.arxiv_2504_14730

section LinearConstraints

/-- Linear constraint matrix $\mathbf{A} \in \mathbb{R}^{2 \times (N+1)}$ for continuous
piecewise-constant symmetric noise distributions, with row $0$ encoding probability normalization
and row $1$ encoding quadratic expected cost $\mathbb{E}[Z^2]$. -/
@[nolint defsWithUnderscore]
noncomputable def contConstraintMatrix (N : ℕ) (r Δ : ℝ) : Matrix (Fin 2) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j.1 = 0 then 1 else if j.1 < N then 2 else 2 / (1 - r)
    else
      if j.1 = 0 then Δ ^ 2 / 12
      else if j.1 < N then 2 * Δ ^ 2 * ((j.1 : ℝ) ^ 2 + 1 / 12)
      else 2 * (Δ ^ 2 * tailSqMoment N r + (Δ ^ 2 / 12) / (1 - r))

/-- Right-hand side vector $\mathbf{b} = (1, \sigma^2)^T$ for the continuous constraint system. -/
@[nolint defsWithUnderscore]
noncomputable def contConstraintRHS (σ : ℝ) : Fin 2 → ℝ := ![1, σ ^ 2]

/-- Linear constraint matrix $\mathbf{A} \in \mathbb{R}^{2 \times (N+1)}$ for discrete symmetric
noise distributions, with row $0$ encoding probability normalization and row $1$ encoding
discrete variance $\mathrm{Var}(Z)$. -/
@[nolint defsWithUnderscore]
noncomputable def discConstraintMatrix (N : ℕ) (r : ℝ) : Matrix (Fin 2) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j.1 = 0 then 1 else if j.1 < N then 2 else 2 / (1 - r)
    else
      if j.1 = 0 then 0 else if j.1 < N then 2 * (j.1 : ℝ) ^ 2 else 2 * tailSqMoment N r

/-- Right-hand side vector $\mathbf{b} = (1, \sigma^2)^T$ for the discrete constraint system. -/
@[nolint defsWithUnderscore]
noncomputable def discConstraintRHS (σ : ℝ) : Fin 2 → ℝ := ![1, σ ^ 2]

@[simp] lemma contConstraintMatrix_zero_apply (N : ℕ) (r Δ : ℝ) (j : Fin (N + 1)) :
    contConstraintMatrix N r Δ 0 j =
      if j.1 = 0 then 1 else if j.1 < N then 2 else 2 / (1 - r) := by rfl

@[simp] lemma contConstraintMatrix_one_apply (N : ℕ) (r Δ : ℝ) (j : Fin (N + 1)) :
    contConstraintMatrix N r Δ 1 j =
      if j.1 = 0 then Δ ^ 2 / 12
      else if j.1 < N then 2 * Δ ^ 2 * ((j.1 : ℝ) ^ 2 + 1 / 12)
      else 2 * (Δ ^ 2 * tailSqMoment N r + (Δ ^ 2 / 12) / (1 - r)) := by
  simp [contConstraintMatrix]

@[simp] lemma contConstraintRHS_zero (σ : ℝ) : contConstraintRHS σ 0 = 1 := by rfl
@[simp] lemma contConstraintRHS_one (σ : ℝ) : contConstraintRHS σ 1 = σ ^ 2 := by rfl

@[simp] lemma discConstraintMatrix_zero_apply (N : ℕ) (r : ℝ) (j : Fin (N + 1)) :
    discConstraintMatrix N r 0 j =
      if j.1 = 0 then 1 else if j.1 < N then 2 else 2 / (1 - r) := by rfl

@[simp] lemma discConstraintMatrix_one_apply (N : ℕ) (r : ℝ) (j : Fin (N + 1)) :
    discConstraintMatrix N r 1 j =
      if j.1 = 0 then 0 else if j.1 < N then 2 * (j.1 : ℝ) ^ 2 else 2 * tailSqMoment N r := by
  simp [discConstraintMatrix]

@[simp] lemma discConstraintRHS_zero (σ : ℝ) : discConstraintRHS σ 0 = 1 := by rfl
@[simp] lemma discConstraintRHS_one (σ : ℝ) : discConstraintRHS σ 1 = σ ^ 2 := by rfl

/-- Every entry in row $0$ of `discConstraintMatrix` is strictly positive when $r < 1$. -/
lemma discConstraintMatrix_zero_pos (N : ℕ) {r : ℝ} (hr1 : r < 1) (j : Fin (N + 1)) :
    0 < discConstraintMatrix N r 0 j := by
  rw [discConstraintMatrix_zero_apply]
  split_ifs
  · exact zero_lt_one
  · exact zero_lt_two
  · exact div_pos zero_lt_two (sub_pos.mpr hr1)

/-- Every entry in row $0$ of `contConstraintMatrix` is strictly positive when $r < 1$. -/
lemma contConstraintMatrix_zero_pos (N : ℕ) {r : ℝ} (hr1 : r < 1) (Δ : ℝ) (j : Fin (N + 1)) :
    0 < contConstraintMatrix N r Δ 0 j := by
  rw [contConstraintMatrix_zero_apply, ← discConstraintMatrix_zero_apply]
  exact discConstraintMatrix_zero_pos N hr1 j

/-- Elementary row relation $A^{\mathrm{cont}}_{1,j} = \frac{\Delta^2}{12} A^{\mathrm{disc}}_{0,j}
+ \Delta^2 A^{\mathrm{disc}}_{1,j}$. -/
lemma contConstraintMatrix_one_eq (N : ℕ) (r Δ : ℝ) (j : Fin (N + 1)) :
    contConstraintMatrix N r Δ 1 j =
      (Δ ^ 2 / 12) * discConstraintMatrix N r 0 j + Δ ^ 2 * discConstraintMatrix N r 1 j := by
  rw [contConstraintMatrix_one_apply, discConstraintMatrix_zero_apply,
    discConstraintMatrix_one_apply]
  split_ifs <;> ring

private lemma sum_fin_succ_zero_mid_last {N : ℕ} (hN : 0 < N) (f : Fin (N + 1) → ℝ) :
    (∑ j : Fin (N + 1), f j) =
      f ⟨0, Nat.zero_lt_succ N⟩ +
        (∑ k : Fin N, if k.1 = 0 then 0 else f k.castSucc) +
        f ⟨N, Nat.lt_succ_self N⟩ := by
  rw [Fin.sum_univ_castSucc]
  change (∑ k : Fin N, f k.castSucc) + f ⟨N, Nat.lt_succ_self N⟩ = _
  congr 1
  let k₀ : Fin N := ⟨0, hN⟩
  have hsplit : ∀ k : Fin N, f k.castSucc =
      (if k = k₀ then f k₀.castSucc else 0) + (if k.1 = 0 then 0 else f k.castSucc) := fun k ↦ by
    by_cases hk : k.1 = 0
    · have hkeq : k = k₀ := Fin.ext hk
      subst hkeq; simp [k₀]
    · simp [hk, show k ≠ k₀ from fun h ↦ hk (congrArg Fin.val h)]
  rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [k₀]

/-- Row $0$ evaluation of `discConstraintMatrix N r *ᵥ p`. -/
lemma discConstraintMatrix_mulVec_zero {N : ℕ} (hN : 0 < N) (r : ℝ)
    (p : Fin (N + 1) → ℝ) :
    (discConstraintMatrix N r *ᵥ p) 0 =
      p ⟨0, Nat.zero_lt_succ N⟩ +
        2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ / (1 - r) := by
  rw [mulVec, dotProduct, sum_fin_succ_zero_mid_last hN]
  have h0 : discConstraintMatrix N r 0 ⟨0, Nat.zero_lt_succ N⟩ * p ⟨0, Nat.zero_lt_succ N⟩ =
      p ⟨0, Nat.zero_lt_succ N⟩ := by simp
  have hlast : discConstraintMatrix N r 0 ⟨N, Nat.lt_succ_self N⟩ * p ⟨N, Nat.lt_succ_self N⟩ =
      2 * p ⟨N, Nat.lt_succ_self N⟩ / (1 - r) := by
    simp [hN.ne', div_eq_mul_inv, mul_comm, mul_left_comm]
  have hmid : (∑ k : Fin N, if k.1 = 0 then (0 : ℝ)
      else discConstraintMatrix N r 0 k.castSucc * p k.castSucc) =
      2 * ∑ k : Fin N, if k.1 = 0 then (0 : ℝ) else p k.castSucc := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k.1 = 0 <;> simp [hk, k.2]
  rw [h0, hmid, hlast]

/-- Row $1$ evaluation of `discConstraintMatrix N r *ᵥ p`. -/
lemma discConstraintMatrix_mulVec_one {N : ℕ} (hN : 0 < N) (r : ℝ)
    (p : Fin (N + 1) → ℝ) :
    (discConstraintMatrix N r *ᵥ p) 1 =
      2 * (∑ j : Fin N, if j.1 = 0 then (0 : ℝ) else p j.castSucc * (j.1 : ℝ) ^ 2) +
        2 * p ⟨N, Nat.lt_succ_self N⟩ * tailSqMoment N r := by
  rw [mulVec, dotProduct, sum_fin_succ_zero_mid_last hN]
  have h0 : discConstraintMatrix N r 1 ⟨0, Nat.zero_lt_succ N⟩ * p ⟨0, Nat.zero_lt_succ N⟩ =
      0 := by simp
  have hlast : discConstraintMatrix N r 1 ⟨N, Nat.lt_succ_self N⟩ * p ⟨N, Nat.lt_succ_self N⟩ =
      2 * p ⟨N, Nat.lt_succ_self N⟩ * tailSqMoment N r := by simp [hN.ne']; ring
  have hmid : (∑ k : Fin N, if k.1 = 0 then (0 : ℝ)
      else discConstraintMatrix N r 1 k.castSucc * p k.castSucc) =
      2 * ∑ k : Fin N, if k.1 = 0 then (0 : ℝ) else p k.castSucc * (k.1 : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.1 = 0
    · simp [hk]
    · simp [hk, k.2]; ring
  rw [h0, zero_add, hmid, hlast]

/-- Row $0$ coincidence `(contConstraintMatrix N r Δ *ᵥ p) 0 = (discConstraintMatrix N r *ᵥ p) 0`
between continuous and discrete constraint matrices. -/
lemma contConstraintMatrix_mulVec_zero (N : ℕ) (r Δ : ℝ) (p : Fin (N + 1) → ℝ) :
    (contConstraintMatrix N r Δ *ᵥ p) 0 = (discConstraintMatrix N r *ᵥ p) 0 := by
  simp only [mulVec, dotProduct, contConstraintMatrix_zero_apply, discConstraintMatrix_zero_apply]

/-- Row $1$ relation for `(contConstraintMatrix N r Δ *ᵥ p) 1`. -/
lemma contConstraintMatrix_mulVec_one (N : ℕ) (r Δ : ℝ) (p : Fin (N + 1) → ℝ) :
    (contConstraintMatrix N r Δ *ᵥ p) 1 =
      (Δ ^ 2 / 12) * (discConstraintMatrix N r *ᵥ p) 0 +
        Δ ^ 2 * (discConstraintMatrix N r *ᵥ p) 1 := by
  simp only [mulVec, dotProduct, contConstraintMatrix_one_eq, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For $N \ge 1$, $0 \le r < 1$, and nonnegative weights $p \ge 0$, the discrete matrix equation
$\mathbf{A}\mathbf{p} = \mathbf{b}$ holds if and only if $p$ satisfies probability normalization
and `discreteNoiseMeasure N r p` has variance $\sigma^2$. -/
theorem discConstraintMatrix_mulVec_eq_iff {N : ℕ} (hN : 0 < N) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) (σ : ℝ) :
    discConstraintMatrix N r *ᵥ p = discConstraintRHS σ ↔
      IsNormalizedWeights N r p ∧
        variance (Int.cast : ℤ → ℝ) (discreteNoiseMeasure N r p) = σ ^ 2 := by
  rw [funext_iff, Fin.forall_fin_two, discConstraintMatrix_mulVec_zero hN,
    discConstraintMatrix_mulVec_one hN, discConstraintRHS_zero, discConstraintRHS_one,
    isNormalizedWeights_iff, variance_discreteNoiseMeasure hN hr0 hr1 hp]

/-- For $N \ge 1$, $0 \le r < 1$, $\Delta > 0$, and nonnegative weights $p \ge 0$, the continuous
matrix equation $\mathbf{A}\mathbf{p} = \mathbf{b}$ holds if and only if $p$ satisfies probability
normalization and `continuousNoiseMeasure N r Δ p` has variance $\sigma^2$. -/
theorem contConstraintMatrix_mulVec_eq_iff {N : ℕ} (hN : 0 < N) {r Δ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hΔ : 0 < Δ) {p : Fin (N + 1) → ℝ} (hp : ∀ j, 0 ≤ p j)
    (σ : ℝ) :
    contConstraintMatrix N r Δ *ᵥ p = contConstraintRHS σ ↔
      IsNormalizedWeights N r p ∧
        variance (id : ℝ → ℝ) (continuousNoiseMeasure N r Δ p) = σ ^ 2 := by
  rw [funext_iff, Fin.forall_fin_two, contConstraintMatrix_mulVec_zero,
    contConstraintMatrix_mulVec_one, discConstraintMatrix_mulVec_zero hN,
    discConstraintMatrix_mulVec_one hN, contConstraintRHS_zero, contConstraintRHS_one]
  constructor
  · rintro ⟨hnorm_raw, hcost⟩
    have hnorm : IsNormalizedWeights N r p := isNormalizedWeights_iff.mpr hnorm_raw
    refine ⟨hnorm, ?_⟩
    rw [variance_continuousNoiseMeasure hN hr0 hr1 hΔ hp hnorm]
    rw [hnorm_raw] at hcost; linarith
  · rintro ⟨hnorm, hvar⟩
    have hnorm_raw := isNormalizedWeights_iff.mp hnorm
    refine ⟨hnorm_raw, ?_⟩
    rw [variance_continuousNoiseMeasure hN hr0 hr1 hΔ hp hnorm] at hvar
    rw [hnorm_raw]; linarith

/-- For $N \ge 1$ and $0 \le r < 1$, `discConstraintMatrix N r` has full row rank: its linear map
`mulVecLin` onto $\mathbb{R}^2$ is surjective. -/
theorem surjective_discConstraintMatrix {N : ℕ} (hN : 0 < N) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Function.Surjective (discConstraintMatrix N r).mulVecLin := by
  intro y
  let i₀ : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
  let iₙ : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  have h2M : 2 * tailSqMoment N r ≠ 0 := by linarith [tailSqMoment_pos hN hr0 hr1]
  let vₙ : ℝ := y 1 / (2 * tailSqMoment N r)
  let v₀ : ℝ := y 0 - (2 / (1 - r)) * vₙ
  refine ⟨Pi.single i₀ v₀ + Pi.single iₙ vₙ, ?_⟩
  ext i
  rw [mulVecLin_apply, mulVec_add, Pi.add_apply, mulVec_single, mulVec_single,
    Pi.smul_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, MulOpposite.unop_op, col_apply, col_apply]
  fin_cases i
  · dsimp only [Fin.zero_eta, i₀, iₙ, v₀]
    rw [discConstraintMatrix_zero_apply, discConstraintMatrix_zero_apply]
    simp only [Fin.val_zero, hN.ne', lt_self_iff_false, ↓reduceIte]; ring
  · dsimp only [Fin.mk_one, i₀, iₙ, vₙ]
    rw [discConstraintMatrix_one_apply, discConstraintMatrix_one_apply]
    simp only [hN.ne', lt_self_iff_false, ↓reduceIte]
    linarith [mul_div_cancel₀ (y 1) h2M]

/-- For $N \ge 1$, $0 \le r < 1$, and $\Delta > 0$, `contConstraintMatrix N r Δ` has full row
rank: its linear map `mulVecLin` onto $\mathbb{R}^2$ is surjective. -/
theorem surjective_contConstraintMatrix {N : ℕ} (hN : 0 < N) {r Δ : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hΔ : 0 < Δ) :
    Function.Surjective (contConstraintMatrix N r Δ).mulVecLin := by
  intro y
  obtain ⟨v, hv⟩ := surjective_discConstraintMatrix hN hr0 hr1
    ![y 0, (y 1 - (Δ ^ 2 / 12) * y 0) / Δ ^ 2]
  refine ⟨v, ?_⟩
  have hv0 : (discConstraintMatrix N r *ᵥ v) 0 = y 0 := by simpa using congrFun hv 0
  have hv1 : (discConstraintMatrix N r *ᵥ v) 1 = (y 1 - (Δ ^ 2 / 12) * y 0) / Δ ^ 2 := by
    simpa using congrFun hv 1
  rw [mulVecLin_apply, funext_iff, Fin.forall_fin_two, contConstraintMatrix_mulVec_zero,
    contConstraintMatrix_mulVec_one, hv0, hv1]
  refine ⟨rfl, ?_⟩
  have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ.ne'
  field_simp [hΔ2]; ring

end LinearConstraints

section PreconditioningAndMoorePenrose

/-- Diagonal preconditioning matrix $\mathbf{M} = \mathrm{diag}(\mathbf{p})^{-1}$ with diagonal
entries $p_i^{-1}$. -/
@[nolint defsWithUnderscore]
noncomputable def precondMatrix {N : ℕ} (p : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.diagonal fun i ↦ (p i)⁻¹

/-- Inverse preconditioning matrix $\mathbf{M}^{-1} = \mathrm{diag}(\mathbf{p})$ with diagonal
entries $p_i$. -/
@[nolint defsWithUnderscore]
noncomputable def precondInvMatrix {N : ℕ} (p : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.diagonal p

/-- Transformed linear constraint matrix $\mathbf{B} = \mathbf{A}\mathbf{M}^{-1} =
\mathbf{A}\,\mathrm{diag}(\mathbf{p})$. -/
@[nolint defsWithUnderscore]
noncomputable def transformedConstraintMatrix {N : ℕ} (A : Matrix (Fin 2) (Fin (N + 1)) ℝ)
    (p : Fin (N + 1) → ℝ) : Matrix (Fin 2) (Fin (N + 1)) ℝ := A * precondInvMatrix p

/-- Closed-form Moore–Penrose right inverse
$\mathbf{B}^+ = \mathbf{B}^T (\mathbf{B}\mathbf{B}^T)^{-1}$ of a $2 \times (N+1)$ matrix. -/
@[nolint defsWithUnderscore]
noncomputable def moorePenroseRightInverse {N : ℕ} (B : Matrix (Fin 2) (Fin (N + 1)) ℝ) :
    Matrix (Fin (N + 1)) (Fin 2) ℝ := Bᵀ * (B * Bᵀ)⁻¹

lemma precondMatrix_def {N : ℕ} (p : Fin (N + 1) → ℝ) :
    precondMatrix p = Matrix.diagonal fun i ↦ (p i)⁻¹ := by rfl

lemma precondInvMatrix_def {N : ℕ} (p : Fin (N + 1) → ℝ) :
    precondInvMatrix p = Matrix.diagonal p := by rfl

@[simp] lemma precondMatrix_mulVec {N : ℕ} (p v : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (precondMatrix p *ᵥ v) i = (p i)⁻¹ * v i := by simp [precondMatrix, mulVec_diagonal]

@[simp] lemma precondInvMatrix_mulVec {N : ℕ} (p v : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (precondInvMatrix p *ᵥ v) i = p i * v i := by simp [precondInvMatrix, mulVec_diagonal]

@[simp] lemma transpose_precondMatrix {N : ℕ} (p : Fin (N + 1) → ℝ) :
    (precondMatrix p)ᵀ = precondMatrix p := by simp [precondMatrix]

@[simp] lemma transpose_precondInvMatrix {N : ℕ} (p : Fin (N + 1) → ℝ) :
    (precondInvMatrix p)ᵀ = precondInvMatrix p := by simp [precondInvMatrix]

@[simp] lemma precondInvMatrix_mulVec_ones {N : ℕ} (p : Fin (N + 1) → ℝ) :
    precondInvMatrix p *ᵥ (fun _ ↦ (1 : ℝ)) = p := by ext i; simp

/-- Right-inverse identity $\mathbf{M}\mathbf{M}^{-1} = I$ when all coordinates of $p$ are
nonzero. -/
theorem precondMatrix_mul_precondInvMatrix {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ i, p i ≠ 0) :
    precondMatrix p * precondInvMatrix p = 1 := by
  rw [precondMatrix_def, precondInvMatrix_def, diagonal_mul_diagonal,
    show (fun i ↦ (p i)⁻¹ * p i) = fun _ ↦ (1 : ℝ) from funext fun i ↦ inv_mul_cancel₀ (hp i),
    diagonal_one]

/-- Left-inverse identity $\mathbf{M}^{-1}\mathbf{M} = I$ when all coordinates of $p$ are
nonzero. -/
theorem precondInvMatrix_mul_precondMatrix {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ i, p i ≠ 0) :
    precondInvMatrix p * precondMatrix p = 1 := by
  rw [precondInvMatrix_def, precondMatrix_def, diagonal_mul_diagonal,
    show (fun i ↦ p i * (p i)⁻¹) = fun _ ↦ (1 : ℝ) from funext fun i ↦ mul_inv_cancel₀ (hp i),
    diagonal_one]

/-- In the preconditioned basis, any nonzero vector $p$ maps to the all-ones vector
$\mathbf{M}\mathbf{p} = \mathbf{1}$. -/
theorem precondMatrix_mulVec_self {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ i, p i ≠ 0) :
    precondMatrix p *ᵥ p = fun _ ↦ 1 := by
  ext i; rw [precondMatrix_mulVec, inv_mul_cancel₀ (hp i)]

lemma transformedConstraintMatrix_def {N : ℕ} (A : Matrix (Fin 2) (Fin (N + 1)) ℝ)
    (p : Fin (N + 1) → ℝ) : transformedConstraintMatrix A p = A * precondInvMatrix p := by rfl

@[simp] lemma transformedConstraintMatrix_apply {N : ℕ} (A : Matrix (Fin 2) (Fin (N + 1)) ℝ)
    (p : Fin (N + 1) → ℝ) (i : Fin 2) (j : Fin (N + 1)) :
    transformedConstraintMatrix A p i j = A i j * p j := by
  simp [transformedConstraintMatrix, precondInvMatrix]

/-- Action of `transformedConstraintMatrix A p` on the all-ones vector equals `A *ᵥ p`. -/
lemma transformedConstraintMatrix_mulVec_ones {N : ℕ} (A : Matrix (Fin 2) (Fin (N + 1)) ℝ)
    (p : Fin (N + 1) → ℝ) :
    transformedConstraintMatrix A p *ᵥ (fun _ ↦ (1 : ℝ)) = A *ᵥ p := by
  rw [transformedConstraintMatrix_def, ← mulVec_mulVec, precondInvMatrix_mulVec_ones]

/-- Satisfying $\mathbf{B}\mathbf{q} = \mathbf{b}$ in the transformed basis is equivalent to
satisfying $\mathbf{A}(\mathbf{M}^{-1}\mathbf{q}) = \mathbf{b}$ in the original basis. -/
theorem transformedConstraintMatrix_mulVec_eq_iff {N : ℕ} (A : Matrix (Fin 2) (Fin (N + 1)) ℝ)
    (p q : Fin (N + 1) → ℝ) (b : Fin 2 → ℝ) :
    transformedConstraintMatrix A p *ᵥ q = b ↔ A *ᵥ (precondInvMatrix p *ᵥ q) = b := by
  rw [transformedConstraintMatrix_def, ← mulVec_mulVec]

/-- Basis-change equivalence of linear constraints: when all coordinates of $p$ are nonzero,
$\mathbf{A}\mathbf{p}' = \mathbf{b} \iff \mathbf{B}(\mathbf{M}\mathbf{p}') = \mathbf{b}$. -/
theorem mulVec_eq_iff_transformedConstraintMatrix_mulVec_eq {N : ℕ}
    (A : Matrix (Fin 2) (Fin (N + 1)) ℝ) {p : Fin (N + 1) → ℝ} (hp : ∀ i, p i ≠ 0)
    (p' : Fin (N + 1) → ℝ) (b : Fin 2 → ℝ) :
    A *ᵥ p' = b ↔ transformedConstraintMatrix A p *ᵥ (precondMatrix p *ᵥ p') = b := by
  rw [transformedConstraintMatrix_def, mulVec_mulVec, Matrix.mul_assoc,
    precondInvMatrix_mul_precondMatrix hp, Matrix.mul_one]

/-- If `A.mulVecLin` is surjective and $p > 0$ coordinatewise, then
`(transformedConstraintMatrix A p).mulVecLin` is surjective. -/
theorem surjective_transformedConstraintMatrix {N : ℕ} {A : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    (hA : Function.Surjective A.mulVecLin) {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i) :
    Function.Surjective (transformedConstraintMatrix A p).mulVecLin := by
  intro y; obtain ⟨w, hw⟩ := hA y
  refine ⟨precondMatrix p *ᵥ w, ?_⟩
  rw [mulVecLin_apply, ← mulVec_eq_iff_transformedConstraintMatrix_mulVec_eq A
    (fun i ↦ (hp i).ne') w y, ← mulVecLin_apply, hw]

private lemma injective_transpose_of_surjective {m n : Type*} [Fintype m] [Fintype n]
    {B : Matrix m n ℝ} (hB : Function.Surjective B.mulVecLin) :
    Function.Injective Bᵀ.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu; rw [LinearMap.mem_ker, mulVecLin_apply] at hu
  obtain ⟨x, hx⟩ := hB u; rw [mulVecLin_apply] at hx
  have hdot : u ⬝ᵥ u = 0 := by
    calc u ⬝ᵥ u = u ⬝ᵥ (B *ᵥ x) := by rw [hx]
      _ = (Bᵀ *ᵥ u) ⬝ᵥ x := by rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]
      _ = 0 := by rw [hu, zero_dotProduct]
  exact dotProduct_self_eq_zero.mp hdot

/-- If `A.mulVecLin` is surjective and $p > 0$ coordinatewise, then the transpose of
`transformedConstraintMatrix A p` is injective. -/
theorem injective_transpose_transformedConstraintMatrix {N : ℕ}
    {A : Matrix (Fin 2) (Fin (N + 1)) ℝ} (hA : Function.Surjective A.mulVecLin)
    {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i) :
    Function.Injective (transformedConstraintMatrix A p)ᵀ.mulVecLin :=
  injective_transpose_of_surjective (surjective_transformedConstraintMatrix hA hp)

/-- Positive-definiteness of $\mathbf{B}\mathbf{B}^T$ for
$\mathbf{B} = \mathbf{A}\,\mathrm{diag}(\mathbf{p})$ whenever $\mathbf{A}$ has full row rank and
$p > 0$ coordinatewise. -/
theorem posDef_transformedConstraintMatrix_mul_transpose {N : ℕ}
    {A : Matrix (Fin 2) (Fin (N + 1)) ℝ} (hA : Function.Surjective A.mulVecLin)
    {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i) :
    (transformedConstraintMatrix A p * (transformedConstraintMatrix A p)ᵀ).PosDef := by
  set B := transformedConstraintMatrix A p
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_transpose], fun x hx ↦ ?_⟩
  have hne : Bᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx
    (injective_transpose_transformedConstraintMatrix hA hp
      (by simpa only [mulVecLin_apply, map_zero] using h0))
  have hident : star x ⬝ᵥ (B * Bᵀ) *ᵥ x = (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) := by
    rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]
  rw [hident]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hne))

/-- Invertibility of $\det(\mathbf{B}\mathbf{B}^T)$ when $\mathbf{A}$ has full row rank and
$p > 0$ coordinatewise. -/
theorem isUnit_det_transformedConstraintMatrix_mul_transpose {N : ℕ}
    {A : Matrix (Fin 2) (Fin (N + 1)) ℝ} (hA : Function.Surjective A.mulVecLin)
    {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i) :
    IsUnit (transformedConstraintMatrix A p * (transformedConstraintMatrix A p)ᵀ).det :=
  isUnit_iff_ne_zero.mpr (posDef_transformedConstraintMatrix_mul_transpose hA hp).det_pos.ne'

/-- Matrix unit invertibility of $\mathbf{B}\mathbf{B}^T$ when $\mathbf{A}$ has full row rank and
$p > 0$ coordinatewise. -/
theorem isUnit_transformedConstraintMatrix_mul_transpose {N : ℕ}
    {A : Matrix (Fin 2) (Fin (N + 1)) ℝ} (hA : Function.Surjective A.mulVecLin)
    {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 < p i) :
    IsUnit (transformedConstraintMatrix A p * (transformedConstraintMatrix A p)ᵀ) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_det_transformedConstraintMatrix_mul_transpose hA hp)

lemma moorePenroseRightInverse_def {N : ℕ} (B : Matrix (Fin 2) (Fin (N + 1)) ℝ) :
    moorePenroseRightInverse B = Bᵀ * (B * Bᵀ)⁻¹ := by rfl

/-- Right-inverse identity $\mathbf{B}\mathbf{B}^+ = I_2$ whenever $\det(\mathbf{B}\mathbf{B}^T)$
is invertible. -/
theorem moorePenroseRightInverse_mul_left {N : ℕ} {B : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    (hdet : IsUnit (B * Bᵀ).det) : B * moorePenroseRightInverse B = 1 := by
  rw [moorePenroseRightInverse_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (B * Bᵀ) hdet]

/-- First Penrose identity $\mathbf{B}\mathbf{B}^+\mathbf{B} = \mathbf{B}$ when
$\det(\mathbf{B}\mathbf{B}^T)$ is invertible. -/
theorem mul_moorePenroseRightInverse_mul_self {N : ℕ} {B : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    (hdet : IsUnit (B * Bᵀ).det) : B * moorePenroseRightInverse B * B = B := by
  rw [moorePenroseRightInverse_mul_left hdet, Matrix.one_mul]

/-- Second Penrose identity $\mathbf{B}^+\mathbf{B}\mathbf{B}^+ = \mathbf{B}^+$ when
$\det(\mathbf{B}\mathbf{B}^T)$ is invertible. -/
theorem moorePenroseRightInverse_mul_mul_self {N : ℕ} {B : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    (hdet : IsUnit (B * Bᵀ).det) :
    moorePenroseRightInverse B * B * moorePenroseRightInverse B = moorePenroseRightInverse B := by
  rw [Matrix.mul_assoc, moorePenroseRightInverse_mul_left hdet, Matrix.mul_one]

/-- Symmetry (Hermitianness over $\mathbb{R}$) of $\mathbf{B}\mathbf{B}^+$ when
$\det(\mathbf{B}\mathbf{B}^T)$ is invertible. -/
theorem isHermitian_mul_moorePenroseRightInverse {N : ℕ} {B : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    (hdet : IsUnit (B * Bᵀ).det) : (B * moorePenroseRightInverse B).IsHermitian := by
  rw [moorePenroseRightInverse_mul_left hdet]; exact isHermitian_one

/-- Symmetry (Hermitianness over $\mathbb{R}$) of $\mathbf{B}^+\mathbf{B}$ for all $B$. -/
theorem isHermitian_moorePenroseRightInverse_mul {N : ℕ} (B : Matrix (Fin 2) (Fin (N + 1)) ℝ) :
    (moorePenroseRightInverse B * B).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, moorePenroseRightInverse_def]
  have hsym : (B * Bᵀ)ᵀ = B * Bᵀ := by rw [transpose_mul, transpose_transpose]
  calc (Bᵀ * (B * Bᵀ)⁻¹ * B)ᵀ
      = Bᵀ * ((B * Bᵀ)⁻¹)ᵀ * B := by
        rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = Bᵀ * (B * Bᵀ)⁻¹ * B := by rw [transpose_nonsing_inv, hsym]

lemma transpose_moorePenroseRightInverse_mul {N : ℕ} (B : Matrix (Fin 2) (Fin (N + 1)) ℝ) :
    (moorePenroseRightInverse B * B)ᵀ = moorePenroseRightInverse B * B := by
  simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
    isHermitian_moorePenroseRightInverse_mul B

/-- Idempotence of the row-space orthogonal projector $\mathbf{B}^+\mathbf{B}$. -/
lemma moorePenroseRightInverse_mul_idempotent {N : ℕ} {B : Matrix (Fin 2) (Fin (N + 1)) ℝ}
    (hdet : IsUnit (B * Bᵀ).det) :
    (moorePenroseRightInverse B * B) * (moorePenroseRightInverse B * B) =
      moorePenroseRightInverse B * B := by
  rw [← Matrix.mul_assoc, moorePenroseRightInverse_mul_mul_self hdet]

/-- When $\det(\mathbf{B}\mathbf{B}^T)$ is invertible, `moorePenroseRightInverse B` induces the
canonical Moore–Penrose pseudoinverse of `B.toEuclideanLin` on Euclidean spaces. -/
theorem isMoorePenroseInverse_moorePenroseRightInverse {N : ℕ}
    {B : Matrix (Fin 2) (Fin (N + 1)) ℝ} (hdet : IsUnit (B * Bᵀ).det) :
    LinearMap.IsMoorePenroseInverse B.toEuclideanLin
      (moorePenroseRightInverse B).toEuclideanLin :=
  Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose
    (mul_moorePenroseRightInverse_mul_self hdet)
    (moorePenroseRightInverse_mul_mul_self hdet)
    (isHermitian_mul_moorePenroseRightInverse hdet)
    (isHermitian_moorePenroseRightInverse_mul B)

/-- Equality between `(moorePenroseRightInverse B).toEuclideanLin` and
`B.toEuclideanLin.moorePenroseInverse` when $\det(\mathbf{B}\mathbf{B}^T)$ is invertible. -/
theorem toEuclideanLin_moorePenroseRightInverse_eq {N : ℕ}
    {B : Matrix (Fin 2) (Fin (N + 1)) ℝ} (hdet : IsUnit (B * Bᵀ).det) :
    (moorePenroseRightInverse B).toEuclideanLin = B.toEuclideanLin.moorePenroseInverse :=
  (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp
    (isMoorePenroseInverse_moorePenroseRightInverse hdet)

end PreconditioningAndMoorePenrose

end Papers.arxiv_2504_14730
