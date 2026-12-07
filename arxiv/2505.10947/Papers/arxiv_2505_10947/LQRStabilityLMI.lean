module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kehan Long, Jorge Cortés, Nikolay Atanasov,
   "Certifying Stability of Reinforcement Learning Policies using Generalized Lyapunov
   Functions", arXiv:2505.10947 (v4), https://arxiv.org/abs/2505.10947. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10947.Defs
public import Papers.arxiv_2505_10947.DiscountedLQR
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Matrix.Order

/-!
# Classical One-Step and Generalized Multi-Step LMI Stability for Discounted LQR

Formalization of the classical one-step LMI stability certificate (`Postoyan et al. 2017`), the
repaired joint $M$-step rollout LMI stability certificate, and the one-step feasibility inclusion
from Sections 3–4 and Appendix C of *Certifying Stability of Reinforcement Learning Policies using
Generalized Lyapunov Functions* (`arXiv:2505.10947v4`), proved under standard Lean axioms on
canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2505_10947.oneStepLMI`
- `Papers.arxiv_2505_10947.isSymm_oneStepLMI`
- `Papers.arxiv_2505_10947.dotProduct_oneStepLMI_mulVec`
- `Papers.arxiv_2505_10947.posSemidef_neg_oneStepLMI_iff`
- `Papers.arxiv_2505_10947.extendFiniteControl`
- `Papers.arxiv_2505_10947.multiStepRolloutQuad`
- `Papers.arxiv_2505_10947.initStateProj`
- `Papers.arxiv_2505_10947.stepInputProj`
- `Papers.arxiv_2505_10947.rolloutStateMatrix`
- `Papers.arxiv_2505_10947.multiStepLMI`
- `Papers.arxiv_2505_10947.isSymm_multiStepLMI`
- `Papers.arxiv_2505_10947.dotProduct_multiStepLMI_mulVec`
- `Papers.arxiv_2505_10947.posSemidef_neg_multiStepLMI_iff`
- `Papers.arxiv_2505_10947.generalized_stability_LMI_repaired`
- `Papers.arxiv_2505_10947.multiStepLMI_of_oneStepLMI`
- `Papers.arxiv_2505_10947.firstStep_gamma_condition_iff`
- `Papers.arxiv_2505_10947.classical_stability_LMI`
- `Papers.arxiv_2505_10947.classical_stability_LMI_of_stabilizable_detectable`

## Source correspondence

Compiled source `main.tex` (`arXiv:2505.10947v4`):
- Theorem 3.2, Eq. (7): `oneStepLMI`,
  `classical_stability_LMI`, `classical_stability_LMI_of_stabilizable_detectable`.
- Theorem 4.4 (repaired), Appendix C:
  `multiStepRolloutQuad`, `multiStepLMI`, `generalized_stability_LMI_repaired`.
- Remark 4.5: `multiStepLMI_of_oneStepLMI`,
  `firstStep_gamma_condition_iff`.

## Formalization Notes

The printed Theorem 4.4 (Eqs. (10a)–(12)) decouples the $M$ steps with a sign flip on $S_{i+1}$
and a per-step maximum condition on $\gamma$, allowing unstable $\gamma < 1/3$ to satisfy all
printed inequalities on the scalar benchmark. Replacing the decoupled inequalities by the joint
$M$-step rollout LMI `multiStepLMI` and the weighted average condition
$\frac{1}{M} \sum_{i=1}^M \sigma_i \gamma^{-i} < 1 + \alpha / \varpi$ repairs the theorem. See
`README.md#formalization-notes` and `Papers/arxiv_2505_10947/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2505_10947

open Filter Topology
open scoped Matrix

/-! ### Private matrix quadratic-form helpers -/

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posDef_of_isSymm_of_forall_dotProduct_mulVec_pos {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) : S.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hS) fun x hx ↦ by
    simpa using h x hx

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_pos {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) {v : m → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_pos hv

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), Matrix.vecMul_transpose]

private lemma continuous_quadForm {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    Continuous (fun x : n → ℝ ↦ x ⬝ᵥ (M *ᵥ x)) :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

private lemma sum_elim_dotProduct_sum_elim {n m : Type*} [Fintype n] [Fintype m]
    (x y : n → ℝ) (u v : m → ℝ) :
    Sum.elim x u ⬝ᵥ Sum.elim y v = x ⬝ᵥ y + u ⬝ᵥ v := by
  simp [dotProduct, Fintype.sum_sum_type]

/-! ### Classical one-step LMI stability certification -/

section OneStepLMIDef

variable {n m : Type*} [Fintype n]

/-- The **one-step augmented LQR linear matrix inequality** block matrix
$\begin{bmatrix} A^\top S_0 A - S_0 + S_1 - \varpi Q & A^\top S_0 B \\
B^\top S_0 A & B^\top S_0 B - \varpi R \end{bmatrix}$. -/
def oneStepLMI (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (S₀ S₁ : Matrix n n ℝ) (ϖ : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (Aᵀ * S₀ * A - S₀ + S₁ - ϖ • Q) (Aᵀ * S₀ * B)
    (Bᵀ * S₀ * A) (Bᵀ * S₀ * B - ϖ • R)

/-- Definitional unfolding of `oneStepLMI`. -/
theorem oneStepLMI_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (S₀ S₁ : Matrix n n ℝ) (ϖ : ℝ) :
    oneStepLMI A B Q R S₀ S₁ ϖ =
      Matrix.fromBlocks (Aᵀ * S₀ * A - S₀ + S₁ - ϖ • Q) (Aᵀ * S₀ * B)
        (Bᵀ * S₀ * A) (Bᵀ * S₀ * B - ϖ • R) := by rfl

@[simp]
theorem oneStepLMI_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (S₀ S₁ : Matrix n n ℝ) (ϖ : ℝ) (i j : n ⊕ m) :
    oneStepLMI A B Q R S₀ S₁ ϖ i j =
      Matrix.fromBlocks (Aᵀ * S₀ * A - S₀ + S₁ - ϖ • Q) (Aᵀ * S₀ * B)
        (Bᵀ * S₀ * A) (Bᵀ * S₀ * B - ϖ • R) i j := by rfl

/-- Symmetry of `oneStepLMI` when `Q`, `R`, `S₀`, and `S₁` are symmetric. -/
theorem isSymm_oneStepLMI (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ S₁ : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hS₀ : S₀.IsSymm) (hS₁ : S₁.IsSymm) (ϖ : ℝ) :
    (oneStepLMI A B Q R S₀ S₁ ϖ).IsSymm := by
  rw [oneStepLMI_def, Matrix.IsSymm, Matrix.fromBlocks_transpose]
  congr 1
  · exact (((isSymm_transpose_mul_mul A hS₀).sub hS₀).add hS₁).sub (hQ.smul ϖ)
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS₀.eq,
      Matrix.mul_assoc]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS₀.eq,
      Matrix.mul_assoc]
  · exact (isSymm_transpose_mul_mul B hS₀).sub (hR.smul ϖ)

end OneStepLMIDef

section OneStepLMIQuad

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Quadratic-form identity for `oneStepLMI` on any stacked state-input vector `Sum.elim x u`. -/
theorem dotProduct_oneStepLMI_mulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S₀ S₁ : Matrix n n ℝ) (ϖ : ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ (oneStepLMI A B Q R S₀ S₁ ϖ *ᵥ Sum.elim x u) =
      (A *ᵥ x + B *ᵥ u) ⬝ᵥ (S₀ *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (S₀ *ᵥ x) +
        x ⬝ᵥ (S₁ *ᵥ x) - ϖ * (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)) := by
  rw [oneStepLMI_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sum_elim_dotProduct_sum_elim]
  have h12 : x ⬝ᵥ ((Aᵀ * S₀ * B) *ᵥ u) = (A *ᵥ x) ⬝ᵥ (S₀ *ᵥ (B *ᵥ u)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec x Aᵀ, Matrix.vecMul_transpose]
  have h21 : u ⬝ᵥ ((Bᵀ * S₀ * A) *ᵥ x) = (B *ᵥ u) ⬝ᵥ (S₀ *ᵥ (A *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec u Bᵀ, Matrix.vecMul_transpose]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_sub, add_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_transpose_mul_mul_mulVec, h12, h21]
  ring

/-- Characterization of `(-(oneStepLMI A B Q R S₀ S₁ ϖ)).PosSemidef` via the scalar one-step
dissipation inequality when `Q`, `R`, `S₀`, `S₁` are symmetric. -/
theorem posSemidef_neg_oneStepLMI_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ S₁ : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hS₀ : S₀.IsSymm) (hS₁ : S₁.IsSymm) {ϖ : ℝ} :
    (-(oneStepLMI A B Q R S₀ S₁ ϖ)).PosSemidef ↔
      ∀ (x : n → ℝ) (u : m → ℝ),
        (A *ᵥ x + B *ᵥ u) ⬝ᵥ (S₀ *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (S₀ *ᵥ x) +
          x ⬝ᵥ (S₁ *ᵥ x) - ϖ * (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)) ≤ 0 := by
  constructor
  · intro hpsd x u
    have hnn := posSemidef_quad_nonneg hpsd (Sum.elim x u)
    rwa [Matrix.neg_mulVec, dotProduct_neg, dotProduct_oneStepLMI_mulVec, neg_nonneg] at hnn
  · intro hle
    refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
      (isSymm_oneStepLMI A B hQ hR hS₀ hS₁ ϖ).neg fun z ↦ ?_
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
    rw [hz, Matrix.neg_mulVec, dotProduct_neg, dotProduct_oneStepLMI_mulVec, neg_nonneg]
    exact hle (z ∘ Sum.inl) (z ∘ Sum.inr)

end OneStepLMIQuad

/-! ### Repaired multi-step generalized Lyapunov LMI and one-step reduction -/

section FiniteControlExtension

variable {m : Type*}

/-- Zero-extended control sequence associated with an $M$-step input tuple `u : Fin M → m → ℝ`. -/
def extendFiniteControl (M : ℕ) (u : Fin M → m → ℝ) (k : ℕ) : m → ℝ :=
  if h : k < M then u ⟨k, h⟩ else 0

/-- Definitional unfolding of `extendFiniteControl`. -/
theorem extendFiniteControl_def (M : ℕ) (u : Fin M → m → ℝ) (k : ℕ) :
    extendFiniteControl M u k = if h : k < M then u ⟨k, h⟩ else 0 := by rfl

@[simp]
theorem extendFiniteControl_of_lt {M : ℕ} (u : Fin M → m → ℝ) {k : ℕ} (hk : k < M) :
    extendFiniteControl M u k = u ⟨k, hk⟩ := by simp [extendFiniteControl, hk]

end FiniteControlExtension

section RolloutOperators

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The **$M$-step quadratic rollout dissipation functional** along `x_{j+1} = A x_j + B u_j` with
tail-sum stage-cost weights `classicalLyapunovWeight M σ j`. -/
noncomputable def multiStepRolloutQuad (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S₀ S₁ : Matrix n n ℝ)
    (ϖ : ℝ) (M : ℕ) (σ : Fin M → ℝ) (x₀ : n → ℝ) (u : Fin M → m → ℝ) : ℝ :=
  let traj := Matrix.controlTrajectory A B x₀ (extendFiniteControl M u)
  (∑ i : Fin M, σ i * (traj (i.1 + 1) ⬝ᵥ (S₀ *ᵥ traj (i.1 + 1)))) / (M : ℝ) -
    x₀ ⬝ᵥ (S₀ *ᵥ x₀) + x₀ ⬝ᵥ (S₁ *ᵥ x₀) -
    ϖ * ∑ j : Fin M,
      classicalLyapunovWeight M σ j * (traj j.1 ⬝ᵥ (Q *ᵥ traj j.1) + u j ⬝ᵥ (R *ᵥ u j))

/-- Definitional unfolding of `multiStepRolloutQuad`. -/
theorem multiStepRolloutQuad_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S₀ S₁ : Matrix n n ℝ)
    (ϖ : ℝ) (M : ℕ) (σ : Fin M → ℝ) (x₀ : n → ℝ) (u : Fin M → m → ℝ) :
    multiStepRolloutQuad A B Q R S₀ S₁ ϖ M σ x₀ u =
      (∑ i : Fin M,
          σ i * (Matrix.controlTrajectory A B x₀ (extendFiniteControl M u) (i.1 + 1) ⬝ᵥ
            (S₀ *ᵥ Matrix.controlTrajectory A B x₀ (extendFiniteControl M u) (i.1 + 1)))) /
          (M : ℝ) -
        x₀ ⬝ᵥ (S₀ *ᵥ x₀) + x₀ ⬝ᵥ (S₁ *ᵥ x₀) -
        ϖ * ∑ j : Fin M,
          classicalLyapunovWeight M σ j *
            (Matrix.controlTrajectory A B x₀ (extendFiniteControl M u) j.1 ⬝ᵥ
                (Q *ᵥ Matrix.controlTrajectory A B x₀ (extendFiniteControl M u) j.1) +
              u j ⬝ᵥ (R *ᵥ u j)) := by rfl

end RolloutOperators

section MultiStepLMIMatrix

/-- Linear coordinate projection extracting `x₀` from `(n ⊕ (Fin M × m)) → ℝ`. -/
def initStateProj {n m : Type*} [DecidableEq n] (M : ℕ) : Matrix n (n ⊕ (Fin M × m)) ℝ :=
  Matrix.fromCols (1 : Matrix n n ℝ) 0

/-- Linear coordinate projection extracting step-$j$ input `u j` from `(n ⊕ (Fin M × m)) → ℝ`. -/
def stepInputProj {n m : Type*} [DecidableEq m] (M : ℕ) (j : Fin M) :
    Matrix m (n ⊕ (Fin M × m)) ℝ :=
  Matrix.fromCols 0 (Matrix.of fun (r : m) (ks : Fin M × m) ↦ if ks = (j, r) then 1 else 0)

private lemma initStateProj_mulVec {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : ℕ) (x₀ : n → ℝ) (u : Fin M → m → ℝ) :
    initStateProj M *ᵥ Sum.elim x₀ (Function.uncurry u) = x₀ := by
  rw [initStateProj, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec, Matrix.zero_mulVec,
    add_zero]

private lemma stepInputProj_mulVec {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (M : ℕ) (j : Fin M) (x₀ : n → ℝ) (u : Fin M → m → ℝ) :
    stepInputProj M j *ᵥ Sum.elim x₀ (Function.uncurry u) = u j := by
  rw [stepInputProj, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, zero_add]
  ext r; simp [Matrix.mulVec, dotProduct]

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Linear state-rollout matrix mapping `(x₀, u_0, ..., u_{M-1})` to the state `x_k` at step `k`. -/
def rolloutStateMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ) :
    ℕ → Matrix n (n ⊕ (Fin M × m)) ℝ
  | 0 => initStateProj M
  | k + 1 =>
      A * rolloutStateMatrix A B M k + if h : k < M then B * stepInputProj M ⟨k, h⟩ else 0

/-- The **joint $M$-step LQR linear matrix inequality** symmetric block matrix on
`n ⊕ (Fin M × m)`. -/
noncomputable def multiStepLMI (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S₀ S₁ : Matrix n n ℝ)
    (ϖ : ℝ) (M : ℕ) (σ : Fin M → ℝ) : Matrix (n ⊕ (Fin M × m)) (n ⊕ (Fin M × m)) ℝ :=
  ((M : ℝ)⁻¹) • (∑ i : Fin M,
      σ i • ((rolloutStateMatrix A B M (i.1 + 1))ᵀ * S₀ * rolloutStateMatrix A B M (i.1 + 1))) -
    (initStateProj M)ᵀ * S₀ * initStateProj M + (initStateProj M)ᵀ * S₁ * initStateProj M -
    ϖ • ∑ j : Fin M, classicalLyapunovWeight M σ j •
      ((rolloutStateMatrix A B M j.1)ᵀ * Q * rolloutStateMatrix A B M j.1 +
        (stepInputProj M j)ᵀ * R * stepInputProj M j)

/-- Definitional unfolding of `multiStepLMI`. -/
theorem multiStepLMI_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S₀ S₁ : Matrix n n ℝ)
    (ϖ : ℝ) (M : ℕ) (σ : Fin M → ℝ) :
    multiStepLMI A B Q R S₀ S₁ ϖ M σ =
      ((M : ℝ)⁻¹) • (∑ i : Fin M,
          σ i • ((rolloutStateMatrix A B M (i.1 + 1))ᵀ * S₀ *
            rolloutStateMatrix A B M (i.1 + 1))) -
        (initStateProj M)ᵀ * S₀ * initStateProj M + (initStateProj M)ᵀ * S₁ * initStateProj M -
        ϖ • ∑ j : Fin M, classicalLyapunovWeight M σ j •
          ((rolloutStateMatrix A B M j.1)ᵀ * Q * rolloutStateMatrix A B M j.1 +
            (stepInputProj M j)ᵀ * R * stepInputProj M j) := by rfl

private lemma rolloutStateMatrix_mulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ)
    (x₀ : n → ℝ) (u : Fin M → m → ℝ) (k : ℕ) :
    rolloutStateMatrix A B M k *ᵥ Sum.elim x₀ (Function.uncurry u) =
      Matrix.controlTrajectory A B x₀ (extendFiniteControl M u) k := by
  induction k with
  | zero => rw [rolloutStateMatrix, initStateProj_mulVec, Matrix.controlTrajectory_zero]
  | succ k ih =>
    rw [rolloutStateMatrix, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ih,
      Matrix.controlTrajectory_succ]
    split_ifs with hk
    · rw [← Matrix.mulVec_mulVec, stepInputProj_mulVec, extendFiniteControl_of_lt u hk]
    · simp [extendFiniteControl, hk]

/-- Symmetry of `multiStepLMI` whenever `Q`, `R`, `S₀`, and `S₁` are symmetric. -/
theorem isSymm_multiStepLMI (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ S₁ : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hS₀ : S₀.IsSymm) (hS₁ : S₁.IsSymm)
    (ϖ : ℝ) (M : ℕ) (σ : Fin M → ℝ) :
    (multiStepLMI A B Q R S₀ S₁ ϖ M σ).IsSymm := by
  rw [multiStepLMI_def]
  have hsum1 : (∑ i : Fin M, σ i • ((rolloutStateMatrix A B M (i.1 + 1))ᵀ * S₀ *
      rolloutStateMatrix A B M (i.1 + 1))).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ ((isSymm_transpose_mul_mul _ hS₀).smul (σ i)).eq
  have hsum2 : (∑ j : Fin M, classicalLyapunovWeight M σ j •
      ((rolloutStateMatrix A B M j.1)ᵀ * Q * rolloutStateMatrix A B M j.1 +
        (stepInputProj M j)ᵀ * R * stepInputProj M j)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      (((isSymm_transpose_mul_mul _ hQ).add (isSymm_transpose_mul_mul _ hR)).smul _).eq
  exact (((hsum1.smul (M : ℝ)⁻¹).sub (isSymm_transpose_mul_mul _ hS₀)).add
    (isSymm_transpose_mul_mul _ hS₁)).sub (hsum2.smul ϖ)

/-- Quadratic-form evaluation of `multiStepLMI` on `Sum.elim x₀ (Function.uncurry u)`. -/
theorem dotProduct_multiStepLMI_mulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S₀ S₁ : Matrix n n ℝ)
    (ϖ : ℝ) (M : ℕ) (σ : Fin M → ℝ) (x₀ : n → ℝ) (u : Fin M → m → ℝ) :
    let z := Sum.elim x₀ (Function.uncurry u)
    z ⬝ᵥ (multiStepLMI A B Q R S₀ S₁ ϖ M σ *ᵥ z) =
      multiStepRolloutQuad A B Q R S₀ S₁ ϖ M σ x₀ u := by
  intro z; dsimp only [z]; rw [multiStepLMI_def, multiStepRolloutQuad_def]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_sum, smul_eq_mul,
    dotProduct_transpose_mul_mul_mulVec, initStateProj_mulVec, stepInputProj_mulVec,
    rolloutStateMatrix_mulVec, div_eq_inv_mul]

/-- Characterization of `(-(multiStepLMI A B Q R S₀ S₁ ϖ M σ)).PosSemidef` via nonpositivity of
`multiStepRolloutQuad` over all initial states `x₀` and $M$-step input sequences `u`. -/
theorem posSemidef_neg_multiStepLMI_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ S₁ : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hS₀ : S₀.IsSymm) (hS₁ : S₁.IsSymm)
    {ϖ : ℝ} {M : ℕ} {σ : Fin M → ℝ} :
    (-(multiStepLMI A B Q R S₀ S₁ ϖ M σ)).PosSemidef ↔
      ∀ (x₀ : n → ℝ) (u : Fin M → m → ℝ),
        multiStepRolloutQuad A B Q R S₀ S₁ ϖ M σ x₀ u ≤ 0 := by
  constructor
  · intro hpsd x₀ u
    have hnn := posSemidef_quad_nonneg hpsd (Sum.elim x₀ (Function.uncurry u))
    rwa [Matrix.neg_mulVec, dotProduct_neg, dotProduct_multiStepLMI_mulVec, neg_nonneg] at hnn
  · intro hle
    refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
      (isSymm_multiStepLMI A B hQ hR hS₀ hS₁ ϖ M σ).neg fun z ↦ ?_
    let x₀ : n → ℝ := z ∘ Sum.inl
    let u : Fin M → m → ℝ := fun j r ↦ z (Sum.inr (j, r))
    have hz : z = Sum.elim x₀ (Function.uncurry u) := by ext (i | ⟨j, r⟩) <;> rfl
    rw [hz, Matrix.neg_mulVec, dotProduct_neg, dotProduct_multiStepLMI_mulVec, neg_nonneg]
    exact hle x₀ u

end MultiStepLMIMatrix

section MultiStepLMIStability

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]

private lemma iterate_mulVec_eq (F : Matrix n n ℝ) (k : ℕ) (x : n → ℝ) :
    (fun v : n → ℝ ↦ F *ᵥ v)^[k] x = (F ^ k) *ᵥ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, pow_succ, Matrix.mulVec_mulVec]

private lemma sum_ite_zero_mul {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ) :
    ∑ i : Fin M, (if i.1 = 0 then (M : ℝ) else 0) * f i = (M : ℝ) * f ⟨0, hM⟩ := by
  rw [Finset.sum_eq_single ⟨0, hM⟩]
  · simp
  · intro i _ hi; have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0); simp [hi0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma discountedBellman_telescope
    {γ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pγ : Matrix n n ℝ} (hR : R.PosDef) (hPγ : IsStabilizingDiscountedDARE γ A B Q R Pγ)
    (hγ : 0 < γ) (x₀ : n → ℝ) (k : ℕ) :
    let K := discountedLqrGain γ A B R Pγ
    let F := discountedClosedLoop γ A B R Pγ
    ((F ^ k) *ᵥ x₀) ⬝ᵥ (Pγ *ᵥ ((F ^ k) *ᵥ x₀)) =
      γ⁻¹ ^ k * (x₀ ⬝ᵥ (Pγ *ᵥ x₀)) -
        ∑ r ∈ Finset.range k,
          γ⁻¹ ^ (k - r) *
            (((F ^ r) *ᵥ x₀) ⬝ᵥ (Q *ᵥ ((F ^ r) *ᵥ x₀)) +
              (K *ᵥ ((F ^ r) *ᵥ x₀)) ⬝ᵥ (R *ᵥ (K *ᵥ ((F ^ r) *ᵥ x₀)))) := by
  intro K F
  let ℓ : ℕ → ℝ := fun r ↦ ((F ^ r) *ᵥ x₀) ⬝ᵥ (Q *ᵥ ((F ^ r) *ᵥ x₀)) +
    (K *ᵥ ((F ^ r) *ᵥ x₀)) ⬝ᵥ (R *ᵥ (K *ᵥ ((F ^ r) *ᵥ x₀)))
  change ((F ^ k) *ᵥ x₀) ⬝ᵥ (Pγ *ᵥ ((F ^ k) *ᵥ x₀)) =
    γ⁻¹ ^ k * (x₀ ⬝ᵥ (Pγ *ᵥ x₀)) - ∑ r ∈ Finset.range k, γ⁻¹ ^ (k - r) * ℓ r
  have hγ_ne : γ ≠ 0 := hγ.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    have hbell := discountedBellman_eq hR hPγ hγ.le ((F ^ k) *ᵥ x₀)
    have hFk : F *ᵥ ((F ^ k) *ᵥ x₀) = (F ^ (k + 1)) *ᵥ x₀ := by
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    change _ = ℓ k + γ * ((F *ᵥ ((F ^ k) *ᵥ x₀)) ⬝ᵥ (Pγ *ᵥ (F *ᵥ ((F ^ k) *ᵥ x₀)))) at hbell
    rw [hFk] at hbell
    have hstep : ((F ^ (k + 1)) *ᵥ x₀) ⬝ᵥ (Pγ *ᵥ ((F ^ (k + 1)) *ᵥ x₀)) =
        γ⁻¹ * (((F ^ k) *ᵥ x₀) ⬝ᵥ (Pγ *ᵥ ((F ^ k) *ᵥ x₀))) - γ⁻¹ * ℓ k := by
      have hmul : γ * (((F ^ (k + 1)) *ᵥ x₀) ⬝ᵥ (Pγ *ᵥ ((F ^ (k + 1)) *ᵥ x₀))) =
          ((F ^ k) *ᵥ x₀) ⬝ᵥ (Pγ *ᵥ ((F ^ k) *ᵥ x₀)) - ℓ k := by linarith
      calc
        ((F ^ (k + 1)) *ᵥ x₀) ⬝ᵥ (Pγ *ᵥ ((F ^ (k + 1)) *ᵥ x₀))
            = γ⁻¹ * (γ * (((F ^ (k + 1)) *ᵥ x₀) ⬝ᵥ (Pγ *ᵥ ((F ^ (k + 1)) *ᵥ x₀)))) := by
              rw [inv_mul_cancel_left₀ hγ_ne]
        _ = γ⁻¹ * (((F ^ k) *ᵥ x₀) ⬝ᵥ (Pγ *ᵥ ((F ^ k) *ᵥ x₀)) - ℓ k) := by rw [hmul]
        _ = γ⁻¹ * (((F ^ k) *ᵥ x₀) ⬝ᵥ (Pγ *ᵥ ((F ^ k) *ᵥ x₀))) - γ⁻¹ * ℓ k := by ring
    rw [hstep, ih, Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one, mul_sub]
    have hsum_scale : γ⁻¹ * ∑ r ∈ Finset.range k, γ⁻¹ ^ (k - r) * ℓ r =
        ∑ r ∈ Finset.range k, γ⁻¹ ^ (k + 1 - r) * ℓ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrl : r ≤ k := Nat.le_of_lt (Finset.mem_range.mp hr)
      rw [show k + 1 - r = (k - r) + 1 by omega, pow_succ', ← mul_assoc]
    rw [hsum_scale, pow_succ']; ring

/-- **Repaired Generalized Lyapunov Stability for Discounted LQR via Joint Multi-Step LMIs**:
if $S_0, S_1 \succ 0$, $\varpi, \alpha > 0$, and non-negative weights $\sigma_0, \dots,
\sigma_{M-1} \ge 0$ with $\sum_{i=0}^{M-1} \sigma_i \ge M$ satisfy the joint $M$-step rollout LMI
`(-(multiStepLMI A B Q R S₀ S₁ ϖ M σ)).PosSemidef`, the DARE comparison `(S₁ - α • P₁).PosSemidef`,
and $\frac{1}{M}\sum_{i=0}^{M-1} \sigma_i \gamma^{-(i+1)} < 1 + \frac{\alpha}{\varpi}$ for
$\gamma \in (0, 1)$, then $V(x) = x^\top P_\gamma x + \frac{1}{\varpi} x^\top S_0 x$ is a
generalized $M$-step Lyapunov function for $x_{k+1} = F_\gamma^\star x_k$, and $F_\gamma^\star$
is Schur stable and globally exponentially stable. -/
theorem generalized_stability_LMI_repaired
    {γ ϖ α : ℝ} {M : ℕ} {σ : Fin M → ℝ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P₁ Pγ S₀ S₁ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hP₁ : Matrix.IsStabilizingDARE A B Q R P₁)
    (hPγ : IsStabilizingDiscountedDARE γ A B Q R Pγ)
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (hϖ : 0 < ϖ) (hα : 0 < α)
    (hM : 0 < M) (hσ_nn : ∀ i : Fin M, 0 ≤ σ i) (hσ_sum : (M : ℝ) ≤ ∑ i : Fin M, σ i)
    (hlmi : (-(multiStepLMI A B Q R S₀ S₁ ϖ M σ)).PosSemidef)
    (hcomp : (S₁ - α • P₁).PosSemidef)
    (hγ_gt : (∑ i : Fin M, σ i * γ⁻¹ ^ (i.1 + 1)) / (M : ℝ) < 1 + α / ϖ) :
    let F := discountedClosedLoop γ A B R Pγ
    let V : (n → ℝ) → ℝ := fun x ↦ x ⬝ᵥ (Pγ *ᵥ x) + (1 / ϖ) * (x ⬝ᵥ (S₀ *ᵥ x))
    IsGeneralizedLyapunovFunction (fun x ↦ F *ᵥ x) Set.univ M (fun _ ↦ σ) V ∧
      F.IsSchurStable ∧
      IsDiscreteGloballyExponentiallyStable (fun x : n → ℝ ↦ F *ᵥ x) 0 ∧
      IsDiscreteGloballyExponentiallyStable
        (fun x : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (F *ᵥ x.ofLp)) 0 := by
  intro F V
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hPγ_psd : Pγ.PosSemidef := (isStabilizingDiscountedDARE_iff.mp hPγ).1
  let MV : Matrix n n ℝ := Pγ + (1 / ϖ) • S₀
  have hMV_pos : MV.PosDef := by
    dsimp only [MV]; rw [add_comm]; exact (hS₀.smul (one_div_pos.mpr hϖ)).add_posSemidef hPγ_psd
  have hV_eq : ∀ x : n → ℝ, V x = x ⬝ᵥ (MV *ᵥ x) := fun x ↦ by
    simp [V, MV, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have hP₁γ : (P₁ - Pγ).PosSemidef :=
    posSemidef_undiscounted_sub_discounted hQ hR ⟨hγ.1, hγ.2.le⟩ hP₁ hPγ
  have hγinv_gt : 1 < γ⁻¹ := (one_lt_inv₀ hγ.1).mpr hγ.2
  let cγ : ℝ := (∑ i : Fin M, σ i * γ⁻¹ ^ (i.1 + 1)) / (M : ℝ) - 1
  have hcγ_nn : 0 ≤ cγ := by
    dsimp only [cγ]; rw [sub_nonneg, le_div_iff₀ hM_pos, one_mul]
    refine hσ_sum.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hγinv_gt.le) (hσ_nn i)
  have hcγ_lt : cγ < α / ϖ := by dsimp only [cγ]; linarith
  let η : ℝ := 1 / ϖ - cγ / α
  have hη_pos : 0 < η := by
    dsimp only [η]
    have hdiv : cγ / α < (α / ϖ) / α := div_lt_div_of_pos_right hcγ_lt hα
    have hsimp : (α / ϖ) / α = 1 / ϖ := by field_simp
    linarith
  let K := discountedLqrGain γ A B R Pγ
  have hdec : ∀ x₀ : n → ℝ,
      (∑ i : Fin M, σ i * V ((fun x ↦ F *ᵥ x)^[i.1 + 1] x₀)) / (M : ℝ) - V x₀ ≤
        -η * (x₀ ⬝ᵥ (S₁ *ᵥ x₀)) := by
    intro x₀
    let uopt : Fin M → m → ℝ := fun j ↦ K *ᵥ ((F ^ j.1) *ᵥ x₀)
    have htraj_eq : ∀ k ≤ M,
        Matrix.controlTrajectory A B x₀ (extendFiniteControl M uopt) k = (F ^ k) *ᵥ x₀ := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        have hklt : k < M := Nat.lt_of_succ_le hk
        rw [Matrix.controlTrajectory_succ, ih (Nat.le_of_lt hklt),
          extendFiniteControl_of_lt uopt hklt, pow_succ', ← Matrix.mulVec_mulVec]
        dsimp only [uopt, F, K]
        rw [discountedClosedLoop_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec _ B K]
    let qP : ℕ → ℝ := fun k ↦ ((F ^ k) *ᵥ x₀) ⬝ᵥ (Pγ *ᵥ ((F ^ k) *ᵥ x₀))
    let qS : ℕ → ℝ := fun k ↦ ((F ^ k) *ᵥ x₀) ⬝ᵥ (S₀ *ᵥ ((F ^ k) *ᵥ x₀))
    let ℓ : ℕ → ℝ := fun r ↦ ((F ^ r) *ᵥ x₀) ⬝ᵥ (Q *ᵥ ((F ^ r) *ᵥ x₀)) +
      (K *ᵥ ((F ^ r) *ᵥ x₀)) ⬝ᵥ (R *ᵥ (K *ᵥ ((F ^ r) *ᵥ x₀)))
    have hℓ_nn : ∀ r : ℕ, 0 ≤ ℓ r := fun r ↦
      add_nonneg (posSemidef_quad_nonneg hQ _) (posSemidef_quad_nonneg hR.posSemidef _)
    have hJ_weighted : (∑ i : Fin M, σ i * qP (i.1 + 1)) / (M : ℝ) - qP 0 ≤
        cγ * (x₀ ⬝ᵥ (P₁ *ᵥ x₀)) - ∑ j : Fin M, classicalLyapunovWeight M σ j * ℓ j.1 := by
      have htele : ∀ i : Fin M, qP (i.1 + 1) =
          γ⁻¹ ^ (i.1 + 1) * qP 0 -
            ∑ r ∈ Finset.range (i.1 + 1), γ⁻¹ ^ (i.1 + 1 - r) * ℓ r := fun i ↦ by
        simpa [qP, ℓ] using discountedBellman_telescope hR hPγ hγ.1 x₀ (i.1 + 1)
      simp_rw [htele, mul_sub, Finset.sum_sub_distrib, sub_div]
      have hlead : (∑ i : Fin M, σ i * (γ⁻¹ ^ (i.1 + 1) * qP 0)) / (M : ℝ) - qP 0 =
          cγ * qP 0 := by
        have hpull : ∑ i : Fin M, σ i * (γ⁻¹ ^ (i.1 + 1) * qP 0) =
            (∑ i : Fin M, σ i * γ⁻¹ ^ (i.1 + 1)) * qP 0 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
        rw [hpull, mul_div_right_comm]; dsimp only [cγ]; ring
      have hcost_ge : ∑ j : Fin M, classicalLyapunovWeight M σ j * ℓ j.1 ≤
          (∑ i : Fin M, σ i * ∑ r ∈ Finset.range (i.1 + 1), γ⁻¹ ^ (i.1 + 1 - r) * ℓ r) /
            (M : ℝ) := by
        have hstep_ge : ∀ i : Fin M, ∑ j : Fin M with j ≤ i, σ i * ℓ j.1 ≤
            σ i * ∑ r ∈ Finset.range (i.1 + 1), γ⁻¹ ^ (i.1 + 1 - r) * ℓ r := by
          intro i; rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (hσ_nn i)
          have hbij : ∑ j : Fin M with j ≤ i, ℓ j.1 = ∑ r ∈ Finset.range (i.1 + 1), ℓ r := by
            refine Finset.sum_bij (fun (j : Fin M) _ ↦ j.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
            · intro _ _ _ _ h; exact Fin.ext h
            · intro r hr
              have hrlt : r < i.1 + 1 := Finset.mem_range.mp hr
              refine ⟨⟨r, lt_of_le_of_lt (Nat.le_of_lt_succ hrlt) i.2⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact Nat.le_of_lt_succ hrlt
          rw [hbij]
          exact Finset.sum_le_sum fun r _ ↦ by
            simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hγinv_gt.le) (hℓ_nn r)
        have hswap : ∑ j : Fin M, classicalLyapunovWeight M σ j * ℓ j.1 =
            (∑ i : Fin M, ∑ j : Fin M with j ≤ i, σ i * ℓ j.1) / (M : ℝ) := by
          have hcomm : ∑ j : Fin M, (∑ i : Fin M with j ≤ i, σ i * ℓ j.1) =
              ∑ i : Fin M, ∑ j : Fin M with j ≤ i, σ i * ℓ j.1 := by
            simp only [Finset.sum_filter]; exact Finset.sum_comm
          rw [← hcomm, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [classicalLyapunovWeight_apply, div_mul_eq_mul_div, Finset.sum_mul]
        rw [hswap]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hstep_ge i) hM_pos.le
      have hP_le : qP 0 ≤ x₀ ⬝ᵥ (P₁ *ᵥ x₀) := by
        have h := posSemidef_quad_nonneg hP₁γ x₀
        dsimp only [qP]; rw [pow_zero, Matrix.one_mulVec]
        rwa [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h
      linarith [mul_le_mul_of_nonneg_left hP_le hcγ_nn]
    have hlmi_eval : multiStepRolloutQuad A B Q R S₀ S₁ ϖ M σ x₀ uopt ≤ 0 :=
      (posSemidef_neg_multiStepLMI_iff hQ.isHermitian.isSymm hR.isHermitian.isSymm
        hS₀.isHermitian.isSymm hS₁.isHermitian.isSymm).mp hlmi x₀ uopt
    have hW_weighted :
        (∑ i : Fin M, σ i * ((1 / ϖ) * qS (i.1 + 1))) / (M : ℝ) - (1 / ϖ) * qS 0 ≤
          -(1 / ϖ) * (x₀ ⬝ᵥ (S₁ *ᵥ x₀)) + ∑ j : Fin M, classicalLyapunovWeight M σ j * ℓ j.1 := by
      rw [multiStepRolloutQuad_def] at hlmi_eval
      have hsum_i : ∑ i : Fin M,
          σ i * (Matrix.controlTrajectory A B x₀ (extendFiniteControl M uopt) (i.1 + 1) ⬝ᵥ
            (S₀ *ᵥ Matrix.controlTrajectory A B x₀ (extendFiniteControl M uopt) (i.1 + 1))) =
          ∑ i : Fin M, σ i * qS (i.1 + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [htraj_eq (i.1 + 1) (Nat.succ_le_of_lt i.2)]
      have hsum_j : ∑ j : Fin M, classicalLyapunovWeight M σ j *
          (Matrix.controlTrajectory A B x₀ (extendFiniteControl M uopt) j.1 ⬝ᵥ
              (Q *ᵥ Matrix.controlTrajectory A B x₀ (extendFiniteControl M uopt) j.1) +
            uopt j ⬝ᵥ (R *ᵥ uopt j)) = ∑ j : Fin M, classicalLyapunovWeight M σ j * ℓ j.1 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [htraj_eq j.1 (Nat.le_of_lt j.2)]
      have hqS0 : qS 0 = x₀ ⬝ᵥ (S₀ *ᵥ x₀) := by dsimp only [qS]; rw [pow_zero, Matrix.one_mulVec]
      rw [hsum_i, hsum_j, ← hqS0] at hlmi_eval
      have hpull_w : (∑ i : Fin M, σ i * ((1 / ϖ) * qS (i.1 + 1))) / (M : ℝ) =
          (1 / ϖ) * ((∑ i : Fin M, σ i * qS (i.1 + 1)) / (M : ℝ)) := by
        rw [← mul_div_assoc, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull_w]
      have hscaled := mul_le_mul_of_nonneg_left hlmi_eval (one_div_pos.mpr hϖ).le
      have hϖ_ne : ϖ ≠ 0 := hϖ.ne'
      have h1 : (1 / ϖ) * (ϖ * ∑ j : Fin M, classicalLyapunovWeight M σ j * ℓ j.1) =
          ∑ j : Fin M, classicalLyapunovWeight M σ j * ℓ j.1 := by field_simp
      linarith
    have hV_split : (∑ i : Fin M, σ i * V ((fun x ↦ F *ᵥ x)^[i.1 + 1] x₀)) / (M : ℝ) - V x₀ =
        ((∑ i : Fin M, σ i * qP (i.1 + 1)) / (M : ℝ) - qP 0) +
          ((∑ i : Fin M, σ i * ((1 / ϖ) * qS (i.1 + 1))) / (M : ℝ) - (1 / ϖ) * qS 0) := by
      simp_rw [iterate_mulVec_eq]; dsimp only [V, qP, qS]
      rw [pow_zero, Matrix.one_mulVec]; simp_rw [mul_add]; rw [Finset.sum_add_distrib, add_div]
      ring
    have hS₁P₁ : α * (x₀ ⬝ᵥ (P₁ *ᵥ x₀)) ≤ x₀ ⬝ᵥ (S₁ *ᵥ x₀) := by
      have h := posSemidef_quad_nonneg hcomp x₀
      rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        sub_nonneg] at h
    have hcP₁ : cγ * (x₀ ⬝ᵥ (P₁ *ᵥ x₀)) ≤ (cγ / α) * (x₀ ⬝ᵥ (S₁ *ᵥ x₀)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_right_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left hS₁P₁ hcγ_nn
    rw [hV_split]; dsimp only [η]; linarith
  have hglf : IsGeneralizedLyapunovFunction (fun x ↦ F *ᵥ x) Set.univ M (fun _ ↦ σ) V := by
    rw [isGeneralizedLyapunovFunction_iff]
    refine ⟨hM, ?_, by simp [V], fun x _ hx ↦ by rw [hV_eq]; exact posDef_quad_pos hMV_pos hx,
      fun _ _ i ↦ hσ_nn i, fun _ _ ↦ hσ_sum,
      fun x _ hx ↦ by linarith [hdec x, mul_pos hη_pos (posDef_quad_pos hS₁ hx)]⟩
    rw [funext hV_eq]; exact (continuous_quadForm MV).continuousOn
  let σtilde := normalizedWeights M σ
  let MW : Matrix n n ℝ :=
    ∑ j : Fin M, classicalLyapunovWeight M σtilde j • ((Fᵀ ^ j.1) * MV * (F ^ j.1))
  have hσtilde_nn : ∀ i : Fin M, 0 ≤ σtilde i := normalizedWeights_nonneg hM hσ_nn hσ_sum
  have hσtilde_sum : ∑ i : Fin M, σtilde i = (M : ℝ) := sum_normalizedWeights hM hσ_sum
  have hMW_symm : MW.IsSymm := by
    dsimp only [MW]; rw [Matrix.IsSymm, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm := isSymm_transpose_mul_mul (F ^ j.1) hMV_pos.isHermitian.isSymm
    rw [Matrix.transpose_pow] at hterm; exact (hterm.smul _).eq
  have hMW_pos : MW.PosDef := by
    refine posDef_of_isSymm_of_forall_dotProduct_mulVec_pos hMW_symm fun x hx ↦ ?_
    dsimp only [MW]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
    have h0_val : classicalLyapunovWeight M σtilde ⟨0, hM⟩ *
        (x ⬝ᵥ (((Fᵀ ^ (0 : ℕ)) * MV * (F ^ (0 : ℕ))) *ᵥ x)) = x ⬝ᵥ (MV *ᵥ x) := by
      rw [classicalLyapunovWeight_zero_eq_one hM hσtilde_sum, one_mul, pow_zero, pow_zero,
        Matrix.one_mul, Matrix.mul_one]
    have hterm_nn : ∀ j : Fin M, 0 ≤ classicalLyapunovWeight M σtilde j *
        (x ⬝ᵥ (((Fᵀ ^ j.1) * MV * (F ^ j.1)) *ᵥ x)) := fun j ↦ by
      refine mul_nonneg (classicalLyapunovWeight_nonneg hσtilde_nn j) ?_
      rw [← Matrix.transpose_pow, dotProduct_transpose_mul_mul_mulVec]
      exact posSemidef_quad_nonneg hMV_pos.posSemidef _
    have hle := Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ (⟨0, hM⟩ : Fin M))
    rw [h0_val] at hle; exact lt_of_lt_of_le (posDef_quad_pos hMV_pos hx) hle
  have hSteinMW_pos : (Matrix.steinLinearMap F MW).PosDef := by
    refine posDef_of_isSymm_of_forall_dotProduct_mulVec_pos
      (Matrix.isSymm_steinLinearMap F hMW_symm) fun x₀ hx₀ ↦ ?_
    rw [← Matrix.dotProduct_steinLinearMap_mulVec]
    let v : ℕ → ℝ := fun k ↦ ((F ^ k) *ᵥ x₀) ⬝ᵥ (MV *ᵥ ((F ^ k) *ᵥ x₀))
    have hMW_eval : ∀ y : n → ℝ, y ⬝ᵥ (MW *ᵥ y) =
        ∑ j : Fin M, classicalLyapunovWeight M σtilde j *
          (((F ^ j.1) *ᵥ y) ⬝ᵥ (MV *ᵥ ((F ^ j.1) *ᵥ y))) := fun y ↦ by
      dsimp only [MW]
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul, ← Matrix.transpose_pow, dotProduct_transpose_mul_mul_mulVec]
    have hMW_Fx₀ : (F *ᵥ x₀) ⬝ᵥ (MW *ᵥ (F *ᵥ x₀)) =
        ∑ j : Fin M, classicalLyapunovWeight M σtilde j * v (j.1 + 1) := by
      rw [hMW_eval (F *ᵥ x₀)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [v]; rw [Matrix.mulVec_mulVec, ← pow_succ]
    have htele := sum_classicalLyapunovWeight_sub M σtilde v
    rw [hσtilde_sum, div_self hM_pos.ne', one_mul] at htele
    let Sσ : ℝ := ∑ j : Fin M, σ j
    have hSσ_pos : 0 < Sσ := lt_of_lt_of_le hM_pos hσ_sum
    have hlam_pos : 0 < (M : ℝ) / Sσ := div_pos hM_pos hSσ_pos
    have hlam_le : (M : ℝ) / Sσ ≤ 1 := (div_le_one hSσ_pos).mpr hσ_sum
    have hscale : (∑ i : Fin M, σtilde i * v (i.1 + 1)) / (M : ℝ) =
        ((M : ℝ) / Sσ) * ((∑ i : Fin M, σ i * v (i.1 + 1)) / (M : ℝ)) := by
      dsimp only [σtilde, Sσ]; simp_rw [normalizedWeights_apply, mul_assoc]
      rw [← Finset.mul_sum, mul_div_assoc]
    have hv_eq : ∀ k : ℕ, v k = V ((fun x ↦ F *ᵥ x)^[k] x₀) := fun k ↦ by
      rw [iterate_mulVec_eq, hV_eq]
    have hdec_v : (∑ i : Fin M, σ i * v (i.1 + 1)) / (M : ℝ) - v 0 ≤ -η * (x₀ ⬝ᵥ (S₁ *ᵥ x₀)) := by
      simpa only [hv_eq, Function.iterate_zero_apply] using hdec x₀
    have hbound : (∑ i : Fin M, σtilde i * v (i.1 + 1)) / (M : ℝ) - v 0 ≤
        -((M : ℝ) / Sσ) * (η * (x₀ ⬝ᵥ (S₁ *ᵥ x₀))) := by
      rw [hscale]
      have hmul := mul_le_mul_of_nonneg_left hdec_v hlam_pos.le
      have hv_drop : (((M : ℝ) / Sσ) - 1) * v 0 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlam_le)
          (posSemidef_quad_nonneg hMV_pos.posSemidef _)
      linarith
    have hstrict : 0 < ((M : ℝ) / Sσ) * (η * (x₀ ⬝ᵥ (S₁ *ᵥ x₀))) :=
      mul_pos hlam_pos (mul_pos hη_pos (posDef_quad_pos hS₁ hx₀))
    rw [hMW_eval x₀, hMW_Fx₀]; linarith
  have hF_schur : F.IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨MW, Matrix.steinLinearMap F MW, hMW_pos, hSteinMW_pos, rfl⟩
  exact ⟨hglf, hF_schur,
    isDiscreteGloballyExponentiallyStable_mulVec_iff_isSchurStable.mpr hF_schur,
    isDiscreteGloballyExponentiallyStable_euclidean_iff_isSchurStable.mpr hF_schur⟩

/-- **Feasibility of Multi-Step LMIs from One-Step LMIs**: for any horizon $M > 0$, choosing
$\sigma_0 = M$ and $\sigma_i = 0$ for $i > 0$ makes the joint $M$-step LMI feasible whenever the
classical one-step LMI is feasible. -/
theorem multiStepLMI_of_oneStepLMI
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {S₀ S₁ : Matrix n n ℝ} {ϖ : ℝ} {M : ℕ} (hM : 0 < M)
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hS₀ : S₀.IsSymm) (hS₁ : S₁.IsSymm)
    (hlmi : (-(oneStepLMI A B Q R S₀ S₁ ϖ)).PosSemidef) :
    (-(multiStepLMI A B Q R S₀ S₁ ϖ M
      (fun i : Fin M ↦ if i.1 = 0 then (M : ℝ) else 0))).PosSemidef := by
  let σ : Fin M → ℝ := fun i ↦ if i.1 = 0 then (M : ℝ) else 0
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [posSemidef_neg_multiStepLMI_iff hQ hR hS₀ hS₁]
  intro x₀ u; rw [multiStepRolloutQuad_def]
  have hsum_i :
      (∑ i : Fin M, σ i * (Matrix.controlTrajectory A B x₀ (extendFiniteControl M u) (i.1 + 1) ⬝ᵥ
        (S₀ *ᵥ Matrix.controlTrajectory A B x₀ (extendFiniteControl M u) (i.1 + 1)))) / (M : ℝ) =
        (A *ᵥ x₀ + B *ᵥ u ⟨0, hM⟩) ⬝ᵥ (S₀ *ᵥ (A *ᵥ x₀ + B *ᵥ u ⟨0, hM⟩)) := by
    rw [sum_ite_zero_mul hM, mul_div_cancel_left₀ _ hM_ne]
    simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
      extendFiniteControl_of_lt u hM]
  have hsum_j : ∑ j : Fin M, classicalLyapunovWeight M σ j *
      (Matrix.controlTrajectory A B x₀ (extendFiniteControl M u) j.1 ⬝ᵥ
          (Q *ᵥ Matrix.controlTrajectory A B x₀ (extendFiniteControl M u) j.1) +
        u j ⬝ᵥ (R *ᵥ u j)) = x₀ ⬝ᵥ (Q *ᵥ x₀) + u ⟨0, hM⟩ ⬝ᵥ (R *ᵥ u ⟨0, hM⟩) := by
    rw [Finset.sum_eq_single ⟨0, hM⟩]
    · have hσ_sum : ∑ i : Fin M, σ i = (M : ℝ) := by simpa using sum_ite_zero_mul hM (fun _ ↦ 1)
      rw [classicalLyapunovWeight_zero_eq_one hM hσ_sum, one_mul, Matrix.controlTrajectory_zero]
    · intro j _ hj
      have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
      have hw0 : classicalLyapunovWeight M σ j = 0 := by
        rw [classicalLyapunovWeight_apply]
        have hzero : ∑ i : Fin M with j ≤ i, σ i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [σ, (lt_of_lt_of_le hj_pos hi).ne']
        rw [hzero, zero_div]
      rw [hw0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_i, hsum_j]
  exact (posSemidef_neg_oneStepLMI_iff hQ hR hS₀ hS₁).mp hlmi x₀ (u ⟨0, hM⟩)

/-- **Equivalence of Discount-Factor Thresholds under First-Step Weighting**: under $\sigma_0 = M$
and $\sigma_{i>0} = 0$, the multi-step discount condition is equivalent to $\varpi / (\varpi +
\alpha) < \gamma$. -/
theorem firstStep_gamma_condition_iff
    {M : ℕ} (hM : 0 < M) {γ ϖ α : ℝ} (hγ : 0 < γ) (hϖ : 0 < ϖ) (hα : 0 < α) :
    (∑ i : Fin M,
        (if i.1 = 0 then (M : ℝ) else 0) * γ⁻¹ ^ (i.1 + 1)) / (M : ℝ) < 1 + α / ϖ ↔
      ϖ / (ϖ + α) < γ := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hwa : 0 < ϖ + α := by linarith
  have hsum : (∑ i : Fin M, (if i.1 = 0 then (M : ℝ) else 0) * γ⁻¹ ^ (i.1 + 1)) / (M : ℝ) =
      γ⁻¹ := by rw [sum_ite_zero_mul hM, mul_div_cancel_left₀ _ hM_ne, zero_add, pow_one]
  have hrhs : 1 + α / ϖ = (ϖ + α) / ϖ := by rw [add_div, div_self hϖ.ne']
  rw [hsum, hrhs, inv_lt_iff_one_lt_mul₀ hγ, div_mul_eq_mul_div, one_lt_div hϖ,
    mul_comm (ϖ + α) γ, div_lt_iff₀ hwa]

/-- **Lyapunov Stability via One-Step LMIs for Discounted LQR** (Postoyan et al. 2017): if
$S_0, S_1 \succ 0$ and $\varpi, \alpha > 0$ satisfy `(-(oneStepLMI A B Q R S₀ S₁ ϖ)).PosSemidef`
and `(S₁ - α • P₁).PosSemidef`, then for every $\gamma \in (\varpi / (\varpi + \alpha), 1)$, the
augmented quadratic function $V(x) = x^\top P_\gamma x + \frac{1}{\varpi} x^\top S_0 x$ is a
classical Lyapunov function for $x_{k+1} = F_\gamma^\star x_k$, and $F_\gamma^\star$ is Schur
stable and globally exponentially stable. -/
theorem classical_stability_LMI
    {γ ϖ α : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P₁ Pγ S₀ S₁ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hP₁ : Matrix.IsStabilizingDARE A B Q R P₁)
    (hPγ : IsStabilizingDiscountedDARE γ A B Q R Pγ)
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (hϖ : 0 < ϖ) (hα : 0 < α)
    (hlmi : (-(oneStepLMI A B Q R S₀ S₁ ϖ)).PosSemidef)
    (hcomp : (S₁ - α • P₁).PosSemidef)
    (hγ_gt : ϖ / (ϖ + α) < γ) :
    let F := discountedClosedLoop γ A B R Pγ
    let V : (n → ℝ) → ℝ := fun x ↦ x ⬝ᵥ (Pγ *ᵥ x) + (1 / ϖ) * (x ⬝ᵥ (S₀ *ᵥ x))
    IsLyapunovFunction (fun x ↦ F *ᵥ x) Set.univ V ∧
      F.IsSchurStable ∧
      IsDiscreteGloballyExponentiallyStable (fun x : n → ℝ ↦ F *ᵥ x) 0 ∧
      IsDiscreteGloballyExponentiallyStable
        (fun x : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (F *ᵥ x.ofLp)) 0 := by
  intro F V
  have hlmi1 := multiStepLMI_of_oneStepLMI Nat.one_pos hQ.isHermitian.isSymm
    hR.isHermitian.isSymm hS₀.isHermitian.isSymm hS₁.isHermitian.isSymm hlmi
  have hγ1 := (firstStep_gamma_condition_iff Nat.one_pos hγ.1 hϖ hα).mpr hγ_gt
  have hσ_eq : (fun i : Fin 1 ↦ if i.1 = 0 then ((1 : ℕ) : ℝ) else 0) = fun _ ↦ (1 : ℝ) := by
    ext i; fin_cases i; simp
  rw [hσ_eq] at hlmi1
  have hγ1' : (∑ i : Fin 1, (1 : ℝ) * γ⁻¹ ^ (i.1 + 1)) / ((1 : ℕ) : ℝ) < 1 + α / ϖ := by
    simpa using hγ1
  have hgen := generalized_stability_LMI_repaired hQ hR hγ hP₁ hPγ hS₀ hS₁ hϖ hα Nat.one_pos
    (fun _ ↦ zero_le_one) (by simp) hlmi1 hcomp hγ1'
  exact ⟨(isLyapunovFunction_iff_isGeneralizedLyapunovFunction_one _ _ _).mpr hgen.1, hgen.2⟩

/-- Direct corollary of `classical_stability_LMI` under stabilizability of `(A, B)` and
detectability of `(A, C)` with $Q = C^\top C$. -/
theorem classical_stability_LMI_of_stabilizable_detectable
    {γ ϖ α : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    {P₁ Pγ S₀ S₁ : Matrix n n ℝ}
    (hstab : A.IsStabilizable B) (hdet : A.IsDetectable C) (hR : R.PosDef)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hP₁ : Matrix.IsStabilizingDARE A B (Cᵀ * C) R P₁)
    (hPγ : IsStabilizingDiscountedDARE γ A B (Cᵀ * C) R Pγ)
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (hϖ : 0 < ϖ) (hα : 0 < α)
    (hlmi : (-(oneStepLMI A B (Cᵀ * C) R S₀ S₁ ϖ)).PosSemidef)
    (hcomp : (S₁ - α • P₁).PosSemidef)
    (hγ_gt : ϖ / (ϖ + α) < γ) :
    let F := discountedClosedLoop γ A B R Pγ
    let V : (n → ℝ) → ℝ := fun x ↦ x ⬝ᵥ (Pγ *ᵥ x) + (1 / ϖ) * (x ⬝ᵥ (S₀ *ᵥ x))
    (∃! P : Matrix n n ℝ, IsStabilizingDiscountedDARE γ A B (Cᵀ * C) R P) ∧
      IsLyapunovFunction (fun x ↦ F *ᵥ x) Set.univ V ∧
      F.IsSchurStable ∧
      IsDiscreteGloballyExponentiallyStable (fun x : n → ℝ ↦ F *ᵥ x) 0 := by
  have hQ : (Cᵀ * C).PosSemidef :=
    posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
      (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]) fun x ↦ by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simpa using dotProduct_self_star_nonneg (C *ᵥ x)
  have hmain := classical_stability_LMI hQ hR hγ hP₁ hPγ hS₀ hS₁ hϖ hα hlmi hcomp hγ_gt
  exact ⟨existsUnique_isStabilizingDiscountedDARE hR hstab hdet ⟨hγ.1, hγ.2.le⟩,
    hmain.1, hmain.2.1, hmain.2.2.1⟩

end MultiStepLMIStability

end Papers.arxiv_2505_10947
