module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bernardi, Antonio Canale, Marco
   Stefanucci, "Degrees of Freedom in Penalized Regression: Model Selection with Adaptive
   Penalties", arXiv:2511.21595 (v3), https://arxiv.org/abs/2511.21595. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2511_21595.Defs
public import Papers.arxiv_2511_21595.TechnicalLemmas

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Block-Diagonal Group Penalty Matrices and Closed-Form Degrees-of-Freedom Estimators

Shared matrix operators and closed-form degrees-of-freedom estimator expressions for Adaptive
Lasso, Group Lasso, and Adaptive Group Lasso from Section 2 (`secs/2_theory.tex`) of Mauro
Bernardi, Antonio Canale, and Marco Stefanucci, *"Degrees of Freedom in Penalized Regression:
Model Selection with Adaptive Penalties"*, `arXiv:2511.21595v3`, under standard Lean axioms.

## Main declarations

- `adaLassoDofEst`: closed-form Adaptive Lasso degrees-of-freedom estimator for general
  magnitude-dependent weights.
- `groupPiBlock`, `groupPiMatrix`: active-group curvature blocks
  $w_g (\lVert \beta_g \rVert_2^{-1} I_{n_g} - \lVert \beta_g \rVert_2^{-3} \beta_g \beta_g^\top)$
  and their block-diagonal assembly $\Pi_{\mathcal{A}_G}$ via `Matrix.blockDiagonal'`.
- `groupHatMatrix`, `groupShrinkMatrix`, `groupLassoDofEst`: active-group projection matrix $A$,
  shrinkage operator $B$, and Group Lasso degrees-of-freedom estimator
  $\mathrm{trace}((I_n + \gamma B)^{-1} A)$.
- `groupPhiBlock`, `groupPhiMatrix`, `groupAdaptMatrix`, `adaGroupLassoDofEst`: adaptive weight
  sensitivity blocks, their block-diagonal assembly $\Phi_{\mathcal{A}_G}$, the matrix $C$, and
  the Adaptive Group Lasso degrees-of-freedom estimator
  $\mathrm{trace}((I_n + \gamma B)^{-1} (A - \gamma C))$.

## Source correspondence

- `\label{th:df_adalasso_general_weights}` (`secs/2_theory.tex:19-41`): `adaLassoDofEst`.
- `\label{eq:ABPi_g_definition}`, `\label{th:df_glasso_ortho}`, `\label{th:df_glasso_nonortho}`
  (`secs/2_theory.tex:93-123`): `groupPiBlock`, `groupPiMatrix`, `groupHatMatrix`,
  `groupShrinkMatrix`, `groupLassoDofEst`.
- `\label{th:df_adaglasso_general_weights}` (`secs/2_theory.tex:179-192`): `groupPhiBlock`,
  `groupPhiMatrix`, `groupAdaptMatrix`, `adaGroupLassoDofEst`.

## Formalization notes

See `Papers/arxiv-2511.21595/README.md` (`## Formalization Notes`) for the magnitude-evaluation
convention $z = |\hat{\beta}_j^{\mathsf{LS}}|$ in `adaLassoDofEst`.
-/

public section

namespace Papers.arxiv_2511_21595

open Matrix ProbabilityTheory
open scoped BigOperators

section AdaptiveLassoDofDefs

variable {n p : ℕ}

/-- Closed-form Adaptive Lasso degrees-of-freedom estimator
$|\mathcal{A}| - \gamma \sum_{j \in \mathcal{A}} \mathrm{sgn}(\hat{\beta}_j)
\mathrm{sgn}(\hat{\beta}_j^{\mathsf{LS}}) w_j'(|\hat{\beta}_j^{\mathsf{LS}}|)
[(X_{\mathcal{A}}^\top X_{\mathcal{A}})^{-1}]_{\pi(j), \pi(j)}$ for magnitude-dependent weights
$w_j(|\hat{\beta}_j^{\mathsf{LS}}|)$ with derivative `wDeriv j`. -/
noncomputable def adaLassoDofEst (X : Matrix (Fin n) (Fin p) ℝ) (wMag wDeriv : Fin p → ℝ → ℝ)
    (γ : ℝ) (y : Fin n → ℝ) : ℝ :=
  let βLS := multipleOlsEstimate X y
  let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
  let βhat := adaLassoAdaptiveEst X wFun γ y
  let A := adaLassoActiveSet βhat
  let X_A := activeDesignSubmatrix X A
  let G_inv := (gramMatrix X_A)⁻¹
  (A.card : ℝ) -
    γ * ∑ j : A,
      Real.sign (βhat j.1) * Real.sign (βLS j.1) * wDeriv j.1 |βLS j.1| *
        G_inv (activeOrderIso A j) (activeOrderIso A j)

theorem adaLassoDofEst_def (X : Matrix (Fin n) (Fin p) ℝ) (wMag wDeriv : Fin p → ℝ → ℝ)
    (γ : ℝ) (y : Fin n → ℝ) :
    adaLassoDofEst X wMag wDeriv γ y =
      let βLS := multipleOlsEstimate X y
      let wFun : (Fin n → ℝ) → (Fin p → ℝ) := fun z j ↦ wMag j |multipleOlsEstimate X z j|
      let βhat := adaLassoAdaptiveEst X wFun γ y
      let A := adaLassoActiveSet βhat
      let X_A := activeDesignSubmatrix X A
      let G_inv := (gramMatrix X_A)⁻¹
      (A.card : ℝ) -
        γ * ∑ j : A,
          Real.sign (βhat j.1) * Real.sign (βLS j.1) * wDeriv j.1 |βLS j.1| *
            G_inv (activeOrderIso A j) (activeOrderIso A j) := by
  rfl

@[simp, grind =]
theorem adaLassoDofEst_apply (X : Matrix (Fin n) (Fin p) ℝ) (wMag wDeriv : Fin p → ℝ → ℝ)
    (γ : ℝ) (y : Fin n → ℝ) :
    adaLassoDofEst X wMag wDeriv γ y =
      (adaLassoActiveSet
        (adaLassoAdaptiveEst X (fun z j ↦ wMag j |multipleOlsEstimate X z j|) γ y)).card -
        γ * ∑ j : adaLassoActiveSet
            (adaLassoAdaptiveEst X (fun z j ↦ wMag j |multipleOlsEstimate X z j|) γ y),
          Real.sign
            (adaLassoAdaptiveEst X (fun z j ↦ wMag j |multipleOlsEstimate X z j|) γ y j.1) *
            Real.sign (multipleOlsEstimate X y j.1) *
            wDeriv j.1 |multipleOlsEstimate X y j.1| *
            (gramMatrix (activeDesignSubmatrix X
              (adaLassoActiveSet
                (adaLassoAdaptiveEst X (fun z j ↦ wMag j |multipleOlsEstimate X z j|) γ y))))⁻¹
              (activeOrderIso _ j) (activeOrderIso _ j) := by
  rfl

end AdaptiveLassoDofDefs

section GroupPenaltyMatrices

variable {n G : ℕ} {nGroup : Fin G → ℕ}

/-- Single-group curvature block
$\Pi_g = w_g (\lVert v \rVert_2^{-1} I_m - \lVert v \rVert_2^{-3} v v^\top)$ on `Fin m`. -/
noncomputable def groupPiBlock {m : ℕ} (w : ℝ) (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  w • ((1 / vecNorm v) • (1 : Matrix (Fin m) (Fin m) ℝ) -
    (1 / vecNorm v ^ 3) • Matrix.vecMulVec v v)

theorem groupPiBlock_def {m : ℕ} (w : ℝ) (v : Fin m → ℝ) :
    groupPiBlock w v =
      w • ((1 / vecNorm v) • (1 : Matrix (Fin m) (Fin m) ℝ) -
        (1 / vecNorm v ^ 3) • Matrix.vecMulVec v v) := by
  rfl

@[simp, grind =]
theorem groupPiBlock_apply {m : ℕ} (w : ℝ) (v : Fin m → ℝ) (i j : Fin m) :
    groupPiBlock w v i j =
      w * ((1 / vecNorm v) * (if i = j then 1 else 0) - (1 / vecNorm v ^ 3) * (v i * v j)) := by
  simp [groupPiBlock_def, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- `groupPiBlock w v` is symmetric for all `w` and `v`. -/
theorem isSymm_groupPiBlock {m : ℕ} (w : ℝ) (v : Fin m → ℝ) :
    (groupPiBlock w v).IsSymm := by
  simpa [groupPiBlock_def, vecNorm_apply] using isSymm_smul_unitVecProj w v

/-- `groupPiBlock w v` is Hermitian for all `w` and `v`. -/
theorem isHermitian_groupPiBlock {m : ℕ} (w : ℝ) (v : Fin m → ℝ) :
    (groupPiBlock w v).IsHermitian :=
  isSymm_groupPiBlock w v

/-- For `0 ≤ w` and `v ≠ 0`, `groupPiBlock w v` is positive semidefinite. -/
theorem posSemidef_groupPiBlock {m : ℕ} {w : ℝ} (hw : 0 ≤ w) {v : Fin m → ℝ} (hv : v ≠ 0) :
    (groupPiBlock w v).PosSemidef := by
  simpa [groupPiBlock_def, vecNorm_apply] using posSemidef_smul_unitVecProj hw hv

/-- Any nonzero `v` lies in the kernel of `groupPiBlock w v`. -/
theorem groupPiBlock_mulVec_self {m : ℕ} (w : ℝ) {v : Fin m → ℝ} (hv : v ≠ 0) :
    groupPiBlock w v *ᵥ v = 0 := by
  simpa [groupPiBlock_def, vecNorm_apply] using smul_unitVecProj_mulVec_self w hv

/-- On a 1-dimensional group `Fin 1`, `groupPiBlock w v` vanishes identically. -/
theorem groupPiBlock_fin_one (w : ℝ) (v : Fin 1 → ℝ) :
    groupPiBlock w v = 0 := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, groupPiBlock_apply, vecNorm_fin_one,
    Matrix.zero_apply]
  by_cases hv : v 0 = 0
  · simp [hv]
  · have habs : |v 0| ≠ 0 := abs_ne_zero.mpr hv
    have hsq : v 0 * v 0 = |v 0| ^ 2 := by rw [sq_abs, sq]
    simp only [↓reduceIte, mul_one]
    rw [hsq]
    field_simp [habs]
    ring

/-- Block-diagonal active-group curvature matrix $\Pi_S = \mathrm{blockdiag}_{g \in S}(\Pi_g)$
on `ActiveGroupIdx nGroup S`. -/
noncomputable def groupPiMatrix (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) :
    Matrix (ActiveGroupIdx nGroup S) (ActiveGroupIdx nGroup S) ℝ :=
  Matrix.blockDiagonal' fun g : S ↦ groupPiBlock (w g.1) (groupSlice β g.1)

theorem groupPiMatrix_def (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) :
    groupPiMatrix w β S =
      Matrix.blockDiagonal' fun g : S ↦ groupPiBlock (w g.1) (groupSlice β g.1) := by
  rfl

@[simp, grind =]
theorem groupPiMatrix_apply_same (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G))
    (g : S) (k₁ k₂ : Fin (nGroup g.1)) :
    groupPiMatrix w β S ⟨g, k₁⟩ ⟨g, k₂⟩ = groupPiBlock (w g.1) (groupSlice β g.1) k₁ k₂ := by
  simp [groupPiMatrix_def]

theorem groupPiMatrix_apply_of_ne (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G))
    {g₁ g₂ : S} (hne : g₁ ≠ g₂) (k₁ : Fin (nGroup g₁.1)) (k₂ : Fin (nGroup g₂.1)) :
    groupPiMatrix w β S ⟨g₁, k₁⟩ ⟨g₂, k₂⟩ = 0 := by
  simp [groupPiMatrix_def, Matrix.blockDiagonal'_apply, hne]

/-- `groupPiMatrix w β S` is symmetric. -/
theorem isSymm_groupPiMatrix (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) :
    (groupPiMatrix w β S).IsSymm := by
  rw [Matrix.IsSymm, groupPiMatrix_def, Matrix.blockDiagonal'_transpose]
  congr 1; ext g : 1
  exact isSymm_groupPiBlock (w g.1) (groupSlice β g.1)

/-- For `∀ g ∈ S, 0 ≤ w g` and `∀ g ∈ S, groupSlice β g ≠ 0`, `groupPiMatrix w β S` is positive
semidefinite. -/
theorem posSemidef_groupPiMatrix {w : Fin G → ℝ} {β : GroupIdx nGroup → ℝ} {S : Finset (Fin G)}
    (hw : ∀ g ∈ S, 0 ≤ w g) (hβ : ∀ g ∈ S, groupSlice β g ≠ 0) :
    (groupPiMatrix w β S).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_groupPiMatrix w β S) fun z ↦ ?_
  simp only [star_trivial]
  have hmul : ∀ (g : S) (k : Fin (nGroup g.1)),
      (groupPiMatrix w β S *ᵥ z) ⟨g, k⟩ =
        (groupPiBlock (w g.1) (groupSlice β g.1) *ᵥ fun k' ↦ z ⟨g, k'⟩) k := by
    intro g k
    simp only [mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single g]
    · simp
    · intro g' _ hg'
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      rw [groupPiMatrix_apply_of_ne w β S hg'.symm, zero_mul]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  have hsplit : z ⬝ᵥ (groupPiMatrix w β S *ᵥ z) =
      ∑ g : S, (fun k ↦ z ⟨g, k⟩) ⬝ᵥ
        (groupPiBlock (w g.1) (groupSlice β g.1) *ᵥ fun k' ↦ z ⟨g, k'⟩) := by
    simp only [dotProduct, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hmul g k]
  rw [hsplit]
  refine Finset.sum_nonneg fun g _ ↦ ?_
  simpa [star_trivial] using
    (posSemidef_groupPiBlock (hw g.1 g.2) (hβ g.1 g.2)).dotProduct_mulVec_nonneg
      (fun k ↦ z ⟨g, k⟩)

/-- Active-group projection matrix
$A = X_S (X_S^\top X_S)^{-1} X_S^\top \in \mathbb{R}^{n \times n}$. -/
noncomputable def groupHatMatrix (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (S : Finset (Fin G)) :
    Matrix (Fin n) (Fin n) ℝ :=
  let X_S := groupActiveDesign X S
  X_S * (gramMatrix X_S)⁻¹ * X_Sᵀ

theorem groupHatMatrix_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (S : Finset (Fin G)) :
    groupHatMatrix X S =
      groupActiveDesign X S * (gramMatrix (groupActiveDesign X S))⁻¹ *
        (groupActiveDesign X S)ᵀ := by
  rfl

/-- Active-group shrinkage operator
$B = X_S (X_S^\top X_S)^{-1} \Pi_S (X_S^\top X_S)^{-1} X_S^\top \in \mathbb{R}^{n \times n}$. -/
noncomputable def groupShrinkMatrix (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (w : Fin G → ℝ)
    (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) : Matrix (Fin n) (Fin n) ℝ :=
  let X_S := groupActiveDesign X S
  let M_S := X_S * (gramMatrix X_S)⁻¹
  M_S * groupPiMatrix w β S * M_Sᵀ

theorem groupShrinkMatrix_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (w : Fin G → ℝ)
    (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) :
    groupShrinkMatrix X w β S =
      (groupActiveDesign X S * (gramMatrix (groupActiveDesign X S))⁻¹) *
        groupPiMatrix w β S *
        (groupActiveDesign X S * (gramMatrix (groupActiveDesign X S))⁻¹)ᵀ := by
  rfl

/-- Under an orthonormal design `gramMatrix X = 1`, `gramMatrix (groupActiveDesign X S) = 1`. -/
theorem gramMatrix_groupActiveDesign_of_orthonormal {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hortho : gramMatrix X = 1) (S : Finset (Fin G)) :
    gramMatrix (groupActiveDesign X S) = 1 := by
  ext ⟨⟨g₁, hg₁⟩, k₁⟩ ⟨⟨g₂, hg₂⟩, k₂⟩
  have h := congr_fun (congr_fun hortho ⟨g₁, k₁⟩) ⟨g₂, k₂⟩
  have hinj : (⟨⟨g₁, hg₁⟩, k₁⟩ : ActiveGroupIdx nGroup S) = ⟨⟨g₂, hg₂⟩, k₂⟩ ↔
      (⟨g₁, k₁⟩ : GroupIdx nGroup) = ⟨g₂, k₂⟩ := by
    constructor
    · rintro ⟨⟩; rfl
    · intro hEq; cases hEq; rfl
  simpa only [gramMatrix_apply, groupActiveDesign_apply, Matrix.one_apply, hinj] using h

/-- Under `gramMatrix X = 1`, `groupHatMatrix X S` simplifies to `X_S * X_Sᵀ`. -/
theorem groupHatMatrix_of_orthonormal {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hortho : gramMatrix X = 1) (S : Finset (Fin G)) :
    groupHatMatrix X S = groupActiveDesign X S * (groupActiveDesign X S)ᵀ := by
  rw [groupHatMatrix_def, gramMatrix_groupActiveDesign_of_orthonormal hortho S, inv_one,
    Matrix.mul_one]

/-- Under `gramMatrix X = 1`, `groupShrinkMatrix X w β S` simplifies to `X_S * Π_S * X_Sᵀ`. -/
theorem groupShrinkMatrix_of_orthonormal {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hortho : gramMatrix X = 1) (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ)
    (S : Finset (Fin G)) :
    groupShrinkMatrix X w β S =
      groupActiveDesign X S * groupPiMatrix w β S * (groupActiveDesign X S)ᵀ := by
  rw [groupShrinkMatrix_def, gramMatrix_groupActiveDesign_of_orthonormal hortho S, inv_one,
    Matrix.mul_one]

/-- Closed-form Group Lasso degrees-of-freedom estimator
$\widehat{df}_\gamma = \mathrm{trace}((I_n + \gamma B)^{-1} A)$. -/
noncomputable def groupLassoDofEst (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (γ : ℝ)
    (w : Fin G → ℝ) (y : Fin n → ℝ) : ℝ :=
  let βhat := groupLassoEst X y γ w
  let S := groupActiveSet βhat
  (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X w βhat S)⁻¹ *
    groupHatMatrix X S).trace

theorem groupLassoDofEst_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (γ : ℝ) (w : Fin G → ℝ)
    (y : Fin n → ℝ) :
    groupLassoDofEst X γ w y =
      let βhat := groupLassoEst X y γ w
      let S := groupActiveSet βhat
      (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X w βhat S)⁻¹ *
        groupHatMatrix X S).trace := by
  rfl

@[simp, grind =]
theorem groupLassoDofEst_apply (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (γ : ℝ) (w : Fin G → ℝ)
    (y : Fin n → ℝ) :
    groupLassoDofEst X γ w y =
      (((1 : Matrix (Fin n) (Fin n) ℝ) +
          γ • groupShrinkMatrix X w (groupLassoEst X y γ w)
            (groupActiveSet (groupLassoEst X y γ w)))⁻¹ *
        groupHatMatrix X (groupActiveSet (groupLassoEst X y γ w))).trace := by
  rfl

/-- Single-group adaptive sensitivity block
$\Phi_g = w_g'(\lVert v^{\mathsf{LS}} \rVert_2)
(\lVert v \rVert_2 \lVert v^{\mathsf{LS}} \rVert_2)^{-1} v (v^{\mathsf{LS}})^\top$ on `Fin m`. -/
noncomputable def groupPhiBlock {m : ℕ} (wDerivVal : ℝ) (v vLS : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (wDerivVal / (vecNorm v * vecNorm vLS)) • Matrix.vecMulVec v vLS

theorem groupPhiBlock_def {m : ℕ} (wDerivVal : ℝ) (v vLS : Fin m → ℝ) :
    groupPhiBlock wDerivVal v vLS =
      (wDerivVal / (vecNorm v * vecNorm vLS)) • Matrix.vecMulVec v vLS := by
  rfl

@[simp, grind =]
theorem groupPhiBlock_apply {m : ℕ} (wDerivVal : ℝ) (v vLS : Fin m → ℝ) (i j : Fin m) :
    groupPhiBlock wDerivVal v vLS i j =
      (wDerivVal / (vecNorm v * vecNorm vLS)) * (v i * vLS j) := by
  simp [groupPhiBlock_def, Matrix.vecMulVec_apply]

/-- Block-diagonal adaptive sensitivity matrix $\Phi_S = \mathrm{blockdiag}_{g \in S}(\Phi_g)$. -/
noncomputable def groupPhiMatrix (wDeriv : Fin G → ℝ → ℝ) (β βLS : GroupIdx nGroup → ℝ)
    (S : Finset (Fin G)) :
    Matrix (ActiveGroupIdx nGroup S) (ActiveGroupIdx nGroup S) ℝ :=
  Matrix.blockDiagonal' fun g : S ↦
    groupPhiBlock (wDeriv g.1 (vecNorm (groupSlice βLS g.1)))
      (groupSlice β g.1) (groupSlice βLS g.1)

theorem groupPhiMatrix_def (wDeriv : Fin G → ℝ → ℝ) (β βLS : GroupIdx nGroup → ℝ)
    (S : Finset (Fin G)) :
    groupPhiMatrix wDeriv β βLS S =
      Matrix.blockDiagonal' fun g : S ↦
        groupPhiBlock (wDeriv g.1 (vecNorm (groupSlice βLS g.1)))
          (groupSlice β g.1) (groupSlice βLS g.1) := by
  rfl

@[simp, grind =]
theorem groupPhiMatrix_apply_same (wDeriv : Fin G → ℝ → ℝ) (β βLS : GroupIdx nGroup → ℝ)
    (S : Finset (Fin G)) (g : S) (k₁ k₂ : Fin (nGroup g.1)) :
    groupPhiMatrix wDeriv β βLS S ⟨g, k₁⟩ ⟨g, k₂⟩ =
      groupPhiBlock (wDeriv g.1 (vecNorm (groupSlice βLS g.1)))
        (groupSlice β g.1) (groupSlice βLS g.1) k₁ k₂ := by
  simp [groupPhiMatrix_def]

/-- Active-group adaptive weight term
$C = X_S (X_S^\top X_S)^{-1} \Phi_S (X_S^\top X_S)^{-1} X_S^\top \in \mathbb{R}^{n \times n}$. -/
noncomputable def groupAdaptMatrix (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (wDeriv : Fin G → ℝ → ℝ) (β βLS : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) :
    Matrix (Fin n) (Fin n) ℝ :=
  let X_S := groupActiveDesign X S
  let M_S := X_S * (gramMatrix X_S)⁻¹
  M_S * groupPhiMatrix wDeriv β βLS S * M_Sᵀ

theorem groupAdaptMatrix_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (wDeriv : Fin G → ℝ → ℝ) (β βLS : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) :
    groupAdaptMatrix X wDeriv β βLS S =
      (groupActiveDesign X S * (gramMatrix (groupActiveDesign X S))⁻¹) *
        groupPhiMatrix wDeriv β βLS S *
        (groupActiveDesign X S * (gramMatrix (groupActiveDesign X S))⁻¹)ᵀ := by
  rfl

/-- Under `gramMatrix X = 1`, `groupAdaptMatrix X wDeriv β βLS S` simplifies to
`X_S * Φ_S * X_Sᵀ`. -/
theorem groupAdaptMatrix_of_orthonormal {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hortho : gramMatrix X = 1) (wDeriv : Fin G → ℝ → ℝ) (β βLS : GroupIdx nGroup → ℝ)
    (S : Finset (Fin G)) :
    groupAdaptMatrix X wDeriv β βLS S =
      groupActiveDesign X S * groupPhiMatrix wDeriv β βLS S * (groupActiveDesign X S)ᵀ := by
  rw [groupAdaptMatrix_def, gramMatrix_groupActiveDesign_of_orthonormal hortho S, inv_one,
    Matrix.mul_one]

/-- Closed-form Adaptive Group Lasso degrees-of-freedom estimator
$\widehat{df}_\gamma = \mathrm{trace}((I_n + \gamma B)^{-1} (A - \gamma C))$ for group-norm
weights $w_g(\lVert \hat{\beta}_g^{\mathsf{LS}} \rVert_2)$. -/
noncomputable def adaGroupLassoDofEst (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (wMag wDeriv : Fin G → ℝ → ℝ) (γ : ℝ) (y : Fin n → ℝ) : ℝ :=
  let βLS := multipleOlsEstimate X y
  let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
    fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
  let βhat := adaGroupLassoEst X wFun γ y
  let S := groupActiveSet βhat
  let A := groupHatMatrix X S
  let B := groupShrinkMatrix X (wFun y) βhat S
  let C := groupAdaptMatrix X wDeriv βhat βLS S
  (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B)⁻¹ * (A - γ • C)).trace

theorem adaGroupLassoDofEst_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (wMag wDeriv : Fin G → ℝ → ℝ) (γ : ℝ) (y : Fin n → ℝ) :
    adaGroupLassoDofEst X wMag wDeriv γ y =
      let βLS := multipleOlsEstimate X y
      let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
        fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
      let βhat := adaGroupLassoEst X wFun γ y
      let S := groupActiveSet βhat
      (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X (wFun y) βhat S)⁻¹ *
        (groupHatMatrix X S - γ • groupAdaptMatrix X wDeriv βhat βLS S)).trace := by
  rfl

end GroupPenaltyMatrices

end Papers.arxiv_2511_21595
