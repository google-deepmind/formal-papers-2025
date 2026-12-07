module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Analog
   Computing for Signal Processing and Communications -- Part I: Computing with Microwave
   Networks", arXiv:2504.06790 (v3), https://arxiv.org/abs/2504.06790v3. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2504_06790.Analysis

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Practical Implementation of a MiLAC with a Lossless Microwave Network

Formalizes Section VI (`sec:implementation`) of Matteo Nerini and Bruno Clerckx, *Analog
Computing for Signal Processing and Communications -- Part I: Computing with Microwave Networks*
(`arXiv:2504.06790v3`), showing how a $P$-port complex MiLAC can be realized by a $2P$-port
lossless microwave network whose admittance matrix $\bar{\mathbf{Y}} = j\bar{\mathbf{B}}$ has
purely imaginary entries ($\bar{\mathbf{B}}$ real):

* Construction of the $2P \times 2P$ real susceptance matrix $\bar{\mathbf{B}}$ from the real and
  imaginary parts of $\mathbf{Y}$ and the reference conductance $Y_0 \in \mathbb{R}$
  (`eq:B-bar-1`–`eq:B-bar-4`).
* Orthogonal permutation matrix $\boldsymbol{\Pi}$ grouping real/imaginary port pairs
  (`eq:lossless-proof-2`) and the similarity identity (`eq:lossless-term-1`–`eq:lossless-term-3`).
* Exact voltage recovery $\bar{\mathbf{v}}_1 = [-j\mathbf{v}_1^T, \mathbf{v}_1^T]^T$ and
  $\bar{\mathbf{v}}_2 = [-j\mathbf{v}_2^T, \mathbf{v}_2^T]^T$ under duplicated quadrature inputs
  $\bar{\mathbf{u}} = [\mathbf{u}^T, j\mathbf{u}^T]^T$ for both $M > 0$ (`eq:v-bar`) and
  $M = 0$.
* Automatic invertibility of $\bar{\mathbf{P}} = j\bar{\mathbf{B}}/Y_0 + \mathbf{I}_{2P}$ whenever
  $\mathbf{P}$ is Hermitian (covering LMMSE and covariance matrices), together with a concrete
  $1 \times 1$ counterexample showing that $\mathbf{P}$ invertible alone does not imply
  $\bar{\mathbf{P}}$ invertible.

## Main declarations

* `Papers.arxiv_2504_06790.susceptanceOffDiagBlock`,
  `Papers.arxiv_2504_06790.susceptanceDiagBlock`,
  `Papers.arxiv_2504_06790.losslessSusceptancePartial`,
  `Papers.arxiv_2504_06790.losslessSusceptanceFull`: real susceptance matrices $\bar{\mathbf{B}}$
  (`eq:B-bar-1`–`eq:B-bar-4`).
* `Papers.arxiv_2504_06790.losslessPermEquiv`,
  `Papers.arxiv_2504_06790.losslessPermMatrix`,
  `Papers.arxiv_2504_06790.losslessPermMatrix_mul_transpose`,
  `Papers.arxiv_2504_06790.losslessPermMatrix_transpose_mul`: orthogonal permutation matrix
  $\boldsymbol{\Pi}$.
* `Papers.arxiv_2504_06790.losslessSystemMatrix_mulVec_quadrature`,
  `Papers.arxiv_2504_06790.losslessMilac_partial_output`,
  `Papers.arxiv_2504_06790.losslessMilac_full_output`: lossless MiLAC voltage recovery theorems
  (`eq:v-bar`, `eq:lossless-proof-1`–`eq:lossless-proof-3`).
* `Papers.arxiv_2504_06790.isUnit_losslessSystemMatrix_of_isHermitian`,
  `Papers.arxiv_2504_06790.isUnit_losslessSystemMatrixPartial_of_isHermitian`,
  `Papers.arxiv_2504_06790.losslessMilac_partial_output_of_isHermitian`,
  `Papers.arxiv_2504_06790.isUnit_losslessSystemMatrix_iff`,
  `Papers.arxiv_2504_06790.exists_isUnit_P_not_isUnit_losslessP`: Hermitian invertibility
  criteria, exact invertibility characterization, and $1 \times 1$ non-Hermitian counterexample.

## Source correspondence

* `main.tex`, Section `\label{sec:implementation}`:
  * `\label{eq:v-bar}`, `\label{eq:B-bar-1}`–`\label{eq:B-bar-4}`:
    `susceptanceOffDiagBlock`, `susceptanceDiagBlock`, `losslessSusceptancePartial`,
    `losslessAdmittance`.
  * `\label{eq:lossless-proof-1}`–`\label{eq:lossless-term-3}`:
    `losslessPermEquiv`, `losslessPermMatrix`, `losslessPermMatrix_mul_transpose`,
    `losslessPermMatrix_transpose_mul`, `losslessSystemMatrix_mulVec_quadrature`,
    `losslessMilac_partial_output`, `isUnit_losslessSystemMatrixPartial_of_isHermitian`,
    `losslessMilac_partial_output_of_isHermitian`.
  * All-ports lossless MiLAC ($M = 0$): `losslessSusceptanceFull`, `losslessMilac_full_output`,
    `isUnit_losslessSystemMatrix_of_isHermitian`, `isUnit_losslessSystemMatrix_iff`.

## Formalization Notes

* In Section VI (`sec:implementation`), `main.tex` claims that a lossless MiLAC with susceptance
  matrix $\bar{\mathbf{B}}$ realizes the output of any complex MiLAC with invertible
  $\mathbf{P} = \mathbf{Y}/Y_0 + \mathbf{I}_P$, implicitly assuming
  $\bar{\mathbf{P}} = j\bar{\mathbf{B}}/Y_0 + \mathbf{I}_{2P}$ is invertible whenever $\mathbf{P}$
  is invertible. On $\{[-j\mathbf{w}^T, \mathbf{w}^T]^T\}$, $\bar{\mathbf{P}}$ acts as
  $\mathbf{P}$ (up to quadrature phase), whereas on $\{[j\mathbf{w}^T, \mathbf{w}^T]^T\}$ it
  acts as $j\overline{(\mathbf{P} + 2j\mathbf{I}_P)}$ (up to quadrature phase), so
  $\bar{\mathbf{P}}$ is invertible if and only if both $\mathbf{P}$ and
  $\mathbf{P} + 2j\mathbf{I}_P$ are invertible (`isUnit_losslessSystemMatrix_iff`). For $P = 1$,
  $Y_0 = 1$, and $\mathbf{Y} = [-1 - 2j]$, $\mathbf{P} = [-2j]$ is invertible whereas
  $\bar{\mathbf{P}}$ is singular (`exists_isUnit_P_not_isUnit_losslessP`).
-/

@[expose] public section

namespace Papers.arxiv_2504_06790

open Matrix Complex

section LosslessConstructions

variable {ι ιN ιM : Type*} [Fintype ι] [Fintype ιN] [Fintype ιM]
  [DecidableEq ι] [DecidableEq ιN] [DecidableEq ιM]

/-- Real and imaginary parts of a complex matrix. -/
def matRe (A : Matrix ι ιN ℂ) : Matrix ι ιN ℝ := A.map Complex.re

/-- Imaginary part of a complex matrix. -/
def matIm (A : Matrix ι ιN ℂ) : Matrix ι ιN ℝ := A.map Complex.im

/-- Off-diagonal $2 \times 2$ real susceptance block (`eq:B-bar-4`):
$$
\begin{bmatrix} \Re\{\mathbf{Y}_{ik}\} & \Im\{\mathbf{Y}_{ik}\} \\
-\Im\{\mathbf{Y}_{ik}\} & \Re\{\mathbf{Y}_{ik}\} \end{bmatrix}.
$$ -/
def susceptanceOffDiagBlock (Yik : Matrix ι ιN ℝ) (YikIm : Matrix ι ιN ℝ) :
    Matrix (ι ⊕ ι) (ιN ⊕ ιN) ℝ :=
  fromBlocks Yik YikIm (-YikIm) Yik

/-- Diagonal $2 \times 2$ real susceptance block (`eq:B-bar-2`, `eq:B-bar-3`):
$$
\begin{bmatrix} \Re\{\mathbf{Y}_{kk}\} & \Im\{\mathbf{Y}_{kk}\} \\
-\Im\{\mathbf{Y}_{kk}\} & \Re\{\mathbf{Y}_{kk}\} \end{bmatrix}
+ Y_0 \begin{bmatrix} \mathbf{I} & \mathbf{I} \\ -\mathbf{I} & \mathbf{I} \end{bmatrix}.
$$ -/
def susceptanceDiagBlock (Y₀ : ℝ) (Ykk : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (matRe Ykk) (matIm Ykk) (-matIm Ykk) (matRe Ykk) +
    Y₀ • fromBlocks (1 : Matrix ι ι ℝ) 1 (-1) 1

/-- Complete $2P \times 2P$ real susceptance matrix $\bar{\mathbf{B}}$ (`eq:B-bar-1`–`eq:B-bar-4`)
of the lossless MiLAC realizing a partitioned complex admittance matrix
$\mathbf{Y} = \begin{bmatrix} \mathbf{Y}_{11} & \mathbf{Y}_{12} \\
\mathbf{Y}_{21} & \mathbf{Y}_{22} \end{bmatrix}$. -/
def losslessSusceptancePartial (Y₀ : ℝ) (Y₁₁ : Matrix ιN ιN ℂ) (Y₁₂ : Matrix ιN ιM ℂ)
    (Y₂₁ : Matrix ιM ιN ℂ) (Y₂₂ : Matrix ιM ιM ℂ) :
    Matrix ((ιN ⊕ ιN) ⊕ (ιM ⊕ ιM)) ((ιN ⊕ ιN) ⊕ (ιM ⊕ ιM)) ℝ :=
  fromBlocks
    (susceptanceDiagBlock Y₀ Y₁₁)
    (susceptanceOffDiagBlock (matRe Y₁₂) (matIm Y₁₂))
    (susceptanceOffDiagBlock (matRe Y₂₁) (matIm Y₂₁))
    (susceptanceDiagBlock Y₀ Y₂₂)

/-- Purely imaginary admittance matrix $\bar{\mathbf{Y}} = j \bar{\mathbf{B}}$ of a lossless
microwave network with real susceptance matrix $\bar{\mathbf{B}}$. -/
def losslessAdmittance (Bbar : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  Complex.I • Bbar.map Complex.ofReal

omit [Fintype ι] [DecidableEq ι] in
/-- Every entry of `losslessAdmittance Bbar` has zero real part (purely imaginary admittance). -/
lemma losslessAdmittance_re_eq_zero (Bbar : Matrix ι ι ℝ) (i k : ι) :
    (losslessAdmittance Bbar i k).re = 0 := by
  simp [losslessAdmittance]

omit [Fintype ιN] [Fintype ιM] [DecidableEq ιN] [DecidableEq ιM] in
/-- Index equivalence $\boldsymbol{\Pi}$ reordering $((N \oplus N) \oplus (M \oplus M))$ into
$((N \oplus M) \oplus (N \oplus M))$. -/
def losslessPermEquiv (ιN ιM : Type*) :
    (ιN ⊕ ιN) ⊕ (ιM ⊕ ιM) ≃ (ιN ⊕ ιM) ⊕ (ιN ⊕ ιM) where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inl (Sum.inr i) => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inl j) => Sum.inl (Sum.inr j)
    | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inl (Sum.inr j) => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inl i) => Sum.inl (Sum.inr i)
    | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)
  left_inv x := by rcases x with (i | i) | (j | j) <;> rfl
  right_inv x := by rcases x with (i | j) | (i | j) <;> rfl

end LosslessConstructions

section PermutationMatrix

variable {ιN ιM : Type*} [Fintype ιN] [Fintype ιM]

/-- Complex permutation matrix $\boldsymbol{\Pi}$ (`eq:lossless-proof-2`) associated with
`losslessPermEquiv`, mapping $((N \oplus N) \oplus (M \oplus M))$ to
$((N \oplus M) \oplus (N \oplus M))$. -/
def losslessPermMatrix (ιN ιM : Type*) [DecidableEq ιN] [DecidableEq ιM] :
    Matrix ((ιN ⊕ ιM) ⊕ (ιN ⊕ ιM)) ((ιN ⊕ ιN) ⊕ (ιM ⊕ ιM)) ℂ :=
  Matrix.of fun r c ↦ if losslessPermEquiv ιN ιM c = r then 1 else 0

/-- $\boldsymbol{\Pi} \boldsymbol{\Pi}^T = \mathbf{I}_{2P}$. -/
theorem losslessPermMatrix_mul_transpose [DecidableEq ιN] [DecidableEq ιM] :
    losslessPermMatrix ιN ιM * (losslessPermMatrix ιN ιM)ᵀ = 1 := by
  ext r r'
  simp only [losslessPermMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single ((losslessPermEquiv ιN ιM).symm r)]
  · by_cases h : r = r'
    · subst h; simp
    · simp [h]
  · intro c _ hc
    have hcr : losslessPermEquiv ιN ιM c ≠ r :=
      fun h ↦ hc ((losslessPermEquiv ιN ιM).symm_apply_eq.mpr h.symm).symm
    simp [hcr]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- $\boldsymbol{\Pi}^T \boldsymbol{\Pi} = \mathbf{I}_{2P}$ (`eq:lossless-proof-2`). -/
theorem losslessPermMatrix_transpose_mul [DecidableEq ιN] [DecidableEq ιM] :
    (losslessPermMatrix ιN ιM)ᵀ * losslessPermMatrix ιN ιM = 1 := by
  ext c c'
  simp only [losslessPermMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (losslessPermEquiv ιN ιM c)]
  · by_cases h : c = c'
    · subst h; simp
    · have hne : losslessPermEquiv ιN ιM c ≠ losslessPermEquiv ιN ιM c' :=
        (losslessPermEquiv ιN ιM).injective.ne h
      simp [h, Ne.symm hne]
  · intro r _ hr
    simp [Ne.symm hr]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Action of $\boldsymbol{\Pi}$ on `Sum.elim (Sum.elim (-j v₁) v₁) (Sum.elim (-j v₂) v₂)`
gives `Sum.elim (-j v) v` where `v = Sum.elim v₁ v₂`. -/
lemma losslessPermMatrix_mulVec_output [DecidableEq ιN] [DecidableEq ιM]
    (v₁ : ιN → ℂ) (v₂ : ιM → ℂ) :
    losslessPermMatrix ιN ιM *ᵥ
      Sum.elim (Sum.elim (-Complex.I • v₁) v₁) (Sum.elim (-Complex.I • v₂) v₂) =
    Sum.elim (-Complex.I • Sum.elim v₁ v₂) (Sum.elim v₁ v₂) := by
  ext r
  simp only [losslessPermMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single ((losslessPermEquiv ιN ιM).symm r)]
  · rcases r with (i | j) | (i | j) <;> simp [losslessPermEquiv]
  · intro c _ hc
    have hcr : losslessPermEquiv ιN ιM c ≠ r :=
      fun h ↦ hc ((losslessPermEquiv ιN ιM).symm_apply_eq.mpr h.symm).symm
    simp [hcr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of $\boldsymbol{\Pi}$ on `Sum.elim (Sum.elim u (j u)) (Sum.elim 0 0)` gives
`Sum.elim ũ (j ũ)` where `ũ = Sum.elim u 0`. -/
lemma losslessPermMatrix_mulVec_input [DecidableEq ιN] [DecidableEq ιM] (u : ιN → ℂ) :
    losslessPermMatrix ιN ιM *ᵥ
      Sum.elim (Sum.elim u (Complex.I • u)) (Sum.elim (0 : ιM → ℂ) (0 : ιM → ℂ)) =
    Sum.elim (Sum.elim u (0 : ιM → ℂ)) (Complex.I • Sum.elim u (0 : ιM → ℂ)) := by
  ext r
  simp only [losslessPermMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single ((losslessPermEquiv ιN ιM).symm r)]
  · rcases r with (i | j) | (i | j) <;> simp [losslessPermEquiv]
  · intro c _ hc
    have hcr : losslessPermEquiv ιN ιM c ≠ r :=
      fun h ↦ hc ((losslessPermEquiv ιN ιM).symm_apply_eq.mpr h.symm).symm
    simp [hcr]
  · intro h; exact absurd (Finset.mem_univ _) h

end PermutationMatrix

section LosslessConstructions

variable {ι ιN ιM : Type*} [Fintype ι] [Fintype ιN] [Fintype ιM]
  [DecidableEq ι] [DecidableEq ιN] [DecidableEq ιM]

/-- Permutation similarity (`eq:lossless-term-1`–`eq:lossless-term-3`):
$\boldsymbol{\Pi} \bar{\mathbf{B}} \boldsymbol{\Pi}^T$ equals the block-structured matrix
built from $\Re\{\mathbf{Y}\}$, $\Im\{\mathbf{Y}\}$, and $Y_0 \mathbf{I}_P$. -/
theorem losslessPermMatrix_mul_susceptance_mul_transpose (Y₀ : ℝ)
    (Y₁₁ : Matrix ιN ιN ℂ) (Y₁₂ : Matrix ιN ιM ℂ)
    (Y₂₁ : Matrix ιM ιN ℂ) (Y₂₂ : Matrix ιM ιM ℂ) :
    losslessPermMatrix ιN ιM *
      (losslessSusceptancePartial Y₀ Y₁₁ Y₁₂ Y₂₁ Y₂₂).map Complex.ofReal *
      (losslessPermMatrix ιN ιM)ᵀ =
    (fromBlocks
      (matRe (fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂))
      (matIm (fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂))
      (-matIm (fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂))
      (matRe (fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂)) +
     Y₀ • fromBlocks (1 : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℝ) 1 (-1) 1).map Complex.ofReal := by
  ext r r'
  simp only [losslessPermMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.map_apply]
  rw [Finset.sum_eq_single ((losslessPermEquiv ιN ιM).symm r')]
  · rw [Finset.sum_eq_single ((losslessPermEquiv ιN ιM).symm r)]
    · rcases r with (i | j) | (i | j) <;> rcases r' with (i' | j') | (i' | j') <;>
        simp [losslessPermEquiv, losslessSusceptancePartial, susceptanceDiagBlock,
          susceptanceOffDiagBlock, matRe, matIm, Matrix.one_apply]
    · intro k _ hk
      have hkr : losslessPermEquiv ιN ιM k ≠ r :=
        fun h ↦ hk ((losslessPermEquiv ιN ιM).symm_apply_eq.mpr h.symm).symm
      simp [hkr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    have hcr' : losslessPermEquiv ιN ιM c ≠ r' :=
      fun h ↦ hc ((losslessPermEquiv ιN ιM).symm_apply_eq.mpr h.symm).symm
    simp [hcr']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Core vector verification (`eq:lossless-proof-1` and `eq:lossless-proof-3`): if
$\mathbf{P}\mathbf{v} = \tilde{\mathbf{u}}$ with $\mathbf{P} = \mathbf{Y}/Y_0 + \mathbf{I}_P$,
then $\bar{\mathbf{P}} [-j\mathbf{v}_1^T, \mathbf{v}_1^T, -j\mathbf{v}_2^T, \mathbf{v}_2^T]^T =
[\mathbf{u}^T, j\mathbf{u}^T, \mathbf{0}^T, \mathbf{0}^T]^T$. -/
theorem losslessSystemMatrix_mulVec_quadrature {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    (Y₁₁ : Matrix ιN ιN ℂ) (Y₁₂ : Matrix ιN ιM ℂ)
    (Y₂₁ : Matrix ιM ιN ℂ) (Y₂₂ : Matrix ιM ιM ℂ)
    (u : ιN → ℂ) (v₁ : ιN → ℂ) (v₂ : ιM → ℂ)
    (hPv : normalizedSystemMatrix (Y₀ : ℂ) (fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂) *ᵥ Sum.elim v₁ v₂ =
      Sum.elim u (0 : ιM → ℂ)) :
    normalizedSystemMatrix (Y₀ : ℂ)
        (losslessAdmittance (losslessSusceptancePartial Y₀ Y₁₁ Y₁₂ Y₂₁ Y₂₂)) *ᵥ
      Sum.elim (Sum.elim (-Complex.I • v₁) v₁) (Sum.elim (-Complex.I • v₂) v₂) =
    Sum.elim (Sum.elim u (Complex.I • u)) (Sum.elim (0 : ιM → ℂ) (0 : ιM → ℂ)) := by
  set Y := fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂
  set Bbar := losslessSusceptancePartial Y₀ Y₁₁ Y₁₂ Y₂₁ Y₂₂
  set Pbar := normalizedSystemMatrix (Y₀ : ℂ) (losslessAdmittance Bbar)
  set v := Sum.elim v₁ v₂
  set utilde := Sum.elim u (0 : ιM → ℂ)
  set vbar := Sum.elim (Sum.elim (-Complex.I • v₁) v₁) (Sum.elim (-Complex.I • v₂) v₂)
  set ubar := Sum.elim (Sum.elim u (Complex.I • u)) (Sum.elim (0 : ιM → ℂ) (0 : ιM → ℂ))
  have hY₀C : (Y₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY₀
  have hYv : ∀ idx, (Y *ᵥ v) idx + (Y₀ : ℂ) * v idx = (Y₀ : ℂ) * utilde idx := by
    intro idx
    have hidx := congr_fun hPv idx
    simp only [normalizedSystemMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_div] at hidx
    calc (Y *ᵥ v) idx + (Y₀ : ℂ) * v idx
        = (Y₀ : ℂ) * ((Y₀ : ℂ)⁻¹ * (Y *ᵥ v) idx + v idx) := by field_simp [hY₀C]
      _ = (Y₀ : ℂ) * utilde idx := by rw [hidx]
  have hconj :
      losslessPermMatrix ιN ιM * Pbar * (losslessPermMatrix ιN ιM)ᵀ =
      (Complex.I / (Y₀ : ℂ)) •
        (fromBlocks (matRe Y) (matIm Y) (-matIm Y) (matRe Y) +
          Y₀ • fromBlocks (1 : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℝ) 1 (-1) 1).map Complex.ofReal +
        1 := by
    have hPbar : Pbar = (Complex.I / (Y₀ : ℂ)) • Bbar.map Complex.ofReal + 1 := by
      simp only [Pbar, normalizedSystemMatrix_def, losslessAdmittance, smul_smul, div_eq_mul_inv,
        mul_one, mul_comm]
    rw [hPbar, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      losslessPermMatrix_mul_transpose, Matrix.mul_smul, Matrix.smul_mul,
      losslessPermMatrix_mul_susceptance_mul_transpose]
  have hperm_lhs :
      losslessPermMatrix ιN ιM *ᵥ (Pbar *ᵥ vbar) =
        ((losslessPermMatrix ιN ιM * Pbar * (losslessPermMatrix ιN ιM)ᵀ) *ᵥ
          (losslessPermMatrix ιN ιM *ᵥ vbar)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      losslessPermMatrix_transpose_mul, Matrix.mul_one]
  have hreduced :
      (losslessPermMatrix ιN ιM * Pbar * (losslessPermMatrix ιN ιM)ᵀ) *ᵥ
        (losslessPermMatrix ιN ιM *ᵥ vbar) =
      losslessPermMatrix ιN ιM *ᵥ ubar := by
    rw [hconj, losslessPermMatrix_mulVec_output, losslessPermMatrix_mulVec_input]
    ext (idx | idx)
    · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, Sum.elim_inl, smul_eq_mul]
      have hmv :
          ((fromBlocks (matRe Y) (matIm Y) (-matIm Y) (matRe Y) +
              Y₀ • fromBlocks (1 : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℝ) 1 (-1) 1).map Complex.ofReal *ᵥ
            Sum.elim (-Complex.I • v) v) (Sum.inl idx) =
          -Complex.I * ((Y *ᵥ v) idx + (Y₀ : ℂ) * v idx) + (Y₀ : ℂ) * v idx := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.map_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.one_apply, matRe, matIm, Complex.ofReal_add, Complex.ofReal_mul,
          smul_eq_mul, Pi.smul_apply]
        have hs1 :
            (∑ x : ιN ⊕ ιM,
              (↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * (-Complex.I * v x)) =
            (∑ x : ιN ⊕ ιM, ↑(Y idx x).re * (-Complex.I * v x)) +
              (Y₀ : ℂ) * (-Complex.I * v idx) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single idx]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs2 :
            (∑ x : ιN ⊕ ιM,
              (↑(Y idx x).im + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * v x) =
            (∑ x : ιN ⊕ ιM, ↑(Y idx x).im * v x) + (Y₀ : ℂ) * v idx := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single idx]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs1, hs2]
        have hcomb :
            (∑ x : ιN ⊕ ιM, ↑(Y idx x).re * (-Complex.I * v x)) +
              (∑ x : ιN ⊕ ιM, ↑(Y idx x).im * v x) =
            -Complex.I * ∑ x : ιN ⊕ ιM, Y idx x * v x := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          calc ↑(Y idx x).re * (-Complex.I * v x) + ↑(Y idx x).im * v x
              = -Complex.I * ((↑(Y idx x).re + ↑(Y idx x).im * Complex.I) * v x) := by
                  ring_nf; norm_num [Complex.I_sq]
            _ = -Complex.I * (Y idx x * v x) := by rw [Complex.re_add_im]
        linear_combination hcomb
      rw [hmv, hYv idx]
      field_simp [hY₀C]
      simp only [v, utilde]
      ring_nf
      norm_num [Complex.I_sq]
    · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, Sum.elim_inr, smul_eq_mul]
      have hmv :
          ((fromBlocks (matRe Y) (matIm Y) (-matIm Y) (matRe Y) +
              Y₀ • fromBlocks (1 : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℝ) 1 (-1) 1).map Complex.ofReal *ᵥ
            Sum.elim (-Complex.I • v) v) (Sum.inr idx) =
          (Y *ᵥ v) idx + (Y₀ : ℂ) * v idx + Complex.I * ((Y₀ : ℂ) * v idx) := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.map_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply, Matrix.neg_apply, matRe, matIm, Complex.ofReal_add,
          Complex.ofReal_mul, smul_eq_mul, Pi.smul_apply]
        have hs1 :
            (∑ x : ιN ⊕ ιM,
              (↑(-(Y idx x).im) + ↑Y₀ * ↑(-if idx = x then (1 : ℝ) else 0)) *
                (-Complex.I * v x)) =
            (∑ x : ιN ⊕ ιM, -↑(Y idx x).im * (-Complex.I * v x)) -
              (Y₀ : ℂ) * (-Complex.I * v idx) := by
          simp_rw [add_mul, Finset.sum_add_distrib, sub_eq_add_neg]
          refine congrArg₂ (· + ·) ?_ ?_
          · simp [Complex.ofReal_neg]
          · rw [Finset.sum_eq_single idx]
            · simp
            · intro x _ hx; simp [hx.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hs2 :
            (∑ x : ιN ⊕ ιM,
              (↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * v x) =
            (∑ x : ιN ⊕ ιM, ↑(Y idx x).re * v x) + (Y₀ : ℂ) * v idx := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single idx]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs1, hs2]
        have hcomb :
            (∑ x : ιN ⊕ ιM, -↑(Y idx x).im * (-Complex.I * v x)) +
              (∑ x : ιN ⊕ ιM, ↑(Y idx x).re * v x) =
            ∑ x : ιN ⊕ ιM, Y idx x * v x := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hreim : (Y idx x).re + (Y idx x).im * Complex.I = Y idx x :=
            Complex.re_add_im (Y idx x)
          linear_combination v x * hreim
        linear_combination hcomb
      rw [hmv, hYv idx]
      field_simp [hY₀C]
      simp only [v, utilde]
      ring_nf
      norm_num [Complex.I_sq]
  have hcancel := congr_arg (fun w ↦ (losslessPermMatrix ιN ιM)ᵀ *ᵥ w) (hperm_lhs.trans hreduced)
  simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, losslessPermMatrix_transpose_mul,
    Matrix.one_mul, Matrix.one_mulVec] using hcancel

/-- **Lossless MiLAC output theorem (`eq:v-bar`)**: when $Y_0 \neq 0$, $\mathbf{P}$ is invertible,
and $\bar{\mathbf{P}} = j\bar{\mathbf{B}}/Y_0 + \mathbf{I}_{2P}$ is invertible, the $2P$-port
lossless MiLAC with duplicated quadrature input $\bar{\mathbf{u}} = [\mathbf{u}^T, j\mathbf{u}^T]^T$
outputs $\bar{\mathbf{v}}_1 = [-j\mathbf{v}_1^T, \mathbf{v}_1^T]^T$ and
$\bar{\mathbf{v}}_2 = [-j\mathbf{v}_2^T, \mathbf{v}_2^T]^T$, where $(\mathbf{v}_1, \mathbf{v}_2)$
is the output of the original complex $P$-port MiLAC. -/
theorem losslessMilac_partial_output {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    (Y₁₁ : Matrix ιN ιN ℂ) (Y₁₂ : Matrix ιN ιM ℂ)
    (Y₂₁ : Matrix ιM ιN ℂ) (Y₂₂ : Matrix ιM ιM ℂ)
    (hP : IsUnit (normalizedSystemMatrix (Y₀ : ℂ) (fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂)))
    (hPbar : IsUnit (normalizedSystemMatrix (Y₀ : ℂ)
      (losslessAdmittance (losslessSusceptancePartial Y₀ Y₁₁ Y₁₂ Y₂₁ Y₂₂))))
    (u : ιN → ℂ) :
    let Y := fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂
    let Bbar := losslessSusceptancePartial Y₀ Y₁₁ Y₁₂ Y₂₁ Y₂₂
    let ubar := Sum.elim u (Complex.I • u)
    let v₁ := (normalizedSystemMatrix (Y₀ : ℂ) Y)⁻¹.toBlocks₁₁ *ᵥ u
    let v₂ := (normalizedSystemMatrix (Y₀ : ℂ) Y)⁻¹.toBlocks₂₁ *ᵥ u
    milac1 (Y₀ : ℂ) ubar (componentsOfAdmittanceMatrix (losslessAdmittance Bbar)) =
      Sum.elim (-Complex.I • v₁) v₁ ∧
    milac2 (Y₀ : ℂ) ubar (componentsOfAdmittanceMatrix (losslessAdmittance Bbar)) =
      Sum.elim (-Complex.I • v₂) v₂ := by
  intro Y Bbar ubar v₁ v₂
  set P := normalizedSystemMatrix (Y₀ : ℂ) Y
  set Pbar := normalizedSystemMatrix (Y₀ : ℂ) (losslessAdmittance Bbar)
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPbardet : IsUnit Pbar.det := (Matrix.isUnit_iff_isUnit_det Pbar).mp hPbar
  have hPv : P *ᵥ Sum.elim v₁ v₂ = Sum.elim u (0 : ιM → ℂ) := by
    have hblocks : P⁻¹ = fromBlocks P⁻¹.toBlocks₁₁ P⁻¹.toBlocks₁₂ P⁻¹.toBlocks₂₁ P⁻¹.toBlocks₂₂ :=
      (fromBlocks_toBlocks P⁻¹).symm
    have hv_eq : Sum.elim v₁ v₂ = P⁻¹ *ᵥ Sum.elim u (0 : ιM → ℂ) := by
      rw [hblocks, fromBlocks_mulVec]; simp [v₁, v₂, P]
    rw [hv_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet, Matrix.one_mulVec]
  have hquad := losslessSystemMatrix_mulVec_quadrature hY₀ Y₁₁ Y₁₂ Y₂₁ Y₂₂ u v₁ v₂ hPv
  have hvbar :
      Pbar⁻¹ *ᵥ Sum.elim ubar (0 : ιM ⊕ ιM → ℂ) =
        Sum.elim (Sum.elim (-Complex.I • v₁) v₁) (Sum.elim (-Complex.I • v₂) v₂) := by
    have hzero : Sum.elim ubar (0 : ιM ⊕ ιM → ℂ) =
        Sum.elim (Sum.elim u (Complex.I • u)) (Sum.elim (0 : ιM → ℂ) (0 : ιM → ℂ)) := by
      ext (i | j) <;> simp [ubar]
    rw [hzero, ← hquad, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Pbar hPbardet,
      Matrix.one_mulVec]
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · have hi := congr_fun hvbar (Sum.inl i)
    simpa [milac1_def, milac3_def, Pbar] using hi
  · have hj := congr_fun hvbar (Sum.inr j)
    simpa [milac2_def, milac3_def, Pbar] using hj

/-- Full-port ($M = 0$) real susceptance matrix $\bar{\mathbf{B}}$ (`eq:v-M0` lossless case):
$$
\bar{\mathbf{B}} = \begin{bmatrix} \Re\{\mathbf{Y}\} & \Im\{\mathbf{Y}\} \\
-\Im\{\mathbf{Y}\} & \Re\{\mathbf{Y}\} \end{bmatrix}
+ Y_0 \begin{bmatrix} \mathbf{I}_N & \mathbf{I}_N \\ -\mathbf{I}_N & \mathbf{I}_N \end{bmatrix}.
$$ -/
def losslessSusceptanceFull (Y₀ : ℝ) (Y : Matrix ιN ιN ℂ) : Matrix (ιN ⊕ ιN) (ιN ⊕ ιN) ℝ :=
  susceptanceDiagBlock Y₀ Y

private lemma losslessFullSystemMatrix_mulVec_negI {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    (Y : Matrix ιN ιN ℂ) (w : ιN → ℂ) :
    normalizedSystemMatrix (Y₀ : ℂ)
        (losslessAdmittance (losslessSusceptanceFull Y₀ Y)) *ᵥ
      Sum.elim (-Complex.I • w) w =
    Sum.elim (normalizedSystemMatrix (Y₀ : ℂ) Y *ᵥ w)
      (Complex.I • (normalizedSystemMatrix (Y₀ : ℂ) Y *ᵥ w)) := by
  set P := normalizedSystemMatrix (Y₀ : ℂ) Y
  set Pbar := normalizedSystemMatrix (Y₀ : ℂ) (losslessAdmittance (losslessSusceptanceFull Y₀ Y))
  have hY₀C : (Y₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY₀
  have hPw : ∀ idx, (Y *ᵥ w) idx + (Y₀ : ℂ) * w idx = (Y₀ : ℂ) * (P *ᵥ w) idx := by
    intro idx
    have hmul : P *ᵥ w = ((1 / (Y₀ : ℂ)) • (Y *ᵥ w)) + w := by
      simp [P, normalizedSystemMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hi := congr_fun hmul idx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_div] at hi
    rw [hi]
    field_simp [hY₀C]
  ext (idx | idx)
  · simp only [Pbar, normalizedSystemMatrix_def, losslessAdmittance, losslessSusceptanceFull,
      susceptanceDiagBlock, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply, matRe, matIm,
      smul_eq_mul, Pi.smul_apply, one_div]
    have hs1 :
        (∑ x : ιN,
          (↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * (-Complex.I * w x)) =
        (∑ x : ιN, ↑(Y idx x).re * (-Complex.I * w x)) + (Y₀ : ℂ) * (-Complex.I * w idx) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single idx]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 :
        (∑ x : ιN,
          (↑(Y idx x).im + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * w x) =
        (∑ x : ιN, ↑(Y idx x).im * w x) + (Y₀ : ℂ) * w idx := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single idx]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcomb :
        (∑ x : ιN, ↑(Y idx x).re * (-Complex.I * w x)) +
          (∑ x : ιN, ↑(Y idx x).im * w x) =
        -Complex.I * (Y *ᵥ w) idx := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      calc ↑(Y idx x).re * (-Complex.I * w x) + ↑(Y idx x).im * w x
          = -Complex.I * ((↑(Y idx x).re + ↑(Y idx x).im * Complex.I) * w x) := by
              ring_nf; norm_num [Complex.I_sq]
        _ = -Complex.I * (Y idx x * w x) := by rw [Complex.re_add_im]
    simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte, Complex.ofReal_add,
      Complex.ofReal_mul]
    have heq1 :
        (∑ x : ιN,
          ((↑Y₀)⁻¹ *
            (Complex.I * (↑(Y idx x).re + ↑Y₀ * ↑(if idx = x then (1 : ℝ) else 0))) +
            if idx = x then (1 : ℂ) else 0) * (-Complex.I * w x)) =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          (∑ x : ιN, (↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) *
            (-Complex.I * w x)) + (-Complex.I * w idx) := by
      calc
        (∑ x : ιN,
          ((↑Y₀)⁻¹ *
            (Complex.I * (↑(Y idx x).re + ↑Y₀ * ↑(if idx = x then (1 : ℝ) else 0))) +
            if idx = x then (1 : ℂ) else 0) * (-Complex.I * w x))
          = (∑ x : ιN,
              (Y₀ : ℂ)⁻¹ * Complex.I *
                ((↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) *
                  (-Complex.I * w x))) +
            ∑ x : ιN, (if idx = x then (1 : ℂ) else 0) * (-Complex.I * w x) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              ring
        _ = (Y₀ : ℂ)⁻¹ * Complex.I *
              (∑ x : ιN, (↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) *
                (-Complex.I * w x)) + (-Complex.I * w idx) := by
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_eq_single idx]
              · simp
              · intro x _ hx; simp [Ne.symm hx]
              · intro h; exact absurd (Finset.mem_univ _) h
    have heq2 :
        (∑ x : ιN,
          ((↑Y₀)⁻¹ *
            (Complex.I * (↑(Y idx x).im + ↑Y₀ * ↑(if idx = x then (1 : ℝ) else 0))) + 0) *
            w x) =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          (∑ x : ιN, (↑(Y idx x).im + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * w x) := by
      simp_rw [add_zero, mul_assoc, ← Finset.mul_sum]
    rw [heq1, heq2, hs1, hs2]
    have hlin :
        (Y₀ : ℂ)⁻¹ * Complex.I *
            ((∑ x : ιN, ↑(Y idx x).re * (-Complex.I * w x)) + (Y₀ : ℂ) * (-Complex.I * w idx) +
              ((∑ x : ιN, ↑(Y idx x).im * w x) + (Y₀ : ℂ) * w idx)) +
          -Complex.I * w idx =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          (-Complex.I * ((Y *ᵥ w) idx + (Y₀ : ℂ) * w idx) + (Y₀ : ℂ) * w idx) +
          -Complex.I * w idx := by
      linear_combination (Y₀ : ℂ)⁻¹ * Complex.I * hcomb
    have hstep :
        (Y₀ : ℂ)⁻¹ * Complex.I *
            ((∑ x : ιN, ↑(Y idx x).re * (-Complex.I * w x)) + (Y₀ : ℂ) * (-Complex.I * w idx)) +
          -Complex.I * w idx +
          (Y₀ : ℂ)⁻¹ * Complex.I *
            ((∑ x : ιN, ↑(Y idx x).im * w x) + (Y₀ : ℂ) * w idx) =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          (-Complex.I * ((Y *ᵥ w) idx + (Y₀ : ℂ) * w idx) + (Y₀ : ℂ) * w idx) +
          -Complex.I * w idx := by
      linear_combination hlin
    rw [hstep, hPw idx]
    simp only [Matrix.mulVec, dotProduct]
    field_simp [hY₀C]
    ring_nf
    norm_num [Complex.I_sq]
  · simp only [Pbar, normalizedSystemMatrix_def, losslessAdmittance, losslessSusceptanceFull,
      susceptanceDiagBlock, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, matRe, matIm,
      Matrix.neg_apply, smul_eq_mul, Pi.smul_apply, one_div]
    have hs1 :
        (∑ x : ιN,
          (↑(-(Y idx x).im) + ↑Y₀ * (if idx = x then (-1 : ℝ) else 0)) * (-Complex.I * w x)) =
        (∑ x : ιN, -↑(Y idx x).im * (-Complex.I * w x)) - (Y₀ : ℂ) * (-Complex.I * w idx) := by
      simp_rw [add_mul, Finset.sum_add_distrib, sub_eq_add_neg]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp [Complex.ofReal_neg]
      · rw [Finset.sum_eq_single idx]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 :
        (∑ x : ιN,
          (↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * w x) =
        (∑ x : ιN, ↑(Y idx x).re * w x) + (Y₀ : ℂ) * w idx := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single idx]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcomb :
        (∑ x : ιN, -↑(Y idx x).im * (-Complex.I * w x)) +
          (∑ x : ιN, ↑(Y idx x).re * w x) =
        (Y *ᵥ w) idx := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hreim : (Y idx x).re + (Y idx x).im * Complex.I = Y idx x :=
        Complex.re_add_im (Y idx x)
      linear_combination w x * hreim
    simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_mul]
    have heq1 :
        (∑ x : ιN,
          ((↑Y₀)⁻¹ *
            (Complex.I * (-↑(Y idx x).im + ↑Y₀ * -↑(if idx = x then (1 : ℝ) else 0))) + 0) *
            (-Complex.I * w x)) =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          (∑ x : ιN, (↑(-(Y idx x).im) + ↑Y₀ * (if idx = x then (-1 : ℝ) else 0)) *
            (-Complex.I * w x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Complex.ofReal_neg]
      split_ifs <;> norm_num <;> ring
    have heq2 :
        (∑ x : ιN,
          ((↑Y₀)⁻¹ *
            (Complex.I * (↑(Y idx x).re + ↑Y₀ * ↑(if idx = x then (1 : ℝ) else 0))) +
            if idx = x then (1 : ℂ) else 0) * w x) =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          (∑ x : ιN, (↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * w x) +
          w idx := by
      calc
        (∑ x : ιN,
          ((↑Y₀)⁻¹ *
            (Complex.I * (↑(Y idx x).re + ↑Y₀ * ↑(if idx = x then (1 : ℝ) else 0))) +
            if idx = x then (1 : ℂ) else 0) * w x)
          = (∑ x : ιN,
              (Y₀ : ℂ)⁻¹ * Complex.I *
                ((↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * w x)) +
            ∑ x : ιN, (if idx = x then (1 : ℂ) else 0) * w x := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              ring
        _ = (Y₀ : ℂ)⁻¹ * Complex.I *
              (∑ x : ιN, (↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * w x) +
              w idx := by
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_eq_single idx]
              · simp
              · intro x _ hx; simp [Ne.symm hx]
              · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq1, heq2, hs1, hs2]
    have hlin :
        (Y₀ : ℂ)⁻¹ * Complex.I *
            ((∑ x : ιN, -↑(Y idx x).im * (-Complex.I * w x)) - (Y₀ : ℂ) * (-Complex.I * w idx) +
              ((∑ x : ιN, ↑(Y idx x).re * w x) + (Y₀ : ℂ) * w idx)) +
          w idx =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          ((Y *ᵥ w) idx + (Y₀ : ℂ) * w idx + Complex.I * ((Y₀ : ℂ) * w idx)) + w idx := by
      linear_combination (Y₀ : ℂ)⁻¹ * Complex.I * hcomb
    have hstep :
        (Y₀ : ℂ)⁻¹ * Complex.I *
            ((∑ x : ιN, -↑(Y idx x).im * (-Complex.I * w x)) - (Y₀ : ℂ) * (-Complex.I * w idx)) +
          ((Y₀ : ℂ)⁻¹ * Complex.I *
            ((∑ x : ιN, ↑(Y idx x).re * w x) + (Y₀ : ℂ) * w idx) + w idx) =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          ((Y *ᵥ w) idx + (Y₀ : ℂ) * w idx + Complex.I * ((Y₀ : ℂ) * w idx)) + w idx := by
      linear_combination hlin
    rw [hstep, hPw idx]
    simp only [Matrix.mulVec, dotProduct]
    field_simp [hY₀C]
    ring_nf
    norm_num [Complex.I_sq]

private lemma losslessFullSystemMatrix_mulVec_posI {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    (Y : Matrix ιN ιN ℂ) (w : ιN → ℂ) :
    let Pconj := (normalizedSystemMatrix (Y₀ : ℂ) Y).map star
    (normalizedSystemMatrix (Y₀ : ℂ)
        (losslessAdmittance (losslessSusceptanceFull Y₀ Y)) *ᵥ
      Sum.elim (Complex.I • w) w) =
    Sum.elim (fun idx ↦ -(Pconj *ᵥ w) idx + 2 * Complex.I * w idx)
      (fun idx ↦ Complex.I * (Pconj *ᵥ w) idx + 2 * w idx) := by
  intro Pconj
  set Pbar := normalizedSystemMatrix (Y₀ : ℂ) (losslessAdmittance (losslessSusceptanceFull Y₀ Y))
  have hY₀C : (Y₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY₀
  have hPcw : ∀ idx, ((Y.map star) *ᵥ w) idx + (Y₀ : ℂ) * w idx = (Y₀ : ℂ) * (Pconj *ᵥ w) idx := by
    intro idx
    have hmap : Pconj = (1 / (Y₀ : ℂ)) • (Y.map star) + 1 := by
      ext i j
      simp [Pconj, normalizedSystemMatrix_def, Matrix.one_apply]
    have hmul : Pconj *ᵥ w = ((1 / (Y₀ : ℂ)) • ((Y.map star) *ᵥ w)) + w := by
      rw [hmap, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hi := congr_fun hmul idx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_div] at hi
    rw [hi]
    field_simp [hY₀C]
  ext (idx | idx)
  · simp only [Pbar, normalizedSystemMatrix_def, losslessAdmittance, losslessSusceptanceFull,
      susceptanceDiagBlock, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply, matRe, matIm,
      smul_eq_mul, Pi.smul_apply, one_div, Sum.inl.injEq, reduceCtorEq, ↓reduceIte,
      Complex.ofReal_add, Complex.ofReal_mul]
    have hs1 :
        (∑ x : ιN,
          (↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * (Complex.I * w x)) =
        (∑ x : ιN, ↑(Y idx x).re * (Complex.I * w x)) + (Y₀ : ℂ) * (Complex.I * w idx) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single idx]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 :
        (∑ x : ιN,
          (↑(Y idx x).im + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * w x) =
        (∑ x : ιN, ↑(Y idx x).im * w x) + (Y₀ : ℂ) * w idx := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single idx]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcomb :
        (∑ x : ιN, ↑(Y idx x).re * (Complex.I * w x)) +
          (∑ x : ιN, ↑(Y idx x).im * w x) =
        Complex.I * ((Y.map star) *ᵥ w) idx := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hstar : star (Y idx x) = ↑(Y idx x).re - ↑(Y idx x).im * Complex.I := by
        apply Complex.ext <;> simp
      rw [hstar]
      ring_nf
      norm_num [Complex.I_sq]
    have heq1 :
        (∑ x : ιN,
          ((↑Y₀)⁻¹ *
            (Complex.I * (↑(Y idx x).re + ↑Y₀ * ↑(if idx = x then (1 : ℝ) else 0))) +
            if idx = x then (1 : ℂ) else 0) * (Complex.I * w x)) =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          (∑ x : ιN, (↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) *
            (Complex.I * w x)) + (Complex.I * w idx) := by
      calc
        (∑ x : ιN,
          ((↑Y₀)⁻¹ *
            (Complex.I * (↑(Y idx x).re + ↑Y₀ * ↑(if idx = x then (1 : ℝ) else 0))) +
            if idx = x then (1 : ℂ) else 0) * (Complex.I * w x))
          = (∑ x : ιN,
              (Y₀ : ℂ)⁻¹ * Complex.I *
                ((↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) *
                  (Complex.I * w x))) +
            ∑ x : ιN, (if idx = x then (1 : ℂ) else 0) * (Complex.I * w x) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              ring
        _ = (Y₀ : ℂ)⁻¹ * Complex.I *
              (∑ x : ιN, (↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) *
                (Complex.I * w x)) + (Complex.I * w idx) := by
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_eq_single idx]
              · simp
              · intro x _ hx; simp [Ne.symm hx]
              · intro h; exact absurd (Finset.mem_univ _) h
    have heq2 :
        (∑ x : ιN,
          ((↑Y₀)⁻¹ *
            (Complex.I * (↑(Y idx x).im + ↑Y₀ * ↑(if idx = x then (1 : ℝ) else 0))) + 0) *
            w x) =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          (∑ x : ιN, (↑(Y idx x).im + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * w x) := by
      simp_rw [add_zero, mul_assoc, ← Finset.mul_sum]
    rw [heq1, heq2, hs1, hs2]
    have hlin :
        (Y₀ : ℂ)⁻¹ * Complex.I *
            ((∑ x : ιN, ↑(Y idx x).re * (Complex.I * w x)) + (Y₀ : ℂ) * (Complex.I * w idx) +
              ((∑ x : ιN, ↑(Y idx x).im * w x) + (Y₀ : ℂ) * w idx)) +
          Complex.I * w idx =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          (Complex.I * (((Y.map star) *ᵥ w) idx + (Y₀ : ℂ) * w idx) + (Y₀ : ℂ) * w idx) +
          Complex.I * w idx := by
      linear_combination (Y₀ : ℂ)⁻¹ * Complex.I * hcomb
    have hstep :
        (Y₀ : ℂ)⁻¹ * Complex.I *
            ((∑ x : ιN, ↑(Y idx x).re * (Complex.I * w x)) + (Y₀ : ℂ) * (Complex.I * w idx)) +
          Complex.I * w idx +
          (Y₀ : ℂ)⁻¹ * Complex.I *
            ((∑ x : ιN, ↑(Y idx x).im * w x) + (Y₀ : ℂ) * w idx) =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          (Complex.I * (((Y.map star) *ᵥ w) idx + (Y₀ : ℂ) * w idx) + (Y₀ : ℂ) * w idx) +
          Complex.I * w idx := by
      linear_combination hlin
    rw [hstep, hPcw idx]
    simp only [Matrix.mulVec, dotProduct]
    field_simp [hY₀C]
    ring_nf
    norm_num [Complex.I_sq]
    ring
  · simp only [Pbar, normalizedSystemMatrix_def, losslessAdmittance, losslessSusceptanceFull,
      susceptanceDiagBlock, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, matRe, matIm,
      Matrix.neg_apply, smul_eq_mul, Pi.smul_apply, one_div, Sum.inr.injEq, reduceCtorEq,
      ↓reduceIte, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
    have hs1 :
        (∑ x : ιN,
          (↑(-(Y idx x).im) + ↑Y₀ * (if idx = x then (-1 : ℝ) else 0)) * (Complex.I * w x)) =
        (∑ x : ιN, -↑(Y idx x).im * (Complex.I * w x)) - (Y₀ : ℂ) * (Complex.I * w idx) := by
      simp_rw [add_mul, Finset.sum_add_distrib, sub_eq_add_neg]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp [Complex.ofReal_neg]
      · rw [Finset.sum_eq_single idx]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 :
        (∑ x : ιN,
          (↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * w x) =
        (∑ x : ιN, ↑(Y idx x).re * w x) + (Y₀ : ℂ) * w idx := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single idx]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcomb :
        (∑ x : ιN, -↑(Y idx x).im * (Complex.I * w x)) +
          (∑ x : ιN, ↑(Y idx x).re * w x) =
        ((Y.map star) *ᵥ w) idx := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hstar : star (Y idx x) = ↑(Y idx x).re - ↑(Y idx x).im * Complex.I := by
        apply Complex.ext <;> simp
      rw [hstar]
      norm_num [Complex.I_sq]
      ring
    have heq1 :
        (∑ x : ιN,
          ((↑Y₀)⁻¹ *
            (Complex.I * (-↑(Y idx x).im + ↑Y₀ * -↑(if idx = x then (1 : ℝ) else 0))) + 0) *
            (Complex.I * w x)) =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          (∑ x : ιN, (↑(-(Y idx x).im) + ↑Y₀ * (if idx = x then (-1 : ℝ) else 0)) *
            (Complex.I * w x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Complex.ofReal_neg]
      split_ifs <;> norm_num <;> ring
    have heq2 :
        (∑ x : ιN,
          ((↑Y₀)⁻¹ *
            (Complex.I * (↑(Y idx x).re + ↑Y₀ * ↑(if idx = x then (1 : ℝ) else 0))) +
            if idx = x then (1 : ℂ) else 0) * w x) =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          (∑ x : ιN, (↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * w x) +
          w idx := by
      calc
        (∑ x : ιN,
          ((↑Y₀)⁻¹ *
            (Complex.I * (↑(Y idx x).re + ↑Y₀ * ↑(if idx = x then (1 : ℝ) else 0))) +
            if idx = x then (1 : ℂ) else 0) * w x)
          = (∑ x : ιN,
              (Y₀ : ℂ)⁻¹ * Complex.I *
                ((↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * w x)) +
            ∑ x : ιN, (if idx = x then (1 : ℂ) else 0) * w x := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              ring
        _ = (Y₀ : ℂ)⁻¹ * Complex.I *
              (∑ x : ιN, (↑(Y idx x).re + ↑Y₀ * (if idx = x then (1 : ℝ) else 0)) * w x) +
              w idx := by
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_eq_single idx]
              · simp
              · intro x _ hx; simp [Ne.symm hx]
              · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq1, heq2, hs1, hs2]
    have hlin :
        (Y₀ : ℂ)⁻¹ * Complex.I *
            ((∑ x : ιN, -↑(Y idx x).im * (Complex.I * w x)) - (Y₀ : ℂ) * (Complex.I * w idx) +
              ((∑ x : ιN, ↑(Y idx x).re * w x) + (Y₀ : ℂ) * w idx)) +
          w idx =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          (((Y.map star) *ᵥ w) idx + (Y₀ : ℂ) * w idx - Complex.I * ((Y₀ : ℂ) * w idx)) +
            w idx := by
      linear_combination (Y₀ : ℂ)⁻¹ * Complex.I * hcomb
    have hstep :
        (Y₀ : ℂ)⁻¹ * Complex.I *
            ((∑ x : ιN, -↑(Y idx x).im * (Complex.I * w x)) - (Y₀ : ℂ) * (Complex.I * w idx)) +
          ((Y₀ : ℂ)⁻¹ * Complex.I *
            ((∑ x : ιN, ↑(Y idx x).re * w x) + (Y₀ : ℂ) * w idx) + w idx) =
        (Y₀ : ℂ)⁻¹ * Complex.I *
          (((Y.map star) *ᵥ w) idx + (Y₀ : ℂ) * w idx - Complex.I * ((Y₀ : ℂ) * w idx)) +
            w idx := by
      linear_combination hlin
    rw [hstep, hPcw idx]
    simp only [Matrix.mulVec, dotProduct]
    field_simp [hY₀C]
    ring_nf
    norm_num [Complex.I_sq]
    ring

/-- Full-port ($M = 0$) lossless MiLAC output recovery: with duplicated input
$\bar{\mathbf{u}} = [\mathbf{u}^T, j\mathbf{u}^T]^T$, the lossless $2N$-port MiLAC outputs
$\bar{\mathbf{v}}_1 = [-j\mathbf{v}_1^T, \mathbf{v}_1^T]^T$ where
$\mathbf{v}_1 = \mathbf{P}^{-1}\mathbf{u}$. -/
theorem losslessMilac_full_output {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) (Y : Matrix ιN ιN ℂ)
    (hP : IsUnit (normalizedSystemMatrix (Y₀ : ℂ) Y))
    (hPbar : IsUnit (normalizedSystemMatrix (Y₀ : ℂ)
      (losslessAdmittance (losslessSusceptanceFull Y₀ Y))))
    (u : ιN → ℂ) :
    let Bbar := losslessSusceptanceFull Y₀ Y
    let ubar := Sum.elim u (Complex.I • u)
    let v₁ := (normalizedSystemMatrix (Y₀ : ℂ) Y)⁻¹ *ᵥ u
    milacFull (Y₀ : ℂ) ubar (componentsOfAdmittanceMatrix (losslessAdmittance Bbar)) =
      Sum.elim (-Complex.I • v₁) v₁ := by
  intro Bbar ubar v₁
  set P := normalizedSystemMatrix (Y₀ : ℂ) Y
  set Pbar := normalizedSystemMatrix (Y₀ : ℂ) (losslessAdmittance Bbar)
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPbardet : IsUnit Pbar.det := (Matrix.isUnit_iff_isUnit_det Pbar).mp hPbar
  have hPv : P *ᵥ v₁ = u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet, Matrix.one_mulVec]
  have hquad : Pbar *ᵥ Sum.elim (-Complex.I • v₁) v₁ = ubar := by
    rw [losslessFullSystemMatrix_mulVec_negI hY₀ Y v₁, hPv]
  calc milacFull (Y₀ : ℂ) ubar (componentsOfAdmittanceMatrix (losslessAdmittance Bbar))
      = Pbar⁻¹ *ᵥ ubar := by simp [milacFull_def, Pbar]
    _ = Pbar⁻¹ *ᵥ (Pbar *ᵥ Sum.elim (-Complex.I • v₁) v₁) := by rw [← hquad]
    _ = (Pbar⁻¹ * Pbar) *ᵥ Sum.elim (-Complex.I • v₁) v₁ := Matrix.mulVec_mulVec _ _ _
    _ = Sum.elim (-Complex.I • v₁) v₁ := by
        rw [Matrix.nonsing_inv_mul Pbar hPbardet, Matrix.one_mulVec]

/-- **Hermitian invertibility criterion for lossless MiLACs**: if
$Y_0 \in \mathbb{R} \setminus \{0\}$
and $\mathbf{P} = \mathbf{Y}/Y_0 + \mathbf{I}_N$ is both Hermitian and invertible (as holds for all
LMMSE and covariance matrices in Sections IV–V), then the $2N \times 2N$ lossless system matrix
$\bar{\mathbf{P}} = j\bar{\mathbf{B}}/Y_0 + \mathbf{I}_{2N}$ is automatically invertible. -/
theorem isUnit_losslessSystemMatrix_of_isHermitian {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) (Y : Matrix ιN ιN ℂ)
    (hHerm : Matrix.IsHermitian (normalizedSystemMatrix (Y₀ : ℂ) Y))
    (hP : IsUnit (normalizedSystemMatrix (Y₀ : ℂ) Y)) :
    IsUnit (normalizedSystemMatrix (Y₀ : ℂ)
      (losslessAdmittance (losslessSusceptanceFull Y₀ Y))) := by
  set P := normalizedSystemMatrix (Y₀ : ℂ) Y
  set Pbar := normalizedSystemMatrix (Y₀ : ℂ)
    (losslessAdmittance (losslessSusceptanceFull Y₀ Y))
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  rcases (Matrix.exists_mulVec_eq_zero_iff (M := Pbar)).mpr hdet0 with ⟨v, hv0, hPv0⟩
  let a : ιN → ℂ := fun i ↦ v (Sum.inl i)
  let b : ιN → ℂ := fun i ↦ v (Sum.inr i)
  let w₁ : ιN → ℂ := fun i ↦ (b i + Complex.I * a i) / 2
  let w₂ : ιN → ℂ := fun i ↦ (b i - Complex.I * a i) / 2
  have hv_decomp : v = Sum.elim (-Complex.I • w₁) w₁ + Sum.elim (Complex.I • w₂) w₂ := by
    ext (i | i) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
      smul_eq_mul, w₁, w₂, a, b]
    · ring_nf; norm_num [Complex.I_sq]
    · ring
  rw [hv_decomp, Matrix.mulVec_add, losslessFullSystemMatrix_mulVec_negI hY₀ Y w₁,
    losslessFullSystemMatrix_mulVec_posI hY₀ Y w₂] at hPv0
  set Pconj := P.map star
  have htop : ∀ idx, (P *ᵥ w₁) idx + (-(Pconj *ᵥ w₂) idx + 2 * Complex.I * w₂ idx) = 0 :=
    fun idx ↦ congr_fun hPv0 (Sum.inl idx)
  have hbot : ∀ idx,
      Complex.I * (P *ᵥ w₁) idx + (Complex.I * (Pconj *ᵥ w₂) idx + 2 * w₂ idx) = 0 :=
    fun idx ↦ congr_fun hPv0 (Sum.inr idx)
  have heq_w₂ : ∀ idx, Complex.I * (Pconj *ᵥ w₂) idx + 2 * w₂ idx = 0 := by
    intro idx
    have h1 := htop idx
    have h2 := hbot idx
    have hcomb :
        -2 * (Complex.I * (Pconj *ᵥ w₂) idx + 2 * w₂ idx) = 0 := by
      have hid : -2 * (Complex.I * (Pconj *ᵥ w₂) idx + 2 * w₂ idx) =
          Complex.I * ((P *ᵥ w₁) idx + (-(Pconj *ᵥ w₂) idx + 2 * Complex.I * w₂ idx)) -
            (Complex.I * (P *ᵥ w₁) idx + (Complex.I * (Pconj *ᵥ w₂) idx + 2 * w₂ idx)) := by
        ring_nf
        norm_num [Complex.I_sq]
        ring
      rw [hid, h1, h2]
      ring
    exact mul_eq_zero.mp hcomb |>.resolve_left (by norm_num)
  let q : ℂ := ∑ idx : ιN, star (w₂ idx) * (Pconj *ᵥ w₂) idx
  let n₂ : ℂ := ∑ idx : ιN, star (w₂ idx) * w₂ idx
  have hq_real : star q = q := by
    simp only [q, Pconj, Matrix.mulVec, dotProduct, Matrix.map_apply, star_sum, star_mul',
      star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hh : star (P idx k) = P k idx := by
      simpa [Matrix.conjTranspose_apply] using congrFun₂ hHerm k idx
    calc w₂ k * (P k idx * star (w₂ idx))
        = star (w₂ idx) * (P k idx * w₂ k) := by ring
      _ = star (w₂ idx) * (star (P idx k) * w₂ k) := by rw [← hh]
  have hn₂_real : star n₂ = n₂ := by
    simp only [n₂, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
  have hform : Complex.I * q + 2 * n₂ = 0 := by
    have hsum :
        (∑ idx : ιN, star (w₂ idx) * (Complex.I * (Pconj *ᵥ w₂) idx + 2 * w₂ idx)) = 0 :=
      Finset.sum_eq_zero fun idx _ ↦ by rw [heq_w₂ idx, mul_zero]
    calc Complex.I * q + 2 * n₂
        = ∑ idx : ιN, star (w₂ idx) * (Complex.I * (Pconj *ᵥ w₂) idx + 2 * w₂ idx) := by
          simp only [q, n₂, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun idx _ ↦ by ring
      _ = 0 := hsum
  have hform_conj : -Complex.I * q + 2 * n₂ = 0 := by
    have h := congr_arg star hform
    have hstarI : star Complex.I = -Complex.I := by simp
    simp only [star_zero, star_add, star_mul', hstarI, star_ofNat, hq_real, hn₂_real] at h
    linear_combination h
  have hn₂_zero : n₂ = 0 := by
    linear_combination (1 / 4 : ℂ) * (hform + hform_conj)
  have hw₂ : w₂ = 0 := by
    have hre : (∑ idx : ιN, Complex.normSq (w₂ idx)) = 0 := by
      have h := congr_arg Complex.re hn₂_zero
      simpa [n₂, Complex.re_sum, RCLike.star_def, Complex.mul_conj, Complex.normSq_apply] using h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun idx _ ↦ Complex.normSq_nonneg _).mp hre
    ext idx
    exact Complex.normSq_eq_zero.mp (hall idx (Finset.mem_univ idx))
  have hw₁ : w₁ = 0 := by
    have hPw₁ : P *ᵥ w₁ = 0 := by
      ext idx
      have hb := hbot idx
      have hsub : Complex.I * (P *ᵥ w₁) idx = 0 := by
        simpa [hw₂] using hb
      exact (mul_eq_zero.mp hsub).resolve_left Complex.I_ne_zero
    calc w₁ = (1 : Matrix ιN ιN ℂ) *ᵥ w₁ := (Matrix.one_mulVec _).symm
      _ = (P⁻¹ * P) *ᵥ w₁ := by rw [Matrix.nonsing_inv_mul P hPdet]
      _ = P⁻¹ *ᵥ (P *ᵥ w₁) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hPw₁, Matrix.mulVec_zero]
  apply hv0
  rw [hv_decomp, hw₁, hw₂]
  ext (i | i) <;> simp

/-- **Concrete $1 \times 1$ counterexample for Section VI (`sec:implementation`)**: for
$P = 1$, $Y_0 = 1$, and $\mathbf{Y} = [-1 - 2j]$, $\mathbf{P} = \mathbf{Y}/Y_0 + \mathbf{I}_1 =
[-2j]$ is invertible, yet $\bar{\mathbf{P}} = j\bar{\mathbf{B}}/Y_0 + \mathbf{I}_2$ has
determinant $0$ and is not invertible. -/
theorem exists_isUnit_P_not_isUnit_losslessP :
    let Y : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(-1 : ℂ) - 2 * Complex.I]]
    IsUnit (normalizedSystemMatrix (1 : ℂ) Y) ∧
      ¬ IsUnit (normalizedSystemMatrix (1 : ℂ)
        (losslessAdmittance (losslessSusceptanceFull (1 : ℝ) Y))) := by
  intro Y
  set P := normalizedSystemMatrix (1 : ℂ) Y
  set Pbar := normalizedSystemMatrix (1 : ℂ)
    (losslessAdmittance (losslessSusceptanceFull (1 : ℝ) Y))
  refine ⟨?_, ?_⟩
  · have hPdet : P.det = -2 * Complex.I := by
      simp only [P, normalizedSystemMatrix_def, Y, Matrix.det_fin_one, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, Matrix.cons_val_zero,
        smul_eq_mul, div_one, one_mul]
      ring
    rw [Matrix.isUnit_iff_isUnit_det, hPdet]
    exact Ne.isUnit (by simp [Complex.I_ne_zero])
  · rw [Matrix.isUnit_iff_isUnit_det]
    have hPbardet : Pbar.det = 0 := by
      rw [← Matrix.det_reindex_self finSumFinEquiv Pbar, Matrix.det_fin_two]
      have h0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl (0 : Fin 1) := rfl
      have h1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr (0 : Fin 1) := rfl
      simp [Pbar, normalizedSystemMatrix_def, losslessAdmittance, losslessSusceptanceFull,
        susceptanceDiagBlock, Y, matRe, matIm, Matrix.reindex_apply, Matrix.submatrix_apply,
        h0, h1, fromBlocks]
      ring_nf
      norm_num [Complex.I_sq]
    rw [hPbardet]
    exact not_isUnit_zero

/-- **Partial-port Hermitian invertibility criterion for lossless MiLACs**: if
$Y_0 \in \mathbb{R} \setminus \{0\}$ and the block-partitioned complex system matrix
$\mathbf{P} = \mathbf{Y}/Y_0 + \mathbf{I}_{N+M}$ is Hermitian and invertible, then the
$2(N+M) \times 2(N+M)$ lossless system matrix $\bar{\mathbf{P}} = j\bar{\mathbf{B}}/Y_0 +
\mathbf{I}_{2(N+M)}$ constructed via `losslessSusceptancePartial` is automatically invertible. -/
theorem isUnit_losslessSystemMatrixPartial_of_isHermitian {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    (Y₁₁ : Matrix ιN ιN ℂ) (Y₁₂ : Matrix ιN ιM ℂ)
    (Y₂₁ : Matrix ιM ιN ℂ) (Y₂₂ : Matrix ιM ιM ℂ)
    (hHerm : Matrix.IsHermitian (normalizedSystemMatrix (Y₀ : ℂ) (fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂)))
    (hP : IsUnit (normalizedSystemMatrix (Y₀ : ℂ) (fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂))) :
    IsUnit (normalizedSystemMatrix (Y₀ : ℂ)
      (losslessAdmittance (losslessSusceptancePartial Y₀ Y₁₁ Y₁₂ Y₂₁ Y₂₂))) := by
  set Y := fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂
  set Bpartial := losslessSusceptancePartial Y₀ Y₁₁ Y₁₂ Y₂₁ Y₂₂
  set Ppartial := normalizedSystemMatrix (Y₀ : ℂ) (losslessAdmittance Bpartial)
  set Pfull := normalizedSystemMatrix (Y₀ : ℂ) (losslessAdmittance (losslessSusceptanceFull Y₀ Y))
  have hfull : IsUnit Pfull := isUnit_losslessSystemMatrix_of_isHermitian hY₀ Y hHerm hP
  have hY₀C : (Y₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY₀
  have hconj :
      losslessPermMatrix ιN ιM * Ppartial * (losslessPermMatrix ιN ιM)ᵀ = Pfull := by
    have hPpartial : Ppartial = (Complex.I / (Y₀ : ℂ)) • Bpartial.map Complex.ofReal + 1 := by
      simp only [Ppartial, normalizedSystemMatrix_def, losslessAdmittance, smul_smul,
        div_eq_mul_inv, mul_one, mul_comm]
    have hPfull :
        Pfull = (Complex.I / (Y₀ : ℂ)) • (losslessSusceptanceFull Y₀ Y).map Complex.ofReal + 1 := by
      simp only [Pfull, normalizedSystemMatrix_def, losslessAdmittance, smul_smul, div_eq_mul_inv,
        mul_one, mul_comm]
    rw [hPpartial, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      losslessPermMatrix_mul_transpose, Matrix.mul_smul, Matrix.smul_mul,
      losslessPermMatrix_mul_susceptance_mul_transpose, hPfull, losslessSusceptanceFull,
      susceptanceDiagBlock]
  have hfullDet : IsUnit Pfull.det := (Matrix.isUnit_iff_isUnit_det Pfull).mp hfull
  let perm := losslessPermMatrix ιN ιM
  let PpartialInv := permᵀ * Pfull⁻¹ * perm
  have hPeq : Ppartial = permᵀ * Pfull * perm := by
    calc Ppartial = 1 * Ppartial * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (permᵀ * perm) * Ppartial * (permᵀ * perm) := by
          rw [losslessPermMatrix_transpose_mul]
      _ = permᵀ * (perm * Ppartial * permᵀ) * perm := by simp only [Matrix.mul_assoc]
      _ = permᵀ * Pfull * perm := by rw [hconj]
  have hleft : PpartialInv * Ppartial = 1 := by
    calc PpartialInv * Ppartial
        = permᵀ * Pfull⁻¹ * perm * (permᵀ * Pfull * perm) := by rw [hPeq]
      _ = permᵀ * Pfull⁻¹ * (perm * permᵀ) * Pfull * perm := by simp only [Matrix.mul_assoc]
      _ = permᵀ * (Pfull⁻¹ * Pfull) * perm := by
          rw [losslessPermMatrix_mul_transpose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = permᵀ * perm := by rw [Matrix.nonsing_inv_mul Pfull hfullDet, Matrix.mul_one]
      _ = 1 := losslessPermMatrix_transpose_mul
  have hright : Ppartial * PpartialInv = 1 := by
    calc Ppartial * PpartialInv
        = (permᵀ * Pfull * perm) * (permᵀ * Pfull⁻¹ * perm) := by rw [hPeq]
      _ = permᵀ * Pfull * (perm * permᵀ) * Pfull⁻¹ * perm := by simp only [Matrix.mul_assoc]
      _ = permᵀ * (Pfull * Pfull⁻¹) * perm := by
          rw [losslessPermMatrix_mul_transpose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = permᵀ * perm := by rw [Matrix.mul_nonsing_inv Pfull hfullDet, Matrix.mul_one]
      _ = 1 := losslessPermMatrix_transpose_mul
  exact ⟨⟨Ppartial, PpartialInv, hright, hleft⟩, rfl⟩

/-- If $\mathbf{P} = \mathbf{Y}/Y_0 + \mathbf{I}$ is a Hermitian invertible normalized system matrix
($Y_0 \in \mathbb{R} \setminus \{0\}$), the lossless realization
`losslessMilac_partial_output` holds without needing a separate invertibility hypothesis on
$\bar{\mathbf{P}}$. -/
theorem losslessMilac_partial_output_of_isHermitian {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    (Y₁₁ : Matrix ιN ιN ℂ) (Y₁₂ : Matrix ιN ιM ℂ)
    (Y₂₁ : Matrix ιM ιN ℂ) (Y₂₂ : Matrix ιM ιM ℂ)
    (hHerm : Matrix.IsHermitian (normalizedSystemMatrix (Y₀ : ℂ) (fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂)))
    (hP : IsUnit (normalizedSystemMatrix (Y₀ : ℂ) (fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂)))
    (u : ιN → ℂ) :
    let Y := fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂
    let Bbar := losslessSusceptancePartial Y₀ Y₁₁ Y₁₂ Y₂₁ Y₂₂
    let ubar := Sum.elim u (Complex.I • u)
    let v₁ := (normalizedSystemMatrix (Y₀ : ℂ) Y)⁻¹.toBlocks₁₁ *ᵥ u
    let v₂ := (normalizedSystemMatrix (Y₀ : ℂ) Y)⁻¹.toBlocks₂₁ *ᵥ u
    milac1 (Y₀ : ℂ) ubar (componentsOfAdmittanceMatrix (losslessAdmittance Bbar)) =
      Sum.elim (-Complex.I • v₁) v₁ ∧
    milac2 (Y₀ : ℂ) ubar (componentsOfAdmittanceMatrix (losslessAdmittance Bbar)) =
      Sum.elim (-Complex.I • v₂) v₂ :=
  losslessMilac_partial_output hY₀ Y₁₁ Y₁₂ Y₂₁ Y₂₂ hP
    (isUnit_losslessSystemMatrixPartial_of_isHermitian hY₀ Y₁₁ Y₁₂ Y₂₁ Y₂₂ hHerm hP) u

/-- **Exact invertibility characterization of the lossless system matrix
(`README.md#formalization-notes` §1)**:
for real $Y_0 \neq 0$ and complex admittance $\mathbf{Y} \in \mathbb{C}^{N \times N}$, the
$2N \times 2N$ lossless system matrix $\bar{\mathbf{P}} = j\bar{\mathbf{B}}/Y_0 + \mathbf{I}_{2N}$
is invertible if and only if both $\mathbf{P} = \mathbf{Y}/Y_0 + \mathbf{I}_N$ and
$\mathbf{P} + 2j\mathbf{I}_N$ are invertible. -/
theorem isUnit_losslessSystemMatrix_iff {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) (Y : Matrix ιN ιN ℂ) :
    let P := normalizedSystemMatrix (Y₀ : ℂ) Y
    let Pbar := normalizedSystemMatrix (Y₀ : ℂ)
      (losslessAdmittance (losslessSusceptanceFull Y₀ Y))
    IsUnit Pbar ↔ IsUnit P ∧ IsUnit (P + (2 * Complex.I) • (1 : Matrix ιN ιN ℂ)) := by
  intro P Pbar
  let Pconj := P.map star
  let Q : Matrix ιN ιN ℂ := (Pconj - (2 * Complex.I) • (1 : Matrix ιN ιN ℂ))
  have hQ_conj : Q.map star = P + (2 * Complex.I) • (1 : Matrix ιN ιN ℂ) := by
    ext i k
    simp only [Q, Pconj, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, star_sub, star_mul', star_ofNat]
    by_cases h : i = k <;> simp [h]
  have hUnitQ : IsUnit Q ↔ IsUnit (P + (2 * Complex.I) • (1 : Matrix ιN ιN ℂ)) := by
    rw [← hQ_conj, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
    have hdet : (Q.map (starRingEnd ℂ)).det = (starRingEnd ℂ) Q.det :=
      (RingHom.map_det (starRingEnd ℂ) Q).symm
    change IsUnit Q.det ↔ IsUnit (Q.map (starRingEnd ℂ)).det
    rw [hdet]
    exact ⟨fun h ↦ h.map _, fun h ↦ by
      rw [isUnit_iff_ne_zero] at h ⊢
      exact fun h0 ↦ h (by simp [h0])⟩
  have hmul : ∀ v : ιN ⊕ ιN → ℂ,
      let w₁ : ιN → ℂ := fun i ↦ (v (Sum.inr i) + Complex.I * v (Sum.inl i)) / 2
      let w₂ : ιN → ℂ := fun i ↦ (v (Sum.inr i) - Complex.I * v (Sum.inl i)) / 2
      Pbar *ᵥ v =
        Sum.elim (P *ᵥ w₁) (Complex.I • (P *ᵥ w₁)) +
          Sum.elim (-(Q *ᵥ w₂)) (Complex.I • (Q *ᵥ w₂)) := by
    intro v w₁ w₂
    have hv : v = Sum.elim (-Complex.I • w₁) w₁ + Sum.elim (Complex.I • w₂) w₂ := by
      ext (i | i) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
        smul_eq_mul, w₁, w₂]
      · ring_nf; norm_num [Complex.I_sq]
      · ring
    rw [hv, Matrix.mulVec_add, losslessFullSystemMatrix_mulVec_negI hY₀ Y w₁,
      losslessFullSystemMatrix_mulVec_posI hY₀ Y w₂]
    congr 1
    ext (idx | idx)
    · simp only [Q, Pconj, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Sum.elim_inl,
        Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [P]
      ring
    · simp only [Q, Pconj, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Sum.elim_inr,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring_nf
      norm_num [Complex.I_sq]
      ring
  rw [← hUnitQ]
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hker : ∀ {n : Type u_2} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ),
      M.det ≠ 0 ↔ ∀ x : n → ℂ, M *ᵥ x = 0 → x = 0 := by
    intro n _ _ M
    constructor
    · intro hdet x hx
      by_contra hx0
      exact hdet ((Matrix.exists_mulVec_eq_zero_iff (M := M)).mp ⟨x, hx0, hx⟩)
    · intro hinj hdet0
      rcases (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hdet0 with ⟨x, hx0, hx⟩
      exact hx0 (hinj x hx)
  rw [hker Pbar, hker P, hker Q]
  constructor
  · intro hPbar
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hv0 := hPbar (Sum.elim (-Complex.I • x) x) (by
        rw [losslessFullSystemMatrix_mulVec_negI hY₀ Y x, hx, smul_zero]
        ext (i | i) <;> simp)
      ext i
      exact congr_fun hv0 (Sum.inr i)
    · have hv0 := hPbar (Sum.elim (Complex.I • x) x) (by
        have hpos := hmul (Sum.elim (Complex.I • x) x)
        have hw1 : (fun i ↦ ((Sum.elim (Complex.I • x) x) (Sum.inr i) +
            Complex.I * (Sum.elim (Complex.I • x) x) (Sum.inl i)) / 2) = 0 := by
          ext i
          simp only [Sum.elim_inr, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          ring_nf
          norm_num [Complex.I_sq]
        have hw2 : (fun i ↦ ((Sum.elim (Complex.I • x) x) (Sum.inr i) -
            Complex.I * (Sum.elim (Complex.I • x) x) (Sum.inl i)) / 2) = x := by
          ext i
          simp only [Sum.elim_inr, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
          ring_nf
          norm_num [Complex.I_sq]
          ring
        dsimp only at hpos
        rw [hw1, hw2, Matrix.mulVec_zero, smul_zero, hx, neg_zero, smul_zero] at hpos
        rw [hpos]
        ext (i | i) <;> simp)
      ext i
      exact congr_fun hv0 (Sum.inr i)
  · rintro ⟨hP0, hQ0⟩ v hv
    have hsum := hv.symm.trans (hmul v)
    set w₁ : ιN → ℂ := fun i ↦ (v (Sum.inr i) + Complex.I * v (Sum.inl i)) / 2
    set w₂ : ιN → ℂ := fun i ↦ (v (Sum.inr i) - Complex.I * v (Sum.inl i)) / 2
    have htop : ∀ i, (P *ᵥ w₁) i - (Q *ᵥ w₂) i = 0 := by
      intro i
      have hi := congr_fun hsum (Sum.inl i)
      simpa [sub_eq_add_neg] using hi.symm
    have hbot : ∀ i, Complex.I * (P *ᵥ w₁) i + Complex.I * (Q *ᵥ w₂) i = 0 := by
      intro i
      have hi := congr_fun hsum (Sum.inr i)
      simpa [smul_eq_mul] using hi.symm
    have hw₂ : Q *ᵥ w₂ = 0 := by
      ext i
      have h1 := htop i
      have h2 := hbot i
      have hcomb : -2 * (Q *ᵥ w₂) i = 0 := by
        have hid : -2 * (Q *ᵥ w₂) i =
            ((P *ᵥ w₁) i - (Q *ᵥ w₂) i) +
              Complex.I * (Complex.I * (P *ᵥ w₁) i + Complex.I * (Q *ᵥ w₂) i) := by
          ring_nf
          norm_num [Complex.I_sq]
          ring
        rw [hid, h1, h2]
        ring
      exact (mul_eq_zero.mp hcomb).resolve_left (by norm_num)
    have hw₁ : P *ᵥ w₁ = 0 := by
      ext i
      have h1 := htop i
      rw [hw₂, Pi.zero_apply, sub_zero] at h1
      exact h1
    have hw1_0 := hP0 w₁ hw₁
    have hw2_0 := hQ0 w₂ hw₂
    ext (i | i)
    · have h0 : Complex.I * v (Sum.inl i) = 0 := by
        have h1 := congr_fun hw1_0 i
        have h2 := congr_fun hw2_0 i
        have hd : Complex.I * v (Sum.inl i) = w₁ i - w₂ i := by
          simp only [w₁, w₂]; ring
        rw [hd, h1, h2]
        simp
      exact (mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
    · have h1 := congr_fun hw1_0 i
      have h2 := congr_fun hw2_0 i
      have hs : v (Sum.inr i) = w₁ i + w₂ i := by
        simp only [w₁, w₂]; ring
      rw [hs, h1, h2]
      simp

end LosslessConstructions

end Papers.arxiv_2504_06790
