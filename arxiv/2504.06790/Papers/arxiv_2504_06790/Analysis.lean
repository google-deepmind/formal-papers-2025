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

public import Papers.arxiv_2504_06790.BlockInversion
public import Papers.arxiv_2504_06790.Model

/-!
# Input-Output Analysis and Primitive Operations of a MiLAC

Formalizes Section III (`sec:analysis`) of Matteo Nerini and Bruno Clerckx, *Analog Computing
for Signal Processing and Communications -- Part I: Computing with Microwave Networks*
(`arXiv:2504.06790v3`):

* Reduction of the partial-port ($P = N + M$, $M > 0$) and full-port ($N = P$, $M = 0$) MiLAC
  port-and-boundary linear systems to $\mathbf{v} = \mathbf{P}^{-1}\tilde{\mathbf{u}}$ where
  $\mathbf{P} = \mathbf{Y}/Y_0 + \mathbf{I}_P$.
* Closed-form Schur-complement expressions for the output vectors $\mathbf{v}_1$ and
  $\mathbf{v}_2$ (`eq:v1-1`–`eq:v2-2`) and their equivalence when both $\mathbf{P}_{11}$ and
  $\mathbf{P}_{22}$ are invertible.
* Synthesis of the lumped-element tunable admittance components $\{Y_{i,k}\}_{i,k=1}^P$ directly
  from any target matrix $\mathbf{P}$ (`eq:Yik-component-P`, `eq:Yik-component-P-M0`).
* The three MiLAC primitive operations $\mathrm{MiLAC}_1$, $\mathrm{MiLAC}_2$, and
  $\mathrm{MiLAC}_3$ (`eq:primitive1`–`eq:primitive3`).

## Main declarations

* `Papers.arxiv_2504_06790.normalizedSystemMatrix`,
  `Papers.arxiv_2504_06790.admittanceOfNormalizedSystemMatrix`,
  `Papers.arxiv_2504_06790.componentsOfNormalizedSystemMatrix`: normalized matrix
  $\mathbf{P} = \mathbf{Y}/Y_0 + \mathbf{I}$, inverse $\mathbf{Y} = Y_0\mathbf{P} - Y_0\mathbf{I}$,
  and tunable admittance synthesis (`eq:P`, `eq:P-inv`, `eq:Yik-component-P`).
* `Papers.arxiv_2504_06790.milacSystemPartial`,
  `Papers.arxiv_2504_06790.milacSystemPartial_eq_inv_mulVec`,
  `Papers.arxiv_2504_06790.milacOutput1_of_isUnit₁₁`,
  `Papers.arxiv_2504_06790.milacOutput2_of_isUnit₁₁`,
  `Papers.arxiv_2504_06790.milacOutput1_of_isUnit₂₂`,
  `Papers.arxiv_2504_06790.milacOutput2_of_isUnit₂₂`: partial-port input-output characterization
  (`eq:system1`, `eq:system2`, `eq:v-tmp`, `eq:v`, `eq:v1-1`–`eq:v2-2`).
* `Papers.arxiv_2504_06790.milacSystemFull`,
  `Papers.arxiv_2504_06790.milacSystemFull_eq_inv_mulVec`: all-ports ($M = 0$) input-output
  characterization (`eq:system1-M0`, `eq:v-M0`).
* `Papers.arxiv_2504_06790.milac1`, `Papers.arxiv_2504_06790.milac2`,
  `Papers.arxiv_2504_06790.milac3`, `Papers.arxiv_2504_06790.milacFull`: the three MiLAC
  primitive operations (`eq:primitive1`–`eq:primitive3`).

## Source correspondence

* `main.tex`, Section `\label{sec:analysis}`:
  * `\label{sec:analysis1}`, `\label{eq:system1}`–`\label{eq:Yik-component-P}`:
    `normalizedSystemMatrix`, `admittanceOfNormalizedSystemMatrix`,
    `componentsOfNormalizedSystemMatrix`, `milacSystemPartial`,
    `milacSystemPartial_iff_compact`, `milacSystemPartial_eq_inv_mulVec`,
    `milacOutput1_of_isUnit₁₁`, `milacOutput2_of_isUnit₁₁`,
    `milacOutput1_of_isUnit₂₂`, `milacOutput2_of_isUnit₂₂`,
    `milacOutput1_eq_of_isUnit`, `milacOutput2_eq_of_isUnit`.
  * `\label{sec:analysis2}`, `\label{eq:system1-M0}`–`\label{eq:Yik-component-P-M0}`:
    `milacSystemFull`, `milacSystemFull_eq_inv_mulVec`.
  * Subsection Primitive Operations, `\label{eq:primitive1}`–`\label{eq:primitive3}`:
    `milac1`, `milac2`, `milac3`, `milac3_eq_sum_elim`,
    `milac1_componentsOfNormalizedSystemMatrix_of_isUnit₁₁`,
    `milac1_componentsOfNormalizedSystemMatrix_of_isUnit₂₂`,
    `milac2_componentsOfNormalizedSystemMatrix_of_isUnit₁₁`,
    `milac2_componentsOfNormalizedSystemMatrix_of_isUnit₂₂`, `milacFull`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_06790

open Matrix

section NormalizedSystem

variable {ι : Type*} [DecidableEq ι]

/-- Normalized system matrix $\mathbf{P} = \frac{\mathbf{Y}}{Y_0} + \mathbf{I}_P$ associated
with port admittance matrix $\mathbf{Y}$ and characteristic admittance $Y_0$. -/
noncomputable def normalizedSystemMatrix (Y₀ : ℂ) (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / Y₀) • Y + 1

/-- Definitional unfolding of `normalizedSystemMatrix`. -/
lemma normalizedSystemMatrix_def (Y₀ : ℂ) (Y : Matrix ι ι ℂ) :
    normalizedSystemMatrix Y₀ Y = (1 / Y₀) • Y + 1 := rfl

/-- Port admittance matrix $\mathbf{Y} = Y_0 \mathbf{P} - Y_0 \mathbf{I}_P$ realizing a target
normalized system matrix $\mathbf{P}$ when $Y_0 \neq 0$. -/
def admittanceOfNormalizedSystemMatrix (Y₀ : ℂ) (P : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Y₀ • P - Y₀ • 1

/-- Definitional unfolding of `admittanceOfNormalizedSystemMatrix`. -/
lemma admittanceOfNormalizedSystemMatrix_def (Y₀ : ℂ) (P : Matrix ι ι ℂ) :
    admittanceOfNormalizedSystemMatrix Y₀ P = Y₀ • P - Y₀ • 1 := rfl

/-- Recovering $\mathbf{P}$ from $\mathbf{Y} = Y_0\mathbf{P} - Y_0\mathbf{I}_P$ when
$Y_0 \neq 0$. -/
@[simp]
theorem normalizedSystemMatrix_admittanceOfNormalizedSystemMatrix
    {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0) (P : Matrix ι ι ℂ) :
    normalizedSystemMatrix Y₀ (admittanceOfNormalizedSystemMatrix Y₀ P) = P := by
  ext i k
  simp only [normalizedSystemMatrix, admittanceOfNormalizedSystemMatrix, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_div]
  field_simp [hY₀]
  ring

/-- Recovering $\mathbf{Y}$ from $\mathbf{P} = \mathbf{Y}/Y_0 + \mathbf{I}_P$ when $Y_0 \neq 0$. -/
@[simp]
theorem admittanceOfNormalizedSystemMatrix_normalizedSystemMatrix {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0)
    (Y : Matrix ι ι ℂ) :
    admittanceOfNormalizedSystemMatrix Y₀ (normalizedSystemMatrix Y₀ Y) = Y := by
  ext i k
  simp only [normalizedSystemMatrix, admittanceOfNormalizedSystemMatrix, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_div]
  field_simp [hY₀]
  ring

/-- Lumped-element tunable admittance components $\{Y_{i,k}\}$ directly synthesized from a target
normalized matrix $\mathbf{P}$ via $\mathbf{Y} = Y_0 \mathbf{P} - Y_0 \mathbf{I}_P$. -/
def componentsOfNormalizedSystemMatrix [Fintype ι] (Y₀ : ℂ) (P : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  componentsOfAdmittanceMatrix (admittanceOfNormalizedSystemMatrix Y₀ P)

/-- Definitional unfolding of `componentsOfNormalizedSystemMatrix`. -/
lemma componentsOfNormalizedSystemMatrix_def [Fintype ι] (Y₀ : ℂ) (P : Matrix ι ι ℂ) :
    componentsOfNormalizedSystemMatrix Y₀ P =
      componentsOfAdmittanceMatrix (admittanceOfNormalizedSystemMatrix Y₀ P) := rfl

/-- Off-diagonal tunable component in terms of $\mathbf{P}$ (`eq:Yik-component-P`):
$Y_{i,k} = -Y_0 [\mathbf{P}]_{i,k}$ for $i \neq k$. -/
lemma componentsOfNormalizedSystemMatrix_apply_ne [Fintype ι] (Y₀ : ℂ) (P : Matrix ι ι ℂ) {i k : ι}
    (hik : i ≠ k) :
    componentsOfNormalizedSystemMatrix Y₀ P i k = -Y₀ * P i k := by
  simp [componentsOfNormalizedSystemMatrix, admittanceOfNormalizedSystemMatrix, hik]

/-- Diagonal tunable component in terms of $\mathbf{P}$ (`eq:Yik-component-P`):
$Y_{k,k} = Y_0 \sum_{p} [\mathbf{P}]_{p,k} - Y_0$. -/
lemma componentsOfNormalizedSystemMatrix_apply_self [Fintype ι] (Y₀ : ℂ) (P : Matrix ι ι ℂ)
    (k : ι) :
    componentsOfNormalizedSystemMatrix Y₀ P k k = Y₀ * (∑ p : ι, P p k) - Y₀ := by
  simp only [componentsOfNormalizedSystemMatrix, componentsOfAdmittanceMatrix_apply_self,
    admittanceOfNormalizedSystemMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdiag : (∑ p : ι, (1 : Matrix ι ι ℂ) p k) = 1 := by simp [Matrix.one_apply]
  rw [hdiag, mul_one]

/-- Admittance matrix realized by `componentsOfNormalizedSystemMatrix Y₀ P` is
$Y_0 \mathbf{P} - Y_0 \mathbf{I}_P$. -/
@[simp]
theorem admittanceMatrixOfComponents_componentsOfNormalizedSystemMatrix [Fintype ι] (Y₀ : ℂ)
    (P : Matrix ι ι ℂ) :
    admittanceMatrixOfComponents (componentsOfNormalizedSystemMatrix Y₀ P) =
      admittanceOfNormalizedSystemMatrix Y₀ P :=
  admittanceMatrixOfComponents_componentsOfAdmittanceMatrix _

end NormalizedSystem

/-- Block partition identity (`eq:Pblocks`) for $\mathbf{P} = \mathbf{Y}/Y_0 + \mathbf{I}_P$. -/
theorem normalizedSystemMatrix_fromBlocks {ιN ιM : Type*} [DecidableEq ιN] [DecidableEq ιM]
    (Y₀ : ℂ) (Y₁₁ : Matrix ιN ιN ℂ) (Y₁₂ : Matrix ιN ιM ℂ)
    (Y₂₁ : Matrix ιM ιN ℂ) (Y₂₂ : Matrix ιM ιM ℂ) :
    normalizedSystemMatrix Y₀ (fromBlocks Y₁₁ Y₁₂ Y₂₁ Y₂₂) =
      fromBlocks ((1 / Y₀) • Y₁₁ + 1) ((1 / Y₀) • Y₁₂) ((1 / Y₀) • Y₂₁) ((1 / Y₀) • Y₂₂ + 1) := by
  rw [normalizedSystemMatrix, fromBlocks_smul, ← fromBlocks_one, fromBlocks_add]
  simp

section PartialPortAnalysis

variable {ιN ιM : Type*} [Fintype ιN] [Fintype ιM]

/-- Complete system of equations (`eq:system1`) governing a $P$-port MiLAC ($P = N + M$) with
inputs $\mathbf{u}$ on the first $N$ ports and matched loads on the last $M$ ports. -/
def milacSystemPartial (Y : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℂ) (Y₀ : ℂ) (u : ιN → ℂ)
    (v₁ i₁ : ιN → ℂ) (v₂ i₂ : ιM → ℂ) : Prop :=
  admittanceRelation Y (Sum.elim v₁ v₂) (Sum.elim i₁ i₂) ∧
    PartialPortBoundary Y₀ u v₁ i₁ v₂ i₂

/-- Compact vectorized form (`eq:system2`) of `milacSystemPartial` using the zero-padded input
vector $\tilde{\mathbf{u}} = [\mathbf{u}^T, \mathbf{0}^T]^T$. -/
theorem milacSystemPartial_iff_compact (Y : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℂ) (Y₀ : ℂ) (u : ιN → ℂ)
    (v₁ i₁ : ιN → ℂ) (v₂ i₂ : ιM → ℂ) :
    milacSystemPartial Y Y₀ u v₁ i₁ v₂ i₂ ↔
      Sum.elim i₁ i₂ = Y *ᵥ Sum.elim v₁ v₂ ∧
        Sum.elim i₁ i₂ = Y₀ • (Sum.elim u (0 : ιM → ℂ) - Sum.elim v₁ v₂) := by
  rw [milacSystemPartial, admittanceRelation_def, partialPortBoundary_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    ext (j | j) <;> simp [h1, h2]
  · intro h
    refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
    · have hj := congr_fun h (Sum.inl j)
      simpa using hj
    · have hj := congr_fun h (Sum.inr j)
      simpa using hj

section WithDecidable

variable [DecidableEq ιN] [DecidableEq ιM]

/-- Fundamental MiLAC voltage equation (`eq:v-tmp`): when $Y_0 \neq 0$, any solution to
`milacSystemPartial` satisfies $\mathbf{P}\mathbf{v} = \tilde{\mathbf{u}}$ where
$\mathbf{P} = \mathbf{Y}/Y_0 + \mathbf{I}_P$. -/
theorem normalizedSystemMatrix_mulVec_eq_zeroPad {Y : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℂ}
    {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0) {u : ιN → ℂ} {v₁ i₁ : ιN → ℂ} {v₂ i₂ : ιM → ℂ}
    (hsys : milacSystemPartial Y Y₀ u v₁ i₁ v₂ i₂) :
    normalizedSystemMatrix Y₀ Y *ᵥ Sum.elim v₁ v₂ = Sum.elim u (0 : ιM → ℂ) := by
  rw [milacSystemPartial_iff_compact] at hsys
  rcases hsys with ⟨hY, hB⟩
  have h1 : Y *ᵥ Sum.elim v₁ v₂ = Y₀ • (Sum.elim u (0 : ιM → ℂ) - Sum.elim v₁ v₂) :=
    hY.symm.trans hB
  ext idx
  have hidx := congr_fun h1 idx
  simp only [normalizedSystemMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, one_div] at hidx ⊢
  rw [hidx]
  field_simp [hY₀]
  ring

/-- Unique output characterization (`eq:v-tmp` and `eq:v`): when $Y_0 \neq 0$ and
$\mathbf{P} = \mathbf{Y}/Y_0 + \mathbf{I}_P$ is invertible, the port voltage vector is
$\mathbf{v} = \mathbf{P}^{-1}\tilde{\mathbf{u}}$, so $\mathbf{v}_1 = \mathbf{Q}_{11}\mathbf{u}$
and $\mathbf{v}_2 = \mathbf{Q}_{21}\mathbf{u}$. -/
theorem milacSystemPartial_eq_inv_mulVec {Y : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℂ} {Y₀ : ℂ}
    (hY₀ : Y₀ ≠ 0) (hP : IsUnit (normalizedSystemMatrix Y₀ Y)) {u : ιN → ℂ}
    {v₁ i₁ : ιN → ℂ} {v₂ i₂ : ιM → ℂ} (hsys : milacSystemPartial Y Y₀ u v₁ i₁ v₂ i₂) :
    Sum.elim v₁ v₂ = (normalizedSystemMatrix Y₀ Y)⁻¹ *ᵥ Sum.elim u (0 : ιM → ℂ) ∧
      v₁ = (normalizedSystemMatrix Y₀ Y)⁻¹.toBlocks₁₁ *ᵥ u ∧
      v₂ = (normalizedSystemMatrix Y₀ Y)⁻¹.toBlocks₂₁ *ᵥ u := by
  set P := normalizedSystemMatrix Y₀ Y
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPv : P *ᵥ Sum.elim v₁ v₂ = Sum.elim u (0 : ιM → ℂ) :=
    normalizedSystemMatrix_mulVec_eq_zeroPad hY₀ hsys
  have hv : Sum.elim v₁ v₂ = P⁻¹ *ᵥ Sum.elim u (0 : ιM → ℂ) := by
    calc Sum.elim v₁ v₂ = (1 : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℂ) *ᵥ Sum.elim v₁ v₂ :=
          (Matrix.one_mulVec _).symm
      _ = (P⁻¹ * P) *ᵥ Sum.elim v₁ v₂ := by rw [Matrix.nonsing_inv_mul P hPdet]
      _ = P⁻¹ *ᵥ (P *ᵥ Sum.elim v₁ v₂) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = P⁻¹ *ᵥ Sum.elim u (0 : ιM → ℂ) := by rw [hPv]
  have hblocks : P⁻¹ = fromBlocks P⁻¹.toBlocks₁₁ P⁻¹.toBlocks₁₂ P⁻¹.toBlocks₂₁ P⁻¹.toBlocks₂₂ :=
    (fromBlocks_toBlocks P⁻¹).symm
  have hsplit : P⁻¹ *ᵥ Sum.elim u (0 : ιM → ℂ) =
      Sum.elim (P⁻¹.toBlocks₁₁ *ᵥ u) (P⁻¹.toBlocks₂₁ *ᵥ u) := by
    rw [hblocks, fromBlocks_mulVec]
    simp
  refine ⟨hv, ?_, ?_⟩
  · ext j
    have hj := congr_fun (hv.trans hsplit) (Sum.inl j)
    simpa using hj
  · ext j
    have hj := congr_fun (hv.trans hsplit) (Sum.inr j)
    simpa using hj

/-- Closed-form MiLAC output $\mathbf{v}_1$ (`eq:v1-1`) when $\mathbf{P}$ and $\mathbf{P}_{11}$
are invertible. -/
theorem milacOutput1_of_isUnit₁₁ {P₁₁ : Matrix ιN ιN ℂ} (P₁₂ : Matrix ιN ιM ℂ)
    (P₂₁ : Matrix ιM ιN ℂ) (P₂₂ : Matrix ιM ιM ℂ)
    (hP : IsUnit (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)) (hP₁₁ : IsUnit P₁₁) (u : ιN → ℂ) :
    (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)⁻¹.toBlocks₁₁ *ᵥ u =
      (P₁₁⁻¹ - P₁₁⁻¹ * P₁₂ * (P₂₁ * P₁₁⁻¹ * P₁₂ - P₂₂)⁻¹ * P₂₁ * P₁₁⁻¹) *ᵥ u := by
  rw [inv_fromBlocks_toBlocks₁₁_of_isUnit₁₁ P₁₂ P₂₁ P₂₂ hP hP₁₁]

/-- Closed-form MiLAC output $\mathbf{v}_2$ (`eq:v2-1`) when $\mathbf{P}$ and $\mathbf{P}_{11}$
are invertible. -/
theorem milacOutput2_of_isUnit₁₁ {P₁₁ : Matrix ιN ιN ℂ} (P₁₂ : Matrix ιN ιM ℂ)
    (P₂₁ : Matrix ιM ιN ℂ) (P₂₂ : Matrix ιM ιM ℂ)
    (hP : IsUnit (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)) (hP₁₁ : IsUnit P₁₁) (u : ιN → ℂ) :
    (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)⁻¹.toBlocks₂₁ *ᵥ u =
      ((P₂₁ * P₁₁⁻¹ * P₁₂ - P₂₂)⁻¹ * P₂₁ * P₁₁⁻¹) *ᵥ u := by
  rw [inv_fromBlocks_toBlocks₂₁_of_isUnit₁₁ P₁₂ P₂₁ P₂₂ hP hP₁₁]

/-- Closed-form MiLAC output $\mathbf{v}_1$ (`eq:v1-2`) when $\mathbf{P}$ and $\mathbf{P}_{22}$
are invertible. -/
theorem milacOutput1_of_isUnit₂₂ {P₁₁ : Matrix ιN ιN ℂ} (P₁₂ : Matrix ιN ιM ℂ)
    (P₂₁ : Matrix ιM ιN ℂ) (P₂₂ : Matrix ιM ιM ℂ)
    (hP : IsUnit (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)) (hP₂₂ : IsUnit P₂₂) (u : ιN → ℂ) :
    (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)⁻¹.toBlocks₁₁ *ᵥ u =
      (-(P₁₂ * P₂₂⁻¹ * P₂₁ - P₁₁)⁻¹) *ᵥ u := by
  rw [inv_fromBlocks_toBlocks₁₁_of_isUnit₂₂ P₁₂ P₂₁ P₂₂ hP hP₂₂]

/-- Closed-form MiLAC output $\mathbf{v}_2$ (`eq:v2-2`) when $\mathbf{P}$ and $\mathbf{P}_{22}$
are invertible. -/
theorem milacOutput2_of_isUnit₂₂ {P₁₁ : Matrix ιN ιN ℂ} (P₁₂ : Matrix ιN ιM ℂ)
    (P₂₁ : Matrix ιM ιN ℂ) (P₂₂ : Matrix ιM ιM ℂ)
    (hP : IsUnit (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)) (hP₂₂ : IsUnit P₂₂) (u : ιN → ℂ) :
    (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)⁻¹.toBlocks₂₁ *ᵥ u =
      (P₂₂⁻¹ * P₂₁ * (P₁₂ * P₂₂⁻¹ * P₂₁ - P₁₁)⁻¹) *ᵥ u := by
  rw [inv_fromBlocks_toBlocks₂₁_of_isUnit₂₂ P₁₂ P₂₁ P₂₂ hP hP₂₂]

/-- Equivalence of the two formulas (`eq:v1-1` and `eq:v1-2`) for $\mathbf{v}_1$ when
$\mathbf{P}$, $\mathbf{P}_{11}$, and $\mathbf{P}_{22}$ are all invertible. -/
theorem milacOutput1_eq_of_isUnit {P₁₁ : Matrix ιN ιN ℂ} (P₁₂ : Matrix ιN ιM ℂ)
    (P₂₁ : Matrix ιM ιN ℂ) (P₂₂ : Matrix ιM ιM ℂ)
    (hP : IsUnit (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)) (hP₁₁ : IsUnit P₁₁) (hP₂₂ : IsUnit P₂₂)
    (u : ιN → ℂ) :
    (P₁₁⁻¹ - P₁₁⁻¹ * P₁₂ * (P₂₁ * P₁₁⁻¹ * P₁₂ - P₂₂)⁻¹ * P₂₁ * P₁₁⁻¹) *ᵥ u =
      (-(P₁₂ * P₂₂⁻¹ * P₂₁ - P₁₁)⁻¹) *ᵥ u := by
  rw [← milacOutput1_of_isUnit₁₁ P₁₂ P₂₁ P₂₂ hP hP₁₁ u,
    ← milacOutput1_of_isUnit₂₂ P₁₂ P₂₁ P₂₂ hP hP₂₂ u]

/-- Equivalence of the two formulas (`eq:v2-1` and `eq:v2-2`) for $\mathbf{v}_2$ when
$\mathbf{P}$, $\mathbf{P}_{11}$, and $\mathbf{P}_{22}$ are all invertible. -/
theorem milacOutput2_eq_of_isUnit {P₁₁ : Matrix ιN ιN ℂ} (P₁₂ : Matrix ιN ιM ℂ)
    (P₂₁ : Matrix ιM ιN ℂ) (P₂₂ : Matrix ιM ιM ℂ)
    (hP : IsUnit (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)) (hP₁₁ : IsUnit P₁₁) (hP₂₂ : IsUnit P₂₂)
    (u : ιN → ℂ) :
    ((P₂₁ * P₁₁⁻¹ * P₁₂ - P₂₂)⁻¹ * P₂₁ * P₁₁⁻¹) *ᵥ u =
      (P₂₂⁻¹ * P₂₁ * (P₁₂ * P₂₂⁻¹ * P₂₁ - P₁₁)⁻¹) *ᵥ u := by
  rw [← milacOutput2_of_isUnit₁₁ P₁₂ P₂₁ P₂₂ hP hP₁₁ u,
    ← milacOutput2_of_isUnit₂₂ P₁₂ P₂₁ P₂₂ hP hP₂₂ u]

end WithDecidable

end PartialPortAnalysis

section FullPortAnalysis

variable {ιN : Type*} [Fintype ιN] [DecidableEq ιN]

/-- System of equations (`eq:system1-M0`) governing an $N$-port MiLAC with inputs $\mathbf{u}$
applied on all ports ($N = P$, $M = 0$). -/
def milacSystemFull (Y : Matrix ιN ιN ℂ) (Y₀ : ℂ) (u v₁ i₁ : ιN → ℂ) : Prop :=
  admittanceRelation Y v₁ i₁ ∧ FullPortBoundary Y₀ u v₁ i₁

/-- Output characterization (`eq:v-M0`) for an all-ports MiLAC ($M = 0$): when $Y_0 \neq 0$ and
$\mathbf{P} = \mathbf{Y}/Y_0 + \mathbf{I}_N$ is invertible,
$\mathbf{v}_1 = \mathbf{P}^{-1}\mathbf{u}$. -/
theorem milacSystemFull_eq_inv_mulVec {Y : Matrix ιN ιN ℂ} {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0)
    (hP : IsUnit (normalizedSystemMatrix Y₀ Y)) {u v₁ i₁ : ιN → ℂ}
    (hsys : milacSystemFull Y Y₀ u v₁ i₁) :
    v₁ = (normalizedSystemMatrix Y₀ Y)⁻¹ *ᵥ u := by
  rcases hsys with ⟨hY, hB⟩
  rw [admittanceRelation_def] at hY
  rw [fullPortBoundary_iff] at hB
  set P := normalizedSystemMatrix Y₀ Y
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPv : P *ᵥ v₁ = u := by
    have h1 : Y *ᵥ v₁ = Y₀ • (u - v₁) := hY.symm.trans hB
    ext j
    have hj := congr_fun h1 j
    simp only [P, normalizedSystemMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, one_div] at hj ⊢
    rw [hj]
    field_simp [hY₀]
    ring
  calc v₁ = (1 : Matrix ιN ιN ℂ) *ᵥ v₁ := (Matrix.one_mulVec _).symm
    _ = (P⁻¹ * P) *ᵥ v₁ := by rw [Matrix.nonsing_inv_mul P hPdet]
    _ = P⁻¹ *ᵥ (P *ᵥ v₁) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = P⁻¹ *ᵥ u := by rw [hPv]

end FullPortAnalysis

section Primitives

variable {ιN ιM : Type*} [Fintype ιN] [Fintype ιM] [DecidableEq ιN] [DecidableEq ιM]

/-- Third MiLAC primitive operation (`eq:primitive3`):
$\mathbf{v} = \mathrm{MiLAC}_3(\mathbf{u}, \{Y_{i,k}\}_{i,k=1}^P) =
\mathbf{P}^{-1}\tilde{\mathbf{u}}$ returning the output voltage vector across all
$P = N + M$ ports. -/
noncomputable def milac3 (Y₀ : ℂ) (u : ιN → ℂ)
    (yComp : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℂ) : ιN ⊕ ιM → ℂ :=
  (normalizedSystemMatrix Y₀ (admittanceMatrixOfComponents yComp))⁻¹ *ᵥ Sum.elim u (0 : ιM → ℂ)

/-- Definitional unfolding of `milac3`. -/
lemma milac3_def (Y₀ : ℂ) (u : ιN → ℂ) (yComp : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℂ) :
    milac3 Y₀ u yComp =
      (normalizedSystemMatrix Y₀ (admittanceMatrixOfComponents yComp))⁻¹ *ᵥ
        Sum.elim u (0 : ιM → ℂ) := rfl

/-- First MiLAC primitive operation (`eq:primitive1`):
$\mathbf{v}_1 = \mathrm{MiLAC}_1(\mathbf{u}, \{Y_{i,k}\}_{i,k=1}^P)$ returning the output on
the first $N$ ports. -/
noncomputable def milac1 (Y₀ : ℂ) (u : ιN → ℂ) (yComp : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℂ) :
    ιN → ℂ :=
  fun j ↦ milac3 Y₀ u yComp (Sum.inl j)

/-- Definitional unfolding of `milac1`. -/
lemma milac1_def (Y₀ : ℂ) (u : ιN → ℂ) (yComp : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℂ) :
    milac1 Y₀ u yComp = fun j ↦ milac3 Y₀ u yComp (Sum.inl j) := rfl

/-- Second MiLAC primitive operation (`eq:primitive2`):
$\mathbf{v}_2 = \mathrm{MiLAC}_2(\mathbf{u}, \{Y_{i,k}\}_{i,k=1}^P)$ returning the output on
the last $M$ ports. -/
noncomputable def milac2 (Y₀ : ℂ) (u : ιN → ℂ) (yComp : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℂ) :
    ιM → ℂ :=
  fun j ↦ milac3 Y₀ u yComp (Sum.inr j)

/-- Definitional unfolding of `milac2`. -/
lemma milac2_def (Y₀ : ℂ) (u : ιN → ℂ) (yComp : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℂ) :
    milac2 Y₀ u yComp = fun j ↦ milac3 Y₀ u yComp (Sum.inr j) := rfl

/-- $\mathrm{MiLAC}_3$ is the concatenation of $\mathrm{MiLAC}_1$ and $\mathrm{MiLAC}_2$
(`eq:primitive3`). -/
theorem milac3_eq_sum_elim (Y₀ : ℂ) (u : ιN → ℂ) (yComp : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℂ) :
    milac3 Y₀ u yComp = Sum.elim (milac1 Y₀ u yComp) (milac2 Y₀ u yComp) := by
  ext (j | j) <;> rfl

/-- When the tunable components are synthesized from $\mathbf{P}$ via
`componentsOfNormalizedSystemMatrix` ($Y_0 \neq 0$), $\mathrm{MiLAC}_3$ evaluates
$\mathbf{P}^{-1}\tilde{\mathbf{u}}$. -/
theorem milac3_componentsOfNormalizedSystemMatrix {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0) (u : ιN → ℂ)
    (P : Matrix (ιN ⊕ ιM) (ιN ⊕ ιM) ℂ) :
    milac3 Y₀ u (componentsOfNormalizedSystemMatrix Y₀ P) = P⁻¹ *ᵥ Sum.elim u (0 : ιM → ℂ) := by
  simp [milac3, hY₀]

/-- Evaluation of $\mathrm{MiLAC}_1$ in the first block-inverse form (`eq:v1-1`). -/
theorem milac1_componentsOfNormalizedSystemMatrix_of_isUnit₁₁ {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0)
    (u : ιN → ℂ) {P₁₁ : Matrix ιN ιN ℂ} (P₁₂ : Matrix ιN ιM ℂ) (P₂₁ : Matrix ιM ιN ℂ)
    (P₂₂ : Matrix ιM ιM ℂ) (hP : IsUnit (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)) (hP₁₁ : IsUnit P₁₁) :
    milac1 Y₀ u (componentsOfNormalizedSystemMatrix Y₀ (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)) =
      (P₁₁⁻¹ - P₁₁⁻¹ * P₁₂ * (P₂₁ * P₁₁⁻¹ * P₁₂ - P₂₂)⁻¹ * P₂₁ * P₁₁⁻¹) *ᵥ u := by
  set P := fromBlocks P₁₁ P₁₂ P₂₁ P₂₂
  have h3 := milac3_componentsOfNormalizedSystemMatrix hY₀ u P
  have hblocks : P⁻¹ = fromBlocks P⁻¹.toBlocks₁₁ P⁻¹.toBlocks₁₂ P⁻¹.toBlocks₂₁ P⁻¹.toBlocks₂₂ :=
    (fromBlocks_toBlocks P⁻¹).symm
  ext j
  have hj := congr_fun h3 (Sum.inl j)
  rw [hblocks, fromBlocks_mulVec] at hj
  simp only [milac1, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero,
    add_zero] at hj ⊢
  rw [hj, inv_fromBlocks_toBlocks₁₁_of_isUnit₁₁ P₁₂ P₂₁ P₂₂ hP hP₁₁]

/-- Evaluation of $\mathrm{MiLAC}_1$ in the second block-inverse form (`eq:v1-2`). -/
theorem milac1_componentsOfNormalizedSystemMatrix_of_isUnit₂₂ {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0)
    (u : ιN → ℂ) {P₁₁ : Matrix ιN ιN ℂ} (P₁₂ : Matrix ιN ιM ℂ) (P₂₁ : Matrix ιM ιN ℂ)
    (P₂₂ : Matrix ιM ιM ℂ) (hP : IsUnit (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)) (hP₂₂ : IsUnit P₂₂) :
    milac1 Y₀ u (componentsOfNormalizedSystemMatrix Y₀ (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)) =
      (-(P₁₂ * P₂₂⁻¹ * P₂₁ - P₁₁)⁻¹) *ᵥ u := by
  set P := fromBlocks P₁₁ P₁₂ P₂₁ P₂₂
  have h3 := milac3_componentsOfNormalizedSystemMatrix hY₀ u P
  have hblocks : P⁻¹ = fromBlocks P⁻¹.toBlocks₁₁ P⁻¹.toBlocks₁₂ P⁻¹.toBlocks₂₁ P⁻¹.toBlocks₂₂ :=
    (fromBlocks_toBlocks P⁻¹).symm
  ext j
  have hj := congr_fun h3 (Sum.inl j)
  rw [hblocks, fromBlocks_mulVec] at hj
  simp only [milac1, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero,
    add_zero] at hj ⊢
  rw [hj, inv_fromBlocks_toBlocks₁₁_of_isUnit₂₂ P₁₂ P₂₁ P₂₂ hP hP₂₂]

/-- Evaluation of $\mathrm{MiLAC}_2$ in the first block-inverse form (`eq:v2-1`). -/
theorem milac2_componentsOfNormalizedSystemMatrix_of_isUnit₁₁ {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0)
    (u : ιN → ℂ) {P₁₁ : Matrix ιN ιN ℂ} (P₁₂ : Matrix ιN ιM ℂ) (P₂₁ : Matrix ιM ιN ℂ)
    (P₂₂ : Matrix ιM ιM ℂ) (hP : IsUnit (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)) (hP₁₁ : IsUnit P₁₁) :
    milac2 Y₀ u (componentsOfNormalizedSystemMatrix Y₀ (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)) =
      ((P₂₁ * P₁₁⁻¹ * P₁₂ - P₂₂)⁻¹ * P₂₁ * P₁₁⁻¹) *ᵥ u := by
  set P := fromBlocks P₁₁ P₁₂ P₂₁ P₂₂
  have h3 := milac3_componentsOfNormalizedSystemMatrix hY₀ u P
  have hblocks : P⁻¹ = fromBlocks P⁻¹.toBlocks₁₁ P⁻¹.toBlocks₁₂ P⁻¹.toBlocks₂₁ P⁻¹.toBlocks₂₂ :=
    (fromBlocks_toBlocks P⁻¹).symm
  ext j
  have hj := congr_fun h3 (Sum.inr j)
  rw [hblocks, fromBlocks_mulVec] at hj
  simp only [milac2, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero,
    add_zero] at hj ⊢
  rw [hj, inv_fromBlocks_toBlocks₂₁_of_isUnit₁₁ P₁₂ P₂₁ P₂₂ hP hP₁₁]

/-- Evaluation of $\mathrm{MiLAC}_2$ in the second block-inverse form (`eq:v2-2`). -/
theorem milac2_componentsOfNormalizedSystemMatrix_of_isUnit₂₂ {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0)
    (u : ιN → ℂ) {P₁₁ : Matrix ιN ιN ℂ} (P₁₂ : Matrix ιN ιM ℂ) (P₂₁ : Matrix ιM ιN ℂ)
    (P₂₂ : Matrix ιM ιM ℂ) (hP : IsUnit (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)) (hP₂₂ : IsUnit P₂₂) :
    milac2 Y₀ u (componentsOfNormalizedSystemMatrix Y₀ (fromBlocks P₁₁ P₁₂ P₂₁ P₂₂)) =
      (P₂₂⁻¹ * P₂₁ * (P₁₂ * P₂₂⁻¹ * P₂₁ - P₁₁)⁻¹) *ᵥ u := by
  set P := fromBlocks P₁₁ P₁₂ P₂₁ P₂₂
  have h3 := milac3_componentsOfNormalizedSystemMatrix hY₀ u P
  have hblocks : P⁻¹ = fromBlocks P⁻¹.toBlocks₁₁ P⁻¹.toBlocks₁₂ P⁻¹.toBlocks₂₁ P⁻¹.toBlocks₂₂ :=
    (fromBlocks_toBlocks P⁻¹).symm
  ext j
  have hj := congr_fun h3 (Sum.inr j)
  rw [hblocks, fromBlocks_mulVec] at hj
  simp only [milac2, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero,
    add_zero] at hj ⊢
  rw [hj, inv_fromBlocks_toBlocks₂₁_of_isUnit₂₂ P₁₂ P₂₁ P₂₂ hP hP₂₂]

/-- All-ports ($M = 0$) MiLAC primitive operation (`eq:primitive3` when $N = P$):
$\mathbf{v}_1 = \mathbf{P}^{-1}\mathbf{u}$. -/
noncomputable def milacFull (Y₀ : ℂ) (u : ιN → ℂ) (yComp : Matrix ιN ιN ℂ) : ιN → ℂ :=
  (normalizedSystemMatrix Y₀ (admittanceMatrixOfComponents yComp))⁻¹ *ᵥ u

/-- Definitional unfolding of `milacFull`. -/
lemma milacFull_def (Y₀ : ℂ) (u : ιN → ℂ) (yComp : Matrix ιN ιN ℂ) :
    milacFull Y₀ u yComp =
      (normalizedSystemMatrix Y₀ (admittanceMatrixOfComponents yComp))⁻¹ *ᵥ u := rfl

/-- Evaluation of `milacFull` on `componentsOfNormalizedSystemMatrix Y₀ P` ($Y_0 \neq 0$). -/
theorem milacFull_componentsOfNormalizedSystemMatrix {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0) (u : ιN → ℂ)
    (P : Matrix ιN ιN ℂ) :
    milacFull Y₀ u (componentsOfNormalizedSystemMatrix Y₀ P) = P⁻¹ *ᵥ u := by
  simp [milacFull, hY₀]

end Primitives

end Papers.arxiv_2504_06790
