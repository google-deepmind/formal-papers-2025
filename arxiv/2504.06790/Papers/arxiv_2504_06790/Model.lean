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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Microwave Linear Analog Computer (MiLAC) Network Model

Formalizes the multiport microwave network model of a Microwave Linear Analog Computer (MiLAC)
from Section II (`sec:model`) of Matteo Nerini and Bruno Clerckx, *Analog Computing for Signal
Processing and Communications -- Part I: Computing with Microwave Networks* (`arXiv:2504.06790v3`):

* Impedance and admittance port relations $\mathbf{v} = \mathbf{Z}\mathbf{i}$ and
  $\mathbf{i} = \mathbf{Y}\mathbf{v}$ and their equivalence when $\mathbf{Z}$ and $\mathbf{Y}$
  are mutual matrix inverses.
* Partial-port input boundary condition $\mathbf{i}_1 = Y_0(\mathbf{u} - \mathbf{v}_1)$ on the
  first $N$ ports and matched-load boundary condition $\mathbf{i}_2 = -Y_0 \mathbf{v}_2$ on the
  remaining $M$ ports ($P = N + M$), together with the full-port boundary condition ($M = 0$).
* Exact two-sided bijection between $P^2$ lumped-element tunable admittance components
  $\{Y_{i,k}\}_{i,k=1}^P$ and the $P \times P$ admittance matrix $\mathbf{Y}$.

## Main declarations

* `Papers.arxiv_2504_06790.admittanceRelation`, `Papers.arxiv_2504_06790.impedanceRelation`,
  `Papers.arxiv_2504_06790.impedanceRelation_iff_admittanceRelation`: port voltage-current
  relations (`eq:Z`, `eq:Y`).
* `Papers.arxiv_2504_06790.PartialPortBoundary`,
  `Papers.arxiv_2504_06790.FullPortBoundary`: input source and matched-load termination laws
  (`eq:input`, `eq:output`).
* `Papers.arxiv_2504_06790.admittanceMatrixOfComponents`,
  `Papers.arxiv_2504_06790.componentsOfAdmittanceMatrix`,
  `Papers.arxiv_2504_06790.admittanceMatrixOfComponents_componentsOfAdmittanceMatrix`,
  `Papers.arxiv_2504_06790.componentsOfAdmittanceMatrix_admittanceMatrixOfComponents`,
  `Papers.arxiv_2504_06790.componentsAdmittanceEquiv`: lumped-element admittance synthesis and
  mutual inverse equivalence (`eq:Yik-entry`, `eq:Yik-component-Y`).

## Source correspondence

* `main.tex`, Section `\label{sec:model}`:
  * `\label{eq:Z}`, `\label{eq:Y}`: `impedanceRelation`, `admittanceRelation`,
    `impedanceRelation_iff_admittanceRelation`.
  * `\label{eq:input}`, `\label{eq:output}`: `PartialPortBoundary`, `partialPortBoundary_iff`.
  * `\label{sec:tunable}`,
    `\label{eq:Yik-component-Y}`: `admittanceMatrixOfComponents`,
    `componentsOfAdmittanceMatrix`, `admittanceMatrixOfComponents_apply_ne`,
    `admittanceMatrixOfComponents_apply_self`, `componentsOfAdmittanceMatrix_apply_ne`,
    `componentsOfAdmittanceMatrix_apply_self`, `componentsAdmittanceEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_06790

open Matrix

section PortRelations

variable {ι : Type*} [Fintype ι]

/-- Impedance matrix port relation $\mathbf{v} = \mathbf{Z}\mathbf{i}$ relating the port
voltage vector $\mathbf{v}$ and port current vector $\mathbf{i}$. -/
def impedanceRelation (Z : Matrix ι ι ℂ) (v i : ι → ℂ) : Prop :=
  v = Z *ᵥ i

/-- Definitional unfolding of `impedanceRelation`. -/
lemma impedanceRelation_def (Z : Matrix ι ι ℂ) (v i : ι → ℂ) :
    impedanceRelation Z v i ↔ v = Z *ᵥ i := Iff.rfl

/-- Admittance matrix port relation $\mathbf{i} = \mathbf{Y}\mathbf{v}$ relating the port
current vector $\mathbf{i}$ and port voltage vector $\mathbf{v}$. -/
def admittanceRelation (Y : Matrix ι ι ℂ) (v i : ι → ℂ) : Prop :=
  i = Y *ᵥ v

/-- Definitional unfolding of `admittanceRelation`. -/
lemma admittanceRelation_def (Y : Matrix ι ι ℂ) (v i : ι → ℂ) :
    admittanceRelation Y v i ↔ i = Y *ᵥ v := Iff.rfl

/-- Equivalence of the impedance representation $\mathbf{v} = \mathbf{Z}\mathbf{i}$ and the
admittance representation $\mathbf{i} = \mathbf{Y}\mathbf{v}$ when $\mathbf{Z}$ is invertible
and $\mathbf{Y} = \mathbf{Z}^{-1}$. -/
theorem impedanceRelation_iff_admittanceRelation [DecidableEq ι] {Z : Matrix ι ι ℂ}
    (hZ : IsUnit Z) (v i : ι → ℂ) :
    impedanceRelation Z v i ↔ admittanceRelation Z⁻¹ v i := by
  have hZdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  constructor
  · rintro rfl
    rw [admittanceRelation_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Z hZdet,
      Matrix.one_mulVec]
  · rintro rfl
    rw [impedanceRelation_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Z hZdet,
      Matrix.one_mulVec]

end PortRelations

section BoundaryConditions

variable {ιN ιM : Type*}

/-- Boundary conditions at the $P = N + M$ ports of a MiLAC with inputs $\mathbf{u}$ applied on
the first $N$ ports through series admittance $Y_0$
($\mathbf{i}_1 = Y_0(\mathbf{u} - \mathbf{v}_1)$) and matched loads $Y_0$ terminating the remaining
$M$ ports ($\mathbf{i}_2 = -Y_0 \mathbf{v}_2$). -/
def PartialPortBoundary (Y₀ : ℂ) (u : ιN → ℂ) (v₁ i₁ : ιN → ℂ) (v₂ i₂ : ιM → ℂ) : Prop :=
  i₁ = Y₀ • (u - v₁) ∧ i₂ = (-Y₀) • v₂

/-- Definitional characterization of `PartialPortBoundary`. -/
@[simp, grind =]
lemma partialPortBoundary_iff (Y₀ : ℂ) (u : ιN → ℂ) (v₁ i₁ : ιN → ℂ) (v₂ i₂ : ιM → ℂ) :
    PartialPortBoundary Y₀ u v₁ i₁ v₂ i₂ ↔ i₁ = Y₀ • (u - v₁) ∧ i₂ = (-Y₀) • v₂ := Iff.rfl

/-- Boundary condition at the $N$ ports of a MiLAC when inputs $\mathbf{u}$ are applied to all
ports ($M = 0$): $\mathbf{i}_1 = Y_0(\mathbf{u} - \mathbf{v}_1)$. -/
def FullPortBoundary (Y₀ : ℂ) (u : ιN → ℂ) (v₁ i₁ : ιN → ℂ) : Prop :=
  i₁ = Y₀ • (u - v₁)

/-- Definitional characterization of `FullPortBoundary`. -/
@[simp, grind =]
lemma fullPortBoundary_iff (Y₀ : ℂ) (u : ιN → ℂ) (v₁ i₁ : ιN → ℂ) :
    FullPortBoundary Y₀ u v₁ i₁ ↔ i₁ = Y₀ • (u - v₁) := Iff.rfl

end BoundaryConditions

section TunableAdmittance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Admittance matrix $\mathbf{Y}$ realized by lumped-element tunable admittance components
$\{Y_{i,k}\}$, where $[\mathbf{Y}]_{i,k} = -Y_{i,k}$ for $i \neq k$ and
$[\mathbf{Y}]_{k,k} = \sum_{p} Y_{p,k}$ for $i = k$. -/
def admittanceMatrixOfComponents (yComp : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i k ↦ if i = k then ∑ p : ι, yComp p k else -yComp i k

/-- Definitional unfolding of `admittanceMatrixOfComponents`. -/
lemma admittanceMatrixOfComponents_def (yComp : Matrix ι ι ℂ) :
    admittanceMatrixOfComponents yComp =
      Matrix.of fun i k ↦ if i = k then ∑ p : ι, yComp p k else -yComp i k := rfl

/-- Entry `(i, k)` of `admittanceMatrixOfComponents yComp`. -/
@[simp, grind =]
lemma admittanceMatrixOfComponents_apply (yComp : Matrix ι ι ℂ) (i k : ι) :
    admittanceMatrixOfComponents yComp i k =
      if i = k then ∑ p : ι, yComp p k else -yComp i k := rfl

/-- Off-diagonal entry of `admittanceMatrixOfComponents yComp`: $[\mathbf{Y}]_{i,k} = -Y_{i,k}$
for $i \neq k$. -/
lemma admittanceMatrixOfComponents_apply_ne (yComp : Matrix ι ι ℂ) {i k : ι} (hik : i ≠ k) :
    admittanceMatrixOfComponents yComp i k = -yComp i k := by
  simp [hik]

/-- Diagonal entry of `admittanceMatrixOfComponents yComp`:
$[\mathbf{Y}]_{k,k} = \sum_{p} Y_{p,k}$. -/
lemma admittanceMatrixOfComponents_apply_self (yComp : Matrix ι ι ℂ) (k : ι) :
    admittanceMatrixOfComponents yComp k k = ∑ p : ι, yComp p k := by
  simp

/-- Lumped-element tunable admittance components $\{Y_{i,k}\}$ synthesizing a target admittance
matrix $\mathbf{Y}$, where $Y_{i,k} = -[\mathbf{Y}]_{i,k}$ for $i \neq k$ and
$Y_{k,k} = \sum_{p} [\mathbf{Y}]_{p,k}$ for $i = k$. -/
def componentsOfAdmittanceMatrix (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i k ↦ if i = k then ∑ p : ι, Y p k else -Y i k

/-- Definitional unfolding of `componentsOfAdmittanceMatrix`. -/
lemma componentsOfAdmittanceMatrix_def (Y : Matrix ι ι ℂ) :
    componentsOfAdmittanceMatrix Y =
      Matrix.of fun i k ↦ if i = k then ∑ p : ι, Y p k else -Y i k := rfl

/-- Entry `(i, k)` of `componentsOfAdmittanceMatrix Y`. -/
@[simp, grind =]
lemma componentsOfAdmittanceMatrix_apply (Y : Matrix ι ι ℂ) (i k : ι) :
    componentsOfAdmittanceMatrix Y i k =
      if i = k then ∑ p : ι, Y p k else -Y i k := rfl

/-- Off-diagonal tunable component: $Y_{i,k} = -[\mathbf{Y}]_{i,k}$ for $i \neq k$. -/
lemma componentsOfAdmittanceMatrix_apply_ne (Y : Matrix ι ι ℂ) {i k : ι} (hik : i ≠ k) :
    componentsOfAdmittanceMatrix Y i k = -Y i k := by
  simp [hik]

/-- Diagonal (shunt-to-ground) tunable component:
$Y_{k,k} = \sum_{p} [\mathbf{Y}]_{p,k}$. -/
lemma componentsOfAdmittanceMatrix_apply_self (Y : Matrix ι ι ℂ) (k : ι) :
    componentsOfAdmittanceMatrix Y k k = ∑ p : ι, Y p k := by
  simp

/-- Synthesizing components from $\mathbf{Y}$ via `componentsOfAdmittanceMatrix` and recomputing
the port admittance matrix recovers $\mathbf{Y}$ identically:
`admittanceMatrixOfComponents (componentsOfAdmittanceMatrix Y) = Y`. -/
@[simp]
theorem admittanceMatrixOfComponents_componentsOfAdmittanceMatrix (Y : Matrix ι ι ℂ) :
    admittanceMatrixOfComponents (componentsOfAdmittanceMatrix Y) = Y := by
  ext i k
  by_cases hik : i = k
  · subst hik
    simp only [admittanceMatrixOfComponents_apply_self, componentsOfAdmittanceMatrix_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest :
        ∑ x ∈ Finset.univ.erase i, (if x = i then ∑ p : ι, Y p i else -Y x i) =
          -∑ x ∈ Finset.univ.erase i, Y x i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
      simp [hxi]
    simp only [↓reduceIte, hrest]
    rw [← Finset.add_sum_erase Finset.univ (fun p ↦ Y p i) (Finset.mem_univ i)]
    ring
  · simp [hik]

/-- Extracting components from `admittanceMatrixOfComponents yComp` recovers `yComp` identically:
`componentsOfAdmittanceMatrix (admittanceMatrixOfComponents yComp) = yComp`. -/
@[simp]
theorem componentsOfAdmittanceMatrix_admittanceMatrixOfComponents (yComp : Matrix ι ι ℂ) :
    componentsOfAdmittanceMatrix (admittanceMatrixOfComponents yComp) = yComp := by
  ext i k
  by_cases hik : i = k
  · subst hik
    simp only [componentsOfAdmittanceMatrix_apply_self, admittanceMatrixOfComponents_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest :
        ∑ x ∈ Finset.univ.erase i, (if x = i then ∑ p : ι, yComp p i else -yComp x i) =
          -∑ x ∈ Finset.univ.erase i, yComp x i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
      simp [hxi]
    simp only [↓reduceIte, hrest]
    rw [← Finset.add_sum_erase Finset.univ (fun p ↦ yComp p i) (Finset.mem_univ i)]
    ring
  · simp [hik]

/-- Explicit bijection `Matrix ι ι ℂ ≃ Matrix ι ι ℂ` between lumped-element tunable admittance
components $\{Y_{i,k}\}$ and port admittance matrices $\mathbf{Y}$, proving that any complex
admittance matrix $\mathbf{Y} \in \mathbb{C}^{P \times P}$ is uniquely realizable. -/
def componentsAdmittanceEquiv : Matrix ι ι ℂ ≃ Matrix ι ι ℂ where
  toFun := admittanceMatrixOfComponents
  invFun := componentsOfAdmittanceMatrix
  left_inv := componentsOfAdmittanceMatrix_admittanceMatrixOfComponents
  right_inv := admittanceMatrixOfComponents_componentsOfAdmittanceMatrix

/-- Forward evaluation of `componentsAdmittanceEquiv`. -/
@[simp]
lemma componentsAdmittanceEquiv_apply (yComp : Matrix ι ι ℂ) :
    componentsAdmittanceEquiv yComp = admittanceMatrixOfComponents yComp := rfl

/-- Inverse evaluation of `componentsAdmittanceEquiv`. -/
@[simp]
lemma componentsAdmittanceEquiv_symm_apply (Y : Matrix ι ι ℂ) :
    componentsAdmittanceEquiv.symm Y = componentsOfAdmittanceMatrix Y := rfl

end TunableAdmittance

end Papers.arxiv_2504_06790
