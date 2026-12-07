module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Tangent Space
   Parametrization for Stochastic Differential Equations on SO(n)", arXiv:2504.12650 (v1),
   https://arxiv.org/abs/2504.12650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Geometry of $\mathrm{SO}(n)$, Tangent/Normal Decomposition, and Stratonovich–Itô Drift

This module formalizes Section II and the geometric/SDE coefficient identities of Section V of
Xi Wang and Victor Solo, *Tangent Space Parametrization for Stochastic Differential Equations on
SO(n)* (`arXiv:2504.12650v1`):

1. **Lie algebra $\mathfrak{so}(n)$, tangent space $T_R \mathrm{SO}(n)$, and normal space
   $N_R \mathrm{SO}(n)$**:
   Submodules of real skew-symmetric matrices (`skewSymmSubmodule`), symmetric matrices
   (`symmSubmodule`), tangent vectors `tangentSpaceSO R = {R * Z | Zᵀ = -Z}`, and normal vectors
   `normalSpaceSO R = {R * C | Cᵀ = C}` for $R \in \mathrm{SO}(n)$.
2. **Frobenius orthogonal decomposition and tangent projection**:
   Under the Frobenius inner product `⟪X, Y⟫_ℝ = (Xᵀ * Y).trace`, $T_R \mathrm{SO}(n)$ and
   $N_R \mathrm{SO}(n)$ are mutually orthogonal complements, with orthogonal tangent projection
   `tangentProjSO R A = (1 / 2 : ℝ) • (A - R * Aᵀ * R)` and normal projection
   `normalProjSO R A = (1 / 2 : ℝ) • (A + R * Aᵀ * R)`, satisfying the left-pullback formula
   `R₀ᵀ * tangentProjSO R₀ (R₀ * M) = (1 / 2 : ℝ) • (M - Mᵀ)`.
3. **Canonical skew-symmetric basis and Casimir identity**:
   The basis elements $D_{rs} = E_{rs} - E_{sr}$ ($r < s$), trace orthonormality
   $\mathrm{tr}(D_{rs}^T D_{kl}) = 2 \delta_{rk}\delta_{sl}$, and the Casimir sum
   $\sum_{r < s} D_{rs}^2 = -(n - 1) I_n$.
4. **Stratonovich-to-Itô drift conversion and Section V examples**:
   The conversion $B_{o,I}(R) = B_{o,S}(R) + \frac{1}{2}\sum_j K_j(R) + \frac{1}{2}\sum_j B_j(R)^2$
   with $K_j(R) = \mathrm{D}B_j(R)(R B_j(R)) \in \mathfrak{so}(n)$, tangent-projected drift
   $B_e(R) = B_{o,I}(R) - \frac{1}{2}\sum_j B_j(R)^2 \in \mathfrak{so}(n)$, and exact coefficient
   formulas for Brownian motion on $\mathrm{SO}(n)$ and state-dependent Riemannian SGD on
   $\mathrm{SO}(n)$.

## Main declarations

- `Papers.arxiv_2504_12650.skewSymmSubmodule`, `Papers.arxiv_2504_12650.symmSubmodule`,
  `Papers.arxiv_2504_12650.tangentSpaceSO`, `Papers.arxiv_2504_12650.normalSpaceSO`:
  tangent and normal spaces of $\mathrm{SO}(n)$.
- `Papers.arxiv_2504_12650.tangentProjSO`, `Papers.arxiv_2504_12650.normalProjSO`,
  `Papers.arxiv_2504_12650.tangentProjSO_add_normalProjSO`,
  `Papers.arxiv_2504_12650.frobenius_inner_tangent_normal_eq_zero`,
  `Papers.arxiv_2504_12650.transpose_mul_tangentProjSO_mul`:
  Frobenius orthogonal decomposition and tangent pullback.
- `Papers.arxiv_2504_12650.skewBasisElem`,
  `Papers.arxiv_2504_12650.trace_transpose_skewBasisElem_mul`,
  `Papers.arxiv_2504_12650.sum_skewBasisElem_sq`:
  canonical skew-symmetric basis and Casimir identity.
- `Papers.arxiv_2504_12650.stratonovichToItoDrift`,
  `Papers.arxiv_2504_12650.effectiveTangentDrift`,
  `Papers.arxiv_2504_12650.brownianItoDrift_eq_stratonovichToItoDrift`,
  `Papers.arxiv_2504_12650.stateDepItoDrift_eq_stratonovichToItoDrift`:
  Stratonovich-to-Itô drift conversion and Section V instantiations.

## Source correspondence

- Section II-A (`main_new.tex`, lines 125–131): `skewSymmSubmodule`, `symmSubmodule`,
  `tangentSpaceSO`, `normalSpaceSO`, `tangentProjSO`, `normalProjSO`,
  `frobenius_inner_tangent_normal_eq_zero`, `tangentProjSO_add_normalProjSO`.
- Section II-B (`main_new.tex`, lines 134–150) & Eq. `(6)` (`eq:TaSP`, lines 186–189):
  `stratonovichToItoDrift`, `effectiveTangentDrift`, `transpose_mul_tangentProjSO_mul`,
  `effectiveTangentDrift_stratonovichToItoDrift`.
- Section V-A & V-B (`main_new.tex`, lines 304–307 & lines 328–359):
  `skewBasisElem`, `trace_transpose_skewBasisElem_mul`, `sum_skewBasisElem_sq`,
  `brownianItoDrift_eq_stratonovichToItoDrift`, `stateDepItoDrift_eq_stratonovichToItoDrift`.

## Formalization Notes

- Section II-A (`main_new.tex`, line 130) writes $\Pi_R(X) = \frac{1}{2}(A - R^T A^T R)$ instead
  of $\Pi_R(A) = \frac{1}{2}(A - R A^T R)$.
- Section V-B (`main_new.tex`, line 358) writes $\frac{\tau(R)}{2n}(R - R^T)$ instead of
  $\frac{\tau(R)}{4n}(R - R^T)$.
-/

public section

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_12650

section LieSubmodules

/-- The Lie algebra $\mathfrak{so}(n)$ of real skew-symmetric matrices `Zᵀ = -Z`. -/
def skewSymmSubmodule (ι : Type*) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {Z | Zᵀ = -Z}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change Aᵀ = -A at hA
    change Bᵀ = -B at hB
    change (A + B)ᵀ = -(A + B)
    rw [Matrix.transpose_add, hA, hB]
    abel
  smul_mem' c {A} hA := by
    change Aᵀ = -A at hA
    change (c • A)ᵀ = -(c • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

/-- Definitional membership characterization for `skewSymmSubmodule`. -/
@[simp, grind =]
theorem mem_skewSymmSubmodule_iff {ι : Type*} {Z : Matrix ι ι ℝ} :
    Z ∈ skewSymmSubmodule ι ↔ Zᵀ = -Z := Iff.rfl

/-- The subspace of real symmetric matrices `Cᵀ = C`. -/
def symmSubmodule (ι : Type*) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {C | Cᵀ = C}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change Aᵀ = A at hA
    change Bᵀ = B at hB
    change (A + B)ᵀ = A + B
    rw [Matrix.transpose_add, hA, hB]
  smul_mem' c {A} hA := by
    change Aᵀ = A at hA
    change (c • A)ᵀ = c • A
    rw [Matrix.transpose_smul, hA]

/-- Definitional membership characterization for `symmSubmodule`. -/
@[simp, grind =]
theorem mem_symmSubmodule_iff {ι : Type*} {C : Matrix ι ι ℝ} :
    C ∈ symmSubmodule ι ↔ Cᵀ = C := Iff.rfl

/-- The square of a skew-symmetric matrix is symmetric. -/
theorem sq_mem_symmSubmodule_of_mem_skewSymmSubmodule {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Matrix ι ι ℝ} (hZ : Z ∈ skewSymmSubmodule ι) : Z ^ 2 ∈ symmSubmodule ι := by
  rw [mem_symmSubmodule_iff, sq, Matrix.transpose_mul, mem_skewSymmSubmodule_iff.mp hZ]
  simp

end LieSubmodules

section TangentNormalDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The tangent space $T_R \mathrm{SO}(n) = \{R Z \mid Z \in \mathfrak{so}(n)\}$
at $R \in \mathrm{SO}(n)$. -/
@[expose] def tangentSpaceSO (R : Matrix.specialOrthogonalGroup ι ℝ) : Submodule ℝ (Matrix ι ι ℝ) :=
  (skewSymmSubmodule ι).map (LinearMap.mulLeft ℝ (R : Matrix ι ι ℝ))

/-- Membership characterization for `tangentSpaceSO`. -/
theorem mem_tangentSpaceSO_iff {R : Matrix.specialOrthogonalGroup ι ℝ} {X : Matrix ι ι ℝ} :
    X ∈ tangentSpaceSO R ↔ ∃ Z ∈ skewSymmSubmodule ι, (R : Matrix ι ι ℝ) * Z = X := Iff.rfl

/-- Convenient constructor `R * Z ∈ tangentSpaceSO R` for `Z ∈ skewSymmSubmodule ι`. -/
theorem mul_mem_tangentSpaceSO {R : Matrix.specialOrthogonalGroup ι ℝ} {Z : Matrix ι ι ℝ}
    (hZ : Z ∈ skewSymmSubmodule ι) : (R : Matrix ι ι ℝ) * Z ∈ tangentSpaceSO R :=
  ⟨Z, hZ, rfl⟩

/-- The normal space $N_R \mathrm{SO}(n) = \{R C \mid C \in \mathrm{Sym}(n)\}$
at $R \in \mathrm{SO}(n)$. -/
@[expose] def normalSpaceSO (R : Matrix.specialOrthogonalGroup ι ℝ) : Submodule ℝ (Matrix ι ι ℝ) :=
  (symmSubmodule ι).map (LinearMap.mulLeft ℝ (R : Matrix ι ι ℝ))

/-- Membership characterization for `normalSpaceSO`. -/
theorem mem_normalSpaceSO_iff {R : Matrix.specialOrthogonalGroup ι ℝ} {Y : Matrix ι ι ℝ} :
    Y ∈ normalSpaceSO R ↔ ∃ C ∈ symmSubmodule ι, (R : Matrix ι ι ℝ) * C = Y := Iff.rfl

/-- Convenient constructor `R * C ∈ normalSpaceSO R` for `C ∈ symmSubmodule ι`. -/
theorem mul_mem_normalSpaceSO {R : Matrix.specialOrthogonalGroup ι ℝ} {C : Matrix ι ι ℝ}
    (hC : C ∈ symmSubmodule ι) : (R : Matrix ι ι ℝ) * C ∈ normalSpaceSO R :=
  ⟨C, hC, rfl⟩

/-- Orthogonality of $T_R \mathrm{SO}(n)$ and $N_R \mathrm{SO}(n)$ under the Frobenius inner
product. -/
theorem frobenius_inner_tangent_normal_eq_zero (R : Matrix.specialOrthogonalGroup ι ℝ)
    {X Y : Matrix ι ι ℝ} (hX : X ∈ tangentSpaceSO R) (hY : Y ∈ normalSpaceSO R) :
    ⟪X, Y⟫_ℝ = 0 := by
  rcases hX with ⟨Z, hZ, rfl⟩
  rcases hY with ⟨C, hC, rfl⟩
  have hR : (R : Matrix ι ι ℝ)ᵀ * (R : Matrix ι ι ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp R.2.1
  simp only [LinearMap.mulLeft_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (R : Matrix ι ι ℝ)ᵀ, hR, Matrix.one_mul,
    mem_skewSymmSubmodule_iff.mp hZ, Matrix.neg_mul, Matrix.trace_neg]
  have hcyc : (Z * C).trace = -(Z * C).trace := by
    calc
      (Z * C).trace = ((Z * C)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Cᵀ * Zᵀ).trace := by rw [Matrix.transpose_mul]
      _ = (C * (-Z)).trace := by
        rw [mem_symmSubmodule_iff.mp hC, mem_skewSymmSubmodule_iff.mp hZ]
      _ = -(C * Z).trace := by rw [Matrix.mul_neg, Matrix.trace_neg]
      _ = -(Z * C).trace := by rw [Matrix.trace_mul_comm]
  linarith

/-- Orthogonal projection $\Pi_R(A) = \frac{1}{2}(A - R A^T R)$ onto $T_R \mathrm{SO}(n)$. -/
def tangentProjSO (R : Matrix.specialOrthogonalGroup ι ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (A - (R : Matrix ι ι ℝ) * Aᵀ * (R : Matrix ι ι ℝ))

/-- Definitional expansion of `tangentProjSO`. -/
theorem tangentProjSO_def (R : Matrix.specialOrthogonalGroup ι ℝ) (A : Matrix ι ι ℝ) :
    tangentProjSO R A = (1 / 2 : ℝ) • (A - (R : Matrix ι ι ℝ) * Aᵀ * (R : Matrix ι ι ℝ)) := by
  unfold tangentProjSO; rfl

/-- Orthogonal projection $\Pi_R^\perp(A) = \frac{1}{2}(A + R A^T R)$ onto $N_R \mathrm{SO}(n)$. -/
def normalProjSO (R : Matrix.specialOrthogonalGroup ι ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (A + (R : Matrix ι ι ℝ) * Aᵀ * (R : Matrix ι ι ℝ))

/-- Definitional expansion of `normalProjSO`. -/
theorem normalProjSO_def (R : Matrix.specialOrthogonalGroup ι ℝ) (A : Matrix ι ι ℝ) :
    normalProjSO R A = (1 / 2 : ℝ) • (A + (R : Matrix ι ι ℝ) * Aᵀ * (R : Matrix ι ι ℝ)) := by
  unfold normalProjSO; rfl

/-- Every matrix decomposes as `tangentProjSO R A + normalProjSO R A = A`. -/
@[simp, grind =]
theorem tangentProjSO_add_normalProjSO (R : Matrix.specialOrthogonalGroup ι ℝ)
    (A : Matrix ι ι ℝ) : tangentProjSO R A + normalProjSO R A = A := by
  rw [tangentProjSO_def, normalProjSO_def, ← smul_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `tangentProjSO R A` lies in the tangent space $T_R \mathrm{SO}(n)$. -/
theorem tangentProjSO_mem_tangentSpaceSO (R : Matrix.specialOrthogonalGroup ι ℝ)
    (A : Matrix ι ι ℝ) : tangentProjSO R A ∈ tangentSpaceSO R := by
  refine ⟨(1 / 2 : ℝ) • ((R : Matrix ι ι ℝ)ᵀ * A - Aᵀ * (R : Matrix ι ι ℝ)), ?_, ?_⟩
  · change ((1 / 2 : ℝ) • ((R : Matrix ι ι ℝ)ᵀ * A - Aᵀ * (R : Matrix ι ι ℝ)))ᵀ =
      -((1 / 2 : ℝ) • ((R : Matrix ι ι ℝ)ᵀ * A - Aᵀ * (R : Matrix ι ι ℝ)))
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, ← smul_neg]
    congr 1
    abel
  · have hR : (R : Matrix ι ι ℝ) * (R : Matrix ι ι ℝ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff ι ℝ).mp R.2.1
    rw [LinearMap.mulLeft_apply, tangentProjSO_def, Matrix.mul_smul, Matrix.mul_sub,
      ← Matrix.mul_assoc, hR, Matrix.one_mul, Matrix.mul_assoc]

/-- `normalProjSO R A` lies in the normal space $N_R \mathrm{SO}(n)$. -/
theorem normalProjSO_mem_normalSpaceSO (R : Matrix.specialOrthogonalGroup ι ℝ)
    (A : Matrix ι ι ℝ) : normalProjSO R A ∈ normalSpaceSO R := by
  refine ⟨(1 / 2 : ℝ) • ((R : Matrix ι ι ℝ)ᵀ * A + Aᵀ * (R : Matrix ι ι ℝ)), ?_, ?_⟩
  · change ((1 / 2 : ℝ) • ((R : Matrix ι ι ℝ)ᵀ * A + Aᵀ * (R : Matrix ι ι ℝ)))ᵀ =
      (1 / 2 : ℝ) • ((R : Matrix ι ι ℝ)ᵀ * A + Aᵀ * (R : Matrix ι ι ℝ))
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul]
    simp only [Matrix.transpose_transpose]
    congr 1
    rw [add_comm]
  · have hR : (R : Matrix ι ι ℝ) * (R : Matrix ι ι ℝ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff ι ℝ).mp R.2.1
    rw [LinearMap.mulLeft_apply, normalProjSO_def, Matrix.mul_smul, Matrix.mul_add,
      ← Matrix.mul_assoc, hR, Matrix.one_mul, Matrix.mul_assoc]

/-- `tangentProjSO R` vanishes on $N_R \mathrm{SO}(n)$. -/
theorem tangentProjSO_eq_zero_of_mem_normalSpaceSO {R : Matrix.specialOrthogonalGroup ι ℝ}
    {Y : Matrix ι ι ℝ} (hY : Y ∈ normalSpaceSO R) : tangentProjSO R Y = 0 := by
  rcases hY with ⟨C, hC, rfl⟩
  have hR : (R : Matrix ι ι ℝ)ᵀ * (R : Matrix ι ι ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp R.2.1
  simp only [LinearMap.mulLeft_apply]
  rw [tangentProjSO_def, Matrix.transpose_mul, mem_symmSubmodule_iff.mp hC,
    Matrix.mul_assoc (R : Matrix ι ι ℝ), Matrix.mul_assoc C, hR,
    Matrix.mul_one, sub_self, smul_zero]

/-- `tangentProjSO R` fixes every element of $T_R \mathrm{SO}(n)$. -/
theorem tangentProjSO_eq_self_of_mem_tangentSpaceSO {R : Matrix.specialOrthogonalGroup ι ℝ}
    {X : Matrix ι ι ℝ} (hX : X ∈ tangentSpaceSO R) : tangentProjSO R X = X := by
  rcases hX with ⟨Z, hZ, rfl⟩
  have hR : (R : Matrix ι ι ℝ)ᵀ * (R : Matrix ι ι ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp R.2.1
  simp only [LinearMap.mulLeft_apply]
  rw [tangentProjSO_def, Matrix.transpose_mul, mem_skewSymmSubmodule_iff.mp hZ,
    Matrix.mul_assoc (R : Matrix ι ι ℝ), Matrix.mul_assoc (-Z), hR,
    Matrix.mul_one, Matrix.mul_neg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

/-- Left pullback of `tangentProjSO R₀ (R₀ * M)` extracts the skew-symmetric part
$\frac{1}{2}(M - M^T)$ (Eq. `eq:TaSP`). -/
theorem transpose_mul_tangentProjSO_mul (R₀ : Matrix.specialOrthogonalGroup ι ℝ)
    (M : Matrix ι ι ℝ) :
    (R₀ : Matrix ι ι ℝ)ᵀ * tangentProjSO R₀ ((R₀ : Matrix ι ι ℝ) * M) =
      (1 / 2 : ℝ) • (M - Mᵀ) := by
  have hR : (R₀ : Matrix ι ι ℝ)ᵀ * (R₀ : Matrix ι ι ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp R₀.2.1
  rw [tangentProjSO_def, Matrix.mul_smul, Matrix.mul_sub, Matrix.transpose_mul,
    ← Matrix.mul_assoc (R₀ : Matrix ι ι ℝ)ᵀ, hR, Matrix.one_mul,
    ← Matrix.mul_assoc (R₀ : Matrix ι ι ℝ)ᵀ, ← Matrix.mul_assoc (R₀ : Matrix ι ι ℝ)ᵀ, hR,
    Matrix.one_mul, Matrix.mul_assoc, hR, Matrix.mul_one]

end TangentNormalDecomposition

section SkewBasisAndCasimir

/-- Standard skew-symmetric basis matrix $D_{rs} = E_{rs} - E_{sr}$ on `Fin n`. -/
def skewBasisElem {n : ℕ} (r s : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.single r s 1 - Matrix.single s r 1

/-- Definitional expansion of `skewBasisElem`. -/
theorem skewBasisElem_def {n : ℕ} (r s : Fin n) :
    skewBasisElem r s = Matrix.single r s 1 - Matrix.single s r 1 := by
  unfold skewBasisElem; rfl

/-- `skewBasisElem r s` is skew-symmetric (`D_{rs} ∈ \mathfrak{so}(n)`). -/
theorem skewBasisElem_mem_skewSymmSubmodule {n : ℕ} (r s : Fin n) :
    skewBasisElem r s ∈ skewSymmSubmodule (Fin n) := by
  rw [mem_skewSymmSubmodule_iff, skewBasisElem_def, Matrix.transpose_sub,
    Matrix.transpose_single, Matrix.transpose_single]
  abel

/-- Entrywise evaluation of `skewBasisElem r s`. -/
@[simp, grind =]
theorem skewBasisElem_apply {n : ℕ} (r s i j : Fin n) :
    skewBasisElem r s i j =
      (if r = i ∧ s = j then 1 else 0) - (if s = i ∧ r = j then 1 else 0) := by
  simp [skewBasisElem_def, Matrix.single_apply]

private lemma trace_single_mul_single {n : ℕ} (a b c d : Fin n) :
    (Matrix.single a b (1 : ℝ) * Matrix.single c d 1).trace =
      if b = c ∧ a = d then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  by_cases hbc : b = c
  · subst hbc
    by_cases had : a = d
    · subst had
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro i _ hi; simp [hi.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    · simp only [true_and, had, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases h1 : a = i <;> by_cases h2 : b = x <;> by_cases h3 : d = i <;> simp_all
  · simp only [hbc, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases h2 : b = x
    · subst h2; simp [Ne.symm hbc]
    · simp [h2]

/-- Trace inner product of `skewBasisElem`:
$\mathrm{tr}(D_{rs}^T D_{kl}) = 2 \delta_{rk} \delta_{sl}$ for $r < s$ and $k < l$. -/
theorem trace_transpose_skewBasisElem_mul {n : ℕ} {r s k l : Fin n}
    (hrs : r < s) (hkl : k < l) :
    ((skewBasisElem r s)ᵀ * skewBasisElem k l).trace =
      if r = k ∧ s = l then 2 else 0 := by
  rw [skewBasisElem_def, skewBasisElem_def, Matrix.transpose_sub,
    Matrix.transpose_single, Matrix.transpose_single,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    trace_single_mul_single, trace_single_mul_single,
    trace_single_mul_single, trace_single_mul_single]
  have h2 : ¬ (r = l ∧ s = k) := by
    rintro ⟨rfl, rfl⟩
    exact lt_irrefl r (lt_trans hrs hkl)
  have h3 : ¬ (s = k ∧ r = l) := by
    rintro ⟨h1, h2⟩
    exact lt_irrefl r (lt_trans (h1 ▸ hrs) (h2 ▸ hkl))
  by_cases hrk : r = k ∧ s = l
  · rcases hrk with ⟨rfl, rfl⟩
    simp only [hrs.ne, hrs.ne', ↓reduceIte, sub_zero, and_self, zero_sub, sub_neg_eq_add]
    norm_num
  · have hsr : ¬ (s = l ∧ r = k) := fun ⟨h1, h2⟩ ↦ hrk ⟨h2, h1⟩
    simp [hrk, hsr, h2, h3]

/-- Square of a canonical skew-symmetric basis matrix:
$D_{rs}^2 = -(E_{rr} + E_{ss})$ for $r \neq s$. -/
theorem skewBasisElem_sq_of_ne {n : ℕ} {r s : Fin n} (hrs : r ≠ s) :
    skewBasisElem r s ^ 2 = -(Matrix.single r r 1 + Matrix.single s s 1) := by
  ext i j
  rw [sq, skewBasisElem_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.single_mul_single_same, Matrix.single_mul_single_same]
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.single_apply,
    Matrix.mul_apply, mul_one]
  have h1 : (∑ x : Fin n,
      (if r = i ∧ s = x then (1 : ℝ) else 0) * (if r = x ∧ s = j then 1 else 0)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      by_cases h : s = x
      · subst h; simp [hrs]
      · simp [h]
  have h2 : (∑ x : Fin n,
      (if s = i ∧ r = x then (1 : ℝ) else 0) * (if s = x ∧ r = j then 1 else 0)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      by_cases h : r = x
      · subst h; simp [hrs.symm]
      · simp [h]
  rw [h1, h2]
  ring

/-- Casimir identity on $\mathfrak{so}(n)$:
$\sum_{r < s} D_{rs}^2 = -(n - 1) I_n$ for all $n \ge 1$. -/
theorem sum_skewBasisElem_sq {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      skewBasisElem p.1 p.2 ^ 2 = -(((n - 1 : ℕ) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  ext i j
  rw [Matrix.sum_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      (skewBasisElem p.1 p.2 ^ 2) i j =
        -((if p.1 = i ∧ p.1 = j then (1 : ℝ) else 0) + (if p.2 = i ∧ p.2 = j then 1 else 0)) := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [skewBasisElem_sq_of_ne hlt.ne]
    simp [Matrix.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  congr 1
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_one, Finset.sum_add_distrib]
    have h1 : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        if p.1 = i ∧ p.1 = i then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun s : Fin n ↦ i < s)).card : ℝ) := by
      simp only [and_self, Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]; exact hp.1
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact ⟨(i, s), by simp [hs], rfl⟩
    have h2 : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        if p.2 = i ∧ p.2 = i then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun r : Fin n ↦ r < i)).card : ℝ) := by
      simp only [and_self, Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]; exact hp.1
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact ⟨(r, i), by simp [hr], rfl⟩
    rw [h1, h2, ← Nat.cast_add]
    have hcard_gt : (Finset.univ.filter (fun s : Fin n ↦ i < s)).card = n - 1 - i.1 := by
      rw [show Finset.univ.filter (fun s : Fin n ↦ i < s) = Finset.Ioi i by ext; simp,
        Fin.card_Ioi]
    have hcard_lt : (Finset.univ.filter (fun r : Fin n ↦ r < i)).card = i.1 := by
      rw [show Finset.univ.filter (fun r : Fin n ↦ r < i) = Finset.Iio i by ext; simp,
        Fin.card_Iio]
    rw [hcard_gt, hcard_lt, Nat.sub_add_cancel (by omega : i.1 ≤ n - 1)]
  · rw [Matrix.one_apply_ne hij, mul_zero]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have h1 : ¬ (p.1 = i ∧ p.1 = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
    have h2 : ¬ (p.2 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
    simp [h1, h2]

end SkewBasisAndCasimir

section StratonovichToIto

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Directional-derivative Stratonovich correction term
$K_j(R) = \mathrm{D}B_j(R)(R B_j(R))$ in Eq. `(2)` (`eq:SDE-I`). -/
def stratonovichCorrectionTerm (B : Matrix ι ι ℝ → Matrix ι ι ℝ) (R : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  fderiv ℝ B R (R * B R)

/-- Stratonovich-to-Itô drift conversion formula (Eq. `eq:SDE-I`, line 145):
$B_{o,I}(R) = B_{o,S}(R) + \frac{1}{2}\sum_{j=1}^d K_j(R) + \frac{1}{2}\sum_{j=1}^d B_j(R)^2$. -/
def stratonovichToItoDrift {d : ℕ} (BoS : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (B : Fin d → Matrix ι ι ℝ → Matrix ι ι ℝ) (R : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  BoS R + (1 / 2 : ℝ) • ∑ j : Fin d, stratonovichCorrectionTerm (B j) R +
    (1 / 2 : ℝ) • ∑ j : Fin d, (B j R) ^ 2

/-- Effective tangent drift $B_e(R) = B_{o,I}(R) - \frac{1}{2}\sum_{j=1}^d B_j(R)^2$
driving the Euclidean tangent SDE `(6)` (`eq:TaSP`, line 188). -/
@[expose] def effectiveTangentDrift {d : ℕ} (BoI : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (B : Fin d → Matrix ι ι ℝ → Matrix ι ι ℝ) (R : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  BoI R - (1 / 2 : ℝ) • ∑ j : Fin d, (B j R) ^ 2

/-- When $B_{o,I}$ is obtained via `stratonovichToItoDrift`, the effective tangent drift simplifies
to $B_{o,S}(R) + \frac{1}{2}\sum_{j=1}^d K_j(R)$. -/
theorem effectiveTangentDrift_stratonovichToItoDrift {d : ℕ}
    (BoS : Matrix ι ι ℝ → Matrix ι ι ℝ) (B : Fin d → Matrix ι ι ℝ → Matrix ι ι ℝ)
    (R : Matrix ι ι ℝ) :
    effectiveTangentDrift (stratonovichToItoDrift BoS B) B R =
      BoS R + (1 / 2 : ℝ) • ∑ j : Fin d, stratonovichCorrectionTerm (B j) R := by
  rw [effectiveTangentDrift, stratonovichToItoDrift, add_sub_cancel_right]

omit [DecidableEq ι] in
/-- If $B : \mathbb{R}^{n \times n} \to \mathbb{R}^{n \times n}$ takes values in $\mathfrak{so}(n)$
and is differentiable at $R$, then $K(R) = \mathrm{D}B(R)(R B(R)) \in \mathfrak{so}(n)$
(line 150). -/
theorem stratonovichCorrectionTerm_mem_skewSymmSubmodule
    {B : Matrix ι ι ℝ → Matrix ι ι ℝ} (hB_skew : ∀ X, B X ∈ skewSymmSubmodule ι)
    {R : Matrix ι ι ℝ} (hB_diff : DifferentiableAt ℝ B R) :
    stratonovichCorrectionTerm B R ∈ skewSymmSubmodule ι := by
  let trCLM : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun c X ↦ by simp [Matrix.transpose_smul]
      cont := by fun_prop }
  have h1 : HasFDerivAt (fun X ↦ (B X)ᵀ) (trCLM.comp (fderiv ℝ B R)) R :=
    trCLM.hasFDerivAt.comp R hB_diff.hasFDerivAt
  have h2 : HasFDerivAt (fun X ↦ -B X) (-(fderiv ℝ B R)) R :=
    hB_diff.hasFDerivAt.neg
  have heq : (fun X ↦ (B X)ᵀ) = (fun X ↦ -B X) :=
    funext fun X ↦ mem_skewSymmSubmodule_iff.mp (hB_skew X)
  rw [heq] at h1
  have hderiv : trCLM.comp (fderiv ℝ B R) = -(fderiv ℝ B R) := h1.unique h2
  rw [mem_skewSymmSubmodule_iff]
  exact DFunLike.congr_fun hderiv (R * B R)

/-- For Stratonovich coefficients $B_{o,S}, B_j$ taking values in $\mathfrak{so}(n)$, the effective
tangent drift $B_e(R)$ lies in $\mathfrak{so}(n)$. -/
theorem effectiveTangentDrift_mem_skewSymmSubmodule {d : ℕ}
    {BoS : Matrix ι ι ℝ → Matrix ι ι ℝ} {B : Fin d → Matrix ι ι ℝ → Matrix ι ι ℝ}
    (hBoS : ∀ R, BoS R ∈ skewSymmSubmodule ι)
    (hB_skew : ∀ j R, B j R ∈ skewSymmSubmodule ι)
    (hB_diff : ∀ j R, DifferentiableAt ℝ (B j) R) (R : Matrix ι ι ℝ) :
    effectiveTangentDrift (stratonovichToItoDrift BoS B) B R ∈ skewSymmSubmodule ι := by
  rw [effectiveTangentDrift_stratonovichToItoDrift]
  exact Submodule.add_mem _ (hBoS R)
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
      stratonovichCorrectionTerm_mem_skewSymmSubmodule (hB_skew j) (hB_diff j R)))

/-- Section V-A (Brownian motion on $\mathrm{SO}(n)$, Eq. `eq:son_bm`, lines 304–307):
for $B_{o,S} = 0$ and $B_{rs} = \frac{1}{\sqrt{2}} D_{rs}$ ($r < s$), the Itô drift is
$B_{o,I}(R) = -\frac{n-1}{4} I_n$. -/
theorem brownianItoDrift_eq_stratonovichToItoDrift {n : ℕ} (hn : 1 ≤ n)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    let idx := {p : Fin n × Fin n // p.1 < p.2}
    let B : idx → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun p _ ↦ ((Real.sqrt 2)⁻¹ : ℝ) • skewBasisElem p.1.1 p.1.2
    (0 : Matrix (Fin n) (Fin n) ℝ) +
      (1 / 2 : ℝ) • ∑ p : idx, stratonovichCorrectionTerm (B p) R +
      (1 / 2 : ℝ) • ∑ p : idx, (B p R) ^ 2 =
      -((n - 1 : ℕ) / 4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro idx B
  have hK : ∀ p : idx, stratonovichCorrectionTerm (B p) R = 0 := by
    intro p
    simp [stratonovichCorrectionTerm, B]
  simp_rw [hK, Finset.sum_const_zero, smul_zero, add_zero, zero_add]
  have hsq : ∀ p : idx, (B p R) ^ 2 = (1 / 2 : ℝ) • (skewBasisElem p.1.1 p.1.2 ^ 2) := by
    intro p
    dsimp [B]
    rw [smul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp_rw [hsq, ← Finset.smul_sum, smul_smul]
  have hsum : (∑ p : idx, skewBasisElem p.1.1 p.1.2 ^ 2) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        skewBasisElem p.1 p.2 ^ 2 :=
    (Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2))
      (fun _ ↦ by simp) (fun p ↦ skewBasisElem p.1 p.2 ^ 2)).symm
  rw [hsum, sum_skewBasisElem_sq hn, smul_neg, ← neg_smul, smul_smul]
  congr 1
  ring

/-- Section V-B (State-dependent noise on $\mathrm{SO}(n)$, Eq. `eq:sgd-s`, lines 328–359):
noise amplitude $\tau(R) = \frac{1}{2} - \frac{1}{2n}\mathrm{tr}(R)$. -/
def stateDepNoiseScale {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) - (1 / (2 * (n : ℝ))) * R.trace

/-- Definitional expansion of `stateDepNoiseScale`. -/
theorem stateDepNoiseScale_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    stateDepNoiseScale R = (1 / 2 : ℝ) - (1 / (2 * (n : ℝ))) * R.trace := by
  unfold stateDepNoiseScale; rfl

/-- Directional derivative of `stateDepNoiseScale` along `H` is $-\frac{1}{2n}\mathrm{tr}(H)$. -/
theorem hasFDerivAt_stateDepNoiseScale {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (stateDepNoiseScale (n := n))
      ((-(1 / (2 * (n : ℝ)))) • (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap) R := by
  have htr : HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X.trace)
      (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap R :=
    (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap.hasFDerivAt
  have hd : HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ ↦
      (1 / 2 : ℝ) + (-(1 / (2 * (n : ℝ)))) • X.trace)
      ((-(1 / (2 * (n : ℝ)))) • (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap) R :=
    (htr.const_smul (-(1 / (2 * (n : ℝ))))).const_add (1 / 2 : ℝ)
  convert hd using 1
  ext X
  simp [stateDepNoiseScale, sub_eq_add_neg]

/-- Exact Stratonovich-to-Itô drift conversion for Section V-B (`eq:sgd-s`):
for $B_{o,S}(R)$ and $B_{rs}(R) = \tau(R) D_{rs}$ ($r < s$),
$B_{o,I}(R) = B_{o,S}(R) + \frac{\tau(R)}{4n}(R - R^T) - \tau(R)^2 \frac{n-1}{2} I_n$. -/
theorem stateDepItoDrift_eq_stratonovichToItoDrift {n : ℕ} (hn : 1 ≤ n)
    (BoS : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    let idx := {p : Fin n × Fin n // p.1 < p.2}
    let B : idx → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun p X ↦ stateDepNoiseScale X • skewBasisElem p.1.1 p.1.2
    BoS R + (1 / 2 : ℝ) • ∑ p : idx, stratonovichCorrectionTerm (B p) R +
      (1 / 2 : ℝ) • ∑ p : idx, (B p R) ^ 2 =
      BoS R + (stateDepNoiseScale R / (4 * (n : ℝ))) • (R - Rᵀ) -
        ((stateDepNoiseScale R) ^ 2 * ((n - 1 : ℕ) : ℝ) / 2) •
          (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro idx B
  have hK : ∀ p : idx, stratonovichCorrectionTerm (B p) R =
      (-(1 / (2 * (n : ℝ))) * stateDepNoiseScale R *
        (R * skewBasisElem p.1.1 p.1.2).trace) • skewBasisElem p.1.1 p.1.2 := by
    intro p
    have hd : HasFDerivAt (B p)
        (((-(1 / (2 * (n : ℝ)))) •
          (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap).smulRight
            (skewBasisElem p.1.1 p.1.2)) R :=
      (hasFDerivAt_stateDepNoiseScale R).smul_const (skewBasisElem p.1.1 p.1.2)
    rw [stratonovichCorrectionTerm, hd.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply, smul_eq_mul, B,
      Matrix.mul_smul, map_smul, smul_smul]
    congr 1
    ring
  have htr_elem : ∀ p : idx,
      (R * skewBasisElem p.1.1 p.1.2).trace = -(R - Rᵀ) p.1.1 p.1.2 := by
    intro p
    rw [skewBasisElem_def, Matrix.mul_sub, Matrix.trace_sub]
    have h1 : (R * Matrix.single p.1.1 p.1.2 (1 : ℝ)).trace = R p.1.2 p.1.1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single p.1.2]
      · rw [Finset.sum_eq_single p.1.1]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ p.1.1) h
      · intro i _ hi; simp [hi.symm]
      · intro h; exact absurd (Finset.mem_univ p.1.2) h
    have h2 : (R * Matrix.single p.1.2 p.1.1 (1 : ℝ)).trace = R p.1.1 p.1.2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single p.1.1]
      · rw [Finset.sum_eq_single p.1.2]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ p.1.2) h
      · intro i _ hi; simp [hi.symm]
      · intro h; exact absurd (Finset.mem_univ p.1.1) h
    rw [h1, h2]
    simp only [Matrix.sub_apply, Matrix.transpose_apply]
    ring
  have hskew_expand : ∑ p : idx, (R - Rᵀ) p.1.1 p.1.2 • skewBasisElem p.1.1 p.1.2 = R - Rᵀ := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, skewBasisElem_apply, Matrix.sub_apply,
      Matrix.transpose_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
      · simp [hij.ne, hij.ne']
      · intro p _ hp
        have hp' : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun ⟨h1, h2⟩ ↦
          hp (Subtype.ext (Prod.ext h1 h2))
        have hp'' : ¬ (p.1.2 = i ∧ p.1.1 = j) := by
          intro h
          have hlt : j < i := h.1 ▸ h.2 ▸ p.2
          exact lt_irrefl i (lt_trans hij hlt)
        simp [hp', hp'']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [sub_self]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hpne : p.1.1 ≠ p.1.2 := p.2.ne
      by_cases h1 : p.1.1 = i <;> by_cases h2 : p.1.2 = i <;> simp_all
    · rw [Finset.sum_eq_single ⟨(j, i), hji⟩]
      · simp [hji.ne, hji.ne']
      · intro p _ hp
        have hp' : ¬ (p.1.1 = i ∧ p.1.2 = j) := by
          intro h
          have hlt : i < j := h.2 ▸ h.1 ▸ p.2
          exact lt_irrefl i (lt_trans hlt hji)
        have hp'' : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun ⟨h1, h2⟩ ↦
          hp (Subtype.ext (Prod.ext h2 h1))
        simp [hp', hp'']
      · intro h; exact absurd (Finset.mem_univ _) h
  have hsumK : (1 / 2 : ℝ) • ∑ p : idx, stratonovichCorrectionTerm (B p) R =
      (stateDepNoiseScale R / (4 * (n : ℝ))) • (R - Rᵀ) := by
    simp_rw [hK, htr_elem]
    have hfactor : ∀ p : idx,
        (-(1 / (2 * (n : ℝ))) * stateDepNoiseScale R * -(R - Rᵀ) p.1.1 p.1.2) •
          skewBasisElem p.1.1 p.1.2 =
        ((1 / (2 * (n : ℝ))) * stateDepNoiseScale R) •
          ((R - Rᵀ) p.1.1 p.1.2 • skewBasisElem p.1.1 p.1.2) := by
      intro p
      rw [smul_smul]
      congr 1
      ring
    simp_rw [hfactor, ← Finset.smul_sum, hskew_expand, smul_smul]
    congr 1
    ring
  have hsumB : (1 / 2 : ℝ) • ∑ p : idx, (B p R) ^ 2 =
      -(((stateDepNoiseScale R) ^ 2 * ((n - 1 : ℕ) : ℝ) / 2) •
        (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    have hsq : ∀ p : idx, (B p R) ^ 2 =
        (stateDepNoiseScale R) ^ 2 • (skewBasisElem p.1.1 p.1.2 ^ 2) := by
      intro p
      dsimp [B]
      rw [smul_pow]
    simp_rw [hsq, ← Finset.smul_sum]
    have hsum : (∑ p : idx, skewBasisElem p.1.1 p.1.2 ^ 2) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          skewBasisElem p.1 p.2 ^ 2 :=
      (Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2))
        (fun _ ↦ by simp) (fun p ↦ skewBasisElem p.1 p.2 ^ 2)).symm
    rw [hsum, sum_skewBasisElem_sq hn, smul_neg, smul_neg, ← neg_smul, smul_smul, smul_smul,
      ← neg_smul]
    congr 1
    ring
  rw [hsumK, hsumB, ← sub_eq_add_neg]

end StratonovichToIto

end Papers.arxiv_2504_12650
