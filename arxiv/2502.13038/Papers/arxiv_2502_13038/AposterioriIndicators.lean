module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Ledger, W. R. B. Lionheart, J. Elgy,
   "How far are two symmetric matrices from commuting? With an application to object
   characterisation and identification in metal detection", arXiv:2502.13038,
   https://arxiv.org/abs/2502.13038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13038.MPTErrorIndicators

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Appendix B Weak-Form A-Posteriori Error Indicators and Discrepancies

This module formalizes Appendix B of P. D. Ledger, W. R. B. Lionheart, and J. Elgy,
*"How far are two symmetric matrices from commuting? With an application to object
characterisation and identification in metal detection"* (`arXiv:2502.13038v1`), under standard
Lean axioms on genuine three-dimensional $\mathbf{H}_0(\mathrm{curl}, \Omega)$ spaces.

## Main declarations

* `Papers.arxiv_2502_13038.basisVec3C`,
  `Papers.arxiv_2502_13038.classicalCurlVec3C_coordCrossField`,
  `Papers.arxiv_2502_13038.IsMPTMagnetostaticWeakSol`,
  `Papers.arxiv_2502_13038.IsMPTRegMagnetostaticWeakSol`:
  Cartesian unit basis vectors in $\mathbb{C}^3$, the curl identity
  $\nabla \times (\mathbf{e}_i \times \boldsymbol{\xi}) = 2\mathbf{e}_i$, and the unregularized
  and $\varepsilon$-regularized magnetostatic $\mathbf{H}_0(\mathrm{curl}, \Omega)$ variational
  formulations.
* `Papers.arxiv_2502_13038.mptN0AltMatrix`, `Papers.arxiv_2502_13038.mptCsigmaMatrix`,
  `Papers.arxiv_2502_13038.mptNsigmaMatrix`,
  `Papers.arxiv_2502_13038.mptNsigmaMatrixPrinted`,
  `Papers.arxiv_2502_13038.mptN0AltMatrix_eq_mptN0Matrix`,
  `Papers.arxiv_2502_13038.mptNsigmaMatrix_sub_mptCsigmaMatrix_eq_add_penalty`,
  `Papers.arxiv_2502_13038.mptNsigmaMatrix_sub_mptCsigmaMatrix_eq`:
  alternative MPT tensor splitting $\mathcal{N}^0$, $\mathcal{N}^{\sigma_*}$, and
  $\mathcal{C}^{\sigma_*}$ and exact equivalence with $\mathcal{N}^0$, $\mathcal{R}$, and
  $\mathcal{I}$ via complex reciprocity symmetry.
* `Papers.arxiv_2502_13038.aposterioriIndN0`,
  `Papers.arxiv_2502_13038.aposterioriIndN0PaperUntilded`,
  `Papers.arxiv_2502_13038.aposterioriPenaltyEddyC`,
  `Papers.arxiv_2502_13038.aposterioriIndR`, `Papers.arxiv_2502_13038.aposterioriIndI`,
  `Papers.arxiv_2502_13038.aposterioriCommIndZ`,
  `Papers.arxiv_2502_13038.aposterioriCommIndZ0`,
  `Papers.arxiv_2502_13038.aposterioriCommIndZtilde`,
  `Papers.arxiv_2502_13038.erratum_appendix_b_nsigma_coeff_counterexample`:
  weak-form integration-by-parts penalty indicators, commutator Frobenius error indicators, and
  counterexamples for Appendix B discrepancies.

## Source correspondence

Corresponds to `arXiv:2502.13038v1` (`mptnumanalpaperv8.tex`),
Appendix B (lines 1613–1715).

## Formalization Notes

* Missing tilde and diagonal index `(j, j)` in Appendix B penalty indicator
  (`mptnumanalpaperv8.tex:1645–1648, 1673–1676`; proved on concentric balls
  $B(0,1) \subset B(0,2)$ at $\mu_r = 1$).
* Coefficient $-\alpha^3 / 4$ in printed $\mathcal{N}^{\sigma_*}$
  (`mptnumanalpaperv8.tex:1618`) instead of $+\alpha^3 / 2$, verified by
  `erratum_appendix_b_nsigma_coeff_counterexample`.
* Omitted $2 \|\mathcal{N}^{0,\varepsilon}\|_F \|\mathcal{I} - \mathcal{I}^\varepsilon\|_F$ term
  in Appendix B eq. (97c) (`mptnumanalpaperv8.tex:1709–1711`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_13038

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### Cartesian Basis Vectors, Curl Identity, and Magnetostatic Weak Formulations -/

/-- Standard Cartesian unit basis vector $\mathbf{e}_i \in \mathbb{C}^3$. -/
def basisVec3C (i : Fin 3) : Vec3C := realToVec3C (EuclideanSpace.single i 1)

/-- Definitional unfolding of `basisVec3C`. -/
lemma basisVec3C_def (i : Fin 3) :
    basisVec3C i = realToVec3C (EuclideanSpace.single i 1) := by
  rw [basisVec3C]

/-- Coordinate evaluation of `basisVec3C`. -/
@[simp, grind =]
lemma basisVec3C_apply (i j : Fin 3) :
    basisVec3C i j = if j = i then (1 : ℂ) else 0 := by
  rw [basisVec3C_def, realToVec3C_apply, PiLp.single_apply]
  split_ifs <;> simp

/-- Orthonormality inner product $\langle \mathbf{e}_i, \mathbf{e}_j \rangle_{\mathbb{C}^3} =
\delta_{ij}$. -/
@[simp, grind =]
lemma inner_basisVec3C (i j : Fin 3) :
    ⟪basisVec3C i, basisVec3C j⟫_ℂ = if i = j then (1 : ℂ) else 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [basisVec3C_apply, RCLike.inner_apply]

/-- Real part of $\langle \mathbf{e}_i, \mathbf{e}_j \rangle_{\mathbb{C}^3}$ equals
$\delta_{ij}$. -/
lemma re_inner_basisVec3C (i j : Fin 3) :
    RCLike.re ⟪basisVec3C i, basisVec3C j⟫_ℂ = if i = j then (1 : ℝ) else 0 := by
  rw [inner_basisVec3C]
  split_ifs <;> simp

/-- Norm of $\mathbf{e}_i$ is $1$. -/
@[simp]
lemma norm_basisVec3C (i : Fin 3) : ‖basisVec3C i‖ = 1 := by
  rw [basisVec3C_def, norm_realToVec3C, PiLp.norm_single, norm_one]

private lemma partialDerivComplex_realCoord (j k : Fin 3) (ξ : Euclid3) :
    partialDerivComplex j (fun y : Euclid3 ↦ (y k : ℂ)) ξ = if k = j then (1 : ℂ) else 0 := by
  rw [partialDerivComplex_apply]
  let L : Euclid3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ)
  have hL : (fun y : Euclid3 ↦ (y k : ℂ)) = L := funext fun y ↦ rfl
  rw [hL, L.hasFDerivAt.fderiv]
  change ((EuclideanSpace.single j (1 : ℝ) k : ℝ) : ℂ) = _
  rw [PiLp.single_apply]
  split_ifs <;> simp

/-- Pointwise coordinate formula $\mathbf{e}_i \times \boldsymbol{\xi}$. -/
lemma coordCrossField_apply_coord (i j : Fin 3) (ξ : Euclid3) :
    coordCrossField i ξ j = match i, j with
      | 0, 0 => 0
      | 0, 1 => -(ξ 2 : ℂ)
      | 0, 2 => (ξ 1 : ℂ)
      | 1, 0 => (ξ 2 : ℂ)
      | 1, 1 => 0
      | 1, 2 => -(ξ 0 : ℂ)
      | 2, 0 => -(ξ 1 : ℂ)
      | 2, 1 => (ξ 0 : ℂ)
      | 2, 2 => 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [coordCrossField_def, crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two,
      realToVec3C_apply]

private lemma partialDerivComplex_neg_realCoord (j k : Fin 3) (ξ : Euclid3) :
    partialDerivComplex j (fun y : Euclid3 ↦ -(y k : ℂ)) ξ =
      -partialDerivComplex j (fun y : Euclid3 ↦ (y k : ℂ)) ξ := by
  rw [partialDerivComplex_apply, partialDerivComplex_apply]
  let L : Euclid3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ)
  have hL : (fun y : Euclid3 ↦ -(y k : ℂ)) = ((-L : Euclid3 →L[ℝ] ℂ) : Euclid3 → ℂ) := rfl
  have hLpos : (fun y : Euclid3 ↦ (y k : ℂ)) = (L : Euclid3 → ℂ) := rfl
  rw [hL, hLpos, (-L).hasFDerivAt.fderiv, L.hasFDerivAt.fderiv]
  simp only [neg_apply]

private lemma partialDerivComplex_zero (j : Fin 3) (ξ : Euclid3) :
    partialDerivComplex j (fun _ : Euclid3 ↦ (0 : ℂ)) ξ = 0 := by
  simp [partialDerivComplex_apply]

/-- Exact curl identity $\nabla \times (\mathbf{e}_i \times \boldsymbol{\xi}) = 2 \mathbf{e}_i$
for all $i \in \{0, 1, 2\}$ and $\boldsymbol{\xi} \in \mathbb{R}^3$. -/
theorem classicalCurlVec3C_coordCrossField (i : Fin 3) (ξ : Euclid3) :
    classicalCurlVec3C (coordCrossField i) ξ = (2 : ℂ) • basisVec3C i := by
  ext m
  fin_cases i <;> fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, classicalCurlVec3C_apply_zero,
      classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, PiLp.smul_apply,
      basisVec3C_apply, smul_eq_mul, coordCrossField_apply_coord, partialDerivComplex_neg_realCoord,
      partialDerivComplex_realCoord, partialDerivComplex_zero] <;>
    norm_num

/-- Scalar triple product identity $\langle \mathbf{e}_i \times \boldsymbol{\xi},
\mathbf{v} \rangle_{\mathbb{C}^3} =
\langle \mathbf{e}_i, \boldsymbol{\xi} \times \mathbf{v} \rangle_{\mathbb{C}^3}$
for Cartesian basis vectors $\mathbf{e}_i$. -/
lemma inner_coordCrossField_eq (i : Fin 3) (ξ : Euclid3) (v : Vec3C) :
    ⟪coordCrossField i ξ, v⟫_ℂ = ⟪basisVec3C i, crossVec3C (realToVec3C ξ) v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;>
    simp [coordCrossField_apply_coord, basisVec3C_apply, crossVec3C_apply_zero,
      crossVec3C_apply_one, crossVec3C_apply_two, realToVec3C_apply,
      RCLike.inner_apply, Complex.conj_ofReal] <;>
    ring

/-- Unregularized weak magnetostatic variational problem in $\mathbf{H}_0(\mathrm{curl}, \Omega)$
with Coulomb gauge $\nabla \cdot \tilde{\boldsymbol{\theta}}_i^{(0)} = 0$ in $\Omega$
(`mptnumanalpaperv8.tex`, Section 5.1 & Appendix B lines 1621–1632 at $\varepsilon = 0$). -/
def IsMPTMagnetostaticWeakSol (B Ω : Set Euclid3) (μr : ℝ)
    (θ0Tilde curlθ0Tilde : Fin 3 → Euclid3 → Vec3C) : Prop :=
  (∀ i : Fin 3, MemH0CurlOn Ω (θ0Tilde i) (curlθ0Tilde i)) ∧
  (∀ i : Fin 3, HasWeakDivOn Ω (θ0Tilde i) 0) ∧
  ∀ (i : Fin 3) (w curlw : Euclid3 → Vec3C), MemH0CurlOn Ω w curlw →
    (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ0Tilde i ξ⟫_ℂ) =
      ∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪curlw ξ, (2 : ℂ) • basisVec3C i⟫_ℂ

/-- Unfolding characterization of `IsMPTMagnetostaticWeakSol`. -/
@[grind =]
lemma isMPTMagnetostaticWeakSol_iff {B Ω : Set Euclid3} {μr : ℝ}
    {θ0Tilde curlθ0Tilde : Fin 3 → Euclid3 → Vec3C} :
    IsMPTMagnetostaticWeakSol B Ω μr θ0Tilde curlθ0Tilde ↔
      (∀ i : Fin 3, MemH0CurlOn Ω (θ0Tilde i) (curlθ0Tilde i)) ∧
      (∀ i : Fin 3, HasWeakDivOn Ω (θ0Tilde i) 0) ∧
      ∀ (i : Fin 3) (w curlw : Euclid3 → Vec3C), MemH0CurlOn Ω w curlw →
        (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ0Tilde i ξ⟫_ℂ) =
          ∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪curlw ξ, (2 : ℂ) • basisVec3C i⟫_ℂ := Iff.rfl

/-- Regularized weak magnetostatic variational problem in $\mathbf{H}_0(\mathrm{curl}, \Omega)$
with parameter $\varepsilon$ (`mptnumanalpaperv8.tex`, Appendix B lines 1621–1632). -/
def IsMPTRegMagnetostaticWeakSol (B Ω : Set Euclid3) (μr ε : ℝ)
    (θ0Tildeε curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C) : Prop :=
  (∀ i : Fin 3, MemH0CurlOn Ω (θ0Tildeε i) (curlθ0Tildeε i)) ∧
  ∀ (i : Fin 3) (w curlw : Euclid3 → Vec3C), MemH0CurlOn Ω w curlw →
    (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ0Tildeε i ξ⟫_ℂ) +
      (ε : ℂ) * (∫ ξ in Ω, ⟪w ξ, θ0Tildeε i ξ⟫_ℂ) =
      ∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪curlw ξ, (2 : ℂ) • basisVec3C i⟫_ℂ

/-- Unfolding characterization of `IsMPTRegMagnetostaticWeakSol`. -/
@[grind =]
lemma isMPTRegMagnetostaticWeakSol_iff {B Ω : Set Euclid3} {μr ε : ℝ}
    {θ0Tildeε curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C} :
    IsMPTRegMagnetostaticWeakSol B Ω μr ε θ0Tildeε curlθ0Tildeε ↔
      (∀ i : Fin 3, MemH0CurlOn Ω (θ0Tildeε i) (curlθ0Tildeε i)) ∧
      ∀ (i : Fin 3) (w curlw : Euclid3 → Vec3C), MemH0CurlOn Ω w curlw →
        (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, curlθ0Tildeε i ξ⟫_ℂ) +
          (ε : ℂ) * (∫ ξ in Ω, ⟪w ξ, θ0Tildeε i ξ⟫_ℂ) =
          ∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪curlw ξ, (2 : ℂ) • basisVec3C i⟫_ℂ := Iff.rfl

/-- Non-vacuous exact zero witness for `IsMPTMagnetostaticWeakSol` at $\mu_r = 1$. -/
theorem isMPTMagnetostaticWeakSol_zero_of_mu_one (B Ω : Set Euclid3) :
    IsMPTMagnetostaticWeakSol B Ω 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  refine ⟨fun _ ↦ ⟨MemLp.zero, MemLp.zero, fun _ _ ↦ by simp⟩,
    fun _ ↦ ⟨?_, ?_, fun _ _ ↦ by simp⟩, fun _ _ _ _ ↦ by simp⟩
  · simpa using (locallyIntegrableOn_const (0 : Vec3C) :
      LocallyIntegrableOn (fun _ ↦ (0 : Vec3C)) Ω volume)
  · exact (locallyIntegrableOn_const (0 : ℂ) : LocallyIntegrableOn (fun _ ↦ (0 : ℂ)) Ω volume)

/-- Non-vacuous exact zero witness for `IsMPTRegMagnetostaticWeakSol` at $\mu_r = 1$ for any
$\varepsilon \in \mathbb{R}$. -/
theorem isMPTRegMagnetostaticWeakSol_zero_of_mu_one (B Ω : Set Euclid3) (ε : ℝ) :
    IsMPTRegMagnetostaticWeakSol B Ω 1 ε (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  refine ⟨fun _ ↦ ⟨MemLp.zero, MemLp.zero, fun _ _ ↦ by simp⟩, fun _ _ _ _ ↦ by simp⟩

/-! ### Alternative MPT Tensor Splitting (Appendix B, `mptnumanalpaperv8.tex:1614–1619`) -/

/-- Alternative magnetostatic $3 \times 3$ tensor splitting
$(\mathcal{N}^0_{\mathrm{alt}})_{ij} = \frac{\alpha^3}{2} \int_B (1 - \mu_r^{-1})
\mathrm{Re}\langle \mathbf{e}_i, \nabla \times \boldsymbol{\theta}_j^{(0)} \rangle$
(`mptnumanalpaperv8.tex`, Appendix B, line 1616). -/
def mptN0AltMatrix (B : Set Euclid3) (α μr : ℝ)
    (curlθ0 : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (α ^ 3 / 2) * ∫ ξ in B, (1 - μr⁻¹) * RCLike.re ⟪basisVec3C i, curlθ0 j ξ⟫_ℂ

/-- Explicit matrix representation of `mptN0AltMatrix`. -/
lemma mptN0AltMatrix_def (B : Set Euclid3) (α μr : ℝ)
    (curlθ0 : Fin 3 → Euclid3 → Vec3C) :
    mptN0AltMatrix B α μr curlθ0 = Matrix.of fun i j ↦
      (α ^ 3 / 2) * ∫ ξ in B, (1 - μr⁻¹) * RCLike.re ⟪basisVec3C i, curlθ0 j ξ⟫_ℂ := by
  rw [mptN0AltMatrix]

/-- Entrywise evaluation of `mptN0AltMatrix`. -/
@[simp, grind =]
lemma mptN0AltMatrix_apply (B : Set Euclid3) (α μr : ℝ)
    (curlθ0 : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    mptN0AltMatrix B α μr curlθ0 i j =
      (α ^ 3 / 2) * ∫ ξ in B, (1 - μr⁻¹) * RCLike.re ⟪basisVec3C i, curlθ0 j ξ⟫_ℂ := by
  rw [mptN0AltMatrix_def, Matrix.of_apply]

/-- Complex eddy-current coupling tensor $\mathcal{C}^{\sigma_*}$ (`mptnumanalpaperv8.tex`,
Appendix B, line 1617):
$(\mathcal{C}^{\sigma_*})_{ij} = -\frac{\mathrm{i} \nu \alpha^3}{4} \int_B
\langle \mathbf{e}_i, \boldsymbol{\xi} \times (\boldsymbol{\theta}_j^{(0)} +
\boldsymbol{\theta}_j^{(1)}) \rangle_{\mathbb{C}^3}$. -/
def mptCsigmaMatrix (B : Set Euclid3) (α ν : ℝ)
    (θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    -(Complex.I * (ν : ℂ) * ((α ^ 3 / 4 : ℝ) : ℂ)) *
      ∫ ξ in B, ⟪basisVec3C i,
        crossVec3C (realToVec3C ξ) (theta0Total θ0Tilde j ξ + θ1 j ξ)⟫_ℂ

/-- Explicit matrix representation of `mptCsigmaMatrix`. -/
lemma mptCsigmaMatrix_def (B : Set Euclid3) (α ν : ℝ)
    (θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C) :
    mptCsigmaMatrix B α ν θ0Tilde θ1 = Matrix.of fun i j ↦
      -(Complex.I * (ν : ℂ) * ((α ^ 3 / 4 : ℝ) : ℂ)) *
        ∫ ξ in B, ⟪basisVec3C i,
          crossVec3C (realToVec3C ξ) (theta0Total θ0Tilde j ξ + θ1 j ξ)⟫_ℂ := by
  rw [mptCsigmaMatrix]

/-- Entrywise evaluation of `mptCsigmaMatrix`. -/
@[simp, grind =]
lemma mptCsigmaMatrix_apply (B : Set Euclid3) (α ν : ℝ)
    (θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    mptCsigmaMatrix B α ν θ0Tilde θ1 i j =
      -(Complex.I * (ν : ℂ) * ((α ^ 3 / 4 : ℝ) : ℂ)) *
        ∫ ξ in B, ⟪basisVec3C i,
          crossVec3C (realToVec3C ξ) (theta0Total θ0Tilde j ξ + θ1 j ξ)⟫_ℂ := by
  rw [mptCsigmaMatrix_def, Matrix.of_apply]

/-- Complex magnetic-contrast eddy-current tensor $\mathcal{N}^{\sigma_*}$ with the repaired
coefficient $+\alpha^3 / 2$ (correcting printed $-\alpha^3 / 4$ in `mptnumanalpaperv8.tex`,
Appendix B, line 1618):
$(\mathcal{N}^{\sigma_*})_{ij} = \frac{\alpha^3}{2} \int_B (1 - \mu_r^{-1})
\langle \mathbf{e}_i, \nabla \times \boldsymbol{\theta}_j^{(1)} \rangle_{\mathbb{C}^3}$. -/
def mptNsigmaMatrix (B : Set Euclid3) (α μr : ℝ)
    (curlθ1 : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    ((α ^ 3 / 2 : ℝ) : ℂ) * ∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪basisVec3C i, curlθ1 j ξ⟫_ℂ

/-- Explicit matrix representation of `mptNsigmaMatrix`. -/
lemma mptNsigmaMatrix_def (B : Set Euclid3) (α μr : ℝ)
    (curlθ1 : Fin 3 → Euclid3 → Vec3C) :
    mptNsigmaMatrix B α μr curlθ1 = Matrix.of fun i j ↦
      ((α ^ 3 / 2 : ℝ) : ℂ) *
        ∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪basisVec3C i, curlθ1 j ξ⟫_ℂ := by
  rw [mptNsigmaMatrix]

/-- Entrywise evaluation of `mptNsigmaMatrix`. -/
@[simp, grind =]
lemma mptNsigmaMatrix_apply (B : Set Euclid3) (α μr : ℝ)
    (curlθ1 : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    mptNsigmaMatrix B α μr curlθ1 i j =
      ((α ^ 3 / 2 : ℝ) : ℂ) *
        ∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪basisVec3C i, curlθ1 j ξ⟫_ℂ := by
  rw [mptNsigmaMatrix_def, Matrix.of_apply]

/-- Printed version of $\mathcal{N}^{\sigma_*}$ in Appendix B (`mptnumanalpaperv8.tex`,
line 1618), which carries the erroneous coefficient $-\alpha^3 / 4$ in place of $+\alpha^3 / 2$. -/
def mptNsigmaMatrixPrinted (B : Set Euclid3) (α μr : ℝ)
    (curlθ1 : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    -((α ^ 3 / 4 : ℝ) : ℂ) * ∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪basisVec3C i, curlθ1 j ξ⟫_ℂ

/-- Entrywise evaluation of `mptNsigmaMatrixPrinted`. -/
@[simp, grind =]
lemma mptNsigmaMatrixPrinted_apply (B : Set Euclid3) (α μr : ℝ)
    (curlθ1 : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    mptNsigmaMatrixPrinted B α μr curlθ1 i j =
      -((α ^ 3 / 4 : ℝ) : ℂ) * ∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪basisVec3C i, curlθ1 j ξ⟫_ℂ := by
  rw [mptNsigmaMatrixPrinted, Matrix.of_apply]

private lemma memLp_integrable_inner {S : Set Euclid3} {f g : Euclid3 → Vec3C}
    (hf : MemLp f 2 (volume.restrict S)) (hg : MemLp g 2 (volume.restrict S)) :
    Integrable (fun ξ ↦ ⟪f ξ, g ξ⟫_ℂ) (volume.restrict S) :=
  MemLp.integrable_inner hf hg

private lemma re_integral_mul_eq_integral_re {S : Set Euclid3} (c : ℝ)
    {f g : Euclid3 → Vec3C} (hf : MemLp f 2 (volume.restrict S))
    (hg : MemLp g 2 (volume.restrict S)) :
    (∫ ξ in S, (c : ℂ) * ⟪f ξ, g ξ⟫_ℂ).re = ∫ ξ in S, c * RCLike.re ⟪f ξ, g ξ⟫_ℂ := by
  have hcomm := (Complex.reCLM.integral_comp_comm
    ((memLp_integrable_inner hf hg).const_mul (c : ℂ))).symm
  simp only [Complex.reCLM_apply] at hcomm
  exact hcomm.trans (integral_congr_ae (.of_forall fun _ ↦ by simp))

private lemma re_integral_inv_perm_mul {B Ω : Set Euclid3} (hB : MeasurableSet B) {μr : ℝ}
    (hμr : 0 < μr) {f g : Euclid3 → Vec3C} (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) :
    (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪f ξ, g ξ⟫_ℂ).re =
      ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪f ξ, g ξ⟫_ℂ := by
  have hint : Integrable (fun ξ ↦ ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪f ξ, g ξ⟫_ℂ)
      (volume.restrict Ω) :=
    (memLp_integrable_inner hf hg).bdd_mul (c := max 1 μr⁻¹)
      ((Complex.continuous_ofReal.measurable.comp (measurable_piecewisePermeability hB μr)).inv
        |>.aestronglyMeasurable)
      (.of_forall fun ξ ↦ by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (piecewisePermeability_pos B hμr ξ)]
        exact inv_piecewisePermeability_le_max B μr ξ)
  simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint).symm.trans
    (integral_congr_ae (.of_forall fun _ ↦ by simp))

private lemma re_inner_comm (u v : Vec3C) : RCLike.re ⟪u, v⟫_ℂ = RCLike.re ⟪v, u⟫_ℂ := by
  rw [← inner_conj_symm v u, RCLike.conj_re]

/-- Exact magnetostatic weak-form penalty identity (repaired Appendix B lines 1645–1648, using
tilded perturbations $\tilde{\boldsymbol{\theta}}^{(0),\varepsilon}$ and general indices
`(i, j)`):
$(\mathcal{N}^0_{\mathrm{alt}}(\boldsymbol{\theta}^{(0),\varepsilon}))_{ij} =
(\mathcal{N}^{0,\varepsilon})_{ij} + \frac{\alpha^3 \varepsilon}{4} \int_\Omega
\mathrm{Re}\langle \tilde{\boldsymbol{\theta}}_i^{(0),\varepsilon},
\tilde{\boldsymbol{\theta}}_j^{(0),\varepsilon} \rangle_{\mathbb{C}^3}$. -/
theorem mptN0AltMatrix_eq_mptN0Matrix_add_penalty {B Ω : Set Euclid3}
    (hB : MeasurableSet B) (hsub : B ⊆ Ω) (hbddB : Bornology.IsBounded B)
    {α μr ε : ℝ} (hμr : 0 < μr) {θ0Tildeε curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C}
    (hreg : IsMPTRegMagnetostaticWeakSol B Ω μr ε θ0Tildeε curlθ0Tildeε) (i j : Fin 3) :
    mptN0AltMatrix B α μr
        (fun k ξ ↦ curlθ0Tildeε k ξ + (2 : ℂ) • basisVec3C k) i j =
      mptN0Matrix B Ω α μr curlθ0Tildeε i j +
        (α ^ 3 * ε / 4) * ∫ ξ in Ω, RCLike.re ⟪θ0Tildeε i ξ, θ0Tildeε j ξ⟫_ℂ := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict_of_isBounded hbddB
  have hc0jB := (hreg.1 j).2.1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hbiB : MemLp (fun _ : Euclid3 ↦ basisVec3C i) 2 (volume.restrict B) :=
    memLp_two_of_continuous_on_bounded hbddB continuous_const
  have h2biB : MemLp (fun _ : Euclid3 ↦ (2 : ℂ) • basisVec3C i) 2 (volume.restrict B) :=
    memLp_two_of_continuous_on_bounded hbddB continuous_const
  have htest := congrArg Complex.re (hreg.2 i (θ0Tildeε j) (curlθ0Tildeε j) (hreg.1 j))
  have hre1 : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
      ⟪curlθ0Tildeε j ξ, curlθ0Tildeε i ξ⟫_ℂ).re =
      ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ *
        RCLike.re ⟪curlθ0Tildeε i ξ, curlθ0Tildeε j ξ⟫_ℂ :=
    (re_integral_inv_perm_mul hB hμr (hreg.1 j).2.1 (hreg.1 i).2.1).trans
      (integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [re_inner_comm]))
  have hre2 : ((ε : ℂ) * ∫ ξ in Ω, ⟪θ0Tildeε j ξ, θ0Tildeε i ξ⟫_ℂ).re =
      ε * ∫ ξ in Ω, RCLike.re ⟪θ0Tildeε i ξ, θ0Tildeε j ξ⟫_ℂ := by
    rw [Complex.re_ofReal_mul]; congr 1
    exact ((Complex.reCLM.integral_comp_comm
      (memLp_integrable_inner (hreg.1 j).1 (hreg.1 i).1)).symm).trans
      (integral_congr_ae (.of_forall fun ξ ↦ by
        simp only [Complex.reCLM_apply]; rw [← RCLike.re_eq_complex_re, re_inner_comm]))
  have hre_rhs : (∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) *
      ⟪curlθ0Tildeε j ξ, (2 : ℂ) • basisVec3C i⟫_ℂ).re =
      2 * ∫ ξ in B, (1 - μr⁻¹) * RCLike.re ⟪basisVec3C i, curlθ0Tildeε j ξ⟫_ℂ := by
    rw [re_integral_mul_eq_integral_re (1 - μr⁻¹) hc0jB h2biB, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [re_inner_comm (curlθ0Tildeε j ξ), inner_smul_left, Complex.conj_ofNat,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, RCLike.re_eq_complex_re,
      Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re]; ring
  rw [Complex.add_re, hre1, hre2, hre_rhs] at htest
  rw [mptN0AltMatrix_apply, mptN0Matrix_apply]
  have hsplit_alt :
      (∫ ξ in B, (1 - μr⁻¹) *
        RCLike.re ⟪basisVec3C i, curlθ0Tildeε j ξ + (2 : ℂ) • basisVec3C j⟫_ℂ) =
      (∫ ξ in B, (1 - μr⁻¹) * RCLike.re ⟪basisVec3C i, curlθ0Tildeε j ξ⟫_ℂ) +
      (2 * if i = j then ∫ _ in B, (1 - μr⁻¹) else 0) := by
    have hi1 : Integrable (fun ξ ↦ (1 - μr⁻¹) * RCLike.re ⟪basisVec3C i, curlθ0Tildeε j ξ⟫_ℂ)
        (volume.restrict B) :=
      ((RCLike.reCLM (K := ℂ)).integrable_comp (memLp_integrable_inner hbiB hc0jB)).const_mul _
    rw [show (fun ξ ↦ (1 - μr⁻¹) *
            RCLike.re ⟪basisVec3C i, curlθ0Tildeε j ξ + (2 : ℂ) • basisVec3C j⟫_ℂ) =
        fun ξ ↦ (1 - μr⁻¹) * RCLike.re ⟪basisVec3C i, curlθ0Tildeε j ξ⟫_ℂ +
          (1 - μr⁻¹) * RCLike.re ⟪basisVec3C i, (2 : ℂ) • basisVec3C j⟫_ℂ from
        funext fun ξ ↦ by rw [inner_add_right, map_add (RCLike.re (K := ℂ))]; ring,
      integral_add hi1 (integrable_const _)]
    congr 1
    rw [show (fun _ : Euclid3 ↦ (1 - μr⁻¹) * RCLike.re ⟪basisVec3C i, (2 : ℂ) • basisVec3C j⟫_ℂ) =
        fun _ : Euclid3 ↦ 2 * ((if i = j then (1 : ℝ) else 0) * (1 - μr⁻¹)) from funext fun _ ↦ by
      rw [inner_smul_right, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, RCLike.re_eq_complex_re,
        Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re, re_inner_basisVec3C]; ring]
    by_cases hij : i = j <;> simp [hij]; ring
  rw [hsplit_alt]; linear_combination (α ^ 3 / 4) * htest.symm

/-- Exact equivalence $\mathcal{N}^0_{\mathrm{alt}}(\boldsymbol{\theta}^{(0)}) =
\mathcal{N}^0(\tilde{\boldsymbol{\theta}}^{(0)})$ at $\varepsilon = 0$ for unregularized
magnetostatic weak solutions (`mptnumanalpaperv8.tex`, line 1616 vs. line 721). -/
theorem mptN0AltMatrix_eq_mptN0Matrix {B Ω : Set Euclid3}
    (hB : MeasurableSet B) (hsub : B ⊆ Ω) (hbddB : Bornology.IsBounded B)
    {α μr : ℝ} (hμr : 0 < μr) {θ0Tilde curlθ0Tilde : Fin 3 → Euclid3 → Vec3C}
    (hsol : IsMPTMagnetostaticWeakSol B Ω μr θ0Tilde curlθ0Tilde) :
    mptN0AltMatrix B α μr (fun k ξ ↦ curlθ0Tilde k ξ + (2 : ℂ) • basisVec3C k) =
      mptN0Matrix B Ω α μr curlθ0Tilde := by
  have hreg : IsMPTRegMagnetostaticWeakSol B Ω μr 0 θ0Tilde curlθ0Tilde :=
    ⟨hsol.1, fun i w curlw hw ↦ by simpa using hsol.2.2 i w curlw hw⟩
  ext i j
  simpa using mptN0AltMatrix_eq_mptN0Matrix_add_penalty hB hsub hbddB hμr hreg i j

private lemma complex_integral_conj_symm {S : Set Euclid3} {f g : Euclid3 → Vec3C} :
    ∫ ξ in S, ⟪f ξ, g ξ⟫_ℂ = star (∫ ξ in S, ⟪g ξ, f ξ⟫_ℂ) := by
  rw [show (fun ξ ↦ ⟪f ξ, g ξ⟫_ℂ) = fun ξ ↦ starRingEnd ℂ ⟪g ξ, f ξ⟫_ℂ from
      funext fun ξ ↦ (inner_conj_symm (f ξ) (g ξ)).symm, integral_conj, ← Complex.star_def]

private lemma complex_integral_inv_perm_conj_symm {B Ω : Set Euclid3}
    {μr : ℝ} {f g : Euclid3 → Vec3C} :
    ∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪f ξ, g ξ⟫_ℂ =
      star (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪g ξ, f ξ⟫_ℂ) := by
  rw [show (fun ξ ↦ ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪f ξ, g ξ⟫_ℂ) =
      fun ξ ↦ starRingEnd ℂ (((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪g ξ, f ξ⟫_ℂ) from
      funext fun ξ ↦ by
        rw [map_mul, map_inv₀, Complex.conj_ofReal, inner_conj_symm (f ξ) (g ξ)],
    integral_conj, ← Complex.star_def]

private def conjVec3C (v : Vec3C) : Vec3C := WithLp.toLp 2 fun k ↦ star (v k)

private lemma conjVec3C_apply (v : Vec3C) (k : Fin 3) : conjVec3C v k = star (v k) := rfl

private lemma conjVec3C_conjVec3C (v : Vec3C) : conjVec3C (conjVec3C v) = v := by
  ext k; simp [conjVec3C_apply]

private lemma norm_conjVec3C (v : Vec3C) : ‖conjVec3C v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [conjVec3C_apply]

private lemma inner_conjVec3C_left (u v : Vec3C) : ⟪conjVec3C u, v⟫_ℂ = ⟪conjVec3C v, u⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [conjVec3C_apply, RCLike.inner_apply, ← Complex.star_def, star_star]; ring

private lemma inner_conjVec3C_both (u v : Vec3C) :
    ⟪conjVec3C u, conjVec3C v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [conjVec3C_apply, RCLike.inner_apply, ← Complex.star_def, star_mul', star_star]

private lemma re_inner_sub_re_inner_conjVec3C (v : Vec3C) :
    RCLike.re ⟪v, v⟫_ℂ - RCLike.re ⟪v, conjVec3C v⟫_ℂ = (1 / 2 : ℝ) * ‖v - conjVec3C v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, PiLp.inner_apply, map_sum, map_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [PiLp.sub_apply, conjVec3C_apply, RCLike.inner_apply, RCLike.re_eq_complex_re,
    Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma conjVec3C_add (u v : Vec3C) : conjVec3C (u + v) = conjVec3C u + conjVec3C v := by
  ext k; simp [conjVec3C_apply]

private lemma conjVec3C_two_smul_basisVec3C (i : Fin 3) :
    conjVec3C ((2 : ℂ) • basisVec3C i) = (2 : ℂ) • basisVec3C i := by
  ext k; by_cases h : k = i <;> simp [conjVec3C_apply, basisVec3C_apply, h]

private lemma conjVec3C_coordCrossField (i : Fin 3) (ξ : Euclid3) :
    conjVec3C (coordCrossField i ξ) = coordCrossField i ξ := by
  ext k; fin_cases i <;> fin_cases k <;> simp [conjVec3C_apply, coordCrossField_apply_coord]

private lemma contDiff_conjVec3C : ContDiff ℝ ∞ conjVec3C :=
  contDiff_piLp' 2 fun k ↦
    Complex.conjCLE.contDiff.comp
      (((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff)

private lemma partialDerivComplex_star {ψ : Euclid3 → ℂ} (hψ : ContDiff ℝ ∞ ψ) (j : Fin 3)
    (x : Euclid3) :
    partialDerivComplex j (fun y ↦ star (ψ y)) x = star (partialDerivComplex j ψ x) := by
  rw [partialDerivComplex_apply, partialDerivComplex_apply]
  have hd : HasFDerivAt (fun y ↦ Complex.conjCLE (ψ y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ ψ x)) x :=
    Complex.conjCLE.hasFDerivAt.comp x (hψ.differentiable (by simp) x).hasFDerivAt
  rw [show (fun y ↦ star (ψ y)) = fun y ↦ Complex.conjCLE (ψ y) from funext fun _ ↦ by simp,
    hd.fderiv]; simp

private lemma classicalCurlVec3C_conj {Φ : Euclid3 → Vec3C} (hΦ : ContDiff ℝ ∞ Φ) (ξ : Euclid3) :
    classicalCurlVec3C (fun y ↦ conjVec3C (Φ y)) ξ = conjVec3C (classicalCurlVec3C Φ ξ) := by
  have hcomp (k : Fin 3) : ContDiff ℝ ∞ (fun y ↦ Φ y k) :=
    (((EuclideanSpace.proj k : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp hΦ
  ext m; fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, classicalCurlVec3C_apply_zero,
      classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, conjVec3C_apply,
      partialDerivComplex_star (hcomp _), star_sub]

private lemma memLp_conjVec3C {S : Set Euclid3} {u : Euclid3 → Vec3C}
    (hu : MemLp u 2 (volume.restrict S)) :
    MemLp (fun ξ ↦ conjVec3C (u ξ)) 2 (volume.restrict S) :=
  hu.mono (contDiff_conjVec3C.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (.of_forall fun ξ ↦ (norm_conjVec3C (u ξ)).le)

private lemma memH0CurlOn_conj {Ω : Set Euclid3} {u w : Euclid3 → Vec3C}
    (h : MemH0CurlOn Ω u w) :
    MemH0CurlOn Ω (fun ξ ↦ conjVec3C (u ξ)) (fun ξ ↦ conjVec3C (w ξ)) := by
  refine ⟨memLp_conjVec3C h.1, memLp_conjVec3C h.2.1, fun Φ hΦ ↦ ?_⟩
  have hs := congrArg star (h.2.2 (fun y ↦ conjVec3C (Φ y)) (contDiff_conjVec3C.comp hΦ))
  simp only [Complex.star_def, ← integral_conj] at hs
  refine (integral_congr_ae (.of_forall fun ξ ↦ ?_)).trans
    (hs.trans (integral_congr_ae (.of_forall fun ξ ↦ ?_)))
  · dsimp only
    rw [classicalCurlVec3C_conj hΦ ξ, ← Complex.star_def, ← inner_conjVec3C_both,
      conjVec3C_conjVec3C]
  · dsimp only; rw [← Complex.star_def, ← inner_conjVec3C_both, conjVec3C_conjVec3C]

private lemma ae_conjVec3C_eq_of_isMPTRegMagnetostaticWeakSol {B Ω : Set Euclid3}
    (hB : MeasurableSet B) {μr ε : ℝ} (hμr : 0 < μr) (hε : 0 < ε)
    {θ0Tildeε curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C}
    (hreg0 : IsMPTRegMagnetostaticWeakSol B Ω μr ε θ0Tildeε curlθ0Tildeε) (i : Fin 3) :
    ∀ᵐ ξ ∂volume.restrict Ω, conjVec3C (θ0Tildeε i ξ) = θ0Tildeε i ξ := by
  let u := θ0Tildeε i; let cu := curlθ0Tildeε i
  let uc := fun ξ ↦ conjVec3C (u ξ); let cuc := fun ξ ↦ conjVec3C (cu ξ)
  have hu := (hreg0.1 i).1; have hcu := (hreg0.1 i).2.1
  have huc := memLp_conjVec3C hu; have hcuc := memLp_conjVec3C hcu
  have h1 := hreg0.2 i u cu (hreg0.1 i)
  have h2s := congrArg star (hreg0.2 i uc cuc (memH0CurlOn_conj (hreg0.1 i)))
  have hLstar : star (∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪cuc ξ, (2 : ℂ) • basisVec3C i⟫_ℂ) =
      ∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪cu ξ, (2 : ℂ) • basisVec3C i⟫_ℂ := by
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, ← inner_conjVec3C_both,
      conjVec3C_two_smul_basisVec3C, conjVec3C_conjVec3C]
  rw [star_add, star_mul, mul_comm _ (star (ε : ℂ)), ← complex_integral_inv_perm_conj_symm,
    ← complex_integral_conj_symm, congrFun Complex.star_def (ε : ℂ), Complex.conj_ofReal,
    hLstar] at h2s
  have hre := congrArg Complex.re (h1.trans h2s.symm)
  have hcomm (f g : Euclid3 → Vec3C) (hf : MemLp f 2 (volume.restrict Ω))
      (hg : MemLp g 2 (volume.restrict Ω)) :
      (∫ ξ in Ω, ⟪f ξ, g ξ⟫_ℂ).re = ∫ ξ in Ω, RCLike.re ⟪f ξ, g ξ⟫_ℂ := by
    simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm
      (memLp_integrable_inner hf hg)).symm
  rw [Complex.add_re, Complex.add_re, re_integral_inv_perm_mul hB hμr hcu hcu,
    re_integral_inv_perm_mul hB hμr hcu hcuc, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    hcomm u u hu hu, hcomm u uc hu huc] at hre
  have hint_c (g : Euclid3 → Vec3C) (hg : MemLp g 2 (volume.restrict Ω)) :
      Integrable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪cu ξ, g ξ⟫_ℂ)
        (volume.restrict Ω) :=
    ((RCLike.reCLM (K := ℂ)).integrable_comp (memLp_integrable_inner hcu hg)).bdd_mul
      (c := max 1 μr⁻¹) ((measurable_piecewisePermeability hB μr).inv).aestronglyMeasurable
      (.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (inv_piecewisePermeability_pos B hμr ξ)]
        exact inv_piecewisePermeability_le_max B μr ξ)
  have hint_u (g : Euclid3 → Vec3C) (hg : MemLp g 2 (volume.restrict Ω)) :
      Integrable (fun ξ ↦ RCLike.re ⟪u ξ, g ξ⟫_ℂ) (volume.restrict Ω) :=
    (RCLike.reCLM (K := ℂ)).integrable_comp (memLp_integrable_inner hu hg)
  have hsub_c : (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪cu ξ, cu ξ⟫_ℂ) -
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪cu ξ, cuc ξ⟫_ℂ) =
      ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * ((1 / 2 : ℝ) * ‖cu ξ - cuc ξ‖ ^ 2) :=
    (integral_sub (hint_c cu hcu) (hint_c cuc hcuc)).symm.trans
      (integral_congr_ae (.of_forall fun ξ ↦ by
        dsimp only; rw [← mul_sub, re_inner_sub_re_inner_conjVec3C]))
  have hsub_u : (∫ ξ in Ω, RCLike.re ⟪u ξ, u ξ⟫_ℂ) - (∫ ξ in Ω, RCLike.re ⟪u ξ, uc ξ⟫_ℂ) =
      (1 / 2 : ℝ) * ∫ ξ in Ω, ‖u ξ - uc ξ‖ ^ 2 := by
    rw [← integral_sub (hint_u u hu) (hint_u uc huc), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ξ ↦ re_inner_sub_re_inner_conjVec3C (u ξ))
  have hc_nn : 0 ≤ ∫ ξ in Ω,
      (piecewisePermeability B μr ξ)⁻¹ * ((1 / 2 : ℝ) * ‖cu ξ - cuc ξ‖ ^ 2) :=
    integral_nonneg fun ξ ↦ mul_nonneg (inv_piecewisePermeability_pos B hμr ξ).le (by positivity)
  have hu_nn : 0 ≤ ∫ ξ in Ω, ‖u ξ - uc ξ‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hu_int0 : ∫ ξ in Ω, ‖u ξ - uc ξ‖ ^ 2 = 0 := by nlinarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    ((hu.sub huc).integrable_norm_pow two_ne_zero)).mp hu_int0] with ξ hξ
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hξ))).symm

private lemma im_eq_zero_of_eq_star_add_I_mul_star {x y : ℂ}
    (h : x + Complex.I * y = star x + Complex.I * star y) : x.im = 0 ∧ y.im = 0 := by
  have hre := congrArg Complex.re h; have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at hre him
  constructor <;> linarith

private lemma integral_cross_theta0Total_add {B : Set Euclid3} (hbddB : Bornology.IsBounded B)
    {θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C} {j : Fin 3}
    (h0j : MemLp (theta0Total θ0Tilde j) 2 (volume.restrict B))
    (h1j : MemLp (θ1 j) 2 (volume.restrict B)) (i : Fin 3) :
    (∫ ξ in B, ⟪basisVec3C i,
        crossVec3C (realToVec3C ξ) (theta0Total θ0Tilde j ξ + θ1 j ξ)⟫_ℂ) =
      (∫ ξ in B, ⟪coordCrossField i ξ, θ1 j ξ⟫_ℂ) +
        (∫ ξ in B, ⟪coordCrossField i ξ, theta0Total θ0Tilde j ξ⟫_ℂ) := by
  have hccB := memLp_two_of_continuous_on_bounded hbddB (contDiff_coordCrossField i).continuous
  rw [show (fun ξ ↦ ⟪basisVec3C i,
          crossVec3C (realToVec3C ξ) (theta0Total θ0Tilde j ξ + θ1 j ξ)⟫_ℂ) =
      fun ξ ↦ ⟪coordCrossField i ξ, θ1 j ξ⟫_ℂ +
        ⟪coordCrossField i ξ, theta0Total θ0Tilde j ξ⟫_ℂ from
      funext fun ξ ↦ by rw [← inner_coordCrossField_eq, inner_add_right, add_comm],
    integral_add (memLp_integrable_inner hccB h1j) (memLp_integrable_inner hccB h0j)]

private lemma mpt_complex_split_hermitian {B Ω : Set Euclid3}
    (hsub : B ⊆ Ω) (hbddB : Bornology.IsBounded B) {μr ν ε : ℝ}
    {θ0Tildeε curlθ0Tildeε θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C}
    (hreg0 : IsMPTRegMagnetostaticWeakSol B Ω μr ε θ0Tildeε curlθ0Tildeε)
    (hreg1 : IsMPTRegEddyWeakSol B Ω μr ν ε θ0Tildeε θ1ε curlθ1ε) (i j : Fin 3) :
    (2 : ℂ) * (∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪basisVec3C i, curlθ1ε j ξ⟫_ℂ) +
      Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪basisVec3C i,
        crossVec3C (realToVec3C ξ) (theta0Total θ0Tildeε j ξ + θ1ε j ξ)⟫_ℂ) +
      (ε : ℂ) * ((∫ ξ in (Ω \ closure B), ⟪θ0Tildeε i ξ, θ1ε j ξ⟫_ℂ) -
        (∫ ξ in Ω, ⟪θ0Tildeε i ξ, θ1ε j ξ⟫_ℂ)) =
    -((∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlθ1ε i ξ, curlθ1ε j ξ⟫_ℂ) +
        (ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪θ1ε i ξ, θ1ε j ξ⟫_ℂ)) +
      Complex.I * ((ν : ℂ) * ∫ ξ in B,
        ⟪theta0Total θ0Tildeε i ξ + θ1ε i ξ, theta0Total θ0Tildeε j ξ + θ1ε j ξ⟫_ℂ) := by
  have hreg1' := isMPTRegEddyWeakSol_iff.mp hreg1
  have h1iB := (hreg1'.1 i).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1jB := (hreg1'.1 j).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h0tildeB := (hreg0.1 i).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hccB := memLp_two_of_continuous_on_bounded hbddB (contDiff_coordCrossField i).continuous
  have h0iB : MemLp (theta0Total θ0Tildeε i) 2 (volume.restrict B) := by
    rw [show theta0Total θ0Tildeε i = θ0Tildeε i + coordCrossField i from
      funext (theta0Total_apply θ0Tildeε i)]
    exact h0tildeB.add hccB
  have h0jB : MemLp (theta0Total θ0Tildeε j) 2 (volume.restrict B) := by
    rw [show theta0Total θ0Tildeε j = θ0Tildeε j + coordCrossField j from
      funext (theta0Total_apply θ0Tildeε j)]
    exact ((hreg0.1 j).1.mono_measure (Measure.restrict_mono hsub le_rfl)).add
      (memLp_two_of_continuous_on_bounded hbddB (contDiff_coordCrossField j).continuous)
  have ht1a := hreg1'.2 j (θ1ε i) (curlθ1ε i) (hreg1'.1 i)
  have ht1b := hreg1'.2 j (θ0Tildeε i) (curlθ0Tildeε i) (hreg0.1 i)
  have hht0_star : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
        ⟪curlθ0Tildeε i ξ, curlθ1ε j ξ⟫_ℂ) +
      (ε : ℂ) * (∫ ξ in Ω, ⟪θ0Tildeε i ξ, θ1ε j ξ⟫_ℂ) =
      (2 : ℂ) * ∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪basisVec3C i, curlθ1ε j ξ⟫_ℂ := by
    have hs := congrArg star (hreg0.2 i (θ1ε j) (curlθ1ε j) (hreg1'.1 j))
    rw [star_add, star_mul, mul_comm _ (star (ε : ℂ)), ← complex_integral_inv_perm_conj_symm,
      ← complex_integral_conj_symm, congrFun Complex.star_def (ε : ℂ), Complex.conj_ofReal] at hs
    rw [hs, Complex.star_def, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [map_mul, Complex.conj_ofReal, inner_smul_right, map_mul, Complex.conj_ofNat,
      ← inner_conj_symm (basisVec3C i) (curlθ1ε j ξ)]; ring
  have hsplit_B (f : Euclid3 → Vec3C) (hf : MemLp f 2 (volume.restrict B)) :
      (∫ ξ in B, ⟪theta0Total θ0Tildeε i ξ, f ξ⟫_ℂ) =
        (∫ ξ in B, ⟪θ0Tildeε i ξ, f ξ⟫_ℂ) + (∫ ξ in B, ⟪coordCrossField i ξ, f ξ⟫_ℂ) := by
    rw [show (fun ξ ↦ ⟪theta0Total θ0Tildeε i ξ, f ξ⟫_ℂ) =
        fun ξ ↦ ⟪θ0Tildeε i ξ, f ξ⟫_ℂ + ⟪coordCrossField i ξ, f ξ⟫_ℂ from
        funext fun ξ ↦ by rw [theta0Total_apply, inner_add_left],
      integral_add (memLp_integrable_inner h0tildeB hf) (memLp_integrable_inner hccB hf)]
  have hsplit_tot :
      (∫ ξ in B, ⟪theta0Total θ0Tildeε i ξ + θ1ε i ξ,
        theta0Total θ0Tildeε j ξ + θ1ε j ξ⟫_ℂ) =
      (∫ ξ in B, ⟪θ1ε i ξ, θ1ε j ξ⟫_ℂ) + (∫ ξ in B, ⟪θ1ε i ξ, theta0Total θ0Tildeε j ξ⟫_ℂ) +
      (∫ ξ in B, ⟪theta0Total θ0Tildeε i ξ, θ1ε j ξ⟫_ℂ) +
      (∫ ξ in B, ⟪theta0Total θ0Tildeε i ξ, theta0Total θ0Tildeε j ξ⟫_ℂ) := by
    have h1 := memLp_integrable_inner h1iB h1jB; have h2 := memLp_integrable_inner h1iB h0jB
    have h3 := memLp_integrable_inner h0iB h1jB; have h4 := memLp_integrable_inner h0iB h0jB
    have h12 : Integrable (fun ξ ↦ ⟪θ1ε i ξ, θ1ε j ξ⟫_ℂ + ⟪θ1ε i ξ, theta0Total θ0Tildeε j ξ⟫_ℂ)
        (volume.restrict B) := h1.add h2
    have h123 : Integrable (fun ξ ↦ (⟪θ1ε i ξ, θ1ε j ξ⟫_ℂ + ⟪θ1ε i ξ, theta0Total θ0Tildeε j ξ⟫_ℂ) +
        ⟪theta0Total θ0Tildeε i ξ, θ1ε j ξ⟫_ℂ) (volume.restrict B) := h12.add h3
    rw [← integral_add h1 h2, ← integral_add h12 h3, ← integral_add h123 h4]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; simp only [inner_add_left, inner_add_right]; ring
  rw [integral_cross_theta0Total_add hbddB h0jB h1jB i, hsplit_tot, hsplit_B _ h1jB,
    hsplit_B _ h0jB]
  linear_combination -hht0_star + ht1a + ht1b

private lemma mpt_complex_split_reciprocity {B Ω : Set Euclid3}
    (hB : MeasurableSet B) (hsub : B ⊆ Ω) (hbddB : Bornology.IsBounded B)
    {μr ν ε : ℝ} (hμr : 0 < μr) (hε : 0 ≤ ε)
    {θ0Tildeε curlθ0Tildeε θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C}
    (hreg0 : IsMPTRegMagnetostaticWeakSol B Ω μr ε θ0Tildeε curlθ0Tildeε)
    (hreg1 : IsMPTRegEddyWeakSol B Ω μr ν ε θ0Tildeε θ1ε curlθ1ε) (i j : Fin 3) :
    (2 : ℂ) * (∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪basisVec3C i, curlθ1ε j ξ⟫_ℂ) +
      Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪basisVec3C i,
        crossVec3C (realToVec3C ξ) (theta0Total θ0Tildeε j ξ + θ1ε j ξ)⟫_ℂ) +
      (ε : ℂ) * ((∫ ξ in (Ω \ closure B), ⟪θ0Tildeε i ξ, θ1ε j ξ⟫_ℂ) -
        (∫ ξ in Ω, ⟪θ0Tildeε i ξ, θ1ε j ξ⟫_ℂ)) =
    Complex.I * (ν : ℂ) * (∫ ξ in B,
        ⟪conjVec3C (theta0Total θ0Tildeε i ξ), theta0Total θ0Tildeε j ξ⟫_ℂ) +
      (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
        ⟪conjVec3C (curlθ1ε j ξ), curlθ1ε i ξ⟫_ℂ) -
      Complex.I * (ν : ℂ) * (∫ ξ in B, ⟪conjVec3C (θ1ε j ξ), θ1ε i ξ⟫_ℂ) +
      (ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪conjVec3C (θ1ε j ξ), θ1ε i ξ⟫_ℂ) := by
  have hreg1' := isMPTRegEddyWeakSol_iff.mp hreg1
  have h1jB := (hreg1'.1 j).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h0tildeBc := memLp_conjVec3C ((hreg0.1 i).1.mono_measure (Measure.restrict_mono hsub le_rfl))
  have hccB := memLp_two_of_continuous_on_bounded hbddB (contDiff_coordCrossField i).continuous
  have h0jB : MemLp (theta0Total θ0Tildeε j) 2 (volume.restrict B) := by
    rw [show theta0Total θ0Tildeε j = θ0Tildeε j + coordCrossField j from
      funext (theta0Total_apply θ0Tildeε j)]
    exact ((hreg0.1 j).1.mono_measure (Measure.restrict_mono hsub le_rfl)).add
      (memLp_two_of_continuous_on_bounded hbddB (contDiff_coordCrossField j).continuous)
  have he0 := hreg0.2 i (fun ξ ↦ conjVec3C (θ1ε j ξ)) (fun ξ ↦ conjVec3C (curlθ1ε j ξ))
    (memH0CurlOn_conj (hreg1'.1 j))
  have he1 := hreg1'.2 j (fun ξ ↦ conjVec3C (θ0Tildeε i ξ)) (fun ξ ↦ conjVec3C (curlθ0Tildeε i ξ))
    (memH0CurlOn_conj (hreg0.1 i))
  have he2 := hreg1'.2 i (fun ξ ↦ conjVec3C (θ1ε j ξ)) (fun ξ ↦ conjVec3C (curlθ1ε j ξ))
    (memH0CurlOn_conj (hreg1'.1 j))
  have hrhs0 : (∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) *
        ⟪conjVec3C (curlθ1ε j ξ), (2 : ℂ) • basisVec3C i⟫_ℂ) =
      (2 : ℂ) * ∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪basisVec3C i, curlθ1ε j ξ⟫_ℂ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [inner_conjVec3C_left, conjVec3C_two_smul_basisVec3C, inner_smul_left,
      Complex.conj_ofNat]; ring
  have hsplit_c (f : Euclid3 → Vec3C) (hf : MemLp f 2 (volume.restrict B)) :
      (∫ ξ in B, ⟪conjVec3C (theta0Total θ0Tildeε i ξ), f ξ⟫_ℂ) =
        (∫ ξ in B, ⟪conjVec3C (θ0Tildeε i ξ), f ξ⟫_ℂ) +
          (∫ ξ in B, ⟪coordCrossField i ξ, f ξ⟫_ℂ) := by
    rw [show (fun ξ ↦ ⟪conjVec3C (theta0Total θ0Tildeε i ξ), f ξ⟫_ℂ) =
        fun ξ ↦ ⟪conjVec3C (θ0Tildeε i ξ), f ξ⟫_ℂ + ⟪coordCrossField i ξ, f ξ⟫_ℂ from
        funext fun ξ ↦ by
          rw [theta0Total_apply, conjVec3C_add, conjVec3C_coordCrossField, inner_add_left],
      integral_add (memLp_integrable_inner h0tildeBc hf) (memLp_integrable_inner hccB hf)]
  have heps_eq :
      (ε : ℂ) * ((∫ ξ in (Ω \ closure B), ⟪θ0Tildeε i ξ, θ1ε j ξ⟫_ℂ) -
        (∫ ξ in Ω, ⟪θ0Tildeε i ξ, θ1ε j ξ⟫_ℂ)) =
      (ε : ℂ) * ((∫ ξ in (Ω \ closure B), ⟪conjVec3C (θ0Tildeε i ξ), θ1ε j ξ⟫_ℂ) -
        (∫ ξ in Ω, ⟪conjVec3C (θ0Tildeε i ξ), θ1ε j ξ⟫_ℂ)) := by
    rcases hε.eq_or_lt with rfl | hεpos
    · simp
    · have hae := ae_conjVec3C_eq_of_isMPTRegMagnetostaticWeakSol hB hμr hεpos hreg0 i
      congr 1; congr 1
      · exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset sdiff_subset hae).mono
          fun ξ hξ ↦ by dsimp only; rw [hξ])
      · exact integral_congr_ae (hae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have he0_1 : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
        ⟪conjVec3C (curlθ1ε j ξ), curlθ0Tildeε i ξ⟫_ℂ) =
      ∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
        ⟪conjVec3C (curlθ0Tildeε i ξ), curlθ1ε j ξ⟫_ℂ :=
    integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [inner_conjVec3C_left])
  have he0_2 : (∫ ξ in Ω, ⟪conjVec3C (θ1ε j ξ), θ0Tildeε i ξ⟫_ℂ) =
      ∫ ξ in Ω, ⟪conjVec3C (θ0Tildeε i ξ), θ1ε j ξ⟫_ℂ :=
    integral_congr_ae (.of_forall fun ξ ↦ inner_conjVec3C_left _ _)
  have he2_r : (∫ ξ in B, ⟪conjVec3C (θ1ε j ξ), theta0Total θ0Tildeε i ξ⟫_ℂ) =
      ∫ ξ in B, ⟪conjVec3C (theta0Total θ0Tildeε i ξ), θ1ε j ξ⟫_ℂ :=
    integral_congr_ae (.of_forall fun ξ ↦ inner_conjVec3C_left _ _)
  rw [hrhs0, he0_1, he0_2] at he0; rw [he2_r, hsplit_c _ h1jB] at he2
  rw [heps_eq, integral_cross_theta0Total_add hbddB h0jB h1jB i, hsplit_c _ h0jB]
  linear_combination -he0 + he1 - he2

/-- Exact weak-form integration-by-parts identity for the complex eddy-current splitting
$(\mathcal{N}^{\sigma_*} - \mathcal{C}^{\sigma_*})_{ij}$ (repaired Appendix B, lines 1649–1669)
on solutions of `IsMPTRegMagnetostaticWeakSol` and `IsMPTRegEddyWeakSol`:
by complex reciprocity symmetry of the weak variational problem for $\varepsilon \ge 0$,
the imaginary parts of the Hermitian curl and eddy-current pairings cancel identically, leaving
only $(\mathcal{R}^\varepsilon)_{ij} + \mathrm{i}(\mathcal{I}^\varepsilon)_{ij}$ minus the
$\varepsilon$-regularization penalty integrals on $\Omega$ and $\Omega \setminus \overline{B}$. -/
theorem mptNsigmaMatrix_sub_mptCsigmaMatrix_eq_add_penalty {B Ω : Set Euclid3}
    (hB : MeasurableSet B) (hsub : B ⊆ Ω) (hbddB : Bornology.IsBounded B)
    {α μr ν ε : ℝ} (hμr : 0 < μr) (hε : 0 ≤ ε)
    {θ0Tildeε curlθ0Tildeε θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C}
    (hreg0 : IsMPTRegMagnetostaticWeakSol B Ω μr ε θ0Tildeε curlθ0Tildeε)
    (hreg1 : IsMPTRegEddyWeakSol B Ω μr ν ε θ0Tildeε θ1ε curlθ1ε)
    (i j : Fin 3) :
    mptNsigmaMatrix B α μr curlθ1ε i j - mptCsigmaMatrix B α ν θ0Tildeε θ1ε i j =
      ((mptRMatrix B Ω α μr curlθ1ε i j : ℝ) : ℂ) +
        Complex.I * ((mptIMatrix B α ν θ0Tildeε θ1ε i j : ℝ) : ℂ) -
        ((α ^ 3 * ε / 4 : ℝ) : ℂ) * (
          ((∫ ξ in (Ω \ closure B), RCLike.re ⟪θ1ε i ξ, θ1ε j ξ⟫_ℂ : ℝ) : ℂ) +
          (∫ ξ in (Ω \ closure B), ⟪θ0Tildeε i ξ, θ1ε j ξ⟫_ℂ) -
          (∫ ξ in Ω, ⟪θ0Tildeε i ξ, θ1ε j ξ⟫_ℂ)) := by
  have hh_ij := mpt_complex_split_hermitian hsub hbddB hreg0 hreg1 i j
  have hh_ji := mpt_complex_split_hermitian hsub hbddB hreg0 hreg1 j i
  have hr_ij := mpt_complex_split_reciprocity hB hsub hbddB hμr hε hreg0 hreg1 i j
  have hr_ji := mpt_complex_split_reciprocity hB hsub hbddB hμr hε hreg0 hreg1 j i
  set X : ℂ := -((∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
      ⟪curlθ1ε i ξ, curlθ1ε j ξ⟫_ℂ) +
    (ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪θ1ε i ξ, θ1ε j ξ⟫_ℂ))
  set Y : ℂ := (ν : ℂ) * ∫ ξ in B,
    ⟪theta0Total θ0Tildeε i ξ + θ1ε i ξ, theta0Total θ0Tildeε j ξ + θ1ε j ξ⟫_ℂ
  have hX_star : -((∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
        ⟪curlθ1ε j ξ, curlθ1ε i ξ⟫_ℂ) +
      (ε : ℂ) * (∫ ξ in (Ω \ closure B), ⟪θ1ε j ξ, θ1ε i ξ⟫_ℂ)) = star X := by
    simp only [X, star_neg, star_add, star_mul, congrFun Complex.star_def (ε : ℂ),
      Complex.conj_ofReal, ← complex_integral_inv_perm_conj_symm, ← complex_integral_conj_symm]
    ring
  have hY_star : (ν : ℂ) * (∫ ξ in B,
      ⟪theta0Total θ0Tildeε j ξ + θ1ε j ξ, theta0Total θ0Tildeε i ξ + θ1ε i ξ⟫_ℂ) = star Y := by
    simp only [Y, star_mul, congrFun Complex.star_def (ν : ℂ), Complex.conj_ofReal,
      ← complex_integral_conj_symm]; ring
  have hsymm_XY : X + Complex.I * Y = star X + Complex.I * star Y := by
    have h1 : (∫ ξ in B, ⟪conjVec3C (theta0Total θ0Tildeε i ξ), theta0Total θ0Tildeε j ξ⟫_ℂ) =
        ∫ ξ in B, ⟪conjVec3C (theta0Total θ0Tildeε j ξ), theta0Total θ0Tildeε i ξ⟫_ℂ :=
      integral_congr_ae (.of_forall fun ξ ↦ inner_conjVec3C_left _ _)
    have h2 : (∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪conjVec3C (curlθ1ε j ξ), curlθ1ε i ξ⟫_ℂ) =
        ∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
          ⟪conjVec3C (curlθ1ε i ξ), curlθ1ε j ξ⟫_ℂ :=
      integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [inner_conjVec3C_left])
    have h3 : (∫ ξ in B, ⟪conjVec3C (θ1ε j ξ), θ1ε i ξ⟫_ℂ) =
        ∫ ξ in B, ⟪conjVec3C (θ1ε i ξ), θ1ε j ξ⟫_ℂ :=
      integral_congr_ae (.of_forall fun ξ ↦ inner_conjVec3C_left _ _)
    have h4 : (∫ ξ in (Ω \ closure B), ⟪conjVec3C (θ1ε j ξ), θ1ε i ξ⟫_ℂ) =
        ∫ ξ in (Ω \ closure B), ⟪conjVec3C (θ1ε i ξ), θ1ε j ξ⟫_ℂ :=
      integral_congr_ae (.of_forall fun ξ ↦ inner_conjVec3C_left _ _)
    rw [h1, h2, h3, h4] at hr_ij
    exact hh_ij.symm.trans ((hr_ij.trans hr_ji.symm).trans (hh_ji.trans (by rw [hX_star, hY_star])))
  obtain ⟨hXim, hYim⟩ := im_eq_zero_of_eq_star_add_I_mul_star hsymm_XY
  have hX_real : X = (X.re : ℂ) := by apply Complex.ext <;> simp [hXim]
  have hY_real : Y = (Y.re : ℂ) := by apply Complex.ext <;> simp [hYim]
  have hreg1' := isMPTRegEddyWeakSol_iff.mp hreg1
  have hXre : X.re =
      -(∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * RCLike.re ⟪curlθ1ε i ξ, curlθ1ε j ξ⟫_ℂ) -
        ε * ∫ ξ in (Ω \ closure B), RCLike.re ⟪θ1ε i ξ, θ1ε j ξ⟫_ℂ := by
    have hcomm : (∫ ξ in (Ω \ closure B), ⟪θ1ε i ξ, θ1ε j ξ⟫_ℂ).re =
        ∫ ξ in (Ω \ closure B), RCLike.re ⟪θ1ε i ξ, θ1ε j ξ⟫_ℂ := by
      simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm (memLp_integrable_inner
        ((hreg1'.1 i).1.mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
        ((hreg1'.1 j).1.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)))).symm
    simp only [X, Complex.neg_re, Complex.add_re, Complex.re_ofReal_mul,
      re_integral_inv_perm_mul hB hμr (hreg1'.1 i).2.1 (hreg1'.1 j).2.1, hcomm]; ring
  have hYre : Y.re = ∫ ξ in B,
      ν * RCLike.re ⟪θ1ε i ξ + theta0Total θ0Tildeε i ξ, θ1ε j ξ + theta0Total θ0Tildeε j ξ⟫_ℂ := by
    have htot (k : Fin 3) : MemLp (fun ξ ↦ theta0Total θ0Tildeε k ξ + θ1ε k ξ) 2
        (volume.restrict B) := by
      rw [show (fun ξ ↦ theta0Total θ0Tildeε k ξ + θ1ε k ξ) =
          (θ0Tildeε k + coordCrossField k) + θ1ε k from
          funext fun ξ ↦ by simp [theta0Total_apply]]
      exact (((hreg0.1 k).1.mono_measure (Measure.restrict_mono hsub le_rfl)).add
        (memLp_two_of_continuous_on_bounded hbddB (contDiff_coordCrossField k).continuous)).add
        ((hreg1'.1 k).1.mono_measure (Measure.restrict_mono hsub le_rfl))
    rw [show Y = ∫ ξ in B, (ν : ℂ) * ⟪theta0Total θ0Tildeε i ξ + θ1ε i ξ,
        theta0Total θ0Tildeε j ξ + θ1ε j ξ⟫_ℂ from (integral_const_mul _ _).symm,
      re_integral_mul_eq_integral_re ν (htot i) (htot j)]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp only [add_comm])
  rw [hX_real, hY_real] at hh_ij
  have hmul := congrArg (((α ^ 3 / 4 : ℝ) : ℂ) * ·) hh_ij
  rw [mptNsigmaMatrix_apply, mptCsigmaMatrix_apply, mptRMatrix_apply, mptIMatrix_apply]
  rw [hXre, hYre] at hmul; push_cast at hmul ⊢; linear_combination hmul

/-- Exact equivalence between the complex alternative splitting
$\mathcal{N}^{\sigma_*} - \mathcal{C}^{\sigma_*}$ and $\mathcal{R} + \mathrm{i}\mathcal{I}$
at $\varepsilon = 0$ for unregularized weak solutions of `IsMPTMagnetostaticWeakSol` and
`IsMPTEddyWeakSol` (`mptnumanalpaperv8.tex`, Appendix B lines 1617–1618 vs. Eq. (42)). -/
theorem mptNsigmaMatrix_sub_mptCsigmaMatrix_eq {B Ω : Set Euclid3}
    (hB : MeasurableSet B) (hsub : B ⊆ Ω) (hbddB : Bornology.IsBounded B)
    {α μr ν : ℝ} (hμr : 0 < μr)
    {θ0Tilde curlθ0Tilde θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C}
    (hsol0 : IsMPTMagnetostaticWeakSol B Ω μr θ0Tilde curlθ0Tilde)
    (hsol1 : IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1) (i j : Fin 3) :
    mptNsigmaMatrix B α μr curlθ1 i j - mptCsigmaMatrix B α ν θ0Tilde θ1 i j =
      ((mptRMatrix B Ω α μr curlθ1 i j : ℝ) : ℂ) +
        Complex.I * ((mptIMatrix B α ν θ0Tilde θ1 i j : ℝ) : ℂ) := by
  have hsol1' := isMPTEddyWeakSol_iff.mp hsol1
  have hreg0 : IsMPTRegMagnetostaticWeakSol B Ω μr 0 θ0Tilde curlθ0Tilde :=
    ⟨hsol0.1, fun k w curlw hw ↦ by simpa using hsol0.2.2 k w curlw hw⟩
  have hreg1 : IsMPTRegEddyWeakSol B Ω μr ν 0 θ0Tilde θ1 curlθ1 :=
    isMPTRegEddyWeakSol_iff.mpr
      ⟨hsol1'.1, fun k w curlw hw ↦ by simpa using hsol1'.2.2 k w curlw hw⟩
  simpa using mptNsigmaMatrix_sub_mptCsigmaMatrix_eq_add_penalty hB hsub hbddB hμr le_rfl
    hreg0 hreg1 i j

/-! ### Constant-Free Penalty Error Indicators and Concentric-Balls Erratum (Lines 1670–1713) -/

/-- Repaired magnetostatic penalty error indicator matrix $\eta^{\mathcal{N}^0}_{\mathrm{pen}}$
(correcting Appendix B lines 1645–1648 & 1673–1676 by using the tilded perturbations
$\tilde{\boldsymbol{\theta}}^{(0)}$ and general entry indices `(i, j)` rather than
untilded $\boldsymbol{\theta}_j^{(0)}$ on both sides):
$(\eta^{\mathcal{N}^0}_{\mathrm{pen}})_{ij} := \frac{\varepsilon \alpha^3}{4}
\int_\Omega \mathrm{Re}\langle \tilde{\boldsymbol{\theta}}_i^{(0)},
\tilde{\boldsymbol{\theta}}_j^{(0)} \rangle_{\mathbb{C}^3}$. -/
def aposterioriIndN0 (Ω : Set Euclid3) (α ε : ℝ)
    (θ0Tilde : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (ε * α ^ 3 / 4) * ∫ ξ in Ω, RCLike.re ⟪θ0Tilde i ξ, θ0Tilde j ξ⟫_ℂ

/-- Explicit matrix representation of `aposterioriIndN0`. -/
lemma aposterioriIndN0_def (Ω : Set Euclid3) (α ε : ℝ) (θ0Tilde : Fin 3 → Euclid3 → Vec3C) :
    aposterioriIndN0 Ω α ε θ0Tilde = Matrix.of fun i j ↦
      (ε * α ^ 3 / 4) * ∫ ξ in Ω, RCLike.re ⟪θ0Tilde i ξ, θ0Tilde j ξ⟫_ℂ := by
  rw [aposterioriIndN0]

/-- Entrywise evaluation of `aposterioriIndN0`. -/
@[simp, grind =]
lemma aposterioriIndN0_apply (Ω : Set Euclid3) (α ε : ℝ)
    (θ0Tilde : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    aposterioriIndN0 Ω α ε θ0Tilde i j =
      (ε * α ^ 3 / 4) * ∫ ξ in Ω, RCLike.re ⟪θ0Tilde i ξ, θ0Tilde j ξ⟫_ℂ := by
  rw [aposterioriIndN0_def, Matrix.of_apply]

/-- The paper's printed untilded magnetostatic penalty indicator (Appendix B lines 1645–1676):
$\frac{\varepsilon \alpha^3}{4} \int_\Omega
\mathrm{Re}\langle \boldsymbol{\theta}_j^{(0)}, \boldsymbol{\theta}_j^{(0)} \rangle$,
where $\boldsymbol{\theta}_j^{(0)} = \tilde{\boldsymbol{\theta}}_j^{(0)} +
\mathbf{e}_j \times \boldsymbol{\xi}$ includes the background cross field. -/
def aposterioriIndN0PaperUntilded (Ω : Set Euclid3) (α ε : ℝ)
    (θ0Tilde : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦
    (ε * α ^ 3 / 4) * ∫ ξ in Ω, RCLike.re ⟪theta0Total θ0Tilde j ξ, theta0Total θ0Tilde j ξ⟫_ℂ

/-- Explicit matrix representation of `aposterioriIndN0PaperUntilded`. -/
lemma aposterioriIndN0PaperUntilded_def (Ω : Set Euclid3) (α ε : ℝ)
    (θ0Tilde : Fin 3 → Euclid3 → Vec3C) :
    aposterioriIndN0PaperUntilded Ω α ε θ0Tilde = Matrix.of fun _ j ↦
      (ε * α ^ 3 / 4) *
        ∫ ξ in Ω, RCLike.re ⟪theta0Total θ0Tilde j ξ, theta0Total θ0Tilde j ξ⟫_ℂ := by
  rw [aposterioriIndN0PaperUntilded]

/-- Entrywise evaluation of `aposterioriIndN0PaperUntilded`. -/
@[simp, grind =]
lemma aposterioriIndN0PaperUntilded_apply (Ω : Set Euclid3) (α ε : ℝ)
    (θ0Tilde : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    aposterioriIndN0PaperUntilded Ω α ε θ0Tilde i j =
      (ε * α ^ 3 / 4) *
        ∫ ξ in Ω, RCLike.re ⟪theta0Total θ0Tilde j ξ, theta0Total θ0Tilde j ξ⟫_ℂ := by
  rw [aposterioriIndN0PaperUntilded_def, Matrix.of_apply]

private lemma pos_integral_cutoff_norm_sq_coordCrossField {B : Set Euclid3}
    (hbdd : Bornology.IsBounded B) {r : ℝ} (hr : 0 < r) (hrB : closedBall (0 : Euclid3) r ⊆ B)
    {ψ : Euclid3 → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ ξ, 0 ≤ ψ ξ)
    (hψ_one : ∀ ξ ∈ closedBall (0 : Euclid3) r, ψ ξ = 1) (i : Fin 3) :
    0 < ∫ ξ in B, ψ ξ * ‖coordCrossField i ξ‖ ^ 2 := by
  let c : Euclid3 := (r / 2) • EuclideanSpace.single (i + 1) (1 : ℝ)
  let S : Set Euclid3 := ball c (r / 4)
  have hc_norm : ‖c‖ = r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
  have hS_sub : S ⊆ closedBall (0 : Euclid3) r := fun ξ hξ ↦ by
    rw [mem_closedBall, dist_zero_right]
    have hdist : ‖ξ - c‖ < r / 4 := by simpa [S, mem_ball, dist_eq_norm] using hξ
    linarith [norm_le_norm_add_norm_sub' ξ c]
  have hintB : IntegrableOn (fun ξ ↦ ψ ξ * ‖coordCrossField i ξ‖ ^ 2) B volume :=
    integrableOn_of_continuous_on_bounded hbdd
      (hψ_cont.mul ((contDiff_coordCrossField i).continuous.norm.pow 2))
  have hS_lb : ∀ ξ ∈ S, (r / 4) ^ 2 ≤ ψ ξ * ‖coordCrossField i ξ‖ ^ 2 := fun ξ hξ ↦ by
    have hdist : ‖ξ - c‖ < r / 4 := by simpa [S, mem_ball, dist_eq_norm] using hξ
    have hcoord : |ξ (i + 1) - r / 2| ≤ ‖ξ - c‖ := by
      simpa [c, PiLp.sub_apply] using PiLp.norm_apply_le (p := 2) (ξ - c) (i + 1)
    have hge : r / 4 ≤ ξ (i + 1) := by linarith [abs_sub_le_iff.mp hcoord]
    have hnsq : (ξ (i + 1)) ^ 2 ≤ ‖coordCrossField i ξ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      fin_cases i <;> simp [coordCrossField_apply_coord] <;> nlinarith
    rw [hψ_one ξ (hS_sub hξ), one_mul]; nlinarith
  have hposS : 0 < ∫ ξ in S, ψ ξ * ‖coordCrossField i ξ‖ ^ 2 :=
    (by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume c (by positivity)).ne'
        measure_ball_lt_top.ne) (by positivity) : 0 < ∫ _ in S, (r / 4) ^ 2).trans_le
      (setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hintB.mono_set (hS_sub.trans hrB)) measurableSet_ball hS_lb)
  exact hposS.trans_le (setIntegral_mono_set hintB
    (.of_forall fun ξ ↦ mul_nonneg (hψ_nn ξ) (sq_nonneg _))
    (Eventually.of_forall (hS_sub.trans hrB)))

/-- Concentric-balls erratum counterexample for Appendix B lines 1645–1648 and 1673–1676:
on $B = B(0, 1) \subset \Omega = B(0, 2) \subset \mathbb{R}^3$ at non-magnetic $\mu_r = 1$
and any $\alpha, \varepsilon > 0$, the exact weak solutions of `IsMPTMagnetostaticWeakSol` and
`IsMPTRegMagnetostaticWeakSol` are $\tilde{\boldsymbol{\theta}}^{(0)} =
\tilde{\boldsymbol{\theta}}^{(0),\varepsilon} = 0$, so the true error
$(\mathcal{N}^0 - \mathcal{N}^{0,\varepsilon})_{00} = 0$ and the repaired tilded indicator
`aposterioriIndN0` vanishes identically, whereas the printed untilded indicator
`aposterioriIndN0PaperUntilded` is strictly positive
(`0 < aposterioriIndN0PaperUntilded Ω α ε 0 0 0`). -/
theorem erratum_appendix_b_missing_tilde_counterexample
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    let B : Set Euclid3 := ball (0 : Euclid3) 1
    let Ω : Set Euclid3 := ball (0 : Euclid3) 2
    let θ0 : Fin 3 → Euclid3 → Vec3C := fun _ _ ↦ 0
    IsMPTMagnetostaticWeakSol B Ω 1 θ0 θ0 ∧
    IsMPTRegMagnetostaticWeakSol B Ω 1 ε θ0 θ0 ∧
    (mptN0Matrix B Ω α 1 θ0 - mptN0Matrix B Ω α 1 θ0) 0 0 = 0 ∧
    aposterioriIndN0 Ω α ε θ0 0 0 = 0 ∧
    0 < aposterioriIndN0PaperUntilded Ω α ε θ0 0 0 := by
  intro B Ω θ0
  refine ⟨isMPTMagnetostaticWeakSol_zero_of_mu_one B Ω,
    isMPTRegMagnetostaticWeakSol_zero_of_mu_one B Ω ε, by simp,
    by simp [θ0, aposterioriIndN0_apply], ?_⟩
  rw [aposterioriIndN0PaperUntilded_apply]
  refine mul_pos (by positivity) ?_
  have hpos := pos_integral_cutoff_norm_sq_coordCrossField isBounded_ball zero_lt_one
    (Metric.closedBall_subset_ball (by norm_num) : closedBall (0 : Euclid3) 1 ⊆ Ω)
    continuous_const (fun _ ↦ zero_le_one) (fun _ _ ↦ rfl) 0
  have heq : (fun ξ : Euclid3 ↦ RCLike.re ⟪theta0Total θ0 0 ξ, theta0Total θ0 0 ξ⟫_ℂ) =
      fun ξ ↦ (1 : ℝ) * ‖coordCrossField 0 ξ‖ ^ 2 := funext fun ξ ↦ by
    simp only [θ0, theta0Total_apply, zero_add, one_mul]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rwa [heq]

/-- Complex boundary-free eddy-current penalty integral pairing on $\Omega \setminus \overline{B}$
from Appendix B lines 1649–1669 and 1677–1699:
$P^{\mathrm{eddy}}_{ij} := \frac{\varepsilon \alpha^3}{4}\!\left(
\int_{\Omega \setminus \overline{B}} \langle \boldsymbol{\theta}_j^{(1)},
\boldsymbol{\theta}_i^{(1)}\rangle_{\mathbb{C}^3} +
\int_{\Omega \setminus \overline{B}} \langle \boldsymbol{\theta}_j^{(1)},
\boldsymbol{\theta}_i^{(0)}\rangle_{\mathbb{C}^3} -
\int_{\Omega \setminus \overline{B}} \langle \boldsymbol{\theta}_j^{(0)},
\mathbf{e}_i \times \boldsymbol{\xi}\rangle_{\mathbb{C}^3}\right)$. -/
def aposterioriPenaltyEddyC (B Ω : Set Euclid3) (α ε : ℝ)
    (θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    ((ε * α ^ 3 / 4 : ℝ) : ℂ) * (
      (∫ ξ in (Ω \ closure B), ⟪θ1 j ξ, θ1 i ξ⟫_ℂ) +
      (∫ ξ in (Ω \ closure B), ⟪θ1 j ξ, theta0Total θ0Tilde i ξ⟫_ℂ) -
      (∫ ξ in (Ω \ closure B), ⟪theta0Total θ0Tilde j ξ, coordCrossField i ξ⟫_ℂ))

/-- Entrywise evaluation of `aposterioriPenaltyEddyC`. -/
@[simp, grind =]
lemma aposterioriPenaltyEddyC_apply (B Ω : Set Euclid3) (α ε : ℝ)
    (θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    aposterioriPenaltyEddyC B Ω α ε θ0Tilde θ1 i j =
      ((ε * α ^ 3 / 4 : ℝ) : ℂ) * (
        (∫ ξ in (Ω \ closure B), ⟪θ1 j ξ, θ1 i ξ⟫_ℂ) +
        (∫ ξ in (Ω \ closure B), ⟪θ1 j ξ, theta0Total θ0Tilde i ξ⟫_ℂ) -
        (∫ ξ in (Ω \ closure B), ⟪theta0Total θ0Tilde j ξ, coordCrossField i ξ⟫_ℂ)) := by
  rw [aposterioriPenaltyEddyC, Matrix.of_apply]

/-- Constant-free a-posteriori indicator matrix for
$|\mathcal{R}_{ij} - \mathcal{R}^\varepsilon_{ij}|$ from Appendix B lines 1677–1688. -/
def aposterioriIndR (B Ω : Set Euclid3) (α ε : ℝ)
    (θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ |(aposterioriPenaltyEddyC B Ω α ε θ0Tilde θ1 i j).re|

/-- Entrywise evaluation of `aposterioriIndR`. -/
@[simp, grind =]
lemma aposterioriIndR_apply (B Ω : Set Euclid3) (α ε : ℝ)
    (θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    aposterioriIndR B Ω α ε θ0Tilde θ1 i j =
      |(aposterioriPenaltyEddyC B Ω α ε θ0Tilde θ1 i j).re| := by
  rw [aposterioriIndR, Matrix.of_apply]

/-- Constant-free a-posteriori indicator matrix for
$|\mathcal{I}_{ij} - \mathcal{I}^\varepsilon_{ij}|$ from Appendix B lines 1691–1699. -/
def aposterioriIndI (B Ω : Set Euclid3) (α ε : ℝ)
    (θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    |(((ε * α ^ 3 / 4 : ℝ) : ℂ) * (
      (∫ ξ in (Ω \ closure B), ⟪θ1 j ξ, θ1 i ξ⟫_ℂ) -
      (∫ ξ in (Ω \ closure B), ⟪θ1 j ξ, theta0Total θ0Tilde i ξ⟫_ℂ))).im|

/-- Entrywise evaluation of `aposterioriIndI`. -/
@[simp, grind =]
lemma aposterioriIndI_apply (B Ω : Set Euclid3) (α ε : ℝ)
    (θ0Tilde θ1 : Fin 3 → Euclid3 → Vec3C) (i j : Fin 3) :
    aposterioriIndI B Ω α ε θ0Tilde θ1 i j =
      |(((ε * α ^ 3 / 4 : ℝ) : ℂ) * (
        (∫ ξ in (Ω \ closure B), ⟪θ1 j ξ, θ1 i ξ⟫_ℂ) -
        (∫ ξ in (Ω \ closure B), ⟪θ1 j ξ, theta0Total θ0Tilde i ξ⟫_ℂ))).im| := by
  rw [aposterioriIndI, Matrix.of_apply]

/-- Constant-free commutator Frobenius indicator $\Delta_{\mathrm{app}}(\mathcal{Z}) :=
2 \|\Delta\mathcal{R}\|_F \|\mathcal{I}^\varepsilon\|_F +
2 \|\Delta\mathcal{I}\|_F \|\mathcal{R}^\varepsilon\|_F$ (Appendix B eq. 97a). -/
def aposterioriCommIndZ (ΔR Rε ΔI Iε : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  commErrorIndZ Rε Iε ΔR ΔI

/-- Definitional unfolding of `aposterioriCommIndZ`. -/
@[grind =]
lemma aposterioriCommIndZ_def (ΔR Rε ΔI Iε : Matrix (Fin 3) (Fin 3) ℝ) :
    aposterioriCommIndZ ΔR Rε ΔI Iε = 2 * (‖Iε‖ * ‖ΔR‖ + ‖Rε‖ * ‖ΔI‖) := by
  rw [aposterioriCommIndZ, commErrorIndZ_def]

/-- Constant-free commutator Frobenius indicator $\Delta_{\mathrm{app}}(\mathcal{Z}^{(0)}) :=
2 \|\Delta\mathcal{N}^0\|_F \|\mathcal{I}^\varepsilon\|_F +
2 \|\mathcal{N}^{0,\varepsilon}\|_F \|\Delta\mathcal{I}\|_F$ (Appendix B eq. 97b). -/
def aposterioriCommIndZ0 (ΔN0 N0ε ΔI Iε : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  commErrorIndZ0 N0ε Iε ΔN0 ΔI

/-- Definitional unfolding of `aposterioriCommIndZ0`. -/
@[grind =]
lemma aposterioriCommIndZ0_def (ΔN0 N0ε ΔI Iε : Matrix (Fin 3) (Fin 3) ℝ) :
    aposterioriCommIndZ0 ΔN0 N0ε ΔI Iε = 2 * (‖Iε‖ * ‖ΔN0‖ + ‖N0ε‖ * ‖ΔI‖) := by
  rw [aposterioriCommIndZ0, commErrorIndZ0_def]

/-- Repaired constant-free commutator Frobenius indicator for $\tilde{\mathcal{Z}}$
(correcting Appendix B eq. (97c) by restoring the omitted term
$2 \|\mathcal{N}^{0,\varepsilon}\|_F \|\Delta\mathcal{I}\|_F$):
$\Delta_{\mathrm{app}}(\tilde{\mathcal{Z}}) := 2\|\mathcal{I}^\varepsilon\|_F
(\|\Delta\mathcal{N}^0\|_F + \|\Delta\mathcal{R}\|_F) +
2(\|\mathcal{N}^{0,\varepsilon}\|_F + \|\mathcal{R}^\varepsilon\|_F) \|\Delta\mathcal{I}\|_F$. -/
def aposterioriCommIndZtilde (ΔN0 N0ε ΔR Rε ΔI Iε : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  commErrorIndZtilde N0ε Rε Iε ΔN0 ΔR ΔI

/-- Definitional unfolding of `aposterioriCommIndZtilde`. -/
@[grind =]
lemma aposterioriCommIndZtilde_def (ΔN0 N0ε ΔR Rε ΔI Iε : Matrix (Fin 3) (Fin 3) ℝ) :
    aposterioriCommIndZtilde ΔN0 N0ε ΔR Rε ΔI Iε =
      2 * (‖Iε‖ * (‖ΔN0‖ + ‖ΔR‖) + (‖N0ε‖ + ‖Rε‖) * ‖ΔI‖) := by
  rw [aposterioriCommIndZtilde, commErrorIndZtilde_def]

/-- Exact Frobenius commutator perturbation bound for `aposterioriCommIndZ`, `aposterioriCommIndZ0`,
and `aposterioriCommIndZtilde` (linking Appendix B eqs. 97a–c to Frobenius submultiplicativity):
$\|[\mathcal{A}, \mathcal{B}] - [\mathcal{A}^\varepsilon, \mathcal{B}^\varepsilon]\|_F \le
2 \|\mathcal{A} - \mathcal{A}^\varepsilon\|_F \|\mathcal{B}^\varepsilon\|_F +
2 \|\mathcal{A}^\varepsilon\|_F \|\mathcal{B} - \mathcal{B}^\varepsilon\|_F +
2 \|\mathcal{A} - \mathcal{A}^\varepsilon\|_F \|\mathcal{B} - \mathcal{B}^\varepsilon\|_F$. -/
theorem frobenius_commutator_error_le_aposteriori_add_quad
    (N0 N0ε R Rε I Iε : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖mptCommZ R I - mptCommZ Rε Iε‖ ≤
        aposterioriCommIndZ (R - Rε) Rε (I - Iε) Iε + 2 * (‖R - Rε‖ * ‖I - Iε‖) ∧
      ‖mptCommZ0 N0 I - mptCommZ0 N0ε Iε‖ ≤
        aposterioriCommIndZ0 (N0 - N0ε) N0ε (I - Iε) Iε + 2 * (‖N0 - N0ε‖ * ‖I - Iε‖) ∧
      ‖mptCommZtilde (N0 + R) I - mptCommZtilde (N0ε + Rε) Iε‖ ≤
        aposterioriCommIndZtilde (N0 - N0ε) N0ε (R - Rε) Rε (I - Iε) Iε +
          2 * (‖(N0 + R) - (N0ε + Rε)‖ * ‖I - Iε‖) :=
  ⟨by simpa [aposterioriCommIndZ] using
      mptCommZ_error_le_commErrorIndZ_add_quad R Rε I Iε (R - Rε) 0 (I - Iε) 0 (by simp) (by simp),
   by simpa [aposterioriCommIndZ0] using
      mptCommZ0_error_le_commErrorIndZ0_add_quad N0 N0ε I Iε (N0 - N0ε) 0 (I - Iε) 0
        (by simp) (by simp),
   by simpa [aposterioriCommIndZtilde] using
      mptCommZtilde_error_le_commErrorIndZtilde_add_quad N0 N0ε R Rε I Iε
        (N0 - N0ε) 0 (R - Rε) 0 (I - Iε) 0 (by simp) (by simp) (by simp)⟩

/-- Counterexample for printed Appendix B eq. (97c) (`mptnumanalpaperv8.tex`, lines 1710–1711),
which omits $2 \|\mathcal{N}^{0,\varepsilon}\|_F
\|\mathcal{I} - \mathcal{I}^\varepsilon\|_F$: for every $\delta > 0$, there exist real symmetric
$3 \times 3$ matrices $\mathcal{N}^0 = \mathcal{N}^{0,\varepsilon}$, $\mathcal{R} =
\mathcal{R}^\varepsilon = 0$, and $\mathcal{I}, \mathcal{I}^\varepsilon$ such that the printed
three-term indicator vanishes identically while
$\|\tilde{\mathcal{Z}} - \tilde{\mathcal{Z}}^\varepsilon\|_F > 0$, whereas
`aposterioriCommIndZtilde` satisfies
$\|\tilde{\mathcal{Z}} - \tilde{\mathcal{Z}}^\varepsilon\|_F \le
\Delta_{\mathrm{app}}(\tilde{\mathcal{Z}})$. -/
theorem erratum_appendix_b_eq_43c_missing_N0_counterexample {δ : ℝ} (hδ : 0 < δ) :
    let N0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
    let R : Matrix (Fin 3) (Fin 3) ℝ := 0
    let Iε : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    let I : Matrix (Fin 3) (Fin 3) ℝ := (1 + δ) • Iε
    N0.IsHermitian ∧ R.IsHermitian ∧ I.IsHermitian ∧ Iε.IsHermitian ∧
      2 * ‖R - R‖ * ‖Iε‖ + 2 * ‖I - Iε‖ * ‖R‖ + 2 * ‖N0 - N0‖ * ‖Iε‖ = 0 ∧
      0 < ‖mptCommZtilde (N0 + R) I - mptCommZtilde (N0 + R) Iε‖ ∧
      ‖mptCommZtilde (N0 + R) I - mptCommZtilde (N0 + R) Iε‖ ≤
        aposterioriCommIndZtilde (N0 - N0) N0 (R - R) R (I - Iε) Iε := by
  intro N0 R Iε I
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact Matrix.diagonal_transpose _,
    Matrix.isHermitian_zero,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [I, Iε],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Iε],
    by simp [R], ?_,
    by simpa using (frobenius_commutator_error_le_aposteriori_add_quad N0 N0 R R I Iε).2.2⟩
  rw [norm_pos_iff]; intro h0
  have h01 := congrFun (congrFun h0 0) 1
  simp [mptCommZtilde_def, N0, R, I, Iε, Matrix.mul_apply] at h01; linarith

private lemma classicalCurlVec3C_eq_of_eventuallyEq_loc {u v : Euclid3 → Vec3C} {x : Euclid3}
    (h : u =ᶠ[𝓝 x] v) : classicalCurlVec3C u x = classicalCurlVec3C v x := by
  have hp (j k : Fin 3) : partialDerivComplex j (fun y ↦ u y k) x =
      partialDerivComplex j (fun y ↦ v y k) x := by
    rw [partialDerivComplex_apply, partialDerivComplex_apply,
      Filter.EventuallyEq.fderiv_eq (show (fun y ↦ u y k) =ᶠ[𝓝 x] (fun y ↦ v y k) from
        h.mono fun y hy ↦ congrArg (fun w : Vec3C ↦ w k) hy)]
  ext m; fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, classicalCurlVec3C_apply_zero,
      classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, hp]

/-- Counterexample for the printed $-\alpha^3 / 4$ coefficient of $\mathcal{N}^{\sigma_*}$ in
Appendix B (`mptnumanalpaperv8.tex`, line 1618):
(1) on concentric balls $B = B(0, 1) \subset \Omega = B(0, 2)$ at $\alpha = 1, \mu_r = 2$, there
exists a smooth field $\boldsymbol{\theta}_j^{(1)} \in \mathbf{H}_0(\mathrm{curl}, \Omega)$ for
which `mptNsigmaMatrix B 1 2 curlθ1 0 0` is strictly positive while
`mptNsigmaMatrixPrinted B 1 2 curlθ1 0 0` is strictly negative (and hence distinct); and
(2) for any unregularized weak solutions of `IsMPTMagnetostaticWeakSol` and `IsMPTEddyWeakSol`
with `mptNsigmaMatrix B α μr curlθ1 i j ≠ 0`, replacing `mptNsigmaMatrix` with
`mptNsigmaMatrixPrinted` violates the reciprocity identity
$\mathcal{N}^{\sigma_*} - \mathcal{C}^{\sigma_*} = \mathcal{R} + \mathrm{i}\mathcal{I}$. -/
theorem erratum_appendix_b_nsigma_coeff_counterexample :
    (let B : Set Euclid3 := ball (0 : Euclid3) 1
     let Ω : Set Euclid3 := ball (0 : Euclid3) 2
     ∃ θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C,
       (∀ j, MemH0CurlOn Ω (θ1 j) (curlθ1 j)) ∧
       0 < (mptNsigmaMatrix B 1 2 curlθ1 0 0).re ∧
       (mptNsigmaMatrixPrinted B 1 2 curlθ1 0 0).re < 0 ∧
       mptNsigmaMatrixPrinted B 1 2 curlθ1 0 0 ≠ mptNsigmaMatrix B 1 2 curlθ1 0 0) ∧
    (∀ {B Ω : Set Euclid3}, MeasurableSet B → B ⊆ Ω → Bornology.IsBounded B →
       ∀ {α μr ν : ℝ}, 0 < μr →
       ∀ {θ0Tilde curlθ0Tilde θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C},
       IsMPTMagnetostaticWeakSol B Ω μr θ0Tilde curlθ0Tilde →
       IsMPTEddyWeakSol B Ω μr ν θ0Tilde θ1 curlθ1 →
       ∀ (i j : Fin 3), mptNsigmaMatrix B α μr curlθ1 i j ≠ 0 →
         mptNsigmaMatrixPrinted B α μr curlθ1 i j - mptCsigmaMatrix B α ν θ0Tilde θ1 i j ≠
           ((mptRMatrix B Ω α μr curlθ1 i j : ℝ) : ℂ) +
             Complex.I * ((mptIMatrix B α ν θ0Tilde θ1 i j : ℝ) : ℂ)) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    set B : Set Euclid3 := ball (0 : Euclid3) 1
    set Ω : Set Euclid3 := ball (0 : Euclid3) 2
    obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cs, hχ_sub⟩ :=
      (isCompact_closedBall (0 : Euclid3) 1).exists_contDiff_cutoff isOpen_ball
        (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
    let θ1 : Fin 3 → Euclid3 → Vec3C := fun j ξ ↦ (χ ξ : ℂ) • coordCrossField j ξ
    let curlθ1 : Fin 3 → Euclid3 → Vec3C := fun j ↦ classicalCurlVec3C (θ1 j)
    have hθ1_mem (j : Fin 3) : MemH0CurlOn Ω (θ1 j) (curlθ1 j) := by
      have hcd : ContDiff ℝ ∞ (θ1 j) :=
        (Complex.ofRealCLM.contDiff.comp hχ_cd).smul (contDiff_coordCrossField j)
      have hts : tsupport (θ1 j) ⊆ tsupport χ := closure_minimal
        (fun ξ hξ ↦ subset_tsupport χ fun h0 ↦ hξ (by simp [θ1, h0])) (isClosed_tsupport χ)
      exact memH0CurlOn_of_contDiff_hasCompactSupport hcd
        (HasCompactSupport.of_support_subset_isCompact hχ_cs.isCompact
          ((subset_tsupport _).trans hts))
        (hts.trans hχ_sub)
    have hint_eq : (∫ ξ in B, ((1 - (2 : ℝ)⁻¹ : ℝ) : ℂ) * ⟪basisVec3C 0, curlθ1 0 ξ⟫_ℂ) =
        ((volume B).toReal : ℂ) := by
      have hpt : ∀ ξ ∈ B, ((1 - (2 : ℝ)⁻¹ : ℝ) : ℂ) * ⟪basisVec3C 0, curlθ1 0 ξ⟫_ℂ = (1 : ℂ) := by
        intro ξ hξ
        have hnhds : θ1 0 =ᶠ[𝓝 ξ] coordCrossField 0 :=
          Filter.Eventually.mono
            (isOpen_interior.mem_nhds (hχ_one (Metric.ball_subset_closedBall hξ)))
            fun y hy ↦ by
              have hy1 : χ y = 1 := interior_subset hy
              simp [θ1, hy1]
        change ((1 - (2 : ℝ)⁻¹ : ℝ) : ℂ) * ⟪basisVec3C 0, classicalCurlVec3C (θ1 0) ξ⟫_ℂ = 1
        rw [classicalCurlVec3C_eq_of_eventuallyEq_loc hnhds, classicalCurlVec3C_coordCrossField,
          inner_smul_right, inner_basisVec3C]
        norm_num
      rw [setIntegral_congr_fun measurableSet_ball hpt, setIntegral_const, Measure.real,
        Complex.real_smul, mul_one]
    have hvol_pos : 0 < (volume B).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    refine ⟨θ1, curlθ1, hθ1_mem, ?_, ?_, ?_⟩
    · rw [mptNsigmaMatrix_apply, hint_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
      norm_num; linarith
    · rw [mptNsigmaMatrixPrinted_apply, hint_eq, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      norm_num; linarith
    · intro heq
      have hre := congrArg Complex.re heq
      rw [mptNsigmaMatrixPrinted_apply, mptNsigmaMatrix_apply, hint_eq, ← Complex.ofReal_neg,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at hre
      norm_num at hre; linarith
  · intro B Ω hB hsub hbddB α μr ν hμr θ0Tilde curlθ0Tilde θ1 curlθ1 hsol0 hsol1 i j hnz heq
    have hrep := mptNsigmaMatrix_sub_mptCsigmaMatrix_eq (α := α) hB hsub hbddB hμr hsol0 hsol1 i j
    have hpr : mptNsigmaMatrixPrinted B α μr curlθ1 i j =
        -(1 / 2 : ℂ) * mptNsigmaMatrix B α μr curlθ1 i j := by
      rw [mptNsigmaMatrixPrinted_apply, mptNsigmaMatrix_apply]
      push_cast; ring
    have hsub0 : (3 / 2 : ℂ) * mptNsigmaMatrix B α μr curlθ1 i j = 0 := by
      linear_combination hrep - heq + hpr
    exact hnz ((mul_eq_zero.mp hsub0).resolve_left (by norm_num))

end Papers.arxiv_2502_13038
