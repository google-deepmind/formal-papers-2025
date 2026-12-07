module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Chen, Deliang Wei, Jiale Yao, Fang Li,
   "Tensor Completion via Monotone Inclusion: Generalized Low-Rank Priors Meet Deep Denoisers",
   arXiv:2510.12425 (v2), https://arxiv.org/abs/2510.12425v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12425.TensorAlgebra
public import Papers.arxiv_2510_12425.Operators
public import TauCeti.Analysis.InnerProductSpace.KyFan

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Data-Consistency Resolvent, Multi-Dimensional FFT Solver, and Matrix $f$-Shrinkage

Formalizes the three computational and variational building blocks underlying the GTCTV-DPC
algorithm of `arXiv:2510.12425v2`:
* Regularity, normal-cone characterization, and closed-form resolvent of the data-consistency
  indicator $\delta_{\mathcal{Y}, \Omega}$ (Eq. (13), `main.tex` L440–446, L694–702).
* Exact quadratic optimality characterization of the ADMM $\mathcal{M}$-subproblem
  (Eq. (15), `main.tex` L465–480) and its multi-dimensional FFT
  closed-form solution (Eq. (16), `main.tex` L482–486).
* The complex von Neumann trace inequality, Frobenius singular-value lower bound, and the
  matrix-level $f$-shrinkage proximal optimality theorem supporting Lemma 6
  (`main.tex` L494–500).

## Main declarations

* `isProperClosedConvex_dataIndicator`, `isMaximalMonotone_subdifferential_dataIndicator`,
  `mem_subdifferential_dataIndicator_iff`,
  `mem_subdifferential_dataIndicator_iff_maskProjCompl_eq_zero`,
  `zero_mem_subdifferential_dataIndicator_of_mem`, `resolvent_subdifferential_dataIndicator`,
  `proximalOp_dataIndicator`: data-consistency indicator subdifferential and Eq. (13).
* `mSubproblemObj`, `mSystemOp`, `mSystemRHS`, `mSystemOp_selfAdjoint`, `inner_mSystemOp_self_ge`,
  `isMinOn_mSubproblemObj_iff`: ADMM $\mathcal{M}$-subproblem and Eq. (15).
* `fullDFT`, `fullIDFT`, `unnormalizedFullDFT`, `unnormalizedFullIDFT`, `diffEigenvalue`,
  `diffKernelTensor`, `unnormalizedFullDFT_diffKernelTensor`, `fullDFT_modeGrad`,
  `fullDFT_modeGradAdj`, `mSubproblemFFTSolC`, `mSubproblemFFTSolC_eq_unnormalizedFullDFT`,
  `mSubproblemFFTSol`, `realToComplexTensor_mSubproblemFFTSol`, `mSystemOp_mSubproblemFFTSol`,
  `isMinOn_mSubproblemFFTSol`, `eq_mSubproblemFFTSol_of_isMinOn`: multi-dimensional FFT
  diagonalization and Eq. (16).
* `rectDiagC`, `re_trace_conjTranspose_mul_le_sum_singularValues`,
  `sum_sq_singularValues_eq_frobenius_sq`, `sum_sq_sub_singularValues_le_frobenius_sq`,
  `singularValues_matrix_f_shrinkage`, `matrix_f_shrinkage_minimizes`: complex von Neumann trace
  inequality and matrix-level $f$-shrinkage proximal theorem.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.12425v2`):
* Section 3.4.1 "Resolvent of $\tau \partial \delta_{\mathcal{Y}, \Omega}$" (L440–446) and
  Section 4.3 normal cone characterization (L694–702): Eq. (13).
* Section 3.4.2 ADMM $\mathcal{M}$-subproblem (L465–486): Eqs. (14), (15), and (16).
* Section 3.4.3 matrix core of Lemma 6 (`main.tex` L494–500).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_12425

open scoped BigOperators Matrix InnerProductSpace NNReal
open MonotoneOperator VariationalAnalysis

/-! ### 1. Data-consistency indicator: regularity, normal cone, and resolvent -/

section DataIndicatorResolvent

variable {N : ℕ} {dims : Fin N → ℕ}

@[simp] theorem maskProjCompl_maskProj (Ω : Set (TensorIdx dims)) (A : TensorSpace dims) :
    maskProjCompl Ω (maskProj Ω A) = 0 := by
  ext idx; by_cases h : idx ∈ Ω <;> simp [h]

@[simp] theorem maskProjCompl_maskProjCompl (Ω : Set (TensorIdx dims)) (A : TensorSpace dims) :
    maskProjCompl Ω (maskProjCompl Ω A) = maskProjCompl Ω A := by
  ext idx; by_cases h : idx ∈ Ω <;> simp [h]

/-- Orthogonality of $\mathcal{P}_\Omega$ and $\mathcal{P}_{\Omega^\perp}$. -/
theorem inner_maskProj_maskProjCompl (Ω : Set (TensorIdx dims)) (A B : TensorSpace dims) :
    ⟪maskProj Ω A, maskProjCompl Ω B⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  exact Finset.sum_eq_zero fun idx _ ↦ by by_cases h : idx ∈ Ω <;> simp [h]

/-- The affine observation set `obsAffineSet Y Ω` is closed in `TensorSpace dims`. -/
theorem isClosed_obsAffineSet (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) :
    IsClosed (obsAffineSet Y Ω) := by
  rw [obsAffineSet_def]
  exact isClosed_singleton.preimage (LinearMap.continuous_of_finiteDimensional (maskProj Ω))

/-- The affine observation set `obsAffineSet Y Ω` is convex. -/
theorem convex_obsAffineSet (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) :
    Convex ℝ (obsAffineSet Y Ω) := by
  intro X₁ hX₁ X₂ hX₂ a b _ _ hab
  rw [mem_obsAffineSet_iff] at hX₁ hX₂ ⊢
  rw [map_add, map_smul, map_smul, hX₁, hX₂, ← add_smul, hab, one_smul]

/-- `dataIndicator Y Ω` coincides with `MonotoneOperator.indicatorEReal (obsAffineSet Y Ω)`. -/
theorem dataIndicator_eq_indicatorEReal (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) :
    dataIndicator Y Ω = indicatorEReal (obsAffineSet Y Ω) := by
  funext X; by_cases h : X ∈ obsAffineSet Y Ω <;> simp [h]

private lemma epigraph_dataIndicator_eq (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) :
    {p : TensorSpace dims × ℝ | dataIndicator Y Ω p.1 ≤ (p.2 : EReal)} =
      obsAffineSet Y Ω ×ˢ Set.Ici (0 : ℝ) := by
  ext ⟨X, r⟩
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici]
  by_cases h : X ∈ obsAffineSet Y Ω <;> simp [h, EReal.coe_nonneg]

/-- The data-consistency indicator $\delta_{\mathcal{Y}, \Omega}$ is proper, closed, and convex. -/
theorem isProperClosedConvex_dataIndicator (Y : TensorSpace dims) (Ω : Set (TensorIdx dims)) :
    IsProperClosedConvex (dataIndicator Y Ω) := by
  rw [isProperClosedConvex_iff, isProperPotential_iff, epigraph_dataIndicator_eq]
  refine ⟨⟨fun Z ↦ by by_cases h : Z ∈ obsAffineSet Y Ω <;> simp [h], ⟨Y, by simp⟩⟩,
    (isClosed_obsAffineSet Y Ω).prod isClosed_Ici,
    (convex_obsAffineSet Y Ω).prod (convex_Ici 0)⟩

/-- The subdifferential $\partial \delta_{\mathcal{Y}, \Omega}$ is maximally monotone. -/
theorem isMaximalMonotone_subdifferential_dataIndicator (Y : TensorSpace dims)
    (Ω : Set (TensorIdx dims)) :
    IsMaximalMonotone (TauCeti.subdifferential (innerₗ (TensorSpace dims)) (dataIndicator Y Ω)) :=
  (subdifferential_maximalMonotone_and_resolvent_eq_proximalOp
    (isProperClosedConvex_dataIndicator Y Ω)).1

/-- Normal-cone characterization of $\partial \delta_{\mathcal{Y}, \Omega}$ (`main.tex` L695–701):
$G \in \partial \delta_{\mathcal{Y}, \Omega}(X)$ iff $X \in \mathcal{C}_{\mathcal{Y}, \Omega}$
and $\langle G, Z - X \rangle \le 0$ for all $Z \in \mathcal{C}_{\mathcal{Y}, \Omega}$. -/
theorem mem_subdifferential_dataIndicator_iff {Y : TensorSpace dims} {Ω : Set (TensorIdx dims)}
    {X G : TensorSpace dims} :
    G ∈ TauCeti.subdifferential (innerₗ (TensorSpace dims)) (dataIndicator Y Ω) X ↔
      X ∈ obsAffineSet Y Ω ∧ ∀ Z ∈ obsAffineSet Y Ω, ⟪G, Z - X⟫_ℝ ≤ 0 := by
  rw [dataIndicator_eq_indicatorEReal, subdifferential_indicatorEReal_eq_convexNormalCone,
    VariationalAnalysis.mem_convexNormalCone_iff]

/-- Orthogonal-complement characterization of $\partial \delta_{\mathcal{Y}, \Omega}$:
$G \in \partial \delta_{\mathcal{Y}, \Omega}(X)$ iff $\mathcal{P}_\Omega(X) =
\mathcal{P}_\Omega(Y)$ and $\mathcal{P}_{\Omega^\perp}(G) = 0$. -/
theorem mem_subdifferential_dataIndicator_iff_maskProjCompl_eq_zero {Y : TensorSpace dims}
    {Ω : Set (TensorIdx dims)} {X G : TensorSpace dims} :
    G ∈ TauCeti.subdifferential (innerₗ (TensorSpace dims)) (dataIndicator Y Ω) X ↔
      maskProj Ω X = maskProj Ω Y ∧ maskProjCompl Ω G = 0 := by
  rw [mem_subdifferential_dataIndicator_iff, mem_obsAffineSet_iff]
  constructor
  · rintro ⟨hX, hG⟩
    refine ⟨hX, ?_⟩
    have hZ : X + maskProjCompl Ω G ∈ obsAffineSet Y Ω := by
      rw [mem_obsAffineSet_iff, map_add, maskProj_maskProjCompl, add_zero, hX]
    have hle := hG (X + maskProjCompl Ω G) hZ
    rw [add_sub_cancel_left] at hle
    have hdecomp : ⟪G, maskProjCompl Ω G⟫_ℝ = ‖maskProjCompl Ω G‖ ^ 2 := by
      calc ⟪G, maskProjCompl Ω G⟫_ℝ
          = ⟪maskProj Ω G + maskProjCompl Ω G, maskProjCompl Ω G⟫_ℝ := by
            rw [maskProj_add_maskProjCompl]
        _ = ‖maskProjCompl Ω G‖ ^ 2 := by
            rw [inner_add_left, inner_maskProj_maskProjCompl, zero_add, real_inner_self_eq_norm_sq]
    rw [hdecomp] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  · rintro ⟨hX, hG⟩
    refine ⟨hX, fun Z hZ ↦ ?_⟩
    rw [mem_obsAffineSet_iff] at hZ
    have hZX : maskProj Ω (Z - X) = 0 := by rw [map_sub, hZ, hX, sub_self]
    have hG_eq : G = maskProj Ω G := by simpa [hG] using (maskProj_add_maskProjCompl Ω G).symm
    have hZX_eq : Z - X = maskProjCompl Ω (Z - X) := by
      simpa [hZX] using (maskProj_add_maskProjCompl Ω (Z - X)).symm
    rw [hG_eq, hZX_eq, inner_maskProj_maskProjCompl]

/-- For every feasible $X$ with $\mathcal{P}_\Omega(X) = \mathcal{P}_\Omega(Y)$,
$0 \in \partial \delta_{\mathcal{Y}, \Omega}(X)$ (`main.tex` L702). -/
theorem zero_mem_subdifferential_dataIndicator_of_mem {Y : TensorSpace dims}
    {Ω : Set (TensorIdx dims)} {X : TensorSpace dims} (hX : maskProj Ω X = maskProj Ω Y) :
    (0 : TensorSpace dims) ∈
      TauCeti.subdifferential (innerₗ (TensorSpace dims)) (dataIndicator Y Ω) X :=
  mem_subdifferential_dataIndicator_iff_maskProjCompl_eq_zero.mpr ⟨hX, map_zero _⟩

/-- **Closed-form resolvent Eq. (13)**: for every $\tau > 0$ and
$\mathcal{X} \in \mathbb{V}$,
$\mathrm{J}_{\tau \partial \delta_{\mathcal{Y}, \Omega}}(\mathcal{X}) =
\mathcal{P}_\Omega(\mathcal{Y}) + \mathcal{P}_{\Omega^\perp}(\mathcal{X})$. -/
theorem resolvent_subdifferential_dataIndicator (Y : TensorSpace dims) (Ω : Set (TensorIdx dims))
    {τ : ℝ} (hτ : 0 < τ) (X : TensorSpace dims) :
    resolvent (TauCeti.subdifferential (innerₗ (TensorSpace dims)) (dataIndicator Y Ω)) τ X =
      maskProj Ω Y + maskProjCompl Ω X := by
  symm
  rw [(isMaximalMonotone_subdifferential_dataIndicator Y Ω).eq_resolvent_iff_mem hτ,
    mem_subdifferential_dataIndicator_iff_maskProjCompl_eq_zero]
  refine ⟨by rw [map_add, maskProj_maskProj, maskProj_maskProjCompl, add_zero], ?_⟩
  rw [map_smul, map_sub, map_add, maskProjCompl_maskProj, maskProjCompl_maskProjCompl,
    zero_add, sub_self, smul_zero]

/-- **Closed-form proximal operator Eq. (13)**: for every $\tau > 0$ and
$\mathcal{X} \in \mathbb{V}$,
$\mathrm{Prox}_{\tau \delta_{\mathcal{Y}, \Omega}}(\mathcal{X}) =
\mathcal{P}_\Omega(\mathcal{Y}) + \mathcal{P}_{\Omega^\perp}(\mathcal{X})$. -/
theorem proximalOp_dataIndicator (Y : TensorSpace dims) (Ω : Set (TensorIdx dims))
    {τ : ℝ} (hτ : 0 < τ) (X : TensorSpace dims) :
    proximalOp (dataIndicator Y Ω) ⟨τ, hτ.le⟩ X = maskProj Ω Y + maskProjCompl Ω X := by
  have hres := ((subdifferential_maximalMonotone_and_resolvent_eq_proximalOp
    (isProperClosedConvex_dataIndicator Y Ω)).2 hτ X).1
  rw [← hres, resolvent_subdifferential_dataIndicator Y Ω hτ X]

end DataIndicatorResolvent

/-! ### 2. ADMM $\mathcal{M}$-subproblem optimality system and multi-dimensional FFT solver -/

section ADMMMSubproblem

variable {N : ℕ} {dims : Fin N → ℕ}

/-- $\mathcal{M}$-subproblem quadratic objective isolating the $\mathcal{M}$-dependent terms in
the augmented Lagrangian Eq. (14) (`main.tex` L465–471). -/
noncomputable def mSubproblemObj (Γ : Finset (Fin N)) (τ ρ μ : ℝ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) (M : TensorSpace dims) : ℝ :=
  (∑ d ∈ Γ, (ρ / 2) * ‖modeGrad d M - G d + ρ⁻¹ • B d‖ ^ 2) +
    2 * μ * ‖M‖ ^ 2 + (2 * τ)⁻¹ * ‖M - X‖ ^ 2

theorem mSubproblemObj_def (Γ : Finset (Fin N)) (τ ρ μ : ℝ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) (M : TensorSpace dims) :
    mSubproblemObj Γ τ ρ μ X G B M =
      (∑ d ∈ Γ, (ρ / 2) * ‖modeGrad d M - G d + ρ⁻¹ • B d‖ ^ 2) +
        2 * μ * ‖M‖ ^ 2 + (2 * τ)⁻¹ * ‖M - X‖ ^ 2 := by rfl

/-- Left-hand-side linear operator of Eq. (15) (`main.tex` L475–480):
$\mathcal{M} \mapsto \tau \rho \sum_{d \in \Gamma} \nabla_d^\top \nabla_d \mathcal{M} +
(4 \tau \mu + 1) \mathcal{M}$. -/
noncomputable def mSystemOp (Γ : Finset (Fin N)) (τ ρ μ : ℝ) :
    TensorSpace dims →ₗ[ℝ] TensorSpace dims :=
  (τ * ρ) • (∑ d ∈ Γ, (modeGradAdj d).comp (modeGrad d)) + (4 * τ * μ + 1) • LinearMap.id

theorem mSystemOp_apply (Γ : Finset (Fin N)) (τ ρ μ : ℝ) (M : TensorSpace dims) :
    mSystemOp Γ τ ρ μ M =
      (τ * ρ) • (∑ d ∈ Γ, modeGradAdj d (modeGrad d M)) + (4 * τ * μ + 1) • M := by
  simp [mSystemOp, LinearMap.sum_apply]

/-- Right-hand-side tensor of Eq. (15) (`main.tex` L475–480):
$\tau \sum_{d \in \Gamma} \nabla_d^\top (\rho \mathcal{G}_d - \mathcal{B}_d) + \mathcal{X}$. -/
noncomputable def mSystemRHS (Γ : Finset (Fin N)) (τ ρ : ℝ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) : TensorSpace dims :=
  τ • (∑ d ∈ Γ, modeGradAdj d (ρ • G d - B d)) + X

theorem mSystemRHS_def (Γ : Finset (Fin N)) (τ ρ : ℝ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) :
    mSystemRHS Γ τ ρ X G B = τ • (∑ d ∈ Γ, modeGradAdj d (ρ • G d - B d)) + X := by rfl

/-- `mSystemOp Γ τ ρ μ` is self-adjoint with respect to the Frobenius inner product. -/
theorem mSystemOp_selfAdjoint (Γ : Finset (Fin N)) (τ ρ μ : ℝ) (M₁ M₂ : TensorSpace dims) :
    ⟪mSystemOp Γ τ ρ μ M₁, M₂⟫_ℝ = ⟪M₁, mSystemOp Γ τ ρ μ M₂⟫_ℝ := by
  simp only [mSystemOp_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, sum_inner, inner_sum]
  congr 1
  refine congrArg ((τ * ρ) * ·) (Finset.sum_congr rfl fun d _ ↦ ?_)
  calc ⟪modeGradAdj d (modeGrad d M₁), M₂⟫_ℝ
      = ⟪M₂, modeGradAdj d (modeGrad d M₁)⟫_ℝ := real_inner_comm _ _
    _ = ⟪modeGrad d M₂, modeGrad d M₁⟫_ℝ := (inner_modeGrad_left d M₂ (modeGrad d M₁)).symm
    _ = ⟪modeGrad d M₁, modeGrad d M₂⟫_ℝ := real_inner_comm _ _
    _ = ⟪M₁, modeGradAdj d (modeGrad d M₂)⟫_ℝ := inner_modeGrad_left d M₁ (modeGrad d M₂)

/-- Quadratic form expansion of `mSystemOp Γ τ ρ μ`. -/
theorem inner_mSystemOp_self_eq (Γ : Finset (Fin N)) (τ ρ μ : ℝ) (M : TensorSpace dims) :
    ⟪M, mSystemOp Γ τ ρ μ M⟫_ℝ =
      τ * ρ * (∑ d ∈ Γ, ‖modeGrad d M‖ ^ 2) + (4 * τ * μ + 1) * ‖M‖ ^ 2 := by
  simp only [mSystemOp_apply, inner_add_right, real_inner_smul_right, inner_sum,
    real_inner_self_eq_norm_sq]
  congr 2
  exact Finset.sum_congr rfl fun d _ ↦ by rw [← inner_modeGrad_left, real_inner_self_eq_norm_sq]

/-- Positive-definiteness lower bound for `mSystemOp Γ τ ρ μ` when $\tau > 0$ and $\rho > 0$. -/
theorem inner_mSystemOp_self_ge (Γ : Finset (Fin N)) {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ)
    (μ : ℝ) (M : TensorSpace dims) :
    (4 * τ * μ + 1) * ‖M‖ ^ 2 ≤ ⟪M, mSystemOp Γ τ ρ μ M⟫_ℝ := by
  rw [inner_mSystemOp_self_eq]
  have hsum : 0 ≤ τ * ρ * ∑ d ∈ Γ, ‖modeGrad d M‖ ^ 2 :=
    mul_nonneg (mul_nonneg hτ.le hρ.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- For $\tau > 0$, $\rho > 0$, and $\mu \ge 0$, `mSystemOp Γ τ ρ μ` is injective. -/
theorem mSystemOp_injective (Γ : Finset (Fin N)) {τ ρ μ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ)
    (hμ : 0 ≤ μ) : Function.Injective (mSystemOp Γ τ ρ μ (dims := dims)) := by
  rw [injective_iff_map_eq_zero]
  intro M hM
  have hge := inner_mSystemOp_self_ge Γ hτ hρ μ M
  rw [hM, inner_zero_right] at hge
  have hsq : ‖M‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hge (by nlinarith)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- For $\tau > 0$, $\rho > 0$, and $\mu \ge 0$, `mSystemOp Γ τ ρ μ` is surjective. -/
theorem mSystemOp_surjective (Γ : Finset (Fin N)) {τ ρ μ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ)
    (hμ : 0 ≤ μ) : Function.Surjective (mSystemOp Γ τ ρ μ (dims := dims)) :=
  LinearMap.injective_iff_surjective.mp (mSystemOp_injective Γ hτ hρ hμ)

/-- Exact second-order expansion (completing the square) of `mSubproblemObj`. -/
theorem mSubproblemObj_add_sub (Γ : Finset (Fin N)) {τ ρ : ℝ} (hτ : τ ≠ 0) (hρ : ρ ≠ 0)
    (μ : ℝ) (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) (M H : TensorSpace dims) :
    mSubproblemObj Γ τ ρ μ X G B (M + H) - mSubproblemObj Γ τ ρ μ X G B M =
      τ⁻¹ * ⟪mSystemOp Γ τ ρ μ M - mSystemRHS Γ τ ρ X G B, H⟫_ℝ +
        (2 * τ)⁻¹ * ⟪H, mSystemOp Γ τ ρ μ H⟫_ℝ := by
  have hsum_term :
      (∑ d ∈ Γ, (ρ / 2) * ‖modeGrad d (M + H) - G d + ρ⁻¹ • B d‖ ^ 2) -
          (∑ d ∈ Γ, (ρ / 2) * ‖modeGrad d M - G d + ρ⁻¹ • B d‖ ^ 2) =
        (∑ d ∈ Γ, (ρ * ⟪modeGradAdj d (modeGrad d M), H⟫_ℝ -
            ⟪modeGradAdj d (ρ • G d - B d), H⟫_ℝ)) +
          (ρ / 2) * ∑ d ∈ Γ, ‖modeGrad d H‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show modeGrad d (M + H) - G d + ρ⁻¹ • B d =
        (modeGrad d M - G d + ρ⁻¹ • B d) + modeGrad d H by rw [map_add]; abel, norm_add_sq_real]
    have hlin : ρ * ⟪modeGrad d M - G d + ρ⁻¹ • B d, modeGrad d H⟫_ℝ =
        ρ * ⟪modeGradAdj d (modeGrad d M), H⟫_ℝ - ⟪modeGradAdj d (ρ • G d - B d), H⟫_ℝ := by
      have hadj : ∀ A : TensorSpace dims, ⟪A, modeGrad d H⟫_ℝ = ⟪modeGradAdj d A, H⟫_ℝ := fun A ↦
        (real_inner_comm _ _).trans ((inner_modeGrad_left d H A).trans (real_inner_comm _ _))
      rw [← real_inner_smul_left, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hρ, one_smul,
        show ρ • modeGrad d M - ρ • G d + B d = ρ • modeGrad d M - (ρ • G d - B d) by abel,
        inner_sub_left, hadj, hadj, map_smul, real_inner_smul_left]
    linarith
  have hnormM : 2 * μ * ‖M + H‖ ^ 2 - 2 * μ * ‖M‖ ^ 2 = 4 * μ * ⟪M, H⟫_ℝ + 2 * μ * ‖H‖ ^ 2 := by
    rw [norm_add_sq_real]; ring
  have hnormX : (2 * τ)⁻¹ * ‖M + H - X‖ ^ 2 - (2 * τ)⁻¹ * ‖M - X‖ ^ 2 =
      τ⁻¹ * ⟪M - X, H⟫_ℝ + (2 * τ)⁻¹ * ‖H‖ ^ 2 := by
    rw [show M + H - X = (M - X) + H by abel, norm_add_sq_real]; field_simp [hτ]; ring
  have hgrad_inner :
      ⟪mSystemOp Γ τ ρ μ M - mSystemRHS Γ τ ρ X G B, H⟫_ℝ =
        τ * (∑ d ∈ Γ, (ρ * ⟪modeGradAdj d (modeGrad d M), H⟫_ℝ -
            ⟪modeGradAdj d (ρ • G d - B d), H⟫_ℝ)) +
          4 * τ * μ * ⟪M, H⟫_ℝ + ⟪M - X, H⟫_ℝ := by
    rw [inner_sub_left, mSystemOp_apply, mSystemRHS_def, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, sum_inner, sum_inner,
      inner_sub_left, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [mSubproblemObj_def, mSubproblemObj_def, hgrad_inner, inner_mSystemOp_self_eq]
  have hcomb :
      ((∑ d ∈ Γ, (ρ / 2) * ‖modeGrad d (M + H) - G d + ρ⁻¹ • B d‖ ^ 2) +
          2 * μ * ‖M + H‖ ^ 2 + (2 * τ)⁻¹ * ‖M + H - X‖ ^ 2) -
        ((∑ d ∈ Γ, (ρ / 2) * ‖modeGrad d M - G d + ρ⁻¹ • B d‖ ^ 2) +
          2 * μ * ‖M‖ ^ 2 + (2 * τ)⁻¹ * ‖M - X‖ ^ 2) =
      ((∑ d ∈ Γ, (ρ / 2) * ‖modeGrad d (M + H) - G d + ρ⁻¹ • B d‖ ^ 2) -
          (∑ d ∈ Γ, (ρ / 2) * ‖modeGrad d M - G d + ρ⁻¹ • B d‖ ^ 2)) +
        (2 * μ * ‖M + H‖ ^ 2 - 2 * μ * ‖M‖ ^ 2) +
        ((2 * τ)⁻¹ * ‖M + H - X‖ ^ 2 - (2 * τ)⁻¹ * ‖M - X‖ ^ 2) := by ring
  rw [hcomb, hsum_term, hnormM, hnormX]; field_simp [hτ]; ring

/-- **Exact optimality characterization Eq. (15)**: for $\tau > 0$,
$\rho > 0$, and $\mu \ge 0$, $\mathcal{M}$ globally minimizes `mSubproblemObj` if and only if
$\mathrm{mSystemOp}(\mathcal{M}) = \mathrm{mSystemRHS}$. -/
theorem isMinOn_mSubproblemObj_iff (Γ : Finset (Fin N)) {τ ρ μ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ)
    (hμ : 0 ≤ μ) (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) (M : TensorSpace dims) :
    IsMinOn (mSubproblemObj Γ τ ρ μ X G B) Set.univ M ↔
      mSystemOp Γ τ ρ μ M = mSystemRHS Γ τ ρ X G B := by
  have hpos : 0 < 4 * τ * μ + 1 := by nlinarith
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    by_contra hne
    set R := mSystemOp Γ τ ρ μ M - mSystemRHS Γ τ ρ X G B
    have hnormR : 0 < ‖R‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hquadR : 0 < ⟪R, mSystemOp Γ τ ρ μ R⟫_ℝ :=
      lt_of_lt_of_le (mul_pos hpos hnormR) (inner_mSystemOp_self_ge Γ hτ hρ μ R)
    set t := ‖R‖ ^ 2 / ⟪R, mSystemOp Γ τ ρ μ R⟫_ℝ
    have hle : 0 ≤ mSubproblemObj Γ τ ρ μ X G B (M + (-t) • R) -
        mSubproblemObj Γ τ ρ μ X G B M := sub_nonneg.mpr (hmin _)
    rw [mSubproblemObj_add_sub Γ hτ.ne' hρ.ne' μ X G B M ((-t) • R)] at hle
    have hlin : ⟪R, (-t) • R⟫_ℝ = -t * ‖R‖ ^ 2 := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hq : ⟪(-t) • R, mSystemOp Γ τ ρ μ ((-t) • R)⟫_ℝ = t ^ 2 * ⟪R, mSystemOp Γ τ ρ μ R⟫_ℝ := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [show mSystemOp Γ τ ρ μ M - mSystemRHS Γ τ ρ X G B = R from rfl, hlin, hq] at hle
    have hval : τ⁻¹ * (-t * ‖R‖ ^ 2) + (2 * τ)⁻¹ * (t ^ 2 * ⟪R, mSystemOp Γ τ ρ μ R⟫_ℝ) =
        -(2 * τ)⁻¹ * ((‖R‖ ^ 2) ^ 2 / ⟪R, mSystemOp Γ τ ρ μ R⟫_ℝ) := by
      dsimp only [t]; field_simp [hτ.ne', hquadR.ne']; ring
    rw [hval] at hle
    have hneg : 0 < (2 * τ)⁻¹ * ((‖R‖ ^ 2) ^ 2 / ⟪R, mSystemOp Γ τ ρ μ R⟫_ℝ) :=
      mul_pos (inv_pos.mpr (by positivity)) (div_pos (sq_pos_of_pos hnormR) hquadR)
    linarith
  · intro heq M'
    have hdiff := mSubproblemObj_add_sub Γ hτ.ne' hρ.ne' μ X G B M (M' - M)
    rw [add_sub_cancel, heq, sub_self, inner_zero_left, mul_zero, zero_add] at hdiff
    have hquad : 0 ≤ ⟪M' - M, mSystemOp Γ τ ρ μ (M' - M)⟫_ℝ :=
      le_trans (mul_nonneg hpos.le (sq_nonneg _)) (inner_mSystemOp_self_ge Γ hτ hρ μ (M' - M))
    have hnn : 0 ≤ (2 * τ)⁻¹ * ⟪M' - M, mSystemOp Γ τ ρ μ (M' - M)⟫_ℝ :=
      mul_nonneg (inv_nonneg.mpr (by positivity)) hquad
    linarith

/-! #### Multi-dimensional DFT and closed-form solution Eq. (16) -/

/-- Unitary multi-dimensional DFT along all modes $d \in \mathrm{Fin}\,N$, using
`(Matrix.dftMatrix (dims d))ᴴ` on every mode. -/
noncomputable def fullDFT (A : ComplexTensorSpace dims) : ComplexTensorSpace dims :=
  WithLp.toLp 2
    (Matrix.multilinearContract (fun d ↦ (Matrix.dftMatrix (dims d))ᴴ) (WithLp.ofLp A))

theorem fullDFT_def (A : ComplexTensorSpace dims) :
    fullDFT A = WithLp.toLp 2
      (Matrix.multilinearContract (fun d ↦ (Matrix.dftMatrix (dims d))ᴴ) (WithLp.ofLp A)) := by
  rfl

/-- Inverse unitary multi-dimensional DFT along all modes $d \in \mathrm{Fin}\,N$. -/
noncomputable def fullIDFT (A : ComplexTensorSpace dims) : ComplexTensorSpace dims :=
  WithLp.toLp 2 (Matrix.multilinearContract (fun d ↦ Matrix.dftMatrix (dims d)) (WithLp.ofLp A))

theorem fullIDFT_def (A : ComplexTensorSpace dims) :
    fullIDFT A = WithLp.toLp 2
      (Matrix.multilinearContract (fun d ↦ Matrix.dftMatrix (dims d)) (WithLp.ofLp A)) := by rfl

/-- Unnormalized multi-dimensional DFT along all modes:
$\mathrm{F}(\mathcal{A}) = \bigl(\prod_e \sqrt{n_e}\bigr)\, \mathrm{fullDFT}(\mathcal{A})$. -/
noncomputable def unnormalizedFullDFT (A : ComplexTensorSpace dims) : ComplexTensorSpace dims :=
  ((∏ e : Fin N, Real.sqrt (dims e) : ℝ) : ℂ) • fullDFT A

theorem unnormalizedFullDFT_def (A : ComplexTensorSpace dims) :
    unnormalizedFullDFT A = ((∏ e : Fin N, Real.sqrt (dims e) : ℝ) : ℂ) • fullDFT A := by rfl

/-- Inverse unnormalized multi-dimensional DFT along all modes:
$\mathrm{F}^{-1}(\mathcal{A}) = \bigl(\prod_e \sqrt{n_e}\bigr)^{-1}\,
\mathrm{fullIDFT}(\mathcal{A})$. -/
noncomputable def unnormalizedFullIDFT (A : ComplexTensorSpace dims) : ComplexTensorSpace dims :=
  ((∏ e : Fin N, Real.sqrt (dims e) : ℝ) : ℂ)⁻¹ • fullIDFT A

theorem unnormalizedFullIDFT_def (A : ComplexTensorSpace dims) :
    unnormalizedFullIDFT A = ((∏ e : Fin N, Real.sqrt (dims e) : ℝ) : ℂ)⁻¹ • fullIDFT A := by rfl

@[simp] theorem fullIDFT_fullDFT [∀ d : Fin N, NeZero (dims d)] (A : ComplexTensorSpace dims) :
    fullIDFT (fullDFT A) = A := by
  ext idx
  rw [fullIDFT_def, fullDFT_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    Matrix.multilinearContract_multilinearContract]
  have hmul : (fun d ↦ Matrix.dftMatrix (dims d) * (Matrix.dftMatrix (dims d))ᴴ) =
      fun d ↦ (1 : Matrix (Fin (dims d)) (Fin (dims d)) ℂ) :=
    funext fun d ↦ Matrix.dftMatrix_mul_conjTranspose_self (dims d)
  rw [hmul, Matrix.multilinearContract_one]

@[simp] theorem fullDFT_fullIDFT [∀ d : Fin N, NeZero (dims d)] (A : ComplexTensorSpace dims) :
    fullDFT (fullIDFT A) = A := by
  ext idx
  rw [fullDFT_def, fullIDFT_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    Matrix.multilinearContract_multilinearContract]
  have hmul : (fun d ↦ (Matrix.dftMatrix (dims d))ᴴ * Matrix.dftMatrix (dims d)) =
      fun d ↦ (1 : Matrix (Fin (dims d)) (Fin (dims d)) ℂ) :=
    funext fun d ↦ Matrix.dftMatrix_conjTranspose_mul_self (dims d)
  rw [hmul, Matrix.multilinearContract_one]

theorem fullDFT_injective [∀ d : Fin N, NeZero (dims d)] :
    Function.Injective (fullDFT (dims := dims)) := fun _ _ h ↦ by
  simpa only [fullIDFT_fullDFT] using congrArg fullIDFT h

theorem fullIDFT_injective [∀ d : Fin N, NeZero (dims d)] :
    Function.Injective (fullIDFT (dims := dims)) := fun _ _ h ↦ by
  simpa only [fullDFT_fullIDFT] using congrArg fullDFT h

@[simp] theorem fullDFT_zero : fullDFT (0 : ComplexTensorSpace dims) = 0 := by
  ext idx; simp [fullDFT_def]

@[simp] theorem fullDFT_add (A B : ComplexTensorSpace dims) :
    fullDFT (A + B) = fullDFT A + fullDFT B := by
  ext idx; simp [fullDFT_def, Matrix.multilinearContract_add]

@[simp] theorem fullDFT_sub (A B : ComplexTensorSpace dims) :
    fullDFT (A - B) = fullDFT A - fullDFT B := by
  ext idx; simp [fullDFT_def, Matrix.multilinearContract_sub]

@[simp] theorem fullDFT_smul (c : ℂ) (A : ComplexTensorSpace dims) :
    fullDFT (c • A) = c • fullDFT A := by
  ext idx; simp [fullDFT_def, Matrix.multilinearContract_smul]

@[simp] theorem fullIDFT_smul (c : ℂ) (A : ComplexTensorSpace dims) :
    fullIDFT (c • A) = c • fullIDFT A := by
  ext idx; simp [fullIDFT_def, Matrix.multilinearContract_smul]

theorem fullDFT_sum {ι : Type*} (s : Finset ι) (f : ι → ComplexTensorSpace dims) :
    fullDFT (∑ i ∈ s, f i) = ∑ i ∈ s, fullDFT (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, fullDFT_add, ih, Finset.sum_insert ha]

/-- Fourier eigenvalue of the mode-$d$ circular difference matrix $\mathbf{D}_{n_d}$ at frequency
`r : Fin (dims d)`. -/
noncomputable def diffEigenvalue (d : Fin N) (r : Fin (dims d)) : ℂ :=
  Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ diffVec (dims d)) r

theorem diffEigenvalue_def (d : Fin N) (r : Fin (dims d)) :
    diffEigenvalue d r = Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ diffVec (dims d)) r := by
  rfl

/-- Circular difference kernel tensor $\mathcal{D}_d$ for $\nabla_d$, supported on the mode-$d$
fiber through `0` with entries `diffVec (dims d) (-(idx d))`. -/
noncomputable def diffKernelTensor [∀ e : Fin N, NeZero (dims e)] (d : Fin N) : TensorSpace dims :=
  WithLp.toLp 2 fun idx ↦
    if ∀ e : Fin N, e ≠ d → idx e = 0 then diffVec (dims d) (-(idx d)) else 0

theorem diffKernelTensor_def [∀ e : Fin N, NeZero (dims e)] (d : Fin N) (idx : TensorIdx dims) :
    diffKernelTensor d idx =
      if ∀ e : Fin N, e ≠ d → idx e = 0 then diffVec (dims d) (-(idx d)) else 0 := by rfl

private lemma exp_two_pi_I_neg_fin {n : ℕ} [NeZero n] (r j : Fin n) :
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((-j : Fin n) : ℂ) / (n : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (n : ℂ)) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases hj : j = 0
  · subst hj; simp
  · have hneg_val : ((-j : Fin n) : ℕ) = n - (j : ℕ) :=
      Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos n) (Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h))))
    have hsplit :
        2 * Real.pi * Complex.I * (r : ℂ) * ((-j : Fin n) : ℂ) / (n : ℂ) =
          ((r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
            (-2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (n : ℂ)) := by
      rw [hneg_val, Nat.cast_sub j.isLt.le]; push_cast; field_simp [hn]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- The unnormalized multi-dimensional DFT of the circular difference kernel tensor
$\mathcal{D}_d$ equals the 1D Fourier eigenvalue `diffEigenvalue d (ω d)`. -/
theorem unnormalizedFullDFT_diffKernelTensor [∀ e : Fin N, NeZero (dims e)] (d : Fin N)
    (ω : TensorIdx dims) :
    unnormalizedFullDFT (realToComplexTensor (diffKernelTensor d)) ω =
      diffEigenvalue d (ω d) := by
  rw [unnormalizedFullDFT_def, PiLp.smul_apply, smul_eq_mul, fullDFT_def, WithLp.ofLp_toLp,
    Matrix.multilinearContract_apply, Finset.mul_sum]
  have hfactor : ∀ (e : Fin N) (θ : TensorIdx dims),
      (Real.sqrt (dims e) : ℂ) * (Matrix.dftMatrix (dims e))ᴴ (ω e) (θ e) =
        Complex.exp (2 * Real.pi * Complex.I * (ω e : ℂ) * (θ e : ℂ) / (dims e : ℂ)) := by
    intro e θ
    have hsqrt : (Real.sqrt (dims e) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos (dims e)))).ne'
    rw [Matrix.conjTranspose_apply, Matrix.dftMatrix_apply, RCLike.star_def, map_mul, map_inv₀,
      Complex.conj_ofReal, ← Complex.exp_conj,
      show starRingEnd ℂ (-2 * Real.pi * Complex.I * (θ e : ℂ) * (ω e : ℂ) / (dims e : ℂ)) =
        2 * Real.pi * Complex.I * (ω e : ℂ) * (θ e : ℂ) / (dims e : ℂ) by
        simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          Complex.conj_natCast]; ring, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
  let S : Finset (TensorIdx dims) := Finset.univ.filter fun θ ↦ ∀ e : Fin N, e ≠ d → θ e = 0
  calc ∑ θ : TensorIdx dims,
          ((∏ e : Fin N, Real.sqrt (dims e) : ℝ) : ℂ) *
            ((∏ e : Fin N, (Matrix.dftMatrix (dims e))ᴴ (ω e) (θ e)) *
              realToComplexTensor (diffKernelTensor d) θ)
      = ∑ θ : TensorIdx dims,
          (∏ e : Fin N,
            Complex.exp (2 * Real.pi * Complex.I * (ω e : ℂ) * (θ e : ℂ) / (dims e : ℂ))) *
            (diffKernelTensor d θ : ℂ) := Finset.sum_congr rfl fun θ _ ↦ by
        rw [Complex.ofReal_prod, ← mul_assoc, ← Finset.prod_mul_distrib, realToComplexTensor_apply]
        exact congrArg (· * _) (Finset.prod_congr rfl fun e _ ↦ hfactor e θ)
    _ = ∑ θ ∈ S,
          (∏ e : Fin N,
            Complex.exp (2 * Real.pi * Complex.I * (ω e : ℂ) * (θ e : ℂ) / (dims e : ℂ))) *
            (diffKernelTensor d θ : ℂ) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun θ _ hθ ↦ ?_
        have hnot : ¬ ∀ e : Fin N, e ≠ d → θ e = 0 := by simpa [S] using hθ
        simp [diffKernelTensor_def, hnot]
    _ = ∑ s : Fin (dims d),
          Complex.exp (2 * Real.pi * Complex.I * (ω d : ℂ) * (s : ℂ) / (dims d : ℂ)) *
            (diffVec (dims d) (-s) : ℂ) := by
        symm
        refine Finset.sum_bij (fun s _ ↦ Function.update (0 : TensorIdx dims) d s) ?_ ?_ ?_ ?_
        · intro s _; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun e he ↦ by simp [he]
        · intro s₁ _ s₂ _ h; simpa using congrFun h d
        · intro θ hθ
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hθ
          refine ⟨θ d, Finset.mem_univ _, funext fun e ↦ ?_⟩
          by_cases he : e = d
          · subst he; simp
          · simp [he, hθ e he]
        · intro s _
          have hall : ∀ e : Fin N, e ≠ d → Function.update (0 : TensorIdx dims) d s e = 0 :=
            fun e he ↦ by simp [he]
          have hprod :
              (∏ e : Fin N, Complex.exp (2 * Real.pi * Complex.I * (ω e : ℂ) *
                  (Function.update (0 : TensorIdx dims) d s e : ℂ) / (dims e : ℂ))) =
                Complex.exp (2 * Real.pi * Complex.I * (ω d : ℂ) * (s : ℂ) / (dims d : ℂ)) := by
            rw [Finset.prod_eq_single d (fun e _ he ↦ by simp [he])
              (fun hd ↦ False.elim (hd (Finset.mem_univ d)))]
            simp
          rw [hprod, diffKernelTensor_def]
          simp only [Function.update_self]
          split_ifs
          rfl
    _ = diffEigenvalue d (ω d) := by
        rw [← Equiv.sum_comp (Equiv.neg (Fin (dims d))), diffEigenvalue_def,
          Matrix.dftCirculantEigenvalue_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Equiv.neg_apply, neg_neg, Function.comp_apply]
        rw [exp_two_pi_I_neg_fin, mul_comm]

private lemma fullDFT_modeEndo_real [∀ e : Fin N, NeZero (dims e)] (d : Fin N)
    (P : Matrix (Fin (dims d)) (Fin (dims d)) ℝ) (ev : Fin (dims d) → ℂ)
    (hdiag : (Matrix.dftMatrix (dims d))ᴴ * P.map Complex.ofReal * Matrix.dftMatrix (dims d) =
      Matrix.diagonal ev)
    (A : TensorSpace dims) (ω : TensorIdx dims) :
    fullDFT (realToComplexTensor (WithLp.toLp 2 (Matrix.modeEndo d P (WithLp.ofLp A)))) ω =
      ev (ω d) * fullDFT (realToComplexTensor A) ω := by
  have hreal_endo :
      WithLp.ofLp (realToComplexTensor (WithLp.toLp 2 (Matrix.modeEndo d P (WithLp.ofLp A)))) =
        Matrix.modeEndo d (P.map Complex.ofReal) (WithLp.ofLp (realToComplexTensor A)) := by
    funext idx
    simp only [realToComplexTensor_apply, Matrix.modeEndo_apply, Matrix.map_apply,
      Complex.ofReal_sum, Complex.ofReal_mul]
  have hinter :
      (Matrix.dftMatrix (dims d))ᴴ * P.map Complex.ofReal =
        Matrix.diagonal ev * (Matrix.dftMatrix (dims d))ᴴ := by
    calc (Matrix.dftMatrix (dims d))ᴴ * P.map Complex.ofReal
        = (Matrix.dftMatrix (dims d))ᴴ * P.map Complex.ofReal *
            (Matrix.dftMatrix (dims d) * (Matrix.dftMatrix (dims d))ᴴ) := by
          rw [Matrix.dftMatrix_mul_conjTranspose_self, Matrix.mul_one]
      _ = ((Matrix.dftMatrix (dims d))ᴴ * P.map Complex.ofReal * Matrix.dftMatrix (dims d)) *
            (Matrix.dftMatrix (dims d))ᴴ := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ev * (Matrix.dftMatrix (dims d))ᴴ := by rw [hdiag]
  have hmat_eq :
      (fun e : Fin N ↦ (Matrix.dftMatrix (dims e))ᴴ *
          Matrix.singleModeEndo (Θ := fun k ↦ Fin (dims k)) d (P.map Complex.ofReal) e) =
        fun e : Fin N ↦ Matrix.singleModeEndo (Θ := fun k ↦ Fin (dims k)) d (Matrix.diagonal ev) e *
          (Matrix.dftMatrix (dims e))ᴴ := by
    funext e
    by_cases he : e = d
    · subst he; simpa only [Matrix.singleModeEndo_same] using hinter
    · simp [Matrix.singleModeEndo_ne _ _ he]
  rw [fullDFT_def, WithLp.ofLp_toLp, hreal_endo, Matrix.modeEndo_def,
    Matrix.multilinearContract_multilinearContract, hmat_eq,
    ← Matrix.multilinearContract_multilinearContract, ← Matrix.modeEndo_def,
    Matrix.modeEndo_apply, Finset.sum_eq_single (ω d)
      (fun s _ hs ↦ by simp [hs.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp [fullDFT_def]

/-- Diagonalization of `modeGrad d` under `fullDFT`. -/
theorem fullDFT_modeGrad [∀ e : Fin N, NeZero (dims e)] (d : Fin N) (A : TensorSpace dims)
    (ω : TensorIdx dims) :
    fullDFT (realToComplexTensor (modeGrad d A)) ω =
      diffEigenvalue d (ω d) * fullDFT (realToComplexTensor A) ω := by
  have hA : modeGrad d A =
      WithLp.toLp 2 (Matrix.modeEndo d (diffMatrix (dims d)) (WithLp.ofLp A)) :=
    (WithLp.ofLp_injective 2) (modeGrad_def d A)
  rw [hA]
  refine fullDFT_modeEndo_real d (diffMatrix (dims d)) (diffEigenvalue d) ?_ A ω
  rw [diffMatrix_def, Matrix.map_rowCirculant]
  exact Matrix.dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix
    (Complex.ofReal ∘ diffVec (dims d))

/-- Diagonalization of `modeGradAdj d` under `fullDFT`. -/
theorem fullDFT_modeGradAdj [∀ e : Fin N, NeZero (dims e)] (d : Fin N) (A : TensorSpace dims)
    (ω : TensorIdx dims) :
    fullDFT (realToComplexTensor (modeGradAdj d A)) ω =
      star (diffEigenvalue d (ω d)) * fullDFT (realToComplexTensor A) ω := by
  have hA : modeGradAdj d A =
      WithLp.toLp 2 (Matrix.modeEndo d (diffMatrix (dims d))ᵀ (WithLp.ofLp A)) :=
    (WithLp.ofLp_injective 2) (modeGradAdj_def d A)
  rw [hA]
  refine fullDFT_modeEndo_real d (diffMatrix (dims d))ᵀ (fun r ↦ star (diffEigenvalue d r))
    ?_ A ω
  have hct : ((diffMatrix (dims d))ᵀ).map Complex.ofReal =
      ((diffMatrix (dims d)).map Complex.ofReal)ᴴ := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hbase :
      (Matrix.dftMatrix (dims d))ᴴ * (diffMatrix (dims d)).map Complex.ofReal *
          Matrix.dftMatrix (dims d) =
        Matrix.diagonal (diffEigenvalue d) := by
    rw [diffMatrix_def, Matrix.map_rowCirculant]
    exact Matrix.dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix
      (Complex.ofReal ∘ diffVec (dims d))
  have hconj := congrArg Matrix.conjTranspose hbase
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose] at hconj
  rw [hct, Matrix.mul_assoc]
  exact hconj

/-- Diagonalization of $\nabla_d^\top \nabla_d$ under `fullDFT`. -/
theorem fullDFT_modeGradAdj_modeGrad [∀ e : Fin N, NeZero (dims e)] (d : Fin N)
    (A : TensorSpace dims) (ω : TensorIdx dims) :
    fullDFT (realToComplexTensor (modeGradAdj d (modeGrad d A))) ω =
      (star (diffEigenvalue d (ω d)) * diffEigenvalue d (ω d)) *
        fullDFT (realToComplexTensor A) ω := by
  rw [fullDFT_modeGradAdj, fullDFT_modeGrad, mul_assoc]

/-- Frequency-domain denominator of Eq. (16) at multi-index `ω`. -/
noncomputable def mSystemDenom (Γ : Finset (Fin N)) (τ ρ μ : ℝ) (ω : TensorIdx dims) : ℂ :=
  ((4 * τ * μ + 1 : ℝ) : ℂ) +
    ((τ * ρ : ℝ) : ℂ) * ∑ d ∈ Γ, star (diffEigenvalue d (ω d)) * diffEigenvalue d (ω d)

theorem mSystemDenom_def (Γ : Finset (Fin N)) (τ ρ μ : ℝ) (ω : TensorIdx dims) :
    mSystemDenom Γ τ ρ μ ω =
      ((4 * τ * μ + 1 : ℝ) : ℂ) +
        ((τ * ρ : ℝ) : ℂ) * ∑ d ∈ Γ, star (diffEigenvalue d (ω d)) * diffEigenvalue d (ω d) := by
  rfl

private lemma mSystemDenom_eq_ofReal (Γ : Finset (Fin N)) (τ ρ μ : ℝ) (ω : TensorIdx dims) :
    mSystemDenom Γ τ ρ μ ω =
      ((4 * τ * μ + 1 + τ * ρ * ∑ d ∈ Γ, ‖diffEigenvalue d (ω d)‖ ^ 2 : ℝ) : ℂ) := by
  have hsum :
      ∑ d ∈ Γ, star (diffEigenvalue d (ω d)) * diffEigenvalue d (ω d) =
        ((∑ d ∈ Γ, ‖diffEigenvalue d (ω d)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [mSystemDenom_def, hsum, ← Complex.ofReal_mul, ← Complex.ofReal_add]

/-- `mSystemDenom` is real-valued with real part at least $4 \tau \mu + 1$. -/
theorem mSystemDenom_re_ge (Γ : Finset (Fin N)) {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ)
    (μ : ℝ) (ω : TensorIdx dims) :
    4 * τ * μ + 1 ≤ (mSystemDenom Γ τ ρ μ ω).re := by
  rw [mSystemDenom_eq_ofReal, Complex.ofReal_re]
  have hnn : 0 ≤ τ * ρ * ∑ d ∈ Γ, ‖diffEigenvalue d (ω d)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hτ.le hρ.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- `mSystemDenom` has vanishing imaginary part. -/
theorem mSystemDenom_im_eq_zero (Γ : Finset (Fin N)) (τ ρ μ : ℝ) (ω : TensorIdx dims) :
    (mSystemDenom Γ τ ρ μ ω).im = 0 := by
  rw [mSystemDenom_eq_ofReal, Complex.ofReal_im]

/-- For $\tau > 0$, $\rho > 0$, and $\mu \ge 0$, `mSystemDenom Γ τ ρ μ ω ≠ 0` at every frequency. -/
theorem mSystemDenom_ne_zero (Γ : Finset (Fin N)) {τ ρ μ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ)
    (hμ : 0 ≤ μ) (ω : TensorIdx dims) : mSystemDenom Γ τ ρ μ ω ≠ 0 := by
  intro h0
  have hre := mSystemDenom_re_ge Γ hτ hρ μ ω
  rw [h0, Complex.zero_re] at hre
  nlinarith

/-- Frequency-domain numerator of Eq. (16) at multi-index `ω`. -/
noncomputable def mSystemNumer (Γ : Finset (Fin N)) (τ ρ : ℝ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) (ω : TensorIdx dims) : ℂ :=
  fullDFT (realToComplexTensor X) ω +
    (τ : ℂ) * ∑ d ∈ Γ, star (diffEigenvalue d (ω d)) *
      fullDFT (realToComplexTensor (ρ • G d - B d)) ω

theorem mSystemNumer_def (Γ : Finset (Fin N)) (τ ρ : ℝ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) (ω : TensorIdx dims) :
    mSystemNumer Γ τ ρ X G B ω =
      fullDFT (realToComplexTensor X) ω +
        (τ : ℂ) * ∑ d ∈ Γ, star (diffEigenvalue d (ω d)) *
          fullDFT (realToComplexTensor (ρ • G d - B d)) ω := by rfl

private lemma realToComplexTensor_smul_real (c : ℝ) (A : TensorSpace dims) :
    realToComplexTensor (c • A) = (c : ℂ) • realToComplexTensor A := by
  ext idx; simp

private lemma complexTensor_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → ComplexTensorSpace dims) (ω : TensorIdx dims) :
    (∑ i ∈ s, f i) ω = ∑ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Action of `fullDFT` on `mSystemOp`: entrywise multiplication by `mSystemDenom`. -/
theorem fullDFT_mSystemOp [∀ e : Fin N, NeZero (dims e)] (Γ : Finset (Fin N)) (τ ρ μ : ℝ)
    (M : TensorSpace dims) (ω : TensorIdx dims) :
    fullDFT (realToComplexTensor (mSystemOp Γ τ ρ μ M)) ω =
      mSystemDenom Γ τ ρ μ ω * fullDFT (realToComplexTensor M) ω := by
  rw [mSystemOp_apply, map_add, realToComplexTensor_smul_real, realToComplexTensor_smul_real,
    fullDFT_add, fullDFT_smul, fullDFT_smul, map_sum, fullDFT_sum]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, complexTensor_sum_apply]
  have hsum_diag :
      ∑ d ∈ Γ, fullDFT (realToComplexTensor (modeGradAdj d (modeGrad d M))) ω =
        (∑ d ∈ Γ, star (diffEigenvalue d (ω d)) * diffEigenvalue d (ω d)) *
          fullDFT (realToComplexTensor M) ω := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ ↦ fullDFT_modeGradAdj_modeGrad d M ω
  rw [hsum_diag, mSystemDenom_def]; ring

/-- Action of `fullDFT` on `mSystemRHS`: equals `mSystemNumer`. -/
theorem fullDFT_mSystemRHS [∀ e : Fin N, NeZero (dims e)] (Γ : Finset (Fin N)) (τ ρ : ℝ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) (ω : TensorIdx dims) :
    fullDFT (realToComplexTensor (mSystemRHS Γ τ ρ X G B)) ω =
      mSystemNumer Γ τ ρ X G B ω := by
  rw [mSystemRHS_def, map_add, realToComplexTensor_smul_real, fullDFT_add, fullDFT_smul,
    map_sum, fullDFT_sum]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, complexTensor_sum_apply]
  rw [mSystemNumer_def, add_comm]
  congr 2
  exact Finset.sum_congr rfl fun d _ ↦ fullDFT_modeGradAdj d (ρ • G d - B d) ω

/-- Complex-valued multi-dimensional FFT formula of Eq. (16). -/
noncomputable def mSubproblemFFTSolC (Γ : Finset (Fin N)) (τ ρ μ : ℝ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) : ComplexTensorSpace dims :=
  fullIDFT (WithLp.toLp 2 fun ω ↦ mSystemNumer Γ τ ρ X G B ω / mSystemDenom Γ τ ρ μ ω)

theorem mSubproblemFFTSolC_def (Γ : Finset (Fin N)) (τ ρ μ : ℝ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) :
    mSubproblemFFTSolC Γ τ ρ μ X G B =
      fullIDFT (WithLp.toLp 2 fun ω ↦ mSystemNumer Γ τ ρ X G B ω / mSystemDenom Γ τ ρ μ ω) := by
  rfl

/-- Exact match between `mSubproblemFFTSolC` and the unnormalized multi-dimensional FFT formula
Eq. (16) (`main.tex` L482–486) written in terms of
`unnormalizedFullDFT` and the circular difference kernel tensors `diffKernelTensor d`. -/
theorem mSubproblemFFTSolC_eq_unnormalizedFullDFT [∀ e : Fin N, NeZero (dims e)]
    (Γ : Finset (Fin N)) (τ ρ μ : ℝ) (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) :
    mSubproblemFFTSolC Γ τ ρ μ X G B =
      unnormalizedFullIDFT (WithLp.toLp 2 fun ω ↦
        (unnormalizedFullDFT (realToComplexTensor X) ω +
          (τ : ℂ) * ∑ d ∈ Γ,
            star (unnormalizedFullDFT (realToComplexTensor (diffKernelTensor d)) ω) *
              unnormalizedFullDFT (realToComplexTensor (ρ • G d - B d)) ω) /
        (((4 * τ * μ + 1 : ℝ) : ℂ) +
          ((τ * ρ : ℝ) : ℂ) * ∑ d ∈ Γ,
            star (unnormalizedFullDFT (realToComplexTensor (diffKernelTensor d)) ω) *
              unnormalizedFullDFT (realToComplexTensor (diffKernelTensor d)) ω)) := by
  let s : ℂ := ((∏ e : Fin N, Real.sqrt (dims e) : ℝ) : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Finset.prod_pos fun e _ ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos (dims e)))).ne'
  have harg :
      (WithLp.toLp 2 fun ω ↦
          (unnormalizedFullDFT (realToComplexTensor X) ω +
            (τ : ℂ) * ∑ d ∈ Γ,
              star (unnormalizedFullDFT (realToComplexTensor (diffKernelTensor d)) ω) *
                unnormalizedFullDFT (realToComplexTensor (ρ • G d - B d)) ω) /
          (((4 * τ * μ + 1 : ℝ) : ℂ) +
            ((τ * ρ : ℝ) : ℂ) * ∑ d ∈ Γ,
              star (unnormalizedFullDFT (realToComplexTensor (diffKernelTensor d)) ω) *
                unnormalizedFullDFT (realToComplexTensor (diffKernelTensor d)) ω)) =
        s • (WithLp.toLp 2 fun ω ↦ mSystemNumer Γ τ ρ X G B ω / mSystemDenom Γ τ ρ μ ω) := by
    ext ω
    simp_rw [unnormalizedFullDFT_diffKernelTensor]
    simp only [unnormalizedFullDFT_def, PiLp.smul_apply, smul_eq_mul, mSystemNumer_def,
      mSystemDenom_def]
    change (s * fullDFT (realToComplexTensor X) ω +
        (τ : ℂ) * ∑ d ∈ Γ, star (diffEigenvalue d (ω d)) *
          (s * fullDFT (realToComplexTensor (ρ • G d - B d)) ω)) / _ = _
    have hnum :
        s * fullDFT (realToComplexTensor X) ω +
            (τ : ℂ) * ∑ d ∈ Γ, star (diffEigenvalue d (ω d)) *
              (s * fullDFT (realToComplexTensor (ρ • G d - B d)) ω) =
          s * (fullDFT (realToComplexTensor X) ω +
            (τ : ℂ) * ∑ d ∈ Γ, star (diffEigenvalue d (ω d)) *
              fullDFT (realToComplexTensor (ρ • G d - B d)) ω) := by
      have hsum :
          ∑ d ∈ Γ, star (diffEigenvalue d (ω d)) *
              (s * fullDFT (realToComplexTensor (ρ • G d - B d)) ω) =
            s * ∑ d ∈ Γ, star (diffEigenvalue d (ω d)) *
              fullDFT (realToComplexTensor (ρ • G d - B d)) ω := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
      rw [hsum]; ring
    rw [hnum, mul_div_assoc]
  rw [unnormalizedFullIDFT_def, harg, fullIDFT_smul, smul_smul, inv_mul_cancel₀ hs, one_smul,
    mSubproblemFFTSolC_def]

/-- Real tensor extracted from the multi-dimensional FFT formula Eq. (16). -/
noncomputable def mSubproblemFFTSol (Γ : Finset (Fin N)) (τ ρ μ : ℝ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) : TensorSpace dims :=
  WithLp.toLp 2 fun idx ↦ (mSubproblemFFTSolC Γ τ ρ μ X G B idx).re

theorem mSubproblemFFTSol_def (Γ : Finset (Fin N)) (τ ρ μ : ℝ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) :
    mSubproblemFFTSol Γ τ ρ μ X G B =
      WithLp.toLp 2 fun idx ↦ (mSubproblemFFTSolC Γ τ ρ μ X G B idx).re := by rfl

/-- Exact reality of Eq. (16): for $\tau > 0$, $\rho > 0$, $\mu \ge 0$,
the complex FFT formula `mSubproblemFFTSolC` is automatically real-valued. -/
theorem realToComplexTensor_mSubproblemFFTSol [∀ e : Fin N, NeZero (dims e)]
    (Γ : Finset (Fin N)) {τ ρ μ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hμ : 0 ≤ μ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) :
    realToComplexTensor (mSubproblemFFTSol Γ τ ρ μ X G B) = mSubproblemFFTSolC Γ τ ρ μ X G B := by
  obtain ⟨M, hM⟩ := mSystemOp_surjective (dims := dims) Γ hτ hρ hμ (mSystemRHS Γ τ ρ X G B)
  have hfreq : fullDFT (realToComplexTensor M) =
      WithLp.toLp 2 fun ω ↦ mSystemNumer Γ τ ρ X G B ω / mSystemDenom Γ τ ρ μ ω := by
    ext ω
    have heq := congrArg (fun Z : TensorSpace dims ↦ fullDFT (realToComplexTensor Z) ω) hM
    rw [fullDFT_mSystemOp, fullDFT_mSystemRHS] at heq
    exact eq_div_of_mul_eq (mSystemDenom_ne_zero Γ hτ hρ hμ ω) (by simpa [mul_comm] using heq)
  have hC : realToComplexTensor M = mSubproblemFFTSolC Γ τ ρ μ X G B := by
    rw [mSubproblemFFTSolC_def, ← hfreq, fullIDFT_fullDFT]
  have hR : M = mSubproblemFFTSol Γ τ ρ μ X G B := by
    ext idx
    change M idx = (mSubproblemFFTSolC Γ τ ρ μ X G B idx).re
    rw [← hC, realToComplexTensor_apply, Complex.ofReal_re]
  rw [← hR, hC]

/-- **Eq. (16) solves Eq. (15)**. -/
theorem mSystemOp_mSubproblemFFTSol [∀ e : Fin N, NeZero (dims e)]
    (Γ : Finset (Fin N)) {τ ρ μ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hμ : 0 ≤ μ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) :
    mSystemOp Γ τ ρ μ (mSubproblemFFTSol Γ τ ρ μ X G B) = mSystemRHS Γ τ ρ X G B := by
  apply realToComplexTensor_injective
  apply fullDFT_injective
  ext ω
  rw [fullDFT_mSystemOp, fullDFT_mSystemRHS,
    realToComplexTensor_mSubproblemFFTSol Γ hτ hρ hμ X G B,
    mSubproblemFFTSolC_def, fullDFT_fullIDFT, WithLp.ofLp_toLp]
  exact mul_div_cancel₀ _ (mSystemDenom_ne_zero Γ hτ hρ hμ ω)

/-- **Global optimality of the multi-dimensional FFT solution Eq. (16)**
for the ADMM $\mathcal{M}$-subproblem. -/
theorem isMinOn_mSubproblemFFTSol [∀ e : Fin N, NeZero (dims e)]
    (Γ : Finset (Fin N)) {τ ρ μ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hμ : 0 ≤ μ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) :
    IsMinOn (mSubproblemObj Γ τ ρ μ X G B) Set.univ (mSubproblemFFTSol Γ τ ρ μ X G B) :=
  (isMinOn_mSubproblemObj_iff Γ hτ hρ hμ X G B _).mpr
    (mSystemOp_mSubproblemFFTSol Γ hτ hρ hμ X G B)

/-- **Uniqueness of the ADMM $\mathcal{M}$-subproblem minimizer**: any global minimizer of
`mSubproblemObj` equals `mSubproblemFFTSol`. -/
theorem eq_mSubproblemFFTSol_of_isMinOn [∀ e : Fin N, NeZero (dims e)]
    (Γ : Finset (Fin N)) {τ ρ μ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hμ : 0 ≤ μ)
    (X : TensorSpace dims) (G B : Fin N → TensorSpace dims) {M : TensorSpace dims}
    (hM : IsMinOn (mSubproblemObj Γ τ ρ μ X G B) Set.univ M) :
    M = mSubproblemFFTSol Γ τ ρ μ X G B := by
  apply mSystemOp_injective Γ hτ hρ hμ
  rw [(isMinOn_mSubproblemObj_iff Γ hτ hρ hμ X G B M).mp hM,
    mSystemOp_mSubproblemFFTSol Γ hτ hρ hμ X G B]

end ADMMMSubproblem

/-! ### 3. Complex von Neumann trace inequality and matrix $f$-shrinkage proximal theorem -/

section MatrixFShrinkage

/-- Rectangular diagonal complex matrix of size $m \times n$ with diagonal entries
`s : Fin (min m n) → ℂ`. -/
def rectDiagC (m n : ℕ) (s : Fin (min m n) → ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if h : i.1 = j.1 then s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0

theorem rectDiagC_def (m n : ℕ) (s : Fin (min m n) → ℂ) :
    rectDiagC m n s =
      Matrix.of fun i j ↦ if h : i.1 = j.1 then s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0 := by
  rfl

@[simp] theorem rectDiagC_apply (m n : ℕ) (s : Fin (min m n) → ℂ) (i : Fin m) (j : Fin n) :
    rectDiagC m n s i j =
      if h : i.1 = j.1 then s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0 := by rfl

/-- Any $m \times n$ complex matrix whose off-diagonal entries vanish equals `rectDiagC` of its
main diagonal. -/
theorem eq_rectDiagC_of_diag {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℂ} {s : Fin (min m n) → ℂ}
    (hoff : ∀ (i : Fin m) (j : Fin n), i.1 ≠ j.1 → S i j = 0)
    (hdiag : ∀ k : Fin (min m n),
      S (Fin.castLE (min_le_left m n) k) (Fin.castLE (min_le_right m n) k) = s k) :
    S = rectDiagC m n s := by
  ext i j
  rw [rectDiagC_apply]
  by_cases h : i.1 = j.1
  · simp only [h, ↓reduceDIte]
    have hk := hdiag ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩
    have hi : Fin.castLE (min_le_left m n) ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ = i := Fin.ext rfl
    have hj : Fin.castLE (min_le_right m n) ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ = j := Fin.ext h
    rw [hi, hj] at hk
    exact hk.trans (congrArg s (Fin.ext h))
  · simp only [h, ↓reduceDIte]; exact hoff i j h

private lemma basisFun_coord {n : ℕ} (k j : Fin n) :
    (EuclideanSpace.basisFun (Fin n) ℂ k) j = if j = k then 1 else 0 := by
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]

private lemma toEuclideanLin_basisFun_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (k : Fin n) (i : Fin m) :
    Matrix.toEuclideanLin A (EuclideanSpace.basisFun (Fin n) ℂ k) i = A i k := by
  change (A *ᵥ WithLp.ofLp (EuclideanSpace.basisFun (Fin n) ℂ k)) i = A i k
  simp [Matrix.mulVec, dotProduct]

private lemma trace_conjTranspose_mul_eq_sum_inner {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℂ) :
    (Mᴴ * N).trace =
      ∑ k : Fin n,
        ⟪Matrix.toEuclideanLin M (EuclideanSpace.basisFun (Fin n) ℂ k),
          Matrix.toEuclideanLin N (EuclideanSpace.basisFun (Fin n) ℂ k)⟫_ℂ := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanLin_basisFun_apply, toEuclideanLin_basisFun_apply, RCLike.inner_apply,
    Matrix.conjTranspose_apply, RCLike.star_def, mul_comm]

private lemma re_trace_conjTranspose_self_eq_frobenius_sq {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) :
    (Mᴴ * M).trace.re = ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, Matrix.conjTranspose_apply,
    RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact Finset.sum_comm

private lemma trace_conjTranspose_mul_eq_sum_svd {m n p : ℕ} (M N : Matrix (Fin m) (Fin n) ℂ)
    {v : Fin p → EuclideanSpace ℂ (Fin n)} {w : Fin p → EuclideanSpace ℂ (Fin m)}
    (hM : Matrix.toEuclideanLin M = ∑ j : Fin p,
      ((Matrix.toEuclideanLin M).singularValues j : ℂ) •
        (InnerProductSpace.rankOne ℂ (w j) (v j)).toLinearMap) :
    (Mᴴ * N).trace =
      ∑ j : Fin p, ((Matrix.toEuclideanLin M).singularValues j : ℂ) *
        ⟪w j, Matrix.toEuclideanLin N (v j)⟫_ℂ := by
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  rw [trace_conjTranspose_mul_eq_sum_inner]
  have hstep :
      ∑ k : Fin n, ⟪Matrix.toEuclideanLin M (e k), Matrix.toEuclideanLin N (e k)⟫_ℂ =
        ∑ k : Fin n, ∑ j : Fin p,
          ((Matrix.toEuclideanLin M).singularValues j : ℂ) *
            ⟪e k, v j⟫_ℂ * ⟪w j, Matrix.toEuclideanLin N (e k)⟫_ℂ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [hM]
    simp only [LinearMap.coe_sum, LinearMap.coe_smul, ContinuousLinearMap.coe_coe,
      Finset.sum_apply, Pi.smul_apply, InnerProductSpace.rankOne_apply, sum_inner,
      inner_smul_left, Complex.conj_ofReal, inner_conj_symm]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hN : ⟪w j, Matrix.toEuclideanLin N (v j)⟫_ℂ =
      ∑ k : Fin n, ⟪e k, v j⟫_ℂ * ⟪w j, Matrix.toEuclideanLin N (e k)⟫_ℂ := by
    conv_lhs => rw [← e.sum_repr' (v j)]
    rw [map_sum, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, inner_smul_right]
  rw [hN, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Complex von Neumann trace inequality**: for any $M, N \in \mathbb{C}^{m \times n}$,
$\mathrm{Re}\,\mathrm{tr}(M^* N) \le \sum_{j=1}^{\min(m, n)} \sigma_j(M) \sigma_j(N)$. -/
theorem re_trace_conjTranspose_mul_le_sum_singularValues {m n : ℕ}
    (M N : Matrix (Fin m) (Fin n) ℂ) :
    (Mᴴ * N).trace.re ≤
      ∑ j : Fin (min m n),
        (Matrix.toEuclideanLin M).singularValues j *
          (Matrix.toEuclideanLin N).singularValues j := by
  obtain ⟨v, w, hv, hw, hM⟩ :=
    (Matrix.toEuclideanLin M).exists_orthonormal_eq_sum_singularValues_smul_rankOne
  have hre :
      (Mᴴ * N).trace.re =
        ∑ j : Fin (min (Module.finrank ℂ (EuclideanSpace ℂ (Fin n)))
            (Module.finrank ℂ (EuclideanSpace ℂ (Fin m)))),
          (Matrix.toEuclideanLin M).singularValues j *
            RCLike.re ⟪w j, Matrix.toEuclideanLin N (v j)⟫_ℂ := by
    rw [trace_conjTranspose_mul_eq_sum_svd M N hM, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hkyfan := (Matrix.toEuclideanLin N).sum_antitone_mul_re_inner_le_sum_mul_singularValues
    w v hw hv (w := (Matrix.toEuclideanLin M).singularValues)
    (fun i _ ↦ (Matrix.toEuclideanLin M).singularValues_antitone (Nat.le_succ i))
    ((Matrix.toEuclideanLin M).singularValues_nonneg _)
  have hp : min (Module.finrank ℂ (EuclideanSpace ℂ (Fin n)))
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin m))) = min m n := by
    simp [finrank_euclideanSpace, min_comm]
  have hreindex :
      ∑ j : Fin (min (Module.finrank ℂ (EuclideanSpace ℂ (Fin n)))
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin m)))),
          (Matrix.toEuclideanLin M).singularValues j *
            (Matrix.toEuclideanLin N).singularValues j =
        ∑ j : Fin (min m n),
          (Matrix.toEuclideanLin M).singularValues j *
            (Matrix.toEuclideanLin N).singularValues j :=
    (Equiv.sum_comp (finCongr hp.symm) _).symm.trans <|
      Finset.sum_congr rfl fun j _ ↦ by simp [finCongr_apply]
  linarith [hre, hkyfan, hreindex]

/-- Squared Frobenius norm of a complex matrix equals the sum of its squared singular values. -/
theorem sum_sq_singularValues_eq_frobenius_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    ∑ j : Fin (min m n), (Matrix.toEuclideanLin M).singularValues j ^ 2 =
      ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
  obtain ⟨v, w, hv, hw, hM⟩ :=
    (Matrix.toEuclideanLin M).exists_orthonormal_eq_sum_singularValues_smul_rankOne
  have htr :
      (Mᴴ * M).trace =
        ∑ j : Fin (min (Module.finrank ℂ (EuclideanSpace ℂ (Fin n)))
            (Module.finrank ℂ (EuclideanSpace ℂ (Fin m)))),
          (((Matrix.toEuclideanLin M).singularValues j ^ 2 : ℝ) : ℂ) := by
    rw [trace_conjTranspose_mul_eq_sum_svd M M hM]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hMv : Matrix.toEuclideanLin M (v j) =
        ((Matrix.toEuclideanLin M).singularValues j : ℂ) • w j := by
      conv_lhs => rw [hM]
      simp only [LinearMap.coe_sum, LinearMap.coe_smul, ContinuousLinearMap.coe_coe,
        Finset.sum_apply, Pi.smul_apply, InnerProductSpace.rankOne_apply,
        orthonormal_iff_ite.mp hv, ite_smul, one_smul, zero_smul, smul_ite, smul_zero]
      rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [hl])
        (fun h ↦ False.elim (h (Finset.mem_univ j)))]
      simp
    rw [hMv, inner_smul_right, (orthonormal_iff_ite.mp hw) j j]
    simp only [↓reduceIte, mul_one]
    push_cast; ring
  have hre := congrArg Complex.re htr
  rw [re_trace_conjTranspose_self_eq_frobenius_sq, Complex.re_sum] at hre
  have hp : min (Module.finrank ℂ (EuclideanSpace ℂ (Fin n)))
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin m))) = min m n := by
    simp [finrank_euclideanSpace, min_comm]
  rw [hre]
  symm
  refine (Equiv.sum_comp (finCongr hp.symm) _).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_re]; simp [finCongr_apply]

/-- **Hoffman–Wielandt / Mirsky singular-value Frobenius distance lower bound**:
$\sum_j (\sigma_j(G) - \sigma_j(T))^2 \le \|G - T\|_F^2$. -/
theorem sum_sq_sub_singularValues_le_frobenius_sq {m n : ℕ} (G T : Matrix (Fin m) (Fin n) ℂ) :
    ∑ j : Fin (min m n),
        ((Matrix.toEuclideanLin G).singularValues j -
          (Matrix.toEuclideanLin T).singularValues j) ^ 2 ≤
      ∑ i : Fin m, ∑ j : Fin n, ‖G i j - T i j‖ ^ 2 := by
  have hexp :
      ∑ i : Fin m, ∑ j : Fin n, ‖G i j - T i j‖ ^ 2 =
        (∑ i : Fin m, ∑ j : Fin n, ‖G i j‖ ^ 2) +
          (∑ i : Fin m, ∑ j : Fin n, ‖T i j‖ ^ 2) - 2 * (Gᴴ * T).trace.re := by
    have htr : (Gᴴ * T).trace.re =
        ∑ i : Fin m, ∑ j : Fin n, ((starRingEnd ℂ) (G i j) * T i j).re := by
      rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, Matrix.conjTranspose_apply,
        RCLike.star_def]
    have hpoint : ∀ z w : ℂ, ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * ((starRingEnd ℂ) z * w).re :=
      fun z w ↦ by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]; ring
    rw [htr, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hpoint (G i j) (T i j)
  have hsq :
      ∑ j : Fin (min m n),
          ((Matrix.toEuclideanLin G).singularValues j -
            (Matrix.toEuclideanLin T).singularValues j) ^ 2 =
        (∑ j : Fin (min m n), (Matrix.toEuclideanLin G).singularValues j ^ 2) +
          (∑ j : Fin (min m n), (Matrix.toEuclideanLin T).singularValues j ^ 2) -
          2 * ∑ j : Fin (min m n),
            (Matrix.toEuclideanLin G).singularValues j *
              (Matrix.toEuclideanLin T).singularValues j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, hsq, ← sum_sq_singularValues_eq_frobenius_sq G,
    ← sum_sq_singularValues_eq_frobenius_sq T]
  linarith [re_trace_conjTranspose_mul_le_sum_singularValues G T]

/-- Unitary invariance of the squared Frobenius norm under left and right unitary multiplication. -/
theorem frobenius_sq_unitary_mul_mul_conjTranspose {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℂ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (A : Matrix (Fin m) (Fin n) ℂ) :
    ∑ i : Fin m, ∑ j : Fin n, ‖(U * A * Vᴴ) i j‖ ^ 2 =
      ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  rw [← re_trace_conjTranspose_self_eq_frobenius_sq,
    ← re_trace_conjTranspose_self_eq_frobenius_sq]
  congr 1
  calc ((U * A * Vᴴ)ᴴ * (U * A * Vᴴ)).trace
      = (V * (Aᴴ * (Uᴴ * U) * A) * Vᴴ).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (V * (Aᴴ * A) * Vᴴ).trace := by rw [hU, Matrix.mul_one]
    _ = (Vᴴ * (V * (Aᴴ * A))).trace := Matrix.trace_mul_comm (V * (Aᴴ * A)) Vᴴ
    _ = ((Vᴴ * V) * (Aᴴ * A)).trace := by rw [Matrix.mul_assoc]
    _ = (Aᴴ * A).trace := by rw [hV, Matrix.one_mul]

/-- Singular values of `U * rectDiagC m n (fun k ↦ (s k : ℂ)) * Vᴴ` equal `s` whenever `U, V`
are unitary and `s` is nonnegative and antitone. -/
theorem singularValues_unitary_mul_rectDiagC_mul_conjTranspose {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℂ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    {s : Fin (min m n) → ℝ} (hs_nonneg : ∀ k, 0 ≤ s k) (hs_anti : Antitone s)
    (i : Fin (min m n)) :
    (Matrix.toEuclideanLin (U * rectDiagC m n (fun k ↦ (s k : ℂ)) * Vᴴ)).singularValues i =
      s i := by
  let D : Matrix (Fin m) (Fin n) ℂ := rectDiagC m n (fun k ↦ (s k : ℂ))
  let Uu : Matrix.unitaryGroup (Fin m) ℂ := ⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU⟩
  let VHu : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨Vᴴ, Matrix.mem_unitaryGroup_iff.mpr
      (by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hV)⟩
  let Uiso := Matrix.UnitaryGroup.toLinearIsometryEquiv Uu
  let VHiso := Matrix.UnitaryGroup.toLinearIsometryEquiv VHu
  have hcomp :
      Matrix.toEuclideanLin (U * D * Vᴴ) =
        (Uiso : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) ∘ₗ
          Matrix.toEuclideanLin D ∘ₗ
          (VHiso : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) := by
    ext x r
    change ((U * D * Vᴴ) *ᵥ WithLp.ofLp x) r =
      (Uiso (Matrix.toEuclideanLin D (VHiso x))).ofLp r
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    change ((U * D * Vᴴ) *ᵥ WithLp.ofLp x) r = (U *ᵥ (D *ᵥ (Vᴴ *ᵥ WithLp.ofLp x))) r
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  let μ : Fin n → ℝ := fun j ↦ if h : j.1 < m then s ⟨j.1, Nat.lt_min.2 ⟨h, j.2⟩⟩ ^ 2 else 0
  have hμ_anti : Antitone μ := fun j₁ j₂ hj ↦ by
    dsimp only [μ]
    by_cases h2 : j₂.1 < m
    · have h1 : j₁.1 < m := lt_of_le_of_lt hj h2
      simp only [h1, h2, ↓reduceDIte]
      exact pow_le_pow_left₀ (hs_nonneg _) (hs_anti (Fin.mk_le_mk.mpr hj)) 2
    · by_cases h1 : j₁.1 < m
      · simp only [h1, h2, ↓reduceDIte]; exact sq_nonneg _
      · simp [h1, h2]
  have heig : ∀ j : Fin n,
      (LinearMap.adjoint (Matrix.toEuclideanLin D) ∘ₗ Matrix.toEuclideanLin D) (e j) =
        (μ j : ℂ) • e j := fun j ↦ by
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext k
    have hmul : (Matrix.toEuclideanLin Dᴴ (Matrix.toEuclideanLin D (e j))) k = (Dᴴ * D) k j := by
      change (Dᴴ *ᵥ (D *ᵥ WithLp.ofLp (e j))) k = (Dᴴ * D) k j
      rw [Matrix.mulVec_mulVec]; simp [e, Matrix.mulVec, dotProduct]
    rw [hmul, Matrix.mul_apply, PiLp.smul_apply, smul_eq_mul, basisFun_coord]
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte, mul_one]
      by_cases hkm : k.1 < m
      · simp only [μ, hkm, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨k.1, hkm⟩
          (fun r _ hr ↦ by simp [D, Matrix.conjTranspose_apply, rectDiagC_apply,
            show r.1 ≠ k.1 from fun h ↦ hr (Fin.ext h)])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [D, Matrix.conjTranspose_apply, rectDiagC_apply, RCLike.star_def, sq]
      · simp only [μ, hkm, ↓reduceDIte, Complex.ofReal_zero]
        exact Finset.sum_eq_zero fun r _ ↦ by
          simp [D, Matrix.conjTranspose_apply, rectDiagC_apply, show r.1 ≠ k.1 by omega]
    · simp only [hkj, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hrk : r.1 = k.1
      · simp [D, Matrix.conjTranspose_apply, rectDiagC_apply,
          show r.1 ≠ j.1 from fun h ↦ hkj (Fin.ext (hrk.symm.trans h))]
      · simp [D, Matrix.conjTranspose_apply, rectDiagC_apply, hrk]
  have hsq := (Matrix.toEuclideanLin D).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    e hμ_anti heig (Fin.castLE (min_le_right m n) i)
  have him : (Fin.castLE (min_le_right m n) i : ℕ) < m :=
    lt_of_lt_of_le i.isLt (min_le_left m n)
  have hμi : μ (Fin.castLE (min_le_right m n) i) = s i ^ 2 := by
    simp only [μ, him, ↓reduceDIte]; rfl
  rw [Fin.val_castLE, hμi] at hsq
  exact (sq_eq_sq₀ ((Matrix.toEuclideanLin D).singularValues_nonneg _) (hs_nonneg i)).mp hsq

/-- Any scalar proximal selector `proxF` minimizing $s \mapsto f(s) + (2\eta)^{-1} (s - t)^2$
over $s \ge 0$ is automatically monotone on $[0, \infty)$. -/
theorem monotoneOn_of_prox_min {f proxF : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hprox_nonneg : ∀ t ≥ 0, 0 ≤ proxF t)
    (hprox_min : ∀ t ≥ 0, ∀ s ≥ 0,
      f (proxF t) + (2 * η)⁻¹ * (proxF t - t) ^ 2 ≤ f s + (2 * η)⁻¹ * (s - t) ^ 2) :
    MonotoneOn proxF (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have h1 := hprox_min t₁ ht₁ (proxF t₂) (hprox_nonneg t₂ ht₂)
    have h2 := hprox_min t₂ ht₂ (proxF t₁) (hprox_nonneg t₁ ht₁)
    have hcancel :
        (proxF t₁ - t₁) ^ 2 + (proxF t₂ - t₂) ^ 2 ≤
          (proxF t₂ - t₁) ^ 2 + (proxF t₁ - t₂) ^ 2 :=
      le_of_mul_le_mul_left (by linarith) (inv_pos.mpr (by positivity : 0 < 2 * η))
    have hprod : 0 ≤ 2 * (proxF t₂ - proxF t₁) * (t₂ - t₁) := by linarith
    nlinarith

/-- Singular values of the matrix $f$-shrinkage output
$G_* = U \, \mathrm{diag}(\mathrm{proxF}(\sigma_i(T))) \, V^*$ equal
$\mathrm{proxF}(\sigma_i(T))$ for every $i < \min(m, n)$. -/
theorem singularValues_matrix_f_shrinkage {m n : ℕ}
    {T : Matrix (Fin m) (Fin n) ℂ}
    {U : Matrix (Fin m) (Fin m) ℂ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    {proxF : ℝ → ℝ} (hprox_nonneg : ∀ t ≥ 0, 0 ≤ proxF t)
    (hprox_mono : MonotoneOn proxF (Set.Ici 0)) (i : Fin (min m n)) :
    (Matrix.toEuclideanLin
      (U * rectDiagC m n (fun k ↦ (proxF ((Matrix.toEuclideanLin T).singularValues k) : ℂ)) *
        Vᴴ)).singularValues i = proxF ((Matrix.toEuclideanLin T).singularValues i) := by
  refine singularValues_unitary_mul_rectDiagC_mul_conjTranspose hU hV
    (fun k ↦ hprox_nonneg _ ((Matrix.toEuclideanLin T).singularValues_nonneg k))
    (fun j₁ j₂ hj ↦ hprox_mono
      ((Matrix.toEuclideanLin T).singularValues_nonneg j₂)
      ((Matrix.toEuclideanLin T).singularValues_nonneg j₁)
      ((Matrix.toEuclideanLin T).singularValues_antitone hj)) i

private lemma frobenius_sq_rectDiagC {m n : ℕ} (s : Fin (min m n) → ℝ) :
    ∑ i : Fin m, ∑ j : Fin n, ‖rectDiagC m n (fun k ↦ (s k : ℂ)) i j‖ ^ 2 =
      ∑ k : Fin (min m n), s k ^ 2 := by
  have hinner : ∀ i : Fin m,
      ∑ j : Fin n, ‖rectDiagC m n (fun k ↦ (s k : ℂ)) i j‖ ^ 2 =
        if h : i.1 < n then s ⟨i.1, Nat.lt_min.2 ⟨i.2, h⟩⟩ ^ 2 else 0 := fun i ↦ by
    by_cases h : i.1 < n
    · rw [Finset.sum_eq_single ⟨i.1, h⟩
        (fun j _ hj ↦ by simp [rectDiagC_apply, show i.1 ≠ j.1 from fun e ↦ hj (Fin.ext e.symm)])
        (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
      simp [rectDiagC_apply, h]
    · simp only [h, ↓reduceDIte]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [rectDiagC_apply, show i.1 ≠ j.1 by omega]
  simp_rw [hinner]
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 < n
  have hsub :
      ∑ i : Fin m, (if h : i.1 < n then s ⟨i.1, Nat.lt_min.2 ⟨i.2, h⟩⟩ ^ 2 else 0) =
        ∑ i ∈ S, (if h : i.1 < n then s ⟨i.1, Nat.lt_min.2 ⟨i.2, h⟩⟩ ^ 2 else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    have hnot : ¬ i.1 < n := by simpa [S] using hi
    simp [hnot]
  rw [hsub]
  symm
  refine Finset.sum_bij (fun k _ ↦ Fin.castLE (min_le_left m n) k)
    (fun k _ ↦ by simp [S, lt_of_lt_of_le k.isLt (min_le_right m n)])
    (fun k₁ _ k₂ _ hk ↦ Fin.castLE_injective (min_le_left m n) hk)
    (fun i hi ↦ ⟨⟨i.1, Nat.lt_min.2 ⟨i.2, (Finset.mem_filter.mp hi).2⟩⟩, Finset.mem_univ _,
      Fin.ext rfl⟩)
    (fun k _ ↦ by simp [lt_of_lt_of_le k.isLt (min_le_right m n)])

/-- **Matrix $f$-shrinkage proximal optimality theorem** (matrix-level core of Lemma 6,
`main.tex` L494–500): for any $T = U S V^*$ with unitary $U, V$
and diagonal singular-value matrix $S$, the matrix
$G_* = U \, \mathrm{diag}(\mathrm{proxF}(\sigma_i(T))) \, V^*$ globally minimizes
$G \mapsto \sum_j f(\sigma_j(G)) + (2\eta)^{-1} \|G - T\|_F^2$ over all
$G \in \mathbb{C}^{m \times n}$. -/
theorem matrix_f_shrinkage_minimizes {m n : ℕ} (f proxF : ℝ → ℝ) {η : ℝ} (hη : 0 < η)
    (hprox_nonneg : ∀ t ≥ 0, 0 ≤ proxF t)
    (hprox_min : ∀ t ≥ 0, ∀ s ≥ 0,
      f (proxF t) + (2 * η)⁻¹ * (proxF t - t) ^ 2 ≤ f s + (2 * η)⁻¹ * (s - t) ^ 2)
    (T : Matrix (Fin m) (Fin n) ℂ)
    {U : Matrix (Fin m) (Fin m) ℂ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hT : T = U * rectDiagC m n (fun k ↦ ((Matrix.toEuclideanLin T).singularValues k : ℂ)) * Vᴴ)
    (G : Matrix (Fin m) (Fin n) ℂ) :
    let G_star :=
      U * rectDiagC m n (fun k ↦ (proxF ((Matrix.toEuclideanLin T).singularValues k) : ℂ)) * Vᴴ
    (∑ j : Fin (min m n), f ((Matrix.toEuclideanLin G_star).singularValues j)) +
        (2 * η)⁻¹ * ∑ i : Fin m, ∑ j : Fin n, ‖G_star i j - T i j‖ ^ 2 ≤
      (∑ j : Fin (min m n), f ((Matrix.toEuclideanLin G).singularValues j)) +
        (2 * η)⁻¹ * ∑ i : Fin m, ∑ j : Fin n, ‖G i j - T i j‖ ^ 2 := by
  intro G_star
  have hprox_mono := monotoneOn_of_prox_min hη hprox_nonneg hprox_min
  have hsum_eq :
      ∑ k : Fin (min m n), f ((Matrix.toEuclideanLin G_star).singularValues k) =
        ∑ k : Fin (min m n), f (proxF ((Matrix.toEuclideanLin T).singularValues k)) :=
    Finset.sum_congr rfl fun k _ ↦
      congrArg f (singularValues_matrix_f_shrinkage hU hV hprox_nonneg hprox_mono k)
  have hdiff_mat :
      G_star - T = U * rectDiagC m n (fun k ↦
        ((proxF ((Matrix.toEuclideanLin T).singularValues k) -
          (Matrix.toEuclideanLin T).singularValues k : ℝ) : ℂ)) * Vᴴ := by
    have hrect :
        rectDiagC m n (fun k ↦ (proxF ((Matrix.toEuclideanLin T).singularValues k) : ℂ)) -
          rectDiagC m n (fun k ↦ ((Matrix.toEuclideanLin T).singularValues k : ℂ)) =
        rectDiagC m n (fun k ↦
          ((proxF ((Matrix.toEuclideanLin T).singularValues k) -
            (Matrix.toEuclideanLin T).singularValues k : ℝ) : ℂ)) := by
      ext i j; simp only [Matrix.sub_apply, rectDiagC_apply]; split_ifs <;> simp
    calc G_star - T
        = U * rectDiagC m n (fun k ↦ (proxF ((Matrix.toEuclideanLin T).singularValues k) : ℂ)) *
            Vᴴ - U * rectDiagC m n (fun k ↦ ((Matrix.toEuclideanLin T).singularValues k : ℂ)) *
            Vᴴ := by conv_lhs => rw [hT]
      _ = U * (rectDiagC m n (fun k ↦ (proxF ((Matrix.toEuclideanLin T).singularValues k) : ℂ)) -
            rectDiagC m n (fun k ↦ ((Matrix.toEuclideanLin T).singularValues k : ℂ))) * Vᴴ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = _ := by rw [hrect]
  have hGstar_frob :
      ∑ i : Fin m, ∑ j : Fin n, ‖G_star i j - T i j‖ ^ 2 =
        ∑ k : Fin (min m n),
          (proxF ((Matrix.toEuclideanLin T).singularValues k) -
            (Matrix.toEuclideanLin T).singularValues k) ^ 2 := by
    change ∑ i : Fin m, ∑ j : Fin n, ‖(G_star - T) i j‖ ^ 2 = _
    rw [hdiff_mat, frobenius_sq_unitary_mul_mul_conjTranspose hU hV, frobenius_sq_rectDiagC]
  have hterm :
      (∑ k : Fin (min m n), f (proxF ((Matrix.toEuclideanLin T).singularValues k))) +
          (2 * η)⁻¹ * ∑ k : Fin (min m n),
            (proxF ((Matrix.toEuclideanLin T).singularValues k) -
              (Matrix.toEuclideanLin T).singularValues k) ^ 2 ≤
        (∑ k : Fin (min m n), f ((Matrix.toEuclideanLin G).singularValues k)) +
          (2 * η)⁻¹ * ∑ k : Fin (min m n),
            ((Matrix.toEuclideanLin G).singularValues k -
              (Matrix.toEuclideanLin T).singularValues k) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦
      hprox_min _ ((Matrix.toEuclideanLin T).singularValues_nonneg k) _
        ((Matrix.toEuclideanLin G).singularValues_nonneg k)
  have hfrob_le :
      (2 * η)⁻¹ * ∑ k : Fin (min m n),
          ((Matrix.toEuclideanLin G).singularValues k -
            (Matrix.toEuclideanLin T).singularValues k) ^ 2 ≤
        (2 * η)⁻¹ * ∑ i : Fin m, ∑ j : Fin n, ‖G i j - T i j‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (sum_sq_sub_singularValues_le_frobenius_sq G T)
      (inv_nonneg.mpr (by positivity))
  rw [hsum_eq, hGstar_frob]
  exact hterm.trans (add_le_add le_rfl hfrob_le)

end MatrixFShrinkage

end Papers.arxiv_2510_12425
