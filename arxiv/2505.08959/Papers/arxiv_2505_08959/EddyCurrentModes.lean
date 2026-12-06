module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonello Tamburrino, Antonio Corbo
   Esposito, Gianpaolo Piscitelli, "Monotonicity of the Laplace transform for tomography in
   dissipative systems", arXiv:2505.08959, https://arxiv.org/abs/2505.08959, DOI:
   https://doi.org/10.1088/1361-6420/ae4823. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2505_08959.FunctionSpaces
public import Papers.arxiv_2505_08959.NewtonianPotential

import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Order.Northcott.Enumeration

/-!
# Magneto-Quasi-Static Integral Operators and Generalized Eddy-Current Eigenmodes

Magneto-quasi-static (MQS) spatial integral operators, their orthogonal compressions onto
$H_L(\Omega_C)$ and $H_L(\Omega_S)$, the positive square-root congruence induced by an admissible
resistivity $\eta \in L^\infty_+(\Omega_C)$, the principal relaxation time constant $\tau_1(\eta)$
and pole threshold $\lambda_1(\eta) = -1 / \tau_1(\eta)$, and the complete $\eta$-orthonormal
generalized eddy-current eigenmode basis $(\tau_n(\eta), \mathbf{j}_n)_{n \in \mathbb{N}}$ under
standard Lean axioms.

## Main declarations

- `Acc`, `Acs`, `Asc`, `projAcc`, `projAcs`, `projAsc`, `inner_Asc_eq_inner_Acs`,
  `inner_projAsc_eq_inner_projAcs`, `adjoint_projAcs`, `adjoint_projAsc`,
  `exists_projAcs_ne_zero_coaxial_balls`.
- `projResistivitySqrtEquiv`, `reducedEddyOp`, `tau1`, `poleThreshold`,
  `inner_projAcc_self_le_tau1_mul`, `norm_projAcc_eq_mul_tau1_const`.
- `reducedEddyBasis`, `eddyTimeConst`, `eddyMode`, `antitone_eddyTimeConst`,
  `tendsto_eddyTimeConst_zero`, `eddyTimeConst_zero_eq_tau1`, `projAcc_eddyMode`,
  `inner_Acc_eddyMode_eq`, `isGreatest_rayleigh_tau1`, `inner_projResistivityOp_eddyMode`,
  `inner_projAcc_eddyMode`, `hasSum_eddyMode_eta_inner_sq`, `hasSum_eddyMode_expansion`,
  `eq_zero_of_forall_inner_eddyMode_eq_zero`.

## Source correspondence

- Equations (230), `\label{acs}` (238), (243), (292)–(298), `\label{rmk:sym}` (`Main_02.tex`):
  `Acc`, `Acs`, `Asc`, `projAcc`, `projAcs`, `projAsc`, `inner_Asc_eq_inner_Acs`,
  `inner_projAsc_eq_inner_projAcs`, `adjoint_projAcs`, `adjoint_projAsc`.
- `\label{eq:modes}` and modal constants (`Main_02.tex`, Sections 2.3 & 2.6): `eddyTimeConst`,
  `eddyMode`, `antitone_eddyTimeConst`, `tendsto_eddyTimeConst_zero`, `projAcc_eddyMode`,
  `inner_Acc_eddyMode_eq`, `inner_projResistivityOp_eddyMode`, `inner_projAcc_eddyMode`,
  `hasSum_eddyMode_expansion`, `eq_zero_of_forall_inner_eddyMode_eq_zero`.
- Equations (561) and (597) (`Main_02.tex`, Section 3.3): `tau1`, `poleThreshold`,
  `inner_projAcc_self_le_tau1_mul`, `isGreatest_rayleigh_tau1`, `norm_projAcc_eq_mul_tau1_const`.

## Formalization Notes

None.
-/

public section
noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProduct NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_08959

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

private lemma inner_selfAdjoint_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (u v : H) :
    ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := by
  simpa only [ContinuousLinearMap.coe_coe] using hT.isSymmetric u v

/-! ### Section 1: MQS Spatial Integral Operators and Compressed $H_L$ Couplings -/

section SelfOperators
variable (μ₀ : ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
  (hΩC : Bornology.IsBounded (SetLike.coe ΩC))
/-- Conductor-to-conductor MQS vector potential operator $\mathcal{A}_{cc}$. -/
def Acc : HL ΩC →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe ΩC)) :=
  (newtonianOp μ₀ ΩC ΩC hΩC hΩC).comp (inclHL ΩC)
theorem Acc_def : Acc μ₀ ΩC hΩC = (newtonianOp μ₀ ΩC ΩC hΩC hΩC).comp (inclHL ΩC) := by rfl
@[simp, grind =] theorem Acc_apply (u : HL ΩC) :
    Acc μ₀ ΩC hΩC u = newtonianOp μ₀ ΩC ΩC hΩC hΩC (inclHL ΩC u) := by rfl
/-- Pointwise almost-everywhere Newtonian integral formula for `Acc`. -/
theorem coeFn_Acc (u : HL ΩC) :
    (Acc μ₀ ΩC hΩC u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[
        volume.restrict (SetLike.coe ΩC)]
      fun x ↦ (μ₀ / (4 * Real.pi)) • ∫ y in SetLike.coe ΩC, ‖y - x‖⁻¹ • (inclHL ΩC u) y :=
  coeFn_newtonianOp μ₀ ΩC ΩC hΩC hΩC (inclHL ΩC u)
/-- Compressed self-inductance operator $\mathcal{P}_C \mathcal{A}_{cc}$ on $H_L(\Omega_C)$. -/
def projAcc : HL ΩC →L[ℝ] HL ΩC := (projHL ΩC).comp (Acc μ₀ ΩC hΩC)
theorem projAcc_def : projAcc μ₀ ΩC hΩC = (projHL ΩC).comp (Acc μ₀ ΩC hΩC) := by rfl
@[simp, grind =] theorem projAcc_apply (u : HL ΩC) :
    projAcc μ₀ ΩC hΩC u = projHL ΩC (Acc μ₀ ΩC hΩC u) := by rfl
/-- Left $H_L(\Omega_C)$ inner-product identity for `projAcc` and `Acc`. -/
theorem inner_projAcc_eq_inner_Acc (u v : HL ΩC) :
    ⟪projAcc μ₀ ΩC hΩC u, v⟫_ℝ = ⟪Acc μ₀ ΩC hΩC u, inclHL ΩC v⟫_ℝ :=
  inner_projHL_left ΩC (Acc μ₀ ΩC hΩC u) v
/-- Right $H_L(\Omega_C)$ inner-product identity for `projAcc` and `Acc`. -/
theorem inner_right_projAcc_eq_inner_Acc (u v : HL ΩC) :
    ⟪u, projAcc μ₀ ΩC hΩC v⟫_ℝ = ⟪inclHL ΩC u, Acc μ₀ ΩC hΩC v⟫_ℝ :=
  inner_projHL_right ΩC u (Acc μ₀ ΩC hΩC v)
/-- `projAcc` is self-adjoint on $H_L(\Omega_C)$. -/
theorem isSelfAdjoint_projAcc : IsSelfAdjoint (projAcc μ₀ ΩC hΩC) := by
  rw [projAcc_def, Acc_def, ← ContinuousLinearMap.comp_assoc, ← adjoint_inclHL]
  exact (isSelfAdjoint_newtonianOp μ₀ ΩC hΩC).adjoint_conj (inclHL ΩC)
@[simp] theorem adjoint_projAcc : (projAcc μ₀ ΩC hΩC)† = projAcc μ₀ ΩC hΩC :=
  (isSelfAdjoint_projAcc μ₀ ΩC hΩC).adjoint_eq
/-- `projAcc` is a compact operator on $H_L(\Omega_C)$. -/
theorem isCompactOperator_projAcc : IsCompactOperator (projAcc μ₀ ΩC hΩC) := by
  rw [projAcc_def, Acc_def]
  exact ((isCompactOperator_newtonianOp μ₀ ΩC ΩC hΩC hΩC).comp_clm (inclHL ΩC)).clm_comp (projHL ΩC)
end SelfOperators

section SelfOperatorPositivity
@[simp] theorem projAcc_zero_left (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) : projAcc 0 ΩC hΩC = 0 :=
  ContinuousLinearMap.ext fun u ↦ by simp [projAcc_apply, Acc_apply]
/-- Permeability scalar homogeneity of `projAcc`. -/
theorem projAcc_smul_left (c μ₀ : ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) :
    projAcc (c * μ₀) ΩC hΩC = c • projAcc μ₀ ΩC hΩC :=
  ContinuousLinearMap.ext fun u ↦ by simp [projAcc_apply, Acc_apply, newtonianOp_smul_left]
private lemma inclHL_ne_zero_of_ne_zero {Ω : Opens Vec3} {u : HL Ω} (hu : u ≠ 0) :
    inclHL Ω u ≠ 0 := fun h0 ↦
  hu (norm_eq_zero.mp (by rw [← norm_inclHL_apply Ω u, h0, norm_zero]))
/-- Strict positivity of `projAcc` on $H_L(\Omega_C)$ for $\mu_0 > 0$ and $u \ne 0$. -/
theorem inner_projAcc_self_pos {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) {u : HL ΩC} (hu : u ≠ 0) :
    0 < ⟪projAcc μ₀ ΩC hΩC u, u⟫_ℝ := by
  rw [inner_projAcc_eq_inner_Acc, Acc_apply]
  exact inner_newtonianOp_self_pos hμ₀ ΩC hΩC (inclHL_ne_zero_of_ne_zero hu)
/-- Quadratic-form nonnegativity of `projAcc` on $H_L(\Omega_C)$ for $\mu_0 \ge 0$. -/
theorem inner_projAcc_self_nonneg {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (u : HL ΩC) : 0 ≤ ⟪projAcc μ₀ ΩC hΩC u, u⟫_ℝ := by
  rw [inner_projAcc_eq_inner_Acc, Acc_apply]
  exact inner_newtonianOp_self_nonneg hμ₀ ΩC hΩC (inclHL ΩC u)
/-- `projAcc` is a positive operator on $H_L(\Omega_C)$ for $\mu_0 \ge 0$. -/
theorem isPositive_projAcc {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) : (projAcc μ₀ ΩC hΩC).IsPositive :=
  (ContinuousLinearMap.isPositive_iff' _).mpr ⟨isSelfAdjoint_projAcc μ₀ ΩC hΩC,
    fun u ↦ inner_projAcc_self_nonneg hμ₀ ΩC hΩC u⟩
/-- Injectivity of `projAcc` on $H_L(\Omega_C)$ for $\mu_0 > 0$. -/
theorem injective_projAcc {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) : Function.Injective (projAcc μ₀ ΩC hΩC) :=
  fun u v huv ↦ by
    by_contra hne; have hpos := inner_projAcc_self_pos hμ₀ ΩC hΩC (sub_ne_zero.mpr hne)
    rw [map_sub, sub_eq_zero.mpr huv, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
/-- Triviality of the kernel of `projAcc` on $H_L(\Omega_C)$ for $\mu_0 > 0$. -/
@[simp] theorem ker_projAcc_eq_bot {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) : (projAcc μ₀ ΩC hΩC).ker = ⊥ :=
  LinearMap.ker_eq_bot.mpr (injective_projAcc hμ₀ ΩC hΩC)
end SelfOperatorPositivity

section MutualOperators
variable (μ₀ : ℝ) (ΩC ΩS : Opens (EuclideanSpace ℝ (Fin 3)))
  (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩS : Bornology.IsBounded (SetLike.coe ΩS))
/-- Source-to-conductor MQS vector potential operator $\mathcal{A}_{cs}$. -/
def Acs : HL ΩS →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe ΩC)) :=
  (newtonianOp μ₀ ΩC ΩS hΩC hΩS).comp (inclHL ΩS)
theorem Acs_def : Acs μ₀ ΩC ΩS hΩC hΩS = (newtonianOp μ₀ ΩC ΩS hΩC hΩS).comp (inclHL ΩS) := by rfl
@[simp, grind =] theorem Acs_apply (u : HL ΩS) :
    Acs μ₀ ΩC ΩS hΩC hΩS u = newtonianOp μ₀ ΩC ΩS hΩC hΩS (inclHL ΩS u) := by rfl
/-- Pointwise almost-everywhere Newtonian integral formula for `Acs`. -/
theorem coeFn_Acs (u : HL ΩS) :
    (Acs μ₀ ΩC ΩS hΩC hΩS u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[
        volume.restrict (SetLike.coe ΩC)]
      fun x ↦ (μ₀ / (4 * Real.pi)) • ∫ y in SetLike.coe ΩS, ‖y - x‖⁻¹ • (inclHL ΩS u) y :=
  coeFn_newtonianOp μ₀ ΩC ΩS hΩC hΩS (inclHL ΩS u)
/-- Conductor-to-source MQS vector potential operator $\mathcal{A}_{sc}$. -/
def Asc : HL ΩC →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe ΩS)) :=
  (newtonianOp μ₀ ΩS ΩC hΩS hΩC).comp (inclHL ΩC)
theorem Asc_def : Asc μ₀ ΩC ΩS hΩC hΩS = (newtonianOp μ₀ ΩS ΩC hΩS hΩC).comp (inclHL ΩC) := by rfl
@[simp, grind =] theorem Asc_apply (u : HL ΩC) :
    Asc μ₀ ΩC ΩS hΩC hΩS u = newtonianOp μ₀ ΩS ΩC hΩS hΩC (inclHL ΩC u) := by rfl
/-- Pointwise almost-everywhere Newtonian integral formula for `Asc`. -/
theorem coeFn_Asc (u : HL ΩC) :
    (Asc μ₀ ΩC ΩS hΩC hΩS u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[
        volume.restrict (SetLike.coe ΩS)]
      fun x ↦ (μ₀ / (4 * Real.pi)) • ∫ y in SetLike.coe ΩC, ‖y - x‖⁻¹ • (inclHL ΩC u) y :=
  coeFn_newtonianOp μ₀ ΩS ΩC hΩS hΩC (inclHL ΩC u)
/-- Compressed source-to-conductor coupling $\mathcal{P}_C \mathcal{A}_{cs}$. -/
def projAcs : HL ΩS →L[ℝ] HL ΩC := (projHL ΩC).comp (Acs μ₀ ΩC ΩS hΩC hΩS)
theorem projAcs_def : projAcs μ₀ ΩC ΩS hΩC hΩS = (projHL ΩC).comp (Acs μ₀ ΩC ΩS hΩC hΩS) := by rfl
@[simp, grind =] theorem projAcs_apply (u : HL ΩS) :
    projAcs μ₀ ΩC ΩS hΩC hΩS u = projHL ΩC (Acs μ₀ ΩC ΩS hΩC hΩS u) := by rfl
/-- Compressed conductor-to-source coupling $\mathcal{P}_S \mathcal{A}_{sc}$. -/
def projAsc : HL ΩC →L[ℝ] HL ΩS := (projHL ΩS).comp (Asc μ₀ ΩC ΩS hΩC hΩS)
theorem projAsc_def : projAsc μ₀ ΩC ΩS hΩC hΩS = (projHL ΩS).comp (Asc μ₀ ΩC ΩS hΩC hΩS) := by rfl
@[simp, grind =] theorem projAsc_apply (u : HL ΩC) :
    projAsc μ₀ ΩC ΩS hΩC hΩS u = projHL ΩS (Asc μ₀ ΩC ΩS hΩC hΩS u) := by rfl
/-- Mutual $L^2$ pairing reciprocity between `Asc` and `Acs`. -/
theorem inner_Asc_eq_inner_Acs (wc : HL ΩC) (ws : HL ΩS) :
    ⟪Asc μ₀ ΩC ΩS hΩC hΩS wc, inclHL ΩS ws⟫_ℝ = ⟪inclHL ΩC wc, Acs μ₀ ΩC ΩS hΩC hΩS ws⟫_ℝ := by
  rw [Asc_apply, Acs_apply, inner_newtonianOp_eq μ₀ ΩC ΩS hΩC hΩS (inclHL ΩC wc) (inclHL ΩS ws)]
/-- Mutual $H_L$ inner-product reciprocity between `projAsc` and `projAcs`. -/
theorem inner_projAsc_eq_inner_projAcs (wc : HL ΩC) (ws : HL ΩS) :
    ⟪projAsc μ₀ ΩC ΩS hΩC hΩS wc, ws⟫_ℝ = ⟪wc, projAcs μ₀ ΩC ΩS hΩC hΩS ws⟫_ℝ := by
  rw [projAsc_apply, inner_projHL_left, projAcs_apply, inner_projHL_right, inner_Asc_eq_inner_Acs]
/-- The Hilbert-space adjoint of `projAcs` is `projAsc`. -/
@[simp] theorem adjoint_projAcs : (projAcs μ₀ ΩC ΩS hΩC hΩS)† = projAsc μ₀ ΩC ΩS hΩC hΩS :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun wc ws ↦
    inner_projAsc_eq_inner_projAcs μ₀ ΩC ΩS hΩC hΩS wc ws).symm
/-- The Hilbert-space adjoint of `projAsc` is `projAcs`. -/
@[simp] theorem adjoint_projAsc : (projAsc μ₀ ΩC ΩS hΩC hΩS)† = projAcs μ₀ ΩC ΩS hΩC hΩS :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun ws wc ↦ by
    calc ⟪projAcs μ₀ ΩC ΩS hΩC hΩS ws, wc⟫_ℝ
        = ⟪wc, projAcs μ₀ ΩC ΩS hΩC hΩS ws⟫_ℝ := real_inner_comm _ _
      _ = ⟪projAsc μ₀ ΩC ΩS hΩC hΩS wc, ws⟫_ℝ :=
          (inner_projAsc_eq_inner_projAcs μ₀ ΩC ΩS hΩC hΩS wc ws).symm
      _ = ⟪ws, projAsc μ₀ ΩC ΩS hΩC hΩS wc⟫_ℝ := real_inner_comm _ _).symm
end MutualOperators

/-- Strict positivity of `projAcs` coupling between coaxial toroidal modes in $H_L$ on vertically
separated open balls $B(0, R_1)$ and $B((0, 0, z_0), R_2)$ with $R_1 + R_2 < |z_0|$. -/
theorem inner_projAcs_toroidalHL_coaxial_pos {μ₀ R₁ R₂ z₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hz₀ : R₁ + R₂ < |z₀|) :
    let ΩC : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 R₁, Metric.isOpen_ball⟩
    let ΩS : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball (WithLp.toLp 2 ![0, 0, z₀]) R₂, Metric.isOpen_ball⟩
    0 < ⟪projAcs μ₀ ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball
      (toroidalHL ΩS (WithLp.toLp 2 ![0, 0, z₀]) R₂ hR₂ Subset.rfl),
      toroidalHL ΩC 0 R₁ hR₁ Subset.rfl⟫_ℝ := by
  intro ΩC ΩS; let c₂ : Vec3 := WithLp.toLp 2 ![0, 0, z₀]
  let jC : HL ΩC := toroidalHL ΩC 0 R₁ hR₁ Subset.rfl
  let jS : HL ΩS := toroidalHL ΩS c₂ R₂ hR₂ Subset.rfl
  let x₀ : Vec3 := WithLp.toLp 2 ![R₁ / 8, 0, 0]; let y₀ : Vec3 := WithLp.toLp 2 ![R₂ / 8, 0, z₀]
  have hx₀_norm : ‖x₀‖ = R₁ / 8 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]; simp [x₀]
  have hy₀_norm : ‖y₀ - c₂‖ = R₂ / 8 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]; simp [y₀, c₂]
  have hx₀_cut : toroidalCutoff 0 R₁ x₀ = 1 :=
    toroidalCutoff_eq_one_of_norm_sub_le hR₁ (by rw [sub_zero, hx₀_norm]; linarith)
  have hy₀_cut : toroidalCutoff c₂ R₂ y₀ = 1 :=
    toroidalCutoff_eq_one_of_norm_sub_le hR₂ (by rw [hy₀_norm]; linarith)
  have hu₁ : (inclHL ΩC jC : Vec3 → Vec3) =ᵐ[volume.restrict (Metric.ball 0 R₁)]
      fun x ↦ WithLp.toLp 2 ![-x 1 * toroidalCutoff 0 R₁ x, x 0 * toroidalCutoff 0 R₁ x, 0] :=
    (coeFn_inclHL_toroidalHL ΩC 0 R₁ hR₁ Subset.rfl).trans
      (Filter.Eventually.of_forall fun x ↦ toroidalVec_zero_center R₁ x)
  have hu₂ : (inclHL ΩS jS : Vec3 → Vec3) =ᵐ[volume.restrict (Metric.ball c₂ R₂)]
      fun y ↦ WithLp.toLp 2 ![-y 1 * toroidalCutoff c₂ R₂ y, y 0 * toroidalCutoff c₂ R₂ y, 0] :=
    (coeFn_inclHL_toroidalHL ΩS c₂ R₂ hR₂ Subset.rfl).trans (Filter.Eventually.of_forall fun y ↦
      toroidalVec_of_coord_zero (by simp [c₂]) (by simp [c₂]) R₂ y)
  change 0 < ⟪projAcs μ₀ ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball jS, jC⟫_ℝ
  rw [projAcs_apply, inner_projHL_left, Acs_apply]
  exact inner_newtonianOp_coaxial_toroidal_pos hμ₀ hz₀
    (continuous_toroidalCutoff 0 R₁) (continuous_toroidalCutoff c₂ R₂)
    (toroidalCutoff_nonneg 0 R₁) (toroidalCutoff_nonneg c₂ R₂)
    (toroidalCutoff_zero_isometry R₁ horizReflect.toLinearIsometry)
    (by rw [mem_ball_zero_iff, hx₀_norm]; linarith) (by rw [mem_ball_iff_norm, hy₀_norm]; linarith)
    (by rw [hx₀_cut]; exact zero_lt_one) (by rw [hy₀_cut]; exact zero_lt_one)
    (by have hprod : 0 < (R₁ / 8) * (R₂ / 8) := by positivity
        simpa [x₀, y₀] using hprod.ne') hu₁ hu₂

/-- Nondegenerate coaxial disjoint-ball coupling on $H_L$ between $\Omega_C = B(0, 1)$ and
$\Omega_S = B((0, 0, 3), 1)$ for $\mu_0 > 0$. -/
theorem exists_projAcs_ne_zero_coaxial_balls {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    let ΩC : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let ΩS : Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball (WithLp.toLp 2 ![0, 0, 3]) 1, Metric.isOpen_ball⟩
    ∃ (jS : HL ΩS) (jC : HL ΩC),
      0 < ⟪projAcs μ₀ ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball jS, jC⟫_ℝ ∧
        projAcs μ₀ ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball jS ≠ 0 := by
  intro ΩC ΩS
  have hpos := inner_projAcs_toroidalHL_coaxial_pos hμ₀ zero_lt_one zero_lt_one (z₀ := 3)
    (by norm_num)
  refine ⟨toroidalHL ΩS (WithLp.toLp 2 ![0, 0, 3]) 1 zero_lt_one Subset.rfl,
    toroidalHL ΩC 0 1 zero_lt_one Subset.rfl, hpos, fun h0 ↦ ?_⟩
  dsimp only at hpos; rw [h0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

/-! ### Section 2: Positive Square-Root Equivalence and Reduced Eddy Operator -/

section AbstractHilbertHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma posSqrt_left_inv_aux {R : H →L[ℝ] H} (hR : 0 ≤ R) (e : H ≃L[ℝ] H)
    (he : (e : H →L[ℝ] H) = R) :
    Function.LeftInverse (e.symm.toContinuousLinearMap.comp R.posSqrt) R.posSqrt := fun u ↦ by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.posSqrt_posSqrt_apply hR, ← he]
  exact e.symm_apply_apply u
private lemma posSqrt_right_inv_aux {R : H →L[ℝ] H} (hR : 0 ≤ R) (e : H ≃L[ℝ] H)
    (he : (e : H →L[ℝ] H) = R) :
    Function.RightInverse (e.symm.toContinuousLinearMap.comp R.posSqrt) R.posSqrt := by
  set S : H →L[ℝ] H := R.posSqrt; set Rinv : H →L[ℝ] H := e.symm.toContinuousLinearMap
  have hSS : S.comp S = R := ContinuousLinearMap.posSqrt_comp_posSqrt hR
  have hRinv_l : Rinv.comp R = ContinuousLinearMap.id ℝ H :=
    ContinuousLinearMap.ext fun v ↦ by simp [Rinv, ← he]
  have hRinv_r : R.comp Rinv = ContinuousLinearMap.id ℝ H :=
    ContinuousLinearMap.ext fun v ↦ by simp [Rinv, ← he]
  have hSR : R.comp S = S.comp R := by rw [← hSS, ContinuousLinearMap.comp_assoc]
  have hSRinv : S.comp Rinv = Rinv.comp S := calc
    S.comp Rinv = (Rinv.comp R).comp (S.comp Rinv) := by rw [hRinv_l, ContinuousLinearMap.id_comp]
    _ = Rinv.comp ((R.comp S).comp Rinv) := by simp only [ContinuousLinearMap.comp_assoc]
    _ = Rinv.comp ((S.comp R).comp Rinv) := by rw [hSR]
    _ = (Rinv.comp S).comp (R.comp Rinv) := by simp only [ContinuousLinearMap.comp_assoc]
    _ = Rinv.comp S := by rw [hRinv_r, ContinuousLinearMap.comp_id]
  have hSU : S.comp (Rinv.comp S) = ContinuousLinearMap.id ℝ H := by
    rw [← ContinuousLinearMap.comp_assoc, hSRinv, ContinuousLinearMap.comp_assoc, hSS, hRinv_l]
  exact fun u ↦ congr_fun (congr_arg DFunLike.coe hSU) u
private def posSqrtEquivAux {R : H →L[ℝ] H} (hR : 0 ≤ R) (e : H ≃L[ℝ] H)
    (he : (e : H →L[ℝ] H) = R) : H ≃L[ℝ] H :=
  ContinuousLinearEquiv.equivOfInverse R.posSqrt (e.symm.toContinuousLinearMap.comp R.posSqrt)
    (posSqrt_left_inv_aux hR e he) (posSqrt_right_inv_aux hR e he)
private lemma posSqrt_smul_id {c : ℝ} (hc : 0 ≤ c) :
    (c • ContinuousLinearMap.id ℝ H).posSqrt = Real.sqrt c • ContinuousLinearMap.id ℝ H := by
  have hc_nn : 0 ≤ c • (1 : H →L[ℝ] H) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_one.smul_of_nonneg hc)
  have hs_nn : 0 ≤ Real.sqrt c • (1 : H →L[ℝ] H) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (isPositive_one.smul_of_nonneg (Real.sqrt_nonneg c))
  refine ((ContinuousLinearMap.eq_posSqrt_iff hc_nn).mpr ⟨hs_nn, ?_⟩).symm
  exact ContinuousLinearMap.ext fun u ↦ by
    rw [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_apply,
      one_apply_eq_self, smul_smul, Real.mul_self_sqrt hc, smul_apply, one_apply_eq_self]
private theorem exists_ordered_compact_pos_eigenbasis (hH : ¬ FiniteDimensional ℝ H)
    {K : H →L[ℝ] H} (hKc : IsCompactOperator K) (hKsa : IsSelfAdjoint K)
    (hKpos : ∀ u : H, u ≠ 0 → 0 < ⟪K u, u⟫_ℝ) :
    ∃ (b : HilbertBasis ℕ ℝ H) (τ : ℕ → ℝ),
      (∀ n, 0 < τ n) ∧ Antitone τ ∧ Tendsto τ atTop (𝓝 0) ∧ ∀ n, K (b n) = τ n • b n := by
  have hker : LinearMap.ker (K : H →ₗ[ℝ] H) = ⊥ := by
    rw [LinearMap.ker_eq_bot]; intro u v huv; by_contra hne
    simp only [ContinuousLinearMap.coe_coe] at huv
    have hpos := hKpos (u - v) (sub_ne_zero.mpr hne)
    rw [map_sub, sub_eq_zero.mpr huv, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨s, bs, ν, hbs, _, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero hKc hKsa.isSymmetric hker
  have hK_ev (x : s) : K (bs x) = ν x • bs x := by have hx := (hev x).apply_eq_smul; rwa [hbs]
  have hν_pos (x : s) : 0 < ν x := by
    have hpos := hKpos (bs x) (bs.orthonormal.ne_zero x)
    rwa [hK_ev x, real_inner_smul_left, real_inner_self_eq_norm_sq, bs.orthonormal.1 x,
      one_pow, mul_one] at hpos
  have hnorm_ev (x : s) : ‖K (bs x)‖ = ν x := by
    rw [hK_ev x, norm_smul, Real.norm_of_nonneg (hν_pos x).le, bs.orthonormal.1 x, mul_one]
  have hinf : Infinite s := by
    by_contra hfin; let _ : Fintype s := @Fintype.ofFinite s (not_infinite_iff_finite.mp hfin)
    exact hH (Module.Finite.of_basis bs.toOrthonormalBasis.toBasis)
  have hfin_inv (a : ℝ) : {x : s | (ν x)⁻¹ ≤ a}.Finite := by
    rcases le_or_gt a 0 with ha | ha
    · have hempty : {x : s | (ν x)⁻¹ ≤ a} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        (ha.trans_lt (inv_pos.mpr (hν_pos x))).not_ge hx
      rw [hempty]; exact Set.finite_empty
    · have heq : {x : s | (ν x)⁻¹ ≤ a} = {x : s | a⁻¹ ≤ ‖K (bs x)‖} :=
        Set.ext fun x ↦ by simp only [Set.mem_ofPred_eq, hnorm_ev x, inv_le_comm₀ (hν_pos x) ha]
      rw [heq]; exact bs.orthonormal.finite_setOf_le_norm_apply hKc (inv_pos.mpr ha)
  obtain ⟨e, hmono⟩ :=
    @TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le s ℝ hinf _ (fun x ↦ (ν x)⁻¹) hfin_inv
  have htend_inv : Tendsto ((fun x : s ↦ (ν x)⁻¹) ∘ e) atTop atTop :=
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin_inv e.injective
  have hsp : ⊤ ≤ (Submodule.span ℝ (Set.range (⇑bs ∘ ⇑e))).topologicalClosure := by
    rw [e.surjective.range_comp ⇑bs, bs.dense_span]
  let b : HilbertBasis ℕ ℝ H := HilbertBasis.mk (bs.orthonormal.comp e e.injective) hsp
  refine ⟨b, fun n ↦ ν (e n), fun n ↦ hν_pos (e n),
    fun m n hmn ↦ (inv_le_inv₀ (hν_pos (e m)) (hν_pos (e n))).mp (hmono hmn),
    (tendsto_inv_atTop_zero.comp htend_inv).congr fun n ↦ inv_inv (ν (e n)), fun n ↦ ?_⟩
  simpa only [b, HilbertBasis.coe_mk, Function.comp_apply] using hK_ev (e n)
end AbstractHilbertHelpers

/-- Every admissible resistivity $\eta \in L^\infty_+(\Omega_C)$ induces a positive compressed
operator $\mathcal{P}_C \eta \mathcal{P}_C$ on $H_L(\Omega_C)$. -/
theorem isPositive_projResistivityOp_of_admissible {ΩC : Opens (EuclideanSpace ℝ (Fin 3))}
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη : IsAdmissibleResistivity ΩC η) :
    (projResistivityOp ΩC η hη.memLp).IsPositive := by
  obtain ⟨η₀, hη₀_pos, hη₀_ae⟩ := (isAdmissibleResistivity_iff.mp hη).2
  exact isPositive_projResistivityOp_of_ae_nonneg hη.memLp
    (hη₀_ae.mono fun _ hx ↦ hη₀_pos.le.trans hx)
/-- Strict quadratic-form positivity of `projResistivityOp` for admissible $\eta$ and $u \ne 0$. -/
theorem inner_projResistivityOp_self_pos {ΩC : Opens (EuclideanSpace ℝ (Fin 3))}
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη : IsAdmissibleResistivity ΩC η)
    {u : HL ΩC} (hu : u ≠ 0) : 0 < ⟪projResistivityOp ΩC η hη.memLp u, u⟫_ℝ := by
  obtain ⟨η₀, hη₀_pos, hη₀_ae⟩ := (isAdmissibleResistivity_iff.mp hη).2
  exact (mul_pos hη₀_pos (sq_pos_of_pos (norm_pos_iff.mpr hu))).trans_le
    (le_inner_projResistivityOp_self hη.memLp hη₀_ae u)
private lemma nonneg_projResistivityOp_of_admissible {ΩC : Opens Vec3} {η : Vec3 → ℝ}
    (hη : IsAdmissibleResistivity ΩC η) : 0 ≤ projResistivityOp ΩC η hη.memLp :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_projResistivityOp_of_admissible hη)

section ResistivitySqrt
variable (ΩC : Opens (EuclideanSpace ℝ (Fin 3))) (η : EuclideanSpace ℝ (Fin 3) → ℝ)
  (hη : IsAdmissibleResistivity ΩC η)
/-- Positive square-root continuous linear equivalence
$(\mathcal{P}_C \eta \mathcal{P}_C)^{1/2} \colon H_L(\Omega_C) \simeq_L H_L(\Omega_C)$. -/
def projResistivitySqrtEquiv : HL ΩC ≃L[ℝ] HL ΩC :=
  posSqrtEquivAux (nonneg_projResistivityOp_of_admissible hη) (projResistivityEquiv ΩC η hη)
    (coe_projResistivityEquiv ΩC η hη)
theorem projResistivitySqrtEquiv_def :
    (projResistivitySqrtEquiv ΩC η hη : HL ΩC →L[ℝ] HL ΩC) =
      (projResistivityOp ΩC η hη.memLp).posSqrt := ContinuousLinearMap.ext fun _ ↦ rfl
@[grind =] theorem projResistivitySqrtEquiv_apply (u : HL ΩC) :
    projResistivitySqrtEquiv ΩC η hη u = (projResistivityOp ΩC η hη.memLp).posSqrt u := by rfl
/-- Applying `projResistivitySqrtEquiv` twice recovers `projResistivityOp`. -/
@[simp] theorem projResistivitySqrtEquiv_apply_apply (u : HL ΩC) :
    projResistivitySqrtEquiv ΩC η hη (projResistivitySqrtEquiv ΩC η hη u) =
      projResistivityOp ΩC η hη.memLp u :=
  ContinuousLinearMap.posSqrt_posSqrt_apply (nonneg_projResistivityOp_of_admissible hη) u
/-- Applying `projResistivityOp` to `(projResistivitySqrtEquiv ...).symm u` yields
`projResistivitySqrtEquiv ... u`. -/
theorem projResistivityOp_symm_projResistivitySqrtEquiv (u : HL ΩC) :
    projResistivityOp ΩC η hη.memLp ((projResistivitySqrtEquiv ΩC η hη).symm u) =
      projResistivitySqrtEquiv ΩC η hη u := by
  rw [← projResistivitySqrtEquiv_apply_apply ΩC η hη, ContinuousLinearEquiv.apply_symm_apply]
/-- Self-adjointness of `(projResistivitySqrtEquiv ΩC η hη : HL ΩC →L[ℝ] HL ΩC)`. -/
theorem isSelfAdjoint_projResistivitySqrtEquiv :
    IsSelfAdjoint (projResistivitySqrtEquiv ΩC η hη : HL ΩC →L[ℝ] HL ΩC) := by
  rw [projResistivitySqrtEquiv_def]
  exact ContinuousLinearMap.isSelfAdjoint_posSqrt (projResistivityOp ΩC η hη.memLp)
/-- Self-adjointness of `((projResistivitySqrtEquiv ΩC η hη).symm : HL ΩC →L[ℝ] HL ΩC)`. -/
theorem isSelfAdjoint_projResistivitySqrtEquiv_symm :
    IsSelfAdjoint ((projResistivitySqrtEquiv ΩC η hη).symm : HL ΩC →L[ℝ] HL ΩC) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  change ⟪(projResistivitySqrtEquiv ΩC η hη).symm u, v⟫_ℝ =
    ⟪u, (projResistivitySqrtEquiv ΩC η hη).symm v⟫_ℝ
  conv_lhs => rw [← (projResistivitySqrtEquiv ΩC η hη).apply_symm_apply v]
  conv_rhs => rw [← (projResistivitySqrtEquiv ΩC η hη).apply_symm_apply u]
  simpa only [ContinuousLinearEquiv.coe_coe] using
    (inner_selfAdjoint_apply (isSelfAdjoint_projResistivitySqrtEquiv ΩC η hη)
      ((projResistivitySqrtEquiv ΩC η hη).symm u) ((projResistivitySqrtEquiv ΩC η hη).symm v)).symm
@[simp] theorem adjoint_projResistivitySqrtEquiv_symm :
    ((projResistivitySqrtEquiv ΩC η hη).symm : HL ΩC →L[ℝ] HL ΩC)† =
      ((projResistivitySqrtEquiv ΩC η hη).symm : HL ΩC →L[ℝ] HL ΩC) :=
  (isSelfAdjoint_projResistivitySqrtEquiv_symm ΩC η hη).adjoint_eq
/-- Isometric inner-product identity $\langle S_\eta u, S_\eta v \rangle =
\langle \mathcal{P}_C \eta \mathcal{P}_C u, v \rangle$. -/
theorem inner_projResistivitySqrtEquiv_eq (u v : HL ΩC) :
    ⟪projResistivitySqrtEquiv ΩC η hη u, projResistivitySqrtEquiv ΩC η hη v⟫_ℝ =
      ⟪projResistivityOp ΩC η hη.memLp u, v⟫_ℝ := by
  have hsa : ⟪projResistivitySqrtEquiv ΩC η hη u, projResistivitySqrtEquiv ΩC η hη v⟫_ℝ =
      ⟪u, projResistivitySqrtEquiv ΩC η hη (projResistivitySqrtEquiv ΩC η hη v)⟫_ℝ := by
    simpa only [ContinuousLinearEquiv.coe_coe] using inner_selfAdjoint_apply
      (isSelfAdjoint_projResistivitySqrtEquiv ΩC η hη) u (projResistivitySqrtEquiv ΩC η hη v)
  rw [hsa, projResistivitySqrtEquiv_apply_apply ΩC η hη v,
    ← inner_selfAdjoint_apply (isSelfAdjoint_projResistivityOp ΩC η hη.memLp) u v]
/-- Squared-norm identity for `projResistivitySqrtEquiv` on $H_L(\Omega_C)$. -/
theorem norm_projResistivitySqrtEquiv_sq (u : HL ΩC) :
    ‖projResistivitySqrtEquiv ΩC η hη u‖ ^ 2 = ⟪projResistivityOp ΩC η hη.memLp u, u⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_projResistivitySqrtEquiv_eq]
end ResistivitySqrt

/-! ### Section 3: Reduced Eddy Operator, $\tau_1(\eta)$, and Pole Threshold $\lambda_1(\eta)$ -/

section ReducedAndTau1
variable (μ₀ : ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
  (hΩC : Bornology.IsBounded (SetLike.coe ΩC))
  (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : IsAdmissibleResistivity ΩC η)
/-- Reduced symmetric eddy-current operator
$K_\eta = S_\eta^{-1} (\mathcal{P}_C \mathcal{A}_{cc}) S_\eta^{-1}$ on $H_L(\Omega_C)$. -/
def reducedEddyOp : HL ΩC →L[ℝ] HL ΩC :=
  ((projResistivitySqrtEquiv ΩC η hη).symm : HL ΩC →L[ℝ] HL ΩC) ∘L
    projAcc μ₀ ΩC hΩC ∘L ((projResistivitySqrtEquiv ΩC η hη).symm : HL ΩC →L[ℝ] HL ΩC)
theorem reducedEddyOp_def : reducedEddyOp μ₀ ΩC hΩC η hη =
    ((projResistivitySqrtEquiv ΩC η hη).symm : HL ΩC →L[ℝ] HL ΩC) ∘L
      projAcc μ₀ ΩC hΩC ∘L ((projResistivitySqrtEquiv ΩC η hη).symm : HL ΩC →L[ℝ] HL ΩC) := by rfl
@[simp, grind =] theorem reducedEddyOp_apply (u : HL ΩC) :
    reducedEddyOp μ₀ ΩC hΩC η hη u = (projResistivitySqrtEquiv ΩC η hη).symm
      (projAcc μ₀ ΩC hΩC ((projResistivitySqrtEquiv ΩC η hη).symm u)) := by rfl
/-- Quadratic-form congruence between `reducedEddyOp` and `projAcc`. -/
theorem inner_reducedEddyOp_eq (u v : HL ΩC) :
    ⟪reducedEddyOp μ₀ ΩC hΩC η hη u, v⟫_ℝ =
      ⟪projAcc μ₀ ΩC hΩC ((projResistivitySqrtEquiv ΩC η hη).symm u),
        (projResistivitySqrtEquiv ΩC η hη).symm v⟫_ℝ := by
  rw [reducedEddyOp_apply]
  exact inner_selfAdjoint_apply (isSelfAdjoint_projResistivitySqrtEquiv_symm ΩC η hη) _ v
/-- `reducedEddyOp` is self-adjoint on $H_L(\Omega_C)$. -/
theorem isSelfAdjoint_reducedEddyOp : IsSelfAdjoint (reducedEddyOp μ₀ ΩC hΩC η hη) := by
  have h := (isSelfAdjoint_projAcc μ₀ ΩC hΩC).adjoint_conj
    ((projResistivitySqrtEquiv ΩC η hη).symm : HL ΩC →L[ℝ] HL ΩC)
  rwa [adjoint_projResistivitySqrtEquiv_symm ΩC η hη, ← reducedEddyOp_def] at h
/-- `reducedEddyOp` is a compact operator on $H_L(\Omega_C)$. -/
theorem isCompactOperator_reducedEddyOp : IsCompactOperator (reducedEddyOp μ₀ ΩC hΩC η hη) := by
  rw [reducedEddyOp_def]
  exact ((isCompactOperator_projAcc μ₀ ΩC hΩC).comp_clm
    ((projResistivitySqrtEquiv ΩC η hη).symm : HL ΩC →L[ℝ] HL ΩC)).clm_comp
    ((projResistivitySqrtEquiv ΩC η hη).symm : HL ΩC →L[ℝ] HL ΩC)
/-- Principal eddy-current relaxation time constant $\tau_1(\eta) = \|K_\eta\|$. -/
def tau1 : ℝ := ‖reducedEddyOp μ₀ ΩC hΩC η hη‖
theorem tau1_def : tau1 μ₀ ΩC hΩC η hη = ‖reducedEddyOp μ₀ ΩC hΩC η hη‖ := by rfl
/-- Leading spectral pole threshold $\lambda_1(\eta) = -1 / \tau_1(\eta)$. -/
def poleThreshold : ℝ := -1 / tau1 μ₀ ΩC hΩC η hη
theorem poleThreshold_def : poleThreshold μ₀ ΩC hΩC η hη = -1 / tau1 μ₀ ΩC hΩC η hη := by rfl
/-- Nonnegativity of `tau1`. -/
theorem tau1_nonneg : 0 ≤ tau1 μ₀ ΩC hΩC η hη := norm_nonneg _
/-- Nonpositivity of `poleThreshold`. -/
theorem poleThreshold_nonpos : poleThreshold μ₀ ΩC hΩC η hη ≤ 0 := by
  rw [poleThreshold_def]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (norm_nonneg _)
/-- Fundamental Rayleigh inequality on $H_L(\Omega_C)$. -/
theorem inner_projAcc_self_le_tau1_mul (j : HL ΩC) :
    ⟪projAcc μ₀ ΩC hΩC j, j⟫_ℝ ≤
      tau1 μ₀ ΩC hΩC η hη * ⟪projResistivityOp ΩC η hη.memLp j, j⟫_ℝ := by
  let S := projResistivitySqrtEquiv ΩC η hη; let u : HL ΩC := S j
  have hinner : ⟪projAcc μ₀ ΩC hΩC j, j⟫_ℝ = ⟪reducedEddyOp μ₀ ΩC hΩC η hη u, u⟫_ℝ := by
    conv_lhs => rw [← S.symm_apply_apply j]
    exact (inner_reducedEddyOp_eq μ₀ ΩC hΩC η hη u u).symm
  rw [hinner, tau1_def, ← norm_projResistivitySqrtEquiv_sq ΩC η hη j]
  change ⟪reducedEddyOp μ₀ ΩC hΩC η hη u, u⟫_ℝ ≤ ‖reducedEddyOp μ₀ ΩC hΩC η hη‖ * ‖u‖ ^ 2
  calc ⟪reducedEddyOp μ₀ ΩC hΩC η hη u, u⟫_ℝ
      ≤ ‖reducedEddyOp μ₀ ΩC hΩC η hη u‖ * ‖u‖ := real_inner_le_norm _ _
    _ ≤ (‖reducedEddyOp μ₀ ΩC hΩC η hη‖ * ‖u‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (le_opNorm _ u) (norm_nonneg u)
    _ = ‖reducedEddyOp μ₀ ΩC hΩC η hη‖ * ‖u‖ ^ 2 := by ring
end ReducedAndTau1

/-- Strict positivity of `reducedEddyOp` for $\mu_0 > 0$ and $u \ne 0$. -/
theorem inner_reducedEddyOp_self_pos {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : IsAdmissibleResistivity ΩC η) {u : HL ΩC} (hu : u ≠ 0) :
    0 < ⟪reducedEddyOp μ₀ ΩC hΩC η hη u, u⟫_ℝ := by
  rw [inner_reducedEddyOp_eq]
  exact inner_projAcc_self_pos hμ₀ ΩC hΩC ((map_ne_zero_iff (projResistivitySqrtEquiv ΩC η hη).symm
    (projResistivitySqrtEquiv ΩC η hη).symm.injective).mpr hu)
/-- Triviality of the kernel of `reducedEddyOp` for $\mu_0 > 0$. -/
@[simp] theorem ker_reducedEddyOp_eq_bot {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (ΩC : Opens (EuclideanSpace ℝ (Fin 3))) (hΩC : Bornology.IsBounded (SetLike.coe ΩC))
    (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : IsAdmissibleResistivity ΩC η) :
    (reducedEddyOp μ₀ ΩC hΩC η hη).ker = ⊥ := by
  rw [LinearMap.ker_eq_bot]; intro u v huv; by_contra hne
  simp only [ContinuousLinearMap.coe_coe] at huv
  have hpos := inner_reducedEddyOp_self_pos hμ₀ ΩC hΩC η hη (sub_ne_zero.mpr hne)
  rw [map_sub, sub_eq_zero.mpr huv, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
/-- `reducedEddyOp` is a positive operator on $H_L(\Omega_C)$ for $\mu_0 \ge 0$. -/
theorem isPositive_reducedEddyOp {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hη : IsAdmissibleResistivity ΩC η) : (reducedEddyOp μ₀ ΩC hΩC η hη).IsPositive :=
  (ContinuousLinearMap.isPositive_iff' _).mpr ⟨isSelfAdjoint_reducedEddyOp μ₀ ΩC hΩC η hη,
    fun u ↦ by rw [inner_reducedEddyOp_eq]; exact inner_projAcc_self_nonneg hμ₀ ΩC hΩC _⟩
/-- Strict positivity of `tau1` when $\mu_0 > 0$ and $\Omega_C$ is nonempty. -/
theorem tau1_pos {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : IsAdmissibleResistivity ΩC η) :
    0 < tau1 μ₀ ΩC hΩC η hη := by
  have : Nontrivial (HL ΩC) := nontrivial_HL_of_nonempty hΩC_ne
  obtain ⟨u, hu⟩ := exists_ne (0 : HL ΩC); rw [tau1_def, norm_pos_iff]; intro hzero
  have hpos := inner_reducedEddyOp_self_pos hμ₀ ΩC hΩC η hη hu
  rw [hzero, zero_apply, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
/-- Strict negativity of `poleThreshold` when $\mu_0 > 0$ and $\Omega_C$ is nonempty. -/
theorem poleThreshold_neg {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : IsAdmissibleResistivity ΩC η) :
    poleThreshold μ₀ ΩC hΩC η hη < 0 := by
  rw [poleThreshold_def]
  exact div_neg_of_neg_of_pos (by norm_num) (tau1_pos hμ₀ ΩC hΩC hΩC_ne η hη)
/-- Constant-resistivity operator-norm identity
$\|\mathcal{P}_C \mathcal{A}_{cc} \mathcal{P}_C\| = c\,\tau_1(c)$ for any $c > 0$. -/
theorem norm_projAcc_eq_mul_tau1_const (μ₀ : ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) {c : ℝ} (hc : 0 < c) :
    ‖projAcc μ₀ ΩC hΩC‖ =
      c * tau1 μ₀ ΩC hΩC (fun _ ↦ c) (isAdmissibleResistivity_const ΩC hc) := by
  let hη := isAdmissibleResistivity_const ΩC hc; let S := projResistivitySqrtEquiv ΩC (fun _ ↦ c) hη
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsq_inv : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ = c⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hc.le]
  have hR_eq : projResistivityOp ΩC (fun _ ↦ c) hη.memLp = c • ContinuousLinearMap.id ℝ (HL ΩC) :=
    (congr_arg (projResistivityOp ΩC (fun _ ↦ c))
      (Subsingleton.elim hη.memLp (memLp_top_const c))).trans (projResistivityOp_const ΩC c)
  have hpos_sqrt : (projResistivityOp ΩC (fun _ ↦ c) hη.memLp).posSqrt =
      Real.sqrt c • ContinuousLinearMap.id ℝ (HL ΩC) :=
    (congr_arg ContinuousLinearMap.posSqrt hR_eq).trans (posSqrt_smul_id (H := HL ΩC) hc.le)
  have hpos_sqrt_apply (v : HL ΩC) : S v = Real.sqrt c • v := by
    simpa only [S, projResistivitySqrtEquiv_apply, smul_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hpos_sqrt v
  have hsymm (u : HL ΩC) : S.symm u = (Real.sqrt c)⁻¹ • u :=
    S.injective <| (S.apply_symm_apply u).trans <| (by
      rw [smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul] :
        u = Real.sqrt c • ((Real.sqrt c)⁻¹ • u)).trans (hpos_sqrt_apply ((Real.sqrt c)⁻¹ • u)).symm
  have hK : reducedEddyOp μ₀ ΩC hΩC (fun _ ↦ c) hη = c⁻¹ • projAcc μ₀ ΩC hΩC :=
    ContinuousLinearMap.ext fun u ↦ calc
      reducedEddyOp μ₀ ΩC hΩC (fun _ ↦ c) hη u = S.symm (projAcc μ₀ ΩC hΩC (S.symm u)) := rfl
      _ = S.symm (projAcc μ₀ ΩC hΩC ((Real.sqrt c)⁻¹ • u)) :=
          congr_arg (fun w ↦ S.symm (projAcc μ₀ ΩC hΩC w)) (hsymm u)
      _ = (Real.sqrt c)⁻¹ • projAcc μ₀ ΩC hΩC ((Real.sqrt c)⁻¹ • u) := hsymm _
      _ = (Real.sqrt c)⁻¹ • ((Real.sqrt c)⁻¹ • projAcc μ₀ ΩC hΩC u) :=
          congr_arg ((Real.sqrt c)⁻¹ • ·) (map_smul (projAcc μ₀ ΩC hΩC) _ u)
      _ = ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹) • projAcc μ₀ ΩC hΩC u := smul_smul _ _ _
      _ = (c⁻¹ • projAcc μ₀ ΩC hΩC) u := congr_arg (· • projAcc μ₀ ΩC hΩC u) hsq_inv
  have hnormK : ‖reducedEddyOp μ₀ ΩC hΩC (fun _ ↦ c) hη‖ = c⁻¹ * ‖projAcc μ₀ ΩC hΩC‖ :=
    (congr_arg norm hK).trans <| (norm_smul c⁻¹ (projAcc μ₀ ΩC hΩC)).trans <|
      congr_arg (· * ‖projAcc μ₀ ΩC hΩC‖) (Real.norm_of_nonneg (inv_nonneg.mpr hc.le))
  calc ‖projAcc μ₀ ΩC hΩC‖
      = c * (c⁻¹ * ‖projAcc μ₀ ΩC hΩC‖) := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ = c * tau1 μ₀ ΩC hΩC (fun _ ↦ c) hη := congr_arg (c * ·) hnormK.symm

/-! ### Section 4: Ordered Generalized Eddy-Current Eigenmode Basis -/

private theorem exists_ordered_reducedEddy_eigenbasis (μ₀ : ℝ) (ΩC : Opens Vec3)
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    (η : Vec3 → ℝ) (hη : IsAdmissibleResistivity ΩC η) (hμ₀ : 0 < μ₀) :
    ∃ (b : HilbertBasis ℕ ℝ (HL ΩC)) (τ : ℕ → ℝ),
      (∀ n, 0 < τ n) ∧ Antitone τ ∧ Tendsto τ atTop (𝓝 0) ∧
      ∀ n, reducedEddyOp μ₀ ΩC hΩC η hη (b n) = τ n • b n :=
  exists_ordered_compact_pos_eigenbasis (not_finiteDimensional_HL_of_nonempty hΩC_ne)
    (isCompactOperator_reducedEddyOp μ₀ ΩC hΩC η hη) (isSelfAdjoint_reducedEddyOp μ₀ ΩC hΩC η hη)
    fun _ hu ↦ inner_reducedEddyOp_self_pos hμ₀ ΩC hΩC η hη hu

/-- Orthonormal Hilbert basis of $H_L(\Omega_C)$ diagonalizing `reducedEddyOp` in nonincreasing
eigenvalue order when $\mu_0 > 0$ and $\Omega_C$ is nonempty. -/
def reducedEddyBasis (μ₀ : ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : IsAdmissibleResistivity ΩC η) (hμ₀ : 0 < μ₀) :
    HilbertBasis ℕ ℝ (HL ΩC) :=
  (exists_ordered_reducedEddy_eigenbasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀).choose
/-- Ordered sequence of generalized eddy-current relaxation time constants $\tau_n(\eta) > 0$. -/
def eddyTimeConst (μ₀ : ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : IsAdmissibleResistivity ΩC η) (hμ₀ : 0 < μ₀)
    (n : ℕ) : ℝ :=
  ⟪reducedEddyOp μ₀ ΩC hΩC η hη (reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n),
    reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n⟫_ℝ
/-- Ordered $\eta$-orthonormal generalized eddy-current eigenmodes
$\mathbf{j}_n = S_\eta^{-1} b_n \in H_L(\Omega_C)$. -/
def eddyMode (μ₀ : ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : IsAdmissibleResistivity ΩC η) (hμ₀ : 0 < μ₀)
    (n : ℕ) : HL ΩC :=
  (projResistivitySqrtEquiv ΩC η hη).symm (reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n)

section GeneralizedEigenmodes
variable (μ₀ : ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
  (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
  (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : IsAdmissibleResistivity ΩC η) (hμ₀ : 0 < μ₀)

theorem eddyTimeConst_def : eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ = fun n ↦
    ⟪reducedEddyOp μ₀ ΩC hΩC η hη (reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n),
      reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n⟫_ℝ := by rfl
theorem eddyTimeConst_apply (n : ℕ) : eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n =
    ⟪reducedEddyOp μ₀ ΩC hΩC η hη (reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n),
      reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n⟫_ℝ := by rfl
theorem eddyMode_def : eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ = fun n ↦
    (projResistivitySqrtEquiv ΩC η hη).symm (reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n) := by rfl
theorem eddyMode_apply (n : ℕ) : eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n =
    (projResistivitySqrtEquiv ΩC η hη).symm (reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n) := by rfl
@[simp] theorem projResistivitySqrtEquiv_eddyMode (n : ℕ) :
    projResistivitySqrtEquiv ΩC η hη (eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n) =
      reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n :=
  (projResistivitySqrtEquiv ΩC η hη).apply_symm_apply _

private lemma eddyTimeConst_apply_eq_chosen (n : ℕ) :
    eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n =
      (exists_ordered_reducedEddy_eigenbasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀).choose_spec.choose n := by
  let b := reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀
  let spec := (exists_ordered_reducedEddy_eigenbasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀).choose_spec
  have hbev : reducedEddyOp μ₀ ΩC hΩC η hη (b n) = spec.choose n • b n := spec.choose_spec.2.2.2 n
  have hb1 : ⟪b n, b n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 n, one_pow]
  exact (congr_arg (⟪·, b n⟫_ℝ) hbev).trans <|
    (real_inner_smul_left (b n) (b n) (spec.choose n)).trans <|
      (congr_arg (spec.choose n * ·) hb1).trans (mul_one _)

/-- Eigenvalue action of `reducedEddyOp` on `reducedEddyBasis`. -/
theorem reducedEddyOp_reducedEddyBasis (n : ℕ) :
    reducedEddyOp μ₀ ΩC hΩC η hη (reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n) =
      eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n • reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n :=
  ((exists_ordered_reducedEddy_eigenbasis
    μ₀ ΩC hΩC hΩC_ne η hη hμ₀).choose_spec.choose_spec.2.2.2 n).trans
    (congr_arg (· • _) (eddyTimeConst_apply_eq_chosen μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n).symm)
/-- Every generalized eddy-current time constant $\tau_n(\eta)$ is strictly positive. -/
theorem eddyTimeConst_pos (n : ℕ) : 0 < eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n := by
  have h := (exists_ordered_reducedEddy_eigenbasis
    μ₀ ΩC hΩC hΩC_ne η hη hμ₀).choose_spec.choose_spec.1 n
  rwa [← eddyTimeConst_apply_eq_chosen μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n] at h
/-- The relaxation time constants $\tau_n(\eta)$ are ordered in nonincreasing order. -/
theorem antitone_eddyTimeConst : Antitone (eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀) :=
  fun m n hmn ↦ by
    have h := (exists_ordered_reducedEddy_eigenbasis
      μ₀ ΩC hΩC hΩC_ne η hη hμ₀).choose_spec.choose_spec.2.1 hmn
    rwa [← eddyTimeConst_apply_eq_chosen μ₀ ΩC hΩC hΩC_ne η hη hμ₀ m,
      ← eddyTimeConst_apply_eq_chosen μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n] at h
/-- The relaxation time constants $\tau_n(\eta)$ converge to $0$ as $n \to \infty$. -/
theorem tendsto_eddyTimeConst_zero :
    Tendsto (eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀) atTop (𝓝 0) :=
  ((exists_ordered_reducedEddy_eigenbasis
    μ₀ ΩC hΩC hΩC_ne η hη hμ₀).choose_spec.choose_spec.2.2.1).congr fun n ↦
    (eddyTimeConst_apply_eq_chosen μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n).symm
/-- The leading generalized eigenvalue `eddyTimeConst ... 0` equals `tau1`. -/
@[simp] theorem eddyTimeConst_zero_eq_tau1 :
    eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ 0 = tau1 μ₀ ΩC hΩC η hη := by
  let b := reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀
  have hnorm_ev (n : ℕ) : ‖reducedEddyOp μ₀ ΩC hΩC η hη (b n)‖ =
      eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n := by
    dsimp only [b]
    rw [reducedEddyOp_reducedEddyBasis, norm_smul,
      Real.norm_of_nonneg (eddyTimeConst_pos μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n).le,
      b.orthonormal.1 n, mul_one]
  refine le_antisymm ?_ ?_
  · calc eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ 0
        = ‖reducedEddyOp μ₀ ΩC hΩC η hη (b 0)‖ := (hnorm_ev 0).symm
      _ ≤ ‖reducedEddyOp μ₀ ΩC hΩC η hη‖ * ‖b 0‖ := le_opNorm _ _
      _ = tau1 μ₀ ΩC hΩC η hη := by rw [b.orthonormal.1 0, mul_one, tau1_def]
  · rw [tau1_def]
    refine opNorm_le_bound _ (eddyTimeConst_pos μ₀ ΩC hΩC hΩC_ne η hη hμ₀ 0).le fun x ↦
      b.norm_apply_le_of_forall_inner_eq_zero (s := ∅) (fun m n hmn ↦ ?_) (fun n _ ↦ ?_) (by simp)
    · dsimp only [b]
      rw [reducedEddyOp_reducedEddyBasis, reducedEddyOp_reducedEddyBasis, real_inner_smul_left,
        real_inner_smul_right, b.orthonormal.2 hmn, mul_zero, mul_zero]
    · rw [hnorm_ev n]; exact antitone_eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ (Nat.zero_le n)
/-- Every generalized eddy-current eigenmode $\mathbf{j}_n$ is nonzero. -/
theorem eddyMode_ne_zero (n : ℕ) : eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n ≠ 0 :=
  (map_ne_zero_iff (projResistivitySqrtEquiv ΩC η hη).symm
    (projResistivitySqrtEquiv ΩC η hη).symm.injective).mpr
    ((reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀).orthonormal.ne_zero n)
/-- Operator form of the generalized eigenvalue problem on $H_L(\Omega_C)$. -/
theorem projAcc_eddyMode (n : ℕ) :
    projAcc μ₀ ΩC hΩC (eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n) =
      eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n •
        projResistivityOp ΩC η hη.memLp (eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n) := by
  let S := projResistivitySqrtEquiv ΩC η hη; let b := reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀
  apply S.symm.injective
  calc S.symm (projAcc μ₀ ΩC hΩC (eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n))
      = reducedEddyOp μ₀ ΩC hΩC η hη (b n) := rfl
    _ = eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n • b n :=
        reducedEddyOp_reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n
    _ = eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n •
          S.symm (projResistivityOp ΩC η hη.memLp (eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n)) :=
        congr_arg (eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n • ·)
          ((S.symm_apply_apply (b n)).symm.trans
            (congr_arg S.symm (projResistivityOp_symm_projResistivitySqrtEquiv ΩC η hη (b n)).symm))
    _ = S.symm (eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n •
          projResistivityOp ΩC η hη.memLp (eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n)) :=
        (map_smul S.symm _ _).symm
/-- Variational form of the generalized eigenvalue problem on $H_L(\Omega_C)$. -/
theorem inner_Acc_eddyMode_eq (n : ℕ) (wc : HL ΩC) :
    ⟪Acc μ₀ ΩC hΩC (eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n), inclHL ΩC wc⟫_ℝ =
      eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n *
        ⟪mulResistivity ΩC η hη.memLp (inclHL ΩC (eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n)),
          inclHL ΩC wc⟫_ℝ := by
  rw [← inner_projAcc_eq_inner_Acc μ₀ ΩC hΩC, projAcc_eddyMode, real_inner_smul_left,
    projResistivityOp_apply, inner_projHL_left]
/-- $\eta$-orthonormality of `eddyMode` on $H_L(\Omega_C)$. -/
theorem inner_projResistivityOp_eddyMode (m n : ℕ) :
    ⟪projResistivityOp ΩC η hη.memLp (eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ m),
      eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n⟫_ℝ = if m = n then 1 else 0 := by
  rw [← inner_projResistivitySqrtEquiv_eq ΩC η hη, projResistivitySqrtEquiv_eddyMode,
    projResistivitySqrtEquiv_eddyMode]
  exact orthonormal_iff_ite.mp (reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀).orthonormal m n
/-- Inductance orthogonality of `eddyMode` on $H_L(\Omega_C)$. -/
theorem inner_projAcc_eddyMode (m n : ℕ) :
    ⟪projAcc μ₀ ΩC hΩC (eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ m),
      eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n⟫_ℝ =
      if m = n then eddyTimeConst μ₀ ΩC hΩC hΩC_ne η hη hμ₀ m else 0 := by
  rw [projAcc_eddyMode, real_inner_smul_left, inner_projResistivityOp_eddyMode]; split_ifs <;> simp
private lemma inner_projResistivitySqrtEquiv_reducedEddyBasis (u : HL ΩC) (n : ℕ) :
    ⟪projResistivitySqrtEquiv ΩC η hη u, reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n⟫_ℝ =
      ⟪projResistivityOp ΩC η hη.memLp u, eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n⟫_ℝ :=
  (congr_arg (⟪projResistivitySqrtEquiv ΩC η hη u, ·⟫_ℝ)
    (projResistivitySqrtEquiv_eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n).symm).trans
    (inner_projResistivitySqrtEquiv_eq ΩC η hη u _)
/-- Weighted Parseval identity for `eddyMode` on $H_L(\Omega_C)$. -/
theorem hasSum_eddyMode_eta_inner_sq (u : HL ΩC) :
    HasSum (fun n ↦ ⟪projResistivityOp ΩC η hη.memLp u,
      eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n⟫_ℝ ^ 2) ⟪projResistivityOp ΩC η hη.memLp u, u⟫_ℝ := by
  let S := projResistivitySqrtEquiv ΩC η hη; let b := reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀
  refine (Eq.mp (congr_arg (HasSum _) (inner_projResistivitySqrtEquiv_eq ΩC η hη u u))
    (b.hasSum_inner_mul_inner (S u) (S u))).congr_fun fun n ↦ ?_
  have h := inner_projResistivitySqrtEquiv_reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u n
  exact ((congr_arg₂ (· * ·) h ((real_inner_comm (S u) (b n)).trans h)).trans (sq _).symm).symm
/-- Unconditional norm-convergent eigenmode expansion in $H_L(\Omega_C)$. -/
theorem hasSum_eddyMode_expansion (u : HL ΩC) :
    HasSum (fun n ↦ ⟪projResistivityOp ΩC η hη.memLp u, eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n⟫_ℝ •
      eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n) u := by
  let S := projResistivitySqrtEquiv ΩC η hη; let b := reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀
  refine (Eq.mp (congr_arg (HasSum _) (S.symm_apply_apply u))
    (S.symm.toContinuousLinearMap.hasSum (b.hasSum_repr (S u)))).congr_fun fun n ↦ ?_
  have hcoeff : b.repr (S u) n =
      ⟪projResistivityOp ΩC η hη.memLp u, eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n⟫_ℝ :=
    (b.repr_apply_apply (S u) n).trans <| (real_inner_comm (S u) (b n)).trans <|
      inner_projResistivitySqrtEquiv_reducedEddyBasis μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u n
  exact ((map_smul S.symm (b.repr (S u) n) (b n)).trans (congr_arg (· • S.symm (b n)) hcoeff)).symm
/-- Completeness of `eddyMode` in $H_L(\Omega_C)$. -/
theorem eq_zero_of_forall_inner_eddyMode_eq_zero {u : HL ΩC}
    (hu : ∀ n, ⟪projResistivityOp ΩC η hη.memLp u,
      eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ n⟫_ℝ = 0) : u = 0 := by
  have hsum := hasSum_eddyMode_expansion μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u
  simp only [hu, zero_smul] at hsum; exact hsum.unique hasSum_zero
end GeneralizedEigenmodes

/-- Attained Rayleigh-quotient maximum characterization of $\tau_1(\eta)$ on
$H_L(\Omega_C) \setminus \{0\}$. -/
theorem isGreatest_rayleigh_tau1 (μ₀ : ℝ) (ΩC : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩC : Bornology.IsBounded (SetLike.coe ΩC)) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    (η : EuclideanSpace ℝ (Fin 3) → ℝ) (hη : IsAdmissibleResistivity ΩC η) (hμ₀ : 0 < μ₀) :
    IsGreatest
      {r : ℝ | ∃ j : HL ΩC, j ≠ 0 ∧
        r = ⟪projAcc μ₀ ΩC hΩC j, j⟫_ℝ / ⟪projResistivityOp ΩC η hη.memLp j, j⟫_ℝ}
      (tau1 μ₀ ΩC hΩC η hη) := by
  refine ⟨⟨eddyMode μ₀ ΩC hΩC hΩC_ne η hη hμ₀ 0,
    eddyMode_ne_zero μ₀ ΩC hΩC hΩC_ne η hη hμ₀ 0, ?_⟩, ?_⟩
  · rw [inner_projAcc_eddyMode, inner_projResistivityOp_eddyMode]; simp
  · rintro r ⟨j, hj, rfl⟩
    exact (div_le_iff₀ (inner_projResistivityOp_self_pos hη hj)).mpr
      (inner_projAcc_self_le_tau1_mul μ₀ ΩC hΩC η hη j)

end Papers.arxiv_2505_08959

end
