module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Michele Galli, Zejun
   Huang, Gabriele Tartaglino-Mazzucchelli, "Soliton Surfaces and the Geometry of Integrable
   Deformations of the $\mathbb{CP}^{N-1}$ Model", arXiv:2509.05081 (v1),
   https://arxiv.org/abs/2509.05081. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05081.CPNComplex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # $T\bar{T}$ Deformation of the $\mathbb{CP}^{N-1}$ Model (Section 3 & Appendix A)
## Source correspondence
Section 3 (lines 1274--1487) and Appendix A (lines 2599--2705) of `current_draft.tex`,
including counterexamples and repairs for Eqs. (1355) and (1404). -/

public section
namespace Papers.arxiv_2509_05081
open Filter Set Complex
open scoped Topology
noncomputable section
variable {N : ℕ}
private lemma fin2_cases (μ : Fin 2) : μ = 0 ∨ μ = 1 := by fin_cases μ <;> simp

/-! ### 1. Seed invariants, $T\bar{T}$ operators, and flow PDE -/
section SeedAndPDE
section
variable (M : Matrix (Fin 2) (Fin 2) ℝ)
/-- Euclidean $T\bar{T}$ determinant $\det(M)$ (Eq. (1324)). -/
def cpnTTbarOp : ℝ := M 0 0 * M 1 1 - M 0 1 * M 1 0
theorem cpnTTbarOp_def : cpnTTbarOp M = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by rfl
theorem cpnTTbarOp_eq_det : cpnTTbarOp M = M.det := by rw [cpnTTbarOp_def, Matrix.det_fin_two]
theorem cpnTTbarOp_eq_eps2 : cpnTTbarOp M = (1 / 2 : ℝ) * ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ α : Fin 2,
    ∑ β : Fin 2, eps2 μ ν * eps2 α β * M μ α * M ν β := by
  rw [cpnTTbarOp_def]; simp [Fin.sum_univ_two]; ring
theorem cpnTTbarOp_eq_half_trace : cpnTTbarOp M = (1 / 2 : ℝ) * (M.trace ^ 2 - (M * M).trace) := by
  rw [cpnTTbarOp_def]; simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
/-- Trace-quadratic $T\bar{T}$ operator $\frac{1}{2}(\mathrm{tr}(M^2)-(\mathrm{tr}\,M)^2)$. -/
def cpnLorentzTTbar : ℝ := (1 / 2 : ℝ) * ((M * M).trace - M.trace ^ 2)
theorem cpnLorentzTTbar_def : cpnLorentzTTbar M = (1 / 2 : ℝ) * ((M * M).trace - M.trace ^ 2) := by
  rfl
theorem cpnLorentzTTbar_eq_neg_cpnTTbarOp : cpnLorentzTTbar M = -cpnTTbarOp M := by
  rw [cpnLorentzTTbar_def, cpnTTbarOp_eq_half_trace]; ring
end
/-- Deformed stress tensor $4 X^2 \mathcal{L}_X + 2 X \mathcal{L}_Y - \mathcal{L} I$ (Eq.(1348)). -/
def ttbarDeformedStress (L dLX dLY : ℝ) (Xmat : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (4 * dLX) • (Xmat * Xmat) + (2 * dLY) • Xmat - L • (1 : Matrix (Fin 2) (Fin 2) ℝ)
theorem ttbarDeformedStress_def (L dLX dLY : ℝ) (Xmat : Matrix (Fin 2) (Fin 2) ℝ) :
    ttbarDeformedStress L dLX dLY Xmat = (4 * dLX) • (Xmat * Xmat) + (2 * dLY) • Xmat -
      L • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
@[simp] theorem ttbarDeformedStress_apply (L dLX dLY : ℝ) (Xmat : Matrix (Fin 2) (Fin 2) ℝ)
    (μ ν : Fin 2) : ttbarDeformedStress L dLX dLY Xmat μ ν = 4 * dLX * (Xmat * Xmat) μ ν +
      2 * dLY * Xmat μ ν - if μ = ν then L else 0 := by
  rw [ttbarDeformedStress_def]; simp [Matrix.one_apply]
/-- Algebraic $T\bar{T}$ PDE right-hand side (Eq. (1357)). -/
def ttbarFlowRHS (X Y L dLX dLY : ℝ) : ℝ := -4 * (X - Y ^ 2) ^ 2 * dLX ^ 2 + 2 * (X - Y ^ 2) *
  dLY ^ 2 + 4 * Y * (X - Y ^ 2) * dLX * dLY + 4 * X * dLX * L + 2 * Y * dLY * L - L ^ 2
theorem ttbarFlowRHS_def (X Y L dLX dLY : ℝ) : ttbarFlowRHS X Y L dLX dLY = -4 * (X - Y ^ 2) ^ 2 *
    dLX ^ 2 + 2 * (X - Y ^ 2) * dLY ^ 2 + 4 * Y * (X - Y ^ 2) * dLX * dLY + 4 * X * dLX * L +
    2 * Y * dLY * L - L ^ 2 := by rfl
theorem cpnLorentzTTbar_ttbarDeformedStress {L dLX dLY : ℝ} {Xmat : Matrix (Fin 2) (Fin 2) ℝ}
    (hsymm : Xmat 0 1 = Xmat 1 0) : cpnLorentzTTbar (ttbarDeformedStress L dLX dLY Xmat) =
      ttbarFlowRHS (Xmat * Xmat).trace Xmat.trace L dLX dLY := by
  rw [cpnLorentzTTbar_def, ttbarFlowRHS_def]; simp only [Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, ttbarDeformedStress_apply, Fin.sum_univ_two, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]; rw [hsymm]; ring
section
variable (φ : Spacetime2D → Multiplet N) (x : Spacetime2D)
/-- Symmetric tensor $X^{\mu\nu}=2\,\mathrm{Re}\langle D_\mu\phi,D_\nu\phi\rangle$ (Eq.(1333)). -/
def cpnXTensor (μ ν : Fin 2) : ℝ := 2 * (inner ℂ (covDeriv μ φ x) (covDeriv ν φ x)).re
theorem cpnXTensor_def (μ ν : Fin 2) : cpnXTensor φ x μ ν =
    2 * (inner ℂ (covDeriv μ φ x) (covDeriv ν φ x)).re := by rfl
theorem cpnXTensor_symm (μ ν : Fin 2) : cpnXTensor φ x μ ν = cpnXTensor φ x ν μ := by
  simp only [cpnXTensor_def]; rw [← inner_conj_symm (covDeriv ν φ x), Complex.conj_re]
/-- Matrix form of $X^{\mu\nu}$. -/
def cpnXMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (cpnXTensor φ x)
theorem cpnXMatrix_def : cpnXMatrix φ x = Matrix.of (cpnXTensor φ x) := by rfl
@[simp] theorem cpnXMatrix_apply (μ ν : Fin 2) : cpnXMatrix φ x μ ν = cpnXTensor φ x μ ν := by rfl
/-- Quadratic scalar invariant $X = X^{\mu\nu} X_{\mu\nu}$ (Eq. (1338)). -/
def cpnScalarX : ℝ := ∑ μ : Fin 2, ∑ ν : Fin 2, cpnXTensor φ x μ ν ^ 2
theorem cpnScalarX_def :
    cpnScalarX φ x = ∑ μ : Fin 2, ∑ ν : Fin 2, cpnXTensor φ x μ ν ^ 2 := by rfl
theorem cpnScalarX_eq_trace_sq : cpnScalarX φ x = (cpnXMatrix φ x * cpnXMatrix φ x).trace := by
  simp only [cpnScalarX_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cpnXMatrix_apply,
    Fin.sum_univ_two]; rw [cpnXTensor_symm φ x 1 0]; ring
/-- Linear scalar invariant $Y = X^\mu{}_\mu = X_{00} + X_{11}$ (Eq. (1339)). -/
def cpnScalarY : ℝ := cpnXTensor φ x 0 0 + cpnXTensor φ x 1 1
theorem cpnScalarY_def : cpnScalarY φ x = cpnXTensor φ x 0 0 + cpnXTensor φ x 1 1 := by rfl
theorem cpnScalarY_eq_trace : cpnScalarY φ x = (cpnXMatrix φ x).trace := by
  simp [cpnScalarY_def, Matrix.trace]
theorem cpnScalarY_eq_two_lagrangian : cpnScalarY φ x = 2 * cpnLagrangian φ x := by
  simp only [cpnScalarY_def, cpnXTensor_def, cpnLagrangian_def, inner_multiplet_self,
    Complex.ofReal_re, Fin.sum_univ_two]; ring
theorem cpnStressTensor_eq_cpnXTensor (μ ν : Fin 2) : cpnStressTensor φ x μ ν = cpnXTensor φ x μ ν -
    (if μ = ν then 1 else 0) * (cpnScalarY φ x / 2) := by
  rw [cpnStressTensor_def, cpnXTensor_def, cpnScalarY_eq_two_lagrangian]; split_ifs <;> ring
theorem cpnStressMatrix_eq_cpnXMatrix : Matrix.of (cpnStressTensor φ x) =
    cpnXMatrix φ x - (cpnScalarY φ x / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext μ ν; simp [cpnStressTensor_eq_cpnXTensor, Matrix.one_apply]
theorem cpnTTbarOp_seed : cpnTTbarOp (Matrix.of (cpnStressTensor φ x)) = cpnScalarY φ x ^ 2 / 4 -
    cpnScalarX φ x / 2 := by
  rw [cpnTTbarOp_eq_half_trace, cpnStressMatrix_eq_cpnXMatrix]; simp only [Matrix.trace,
    Matrix.diag_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
    cpnXMatrix_apply, smul_eq_mul, Fin.sum_univ_two, cpnScalarX_def, cpnScalarY_def, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]; rw [cpnXTensor_symm φ x 1 0]
  ring
theorem cpnTTbarOp_seed_eq_neg_sq : cpnTTbarOp (Matrix.of (cpnStressTensor φ x)) =
    -(cpnStressTensor φ x 0 0 ^ 2 + cpnStressTensor φ x 0 1 ^ 2) := by
  have htr : cpnStressTensor φ x 1 1 = -cpnStressTensor φ x 0 0 := by
    linarith [cpnStressTensor_trace φ x]
  simp [cpnTTbarOp_def, htr, cpnStressTensor_symm φ x 1 0]; ring
theorem cpnLorentzTTbar_seed : cpnLorentzTTbar (Matrix.of (cpnStressTensor φ x)) =
    cpnScalarX φ x / 2 - cpnScalarY φ x ^ 2 / 4 := by
  rw [cpnLorentzTTbar_eq_neg_cpnTTbarOp, cpnTTbarOp_seed]; ring
theorem ttbarDeformedStress_seed_repaired : ttbarDeformedStress (cpnScalarY φ x / 2) 0 (1 / 2)
    (cpnXMatrix φ x) = Matrix.of (cpnStressTensor φ x) ∧ ttbarFlowRHS (cpnScalarX φ x)
    (cpnScalarY φ x) (cpnScalarY φ x / 2) 0 (1 / 2) = cpnLorentzTTbar (Matrix.of
    (cpnStressTensor φ x)) := by
  refine ⟨?_, by rw [ttbarFlowRHS_def, cpnLorentzTTbar_seed]; ring⟩; ext μ ν
  simp [ttbarDeformedStress_apply, cpnStressTensor_eq_cpnXTensor]
end
/-- Discriminant $1 - 2\gamma Y + 2\gamma^2 (Y^2 - X)$ (Eq. (1426)). -/
def ttbarDiscriminant (X Y γ : ℝ) : ℝ := 1 - 2 * γ * Y + 2 * γ ^ 2 * (Y ^ 2 - X)
theorem ttbarDiscriminant_def (X Y γ : ℝ) :
    ttbarDiscriminant X Y γ = 1 - 2 * γ * Y + 2 * γ ^ 2 * (Y ^ 2 - X) := by rfl
/-- $T\bar{T}$-deformed $\mathbb{CP}^{N-1}$ Lagrangian (Eq. (1363)). -/
def ttbarDeformedLagrangian (X Y γ : ℝ) : ℝ := (1 - Real.sqrt (ttbarDiscriminant X Y γ)) / (2 * γ)
theorem ttbarDeformedLagrangian_def (X Y γ : ℝ) :
    ttbarDeformedLagrangian X Y γ = (1 - Real.sqrt (ttbarDiscriminant X Y γ)) / (2 * γ) := by rfl
/-- Constraint-embedded discriminant (Eq. (1369)). -/
def ttbarConstrainedDiscriminant (X Y K γ : ℝ) : ℝ :=
  1 - 2 * γ * (1 - K * γ / 2) * Y + 2 * γ ^ 2 * (Y ^ 2 - X) * (1 - K * γ / 2) ^ 2
theorem ttbarConstrainedDiscriminant_def (X Y K γ : ℝ) : ttbarConstrainedDiscriminant X Y K γ =
    1 - 2 * γ * (1 - K * γ / 2) * Y + 2 * γ ^ 2 * (Y ^ 2 - X) * (1 - K * γ / 2) ^ 2 := by rfl
/-- Constraint-embedded deformed Lagrangian $\mathcal{L}(X, Y, K, \gamma)$ (Eq. (1369)). -/
def ttbarDeformedConstrainedLagrangian (X Y K γ : ℝ) : ℝ :=
  (1 - K * γ - Real.sqrt (ttbarConstrainedDiscriminant X Y K γ)) / (2 * γ * (1 - K * γ / 2))
theorem ttbarDeformedConstrainedLagrangian_def (X Y K γ : ℝ) : ttbarDeformedConstrainedLagrangian
    X Y K γ = (1 - K * γ - Real.sqrt (ttbarConstrainedDiscriminant X Y K γ)) /
      (2 * γ * (1 - K * γ / 2)) := by rfl
theorem ttbarDeformedConstrainedLagrangian_eq_shift (X Y K γ : ℝ) (hγ : γ ≠ 0)
    (ha : 1 - K * γ / 2 ≠ 0) : ttbarDeformedConstrainedLagrangian X Y K γ =
      ttbarDeformedLagrangian X Y (γ * (1 - K * γ / 2)) - K / (2 - K * γ) := by
  have h2a : 2 - K * γ ≠ 0 := fun h ↦ ha (by linarith)
  rw [ttbarDeformedConstrainedLagrangian_def, ttbarDeformedLagrangian_def,
    ttbarConstrainedDiscriminant_def, ttbarDiscriminant_def,
    show 1 - 2 * (γ * (1 - K * γ / 2)) * Y + 2 * (γ * (1 - K * γ / 2)) ^ 2 * (Y ^ 2 - X) =
      1 - 2 * γ * (1 - K * γ / 2) * Y + 2 * γ ^ 2 * (Y ^ 2 - X) * (1 - K * γ / 2) ^ 2 by ring]
  field_simp [hγ, ha, h2a]; ring
theorem ttbarDeformedLagrangian_tendsto_zero (X Y : ℝ) :
    Tendsto (fun g ↦ ttbarDeformedLagrangian X Y g) (𝓝[≠] 0) (𝓝 (Y / 2)) := by
  have hc : ContinuousAt (ttbarDiscriminant X Y) 0 := by unfold ttbarDiscriminant; fun_prop
  have hD0 : ttbarDiscriminant X Y 0 = 1 := by simp [ttbarDiscriminant_def]
  have hev : (fun g ↦ ttbarDeformedLagrangian X Y g) =ᶠ[𝓝[≠] 0] fun g ↦ (Y - g * (Y ^ 2 - X)) /
      (1 + Real.sqrt (ttbarDiscriminant X Y g)) := by
    filter_upwards [hc.continuousWithinAt.eventually (Ioi_mem_nhds (hD0 ▸ zero_lt_one)),
      self_mem_nhdsWithin] with g hg (hg0 : g ≠ 0)
    have hsq := (Real.sq_sqrt hg.le).trans (ttbarDiscriminant_def X Y g)
    rw [ttbarDeformedLagrangian_def]
    field_simp [hg0, (by positivity : 0 < 1 + Real.sqrt (ttbarDiscriminant X Y g)).ne']
    linear_combination -hsq
  rw [tendsto_congr' hev]; exact (Tendsto.div (tendsto_const_nhds.sub
    (continuousWithinAt_id.tendsto.mul tendsto_const_nhds)) (tendsto_const_nhds.add
    hc.continuousWithinAt.tendsto.sqrt) (by rw [hD0]; norm_num)).trans_eq (by rw [hD0]; norm_num)
theorem hasDerivAt_ttbarDeformedLagrangian_X {X Y γ : ℝ} (hγ : γ ≠ 0)
    (hD : 0 < ttbarDiscriminant X Y γ) : HasDerivAt (fun x' ↦ ttbarDeformedLagrangian x' Y γ)
      (γ / (2 * Real.sqrt (ttbarDiscriminant X Y γ))) X :=
  have hDX : HasDerivAt (fun x' ↦ ttbarDiscriminant x' Y γ) (-2 * γ ^ 2) X := by
    simp_rw [ttbarDiscriminant_def]; exact ((hasDerivAt_const X _).fun_add
      (((hasDerivAt_const X (Y ^ 2)).fun_sub (hasDerivAt_id' X)).const_mul _)).congr_deriv (by ring)
  (((hasDerivAt_const X (1 : ℝ)).fun_sub (hDX.sqrt hD.ne')).div_const (2 * γ)).congr_deriv
    (by field_simp [hγ, Real.sqrt_ne_zero'.mpr hD]; ring)
theorem hasDerivAt_ttbarDeformedLagrangian_Y {X Y γ : ℝ} (hγ : γ ≠ 0)
    (hD : 0 < ttbarDiscriminant X Y γ) : HasDerivAt (fun y' ↦ ttbarDeformedLagrangian X y' γ)
      ((1 - 2 * γ * Y) / (2 * Real.sqrt (ttbarDiscriminant X Y γ))) Y :=
  have hDY : HasDerivAt (fun y' ↦ ttbarDiscriminant X y' γ) (-2 * γ + 4 * γ ^ 2 * Y) Y := by
    simp_rw [ttbarDiscriminant_def]; exact (((hasDerivAt_const Y (1 : ℝ)).fun_sub ((hasDerivAt_id'
      Y).const_mul (2 * γ))).fun_add (((hasDerivAt_pow 2 Y).fun_sub (hasDerivAt_const Y
      X)).const_mul (2 * γ ^ 2))).congr_deriv (by push_cast; ring)
  (((hasDerivAt_const Y (1 : ℝ)).fun_sub (hDY.sqrt hD.ne')).div_const (2 * γ)).congr_deriv
    (by field_simp [hγ, Real.sqrt_ne_zero'.mpr hD]; ring)
/-- Discrepancy for Eq. (1355): $\lim_{\gamma\to 0}\partial_Y\mathcal{L} = 1/2$, not $1$. -/
theorem tendsto_deriv_Y_ttbarDeformedLagrangian_zero (X Y : ℝ) : Tendsto (fun g ↦
    (1 - 2 * g * Y) / (2 * Real.sqrt (ttbarDiscriminant X Y g))) (𝓝[≠] 0) (𝓝 (1 / 2)) :=
  have hc : ContinuousAt (ttbarDiscriminant X Y) 0 := by unfold ttbarDiscriminant; fun_prop
  have hD0 : ttbarDiscriminant X Y 0 = 1 := by simp [ttbarDiscriminant_def]
  (Tendsto.div (tendsto_const_nhds.sub ((tendsto_const_nhds.mul
    continuousWithinAt_id.tendsto).mul tendsto_const_nhds)) (tendsto_const_nhds.mul
    hc.continuousWithinAt.tendsto.sqrt) (by rw [hD0]; norm_num)).trans_eq (by rw [hD0]; norm_num)
theorem erratum_eq_1355_paper_dLY_ne_seed {Xmat : Matrix (Fin 2) (Fin 2) ℝ} (hX : Xmat ≠ 0) :
    ttbarDeformedStress (Xmat.trace / 2) 0 1 Xmat ≠ Xmat - (Xmat.trace / 2) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h; apply hX; ext μ ν; have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M μ ν) h
  simp [ttbarDeformedStress_apply, Matrix.one_apply] at he ⊢; linarith
theorem hasDerivAt_ttbarDeformedLagrangian_gamma {X Y γ : ℝ} (hγ : γ ≠ 0)
    (hD : 0 < ttbarDiscriminant X Y γ) : HasDerivAt (fun g ↦ ttbarDeformedLagrangian X Y g)
      ((1 - γ * Y - Real.sqrt (ttbarDiscriminant X Y γ)) / (2 * γ ^ 2 * Real.sqrt
        (ttbarDiscriminant X Y γ))) γ := by
  have hDg : HasDerivAt (fun g ↦ ttbarDiscriminant X Y g) (-2 * Y + 4 * γ * (Y ^ 2 - X)) γ := by
    simp_rw [ttbarDiscriminant_def]; exact (((hasDerivAt_const γ (1 : ℝ)).fun_sub (((hasDerivAt_id'
      γ).const_mul 2).mul_const Y)).fun_add (((hasDerivAt_pow 2 γ).const_mul 2).mul_const
      (Y ^ 2 - X))).congr_deriv (by push_cast; ring)
  have hsq := (Real.sq_sqrt hD.le).trans (ttbarDiscriminant_def X Y γ)
  refine (((hasDerivAt_const γ (1 : ℝ)).fun_sub (hDg.sqrt hD.ne')).fun_div
    ((hasDerivAt_id' γ).const_mul 2) (mul_ne_zero two_ne_zero hγ)).congr_deriv ?_
  field_simp [hγ, Real.sqrt_ne_zero'.mpr hD]; linear_combination 2 * hsq
private lemma ttbar_pde_alg {X Y γ s : ℝ} (hγ : γ ≠ 0) (hsr : s ≠ 0)
    (hsq : s ^ 2 = 1 - 2 * γ * Y + 2 * γ ^ 2 * (Y ^ 2 - X)) : (1 - γ * Y - s) / (2 * γ ^ 2 * s) =
      ttbarFlowRHS X Y ((1 - s) / (2 * γ)) (γ / (2 * s)) ((1 - 2 * γ * Y) / (2 * s)) := by
  rw [ttbarFlowRHS_def]; set D := 1 - 2 * γ * Y + 2 * γ ^ 2 * (Y ^ 2 - X)
  have hs3 : s ^ 3 = s * D := by linear_combination s * hsq
  have hs4 : s ^ 4 = D ^ 2 := by linear_combination (s ^ 2 + D) * hsq
  field_simp [hγ, hsr]; ring_nf; rw [hs4, hs3, hsq]; ring
theorem ttbarDeformedLagrangian_satisfies_pde {X Y γ : ℝ} (hγ : γ ≠ 0)
    (hD : 0 < ttbarDiscriminant X Y γ) : deriv (fun g ↦ ttbarDeformedLagrangian X Y g) γ =
      ttbarFlowRHS X Y (ttbarDeformedLagrangian X Y γ) (deriv (fun x' ↦ ttbarDeformedLagrangian x'
        Y γ) X) (deriv (fun y' ↦ ttbarDeformedLagrangian X y' γ) Y) := by
  rw [(hasDerivAt_ttbarDeformedLagrangian_gamma hγ hD).deriv, (hasDerivAt_ttbarDeformedLagrangian_X
    hγ hD).deriv, (hasDerivAt_ttbarDeformedLagrangian_Y hγ hD).deriv, ttbarDeformedLagrangian_def]
  exact ttbar_pde_alg hγ (Real.sqrt_ne_zero'.mpr hD) (Real.sq_sqrt hD.le)
theorem ttbarDeformedConstrainedLagrangian_satisfies_pde {X Y K γ : ℝ} (hγ : γ ≠ 0)
    (ha : 1 - K * γ / 2 ≠ 0) (hD : 0 < ttbarConstrainedDiscriminant X Y K γ) :
    deriv (fun g ↦ ttbarDeformedConstrainedLagrangian X Y K g) γ = ttbarFlowRHS X Y
      (ttbarDeformedConstrainedLagrangian X Y K γ) (deriv (fun x' ↦
      ttbarDeformedConstrainedLagrangian x' Y K γ) X) (deriv (fun y' ↦
      ttbarDeformedConstrainedLagrangian X y' K γ) Y) := by
  let a := 1 - K * γ / 2; let γ' := γ * a; have hγ' : γ' ≠ 0 := mul_ne_zero hγ ha
  have h2a : 2 - K * γ ≠ 0 := fun h ↦ ha (by linarith)
  have hD' : 0 < ttbarDiscriminant X Y γ' := by
    convert hD using 1; simp [ttbarDiscriminant_def, ttbarConstrainedDiscriminant_def, γ', a]; ring
  let s := Real.sqrt (ttbarDiscriminant X Y γ'); have hsr : s ≠ 0 := Real.sqrt_ne_zero'.mpr hD'
  let D' := 1 - 2 * γ' * Y + 2 * γ' ^ 2 * (Y ^ 2 - X)
  have hsq : s ^ 2 = D' := (Real.sq_sqrt hD'.le).trans (ttbarDiscriminant_def X Y γ')
  have hsh : ∀ x' y', ttbarDeformedConstrainedLagrangian x' y' K γ =
      ttbarDeformedLagrangian x' y' γ' - K / (2 - K * γ) :=
    fun x' y' ↦ ttbarDeformedConstrainedLagrangian_eq_shift x' y' K γ hγ ha
  have hX : HasDerivAt (fun x' ↦ ttbarDeformedConstrainedLagrangian x' Y K γ) (γ' / (2 * s)) X := by
    simp_rw [hsh]; exact (hasDerivAt_ttbarDeformedLagrangian_X hγ' hD').sub_const _
  have hY : HasDerivAt (fun y' ↦ ttbarDeformedConstrainedLagrangian X y' K γ)
      ((1 - 2 * γ' * Y) / (2 * s)) Y := by
    simp_rw [hsh]; exact (hasDerivAt_ttbarDeformedLagrangian_Y hγ' hD').sub_const _
  have hg_fn : HasDerivAt (fun g ↦ g * (1 - K * g / 2)) (1 - K * γ) γ := ((hasDerivAt_id'
    γ).fun_mul ((hasDerivAt_const γ 1).fun_sub (((hasDerivAt_id' γ).const_mul K).div_const
    2))).congr_deriv (by ring)
  have hc_fn : HasDerivAt (fun g ↦ K / (2 - K * g)) (K ^ 2 / (2 - K * γ) ^ 2) γ :=
    ((hasDerivAt_const γ K).fun_div ((hasDerivAt_const γ 2).fun_sub ((hasDerivAt_id' γ).const_mul
      K)) h2a).congr_deriv (by field_simp [h2a]; ring)
  have hG0 := (((hasDerivAt_ttbarDeformedLagrangian_gamma hγ' hD').comp γ hg_fn).fun_sub
    hc_fn).congr_of_eventuallyEq (((continuousAt_id.eventually_ne hγ).and
    (ContinuousAt.eventually_ne (by fun_prop : ContinuousAt (fun g : ℝ ↦ 1 - K * g / 2) γ)
    ha)).mono fun g ⟨hg0, hga⟩ ↦ ttbarDeformedConstrainedLagrangian_eq_shift X Y K g hg0 hga)
  have hG : HasDerivAt (fun g ↦ ttbarDeformedConstrainedLagrangian X Y K g) ((1 - γ' * Y - s) /
      (2 * γ' ^ 2 * s) * (1 - K * γ) - K ^ 2 / (2 - K * γ) ^ 2) γ := hG0
  have hL : ttbarDeformedLagrangian X Y γ' = (1 - s) / (2 * γ') := by rfl
  have hs3 : s ^ 3 = s * D' := by linear_combination s * hsq
  have hs4 : s ^ 4 = D' ^ 2 := by linear_combination (s ^ 2 + D') * hsq
  rw [hG.deriv, hX.deriv, hY.deriv, hsh X Y, hL, ttbarFlowRHS_def]; field_simp [hγ, ha, hγ', h2a,
    hsr]; ring_nf; rw [hs4, hs3, hsq]; dsimp [D', γ', a]; ring
end SeedAndPDE

/-! ### 2. Picard iteration, Eq. (1404) erratum, and unit constraint preservation -/
section PicardAndConstraint
section
variable (X Y K γ : ℝ)
/-- First-order Picard Lagrangian $\mathcal{L}_1$ (Eq. (1388)). -/
def picardL1 : ℝ := Y / 2 - K / 2 + γ * (X / 2 - Y ^ 2 / 4 - K ^ 2 / 4)
theorem picardL1_def : picardL1 X Y K γ = Y / 2 - K / 2 + γ * (X / 2 - Y ^ 2 / 4 - K ^ 2 / 4) := by
  rfl
/-- First-order Picard $T\bar{T}$ operator $\TTbar_1$ (Eq. (1396)). -/
def picardTTbar1 : ℝ := -K ^ 4 * γ ^ 2 / 16 - K ^ 3 * γ / 4 - K ^ 2 * X * γ ^ 2 / 4 +
  K ^ 2 * Y ^ 2 * γ ^ 2 / 8 - K ^ 2 / 4 - K * X * γ / 2 + K * Y ^ 2 * γ / 4 - X ^ 2 * γ ^ 2 / 4 +
  3 * X * Y ^ 2 * γ ^ 2 / 4 + X * Y * γ + X / 2 - 5 * Y ^ 4 * γ ^ 2 / 16 - Y ^ 3 * γ / 2 - Y ^ 2 / 4
theorem picardTTbar1_def : picardTTbar1 X Y K γ = -K ^ 4 * γ ^ 2 / 16 - K ^ 3 * γ / 4 - K ^ 2 * X *
    γ ^ 2 / 4 + K ^ 2 * Y ^ 2 * γ ^ 2 / 8 - K ^ 2 / 4 - K * X * γ / 2 + K * Y ^ 2 * γ / 4 -
    X ^ 2 * γ ^ 2 / 4 + 3 * X * Y ^ 2 * γ ^ 2 / 4 + X * Y * γ + X / 2 - 5 * Y ^ 4 * γ ^ 2 / 16 -
    Y ^ 3 * γ / 2 - Y ^ 2 / 4 := by rfl
theorem picardTTbar1_eq_ttbarFlowRHS : picardTTbar1 X Y K γ =
    ttbarFlowRHS X Y (picardL1 X Y K γ) (γ / 2) ((1 - γ * Y) / 2) := by
  rw [picardTTbar1_def, ttbarFlowRHS_def, picardL1_def]; ring
/-- Exact second-order Picard Lagrangian $\mathcal{L}_2^{\mathrm{exact}}$ ($-5/48\,Y^4\gamma^3$). -/
def picardL2Exact : ℝ := Y / 2 - K / 2 + γ * (X / 2 - Y ^ 2 / 4 - K ^ 2 / 4) + γ ^ 2 *
  (-K ^ 3 / 8 - K * X / 4 + K * Y ^ 2 / 8 + X * Y / 2 - Y ^ 3 / 4) + γ ^ 3 * (-K ^ 4 / 48 -
  K ^ 2 * X / 12 + K ^ 2 * Y ^ 2 / 24 - X ^ 2 / 12 + X * Y ^ 2 / 4 - 5 / 48 * Y ^ 4)
theorem picardL2Exact_def : picardL2Exact X Y K γ = Y / 2 - K / 2 + γ * (X / 2 - Y ^ 2 / 4 -
    K ^ 2 / 4) + γ ^ 2 * (-K ^ 3 / 8 - K * X / 4 + K * Y ^ 2 / 8 + X * Y / 2 - Y ^ 3 / 4) +
    γ ^ 3 * (-K ^ 4 / 48 - K ^ 2 * X / 12 + K ^ 2 * Y ^ 2 / 24 - X ^ 2 / 12 + X * Y ^ 2 / 4 -
    5 / 48 * Y ^ 4) := by rfl
/-- Paper's Eq. (1404) expression $\mathcal{L}_2^{\mathrm{paper}}$ ($-13/128\,Y^4\gamma^3$). -/
def picardL2Paper : ℝ := Y / 2 - K / 2 + γ * (X / 2 - Y ^ 2 / 4 - K ^ 2 / 4) + γ ^ 2 *
  (-K ^ 3 / 8 - K * X / 4 + K * Y ^ 2 / 8 + X * Y / 2 - Y ^ 3 / 4) + γ ^ 3 * (-K ^ 4 / 48 -
  K ^ 2 * X / 12 + K ^ 2 * Y ^ 2 / 24 - X ^ 2 / 12 + X * Y ^ 2 / 4 - 13 / 128 * Y ^ 4)
theorem picardL2Paper_def : picardL2Paper X Y K γ = Y / 2 - K / 2 + γ * (X / 2 - Y ^ 2 / 4 -
    K ^ 2 / 4) + γ ^ 2 * (-K ^ 3 / 8 - K * X / 4 + K * Y ^ 2 / 8 + X * Y / 2 - Y ^ 3 / 4) +
    γ ^ 3 * (-K ^ 4 / 48 - K ^ 2 * X / 12 + K ^ 2 * Y ^ 2 / 24 - X ^ 2 / 12 + X * Y ^ 2 / 4 -
    13 / 128 * Y ^ 4) := by rfl
/-- Exact $\gamma^3$ Taylor expansion of Eq. (1369) around $\gamma = 0$ ($-3/16\,Y^4\gamma^3$). -/
def taylorL3Exact : ℝ := Y / 2 - K / 2 + γ * (X / 2 - Y ^ 2 / 4 - K ^ 2 / 4) + γ ^ 2 *
  (-K ^ 3 / 8 - K * X / 4 + K * Y ^ 2 / 8 + X * Y / 2 - Y ^ 3 / 4) + γ ^ 3 * (-K ^ 4 / 16 -
  K * X * Y / 2 + K * Y ^ 3 / 4 + X ^ 2 / 4 + X * Y ^ 2 / 4 - 3 / 16 * Y ^ 4)
theorem taylorL3Exact_def : taylorL3Exact X Y K γ = Y / 2 - K / 2 + γ * (X / 2 - Y ^ 2 / 4 -
    K ^ 2 / 4) + γ ^ 2 * (-K ^ 3 / 8 - K * X / 4 + K * Y ^ 2 / 8 + X * Y / 2 - Y ^ 3 / 4) +
    γ ^ 3 * (-K ^ 4 / 16 - K * X * Y / 2 + K * Y ^ 3 / 4 + X ^ 2 / 4 + X * Y ^ 2 / 4 -
    3 / 16 * Y ^ 4) := by rfl
theorem hasDerivAt_picardL2Exact : HasDerivAt (fun g ↦ picardL2Exact X Y K g) (picardTTbar1 X Y K
    γ) γ := (((hasDerivAt_const γ (Y / 2 - K / 2)).fun_add ((hasDerivAt_id' γ).mul_const (X / 2 -
    Y ^ 2 / 4 - K ^ 2 / 4))).fun_add ((hasDerivAt_pow 2 γ).mul_const (-K ^ 3 / 8 - K * X / 4 + K *
    Y ^ 2 / 8 + X * Y / 2 - Y ^ 3 / 4))).fun_add ((hasDerivAt_pow 3 γ).mul_const (-K ^ 4 / 48 -
    K ^ 2 * X / 12 + K ^ 2 * Y ^ 2 / 24 - X ^ 2 / 12 + X * Y ^ 2 / 4 - 5 / 48 * Y ^ 4))
  |>.congr_deriv (by rw [picardTTbar1_def]; norm_num; ring)
theorem picardL2Exact_eq_integral : picardL2Exact X Y K γ = Y / 2 - K / 2 +
    ∫ t in (0 : ℝ)..γ, picardTTbar1 X Y K t := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_picardL2Exact
    X Y K t) (Continuous.intervalIntegrable (by unfold picardTTbar1; fun_prop) 0 γ)
  have h0 : picardL2Exact X Y K 0 = Y / 2 - K / 2 := by simp [picardL2Exact_def]
  linarith
theorem erratum_eq_1404_picardL2_diff : picardL2Exact X Y K γ - picardL2Paper X Y K γ = (-5 / 48 -
    (-13 / 128)) * Y ^ 4 * γ ^ 3 ∧ picardL2Exact 0 1 0 1 ≠ picardL2Paper 0 1 0 1 :=
  ⟨by rw [picardL2Exact_def, picardL2Paper_def]; ring,
   by simp [picardL2Exact_def, picardL2Paper_def]; norm_num⟩
end
theorem erratum_eq_1404_taylorL3_diff (X Y γ : ℝ) : taylorL3Exact X Y 0 γ - picardL2Paper X Y 0 γ =
    (1 / 3 : ℝ) * X ^ 2 * γ ^ 3 + (-3 / 16 - (-13 / 128)) * Y ^ 4 * γ ^ 3 ∧
      (-3 / 16 : ℝ) ≠ -13 / 128 := ⟨by rw [taylorL3Exact_def, picardL2Paper_def]; ring, by norm_num⟩
theorem ttbarDeformedConstrainedLagrangian_taylorL3_remainder (X Y K : ℝ) : Tendsto (fun g ↦
    (ttbarDeformedConstrainedLagrangian X Y K g - taylorL3Exact X Y K g) / g ^ 3)
      (𝓝[≠] 0) (𝓝 0) := by
  let D := ttbarConstrainedDiscriminant X Y K
  let S : ℝ → ℝ := fun g ↦ 1 - K * g - 2 * g * (1 - K * g / 2) * taylorL3Exact X Y K g
  have hcD : ContinuousAt D 0 := by unfold D ttbarConstrainedDiscriminant; fun_prop
  have hcS : ContinuousAt S 0 := by dsimp [S]; unfold taylorL3Exact; fun_prop
  have hD0 : D 0 = 1 := by simp [D, ttbarConstrainedDiscriminant_def]
  have hS0 : S 0 = 1 := by simp [S, taylorL3Exact_def]
  let c1 := X / 2 - Y ^ 2 / 4 - K ^ 2 / 4; let b1 := 2 * c1 - K * (Y / 2 - K / 2)
  let c2 := -K ^ 3 / 8 - K * X / 4 + K * Y ^ 2 / 8 + X * Y / 2 - Y ^ 3 / 4
  let b2 := 2 * c2 - K * c1; let c3 := -K ^ 4 / 16 - K * X * Y / 2 + K * Y ^ 3 / 4 + X ^ 2 / 4 +
    X * Y ^ 2 / 4 - 3 / 16 * Y ^ 4; let b3 := 2 * c3 - K * c2; let b4 := -K * c3
  let R : ℝ → ℝ := fun g ↦ (2 * b1 * b2 + 2 * Y * b3 - 2 * b4) + (b2 ^ 2 + 2 * b1 * b3 + 2 * Y *
    b4) * g + (2 * b2 * b3 + 2 * b1 * b4) * g ^ 2 + (b3 ^ 2 + 2 * b2 * b4) * g ^ 3 + (2 * b3 *
    b4) * g ^ 4 + b4 ^ 2 * g ^ 5
  have hev : (fun g ↦ (ttbarDeformedConstrainedLagrangian X Y K g - taylorL3Exact X Y K g) / g ^ 3)
      =ᶠ[𝓝[≠] 0] fun g ↦ g * R g / (2 * (1 - K * g / 2) * (S g + Real.sqrt (D g))) := by
    filter_upwards [hcD.continuousWithinAt.eventually (Ioi_mem_nhds (hD0 ▸ zero_lt_one)),
      hcS.continuousWithinAt.eventually (Ioi_mem_nhds (hS0 ▸ zero_lt_one)),
      (by fun_prop : ContinuousAt (fun g : ℝ ↦ 1 - K * g / 2) 0).continuousWithinAt.eventually_ne
        (by norm_num : (1 - K * 0 / 2 : ℝ) ≠ 0), self_mem_nhdsWithin] with g hD hS hA (hg0 : g ≠ 0)
    have h2A : 2 - K * g ≠ 0 := fun h ↦ hA (by linarith)
    rw [ttbarDeformedConstrainedLagrangian_def]; set s := Real.sqrt (D g)
    have hp : 0 < S g + s := by positivity
    have hS_sq : S g ^ 2 - s ^ 2 = g ^ 5 * R g := by
      rw [Real.sq_sqrt hD.le]; dsimp [D, S, R, b1, b2, b3, b4, c1, c2, c3]
      rw [ttbarConstrainedDiscriminant_def, taylorL3Exact_def]; ring
    rw [show ((1 - K * g - s) / (2 * g * (1 - K * g / 2)) - taylorL3Exact X Y K g) / g ^ 3 =
        (S g - s) / (2 * g ^ 4 * (1 - K * g / 2)) by dsimp [S]; field_simp [hg0, hA, h2A]; ring,
      show (S g - s) / (2 * g ^ 4 * (1 - K * g / 2)) = (S g ^ 2 - s ^ 2) /
        (2 * g ^ 4 * (1 - K * g / 2) * (S g + s)) by field_simp [hp.ne']; ring, hS_sq]
    field_simp [hg0, hA, h2A, hp.ne']
  rw [tendsto_congr' hev]; have hcontR : ContinuousAt R 0 := by dsimp [R]; fun_prop
  exact (Tendsto.div (continuousWithinAt_id.tendsto.mul hcontR.continuousWithinAt.tendsto)
    ((tendsto_const_nhds.mul (tendsto_const_nhds.sub ((tendsto_const_nhds.mul
    continuousWithinAt_id.tendsto).div_const 2))).mul (hcS.continuousWithinAt.tendsto.add
    hcD.continuousWithinAt.tendsto.sqrt)) (by rw [hS0, hD0]; norm_num)).trans_eq
    (by rw [hS0, hD0]; norm_num)
/-- Linear-in-$K$ factorization (Eq. (1411)). -/
theorem picardL2Exact_linearK_factor (X Y lam normSq γ : ℝ) : let K := 2 * lam * (normSq - 1)
    picardL2Exact X Y K γ - picardL2Exact X Y 0 γ = lam * (normSq - 1) * (-1 - γ ^ 2 * X / 2 +
      γ ^ 2 * Y ^ 2 / 4) + γ * (-K ^ 2 / 4) + γ ^ 2 * (-K ^ 3 / 8) +
      γ ^ 3 * (-K ^ 4 / 48 - K ^ 2 * X / 12 + K ^ 2 * Y ^ 2 / 24) := by
  intro K; rw [picardL2Exact_def, picardL2Exact_def]; ring
theorem constraintSecondFactor_eq_zero_iff (X Y γ : ℝ) : -1 - γ ^ 2 * X / 2 +
    γ ^ 2 * Y ^ 2 / 4 = 0 ↔ γ ^ 2 * (Y ^ 2 / 4 - X / 2) = 1 := by constructor <;> intro <;> linarith
theorem constraintSecondFactor_le_neg_one (φ : Spacetime2D → Multiplet N) (x : Spacetime2D)
    (γ : ℝ) : -1 - γ ^ 2 * cpnScalarX φ x / 2 + γ ^ 2 * cpnScalarY φ x ^ 2 / 4 ≤ -1 := by
  have hseed : 0 ≤ cpnScalarX φ x / 2 - cpnScalarY φ x ^ 2 / 4 := by rw [← cpnLorentzTTbar_seed,
    cpnLorentzTTbar_eq_neg_cpnTTbarOp, cpnTTbarOp_seed_eq_neg_sq, neg_neg]; positivity
  linarith [mul_nonneg (sq_nonneg γ) hseed]
theorem ttbar_blowup_of_second_factor_eq_zero {X Y γ : ℝ} (hγ : γ ≠ 0)
    (hfac : γ ^ 2 * (Y ^ 2 / 4 - X / 2) = 1) : X / 2 - Y ^ 2 / 4 = -(1 / γ ^ 2) ∧
      Y ^ 2 / 4 - X / 2 = 1 / γ ^ 2 :=
  have h1 : Y ^ 2 / 4 - X / 2 = 1 / γ ^ 2 := by field_simp [pow_ne_zero 2 hγ]; linarith
  ⟨by linarith, h1⟩
theorem tendsto_neg_inv_sq_zero : Tendsto (fun g : ℝ ↦ -(1 / g ^ 2)) (𝓝[≠] 0) atBot :=
  (Filter.tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_pow 2).continuousWithinAt.tendsto.trans_eq (by norm_num),
     eventually_of_mem self_mem_nhdsWithin fun _ hg ↦ sq_pos_of_ne_zero hg⟩))).congr
    fun _ ↦ by simp
end PicardAndConstraint

/-! ### 3. Cauchy–Schwarz positivity, chiral invariants, deformed EOM & Appendix A -/
section ChiralDeformed
section
variable (φ : Spacetime2D → Multiplet N) (x : Spacetime2D)
theorem cpnScalarY_eq_covDerivPM : cpnScalarY φ x =
    4 * (‖covDerivPlus φ x‖ ^ 2 + ‖covDerivMinus φ x‖ ^ 2) := by
  rw [cpnScalarY_eq_two_lagrangian, cpnLagrangian_eq_covDerivPlus_add_covDerivMinus]; ring
private lemma cpnXTensor_diff_eq_covDerivPM : cpnXTensor φ x 0 0 - cpnXTensor φ x 1 1 = 8 * (inner
    ℂ (covDerivPlus φ x) (covDerivMinus φ x)).re ∧ cpnXTensor φ x 0 1 = 4 * (inner ℂ
    (covDerivPlus φ x) (covDerivMinus φ x)).im := by
  have hmm := congrArg ((4 : ℂ) * ·) (cpnStressTensorMM_eq_inner φ x)
  rw [cpnStressTensorMM_def] at hmm
  simp only [cpnStressTensor_eq_cpnXTensor, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide] at hmm
  have hre := congrArg Complex.re hmm; have him := congrArg Complex.im hmm
  simp at hre him; exact ⟨by linarith, by linarith⟩
/-- Exact complex-coordinate identity Eq. (1434) for $Y^2 - X$. -/
theorem cpnScalarY_sq_sub_cpnScalarX_eq : cpnScalarY φ x ^ 2 - cpnScalarX φ x =
    8 * (‖covDerivPlus φ x‖ ^ 2 + ‖covDerivMinus φ x‖ ^ 2) ^ 2 -
      32 * ‖inner ℂ (covDerivPlus φ x) (covDerivMinus φ x)‖ ^ 2 := by
  let z := inner ℂ (covDerivPlus φ x) (covDerivMinus φ x)
  have ⟨hd, h01⟩ := cpnXTensor_diff_eq_covDerivPM φ x
  have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [cpnScalarX_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, cpnXTensor_symm φ x 1 0,
    show cpnScalarY φ x ^ 2 - (cpnXTensor φ x 0 0 ^ 2 + cpnXTensor φ x 0 1 ^ 2 + (cpnXTensor φ x 0 1
      ^ 2 + cpnXTensor φ x 1 1 ^ 2)) = (cpnScalarY φ x ^ 2 - (cpnXTensor φ x 0 0 - cpnXTensor φ x
      1 1) ^ 2) / 2 - 2 * cpnXTensor φ x 0 1 ^ 2 by rw [cpnScalarY_def]; ring,
    cpnScalarY_eq_covDerivPM, hd, h01, hnsq]; ring
/-- Cauchy–Schwarz positivity Eq. (1434). -/
theorem cpnScalarY_sq_sub_cpnScalarX_ge : 8 * (‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2) ^ 2
    ≤ cpnScalarY φ x ^ 2 - cpnScalarX φ x ∧ 0 ≤ cpnScalarY φ x ^ 2 - cpnScalarX φ x := by
  have hcs : ‖inner ℂ (covDerivPlus φ x) (covDerivMinus φ x)‖ ^ 2 ≤
      ‖covDerivPlus φ x‖ ^ 2 * ‖covDerivMinus φ x‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) _ _) 2).trans_eq (by ring)
  have hge : 8 * (‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2) ^ 2 ≤
      cpnScalarY φ x ^ 2 - cpnScalarX φ x := by rw [cpnScalarY_sq_sub_cpnScalarX_eq]; linarith
  exact ⟨hge, le_trans (by positivity) hge⟩
/-- Exact discriminant identity and $T_{++}T_{--}$ bound (Eq. (1438)). -/
theorem ttbarDiscriminant_eq_sq_sub (γ : ℝ) :
    ttbarDiscriminant (cpnScalarX φ x) (cpnScalarY φ x) γ = (1 - γ * cpnScalarY φ x) ^ 2 -
        64 * γ ^ 2 * ‖inner ℂ (covDerivPlus φ x) (covDerivMinus φ x)‖ ^ 2 ∧
    16 * (cpnStressTensorPP φ x * cpnStressTensorMM φ x).re =
      64 * ‖inner ℂ (covDerivPlus φ x) (covDerivMinus φ x)‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [ttbarDiscriminant_def, cpnScalarY_sq_sub_cpnScalarX_eq, cpnScalarY_eq_covDerivPM]
    ring
  let z := inner ℂ (covDerivPlus φ x) (covDerivMinus φ x)
  rw [cpnStressTensorPP_eq_inner, cpnStressTensorMM_eq_inner, ← inner_conj_symm (covDerivMinus φ x),
    show (2 * starRingEnd ℂ z) * (2 * z) = 4 * (starRingEnd ℂ z * z) by ring,
    Complex.conj_mul', ← Complex.ofReal_pow,
    show (4 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) = (((4 : ℝ) * ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]; ring
theorem ttbarDiscriminant_ge_neg_stress (γ : ℝ) : -16 * γ ^ 2 * (cpnStressTensorPP φ x *
    cpnStressTensorMM φ x).re ≤ ttbarDiscriminant (cpnScalarX φ x) (cpnScalarY φ x) γ := by
  have ⟨h1, h2⟩ := ttbarDiscriminant_eq_sq_sub φ x γ
  nlinarith [sq_nonneg (1 - γ * cpnScalarY φ x), h1, h2]
/-- Deformed energy-momentum tensor $T^\mu{}_\nu$ (Eq. (1456)). -/
def ttbarDeformedStressTensor (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let D := ttbarDiscriminant (cpnScalarX φ x) (cpnScalarY φ x) γ
  Matrix.of fun μ ν ↦ (2 * γ * (cpnXMatrix φ x * cpnXMatrix φ x) μ ν +
    (1 - 2 * γ * cpnScalarY φ x) * cpnXTensor φ x μ ν) / Real.sqrt D -
    (if μ = ν then 1 else 0) * ((1 - Real.sqrt D) / (2 * γ))
theorem ttbarDeformedStressTensor_def (γ : ℝ) : ttbarDeformedStressTensor φ x γ =
    let D := ttbarDiscriminant (cpnScalarX φ x) (cpnScalarY φ x) γ
    Matrix.of fun μ ν ↦ (2 * γ * (cpnXMatrix φ x * cpnXMatrix φ x) μ ν +
      (1 - 2 * γ * cpnScalarY φ x) * cpnXTensor φ x μ ν) / Real.sqrt D -
      (if μ = ν then 1 else 0) * ((1 - Real.sqrt D) / (2 * γ)) := by rfl
end
/-- Flux vector inside $\partial_\mu(\dots)$ in Eq. (1452). -/
def ttbarEOMFlux (φ : Spacetime2D → Multiplet N) (γ : ℝ) (μ : Fin 2) (y : Spacetime2D) :
    Multiplet N := (Real.sqrt (ttbarDiscriminant (cpnScalarX φ y) (cpnScalarY φ y) γ))⁻¹ •
  (((2 * γ : ℝ) : ℂ) • (∑ ν : Fin 2, (cpnXTensor φ y μ ν : ℂ) • covDeriv ν φ y) +
    ((1 - 2 * γ * cpnScalarY φ y : ℝ) : ℂ) • covDeriv μ φ y)
theorem ttbarEOMFlux_def (φ : Spacetime2D → Multiplet N) (γ : ℝ) (μ : Fin 2) (y : Spacetime2D) :
    ttbarEOMFlux φ γ μ y = (Real.sqrt (ttbarDiscriminant (cpnScalarX φ y) (cpnScalarY φ y) γ))⁻¹ •
      (((2 * γ : ℝ) : ℂ) • (∑ ν : Fin 2, (cpnXTensor φ y μ ν : ℂ) • covDeriv ν φ y) +
        ((1 - 2 * γ * cpnScalarY φ y : ℝ) : ℂ) • covDeriv μ φ y) := by rfl
section
variable (φ : Spacetime2D → Multiplet N) (x : Spacetime2D)
/-- Left-hand side vector of the $T\bar{T}$-deformed EOM (Eq. (1452)). -/
def ttbarDeformedEOMExpr (γ : ℝ) : Multiplet N :=
  let s := Real.sqrt (ttbarDiscriminant (cpnScalarX φ x) (cpnScalarY φ x) γ)
  (∑ μ, coordDeriv μ (ttbarEOMFlux φ γ μ) x) - ∑ μ, s⁻¹ • (((2 * γ : ℝ) : ℂ) • (∑ ν,
    (cpnXTensor φ x μ ν : ℂ) • (inner ℂ (φ x) (coordDeriv ν φ x) • covDeriv μ φ x)) + ((1 - 2 *
    γ * cpnScalarY φ x : ℝ) : ℂ) • (inner ℂ (φ x) (coordDeriv μ φ x) • covDeriv μ φ x)) - s⁻¹ •
    ((((2 * γ : ℝ) : ℂ) * (∑ μ, ∑ ν, (cpnXTensor φ x μ ν : ℂ) * inner ℂ (φ x) (coordDeriv μ
    (covDeriv ν φ) x)) + ((1 - 2 * γ * cpnScalarY φ x : ℝ) : ℂ) * (∑ μ, inner ℂ (φ x) (coordDeriv μ
    (covDeriv μ φ) x))) • φ x)
theorem ttbarDeformedEOMExpr_def (γ : ℝ) : ttbarDeformedEOMExpr φ x γ =
    let s := Real.sqrt (ttbarDiscriminant (cpnScalarX φ x) (cpnScalarY φ x) γ)
    (∑ μ, coordDeriv μ (ttbarEOMFlux φ γ μ) x) - ∑ μ, s⁻¹ • (((2 * γ : ℝ) : ℂ) • (∑ ν,
      (cpnXTensor φ x μ ν : ℂ) • (inner ℂ (φ x) (coordDeriv ν φ x) • covDeriv μ φ x)) + ((1 - 2 *
      γ * cpnScalarY φ x : ℝ) : ℂ) • (inner ℂ (φ x) (coordDeriv μ φ x) • covDeriv μ φ x)) - s⁻¹ •
      ((((2 * γ : ℝ) : ℂ) * (∑ μ, ∑ ν, (cpnXTensor φ x μ ν : ℂ) * inner ℂ (φ x) (coordDeriv μ
      (covDeriv ν φ) x)) + ((1 - 2 * γ * cpnScalarY φ x : ℝ) : ℂ) * (∑ μ, inner ℂ (φ x)
      (coordDeriv μ (covDeriv μ φ) x))) • φ x) := by rfl
/-- $T\bar{T}$-deformed $\mathbb{CP}^{N-1}$ equation of motion (Eq. (1452)). -/
def ttbarDeformedEOM (γ : ℝ) : Prop := ttbarDeformedEOMExpr φ x γ = 0
theorem ttbarDeformedEOM_def (γ : ℝ) : ttbarDeformedEOM φ x γ ↔ ttbarDeformedEOMExpr φ x γ = 0 :=
  Iff.rfl
end
private lemma coordDeriv_eq_of_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Spacetime2D → F} {x : Spacetime2D} (h : f =ᶠ[𝓝 x] g) (μ : Fin 2) :
    coordDeriv μ f x = coordDeriv μ g x := by rw [coordDeriv_def, h.fderiv_eq, coordDeriv_def]
private lemma coordDeriv_const_mul' (a : ℝ) {f : Spacetime2D → ℝ} {x : Spacetime2D}
    (hf : DifferentiableAt ℝ f x) (μ : Fin 2) :
    coordDeriv μ (fun y ↦ a * f y) x = a * coordDeriv μ f x := coordDeriv_const_smul a hf μ
section
variable {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
theorem covDeriv_zero_one_of_chiral : (covDerivPlus φ x = 0 → covDeriv 0 φ x = covDerivMinus φ x ∧
      covDeriv 1 φ x = -Complex.I • covDerivMinus φ x) ∧
    (covDerivMinus φ x = 0 → covDeriv 0 φ x = covDerivPlus φ x ∧
      covDeriv 1 φ x = Complex.I • covDerivPlus φ x) := by
  have hadd : covDerivPlus φ x + covDerivMinus φ x = covDeriv 0 φ x := by
    rw [covDerivPlus_def, covDerivMinus_def]; ext i; simp; ring
  have hsub : Complex.I • (covDerivPlus φ x - covDerivMinus φ x) = covDeriv 1 φ x := by
    rw [covDerivPlus_def, covDerivMinus_def]; ext i; simp; ring_nf; rw [Complex.I_sq]; ring
  exact ⟨fun hp ↦ by rw [← hadd, ← hsub, hp, zero_add, zero_sub, smul_neg, neg_smul]; exact ⟨rfl,
      rfl⟩, fun hm ↦ by rw [← hadd, ← hsub, hm, add_zero, sub_zero]; exact ⟨rfl, rfl⟩⟩
/-- Instanton invariants Eqs. (2605)–(2608) and Eq. (1478). -/
theorem chiral_invariants (hch : covDerivPlus φ x = 0 ∨ covDerivMinus φ x = 0) (γ : ℝ) :
    cpnXTensor φ x 0 1 = 0 ∧ cpnXTensor φ x 1 0 = 0 ∧
      cpnXTensor φ x 0 0 = cpnScalarY φ x / 2 ∧ cpnXTensor φ x 1 1 = cpnScalarY φ x / 2 ∧
      cpnScalarX φ x = cpnScalarY φ x ^ 2 / 2 ∧ cpnScalarY φ x ^ 2 - cpnScalarX φ x = cpnScalarX φ x
      ∧ ttbarDiscriminant (cpnScalarX φ x) (cpnScalarY φ x) γ = (1 - γ * cpnScalarY φ x) ^ 2 := by
  have hin : inner ℂ (covDerivPlus φ x) (covDerivMinus φ x) = 0 := by
    rcases hch with h | h <;> simp [h]
  have ⟨hd, h01⟩ := cpnXTensor_diff_eq_covDerivPM φ x
  simp only [hin, Complex.zero_re, Complex.zero_im, mul_zero] at hd h01
  have h10 : cpnXTensor φ x 1 0 = 0 := by rw [cpnXTensor_symm, h01]
  have h00 : cpnXTensor φ x 0 0 = cpnScalarY φ x / 2 := by rw [cpnScalarY_def]; linarith
  have h11 : cpnXTensor φ x 1 1 = cpnScalarY φ x / 2 := by rw [cpnScalarY_def]; linarith
  have hX : cpnScalarX φ x = cpnScalarY φ x ^ 2 / 2 := by
    rw [cpnScalarX_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h00, h01, h10, h11]
    ring
  exact ⟨h01, h10, h00, h11, hX, by linarith, by rw [ttbarDiscriminant_def, hX]; ring⟩
theorem ttbarDeformedLagrangian_chiral_eq (hch : covDerivPlus φ x = 0 ∨ covDerivMinus φ x = 0)
    {γ : ℝ} (hγ : γ ≠ 0) (hγY : γ * cpnScalarY φ x ≤ 1) :
    ttbarDeformedLagrangian (cpnScalarX φ x) (cpnScalarY φ x) γ = cpnLagrangian φ x := by
  rw [ttbarDeformedLagrangian_def, (chiral_invariants hch γ).2.2.2.2.2.2,
    Real.sqrt_sq (by linarith), cpnScalarY_eq_two_lagrangian]; field_simp [hγ]; ring
theorem ttbarDeformedStressTensor_eq_zero_of_chiral
    (hch : covDerivPlus φ x = 0 ∨ covDerivMinus φ x = 0) {γ : ℝ} (hγ : γ ≠ 0)
    (hγY : γ * cpnScalarY φ x < 1) : ttbarDeformedStressTensor φ x γ = 0 := by
  have ⟨h01, h10, h00, h11, _, _, hD⟩ := chiral_invariants hch γ
  have h1γY : 0 < 1 - γ * cpnScalarY φ x := by linarith
  ext μ ν; rw [ttbarDeformedStressTensor_def]; dsimp only [Matrix.of_apply, Matrix.zero_apply]
  rw [hD, Real.sqrt_sq h1γY.le]; simp only [Matrix.mul_apply, Fin.sum_univ_two, cpnXMatrix_apply]
  rcases fin2_cases μ with rfl | rfl <;> rcases fin2_cases ν with rfl | rfl <;>
    simp only [h00, h01, h10, h11, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, zero_div,
      sub_self, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, one_mul] <;>
    (field_simp [hγ, h1γY.ne']; ring)
private lemma differentiableAt_covDeriv (hφ : ContDiffAt ℝ 2 φ x) (μ : Fin 2) :
    DifferentiableAt ℝ (covDeriv μ φ) x := by
  have hφx := hφ.differentiableAt (by simp); rw [show covDeriv μ φ = fun y ↦ coordDeriv μ φ y -
    inner ℂ (φ y) (coordDeriv μ φ y) • φ y from funext (covDeriv_def μ φ)]
  exact (differentiableAt_coordDeriv hφ μ).sub
    ((differentiableAt_multiplet_inner hφx (differentiableAt_coordDeriv hφ μ)).smul hφx)
private lemma differentiableAt_cpnXTensor (hφ : ContDiffAt ℝ 2 φ x) (μ ν : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ cpnXTensor φ y μ ν) x :=
  (Complex.reCLM.differentiableAt.comp x (differentiableAt_multiplet_inner
    (differentiableAt_covDeriv hφ μ) (differentiableAt_covDeriv hφ ν))).const_mul 2
private lemma differentiableAt_cpnScalarY (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (cpnScalarY φ) x :=
  (differentiableAt_cpnXTensor hφ 0 0).add (differentiableAt_cpnXTensor hφ 1 1)
private lemma cpnEOM_of_chiral (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1)
    (hch : (∀ᶠ y in 𝓝 x, covDerivPlus φ y = 0) ∨ (∀ᶠ y in 𝓝 x, covDerivMinus φ y = 0)) :
    cpnEOM φ x :=
  hch.elim (fun hp ↦ cpnEOM_of_isInstantonAt (Or.inr rfl) hφ hunit (hp.mono fun y hy ↦
    (isInstantonAt_neg_one_iff_covDerivPlus_eq_zero φ y).mpr hy)) (fun hm ↦
    cpnEOM_of_isInstantonAt (Or.inl rfl) hφ hunit (hm.mono fun y hy ↦
    (isInstantonAt_one_iff_covDerivMinus_eq_zero φ y).mpr hy))
private lemma inner_coordDeriv_covDeriv (hunit : ‖φ x‖ ^ 2 = 1) (μ : Fin 2) :
    inner ℂ (φ x) (coordDeriv μ (covDeriv μ φ) x) =
      inner ℂ (φ x) (covDerivAlong φ μ (covDeriv μ φ) x) := by
  rw [covDerivAlong_def, inner_sub_right, inner_smul_right, inner_multiplet_covDeriv hunit μ]; simp
private lemma cpnEOM_iff_coordDeriv_sub (hφ : ContDiffAt ℝ 2 φ x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) : (∑ μ : Fin 2, coordDeriv μ (covDeriv μ φ) x -
      ∑ μ : Fin 2, inner ℂ (φ x) (coordDeriv μ φ x) • covDeriv μ φ x -
      (∑ μ : Fin 2, inner ℂ (φ x) (coordDeriv μ (covDeriv μ φ) x)) • φ x = 0) ↔ cpnEOM φ x := by
  have hcov : ∀ μ, coordDeriv μ (covDeriv μ φ) x - inner ℂ (φ x) (coordDeriv μ φ x) • covDeriv μ
      φ x = covDerivAlong φ μ (covDeriv μ φ) x := fun μ ↦ (covDerivAlong_def _ _ _ _).symm
  rw [← Finset.sum_sub_distrib, cpnEOM_def]; simp_rw [hcov, inner_coordDeriv_covDeriv
    hunit.self_of_nhds, ← inner_sum, inner_multiplet_covDerivSq hφ hunit, neg_smul, sub_neg_eq_add]
theorem ttbarDeformedEOM_zero_iff_cpnEOM (hφ : ContDiffAt ℝ 2 φ x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) : ttbarDeformedEOM φ x 0 ↔ cpnEOM φ x := by
  have heq : ∀ μ, ttbarEOMFlux φ 0 μ = covDeriv μ φ := fun μ ↦ funext fun y ↦ by
    simp [ttbarEOMFlux_def, ttbarDiscriminant_def]
  rw [ttbarDeformedEOM_def, ttbarDeformedEOMExpr_def]
  simp only [heq, ttbarDiscriminant_def, mul_zero, zero_mul, sub_zero, zero_pow two_ne_zero,
    add_zero, Real.sqrt_one, inv_one, one_smul, Complex.ofReal_zero, zero_smul, zero_add,
    Complex.ofReal_one, one_mul]; exact cpnEOM_iff_coordDeriv_sub hφ hunit
end
private lemma chiral_X_smul_sum {φ : Spacetime2D → Multiplet N} {y : Spacetime2D}
    (hy : covDerivPlus φ y = 0 ∨ covDerivMinus φ y = 0) (μ : Fin 2) (f : Fin 2 → Multiplet N) :
    ∑ ν, (cpnXTensor φ y μ ν : ℂ) • f ν = ((cpnScalarY φ y / 2 : ℝ) : ℂ) • f μ := by
  have ⟨h01, h10, h00, h11, _, _, _⟩ := chiral_invariants hy 0
  rcases fin2_cases μ with rfl | rfl <;> simp only [Fin.sum_univ_two, h00, h01, h10, h11,
    Complex.ofReal_zero, zero_smul, add_zero, zero_add]
private lemma chiral_smul_cancel {γ Y : ℝ} (hpos : 1 - γ * Y ≠ 0) (w : Multiplet N) :
    (1 - γ * Y)⁻¹ • (((2 * γ : ℝ) : ℂ) • (((Y / 2 : ℝ) : ℂ) • w) +
      ((1 - 2 * γ * Y : ℝ) : ℂ) • w) = w := by
  have h1 : (((1 - γ * Y)⁻¹ : ℝ) : ℂ) * ((2 * γ : ℝ) : ℂ) * ((Y / 2 : ℝ) : ℂ) +
      (((1 - γ * Y)⁻¹ : ℝ) : ℂ) * ((1 - 2 * γ * Y : ℝ) : ℂ) = 1 := by
    exact_mod_cast (by field_simp [hpos]; ring :
      (1 - γ * Y)⁻¹ * (2 * γ) * (Y / 2) + (1 - γ * Y)⁻¹ * (1 - 2 * γ * Y) = 1)
  rw [← algebraMap_smul ℂ (1 - γ * Y)⁻¹, show algebraMap ℝ ℂ (1 - γ * Y)⁻¹ =
    (((1 - γ * Y)⁻¹ : ℝ) : ℂ) from rfl, smul_add, smul_smul, smul_smul, smul_smul, ← add_smul,
    h1, one_smul]
private lemma chiral_smul_cancel_mul {γ Y : ℝ} (hpos : 1 - γ * Y ≠ 0) (S : ℂ) (w : Multiplet N) :
    (1 - γ * Y)⁻¹ • ((((2 * γ : ℝ) : ℂ) * (((Y / 2 : ℝ) : ℂ) * S) +
      ((1 - 2 * γ * Y : ℝ) : ℂ) * S) • w) = S • w := by
  simpa only [add_smul, mul_smul] using chiral_smul_cancel hpos (S • w)
theorem ttbarDeformedEOM_of_chiral {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1)
    (hch : (∀ᶠ y in 𝓝 x, covDerivPlus φ y = 0) ∨ (∀ᶠ y in 𝓝 x, covDerivMinus φ y = 0))
    {γ : ℝ} (hγY : γ * cpnScalarY φ x < 1) : ttbarDeformedEOM φ x γ := by
  have heom := cpnEOM_of_chiral hφ hunit hch; have h1γY : 0 < 1 - γ * cpnScalarY φ x := by linarith
  have hch_ev : ∀ᶠ y in 𝓝 x, covDerivPlus φ y = 0 ∨ covDerivMinus φ y = 0 :=
    hch.elim (fun hp ↦ hp.mono fun _ ↦ Or.inl) (fun hm ↦ hm.mono fun _ ↦ Or.inr)
  have hpos_ev : ∀ᶠ y in 𝓝 x, 0 < 1 - γ * cpnScalarY φ y := (continuousAt_const.sub
    (continuousAt_const.mul (differentiableAt_cpnScalarY hφ).continuousAt)).eventually
    (Ioi_mem_nhds h1γY)
  have hflux_ev : ∀ μ, ttbarEOMFlux φ γ μ =ᶠ[𝓝 x] covDeriv μ φ := fun μ ↦ by
    filter_upwards [hch_ev, hpos_ev] with y hy hpy
    rw [ttbarEOMFlux_def, (chiral_invariants hy γ).2.2.2.2.2.2, Real.sqrt_sq hpy.le,
      chiral_X_smul_sum hy μ, chiral_smul_cancel hpy.ne']
  have hy0 := hch_ev.self_of_nhds; have ⟨h01, h10, h00, h11, _, _, hD⟩ := chiral_invariants hy0 γ
  have hsq : Real.sqrt (ttbarDiscriminant (cpnScalarX φ x) (cpnScalarY φ x) γ) =
      1 - γ * cpnScalarY φ x := by rw [hD, Real.sqrt_sq h1γY.le]
  have hsumX : ∑ μ, ∑ ν, (cpnXTensor φ x μ ν : ℂ) * inner ℂ (φ x) (coordDeriv μ (covDeriv ν φ) x) =
      ((cpnScalarY φ x / 2 : ℝ) : ℂ) * ∑ μ, inner ℂ (φ x) (coordDeriv μ (covDeriv μ φ) x) := by
    simp only [Fin.sum_univ_two, h00, h01, h10, h11, Complex.ofReal_zero, zero_mul, add_zero,
      zero_add]; ring
  rw [ttbarDeformedEOM_def, ttbarDeformedEOMExpr_def]; dsimp only
  simp_rw [fun μ ↦ coordDeriv_eq_of_eventuallyEq (hflux_ev μ) μ, hsq, chiral_X_smul_sum hy0,
    chiral_smul_cancel h1γY.ne', hsumX, chiral_smul_cancel_mul h1γY.ne']
  exact (cpnEOM_iff_coordDeriv_sub hφ hunit).mpr heom

/-! ### 4. Appendix A order-by-order expansion ($\gamma^0$–$\gamma^3$) & BPST witness -/
section
variable (φ : Spacetime2D → Multiplet N) (x : Spacetime2D)
/-- $\gamma^0$ order of $(1 - 2\gamma Y + 2\gamma^2(Y^2-X))^{3/2}$ times deformed EOM. -/
def ttbarEOMOrder0 : Multiplet N := ∑ μ, covDerivAlong φ μ (covDeriv μ φ) x -
  (∑ μ, inner ℂ (φ x) (coordDeriv μ (covDeriv μ φ) x)) • φ x
theorem ttbarEOMOrder0_def : ttbarEOMOrder0 φ x = ∑ μ, covDerivAlong φ μ (covDeriv μ φ) x -
    (∑ μ, inner ℂ (φ x) (coordDeriv μ (covDeriv μ φ) x)) • φ x := by rfl
/-- $\gamma^1$ order of Appendix A (Eqs. (2669)–(2685)). -/
def ttbarEOMOrder1 : Multiplet N := let Y := cpnScalarY φ x
  let dYD := ∑ μ, ((coordDeriv μ (cpnScalarY φ) x : ℝ) : ℂ) • covDeriv μ φ x
  ((2 : ℂ) • ∑ μ, ∑ ν, ((coordDeriv μ (fun y ↦ cpnXTensor φ y μ ν) x : ℝ) : ℂ) • covDeriv ν φ x -
    (2 : ℂ) • dYD) + dYD + ((2 : ℂ) • ∑ μ, ∑ ν, (cpnXTensor φ x μ ν : ℂ) • covDerivAlong φ ν
    (covDeriv μ φ) x - (4 * Y : ℂ) • ∑ μ, covDerivAlong φ μ (covDeriv μ φ) x) + (-((2 : ℂ) *
    ∑ μ, ∑ ν, (cpnXTensor φ x μ ν : ℂ) * inner ℂ (φ x) (coordDeriv μ (covDeriv ν φ) x)) +
    (4 * Y : ℂ) * ∑ μ, inner ℂ (φ x) (coordDeriv μ (covDeriv μ φ) x)) • φ x
theorem ttbarEOMOrder1_def : ttbarEOMOrder1 φ x = let Y := cpnScalarY φ x
  let dYD := ∑ μ, ((coordDeriv μ (cpnScalarY φ) x : ℝ) : ℂ) • covDeriv μ φ x
  ((2 : ℂ) • ∑ μ, ∑ ν, ((coordDeriv μ (fun y ↦ cpnXTensor φ y μ ν) x : ℝ) : ℂ) • covDeriv ν φ x -
    (2 : ℂ) • dYD) + dYD + ((2 : ℂ) • ∑ μ, ∑ ν, (cpnXTensor φ x μ ν : ℂ) • covDerivAlong φ ν
    (covDeriv μ φ) x - (4 * Y : ℂ) • ∑ μ, covDerivAlong φ μ (covDeriv μ φ) x) + (-((2 : ℂ) *
    ∑ μ, ∑ ν, (cpnXTensor φ x μ ν : ℂ) * inner ℂ (φ x) (coordDeriv μ (covDeriv ν φ) x)) +
    (4 * Y : ℂ) * ∑ μ, inner ℂ (φ x) (coordDeriv μ (covDeriv μ φ) x)) • φ x := by rfl
/-- $\gamma^2$ order of Appendix A (Eqs. (2627)–(2643)). -/
def ttbarEOMOrder2 : Multiplet N := let Y := cpnScalarY φ x; let Δ := Y ^ 2 - cpnScalarX φ x
  let dYD := ∑ μ, ((coordDeriv μ (cpnScalarY φ) x : ℝ) : ℂ) • covDeriv μ φ x
  ((-(4 * Y) : ℂ) • ∑ μ, ∑ ν, ((coordDeriv μ (fun y ↦ cpnXTensor φ y μ ν) x : ℝ) : ℂ) •
    covDeriv ν φ x + (4 * Y : ℂ) • dYD) + ((2 : ℂ) • ∑ μ, ∑ ν, ((cpnXTensor φ x μ ν *
    coordDeriv μ (cpnScalarY φ) x : ℝ) : ℂ) • covDeriv ν φ x - ∑ μ, ((coordDeriv μ (fun y ↦
    cpnScalarY φ y ^ 2 - cpnScalarX φ y) x : ℝ) : ℂ) • covDeriv μ φ x - (2 * Y : ℂ) • dYD) +
    ((-(4 * Y) : ℂ) • ∑ μ, ∑ ν, (cpnXTensor φ x μ ν : ℂ) • covDerivAlong φ ν (covDeriv μ φ) x +
    (4 * Y ^ 2 + 2 * Δ : ℂ) • ∑ μ, covDerivAlong φ μ (covDeriv μ φ) x) + ((4 * Y : ℂ) * ∑ μ,
    ∑ ν, (cpnXTensor φ x μ ν : ℂ) * inner ℂ (φ x) (coordDeriv μ (covDeriv ν φ) x) -
    (4 * Y ^ 2 + 2 * Δ : ℂ) * ∑ μ, inner ℂ (φ x) (coordDeriv μ (covDeriv μ φ) x)) • φ x
theorem ttbarEOMOrder2_def : ttbarEOMOrder2 φ x =
  let Y := cpnScalarY φ x; let Δ := Y ^ 2 - cpnScalarX φ x
  let dYD := ∑ μ, ((coordDeriv μ (cpnScalarY φ) x : ℝ) : ℂ) • covDeriv μ φ x
  ((-(4 * Y) : ℂ) • ∑ μ, ∑ ν, ((coordDeriv μ (fun y ↦ cpnXTensor φ y μ ν) x : ℝ) : ℂ) •
    covDeriv ν φ x + (4 * Y : ℂ) • dYD) + ((2 : ℂ) • ∑ μ, ∑ ν, ((cpnXTensor φ x μ ν *
    coordDeriv μ (cpnScalarY φ) x : ℝ) : ℂ) • covDeriv ν φ x - ∑ μ, ((coordDeriv μ (fun y ↦
    cpnScalarY φ y ^ 2 - cpnScalarX φ y) x : ℝ) : ℂ) • covDeriv μ φ x - (2 * Y : ℂ) • dYD) +
    ((-(4 * Y) : ℂ) • ∑ μ, ∑ ν, (cpnXTensor φ x μ ν : ℂ) • covDerivAlong φ ν (covDeriv μ φ) x +
    (4 * Y ^ 2 + 2 * Δ : ℂ) • ∑ μ, covDerivAlong φ μ (covDeriv μ φ) x) + ((4 * Y : ℂ) * ∑ μ,
    ∑ ν, (cpnXTensor φ x μ ν : ℂ) * inner ℂ (φ x) (coordDeriv μ (covDeriv ν φ) x) -
    (4 * Y ^ 2 + 2 * Δ : ℂ) * ∑ μ, inner ℂ (φ x) (coordDeriv μ (covDeriv μ φ) x)) • φ x := by rfl
/-- $\gamma^3$ order of Appendix A (Eqs. (2649)–(2665)). -/
def ttbarEOMOrder3 : Multiplet N := let Y := cpnScalarY φ x; let Δ := Y ^ 2 - cpnScalarX φ x
  (Δ : ℂ) • ((4 : ℂ) • ∑ μ, ∑ ν, ((coordDeriv μ (fun y ↦ cpnXTensor φ y μ ν) x : ℝ) : ℂ) •
    covDeriv ν φ x - (4 : ℂ) • ∑ μ, ((coordDeriv μ (cpnScalarY φ) x : ℝ) : ℂ) • covDeriv μ φ x) +
    (-(2 : ℂ) • ∑ μ, ∑ ν, ((cpnXTensor φ x μ ν * coordDeriv μ (fun y ↦ cpnScalarY φ y ^ 2 -
    cpnScalarX φ y) x : ℝ) : ℂ) • covDeriv ν φ x + (2 * Y : ℂ) • ∑ μ, ((coordDeriv μ (fun y ↦
    cpnScalarY φ y ^ 2 - cpnScalarX φ y) x : ℝ) : ℂ) • covDeriv μ φ x) + (Δ : ℂ) • ((4 : ℂ) •
    ∑ μ, ∑ ν, (cpnXTensor φ x μ ν : ℂ) • covDerivAlong φ ν (covDeriv μ φ) x - (4 * Y : ℂ) • ∑ μ,
    covDerivAlong φ μ (covDeriv μ φ) x) + ((Δ : ℂ) * (-4 * ∑ μ, ∑ ν, (cpnXTensor φ x μ ν : ℂ) *
    inner ℂ (φ x) (coordDeriv μ (covDeriv ν φ) x) + 4 * Y * ∑ μ, inner ℂ (φ x) (coordDeriv μ
    (covDeriv μ φ) x))) • φ x
theorem ttbarEOMOrder3_def : ttbarEOMOrder3 φ x =
  let Y := cpnScalarY φ x; let Δ := Y ^ 2 - cpnScalarX φ x
  (Δ : ℂ) • ((4 : ℂ) • ∑ μ, ∑ ν, ((coordDeriv μ (fun y ↦ cpnXTensor φ y μ ν) x : ℝ) : ℂ) •
    covDeriv ν φ x - (4 : ℂ) • ∑ μ, ((coordDeriv μ (cpnScalarY φ) x : ℝ) : ℂ) • covDeriv μ φ x) +
    (-(2 : ℂ) • ∑ μ, ∑ ν, ((cpnXTensor φ x μ ν * coordDeriv μ (fun y ↦ cpnScalarY φ y ^ 2 -
    cpnScalarX φ y) x : ℝ) : ℂ) • covDeriv ν φ x + (2 * Y : ℂ) • ∑ μ, ((coordDeriv μ (fun y ↦
    cpnScalarY φ y ^ 2 - cpnScalarX φ y) x : ℝ) : ℂ) • covDeriv μ φ x) + (Δ : ℂ) • ((4 : ℂ) •
    ∑ μ, ∑ ν, (cpnXTensor φ x μ ν : ℂ) • covDerivAlong φ ν (covDeriv μ φ) x - (4 * Y : ℂ) • ∑ μ,
    covDerivAlong φ μ (covDeriv μ φ) x) + ((Δ : ℂ) * (-4 * ∑ μ, ∑ ν, (cpnXTensor φ x μ ν : ℂ) *
    inner ℂ (φ x) (coordDeriv μ (covDeriv ν φ) x) + 4 * Y * ∑ μ, inner ℂ (φ x) (coordDeriv μ
    (covDeriv μ φ) x))) • φ x := by rfl
end
private lemma coordDeriv_realCast_smul {c : Spacetime2D → ℝ} {f : Spacetime2D → Multiplet N}
    {x : Spacetime2D} (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) (μ : Fin 2) :
    coordDeriv μ (fun y ↦ (c y : ℂ) • f y) x =
      ((coordDeriv μ c x : ℝ) : ℂ) • f x + (c x : ℂ) • coordDeriv μ f x := by
  have h := coordDeriv_smul_complex (Complex.ofRealCLM.differentiableAt.comp x hc) hf μ
  rwa [show coordDeriv μ (Complex.ofRealCLM ∘ c) x = ((coordDeriv μ c x : ℝ) : ℂ) by
    rw [coordDeriv_def, (Complex.ofRealCLM.hasFDerivAt.comp x hc.hasFDerivAt).fderiv]
    simp [coordDeriv_def]] at h
section
variable {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
private lemma coordDeriv_ttbarEOMFlux (hφ : ContDiffAt ℝ 2 φ x) {γ : ℝ}
    (hD : 0 < ttbarDiscriminant (cpnScalarX φ x) (cpnScalarY φ x) γ) (μ : Fin 2) :
    coordDeriv μ (ttbarEOMFlux φ γ μ) x = (-(-2 * γ * coordDeriv μ (cpnScalarY φ) x +
      2 * γ ^ 2 * coordDeriv μ (fun y ↦ cpnScalarY φ y ^ 2 - cpnScalarX φ y) x) /
        (2 * Real.sqrt (ttbarDiscriminant (cpnScalarX φ x) (cpnScalarY φ x) γ) ^ 3)) •
        (((2 * γ : ℝ) : ℂ) • (∑ ν, (cpnXTensor φ x μ ν : ℂ) • covDeriv ν φ x) +
          ((1 - 2 * γ * cpnScalarY φ x : ℝ) : ℂ) • covDeriv μ φ x) +
      (Real.sqrt (ttbarDiscriminant (cpnScalarX φ x) (cpnScalarY φ x) γ))⁻¹ •
        (((2 * γ : ℝ) : ℂ) • (∑ ν, (((coordDeriv μ (fun y ↦ cpnXTensor φ y μ ν) x : ℝ) : ℂ) •
          covDeriv ν φ x + (cpnXTensor φ x μ ν : ℂ) • coordDeriv μ (covDeriv ν φ) x)) +
        (((-2 * γ * coordDeriv μ (cpnScalarY φ) x : ℝ) : ℂ) • covDeriv μ φ x +
          ((1 - 2 * γ * cpnScalarY φ x : ℝ) : ℂ) • coordDeriv μ (covDeriv μ φ) x)) := by
  let c1 := fun y ↦ 1 - 2 * γ * cpnScalarY φ y; let Δ := fun y ↦ cpnScalarY φ y ^ 2 - cpnScalarX φ y
  let D := fun y ↦ ttbarDiscriminant (cpnScalarX φ y) (cpnScalarY φ y) γ
  let T := fun ν y ↦ (cpnXTensor φ y μ ν : ℂ) • covDeriv ν φ y; let S := fun y ↦ ∑ ν, T ν y
  have hdY := differentiableAt_cpnScalarY hφ; have hdCov := differentiableAt_covDeriv hφ
  have hdΔ : DifferentiableAt ℝ Δ x := (hdY.pow 2).sub
    (.fun_sum fun μ _ ↦ .fun_sum fun ν _ ↦ (differentiableAt_cpnXTensor hφ μ ν).pow 2)
  have hD1 : DifferentiableAt ℝ c1 x := (differentiableAt_const 1).sub (hdY.const_mul (2 * γ))
  have hD2 : DifferentiableAt ℝ (fun y ↦ 2 * γ ^ 2 * Δ y) x := hdΔ.const_mul (2 * γ ^ 2)
  have hDeq : D = fun y ↦ c1 y + 2 * γ ^ 2 * Δ y := funext fun _ ↦ ttbarDiscriminant_def _ _ _
  have hdD : DifferentiableAt ℝ D x := hDeq ▸ hD1.add hD2
  have hcd1 : coordDeriv μ c1 x = -2 * γ * coordDeriv μ (cpnScalarY φ) x := by
    rw [coordDeriv_sub (differentiableAt_const 1) (hdY.const_mul _) μ, coordDeriv_const,
      coordDeriv_const_mul' (2 * γ) hdY μ]; ring
  have hDderiv : coordDeriv μ D x = -2 * γ * coordDeriv μ (cpnScalarY φ) x +
      2 * γ ^ 2 * coordDeriv μ Δ x := by
    rw [hDeq, coordDeriv_add hD1 hD2 μ, hcd1, coordDeriv_const_mul' (2 * γ ^ 2) hdΔ μ]
  have hdT : ∀ ν, DifferentiableAt ℝ (T ν) x := fun ν ↦
    (Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_cpnXTensor hφ μ ν)).smul (hdCov ν)
  have hdSum : DifferentiableAt ℝ S x := .fun_sum fun ν _ ↦ hdT ν
  have hA : DifferentiableAt ℝ (fun y ↦ ((2 * γ : ℝ) : ℂ) • S y) x :=
    hdSum.const_smul ((2 * γ : ℝ) : ℂ)
  have hB : DifferentiableAt ℝ (fun y ↦ (c1 y : ℂ) • covDeriv μ φ y) x :=
    (Complex.ofRealCLM.differentiableAt.comp x hD1).smul (hdCov μ)
  have hinv_cd : coordDeriv μ (fun y ↦ (Real.sqrt (D y))⁻¹) x =
      -(coordDeriv μ D x) / (2 * Real.sqrt (D x) ^ 3) := by
    rw [coordDeriv_def, show (fun y ↦ (Real.sqrt (D y))⁻¹) = (fun r : ℝ ↦ r⁻¹) ∘ fun y ↦
      Real.sqrt (D y) from rfl, ((hasDerivAt_inv (Real.sqrt_ne_zero'.mpr hD)).comp_hasFDerivAt x
      (hdD.hasFDerivAt.sqrt hD.ne')).fderiv]; simp only [smul_apply, smul_eq_mul, ← coordDeriv_def]
    dsimp only [D]; field_simp [Real.sqrt_ne_zero'.mpr hD]
  have hc_inv : DifferentiableAt ℝ (fun y ↦ (Real.sqrt (D y))⁻¹) x :=
    (hdD.sqrt hD.ne').inv (Real.sqrt_ne_zero'.mpr hD)
  rw [show ttbarEOMFlux φ γ μ = fun y ↦ (Real.sqrt (D y))⁻¹ • (((2 * γ : ℝ) : ℂ) • S y +
      (c1 y : ℂ) • covDeriv μ φ y) from funext fun y ↦ ttbarEOMFlux_def φ γ μ y,
    coordDeriv_smul_real hc_inv (hA.fun_add hB) μ, hinv_cd, hDderiv]; congr 2
  rw [coordDeriv_add hA hB μ, coordDeriv_const_smul ((2 * γ : ℝ) : ℂ) hdSum μ]; congr 1
  · rw [show S = fun y ↦ T 0 y + T 1 y from funext fun _ ↦ Fin.sum_univ_two _,
      coordDeriv_add (hdT 0) (hdT 1) μ,
      coordDeriv_realCast_smul (differentiableAt_cpnXTensor hφ μ 0) (hdCov 0) μ,
      coordDeriv_realCast_smul (differentiableAt_cpnXTensor hφ μ 1) (hdCov 1) μ, Fin.sum_univ_two]
  · rw [coordDeriv_realCast_smul hD1 (hdCov μ) μ, hcd1]
/-- Appendix A polynomial expansion (Eqs. (2613)–(2681)). -/
theorem ttbarDiscriminant_pow_three_halves_smul_ttbarDeformedEOMExpr (hφ : ContDiffAt ℝ 2 φ x)
    {γ : ℝ} (hD : 0 < ttbarDiscriminant (cpnScalarX φ x) (cpnScalarY φ x) γ) :
    (Real.sqrt (ttbarDiscriminant (cpnScalarX φ x) (cpnScalarY φ x) γ) ^ 3 : ℝ) •
        ttbarDeformedEOMExpr φ x γ = ttbarEOMOrder0 φ x + (γ : ℂ) • ttbarEOMOrder1 φ x +
        (γ ^ 2 : ℂ) • ttbarEOMOrder2 φ x + (γ ^ 3 : ℂ) • ttbarEOMOrder3 φ x := by
  let D := ttbarDiscriminant (cpnScalarX φ x) (cpnScalarY φ x) γ; let s := Real.sqrt D
  have hsr : s ≠ 0 := Real.sqrt_ne_zero'.mpr hD; have hsq : s ^ 2 = D := Real.sq_sqrt hD.le
  have hpow3 : ∀ (r : ℝ) (v : Multiplet N), (s ^ 3 : ℝ) • ((r / (2 * s ^ 3)) • v) =
      ((r / 2 : ℝ) : ℂ) • v := fun r v ↦ by
    rw [smul_smul, show s ^ 3 * (r / (2 * s ^ 3)) = r / 2 by field_simp [hsr], ← algebraMap_smul ℂ]
    rfl
  have hpow1 : ∀ v : Multiplet N, (s ^ 3 : ℝ) • (s⁻¹ • v) = (D : ℂ) • v := fun v ↦ by
    rw [smul_smul, show s ^ 3 * s⁻¹ = s ^ 2 by field_simp [hsr], hsq, ← algebraMap_smul ℂ]; rfl
  rw [ttbarDeformedEOMExpr_def]; dsimp only [D, s] at hpow1 hpow3 ⊢
  simp_rw [coordDeriv_ttbarEOMFlux hφ hD]; simp only [smul_sub, smul_add, Finset.smul_sum]
  simp_rw [hpow1, hpow3]; simp only [ttbarEOMOrder0_def, ttbarEOMOrder1_def, ttbarEOMOrder2_def,
    ttbarEOMOrder3_def, covDerivAlong_def, ttbarDiscriminant_def, Fin.sum_univ_two,
    cpnXTensor_symm φ x 1 0]; ext i; simp [smul_eq_mul]; ring
/-- Every order ($\gamma^0$–$\gamma^3$) vanishes on chiral solutions (Eqs. (2643)–(2685)). -/
theorem ttbarEOMOrders_eq_zero_of_chiral (hφ : ContDiffAt ℝ 2 φ x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1)
    (hch : (∀ᶠ y in 𝓝 x, covDerivPlus φ y = 0) ∨ (∀ᶠ y in 𝓝 x, covDerivMinus φ y = 0)) :
    ttbarEOMOrder0 φ x = 0 ∧ ttbarEOMOrder1 φ x = 0 ∧
      ttbarEOMOrder2 φ x = 0 ∧ ttbarEOMOrder3 φ x = 0 := by
  have heom := cpnEOM_of_chiral hφ hunit hch; have hdY := differentiableAt_cpnScalarY hφ
  have hch_ev : ∀ᶠ y in 𝓝 x, covDerivPlus φ y = 0 ∨ covDerivMinus φ y = 0 :=
    hch.elim (fun hp ↦ hp.mono fun _ ↦ Or.inl) (fun hm ↦ hm.mono fun _ ↦ Or.inr)
  have hdiag : ∀ i μ, coordDeriv μ (fun y ↦ cpnXTensor φ y i i) x =
      coordDeriv μ (cpnScalarY φ) x / 2 := fun i μ ↦ by
    rw [coordDeriv_eq_of_eventuallyEq (hch_ev.mono fun y hy ↦ show _ = (1 / 2 : ℝ) * cpnScalarY φ y
      by rcases fin2_cases i with rfl | rfl <;> linarith [(chiral_invariants hy 0).2.2.1,
        (chiral_invariants hy 0).2.2.2.1]) μ, coordDeriv_const_mul' (1 / 2) hdY μ]; ring
  have hd01 : ∀ μ, coordDeriv μ (fun y ↦ cpnXTensor φ y 0 1) x = 0 := fun μ ↦ by
    rw [coordDeriv_eq_of_eventuallyEq (hch_ev.mono fun y hy ↦ (chiral_invariants hy 0).1) μ,
      coordDeriv_const]
  have hd10 : ∀ μ, coordDeriv μ (fun y ↦ cpnXTensor φ y 1 0) x = 0 := fun μ ↦ by
    simp_rw [cpnXTensor_symm φ _ 1 0]; exact hd01 μ
  have hdYX : ∀ μ, coordDeriv μ (fun y ↦ cpnScalarY φ y ^ 2 - cpnScalarX φ y) x =
      cpnScalarY φ x * coordDeriv μ (cpnScalarY φ) x := fun μ ↦ by
    have hdYY : DifferentiableAt ℝ (fun y ↦ cpnScalarY φ y * cpnScalarY φ y) x := hdY.mul hdY
    rw [coordDeriv_eq_of_eventuallyEq (hch_ev.mono fun y hy ↦ show _ = (1 / 2 : ℝ) *
      (cpnScalarY φ y * cpnScalarY φ y) by have h := chiral_invariants hy 0; linarith [h.2.2.2.2.1,
        h.2.2.2.2.2.1]) μ, coordDeriv_const_mul' (1 / 2) hdYY μ, coordDeriv_mul hdY hdY μ]; ring
  have ⟨h01, h10, h00, h11, hX, _, _⟩ := chiral_invariants hch_ev.self_of_nhds 0
  have heom0 : ttbarEOMOrder0 φ x = 0 := by
    rw [ttbarEOMOrder0_def, Finset.sum_congr rfl fun μ _ ↦ inner_coordDeriv_covDeriv
      hunit.self_of_nhds μ, ← inner_sum, inner_multiplet_covDerivSq hφ hunit, neg_smul,
      sub_neg_eq_add]; exact (cpnEOM_def φ x).mp heom
  have h1 : ttbarEOMOrder1 φ x = (-(3 * cpnScalarY φ x : ℝ) : ℂ) • ttbarEOMOrder0 φ x := by
    simp only [ttbarEOMOrder1_def, ttbarEOMOrder0_def, Fin.sum_univ_two, h00, h01, h10, h11,
      hdiag 0, hdiag 1, hd01, hd10]; ext i; simp [smul_eq_mul]; ring
  have h2 : ttbarEOMOrder2 φ x = ((3 * cpnScalarY φ x ^ 2 : ℝ) : ℂ) • ttbarEOMOrder0 φ x := by
    simp only [ttbarEOMOrder2_def, ttbarEOMOrder0_def, Fin.sum_univ_two, h00, h01, h10, h11,
      hdiag 0, hdiag 1, hd01, hd10, hdYX, hX]; ext i; simp [smul_eq_mul]; ring
  have h3 : ttbarEOMOrder3 φ x =
      ((-(2 * cpnScalarX φ x * cpnScalarY φ x) : ℝ) : ℂ) • ttbarEOMOrder0 φ x := by
    simp only [ttbarEOMOrder3_def, ttbarEOMOrder0_def, Fin.sum_univ_two, h00, h01, h10, h11,
      hdiag 0, hdiag 1, hd01, hd10, hdYX, hX]; ext i; simp [smul_eq_mul]; ring
  exact ⟨heom0, by simp [h1, heom0], by simp [h2, heom0], by simp [h3, heom0]⟩
end
private lemma bpst_x0_scalars : let u : Multiplet 2 := EuclideanSpace.single 0 1
    let v : Multiplet 2 := EuclideanSpace.single 1 1; let φ := bpstInstanton 1 u v 0 1
    cpnXTensor φ 0 0 0 = 2 ∧ cpnXTensor φ 0 1 1 = 2 ∧
      cpnXTensor φ 0 0 1 = 0 ∧ cpnScalarY φ 0 = 4 ∧ cpnScalarX φ 0 = 8 := by
  intro u v φ; let ω := bpstOmega 1 u v 0 1
  have ⟨hu, hv⟩ : ‖u‖ = 1 ∧ ‖v‖ = 1 := by simp [u, v]
  have huv : inner ℂ u v = 0 := by simp [u, v, PiLp.inner_apply]
  have hnorm : ∀ y : Spacetime2D, ‖ω y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + 1 := fun y ↦ by
    rw [norm_sq_bpstOmega (Or.inl rfl) hu hv huv 0 1 y, sub_zero, one_pow,
      PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  let p : Fin 2 → Spacetime2D →L[ℝ] ℝ := fun μ ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ ↦ ℝ) μ
  have hsq_fd : ∀ μ, HasFDerivAt (fun y : Spacetime2D ↦ y μ ^ 2) (0 : Spacetime2D →L[ℝ] ℝ) 0 :=
    fun μ ↦ by simpa [p] using ((p μ).hasFDerivAt (x := 0)).pow 2
  have hinv_fd : HasFDerivAt (fun y ↦ ‖ω y‖⁻¹) (0 : Spacetime2D →L[ℝ] ℝ) 0 := by
    rw [show (fun y ↦ ‖ω y‖⁻¹) = (fun r : ℝ ↦ r⁻¹) ∘ fun y : Spacetime2D ↦
      Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + 1) from funext fun y ↦ by
        dsimp; rw [← Real.sqrt_sq (norm_nonneg _), hnorm y]]
    simpa using (hasDerivAt_inv (by simp : Real.sqrt ((0 : Spacetime2D) 0 ^ 2 +
      (0 : Spacetime2D) 1 ^ 2 + 1) ≠ 0)).comp_hasFDerivAt 0
      ((((hsq_fd 0).fun_add (hsq_fd 1)).add_const 1).sqrt (by norm_num))
  let L : Spacetime2D →L[ℝ] Multiplet 2 :=
    (Complex.ofRealCLM.comp (p 0) + Complex.I • (Complex.ofRealCLM.comp (p 1))).smulRight v
  have hOm_fd : HasFDerivAt ω L 0 := by
    rw [show ω = fun y ↦ u + L y from funext fun y ↦ by simp [ω, bpstOmega_def, L, p]]
    simpa using (hasFDerivAt_const u 0).fun_add L.hasFDerivAt
  have hnorm0 : ‖ω 0‖ = 1 :=
    (sq_eq_one_iff.mp (by simpa using hnorm 0)).resolve_right (by linarith [norm_nonneg (ω 0)])
  have hφ_cd0 : coordDeriv 0 φ 0 = v := by
    have heq : φ = fun y ↦ ‖ω y‖⁻¹ • ω y := funext fun y ↦ by
      dsimp only [φ, ω]; rw [bpstInstanton_def, normalizeMultiplet_def, ← Complex.ofReal_inv]
      exact (algebraMap_smul ℂ (‖ω y‖⁻¹) _).symm
    rw [heq, coordDeriv_smul_real hinv_fd.differentiableAt hOm_fd.differentiableAt 0,
      coordDeriv_def, hinv_fd.fderiv, zero_apply, zero_smul, zero_add, hnorm0, inv_one, one_smul,
      coordDeriv_def, hOm_fd.fderiv]; simp [L, p]
  have hφ0 : φ 0 = u := by simp [φ, bpstInstanton_def, normalizeMultiplet_def, bpstOmega_def, hu]
  have hD0 : covDeriv 0 φ 0 = v := by rw [covDeriv_def, hφ0, hφ_cd0, huv, zero_smul, sub_zero]
  have ⟨h01, _, h00, h11, hX, _, _⟩ := chiral_invariants (Or.inr
    ((isInstantonAt_one_iff_covDerivMinus_eq_zero φ 0).mp
      (isInstantonAt_bpstInstanton (Or.inl rfl) hu hv huv 0 one_pos 0))) 0
  have hX00 : cpnXTensor φ 0 0 0 = 2 := by
    rw [cpnXTensor_def, hD0, inner_multiplet_self, hv]; norm_num
  have hY : cpnScalarY φ 0 = 4 := by linarith
  exact ⟨hX00, by linarith, h01, hY, by rw [hX, hY]; norm_num⟩
/-- Multiplet counterexample witness for Eq. (1355) on `bpstInstanton`. -/
theorem erratum_eq_1355_multiplet_counterexample : let u : Multiplet 2 := EuclideanSpace.single 0 1
    let v : Multiplet 2 := EuclideanSpace.single 1 1; let φ := bpstInstanton 1 u v 0 1
    ttbarDeformedStress (cpnScalarY φ 0 / 2) 0 1 (cpnXMatrix φ 0) ≠
      Matrix.of (cpnStressTensor φ 0) := by
  intro u v φ hEq; have ⟨h00, _, _, _, _⟩ := bpst_x0_scalars
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hEq
  simp only [ttbarDeformedStress_apply, Matrix.of_apply, cpnStressTensor_eq_cpnXTensor,
    cpnXMatrix_apply, ↓reduceIte] at hentry; dsimp only [φ] at hentry; rw [h00] at hentry
  norm_num at hentry
/-- Non-vacuity witness on the $N=2$ BPST instanton at $x = 0$ with $\gamma = 1/8$. -/
theorem bpstInstanton_ttbar_nonvacuity : let u : Multiplet 2 := EuclideanSpace.single 0 1
    let v : Multiplet 2 := EuclideanSpace.single 1 1; let φ := bpstInstanton 1 u v 0 1
    cpnScalarY φ 0 = 4 ∧ cpnScalarX φ 0 = 8 ∧
      0 < ttbarDiscriminant (cpnScalarX φ 0) (cpnScalarY φ 0) (1 / 8) ∧
      ttbarDeformedLagrangian (cpnScalarX φ 0) (cpnScalarY φ 0) (1 / 8) = cpnLagrangian φ 0 ∧
      ttbarDeformedStressTensor φ 0 (1 / 8) = 0 ∧ ttbarDeformedEOM φ 0 (1 / 8) := by
  intro u v φ; have ⟨hu, hv⟩ : ‖u‖ = 1 ∧ ‖v‖ = 1 := by simp [u, v]
  have huv : inner ℂ u v = 0 := by simp [u, v, PiLp.inner_apply]
  have ⟨_, _, _, hY, hX⟩ := bpst_x0_scalars
  have hunit : ∀ y, ‖φ y‖ ^ 2 = 1 := fun y ↦ (isUnitMultiplet_iff _ _).mp
    (isUnitMultiplet_bpstInstanton (Or.inl rfl) hu hv huv 0 one_pos) y (mem_univ y)
  have hdm : ∀ y, covDerivMinus φ y = 0 := fun y ↦ (isInstantonAt_one_iff_covDerivMinus_eq_zero φ
    y).mp (isInstantonAt_bpstInstanton (Or.inl rfl) hu hv huv 0 one_pos y)
  have hγY : (1 / 8 : ℝ) * cpnScalarY φ 0 < 1 := by rw [hY]; norm_num
  refine ⟨hY, hX, by rw [ttbarDiscriminant_def, hX, hY]; norm_num,
    ttbarDeformedLagrangian_chiral_eq (Or.inr (hdm 0)) (by norm_num) hγY.le,
    ttbarDeformedStressTensor_eq_zero_of_chiral (Or.inr (hdm 0)) (by norm_num) hγY,
    ttbarDeformedEOM_of_chiral (contDiffAt_bpstInstanton (Or.inl rfl) hu hv huv 0 one_pos 0)
      (.of_forall hunit) (Or.inr (.of_forall hdm)) hγY⟩
end ChiralDeformed
end
end Papers.arxiv_2509_05081
