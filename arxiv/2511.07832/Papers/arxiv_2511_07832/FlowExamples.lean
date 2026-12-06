module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phanindra Tallapragada, "Flow primitives
   and infinitesimal generators of Perron-Frobenius and Koopman operators", arXiv:2511.07832
   (v1), https://arxiv.org/abs/2511.07832. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Dynamics.Flow.LieBracket

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# Planar Flow Examples for Operator Splitting

This module formalizes under standard Lean axioms the planar benchmark vector fields and flow
properties from the numerical examples of Phanindra Tallapragada, *"Flow primitives and
infinitesimal generators of Perron-Frobenius and Koopman operators"* (`arXiv:2511.07832v1`):

1. **Regularized two-rotlet flow**: single and paired regularized rotlet fields `rotletField`,
   `twoRotletField`, and `paperTwoRotletField` on `EuclideanSpace ℝ (Fin 2)` with regularization
   `ε ≠ 0`, proving `C^∞` smoothness, vanishing divergence, global Lipschitz bounds (hence global
   flows via `TauCeti.flowOfLipschitz`), and non-vanishing Lie brackets (hence non-commuting flows).
2. **Perturbed simple pendulum**: `pendulumField` and first-order parameter-perturbation field
   `pendulumPertField`, proving `C^∞` smoothness, vanishing divergence, explicit global Lipschitz
   constants, exact parameter derivative and `O(ε²)` Taylor error bound, global flows via
   `TauCeti.flowOfLipschitz`, and non-commutativity when `p₀ ≠ 0` and `ε ≠ 0`.
3. **Duffing oscillator**: `duffingField` and cubic perturbation `duffingPertField`, proving `C^∞`
   smoothness, vanishing divergence, global Lipschitzness and saddle structure (`±1` eigenvalues)
   at nominal parameter `p₀ = 0`, explicit global hyperbolic flow `duffingNominalZeroFlow` and
   cubic shear flow `duffingPertFlow` with unit Jacobian determinants, degenerate fixed-point line
   `x₀ = 0` for `duffingPertField`, Hamiltonian energy conservation along integral curves, and
   non-vanishing Lie bracket / non-commuting flows.

## Main declarations

* `Papers.«arxiv-2511.07832».rotletField`, `twoRotletField`, `paperTwoRotletField`
* `Papers.«arxiv-2511.07832».rotletDenom_eq_rpow`, `rotletField_eq_rpow`
* `Papers.«arxiv-2511.07832».contDiff_rotletField`, `div_rotletField_eq_zero`,
  `lipschitzWith_rotletField`, `lieBracket_rotletField_ne_zero`, `rotletFlow`,
  `rotletFlows_not_commute`
* `Papers.«arxiv-2511.07832».pendulumField`, `pendulumPertField`
* `Papers.«arxiv-2511.07832».contDiff_pendulumField`, `div_pendulumField_eq_zero`,
  `lipschitzWith_pendulumField`, `lipschitzWith_pendulumPertField`,
  `hasDerivAt_pendulumField_param`, `norm_pendulumField_sub_pert_le`,
  `lieBracket_pendulum_ne_zero`, `pendulumFlow`, `pendulumPertFlow`, `pendulumFlows_not_commute`
* `Papers.«arxiv-2511.07832».duffingField`, `duffingPertField`, `duffingField_add`
* `Papers.«arxiv-2511.07832».lipschitzWith_duffingField_zero`, `duffingNominalZeroFlow`,
  `duffingPertFlow`, `det_fderiv_duffingNominalZeroFlow`, `det_fderiv_duffingPertFlow`,
  `duffingEnergy`, `duffingEnergy_const_of_isIntegralCurveOn`, `lieBracket_duffing_ne_zero`

## Source correspondence

* Section 4.1 (`\label{sec:rotlet}`), Eq. `\eqref{eq:rotlet}` (lines 519–533), and Fig. 1 of
  `PFK_tallapragada_srep.tex` (`arXiv:2511.07832v1`).
* Section 4.2 (`\label{sec:examples2}`), Eqs. `\eqref{eq:pendulum}`–`\eqref{eq:duffing}`
  (lines 564–629), and Figs. 2–3 of `PFK_tallapragada_srep.tex` (`arXiv:2511.07832v1`).
-/

@[expose] public section

open scoped NNReal InnerProductSpace

noncomputable section

namespace Papers.arxiv_2511_07832

/-! ### Shared planar calculus and determinant helpers -/

private lemma plane_ext_iff (x y : EuclideanSpace ℝ (Fin 2)) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl⟩
  · intro h
    ext i
    fin_cases i
    · exact h.1
    · exact h.2

private lemma plane_norm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma plane_dist_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma plane_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma contDiff_plane_coord (i : Fin 2) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  contDiff_piLp_apply 2

private def planeProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma planeProj_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    planeProj i x = x i := rfl

private lemma hasFDerivAt_plane_coord (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) (planeProj i) x :=
  PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i

private lemma hasFDerivAt_zero_plane (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
  hasFDerivAt_const (0 : ℝ) x

private lemma hasFDerivAt_sin_coord (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y i))
      (Real.cos (x i) • planeProj i) x := by
  have h := (Real.hasDerivAt_sin (x i)).comp_hasFDerivAt x (hasFDerivAt_plane_coord x i)
  exact h

private lemma hasDerivWithinAt_plane_coord {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ v s t) (i : Fin 2) :
    HasDerivWithinAt (fun τ ↦ γ τ i) (v i) s t := by
  have h : HasDerivWithinAt (fun τ ↦ (γ τ).ofLp) v.ofLp s t :=
    (EuclideanSpace.equiv (Fin 2) ℝ).hasFDerivAt.comp_hasDerivWithinAt t hγ
  exact hasDerivWithinAt_pi.mp h i

private lemma fderiv_toLp_fin2_apply {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x h : EuclideanSpace ℝ (Fin 2)}
    (hf₀ : DifferentiableAt ℝ f₀ x) (hf₁ : DifferentiableAt ℝ f₁ x) :
    fderiv ℝ (fun y ↦ WithLp.toLp 2 ![f₀ y, f₁ y]) x h =
      WithLp.toLp 2 ![fderiv ℝ f₀ x h, fderiv ℝ f₁ x h] := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ match i with
      | ⟨0, _⟩ => fderiv ℝ f₀ x
      | ⟨1, _⟩ => fderiv ℝ f₁ x
  have hpi : HasFDerivAt (fun y ↦ ![f₀ y, f₁ y]) L x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hf₀.hasFDerivAt
    · exact hf₁.hasFDerivAt
  have hLp : HasFDerivAt (fun y ↦ WithLp.toLp 2 ![f₀ y, f₁ y])
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp L) x :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp x hpi
  rw [hLp.fderiv]
  ext i
  fin_cases i <;> rfl

private lemma div_fin2_eq {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (h₀ : HasFDerivAt (fun y ↦ v y 0) L₀ x) (h₁ : HasFDerivAt (fun y ↦ v y 1) L₁ x) :
    ∑ i : Fin 2, fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single i 1) =
      L₀ (EuclideanSpace.single 0 1) + L₁ (EuclideanSpace.single 1 1) := by
  rw [Fin.sum_univ_two, h₀.fderiv, h₁.fderiv]

private lemma det_fin2_euclidean
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det L =
      L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
        L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply]

/-! ### Section 4.1: Regularized two-rotlet flow -/

/-- Velocity field of a single regularized planar rotlet centered at `c` with strength `Γ` and
regularization parameter `ε`. -/
def rotletField (c : EuclideanSpace ℝ (Fin 2)) (Γ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let rSq := (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2
  let denom := (rSq + ε ^ 2) ^ 2 * Real.sqrt (rSq + ε ^ 2)
  WithLp.toLp 2
    ![-(Γ * (x 1 - c 1) * (2 * rSq + ε ^ 2) / denom),
      Γ * (x 0 - c 0) * (2 * rSq + ε ^ 2) / denom]

@[simp, grind =]
theorem rotletField_apply_zero (c : EuclideanSpace ℝ (Fin 2)) (Γ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    rotletField c Γ ε x 0 =
      -(Γ * (x 1 - c 1) * (2 * ((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2) + ε ^ 2) /
        (((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + ε ^ 2) ^ 2 *
          Real.sqrt ((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + ε ^ 2))) :=
  rfl

@[simp, grind =]
theorem rotletField_apply_one (c : EuclideanSpace ℝ (Fin 2)) (Γ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    rotletField c Γ ε x 1 =
      Γ * (x 0 - c 0) * (2 * ((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2) + ε ^ 2) /
        (((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + ε ^ 2) ^ 2 *
          Real.sqrt ((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + ε ^ 2)) :=
  rfl

/-- For `ε ≠ 0`, a regularized rotlet field vanishes at its center `c`. -/
@[simp]
theorem rotletField_center (c : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    rotletField c Γ ε c = 0 := by
  have hden : (0 + ε ^ 2) ^ 2 * Real.sqrt (0 + ε ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by positivity)) (Real.sqrt_ne_zero'.mpr (by positivity))
  rw [plane_ext_iff]
  simp only [rotletField_apply_zero, rotletField_apply_one, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero, zero_mul,
    PiLp.zero_apply]
  exact ⟨by rw [neg_eq_zero, div_eq_iff hden, zero_mul], by rw [div_eq_iff hden, zero_mul]⟩

private lemma rotlet_u_pos (c : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 < (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + ε ^ 2 := by
  have h1 : 0 ≤ (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  linarith

/-- For `ε ≠ 0`, the regularized rotlet denominator coincides with the `(5/2)`-power
`(rSq + ε ^ 2) ^ (5 / 2)`. -/
theorem rotletDenom_eq_rpow (c : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let rSq := (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2
    (rSq + ε ^ 2) ^ 2 * Real.sqrt (rSq + ε ^ 2) = (rSq + ε ^ 2) ^ ((5 : ℝ) / 2) := by
  intro rSq
  have hu : 0 < rSq + ε ^ 2 := rotlet_u_pos c hε x
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (rSq + ε ^ 2) 2, ← Real.rpow_add hu]
  norm_num

/-- Equivalent `(5/2)`-power representation of `rotletField` when `ε ≠ 0`. -/
theorem rotletField_eq_rpow (c : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let rSq := (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2
    rotletField c Γ ε x = WithLp.toLp 2
      ![-(Γ * (x 1 - c 1) * (2 * rSq + ε ^ 2) / (rSq + ε ^ 2) ^ ((5 : ℝ) / 2)),
        Γ * (x 0 - c 0) * (2 * rSq + ε ^ 2) / (rSq + ε ^ 2) ^ ((5 : ℝ) / 2)] := by
  intro rSq
  have hden := rotletDenom_eq_rpow c hε x
  rw [plane_ext_iff]
  simp only [rotletField_apply_zero, rotletField_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨by rw [hden], by rw [hden]⟩

/-- Superposition of two regularized planar rotlet vector fields. -/
def twoRotletField (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (Γ₁ Γ₂ ε : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  rotletField c₁ Γ₁ ε + rotletField c₂ Γ₂ ε

@[simp, grind =]
theorem twoRotletField_apply (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (Γ₁ Γ₂ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    twoRotletField c₁ c₂ Γ₁ Γ₂ ε x = rotletField c₁ Γ₁ ε x + rotletField c₂ Γ₂ ε x :=
  rfl

/-- Canonical two-rotlet flow with unit strengths at `(1, 0)` and `(-1, 0)`. -/
def paperTwoRotletField (ε : ℝ) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  twoRotletField (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![-1, 0]) 1 1 ε

@[simp, grind =]
theorem paperTwoRotletField_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paperTwoRotletField ε x =
      rotletField (WithLp.toLp 2 ![1, 0]) 1 ε x +
        rotletField (WithLp.toLp 2 ![-1, 0]) 1 ε x :=
  rfl

private def rotletU (c : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + ε ^ 2

private def rotletProfile (Γ ε u : ℝ) : ℝ :=
  Γ * (2 * u - ε ^ 2) / (u ^ 2 * Real.sqrt u)

private def rot90CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i ↦ match i with
      | ⟨0, _⟩ => -planeProj 1
      | ⟨1, _⟩ => planeProj 0)

private lemma rot90CLM_apply (v : EuclideanSpace ℝ (Fin 2)) :
    rot90CLM v = WithLp.toLp 2 ![-(v 1), v 0] := by
  ext i
  fin_cases i <;> rfl

private lemma rot90CLM_norm (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90CLM v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), plane_norm_sq, plane_norm_sq, rot90CLM_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sq]
  ring

private lemma rot90CLM_injective : Function.Injective rot90CLM := by
  intro u v huv
  have h : rot90CLM (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hn : ‖u - v‖ = 0 := by rw [← rot90CLM_norm (u - v), h, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

private lemma rotletField_eq_smul (c : EuclideanSpace ℝ (Fin 2)) (Γ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    rotletField c Γ ε x = rotletProfile Γ ε (rotletU c ε x) • rot90CLM (x - c) := by
  rw [plane_ext_iff, rot90CLM_apply]
  simp only [rotletField_apply_zero, rotletField_apply_one, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    PiLp.sub_apply, rotletProfile, rotletU]
  constructor <;> ring

private lemma contDiff_rotletU (c : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    ContDiff ℝ ⊤ (rotletU c ε) := by
  unfold rotletU
  exact (((contDiff_plane_coord 0).sub contDiff_const).pow 2).add
    (((contDiff_plane_coord 1).sub contDiff_const).pow 2) |>.add contDiff_const

private lemma contDiff_rotletProfile_comp (c : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ rotletProfile Γ ε (rotletU c ε x)) := by
  unfold rotletProfile
  have hu : ContDiff ℝ ⊤ (rotletU c ε) := contDiff_rotletU c ε
  have hpos : ∀ x, rotletU c ε x ≠ 0 := fun x ↦ (rotlet_u_pos c hε x).ne'
  have hnum : ContDiff ℝ ⊤ (fun x ↦ Γ * (2 * rotletU c ε x - ε ^ 2)) :=
    contDiff_const.mul ((contDiff_const.mul hu).sub contDiff_const)
  have hden : ContDiff ℝ ⊤ (fun x ↦ rotletU c ε x ^ 2 * Real.sqrt (rotletU c ε x)) :=
    (hu.pow 2).mul (hu.sqrt hpos)
  exact hnum.div hden fun x ↦ mul_ne_zero (pow_ne_zero 2 (hpos x))
    (Real.sqrt_ne_zero'.mpr (rotlet_u_pos c hε x))

/-- Smoothness (`C^∞`) of a single regularized rotlet vector field for `ε ≠ 0`. -/
theorem contDiff_rotletField (c : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ ⊤ (rotletField c Γ ε) := by
  have heq : rotletField c Γ ε =
      fun x ↦ rotletProfile Γ ε (rotletU c ε x) • rot90CLM (x - c) :=
    funext (rotletField_eq_smul c Γ ε)
  rw [heq]
  exact (contDiff_rotletProfile_comp c Γ hε).smul
    (rot90CLM.contDiff.comp (contDiff_id.sub contDiff_const))

/-- Smoothness (`C^∞`) of a two-rotlet vector field for `ε ≠ 0`. -/
theorem contDiff_twoRotletField (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (Γ₁ Γ₂ : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) : ContDiff ℝ ⊤ (twoRotletField c₁ c₂ Γ₁ Γ₂ ε) :=
  (contDiff_rotletField c₁ Γ₁ hε).add (contDiff_rotletField c₂ Γ₂ hε)

/-- Smoothness (`C^∞`) of the paper's canonical two-rotlet vector field for `ε ≠ 0`. -/
theorem contDiff_paperTwoRotletField {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ ⊤ (paperTwoRotletField ε) :=
  contDiff_twoRotletField _ _ 1 1 hε

private lemma hasDerivAt_rotletProfile (Γ ε : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (rotletProfile Γ ε) (Γ * (-6 * u + 5 * ε ^ 2) / (2 * u ^ 3 * Real.sqrt u)) u := by
  have hnum : HasDerivAt (fun t ↦ Γ * (2 * t - ε ^ 2)) (2 * Γ) u := by
    have h1 := ((hasDerivAt_id u).const_mul (2 : ℝ)).sub_const (ε ^ 2)
    simpa [mul_comm] using h1.const_mul Γ
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
    convert hasDerivAt_pow 2 u using 1
    norm_num
  have hden : HasDerivAt (fun t ↦ t ^ 2 * Real.sqrt t)
      (2 * u * Real.sqrt u + u ^ 2 * (1 / (2 * Real.sqrt u))) u := by
    convert hpow.mul (Real.hasDerivAt_sqrt hu.ne') using 1
  have hsqrt_ne : Real.sqrt u ≠ 0 := Real.sqrt_ne_zero'.mpr hu
  have hden_ne : u ^ 2 * Real.sqrt u ≠ 0 := mul_ne_zero (pow_ne_zero 2 hu.ne') hsqrt_ne
  have hdiv := hnum.div hden hden_ne
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hderiv_eq : (2 * Γ * (u ^ 2 * Real.sqrt u) -
      Γ * (2 * u - ε ^ 2) * (2 * u * Real.sqrt u + u ^ 2 * (1 / (2 * Real.sqrt u)))) /
        (u ^ 2 * Real.sqrt u) ^ 2 =
      Γ * (-6 * u + 5 * ε ^ 2) / (2 * u ^ 3 * Real.sqrt u) := by
    field_simp [hu.ne', hsqrt_ne]
    rw [hsq]
    ring
  convert hdiv using 1
  · funext t; rfl
  · exact hderiv_eq.symm

private lemma hasFDerivAt_rotletU (c : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (rotletU c ε) ((2 : ℝ) • innerSL ℝ (x - c)) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - c 0) ^ 2)
      ((2 * (x 0 - c 0)) • planeProj 0) x := by
    have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - c 0) (planeProj 0) x :=
      (hasFDerivAt_plane_coord x 0).sub_const (c 0)
    simpa [pow_one, mul_assoc] using hs.pow 2
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 - c 1) ^ 2)
      ((2 * (x 1 - c 1)) • planeProj 1) x := by
    have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - c 1) (planeProj 1) x :=
      (hasFDerivAt_plane_coord x 1).sub_const (c 1)
    simpa [pow_one, mul_assoc] using hs.pow 2
  have hsum := (h0.add h1).add_const (ε ^ 2)
  have hclm : (2 : ℝ) • innerSL ℝ (x - c) =
      (2 * (x 0 - c 0)) • planeProj 0 + (2 * (x 1 - c 1)) • planeProj 1 := by
    ext h
    simp only [smul_apply, add_apply, innerSL_apply_apply, planeProj_apply, smul_eq_mul]
    rw [plane_inner_eq]
    simp only [PiLp.sub_apply]
    ring
  rw [hclm]
  exact hsum

private lemma hasFDerivAt_rotletField (c : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (rotletField c Γ ε)
      (rotletProfile Γ ε (rotletU c ε x) • rot90CLM +
        ((Γ * (-6 * rotletU c ε x + 5 * ε ^ 2) /
          (2 * rotletU c ε x ^ 3 * Real.sqrt (rotletU c ε x))) •
          ((2 : ℝ) • innerSL ℝ (x - c))).smulRight (rot90CLM (x - c))) x := by
  have heq : rotletField c Γ ε =
      fun y ↦ rotletProfile Γ ε (rotletU c ε y) • rot90CLM (y - c) :=
    funext (rotletField_eq_smul c Γ ε)
  rw [heq]
  have hprof := (hasDerivAt_rotletProfile Γ ε (rotlet_u_pos c hε x)).comp_hasFDerivAt x
    (hasFDerivAt_rotletU c ε x)
  have horth : HasFDerivAt (fun y ↦ rot90CLM (y - c)) rot90CLM x := by
    have h0 : (fun y ↦ rot90CLM (y - c)) = fun y ↦ rot90CLM y - rot90CLM c := by
      funext y; exact map_sub rot90CLM y c
    rw [h0]
    exact rot90CLM.hasFDerivAt.sub_const (rot90CLM c)
  exact hprof.smul horth

private lemma fderiv_rotletField_apply (c : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (x h : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (rotletField c Γ ε) x h =
      rotletProfile Γ ε (rotletU c ε x) • rot90CLM h +
        ((Γ * (-6 * rotletU c ε x + 5 * ε ^ 2) /
          (2 * rotletU c ε x ^ 3 * Real.sqrt (rotletU c ε x))) *
          (2 * ⟪x - c, h⟫_ℝ)) • rot90CLM (x - c) := by
  rw [(hasFDerivAt_rotletField c Γ hε x).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul]

/-- A regularized rotlet vector field is divergence-free when `ε ≠ 0`. -/
theorem div_rotletField_eq_zero (c : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2, fderiv ℝ (fun y ↦ rotletField c Γ ε y i) x (EuclideanSpace.single i 1) = 0 := by
  have hd : DifferentiableAt ℝ (rotletField c Γ ε) x :=
    (hasFDerivAt_rotletField c Γ hε x).differentiableAt
  have hcomp (i : Fin 2) :
      fderiv ℝ (fun y ↦ rotletField c Γ ε y i) x (EuclideanSpace.single i 1) =
        fderiv ℝ (rotletField c Γ ε) x (EuclideanSpace.single i 1) i := by
    have hc : HasFDerivAt (fun y ↦ rotletField c Γ ε y i)
        ((planeProj i).comp (fderiv ℝ (rotletField c Γ ε) x)) x :=
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (rotletField c Γ ε x) i).comp x hd.hasFDerivAt
    rw [hc.fderiv]
    rfl
  rw [Fin.sum_univ_two, hcomp 0, hcomp 1, fderiv_rotletField_apply c Γ hε,
    fderiv_rotletField_apply c Γ hε]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90CLM_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.sub_apply]
  rw [plane_inner_eq, plane_inner_eq]
  simp only [PiLp.sub_apply, PiLp.single_apply, Fin.isValue]
  norm_num
  ring

/-- A two-rotlet vector field is divergence-free when `ε ≠ 0`. -/
theorem div_twoRotletField_eq_zero (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (Γ₁ Γ₂ : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2, fderiv ℝ (fun y ↦ twoRotletField c₁ c₂ Γ₁ Γ₂ ε y i) x
        (EuclideanSpace.single i 1) = 0 := by
  have hd₁ : DifferentiableAt ℝ (rotletField c₁ Γ₁ ε) x :=
    (hasFDerivAt_rotletField c₁ Γ₁ hε x).differentiableAt
  have hd₂ : DifferentiableAt ℝ (rotletField c₂ Γ₂ ε) x :=
    (hasFDerivAt_rotletField c₂ Γ₂ hε x).differentiableAt
  have hsum : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ twoRotletField c₁ c₂ Γ₁ Γ₂ ε y i) x (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y ↦ rotletField c₁ Γ₁ ε y i) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ rotletField c₂ Γ₂ ε y i) x (EuclideanSpace.single i 1) := by
    intro i
    have hc₁ : DifferentiableAt ℝ (fun y ↦ rotletField c₁ Γ₁ ε y i) x :=
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (rotletField c₁ Γ₁ ε x) i).comp x
        hd₁.hasFDerivAt).differentiableAt
    have hc₂ : DifferentiableAt ℝ (fun y ↦ rotletField c₂ Γ₂ ε y i) x :=
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (rotletField c₂ Γ₂ ε x) i).comp x
        hd₂.hasFDerivAt).differentiableAt
    have hsum_fd : HasFDerivAt (fun y ↦ twoRotletField c₁ c₂ Γ₁ Γ₂ ε y i)
        (fderiv ℝ (fun y ↦ rotletField c₁ Γ₁ ε y i) x +
          fderiv ℝ (fun y ↦ rotletField c₂ Γ₂ ε y i) x) x :=
      hc₁.hasFDerivAt.add hc₂.hasFDerivAt
    rw [hsum_fd.fderiv, add_apply]
  simp_rw [hsum, Finset.sum_add_distrib, div_rotletField_eq_zero c₁ Γ₁ hε x,
    div_rotletField_eq_zero c₂ Γ₂ hε x, add_zero]

/-- The paper's canonical two-rotlet vector field is divergence-free when `ε ≠ 0`. -/
theorem div_paperTwoRotletField_eq_zero {ε : ℝ} (hε : ε ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2, fderiv ℝ (fun y ↦ paperTwoRotletField ε y i) x (EuclideanSpace.single i 1) = 0 :=
  div_twoRotletField_eq_zero _ _ 1 1 hε x

private lemma norm_fderiv_rotletField_le (c : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (rotletField c Γ ε) x‖ ≤ 8 * |Γ| / |ε| ^ 3 := by
  set u := rotletU c ε x
  set rSq := (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2
  have hu_eq : u = rSq + ε ^ 2 := rfl
  have hrSq_nonneg : 0 ≤ rSq := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have hu_pos : 0 < u := rotlet_u_pos c hε x
  have hε_abs : 0 < |ε| := abs_pos.mpr hε
  have hε_sq_le : ε ^ 2 ≤ u := by linarith [hu_eq, hrSq_nonneg]
  have hsqrt_ge : |ε| ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq hε_abs.le, ← sq_abs]
    exact Real.sqrt_le_sqrt (by simpa [sq_abs] using hε_sq_le)
  have hu32_ge : |ε| ^ 3 ≤ u * Real.sqrt u := by
    have h1 : |ε| ^ 2 ≤ u := by simpa [sq_abs] using hε_sq_le
    calc |ε| ^ 3 = |ε| ^ 2 * |ε| := by ring
      _ ≤ u * Real.sqrt u := mul_le_mul h1 hsqrt_ge hε_abs.le hu_pos.le
  have hC_nonneg : 0 ≤ 8 * |Γ| / |ε| ^ 3 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nonneg fun h ↦ ?_
  rw [fderiv_rotletField_apply c Γ hε]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, rot90CLM_norm, rot90CLM_norm, Real.norm_eq_abs, Real.norm_eq_abs]
  have hprof_bound : |rotletProfile Γ ε u| ≤ 2 * |Γ| / |ε| ^ 3 := by
    unfold rotletProfile
    have hnum_le : |2 * u - ε ^ 2| ≤ 2 * u := by
      have hpos_num : 0 ≤ 2 * u - ε ^ 2 := by linarith [hu_eq, hrSq_nonneg]
      rw [abs_of_nonneg hpos_num]
      linarith [hε2_pos]
    have hden_pos : 0 < u ^ 2 * Real.sqrt u := mul_pos (sq_pos_of_pos hu_pos)
      (Real.sqrt_pos.mpr hu_pos)
    rw [abs_div, abs_of_pos hden_pos, abs_mul]
    calc |Γ| * |2 * u - ε ^ 2| / (u ^ 2 * Real.sqrt u)
        ≤ |Γ| * (2 * u) / (u ^ 2 * Real.sqrt u) := by gcongr
      _ = 2 * |Γ| / (u * Real.sqrt u) := by
          field_simp [hu_pos.ne', (Real.sqrt_pos.mpr hu_pos).ne']
      _ ≤ 2 * |Γ| / |ε| ^ 3 := by gcongr
  have hgrad_bound :
      |Γ * (-6 * u + 5 * ε ^ 2) / (2 * u ^ 3 * Real.sqrt u) * (2 * ⟪x - c, h⟫_ℝ)| *
          ‖x - c‖ ≤ (6 * |Γ| / |ε| ^ 3) * ‖h‖ := by
    have hinner : |⟪x - c, h⟫_ℝ| ≤ ‖x - c‖ * ‖h‖ := abs_real_inner_le_norm (x - c) h
    have hnorm_sq : ‖x - c‖ ^ 2 = rSq := by rw [plane_norm_sq]; rfl
    have hden_pos : 0 < 2 * u ^ 3 * Real.sqrt u := by positivity
    have hlin : |-6 * u + 5 * ε ^ 2| ≤ 6 * u := by
      have hneg : -6 * u + 5 * ε ^ 2 ≤ 0 := by linarith [hu_eq, hrSq_nonneg]
      rw [abs_of_nonpos hneg]
      linarith [hε2_pos]
    rw [abs_mul, abs_div, abs_of_pos hden_pos, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hrSq_le : rSq ≤ u := by linarith [hu_eq, hε2_pos]
    calc (|Γ| * |-6 * u + 5 * ε ^ 2| / (2 * u ^ 3 * Real.sqrt u)) * (2 * |⟪x - c, h⟫_ℝ|) *
          ‖x - c‖
        ≤ (|Γ| * (6 * u) / (2 * u ^ 3 * Real.sqrt u)) * (2 * (‖x - c‖ * ‖h‖)) * ‖x - c‖ := by
          gcongr
      _ = 6 * |Γ| * (u * ‖x - c‖ ^ 2) / (u ^ 3 * Real.sqrt u) * ‖h‖ := by
          field_simp [hu_pos.ne', (Real.sqrt_pos.mpr hu_pos).ne']
      _ = 6 * |Γ| * rSq / (u ^ 2 * Real.sqrt u) * ‖h‖ := by
          rw [hnorm_sq]
          field_simp [hu_pos.ne', (Real.sqrt_pos.mpr hu_pos).ne']
      _ ≤ 6 * |Γ| * u / (u ^ 2 * Real.sqrt u) * ‖h‖ := by gcongr
      _ = 6 * |Γ| / (u * Real.sqrt u) * ‖h‖ := by
          field_simp [hu_pos.ne', (Real.sqrt_pos.mpr hu_pos).ne']
      _ ≤ 6 * |Γ| / |ε| ^ 3 * ‖h‖ := by gcongr
  calc |rotletProfile Γ ε u| * ‖h‖ +
        |Γ * (-6 * u + 5 * ε ^ 2) / (2 * u ^ 3 * Real.sqrt u) * (2 * ⟪x - c, h⟫_ℝ)| * ‖x - c‖
      ≤ 2 * |Γ| / |ε| ^ 3 * ‖h‖ + 6 * |Γ| / |ε| ^ 3 * ‖h‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hprof_bound (norm_nonneg h)) hgrad_bound
    _ = 8 * |Γ| / |ε| ^ 3 * ‖h‖ := by ring

/-- Explicit global Lipschitz bound for a single regularized rotlet vector field (`ε ≠ 0`). -/
theorem lipschitzWith_rotletField_const (c : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) : LipschitzWith (8 * |Γ| / |ε| ^ 3).toNNReal (rotletField c Γ ε) := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((contDiff_rotletField c Γ hε).differentiable (by simp)) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
  exact norm_fderiv_rotletField_le c Γ hε x

/-- Existence of a global Lipschitz constant for a regularized rotlet field (`ε ≠ 0`). -/
theorem lipschitzWith_rotletField (c : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ∃ K : ℝ≥0, LipschitzWith K (rotletField c Γ ε) :=
  ⟨_, lipschitzWith_rotletField_const c Γ hε⟩

/-- Existence of a global Lipschitz constant for a two-rotlet field (`ε ≠ 0`). -/
theorem lipschitzWith_twoRotletField (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (Γ₁ Γ₂ : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) : ∃ K : ℝ≥0, LipschitzWith K (twoRotletField c₁ c₂ Γ₁ Γ₂ ε) :=
  ⟨_, (lipschitzWith_rotletField_const c₁ Γ₁ hε).add (lipschitzWith_rotletField_const c₂ Γ₂ hε)⟩

/-- Existence of a global Lipschitz constant for `paperTwoRotletField` (`ε ≠ 0`). -/
theorem lipschitzWith_paperTwoRotletField {ε : ℝ} (hε : ε ≠ 0) :
    ∃ K : ℝ≥0, LipschitzWith K (paperTwoRotletField ε) :=
  lipschitzWith_twoRotletField _ _ 1 1 hε

/-- Global flow generated by a single regularized rotlet field when `ε ≠ 0`. -/
def rotletFlow (c : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.flowOfLipschitz (rotletField c Γ ε) (lipschitzWith_rotletField_const c Γ hε)

/-- Global flow generated by a two-rotlet field when `ε ≠ 0`. -/
def twoRotletFlow (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (Γ₁ Γ₂ : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) : Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.flowOfLipschitz (twoRotletField c₁ c₂ Γ₁ Γ₂ ε)
    (lipschitzWith_twoRotletField c₁ c₂ Γ₁ Γ₂ hε).choose_spec

theorem contDiff_rotletFlow (c : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (n : ℕ) : ContDiff ℝ (n + 1) (Function.uncurry (rotletFlow c Γ hε)) :=
  TauCeti.contDiff_flowOfLipschitz n _ _ ((contDiff_rotletField c Γ hε).of_le le_top)

theorem hasDerivAt_rotletFlow (c : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ rotletFlow c Γ hε s x) (rotletField c Γ ε (rotletFlow c Γ hε t x)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_rotletField_const c Γ hε) x t

/-- Two distinct nonzero regularized rotlet vector fields do not commute under the Lie bracket. -/
theorem lieBracket_rotletField_ne_zero {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hc : c₁ ≠ c₂)
    {Γ₁ Γ₂ ε : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0) (hε : ε ≠ 0) :
    VectorField.lieBracket ℝ (rotletField c₁ Γ₁ ε) (rotletField c₂ Γ₂ ε) ≠ 0 := by
  intro hzero
  have hval := congrFun hzero c₁
  simp only [VectorField.lieBracket_eq, Pi.zero_apply, rotletField_center c₁ Γ₁ hε, map_zero,
    zero_sub, neg_eq_zero] at hval
  have hf : fderiv ℝ (rotletField c₁ Γ₁ ε) c₁ (rotletField c₂ Γ₂ ε c₁) =
      rotletProfile Γ₁ ε (ε ^ 2) • rot90CLM (rotletField c₂ Γ₂ ε c₁) := by
    rw [fderiv_rotletField_apply c₁ Γ₁ hε c₁]
    simp [rotletU]
  rw [hf] at hval
  have hprof : rotletProfile Γ₁ ε (ε ^ 2) ≠ 0 := by
    unfold rotletProfile
    have hnum : Γ₁ * (2 * ε ^ 2 - ε ^ 2) ≠ 0 := by
      rw [show 2 * ε ^ 2 - ε ^ 2 = ε ^ 2 by ring]
      exact mul_ne_zero hΓ₁ (pow_ne_zero 2 hε)
    have hden : (ε ^ 2) ^ 2 * Real.sqrt (ε ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 2 hε))
        (Real.sqrt_ne_zero'.mpr (sq_pos_of_ne_zero hε))
    exact div_ne_zero hnum hden
  have hrot : rot90CLM (rotletField c₂ Γ₂ ε c₁) = 0 :=
    (smul_eq_zero.mp hval).resolve_left hprof
  have hw0 : rotletField c₂ Γ₂ ε c₁ = 0 := by
    apply rot90CLM_injective
    simpa [map_zero] using hrot
  have hdiff : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
  have hrSq : 0 < (c₁ 0 - c₂ 0) ^ 2 + (c₁ 1 - c₂ 1) ^ 2 := by
    have hpos : 0 < ‖c₁ - c₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdiff)
    rwa [plane_norm_sq] at hpos
  have hw_eq : rotletField c₂ Γ₂ ε c₁ =
      rotletProfile Γ₂ ε (rotletU c₂ ε c₁) • rot90CLM (c₁ - c₂) :=
    rotletField_eq_smul c₂ Γ₂ ε c₁
  rw [hw_eq] at hw0
  have hprof₂ : rotletProfile Γ₂ ε (rotletU c₂ ε c₁) ≠ 0 := by
    unfold rotletProfile rotletU
    have hnum : 0 < 2 * ((c₁ 0 - c₂ 0) ^ 2 + (c₁ 1 - c₂ 1) ^ 2 + ε ^ 2) - ε ^ 2 := by
      linarith [sq_pos_of_ne_zero hε]
    have hden : ((c₁ 0 - c₂ 0) ^ 2 + (c₁ 1 - c₂ 1) ^ 2 + ε ^ 2) ^ 2 *
        Real.sqrt ((c₁ 0 - c₂ 0) ^ 2 + (c₁ 1 - c₂ 1) ^ 2 + ε ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (rotlet_u_pos c₂ hε c₁).ne')
        (Real.sqrt_ne_zero'.mpr (rotlet_u_pos c₂ hε c₁))
    exact div_ne_zero (mul_ne_zero hΓ₂ hnum.ne') hden
  have hrot₂ : rot90CLM (c₁ - c₂) = 0 := (smul_eq_zero.mp hw0).resolve_left hprof₂
  exact hdiff (rot90CLM_injective (by simpa [map_zero] using hrot₂))

/-- The flows of two distinct nonzero regularized rotlets do not commute. -/
theorem rotletFlows_not_commute {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hc : c₁ ≠ c₂)
    {Γ₁ Γ₂ ε : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0) (hε : ε ≠ 0) :
    ¬ ∀ s t x, rotletFlow c₁ Γ₁ hε s (rotletFlow c₂ Γ₂ hε t x) =
      rotletFlow c₂ Γ₂ hε t (rotletFlow c₁ Γ₁ hε s x) := by
  have hcd₁ : ContDiff ℝ 1 (rotletField c₁ Γ₁ ε) :=
    (contDiff_rotletField c₁ Γ₁ hε).of_le le_top
  have hd₂ : Differentiable ℝ (rotletField c₂ Γ₂ ε) :=
    (contDiff_rotletField c₂ Γ₂ hε).differentiable (by simp)
  dsimp only [rotletFlow]
  rw [← TauCeti.lieBracket_eq_zero_iff_flowOfLipschitz_comm
    (lipschitzWith_rotletField_const c₁ Γ₁ hε) hcd₁
    (lipschitzWith_rotletField_const c₂ Γ₂ hε) hd₂]
  exact lieBracket_rotletField_ne_zero hc hΓ₁ hΓ₂ hε

/-! ### Section 4.2: Perturbed simple pendulum -/

/-- Simple pendulum vector field with parameter `p`. -/
def pendulumField (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, -(p ^ 2) * Real.sin (x 0)]

/-- First-order parameter-perturbation field for the simple pendulum around `p₀` with
perturbation `ε`. -/
def pendulumPertField (p₀ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, -2 * ε * p₀ * Real.sin (x 0)]

@[simp, grind =]
theorem pendulumField_apply_zero (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumField p x 0 = x 1 :=
  rfl

@[simp, grind =]
theorem pendulumField_apply_one (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumField p x 1 = -(p ^ 2) * Real.sin (x 0) :=
  rfl

@[simp, grind =]
theorem pendulumPertField_apply_zero (p₀ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumPertField p₀ ε x 0 = 0 :=
  rfl

@[simp, grind =]
theorem pendulumPertField_apply_one (p₀ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumPertField p₀ ε x 1 = -2 * ε * p₀ * Real.sin (x 0) :=
  rfl

theorem pendulumPertField_smul (p₀ ε : ℝ) :
    pendulumPertField p₀ ε = ε • pendulumPertField p₀ 1 := by
  funext x
  rw [plane_ext_iff]
  simp only [pendulumPertField_apply_zero, pendulumPertField_apply_one, Pi.smul_apply,
    PiLp.smul_apply, smul_eq_mul, mul_zero, true_and]
  ring

/-- Smoothness (`C^∞`) of the pendulum vector field. -/
theorem contDiff_pendulumField (p : ℝ) : ContDiff ℝ ⊤ (pendulumField p) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · exact contDiff_plane_coord 1
  · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_plane_coord 0))

/-- Smoothness (`C^∞`) of the pendulum parameter-perturbation vector field. -/
theorem contDiff_pendulumPertField (p₀ ε : ℝ) : ContDiff ℝ ⊤ (pendulumPertField p₀ ε) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_plane_coord 0))

/-- The pendulum vector field is divergence-free. -/
theorem div_pendulumField_eq_zero (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2, fderiv ℝ (fun y ↦ pendulumField p y i) x (EuclideanSpace.single i 1) = 0 := by
  have h₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ pendulumField p y 0) (planeProj 1) x :=
    hasFDerivAt_plane_coord x 1
  have h₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ pendulumField p y 1)
      (-(p ^ 2) • (Real.cos (x 0) • planeProj 0)) x :=
    (hasFDerivAt_sin_coord x 0).const_mul (-(p ^ 2))
  rw [div_fin2_eq h₀ h₁]
  simp [planeProj_apply]

/-- The pendulum perturbation vector field is divergence-free. -/
theorem div_pendulumPertField_eq_zero (p₀ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2, fderiv ℝ (fun y ↦ pendulumPertField p₀ ε y i) x
        (EuclideanSpace.single i 1) = 0 := by
  have h₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ pendulumPertField p₀ ε y 0) 0 x :=
    hasFDerivAt_zero_plane x
  have h₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ pendulumPertField p₀ ε y 1)
      ((-2 * ε * p₀) • (Real.cos (x 0) • planeProj 0)) x :=
    (hasFDerivAt_sin_coord x 0).const_mul (-2 * ε * p₀)
  rw [div_fin2_eq h₀ h₁]
  simp [planeProj_apply]

/-- Explicit global Lipschitz constant `(max 1 (p ^ 2)).toNNReal` for `pendulumField p`. -/
theorem lipschitzWith_pendulumField (p : ℝ) :
    LipschitzWith (max 1 (p ^ 2)).toNNReal (pendulumField p) := by
  set M : ℝ := max 1 (p ^ 2)
  have hM_ge1 : 1 ≤ M := le_max_left 1 (p ^ 2)
  have hM_gep : p ^ 2 ≤ M := le_max_right 1 (p ^ 2)
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one hM_ge1
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal M hM_nonneg]
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg hM_nonneg dist_nonneg)]
  rw [plane_dist_sq, mul_pow, plane_dist_sq]
  simp only [pendulumField_apply_zero, pendulumField_apply_one]
  have hsin : (Real.sin (x 0) - Real.sin (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
    rw [← sq_abs (Real.sin (x 0) - Real.sin (y 0)), ← sq_abs (x 0 - y 0)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (x 0) - Real.sin (y 0)),
      Real.abs_sin_sub_sin_le (x 0) (y 0)]) (Real.abs_sin_sub_sin_le (x 0) (y 0))
  have h1 : (x 1 - y 1) ^ 2 ≤ M ^ 2 * (x 1 - y 1) ^ 2 := by
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    exact le_mul_of_one_le_left (sq_nonneg _) hM2
  have h2 : (-(p ^ 2) * Real.sin (x 0) - -(p ^ 2) * Real.sin (y 0)) ^ 2 ≤
      M ^ 2 * (x 0 - y 0) ^ 2 := by
    have heq : (-(p ^ 2) * Real.sin (x 0) - -(p ^ 2) * Real.sin (y 0)) ^ 2 =
        (p ^ 2) ^ 2 * (Real.sin (x 0) - Real.sin (y 0)) ^ 2 := by ring
    have hp2 : (p ^ 2) ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [sq_nonneg p]) hM_gep
    rw [heq]
    calc (p ^ 2) ^ 2 * (Real.sin (x 0) - Real.sin (y 0)) ^ 2
        ≤ M ^ 2 * (Real.sin (x 0) - Real.sin (y 0)) ^ 2 :=
          mul_le_mul_of_nonneg_right hp2 (sq_nonneg _)
      _ ≤ M ^ 2 * (x 0 - y 0) ^ 2 :=
          mul_le_mul_of_nonneg_left hsin (sq_nonneg M)
  linarith

/-- Explicit global Lipschitz constant `(2 * |ε * p₀|).toNNReal` for `pendulumPertField p₀ ε`. -/
theorem lipschitzWith_pendulumPertField (p₀ ε : ℝ) :
    LipschitzWith (2 * |ε * p₀|).toNNReal (pendulumPertField p₀ ε) := by
  set M : ℝ := 2 * |ε * p₀|
  have hM_nonneg : 0 ≤ M := by positivity
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal M hM_nonneg]
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg hM_nonneg dist_nonneg)]
  rw [plane_dist_sq, mul_pow, plane_dist_sq]
  simp only [pendulumPertField_apply_zero, pendulumPertField_apply_one, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  have heq : (-2 * ε * p₀ * Real.sin (x 0) - -2 * ε * p₀ * Real.sin (y 0)) ^ 2 =
      M ^ 2 * (Real.sin (x 0) - Real.sin (y 0)) ^ 2 := by
    simp only [M, mul_pow, sq_abs]
    ring
  have hsin : (Real.sin (x 0) - Real.sin (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
    rw [← sq_abs (Real.sin (x 0) - Real.sin (y 0)), ← sq_abs (x 0 - y 0)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (x 0) - Real.sin (y 0)),
      Real.abs_sin_sub_sin_le (x 0) (y 0)]) (Real.abs_sin_sub_sin_le (x 0) (y 0))
  rw [heq]
  calc M ^ 2 * (Real.sin (x 0) - Real.sin (y 0)) ^ 2
      ≤ M ^ 2 * (x 0 - y 0) ^ 2 := mul_le_mul_of_nonneg_left hsin (sq_nonneg M)
    _ ≤ M ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg M)

/-- Parameter derivative of `pendulumField p x` with respect to `p` at `p₀`. -/
theorem hasDerivAt_pendulumField_param (p₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun p ↦ pendulumField p x) (pendulumPertField p₀ 1 x) p₀ := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ x 1) 0 p₀ := hasDerivAt_const p₀ (x 1)
  have h1 : HasDerivAt (fun p : ℝ ↦ -(p ^ 2) * Real.sin (x 0))
      (-2 * 1 * p₀ * Real.sin (x 0)) p₀ := by
    have hsq := ((hasDerivAt_pow 2 p₀).neg).mul_const (Real.sin (x 0))
    convert hsq using 1
    ring
  have hpi : HasDerivAt (fun p ↦ ![x 1, -(p ^ 2) * Real.sin (x 0)])
      ![0, -2 * 1 * p₀ * Real.sin (x 0)] p₀ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt).comp_hasDerivAt p₀ hpi

/-- Second-order Taylor remainder bound for linear parameter approximation of `pendulumField`. -/
theorem norm_pendulumField_sub_pert_le (p₀ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖pendulumField (p₀ + ε) x - (pendulumField p₀ x + pendulumPertField p₀ ε x)‖ ≤ ε ^ 2 := by
  have hdiff : pendulumField (p₀ + ε) x - (pendulumField p₀ x + pendulumPertField p₀ ε x) =
      WithLp.toLp 2 ![0, -(ε ^ 2) * Real.sin (x 0)] := by
    rw [plane_ext_iff]
    simp only [PiLp.sub_apply, PiLp.add_apply, pendulumField_apply_zero,
      pendulumPertField_apply_zero, pendulumField_apply_one, pendulumPertField_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by ring, by ring⟩
  rw [hdiff, ← sq_le_sq₀ (norm_nonneg _) (sq_nonneg ε), plane_norm_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  have hsin : Real.sin (x 0) ^ 2 ≤ 1 := by
    have h1 := Real.abs_sin_le_one (x 0)
    rw [← sq_abs (Real.sin (x 0))]
    nlinarith [abs_nonneg (Real.sin (x 0))]
  calc (-(ε ^ 2) * Real.sin (x 0)) ^ 2 = (ε ^ 2) ^ 2 * Real.sin (x 0) ^ 2 := by ring
    _ ≤ (ε ^ 2) ^ 2 * 1 := mul_le_mul_of_nonneg_left hsin (sq_nonneg _)
    _ = (ε ^ 2) ^ 2 := mul_one _

/-- Global flow of the simple pendulum vector field. -/
def pendulumFlow (p : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.flowOfLipschitz (pendulumField p) (lipschitzWith_pendulumField p)

/-- Global flow of the pendulum perturbation vector field. -/
def pendulumPertFlow (p₀ ε : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.flowOfLipschitz (pendulumPertField p₀ ε) (lipschitzWith_pendulumPertField p₀ ε)

theorem contDiff_pendulumFlow (p : ℝ) (n : ℕ) :
    ContDiff ℝ (n + 1) (Function.uncurry (pendulumFlow p)) :=
  TauCeti.contDiff_flowOfLipschitz n _ _ ((contDiff_pendulumField p).of_le le_top)

theorem contDiff_pendulumPertFlow (p₀ ε : ℝ) (n : ℕ) :
    ContDiff ℝ (n + 1) (Function.uncurry (pendulumPertFlow p₀ ε)) :=
  TauCeti.contDiff_flowOfLipschitz n _ _ ((contDiff_pendulumPertField p₀ ε).of_le le_top)

theorem hasDerivAt_pendulumFlow (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ pendulumFlow p s x) (pendulumField p (pendulumFlow p t x)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_pendulumField p) x t

theorem hasDerivAt_pendulumPertFlow (p₀ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ pendulumPertFlow p₀ ε s x)
      (pendulumPertField p₀ ε (pendulumPertFlow p₀ ε t x)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_pendulumPertField p₀ ε) x t

/-- The nominal pendulum field and its parameter-perturbation field have nonzero Lie bracket when
`p₀ ≠ 0` and `ε ≠ 0`. -/
theorem lieBracket_pendulum_ne_zero {p₀ ε : ℝ} (hp₀ : p₀ ≠ 0) (hε : ε ≠ 0) :
    VectorField.lieBracket ℝ (pendulumField p₀) (pendulumPertField p₀ ε) ≠ 0 := by
  intro hzero
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hval := congrFun hzero x₀
  simp only [VectorField.lieBracket_eq, Pi.zero_apply] at hval
  have hpert0 : pendulumPertField p₀ ε x₀ = 0 := by
    rw [plane_ext_iff]
    simp [pendulumPertField, x₀]
  have hpend0 : pendulumField p₀ x₀ = EuclideanSpace.single 0 1 := by
    rw [plane_ext_iff]
    simp [pendulumField, x₀]
  rw [hpert0, map_zero, sub_zero, hpend0] at hval
  have hf0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ pendulumPertField p₀ ε y 0)
      x₀ :=
    differentiableAt_const _
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ pendulumPertField p₀ ε y 1)
      ((-2 * ε * p₀) • (Real.cos (x₀ 0) • planeProj 0)) x₀ :=
    (hasFDerivAt_sin_coord x₀ 0).const_mul (-2 * ε * p₀)
  have hpert_eq : pendulumPertField p₀ ε =
      fun y ↦ WithLp.toLp 2 ![pendulumPertField p₀ ε y 0, pendulumPertField p₀ ε y 1] := by
    funext y
    rw [plane_ext_iff]
    simp
  have hcomp1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hval
  rw [hpert_eq, fderiv_toLp_fin2_apply hf0 hf1.differentiableAt, hf1.fderiv] at hcomp1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_apply, planeProj_apply,
    PiLp.single_apply, ↓reduceIte, smul_eq_mul, PiLp.zero_apply, x₀, Matrix.cons_val_zero,
    Real.cos_zero, mul_one] at hcomp1
  have hne : -2 * ε * p₀ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hε) hp₀
  exact hne hcomp1

/-- The nominal pendulum flow and perturbation flow do not commute when `p₀ ≠ 0` and `ε ≠ 0`. -/
theorem pendulumFlows_not_commute {p₀ ε : ℝ} (hp₀ : p₀ ≠ 0) (hε : ε ≠ 0) :
    ¬ ∀ s t x, pendulumFlow p₀ s (pendulumPertFlow p₀ ε t x) =
      pendulumPertFlow p₀ ε t (pendulumFlow p₀ s x) := by
  have hcd : ContDiff ℝ 1 (pendulumField p₀) :=
    (contDiff_pendulumField p₀).of_le le_top
  have hd : Differentiable ℝ (pendulumPertField p₀ ε) :=
    (contDiff_pendulumPertField p₀ ε).differentiable (by simp)
  dsimp only [pendulumFlow, pendulumPertFlow]
  rw [← TauCeti.lieBracket_eq_zero_iff_flowOfLipschitz_comm
    (lipschitzWith_pendulumField p₀) hcd (lipschitzWith_pendulumPertField p₀ ε) hd]
  exact lieBracket_pendulum_ne_zero hp₀ hε

/-! ### Section 4.2: Duffing oscillator -/

/-- Duffing oscillator vector field with parameter `p`. -/
def duffingField (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, x 0 + p * (x 0) ^ 3]

/-- Cubic perturbation field for the Duffing oscillator with parameter increment `ε`. -/
def duffingPertField (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, ε * (x 0) ^ 3]

@[simp, grind =]
theorem duffingField_apply_zero (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    duffingField p x 0 = x 1 :=
  rfl

@[simp, grind =]
theorem duffingField_apply_one (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    duffingField p x 1 = x 0 + p * (x 0) ^ 3 :=
  rfl

@[simp, grind =]
theorem duffingPertField_apply_zero (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    duffingPertField ε x 0 = 0 :=
  rfl

@[simp, grind =]
theorem duffingPertField_apply_one (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    duffingPertField ε x 1 = ε * (x 0) ^ 3 :=
  rfl

/-- Exact additive decomposition `duffingField (p₀ + ε) = duffingField p₀ + duffingPertField ε`. -/
theorem duffingField_add (p₀ ε : ℝ) :
    duffingField (p₀ + ε) = duffingField p₀ + duffingPertField ε := by
  funext x
  rw [plane_ext_iff]
  simp only [duffingField_apply_zero, duffingField_apply_one, Pi.add_apply, PiLp.add_apply,
    duffingPertField_apply_zero, duffingPertField_apply_one, add_zero, true_and]
  ring

/-- Smoothness (`C^∞`) of the Duffing oscillator vector field. -/
theorem contDiff_duffingField (p : ℝ) : ContDiff ℝ ⊤ (duffingField p) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · exact contDiff_plane_coord 1
  · exact (contDiff_plane_coord 0).add (contDiff_const.mul ((contDiff_plane_coord 0).pow 3))

/-- Smoothness (`C^∞`) of the Duffing perturbation vector field. -/
theorem contDiff_duffingPertField (ε : ℝ) : ContDiff ℝ ⊤ (duffingPertField ε) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.mul ((contDiff_plane_coord 0).pow 3)

/-- The Duffing vector field is divergence-free. -/
theorem div_duffingField_eq_zero (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2, fderiv ℝ (fun y ↦ duffingField p y i) x (EuclideanSpace.single i 1) = 0 := by
  have h₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ duffingField p y 0) (planeProj 1) x :=
    hasFDerivAt_plane_coord x 1
  have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 3)
      ((3 * (x 0) ^ 2) • planeProj 0) x := by
    simpa [Nat.add_one_sub_one] using (hasFDerivAt_plane_coord x 0).pow 3
  have h₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ duffingField p y 1)
      (planeProj 0 + p • ((3 * (x 0) ^ 2) • planeProj 0)) x :=
    (hasFDerivAt_plane_coord x 0).add (hpow.const_mul p)
  rw [div_fin2_eq h₀ h₁]
  simp [planeProj_apply]

/-- The Duffing perturbation vector field is divergence-free. -/
theorem div_duffingPertField_eq_zero (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 2, fderiv ℝ (fun y ↦ duffingPertField ε y i) x (EuclideanSpace.single i 1) = 0 := by
  have h₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ duffingPertField ε y 0) 0 x :=
    hasFDerivAt_zero_plane x
  have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 3)
      ((3 * (x 0) ^ 2) • planeProj 0) x := by
    simpa [Nat.add_one_sub_one] using (hasFDerivAt_plane_coord x 0).pow 3
  have h₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ duffingPertField ε y 1)
      (ε • ((3 * (x 0) ^ 2) • planeProj 0)) x :=
    hpow.const_mul ε
  rw [div_fin2_eq h₀ h₁]
  simp [planeProj_apply]

private def swapCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i ↦ match i with
      | ⟨0, _⟩ => planeProj 1
      | ⟨1, _⟩ => planeProj 0)

private lemma swapCLM_eq_duffingField_zero :
    (swapCLM : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = duffingField 0 := by
  funext x
  rw [plane_ext_iff]
  simp [swapCLM, planeProj_apply]

/-- At nominal parameter `p₀ = 0`, `duffingField 0` is linear and `1`-Lipschitz. -/
theorem lipschitzWith_duffingField_zero : LipschitzWith 1 (duffingField 0) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, ← sq_le_sq₀ dist_nonneg dist_nonneg, plane_dist_sq, plane_dist_sq]
  simp [duffingField_apply_zero, duffingField_apply_one, add_comm]

@[simp]
theorem duffingField_zero_origin : duffingField 0 0 = 0 := by
  rw [plane_ext_iff]
  simp

private lemma fderiv_duffingField_zero_eq (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (duffingField 0) x = swapCLM := by
  rw [← swapCLM_eq_duffingField_zero, swapCLM.hasFDerivAt.fderiv]

/-- Saddle unstable eigenvector `(1, 1)` of `fderiv ℝ (duffingField 0) 0` with eigenvalue `+1`. -/
theorem fderiv_duffingField_zero_eigenvector_pos :
    fderiv ℝ (duffingField 0) 0 (WithLp.toLp 2 ![1, 1]) = (1 : ℝ) • WithLp.toLp 2 ![1, 1] := by
  rw [fderiv_duffingField_zero_eq, plane_ext_iff]
  simp [swapCLM, planeProj_apply]

/-- Saddle stable eigenvector `(1, -1)` of `fderiv ℝ (duffingField 0) 0` with eigenvalue `-1`. -/
theorem fderiv_duffingField_zero_eigenvector_neg :
    fderiv ℝ (duffingField 0) 0 (WithLp.toLp 2 ![1, -1]) =
      (-1 : ℝ) • WithLp.toLp 2 ![1, -1] := by
  rw [fderiv_duffingField_zero_eq, plane_ext_iff]
  simp [swapCLM, planeProj_apply]

theorem hasEigenvalue_one_fderiv_duffingField_zero :
    Module.End.HasEigenvalue
      (fderiv ℝ (duffingField 0) 0 :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) 1 := by
  have hne : WithLp.toLp 2 ![1, 1] ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at h0
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨by
    simpa [Module.End.mem_eigenspace_iff] using fderiv_duffingField_zero_eigenvector_pos, hne⟩

theorem hasEigenvalue_neg_one_fderiv_duffingField_zero :
    Module.End.HasEigenvalue
      (fderiv ℝ (duffingField 0) 0 :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (-1) := by
  have hne : WithLp.toLp 2 ![1, -1] ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at h0
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨by
    simpa [Module.End.mem_eigenspace_iff] using fderiv_duffingField_zero_eigenvector_neg, hne⟩

/-- Explicit global flow of `duffingField 0`: hyperbolic rotation
`t x ↦ (x 0 * cosh t + x 1 * sinh t, x 0 * sinh t + x 1 * cosh t)`. -/
def duffingNominalZeroFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun t x := WithLp.toLp 2
    ![x 0 * Real.cosh t + x 1 * Real.sinh t,
      x 0 * Real.sinh t + x 1 * Real.cosh t]
  cont' := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact ((planeProj 0).continuous.comp continuous_snd |>.mul
        (Real.continuous_cosh.comp continuous_fst)).add
        ((planeProj 1).continuous.comp continuous_snd |>.mul
          (Real.continuous_sinh.comp continuous_fst))
    · exact ((planeProj 0).continuous.comp continuous_snd |>.mul
        (Real.continuous_sinh.comp continuous_fst)).add
        ((planeProj 1).continuous.comp continuous_snd |>.mul
          (Real.continuous_cosh.comp continuous_fst))
  map_add' t₁ t₂ x := by
    rw [plane_ext_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.cosh_add, Real.sinh_add]
    exact ⟨by ring, by ring⟩
  map_zero' x := by
    rw [plane_ext_iff]
    simp

@[simp, grind =]
theorem duffingNominalZeroFlow_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    duffingNominalZeroFlow t x = WithLp.toLp 2
      ![x 0 * Real.cosh t + x 1 * Real.sinh t,
        x 0 * Real.sinh t + x 1 * Real.cosh t] :=
  rfl

/-- `duffingNominalZeroFlow` solves the nominal `p₀ = 0` Duffing ODE for all time. -/
theorem hasDerivAt_duffingNominalZeroFlow (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ duffingNominalZeroFlow s x)
      (duffingField 0 (duffingNominalZeroFlow t x)) t := by
  have h0 : HasDerivAt (fun s ↦ x 0 * Real.cosh s + x 1 * Real.sinh s)
      (x 0 * Real.sinh t + x 1 * Real.cosh t) t :=
    ((Real.hasDerivAt_cosh t).const_mul (x 0)).add ((Real.hasDerivAt_sinh t).const_mul (x 1))
  have h1 : HasDerivAt (fun s ↦ x 0 * Real.sinh s + x 1 * Real.cosh s)
      (x 0 * Real.cosh t + x 1 * Real.sinh t) t :=
    ((Real.hasDerivAt_sinh t).const_mul (x 0)).add ((Real.hasDerivAt_cosh t).const_mul (x 1))
  have hpi : HasDerivAt (fun s ↦ ![x 0 * Real.cosh s + x 1 * Real.sinh s,
      x 0 * Real.sinh s + x 1 * Real.cosh s])
      ![x 0 * Real.sinh t + x 1 * Real.cosh t,
        x 0 * Real.cosh t + x 1 * Real.sinh t] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
  convert ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt).comp_hasDerivAt t hpi using 1
  · funext s; rw [plane_ext_iff]; simp
  · rw [plane_ext_iff]; simp

theorem duffingNominalZeroFlow_eq_flowOfLipschitz :
    duffingNominalZeroFlow =
      TauCeti.flowOfLipschitz (duffingField 0) lipschitzWith_duffingField_zero :=
  Flow.ext fun t x ↦ by
    have h := TauCeti.eq_flowOfLipschitz lipschitzWith_duffingField_zero
      (hasDerivAt_duffingNominalZeroFlow x) t
    rwa [Flow.map_zero_apply] at h

/-- Joint `C^∞` smoothness of `duffingNominalZeroFlow` in time and state. -/
theorem contDiff_duffingNominalZeroFlow :
    ContDiff ℝ ⊤ (Function.uncurry duffingNominalZeroFlow) := by
  change ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ duffingNominalZeroFlow p.1 p.2)
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · exact (((contDiff_plane_coord 0).comp contDiff_snd).mul
        (Real.contDiff_cosh.comp contDiff_fst)).add
      (((contDiff_plane_coord 1).comp contDiff_snd).mul (Real.contDiff_sinh.comp contDiff_fst))
  · exact (((contDiff_plane_coord 0).comp contDiff_snd).mul
        (Real.contDiff_sinh.comp contDiff_fst)).add
      (((contDiff_plane_coord 1).comp contDiff_snd).mul (Real.contDiff_cosh.comp contDiff_fst))

/-- Every time map of `duffingNominalZeroFlow` has Jacobian determinant `1`. -/
theorem det_fderiv_duffingNominalZeroFlow (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (fderiv ℝ (duffingNominalZeroFlow t) x :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi fun i ↦ match i with
        | ⟨0, _⟩ => Real.cosh t • planeProj 0 + Real.sinh t • planeProj 1
        | ⟨1, _⟩ => Real.sinh t • planeProj 0 + Real.cosh t • planeProj 1)
  have hlin : (duffingNominalZeroFlow t :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = L := by
    funext y
    rw [plane_ext_iff]
    simp only [duffingNominalZeroFlow_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, L, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
      ContinuousLinearMap.pi_apply, add_apply, smul_apply, planeProj_apply, smul_eq_mul,
      Fin.isValue]
    exact ⟨by ring, by ring⟩
  have hf : fderiv ℝ (duffingNominalZeroFlow t) x = L := by
    rw [hlin, L.hasFDerivAt.fderiv]
  rw [hf, det_fin2_euclidean]
  have h00 : L (EuclideanSpace.single 0 1) 0 = Real.cosh t := by simp [L, planeProj_apply]
  have h11 : L (EuclideanSpace.single 1 1) 1 = Real.cosh t := by simp [L, planeProj_apply]
  have h10 : L (EuclideanSpace.single 1 1) 0 = Real.sinh t := by simp [L, planeProj_apply]
  have h01 : L (EuclideanSpace.single 0 1) 1 = Real.sinh t := by simp [L, planeProj_apply]
  simp only [ContinuousLinearMap.coe_coe, h00, h11, h10, h01]
  simpa [sq] using Real.cosh_sq_sub_sinh_sq t

/-- For `ε ≠ 0`, the Duffing perturbation field vanishes precisely on the line `x 0 = 0`. -/
theorem duffingPertField_eq_zero_iff {ε : ℝ} (hε : ε ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    duffingPertField ε x = 0 ↔ x 0 = 0 := by
  rw [plane_ext_iff]
  simp [duffingPertField, hε]

/-- Explicit global shear flow generated by `duffingPertField ε`:
`t x ↦ (x 0, x 1 + t * ε * (x 0) ^ 3)`. -/
def duffingPertFlow (ε : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun t x := WithLp.toLp 2 ![x 0, x 1 + t * ε * (x 0) ^ 3]
  cont' := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (planeProj 0).continuous.comp continuous_snd
    · exact ((planeProj 1).continuous.comp continuous_snd).add
        ((continuous_fst.mul continuous_const).mul
          (((planeProj 0).continuous.comp continuous_snd).pow 3))
  map_add' t₁ t₂ x := by
    rw [plane_ext_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, true_and]
    ring
  map_zero' x := by
    rw [plane_ext_iff]
    simp

@[simp, grind =]
theorem duffingPertFlow_apply (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    duffingPertFlow ε t x = WithLp.toLp 2 ![x 0, x 1 + t * ε * (x 0) ^ 3] :=
  rfl

/-- `duffingPertFlow ε` solves the Duffing perturbation ODE for all time. -/
theorem hasDerivAt_duffingPertFlow (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ duffingPertFlow ε s x)
      (duffingPertField ε (duffingPertFlow ε t x)) t := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ x 0) 0 t := hasDerivAt_const t (x 0)
  have h1 : HasDerivAt (fun s ↦ x 1 + s * ε * (x 0) ^ 3) (ε * (x 0) ^ 3) t := by
    have hs := (hasDerivAt_const t (x 1)).add ((hasDerivAt_id t).mul_const (ε * (x 0) ^ 3))
    convert hs using 1
    · funext s; simp only [Pi.add_apply, id_eq]; ring
    · ring
  have hpi : HasDerivAt (fun s ↦ ![x 0, x 1 + s * ε * (x 0) ^ 3]) ![0, ε * (x 0) ^ 3] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
  convert ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt).comp_hasDerivAt t hpi using 1
  · funext s; rw [plane_ext_iff]; simp
  · rw [plane_ext_iff]; simp

/-- Joint `C^∞` smoothness of `duffingPertFlow ε` in time and state. -/
theorem contDiff_duffingPertFlow (ε : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (duffingPertFlow ε)) := by
  change ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ duffingPertFlow ε p.1 p.2)
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · simp only [duffingPertFlow_apply]
    exact (contDiff_plane_coord 0).comp
      (contDiff_snd (E := ℝ) (F := EuclideanSpace ℝ (Fin 2)))
  · simp only [duffingPertFlow_apply]
    exact ((contDiff_plane_coord 1).comp
      (contDiff_snd (E := ℝ) (F := EuclideanSpace ℝ (Fin 2)))).add
      (((contDiff_fst (E := ℝ) (F := EuclideanSpace ℝ (Fin 2))).mul contDiff_const).mul
        (((contDiff_plane_coord 0).comp
          (contDiff_snd (E := ℝ) (F := EuclideanSpace ℝ (Fin 2)))).pow 3))

/-- Every time map of `duffingPertFlow ε` has Jacobian determinant `1`. -/
theorem det_fderiv_duffingPertFlow (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (fderiv ℝ (duffingPertFlow ε t) x :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    planeProj 1 + (3 * t * ε * (x 0) ^ 2) • planeProj 0
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ duffingPertFlow ε t y 0)
      (planeProj 0) x :=
    hasFDerivAt_plane_coord x 0
  have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 3)
      ((3 * (x 0) ^ 2) • planeProj 0) x := by
    simpa [Nat.add_one_sub_one] using (hasFDerivAt_plane_coord x 0).pow 3
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ duffingPertFlow ε t y 1) L₁ x := by
    have hsm := hpow.const_mul (t * ε)
    have hadd := (hasFDerivAt_plane_coord x 1).add hsm
    have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ duffingPertFlow ε t y 1) =
        (fun y ↦ y 1) + fun y ↦ t * ε * (y 0) ^ 3 := by
      funext y
      simp only [Pi.add_apply, duffingPertFlow_apply, PiLp.toLp_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    have hclm : L₁ = planeProj 1 + (t * ε) • ((3 * (x 0) ^ 2) • planeProj 0) := by
      ext h; simp [L₁, smul_eq_mul]; ring
    rw [hfn, hclm]
    exact hadd
  have hEq : (duffingPertFlow ε t : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun y ↦ WithLp.toLp 2 ![duffingPertFlow ε t y 0, duffingPertFlow ε t y 1] := by
    funext y
    rw [plane_ext_iff]
    simp
  rw [det_fin2_euclidean]
  have hcomp (j k : Fin 2) :
      fderiv ℝ (duffingPertFlow ε t) x (EuclideanSpace.single j 1) k =
        if k = 0 then planeProj 0 (EuclideanSpace.single j 1)
        else L₁ (EuclideanSpace.single j 1) := by
    rw [hEq, fderiv_toLp_fin2_apply h0.differentiableAt h1.differentiableAt, h0.fderiv, h1.fderiv]
    fin_cases k <;> simp
  simp only [ContinuousLinearMap.coe_coe, hcomp, Fin.isValue, one_ne_zero, ↓reduceIte,
    planeProj_apply, PiLp.single_apply, zero_ne_one, mul_zero, L₁,
    add_apply, smul_apply, smul_eq_mul]
  norm_num

/-- Hamiltonian energy function for the Duffing oscillator with parameter `p`. -/
def duffingEnergy (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 1) ^ 2 / 2 - (x 0) ^ 2 / 2 - p * (x 0) ^ 4 / 4

@[simp, grind =]
theorem duffingEnergy_def (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    duffingEnergy p x = (x 1) ^ 2 / 2 - (x 0) ^ 2 / 2 - p * (x 0) ^ 4 / 4 :=
  rfl

/-- Time derivative of `duffingEnergy p` vanishes along any integral curve of `duffingField p`. -/
theorem hasDerivWithinAt_duffingEnergy_comp {p : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ (duffingField p (γ t)) s t) :
    HasDerivWithinAt (fun τ ↦ duffingEnergy p (γ τ)) 0 s t := by
  have h0 : HasDerivWithinAt (fun τ ↦ γ τ 0) (γ t 1) s t := by
    simpa [duffingField_apply_zero] using hasDerivWithinAt_plane_coord hγ 0
  have h1 : HasDerivWithinAt (fun τ ↦ γ τ 1) (γ t 0 + p * (γ t 0) ^ 3) s t := by
    simpa [duffingField_apply_one] using hasDerivWithinAt_plane_coord hγ 1
  have hd : HasDerivWithinAt (fun τ ↦ (γ τ 1) ^ 2 / 2 - (γ τ 0) ^ 2 / 2 - p * (γ τ 0) ^ 4 / 4)
      ((2 * (γ t 1) * (γ t 0 + p * (γ t 0) ^ 3)) / 2 - (2 * (γ t 0) * (γ t 1)) / 2 -
        (p * (4 * (γ t 0) ^ 3 * (γ t 1))) / 4) s t := by
    have t1 := ((h1.pow 2).div_const 2)
    have t2 := ((h0.pow 2).div_const 2)
    have t3 := (((h0.pow 4).const_mul p).div_const 4)
    convert (t1.sub t2).sub t3 using 1
    ring
  have heq_fn : (fun τ ↦ duffingEnergy p (γ τ)) =
      fun τ ↦ (γ τ 1) ^ 2 / 2 - (γ τ 0) ^ 2 / 2 - p * (γ τ 0) ^ 4 / 4 := rfl
  have hzero_deriv : (2 * (γ t 1) * (γ t 0 + p * (γ t 0) ^ 3)) / 2 -
      (2 * (γ t 0) * (γ t 1)) / 2 - (p * (4 * (γ t 0) ^ 3 * (γ t 1))) / 4 = 0 := by ring
  rw [heq_fn, ← hzero_deriv]
  exact hd

/-- Time derivative of `duffingEnergy p` vanishes along any differentiable solution at `t`. -/
theorem hasDerivAt_duffingEnergy_comp {p : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : HasDerivAt γ (duffingField p (γ t)) t) :
    HasDerivAt (fun τ ↦ duffingEnergy p (γ τ)) 0 t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_duffingEnergy_comp hγ.hasDerivWithinAt

/-- Hamiltonian energy `duffingEnergy p` is constant along any integral curve of `duffingField p`
defined on a convex time set `s`. -/
theorem duffingEnergy_const_of_isIntegralCurveOn {p : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s : Set ℝ} (hs : Convex ℝ s) (hγ : IsIntegralCurveOn γ (fun _ y ↦ duffingField p y) s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    duffingEnergy p (γ t₁) = duffingEnergy p (γ t₂) := by
  have hzero : ∀ τ ∈ s, HasFDerivWithinAt (fun u ↦ duffingEnergy p (γ u)) 0 s τ :=
    fun τ hτ ↦ by simpa using (hasDerivWithinAt_duffingEnergy_comp (hγ τ hτ)).hasFDerivWithinAt
  have hbound : ∀ τ ∈ s, ‖(0 : ℝ →L[ℝ] ℝ)‖ ≤ 0 := fun _ _ ↦ by simp
  have hle := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hzero hbound ht₂ ht₁
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- Hamiltonian energy `duffingEnergy p` is constant along any global integral curve of
`duffingField p`. -/
theorem duffingEnergy_const_of_isIntegralCurve {p : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsIntegralCurve γ (fun _ y ↦ duffingField p y)) (t : ℝ) :
    duffingEnergy p (γ t) = duffingEnergy p (γ 0) :=
  duffingEnergy_const_of_isIntegralCurveOn convex_univ (hγ.isIntegralCurveOn _)
    (Set.mem_univ t) (Set.mem_univ 0)

/-- The nominal (`p₀ = 0`) Duffing vector field and cubic perturbation field have nonzero Lie
bracket when `ε ≠ 0`. -/
theorem lieBracket_duffing_ne_zero {ε : ℝ} (hε : ε ≠ 0) :
    VectorField.lieBracket ℝ (duffingField 0) (duffingPertField ε) ≠ 0 := by
  intro hzero
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hval := congrFun hzero x₀
  simp only [VectorField.lieBracket_eq, Pi.zero_apply] at hval
  have hf_duff : fderiv ℝ (duffingField 0) x₀ (duffingPertField ε x₀) =
      WithLp.toLp 2 ![ε, 0] := by
    rw [fderiv_duffingField_zero_eq, plane_ext_iff]
    simp [swapCLM, planeProj_apply, duffingPertField, x₀]
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ duffingPertField ε y 0) 0 x₀ :=
    hasFDerivAt_zero_plane x₀
  have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 3)
      ((3 * (x₀ 0) ^ 2) • planeProj 0) x₀ := by
    simpa [Nat.add_one_sub_one] using (hasFDerivAt_plane_coord x₀ 0).pow 3
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ duffingPertField ε y 1)
      (ε • ((3 * (x₀ 0) ^ 2) • planeProj 0)) x₀ :=
    hpow.const_mul ε
  have hpert_eq : duffingPertField ε =
      fun y ↦ WithLp.toLp 2 ![duffingPertField ε y 0, duffingPertField ε y 1] := by
    funext y
    rw [plane_ext_iff]
    simp
  have hf_pert : fderiv ℝ (duffingPertField ε) x₀ (duffingField 0 x₀) = 0 := by
    rw [hpert_eq, fderiv_toLp_fin2_apply h0.differentiableAt h1.differentiableAt, h0.fderiv,
      h1.fderiv, plane_ext_iff]
    simp [duffingField, planeProj_apply, x₀]
  rw [hf_pert, hf_duff, zero_sub] at hval
  have hcomp0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hval
  simp only [PiLp.neg_apply, Matrix.cons_val_zero, PiLp.zero_apply, neg_eq_zero] at hcomp0
  exact hε hcomp0

/-- The nominal (`p₀ = 0`) Duffing flow and cubic perturbation flow do not commute when `ε ≠ 0`. -/
theorem duffingFlows_not_commute {ε : ℝ} (hε : ε ≠ 0) :
    ¬ ∀ s t x, duffingNominalZeroFlow s (duffingPertFlow ε t x) =
      duffingPertFlow ε t (duffingNominalZeroFlow s x) := by
  intro hcomm
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hcomm 1 1 x₀)
  simp only [duffingNominalZeroFlow_apply, duffingPertFlow_apply, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, x₀, one_mul, one_pow,
    mul_one, zero_add] at h1
  have hsinh : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
  have heq : ε * Real.sinh 1 = 0 := by linarith
  exact (mul_ne_zero hε hsinh) heq

end Papers.arxiv_2511_07832
