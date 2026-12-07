module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Carballo, Christiana Pantelidou,
   Benjamin Withers, "Non-modal effects in black hole perturbation theory: Transient
   Superradiance", arXiv:2503.05871 (v2), https://arxiv.org/abs/2503.05871v2, DOI:
   https://doi.org/10.1007/JHEP08(2025)179. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_05871.AppendixBWeights

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Energy and Charge Integrals in Hyperboloidal Coordinates

This module formalizes the sesquilinear energy inner product $\langle \xi_1, \xi_2 \rangle$, the
quadratic scalar energy $E_\psi[\xi] = \langle \xi, \xi \rangle$ and its
completion-of-the-square positive-definiteness (for $\mu^2 < 8$ on unconstrained continuous
triples, and up to $\mu^2 \le 11$ on $C^1([0, 1])$ modes with $\chi_z = \partial_z \chi$,
covering the paper's benchmark parameters $\mu = 2.9$ and $\mu = 3.1$), the
conserved $U(1)$ charge $Q[\xi]$, and the canonical boundary-gauge
scalar energy $\tilde{E}_\psi[\xi] = E_\psi[\xi] + \mu \int_0^1 z \rho_Q[\xi](z)\, dz$ from
Section 3.3 and Section 4 of `arXiv:2503.05871v2`.

## Main declarations

- `Papers.arxiv_2503_05871.HyperboloidalMode`: $\mathbb{C}$-vector space of spatial mode profiles
  $(\chi, \partial_z \chi, \partial_\tau \chi)$ on $[0, 1]$, with predicate
  `HyperboloidalMode.ContinuousOnIcc`.
- `Papers.arxiv_2503_05871.energyInner`, `Papers.arxiv_2503_05871.scalarEnergy`,
  `Papers.arxiv_2503_05871.scalarCharge`, `Papers.arxiv_2503_05871.canonicalScalarEnergy`:
  the Hermitian sesquilinear energy pairing $\langle \xi_1, \xi_2 \rangle$, scalar energy
  $E_\psi[\xi]$, scalar charge $Q[\xi]$, and canonical boundary-gauge scalar energy
  $\tilde{E}_\psi[\xi]$.
- `Papers.arxiv_2503_05871.energyInnerRegularIntegrand_self_re_eq_squares`,
  `Papers.arxiv_2503_05871.scalarEnergy_nonneg`,
  `Papers.arxiv_2503_05871.scalarEnergy_pos_of_ne_zero`: completion of the square and
  positive-definiteness of $E_\psi$ for $\mu^2 < 8, \vec{k}^2 \ge 0$.

## Source correspondence

- `paper.tex` (`arXiv:2503.05871v2`), Section 3.3 & Section 4:
  - `\label{energyintegral}`, `\label{eq:innerprod}`: `HyperboloidalMode`,
    `energyInner`, `scalarEnergy`, `conj_energyInner`, `energyInner_self_eq_scalarEnergy`,
    `scalarEnergy_add_smul`, `scalarEnergy_nonneg`, `scalarEnergy_pos_of_ne_zero`.
  - `\label{chargeintegral}`, `\label{eq:Epsi_flux}`: `scalarChargeIntegrand`, `scalarCharge`,
    `canonicalScalarEnergy`.

## Formalization Notes

See `README.md#formalization-notes` regarding the integration-by-parts boundary-gauge term
$\mu \int_0^1 z \rho_Q\, dz$ relating $E_\psi$ and $\tilde{E}_\psi$ in `\label{eq:Epsi_flux}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_05871

open MeasureTheory intervalIntegral

/-! ### Mode State Space, Sesquilinear Energy Inner Product, and Charge -/

/-- Spatial profile of a single $\vec{k}$-mode perturbation $\xi(z) = (\chi(z), \partial_\tau
\chi(z))$ together with its radial derivative $\partial_z \chi(z)$ on $z \in [0, 1]$. -/
@[ext]
structure HyperboloidalMode where
  /-- Scalar radial profile $\chi(z)$. -/
  χ : ℝ → ℂ
  /-- Radial derivative $\partial_z \chi(z)$. -/
  χ_z : ℝ → ℂ
  /-- Time derivative $\partial_\tau \chi(z)$. -/
  χ_t : ℝ → ℂ

namespace HyperboloidalMode

instance instZero : Zero HyperboloidalMode := ⟨⟨0, 0, 0⟩⟩
instance instAdd : Add HyperboloidalMode :=
  ⟨fun ξ₁ ξ₂ ↦ ⟨ξ₁.χ + ξ₂.χ, ξ₁.χ_z + ξ₂.χ_z, ξ₁.χ_t + ξ₂.χ_t⟩⟩
instance instNeg : Neg HyperboloidalMode := ⟨fun ξ ↦ ⟨-ξ.χ, -ξ.χ_z, -ξ.χ_t⟩⟩
instance instSub : Sub HyperboloidalMode :=
  ⟨fun ξ₁ ξ₂ ↦ ⟨ξ₁.χ - ξ₂.χ, ξ₁.χ_z - ξ₂.χ_z, ξ₁.χ_t - ξ₂.χ_t⟩⟩
instance instSMulComplex : SMul ℂ HyperboloidalMode :=
  ⟨fun c ξ ↦ ⟨c • ξ.χ, c • ξ.χ_z, c • ξ.χ_t⟩⟩

@[simp] theorem zero_χ (z : ℝ) : (0 : HyperboloidalMode).χ z = 0 := by rfl
@[simp] theorem zero_χ_z (z : ℝ) : (0 : HyperboloidalMode).χ_z z = 0 := by rfl
@[simp] theorem zero_χ_t (z : ℝ) : (0 : HyperboloidalMode).χ_t z = 0 := by rfl
@[simp] theorem add_χ (ξ₁ ξ₂ : HyperboloidalMode) (z : ℝ) :
    (ξ₁ + ξ₂).χ z = ξ₁.χ z + ξ₂.χ z := by rfl
@[simp] theorem add_χ_z (ξ₁ ξ₂ : HyperboloidalMode) (z : ℝ) :
    (ξ₁ + ξ₂).χ_z z = ξ₁.χ_z z + ξ₂.χ_z z := by rfl
@[simp] theorem add_χ_t (ξ₁ ξ₂ : HyperboloidalMode) (z : ℝ) :
    (ξ₁ + ξ₂).χ_t z = ξ₁.χ_t z + ξ₂.χ_t z := by rfl
@[simp] theorem neg_χ (ξ : HyperboloidalMode) (z : ℝ) : (-ξ).χ z = -ξ.χ z := by rfl
@[simp] theorem neg_χ_z (ξ : HyperboloidalMode) (z : ℝ) : (-ξ).χ_z z = -ξ.χ_z z := by rfl
@[simp] theorem neg_χ_t (ξ : HyperboloidalMode) (z : ℝ) : (-ξ).χ_t z = -ξ.χ_t z := by rfl
@[simp] theorem sub_χ (ξ₁ ξ₂ : HyperboloidalMode) (z : ℝ) :
    (ξ₁ - ξ₂).χ z = ξ₁.χ z - ξ₂.χ z := by rfl
@[simp] theorem sub_χ_z (ξ₁ ξ₂ : HyperboloidalMode) (z : ℝ) :
    (ξ₁ - ξ₂).χ_z z = ξ₁.χ_z z - ξ₂.χ_z z := by rfl
@[simp] theorem sub_χ_t (ξ₁ ξ₂ : HyperboloidalMode) (z : ℝ) :
    (ξ₁ - ξ₂).χ_t z = ξ₁.χ_t z - ξ₂.χ_t z := by rfl
@[simp] theorem smul_χ (c : ℂ) (ξ : HyperboloidalMode) (z : ℝ) : (c • ξ).χ z = c * ξ.χ z := by rfl
@[simp] theorem smul_χ_z (c : ℂ) (ξ : HyperboloidalMode) (z : ℝ) :
    (c • ξ).χ_z z = c * ξ.χ_z z := by rfl
@[simp] theorem smul_χ_t (c : ℂ) (ξ : HyperboloidalMode) (z : ℝ) :
    (c • ξ).χ_t z = c * ξ.χ_t z := by rfl

instance instAddCommGroup : AddCommGroup HyperboloidalMode where
  add_assoc a b c := by ext z <;> simp [add_assoc]
  zero_add a := by ext z <;> simp
  add_zero a := by ext z <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext z <;> simp
  sub_eq_add_neg a b := by ext z <;> simp [sub_eq_add_neg]
  add_comm a b := by ext z <;> simp [add_comm]

instance instModuleComplex : Module ℂ HyperboloidalMode where
  one_smul a := by ext z <;> simp
  mul_smul c d a := by ext z <;> simp [mul_assoc]
  smul_zero c := by ext z <;> simp
  smul_add c a b := by ext z <;> simp [mul_add]
  add_smul c d a := by ext z <;> simp [add_mul]
  zero_smul a := by ext z <;> simp

/-- Continuity of all three components $(\chi, \partial_z \chi, \partial_\tau \chi)$ on $[0, 1]$. -/
def ContinuousOnIcc (ξ : HyperboloidalMode) : Prop :=
  ContinuousOn ξ.χ (Set.Icc 0 1) ∧ ContinuousOn ξ.χ_z (Set.Icc 0 1) ∧
    ContinuousOn ξ.χ_t (Set.Icc 0 1)

theorem continuousOnIcc_iff (ξ : HyperboloidalMode) :
    ξ.ContinuousOnIcc ↔
      ContinuousOn ξ.χ (Set.Icc 0 1) ∧ ContinuousOn ξ.χ_z (Set.Icc 0 1) ∧
        ContinuousOn ξ.χ_t (Set.Icc 0 1) :=
  Iff.rfl

theorem continuousOnIcc_zero : ContinuousOnIcc 0 :=
  ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩

theorem ContinuousOnIcc.add {ξ₁ ξ₂ : HyperboloidalMode} (h₁ : ξ₁.ContinuousOnIcc)
    (h₂ : ξ₂.ContinuousOnIcc) : (ξ₁ + ξ₂).ContinuousOnIcc :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.add h₂.2.2⟩

theorem ContinuousOnIcc.smul (c : ℂ) {ξ : HyperboloidalMode} (h : ξ.ContinuousOnIcc) :
    (c • ξ).ContinuousOnIcc :=
  ⟨continuousOn_const.mul h.1, continuousOn_const.mul h.2.1, continuousOn_const.mul h.2.2⟩

end HyperboloidalMode

/-- Integrand of the energy sesquilinear pairing $\langle \xi_1, \xi_2 \rangle$. -/
def energyInnerIntegrand (μ q kSq : ℝ) (hp : ℝ → ℝ) (ξ₁ ξ₂ : HyperboloidalMode) (z : ℝ) : ℂ :=
  (wE μ (hp z) z : ℂ) * starRingEnd ℂ (ξ₁.χ_t z) * ξ₂.χ_t z +
    (pE μ z : ℂ) * starRingEnd ℂ (ξ₁.χ_z z) * ξ₂.χ_z z +
    (qE μ q kSq z : ℂ) * starRingEnd ℂ (ξ₁.χ z) * ξ₂.χ z +
    alpha1 μ q (hp z) z * starRingEnd ℂ (ξ₁.χ z) * ξ₂.χ_t z +
    starRingEnd ℂ (alpha1 μ q (hp z) z) * starRingEnd ℂ (ξ₁.χ_t z) * ξ₂.χ z +
    alpha2 μ q (hp z) z * starRingEnd ℂ (ξ₁.χ z) * ξ₂.χ_z z +
    starRingEnd ℂ (alpha2 μ q (hp z) z) * starRingEnd ℂ (ξ₁.χ_z z) * ξ₂.χ z

theorem energyInnerIntegrand_def (μ q kSq : ℝ) (hp : ℝ → ℝ) (ξ₁ ξ₂ : HyperboloidalMode) (z : ℝ) :
    energyInnerIntegrand μ q kSq hp ξ₁ ξ₂ z =
      (wE μ (hp z) z : ℂ) * starRingEnd ℂ (ξ₁.χ_t z) * ξ₂.χ_t z +
        (pE μ z : ℂ) * starRingEnd ℂ (ξ₁.χ_z z) * ξ₂.χ_z z +
        (qE μ q kSq z : ℂ) * starRingEnd ℂ (ξ₁.χ z) * ξ₂.χ z +
        alpha1 μ q (hp z) z * starRingEnd ℂ (ξ₁.χ z) * ξ₂.χ_t z +
        starRingEnd ℂ (alpha1 μ q (hp z) z) * starRingEnd ℂ (ξ₁.χ_t z) * ξ₂.χ z +
        alpha2 μ q (hp z) z * starRingEnd ℂ (ξ₁.χ z) * ξ₂.χ_z z +
        starRingEnd ℂ (alpha2 μ q (hp z) z) * starRingEnd ℂ (ξ₁.χ_z z) * ξ₂.χ z := by
  unfold energyInnerIntegrand; rfl

/-- Pole-free regular energy integrand on $[0, 1]$ along a Cauchy horizon root $z_c$. -/
def energyInnerRegularIntegrand (μ q kSq zc : ℝ) (ξ₁ ξ₂ : HyperboloidalMode) (z : ℝ) : ℂ :=
  (wERegular μ zc z : ℂ) * starRingEnd ℂ (ξ₁.χ_t z) * ξ₂.χ_t z +
    (pERegular μ z : ℂ) * starRingEnd ℂ (ξ₁.χ_z z) * ξ₂.χ_z z +
    (qERegular μ q kSq z : ℂ) * starRingEnd ℂ (ξ₁.χ z) * ξ₂.χ z +
    (Complex.I * ((μ * q * (1 - z) * wERegular μ zc z) : ℝ)) * starRingEnd ℂ (ξ₁.χ z) * ξ₂.χ_t z +
    (-Complex.I * ((μ * q * (1 - z) * wERegular μ zc z) : ℝ)) * starRingEnd ℂ (ξ₁.χ_t z) * ξ₂.χ z +
    (-Complex.I * ((μ * q * (1 - z) * z ^ 2 * hyperboloidalShiftPoly zc z) : ℝ)) *
      starRingEnd ℂ (ξ₁.χ z) * ξ₂.χ_z z +
    (Complex.I * ((μ * q * (1 - z) * z ^ 2 * hyperboloidalShiftPoly zc z) : ℝ)) *
      starRingEnd ℂ (ξ₁.χ_z z) * ξ₂.χ z

theorem energyInnerRegularIntegrand_def (μ q kSq zc : ℝ) (ξ₁ ξ₂ : HyperboloidalMode) (z : ℝ) :
    energyInnerRegularIntegrand μ q kSq zc ξ₁ ξ₂ z =
      (wERegular μ zc z : ℂ) * starRingEnd ℂ (ξ₁.χ_t z) * ξ₂.χ_t z +
        (pERegular μ z : ℂ) * starRingEnd ℂ (ξ₁.χ_z z) * ξ₂.χ_z z +
        (qERegular μ q kSq z : ℂ) * starRingEnd ℂ (ξ₁.χ z) * ξ₂.χ z +
        (Complex.I * ((μ * q * (1 - z) * wERegular μ zc z) : ℝ)) *
          starRingEnd ℂ (ξ₁.χ z) * ξ₂.χ_t z +
        (-Complex.I * ((μ * q * (1 - z) * wERegular μ zc z) : ℝ)) *
          starRingEnd ℂ (ξ₁.χ_t z) * ξ₂.χ z +
        (-Complex.I * ((μ * q * (1 - z) * z ^ 2 * hyperboloidalShiftPoly zc z) : ℝ)) *
          starRingEnd ℂ (ξ₁.χ z) * ξ₂.χ_z z +
        (Complex.I * ((μ * q * (1 - z) * z ^ 2 * hyperboloidalShiftPoly zc z) : ℝ)) *
          starRingEnd ℂ (ξ₁.χ_z z) * ξ₂.χ z := by
  unfold energyInnerRegularIntegrand; rfl

/-- Agreement of `energyInnerIntegrand` and `energyInnerRegularIntegrand` at every interior point
$z \in (0, 1)$ along a subextremal Cauchy horizon root ($\mu^2 < 12$). -/
theorem energyInnerIntegrand_eq_regular {μ q kSq zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) (ξ₁ ξ₂ : HyperboloidalMode) :
    energyInnerIntegrand μ q kSq (hyperboloidalHeightDeriv μ zc) ξ₁ ξ₂ z =
      energyInnerRegularIntegrand μ q kSq zc ξ₁ ξ₂ z := by
  have hQ : blackeningCubicFactor μ z ≠ 0 :=
    (blackeningCubicFactor_pos_of_lt hμ12 hz0.le hz1.le).ne'
  have hw := wE_eq_wERegular hμ12 hroot hz0 hz1
  have hp := pE_eq_pERegular μ z
  have hq := qE_eq_qERegular (q := q) (kSq := kSq) hz0.ne' hQ
  have hgam := mul_hyperboloidalBlackening_heightDeriv_eq_shiftPoly hμ12 hroot hz0.ne' hz1
  have ha1 : alpha1 μ q (hyperboloidalHeightDeriv μ zc z) z =
      Complex.I * ((μ * q * (1 - z) * wERegular μ zc z) : ℝ) := by
    rw [alpha1_eq_mul_wE, hw]
  have ha2 : alpha2 μ q (hyperboloidalHeightDeriv μ zc z) z =
      -Complex.I * ((μ * q * (1 - z) * z ^ 2 * hyperboloidalShiftPoly zc z) : ℝ) := by
    rw [alpha2_eq_mul_hyperboloidalBlackening hz0.ne']
    have hmul : μ * q * (1 - z) * z ^ 4 * hyperboloidalBlackening μ z *
        hyperboloidalHeightDeriv μ zc z =
        μ * q * (1 - z) * z ^ 2 * hyperboloidalShiftPoly zc z := by
      linear_combination μ * q * (1 - z) * z ^ 2 * hgam
    rw [hmul]
  rw [energyInnerIntegrand_def, energyInnerRegularIntegrand_def, hw, hp, hq, ha1, ha2]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- The energy inner product $\langle \xi_1, \xi_2 \rangle = \int_0^1 \xi_1^* \cdot \mathcal{G}
\cdot \xi_2 \, dz$. -/
def energyInner (μ q kSq : ℝ) (hp : ℝ → ℝ) (ξ₁ ξ₂ : HyperboloidalMode) : ℂ :=
  ∫ z in (0 : ℝ)..1, energyInnerIntegrand μ q kSq hp ξ₁ ξ₂ z

theorem energyInner_def (μ q kSq : ℝ) (hp : ℝ → ℝ) (ξ₁ ξ₂ : HyperboloidalMode) :
    energyInner μ q kSq hp ξ₁ ξ₂ =
      ∫ z in (0 : ℝ)..1, energyInnerIntegrand μ q kSq hp ξ₁ ξ₂ z := by
  unfold energyInner; rfl

/-- Integral representation of `energyInner` via the pole-free regular integrand on $[0, 1]$. -/
theorem energyInner_eq_integral_regular {μ q kSq zc : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (ξ₁ ξ₂ : HyperboloidalMode) :
    energyInner μ q kSq (hyperboloidalHeightDeriv μ zc) ξ₁ ξ₂ =
      ∫ z in (0 : ℝ)..1, energyInnerRegularIntegrand μ q kSq zc ξ₁ ξ₂ z := by
  rw [energyInner_def]
  refine integral_congr_ae ?_
  have hnull : ({0, 1} : Set ℝ)ᶜ ∈ ae volume := by
    rw [compl_mem_ae_iff]
    exact (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume
  filter_upwards [hnull] with z hz
  intro hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  have hz0 : 0 < z := hmem.1
  have hz1 : z < 1 := lt_of_le_of_ne hmem.2 fun h1 ↦ hz (by simp [h1])
  exact energyInnerIntegrand_eq_regular hμ12 hroot hz0 hz1 ξ₁ ξ₂

/-- The quadratic scalar field energy $E_\psi[\xi] = \mathrm{Re}\,\langle \xi, \xi \rangle$. -/
def scalarEnergy (μ q kSq : ℝ) (hp : ℝ → ℝ) (ξ : HyperboloidalMode) : ℝ :=
  (energyInner μ q kSq hp ξ ξ).re

theorem scalarEnergy_def (μ q kSq : ℝ) (hp : ℝ → ℝ) (ξ : HyperboloidalMode) :
    scalarEnergy μ q kSq hp ξ = (energyInner μ q kSq hp ξ ξ).re := by
  unfold scalarEnergy; rfl

/-- Integrand $\rho_Q(z)$ of the $O(\epsilon^2)$ scalar $U(1)$ charge. -/
def scalarChargeIntegrand (μ q : ℝ) (hp : ℝ → ℝ) (ξ : HyperboloidalMode) (z : ℝ) : ℝ :=
  2 * (wQ μ q (hp z) z * starRingEnd ℂ (ξ.χ z) * ξ.χ_t z +
    pQ μ q (hp z) z * starRingEnd ℂ (ξ.χ z) * ξ.χ_z z +
    qQ μ q (hp z) z * starRingEnd ℂ (ξ.χ z) * ξ.χ z).re

theorem scalarChargeIntegrand_def (μ q : ℝ) (hp : ℝ → ℝ) (ξ : HyperboloidalMode) (z : ℝ) :
    scalarChargeIntegrand μ q hp ξ z =
      2 * (wQ μ q (hp z) z * starRingEnd ℂ (ξ.χ z) * ξ.χ_t z +
        pQ μ q (hp z) z * starRingEnd ℂ (ξ.χ z) * ξ.χ_z z +
        qQ μ q (hp z) z * starRingEnd ℂ (ξ.χ z) * ξ.χ z).re := by
  unfold scalarChargeIntegrand; rfl

/-- Pole-free regular charge density $\rho_{Q,\mathrm{reg}}(z)$ on $[0, 1]$ along a Cauchy horizon
root $z_c$. -/
def scalarChargeRegularIntegrand (μ q zc : ℝ) (ξ : HyperboloidalMode) (z : ℝ) : ℝ :=
  2 * ((Complex.I * ((q * wERegular μ zc z) : ℝ)) * starRingEnd ℂ (ξ.χ z) * ξ.χ_t z +
    (-Complex.I * ((q * z ^ 2 * hyperboloidalShiftPoly zc z) : ℝ)) *
      starRingEnd ℂ (ξ.χ z) * ξ.χ_z z).re +
    (8 * μ * q ^ 2 * z ^ 2 / blackeningCubicFactor μ z) * Complex.normSq (ξ.χ z)

theorem scalarChargeRegularIntegrand_def (μ q zc : ℝ) (ξ : HyperboloidalMode) (z : ℝ) :
    scalarChargeRegularIntegrand μ q zc ξ z =
      2 * ((Complex.I * ((q * wERegular μ zc z) : ℝ)) * starRingEnd ℂ (ξ.χ z) * ξ.χ_t z +
        (-Complex.I * ((q * z ^ 2 * hyperboloidalShiftPoly zc z) : ℝ)) *
          starRingEnd ℂ (ξ.χ z) * ξ.χ_z z).re +
        (8 * μ * q ^ 2 * z ^ 2 / blackeningCubicFactor μ z) * Complex.normSq (ξ.χ z) := by
  unfold scalarChargeRegularIntegrand; rfl

/-- Agreement of `scalarChargeIntegrand` and `scalarChargeRegularIntegrand` on $(0, 1)$. -/
theorem scalarChargeIntegrand_eq_regular {μ q zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) (ξ : HyperboloidalMode) :
    scalarChargeIntegrand μ q (hyperboloidalHeightDeriv μ zc) ξ z =
      scalarChargeRegularIntegrand μ q zc ξ z := by
  have hw := wE_eq_wERegular hμ12 hroot hz0 hz1
  have hgam := mul_hyperboloidalBlackening_heightDeriv_eq_shiftPoly hμ12 hroot hz0.ne' hz1
  have hwQ : wQ μ q (hyperboloidalHeightDeriv μ zc z) z =
      Complex.I * ((q * wERegular μ zc z) : ℝ) := by rw [wQ_eq_mul_wE, hw]
  have hpQ : pQ μ q (hyperboloidalHeightDeriv μ zc z) z =
      -Complex.I * ((q * z ^ 2 * hyperboloidalShiftPoly zc z) : ℝ) := by
    rw [pQ_eq_mul_hyperboloidalBlackening hz0.ne']
    have hmul : q * z ^ 4 * hyperboloidalBlackening μ z * hyperboloidalHeightDeriv μ zc z =
        q * z ^ 2 * hyperboloidalShiftPoly zc z := by
      linear_combination q * z ^ 2 * hgam
    rw [hmul]
  have hqQ : 2 * (qQ μ q (hyperboloidalHeightDeriv μ zc z) z *
      starRingEnd ℂ (ξ.χ z) * ξ.χ z).re =
      (8 * μ * q ^ 2 * z ^ 2 / blackeningCubicFactor μ z) * Complex.normSq (ξ.χ z) := by
    rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self, qQ_def]
    have hre : ((((z ^ 4 * qQTilde μ q z) : ℝ) +
        (2 * z ^ 3 : ℝ) * pQTilde μ q (hyperboloidalHeightDeriv μ zc z) z) *
        (Complex.normSq (ξ.χ z) : ℂ)).re =
        (z ^ 4 * qQTilde μ q z) * Complex.normSq (ξ.χ z) := by
      rw [pQTilde_def]
      simp only [add_mul, mul_assoc, neg_mul, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [hre, mul_qQTilde_eq_div_blackeningCubicFactor hz0.ne']
    ring
  rw [scalarChargeIntegrand_def, scalarChargeRegularIntegrand_def, hwQ, hpQ]
  simp only [Complex.add_re]
  linarith

/-- The $O(\epsilon^2)$ scalar $U(1)$ charge $Q[\xi] = \int_0^1 \rho_Q(z)\, dz$. -/
def scalarCharge (μ q : ℝ) (hp : ℝ → ℝ) (ξ : HyperboloidalMode) : ℝ :=
  ∫ z in (0 : ℝ)..1, scalarChargeIntegrand μ q hp ξ z

theorem scalarCharge_def (μ q : ℝ) (hp : ℝ → ℝ) (ξ : HyperboloidalMode) :
    scalarCharge μ q hp ξ = ∫ z in (0 : ℝ)..1, scalarChargeIntegrand μ q hp ξ z := by
  unfold scalarCharge; rfl

/-- Integral representation of `scalarCharge` via the pole-free regular density on $[0, 1]$. -/
theorem scalarCharge_eq_integral_regular {μ q zc : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (ξ : HyperboloidalMode) :
    scalarCharge μ q (hyperboloidalHeightDeriv μ zc) ξ =
      ∫ z in (0 : ℝ)..1, scalarChargeRegularIntegrand μ q zc ξ z := by
  rw [scalarCharge_def]
  refine integral_congr_ae ?_
  have hnull : ({0, 1} : Set ℝ)ᶜ ∈ ae volume := by
    rw [compl_mem_ae_iff]
    exact (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume
  filter_upwards [hnull] with z hz
  intro hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  have hz0 : 0 < z := hmem.1
  have hz1 : z < 1 := lt_of_le_of_ne hmem.2 fun h1 ↦ hz (by simp [h1])
  exact scalarChargeIntegrand_eq_regular hμ12 hroot hz0 hz1 ξ

/-- Canonical boundary-gauge scalar energy
$\tilde{E}_\psi[\xi] = E_\psi[\xi] + \mu \int_0^1 z \rho_Q[\xi](z)\, dz$, which accounts for the
electrostatic potential shift between the horizon gauge $A_\tau(z) = \mu(1 - z)$ and the boundary
gauge $\tilde{A}_\tau(z) = -\mu z$ in `\label{eq:Epsi_flux}`. -/
def canonicalScalarEnergy (μ q kSq : ℝ) (hp : ℝ → ℝ) (ξ : HyperboloidalMode) : ℝ :=
  scalarEnergy μ q kSq hp ξ + μ * ∫ z in (0 : ℝ)..1, z * scalarChargeIntegrand μ q hp ξ z

theorem canonicalScalarEnergy_def (μ q kSq : ℝ) (hp : ℝ → ℝ) (ξ : HyperboloidalMode) :
    canonicalScalarEnergy μ q kSq hp ξ =
      scalarEnergy μ q kSq hp ξ +
        μ * ∫ z in (0 : ℝ)..1, z * scalarChargeIntegrand μ q hp ξ z := by
  unfold canonicalScalarEnergy; rfl

/-- When $\mu q = 0$, the canonical boundary-gauge energy $\tilde{E}_\psi$ equals $E_\psi$
identically. -/
theorem canonicalScalarEnergy_eq_scalarEnergy_of_mul_eq_zero {μ q kSq : ℝ} (hμq : μ * q = 0)
    (hp : ℝ → ℝ) (ξ : HyperboloidalMode) :
    canonicalScalarEnergy μ q kSq hp ξ = scalarEnergy μ q kSq hp ξ := by
  rw [canonicalScalarEnergy_def]
  rcases mul_eq_zero.mp hμq with rfl | rfl
  · simp
  · have hzero : ∀ z : ℝ, scalarChargeIntegrand μ 0 hp ξ z = 0 := by
      intro z
      rw [scalarChargeIntegrand_def, wQ_def, wQTilde_def, pQ_def, qQ_def, pQTilde_def, qQTilde_def]
      simp
    simp [hzero]

/-! ### Sesquilinearity, Completion of the Square, and Positive-Definiteness -/

/-- Hermitian conjugate symmetry of the energy integrand. -/
theorem conj_energyInnerIntegrand (μ q kSq : ℝ) (hp : ℝ → ℝ) (ξ₁ ξ₂ : HyperboloidalMode) (z : ℝ) :
    starRingEnd ℂ (energyInnerIntegrand μ q kSq hp ξ₁ ξ₂ z) =
      energyInnerIntegrand μ q kSq hp ξ₂ ξ₁ z := by
  unfold energyInnerIntegrand
  simp only [map_add, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- Hermitian conjugate symmetry of the energy inner product:
$\overline{\langle \xi_1, \xi_2 \rangle} = \langle \xi_2, \xi_1 \rangle$. -/
theorem conj_energyInner (μ q kSq : ℝ) (hp : ℝ → ℝ) (ξ₁ ξ₂ : HyperboloidalMode) :
    starRingEnd ℂ (energyInner μ q kSq hp ξ₁ ξ₂) = energyInner μ q kSq hp ξ₂ ξ₁ := by
  unfold energyInner
  rw [← intervalIntegral.intervalIntegral_conj]
  congr 1; ext z
  exact conj_energyInnerIntegrand μ q kSq hp ξ₁ ξ₂ z

/-- Self-pairing $\langle \xi, \xi \rangle$ is purely real and equals $(E_\psi[\xi] :
\mathbb{C})$. -/
theorem energyInner_self_eq_scalarEnergy (μ q kSq : ℝ) (hp : ℝ → ℝ) (ξ : HyperboloidalMode) :
    energyInner μ q kSq hp ξ ξ = (scalarEnergy μ q kSq hp ξ : ℂ) := by
  unfold scalarEnergy
  have h1 := congrArg Complex.im (conj_energyInner μ q kSq hp ξ ξ)
  simp only [Complex.conj_im] at h1
  exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)

@[simp]
theorem energyInner_zero_left (μ q kSq : ℝ) (hp : ℝ → ℝ) (ξ : HyperboloidalMode) :
    energyInner μ q kSq hp 0 ξ = 0 := by
  unfold energyInner energyInnerIntegrand
  simp

@[simp]
theorem energyInner_zero_right (μ q kSq : ℝ) (hp : ℝ → ℝ) (ξ : HyperboloidalMode) :
    energyInner μ q kSq hp ξ 0 = 0 := by
  unfold energyInner energyInnerIntegrand
  simp

/-- Right linearity of `energyInner` under scalar multiplication. -/
theorem energyInner_smul_right (μ q kSq : ℝ) (hp : ℝ → ℝ) (c : ℂ) (ξ₁ ξ₂ : HyperboloidalMode) :
    energyInner μ q kSq hp ξ₁ (c • ξ₂) = c * energyInner μ q kSq hp ξ₁ ξ₂ := by
  unfold energyInner
  have h : (fun z ↦ energyInnerIntegrand μ q kSq hp ξ₁ (c • ξ₂) z) =
      fun z ↦ c * energyInnerIntegrand μ q kSq hp ξ₁ ξ₂ z := by
    ext z; unfold energyInnerIntegrand
    simp only [HyperboloidalMode.smul_χ, HyperboloidalMode.smul_χ_z,
      HyperboloidalMode.smul_χ_t]; ring
  rw [h, intervalIntegral.integral_const_mul]

/-- Left conjugate-linearity of `energyInner` under scalar multiplication. -/
theorem energyInner_smul_left (μ q kSq : ℝ) (hp : ℝ → ℝ) (c : ℂ) (ξ₁ ξ₂ : HyperboloidalMode) :
    energyInner μ q kSq hp (c • ξ₁) ξ₂ = starRingEnd ℂ c * energyInner μ q kSq hp ξ₁ ξ₂ := by
  unfold energyInner
  have h : (fun z ↦ energyInnerIntegrand μ q kSq hp (c • ξ₁) ξ₂ z) =
      fun z ↦ starRingEnd ℂ c * energyInnerIntegrand μ q kSq hp ξ₁ ξ₂ z := by
    ext z; unfold energyInnerIntegrand
    simp only [HyperboloidalMode.smul_χ, HyperboloidalMode.smul_χ_z,
      HyperboloidalMode.smul_χ_t, map_mul]; ring
  rw [h, intervalIntegral.integral_const_mul]

/-- Scaling of the scalar energy: $E_\psi[c \xi] = |c|^2 E_\psi[\xi]$. -/
theorem scalarEnergy_smul (μ q kSq : ℝ) (hp : ℝ → ℝ) (c : ℂ) (ξ : HyperboloidalMode) :
    scalarEnergy μ q kSq hp (c • ξ) = Complex.normSq c * scalarEnergy μ q kSq hp ξ := by
  unfold scalarEnergy
  rw [energyInner_smul_left, energyInner_smul_right, ← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self, energyInner_self_eq_scalarEnergy]
  norm_cast

/-- Scaling of the scalar charge integrand: $\rho_Q[c \xi] = |c|^2 \rho_Q[\xi]$. -/
theorem scalarChargeIntegrand_smul (μ q : ℝ) (hp : ℝ → ℝ) (c : ℂ) (ξ : HyperboloidalMode)
    (z : ℝ) :
    scalarChargeIntegrand μ q hp (c • ξ) z =
      Complex.normSq c * scalarChargeIntegrand μ q hp ξ z := by
  unfold scalarChargeIntegrand
  simp only [HyperboloidalMode.smul_χ, HyperboloidalMode.smul_χ_z,
    HyperboloidalMode.smul_χ_t, map_mul]
  have h : wQ μ q (hp z) z * (starRingEnd ℂ c * starRingEnd ℂ (ξ.χ z)) * (c * ξ.χ_t z) +
      pQ μ q (hp z) z * (starRingEnd ℂ c * starRingEnd ℂ (ξ.χ z)) * (c * ξ.χ_z z) +
      qQ μ q (hp z) z * (starRingEnd ℂ c * starRingEnd ℂ (ξ.χ z)) * (c * ξ.χ z) =
      (starRingEnd ℂ c * c) * (wQ μ q (hp z) z * starRingEnd ℂ (ξ.χ z) * ξ.χ_t z +
        pQ μ q (hp z) z * starRingEnd ℂ (ξ.χ z) * ξ.χ_z z +
        qQ μ q (hp z) z * starRingEnd ℂ (ξ.χ z) * ξ.χ z) := by ring
  rw [h, ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul]
  ring

/-- Scaling of the scalar charge: $Q[c \xi] = |c|^2 Q[\xi]$. -/
theorem scalarCharge_smul (μ q : ℝ) (hp : ℝ → ℝ) (c : ℂ) (ξ : HyperboloidalMode) :
    scalarCharge μ q hp (c • ξ) = Complex.normSq c * scalarCharge μ q hp ξ := by
  unfold scalarCharge
  rw [funext (scalarChargeIntegrand_smul μ q hp c ξ), intervalIntegral.integral_const_mul]

/-- Scaling of the canonical boundary-gauge energy:
$\tilde{E}_\psi[c \xi] = |c|^2 \tilde{E}_\psi[\xi]$. -/
theorem canonicalScalarEnergy_smul (μ q kSq : ℝ) (hp : ℝ → ℝ) (c : ℂ) (ξ : HyperboloidalMode) :
    canonicalScalarEnergy μ q kSq hp (c • ξ) =
      Complex.normSq c * canonicalScalarEnergy μ q kSq hp ξ := by
  rw [canonicalScalarEnergy_def, canonicalScalarEnergy_def, scalarEnergy_smul]
  have h : (fun z ↦ z * scalarChargeIntegrand μ q hp (c • ξ) z) =
      fun z ↦ Complex.normSq c * (z * scalarChargeIntegrand μ q hp ξ z) := by
    ext z; rw [scalarChargeIntegrand_smul]; ring
  rw [h, intervalIntegral.integral_const_mul]
  ring

/-- Two-mode energy interference expansion:
$E_\psi[c_1 \xi_1 + c_2 \xi_2] = |c_1|^2 E_\psi[\xi_1] + |c_2|^2 E_\psi[\xi_2] +
2 \mathrm{Re}(\overline{c_1} c_2 \langle \xi_1, \xi_2 \rangle)$. -/
theorem scalarEnergy_add_smul (μ q kSq : ℝ) (hp : ℝ → ℝ) (c₁ c₂ : ℂ) (ξ₁ ξ₂ : HyperboloidalMode)
    (h11 : IntervalIntegrable (energyInnerIntegrand μ q kSq hp ξ₁ ξ₁) volume 0 1)
    (h12 : IntervalIntegrable (energyInnerIntegrand μ q kSq hp ξ₁ ξ₂) volume 0 1)
    (h21 : IntervalIntegrable (energyInnerIntegrand μ q kSq hp ξ₂ ξ₁) volume 0 1)
    (h22 : IntervalIntegrable (energyInnerIntegrand μ q kSq hp ξ₂ ξ₂) volume 0 1) :
    scalarEnergy μ q kSq hp (c₁ • ξ₁ + c₂ • ξ₂) =
      Complex.normSq c₁ * scalarEnergy μ q kSq hp ξ₁ +
        Complex.normSq c₂ * scalarEnergy μ q kSq hp ξ₂ +
        2 * (starRingEnd ℂ c₁ * c₂ * energyInner μ q kSq hp ξ₁ ξ₂).re := by
  have h11' := h11.const_mul (Complex.normSq c₁ : ℂ)
  have h12' := h12.const_mul (starRingEnd ℂ c₁ * c₂)
  have h21' := h21.const_mul (starRingEnd ℂ c₂ * c₁)
  have h22' := h22.const_mul (Complex.normSq c₂ : ℂ)
  have hsplit : energyInnerIntegrand μ q kSq hp (c₁ • ξ₁ + c₂ • ξ₂) (c₁ • ξ₁ + c₂ • ξ₂) =
      fun z ↦ ((Complex.normSq c₁ : ℂ) * energyInnerIntegrand μ q kSq hp ξ₁ ξ₁ z +
        starRingEnd ℂ c₁ * c₂ * energyInnerIntegrand μ q kSq hp ξ₁ ξ₂ z) +
        (starRingEnd ℂ c₂ * c₁ * energyInnerIntegrand μ q kSq hp ξ₂ ξ₁ z +
        (Complex.normSq c₂ : ℂ) * energyInnerIntegrand μ q kSq hp ξ₂ ξ₂ z) := by
    ext z; unfold energyInnerIntegrand
    simp only [HyperboloidalMode.add_χ, HyperboloidalMode.add_χ_z, HyperboloidalMode.add_χ_t,
      HyperboloidalMode.smul_χ, HyperboloidalMode.smul_χ_z, HyperboloidalMode.smul_χ_t, map_add,
      map_mul]
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    ring
  nth_rw 1 [scalarEnergy_def, energyInner_def]
  rw [hsplit, integral_add (h11'.add h12') (h21'.add h22'),
    integral_add h11' h12', integral_add h21' h22',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← energyInner_def, ← energyInner_def, ← energyInner_def, ← energyInner_def,
    energyInner_self_eq_scalarEnergy, energyInner_self_eq_scalarEnergy,
    ← conj_energyInner μ q kSq hp ξ₁ ξ₂]
  have hconj_cross : (starRingEnd ℂ c₂ * c₁ * starRingEnd ℂ (energyInner μ q kSq hp ξ₁ ξ₂)).re =
      (starRingEnd ℂ c₁ * c₂ * energyInner μ q kSq hp ξ₁ ξ₂).re := by
    have heq : starRingEnd ℂ (starRingEnd ℂ c₁ * c₂ * energyInner μ q kSq hp ξ₁ ξ₂) =
        starRingEnd ℂ c₂ * c₁ * starRingEnd ℂ (energyInner μ q kSq hp ξ₁ ξ₂) := by
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    rw [← heq, Complex.conj_re]
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  linarith

/-- **Completion of the Square for the Scalar Energy Density**:
For $z \in (0, 1)$ along a subextremal Cauchy horizon root ($\mu^2 < 12$), the real part of
`energyInnerRegularIntegrand` equals a manifestly gauge-covariant sum of squares:
$w_E(z) |\partial_\tau \chi - i \mu q (1 - z) \chi|^2 + p_E(z) |\partial_z \chi + i \mu q (1 - z)
h'(z) \chi|^2 + ((\mu^2 + 4) z^3 - \frac{3}{2} \mu^2 z^4 + z^2 \vec{k}^2) |\chi|^2$. -/
theorem energyInnerRegularIntegrand_self_re_eq_squares {μ q kSq zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) (ξ : HyperboloidalMode) :
    (energyInnerRegularIntegrand μ q kSq zc ξ ξ z).re =
      wERegular μ zc z *
          Complex.normSq (ξ.χ_t z - Complex.I * ((μ * q * (1 - z)) : ℝ) * ξ.χ z) +
        pERegular μ z *
          Complex.normSq (ξ.χ_z z +
            Complex.I * ((μ * q * (1 - z) * hyperboloidalHeightDeriv μ zc z) : ℝ) * ξ.χ z) +
        ((μ ^ 2 + 4) * z ^ 3 - 3 / 2 * μ ^ 2 * z ^ 4 + z ^ 2 * kSq) *
          Complex.normSq (ξ.χ z) := by
  have hf : 0 < hyperboloidalBlackening μ z := hyperboloidalBlackening_pos hμ12.le hz0 hz1
  have hQ : 0 < blackeningCubicFactor μ z := blackeningCubicFactor_pos_of_lt hμ12 hz0.le hz1.le
  have hw := (wE_eq_wERegular hμ12 hroot hz0 hz1).symm
  have hp := (pE_eq_pERegular μ z).symm
  have hgam := mul_hyperboloidalBlackening_heightDeriv_eq_shiftPoly hμ12 hroot hz0.ne' hz1
  have hcoeff : wERegular μ zc z * (μ * q * (1 - z)) ^ 2 +
      pERegular μ z * (μ * q * (1 - z) * hyperboloidalHeightDeriv μ zc z) ^ 2 =
      4 * μ ^ 2 * q ^ 2 * z ^ 2 * (1 - z) / blackeningCubicFactor μ z := by
    rw [hw, hp, wE_eq_div_hyperboloidalBlackening hz0.ne' hf.ne',
      pE_eq_mul_hyperboloidalBlackening μ hz0.ne', hyperboloidalBlackening_eq_factor μ hz0.ne']
    have h1mz : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.ne'
    field_simp [hz0.ne', h1mz, hQ.ne']; ring
  have hp_gam : pERegular μ z * (μ * q * (1 - z) * hyperboloidalHeightDeriv μ zc z) =
      μ * q * (1 - z) * z ^ 2 * hyperboloidalShiftPoly zc z := by
    rw [hp, pE_eq_mul_hyperboloidalBlackening μ hz0.ne']
    linear_combination μ * q * (1 - z) * z ^ 2 * hgam
  rw [energyInnerRegularIntegrand_def, qERegular_def]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  linear_combination -((ξ.χ z).re * (ξ.χ z).re + (ξ.χ z).im * (ξ.χ z).im) * hcoeff -
    2 * ((ξ.χ z).re * (ξ.χ_z z).im - (ξ.χ z).im * (ξ.χ_z z).re) * hp_gam

/-- Continuity of the regular energy integrand on $[0, 1]$ for $\mu^2 < 12$ and $z_c > 0$. -/
theorem continuousOn_energyInnerRegularIntegrand {μ zc : ℝ} (q kSq : ℝ) (hμ12 : μ ^ 2 < 12)
    (hzc : 0 < zc) {ξ₁ ξ₂ : HyperboloidalMode}
    (hχ₁ : ContinuousOn ξ₁.χ (Set.Icc 0 1)) (hχz₁ : ContinuousOn ξ₁.χ_z (Set.Icc 0 1))
    (hχt₁ : ContinuousOn ξ₁.χ_t (Set.Icc 0 1))
    (hχ₂ : ContinuousOn ξ₂.χ (Set.Icc 0 1)) (hχz₂ : ContinuousOn ξ₂.χ_z (Set.Icc 0 1))
    (hχt₂ : ContinuousOn ξ₂.χ_t (Set.Icc 0 1)) :
    ContinuousOn (energyInnerRegularIntegrand μ q kSq zc ξ₁ ξ₂) (Set.Icc 0 1) := by
  have hQ_ne : ∀ z ∈ Set.Icc (0 : ℝ) 1, blackeningCubicFactor μ z ≠ 0 :=
    fun z hz ↦ (blackeningCubicFactor_pos_of_lt hμ12 hz.1 hz.2).ne'
  have hd_ne : (3 * zc ^ 2 + 2 * zc + 1) * (zc ^ 2 + 2 * zc + 3) ≠ 0 := by positivity
  have hQ_c : ContinuousOn (blackeningCubicFactor μ) (Set.Icc 0 1) := by
    rw [funext (blackeningCubicFactor_def μ)]; fun_prop
  have hg_c : ContinuousOn (hyperboloidalShiftPoly zc) (Set.Icc 0 1) := by
    rw [funext (hyperboloidalShiftPoly_def zc)]; fun_prop
  have hw_c : ContinuousOn (wERegular μ zc) (Set.Icc 0 1) := by
    rw [funext (wERegular_def μ zc)]
    simp only [shiftOneAddFactor_def]
    exact ContinuousOn.div
      ((((by fun_prop : ContinuousOn (fun z : ℝ ↦ 4 * z ^ 2) (Set.Icc 0 1)).mul (by fun_prop))).mul
        (continuousOn_const.sub hg_c))
      (continuousOn_const.mul hQ_c)
      fun z hz ↦ mul_ne_zero hd_ne (hQ_ne z hz)
  have hp_c : ContinuousOn (pERegular μ) (Set.Icc 0 1) := by
    rw [funext (pERegular_def μ)]
    exact ((by fun_prop : ContinuousOn (fun z : ℝ ↦ z ^ 2 * (1 - z)) (Set.Icc 0 1)).mul
      hQ_c).div_const 4
  have hq_c : ContinuousOn (qERegular μ q kSq) (Set.Icc 0 1) := by
    rw [funext (qERegular_def μ q kSq)]
    exact ((ContinuousOn.div (by fun_prop) hQ_c hQ_ne).sub (by fun_prop)).add
      (by fun_prop) |>.add (by fun_prop)
  unfold energyInnerRegularIntegrand
  have hc := Complex.continuous_ofReal
  have hj := Complex.continuous_conj
  have hw1 : ContinuousOn (fun z ↦ μ * q * (1 - z) * wERegular μ zc z) (Set.Icc 0 1) :=
    (by fun_prop : ContinuousOn (fun z : ℝ ↦ μ * q * (1 - z)) (Set.Icc 0 1)).mul hw_c
  have hg1 : ContinuousOn (fun z ↦ μ * q * (1 - z) * z ^ 2 * hyperboloidalShiftPoly zc z)
      (Set.Icc 0 1) :=
    (by fun_prop : ContinuousOn (fun z : ℝ ↦ μ * q * (1 - z) * z ^ 2) (Set.Icc 0 1)).mul hg_c
  exact ((((((hc.comp_continuousOn hw_c).mul (hj.comp_continuousOn hχt₁)).mul hχt₂).add
    (((hc.comp_continuousOn hp_c).mul (hj.comp_continuousOn hχz₁)).mul hχz₂)).add
    (((hc.comp_continuousOn hq_c).mul (hj.comp_continuousOn hχ₁)).mul hχ₂)).add
    (((continuousOn_const.mul (hc.comp_continuousOn hw1)).mul
      (hj.comp_continuousOn hχ₁)).mul hχt₂)).add
    (((continuousOn_const.mul (hc.comp_continuousOn hw1)).mul
      (hj.comp_continuousOn hχt₁)).mul hχ₂) |>.add
    (((continuousOn_const.mul (hc.comp_continuousOn hg1)).mul
      (hj.comp_continuousOn hχ₁)).mul hχz₂) |>.add
    (((continuousOn_const.mul (hc.comp_continuousOn hg1)).mul
      (hj.comp_continuousOn hχz₁)).mul hχ₂)

/-- Right additivity of `energyInner` for continuous modes on $[0, 1]$ along a subextremal
Cauchy horizon root ($\mu^2 < 12$). -/
theorem energyInner_add_right_of_continuousOn {μ q kSq zc : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) {ξ₁ ξ₂ ξ₃ : HyperboloidalMode}
    (h₁ : ξ₁.ContinuousOnIcc) (h₂ : ξ₂.ContinuousOnIcc) (h₃ : ξ₃.ContinuousOnIcc) :
    energyInner μ q kSq (hyperboloidalHeightDeriv μ zc) ξ₁ (ξ₂ + ξ₃) =
      energyInner μ q kSq (hyperboloidalHeightDeriv μ zc) ξ₁ ξ₂ +
        energyInner μ q kSq (hyperboloidalHeightDeriv μ zc) ξ₁ ξ₃ := by
  have hzc : 0 < zc := pos_of_isCauchyHorizonRoot hroot
  rw [energyInner_eq_integral_regular hμ12 hroot, energyInner_eq_integral_regular hμ12 hroot,
    energyInner_eq_integral_regular hμ12 hroot]
  have hint12 : IntervalIntegrable (energyInnerRegularIntegrand μ q kSq zc ξ₁ ξ₂) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
      continuousOn_energyInnerRegularIntegrand q kSq hμ12 hzc
        h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2).intervalIntegrable
  have hint13 : IntervalIntegrable (energyInnerRegularIntegrand μ q kSq zc ξ₁ ξ₃) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
      continuousOn_energyInnerRegularIntegrand q kSq hμ12 hzc
        h₁.1 h₁.2.1 h₁.2.2 h₃.1 h₃.2.1 h₃.2.2).intervalIntegrable
  rw [← integral_add hint12 hint13]
  congr 1; ext z; unfold energyInnerRegularIntegrand
  simp only [HyperboloidalMode.add_χ, HyperboloidalMode.add_χ_z, HyperboloidalMode.add_χ_t]; ring

/-- Left additivity of `energyInner` for continuous modes on $[0, 1]$ along a subextremal
Cauchy horizon root ($\mu^2 < 12$). -/
theorem energyInner_add_left_of_continuousOn {μ q kSq zc : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) {ξ₁ ξ₂ ξ₃ : HyperboloidalMode}
    (h₁ : ξ₁.ContinuousOnIcc) (h₂ : ξ₂.ContinuousOnIcc) (h₃ : ξ₃.ContinuousOnIcc) :
    energyInner μ q kSq (hyperboloidalHeightDeriv μ zc) (ξ₁ + ξ₂) ξ₃ =
      energyInner μ q kSq (hyperboloidalHeightDeriv μ zc) ξ₁ ξ₃ +
        energyInner μ q kSq (hyperboloidalHeightDeriv μ zc) ξ₂ ξ₃ := by
  rw [← conj_energyInner, energyInner_add_right_of_continuousOn hμ12 hroot h₃ h₁ h₂, map_add,
    conj_energyInner, conj_energyInner]

private theorem energyInnerRegularIntegrand_self_re_nonneg {μ q kSq zc : ℝ} (hμ8 : μ ^ 2 < 8)
    (hkSq : 0 ≤ kSq) (hroot : IsCauchyHorizonRoot μ zc) (ξ : HyperboloidalMode) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (energyInnerRegularIntegrand μ q kSq zc ξ ξ z).re := by
  have hμ12 : μ ^ 2 < 12 := by linarith
  have hzc : 0 < zc := pos_of_isCauchyHorizonRoot hroot
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · rw [energyInnerRegularIntegrand_def, wERegular_def, pERegular_def, qERegular_def]; simp
  · rcases eq_or_lt_of_le hz.2 with rfl | hz1
    · have hw1 : 0 ≤ wERegular μ zc 1 := wERegular_nonneg hμ12 hzc zero_le_one le_rfl
      have hq1 : 0 ≤ 4 - 1 / 2 * μ ^ 2 + kSq := by linarith
      have heq : (energyInnerRegularIntegrand μ q kSq zc ξ ξ 1).re =
          wERegular μ zc 1 * Complex.normSq (ξ.χ_t 1) +
            (4 - 1 / 2 * μ ^ 2 + kSq) * Complex.normSq (ξ.χ 1) := by
        rw [energyInnerRegularIntegrand_def, pERegular_def, qERegular_def]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
        ring
      rw [heq]
      exact add_nonneg (mul_nonneg hw1 (Complex.normSq_nonneg _))
        (mul_nonneg hq1 (Complex.normSq_nonneg _))
    · rw [energyInnerRegularIntegrand_self_re_eq_squares hμ12 hroot hz0 hz1]
      have hw : 0 < wERegular μ zc z := wERegular_pos_of_pos hμ12 hzc hz0 hz1.le
      have hp : 0 ≤ pERegular μ z := by
        rw [pERegular_def]
        exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz1.le))
          (blackeningCubicFactor_pos_of_lt hμ12 hz0.le hz1.le).le) (by norm_num)
      have hV : 0 < (μ ^ 2 + 4) * z ^ 3 - 3 / 2 * μ ^ 2 * z ^ 4 + z ^ 2 * kSq := by
        have hz3 : 0 < z ^ 3 := pow_pos hz0 3
        have hz4_le : z ^ 4 ≤ z ^ 3 := by nlinarith [sq_pos_of_pos hz0]
        have h1 : 3 / 2 * μ ^ 2 * z ^ 4 ≤ 3 / 2 * μ ^ 2 * z ^ 3 :=
          mul_le_mul_of_nonneg_left hz4_le (by positivity)
        have h2 : 0 < (4 - 1 / 2 * μ ^ 2) * z ^ 3 := mul_pos (by linarith) hz3
        linarith [mul_nonneg (sq_nonneg z) hkSq]
      exact add_nonneg (add_nonneg (mul_nonneg hw.le (Complex.normSq_nonneg _))
        (mul_nonneg hp (Complex.normSq_nonneg _))) (mul_nonneg hV.le (Complex.normSq_nonneg _))

/-- **Non-Negativity of the Unshifted Scalar Energy**:
For $\mu^2 < 8$ and $\vec{k}^2 \ge 0$ along a Cauchy horizon root $z_c$, every continuous mode
state $\xi$ on $[0, 1]$ satisfies $E_\psi[\xi] \ge 0$. -/
theorem scalarEnergy_nonneg {μ q kSq zc : ℝ} (hμ8 : μ ^ 2 < 8) (hkSq : 0 ≤ kSq)
    (hroot : IsCauchyHorizonRoot μ zc) {ξ : HyperboloidalMode}
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1)) :
    0 ≤ scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc) ξ := by
  have hμ12 : μ ^ 2 < 12 := by linarith
  have hzc : 0 < zc := pos_of_isCauchyHorizonRoot hroot
  rw [scalarEnergy_def, energyInner_eq_integral_regular hμ12 hroot]
  have hcont_c := continuousOn_energyInnerRegularIntegrand q kSq hμ12 hzc hχ hχz hχt hχ hχz hχt
  have hint : IntervalIntegrable (energyInnerRegularIntegrand μ q kSq zc ξ ξ) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcont_c).intervalIntegrable
  have hre_int : (∫ z in (0 : ℝ)..1, energyInnerRegularIntegrand μ q kSq zc ξ ξ z).re =
      ∫ z in (0 : ℝ)..1, (energyInnerRegularIntegrand μ q kSq zc ξ ξ z).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  rw [hre_int]
  exact intervalIntegral.integral_nonneg zero_le_one
    fun z hz ↦ energyInnerRegularIntegrand_self_re_nonneg hμ8 hkSq hroot ξ hz

/-- **Positive-Definiteness of the Unshifted Scalar Energy**:
For $\mu^2 < 8$ and $\vec{k}^2 \ge 0$ along a Cauchy horizon root $z_c$, if a continuous mode
state $\xi$ on $[0, 1]$ satisfies $\chi(z_0) \ne 0$ or $\partial_\tau \chi(z_0) \ne 0$ at some
$z_0 \in (0, 1]$, then $E_\psi[\xi] > 0$. -/
theorem scalarEnergy_pos_of_ne_zero {μ q kSq zc : ℝ} (hμ8 : μ ^ 2 < 8) (hkSq : 0 ≤ kSq)
    (hroot : IsCauchyHorizonRoot μ zc) {ξ : HyperboloidalMode}
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1))
    {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Ioc (0 : ℝ) 1) (hne : ξ.χ z₀ ≠ 0 ∨ ξ.χ_t z₀ ≠ 0) :
    0 < scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc) ξ := by
  have hμ12 : μ ^ 2 < 12 := by linarith
  have hzc : 0 < zc := pos_of_isCauchyHorizonRoot hroot
  rw [scalarEnergy_def, energyInner_eq_integral_regular hμ12 hroot]
  have hcont_c := continuousOn_energyInnerRegularIntegrand q kSq hμ12 hzc hχ hχz hχt hχ hχz hχt
  have hcont_re : ContinuousOn (fun z ↦ (energyInnerRegularIntegrand μ q kSq zc ξ ξ z).re)
      (Set.Icc 0 1) := Complex.continuous_re.comp_continuousOn hcont_c
  have hint : IntervalIntegrable (energyInnerRegularIntegrand μ q kSq zc ξ ξ) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcont_c).intervalIntegrable
  have hre_int : (∫ z in (0 : ℝ)..1, energyInnerRegularIntegrand μ q kSq zc ξ ξ z).re =
      ∫ z in (0 : ℝ)..1, (energyInnerRegularIntegrand μ q kSq zc ξ ξ z).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  rw [hre_int]
  have hpos_z₀ : 0 < (energyInnerRegularIntegrand μ q kSq zc ξ ξ z₀).re := by
    rcases eq_or_lt_of_le hz₀.2 with rfl | hz1
    · have hw1 : 0 < wERegular μ zc 1 := wERegular_pos_of_pos hμ12 hzc zero_lt_one le_rfl
      have hq1 : 0 < 4 - 1 / 2 * μ ^ 2 + kSq := by linarith
      have heq : (energyInnerRegularIntegrand μ q kSq zc ξ ξ 1).re =
          wERegular μ zc 1 * Complex.normSq (ξ.χ_t 1) +
            (4 - 1 / 2 * μ ^ 2 + kSq) * Complex.normSq (ξ.χ 1) := by
        rw [energyInnerRegularIntegrand_def, pERegular_def, qERegular_def]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
        ring
      rw [heq]
      rcases hne with hχ1 | hχt1
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg hw1.le (Complex.normSq_nonneg _)) (mul_pos hq1 (Complex.normSq_pos.mpr hχ1))
      · exact add_pos_of_pos_of_nonneg
          (mul_pos hw1 (Complex.normSq_pos.mpr hχt1)) (mul_nonneg hq1.le (Complex.normSq_nonneg _))
    · rw [energyInnerRegularIntegrand_self_re_eq_squares hμ12 hroot hz₀.1 hz1]
      have hw : 0 < wERegular μ zc z₀ := wERegular_pos_of_pos hμ12 hzc hz₀.1 hz1.le
      have hp : 0 ≤ pERegular μ z₀ := by
        rw [pERegular_def]
        exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg z₀) (sub_nonneg.mpr hz1.le))
          (blackeningCubicFactor_pos_of_lt hμ12 hz₀.1.le hz1.le).le) (by norm_num)
      have hV : 0 < (μ ^ 2 + 4) * z₀ ^ 3 - 3 / 2 * μ ^ 2 * z₀ ^ 4 + z₀ ^ 2 * kSq := by
        have hz3 : 0 < z₀ ^ 3 := pow_pos hz₀.1 3
        have hz4_le : z₀ ^ 4 ≤ z₀ ^ 3 := by nlinarith [sq_pos_of_pos hz₀.1]
        have h1 : 3 / 2 * μ ^ 2 * z₀ ^ 4 ≤ 3 / 2 * μ ^ 2 * z₀ ^ 3 :=
          mul_le_mul_of_nonneg_left hz4_le (by positivity)
        have h2 : 0 < (4 - 1 / 2 * μ ^ 2) * z₀ ^ 3 := mul_pos (by linarith) hz3
        linarith [mul_nonneg (sq_nonneg z₀) hkSq]
      by_cases hχ0 : ξ.χ z₀ = 0
      · rcases hne with h | hχt0
        · exact absurd hχ0 h
        · have h1 : 0 < wERegular μ zc z₀ *
              Complex.normSq (ξ.χ_t z₀ - Complex.I * ((μ * q * (1 - z₀)) : ℝ) * ξ.χ z₀) := by
            rw [hχ0, mul_zero, sub_zero]
            exact mul_pos hw (Complex.normSq_pos.mpr hχt0)
          linarith [mul_nonneg hp (Complex.normSq_nonneg (ξ.χ_z z₀ +
            Complex.I * ((μ * q * (1 - z₀) * hyperboloidalHeightDeriv μ zc z₀) : ℝ) * ξ.χ z₀)),
            mul_nonneg hV.le (Complex.normSq_nonneg (ξ.χ z₀))]
      · have h3 : 0 < ((μ ^ 2 + 4) * z₀ ^ 3 - 3 / 2 * μ ^ 2 * z₀ ^ 4 + z₀ ^ 2 * kSq) *
            Complex.normSq (ξ.χ z₀) := mul_pos hV (Complex.normSq_pos.mpr hχ0)
        linarith [mul_nonneg hw.le (Complex.normSq_nonneg (ξ.χ_t z₀ -
          Complex.I * ((μ * q * (1 - z₀)) : ℝ) * ξ.χ z₀)),
          mul_nonneg hp (Complex.normSq_nonneg (ξ.χ_z z₀ +
            Complex.I * ((μ * q * (1 - z₀) * hyperboloidalHeightDeriv μ zc z₀) : ℝ) * ξ.χ z₀))]
  exact intervalIntegral.integral_pos zero_lt_one hcont_re
    (fun z hz ↦ energyInnerRegularIntegrand_self_re_nonneg hμ8 hkSq hroot ξ ⟨hz.1.le, hz.2⟩)
    ⟨z₀, ⟨hz₀.1.le, hz₀.2⟩, hpos_z₀⟩

/-! ### $C^1([0, 1])$ Energy Positive-Definiteness up to $\mu^2 \le 11$ -/

/-- Bernstein-form effective potential numerator after integrating by parts with
$B(z) = -\frac{\mu^2}{4} z^4 (1 - z) |\chi(z)|^2$ on $[0, 1]$:
$(4 - \frac{\mu^2}{4} z) Q(z) - \frac{\mu^4}{4} z^3 (1 - z)$.
Every Bernstein coefficient is strictly positive on $[0, 1]$ for all $\mu^2 \le 11$,
covering the paper's benchmark parameters $\mu = 2.9$ ($\mu^2 = 8.41$) and
$\mu = 3.1$ ($\mu^2 = 9.61$). -/
private def shiftedEnergyBernsteinPoly (μ z : ℝ) : ℝ :=
  16 * (1 - z) ^ 4 +
    4 * (20 - μ ^ 2 / 4) * z * (1 - z) ^ 3 +
    6 * (80 / 3 - 2 / 3 * μ ^ 2) * z ^ 2 * (1 - z) ^ 2 +
    4 * (36 - 5 / 2 * μ ^ 2 - μ ^ 4 / 16) * z ^ 3 * (1 - z) +
    (12 - μ ^ 2) * (16 - μ ^ 2) / 4 * z ^ 4

private lemma shiftedEnergyBernsteinPoly_eq (μ z : ℝ) :
    shiftedEnergyBernsteinPoly μ z =
      (4 - μ ^ 2 / 4 * z) * blackeningCubicFactor μ z - μ ^ 4 / 4 * z ^ 3 * (1 - z) := by
  unfold shiftedEnergyBernsteinPoly
  rw [blackeningCubicFactor_def]
  ring

private lemma shiftedEnergyBernsteinPoly_pos {μ z : ℝ} (hμ11 : μ ^ 2 ≤ 11)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < shiftedEnergyBernsteinPoly μ z := by
  have h1mz : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hc0 : (0 : ℝ) < 16 := by norm_num
  have hc1 : 0 < 20 - μ ^ 2 / 4 := by linarith
  have hc2 : 0 < 80 / 3 - 2 / 3 * μ ^ 2 := by linarith
  have hc3 : 0 < 36 - 5 / 2 * μ ^ 2 - μ ^ 4 / 16 := by
    have hμ0 : 0 ≤ μ ^ 2 := sq_nonneg μ
    nlinarith
  have hc4 : 0 < (12 - μ ^ 2) * (16 - μ ^ 2) / 4 := by
    have h1 : 0 < 12 - μ ^ 2 := by linarith
    have h2 : 0 < 16 - μ ^ 2 := by linarith
    positivity
  have hsum_pos : 0 < (1 - z) ^ 4 + z ^ 4 := by
    rcases le_or_gt z (1 / 2) with hz_le | hz_gt
    · have h1 : (1 / 2 : ℝ) ≤ 1 - z := by linarith
      have h2 : (1 / 2 : ℝ) ^ 4 ≤ (1 - z) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      linarith [pow_nonneg hz0 4]
    · have h1 : (1 / 2 : ℝ) ≤ z := by linarith
      have h2 : (1 / 2 : ℝ) ^ 4 ≤ z ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      linarith [pow_nonneg h1mz 4]
  have ht1 : 0 ≤ 4 * (20 - μ ^ 2 / 4) * z * (1 - z) ^ 3 := by positivity
  have ht2 : 0 ≤ 6 * (80 / 3 - 2 / 3 * μ ^ 2) * z ^ 2 * (1 - z) ^ 2 := by positivity
  have ht3 : 0 ≤ 4 * (36 - 5 / 2 * μ ^ 2 - μ ^ 4 / 16) * z ^ 3 * (1 - z) := by positivity
  unfold shiftedEnergyBernsteinPoly
  have h04 : 0 < 16 * (1 - z) ^ 4 + (12 - μ ^ 2) * (16 - μ ^ 2) / 4 * z ^ 4 := by
    nlinarith [pow_nonneg h1mz 4, pow_nonneg hz0 4]
  linarith

private def shiftedEnergyIntegrand (μ q kSq zc : ℝ) (ξ : HyperboloidalMode) (z : ℝ) : ℝ :=
  wERegular μ zc z *
      Complex.normSq (ξ.χ_t z - Complex.I * ((μ * q * (1 - z)) : ℝ) * ξ.χ z) +
    pERegular μ z *
      Complex.normSq (ξ.χ_z z +
        Complex.I * ((μ * q * (4 * hyperboloidalShiftPoly zc z /
          blackeningCubicFactor μ z)) : ℝ) * ξ.χ z -
        ((μ ^ 2 * z ^ 2 / blackeningCubicFactor μ z : ℝ) : ℂ) * ξ.χ z) +
    (z ^ 3 * (shiftedEnergyBernsteinPoly μ z / blackeningCubicFactor μ z) + z ^ 2 * kSq) *
      Complex.normSq (ξ.χ z)

private lemma continuousOn_shiftedEnergyIntegrand {μ zc : ℝ} (q kSq : ℝ) (hμ12 : μ ^ 2 < 12)
    (hzc : 0 < zc) {ξ : HyperboloidalMode} (hχ : ContinuousOn ξ.χ (Set.Icc 0 1))
    (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1)) (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1)) :
    ContinuousOn (shiftedEnergyIntegrand μ q kSq zc ξ) (Set.Icc 0 1) := by
  have hQ_ne : ∀ z ∈ Set.Icc (0 : ℝ) 1, blackeningCubicFactor μ z ≠ 0 := fun z hz ↦
    (blackeningCubicFactor_pos_of_lt hμ12 hz.1 hz.2).ne'
  have hQ_cont : ContinuousOn (blackeningCubicFactor μ) (Set.Icc 0 1) := by
    rw [funext (blackeningCubicFactor_def μ)]; fun_prop
  have hd_ne : (3 * zc ^ 2 + 2 * zc + 1) * (zc ^ 2 + 2 * zc + 3) ≠ 0 := by positivity
  have hg_cont : ContinuousOn (hyperboloidalShiftPoly zc) (Set.Icc 0 1) := by
    rw [funext (hyperboloidalShiftPoly_def zc)]; fun_prop
  have hw_cont : ContinuousOn (wERegular μ zc) (Set.Icc 0 1) := by
    rw [funext (wERegular_def μ zc)]
    simp only [shiftOneAddFactor_def]
    exact (((((continuousOn_const.mul (continuousOn_pow 2)).mul (by fun_prop)).mul
      (continuousOn_const.sub hg_cont)).div
      (continuousOn_const.mul hQ_cont) fun z hz ↦ mul_ne_zero hd_ne (hQ_ne z hz)))
  have hp_cont : ContinuousOn (pERegular μ) (Set.Icc 0 1) := by
    rw [funext (pERegular_def μ)]
    exact (((continuousOn_pow 2).mul (by fun_prop)).mul hQ_cont).div_const 4
  have hs1_cont : ContinuousOn (fun z : ℝ ↦
      ((μ * q * (4 * hyperboloidalShiftPoly zc z / blackeningCubicFactor μ z) : ℝ) : ℂ))
      (Set.Icc 0 1) := by
    apply Complex.continuous_ofReal.comp_continuousOn
    exact continuousOn_const.mul ((continuousOn_const.mul hg_cont).div hQ_cont hQ_ne)
  have hs2_cont : ContinuousOn (fun z : ℝ ↦
      ((μ ^ 2 * z ^ 2 / blackeningCubicFactor μ z : ℝ) : ℂ)) (Set.Icc 0 1) := by
    apply Complex.continuous_ofReal.comp_continuousOn
    exact (continuousOn_const.mul (continuousOn_pow 2)).div hQ_cont hQ_ne
  have hpoly_cont : ContinuousOn (shiftedEnergyBernsteinPoly μ) (Set.Icc 0 1) := by
    unfold shiftedEnergyBernsteinPoly; fun_prop
  have hterm1 : ContinuousOn (fun z ↦ wERegular μ zc z *
      Complex.normSq (ξ.χ_t z - Complex.I * ((μ * q * (1 - z)) : ℝ) * ξ.χ z))
      (Set.Icc 0 1) := by
    refine hw_cont.mul (Complex.continuous_normSq.comp_continuousOn ?_)
    exact hχt.sub ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (by fun_prop))).mul hχ)
  have hterm2 : ContinuousOn (fun z ↦ pERegular μ z * Complex.normSq (ξ.χ_z z +
      Complex.I * ((μ * q * (4 * hyperboloidalShiftPoly zc z /
        blackeningCubicFactor μ z)) : ℝ) * ξ.χ z -
      ((μ ^ 2 * z ^ 2 / blackeningCubicFactor μ z : ℝ) : ℂ) * ξ.χ z)) (Set.Icc 0 1) := by
    refine hp_cont.mul (Complex.continuous_normSq.comp_continuousOn ?_)
    exact (hχz.add ((continuousOn_const.mul hs1_cont).mul hχ)).sub (hs2_cont.mul hχ)
  have hterm3 : ContinuousOn (fun z ↦ (z ^ 3 * (shiftedEnergyBernsteinPoly μ z /
      blackeningCubicFactor μ z) + z ^ 2 * kSq) * Complex.normSq (ξ.χ z)) (Set.Icc 0 1) := by
    refine (((continuousOn_pow 3).mul (hpoly_cont.div hQ_cont hQ_ne)).add
      ((continuousOn_pow 2).mul continuousOn_const)).mul
      (Complex.continuous_normSq.comp_continuousOn hχ)
  unfold shiftedEnergyIntegrand
  exact (hterm1.add hterm2).add hterm3

private lemma shiftedEnergyIntegrand_eq_add_bdryDeriv {μ q kSq zc z : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) (hz0 : 0 < z) (hz1 : z < 1) (ξ : HyperboloidalMode) :
    shiftedEnergyIntegrand μ q kSq zc ξ z =
      (energyInnerRegularIntegrand μ q kSq zc ξ ξ z).re +
        (μ ^ 2 / 4 * (5 * z ^ 4 - 4 * z ^ 3) * Complex.normSq (ξ.χ z) -
          2 * (μ ^ 2 / 4) * z ^ 4 * (1 - z) * (starRingEnd ℂ (ξ.χ z) * ξ.χ_z z).re) := by
  have hQ : blackeningCubicFactor μ z ≠ 0 :=
    (blackeningCubicFactor_pos_of_lt hμ12 hz0.le hz1.le).ne'
  have h1mz : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.ne'
  have hgam := mul_hyperboloidalBlackening_heightDeriv_eq_shiftPoly hμ12 hroot hz0.ne' hz1
  have hshift : (1 - z) * hyperboloidalHeightDeriv μ zc z =
      4 * hyperboloidalShiftPoly zc z / blackeningCubicFactor μ z := by
    rw [← hgam, hyperboloidalBlackening_eq_factor μ hz0.ne']
    field_simp [hz0.ne', h1mz, hQ]
  have hp_sq : pERegular μ z * (μ ^ 2 * z ^ 2 / blackeningCubicFactor μ z) ^ 2 =
      μ ^ 4 / 4 * z ^ 6 * (1 - z) / blackeningCubicFactor μ z := by
    rw [pERegular_def]; field_simp [hQ]
  have hp_lin : pERegular μ z * (μ ^ 2 * z ^ 2 / blackeningCubicFactor μ z) =
      μ ^ 2 / 4 * z ^ 4 * (1 - z) := by
    rw [pERegular_def]; field_simp [hQ]
  have hpot : z ^ 3 * (shiftedEnergyBernsteinPoly μ z / blackeningCubicFactor μ z) =
      ((μ ^ 2 + 4) * z ^ 3 - 3 / 2 * μ ^ 2 * z ^ 4) +
        μ ^ 2 / 4 * (5 * z ^ 4 - 4 * z ^ 3) -
        μ ^ 4 / 4 * z ^ 6 * (1 - z) / blackeningCubicFactor μ z := by
    rw [shiftedEnergyBernsteinPoly_eq]
    field_simp [hQ]
    rw [blackeningCubicFactor_def]
    ring
  rw [energyInnerRegularIntegrand_self_re_eq_squares hμ12 hroot hz0 hz1,
    shiftedEnergyIntegrand,
    show μ * q * (1 - z) * hyperboloidalHeightDeriv μ zc z =
      μ * q * ((1 - z) * hyperboloidalHeightDeriv μ zc z) from by ring, hshift]
  set s : ℝ := μ ^ 2 * z ^ 2 / blackeningCubicFactor μ z
  set Dz : ℂ := ξ.χ_z z +
    Complex.I * ((μ * q * (4 * hyperboloidalShiftPoly zc z / blackeningCubicFactor μ z)) : ℝ) *
      ξ.χ z
  have hDz_re : (starRingEnd ℂ (ξ.χ z) * Dz).re = (starRingEnd ℂ (ξ.χ z) * ξ.χ_z z).re := by
    dsimp only [Dz]
    simp only [mul_add, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hnorm_shift : Complex.normSq (Dz - (s : ℂ) * ξ.χ z) =
      Complex.normSq Dz - 2 * s * (starRingEnd ℂ (ξ.χ z) * ξ.χ_z z).re +
        s ^ 2 * Complex.normSq (ξ.χ z) := by
    rw [← hDz_re]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hnorm_shift]
  linear_combination Complex.normSq (ξ.χ z) * hpot + Complex.normSq (ξ.χ z) * hp_sq -
    2 * (starRingEnd ℂ (ξ.χ z) * ξ.χ_z z).re * hp_lin

private lemma scalarEnergy_eq_integral_shifted {μ q kSq zc : ℝ} (hμ12 : μ ^ 2 < 12)
    (hroot : IsCauchyHorizonRoot μ zc) {ξ : HyperboloidalMode}
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1))
    (hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ξ.χ (ξ.χ_z z) z) :
    scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc) ξ =
      ∫ z in (0 : ℝ)..1, shiftedEnergyIntegrand μ q kSq zc ξ z := by
  have hzc : 0 < zc := pos_of_isCauchyHorizonRoot hroot
  rw [scalarEnergy_def, energyInner_eq_integral_regular hμ12 hroot]
  have hcont_c := continuousOn_energyInnerRegularIntegrand q kSq hμ12 hzc hχ hχz hχt hχ hχz hχt
  have hint_c : IntervalIntegrable (energyInnerRegularIntegrand μ q kSq zc ξ ξ) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcont_c).intervalIntegrable
  have hre_int : (∫ z in (0 : ℝ)..1, energyInnerRegularIntegrand μ q kSq zc ξ ξ z).re =
      ∫ z in (0 : ℝ)..1, (energyInnerRegularIntegrand μ q kSq zc ξ ξ z).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint_c).symm
  rw [hre_int]
  let B : ℝ → ℝ := fun z ↦ -(μ ^ 2 / 4) * z ^ 4 * (1 - z) * Complex.normSq (ξ.χ z)
  let Bp : ℝ → ℝ := fun z ↦
    μ ^ 2 / 4 * (5 * z ^ 4 - 4 * z ^ 3) * Complex.normSq (ξ.χ z) -
      2 * (μ ^ 2 / 4) * z ^ 4 * (1 - z) * (starRingEnd ℂ (ξ.χ z) * ξ.χ_z z).re
  have hB_cont : ContinuousOn B (Set.Icc 0 1) :=
    (by fun_prop : ContinuousOn (fun z : ℝ ↦ -(μ ^ 2 / 4) * z ^ 4 * (1 - z)) (Set.Icc 0 1)).mul
      (Complex.continuous_normSq.comp_continuousOn hχ)
  have hBp_cont : ContinuousOn Bp (Set.Icc 0 1) := by
    have hns : ContinuousOn (fun z ↦ Complex.normSq (ξ.χ z)) (Set.Icc 0 1) :=
      Complex.continuous_normSq.comp_continuousOn hχ
    have hre : ContinuousOn (fun z ↦ (starRingEnd ℂ (ξ.χ z) * ξ.χ_z z).re) (Set.Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn hχ).mul hχz)
    exact ((by fun_prop : ContinuousOn (fun z : ℝ ↦
        μ ^ 2 / 4 * (5 * z ^ 4 - 4 * z ^ 3)) (Set.Icc 0 1)).mul hns).sub
      ((by fun_prop : ContinuousOn (fun z : ℝ ↦
        2 * (μ ^ 2 / 4) * z ^ 4 * (1 - z)) (Set.Icc 0 1)).mul hre)
  have hB_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt B (Bp z) z := fun z hz ↦ by
    have hχ_d : HasDerivAt ξ.χ (ξ.χ_z z) z := hderiv z hz
    have hns_d : HasDerivAt (fun x ↦ Complex.normSq (ξ.χ x))
        (2 * (starRingEnd ℂ (ξ.χ z) * ξ.χ_z z).re) z := by
      have hmul : HasDerivAt (fun x ↦ starRingEnd ℂ (ξ.χ x) * ξ.χ x)
          (starRingEnd ℂ (ξ.χ_z z) * ξ.χ z + starRingEnd ℂ (ξ.χ z) * ξ.χ_z z) z :=
        (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt z hχ_d).mul hχ_d
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hmul
      refine (hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
          change Complex.normSq (ξ.χ x) = (starRingEnd ℂ (ξ.χ x) * ξ.χ x).re
          rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re])).congr_deriv ?_
      simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    have hpoly_d : HasDerivAt (fun x : ℝ ↦ -(μ ^ 2 / 4) * x ^ 4 * (1 - x))
        (μ ^ 2 / 4 * (5 * z ^ 4 - 4 * z ^ 3)) z := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(μ ^ 2 / 4) * x ^ 4)
          (-(μ ^ 2 / 4) * (4 * z ^ 3)) z :=
        ((hasDerivAt_pow 4 z).const_mul (-(μ ^ 2 / 4))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) z := by
        simpa [Pi.sub_def] using (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)
      exact (h1.mul h2).congr_deriv (by ring)
    exact (hpoly_d.mul hns_d).congr_deriv (by dsimp only [Bp]; ring)
  have hftc : ∫ z in (0 : ℝ)..1, Bp z = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hB_cont hB_deriv
      (hBp_cont.intervalIntegrable_of_Icc zero_le_one)]
    dsimp only [B]; ring
  have hE_int : IntervalIntegrable
      (fun z ↦ (energyInnerRegularIntegrand μ q kSq zc ξ ξ z).re) volume 0 1 :=
    (Complex.continuous_re.comp_continuousOn hcont_c).intervalIntegrable_of_Icc zero_le_one
  have hBp_int : IntervalIntegrable Bp volume 0 1 := hBp_cont.intervalIntegrable_of_Icc zero_le_one
  have hadd : (∫ z in (0 : ℝ)..1, (energyInnerRegularIntegrand μ q kSq zc ξ ξ z).re) =
      ∫ z in (0 : ℝ)..1, ((energyInnerRegularIntegrand μ q kSq zc ξ ξ z).re + Bp z) := by
    rw [intervalIntegral.integral_add hE_int hBp_int, hftc, add_zero]
  rw [hadd]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume)]
    with z hz hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  have hz1 : z < 1 := lt_of_le_of_ne hmem.2 fun h1 ↦ hz (by simp [h1])
  exact (shiftedEnergyIntegrand_eq_add_bdryDeriv hμ12 hroot hmem.1 hz1 ξ).symm

private lemma shiftedEnergyIntegrand_nonneg {μ q kSq zc : ℝ} (hμ11 : μ ^ 2 ≤ 11)
    (hkSq : 0 ≤ kSq) (hroot : IsCauchyHorizonRoot μ zc) (ξ : HyperboloidalMode) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ shiftedEnergyIntegrand μ q kSq zc ξ z := by
  have hμ12 : μ ^ 2 < 12 := by linarith
  have hzc : 0 < zc := pos_of_isCauchyHorizonRoot hroot
  have hw : 0 ≤ wERegular μ zc z := wERegular_nonneg hμ12 hzc hz.1 hz.2
  have hp : 0 ≤ pERegular μ z := by
    rw [pERegular_def]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz.2))
      (blackeningCubicFactor_pos_of_lt hμ12 hz.1 hz.2).le) (by norm_num)
  have hQ : 0 < blackeningCubicFactor μ z := blackeningCubicFactor_pos_of_lt hμ12 hz.1 hz.2
  have hpoly : 0 < shiftedEnergyBernsteinPoly μ z :=
    shiftedEnergyBernsteinPoly_pos hμ11 hz.1 hz.2
  have hV : 0 ≤ z ^ 3 * (shiftedEnergyBernsteinPoly μ z / blackeningCubicFactor μ z) +
      z ^ 2 * kSq :=
    add_nonneg (mul_nonneg (pow_nonneg hz.1 3) (div_nonneg hpoly.le hQ.le))
      (mul_nonneg (sq_nonneg z) hkSq)
  unfold shiftedEnergyIntegrand
  exact add_nonneg (add_nonneg (mul_nonneg hw (Complex.normSq_nonneg _))
    (mul_nonneg hp (Complex.normSq_nonneg _))) (mul_nonneg hV (Complex.normSq_nonneg _))

/-- **$C^1([0, 1])$ Non-Negativity of the Unshifted Scalar Energy**:
for all subextremal $\mu^2 \le 11$ (covering $\mu = 2.9$ and $\mu = 3.1$) and $\vec{k}^2 \ge 0$
along a Cauchy horizon root $z_c$, every $C^1([0, 1])$ mode state $\xi$ with $\partial_z \chi =
\chi_z$ on $(0, 1)$ satisfies $E_\psi[\xi] \ge 0$. -/
theorem scalarEnergy_nonneg_of_hasDerivAt {μ q kSq zc : ℝ} (hμ11 : μ ^ 2 ≤ 11) (hkSq : 0 ≤ kSq)
    (hroot : IsCauchyHorizonRoot μ zc) {ξ : HyperboloidalMode}
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1))
    (hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ξ.χ (ξ.χ_z z) z) :
    0 ≤ scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc) ξ := by
  have hμ12 : μ ^ 2 < 12 := by linarith
  rw [scalarEnergy_eq_integral_shifted hμ12 hroot hχ hχz hχt hderiv]
  exact intervalIntegral.integral_nonneg zero_le_one
    fun z hz ↦ shiftedEnergyIntegrand_nonneg hμ11 hkSq hroot ξ hz

/-- **$C^1([0, 1])$ Positive-Definiteness of the Unshifted Scalar Energy**:
for all subextremal $\mu^2 \le 11$ (covering $\mu = 2.9$ and $\mu = 3.1$) and $\vec{k}^2 \ge 0$
along a Cauchy horizon root $z_c$, if a $C^1([0, 1])$ mode state $\xi$ with $\partial_z \chi =
\chi_z$ on $(0, 1)$ satisfies $\chi(z_0) \ne 0$ or $\partial_\tau \chi(z_0) \ne 0$ at some
$z_0 \in (0, 1]$, then $E_\psi[\xi] > 0$. -/
theorem scalarEnergy_pos_of_hasDerivAt_ne_zero {μ q kSq zc : ℝ} (hμ11 : μ ^ 2 ≤ 11)
    (hkSq : 0 ≤ kSq) (hroot : IsCauchyHorizonRoot μ zc) {ξ : HyperboloidalMode}
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1))
    (hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ξ.χ (ξ.χ_z z) z)
    {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Ioc (0 : ℝ) 1) (hne : ξ.χ z₀ ≠ 0 ∨ ξ.χ_t z₀ ≠ 0) :
    0 < scalarEnergy μ q kSq (hyperboloidalHeightDeriv μ zc) ξ := by
  have hμ12 : μ ^ 2 < 12 := by linarith
  have hzc : 0 < zc := pos_of_isCauchyHorizonRoot hroot
  rw [scalarEnergy_eq_integral_shifted hμ12 hroot hχ hχz hχt hderiv]
  have hcont := continuousOn_shiftedEnergyIntegrand q kSq hμ12 hzc hχ hχz hχt
  have hpos_z₀ : 0 < shiftedEnergyIntegrand μ q kSq zc ξ z₀ := by
    have hw : 0 < wERegular μ zc z₀ := wERegular_pos_of_pos hμ12 hzc hz₀.1 hz₀.2
    have hp : 0 ≤ pERegular μ z₀ := by
      rw [pERegular_def]
      exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg z₀) (sub_nonneg.mpr hz₀.2))
        (blackeningCubicFactor_pos_of_lt hμ12 hz₀.1.le hz₀.2).le) (by norm_num)
    have hQ : 0 < blackeningCubicFactor μ z₀ :=
      blackeningCubicFactor_pos_of_lt hμ12 hz₀.1.le hz₀.2
    have hpoly : 0 < shiftedEnergyBernsteinPoly μ z₀ :=
      shiftedEnergyBernsteinPoly_pos hμ11 hz₀.1.le hz₀.2
    have hV : 0 < z₀ ^ 3 * (shiftedEnergyBernsteinPoly μ z₀ / blackeningCubicFactor μ z₀) +
        z₀ ^ 2 * kSq := by
      have hz3 : 0 < z₀ ^ 3 * (shiftedEnergyBernsteinPoly μ z₀ / blackeningCubicFactor μ z₀) :=
        mul_pos (pow_pos hz₀.1 3) (div_pos hpoly hQ)
      linarith [mul_nonneg (sq_nonneg z₀) hkSq]
    unfold shiftedEnergyIntegrand
    by_cases hχ0 : ξ.χ z₀ = 0
    · rcases hne with h | hχt0
      · exact absurd hχ0 h
      · have h1 : 0 < wERegular μ zc z₀ *
            Complex.normSq (ξ.χ_t z₀ - Complex.I * ((μ * q * (1 - z₀)) : ℝ) * ξ.χ z₀) := by
          rw [hχ0, mul_zero, sub_zero]
          exact mul_pos hw (Complex.normSq_pos.mpr hχt0)
        linarith [mul_nonneg hp (Complex.normSq_nonneg (ξ.χ_z z₀ +
          Complex.I * ((μ * q * (4 * hyperboloidalShiftPoly zc z₀ /
            blackeningCubicFactor μ z₀)) : ℝ) * ξ.χ z₀ -
          ((μ ^ 2 * z₀ ^ 2 / blackeningCubicFactor μ z₀ : ℝ) : ℂ) * ξ.χ z₀)),
          mul_nonneg hV.le (Complex.normSq_nonneg (ξ.χ z₀))]
    · have h3 : 0 < (z₀ ^ 3 * (shiftedEnergyBernsteinPoly μ z₀ / blackeningCubicFactor μ z₀) +
          z₀ ^ 2 * kSq) * Complex.normSq (ξ.χ z₀) :=
        mul_pos hV (Complex.normSq_pos.mpr hχ0)
      linarith [mul_nonneg hw.le (Complex.normSq_nonneg (ξ.χ_t z₀ -
        Complex.I * ((μ * q * (1 - z₀)) : ℝ) * ξ.χ z₀)),
        mul_nonneg hp (Complex.normSq_nonneg (ξ.χ_z z₀ +
          Complex.I * ((μ * q * (4 * hyperboloidalShiftPoly zc z₀ /
            blackeningCubicFactor μ z₀)) : ℝ) * ξ.χ z₀ -
          ((μ ^ 2 * z₀ ^ 2 / blackeningCubicFactor μ z₀ : ℝ) : ℂ) * ξ.χ z₀))]
  exact intervalIntegral.integral_pos zero_lt_one hcont
    (fun z hz ↦ shiftedEnergyIntegrand_nonneg hμ11 hkSq hroot ξ ⟨hz.1.le, hz.2⟩)
    ⟨z₀, ⟨hz₀.1.le, hz₀.2⟩, hpos_z₀⟩

end Papers.arxiv_2503_05871
