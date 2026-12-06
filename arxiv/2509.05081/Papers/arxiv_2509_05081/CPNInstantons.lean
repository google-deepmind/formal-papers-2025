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

public import Papers.arxiv_2509_05081.CPNModel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Topological Charge, Bogomol'nyi Bound, Instantons, and BPST Solutions

This module formalizes the topological charge, Bogomol'nyi bound, self-duality / anti-self-duality
instanton equations, and explicit $Q = \pm 1$ BPST instanton solutions of Section 2.1 of Ferko,
Galli, Huang, and Tartaglino-Mazzucchelli
(`arXiv:2509.05081v1`):

1. Antisymmetric 2D Levi-Civita symbol `eps2`, topological current `topoCurrent`, topological
   charge density `topoChargeDensity`, and its covariant derivative form
   `topoChargeDensity_eq_covDeriv` (Eqs. (2.22)–(2.23)).
2. Pointwise Bogomol'nyi identity `bogomolnyi_sq_identity`, pointwise inequality
   `cpnLagrangian_ge_two_pi_abs_topoChargeDensity`, and integrated action bound
   `action_ge_two_pi_abs_charge` ($\mathcal{S} \ge 2\pi |Q|$, Eqs. (2.24)–(2.25)).
3. Instanton condition `IsInstantonAt`, Bogomol'nyi saturation characterization
   `isInstantonAt_iff_bogomolnyi_eq`, vanishing stress tensor
   `cpnStressTensor_eq_zero_of_isInstantonAt`, and automatic satisfaction of `cpnEOM`
   (`cpnEOM_of_isInstantonAt`, Eq. (2.26)).
4. Explicit $Q = \pm 1$ BPST instanton `bpstInstanton` and pseudo-gauge field `bpstGaugeField`
   (Eqs. (2.27)–(2.33)), proving smoothness, unit normalization,
   `pseudoGaugeField_bpstInstanton_eq`, `isInstantonAt_bpstInstanton`, `cpnEOM_bpstInstanton`,
   and `cpnStressTensor_bpstInstanton`.

## Source correspondence

Corresponds to Section 2.1 (lines 839–956) of
`current_draft.tex`.
-/

public section

open Set Complex
open scoped Topology

namespace Papers.arxiv_2509_05081

noncomputable section

variable {N : ℕ}

/-! ### 1. Topological current, charge density, and Bogomol'nyi bound -/

/-- Two-dimensional Levi-Civita antisymmetric symbol $\epsilon^{01} = 1, \epsilon^{10} = -1$. -/
def eps2 (μ ν : Fin 2) : ℝ :=
  if μ = 0 ∧ ν = 1 then 1 else if μ = 1 ∧ ν = 0 then -1 else 0

@[simp] lemma eps2_zero_zero : eps2 0 0 = 0 := by simp [eps2]
@[simp] lemma eps2_zero_one : eps2 0 1 = 1 := by simp [eps2]
@[simp] lemma eps2_one_zero : eps2 1 0 = -1 := by simp [eps2]
@[simp] lemma eps2_one_one : eps2 1 1 = 0 := by simp [eps2]

/-- Topological current $j^\mu = \frac{i}{2\pi} \epsilon^{\mu\nu}(\partial_\nu \phi^\dagger)\phi$
(Eq. (2.22)). -/
def topoCurrent (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) (μ : Fin 2) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∑ ν : Fin 2, eps2 μ ν * (Complex.I * inner ℂ (coordDeriv ν φ x) (φ x)).re

theorem topoCurrent_def (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) (μ : Fin 2) :
    topoCurrent φ x μ =
      (1 / (2 * Real.pi)) *
        ∑ ν : Fin 2, eps2 μ ν * (Complex.I * inner ℂ (coordDeriv ν φ x) (φ x)).re := by rfl

/-- Topological charge density $\rho = \partial_\mu j^\mu$ (Eq. (2.21b)). -/
def topoChargeDensity (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : ℝ :=
  ∑ μ : Fin 2, coordDeriv μ (fun y ↦ topoCurrent φ y μ) x

theorem topoChargeDensity_def (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    topoChargeDensity φ x = ∑ μ : Fin 2, coordDeriv μ (fun y ↦ topoCurrent φ y μ) x := by rfl

/-- Covariant derivative form of the topological charge density
$\rho = \frac{i}{2\pi}\epsilon^{\mu\nu}(D_\nu \phi)^\dagger (D_\mu \phi)$ on $C^2$ unit
multiplets (Eq. (2.23)). -/
theorem topoChargeDensity_eq_covDeriv {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    topoChargeDensity φ x =
      (1 / (2 * Real.pi)) *
        ∑ μ : Fin 2, ∑ ν : Fin 2,
          eps2 μ ν * (Complex.I * inner ℂ (covDeriv ν φ x) (covDeriv μ φ x)).re := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have hd : ∀ μ : Fin 2, DifferentiableAt ℝ (coordDeriv μ φ) x :=
    fun μ ↦ differentiableAt_coordDeriv hφ μ
  have hsymm : coordDeriv 0 (coordDeriv 1 φ) x = coordDeriv 1 (coordDeriv 0 φ) x :=
    coordDeriv_comm hφ 0 1
  have hcur : ∀ μ ν : Fin 2,
      coordDeriv μ (fun y ↦ (Complex.I * inner ℂ (coordDeriv ν φ y) (φ y)).re) x =
        (Complex.I * (inner ℂ (coordDeriv μ (coordDeriv ν φ) x) (φ x) +
          inner ℂ (coordDeriv ν φ x) (coordDeriv μ φ x))).re := by
    intro μ ν
    have hi : DifferentiableAt ℝ (fun y ↦ Complex.I * inner ℂ (coordDeriv ν φ y) (φ y)) x :=
      (differentiableAt_multiplet_inner (hd ν) hφx).const_mul Complex.I
    have hcd : HasFDerivAt (fun y ↦ Complex.re (Complex.I * inner ℂ (coordDeriv ν φ y) (φ y)))
        (Complex.reCLM.comp (fderiv ℝ (fun y ↦ Complex.I * inner ℂ (coordDeriv ν φ y) (φ y)) x))
        x := Complex.reCLM.hasFDerivAt.comp x hi.hasFDerivAt
    have hcm := congrArg Complex.re (coordDeriv_const_smul Complex.I
      (differentiableAt_multiplet_inner (hd ν) hφx) μ)
    rw [coordDeriv_multiplet_inner (hd ν) hφx μ, smul_eq_mul] at hcm
    rw [coordDeriv_def, hcd.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
    rw [← coordDeriv_def]
    exact hcm
  rw [topoChargeDensity_def]
  simp only [Fin.sum_univ_two, topoCurrent_def, eps2_zero_zero, eps2_zero_one, eps2_one_zero,
    eps2_one_one, zero_mul, one_mul, neg_one_mul, zero_add, add_zero]
  have h01 : coordDeriv 0 (fun y ↦ (1 / (2 * Real.pi)) *
      (Complex.I * inner ℂ (coordDeriv 1 φ y) (φ y)).re) x =
      (1 / (2 * Real.pi)) *
        (Complex.I * (inner ℂ (coordDeriv 0 (coordDeriv 1 φ) x) (φ x) +
          inner ℂ (coordDeriv 1 φ x) (coordDeriv 0 φ x))).re := by
    have hf : DifferentiableAt ℝ
        (fun y ↦ (Complex.I * inner ℂ (coordDeriv 1 φ y) (φ y)).re) x :=
      Complex.reCLM.differentiableAt.comp x
        ((differentiableAt_multiplet_inner (hd 1) hφx).const_mul Complex.I)
    have hfun : (fun y ↦ (1 / (2 * Real.pi)) *
        (Complex.I * inner ℂ (coordDeriv 1 φ y) (φ y)).re) =
      fun y ↦ (1 / (2 * Real.pi)) •
        (Complex.I * inner ℂ (coordDeriv 1 φ y) (φ y)).re := rfl
    rw [hfun, coordDeriv_const_smul (1 / (2 * Real.pi)) hf 0, smul_eq_mul, hcur 0 1]
  have h10 : coordDeriv 1 (fun y ↦ (1 / (2 * Real.pi)) *
      (-(Complex.I * inner ℂ (coordDeriv 0 φ y) (φ y)).re)) x =
      -(1 / (2 * Real.pi)) *
        (Complex.I * (inner ℂ (coordDeriv 1 (coordDeriv 0 φ) x) (φ x) +
          inner ℂ (coordDeriv 0 φ x) (coordDeriv 1 φ x))).re := by
    have hf : DifferentiableAt ℝ
        (fun y ↦ (Complex.I * inner ℂ (coordDeriv 0 φ y) (φ y)).re) x :=
      Complex.reCLM.differentiableAt.comp x
        ((differentiableAt_multiplet_inner (hd 0) hφx).const_mul Complex.I)
    have hfun : (fun y ↦ (1 / (2 * Real.pi)) *
        (-(Complex.I * inner ℂ (coordDeriv 0 φ y) (φ y)).re)) =
      fun y ↦ (-(1 / (2 * Real.pi))) •
        (Complex.I * inner ℂ (coordDeriv 0 φ y) (φ y)).re := by
      ext y; simp [smul_eq_mul]
    rw [hfun, coordDeriv_const_smul (-(1 / (2 * Real.pi))) hf 1, smul_eq_mul, hcur 1 0]
  rw [h01, h10, hsymm]
  have hcov : ∀ μ ν : Fin 2,
      inner ℂ (covDeriv μ φ x) (covDeriv ν φ x) =
        inner ℂ (coordDeriv μ φ x) (coordDeriv ν φ x) +
          inner ℂ (φ x) (coordDeriv μ φ x) * inner ℂ (φ x) (coordDeriv ν φ x) := by
    intro μ ν
    rw [covDeriv_def, covDeriv_def, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_multiplet_self, hx, Complex.ofReal_one]
    have hnegμ := inner_coordDeriv_multiplet_eq_neg hφx hunit μ
    have hconjμ : starRingEnd ℂ (inner ℂ (φ x) (coordDeriv μ φ x)) =
        -inner ℂ (φ x) (coordDeriv μ φ x) := by
      rw [inner_conj_symm]; exact hnegμ
    rw [hnegμ, hconjμ]
    ring
  rw [hcov 1 0, hcov 0 1]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, zero_sub]
  ring

/-- Dual instanton combination $(D_\mu \phi) + s i \epsilon_{\mu\nu} (D^\nu \phi)$ for
$s \in \{1, -1\}$ (Eq. (2.24)). -/
def bogomolnyiVec (s : ℝ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D)
    (μ : Fin 2) : Multiplet N :=
  covDeriv μ φ x + ((s : ℂ) * Complex.I) • ∑ ν : Fin 2, (eps2 μ ν : ℂ) • covDeriv ν φ x

theorem bogomolnyiVec_def (s : ℝ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D)
    (μ : Fin 2) :
    bogomolnyiVec s φ x μ =
      covDeriv μ φ x + ((s : ℂ) * Complex.I) • ∑ ν : Fin 2, (eps2 μ ν : ℂ) • covDeriv ν φ x := by
  rfl

/-- Pointwise Bogomol'nyi identity $|D_\mu \phi + s i \epsilon_{\mu\nu} D^\nu \phi|^2 =
2\mathcal{L} - 4\pi s \rho$ for $s = \pm 1$ (Eqs. (2.24)–(2.25)). -/
theorem bogomolnyi_sq_identity {s : ℝ} (hs : s = 1 ∨ s = -1)
    {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    ∑ μ : Fin 2, ‖bogomolnyiVec s φ x μ‖ ^ 2 =
      2 * cpnLagrangian φ x - 4 * Real.pi * s * topoChargeDensity φ x := by
  have hrho := topoChargeDensity_eq_covDeriv hφ hunit
  have hsum : ∑ μ : Fin 2, ‖bogomolnyiVec s φ x μ‖ ^ 2 =
      2 * cpnLagrangian φ x +
        4 * s * (Complex.I * inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)).re := by
    simp only [Fin.sum_univ_two, bogomolnyiVec_def, eps2_zero_zero, eps2_zero_one, eps2_one_zero,
      eps2_one_one, Complex.ofReal_zero, zero_smul, Complex.ofReal_one, one_smul,
      Complex.ofReal_neg, neg_smul, zero_add, add_zero, cpnLagrangian_def]
    have h0 := congrArg Complex.re
      (inner_multiplet_self (covDeriv 0 φ x + ((s : ℂ) * Complex.I) • covDeriv 1 φ x))
    have h1 := congrArg Complex.re
      (inner_multiplet_self (covDeriv 1 φ x + ((s : ℂ) * Complex.I) • (-covDeriv 0 φ x)))
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_multiplet_self, inner_multiplet_self] at h0
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right,
      inner_multiplet_self, inner_multiplet_self] at h1
    have hconj : starRingEnd ℂ ((s : ℂ) * Complex.I) = -(s : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal]
    have h01 : inner ℂ (covDeriv 1 φ x) (covDeriv 0 φ x) =
        starRingEnd ℂ (inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)) := by
      rw [inner_conj_symm]
    rw [hconj, h01] at h0 h1
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.mul_im, Complex.neg_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one,
      zero_sub, mul_neg] at h0 h1
    rw [norm_neg] at h1
    have hIz : (Complex.I * inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)).re =
        -(inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)).im := by
      simp [Complex.mul_re]
    rcases hs with rfl | rfl <;> linarith [h0, h1, hIz]
  rw [hsum, hrho]
  simp only [Fin.sum_univ_two, eps2_zero_zero, eps2_zero_one, eps2_one_zero, eps2_one_one,
    zero_mul, one_mul, neg_one_mul, zero_add, add_zero]
  have h01 : inner ℂ (covDeriv 1 φ x) (covDeriv 0 φ x) =
      starRingEnd ℂ (inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)) := by
    rw [inner_conj_symm]
  have him : (Complex.I * inner ℂ (covDeriv 1 φ x) (covDeriv 0 φ x)).re =
      -(Complex.I * inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)).re := by
    rw [h01, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_re]
    simp [Complex.I_re, Complex.I_im]
  rw [him]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  linarith

/-- Pointwise Bogomol'nyi inequality $\mathcal{L}(x) \ge 2\pi |\rho(x)|$ (Eq. (2.25)). -/
theorem cpnLagrangian_ge_two_pi_abs_topoChargeDensity {φ : Spacetime2D → Multiplet N}
    {x : Spacetime2D} (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    2 * Real.pi * |topoChargeDensity φ x| ≤ cpnLagrangian φ x := by
  have hpos := bogomolnyi_sq_identity (Or.inl rfl) hφ hunit
  have hneg := bogomolnyi_sq_identity (Or.inr rfl) hφ hunit
  have hnn1 : 0 ≤ ∑ μ : Fin 2, ‖bogomolnyiVec 1 φ x μ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∑ μ : Fin 2, ‖bogomolnyiVec (-1) φ x μ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hpos] at hnn1
  rw [hneg] at hnn2
  rcases abs_cases (topoChargeDensity φ x) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs] <;> linarith

/-- Integrated Bogomol'nyi action bound $\mathcal{S} = \int \mathcal{L} \ge 2\pi |Q|$
(Eq. (2.25)). -/
theorem action_ge_two_pi_abs_charge {φ : Spacetime2D → Multiplet N}
    (hφ : ∀ x, ContDiffAt ℝ 2 φ x) (hunit : ∀ x, ‖φ x‖ ^ 2 = 1)
    (hL : MeasureTheory.Integrable (cpnLagrangian φ))
    (hrho : MeasureTheory.Integrable (topoChargeDensity φ)) :
    2 * Real.pi * |∫ x, topoChargeDensity φ x| ≤ ∫ x, cpnLagrangian φ x := by
  have hpt : ∀ x, 2 * Real.pi * |topoChargeDensity φ x| ≤ cpnLagrangian φ x :=
    fun x ↦ cpnLagrangian_ge_two_pi_abs_topoChargeDensity (hφ x) (Filter.Eventually.of_forall hunit)
  have h1 : |∫ x, topoChargeDensity φ x| ≤ ∫ x, |topoChargeDensity φ x| := by
    simpa [Real.norm_eq_abs] using
      MeasureTheory.norm_integral_le_integral_norm (topoChargeDensity φ)
  have h2 : 2 * Real.pi * |∫ x, topoChargeDensity φ x| ≤
      2 * Real.pi * ∫ x, |topoChargeDensity φ x| :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 2 * Real.pi * ∫ x, |topoChargeDensity φ x| =
      ∫ x, 2 * Real.pi * |topoChargeDensity φ x| :=
    (MeasureTheory.integral_const_mul (2 * Real.pi) _).symm
  have h4 : ∫ x, 2 * Real.pi * |topoChargeDensity φ x| ≤ ∫ x, cpnLagrangian φ x :=
    MeasureTheory.integral_mono (hrho.abs.const_mul (2 * Real.pi)) hL hpt
  linarith

/-! ### 2. Instanton self-duality, vanishing stress tensor, and EOM -/

/-- Self-dual / anti-self-dual instanton condition $D_\mu \phi + s i \epsilon_{\mu\nu} D^\nu \phi
= 0$ for $s \in \{1, -1\}$ (Eq. (2.26)). -/
def IsInstantonAt (s : ℝ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : Prop :=
  ∀ μ : Fin 2, bogomolnyiVec s φ x μ = 0

theorem isInstantonAt_def (s : ℝ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    IsInstantonAt s φ x ↔ ∀ μ : Fin 2, bogomolnyiVec s φ x μ = 0 := Iff.rfl

/-- Bogomol'nyi saturation characterizes instantons at $x$. -/
theorem isInstantonAt_iff_bogomolnyi_eq {s : ℝ} (hs : s = 1 ∨ s = -1)
    {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    IsInstantonAt s φ x ↔ 2 * cpnLagrangian φ x = 4 * Real.pi * s * topoChargeDensity φ x := by
  have hid := bogomolnyi_sq_identity hs hφ hunit
  rw [isInstantonAt_def]
  constructor
  · intro h
    have hz : ∑ μ : Fin 2, ‖bogomolnyiVec s φ x μ‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun μ _ ↦ by rw [h μ, norm_zero, zero_pow two_ne_zero]
    linarith
  · intro h μ
    have hz : ∑ ν : Fin 2, ‖bogomolnyiVec s φ x ν‖ ^ 2 = 0 := by linarith
    have hnonneg : ∀ ν ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ ‖bogomolnyiVec s φ x ν‖ ^ 2 :=
      fun _ _ ↦ sq_nonneg _
    have hμ := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hz μ (Finset.mem_univ μ)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hμ)

/-- Instanton configurations satisfy $D_1 \phi = s i D_0 \phi$ (Eq. (A.2)). -/
theorem covDeriv_one_of_isInstantonAt {s : ℝ} (_hs : s = 1 ∨ s = -1)
    {φ : Spacetime2D → Multiplet N} {x : Spacetime2D} (hinst : IsInstantonAt s φ x) :
    covDeriv 1 φ x = ((s : ℂ) * Complex.I) • covDeriv 0 φ x := by
  have h1 := hinst 1
  rw [bogomolnyiVec_def, Fin.sum_univ_two, eps2_one_zero, eps2_one_one, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_zero, neg_one_smul, zero_smul, add_zero, smul_neg] at h1
  exact eq_neg_of_add_eq_zero_left h1 |>.trans (neg_neg _)

/-- Conversely, $D_1 \phi = s i D_0 \phi$ implies `IsInstantonAt s φ x` for $s = \pm 1$. -/
theorem isInstantonAt_of_covDeriv_one {s : ℝ} (hs : s = 1 ∨ s = -1)
    {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hd : covDeriv 1 φ x = ((s : ℂ) * Complex.I) • covDeriv 0 φ x) :
    IsInstantonAt s φ x := by
  have hs2 : ((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I) = -1 := by
    rcases hs with rfl | rfl <;> simp
  intro μ
  fin_cases μ <;> dsimp
  · simp [bogomolnyiVec_def, Fin.sum_univ_two, hd, smul_smul, hs2]
  · simp [bogomolnyiVec_def, Fin.sum_univ_two, hd]

/-- Energy-momentum tensor vanishes identically on instanton configurations ($T_{\mu\nu} = 0$). -/
theorem cpnStressTensor_eq_zero_of_isInstantonAt {s : ℝ} (hs : s = 1 ∨ s = -1)
    {φ : Spacetime2D → Multiplet N} {x : Spacetime2D} (hinst : IsInstantonAt s φ x) :
    ∀ μ ν : Fin 2, cpnStressTensor φ x μ ν = 0 := by
  have hd1 := covDeriv_one_of_isInstantonAt hs hinst
  have hn1 : ‖covDeriv 1 φ x‖ ^ 2 = ‖covDeriv 0 φ x‖ ^ 2 := by
    rw [hd1, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    rcases hs with rfl | rfl <;> norm_num
  have hL : cpnLagrangian φ x = 2 * ‖covDeriv 0 φ x‖ ^ 2 := by
    rw [cpnLagrangian_def, Fin.sum_univ_two, hn1]; ring
  have h01 : (inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)).re = 0 := by
    rw [hd1, inner_smul_right, inner_multiplet_self]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have h10 : (inner ℂ (covDeriv 1 φ x) (covDeriv 0 φ x)).re = 0 := by
    rw [← inner_conj_symm (covDeriv 1 φ x) (covDeriv 0 φ x), Complex.conj_re, h01]
  intro μ ν
  fin_cases μ <;> fin_cases ν <;> dsimp
  · simp only [cpnStressTensor_def, ↓reduceIte, inner_multiplet_self, Complex.ofReal_re, hL]; ring
  · simp [cpnStressTensor_def, h01]
  · simp [cpnStressTensor_def, h10]
  · simp only [cpnStressTensor_def, ↓reduceIte, inner_multiplet_self, Complex.ofReal_re, hL, hn1]
    ring

/-- Every smooth instanton solution automatically satisfies the $\mathbb{CP}^{N-1}$ EOM. -/
theorem cpnEOM_of_isInstantonAt {s : ℝ} (hs : s = 1 ∨ s = -1)
    {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1)
    (hinst : ∀ᶠ y in 𝓝 x, IsInstantonAt s φ y) :
    cpnEOM φ x := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have hd : ∀ μ : Fin 2, DifferentiableAt ℝ (covDeriv μ φ) x := by
    intro μ
    rw [show covDeriv μ φ = fun y ↦ coordDeriv μ φ y -
      inner ℂ (φ y) (coordDeriv μ φ y) • φ y from funext fun y ↦ covDeriv_def μ φ y]
    exact (differentiableAt_coordDeriv hφ μ).sub
      ((differentiableAt_multiplet_inner hφx (differentiableAt_coordDeriv hφ μ)).smul hφx)
  have h1ev : ∀ᶠ y in 𝓝 x, covDeriv 1 φ y = ((s : ℂ) * Complex.I) • covDeriv 0 φ y :=
    hinst.mono fun y hy ↦ covDeriv_one_of_isInstantonAt hs hy
  have hd01 : coordDeriv 0 (covDeriv 1 φ) x =
      ((s : ℂ) * Complex.I) • coordDeriv 0 (covDeriv 0 φ) x := by
    have heq : fderiv ℝ (covDeriv 1 φ) x =
        fderiv ℝ (fun y ↦ ((s : ℂ) * Complex.I) • covDeriv 0 φ y) x :=
      Filter.EventuallyEq.fderiv_eq h1ev
    rw [coordDeriv_def, heq, ← coordDeriv_def,
      coordDeriv_const_smul ((s : ℂ) * Complex.I) (hd 0) 0]
  have h0ev : ∀ᶠ y in 𝓝 x, covDeriv 0 φ y = (-(s : ℂ) * Complex.I) • covDeriv 1 φ y := by
    refine h1ev.mono fun y hy ↦ ?_
    rw [hy, smul_smul]
    have hsi : (-(s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I) = 1 := by
      rcases hs with rfl | rfl <;> simp
    rw [hsi, one_smul]
  have hd10 : coordDeriv 1 (covDeriv 0 φ) x =
      (-(s : ℂ) * Complex.I) • coordDeriv 1 (covDeriv 1 φ) x := by
    have heq : fderiv ℝ (covDeriv 0 φ) x =
        fderiv ℝ (fun y ↦ (-(s : ℂ) * Complex.I) • covDeriv 1 φ y) x :=
      Filter.EventuallyEq.fderiv_eq h0ev
    rw [coordDeriv_def, heq, ← coordDeriv_def,
      coordDeriv_const_smul (-(s : ℂ) * Complex.I) (hd 1) 1]
  have hsymm : coordDeriv 0 (coordDeriv 1 φ) x = coordDeriv 1 (coordDeriv 0 φ) x :=
    coordDeriv_comm hφ 0 1
  have hcomm : covDerivAlong φ 0 (covDeriv 1 φ) x - covDerivAlong φ 1 (covDeriv 0 φ) x =
      (inner ℂ (covDeriv 1 φ x) (covDeriv 0 φ x) -
        inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)) • φ x := by
    have hexp : ∀ μ ν : Fin 2, covDerivAlong φ μ (covDeriv ν φ) x =
        coordDeriv μ (coordDeriv ν φ) x -
          coordDeriv μ (fun y ↦ inner ℂ (φ y) (coordDeriv ν φ y)) x • φ x -
          inner ℂ (φ x) (coordDeriv ν φ x) • coordDeriv μ φ x -
          inner ℂ (φ x) (coordDeriv μ φ x) • coordDeriv ν φ x +
          (inner ℂ (φ x) (coordDeriv μ φ x) * inner ℂ (φ x) (coordDeriv ν φ x)) • φ x := by
      intro μ ν
      have hfn : covDeriv ν φ = fun y ↦ coordDeriv ν φ y -
          inner ℂ (φ y) (coordDeriv ν φ y) • φ y := funext fun y ↦ covDeriv_def ν φ y
      have hterm : DifferentiableAt ℝ (fun y ↦ inner ℂ (φ y) (coordDeriv ν φ y) • φ y) x :=
        (differentiableAt_multiplet_inner hφx (differentiableAt_coordDeriv hφ ν)).smul hφx
      rw [covDerivAlong_def, covDeriv_def ν φ x]
      rw [hfn, coordDeriv_sub (differentiableAt_coordDeriv hφ ν) hterm μ,
        coordDeriv_smul_complex (differentiableAt_multiplet_inner hφx
          (differentiableAt_coordDeriv hφ ν)) hφx μ, smul_sub, smul_smul]
      abel
    rw [hexp 0 1, hexp 1 0,
      coordDeriv_multiplet_inner hφx (differentiableAt_coordDeriv hφ 1) 0,
      coordDeriv_multiplet_inner hφx (differentiableAt_coordDeriv hφ 0) 1, hsymm]
    have hcov : ∀ μ ν : Fin 2,
        inner ℂ (covDeriv μ φ x) (covDeriv ν φ x) =
          inner ℂ (coordDeriv μ φ x) (coordDeriv ν φ x) +
            inner ℂ (φ x) (coordDeriv μ φ x) * inner ℂ (φ x) (coordDeriv ν φ x) := by
      intro μ ν
      rw [covDeriv_def, covDeriv_def, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_multiplet_self, hx, Complex.ofReal_one,
        inner_coordDeriv_multiplet_eq_neg hφx hunit μ]
      have hconj : starRingEnd ℂ (inner ℂ (φ x) (coordDeriv μ φ x)) =
          -inner ℂ (φ x) (coordDeriv μ φ x) := by
        rw [inner_conj_symm]; exact inner_coordDeriv_multiplet_eq_neg hφx hunit μ
      rw [hconj]; ring
    rw [hcov 1 0, hcov 0 1]
    simp only [sub_smul, add_smul]
    module
  have hd01_cov : covDerivAlong φ 0 (covDeriv 1 φ) x =
      ((s : ℂ) * Complex.I) • covDerivAlong φ 0 (covDeriv 0 φ) x := by
    rw [covDerivAlong_def, covDerivAlong_def, hd01, h1ev.self_of_nhds, smul_sub, smul_comm]
  have hd10_cov : covDerivAlong φ 1 (covDeriv 0 φ) x =
      (-(s : ℂ) * Complex.I) • covDerivAlong φ 1 (covDeriv 1 φ) x := by
    rw [covDerivAlong_def, covDerivAlong_def, hd10, h0ev.self_of_nhds, smul_sub, smul_comm]
  have hcomb : covDerivAlong φ 0 (covDeriv 0 φ) x + covDerivAlong φ 1 (covDeriv 1 φ) x =
      ((-(s : ℂ) * Complex.I) •
        (covDerivAlong φ 0 (covDeriv 1 φ) x - covDerivAlong φ 1 (covDeriv 0 φ) x)) := by
    rw [hd01_cov, hd10_cov, smul_sub, smul_smul, smul_smul]
    have hsi1 : (-(s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I) = 1 := by
      rcases hs with rfl | rfl <;> simp
    have hsi2 : (-(s : ℂ) * Complex.I) * (-(s : ℂ) * Complex.I) = -1 := by
      rcases hs with rfl | rfl <;> simp
    rw [hsi1, hsi2, one_smul, neg_one_smul, sub_neg_eq_add]
  have h1ev_x := h1ev.self_of_nhds
  have hn1 : ‖covDeriv 1 φ x‖ ^ 2 = ‖covDeriv 0 φ x‖ ^ 2 := by
    rw [h1ev_x, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    rcases hs with rfl | rfl <;> norm_num
  have hL : (cpnLagrangian φ x : ℂ) = 2 * ((‖covDeriv 0 φ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [cpnLagrangian_def, Fin.sum_univ_two, hn1]; push_cast; ring
  have hscalar : (-(s : ℂ) * Complex.I) *
      (inner ℂ (covDeriv 1 φ x) (covDeriv 0 φ x) - inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)) =
      -(2 * ((‖covDeriv 0 φ x‖ ^ 2 : ℝ) : ℂ)) := by
    rw [h1ev_x, inner_smul_left, inner_smul_right, inner_multiplet_self]
    have hconj : starRingEnd ℂ ((s : ℂ) * Complex.I) = -(s : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal]
    rw [hconj]
    rcases hs with rfl | rfl <;>
      · simp only [Complex.ofReal_one, Complex.ofReal_neg]
        ring_nf; rw [Complex.I_sq]; ring
  rw [cpnEOM_def, Fin.sum_univ_two, hcomb, hcomm, smul_smul, hscalar, hL, neg_smul, neg_add_cancel]

/-! ### 3. Explicit $Q = \pm 1$ BPST instanton solution -/

/-- Unnormalized $Q = \pm 1$ BPST multiplet $\omega = u \Omega + v (x^s - a^s)$
with $x^s = x^0 + s i x^1$ ($s = \pm 1$) (Eq. (2.28)). -/
def bpstOmega (s : ℝ) (u v : Multiplet N) (a : Spacetime2D) (Ω : ℝ) (x : Spacetime2D) :
    Multiplet N :=
  (Ω : ℂ) • u + (((x 0 - a 0 : ℝ) : ℂ) + (s : ℂ) * Complex.I * ((x 1 - a 1 : ℝ) : ℂ)) • v

theorem bpstOmega_def (s : ℝ) (u v : Multiplet N) (a : Spacetime2D) (Ω : ℝ) (x : Spacetime2D) :
    bpstOmega s u v a Ω x =
      (Ω : ℂ) • u +
        (((x 0 - a 0 : ℝ) : ℂ) + (s : ℂ) * Complex.I * ((x 1 - a 1 : ℝ) : ℂ)) • v := by rfl

/-- Explicit $Q = \pm 1$ BPST instanton $\phi = \omega / |\omega|$ (Eq. (2.27)). -/
def bpstInstanton (s : ℝ) (u v : Multiplet N) (a : Spacetime2D) (Ω : ℝ) :
    Spacetime2D → Multiplet N :=
  normalizeMultiplet (bpstOmega s u v a Ω)

theorem bpstInstanton_def (s : ℝ) (u v : Multiplet N) (a : Spacetime2D) (Ω : ℝ)
    (x : Spacetime2D) :
    bpstInstanton s u v a Ω x = normalizeMultiplet (bpstOmega s u v a Ω) x := by rfl

/-- BPST pseudo-gauge field $A_\mu = \pm \frac{1}{g} \epsilon_{\mu\nu}
\frac{x^\nu - a^\nu}{(x - a)^2 + \Omega^2}$ (Eq. (2.33)). -/
def bpstGaugeField (s g : ℝ) (a : Spacetime2D) (Ω : ℝ) (x : Spacetime2D) (μ : Fin 2) : ℝ :=
  (s / g) * ∑ ν : Fin 2, eps2 μ ν * (x ν - a ν) / (‖x - a‖ ^ 2 + Ω ^ 2)

theorem bpstGaugeField_def (s g : ℝ) (a : Spacetime2D) (Ω : ℝ) (x : Spacetime2D)
    (μ : Fin 2) :
    bpstGaugeField s g a Ω x μ =
      (s / g) * ∑ ν : Fin 2, eps2 μ ν * (x ν - a ν) / (‖x - a‖ ^ 2 + Ω ^ 2) := by rfl

/-- Norm-squared formula $|\omega|^2 = (x - a)^2 + \Omega^2$ (Eq. (2.28b)). -/
theorem norm_sq_bpstOmega {s : ℝ} (hs : s = 1 ∨ s = -1) {u v : Multiplet N}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℂ u v = 0)
    (a : Spacetime2D) (Ω : ℝ) (x : Spacetime2D) :
    ‖bpstOmega s u v a Ω x‖ ^ 2 = ‖x - a‖ ^ 2 + Ω ^ 2 := by
  have hnorm : ((‖bpstOmega s u v a Ω x‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (bpstOmega s u v a Ω x) (bpstOmega s u v a Ω x) :=
    (inner_multiplet_self _).symm
  rw [bpstOmega_def, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, huv] at hnorm
  have hvu : inner ℂ v u = 0 := by rw [← inner_conj_symm, huv, map_zero]
  have huu : inner ℂ u u = 1 := by rw [inner_multiplet_self, hu]; norm_num
  have hvv : inner ℂ v v = 1 := by rw [inner_multiplet_self, hv]; norm_num
  rw [hvu, huu, hvv] at hnorm
  have hre := congrArg Complex.re hnorm
  have hxa : ‖x - a‖ ^ 2 = (x 0 - a 0) ^ 2 + (x 1 - a 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.conj_ofReal, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
    Complex.mul_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add] at hre
  have hsq_eq : ‖bpstOmega s u v a Ω x‖ ^ 2 = _ := hre
  rw [hsq_eq, hxa]
  nlinarith [hs2]

/-- The BPST instanton satisfies the unit constraint everywhere on $\mathbb{R}^2$ when
$\Omega > 0$. -/
theorem isUnitMultiplet_bpstInstanton {s : ℝ} (hs : s = 1 ∨ s = -1) {u v : Multiplet N}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℂ u v = 0)
    (a : Spacetime2D) {Ω : ℝ} (hΩ : 0 < Ω) :
    IsUnitMultiplet (bpstInstanton s u v a Ω) univ := by
  rw [isUnitMultiplet_iff]
  intro x _
  apply norm_sq_normalizeMultiplet
  intro h0
  have hn := norm_sq_bpstOmega hs hu hv huv a Ω x
  rw [h0, norm_zero, zero_pow two_ne_zero] at hn
  have hpos : 0 < ‖x - a‖ ^ 2 + Ω ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hΩ)
  linarith

private noncomputable def bpstOmegaLin (s : ℝ) (v : Multiplet N) : Spacetime2D →L[ℝ] Multiplet N :=
  (Complex.ofRealCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) +
    ((s : ℂ) * Complex.I) •
      (Complex.ofRealCLM.comp
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1))).smulRight v

private lemma bpstOmegaLin_apply (s : ℝ) (v : Multiplet N) (h : Spacetime2D) :
    bpstOmegaLin s v h = (((h 0 : ℝ) : ℂ) + (s : ℂ) * Complex.I * ((h 1 : ℝ) : ℂ)) • v := by
  simp only [bpstOmegaLin, ContinuousLinearMap.smulRight_apply, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  rfl

private lemma bpstOmega_eq_add_lin (s : ℝ) (u v : Multiplet N) (a : Spacetime2D) (Ω : ℝ) :
    bpstOmega s u v a Ω =
      fun y ↦ ((Ω : ℂ) • u - bpstOmegaLin s v a) + bpstOmegaLin s v y := by
  funext y
  simp only [bpstOmega_def, bpstOmegaLin_apply]
  rw [sub_add_eq_add_sub, add_sub_assoc]
  congr 1
  rw [← sub_smul]
  congr 1
  push_cast
  ring

private lemma contDiff_bpstOmega (s : ℝ) (u v : Multiplet N) (a : Spacetime2D) (Ω : ℝ) :
    ContDiff ℝ 2 (bpstOmega s u v a Ω) := by
  rw [bpstOmega_eq_add_lin]
  exact contDiff_const.add (bpstOmegaLin s v).contDiff

private lemma coordDeriv_bpstOmega_zero (s : ℝ) (u v : Multiplet N) (a : Spacetime2D) (Ω : ℝ)
    (x : Spacetime2D) :
    coordDeriv 0 (bpstOmega s u v a Ω) x = v := by
  have hd : HasFDerivAt (bpstOmega s u v a Ω) (bpstOmegaLin s v) x := by
    rw [bpstOmega_eq_add_lin]
    simpa using (hasFDerivAt_const ((Ω : ℂ) • u - bpstOmegaLin s v a) x).fun_add
      (bpstOmegaLin s v).hasFDerivAt
  rw [coordDeriv_def, hd.fderiv, bpstOmegaLin_apply]
  simp

private lemma coordDeriv_bpstOmega_one (s : ℝ) (u v : Multiplet N) (a : Spacetime2D) (Ω : ℝ)
    (x : Spacetime2D) :
    coordDeriv 1 (bpstOmega s u v a Ω) x = ((s : ℂ) * Complex.I) • v := by
  have hd : HasFDerivAt (bpstOmega s u v a Ω) (bpstOmegaLin s v) x := by
    rw [bpstOmega_eq_add_lin]
    simpa using (hasFDerivAt_const ((Ω : ℂ) • u - bpstOmegaLin s v a) x).fun_add
      (bpstOmegaLin s v).hasFDerivAt
  rw [coordDeriv_def, hd.fderiv, bpstOmegaLin_apply]
  simp

private lemma bpstDenomSq_eq (a : Spacetime2D) (Ω : ℝ) (y : Spacetime2D) :
    ‖y - a‖ ^ 2 + Ω ^ 2 = (y 0 - a 0) ^ 2 + (y 1 - a 1) ^ 2 + Ω ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma contDiffAt_bpstInvNorm {s : ℝ} (hs : s = 1 ∨ s = -1) {u v : Multiplet N}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℂ u v = 0)
    (a : Spacetime2D) {Ω : ℝ} (hΩ : 0 < Ω) (x : Spacetime2D) :
    ContDiffAt ℝ 2 (fun y ↦ ‖bpstOmega s u v a Ω y‖⁻¹) x := by
  have heq : (fun y ↦ ‖bpstOmega s u v a Ω y‖⁻¹) =
      fun y ↦ (Real.sqrt ((y 0 - a 0) ^ 2 + (y 1 - a 1) ^ 2 + Ω ^ 2))⁻¹ := by
    funext y
    rw [← bpstDenomSq_eq, ← norm_sq_bpstOmega hs hu hv huv a Ω y, Real.sqrt_sq (norm_nonneg _)]
  rw [heq]
  have hp0 : ContDiff ℝ 2 (fun y : Spacetime2D ↦ (y 0 - a 0) ^ 2) :=
    (((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff).sub
      contDiff_const).pow 2
  have hp1 : ContDiff ℝ 2 (fun y : Spacetime2D ↦ (y 1 - a 1) ^ 2) :=
    (((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff).sub
      contDiff_const).pow 2
  have hsq : ContDiff ℝ 2 (fun y : Spacetime2D ↦ (y 0 - a 0) ^ 2 + (y 1 - a 1) ^ 2 + Ω ^ 2) :=
    (hp0.add hp1).add contDiff_const
  have hpos : (x 0 - a 0) ^ 2 + (x 1 - a 1) ^ 2 + Ω ^ 2 ≠ 0 := by positivity
  exact (hsq.contDiffAt.sqrt hpos).inv (Real.sqrt_ne_zero'.mpr (by positivity))

private lemma coordDeriv_bpstInvNorm {s : ℝ} (hs : s = 1 ∨ s = -1) {u v : Multiplet N}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℂ u v = 0)
    (a : Spacetime2D) {Ω : ℝ} (hΩ : 0 < Ω) (x : Spacetime2D) (μ : Fin 2) :
    coordDeriv μ (fun y ↦ ‖bpstOmega s u v a Ω y‖⁻¹) x =
      -(x μ - a μ) / ((‖x - a‖ ^ 2 + Ω ^ 2) * ‖bpstOmega s u v a Ω x‖) := by
  have heq : (fun y ↦ ‖bpstOmega s u v a Ω y‖⁻¹) =
      fun y ↦ (Real.sqrt ((y 0 - a 0) ^ 2 + (y 1 - a 1) ^ 2 + Ω ^ 2))⁻¹ := by
    funext y
    rw [← bpstDenomSq_eq, ← norm_sq_bpstOmega hs hu hv huv a Ω y, Real.sqrt_sq (norm_nonneg _)]
  have hR : ‖bpstOmega s u v a Ω x‖ = Real.sqrt (‖x - a‖ ^ 2 + Ω ^ 2) := by
    rw [← norm_sq_bpstOmega hs hu hv huv a Ω x, Real.sqrt_sq (norm_nonneg _)]
  have hpos : 0 < ‖x - a‖ ^ 2 + Ω ^ 2 := by positivity
  let p0 : Spacetime2D →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : Spacetime2D →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : HasFDerivAt (fun y : Spacetime2D ↦ (y 0 - a 0) ^ 2)
      ((2 * (x 0 - a 0)) • p0) x := by
    simpa [p0] using ((p0.hasFDerivAt.fun_sub (hasFDerivAt_const _ x)).pow 2)
  have h1 : HasFDerivAt (fun y : Spacetime2D ↦ (y 1 - a 1) ^ 2)
      ((2 * (x 1 - a 1)) • p1) x := by
    simpa [p1] using ((p1.hasFDerivAt.fun_sub (hasFDerivAt_const _ x)).pow 2)
  have hsum : HasFDerivAt (fun y : Spacetime2D ↦ (y 0 - a 0) ^ 2 + (y 1 - a 1) ^ 2 + Ω ^ 2)
      ((2 * (x 0 - a 0)) • p0 + (2 * (x 1 - a 1)) • p1) x := by
    simpa using (h0.fun_add h1).fun_add (hasFDerivAt_const (Ω ^ 2) x)
  have hsqrt : HasFDerivAt
      (fun y : Spacetime2D ↦ Real.sqrt ((y 0 - a 0) ^ 2 + (y 1 - a 1) ^ 2 + Ω ^ 2))
      ((1 / (2 * Real.sqrt ((x 0 - a 0) ^ 2 + (x 1 - a 1) ^ 2 + Ω ^ 2))) •
        ((2 * (x 0 - a 0)) • p0 + (2 * (x 1 - a 1)) • p1)) x :=
    hsum.sqrt (by positivity)
  have hsqrt_ne : Real.sqrt ((x 0 - a 0) ^ 2 + (x 1 - a 1) ^ 2 + Ω ^ 2) ≠ 0 := by
    rw [← bpstDenomSq_eq]; exact Real.sqrt_ne_zero'.mpr hpos
  have hinv : HasFDerivAt
      (fun y ↦ (Real.sqrt ((y 0 - a 0) ^ 2 + (y 1 - a 1) ^ 2 + Ω ^ 2))⁻¹)
      ((-(Real.sqrt ((x 0 - a 0) ^ 2 + (x 1 - a 1) ^ 2 + Ω ^ 2) ^ 2)⁻¹) •
        ((1 / (2 * Real.sqrt ((x 0 - a 0) ^ 2 + (x 1 - a 1) ^ 2 + Ω ^ 2))) •
          ((2 * (x 0 - a 0)) • p0 + (2 * (x 1 - a 1)) • p1))) x :=
    (hasDerivAt_inv hsqrt_ne).comp_hasFDerivAt x hsqrt
  rw [heq, coordDeriv_def, hinv.fderiv]
  simp only [smul_apply, FunLike.coe_add, Pi.add_apply, smul_eq_mul, p0, p1]
  rw [← bpstDenomSq_eq, ← hR]
  have hRne : ‖bpstOmega s u v a Ω x‖ ≠ 0 := by rw [hR]; exact Real.sqrt_ne_zero'.mpr hpos
  have hR2 : ‖bpstOmega s u v a Ω x‖ ^ 2 = ‖x - a‖ ^ 2 + Ω ^ 2 :=
    norm_sq_bpstOmega hs hu hv huv a Ω x
  fin_cases μ <;> dsimp
  · simp; field_simp [hRne]; rw [← hR2]; ring
  · simp; field_simp [hRne]; rw [← hR2]; ring

private lemma bpst_coordDeriv_eq {s : ℝ} (hs : s = 1 ∨ s = -1) {u v : Multiplet N}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℂ u v = 0)
    (a : Spacetime2D) {Ω : ℝ} (hΩ : 0 < Ω) (x : Spacetime2D) (μ : Fin 2) :
    coordDeriv μ (bpstInstanton s u v a Ω) x =
      ((coordDeriv μ (fun y ↦ ‖bpstOmega s u v a Ω y‖⁻¹) x : ℝ) : ℂ) •
        bpstOmega s u v a Ω x +
      ((‖bpstOmega s u v a Ω x‖⁻¹ : ℝ) : ℂ) • coordDeriv μ (bpstOmega s u v a Ω) x := by
  have hc : DifferentiableAt ℝ (fun y ↦ ((‖bpstOmega s u v a Ω y‖⁻¹ : ℝ) : ℂ)) x :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (contDiffAt_bpstInvNorm hs hu hv huv a hΩ x)).differentiableAt (by simp)
  have homega : DifferentiableAt ℝ (bpstOmega s u v a Ω) x :=
    (contDiff_bpstOmega s u v a Ω).contDiffAt.differentiableAt (by simp)
  have hcd_c : coordDeriv μ (fun y ↦ ((‖bpstOmega s u v a Ω y‖⁻¹ : ℝ) : ℂ)) x =
      (((coordDeriv μ (fun y ↦ ‖bpstOmega s u v a Ω y‖⁻¹) x : ℝ) : ℂ)) := by
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp x
      ((contDiffAt_bpstInvNorm hs hu hv huv a hΩ x).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hfn : (fun y ↦ ((‖bpstOmega s u v a Ω y‖⁻¹ : ℝ) : ℂ)) =
        Complex.ofRealCLM ∘ fun y ↦ ‖bpstOmega s u v a Ω y‖⁻¹ := rfl
    rw [coordDeriv_def, hfn, hcomp, ContinuousLinearMap.comp_apply, coordDeriv_def]
    rfl
  have hbpst : bpstInstanton s u v a Ω =
      fun y ↦ ((‖bpstOmega s u v a Ω y‖⁻¹ : ℝ) : ℂ) • bpstOmega s u v a Ω y :=
    funext fun y ↦ by rw [bpstInstanton_def, normalizeMultiplet_def, Complex.ofReal_inv]
  rw [hbpst, coordDeriv_smul_complex hc homega μ, hcd_c]

private lemma bpst_inner_coordDeriv_eq {s : ℝ} (hs : s = 1 ∨ s = -1) {u v : Multiplet N}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℂ u v = 0)
    (a : Spacetime2D) {Ω : ℝ} (hΩ : 0 < Ω) (x : Spacetime2D) (μ : Fin 2) :
    inner ℂ (bpstInstanton s u v a Ω x) (coordDeriv μ (bpstInstanton s u v a Ω) x) =
      (((if μ = 0 then -s * (x 1 - a 1) else s * (x 0 - a 0)) /
        (‖x - a‖ ^ 2 + Ω ^ 2) : ℝ) : ℂ) * Complex.I := by
  have hR2 : ‖bpstOmega s u v a Ω x‖ ^ 2 = ‖x - a‖ ^ 2 + Ω ^ 2 :=
    norm_sq_bpstOmega hs hu hv huv a Ω x
  have hRpos : 0 < ‖bpstOmega s u v a Ω x‖ := by
    have : 0 < ‖bpstOmega s u v a Ω x‖ ^ 2 := by rw [hR2]; positivity
    exact lt_of_le_of_ne (norm_nonneg _)
      (fun h ↦ by rw [← h, zero_pow two_ne_zero] at this; exact lt_irrefl 0 this)
  have hRne : (‖bpstOmega s u v a Ω x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hRpos)
  have hR2c : (‖bpstOmega s u v a Ω x‖ : ℂ) ^ 2 = (‖x - a‖ ^ 2 + Ω ^ 2 : ℂ) := by
    exact_mod_cast hR2
  have hvv : inner ℂ v v = 1 := by rw [inner_multiplet_self, hv]; norm_num
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsqc : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs2
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hw_om : inner ℂ (bpstOmega s u v a Ω x) (bpstOmega s u v a Ω x) =
      ((‖x - a‖ ^ 2 + Ω ^ 2 : ℝ) : ℂ) := by
    rw [inner_multiplet_self, hR2]
  have hw_v : inner ℂ (bpstOmega s u v a Ω x) v =
      ((x 0 - a 0 : ℝ) : ℂ) - (s : ℂ) * Complex.I * ((x 1 - a 1 : ℝ) : ℂ) := by
    rw [bpstOmega_def, inner_add_left, inner_smul_left, inner_smul_left, huv, hvv]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_zero, zero_add, mul_one]
    ring
  have hconj : starRingEnd ℂ ((‖bpstOmega s u v a Ω x‖⁻¹ : ℝ) : ℂ) =
      ((‖bpstOmega s u v a Ω x‖⁻¹ : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hden : ((‖x - a‖ ^ 2 + Ω ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (by positivity : 0 < ‖x - a‖ ^ 2 + Ω ^ 2)
  push_cast at hden
  rw [bpst_coordDeriv_eq hs hu hv huv a hΩ x μ, inner_add_right, inner_smul_right,
    inner_smul_right, bpstInstanton_def, normalizeMultiplet_def, inner_smul_left,
    inner_smul_left, coordDeriv_bpstInvNorm hs hu hv huv a hΩ x μ]
  have hcast : ((‖bpstOmega s u v a Ω x‖ : ℂ)⁻¹ : ℂ) = ((‖bpstOmega s u v a Ω x‖⁻¹ : ℝ) : ℂ) :=
    (Complex.ofReal_inv _).symm
  rw [hcast, hconj]
  fin_cases μ <;> dsimp
  · rw [coordDeriv_bpstOmega_zero, hw_om, hw_v]
    push_cast
    field_simp [hRne, hden]
    rw [hR2c]
    ring
  · rw [coordDeriv_bpstOmega_one, hw_om, inner_smul_right, hw_v]
    push_cast
    field_simp [hRne, hden]
    rw [hR2c]
    ring_nf
    rw [hsqc, Complex.I_sq]
    ring

/-- Smoothness ($C^2$) of the BPST instanton everywhere on $\mathbb{R}^2$ when $\Omega > 0$. -/
theorem contDiffAt_bpstInstanton {s : ℝ} (hs : s = 1 ∨ s = -1) {u v : Multiplet N}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℂ u v = 0)
    (a : Spacetime2D) {Ω : ℝ} (hΩ : 0 < Ω) (x : Spacetime2D) :
    ContDiffAt ℝ 2 (bpstInstanton s u v a Ω) x := by
  have hbpst : bpstInstanton s u v a Ω =
      fun y ↦ ((‖bpstOmega s u v a Ω y‖⁻¹ : ℝ) : ℂ) • bpstOmega s u v a Ω y :=
    funext fun y ↦ by rw [bpstInstanton_def, normalizeMultiplet_def, Complex.ofReal_inv]
  rw [hbpst]
  have hc : ContDiffAt ℝ 2 (fun y ↦ ((‖bpstOmega s u v a Ω y‖⁻¹ : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_bpstInvNorm hs hu hv huv a hΩ x)
  exact hc.smul (contDiff_bpstOmega s u v a Ω).contDiffAt

/-- Explicit BPST pseudo-gauge field formula (Eq. (2.33)):
`pseudoGaugeField g μ (bpstInstanton s u v a Ω) x = bpstGaugeField (-s) g a Ω x μ`. -/
theorem pseudoGaugeField_bpstInstanton_eq {s g : ℝ} (hs : s = 1 ∨ s = -1) (hg : g ≠ 0)
    {u v : Multiplet N} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℂ u v = 0)
    (a : Spacetime2D) {Ω : ℝ} (hΩ : 0 < Ω) (x : Spacetime2D) (μ : Fin 2) :
    pseudoGaugeField g μ (bpstInstanton s u v a Ω) x =
      ((bpstGaugeField (-s) g a Ω x μ : ℝ) : ℂ) := by
  have hunit : ∀ y, ‖bpstInstanton s u v a Ω y‖ ^ 2 = 1 :=
    fun y ↦ (isUnitMultiplet_iff _ _).mp
      (isUnitMultiplet_bpstInstanton hs hu hv huv a hΩ) y (mem_univ y)
  have hdiff : DifferentiableAt ℝ (bpstInstanton s u v a Ω) x :=
    (contDiffAt_bpstInstanton hs hu hv huv a hΩ x).differentiableAt (by simp)
  rw [pseudoGaugeField_def, inner_coordDeriv_multiplet_eq_neg hdiff
    (Filter.Eventually.of_forall hunit) μ,
    bpst_inner_coordDeriv_eq hs hu hv huv a hΩ x μ, bpstGaugeField_def]
  have hg' : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  fin_cases μ <;> dsimp
  · simp only [Fin.sum_univ_two, eps2_zero_zero, eps2_zero_one, zero_mul, one_mul, zero_div,
      zero_add]
    push_cast; field_simp [hg']; rw [Complex.I_sq]; ring
  · simp only [Fin.sum_univ_two, eps2_one_zero, eps2_one_one, zero_mul, neg_one_mul, zero_div,
      add_zero]
    push_cast; field_simp [hg']; rw [Complex.I_sq]; ring

/-- Every BPST configuration `bpstInstanton s u v a Ω` satisfies the instanton equation
`IsInstantonAt s` at all $x \in \mathbb{R}^2$ (Eq. (2.27)). -/
theorem isInstantonAt_bpstInstanton {s : ℝ} (hs : s = 1 ∨ s = -1) {u v : Multiplet N}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℂ u v = 0)
    (a : Spacetime2D) {Ω : ℝ} (hΩ : 0 < Ω) (x : Spacetime2D) :
    IsInstantonAt s (bpstInstanton s u v a Ω) x := by
  apply isInstantonAt_of_covDeriv_one hs
  have hR2 : ‖bpstOmega s u v a Ω x‖ ^ 2 = ‖x - a‖ ^ 2 + Ω ^ 2 :=
    norm_sq_bpstOmega hs hu hv huv a Ω x
  have hRpos : 0 < ‖bpstOmega s u v a Ω x‖ := by
    have : 0 < ‖bpstOmega s u v a Ω x‖ ^ 2 := by rw [hR2]; positivity
    exact lt_of_le_of_ne (norm_nonneg _)
      (fun h ↦ by rw [← h, zero_pow two_ne_zero] at this; exact lt_irrefl 0 this)
  have hRne : (‖bpstOmega s u v a Ω x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hRpos)
  have hs2c : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hden : (‖x - a‖ ^ 2 + Ω ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (by positivity : 0 < ‖x - a‖ ^ 2 + Ω ^ 2)
  rw [covDeriv_def, covDeriv_def,
    bpst_inner_coordDeriv_eq hs hu hv huv a hΩ x 0,
    bpst_inner_coordDeriv_eq hs hu hv huv a hΩ x 1,
    bpst_coordDeriv_eq hs hu hv huv a hΩ x 0,
    bpst_coordDeriv_eq hs hu hv huv a hΩ x 1,
    coordDeriv_bpstOmega_zero, coordDeriv_bpstOmega_one,
    coordDeriv_bpstInvNorm hs hu hv huv a hΩ x 0,
    coordDeriv_bpstInvNorm hs hu hv huv a hΩ x 1,
    bpstInstanton_def, normalizeMultiplet_def]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Complex.ofReal_inv,
    smul_sub, smul_add, smul_smul]
  have hc1 : (-(x 1 - a 1) : ℂ) / ((‖x - a‖ ^ 2 + Ω ^ 2 : ℂ) * (‖bpstOmega s u v a Ω x‖ : ℂ)) -
      (s : ℂ) * (x 0 - a 0 : ℂ) / (‖x - a‖ ^ 2 + Ω ^ 2 : ℂ) * Complex.I *
        (‖bpstOmega s u v a Ω x‖ : ℂ)⁻¹ =
      (s : ℂ) * Complex.I *
        ((-(x 0 - a 0 : ℂ)) / ((‖x - a‖ ^ 2 + Ω ^ 2 : ℂ) * (‖bpstOmega s u v a Ω x‖ : ℂ)) -
          (-((s : ℂ) * (x 1 - a 1 : ℂ))) / (‖x - a‖ ^ 2 + Ω ^ 2 : ℂ) * Complex.I *
            (‖bpstOmega s u v a Ω x‖ : ℂ)⁻¹) := by
    push_cast; field_simp [hRne, hden]
    ring_nf
    rw [Complex.I_sq, hs2c]
    ring
  have hc2 : (‖bpstOmega s u v a Ω x‖ : ℂ)⁻¹ * ((s : ℂ) * Complex.I) =
      (s : ℂ) * Complex.I * (‖bpstOmega s u v a Ω x‖ : ℂ)⁻¹ := mul_comm _ _
  calc
    (((-(x 1 - a 1) : ℝ) / ((‖x - a‖ ^ 2 + Ω ^ 2) * ‖bpstOmega s u v a Ω x‖) : ℝ) : ℂ) •
          bpstOmega s u v a Ω x +
        ((‖bpstOmega s u v a Ω x‖ : ℂ)⁻¹ * ((s : ℂ) * Complex.I)) • v -
        ((((s * (x 0 - a 0) / (‖x - a‖ ^ 2 + Ω ^ 2) : ℝ) : ℂ) * Complex.I) *
          (‖bpstOmega s u v a Ω x‖ : ℂ)⁻¹) • bpstOmega s u v a Ω x
      = (((-(x 1 - a 1) : ℂ) / ((‖x - a‖ ^ 2 + Ω ^ 2 : ℂ) * (‖bpstOmega s u v a Ω x‖ : ℂ)) -
          (s : ℂ) * (x 0 - a 0 : ℂ) / (‖x - a‖ ^ 2 + Ω ^ 2 : ℂ) * Complex.I *
            (‖bpstOmega s u v a Ω x‖ : ℂ)⁻¹) • bpstOmega s u v a Ω x +
          ((‖bpstOmega s u v a Ω x‖ : ℂ)⁻¹ * ((s : ℂ) * Complex.I)) • v) := by
            push_cast; module
    _ = (((s : ℂ) * Complex.I *
          ((-(x 0 - a 0 : ℂ)) / ((‖x - a‖ ^ 2 + Ω ^ 2 : ℂ) * (‖bpstOmega s u v a Ω x‖ : ℂ)) -
            (-((s : ℂ) * (x 1 - a 1 : ℂ))) / (‖x - a‖ ^ 2 + Ω ^ 2 : ℂ) * Complex.I *
              (‖bpstOmega s u v a Ω x‖ : ℂ)⁻¹)) • bpstOmega s u v a Ω x +
          ((s : ℂ) * Complex.I * (‖bpstOmega s u v a Ω x‖ : ℂ)⁻¹) • v) := by
            rw [hc1, hc2]
    _ = _ := by push_cast; module

/-- Every BPST instanton solves the $\mathbb{CP}^{N-1}$ equation of motion everywhere. -/
theorem cpnEOM_bpstInstanton {s : ℝ} (hs : s = 1 ∨ s = -1) {u v : Multiplet N}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℂ u v = 0)
    (a : Spacetime2D) {Ω : ℝ} (hΩ : 0 < Ω) (x : Spacetime2D) :
    cpnEOM (bpstInstanton s u v a Ω) x :=
  cpnEOM_of_isInstantonAt hs (contDiffAt_bpstInstanton hs hu hv huv a hΩ x)
    (Filter.Eventually.of_forall fun y ↦ (isUnitMultiplet_iff _ _).mp
      (isUnitMultiplet_bpstInstanton hs hu hv huv a hΩ) y (mem_univ y))
    (Filter.Eventually.of_forall fun y ↦ isInstantonAt_bpstInstanton hs hu hv huv a hΩ y)

/-- Every BPST instanton has identically vanishing energy-momentum tensor. -/
theorem cpnStressTensor_bpstInstanton {s : ℝ} (hs : s = 1 ∨ s = -1) {u v : Multiplet N}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℂ u v = 0)
    (a : Spacetime2D) {Ω : ℝ} (hΩ : 0 < Ω) (x : Spacetime2D) (μ ν : Fin 2) :
    cpnStressTensor (bpstInstanton s u v a Ω) x μ ν = 0 :=
  cpnStressTensor_eq_zero_of_isInstantonAt hs (isInstantonAt_bpstInstanton hs hu hv huv a hΩ x) μ ν

end

end Papers.arxiv_2509_05081
