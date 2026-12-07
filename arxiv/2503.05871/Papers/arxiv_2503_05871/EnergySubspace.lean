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

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Papers.arxiv_2503_05871.QNMTheorem
public import Papers.arxiv_2503_05871.TruncatedPseudospectrum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff

/-!
# Genuine Energy Inner Product Space, Finite QNM Subspaces, and RN-AdS$_4$ Witness

This module bridges the continuum hyperboloidal scalar energy (`EnergyAndCharge`), the PDE
evolution (`QNMTheorem`), and the finite-dimensional truncated-Hamiltonian pseudospectrum framework
(`TruncatedPseudospectrum`) from Sections 3.3–3.5 and Figures 4 and 12 of `arXiv:2503.05871v2`.

## Main declarations

- `Papers.arxiv_2503_05871.SubextremalRNAdS4`: admissible RN-$\mathrm{AdS}_4$ black brane
  parameters $(\mu, q, \vec{k}^2, z_c)$ with $\mu^2 < 8$, $\vec{k}^2 \ge 0$, and
  `IsCauchyHorizonRoot μ zc`.
- `Papers.arxiv_2503_05871.EnergyModeSpace`: continuous mode profiles
  $(\chi, \partial_z \chi, \partial_\tau \chi)$ on $[0, 1]$, equipped with a diamond-free
  `NormedAddCommGroup` and `InnerProductSpace ℂ` induced by `energyInner`.
- `Papers.arxiv_2503_05871.qnmSpan`, `Papers.arxiv_2503_05871.mkQNMSubspace`: constructor
  turning any $M$ linearly independent profiles in `EnergyModeSpace p` into a `QNMSubspace M`
  on their span, together with `norm_truncatedPropagator_sq_eq_scalarEnergy`,
  `evolvedSuperposition_solves_hamiltonian`, and `energyGrowthCurve_eq_sSup_scalarEnergy_ratio`.
- `Papers.arxiv_2503_05871.norm_inner_tildeMode_lt_one`,
  `Papers.arxiv_2503_05871.one_lt_kreissConst_of_twoMode_overlap`: general two-mode resolvent
  lower bound showing $\mathcal{K}(\mathcal{H}_W) > 1$ for decaying modes at $\omega_0 = 5 - i$,
  $\omega_1 = -5 - i$ with overlap $|\langle \tilde{\xi}_0, \tilde{\xi}_1 \rangle|^2 \ge 1/2$.
- `Papers.arxiv_2503_05871.rnAdS4Subspace`: concrete $M = 2$ RN-$\mathrm{AdS}_4$ energy subspace
  witness at $\mu = \sqrt{7/2}, q = 1, \vec{k}^2 = 0, z_c = 2$, proving nontrivial overlap
  $0 < |\langle \tilde{\xi}_0, \tilde{\xi}_1 \rangle| < 1$, positive semidefinite Cholesky Gram
  factorization, $\mathcal{K}(\mathcal{H}_W) > 1$, and transient scalar energy growth despite modal
  stability.

## Source correspondence

- `paper.tex` (`arXiv:2503.05871v2`), Sections 3.3–3.5 and
  Figures 4, 12:
  - `\label{eq:innerprod}`, `\label{eq:Epsi}`: `SubextremalRNAdS4`, `EnergyModeSpace`,
    `energyInnerCore`, `instNormedAddCommGroupEnergyModeSpace`,
    `instInnerProductSpaceEnergyModeSpace`.
  - `\label{sec:optimal}`, `\label{eq:Hamiltonian}`: `qnmSpan`, `mkQNMSubspace`,
    `norm_truncatedPropagator_sq_eq_scalarEnergy`, `evolvedSuperposition_solves_hamiltonian`,
    `energyGrowthCurve_eq_sSup_scalarEnergy_ratio`.
  - `\label{fig:array}`, `\label{Kconstval}`:
    `norm_inner_tildeMode_lt_one`, `one_lt_kreissConst_of_twoMode_overlap`, `rnAdS4Subspace`,
    `rnAdS4Subspace_overlap_bounds`, `rnAdS4Subspace_cholesky_gram`,
    `rnAdS4Subspace_one_lt_kreissConst`, `rnAdS4Subspace_transient_growth`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_05871

open MeasureTheory intervalIntegral
open scoped InnerProductSpace ComplexOrder

/-! ### Genuine `InnerProductSpace ℂ` from `energyInner` on `[0, 1]` -/

/-- Admissible RN-$\mathrm{AdS}_4$ parameter tuple $(\mu, q, \vec{k}^2, z_c)$ guaranteeing a
spacelike hyperboloidal slice and positive-definite unshifted scalar energy on $[0, 1]$. -/
@[ext]
structure SubextremalRNAdS4 where
  /-- Chemical potential $\mu$. -/
  μ : ℝ
  /-- Scalar $U(1)$ charge $q$. -/
  q : ℝ
  /-- Squared transverse momentum $\vec{k}^2$. -/
  kSq : ℝ
  /-- Cauchy horizon root $z_c$. -/
  zc : ℝ
  /-- Subextremal energy-positivity bound $\mu^2 < 8$. -/
  hμ8 : μ ^ 2 < 8
  /-- Non-negativity of squared transverse momentum $\vec{k}^2 \ge 0$. -/
  hkSq : 0 ≤ kSq
  /-- Cauchy horizon cubic equation $\mu^2 z_c^3 - 4 z_c^2 - 4 z_c - 4 = 0$. -/
  hroot : IsCauchyHorizonRoot μ zc

namespace SubextremalRNAdS4

/-- Any parameter tuple satisfying $\mu^2 < 8$ automatically satisfies $\mu^2 < 12$. -/
theorem hμ12 (p : SubextremalRNAdS4) : p.μ ^ 2 < 12 := by
  linarith [p.hμ8]

/-- Every Cauchy horizon root in `SubextremalRNAdS4` is strictly positive. -/
theorem hzc_pos (p : SubextremalRNAdS4) : 0 < p.zc :=
  pos_of_isCauchyHorizonRoot p.hroot

end SubextremalRNAdS4

/-- Space of continuous scalar perturbation profiles $(\chi, \partial_z \chi, \partial_\tau \chi)$
on the compact hyperboloidal radial interval $[0, 1]$, indexed by `p : SubextremalRNAdS4`. -/
@[ext]
structure EnergyModeSpace (_p : SubextremalRNAdS4) where
  /-- Scalar radial profile $\chi$ restricted to $[0, 1]$. -/
  χ : Set.Icc (0 : ℝ) 1 → ℂ
  /-- Radial derivative profile $\partial_z \chi$ restricted to $[0, 1]$. -/
  χ_z : Set.Icc (0 : ℝ) 1 → ℂ
  /-- Time derivative profile $\partial_\tau \chi$ restricted to $[0, 1]$. -/
  χ_t : Set.Icc (0 : ℝ) 1 → ℂ
  /-- Continuity of $\chi$ on $[0, 1]$. -/
  continuous_χ : Continuous χ
  /-- Continuity of $\partial_z \chi$ on $[0, 1]$. -/
  continuous_χ_z : Continuous χ_z
  /-- Continuity of $\partial_\tau \chi$ on $[0, 1]$. -/
  continuous_χ_t : Continuous χ_t

namespace EnergyModeSpace

variable {p : SubextremalRNAdS4}

instance instZero : Zero (EnergyModeSpace p) :=
  ⟨⟨0, 0, 0, continuous_const, continuous_const, continuous_const⟩⟩

instance instAdd : Add (EnergyModeSpace p) :=
  ⟨fun ξ₁ ξ₂ ↦
    ⟨ξ₁.χ + ξ₂.χ, ξ₁.χ_z + ξ₂.χ_z, ξ₁.χ_t + ξ₂.χ_t,
      ξ₁.continuous_χ.add ξ₂.continuous_χ,
      ξ₁.continuous_χ_z.add ξ₂.continuous_χ_z,
      ξ₁.continuous_χ_t.add ξ₂.continuous_χ_t⟩⟩

instance instNeg : Neg (EnergyModeSpace p) :=
  ⟨fun ξ ↦
    ⟨-ξ.χ, -ξ.χ_z, -ξ.χ_t,
      ξ.continuous_χ.neg, ξ.continuous_χ_z.neg, ξ.continuous_χ_t.neg⟩⟩

instance instSub : Sub (EnergyModeSpace p) :=
  ⟨fun ξ₁ ξ₂ ↦
    ⟨ξ₁.χ - ξ₂.χ, ξ₁.χ_z - ξ₂.χ_z, ξ₁.χ_t - ξ₂.χ_t,
      ξ₁.continuous_χ.sub ξ₂.continuous_χ,
      ξ₁.continuous_χ_z.sub ξ₂.continuous_χ_z,
      ξ₁.continuous_χ_t.sub ξ₂.continuous_χ_t⟩⟩

instance instSMulComplex : SMul ℂ (EnergyModeSpace p) :=
  ⟨fun c ξ ↦
    ⟨c • ξ.χ, c • ξ.χ_z, c • ξ.χ_t,
      continuous_const.mul ξ.continuous_χ,
      continuous_const.mul ξ.continuous_χ_z,
      continuous_const.mul ξ.continuous_χ_t⟩⟩

@[simp] theorem zero_χ (z : Set.Icc (0 : ℝ) 1) : (0 : EnergyModeSpace p).χ z = 0 := by rfl
@[simp] theorem zero_χ_z (z : Set.Icc (0 : ℝ) 1) : (0 : EnergyModeSpace p).χ_z z = 0 := by rfl
@[simp] theorem zero_χ_t (z : Set.Icc (0 : ℝ) 1) : (0 : EnergyModeSpace p).χ_t z = 0 := by rfl

@[simp] theorem add_χ (ξ₁ ξ₂ : EnergyModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (ξ₁ + ξ₂).χ z = ξ₁.χ z + ξ₂.χ z := by rfl

@[simp] theorem add_χ_z (ξ₁ ξ₂ : EnergyModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (ξ₁ + ξ₂).χ_z z = ξ₁.χ_z z + ξ₂.χ_z z := by rfl

@[simp] theorem add_χ_t (ξ₁ ξ₂ : EnergyModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (ξ₁ + ξ₂).χ_t z = ξ₁.χ_t z + ξ₂.χ_t z := by rfl

@[simp] theorem neg_χ (ξ : EnergyModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (-ξ).χ z = -ξ.χ z := by rfl

@[simp] theorem neg_χ_z (ξ : EnergyModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (-ξ).χ_z z = -ξ.χ_z z := by rfl

@[simp] theorem neg_χ_t (ξ : EnergyModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (-ξ).χ_t z = -ξ.χ_t z := by rfl

@[simp] theorem sub_χ (ξ₁ ξ₂ : EnergyModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (ξ₁ - ξ₂).χ z = ξ₁.χ z - ξ₂.χ z := by rfl

@[simp] theorem sub_χ_z (ξ₁ ξ₂ : EnergyModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (ξ₁ - ξ₂).χ_z z = ξ₁.χ_z z - ξ₂.χ_z z := by rfl

@[simp] theorem sub_χ_t (ξ₁ ξ₂ : EnergyModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (ξ₁ - ξ₂).χ_t z = ξ₁.χ_t z - ξ₂.χ_t z := by rfl

@[simp] theorem smul_χ (c : ℂ) (ξ : EnergyModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (c • ξ).χ z = c * ξ.χ z := by rfl

@[simp] theorem smul_χ_z (c : ℂ) (ξ : EnergyModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (c • ξ).χ_z z = c * ξ.χ_z z := by rfl

@[simp] theorem smul_χ_t (c : ℂ) (ξ : EnergyModeSpace p) (z : Set.Icc (0 : ℝ) 1) :
    (c • ξ).χ_t z = c * ξ.χ_t z := by rfl

instance instAddCommGroup : AddCommGroup (EnergyModeSpace p) where
  add_assoc a b c := by ext z <;> simp [add_assoc]
  zero_add a := by ext z <;> simp
  add_zero a := by ext z <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext z <;> simp
  sub_eq_add_neg a b := by ext z <;> simp [sub_eq_add_neg]
  add_comm a b := by ext z <;> simp [add_comm]

instance instModuleComplex : Module ℂ (EnergyModeSpace p) where
  one_smul a := by ext z <;> simp
  mul_smul c d a := by ext z <;> simp [mul_assoc]
  smul_zero c := by ext z <;> simp
  smul_add c a b := by ext z <;> simp [mul_add]
  add_smul c d a := by ext z <;> simp [add_mul]
  zero_smul a := by ext z <;> simp

/-- Canonical extension of `ξ : EnergyModeSpace p` to a `HyperboloidalMode` on `ℝ`, vanishing
outside $[0, 1]$. -/
def toHyperboloidalMode (ξ : EnergyModeSpace p) : HyperboloidalMode where
  χ z := if hz : z ∈ Set.Icc (0 : ℝ) 1 then ξ.χ ⟨z, hz⟩ else 0
  χ_z z := if hz : z ∈ Set.Icc (0 : ℝ) 1 then ξ.χ_z ⟨z, hz⟩ else 0
  χ_t z := if hz : z ∈ Set.Icc (0 : ℝ) 1 then ξ.χ_t ⟨z, hz⟩ else 0

theorem toHyperboloidalMode_def (ξ : EnergyModeSpace p) :
    ξ.toHyperboloidalMode =
      { χ := fun z ↦ if hz : z ∈ Set.Icc (0 : ℝ) 1 then ξ.χ ⟨z, hz⟩ else 0
        χ_z := fun z ↦ if hz : z ∈ Set.Icc (0 : ℝ) 1 then ξ.χ_z ⟨z, hz⟩ else 0
        χ_t := fun z ↦ if hz : z ∈ Set.Icc (0 : ℝ) 1 then ξ.χ_t ⟨z, hz⟩ else 0 } := by
  rfl

@[simp]
theorem toHyperboloidalMode_χ_of_mem (ξ : EnergyModeSpace p) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ξ.toHyperboloidalMode.χ z = ξ.χ ⟨z, hz⟩ := by
  simp only [toHyperboloidalMode_def]; split_ifs; rfl

@[simp]
theorem toHyperboloidalMode_χ_z_of_mem (ξ : EnergyModeSpace p) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ξ.toHyperboloidalMode.χ_z z = ξ.χ_z ⟨z, hz⟩ := by
  simp only [toHyperboloidalMode_def]; split_ifs; rfl

@[simp]
theorem toHyperboloidalMode_χ_t_of_mem (ξ : EnergyModeSpace p) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ξ.toHyperboloidalMode.χ_t z = ξ.χ_t ⟨z, hz⟩ := by
  simp only [toHyperboloidalMode_def]; split_ifs; rfl

private lemma toHyperboloidalMode_χ_of_notMem (ξ : EnergyModeSpace p) {z : ℝ}
    (hz : z ∉ Set.Icc (0 : ℝ) 1) : ξ.toHyperboloidalMode.χ z = 0 := by
  simp only [toHyperboloidalMode_def]; split_ifs; rfl

private lemma toHyperboloidalMode_χ_z_of_notMem (ξ : EnergyModeSpace p) {z : ℝ}
    (hz : z ∉ Set.Icc (0 : ℝ) 1) : ξ.toHyperboloidalMode.χ_z z = 0 := by
  simp only [toHyperboloidalMode_def]; split_ifs; rfl

private lemma toHyperboloidalMode_χ_t_of_notMem (ξ : EnergyModeSpace p) {z : ℝ}
    (hz : z ∉ Set.Icc (0 : ℝ) 1) : ξ.toHyperboloidalMode.χ_t z = 0 := by
  simp only [toHyperboloidalMode_def]; split_ifs; rfl

/-- Continuity on $[0, 1]$ of all three components of `ξ.toHyperboloidalMode`. -/
theorem toHyperboloidalMode_continuousOn (ξ : EnergyModeSpace p) :
    ContinuousOn ξ.toHyperboloidalMode.χ (Set.Icc 0 1) ∧
      ContinuousOn ξ.toHyperboloidalMode.χ_z (Set.Icc 0 1) ∧
      ContinuousOn ξ.toHyperboloidalMode.χ_t (Set.Icc 0 1) := by
  have h1 : (Set.Icc (0 : ℝ) 1).domRestrict ξ.toHyperboloidalMode.χ = ξ.χ :=
    funext fun z ↦ ξ.toHyperboloidalMode_χ_of_mem z.2
  have h2 : (Set.Icc (0 : ℝ) 1).domRestrict ξ.toHyperboloidalMode.χ_z = ξ.χ_z :=
    funext fun z ↦ ξ.toHyperboloidalMode_χ_z_of_mem z.2
  have h3 : (Set.Icc (0 : ℝ) 1).domRestrict ξ.toHyperboloidalMode.χ_t = ξ.χ_t :=
    funext fun z ↦ ξ.toHyperboloidalMode_χ_t_of_mem z.2
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr ?_,
    continuousOn_iff_continuous_domRestrict.mpr ?_,
    continuousOn_iff_continuous_domRestrict.mpr ?_⟩
  · rw [h1]; exact ξ.continuous_χ
  · rw [h2]; exact ξ.continuous_χ_z
  · rw [h3]; exact ξ.continuous_χ_t

@[simp]
theorem toHyperboloidalMode_zero : (0 : EnergyModeSpace p).toHyperboloidalMode = 0 := by
  ext z <;> by_cases hz : z ∈ Set.Icc (0 : ℝ) 1 <;>
    simp [toHyperboloidalMode_χ_of_notMem, toHyperboloidalMode_χ_z_of_notMem,
      toHyperboloidalMode_χ_t_of_notMem, hz]

@[simp]
theorem toHyperboloidalMode_add (ξ₁ ξ₂ : EnergyModeSpace p) :
    (ξ₁ + ξ₂).toHyperboloidalMode = ξ₁.toHyperboloidalMode + ξ₂.toHyperboloidalMode := by
  ext z <;> by_cases hz : z ∈ Set.Icc (0 : ℝ) 1 <;>
    simp [toHyperboloidalMode_χ_of_notMem, toHyperboloidalMode_χ_z_of_notMem,
      toHyperboloidalMode_χ_t_of_notMem, hz]

@[simp]
theorem toHyperboloidalMode_smul (c : ℂ) (ξ : EnergyModeSpace p) :
    (c • ξ).toHyperboloidalMode = c • ξ.toHyperboloidalMode := by
  ext z <;> by_cases hz : z ∈ Set.Icc (0 : ℝ) 1 <;>
    simp [toHyperboloidalMode_χ_of_notMem, toHyperboloidalMode_χ_z_of_notMem,
      toHyperboloidalMode_χ_t_of_notMem, hz]

@[simp]
theorem toHyperboloidalMode_sum {ι : Type*} (s : Finset ι) (f : ι → EnergyModeSpace p) :
    (∑ i ∈ s, f i).toHyperboloidalMode = ∑ i ∈ s, (f i).toHyperboloidalMode := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

/-- Restriction of a `HyperboloidalMode` whose three components are continuous on $[0, 1]$ to
`EnergyModeSpace p`. -/
def ofHyperboloidalMode (p : SubextremalRNAdS4) (ξ : HyperboloidalMode)
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1)) : EnergyModeSpace p where
  χ z := ξ.χ z.1
  χ_z z := ξ.χ_z z.1
  χ_t z := ξ.χ_t z.1
  continuous_χ := continuousOn_iff_continuous_domRestrict.mp hχ
  continuous_χ_z := continuousOn_iff_continuous_domRestrict.mp hχz
  continuous_χ_t := continuousOn_iff_continuous_domRestrict.mp hχt

theorem ofHyperboloidalMode_def (p : SubextremalRNAdS4) (ξ : HyperboloidalMode)
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1)) :
    ofHyperboloidalMode p ξ hχ hχz hχt =
      { χ := fun z ↦ ξ.χ z.1
        χ_z := fun z ↦ ξ.χ_z z.1
        χ_t := fun z ↦ ξ.χ_t z.1
        continuous_χ := continuousOn_iff_continuous_domRestrict.mp hχ
        continuous_χ_z := continuousOn_iff_continuous_domRestrict.mp hχz
        continuous_χ_t := continuousOn_iff_continuous_domRestrict.mp hχt } := by
  rfl

@[simp]
theorem ofHyperboloidalMode_χ (p : SubextremalRNAdS4) (ξ : HyperboloidalMode)
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1)) (z : Set.Icc (0 : ℝ) 1) :
    (ofHyperboloidalMode p ξ hχ hχz hχt).χ z = ξ.χ z.1 := by
  rw [ofHyperboloidalMode_def]

@[simp]
theorem ofHyperboloidalMode_χ_z (p : SubextremalRNAdS4) (ξ : HyperboloidalMode)
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1)) (z : Set.Icc (0 : ℝ) 1) :
    (ofHyperboloidalMode p ξ hχ hχz hχt).χ_z z = ξ.χ_z z.1 := by
  rw [ofHyperboloidalMode_def]

@[simp]
theorem ofHyperboloidalMode_χ_t (p : SubextremalRNAdS4) (ξ : HyperboloidalMode)
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1)) (z : Set.Icc (0 : ℝ) 1) :
    (ofHyperboloidalMode p ξ hχ hχz hχt).χ_t z = ξ.χ_t z.1 := by
  rw [ofHyperboloidalMode_def]

end EnergyModeSpace

/-- Agreement of `energyInner` on `[0, 1]` after restricting continuous `HyperboloidalMode`s via
`EnergyModeSpace.ofHyperboloidalMode` and extending back via `toHyperboloidalMode`. -/
theorem energyInner_ofHyperboloidalMode (p : SubextremalRNAdS4) (μ q kSq : ℝ) (hp : ℝ → ℝ)
    {ξ₁ ξ₂ : HyperboloidalMode}
    (hχ₁ : ContinuousOn ξ₁.χ (Set.Icc 0 1)) (hχz₁ : ContinuousOn ξ₁.χ_z (Set.Icc 0 1))
    (hχt₁ : ContinuousOn ξ₁.χ_t (Set.Icc 0 1))
    (hχ₂ : ContinuousOn ξ₂.χ (Set.Icc 0 1)) (hχz₂ : ContinuousOn ξ₂.χ_z (Set.Icc 0 1))
    (hχt₂ : ContinuousOn ξ₂.χ_t (Set.Icc 0 1)) :
    energyInner μ q kSq hp
        (EnergyModeSpace.ofHyperboloidalMode p ξ₁ hχ₁ hχz₁ hχt₁).toHyperboloidalMode
        (EnergyModeSpace.ofHyperboloidalMode p ξ₂ hχ₂ hχz₂ hχt₂).toHyperboloidalMode =
      energyInner μ q kSq hp ξ₁ ξ₂ := by
  rw [energyInner_def, energyInner_def]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hz
  rw [energyInnerIntegrand_def, energyInnerIntegrand_def]
  simp only [EnergyModeSpace.toHyperboloidalMode_χ_of_mem _ hz,
    EnergyModeSpace.toHyperboloidalMode_χ_z_of_mem _ hz,
    EnergyModeSpace.toHyperboloidalMode_χ_t_of_mem _ hz,
    EnergyModeSpace.ofHyperboloidalMode_χ, EnergyModeSpace.ofHyperboloidalMode_χ_z,
    EnergyModeSpace.ofHyperboloidalMode_χ_t]

/-- Agreement of `scalarEnergy` on `[0, 1]` after restricting a continuous `HyperboloidalMode` via
`EnergyModeSpace.ofHyperboloidalMode` and extending back via `toHyperboloidalMode`. -/
theorem scalarEnergy_ofHyperboloidalMode (p : SubextremalRNAdS4) (μ q kSq : ℝ) (hp : ℝ → ℝ)
    {ξ : HyperboloidalMode}
    (hχ : ContinuousOn ξ.χ (Set.Icc 0 1)) (hχz : ContinuousOn ξ.χ_z (Set.Icc 0 1))
    (hχt : ContinuousOn ξ.χ_t (Set.Icc 0 1)) :
    scalarEnergy μ q kSq hp
        (EnergyModeSpace.ofHyperboloidalMode p ξ hχ hχz hχt).toHyperboloidalMode =
      scalarEnergy μ q kSq hp ξ := by
  rw [scalarEnergy_def, scalarEnergy_def, energyInner_ofHyperboloidalMode]

private lemma energyInner_add_left_modes (p : SubextremalRNAdS4)
    (ξ₁ ξ₂ ξ₃ : EnergyModeSpace p) :
    energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
        (ξ₁.toHyperboloidalMode + ξ₂.toHyperboloidalMode) ξ₃.toHyperboloidalMode =
      energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
          ξ₁.toHyperboloidalMode ξ₃.toHyperboloidalMode +
        energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
          ξ₂.toHyperboloidalMode ξ₃.toHyperboloidalMode := by
  have h1 := ξ₁.toHyperboloidalMode_continuousOn
  have h2 := ξ₂.toHyperboloidalMode_continuousOn
  have h3 := ξ₃.toHyperboloidalMode_continuousOn
  rw [← conj_energyInner, energyInner_eq_integral_regular p.hμ12 p.hroot]
  have hint31 : IntervalIntegrable
      (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
        ξ₃.toHyperboloidalMode ξ₁.toHyperboloidalMode) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
      continuousOn_energyInnerRegularIntegrand p.q p.kSq p.hμ12 p.hzc_pos
        h3.1 h3.2.1 h3.2.2 h1.1 h1.2.1 h1.2.2).intervalIntegrable
  have hint32 : IntervalIntegrable
      (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
        ξ₃.toHyperboloidalMode ξ₂.toHyperboloidalMode) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
      continuousOn_energyInnerRegularIntegrand p.q p.kSq p.hμ12 p.hzc_pos
        h3.1 h3.2.1 h3.2.2 h2.1 h2.2.1 h2.2.2).intervalIntegrable
  have hsplit : ∫ z in (0 : ℝ)..1,
      energyInnerRegularIntegrand p.μ p.q p.kSq p.zc ξ₃.toHyperboloidalMode
        (ξ₁.toHyperboloidalMode + ξ₂.toHyperboloidalMode) z =
      (∫ z in (0 : ℝ)..1,
        energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
          ξ₃.toHyperboloidalMode ξ₁.toHyperboloidalMode z) +
      (∫ z in (0 : ℝ)..1,
        energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
          ξ₃.toHyperboloidalMode ξ₂.toHyperboloidalMode z) := by
    rw [← intervalIntegral.integral_add hint31 hint32]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [energyInnerRegularIntegrand_def, energyInnerRegularIntegrand_def,
      energyInnerRegularIntegrand_def]
    simp only [HyperboloidalMode.add_χ, HyperboloidalMode.add_χ_z, HyperboloidalMode.add_χ_t]
    ring
  rw [hsplit, map_add,
    ← energyInner_eq_integral_regular p.hμ12 p.hroot ξ₃.toHyperboloidalMode ξ₁.toHyperboloidalMode,
    ← energyInner_eq_integral_regular p.hμ12 p.hroot ξ₃.toHyperboloidalMode ξ₂.toHyperboloidalMode,
    conj_energyInner, conj_energyInner]

/-- `InnerProductSpace.Core` on `EnergyModeSpace p` induced by the Hermitian energy pairing
`energyInner`. -/
@[instance_reducible]
def energyInnerCore (p : SubextremalRNAdS4) : InnerProductSpace.Core ℂ (EnergyModeSpace p) where
  inner ξ₁ ξ₂ :=
    energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
      ξ₁.toHyperboloidalMode ξ₂.toHyperboloidalMode
  conj_inner_symm ξ₁ ξ₂ :=
    conj_energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
      ξ₂.toHyperboloidalMode ξ₁.toHyperboloidalMode
  re_inner_nonneg ξ := by
    change 0 ≤ (energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
      ξ.toHyperboloidalMode ξ.toHyperboloidalMode).re
    rw [← scalarEnergy_def]
    have hc := ξ.toHyperboloidalMode_continuousOn
    exact scalarEnergy_nonneg p.hμ8 p.hkSq p.hroot hc.1 hc.2.1 hc.2.2
  add_left ξ₁ ξ₂ ξ₃ := by
    rw [EnergyModeSpace.toHyperboloidalMode_add]
    exact energyInner_add_left_modes p ξ₁ ξ₂ ξ₃
  smul_left ξ₁ ξ₂ r := by
    rw [EnergyModeSpace.toHyperboloidalMode_smul]
    exact energyInner_smul_left p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc) r
      ξ₁.toHyperboloidalMode ξ₂.toHyperboloidalMode
  definite ξ hzero := by
    have hc := ξ.toHyperboloidalMode_continuousOn
    have hE0 :
        scalarEnergy p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
          ξ.toHyperboloidalMode = 0 := by
      rw [scalarEnergy_def, hzero, Complex.zero_re]
    have hvanish_Ioc : ∀ z ∈ Set.Ioc (0 : ℝ) 1,
        ξ.toHyperboloidalMode.χ z = 0 ∧ ξ.toHyperboloidalMode.χ_t z = 0 := by
      intro z hz
      constructor
      · by_contra hne
        have hpos := scalarEnergy_pos_of_ne_zero (q := p.q) p.hμ8 p.hkSq p.hroot hc.1 hc.2.1
          hc.2.2 hz (Or.inl hne)
        linarith
      · by_contra hne
        have hpos := scalarEnergy_pos_of_ne_zero (q := p.q) p.hμ8 p.hkSq p.hroot hc.1 hc.2.1
          hc.2.2 hz (Or.inr hne)
        linarith
    have hcont_c := continuousOn_energyInnerRegularIntegrand p.q p.kSq p.hμ12 p.hzc_pos
      hc.1 hc.2.1 hc.2.2 hc.1 hc.2.1 hc.2.2
    have hcont_re : ContinuousOn
        (fun z ↦ (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
          ξ.toHyperboloidalMode ξ.toHyperboloidalMode z).re) (Set.Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn hcont_c
    have hint : IntervalIntegrable
        (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
          ξ.toHyperboloidalMode ξ.toHyperboloidalMode)
        volume 0 1 :=
      (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcont_c).intervalIntegrable
    have hint_zero :
        ∫ z in (0 : ℝ)..1,
          (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
            ξ.toHyperboloidalMode ξ.toHyperboloidalMode z).re = 0 := by
      have hre : (∫ z in (0 : ℝ)..1,
          energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
            ξ.toHyperboloidalMode ξ.toHyperboloidalMode z).re =
          ∫ z in (0 : ℝ)..1,
            (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
              ξ.toHyperboloidalMode ξ.toHyperboloidalMode z).re :=
        (Complex.reCLM.intervalIntegral_comp_comm hint).symm
      rw [← hre, ← energyInner_eq_integral_regular p.hμ12 p.hroot, hzero, Complex.zero_re]
    have hre_eq : ∀ z ∈ Set.Ioc (0 : ℝ) 1,
        (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
            ξ.toHyperboloidalMode ξ.toHyperboloidalMode z).re =
          pERegular p.μ z * Complex.normSq (ξ.toHyperboloidalMode.χ_z z) := by
      intro z hz
      obtain ⟨hχ, hχt⟩ := hvanish_Ioc z hz
      rw [energyInnerRegularIntegrand_def, hχ, hχt]
      simp [Complex.normSq_apply]; ring
    have hre_nonneg : ∀ z ∈ Set.Ioc (0 : ℝ) 1,
        0 ≤ (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
          ξ.toHyperboloidalMode ξ.toHyperboloidalMode z).re := by
      intro z hz
      rw [hre_eq z hz, pERegular_def]
      refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz.2))
        (blackeningCubicFactor_pos_of_lt p.hμ12 hz.1.le hz.2).le) (by norm_num))
        (Complex.normSq_nonneg _)
    have hvanish_z_Ioo : ∀ z ∈ Set.Ioo (0 : ℝ) 1, ξ.toHyperboloidalMode.χ_z z = 0 := by
      intro z hz
      have hp_pos : 0 < pERegular p.μ z := by
        rw [pERegular_def]
        exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hz.1) (sub_pos.mpr hz.2))
          (blackeningCubicFactor_pos_of_lt p.hμ12 hz.1.le hz.2.le)) (by norm_num)
      have hnonpos : (energyInnerRegularIntegrand p.μ p.q p.kSq p.zc
          ξ.toHyperboloidalMode ξ.toHyperboloidalMode z).re ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hint_pos := intervalIntegral.integral_pos zero_lt_one hcont_re hre_nonneg
          ⟨z, ⟨hz.1.le, hz.2.le⟩, hpos⟩
        linarith
      have heq0 : pERegular p.μ z * Complex.normSq (ξ.toHyperboloidalMode.χ_z z) = 0 :=
        le_antisymm (hre_eq z ⟨hz.1, hz.2.le⟩ ▸ hnonpos)
          (mul_nonneg hp_pos.le (Complex.normSq_nonneg _))
      exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_left hp_pos.ne')
    have hclos : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    have hIoo1 : Set.EqOn ξ.toHyperboloidalMode.χ (0 : ℝ → ℂ) (Set.Ioo 0 1) :=
      fun z hz ↦ (hvanish_Ioc z ⟨hz.1, hz.2.le⟩).1
    have hIoo3 : Set.EqOn ξ.toHyperboloidalMode.χ_t (0 : ℝ → ℂ) (Set.Ioo 0 1) :=
      fun z hz ↦ (hvanish_Ioc z ⟨hz.1, hz.2.le⟩).2
    have hIcc1 : Set.EqOn ξ.toHyperboloidalMode.χ (0 : ℝ → ℂ) (Set.Icc 0 1) :=
      hIoo1.of_subset_closure hc.1 continuousOn_const Set.Ioo_subset_Icc_self hclos
    have hIcc2 : Set.EqOn ξ.toHyperboloidalMode.χ_z (0 : ℝ → ℂ) (Set.Icc 0 1) :=
      Set.EqOn.of_subset_closure hvanish_z_Ioo hc.2.1 continuousOn_const
        Set.Ioo_subset_Icc_self hclos
    have hIcc3 : Set.EqOn ξ.toHyperboloidalMode.χ_t (0 : ℝ → ℂ) (Set.Icc 0 1) :=
      hIoo3.of_subset_closure hc.2.2 continuousOn_const Set.Ioo_subset_Icc_self hclos
    ext z
    · simpa [EnergyModeSpace.toHyperboloidalMode_χ_of_mem _ z.2] using hIcc1 z.2
    · simpa [EnergyModeSpace.toHyperboloidalMode_χ_z_of_mem _ z.2] using hIcc2 z.2
    · simpa [EnergyModeSpace.toHyperboloidalMode_χ_t_of_mem _ z.2] using hIcc3 z.2

theorem energyInnerCore_inner_apply (p : SubextremalRNAdS4) (ξ₁ ξ₂ : EnergyModeSpace p) :
    (energyInnerCore p).inner ξ₁ ξ₂ =
      energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
        ξ₁.toHyperboloidalMode ξ₂.toHyperboloidalMode := by
  rfl

/-- Normed abelian group instance on `EnergyModeSpace p` induced by `energyInnerCore p`. -/
instance instNormedAddCommGroupEnergyModeSpace (p : SubextremalRNAdS4) :
    NormedAddCommGroup (EnergyModeSpace p) :=
  (energyInnerCore p).toNormedAddCommGroup

/-- Diamond-free complex inner product space instance on `EnergyModeSpace p` built directly
against `instNormedAddCommGroupEnergyModeSpace`. -/
instance instInnerProductSpaceEnergyModeSpace (p : SubextremalRNAdS4) :
    InnerProductSpace ℂ (EnergyModeSpace p) where
  inner := (energyInnerCore p).inner
  norm_smul_le c ξ := by
    have hnorm : ∀ η : EnergyModeSpace p,
        ‖η‖ = Real.sqrt (scalarEnergy p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
          η.toHyperboloidalMode) := fun η ↦ by
      change Real.sqrt (((energyInnerCore p).inner η η).re) = _
      rw [energyInnerCore_inner_apply, scalarEnergy_def]
    rw [hnorm, hnorm, EnergyModeSpace.toHyperboloidalMode_smul, scalarEnergy_smul,
      Complex.normSq_eq_norm_sq, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]
  norm_sq_eq_re_inner ξ := by
    change (Real.sqrt (((energyInnerCore p).inner ξ ξ).re)) ^ 2 = ((energyInnerCore p).inner ξ ξ).re
    exact Real.sq_sqrt ((energyInnerCore p).re_inner_nonneg ξ)
  conj_inner_symm := (energyInnerCore p).conj_inner_symm
  add_left := (energyInnerCore p).add_left
  smul_left := (energyInnerCore p).smul_left

/-- Explicit energy integral formula for the inner product on `EnergyModeSpace p`. -/
theorem inner_energyModeSpace_eq (p : SubextremalRNAdS4) (ξ₁ ξ₂ : EnergyModeSpace p) :
    ⟪ξ₁, ξ₂⟫_ℂ =
      energyInner p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
        ξ₁.toHyperboloidalMode ξ₂.toHyperboloidalMode := by
  rfl

/-- Identification of `‖ξ‖^2` on `EnergyModeSpace p` with the unshifted scalar energy
$E_\psi[\xi]$. -/
theorem norm_sq_energyModeSpace_eq_scalarEnergy (p : SubextremalRNAdS4) (ξ : EnergyModeSpace p) :
    ‖ξ‖ ^ 2 =
      scalarEnergy p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc) ξ.toHyperboloidalMode := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_energyModeSpace_eq,
    scalarEnergy_def]

/-! ### Finite QNM Span Constructor and Physical Energy Bridge -/

/-- The finite-dimensional subspace `W ⊆ EnergyModeSpace p` spanned by `M` profiles `ξ`. -/
def qnmSpan {p : SubextremalRNAdS4} {M : ℕ} (ξ : Fin M → EnergyModeSpace p) :
    Submodule ℂ (EnergyModeSpace p) :=
  Submodule.span ℂ (Set.range ξ)

theorem qnmSpan_def {p : SubextremalRNAdS4} {M : ℕ} (ξ : Fin M → EnergyModeSpace p) :
    qnmSpan ξ = Submodule.span ℂ (Set.range ξ) := by
  rfl

/-- Each spanning profile `ξ n` belongs to `qnmSpan ξ`. -/
theorem mem_qnmSpan {p : SubextremalRNAdS4} {M : ℕ} (ξ : Fin M → EnergyModeSpace p) (n : Fin M) :
    ξ n ∈ qnmSpan ξ := by
  rw [qnmSpan_def]
  exact Submodule.subset_span ⟨n, rfl⟩

/-- Constructor building a `QNMSubspace M (qnmSpan ξ)` on the energy inner product space from any
`M` linearly independent profiles `ξ : Fin M → EnergyModeSpace p` and eigenfrequencies `ω`. -/
def mkQNMSubspace (p : SubextremalRNAdS4) {M : ℕ} (ξ : Fin M → EnergyModeSpace p)
    (hli : LinearIndependent ℂ ξ) (ω : Fin M → ℂ) : QNMSubspace M (qnmSpan ξ) where
  tildeMode n := (‖ξ n‖⁻¹ : ℂ) • ⟨ξ n, mem_qnmSpan ξ n⟩
  eigenfreq := ω
  norm_tildeMode n := by
    have hne : ξ n ≠ 0 := hli.ne_zero n
    have hnorm : ‖ξ n‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    have hv : ‖(⟨ξ n, mem_qnmSpan ξ n⟩ : qnmSpan ξ)‖ = ‖ξ n‖ := rfl
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), hv]
    exact inv_mul_cancel₀ hnorm
  linearIndependent := by
    rw [Fintype.linearIndependent_iff]
    intro c hc n
    have hval : ∑ i : Fin M, (c i * (‖ξ i‖⁻¹ : ℂ)) • ξ i = 0 := by
      have hcval := congrArg Subtype.val hc
      simpa [mul_smul] using hcval
    have hcoef := Fintype.linearIndependent_iff.mp hli (fun i ↦ c i * (‖ξ i‖⁻¹ : ℂ)) hval n
    have hne : ((‖ξ n‖ : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hli.ne_zero n)))
    exact (mul_eq_zero.mp hcoef).resolve_right hne
  span_eq_top := by
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x.1 ∈ Submodule.span ℂ (Set.range ξ) := x.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨a, ha⟩ := hx
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun n ↦ a n * (‖ξ n‖ : ℂ), ?_⟩
    apply Subtype.ext
    simp only [Submodule.coe_sum, SetLike.val_smul]
    rw [← ha]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hnorm : (‖ξ n‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hli.ne_zero n))
    rw [← mul_smul, mul_assoc, mul_inv_cancel₀ hnorm, mul_one]

@[simp]
theorem mkQNMSubspace_tildeMode (p : SubextremalRNAdS4) {M : ℕ}
    (ξ : Fin M → EnergyModeSpace p) (hli : LinearIndependent ℂ ξ) (ω : Fin M → ℂ) (n : Fin M) :
    (mkQNMSubspace p ξ hli ω).tildeMode n =
      (‖ξ n‖⁻¹ : ℂ) • (⟨ξ n, mem_qnmSpan ξ n⟩ : qnmSpan ξ) := by
  rfl

@[simp]
theorem mkQNMSubspace_eigenfreq (p : SubextremalRNAdS4) {M : ℕ}
    (ξ : Fin M → EnergyModeSpace p) (hli : LinearIndependent ℂ ξ) (ω : Fin M → ℂ) (n : Fin M) :
    (mkQNMSubspace p ξ hli ω).eigenfreq n = ω n := by
  rfl

private lemma mkQNMSubspace_propagator_toHyperboloidalMode (p : SubextremalRNAdS4) {M : ℕ}
    (ξ : Fin M → EnergyModeSpace p) (hli : LinearIndependent ℂ ξ) (ω : Fin M → ℂ)
    (x₀ : qnmSpan ξ) (c : Fin M → ℂ)
    (hc : ∑ n : Fin M, c n • (mkQNMSubspace p ξ hli ω).tildeMode n = x₀) (τ : ℝ) :
    ((mkQNMSubspace p ξ hli ω).truncatedPropagator τ x₀).1.toHyperboloidalMode =
      ∑ n : Fin M,
        c n • ((mkQNMSubspace p ξ hli ω).tildeMode n).1.toHyperboloidalMode.evolve (ω n) τ := by
  let S := mkQNMSubspace p ξ hli ω
  have hprop : S.truncatedPropagator τ x₀ =
      ∑ n : Fin M, (c n * Complex.exp (-Complex.I * ω n * (τ : ℂ))) • S.tildeMode n := by
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, S.truncatedPropagator_tildeMode, mkQNMSubspace_eigenfreq, mul_smul]
  have hval : (S.truncatedPropagator τ x₀).1 =
      ∑ n : Fin M, (c n * Complex.exp (-Complex.I * ω n * (τ : ℂ))) • (S.tildeMode n).1 := by
    simpa [Submodule.coe_sum] using congrArg Subtype.val hprop
  rw [hval, EnergyModeSpace.toHyperboloidalMode_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [EnergyModeSpace.toHyperboloidalMode_smul, HyperboloidalMode.evolve_def, mul_smul]

/-- Physical energy identity along the truncated propagator in `qnmSpan ξ`: for any initial state
`x₀ = ∑ n, c n • S.tildeMode n`, `‖S.truncatedPropagator τ x₀‖ ^ 2` equals the continuum unshifted
`scalarEnergy` of the superposed time-harmonic evolution. -/
theorem norm_truncatedPropagator_sq_eq_scalarEnergy (p : SubextremalRNAdS4) {M : ℕ}
    (ξ : Fin M → EnergyModeSpace p) (hli : LinearIndependent ℂ ξ) (ω : Fin M → ℂ)
    (x₀ : qnmSpan ξ) (c : Fin M → ℂ)
    (hc : ∑ n : Fin M, c n • (mkQNMSubspace p ξ hli ω).tildeMode n = x₀) (τ : ℝ) :
    ‖(mkQNMSubspace p ξ hli ω).truncatedPropagator τ x₀‖ ^ 2 =
      scalarEnergy p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
        (∑ n : Fin M,
          c n • ((mkQNMSubspace p ξ hli ω).tildeMode n).1.toHyperboloidalMode.evolve (ω n) τ) := by
  rw [show ‖(mkQNMSubspace p ξ hli ω).truncatedPropagator τ x₀‖ =
      ‖((mkQNMSubspace p ξ hli ω).truncatedPropagator τ x₀).1‖ from rfl,
    norm_sq_energyModeSpace_eq_scalarEnergy,
    mkQNMSubspace_propagator_toHyperboloidalMode p ξ hli ω x₀ c hc τ]

private lemma hamiltonianAction_sum {ι : Type*} (μ q kSq z ft dft hp hpp : ℝ) (s : Finset ι)
    (χ χ_z χ_zz π π_z : ι → ℂ) :
    hamiltonianAction μ q kSq z ft dft hp hpp
        (∑ i ∈ s, χ i) (∑ i ∈ s, χ_z i) (∑ i ∈ s, χ_zz i) (∑ i ∈ s, π i) (∑ i ∈ s, π_z i) =
      ∑ i ∈ s, hamiltonianAction μ q kSq z ft dft hp hpp
        (χ i) (χ_z i) (χ_zz i) (π i) (π_z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := hamiltonianAction_smul μ q kSq z ft dft hp hpp 0 0 0 0 0 0
    simpa using h0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hamiltonianAction_add, ih]

private lemma modeState_sum_χ {ι : Type*} (s : Finset ι) (f : ι → HyperboloidalMode) (z : ℝ) :
    (∑ i ∈ s, f i).χ z = ∑ i ∈ s, (f i).χ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

private lemma modeState_sum_χ_z {ι : Type*} (s : Finset ι) (f : ι → HyperboloidalMode) (z : ℝ) :
    (∑ i ∈ s, f i).χ_z z = ∑ i ∈ s, (f i).χ_z z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

private lemma modeState_sum_χ_t {ι : Type*} (s : Finset ι) (f : ι → HyperboloidalMode) (z : ℝ) :
    (∑ i ∈ s, f i).χ_t z = ∑ i ∈ s, (f i).χ_t z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

/-- When each basis profile `ξ n` lifts from a $C^2([0, 1])$ QNM eigenmode `(Z n, Z_z n, Z_zz n)`
solving `IsQNMEigenmode` with frequency `ω n`, every superposed trajectory
`∑ n, c n • (S.tildeMode n).1.toHyperboloidalMode.evolve (ω n) τ` solves the hyperboloidal
Hamiltonian PDE pointwise on $(0, 1)$ for every $\tau \in \mathbb{R}$. -/
theorem evolvedSuperposition_solves_hamiltonian (p : SubextremalRNAdS4) {M : ℕ}
    (ξ : Fin M → EnergyModeSpace p) (hli : LinearIndependent ℂ ξ) (ω : Fin M → ℂ)
    (Z Z_z Z_zz : Fin M → ℝ → ℂ)
    (hZ : ∀ n, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (Z n) (Z_z n z) z)
    (hZ_z : ∀ n, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (Z_z n) (Z_zz n z) z)
    (hlift_χ : ∀ (n : Fin M) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1), (ξ n).χ ⟨z, hz⟩ = Z n z)
    (hlift_χ_z : ∀ (n : Fin M) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1),
      (ξ n).χ_z ⟨z, hz⟩ = Z_z n z)
    (hlift_χ_t : ∀ (n : Fin M) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1),
      (ξ n).χ_t ⟨z, hz⟩ = -Complex.I * ω n * Z n z)
    (hmode : ∀ n, IsQNMEigenmode p.μ p.q p.kSq (hyperboloidalBlackening p.μ)
      (hyperboloidalBlackeningDeriv p.μ) (hyperboloidalHeightDeriv p.μ p.zc)
      (hyperboloidalHeightSecondDeriv p.μ p.zc) (ω n) (Z n) (Z_z n) (Z_zz n))
    (c : Fin M → ℂ) (τ : ℝ) :
    let S := mkQNMSubspace p ξ hli ω
    let ψ : ℝ → HyperboloidalMode :=
      fun t ↦ ∑ n : Fin M, c n • (S.tildeMode n).1.toHyperboloidalMode.evolve (ω n) t
    let a : ℝ → Fin M → ℂ :=
      fun t n ↦ c n * (‖ξ n‖⁻¹ : ℂ) * Complex.exp (-Complex.I * ω n * (t : ℂ))
    ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ (ψ t).χ z) ((ψ τ).χ_t z) τ ∧
      HasDerivAt (fun t ↦ (ψ t).χ_t z)
        (∑ n : Fin M, a τ n * (-Complex.I * ω n * (-Complex.I * ω n * Z n z))) τ ∧
      HasDerivAt (ψ τ).χ ((ψ τ).χ_z z) z ∧
      HasDerivAt (ψ τ).χ_z (∑ n : Fin M, a τ n * Z_zz n z) z ∧
      HasDerivAt (ψ τ).χ_t (∑ n : Fin M, a τ n * (-Complex.I * ω n * Z_z n z)) z ∧
      hamiltonianAction p.μ p.q p.kSq z (hyperboloidalBlackening p.μ z)
        (hyperboloidalBlackeningDeriv p.μ z) (hyperboloidalHeightDeriv p.μ p.zc z)
        (hyperboloidalHeightSecondDeriv p.μ p.zc z)
        ((ψ τ).χ z) ((ψ τ).χ_z z) (∑ n : Fin M, a τ n * Z_zz n z)
        ((ψ τ).χ_t z) (∑ n : Fin M, a τ n * (-Complex.I * ω n * Z_z n z)) =
        (Complex.I * (ψ τ).χ_t z,
          Complex.I * (∑ n : Fin M, a τ n * (-Complex.I * ω n * (-Complex.I * ω n * Z n z)))) := by
  intro S ψ a z hz
  have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
  have hχ_eq : ∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (ψ t).χ x = ∑ n : Fin M, a t n * Z n x := fun t x hx ↦ by
    simp only [ψ, a, S, modeState_sum_χ]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [mkQNMSubspace_tildeMode, EnergyModeSpace.toHyperboloidalMode_smul,
      EnergyModeSpace.toHyperboloidalMode_χ_of_mem _ hx, hlift_χ n x hx, mul_assoc,
      mul_left_comm]
  have hχz_eq : ∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (ψ t).χ_z x = ∑ n : Fin M, a t n * Z_z n x := fun t x hx ↦ by
    simp only [ψ, a, S, modeState_sum_χ_z]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [mkQNMSubspace_tildeMode, EnergyModeSpace.toHyperboloidalMode_smul,
      EnergyModeSpace.toHyperboloidalMode_χ_z_of_mem _ hx, hlift_χ_z n x hx, mul_assoc,
      mul_left_comm]
  have hχt_eq : ∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (ψ t).χ_t x = ∑ n : Fin M, a t n * (-Complex.I * ω n * Z n x) := fun t x hx ↦ by
    simp only [ψ, a, S, modeState_sum_χ_t]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [mkQNMSubspace_tildeMode, EnergyModeSpace.toHyperboloidalMode_smul,
      EnergyModeSpace.toHyperboloidalMode_χ_t_of_mem _ hx, hlift_χ_t n x hx, mul_assoc,
      mul_left_comm]
  have ha_dt : ∀ n : Fin M,
      HasDerivAt (fun t ↦ a t n) (a τ n * (-Complex.I * ω n)) τ := fun n ↦ by
    have hofR : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) τ :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_id' τ)
    exact (((hofR.const_mul (-Complex.I * ω n)).cexp).const_mul
      (c n * (‖ξ n‖⁻¹ : ℂ))).congr_deriv (by dsimp only [a]; ring)
  have hdt1 : HasDerivAt (fun t ↦ (ψ t).χ z) ((ψ τ).χ_t z) τ := by
    rw [funext fun t ↦ hχ_eq t z hzIcc, hχt_eq τ z hzIcc]
    exact HasDerivAt.fun_sum fun n _ ↦ ((ha_dt n).mul_const (Z n z)).congr_deriv (by ring)
  have hdt2 : HasDerivAt (fun t ↦ (ψ t).χ_t z)
      (∑ n : Fin M, a τ n * (-Complex.I * ω n * (-Complex.I * ω n * Z n z))) τ := by
    rw [funext fun t ↦ hχt_eq t z hzIcc]
    exact HasDerivAt.fun_sum fun n _ ↦
      ((ha_dt n).mul_const (-Complex.I * ω n * Z n z)).congr_deriv (by ring)
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ nhds z := isOpen_Ioo.mem_nhds hz
  have hdz1 : HasDerivAt (ψ τ).χ ((ψ τ).χ_z z) z := by
    rw [hχz_eq τ z hzIcc]
    have hev : (ψ τ).χ =ᶠ[nhds z] fun x ↦ ∑ n : Fin M, a τ n * Z n x :=
      Filter.eventually_of_mem hIoo_mem fun x hx ↦ hχ_eq τ x ⟨hx.1.le, hx.2.le⟩
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    exact HasDerivAt.fun_sum fun n _ ↦ (hZ n z hzIcc).const_mul (a τ n)
  have hdz2 : HasDerivAt (ψ τ).χ_z (∑ n : Fin M, a τ n * Z_zz n z) z := by
    have hev : (ψ τ).χ_z =ᶠ[nhds z] fun x ↦ ∑ n : Fin M, a τ n * Z_z n x :=
      Filter.eventually_of_mem hIoo_mem fun x hx ↦ hχz_eq τ x ⟨hx.1.le, hx.2.le⟩
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    exact HasDerivAt.fun_sum fun n _ ↦ (hZ_z n z hzIcc).const_mul (a τ n)
  have hdz3 : HasDerivAt (ψ τ).χ_t (∑ n : Fin M, a τ n * (-Complex.I * ω n * Z_z n z)) z := by
    have hsum : HasDerivAt (fun x ↦ ∑ n : Fin M, a τ n * (-Complex.I * ω n) * Z n x)
        (∑ n : Fin M, a τ n * (-Complex.I * ω n) * Z_z n z) z :=
      HasDerivAt.fun_sum fun n _ ↦ (hZ n z hzIcc).const_mul (a τ n * (-Complex.I * ω n))
    refine (hsum.congr_deriv (by simp only [mul_assoc])).congr_of_eventuallyEq ?_
    filter_upwards [hIoo_mem] with x hx
    rw [hχt_eq τ x ⟨hx.1.le, hx.2.le⟩]
    simp only [mul_assoc]
  have hpde : hamiltonianAction p.μ p.q p.kSq z (hyperboloidalBlackening p.μ z)
        (hyperboloidalBlackeningDeriv p.μ z) (hyperboloidalHeightDeriv p.μ p.zc z)
        (hyperboloidalHeightSecondDeriv p.μ p.zc z)
        ((ψ τ).χ z) ((ψ τ).χ_z z) (∑ n : Fin M, a τ n * Z_zz n z)
        ((ψ τ).χ_t z) (∑ n : Fin M, a τ n * (-Complex.I * ω n * Z_z n z)) =
      (Complex.I * (ψ τ).χ_t z,
        Complex.I * (∑ n : Fin M, a τ n * (-Complex.I * ω n * (-Complex.I * ω n * Z n z)))) := by
    rw [hχ_eq τ z hzIcc, hχz_eq τ z hzIcc, hχt_eq τ z hzIcc, hamiltonianAction_sum]
    have hterm : ∀ n : Fin M,
        hamiltonianAction p.μ p.q p.kSq z (hyperboloidalBlackening p.μ z)
          (hyperboloidalBlackeningDeriv p.μ z) (hyperboloidalHeightDeriv p.μ p.zc z)
          (hyperboloidalHeightSecondDeriv p.μ p.zc z)
          (a τ n * Z n z) (a τ n * Z_z n z) (a τ n * Z_zz n z)
          (a τ n * (-Complex.I * ω n * Z n z)) (a τ n * (-Complex.I * ω n * Z_z n z)) =
          (Complex.I * (a τ n * (-Complex.I * ω n * Z n z)),
            Complex.I * (a τ n * (-Complex.I * ω n * (-Complex.I * ω n * Z n z)))) := by
      intro n
      rw [hamiltonianAction_smul, (isQNMEigenmode_iff _ _ _ _ _ _ _ _ _ _ _).mp (hmode n) z hz]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · calc a τ n * (ω n * Z n z) = -(Complex.I * Complex.I) * (a τ n * (ω n * Z n z)) := by simp
          _ = Complex.I * (a τ n * (-Complex.I * ω n * Z n z)) := by ring
      · calc a τ n * (ω n * (-Complex.I * ω n * Z n z)) =
              -(Complex.I * Complex.I) * (a τ n * (ω n * (-Complex.I * ω n * Z n z))) := by simp
          _ = Complex.I * (a τ n * (-Complex.I * ω n * (-Complex.I * ω n * Z n z))) := by ring
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n]
    apply Prod.ext
    · rw [Prod.fst_sum]; dsimp only; rw [Finset.mul_sum]
    · rw [Prod.snd_sum]; dsimp only; rw [Finset.mul_sum]
  exact ⟨hdt1, hdt2, hdz1, hdz2, hdz3, hpde⟩

/-- Variational physical-energy ratio characterization of the growth curve on
`qnmSpan ξ`: $G_W(\tau) = \sup_{x_0 \neq 0} E_\psi[\mathcal{U}_W(\tau) x_0] / E_\psi[x_0]$. -/
theorem energyGrowthCurve_eq_sSup_scalarEnergy_ratio (p : SubextremalRNAdS4) {M : ℕ} [NeZero M]
    (ξ : Fin M → EnergyModeSpace p) (hli : LinearIndependent ℂ ξ) (ω : Fin M → ℂ) (τ : ℝ) :
    let S := mkQNMSubspace p ξ hli ω
    S.energyGrowthCurve τ =
      sSup ((fun x₀ : qnmSpan ξ ↦
        scalarEnergy p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc)
          (S.truncatedPropagator τ x₀).1.toHyperboloidalMode /
        scalarEnergy p.μ p.q p.kSq (hyperboloidalHeightDeriv p.μ p.zc) x₀.1.toHyperboloidalMode) ''
          {x₀ : qnmSpan ξ | x₀ ≠ 0}) := by
  intro S
  rw [S.energyGrowthCurve_eq_sSup_ratio τ]
  congr 1
  refine Set.image_congr fun x₀ _ ↦ ?_
  rw [show ‖S.truncatedPropagator τ x₀‖ ^ 2 = ‖(S.truncatedPropagator τ x₀).1‖ ^ 2 from rfl,
    show ‖x₀‖ ^ 2 = ‖x₀.1‖ ^ 2 from rfl,
    norm_sq_energyModeSpace_eq_scalarEnergy, norm_sq_energyModeSpace_eq_scalarEnergy]

/-! ### General Two-Mode Non-Orthogonal Resolvent Criterion -/

/-- Strict Cauchy–Schwarz bound $|\langle \tilde{\xi}_0, \tilde{\xi}_1 \rangle| < 1$ for any two
linearly independent unit QNM eigenmodes in a `QNMSubspace 2 W`. -/
theorem norm_inner_tildeMode_lt_one {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (S : QNMSubspace 2 W) : ‖⟪S.tildeMode 0, S.tildeMode 1⟫_ℂ‖ < 1 := by
  have hle : ‖⟪S.tildeMode 0, S.tildeMode 1⟫_ℂ‖ ≤ 1 := by
    simpa [S.norm_tildeMode 0, S.norm_tildeMode 1] using
      norm_inner_le_norm (S.tildeMode 0) (S.tildeMode 1)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h0ne : S.tildeMode 0 ≠ 0 := by
    intro h0; have := S.norm_tildeMode 0; simp [h0] at this
  have h1ne : S.tildeMode 1 ≠ 0 := by
    intro h1; have := S.norm_tildeMode 1; simp [h1] at this
  have heq' : ‖⟪S.tildeMode 0, S.tildeMode 1⟫_ℂ‖ = ‖S.tildeMode 0‖ * ‖S.tildeMode 1‖ := by
    rw [heq, S.norm_tildeMode 0, S.norm_tildeMode 1, mul_one]
  obtain ⟨r, _, hr⟩ := (norm_inner_eq_norm_iff h0ne h1ne).mp heq'
  have hlin : ∑ n : Fin 2, (![r, -1] n) • S.tildeMode n = 0 := by
    rw [Fin.sum_univ_two]
    simp [← hr]
  have hzero := Fintype.linearIndependent_iff.mp S.linearIndependent ![r, -1] hlin 1
  simp at hzero

/-- **General Two-Mode Kreiss Constant Lower Bound**: for any `S : QNMSubspace 2 W` with
modally decaying eigenfrequencies $\omega_0 = 5 - i$, $\omega_1 = -5 - i$ and non-orthogonal
overlap $|\langle \tilde{\xi}_0, \tilde{\xi}_1 \rangle|^2 \ge 1/2$, evaluating the resolvent on
the Gram–Schmidt complement $v = \tilde{\xi}_1 - \langle \tilde{\xi}_0, \tilde{\xi}_1 \rangle
\tilde{\xi}_0$ at $\lambda = 5i$ proves $\mathcal{K}(\mathcal{H}_W) > 1$. -/
theorem one_lt_kreissConst_of_twoMode_overlap {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (S : QNMSubspace 2 W)
    (heig : S.eigenfreq = ![5 - Complex.I, -5 - Complex.I])
    (hoverlap : (1 / 2 : ℝ) ≤ ‖⟪S.tildeMode 0, S.tildeMode 1⟫_ℂ‖ ^ 2) :
    1 < S.truncatedKreissConst := by
  let ρ : ℂ := ⟪S.tildeMode 0, S.tildeMode 1⟫_ℂ
  let v : W := S.tildeMode 1 - ρ • S.tildeMode 0
  have h01 : ⟪S.tildeMode 0, S.tildeMode 0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, S.norm_tildeMode 0]; norm_num
  have h11 : ‖S.tildeMode 1‖ ^ 2 = 1 := by rw [S.norm_tildeMode 1, one_pow]
  have hv_orth0 : ⟪S.tildeMode 0, v⟫_ℂ = 0 := by
    dsimp only [v, ρ]
    rw [inner_sub_right, inner_smul_right, h01, mul_one, sub_self]
  have hv_orth : ⟪v, ρ • S.tildeMode 0⟫_ℂ = 0 := by
    rw [inner_smul_right, ← inner_conj_symm v (S.tildeMode 0), hv_orth0, map_zero, mul_zero]
  have h1_decomp : S.tildeMode 1 = v + ρ • S.tildeMode 0 := by dsimp only [v]; abel
  have hv_norm : ‖v‖ ^ 2 = 1 - ‖ρ‖ ^ 2 := by
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v (ρ • S.tildeMode 0) hv_orth
    rw [← h1_decomp, ← sq, ← sq, ← sq, h11, norm_smul, S.norm_tildeMode 0, mul_one] at hpy
    linarith
  have hρ_lt : ‖ρ‖ ^ 2 < 1 := by
    have hlt := norm_inner_tildeMode_lt_one S
    nlinarith [norm_nonneg ρ]
  have hv_pos : 0 < ‖v‖ := by
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg v) (by simpa using hv_sq_pos)
  let lam : ℂ := 5 * Complex.I
  let α₀ : ℂ := (lam - S.eigenfreq 0)⁻¹
  let α₁ : ℂ := (lam - S.eigenfreq 1)⁻¹
  have hα₀ : α₀ = (-5 + 6 * Complex.I)⁻¹ := by
    dsimp only [α₀, lam]; rw [heig]; simp; ring_nf
  have hα₁ : α₁ = (5 + 6 * Complex.I)⁻¹ := by
    dsimp only [α₁, lam]; rw [heig]; simp; ring_nf
  have h5p : (5 + 6 * Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have h5m : (-5 + 6 * Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have hα_sub : α₁ - α₀ = (10 / 61 : ℂ) := by
    rw [hα₁, hα₀, inv_sub_inv h5p h5m, div_eq_iff (mul_ne_zero h5p h5m)]
    apply Complex.ext <;> simp <;> norm_num
  have hα₁_norm : ‖α₁‖ ^ 2 = 1 / 61 := by
    rw [hα₁, norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]
    simp; norm_num
  have hα_sub_norm : ‖α₁ - α₀‖ ^ 2 = 100 / 3721 := by
    rw [hα_sub]; norm_num
  have hres : S.truncatedResolventOp lam v =
      α₁ • v + (ρ * (α₁ - α₀)) • S.tildeMode 0 := by
    calc S.truncatedResolventOp lam v
        = S.truncatedResolventOp lam (S.tildeMode 1 - ρ • S.tildeMode 0) := rfl
      _ = α₁ • S.tildeMode 1 - (ρ * α₀) • S.tildeMode 0 := by
          rw [map_sub, map_smul, S.truncatedResolventOp_tildeMode,
            S.truncatedResolventOp_tildeMode, smul_smul]
      _ = α₁ • (v + ρ • S.tildeMode 0) - (ρ * α₀) • S.tildeMode 0 := by
          rw [← h1_decomp]
      _ = α₁ • v + (ρ * (α₁ - α₀)) • S.tildeMode 0 := by
          rw [smul_add, smul_smul, add_sub_assoc, ← sub_smul]
          congr 2; ring
  have hres_orth : ⟪α₁ • v, (ρ * (α₁ - α₀)) • S.tildeMode 0⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, ← inner_conj_symm v (S.tildeMode 0), hv_orth0,
      map_zero, mul_zero, mul_zero]
  have hres_norm : ‖S.truncatedResolventOp lam v‖ ^ 2 =
      (1 / 61 : ℝ) * (1 - ‖ρ‖ ^ 2) + (100 / 3721 : ℝ) * ‖ρ‖ ^ 2 := by
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (α₁ • v) ((ρ * (α₁ - α₀)) • S.tildeMode 0) hres_orth
    rw [← hres, ← sq, ← sq, ← sq, norm_smul, norm_smul, S.norm_tildeMode 0, mul_one,
      norm_mul, mul_pow, mul_pow, hα₁_norm, hα_sub_norm, hv_norm] at hpy
    linarith [hpy]
  have hineq : ‖v‖ ^ 2 < 25 * ‖S.truncatedResolventOp lam v‖ ^ 2 := by
    rw [hv_norm, hres_norm]
    linarith [hoverlap]
  have hlt_norm : ‖v‖ < 5 * ‖S.truncatedResolventOp lam v‖ := by
    have hsq : ‖v‖ ^ 2 < (5 * ‖S.truncatedResolventOp lam v‖) ^ 2 := by nlinarith [hineq]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hstable : ∀ n : Fin 2, (S.eigenfreq n).im < 0 := by
    intro n; rw [heig]; fin_cases n <;> norm_num
  have hlam_ne : ∀ n : Fin 2, lam ≠ S.eigenfreq n := by
    intro n h
    have him := hstable n
    rw [← h] at him
    simp [lam] at him
    norm_num at him
  have _ : FiniteDimensional ℂ W := Module.Finite.of_basis S.qnmBasis
  have hop_le := (S.truncatedResolventOp lam).toContinuousLinearMap.le_opNorm v
  have h5op : 1 < 5 * ‖(S.truncatedResolventOp lam).toContinuousLinearMap‖ := by
    have hmul : 5 * ‖(S.truncatedResolventOp lam).toContinuousLinearMap v‖ ≤
        (5 * ‖(S.truncatedResolventOp lam).toContinuousLinearMap‖) * ‖v‖ := by
      have h := mul_le_mul_of_nonneg_left hop_le (by norm_num : (0 : ℝ) ≤ 5)
      linarith
    have h1 : 1 * ‖v‖ < (5 * ‖(S.truncatedResolventOp lam).toContinuousLinearMap‖) * ‖v‖ := by
      simpa using lt_of_lt_of_le hlt_norm hmul
    exact lt_of_mul_lt_mul_right h1 (norm_nonneg v)
  rw [S.resolvent_opNorm_eq hlam_ne] at h5op
  have hK := S.im_mul_l2_opNorm_inv_le_truncatedKreissConst hstable (ω := lam) (by simp [lam])
  simp only [lam, Complex.mul_im, Complex.re_ofNat, Complex.I_im, Complex.im_ofNat,
    Complex.I_re, mul_zero, add_zero, mul_one] at hK
  exact h5op.trans_le hK

/-! ### Concrete RN-AdS$_4$ `[0, 1]` Subspace Witness -/

/-- Benchmark RN-$\mathrm{AdS}_4$ black brane parameters $\mu = \sqrt{7/2}$, $q = 1$,
$\vec{k}^2 = 0$, $z_c = 2$. -/
def rnAdS4Benchmark : SubextremalRNAdS4 where
  μ := Real.sqrt (7 / 2)
  q := 1
  kSq := 0
  zc := 2
  hμ8 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  hkSq := le_rfl
  hroot := isCauchyHorizonRoot_two

@[simp] theorem rnAdS4Benchmark_μ : rnAdS4Benchmark.μ = Real.sqrt (7 / 2) := by rfl
@[simp] theorem rnAdS4Benchmark_q : rnAdS4Benchmark.q = 1 := by rfl
@[simp] theorem rnAdS4Benchmark_kSq : rnAdS4Benchmark.kSq = 0 := by rfl
@[simp] theorem rnAdS4Benchmark_zc : rnAdS4Benchmark.zc = 2 := by rfl

/-- Purely kinetic mode profile $(0, 0, 1)$ in `EnergyModeSpace rnAdS4Benchmark`. -/
def rnAdS4KineticMode : EnergyModeSpace rnAdS4Benchmark where
  χ _ := 0
  χ_z _ := 0
  χ_t _ := 1
  continuous_χ := continuous_const
  continuous_χ_z := continuous_const
  continuous_χ_t := continuous_const

/-- Purely static $C^1([0, 1])$ mode profile $(1 + z^2, 2z, 0)$ in
`EnergyModeSpace rnAdS4Benchmark`. -/
def rnAdS4StaticMode : EnergyModeSpace rnAdS4Benchmark where
  χ z := ((1 + z.1 ^ 2 : ℝ) : ℂ)
  χ_z z := ((2 * z.1 : ℝ) : ℂ)
  χ_t _ := 0
  continuous_χ := by fun_prop
  continuous_χ_z := by fun_prop
  continuous_χ_t := continuous_const

/-- First RN-$\mathrm{AdS}_4$ $C^1([0, 1])$ mode profile $(1 + z^2, 2z, 1)$ in
`EnergyModeSpace rnAdS4Benchmark`. -/
def rnAdS4Mode0 : EnergyModeSpace rnAdS4Benchmark where
  χ z := ((1 + z.1 ^ 2 : ℝ) : ℂ)
  χ_z z := ((2 * z.1 : ℝ) : ℂ)
  χ_t _ := 1
  continuous_χ := by fun_prop
  continuous_χ_z := by fun_prop
  continuous_χ_t := continuous_const

/-- Second RN-$\mathrm{AdS}_4$ $C^1([0, 1])$ mode profile $(1 + z^2, 2z, 2)$ in
`EnergyModeSpace rnAdS4Benchmark`. -/
def rnAdS4Mode1 : EnergyModeSpace rnAdS4Benchmark where
  χ z := ((1 + z.1 ^ 2 : ℝ) : ℂ)
  χ_z z := ((2 * z.1 : ℝ) : ℂ)
  χ_t _ := 2
  continuous_χ := by fun_prop
  continuous_χ_z := by fun_prop
  continuous_χ_t := continuous_const

@[simp] theorem rnAdS4KineticMode_χ (z : Set.Icc (0 : ℝ) 1) : rnAdS4KineticMode.χ z = 0 := by
  rfl
@[simp] theorem rnAdS4KineticMode_χ_z (z : Set.Icc (0 : ℝ) 1) : rnAdS4KineticMode.χ_z z = 0 := by
  rfl
@[simp] theorem rnAdS4KineticMode_χ_t (z : Set.Icc (0 : ℝ) 1) : rnAdS4KineticMode.χ_t z = 1 := by
  rfl

@[simp] theorem rnAdS4StaticMode_χ (z : Set.Icc (0 : ℝ) 1) :
    rnAdS4StaticMode.χ z = ((1 + z.1 ^ 2 : ℝ) : ℂ) := by rfl
@[simp] theorem rnAdS4StaticMode_χ_z (z : Set.Icc (0 : ℝ) 1) :
    rnAdS4StaticMode.χ_z z = ((2 * z.1 : ℝ) : ℂ) := by rfl
@[simp] theorem rnAdS4StaticMode_χ_t (z : Set.Icc (0 : ℝ) 1) : rnAdS4StaticMode.χ_t z = 0 := by
  rfl

@[simp] theorem rnAdS4Mode0_χ (z : Set.Icc (0 : ℝ) 1) :
    rnAdS4Mode0.χ z = ((1 + z.1 ^ 2 : ℝ) : ℂ) := by rfl
@[simp] theorem rnAdS4Mode0_χ_z (z : Set.Icc (0 : ℝ) 1) :
    rnAdS4Mode0.χ_z z = ((2 * z.1 : ℝ) : ℂ) := by rfl
@[simp] theorem rnAdS4Mode0_χ_t (z : Set.Icc (0 : ℝ) 1) : rnAdS4Mode0.χ_t z = 1 := by rfl

@[simp] theorem rnAdS4Mode1_χ (z : Set.Icc (0 : ℝ) 1) :
    rnAdS4Mode1.χ z = ((1 + z.1 ^ 2 : ℝ) : ℂ) := by rfl
@[simp] theorem rnAdS4Mode1_χ_z (z : Set.Icc (0 : ℝ) 1) :
    rnAdS4Mode1.χ_z z = ((2 * z.1 : ℝ) : ℂ) := by rfl
@[simp] theorem rnAdS4Mode1_χ_t (z : Set.Icc (0 : ℝ) 1) : rnAdS4Mode1.χ_t z = 2 := by rfl

/-- Exact spatial $C^1([0, 1])$ derivative compatibility of `rnAdS4Mode0` and `rnAdS4Mode1`:
$z \mapsto 1 + z^2$ differentiates to $z \mapsto 2 z$ everywhere on $\mathbb{R}$. -/
theorem rnAdS4Modes_hasDerivAt (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ((1 + x ^ 2 : ℝ) : ℂ)) ((2 * z : ℝ) : ℂ) z := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_pow 2 z).const_add 1).congr_deriv (by ring)
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z hd

/-- Linear independence of `rnAdS4Mode0` and `rnAdS4Mode1` in `EnergyModeSpace rnAdS4Benchmark`. -/
theorem linearIndependent_rnAdS4Modes :
    LinearIndependent ℂ ![rnAdS4Mode0, rnAdS4Mode1] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc n
  let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hχ : c 0 + c 1 = 0 := by
    have h0 := congrArg (fun ξ : EnergyModeSpace rnAdS4Benchmark ↦ ξ.χ z0) hc
    simpa [z0, Fin.sum_univ_two] using h0
  have hχt : c 0 + c 1 * 2 = 0 := by
    have ht := congrArg (fun ξ : EnergyModeSpace rnAdS4Benchmark ↦ ξ.χ_t z0) hc
    simpa [z0, Fin.sum_univ_two] using ht
  have hc1 : c 1 = 0 := by linear_combination hχt - hχ
  have hc0 : c 0 = 0 := by linear_combination hχ - hc1
  fin_cases n
  · exact hc0
  · exact hc1

/-- Concrete two-mode `QNMSubspace 2` built from the $C^1([0, 1])$ profiles `rnAdS4Mode0` and
`rnAdS4Mode1` in `EnergyModeSpace rnAdS4Benchmark` with decaying frequencies
$\omega_0 = 5 - i$ and $\omega_1 = -5 - i$. Note that `rnAdS4Mode0` and `rnAdS4Mode1` are
explicit $C^1([0, 1])$ scalar profiles in the genuine energy space rather than closed-form QNM
eigenfunctions of `\label{hamchi}` (which have no elementary closed forms); exact $C^2([0, 1])$
QNM subspaces are bridged by `evolvedSuperposition_solves_hamiltonian`. -/
def rnAdS4Subspace : QNMSubspace 2 (qnmSpan ![rnAdS4Mode0, rnAdS4Mode1]) :=
  mkQNMSubspace rnAdS4Benchmark ![rnAdS4Mode0, rnAdS4Mode1] linearIndependent_rnAdS4Modes
    ![5 - Complex.I, -5 - Complex.I]

theorem rnAdS4Subspace_def :
    rnAdS4Subspace =
      mkQNMSubspace rnAdS4Benchmark ![rnAdS4Mode0, rnAdS4Mode1] linearIndependent_rnAdS4Modes
        ![5 - Complex.I, -5 - Complex.I] := by
  rfl

private lemma rnAdS4Mode0_eq : rnAdS4Mode0 = rnAdS4StaticMode + rnAdS4KineticMode := by
  ext z <;> simp

private lemma rnAdS4Mode1_eq : rnAdS4Mode1 = rnAdS4StaticMode + (2 : ℂ) • rnAdS4KineticMode := by
  ext z <;> simp

private lemma inner_rnAdS4Kinetic_static_re :
    (⟪rnAdS4KineticMode, rnAdS4StaticMode⟫_ℂ).re = 0 := by
  rw [inner_energyModeSpace_eq,
    energyInner_eq_integral_regular rnAdS4Benchmark.hμ12 rnAdS4Benchmark.hroot]
  have hk := rnAdS4KineticMode.toHyperboloidalMode_continuousOn
  have hs := rnAdS4StaticMode.toHyperboloidalMode_continuousOn
  have hcont : ContinuousOn
      (energyInnerRegularIntegrand rnAdS4Benchmark.μ rnAdS4Benchmark.q
        rnAdS4Benchmark.kSq rnAdS4Benchmark.zc
        rnAdS4KineticMode.toHyperboloidalMode rnAdS4StaticMode.toHyperboloidalMode)
      (Set.Icc 0 1) :=
    continuousOn_energyInnerRegularIntegrand rnAdS4Benchmark.q rnAdS4Benchmark.kSq
      rnAdS4Benchmark.hμ12 rnAdS4Benchmark.hzc_pos hk.1 hk.2.1 hk.2.2 hs.1 hs.2.1 hs.2.2
  have hint : IntervalIntegrable
      (energyInnerRegularIntegrand rnAdS4Benchmark.μ rnAdS4Benchmark.q
        rnAdS4Benchmark.kSq rnAdS4Benchmark.zc
        rnAdS4KineticMode.toHyperboloidalMode rnAdS4StaticMode.toHyperboloidalMode) volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcont).intervalIntegrable
  have hre : (∫ z in (0 : ℝ)..1,
      energyInnerRegularIntegrand rnAdS4Benchmark.μ rnAdS4Benchmark.q
        rnAdS4Benchmark.kSq rnAdS4Benchmark.zc
        rnAdS4KineticMode.toHyperboloidalMode rnAdS4StaticMode.toHyperboloidalMode z).re =
      ∫ z in (0 : ℝ)..1,
        (energyInnerRegularIntegrand rnAdS4Benchmark.μ rnAdS4Benchmark.q
          rnAdS4Benchmark.kSq rnAdS4Benchmark.zc
          rnAdS4KineticMode.toHyperboloidalMode rnAdS4StaticMode.toHyperboloidalMode z).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  rw [hre]
  have hzero : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
      (energyInnerRegularIntegrand rnAdS4Benchmark.μ rnAdS4Benchmark.q
        rnAdS4Benchmark.kSq rnAdS4Benchmark.zc
        rnAdS4KineticMode.toHyperboloidalMode rnAdS4StaticMode.toHyperboloidalMode z).re = 0 := by
    intro z hz
    rw [Set.uIcc_of_le zero_le_one] at hz
    rw [energyInnerRegularIntegrand_def]
    simp only [EnergyModeSpace.toHyperboloidalMode_χ_of_mem _ hz,
      EnergyModeSpace.toHyperboloidalMode_χ_z_of_mem _ hz,
      EnergyModeSpace.toHyperboloidalMode_χ_t_of_mem _ hz,
      rnAdS4KineticMode_χ, rnAdS4KineticMode_χ_z, rnAdS4KineticMode_χ_t,
      rnAdS4StaticMode_χ, rnAdS4StaticMode_χ_z, rnAdS4StaticMode_χ_t,
      map_zero, map_one, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      Complex.neg_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

private lemma rnAdS4KineticMode_norm_sq_pos : 0 < ‖rnAdS4KineticMode‖ ^ 2 := by
  rw [norm_sq_energyModeSpace_eq_scalarEnergy]
  have hc := rnAdS4KineticMode.toHyperboloidalMode_continuousOn
  refine scalarEnergy_pos_of_ne_zero rnAdS4Benchmark.hμ8 rnAdS4Benchmark.hkSq rnAdS4Benchmark.hroot
    hc.1 hc.2.1 hc.2.2 (z₀ := 1) ⟨zero_lt_one, le_rfl⟩ (Or.inr ?_)
  simp

private lemma rnAdS4StaticMode_norm_sq_pos : 0 < ‖rnAdS4StaticMode‖ ^ 2 := by
  rw [norm_sq_energyModeSpace_eq_scalarEnergy]
  have hc := rnAdS4StaticMode.toHyperboloidalMode_continuousOn
  refine scalarEnergy_pos_of_ne_zero rnAdS4Benchmark.hμ8 rnAdS4Benchmark.hkSq rnAdS4Benchmark.hroot
    hc.1 hc.2.1 hc.2.2 (z₀ := 1) ⟨zero_lt_one, le_rfl⟩ (Or.inl ?_)
  rw [EnergyModeSpace.toHyperboloidalMode_χ_of_mem _ ⟨zero_le_one, le_rfl⟩, rnAdS4StaticMode_χ]
  norm_num

private lemma rnAdS4Subspace_eight_ninths_le_overlap_sq :
    (8 / 9 : ℝ) ≤ ‖⟪rnAdS4Subspace.tildeMode 0, rnAdS4Subspace.tildeMode 1⟫_ℂ‖ ^ 2 := by
  let A : ℝ := ‖rnAdS4KineticMode‖ ^ 2
  let B : ℝ := ‖rnAdS4StaticMode‖ ^ 2
  have hA : 0 < A := rnAdS4KineticMode_norm_sq_pos
  have hB : 0 < B := rnAdS4StaticMode_norm_sq_pos
  have hA_re : (⟪rnAdS4KineticMode, rnAdS4KineticMode⟫_ℂ).re = A := by
    dsimp only [A]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
  have hB_re : (⟪rnAdS4StaticMode, rnAdS4StaticMode⟫_ℂ).re = B := by
    dsimp only [B]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
  have hKS : (⟪rnAdS4StaticMode, rnAdS4KineticMode⟫_ℂ).re = 0 := by
    rw [← inner_conj_symm rnAdS4StaticMode rnAdS4KineticMode, Complex.conj_re]
    exact inner_rnAdS4Kinetic_static_re
  have h2_re : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := fun z ↦ by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul]
  have hs2_re : ∀ z : ℂ, (starRingEnd ℂ (2 : ℂ) * z).re = 2 * z.re := fun z ↦ by
    rw [show starRingEnd ℂ (2 : ℂ) = ((2 : ℝ) : ℂ) by simp only [map_ofNat]; rfl,
      Complex.re_ofReal_mul]
  have hnorm0 : ‖rnAdS4Mode0‖ ^ 2 = A + B := by
    rw [rnAdS4Mode0_eq, norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex,
      inner_add_left, inner_add_right, inner_add_right,
      Complex.add_re, Complex.add_re, Complex.add_re,
      hB_re, hKS, inner_rnAdS4Kinetic_static_re, hA_re]
    ring
  have hnorm1 : ‖rnAdS4Mode1‖ ^ 2 = 4 * A + B := by
    rw [rnAdS4Mode1_eq, norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex,
      inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left,
      Complex.add_re, Complex.add_re, Complex.add_re]
    simp only [h2_re, hs2_re, hA_re, hB_re, hKS, inner_rnAdS4Kinetic_static_re]
    ring
  have hre_inner : (⟪rnAdS4Mode0, rnAdS4Mode1⟫_ℂ).re = 2 * A + B := by
    rw [rnAdS4Mode0_eq, rnAdS4Mode1_eq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, Complex.add_re, Complex.add_re, Complex.add_re]
    simp only [h2_re, hA_re, hB_re, hKS, inner_rnAdS4Kinetic_static_re]
    ring
  have hinner_sq_lb : (2 * A + B) ^ 2 ≤ ‖⟪rnAdS4Mode0, rnAdS4Mode1⟫_ℂ‖ ^ 2 := by
    rw [← hre_inner, Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (⟪rnAdS4Mode0, rnAdS4Mode1⟫_ℂ).im]
  have hnorm_tilde_inner :
      ‖⟪rnAdS4Subspace.tildeMode 0, rnAdS4Subspace.tildeMode 1⟫_ℂ‖ ^ 2 =
        ‖⟪rnAdS4Mode0, rnAdS4Mode1⟫_ℂ‖ ^ 2 / (‖rnAdS4Mode0‖ ^ 2 * ‖rnAdS4Mode1‖ ^ 2) := by
    rw [rnAdS4Subspace_def, mkQNMSubspace_tildeMode, mkQNMSubspace_tildeMode,
      Submodule.coe_inner, SetLike.val_smul, SetLike.val_smul, inner_smul_left, inner_smul_right]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_inv₀, Complex.conj_ofReal]
    rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _)]
    field_simp
  rw [hnorm_tilde_inner, hnorm0, hnorm1, le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  have hpoly : (8 / 9 : ℝ) * ((A + B) * (4 * A + B)) ≤ (2 * A + B) ^ 2 := by
    nlinarith [sq_nonneg (2 * A - B)]
  exact hpoly.trans hinner_sq_lb

/-- Figure 4 non-orthogonality witness in `EnergyModeSpace rnAdS4Benchmark`:
$0 < |\langle \tilde{\xi}_0, \tilde{\xi}_1 \rangle| < 1$. -/
theorem rnAdS4Subspace_overlap_bounds :
    0 < ‖⟪rnAdS4Subspace.tildeMode 0, rnAdS4Subspace.tildeMode 1⟫_ℂ‖ ∧
      ‖⟪rnAdS4Subspace.tildeMode 0, rnAdS4Subspace.tildeMode 1⟫_ℂ‖ < 1 := by
  have hsq : (0 : ℝ) < ‖⟪rnAdS4Subspace.tildeMode 0, rnAdS4Subspace.tildeMode 1⟫_ℂ‖ ^ 2 :=
    lt_of_lt_of_le (by norm_num) rnAdS4Subspace_eight_ninths_le_overlap_sq
  have hpos : 0 < ‖⟪rnAdS4Subspace.tildeMode 0, rnAdS4Subspace.tildeMode 1⟫_ℂ‖ := by
    nlinarith [norm_nonneg ⟪rnAdS4Subspace.tildeMode 0, rnAdS4Subspace.tildeMode 1⟫_ℂ]
  exact ⟨hpos, norm_inner_tildeMode_lt_one rnAdS4Subspace⟩

/-- Positive semidefinite Gram matrix and lower-triangular Cholesky factorization for
`rnAdS4Subspace` relating the continuum `energyInner` pairing on `[0, 1]` to the Euclidean Cholesky
inner product. -/
theorem rnAdS4Subspace_cholesky_gram (c₁ c₂ : Fin 2 → ℂ) :
    let F := rnAdS4Subspace.posSemidef_qnmGramMatrix.choleskyLower
    rnAdS4Subspace.qnmGramMatrix.PosSemidef ∧
      F.IsLowerTriangular ∧ (∀ i, 0 ≤ F i i) ∧
      energyInner rnAdS4Benchmark.μ rnAdS4Benchmark.q rnAdS4Benchmark.kSq
          (hyperboloidalHeightDeriv rnAdS4Benchmark.μ rnAdS4Benchmark.zc)
          (∑ n : Fin 2, c₁ n • (rnAdS4Subspace.tildeMode n).1.toHyperboloidalMode)
          (∑ n : Fin 2, c₂ n • (rnAdS4Subspace.tildeMode n).1.toHyperboloidalMode) =
        ⟪F.toEuclideanLin (WithLp.toLp 2 c₁), F.toEuclideanLin (WithLp.toLp 2 c₂)⟫_ℂ := by
  obtain ⟨hlow, hdiag, hchol⟩ := inner_sum_tildeMode_eq_choleskyLower rnAdS4Subspace c₁ c₂
  refine ⟨rnAdS4Subspace.posSemidef_qnmGramMatrix, hlow, hdiag, ?_⟩
  rw [← hchol, Submodule.coe_inner, Submodule.coe_sum, Submodule.coe_sum]
  simp only [SetLike.val_smul]
  rw [inner_energyModeSpace_eq, EnergyModeSpace.toHyperboloidalMode_sum,
    EnergyModeSpace.toHyperboloidalMode_sum]
  simp only [EnergyModeSpace.toHyperboloidalMode_smul]

/-- Strictly super-unitary Kreiss constant $\mathcal{K}(\mathcal{H}_W) > 1$ for the modally
decaying RN-$\mathrm{AdS}_4$ subspace `rnAdS4Subspace`.
-/
theorem rnAdS4Subspace_one_lt_kreissConst : 1 < rnAdS4Subspace.truncatedKreissConst := by
  refine one_lt_kreissConst_of_twoMode_overlap rnAdS4Subspace ?_ ?_
  · ext n; rw [rnAdS4Subspace_def, mkQNMSubspace_eigenfreq]
  · exact le_trans (by norm_num) rnAdS4Subspace_eight_ninths_le_overlap_sq

/-- **Transient Scalar Energy Growth in the RN-AdS$_4$ Energy Subspace**:
although all eigenfrequencies in `rnAdS4Subspace` decay strictly ($\mathrm{Im}\,\omega_n < 0$),
there exist a finite time $\tau \ge 0$ and unit-energy initial data $x_0 \in W$ whose evolved
unshifted scalar energy $E_\psi[\mathcal{U}_W(\tau) x_0]$ strictly exceeds $1$. -/
theorem rnAdS4Subspace_transient_growth :
    (∀ n : Fin 2, (rnAdS4Subspace.eigenfreq n).im < 0) ∧
      ∃ (τ : ℝ) (x₀ : qnmSpan ![rnAdS4Mode0, rnAdS4Mode1]),
        0 ≤ τ ∧
          scalarEnergy rnAdS4Benchmark.μ rnAdS4Benchmark.q rnAdS4Benchmark.kSq
            (hyperboloidalHeightDeriv rnAdS4Benchmark.μ rnAdS4Benchmark.zc)
            x₀.1.toHyperboloidalMode = 1 ∧
          1 < scalarEnergy rnAdS4Benchmark.μ rnAdS4Benchmark.q rnAdS4Benchmark.kSq
            (hyperboloidalHeightDeriv rnAdS4Benchmark.μ rnAdS4Benchmark.zc)
            (rnAdS4Subspace.truncatedPropagator τ x₀).1.toHyperboloidalMode := by
  have hstable : ∀ n : Fin 2, (rnAdS4Subspace.eigenfreq n).im < 0 := by
    intro n; rw [rnAdS4Subspace_def, mkQNMSubspace_eigenfreq]; fin_cases n <;> simp
  obtain ⟨τ, hτ, hG⟩ := rnAdS4Subspace.exists_transient_growth_of_one_lt_kreissConst
    hstable rnAdS4Subspace_one_lt_kreissConst
  obtain ⟨x₀, hx1, hxG⟩ := rnAdS4Subspace.exists_optimalPerturbation τ
  refine ⟨hstable, τ, x₀, hτ, ?_, ?_⟩
  · rw [← norm_sq_energyModeSpace_eq_scalarEnergy, show ‖x₀.1‖ = ‖x₀‖ from rfl, hx1, one_pow]
  · rw [← norm_sq_energyModeSpace_eq_scalarEnergy,
      show ‖(rnAdS4Subspace.truncatedPropagator τ x₀).1‖ =
        ‖rnAdS4Subspace.truncatedPropagator τ x₀‖ from rfl, hxG]
    exact hG

end Papers.arxiv_2503_05871
