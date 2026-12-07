module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Marangon, Antonio Ponno, Lorenzo
   Zanelli, "From Klein-Gordon-Wave to Schrödinger-Wave: a Normal Form Approach",
   arXiv:2504.20576 (v2), https://arxiv.org/abs/2504.20576, DOI:
   https://doi.org/10.1088/1751-8121/ae31c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20576.SchwartzFieldAlgebra
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Schwartz Variational Calculus on Birkhoff Field Phase Space

This module develops the four-component Schwartz variational gradient calculus `(δF/δψ, δF/δψ*,
δF/δϕ, δF/δp_ϕ)` on `BirkhoffPhaseSpace E` under standard Lean axioms for the Hamiltonian
perturbation theory of the Klein--Gordon--Wave system (`arXiv:2504.20576v2`, Marangon, Ponno, and
Zanelli):

- nondegeneracy of the variational pairing `varGradPair` on Schwartz space,
- finite-dimensional affine-subspace Fréchet differentiability `HasVarGradAt` and `HasVarGrad`,
- uniqueness and totalized variational gradient `varGradAt` with full algebraic linearity rules.

## Main declarations

- `Papers.«arxiv-2504.20576».VarGrad`, `Papers.«arxiv-2504.20576».varGradPair`,
  `Papers.«arxiv-2504.20576».eq_zero_of_forall_varGradPair_eq_zero`
- `Papers.«arxiv-2504.20576».HasVarGradAt`, `Papers.«arxiv-2504.20576».HasVarGrad`,
  `Papers.«arxiv-2504.20576».varGradAt`
- `Papers.«arxiv-2504.20576».varDerivPsi`, `Papers.«arxiv-2504.20576».varDerivPsiConj`,
  `Papers.«arxiv-2504.20576».varDerivPhi`, `Papers.«arxiv-2504.20576».varDerivPPhi`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.20576v2`):
- Section 2 (`\label{sec:model}`, lines 314--316) and Subsections 3.1--3.2
  (`\label{sec:firstHamEq}`, `\label{sec:secondHamEq}`): functional derivatives
  `\delta F / \delta \psi`, `\delta F / \delta \psi^*`, `\delta F / \delta \phi`, and
  `\delta F / \delta p_\phi`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_20576

open MeasureTheory Filter
open scoped SchwartzMap Topology

/-- Four-component Schwartz variational gradient `(δF/δψ, δF/δψ*, δF/δϕ, δF/δp_ϕ)` on
`BirkhoffPhaseSpace E`. -/
@[ext]
structure VarGrad (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Variational derivative `δF / δψ`. -/
  dPsi : 𝓢(E, ℂ)
  /-- Variational derivative `δF / δψ*`. -/
  dPsiConj : 𝓢(E, ℂ)
  /-- Variational derivative `δF / δϕ`. -/
  dPhi : 𝓢(E, ℂ)
  /-- Variational derivative `δF / δp_ϕ`. -/
  dPPhi : 𝓢(E, ℂ)

namespace VarGrad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Zero variational gradient on `E`. -/
instance instZero : Zero (VarGrad E) := ⟨⟨0, 0, 0, 0⟩⟩
/-- Pointwise addition of variational gradients on `E`. -/
instance instAdd : Add (VarGrad E) := ⟨fun g h ↦ ⟨g.1 + h.1, g.2 + h.2, g.3 + h.3, g.4 + h.4⟩⟩
/-- Pointwise negation of variational gradients on `E`. -/
instance instNeg : Neg (VarGrad E) := ⟨fun g ↦ ⟨-g.1, -g.2, -g.3, -g.4⟩⟩
/-- Pointwise subtraction of variational gradients on `E`. -/
instance instSub : Sub (VarGrad E) := ⟨fun g h ↦ ⟨g.1 - h.1, g.2 - h.2, g.3 - h.3, g.4 - h.4⟩⟩
/-- Complex scalar multiplication on `VarGrad E`. -/
instance instSMulComplex : SMul ℂ (VarGrad E) := ⟨fun c g ↦ ⟨c • g.1, c • g.2, c • g.3, c • g.4⟩⟩
/-- Real scalar multiplication on `VarGrad E`. -/
instance instSMulReal : SMul ℝ (VarGrad E) := ⟨fun r g ↦ ⟨r • g.1, r • g.2, r • g.3, r • g.4⟩⟩

@[simp] theorem zero_dPsi : (0 : VarGrad E).dPsi = 0 := by rfl
@[simp] theorem zero_dPsiConj : (0 : VarGrad E).dPsiConj = 0 := by rfl
@[simp] theorem zero_dPhi : (0 : VarGrad E).dPhi = 0 := by rfl
@[simp] theorem zero_dPPhi : (0 : VarGrad E).dPPhi = 0 := by rfl
@[simp] theorem add_dPsi (g h : VarGrad E) : (g + h).dPsi = g.dPsi + h.dPsi := by rfl
@[simp] theorem add_dPsiConj (g h : VarGrad E) :
    (g + h).dPsiConj = g.dPsiConj + h.dPsiConj := by rfl
@[simp] theorem add_dPhi (g h : VarGrad E) : (g + h).dPhi = g.dPhi + h.dPhi := by rfl
@[simp] theorem add_dPPhi (g h : VarGrad E) : (g + h).dPPhi = g.dPPhi + h.dPPhi := by rfl
@[simp] theorem neg_dPsi (g : VarGrad E) : (-g).dPsi = -g.dPsi := by rfl
@[simp] theorem neg_dPsiConj (g : VarGrad E) : (-g).dPsiConj = -g.dPsiConj := by rfl
@[simp] theorem neg_dPhi (g : VarGrad E) : (-g).dPhi = -g.dPhi := by rfl
@[simp] theorem neg_dPPhi (g : VarGrad E) : (-g).dPPhi = -g.dPPhi := by rfl
@[simp] theorem sub_dPsi (g h : VarGrad E) : (g - h).dPsi = g.dPsi - h.dPsi := by rfl
@[simp] theorem sub_dPsiConj (g h : VarGrad E) :
    (g - h).dPsiConj = g.dPsiConj - h.dPsiConj := by rfl
@[simp] theorem sub_dPhi (g h : VarGrad E) : (g - h).dPhi = g.dPhi - h.dPhi := by rfl
@[simp] theorem sub_dPPhi (g h : VarGrad E) : (g - h).dPPhi = g.dPPhi - h.dPPhi := by rfl
@[simp] theorem smul_dPsi (c : ℂ) (g : VarGrad E) : (c • g).dPsi = c • g.dPsi := by rfl
@[simp] theorem smul_dPsiConj (c : ℂ) (g : VarGrad E) :
    (c • g).dPsiConj = c • g.dPsiConj := by rfl
@[simp] theorem smul_dPhi (c : ℂ) (g : VarGrad E) : (c • g).dPhi = c • g.dPhi := by rfl
@[simp] theorem smul_dPPhi (c : ℂ) (g : VarGrad E) : (c • g).dPPhi = c • g.dPPhi := by rfl
@[simp] theorem real_smul_dPsi (r : ℝ) (g : VarGrad E) : (r • g).dPsi = r • g.dPsi := by rfl
@[simp] theorem real_smul_dPsiConj (r : ℝ) (g : VarGrad E) :
    (r • g).dPsiConj = r • g.dPsiConj := by rfl
@[simp] theorem real_smul_dPhi (r : ℝ) (g : VarGrad E) : (r • g).dPhi = r • g.dPhi := by rfl
@[simp] theorem real_smul_dPPhi (r : ℝ) (g : VarGrad E) : (r • g).dPPhi = r • g.dPPhi := by rfl

/-- Additive commutative group structure on `VarGrad E`. -/
instance instAddCommGroup : AddCommGroup (VarGrad E) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  add_comm a b := by ext <;> exact add_comm _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul n a := ⟨n • a.1, n • a.2, n • a.3, n • a.4⟩
  nsmul_zero a := by ext <;> exact zero_smul ℕ _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ n
  zsmul n a := ⟨n • a.1, n • a.2, n • a.3, n • a.4⟩
  zsmul_zero' a := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _

/-- Complex module structure on `VarGrad E`. -/
instance instModuleComplex : Module ℂ (VarGrad E) where
  one_smul a := by ext <;> exact one_smul ℂ _
  mul_smul c d a := by ext <;> exact mul_smul c d _
  smul_zero c := by ext <;> exact smul_zero c
  smul_add c a b := by ext <;> exact smul_add c _ _
  add_smul c d a := by ext <;> exact add_smul c d _
  zero_smul a := by ext <;> exact zero_smul ℂ _

/-- Real module structure on `VarGrad E`. -/
instance instModuleReal : Module ℝ (VarGrad E) where
  one_smul a := by ext <;> exact one_smul ℝ _
  mul_smul c d a := by ext <;> exact mul_smul c d _
  smul_zero c := by ext <;> exact smul_zero c
  smul_add c a b := by ext <;> exact smul_add c _ _
  add_smul c d a := by ext <;> exact add_smul c d _
  zero_smul a := by ext <;> exact zero_smul ℝ _

/-- Scalar tower compatibility `ℝ → ℂ → VarGrad E`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ (VarGrad E) where
  smul_assoc r c g := by ext <;> exact smul_assoc r c _

@[simp] theorem sum_dPsi {ι : Type*} (s : Finset ι) (f : ι → VarGrad E) :
    (∑ i ∈ s, f i).dPsi = ∑ i ∈ s, (f i).dPsi :=
  map_sum (AddMonoidHom.mk' VarGrad.dPsi fun _ _ ↦ rfl) f s
@[simp] theorem sum_dPsiConj {ι : Type*} (s : Finset ι) (f : ι → VarGrad E) :
    (∑ i ∈ s, f i).dPsiConj = ∑ i ∈ s, (f i).dPsiConj :=
  map_sum (AddMonoidHom.mk' VarGrad.dPsiConj fun _ _ ↦ rfl) f s
@[simp] theorem sum_dPhi {ι : Type*} (s : Finset ι) (f : ι → VarGrad E) :
    (∑ i ∈ s, f i).dPhi = ∑ i ∈ s, (f i).dPhi :=
  map_sum (AddMonoidHom.mk' VarGrad.dPhi fun _ _ ↦ rfl) f s
@[simp] theorem sum_dPPhi {ι : Type*} (s : Finset ι) (f : ι → VarGrad E) :
    (∑ i ∈ s, f i).dPPhi = ∑ i ∈ s, (f i).dPPhi :=
  map_sum (AddMonoidHom.mk' VarGrad.dPPhi fun _ _ ↦ rfl) f s

end VarGrad

section VariationalCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def varGradPairDensity (g : VarGrad E) (δw : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  schwartzMul g.dPsi δw.1 + schwartzMul g.dPsiConj (conjSchwartz δw.1) +
    schwartzMul g.dPhi (ofRealSchwartz δw.2.1) + schwartzMul g.dPPhi (ofRealSchwartz δw.2.2)

section Pairing
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Integral pairing of a variational gradient `g : VarGrad E` against a phase-space variation
`δw = (δψ, δϕ, δp_ϕ)`. -/
def varGradPair (g : VarGrad E) (δw : BirkhoffPhaseSpace E) : ℂ :=
  ∫ x, (g.dPsi x * δw.1 x + g.dPsiConj x * star (δw.1 x) +
    g.dPhi x * (δw.2.1 x : ℂ) + g.dPPhi x * (δw.2.2 x : ℂ))

theorem varGradPair_def (g : VarGrad E) (δw : BirkhoffPhaseSpace E) :
    varGradPair g δw =
      ∫ x, (g.dPsi x * δw.1 x + g.dPsiConj x * star (δw.1 x) +
        g.dPhi x * (δw.2.1 x : ℂ) + g.dPPhi x * (δw.2.2 x : ℂ)) := by rfl

private theorem varGradPair_eq_integral_density (g : VarGrad E) (δw : BirkhoffPhaseSpace E) :
    varGradPair g δw = ∫ x, varGradPairDensity g δw x := by
  simp [varGradPair_def, varGradPairDensity]

@[simp] theorem varGradPair_zero_left (δw : BirkhoffPhaseSpace E) : varGradPair 0 δw = 0 := by
  simp [varGradPair_def]
@[simp] theorem varGradPair_zero_right (g : VarGrad E) : varGradPair g 0 = 0 := by
  simp [varGradPair_def]
theorem varGradPair_add_left (g₁ g₂ : VarGrad E) (δw : BirkhoffPhaseSpace E) :
    varGradPair (g₁ + g₂) δw = varGradPair g₁ δw + varGradPair g₂ δw := by
  simp only [varGradPair_eq_integral_density]
  rw [← integral_add (varGradPairDensity g₁ δw).integrable (varGradPairDensity g₂ δw).integrable]
  congr 1; ext x; simp [varGradPairDensity]; ring
theorem varGradPair_neg_left (g : VarGrad E) (δw : BirkhoffPhaseSpace E) :
    varGradPair (-g) δw = -varGradPair g δw := by
  simp only [varGradPair_eq_integral_density, ← integral_neg]
  congr 1; ext x; simp [varGradPairDensity]; ring
theorem varGradPair_sub_left (g₁ g₂ : VarGrad E) (δw : BirkhoffPhaseSpace E) :
    varGradPair (g₁ - g₂) δw = varGradPair g₁ δw - varGradPair g₂ δw := by
  rw [sub_eq_add_neg, varGradPair_add_left, varGradPair_neg_left, ← sub_eq_add_neg]
theorem varGradPair_smul_left (c : ℂ) (g : VarGrad E) (δw : BirkhoffPhaseSpace E) :
    varGradPair (c • g) δw = c * varGradPair g δw := by
  simp only [varGradPair_eq_integral_density, ← integral_const_mul]
  congr 1; ext x; simp [varGradPairDensity]; ring
theorem varGradPair_add (g : VarGrad E) (δw₁ δw₂ : BirkhoffPhaseSpace E) :
    varGradPair g (δw₁ + δw₂) = varGradPair g δw₁ + varGradPair g δw₂ := by
  simp only [varGradPair_eq_integral_density]
  rw [← integral_add (varGradPairDensity g δw₁).integrable (varGradPairDensity g δw₂).integrable]
  congr 1; ext x; simp [varGradPairDensity]; ring
theorem varGradPair_neg (g : VarGrad E) (δw : BirkhoffPhaseSpace E) :
    varGradPair g (-δw) = -varGradPair g δw := by
  simp only [varGradPair_eq_integral_density, ← integral_neg]
  congr 1; ext x; simp [varGradPairDensity]; ring
theorem varGradPair_sub (g : VarGrad E) (δw₁ δw₂ : BirkhoffPhaseSpace E) :
    varGradPair g (δw₁ - δw₂) = varGradPair g δw₁ - varGradPair g δw₂ := by
  rw [sub_eq_add_neg, varGradPair_add, varGradPair_neg, ← sub_eq_add_neg]
theorem varGradPair_smul (g : VarGrad E) (r : ℝ) (δw : BirkhoffPhaseSpace E) :
    varGradPair g (r • δw) = (r : ℂ) * varGradPair g δw := by
  simp only [varGradPair_eq_integral_density, ← integral_const_mul]
  congr 1; ext x; simp [varGradPairDensity, Complex.real_smul]; ring
theorem varGradPair_sum_left {ι : Type*} (s : Finset ι) (g : ι → VarGrad E)
    (δw : BirkhoffPhaseSpace E) :
    varGradPair (∑ i ∈ s, g i) δw = ∑ i ∈ s, varGradPair (g i) δw :=
  map_sum (AddMonoidHom.mk' (fun h ↦ varGradPair h δw) fun h₁ h₂ ↦ varGradPair_add_left h₁ h₂ δw)
    g s
theorem varGradPair_sum {ι : Type*} (g : VarGrad E) (s : Finset ι)
    (δw : ι → BirkhoffPhaseSpace E) :
    varGradPair g (∑ i ∈ s, δw i) = ∑ i ∈ s, varGradPair g (δw i) :=
  map_sum (AddMonoidHom.mk' (varGradPair g) (varGradPair_add g)) δw s

/-- Nondegeneracy of the Schwartz variational pairing: `varGradPair g δw = 0` for all `δw` implies
`g = 0`. -/
theorem eq_zero_of_forall_varGradPair_eq_zero {g : VarGrad E}
    (h : ∀ δw : BirkhoffPhaseSpace E, varGradPair g δw = 0) : g = 0 := by
  have hdPsi : g.dPsi = 0 := by
    have hψ : ∀ ψ : 𝓢(E, ℂ), ∫ x, g.dPsi x * ψ x = 0 := fun ψ ↦ by
      have h1 : ∫ x, (g.dPsi x * ψ x + g.dPsiConj x * star (ψ x)) = 0 := by
        simpa [varGradPair_def] using h (ψ, 0, 0)
      have h2raw : ∫ x, (g.dPsi x * (Complex.I * ψ x) +
          g.dPsiConj x * star (Complex.I * ψ x)) = 0 := by
        simpa [varGradPair_def] using h (Complex.I • ψ, 0, 0)
      have h2eq : (fun x ↦ g.dPsi x * (Complex.I * ψ x) + g.dPsiConj x * star (Complex.I * ψ x)) =
          fun x ↦ Complex.I * (g.dPsi x * ψ x - g.dPsiConj x * star (ψ x)) := by ext x; simp; ring
      rw [h2eq, integral_const_mul] at h2raw
      have h2 : ∫ x, (g.dPsi x * ψ x - g.dPsiConj x * star (ψ x)) = 0 :=
        (mul_eq_zero.mp h2raw).resolve_left Complex.I_ne_zero
      have hadd := integral_add (μ := volume)
        (schwartzMul g.dPsi ψ + schwartzMul g.dPsiConj (conjSchwartz ψ)).integrable
        (schwartzMul g.dPsi ψ - schwartzMul g.dPsiConj (conjSchwartz ψ)).integrable
      simp only [add_apply, sub_apply, schwartzMul_apply,
        conjSchwartz_apply] at hadd
      have hsum : ∫ x, (2 : ℂ) * (g.dPsi x * ψ x) = 0 := by
        have hcongr : (fun x ↦ (g.dPsi x * ψ x + g.dPsiConj x * star (ψ x)) +
            (g.dPsi x * ψ x - g.dPsiConj x * star (ψ x))) =
            fun x ↦ (2 : ℂ) * (g.dPsi x * ψ x) := by ext x; ring
        have hstep : ∫ x, ((g.dPsi x * ψ x + g.dPsiConj x * star (ψ x)) +
            (g.dPsi x * ψ x - g.dPsiConj x * star (ψ x))) = 0 := by rw [hadd, h1, h2, add_zero]
        rwa [hcongr] at hstep
      rw [integral_const_mul] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero
    have hnormC : ∫ x, ((‖g.dPsi x‖ ^ 2 : ℝ) : ℂ) = 0 := by
      simpa [Complex.star_def, Complex.mul_conj'] using hψ (conjSchwartz g.dPsi)
    have hnormR : ∫ x, ‖g.dPsi x‖ ^ 2 = 0 := by
      have hof : ∫ x, ((‖g.dPsi x‖ ^ 2 : ℝ) : ℂ) = ↑(∫ x, ‖g.dPsi x‖ ^ 2) := integral_ofReal
      rw [hof] at hnormC
      exact Complex.ofReal_eq_zero.mp hnormC
    exact (SchwartzMap.integral_norm_sq_eq_zero_iff (μ := volume)).mp hnormR
  have hdPsiConj : g.dPsiConj = 0 := by
    have hnormC : ∫ x, ((‖g.dPsiConj x‖ ^ 2 : ℝ) : ℂ) = 0 := by
      simpa [varGradPair_def, hdPsi, Complex.star_def, Complex.mul_conj'] using h (g.dPsiConj, 0, 0)
    have hnormR : ∫ x, ‖g.dPsiConj x‖ ^ 2 = 0 := by
      have hof : ∫ x, ((‖g.dPsiConj x‖ ^ 2 : ℝ) : ℂ) = ↑(∫ x, ‖g.dPsiConj x‖ ^ 2) := integral_ofReal
      rw [hof] at hnormC
      exact Complex.ofReal_eq_zero.mp hnormC
    exact (SchwartzMap.integral_norm_sq_eq_zero_iff (μ := volume)).mp hnormR
  have hdPhi : g.dPhi = 0 :=
    eq_zero_of_forall_integral_mul_ofReal_eq_zero fun φ ↦ by
      simpa [varGradPair_def] using h (0, φ, 0)
  have hdPPhi : g.dPPhi = 0 :=
    eq_zero_of_forall_integral_mul_ofReal_eq_zero fun pφ ↦ by
      simpa [varGradPair_def] using h (0, 0, pφ)
  ext <;> simp [hdPsi, hdPsiConj, hdPhi, hdPPhi]

/-- Finite-dimensional affine-subspace Fréchet differentiability of `F : BirkhoffPhaseSpace E → ℂ`
at `w` with Schwartz variational gradient `g : VarGrad E`. -/
def HasVarGradAt (F : BirkhoffPhaseSpace E → ℂ) (g : VarGrad E)
    (w : BirkhoffPhaseSpace E) : Prop :=
  ∀ (n : ℕ) (δw : Fin n → BirkhoffPhaseSpace E),
    HasFDerivAt (fun p : Fin n → ℝ ↦ F (w + ∑ i, p i • δw i))
      (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
        (varGradPair g (δw i)))
      0

theorem hasVarGradAt_def (F : BirkhoffPhaseSpace E → ℂ) (g : VarGrad E)
    (w : BirkhoffPhaseSpace E) :
    HasVarGradAt F g w ↔
      ∀ (n : ℕ) (δw : Fin n → BirkhoffPhaseSpace E),
        HasFDerivAt (fun p : Fin n → ℝ ↦ F (w + ∑ i, p i • δw i))
          (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
            (varGradPair g (δw i)))
          0 := by rfl

/-- Chain rule along a finite-dimensional smooth curve `t ↦ w + ∑ᵢ γᵢ(t) • δwᵢ` in
`BirkhoffPhaseSpace E`. -/
theorem HasVarGradAt.hasDerivAt_comp_fin {n : ℕ} {F : BirkhoffPhaseSpace E → ℂ}
    {g : VarGrad E} {w : BirkhoffPhaseSpace E} (hF : HasVarGradAt F g w)
    (δw : Fin n → BirkhoffPhaseSpace E) (γ : ℝ → Fin n → ℝ) (γ' : Fin n → ℝ) {s : ℝ}
    (hγ0 : γ s = 0) (hγ : ∀ i, HasDerivAt (fun t ↦ γ t i) (γ' i) s) :
    HasDerivAt (fun t ↦ F (w + ∑ i, γ t i • δw i))
      (∑ i, (γ' i : ℂ) * varGradPair g (δw i)) s := by
  have hpi : HasDerivAt γ γ' s := hasDerivAt_pi.mpr hγ
  have hAt : HasFDerivAt (fun p : Fin n → ℝ ↦ F (w + ∑ i, p i • δw i))
      (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
        (varGradPair g (δw i)))
      (γ s) := by
    rw [hγ0]; exact hF n δw
  have hcomp := hAt.comp_hasDerivAt s hpi
  refine hcomp.congr_deriv ?_
  simp [Complex.real_smul]

/-- One-parameter Gâteaux derivative of `F` along `t ↦ w + t • δw`. -/
theorem HasVarGradAt.hasDerivAt {F : BirkhoffPhaseSpace E → ℂ} {g : VarGrad E}
    {w : BirkhoffPhaseSpace E} (hF : HasVarGradAt F g w) (δw : BirkhoffPhaseSpace E) :
    HasDerivAt (fun t : ℝ ↦ F (w + t • δw)) (varGradPair g δw) 0 := by
  have h0 : (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by rfl
  simpa using hF.hasDerivAt_comp_fin ![δw] (fun t _ ↦ t) (fun _ ↦ 1) h0
    (fun _ ↦ hasDerivAt_id (0 : ℝ))

/-- Two-parameter `ℝ × ℝ` Fréchet derivative of `(p₁, p₂) ↦ F (w + p₁ • δw₁ + p₂ • δw₂)` at
`(0, 0)`. -/
theorem HasVarGradAt.hasFDerivAt_prod {F : BirkhoffPhaseSpace E → ℂ} {g : VarGrad E}
    {w : BirkhoffPhaseSpace E} (hF : HasVarGradAt F g w)
    (δw₁ δw₂ : BirkhoffPhaseSpace E) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ F (w + p.1 • δw₁ + p.2 • δw₂))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (varGradPair g δw₁) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (varGradPair g δw₂))
      (0, 0) := by
  let L : ℝ × ℝ →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]
  have h0 : L (0, 0) = 0 := by ext i; fin_cases i <;> rfl
  have hAt : HasFDerivAt (fun p : Fin 2 → ℝ ↦ F (w + ∑ i, p i • ![δw₁, δw₂] i))
      (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).smulRight
        (varGradPair g (![δw₁, δw₂] i)))
      (L (0, 0)) := by
    rw [h0]; exact hF 2 ![δw₁, δw₂]
  refine ((hAt.comp (0, 0) L.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
  · simp [L, Fin.sum_univ_two, add_assoc]
  · ext <;> simp [L, Fin.sum_univ_two]

/-- Uniqueness of the Schwartz variational gradient at a point `w`. -/
theorem HasVarGradAt.unique {F : BirkhoffPhaseSpace E → ℂ} {g₁ g₂ : VarGrad E}
    {w : BirkhoffPhaseSpace E} (h₁ : HasVarGradAt F g₁ w) (h₂ : HasVarGradAt F g₂ w) :
    g₁ = g₂ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_varGradPair_eq_zero fun δw ↦ ?_
  rw [varGradPair_sub_left, sub_eq_zero]
  exact (h₁.hasDerivAt δw).unique (h₂.hasDerivAt δw)

end Pairing

/-- Existence of a Schwartz variational gradient at every point of `BirkhoffPhaseSpace E`. -/
def HasVarGrad [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (F : BirkhoffPhaseSpace E → ℂ) : Prop :=
  ∀ w, ∃ g, HasVarGradAt F g w

theorem hasVarGrad_def [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (F : BirkhoffPhaseSpace E → ℂ) :
    HasVarGrad F ↔ ∀ w, ∃ g, HasVarGradAt F g w := by rfl

/-- Totalized Schwartz variational gradient of `F` at `w`, equal to the unique `g` satisfying
`HasVarGradAt F g w` when it exists and `0` otherwise. -/
def varGradAt [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) : VarGrad E := by
  classical
  exact if h : ∃ g, HasVarGradAt F g w then h.choose else 0

section PairingOps
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem HasVarGradAt.varGradAt_eq {F : BirkhoffPhaseSpace E → ℂ} {g : VarGrad E}
    {w : BirkhoffPhaseSpace E} (h : HasVarGradAt F g w) : varGradAt F w = g := by
  classical
  have hex : ∃ g', HasVarGradAt F g' w := ⟨g, h⟩
  have hchoose : varGradAt F w = hex.choose := by simp [varGradAt, hex]
  exact hchoose.trans (hex.choose_spec.unique h)

theorem HasVarGradAt.congr_grad {F : BirkhoffPhaseSpace E → ℂ} {g₁ g₂ : VarGrad E}
    {w : BirkhoffPhaseSpace E} (h : HasVarGradAt F g₁ w) (hg : g₁ = g₂) :
    HasVarGradAt F g₂ w := hg ▸ h

theorem HasVarGrad.of_forall {F : BirkhoffPhaseSpace E → ℂ} {g : BirkhoffPhaseSpace E → VarGrad E}
    (h : ∀ w, HasVarGradAt F (g w) w) : HasVarGrad F := fun w ↦ ⟨g w, h w⟩

theorem HasVarGrad.hasVarGradAt {F : BirkhoffPhaseSpace E → ℂ} (hF : HasVarGrad F)
    (w : BirkhoffPhaseSpace E) : HasVarGradAt F (varGradAt F w) w := by
  obtain ⟨g, hg⟩ := hF w; rwa [hg.varGradAt_eq]

/-- Variational derivative `δF / δψ` at `w`. -/
def varDerivPsi (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  (varGradAt F w).dPsi
/-- Variational derivative `δF / δψ*` at `w`. -/
def varDerivPsiConj (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  (varGradAt F w).dPsiConj
/-- Variational derivative `δF / δϕ` at `w`. -/
def varDerivPhi (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  (varGradAt F w).dPhi
/-- Variational derivative `δF / δp_ϕ` at `w`. -/
def varDerivPPhi (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) : 𝓢(E, ℂ) :=
  (varGradAt F w).dPPhi

theorem varDerivPsi_def (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    varDerivPsi F w = (varGradAt F w).dPsi := by rfl
theorem varDerivPsiConj_def (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    varDerivPsiConj F w = (varGradAt F w).dPsiConj := by rfl
theorem varDerivPhi_def (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    varDerivPhi F w = (varGradAt F w).dPhi := by rfl
theorem varDerivPPhi_def (F : BirkhoffPhaseSpace E → ℂ) (w : BirkhoffPhaseSpace E) :
    varDerivPPhi F w = (varGradAt F w).dPPhi := by rfl

theorem HasVarGradAt.congr {F₁ F₂ : BirkhoffPhaseSpace E → ℂ} {g : VarGrad E}
    {w : BirkhoffPhaseSpace E} (hF : HasVarGradAt F₁ g w) (heq : ∀ u, F₁ u = F₂ u) :
    HasVarGradAt F₂ g w := by
  intro n δw; simpa only [heq] using hF n δw

theorem HasVarGrad.congr {F₁ F₂ : BirkhoffPhaseSpace E → ℂ} (hF : HasVarGrad F₁)
    (heq : ∀ u, F₁ u = F₂ u) : HasVarGrad F₂ :=
  fun w ↦ let ⟨g, hg⟩ := hF w; ⟨g, hg.congr heq⟩

theorem HasVarGradAt.const (c : ℂ) (w : BirkhoffPhaseSpace E) :
    HasVarGradAt (fun _ ↦ c) 0 w := fun _ _ ↦ by simpa using hasFDerivAt_const c _
theorem HasVarGrad.const (c : ℂ) : HasVarGrad (fun _ : BirkhoffPhaseSpace E ↦ c) :=
  fun w ↦ ⟨0, HasVarGradAt.const c w⟩
theorem HasVarGrad.zero : HasVarGrad (0 : BirkhoffPhaseSpace E → ℂ) := HasVarGrad.const 0
theorem HasVarGradAt.add {F₁ F₂ : BirkhoffPhaseSpace E → ℂ} {g₁ g₂ : VarGrad E}
    {w : BirkhoffPhaseSpace E} (h₁ : HasVarGradAt F₁ g₁ w) (h₂ : HasVarGradAt F₂ g₂ w) :
    HasVarGradAt (fun u ↦ F₁ u + F₂ u) (g₁ + g₂) w := fun n δw ↦ by
  refine ((h₁ n δw).add (h₂ n δw)).congr_fderiv ?_
  ext p; simp [varGradPair_add_left, Finset.sum_add_distrib]
theorem HasVarGrad.add {F₁ F₂ : BirkhoffPhaseSpace E → ℂ} (h₁ : HasVarGrad F₁)
    (h₂ : HasVarGrad F₂) : HasVarGrad (F₁ + F₂) :=
  fun w ↦ ⟨_, (h₁.hasVarGradAt w).add (h₂.hasVarGradAt w)⟩
theorem HasVarGradAt.neg {F : BirkhoffPhaseSpace E → ℂ} {g : VarGrad E}
    {w : BirkhoffPhaseSpace E} (h : HasVarGradAt F g w) :
    HasVarGradAt (fun u ↦ -F u) (-g) w := fun n δw ↦ by
  refine (h n δw).neg.congr_fderiv ?_; ext p; simp [varGradPair_neg_left]
theorem HasVarGrad.neg {F : BirkhoffPhaseSpace E → ℂ} (h : HasVarGrad F) : HasVarGrad (-F) :=
  fun w ↦ ⟨_, (h.hasVarGradAt w).neg⟩
theorem HasVarGradAt.sub {F₁ F₂ : BirkhoffPhaseSpace E → ℂ} {g₁ g₂ : VarGrad E}
    {w : BirkhoffPhaseSpace E} (h₁ : HasVarGradAt F₁ g₁ w) (h₂ : HasVarGradAt F₂ g₂ w) :
    HasVarGradAt (fun u ↦ F₁ u - F₂ u) (g₁ - g₂) w := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg
theorem HasVarGrad.sub {F₁ F₂ : BirkhoffPhaseSpace E → ℂ} (h₁ : HasVarGrad F₁)
    (h₂ : HasVarGrad F₂) : HasVarGrad (F₁ - F₂) :=
  fun w ↦ ⟨_, (h₁.hasVarGradAt w).sub (h₂.hasVarGradAt w)⟩
theorem HasVarGradAt.const_mul {F : BirkhoffPhaseSpace E → ℂ} {g : VarGrad E}
    {w : BirkhoffPhaseSpace E} (c : ℂ) (h : HasVarGradAt F g w) :
    HasVarGradAt (fun u ↦ c * F u) (c • g) w := fun n δw ↦ by
  refine ((h n δw).const_mul c).congr_fderiv ?_
  ext p; simp [varGradPair_smul_left, Complex.real_smul, Finset.mul_sum, mul_left_comm]
theorem HasVarGrad.const_mul {F : BirkhoffPhaseSpace E → ℂ} (c : ℂ) (h : HasVarGrad F) :
    HasVarGrad (fun u ↦ c * F u) :=
  fun w ↦ ⟨_, (h.hasVarGradAt w).const_mul c⟩
theorem HasVarGradAt.smul {F : BirkhoffPhaseSpace E → ℂ} {g : VarGrad E}
    {w : BirkhoffPhaseSpace E} (c : ℂ) (h : HasVarGradAt F g w) :
    HasVarGradAt (c • F) (c • g) w := h.const_mul c
theorem HasVarGrad.smul {F : BirkhoffPhaseSpace E → ℂ} (c : ℂ) (h : HasVarGrad F) :
    HasVarGrad (c • F) := h.const_mul c
theorem HasVarGradAt.sum {ι : Type*} (s : Finset ι) {F : ι → BirkhoffPhaseSpace E → ℂ}
    {g : ι → VarGrad E} {w : BirkhoffPhaseSpace E} (h : ∀ i ∈ s, HasVarGradAt (F i) (g i) w) :
    HasVarGradAt (fun u ↦ ∑ i ∈ s, F i u) (∑ i ∈ s, g i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasVarGradAt.const 0 w
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
theorem HasVarGrad.sum {ι : Type*} (s : Finset ι) {F : ι → BirkhoffPhaseSpace E → ℂ}
    (h : ∀ i ∈ s, HasVarGrad (F i)) : HasVarGrad (∑ i ∈ s, F i) := fun w ↦
  ⟨∑ i ∈ s, varGradAt (F i) w,
    (HasVarGradAt.sum s fun i hi ↦ (h i hi).hasVarGradAt w).congr fun u ↦ by
      simp [Finset.sum_apply]⟩

@[simp] theorem varGradAt_const (c : ℂ) (w : BirkhoffPhaseSpace E) :
    varGradAt (fun _ ↦ c) w = 0 := (HasVarGradAt.const c w).varGradAt_eq
@[simp] theorem varGradAt_zero (w : BirkhoffPhaseSpace E) :
    varGradAt (0 : BirkhoffPhaseSpace E → ℂ) w = 0 := (HasVarGradAt.const 0 w).varGradAt_eq
theorem varGradAt_add {F₁ F₂ : BirkhoffPhaseSpace E → ℂ} (h₁ : HasVarGrad F₁)
    (h₂ : HasVarGrad F₂) (w : BirkhoffPhaseSpace E) :
    varGradAt (F₁ + F₂) w = varGradAt F₁ w + varGradAt F₂ w :=
  ((h₁.hasVarGradAt w).add (h₂.hasVarGradAt w)).varGradAt_eq
theorem varGradAt_neg {F : BirkhoffPhaseSpace E → ℂ} (h : HasVarGrad F)
    (w : BirkhoffPhaseSpace E) : varGradAt (-F) w = -varGradAt F w :=
  (h.hasVarGradAt w).neg.varGradAt_eq
theorem varGradAt_sub {F₁ F₂ : BirkhoffPhaseSpace E → ℂ} (h₁ : HasVarGrad F₁)
    (h₂ : HasVarGrad F₂) (w : BirkhoffPhaseSpace E) :
    varGradAt (F₁ - F₂) w = varGradAt F₁ w - varGradAt F₂ w :=
  ((h₁.hasVarGradAt w).sub (h₂.hasVarGradAt w)).varGradAt_eq
theorem varGradAt_const_mul {F : BirkhoffPhaseSpace E → ℂ} (c : ℂ) (h : HasVarGrad F)
    (w : BirkhoffPhaseSpace E) : varGradAt (fun u ↦ c * F u) w = c • varGradAt F w :=
  ((h.hasVarGradAt w).const_mul c).varGradAt_eq
theorem varGradAt_smul {F : BirkhoffPhaseSpace E → ℂ} (c : ℂ) (h : HasVarGrad F)
    (w : BirkhoffPhaseSpace E) : varGradAt (c • F) w = c • varGradAt F w :=
  ((h.hasVarGradAt w).smul c).varGradAt_eq
theorem varGradAt_sum {ι : Type*} (s : Finset ι) {F : ι → BirkhoffPhaseSpace E → ℂ}
    (h : ∀ i ∈ s, HasVarGrad (F i)) (w : BirkhoffPhaseSpace E) :
    varGradAt (∑ i ∈ s, F i) w = ∑ i ∈ s, varGradAt (F i) w :=
  ((HasVarGradAt.sum s fun i hi ↦ (h i hi).hasVarGradAt w).congr fun u ↦ by
    simp [Finset.sum_apply]).varGradAt_eq

end PairingOps

end VariationalCalculus

end Papers.arxiv_2504_20576
