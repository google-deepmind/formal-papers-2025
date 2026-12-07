module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwar Al Ghabra, Benjamin Piché, Vasilisa
   Shramchenko, "Triangular isomonodromic solutions to a Fuchsian system from superelliptic
   curves", arXiv:2507.10692 (v3), https://arxiv.org/abs/2507.10692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.RiemannSurfaceIntegral
public import PaperLib.Analysis.Complex.SuperellipticCurve
public import PaperLib.Analysis.Complex.SuperellipticResidue
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2507_10692.MainTheorem
public import Papers.arxiv_2507_10692.PartitionMatrix
public import Papers.arxiv_2507_10692.Schlesinger
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Monodromy Matrices and Isomonodromy (`arXiv:2507.10692v3`)

Formalization of Section 4 (`\label{sect_monodromies}`) of Anwar Al Ghabra, Benjamin Piché, and
Vasilisa Shramchenko, *Triangular isomonodromic solutions to a Fuchsian system from superelliptic
curves*, `arXiv:2507.10692v3`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

* Eqs. `\label{Mon-product}`–`\label{MonM}`: `monodromyDiag`, `monodromyHat`, `monodromyMatrix`.
* Analytic continuation of `log (z - a_j)`, `Π^{rn/m}`, and `D(z)` along `ρ_i`: `piPow`,
  `IsLogContinuationAlong`, `IsSimpleLoopLogContinuation`, `simpleLoop`,
  `exists_simpleLoop_and_logContinuation`, `isAnalyticContinuationAlong_piPow`,
  `isAnalyticContinuationAlong_diagonalD`.
* Contour decomposition `γ_r = γ_{r1} + γ_{r2} + γ_{r3}` and Eq. `\label{kappa-transformation}`:
  `isAnalyticContinuationAlong_kappaIntegral_of_avoid`,
  `isAnalyticContinuationAlong_kappaIntegral_fiberLoop`,
  `kappaIntegral_continuation_decomposition`.
* Example 8 (`\label{ex_contours}`, Figure `\ref{fig_ex}`): `example_contours_two_sheeted`.
* Theorem 9 (`\label{thm_monodromy}`): `fuchsianSolutionCont`,
  `monodromy_fuchsianSolutionMatrix`, `monodromy_of_any_analyticContinuation`, and joint
  non-vacuity witness `monodromy_theorem_nonvacuity_witness`.
* Fuchsian ODE preservation, isomonodromy, and non-resonant conjugacy to `exp (2πi B^{(i)})` and
  `exp (2πi B^{(\infty)})`: `isFundamentalFuchsianSolution_monodromy_cont`,
  `monodromy_isomonodromic_on_deformBall`, `exists_conj_diagonal_of_isUpperTriangular`,
  `nonresonant_of_coprime_of_le`, `monodromyMatrix_conj_exp_schlesingerMatrix`,
  `exp_neg_sum_schlesingerMatrix_eq_diagonal`, `monodromyMatrix_infty_conj_exp_neg_sum`.
-/

public section

namespace Papers.arxiv_2507_10692

open Complex Filter Finset Metric RiemannSurface Topology unitInterval
open scoped BigOperators unitInterval

/-! ### 1. Monodromy matrices `D_i`, `M̂_i`, and `M_i = M̂_i D_i` -/

section MonodromyMatrixDefs

variable {N : ℕ}

/-- The diagonal factor `D_i = diag(exp(2πi β_1^{(i)}), ..., exp(2πi β_p^{(i)}))` of the monodromy
matrix around `a_i` (Eq. `\label{MonD}`). -/
noncomputable def monodromyDiag (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (i : Fin N) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.diagonal fun k : Fin p ↦ Complex.exp (2 * Real.pi * Complex.I * exponent θ n m k i)

/-- Unfolding lemma for `monodromyDiag`. -/
theorem monodromyDiag_def (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (i : Fin N) :
    monodromyDiag θ n m p i = Matrix.diagonal fun k : Fin p ↦
      Complex.exp (2 * Real.pi * Complex.I * exponent θ n m k i) := by rfl

/-- Entrywise formula for `monodromyDiag`. -/
theorem monodromyDiag_apply (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (i : Fin N) (k l : Fin p) :
    monodromyDiag θ n m p i k l =
      if k = l then Complex.exp (2 * Real.pi * Complex.I * exponent θ n m k i) else 0 := by
  rw [monodromyDiag_def, Matrix.diagonal_apply]

@[simp] theorem monodromyDiag_apply_eq (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (i : Fin N) (k : Fin p) :
    monodromyDiag θ n m p i k k = Complex.exp (2 * Real.pi * Complex.I * exponent θ n m k i) := by
  rw [monodromyDiag_def, Matrix.diagonal_apply_eq]

@[simp] theorem monodromyDiag_apply_ne (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (i : Fin N) {k l : Fin p}
    (h : k ≠ l) : monodromyDiag θ n m p i k l = 0 := by
  rw [monodromyDiag_def, Matrix.diagonal_apply_ne _ h]

/-- Explicit inverse of `monodromyDiag`. -/
theorem monodromyDiag_inv (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (i : Fin N) :
    (monodromyDiag θ n m p i)⁻¹ = Matrix.diagonal fun k : Fin p ↦
      Complex.exp (-(2 * Real.pi * Complex.I * exponent θ n m k i)) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [monodromyDiag_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext k; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- `monodromyDiag` is invertible (`IsUnit`). -/
theorem isUnit_monodromyDiag (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (i : Fin N) :
    IsUnit (monodromyDiag θ n m p i) := by
  rw [Matrix.isUnit_iff_isUnit_det, monodromyDiag_def, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  exact fun k _ ↦ Complex.exp_ne_zero _

/-- The unipotent upper-triangular factor `M̂_i` of the monodromy matrix (Eq. `\label{MonM}`). -/
noncomputable def monodromyHat (p : ℕ) (c : ℕ → ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  upperTriangularM p c

/-- Unfolding lemma for `monodromyHat`. -/
theorem monodromyHat_def (p : ℕ) (c : ℕ → ℂ) : monodromyHat p c = upperTriangularM p c := by rfl

/-- Entrywise formula for `monodromyHat`. -/
theorem monodromyHat_apply (p : ℕ) (c : ℕ → ℂ) (k l : Fin p) :
    monodromyHat p c k l =
      if (k : ℕ) ≤ (l : ℕ) then partitionWeight c ((l : ℕ) - (k : ℕ)) else 0 := by
  rw [monodromyHat_def, upperTriangularM_apply]

@[simp] theorem monodromyHat_apply_of_lt (p : ℕ) (c : ℕ → ℂ) {k l : Fin p} (h : l < k) :
    monodromyHat p c k l = 0 := by
  rw [monodromyHat_def, upperTriangularM_apply_of_lt p c h]

@[simp] theorem monodromyHat_apply_diag (p : ℕ) (c : ℕ → ℂ) {k l : Fin p} (h : k = l) :
    monodromyHat p c k l = 1 := by
  rw [monodromyHat_def, upperTriangularM_apply_diag p c h]

@[simp] theorem monodromyHat_apply_of_gt (p : ℕ) (c : ℕ → ℂ) {k l : Fin p} (h : k < l) :
    monodromyHat p c k l = partitionWeight c ((l : ℕ) - (k : ℕ)) := by
  rw [monodromyHat_def, upperTriangularM_apply_of_gt p c h]

/-- `monodromyHat` is invertible (`IsUnit`). -/
theorem isUnit_monodromyHat (p : ℕ) (c : ℕ → ℂ) : IsUnit (monodromyHat p c) := by
  rw [monodromyHat_def]; exact isUnit_upperTriangularM p c

/-- Explicit inverse of `monodromyHat`. -/
theorem monodromyHat_inv (p : ℕ) (c : ℕ → ℂ) : (monodromyHat p c)⁻¹ = monodromyHat p (-c) := by
  rw [monodromyHat_def, monodromyHat_def]; exact upperTriangularM_inv p c

/-- The monodromy matrix `M_i = M̂_i D_i` around `a_i`
(Eqs. `\label{Mon-product}`–`\label{MonM}`). -/
noncomputable def monodromyMatrix (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (c : ℕ → ℂ) (i : Fin N) :
    Matrix (Fin p) (Fin p) ℂ :=
  monodromyHat p c * monodromyDiag θ n m p i

/-- Unfolding lemma for `monodromyMatrix`. -/
theorem monodromyMatrix_def (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (c : ℕ → ℂ) (i : Fin N) :
    monodromyMatrix θ n m p c i = monodromyHat p c * monodromyDiag θ n m p i := by rfl

/-- Subdiagonal entries of `monodromyMatrix` vanish. -/
theorem monodromyMatrix_apply_of_lt (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (c : ℕ → ℂ) (i : Fin N)
    {k l : Fin p} (h : l < k) : monodromyMatrix θ n m p c i k l = 0 := by
  rw [monodromyMatrix_def, monodromyDiag_def, Matrix.mul_diagonal, monodromyHat_apply_of_lt p c h,
    zero_mul]

@[simp] theorem monodromyMatrix_apply_diag (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (c : ℕ → ℂ)
    (i : Fin N) (k : Fin p) :
    monodromyMatrix θ n m p c i k k =
      Complex.exp (2 * Real.pi * Complex.I * exponent θ n m k i) := by
  rw [monodromyMatrix_def, monodromyDiag_def, Matrix.mul_diagonal,
    monodromyHat_apply_diag p c rfl, one_mul]

/-- Strictly superdiagonal entries of `monodromyMatrix`. -/
theorem monodromyMatrix_apply_of_gt (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (c : ℕ → ℂ) (i : Fin N)
    {k l : Fin p} (h : k < l) :
    monodromyMatrix θ n m p c i k l = partitionWeight c ((l : ℕ) - (k : ℕ)) *
      Complex.exp (2 * Real.pi * Complex.I * exponent θ n m l i) := by
  rw [monodromyMatrix_def, monodromyDiag_def, Matrix.mul_diagonal, monodromyHat_apply_of_gt p c h]

/-- `monodromyMatrix` is upper-triangular. -/
theorem isUpperTriangular_monodromyMatrix (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (c : ℕ → ℂ)
    (i : Fin N) : (monodromyMatrix θ n m p c i).IsUpperTriangular :=
  fun _ _ h ↦ monodromyMatrix_apply_of_lt θ n m p c i h

/-- `monodromyMatrix` is invertible (`IsUnit`). -/
theorem isUnit_monodromyMatrix (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (c : ℕ → ℂ) (i : Fin N) :
    IsUnit (monodromyMatrix θ n m p c i) := by
  rw [monodromyMatrix_def]; exact (isUnit_monodromyHat p c).mul (isUnit_monodromyDiag θ n m p i)

end MonodromyMatrixDefs

/-! ### 2. Analytic continuation of logarithms, `Π^{rn/m}`, and `D(z)` along `ρ_i` -/

section LogContinuation

variable {N : ℕ}

/-- The fractional power `Π^{rn/m}(z) = exp ((r * n / m) * ∑_j L_j(z))`. -/
noncomputable def piPow (L : Fin N → ℂ → ℂ) (n : ℤ) (m r : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (((r : ℂ) * (n : ℂ) / (m : ℂ)) * ∑ j : Fin N, L j z)

/-- Unfolding lemma for `piPow`. -/
theorem piPow_def (L : Fin N → ℂ → ℂ) (n : ℤ) (m r : ℕ) (z : ℂ) :
    piPow L n m r z = Complex.exp (((r : ℂ) * (n : ℂ) / (m : ℂ)) * ∑ j : Fin N, L j z) := by rfl

/-- `piPow L n m r z` equals the `r`-th power of `exp ((n / m) * ∑_j L_j(z))`. -/
theorem piPow_eq_pow (L : Fin N → ℂ → ℂ) (n : ℤ) (m r : ℕ) (z : ℂ) :
    piPow L n m r z = Complex.exp (((n : ℂ) / (m : ℂ)) * ∑ j : Fin N, L j z) ^ r := by
  rw [piPow_def, ← Complex.exp_nat_mul]; congr 1; ring

@[simp] theorem piPow_zero (L : Fin N → ℂ → ℂ) (n : ℤ) (m : ℕ) (z : ℂ) : piPow L n m 0 z = 1 := by
  simp [piPow_def]

/-- `piPow` is everywhere nonzero. -/
theorem piPow_ne_zero (L : Fin N → ℂ → ℂ) (n : ℤ) (m r : ℕ) (z : ℂ) : piPow L n m r z ≠ 0 := by
  rw [piPow_def]; exact Complex.exp_ne_zero _

/-- `L_cont` is a holomorphic analytic continuation of the logarithm branches `L` of `log (z - a_j)`
along a loop `ρ` in `ℂ \ Set.range a`. -/
def IsLogContinuationAlong (a : Fin N → ℂ) {z₀ : ℂ} (ρ : Path z₀ z₀) (L : Fin N → ℂ → ℂ)
    (L_cont : I → Fin N → ℂ → ℂ) : Prop :=
  (∀ t : I, ∀ j : Fin N, ρ t ≠ a j) ∧
  (∀ j : Fin N, TauCeti.IsAnalyticContinuationAlong (fun t ↦ L_cont t j) ρ Set.univ) ∧
  (∀ j : Fin N, L_cont 0 j =ᶠ[𝓝 z₀] L j) ∧
  (∀ t : I, ∀ j : Fin N, ∀ᶠ z in 𝓝 (ρ t), Complex.exp (L_cont t j z) = z - a j)

/-- Unfolding lemma for `IsLogContinuationAlong`. -/
theorem isLogContinuationAlong_def (a : Fin N → ℂ) {z₀ : ℂ} (ρ : Path z₀ z₀) (L : Fin N → ℂ → ℂ)
    (L_cont : I → Fin N → ℂ → ℂ) :
    IsLogContinuationAlong a ρ L L_cont =
      ((∀ t : I, ∀ j : Fin N, ρ t ≠ a j) ∧
        (∀ j : Fin N, TauCeti.IsAnalyticContinuationAlong (fun t ↦ L_cont t j) ρ Set.univ) ∧
        (∀ j : Fin N, L_cont 0 j =ᶠ[𝓝 z₀] L j) ∧
        (∀ t : I, ∀ j : Fin N, ∀ᶠ z in 𝓝 (ρ t), Complex.exp (L_cont t j z) = z - a j)) := by
  rfl

@[simp] theorem isLogContinuationAlong_iff (a : Fin N → ℂ) {z₀ : ℂ} (ρ : Path z₀ z₀)
    (L : Fin N → ℂ → ℂ) (L_cont : I → Fin N → ℂ → ℂ) :
    IsLogContinuationAlong a ρ L L_cont ↔
      (∀ t : I, ∀ j : Fin N, ρ t ≠ a j) ∧
      (∀ j : Fin N, TauCeti.IsAnalyticContinuationAlong (fun t ↦ L_cont t j) ρ Set.univ) ∧
      (∀ j : Fin N, L_cont 0 j =ᶠ[𝓝 z₀] L j) ∧
      (∀ t : I, ∀ j : Fin N, ∀ᶠ z in 𝓝 (ρ t), Complex.exp (L_cont t j z) = z - a j) := by
  rw [isLogContinuationAlong_def]

/-- `L_cont` analytically continues `L` along a simple counterclockwise loop `ρ` around `a i`:
`L i` increases by `2πi`, while every `L j` (`j ≠ i`) returns unchanged. -/
def IsSimpleLoopLogContinuation (a : Fin N → ℂ) (i : Fin N) {z₀ : ℂ} (ρ : Path z₀ z₀)
    (L : Fin N → ℂ → ℂ) (L_cont : I → Fin N → ℂ → ℂ) : Prop :=
  IsLogContinuationAlong a ρ L L_cont ∧
  L_cont 1 i =ᶠ[𝓝 z₀] (fun z ↦ L i z + 2 * Real.pi * Complex.I) ∧
  (∀ j : Fin N, j ≠ i → L_cont 1 j =ᶠ[𝓝 z₀] L j)

/-- Unfolding lemma for `IsSimpleLoopLogContinuation`. -/
theorem isSimpleLoopLogContinuation_def (a : Fin N → ℂ) (i : Fin N) {z₀ : ℂ} (ρ : Path z₀ z₀)
    (L : Fin N → ℂ → ℂ) (L_cont : I → Fin N → ℂ → ℂ) :
    IsSimpleLoopLogContinuation a i ρ L L_cont =
      (IsLogContinuationAlong a ρ L L_cont ∧
        L_cont 1 i =ᶠ[𝓝 z₀] (fun z ↦ L i z + 2 * Real.pi * Complex.I) ∧
        (∀ j : Fin N, j ≠ i → L_cont 1 j =ᶠ[𝓝 z₀] L j)) := by rfl

@[simp] theorem isSimpleLoopLogContinuation_iff (a : Fin N → ℂ) (i : Fin N) {z₀ : ℂ}
    (ρ : Path z₀ z₀) (L : Fin N → ℂ → ℂ) (L_cont : I → Fin N → ℂ → ℂ) :
    IsSimpleLoopLogContinuation a i ρ L L_cont ↔
      IsLogContinuationAlong a ρ L L_cont ∧
      L_cont 1 i =ᶠ[𝓝 z₀] (fun z ↦ L i z + 2 * Real.pi * Complex.I) ∧
      (∀ j : Fin N, j ≠ i → L_cont 1 j =ᶠ[𝓝 z₀] L j) := by
  rw [isSimpleLoopLogContinuation_def]

/-- Counterclockwise circle loop `t ↦ a i + r * exp (2πi t)` based at `a i + r`. -/
noncomputable def simpleLoop (a : Fin N → ℂ) (i : Fin N) (r : ℝ) :
    Path (a i + (r : ℂ)) (a i + (r : ℂ)) where
  toFun t := a i + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))
  continuous_toFun := continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val))))
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

@[simp] theorem simpleLoop_apply (a : Fin N → ℂ) (i : Fin N) (r : ℝ) (t : I) :
    simpleLoop a i r t = a i + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) := by rfl

private lemma isAnalyticContinuationAlong_const_mul {X : Type*} [TopologicalSpace X] {γ : X → ℂ}
    {s : Set X} {f : X → ℂ → ℂ} (c : ℂ) (hf : TauCeti.IsAnalyticContinuationAlong f γ s) :
    TauCeti.IsAnalyticContinuationAlong (fun t z ↦ c * f t z) γ s :=
  (TauCeti.IsAnalyticContinuationAlong.const hf.continuousOn fun _ _ ↦ analyticAt_const).mul hf

private lemma isAnalyticContinuationAlong_cexp {X : Type*} [TopologicalSpace X] {γ : X → ℂ}
    {s : Set X} {f : X → ℂ → ℂ} (hf : TauCeti.IsAnalyticContinuationAlong f γ s) :
    TauCeti.IsAnalyticContinuationAlong (fun t z ↦ Complex.exp (f t z)) γ s where
  continuousOn := hf.continuousOn
  analyticAt t ht := (hf.analyticAt t ht).cexp
  locallyEq t ht := (hf.locallyEq t ht).mono fun _ hu ↦ hu.mono fun _ hz ↦ congrArg Complex.exp hz

private lemma isAnalyticContinuationAlong_sum {X ι : Type*} [TopologicalSpace X] {γ : X → ℂ}
    {s : Set X} (hγ : ContinuousOn γ s) (F : Finset ι) (f : ι → X → ℂ → ℂ)
    (hf : ∀ k ∈ F, TauCeti.IsAnalyticContinuationAlong (f k) γ s) :
    TauCeti.IsAnalyticContinuationAlong (fun t z ↦ ∑ k ∈ F, f k t z) γ s := by
  classical
  induction F using Finset.induction with
  | empty =>
    simpa using TauCeti.IsAnalyticContinuationAlong.const hγ
      (fun _ _ ↦ (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) _))
  | insert a F ha ih =>
    exact ((hf a (Finset.mem_insert_self a F)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))).congr fun _ _ ↦
        Filter.Eventually.of_forall fun _ ↦ by simp [Finset.sum_insert ha]

private lemma isAnalyticContinuationAlong_prod {X ι : Type*} [TopologicalSpace X] {γ : X → ℂ}
    {s : Set X} (hγ : ContinuousOn γ s) (F : Finset ι) (f : ι → X → ℂ → ℂ)
    (hf : ∀ k ∈ F, TauCeti.IsAnalyticContinuationAlong (f k) γ s) :
    TauCeti.IsAnalyticContinuationAlong (fun t z ↦ ∏ k ∈ F, f k t z) γ s := by
  classical
  induction F using Finset.induction with
  | empty =>
    simpa using TauCeti.IsAnalyticContinuationAlong.const hγ
      (fun _ _ ↦ (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) _))
  | insert a F ha ih =>
    exact ((hf a (Finset.mem_insert_self a F)).mul
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))).congr fun _ _ ↦
        Filter.Eventually.of_forall fun _ ↦ by simp [Finset.prod_insert ha]

private lemma norm_exp_two_pi_I_mul_real (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma hasDerivAt_log_one_add_div {c b : ℂ} (hcb : c ≠ b) {z : ℂ}
    (hz : z ∈ Metric.ball c ‖c - b‖) :
    HasDerivAt (fun u : ℂ ↦ Complex.log (1 + (u - c) / (c - b))) (z - b)⁻¹ z := by
  have hne : c - b ≠ 0 := sub_ne_zero.mpr hcb
  have hslit := TauCeti.one_add_div_mem_slitPlane (mem_ball_iff_norm.mp hz)
  have hlin : HasDerivAt (fun u : ℂ ↦ 1 + (u - c) / (c - b)) (1 / (c - b)) z :=
    (((hasDerivAt_id z).sub_const c).div_const (c - b)).const_add 1
  have hclog := hlin.clog hslit
  convert hclog using 1
  have hs0 : 1 + (z - c) / (c - b) ≠ 0 := Complex.slitPlane_ne_zero hslit
  have halg : (c - b) * (1 + (z - c) / (c - b)) = z - b := by field_simp [hne]; ring
  have hzb : z - b ≠ 0 := halg ▸ mul_ne_zero hne hs0
  field_simp [hne, hs0, hzb]; ring

private lemma hasDerivAt_log_div_sub {c w : ℂ} (hw : w ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (c + w) ‖w‖) :
    HasDerivAt (fun u : ℂ ↦ Complex.log ((u - c) / w)) (z - c)⁻¹ z := by
  have hfun : (fun u : ℂ ↦ Complex.log ((u - c) / w)) =
      fun u : ℂ ↦ Complex.log (1 + (u - (c + w)) / ((c + w) - c)) := by
    ext u; congr 1; simp only [add_sub_cancel_left]; field_simp [hw]; ring
  rw [hfun]; exact hasDerivAt_log_one_add_div (by simp [hw]) (by simpa using hz)

/-- Explicit analytic continuation of `localLogBranch a (a i + r)` along `simpleLoop a i r` for
any radius `0 < r` strictly smaller than `‖a i - a j‖` for all `j ≠ i`. -/
theorem isSimpleLoopLogContinuation_simpleLoop (a : Fin N → ℂ) (i : Fin N) {r : ℝ} (hr : 0 < r)
    (hdist : ∀ j : Fin N, j ≠ i → r < ‖a i - a j‖) :
    ∃ L_cont : I → Fin N → ℂ → ℂ,
      IsSimpleLoopLogContinuation a i (simpleLoop a i r)
        (localLogBranch a (a i + (r : ℂ))) L_cont := by
  classical
  let z₀ : ℂ := a i + (r : ℂ)
  let w : I → ℂ := fun t ↦ (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hw_norm : ∀ t : I, ‖w t‖ = r := fun t ↦ by
    simp only [w, norm_mul, hr_norm, norm_exp_two_pi_I_mul_real, mul_one]
  have hw_ne : ∀ t : I, w t ≠ 0 := fun t h0 ↦ by
    have := hw_norm t; rw [h0, norm_zero] at this; linarith
  let L_cont : I → Fin N → ℂ → ℂ := fun t j z ↦
    if j = i then
      Complex.log (r : ℂ) + 2 * Real.pi * Complex.I * (t : ℝ) + Complex.log ((z - a i) / w t)
    else
      Complex.log (z₀ - a j) - Complex.log (1 + (r : ℂ) / (a i - a j)) +
        Complex.log (1 + (z - a i) / (a i - a j))
  have hne_agree : ∀ j : Fin N, j ≠ i → L_cont 0 j =ᶠ[𝓝 z₀] localLogBranch a z₀ j := fun j hji ↦ by
    have hij_ne : a i ≠ a j := fun h0 ↦ by
      have := hdist j hji; rw [h0, sub_self, norm_zero] at this; linarith
    let δ : ℝ := min r (‖a i - a j‖ - r)
    have hδ_pos : 0 < δ := lt_min hr (sub_pos.mpr (hdist j hji))
    have hsub_ai : Metric.ball z₀ δ ⊆ Metric.ball (a i) ‖a i - a j‖ := fun z hz ↦ by
      rw [mem_ball_iff_norm] at hz ⊢
      have h1 : ‖z - a i‖ ≤ ‖z - z₀‖ + ‖(r : ℂ)‖ := by
        simpa [z₀, sub_add_eq_sub_sub] using norm_add_le (z - z₀) (r : ℂ)
      linarith [min_le_right r (‖a i - a j‖ - r), hr_norm]
    have hdist_z₀ : δ ≤ ‖z₀ - a j‖ := by
      have h1 : ‖a i - a j‖ ≤ ‖z₀ - a j‖ + ‖(r : ℂ)‖ := by
        simpa [z₀, add_sub_right_comm] using norm_sub_le (z₀ - a j) (r : ℂ)
      linarith [min_le_right r (‖a i - a j‖ - r), hr_norm]
    have hz₀_ne : z₀ ≠ a j := fun h0 ↦ by rw [h0, sub_self, norm_zero] at hdist_z₀; linarith
    have hderiv_diff : ∀ z ∈ Metric.ball z₀ δ,
        HasDerivAt (fun u ↦ L_cont 0 j u - localLogBranch a z₀ j u) 0 z := fun z hz ↦ by
      have hd1 : HasDerivAt (L_cont 0 j) (z - a j)⁻¹ z := by
        have h := (hasDerivAt_log_one_add_div hij_ne (hsub_ai hz)).const_add
          (Complex.log (z₀ - a j) - Complex.log (1 + (r : ℂ) / (a i - a j)))
        rwa [show (fun u ↦ Complex.log (z₀ - a j) - Complex.log (1 + (r : ℂ) / (a i - a j)) +
          Complex.log (1 + (u - a i) / (a i - a j))) = L_cont 0 j from by ext u; simp [L_cont, hji]]
          at h
      have hd2 : HasDerivAt (localLogBranch a z₀ j) (z - a j)⁻¹ z := by
        have h := (hasDerivAt_log_one_add_div hz₀_ne
          (Metric.ball_subset_ball hdist_z₀ hz)).const_add (Complex.log (z₀ - a j))
        rwa [show (fun u ↦ Complex.log (z₀ - a j) + Complex.log (1 + (u - z₀) / (z₀ - a j))) =
          localLogBranch a z₀ j from funext fun u ↦ (localLogBranch_def a z₀ j u).symm] at h
      simpa using hd1.fun_sub hd2
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with z hz
    have hconst := IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
      (convex_ball z₀ δ).isPreconnected
      (fun u hu ↦ (hderiv_diff u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hderiv_diff u hu).deriv) hz (Metric.mem_ball_self hδ_pos)
    exact sub_eq_zero.mp (hconst.trans (by simp [L_cont, hji, localLogBranch_def, z₀]))
  refine ⟨L_cont, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, fun j hji ↦ ?_⟩⟩
  · intro t j hEq
    by_cases hji : j = i
    · subst hji; exact hw_ne t (by simpa [simpleLoop_apply, w] using hEq)
    · have hlt : ‖simpleLoop a i r t - a i‖ < ‖a i - a j‖ := by
        rw [simpleLoop_apply, add_sub_cancel_left]; exact (hw_norm t).symm ▸ hdist j hji
      rw [hEq, norm_sub_rev] at hlt; exact lt_irrefl _ hlt
  · intro j
    by_cases hji : j = i
    · subst hji
      have hderiv_ball : ∀ t : I, ∀ z ∈ Metric.ball (simpleLoop a j r t) r,
          HasDerivAt (L_cont t j) (z - a j)⁻¹ z := fun t z hz ↦ by
        have hz' : z ∈ Metric.ball (a j + w t) ‖w t‖ := by
          rw [hw_norm t]; simpa only [simpleLoop_apply, w] using hz
        simpa [L_cont] using (hasDerivAt_log_div_sub (hw_ne t) hz').const_add
          (Complex.log (r : ℂ) + 2 * Real.pi * Complex.I * (t : ℝ))
      refine ⟨(simpleLoop a j r).continuous.continuousOn, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
      · have hdiff : DifferentiableOn ℂ (L_cont t j) (Metric.ball (simpleLoop a j r t) r) :=
          fun z hz ↦ (hderiv_ball t z hz).differentiableAt.differentiableWithinAt
        exact hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      · rw [nhdsWithin_univ]
        have h1 : ∀ᶠ (u : I) in 𝓝 t, ‖simpleLoop a j r u - simpleLoop a j r t‖ < r / 2 :=
          (((simpleLoop a j r).continuous.tendsto t).eventually
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr)))).mono
            fun _ hu ↦ by rw [← dist_eq_norm]; exact hu
        have h2 : ∀ᶠ (u : I) in 𝓝 t, |(u : ℝ) - (t : ℝ)| < 1 / 4 := by
          have ht0 : ContinuousAt (fun u : I ↦ |(u : ℝ) - (t : ℝ)|) t :=
            (continuous_abs.comp (continuous_subtype_val.sub continuous_const)).continuousAt
          exact ht0.eventually (isOpen_Iio.mem_nhds (by norm_num : |(t : ℝ) - (t : ℝ)| < 1 / 4))
        filter_upwards [h1, h2] with u hu_dist hu_t
        have hsub_t : Metric.ball (simpleLoop a j r u) (r / 2) ⊆
            Metric.ball (simpleLoop a j r t) r := fun z hz ↦ by
          rw [mem_ball_iff_norm] at hz ⊢
          have := norm_add_le (z - simpleLoop a j r u) (simpleLoop a j r u - simpleLoop a j r t)
          rw [sub_add_sub_cancel] at this; linarith
        have hsub_u : Metric.ball (simpleLoop a j r u) (r / 2) ⊆
            Metric.ball (simpleLoop a j r u) r := Metric.ball_subset_ball (half_le_self hr.le)
        have hval_c : L_cont u j (simpleLoop a j r u) - L_cont t j (simpleLoop a j r u) = 0 := by
          simp only [L_cont, ↓reduceIte, simpleLoop_apply, w, add_sub_cancel_left]
          have hdiv_ut : ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (u : ℝ))) /
              ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))) =
              Complex.exp (2 * Real.pi * Complex.I * ((u : ℝ) - (t : ℝ))) := by
            rw [mul_div_mul_left _ _ hr_ne, ← Complex.exp_sub]; congr 1; ring
          rw [div_self (hw_ne u), Complex.log_one, add_zero, hdiv_ut]
          have him : (2 * Real.pi * Complex.I * ((u : ℝ) - (t : ℝ))).im =
              2 * Real.pi * ((u : ℝ) - (t : ℝ)) := by
            rw [show 2 * Real.pi * Complex.I * ((u : ℝ) - (t : ℝ)) =
              ((2 * Real.pi * ((u : ℝ) - (t : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp
          have habs := abs_lt.mp hu_t
          rw [Complex.log_exp (by rw [him]; nlinarith [Real.pi_pos])
            (by rw [him]; nlinarith [Real.pi_pos])]; ring
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr))] with z hz
        have hconst := IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
          (convex_ball _ _).isPreconnected
          (fun y hy ↦ ((hderiv_ball u y (hsub_u hy)).fun_sub
            (hderiv_ball t y (hsub_t hy))).differentiableAt.differentiableWithinAt)
          (fun y hy ↦ by
            simpa using ((hderiv_ball u y (hsub_u hy)).fun_sub (hderiv_ball t y (hsub_t hy))).deriv)
          hz (Metric.mem_ball_self (half_pos hr))
        exact sub_eq_zero.mp (hconst.trans hval_c)
    · have hij_ne : a i ≠ a j := fun h0 ↦ by
        have := hdist j hji; rw [h0, sub_self, norm_zero] at this; linarith
      rw [show (fun t ↦ L_cont t j) = fun _ z ↦ Complex.log (z₀ - a j) -
        Complex.log (1 + (r : ℂ) / (a i - a j)) + Complex.log (1 + (z - a i) / (a i - a j)) from by
        ext t z; simp [L_cont, hji]]
      refine TauCeti.IsAnalyticContinuationAlong.of_differentiableOn Metric.isOpen_ball
        (fun z hz ↦ ((hasDerivAt_log_one_add_div hij_ne hz).const_add _).differentiableAt
          |>.differentiableWithinAt) (simpleLoop a i r).continuous.continuousOn fun t _ ↦ ?_
      rw [mem_ball_iff_norm, simpleLoop_apply, add_sub_cancel_left]
      exact (hw_norm t).symm ▸ hdist j hji
  · intro j; by_cases hji : j = i
    · subst hji; refine Filter.Eventually.of_forall fun z ↦ ?_
      simp only [L_cont, ↓reduceIte, localLogBranch_def, z₀, w, Set.Icc.coe_zero,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, add_zero, add_sub_cancel_left]
      congr 2; field_simp [hr_ne]; ring
    · exact hne_agree j hji
  · intro t j; by_cases hji : j = i
    · subst hji
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
      have hslit : (z - a j) / w t ∈ Complex.slitPlane := by
        rw [show (z - a j) / w t = 1 + (z - simpleLoop a j r t) / w t by
          simp only [simpleLoop_apply, w]; field_simp [hw_ne t]; ring]
        exact TauCeti.one_add_div_mem_slitPlane
          (by simpa [hw_norm t] using mem_ball_iff_norm.mp hz)
      simp only [L_cont, ↓reduceIte, Complex.exp_add, Complex.exp_log hr_ne,
        Complex.exp_log (Complex.slitPlane_ne_zero hslit)]
      dsimp only [w]; field_simp [hr_ne, Complex.exp_ne_zero _]
    · have hij_ne : a i - a j ≠ 0 := fun h0 ↦ by
        have := hdist j hji; rw [h0, norm_zero] at this; linarith
      have ht_mem : simpleLoop a i r t ∈ Metric.ball (a i) ‖a i - a j‖ := by
        rw [mem_ball_iff_norm, simpleLoop_apply, add_sub_cancel_left]
        exact (hw_norm t).symm ▸ hdist j hji
      filter_upwards [Metric.isOpen_ball.mem_nhds ht_mem] with z hz
      have hslit_z := TauCeti.one_add_div_mem_slitPlane (mem_ball_iff_norm.mp hz)
      have hslit_r := TauCeti.one_add_div_mem_slitPlane (hr_norm.symm ▸ hdist j hji)
      have hz₀_eq : (a i - a j) * (1 + (r : ℂ) / (a i - a j)) = z₀ - a j := by
        simp only [z₀]; field_simp [hij_ne]; ring
      have hz₀_ne : z₀ - a j ≠ 0 := hz₀_eq ▸ mul_ne_zero hij_ne (Complex.slitPlane_ne_zero hslit_r)
      simp only [L_cont, hji, ↓reduceIte, Complex.exp_add, Complex.exp_sub,
        Complex.exp_log hz₀_ne, Complex.exp_log (Complex.slitPlane_ne_zero hslit_r),
        Complex.exp_log (Complex.slitPlane_ne_zero hslit_z)]
      rw [show (z₀ - a j) / (1 + (r : ℂ) / (a i - a j)) = a i - a j from by
        rw [← hz₀_eq, mul_div_cancel_right₀ _ (Complex.slitPlane_ne_zero hslit_r)]]
      field_simp [hij_ne]; ring
  · refine Filter.Eventually.of_forall fun z ↦ ?_
    simp only [L_cont, ↓reduceIte, localLogBranch_def, z₀, w, Set.Icc.coe_one, Complex.ofReal_one,
      mul_one, Complex.exp_two_pi_mul_I, add_sub_cancel_left]
    rw [show (z - a i) / (r : ℂ) = 1 + (z - (a i + (r : ℂ))) / (r : ℂ) by
      field_simp [hr_ne]; ring]; ring
  · rw [show L_cont 1 j = L_cont 0 j from by ext z; simp [L_cont, hji]]; exact hne_agree j hji

/-- **Non-vacuity of simple loop analytic continuation**: for any injective `a : Fin N → ℂ` and
`i : Fin N`, taking `z₀ = a i + finiteRadius ha` yields an explicit counterclockwise loop `ρ_i`
around `a i` and analytic continuation `L_cont` of `localLogBranch a z₀`. -/
theorem exists_simpleLoop_and_logContinuation {a : Fin N → ℂ} (ha : Function.Injective a)
    (i : Fin N) :
    ∃ (ρ : Path (a i + (finiteRadius ha : ℂ)) (a i + (finiteRadius ha : ℂ)))
      (L_cont : I → Fin N → ℂ → ℂ),
      IsSimpleLoopLogContinuation a i ρ
        (localLogBranch a (a i + (finiteRadius ha : ℂ))) L_cont := by
  have hr := finiteRadius_pos ha
  obtain ⟨L_cont, hL⟩ := isSimpleLoopLogContinuation_simpleLoop a i hr fun j hji ↦ by
    linarith [two_mul_finiteRadius_lt ha (Ne.symm hji)]
  exact ⟨simpleLoop a i (finiteRadius ha), L_cont, hL⟩

private lemma eventually_all_ne {a : Fin N → ℂ} {i : Fin N} {z₀ : ℂ} {ρ : Path z₀ z₀}
    {L : Fin N → ℂ → ℂ} {L_cont : I → Fin N → ℂ → ℂ}
    (hL : IsSimpleLoopLogContinuation a i ρ L L_cont) :
    ∀ᶠ z in 𝓝 z₀, ∀ j : Fin N, j ≠ i → L_cont 1 j z = L j z :=
  Filter.eventually_all.mpr fun j ↦
    if hji : j = i then Filter.Eventually.of_forall fun _ h ↦ absurd hji h
    else (hL.2.2 j hji).mono fun _ hz _ ↦ hz

/-- Under a simple-loop logarithm continuation around `a i`, `piPow (L_cont t) n m r` analytically
continues `piPow L n m r` along `ρ` and picks up the phase factor `exp (2πi r n / m)`. -/
theorem isAnalyticContinuationAlong_piPow {a : Fin N → ℂ} {i : Fin N} {z₀ : ℂ}
    {ρ : Path z₀ z₀} {L : Fin N → ℂ → ℂ} {L_cont : I → Fin N → ℂ → ℂ}
    (hL : IsSimpleLoopLogContinuation a i ρ L L_cont) (n : ℤ) (m r : ℕ) :
    TauCeti.IsAnalyticContinuationAlong (fun t ↦ piPow (L_cont t) n m r) ρ Set.univ ∧
      piPow (L_cont 0) n m r =ᶠ[𝓝 z₀] piPow L n m r ∧
      piPow (L_cont 1) n m r =ᶠ[𝓝 z₀] fun z ↦
        Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * (n : ℂ) / (m : ℂ))) *
          piPow L n m r z := by
  have hcont_pi :
      TauCeti.IsAnalyticContinuationAlong (fun t ↦ piPow (L_cont t) n m r) ρ Set.univ := by
    have h := isAnalyticContinuationAlong_cexp (isAnalyticContinuationAlong_const_mul
      (((r : ℂ) * (n : ℂ) / (m : ℂ))) (isAnalyticContinuationAlong_sum
        ρ.continuous.continuousOn Finset.univ (fun j t ↦ L_cont t j) (fun j _ ↦ hL.1.2.1 j)))
    rwa [show (fun t z ↦ Complex.exp (((r : ℂ) * (n : ℂ) / (m : ℂ)) * ∑ j, L_cont t j z)) =
      fun t ↦ piPow (L_cont t) n m r from by ext t z; rw [piPow_def]] at h
  refine ⟨hcont_pi, ?_, ?_⟩
  · filter_upwards [Filter.eventually_all.mpr fun j ↦ hL.1.2.2.1 j] with z hz
    simp only [piPow_def]; congr 2; exact Finset.sum_congr rfl fun j _ ↦ hz j
  · filter_upwards [hL.2.1, eventually_all_ne hL] with z hzi hzj
    have hsum : ∑ j : Fin N, L_cont 1 j z = (∑ j : Fin N, L j z) + 2 * Real.pi * Complex.I := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j ↦ L j z) (Finset.mem_univ i), hzi,
        Finset.sum_congr rfl fun j hj ↦ hzj j (Finset.ne_of_mem_erase hj)]; ring
    simp only [piPow_def, hsum, ← Complex.exp_add]; congr 1; ring

/-- Under a simple-loop logarithm continuation around `a i`, `diagonalD (L_cont t) θ n m p` is an
entrywise analytic continuation of `diagonalD L θ n m p` along `ρ`, with monodromy
`monodromyDiag θ n m p i` on the right. -/
theorem isAnalyticContinuationAlong_diagonalD {a : Fin N → ℂ} {i : Fin N} {z₀ : ℂ}
    {ρ : Path z₀ z₀} {L : Fin N → ℂ → ℂ} {L_cont : I → Fin N → ℂ → ℂ}
    (hL : IsSimpleLoopLogContinuation a i ρ L L_cont) (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) :
    (∀ k l : Fin p,
      TauCeti.IsAnalyticContinuationAlong
        (fun t z ↦ diagonalD (L_cont t) θ n m p z k l) ρ Set.univ) ∧
    (diagonalD (L_cont 0) θ n m p =ᶠ[𝓝 z₀] diagonalD L θ n m p) ∧
    (diagonalD (L_cont 1) θ n m p =ᶠ[𝓝 z₀] fun z ↦
      diagonalD L θ n m p z * monodromyDiag θ n m p i) := by
  refine ⟨fun k l ↦ ?_, ?_, ?_⟩
  · by_cases hkl : k = l
    · subst hkl
      simpa only [diagonalD_apply_eq] using isAnalyticContinuationAlong_prod
        ρ.continuous.continuousOn Finset.univ
        (fun j t z ↦ Complex.exp (exponent θ n m k j * L_cont t j z))
        fun j _ ↦ isAnalyticContinuationAlong_cexp
          (isAnalyticContinuationAlong_const_mul (exponent θ n m k j) (hL.1.2.1 j))
    · rw [show (fun t z ↦ diagonalD (L_cont t) θ n m p z k l) = fun _ _ ↦ (0 : ℂ) from by
        ext t z; exact diagonalD_apply_ne _ _ _ _ _ _ hkl]
      exact TauCeti.IsAnalyticContinuationAlong.const ρ.continuous.continuousOn
        fun _ _ ↦ analyticAt_const
  · filter_upwards [Filter.eventually_all.mpr fun j ↦ hL.1.2.2.1 j] with z hz
    ext k l; simp only [diagonalD_apply]; split_ifs
    · exact Finset.prod_congr rfl fun j _ ↦ by rw [hz j]
    · rfl
  · filter_upwards [hL.2.1, eventually_all_ne hL] with z hzi hzj
    ext k l; rw [diagonalD_apply, monodromyDiag_def, Matrix.mul_diagonal, diagonalD_apply]
    split_ifs with hkl
    · subst hkl
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j ↦ Complex.exp (exponent θ n m k j * L j z))
          (Finset.mem_univ i), hzi,
        Finset.prod_congr rfl fun j hj ↦ by rw [hzj j (Finset.ne_of_mem_erase hj)],
        mul_add, Complex.exp_add,
        show Complex.exp (exponent θ n m k i * (2 * Real.pi * Complex.I)) =
          Complex.exp (2 * Real.pi * Complex.I * exponent θ n m k i) by congr 1; ring]; ring
    · simp

end LogContinuation

/-! ### 3. Contour decomposition, `κ_r` transformation law, and Example 8 -/

section ContourDecomposition

variable {m N : ℕ} {a : Fin N → ℂ}

/-- Component 1 (`γ_{r1}`): if `ρ` never meets `zeta '' Γ₁.trace`, then `kappaIntegral` over `Γ₁`
continues trivially (constantly) along `ρ`. -/
theorem isAnalyticContinuationAlong_kappaIntegral_of_avoid (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (n : ℤ) (Γ₁ : ComplexCycle (SuperellipticSurface hm hN ha))
    (hΓ₁ : IsAffineCycle Γ₁) (r : ℕ) {z₀ : ℂ} (ρ : Path z₀ z₀)
    (havoid : ∀ t : I, ρ t ∉ zeta '' Γ₁.trace) :
    TauCeti.IsAnalyticContinuationAlong (fun _ ↦ kappaIntegral hm hN ha n Γ₁ r) ρ Set.univ :=
  TauCeti.IsAnalyticContinuationAlong.const ρ.continuous.continuousOn
    fun t _ ↦ analyticAt_kappaIntegral hm hN ha n Γ₁ hΓ₁ r (havoid t)

/-- Component 2 (`γ_{r2}`): if `∮_{Γ₂} w^{rn}/(ζ - z) dζ = α * Π^{rn/m}` near `z₀`, then
analytically continuing `κ_r(Γ₂)` along `ρ_i` multiplies by `exp (2πi r n / m)` and shifts
`κ_r(Γ₂)` by `-(m / (r * n)) * (α * exp (2πi r n / m) - α) * Π^{rn/m}`. -/
theorem isAnalyticContinuationAlong_kappaIntegral_fiberLoop (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (n : ℤ) (Γ₂ : ComplexCycle (SuperellipticSurface hm hN ha))
    (r : ℕ) {z₀ : ℂ} {i : Fin N} {ρ : Path z₀ z₀} {L : Fin N → ℂ → ℂ}
    {L_cont : I → Fin N → ℂ → ℂ} (hL : IsSimpleLoopLogContinuation a i ρ L L_cont) (α : ℂ)
    (hΓ₂ : (fun z ↦ ComplexCycle.integral (superellipticForm hm hN ha ((r : ℤ) * n) z) Γ₂)
      =ᶠ[𝓝 z₀] fun z ↦ α * piPow L n m r z) :
    let κ₂ : I → ℂ → ℂ := fun t z ↦
      -((m : ℂ) / ((r : ℂ) * (n : ℂ))) * α * piPow (L_cont t) n m r z
    TauCeti.IsAnalyticContinuationAlong κ₂ ρ Set.univ ∧
      κ₂ 0 =ᶠ[𝓝 z₀] kappaIntegral hm hN ha n Γ₂ r ∧
      κ₂ 1 =ᶠ[𝓝 z₀] fun z ↦ kappaIntegral hm hN ha n Γ₂ r z +
        (-((m : ℂ) / ((r : ℂ) * (n : ℂ))) *
          (α * Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * (n : ℂ) / (m : ℂ))) - α)) *
          piPow L n m r z := by
  obtain ⟨hpi_cont, hpi_0, hpi_1⟩ := isAnalyticContinuationAlong_piPow hL n m r
  refine ⟨isAnalyticContinuationAlong_const_mul (-((m : ℂ) / ((r : ℂ) * (n : ℂ))) * α) hpi_cont,
    ?_, ?_⟩
  · filter_upwards [hpi_0, hΓ₂] with z hz0 hzΓ; rw [kappaIntegral_def, hzΓ, hz0]; ring
  · filter_upwards [hpi_1, hΓ₂] with z hz1 hzΓ; rw [kappaIntegral_def, hzΓ, hz1]; ring

/-- **Contour decomposition and `κ_r` transformation law (Eq. `\label{kappa-transformation}`)**:
for `Γ = Γ₁ + Γ₂ + Γ₃`, analytic continuation along `ρ_i` shifts `κ_r` by `c_{ri} * Π^{rn/m}` with
`c_{ri} = -(m / (r * n)) * (c_i + α * exp (2πi r n / m) - α)`, uniquely along `ρ_i`. -/
theorem kappaIntegral_continuation_decomposition (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (n : ℤ)
    (Γ₁ Γ₂ Γ₃ : ComplexCycle (SuperellipticSurface hm hN ha)) (r : ℕ) {z₀ : ℂ} {i : Fin N}
    {ρ : Path z₀ z₀} {L : Fin N → ℂ → ℂ} {L_cont : I → Fin N → ℂ → ℂ}
    (hL : IsSimpleLoopLogContinuation a i ρ L L_cont) (hΓ₁ : IsAffineCycle Γ₁)
    (havoid₁ : ∀ t : I, ρ t ∉ zeta '' Γ₁.trace) (α c_i : ℂ)
    (hΓ₂ : (fun z ↦ ComplexCycle.integral (superellipticForm hm hN ha ((r : ℤ) * n) z) Γ₂)
      =ᶠ[𝓝 z₀] fun z ↦ α * piPow L n m r z)
    (κ₃_cont : I → ℂ → ℂ)
    (hκ₃_cont : TauCeti.IsAnalyticContinuationAlong κ₃_cont ρ Set.univ)
    (hκ₃_0 : κ₃_cont 0 =ᶠ[𝓝 z₀] kappaIntegral hm hN ha n Γ₃ r)
    (hκ₃_1 : κ₃_cont 1 =ᶠ[𝓝 z₀] fun z ↦ kappaIntegral hm hN ha n Γ₃ r z -
      ((m : ℂ) / ((r : ℂ) * (n : ℂ))) * c_i * piPow L n m r z) :
    let c_ri : ℂ := -((m : ℂ) / ((r : ℂ) * (n : ℂ))) *
      (c_i + α * Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * (n : ℂ) / (m : ℂ))) - α)
    (∃ κ_cont : I → ℂ → ℂ,
      TauCeti.IsAnalyticContinuationAlong κ_cont ρ Set.univ ∧
      κ_cont 0 =ᶠ[𝓝 z₀] kappaIntegral hm hN ha n (Γ₁ + Γ₂ + Γ₃) r ∧
      κ_cont 1 =ᶠ[𝓝 z₀] fun z ↦
        kappaIntegral hm hN ha n (Γ₁ + Γ₂ + Γ₃) r z + c_ri * piPow L n m r z) ∧
    (∀ κ_cont' : I → ℂ → ℂ,
      TauCeti.IsAnalyticContinuationAlong κ_cont' ρ Set.univ →
      κ_cont' 0 =ᶠ[𝓝 z₀] kappaIntegral hm hN ha n (Γ₁ + Γ₂ + Γ₃) r →
      κ_cont' 1 =ᶠ[𝓝 z₀] fun z ↦
        kappaIntegral hm hN ha n (Γ₁ + Γ₂ + Γ₃) r z + c_ri * piPow L n m r z) := by
  intro c_ri
  have h1 := isAnalyticContinuationAlong_kappaIntegral_of_avoid hm hN ha n Γ₁ hΓ₁ r ρ havoid₁
  obtain ⟨h2_cont, h2_0, h2_1⟩ :=
    isAnalyticContinuationAlong_kappaIntegral_fiberLoop hm hN ha n Γ₂ r hL α hΓ₂
  let κ_cont : I → ℂ → ℂ := fun t z ↦ kappaIntegral hm hN ha n Γ₁ r z +
    (-((m : ℂ) / ((r : ℂ) * (n : ℂ))) * α * piPow (L_cont t) n m r z) + κ₃_cont t z
  have hcont : TauCeti.IsAnalyticContinuationAlong κ_cont ρ Set.univ :=
    (h1.add h2_cont).add hκ₃_cont
  have h0 : κ_cont 0 =ᶠ[𝓝 z₀] kappaIntegral hm hN ha n (Γ₁ + Γ₂ + Γ₃) r := by
    filter_upwards [h2_0, hκ₃_0] with z hz2 hz3
    dsimp only [κ_cont]; rw [kappaIntegral_add_cycle, kappaIntegral_add_cycle, hz2, hz3]
  have h1_end : κ_cont 1 =ᶠ[𝓝 z₀] fun z ↦
      kappaIntegral hm hN ha n (Γ₁ + Γ₂ + Γ₃) r z + c_ri * piPow L n m r z := by
    filter_upwards [h2_1, hκ₃_1] with z hz2 hz3
    dsimp only [κ_cont, c_ri]; rw [kappaIntegral_add_cycle, kappaIntegral_add_cycle, hz2, hz3]; ring
  refine ⟨⟨κ_cont, hcont, h0, h1_end⟩, fun κ_cont' hcont' h0' ↦ ?_⟩
  have h1_eq := hcont'.eventuallyEq hcont isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ 1)
    (by rw [ρ.source]; exact h0'.trans h0.symm)
  rw [ρ.target] at h1_eq; exact h1_eq.trans h1_end

/-- **Example 8 (`\label{ex_contours}`, Figure `\ref{fig_ex}`)**: for a two-sheeted covering
(`m = 2`) over `z₀ ∉ Set.range a`, there exist distinct fiber points `q₁, q₂` with `w = ±w₀` and
small counterclockwise circles `η₁, η₂` whose `omegaDiff` integrals vanish and whose difference
`Δη = η₁ - η₂` shifts `∮ w^{rn}/(ζ - z₀) dζ` by `2πi (w₀^{rn} - (-w₀)^{rn})` — equal to
`4πi w₀^{rn} ≠ 0` (shifting `κ_r` non-trivially) when `n, r` are odd, and `0` when `r` is even. -/
theorem example_contours_two_sheeted (hN : 0 < N) {a : Fin N → ℂ} (ha : Function.Injective a)
    {z₀ : ℂ} (hz₀ : z₀ ∉ Set.range a) :
    let hm : 0 < 2 := by decide
    ∃ (w₀ : ℂ) (q₁ q₂ : affineSuperelliptic 2 a)
      (η₁ η₂ : ClosedCurve (SuperellipticSurface hm hN ha)),
      w₀ ≠ 0 ∧ w₀ ^ 2 = ∏ i : Fin N, (z₀ - a i) ∧
      q₁ ≠ q₂ ∧ (q₁.1.1 : ℂ) = z₀ ∧ (q₂.1.1 : ℂ) = z₀ ∧
      wFun (affineIncl hm hN ha q₁) = w₀ ∧ wFun (affineIncl hm hN ha q₂) = -w₀ ∧
      IsAffineCurve η₁ ∧ IsAffineCurve η₂ ∧ z₀ ∉ zeta '' η₁.trace ∧ z₀ ∉ zeta '' η₂.trace ∧
      (∀ (j : ℕ) (n : ℤ) (i : Fin N),
        η₁.integral (omegaDiff hm hN ha j n i) = 0 ∧
        η₂.integral (omegaDiff hm hN ha j n i) = 0) ∧
      (∀ k : ℤ,
        η₁.integral (superellipticForm hm hN ha k z₀) = 2 * Real.pi * Complex.I * w₀ ^ k ∧
        η₂.integral (superellipticForm hm hN ha k z₀) = 2 * Real.pi * Complex.I * (-w₀) ^ k) ∧
      (let Δη : ComplexCycle (SuperellipticSurface hm hN ha) :=
          Finsupp.single η₁ 1 - Finsupp.single η₂ 1
       ∀ (A_k : ComplexCycle (SuperellipticSurface hm hN ha)) (r : ℕ) (n : ℤ),
        (∀ i : Fin N, ComplexCycle.integral (omegaDiff hm hN ha r n i) (A_k + Δη) =
          ComplexCycle.integral (omegaDiff hm hN ha r n i) A_k) ∧
        (ComplexCycle.integral (superellipticForm hm hN ha ((r : ℤ) * n) z₀) (A_k + Δη) -
          ComplexCycle.integral (superellipticForm hm hN ha ((r : ℤ) * n) z₀) A_k =
          2 * Real.pi * Complex.I * (w₀ ^ ((r : ℤ) * n) - (-w₀) ^ ((r : ℤ) * n))) ∧
        (Nat.Coprime n.natAbs 2 → r % 2 = 1 →
          ComplexCycle.integral (superellipticForm hm hN ha ((r : ℤ) * n) z₀) (A_k + Δη) -
            ComplexCycle.integral (superellipticForm hm hN ha ((r : ℤ) * n) z₀) A_k =
            4 * Real.pi * Complex.I * w₀ ^ ((r : ℤ) * n) ∧
          kappaIntegral hm hN ha n (A_k + Δη) r z₀ ≠ kappaIntegral hm hN ha n A_k r z₀) ∧
        (r % 2 = 0 →
          kappaIntegral hm hN ha n (A_k + Δη) r z₀ = kappaIntegral hm hN ha n A_k r z₀)) := by
  intro hm
  have hz₀_base : z₀ ∈ superellipticBase a := mem_superellipticBase.mpr hz₀
  let w₀ : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log (∏ i : Fin N, (z₀ - a i)))
  have hw₀_ne : w₀ ≠ 0 := Complex.exp_ne_zero _
  have hw₀_sq : w₀ ^ 2 = ∏ i : Fin N, (z₀ - a i) := by
    dsimp only [w₀]; rw [← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (∏ i : Fin N, (z₀ - a i))) =
        Complex.log (∏ i : Fin N, (z₀ - a i)) by push_cast; ring,
      Complex.exp_log (prod_sub_ne_zero_of_mem_superellipticBase hz₀_base)]
  let q₁ : affineSuperelliptic 2 a := ⟨(⟨z₀, hz₀_base⟩, w₀), by
    rw [mem_affineSuperelliptic]; exact hw₀_sq⟩
  let q₂ : affineSuperelliptic 2 a := ⟨(⟨z₀, hz₀_base⟩, -w₀), by
    rw [mem_affineSuperelliptic, neg_sq]; exact hw₀_sq⟩
  have hq_ne : q₁ ≠ q₂ := fun h ↦ hw₀_ne ((mul_eq_zero.mp (by
    linear_combination congrArg (fun q : affineSuperelliptic 2 a ↦ q.1.2) h :
      (2 : ℂ) * w₀ = 0)).resolve_left (by norm_num))
  obtain ⟨η₁, hη₁_aff, _, hη₁_av, hη₁_om, _, hη₁_res⟩ :=
    exists_smallCircle_affineIncl hm hN ha q₁ (δ := 1) zero_lt_one
  obtain ⟨η₂, hη₂_aff, _, hη₂_av, hη₂_om, _, hη₂_res⟩ :=
    exists_smallCircle_affineIncl hm hN ha q₂ (δ := 1) zero_lt_one
  rw [show (q₁.1.1 : ℂ) = z₀ from rfl] at hη₁_av hη₁_res
  rw [show (q₂.1.1 : ℂ) = z₀ from rfl] at hη₂_av hη₂_res
  rw [wFun_affineIncl q₁] at hη₁_res; rw [wFun_affineIncl q₂] at hη₂_res
  refine ⟨w₀, q₁, q₂, η₁, η₂, hw₀_ne, hw₀_sq, hq_ne, rfl, rfl, wFun_affineIncl q₁,
    wFun_affineIncl q₂, (isAffineCurve_iff η₁).mpr hη₁_aff, (isAffineCurve_iff η₂).mpr hη₂_aff,
    hη₁_av, hη₂_av, fun j n i ↦ by simp_rw [omegaDiff_eq_superellipticForm]; exact
      ⟨hη₁_om _ i, hη₂_om _ i⟩, fun k ↦ ⟨hη₁_res k, hη₂_res k⟩, ?_⟩
  intro Δη A_k r n
  have hΔ_om : ∀ i : Fin N, ComplexCycle.integral (omegaDiff hm hN ha r n i) Δη = 0 := fun i ↦ by
    dsimp only [Δη]; rw [map_sub, ComplexCycle.integral_single, ComplexCycle.integral_single,
      one_mul, one_mul, omegaDiff_eq_superellipticForm, hη₁_om _ i, hη₂_om _ i, sub_self]
  have hΔ_form : ComplexCycle.integral (superellipticForm hm hN ha ((r : ℤ) * n) z₀) Δη =
      2 * Real.pi * Complex.I * (w₀ ^ ((r : ℤ) * n) - (-w₀) ^ ((r : ℤ) * n)) := by
    dsimp only [Δη]; rw [map_sub, ComplexCycle.integral_single, ComplexCycle.integral_single,
      one_mul, one_mul, hη₁_res _, hη₂_res _]; ring
  have hdiff_form : ComplexCycle.integral (superellipticForm hm hN ha ((r : ℤ) * n) z₀) (A_k + Δη) -
      ComplexCycle.integral (superellipticForm hm hN ha ((r : ℤ) * n) z₀) A_k =
      2 * Real.pi * Complex.I * (w₀ ^ ((r : ℤ) * n) - (-w₀) ^ ((r : ℤ) * n)) := by
    rw [map_add, add_sub_cancel_left, hΔ_form]
  refine ⟨fun i ↦ by rw [map_add, hΔ_om i, add_zero], hdiff_form, fun hcop hr_odd ↦ ?_,
    fun hr_even ↦ ?_⟩
  · have hn_odd : Odd n := by
      rw [Int.odd_iff]
      have : ¬ 2 ∣ n.natAbs := fun hd ↦ by
        have hg := Nat.dvd_gcd hd dvd_rfl; rw [hcop.gcd_eq_one] at hg; omega
      omega
    have hrn_odd : Odd ((r : ℤ) * n) := (Int.odd_iff.mpr (by omega)).mul hn_odd
    have h4 : 2 * Real.pi * Complex.I * (w₀ ^ ((r : ℤ) * n) - (-w₀) ^ ((r : ℤ) * n)) =
        4 * Real.pi * Complex.I * w₀ ^ ((r : ℤ) * n) := by
      rw [show (-w₀) ^ ((r : ℤ) * n) = -(w₀ ^ ((r : ℤ) * n)) by
        rw [show -w₀ = (-1 : ℂ) * w₀ by ring, mul_zpow, hrn_odd.neg_one_zpow]; ring]; ring
    refine ⟨hdiff_form.trans h4, fun heq ↦ ?_⟩
    have hΔκ : kappaIntegral hm hN ha n Δη r z₀ = 0 := by
      rw [kappaIntegral_add_cycle] at heq; linear_combination heq
    rw [kappaIntegral_def, hΔ_form, h4] at hΔκ
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (by norm_num) (mul_ne_zero
      (Nat.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr (by rintro rfl; simp at hcop)))))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (zpow_ne_zero _ hw₀_ne)) hΔκ
  · have hrn_even : Even ((r : ℤ) * n) := by
      obtain ⟨k, hk⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
      exact ⟨(k : ℤ) * n, by push_cast [hk]; ring⟩
    have hΔ0 : kappaIntegral hm hN ha n Δη r z₀ = 0 := by
      rw [kappaIntegral_def, hΔ_form,
        show (-w₀) ^ ((r : ℤ) * n) = w₀ ^ ((r : ℤ) * n) by
          rw [show -w₀ = (-1 : ℂ) * w₀ by ring, mul_zpow, hrn_even.neg_one_zpow, one_mul],
        sub_self, mul_zero, mul_zero]
    rw [kappaIntegral_add_cycle, hΔ0, add_zero]

end ContourDecomposition

/-! ### 4. Theorem 9 (`\label{thm_monodromy}`): monodromy of `Φ = M D` -/

section Theorem9

variable {m N : ℕ} {a : Fin N → ℂ}

/-- Analytic continuation family `Φ_cont t z = M(κ_cont t · z) * D(L_cont t, z)`. -/
noncomputable def fuchsianSolutionCont (m p : ℕ) (L_cont : I → Fin N → ℂ → ℂ) (θ : Fin N → ℂ)
    (n : ℤ) (κ_cont : I → ℕ → ℂ → ℂ) (t : I) (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  upperTriangularM p (fun r ↦ κ_cont t r z) * diagonalD (L_cont t) θ n m p z

/-- Unfolding lemma for `fuchsianSolutionCont`. -/
theorem fuchsianSolutionCont_def (m p : ℕ) (L_cont : I → Fin N → ℂ → ℂ) (θ : Fin N → ℂ)
    (n : ℤ) (κ_cont : I → ℕ → ℂ → ℂ) (t : I) (z : ℂ) :
    fuchsianSolutionCont m p L_cont θ n κ_cont t z =
      upperTriangularM p (fun r ↦ κ_cont t r z) * diagonalD (L_cont t) θ n m p z := by rfl

private lemma upperTriangularM_congr_Icc (p : ℕ) {κ₁ κ₂ : ℕ → ℂ}
    (hκ : ∀ r ∈ Finset.Icc 1 (p - 1), κ₁ r = κ₂ r) :
    upperTriangularM p κ₁ = upperTriangularM p κ₂ := by
  ext k l; rw [upperTriangularM_apply, upperTriangularM_apply]
  split_ifs with hkl
  · simp only [partitionWeight_def]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun j hj ↦ by
      rw [hκ j (by rw [Finset.mem_Icc] at hj ⊢; have := l.isLt; omega)]
  · rfl

private lemma isAnalyticContinuationAlong_upperTriangularM (p : ℕ) {z₀ : ℂ} (ρ : Path z₀ z₀)
    (κ_cont : I → ℕ → ℂ → ℂ)
    (hκ : ∀ r ∈ Finset.Icc 1 (p - 1),
      TauCeti.IsAnalyticContinuationAlong (fun t ↦ κ_cont t r) ρ Set.univ) (k l : Fin p) :
    TauCeti.IsAnalyticContinuationAlong
      (fun t z ↦ upperTriangularM p (fun r ↦ κ_cont t r z) k l) ρ Set.univ := by
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · rw [show (fun t z ↦ upperTriangularM p (fun r ↦ κ_cont t r z) k l) =
      fun t z ↦ ∑ q : Nat.Partition ((l : ℕ) - (k : ℕ)),
        ∏ j ∈ Finset.Icc 1 ((l : ℕ) - (k : ℕ)),
          (((q.parts.count j).factorial : ℂ)⁻¹ * (κ_cont t j z) ^ (q.parts.count j)) from by
      ext t z; rw [upperTriangularM_apply_of_gt p _ hkl, partitionWeight_def]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ div_eq_inv_mul _ _]
    exact isAnalyticContinuationAlong_sum ρ.continuous.continuousOn Finset.univ _ fun q _ ↦
      isAnalyticContinuationAlong_prod ρ.continuous.continuousOn _ _ fun j hj ↦
        isAnalyticContinuationAlong_const_mul _
          ((hκ j (by rw [Finset.mem_Icc] at hj ⊢; have := l.isLt; omega)).pow (q.parts.count j))
  · rw [show (fun t z ↦ upperTriangularM p (fun r ↦ κ_cont t r z) k k) = fun _ _ ↦ 1 from by
      ext t z; exact upperTriangularM_apply_diag p _ rfl]
    exact TauCeti.IsAnalyticContinuationAlong.const ρ.continuous.continuousOn
      fun _ _ ↦ analyticAt_const
  · rw [show (fun t z ↦ upperTriangularM p (fun r ↦ κ_cont t r z) k l) = fun _ _ ↦ 0 from by
      ext t z; exact upperTriangularM_apply_of_lt p _ hlk]
    exact TauCeti.IsAnalyticContinuationAlong.const ρ.continuous.continuousOn
      fun _ _ ↦ analyticAt_const

/-- **Theorem 9 (`\label{thm_monodromy}`)**: under `IsSimpleLoopLogContinuation` along `ρ` around
`a i` and Eq. `\label{kappa-transformation}` (`κ_r ↦ κ_r + c r * Π^{rn/m}`),
`Φ_cont = M(κ_cont) D(L_cont)` is an entrywise analytic continuation of `fuchsianSolutionMatrix`
along `ρ` satisfying `Φ_cont 1 =ᶠ[𝓝 z₀] (fun z ↦ Φ z * monodromyMatrix θ n m p c i)` and
`Φ_cont 1 z₀ = Φ z₀ * monodromyMatrix θ n m p c i`. -/
theorem monodromy_fuchsianSolutionMatrix (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (p : ℕ) (θ : Fin N → ℂ) (n : ℤ) {z₀ : ℂ} {i : Fin N} {ρ : Path z₀ z₀}
    {L : Fin N → ℂ → ℂ} {L_cont : I → Fin N → ℂ → ℂ}
    (hL : IsSimpleLoopLogContinuation a i ρ L L_cont)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha)) (κ_cont : I → ℕ → ℂ → ℂ) (c : ℕ → ℂ)
    (hκ_cont : ∀ r ∈ Finset.Icc 1 (p - 1),
      TauCeti.IsAnalyticContinuationAlong (fun t ↦ κ_cont t r) ρ Set.univ)
    (hκ_zero : ∀ r ∈ Finset.Icc 1 (p - 1),
      κ_cont 0 r =ᶠ[𝓝 z₀] kappaIntegral hm hN ha n (γ r) r)
    (hκ_one : ∀ r ∈ Finset.Icc 1 (p - 1),
      κ_cont 1 r =ᶠ[𝓝 z₀] fun z ↦ kappaIntegral hm hN ha n (γ r) r z + c r * piPow L n m r z) :
    let Φ_cont := fuchsianSolutionCont m p L_cont θ n κ_cont
    (∀ k l : Fin p, TauCeti.IsAnalyticContinuationAlong (fun t z ↦ Φ_cont t z k l) ρ Set.univ) ∧
    (Φ_cont 0 =ᶠ[𝓝 z₀] fuchsianSolutionMatrix hm hN ha p L θ n γ) ∧
    (Φ_cont 1 =ᶠ[𝓝 z₀] fun z ↦
      fuchsianSolutionMatrix hm hN ha p L θ n γ z * monodromyMatrix θ n m p c i) ∧
    (Φ_cont 1 z₀ =
      fuchsianSolutionMatrix hm hN ha p L θ n γ z₀ * monodromyMatrix θ n m p c i) := by
  intro Φ_cont
  obtain ⟨hD_cont, hD_0, hD_1⟩ := isAnalyticContinuationAlong_diagonalD hL θ n m p
  have hM_cont := isAnalyticContinuationAlong_upperTriangularM p ρ κ_cont hκ_cont
  have hΦ_cont : ∀ k l : Fin p,
      TauCeti.IsAnalyticContinuationAlong (fun t z ↦ Φ_cont t z k l) ρ Set.univ := fun k l ↦ by
    rw [show (fun t z ↦ Φ_cont t z k l) = fun t z ↦ ∑ s : Fin p,
      upperTriangularM p (fun r ↦ κ_cont t r z) k s * diagonalD (L_cont t) θ n m p z s l from by
      ext t z; dsimp only [Φ_cont]; rw [fuchsianSolutionCont_def, Matrix.mul_apply]]
    exact isAnalyticContinuationAlong_sum ρ.continuous.continuousOn Finset.univ _
      fun s _ ↦ (hM_cont k s).mul (hD_cont s l)
  have hΦ_0 : Φ_cont 0 =ᶠ[𝓝 z₀] fuchsianSolutionMatrix hm hN ha p L θ n γ := by
    filter_upwards [(Finset.eventually_all (Finset.Icc 1 (p - 1))).mpr hκ_zero, hD_0] with z hκz hDz
    dsimp only [Φ_cont]
    rw [fuchsianSolutionCont_def, fuchsianSolutionMatrix_def, hDz, upperTriangularM_congr_Icc p hκz]
  have hΦ_1 : Φ_cont 1 =ᶠ[𝓝 z₀] fun z ↦
      fuchsianSolutionMatrix hm hN ha p L θ n γ z * monodromyMatrix θ n m p c i := by
    filter_upwards [(Finset.eventually_all (Finset.Icc 1 (p - 1))).mpr hκ_one, hD_1] with z hκz hDz
    calc Φ_cont 1 z
        = upperTriangularM p (fun r ↦ κ_cont 1 r z) * diagonalD (L_cont 1) θ n m p z :=
            fuchsianSolutionCont_def m p L_cont θ n κ_cont 1 z
      _ = upperTriangularM p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z +
            c r * piPow L n m r z) * (diagonalD L θ n m p z * monodromyDiag θ n m p i) := by
            rw [upperTriangularM_congr_Icc p hκz, hDz]
      _ = upperTriangularM p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z) *
            (upperTriangularM p (fun r ↦ c r * piPow L n m r z) * diagonalD L θ n m p z) *
            monodromyDiag θ n m p i := by
            rw [← upperTriangularM_mul]; simp only [Matrix.mul_assoc]
      _ = upperTriangularM p (fun r ↦ kappaIntegral hm hN ha n (γ r) r z) *
            (diagonalD L θ n m p z * upperTriangularM p c) * monodromyDiag θ n m p i := by
            rw [show (fun r ↦ c r * piPow L n m r z) = fun r ↦ c r * Complex.exp
              (((n : ℂ) / (m : ℂ)) * ∑ j : Fin N, L j z) ^ r from funext fun r ↦ by
                rw [piPow_eq_pow], upperTriangularM_scale_mul_diagonalD]
      _ = fuchsianSolutionMatrix hm hN ha p L θ n γ z * monodromyMatrix θ n m p c i := by
            rw [fuchsianSolutionMatrix_def, monodromyMatrix_def, monodromyHat_def]
            simp only [Matrix.mul_assoc]
  exact ⟨hΦ_cont, hΦ_0, hΦ_1, hΦ_1.self_of_nhds⟩

/-- Uniqueness form of Theorem 9 (`\label{thm_monodromy}`): ANY entrywise analytic continuation `Ψ`
of `fuchsianSolutionMatrix` along `ρ` satisfies
`Ψ 1 =ᶠ[𝓝 z₀] fun z ↦ Φ z * monodromyMatrix θ n m p c i`. -/
theorem monodromy_of_any_analyticContinuation (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (θ : Fin N → ℂ) (n : ℤ) {z₀ : ℂ} {i : Fin N}
    {ρ : Path z₀ z₀} {L : Fin N → ℂ → ℂ} {L_cont : I → Fin N → ℂ → ℂ}
    (hL : IsSimpleLoopLogContinuation a i ρ L L_cont)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha)) (κ_cont : I → ℕ → ℂ → ℂ) (c : ℕ → ℂ)
    (hκ_cont : ∀ r ∈ Finset.Icc 1 (p - 1),
      TauCeti.IsAnalyticContinuationAlong (fun t ↦ κ_cont t r) ρ Set.univ)
    (hκ_zero : ∀ r ∈ Finset.Icc 1 (p - 1),
      κ_cont 0 r =ᶠ[𝓝 z₀] kappaIntegral hm hN ha n (γ r) r)
    (hκ_one : ∀ r ∈ Finset.Icc 1 (p - 1),
      κ_cont 1 r =ᶠ[𝓝 z₀] fun z ↦ kappaIntegral hm hN ha n (γ r) r z + c r * piPow L n m r z)
    (Ψ : I → ℂ → Matrix (Fin p) (Fin p) ℂ)
    (hΨ_cont : ∀ k l : Fin p,
      TauCeti.IsAnalyticContinuationAlong (fun t z ↦ Ψ t z k l) ρ Set.univ)
    (hΨ_zero : Ψ 0 =ᶠ[𝓝 z₀] fuchsianSolutionMatrix hm hN ha p L θ n γ) :
    Ψ 1 =ᶠ[𝓝 z₀] fun z ↦
      fuchsianSolutionMatrix hm hN ha p L θ n γ z * monodromyMatrix θ n m p c i := by
  obtain ⟨hΦ_cont, hΦ_0, hΦ_1, _⟩ := monodromy_fuchsianSolutionMatrix hm hN ha p θ n hL γ κ_cont c
    hκ_cont hκ_zero hκ_one
  have hentry : ∀ k l : Fin p, (fun z ↦ Ψ 1 z k l) =ᶠ[𝓝 z₀]
      (fun z ↦ fuchsianSolutionCont m p L_cont θ n κ_cont 1 z k l) := fun k l ↦ by
    have h1_kl := (hΨ_cont k l).eventuallyEq (hΦ_cont k l) isPreconnected_univ
      (Set.mem_univ 0) (Set.mem_univ 1) (by
        rw [ρ.source]; filter_upwards [hΨ_zero, hΦ_0] with z h1 h2; rw [h1, h2])
    rwa [ρ.target] at h1_kl
  filter_upwards [Filter.eventually_all.mpr fun k ↦ Filter.eventually_all.mpr fun l ↦ hentry k l,
    hΦ_1] with z hz h1
  rw [← h1]; ext k l; exact hz k l

end Theorem9

/-! ### 5. Preservation of the Fuchsian ODE and isomonodromy -/

section FuchsianAndIsomonodromy

variable {m N p : ℕ} {a : Fin N → ℂ}

/-- Right multiplication of a Fuchsian solution by a constant matrix preserves the Fuchsian ODE. -/
theorem isFuchsianSolution_mul_const (a : Fin N → ℂ) (B : Fin N → Matrix (Fin p) (Fin p) ℂ)
    (U : Set ℂ) (Φ : ℂ → Matrix (Fin p) (Fin p) ℂ) (M : Matrix (Fin p) (Fin p) ℂ)
    (hΦ : IsFuchsianSolution a B U Φ) : IsFuchsianSolution a B U (fun z ↦ Φ z * M) := by
  rw [isFuchsianSolution_iff] at hΦ ⊢
  intro z hz k l
  rw [show (fun w ↦ (Φ w * M) k l) = fun w ↦ ∑ s : Fin p, Φ w k s * M s l from by
    ext w; rw [Matrix.mul_apply], ← Matrix.mul_assoc, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun s _ ↦ (hΦ z hz k s).mul_const (M s l)

/-- Right multiplication of a fundamental Fuchsian solution by an invertible constant matrix is
again a fundamental solution. -/
theorem isFundamentalFuchsianSolution_mul_const (a : Fin N → ℂ)
    (B : Fin N → Matrix (Fin p) (Fin p) ℂ) (U : Set ℂ) (Φ : ℂ → Matrix (Fin p) (Fin p) ℂ)
    (M : Matrix (Fin p) (Fin p) ℂ) (hΦ : IsFundamentalFuchsianSolution a B U Φ) (hM : IsUnit M) :
    IsFundamentalFuchsianSolution a B U (fun z ↦ Φ z * M) := by
  rw [isFundamentalFuchsianSolution_iff] at hΦ ⊢
  exact ⟨isFuchsianSolution_mul_const a B U Φ M hΦ.1, fun z hz ↦ (hΦ.2 z hz).mul hM⟩

/-- **Analytic continuation preserves the Fuchsian ODE**: if `Φ` is a fundamental solution on open
`U ∋ z₀` and `Φ_cont` satisfies Theorem 9 along `ρ`, then `Φ_cont 1` is also a fundamental solution
to the same Fuchsian system on an open neighborhood `V ⊆ U` of `z₀`. -/
theorem isFundamentalFuchsianSolution_monodromy_cont (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (θ : Fin N → ℂ) (n : ℤ) {z₀ : ℂ} {i : Fin N}
    {ρ : Path z₀ z₀} {L : Fin N → ℂ → ℂ} {L_cont : I → Fin N → ℂ → ℂ}
    (hL : IsSimpleLoopLogContinuation a i ρ L L_cont)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha)) (κ_cont : I → ℕ → ℂ → ℂ) (c : ℕ → ℂ)
    (hκ_cont : ∀ r ∈ Finset.Icc 1 (p - 1),
      TauCeti.IsAnalyticContinuationAlong (fun t ↦ κ_cont t r) ρ Set.univ)
    (hκ_zero : ∀ r ∈ Finset.Icc 1 (p - 1),
      κ_cont 0 r =ᶠ[𝓝 z₀] kappaIntegral hm hN ha n (γ r) r)
    (hκ_one : ∀ r ∈ Finset.Icc 1 (p - 1),
      κ_cont 1 r =ᶠ[𝓝 z₀] fun z ↦ kappaIntegral hm hN ha n (γ r) r z + c r * piPow L n m r z)
    {U : Set ℂ} (hU : IsOpen U) (hz₀U : z₀ ∈ U)
    (hΦ : IsFundamentalFuchsianSolution a (schlesingerMatrix hm hN ha p θ n γ) U
      (fuchsianSolutionMatrix hm hN ha p L θ n γ)) :
    ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧ V ⊆ U ∧
      IsFundamentalFuchsianSolution a (schlesingerMatrix hm hN ha p θ n γ) V
        (fuchsianSolutionCont m p L_cont θ n κ_cont 1) := by
  obtain ⟨_, _, hΦ_1, _⟩ := monodromy_fuchsianSolutionMatrix hm hN ha p θ n hL γ κ_cont c
    hκ_cont hκ_zero hκ_one
  have hmul := isFundamentalFuchsianSolution_mul_const a _ U _ _ hΦ
    (isUnit_monodromyMatrix θ n m p c i)
  obtain ⟨W, hW_sub, hW_open, hz₀W⟩ := _root_.eventually_nhds_iff.mp hΦ_1
  refine ⟨U ∩ W, hU.inter hW_open, ⟨hz₀U, hz₀W⟩, Set.inter_subset_left, ?_⟩
  rw [isFundamentalFuchsianSolution_iff, isFuchsianSolution_iff] at hmul ⊢
  refine ⟨fun z hz k l ↦ ?_, fun z hz ↦ by rw [hW_sub z hz.2]; exact hmul.2 z hz.1⟩
  rw [hW_sub z hz.2]
  exact (hmul.1 z hz.1 k l).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hW_open.mem_nhds hz.2) fun w hw ↦ by dsimp only; rw [hW_sub w hw])

/-- **Isomonodromy on `deformBall` (L864–865)**: as `a` varies inside `deformBall`, the deformed
Schlesinger matrices solve the Schlesinger system and, whenever `c` is independent of `a`, the
monodromy matrix `monodromyMatrix θ n m p c i` of the deformed solution `Φ_a` is independent of
`a`. -/
theorem monodromy_isomonodromic_on_deformBall {a₀ : Fin N → ℂ} (hm : 0 < m) (hN : 0 < N)
    (ha₀ : Function.Injective a₀) (p : ℕ) (θ : Fin N → ℂ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha₀))
    (hγ : ∀ r ∈ Finset.Icc 1 (p - 1), IsAffineCycle (γ r)) (i : Fin N) (c : ℕ → ℂ) :
    IsSchlesingerSolution (deformBall hm hN ha₀ p γ hγ)
      (deformedSchlesingerMatrix hm hN ha₀ p γ hγ θ n) ∧
    ∀ a (haD : a ∈ deformBall hm hN ha₀ p γ hγ),
      let ha : Function.Injective a := injective_of_mem_deformBall hm hN ha₀ p γ hγ haD
      let γ_a : ℕ → ComplexCycle (SuperellipticSurface hm hN ha) := fun r ↦
        if hr : r ∈ Finset.Icc 1 (p - 1) then
          deformComplexCycle (γ r) (hγ r hr) ha
            (fun _ hx k ↦ close_of_mem_deformBall hm hN ha₀ p γ hγ haD hr hx k)
        else 0
      deformedSchlesingerMatrix hm hN ha₀ p γ hγ θ n a = schlesingerMatrix hm hN ha p θ n γ_a ∧
      ∀ {z₀ : ℂ} {ρ : Path z₀ z₀} {L : Fin N → ℂ → ℂ} {L_cont : I → Fin N → ℂ → ℂ},
        IsSimpleLoopLogContinuation a i ρ L L_cont → ∀ (κ_cont : I → ℕ → ℂ → ℂ),
        (∀ r ∈ Finset.Icc 1 (p - 1),
          TauCeti.IsAnalyticContinuationAlong (fun t ↦ κ_cont t r) ρ Set.univ) →
        (∀ r ∈ Finset.Icc 1 (p - 1),
          κ_cont 0 r =ᶠ[𝓝 z₀] kappaIntegral hm hN ha n (γ_a r) r) →
        (∀ r ∈ Finset.Icc 1 (p - 1),
          κ_cont 1 r =ᶠ[𝓝 z₀] fun z ↦
            kappaIntegral hm hN ha n (γ_a r) r z + c r * piPow L n m r z) →
        fuchsianSolutionCont m p L_cont θ n κ_cont 1 z₀ =
          fuchsianSolutionMatrix hm hN ha p L θ n γ_a z₀ * monodromyMatrix θ n m p c i := by
  refine ⟨isSchlesingerSolution_deformedSchlesingerMatrix hm hN ha₀ p γ hγ θ n, fun a haD ↦ ?_⟩
  have ha := injective_of_mem_deformBall hm hN ha₀ p γ hγ haD
  refine ⟨deformedSchlesingerMatrix_eq_of_mem hm hN ha₀ p γ hγ θ n haD ha
    (fun r hr x hx k ↦ close_of_mem_deformBall hm hN ha₀ p γ hγ haD hr hx k),
    fun hL κ_cont hκ_c hκ_0 hκ_1 ↦
      (monodromy_fuchsianSolutionMatrix hm hN ha p θ n hL _ κ_cont c hκ_c hκ_0 hκ_1).2.2.2⟩

end FuchsianAndIsomonodromy

/-! ### 6. Non-resonant conjugacy to `exp (2πi B^{(i)})` and `exp (2πi B^{(\infty)})` -/

section NonResonantConjugacy

variable {m N : ℕ} {a : Fin N → ℂ}

private noncomputable def utConjEntry {p : ℕ} (T : Matrix (Fin p) (Fin p) ℂ) (k l : Fin p) : ℂ :=
  if k < l then
    (T l l - T k k)⁻¹ * ∑ r : Fin p,
      if _ : k < r then if _ : r ≤ l then T k r * utConjEntry T r l else 0 else 0
  else if k = l then 1 else 0
termination_by (l : ℕ) - (k : ℕ)
decreasing_by
  have : (k : ℕ) < (r : ℕ) := ‹k < r›; have : (r : ℕ) ≤ (l : ℕ) := ‹r ≤ l›; omega

private lemma utConjEntry_of_lt {p : ℕ} (T : Matrix (Fin p) (Fin p) ℂ) {k l : Fin p} (h : l < k) :
    utConjEntry T k l = 0 := by unfold utConjEntry; simp [not_lt.mpr h.le, ne_of_gt h]

private lemma utConjEntry_diag {p : ℕ} (T : Matrix (Fin p) (Fin p) ℂ) (k : Fin p) :
    utConjEntry T k k = 1 := by unfold utConjEntry; simp

private lemma utConjEntry_of_gt {p : ℕ} (T : Matrix (Fin p) (Fin p) ℂ) {k l : Fin p} (h : k < l) :
    utConjEntry T k l = (T l l - T k k)⁻¹ *
      ∑ r : Fin p, if k < r then if r ≤ l then T k r * utConjEntry T r l else 0 else 0 := by
  conv_lhs => unfold utConjEntry
  simp [h]

/-- Every upper-triangular `p × p` complex matrix `T` with pairwise-distinct diagonal entries is
conjugate by a unipotent upper-triangular matrix `U` to `Matrix.diagonal (fun k ↦ T k k)`. -/
theorem exists_conj_diagonal_of_isUpperTriangular {p : ℕ} (T : Matrix (Fin p) (Fin p) ℂ)
    (hT_ut : T.IsUpperTriangular) (hT_inj : ∀ k l : Fin p, k ≠ l → T k k ≠ T l l) :
    ∃ U : Matrix (Fin p) (Fin p) ℂ, IsUnit U ∧ U.IsUpperUnitriangular ∧
      U * Matrix.diagonal (fun k ↦ T k k) * U⁻¹ = T := by
  let U : Matrix (Fin p) (Fin p) ℂ := Matrix.of (utConjEntry T)
  have hU_unitri : U.IsUpperUnitriangular :=
    (Matrix.isUpperUnitriangular_def U).mpr
      ⟨fun _ _ hlk ↦ utConjEntry_of_lt T hlk, fun k ↦ utConjEntry_diag T k⟩
  have hU_unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr hU_unitri.isUnit_det
  have hcomm : U * Matrix.diagonal (fun k ↦ T k k) = T * U := by
    ext k l; rw [Matrix.mul_diagonal, Matrix.mul_apply]
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · have hsplit : (∑ r : Fin p, T k r * U r l) = T k k * U k l +
          ∑ r : Fin p, if k < r then if r ≤ l then T k r * U r l else 0 else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; congr 1
        rw [← Finset.add_sum_erase _ (fun r ↦ if k < r then if r ≤ l then T k r * U r l else 0
          else 0) (Finset.mem_univ k)]
        simp only [lt_irrefl, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hr) with hlt | hgt
        · simp [not_lt.mpr hlt.le, hT_ut hlt]
        · simp only [hgt, ↓reduceIte]; split_ifs with hrl
          · rfl
          · simp [U, utConjEntry_of_lt T (lt_of_not_ge hrl)]
      rw [hsplit]
      have hmul : (T l l - T k k) * U k l =
          ∑ r : Fin p, if k < r then if r ≤ l then T k r * U r l else 0 else 0 := by
        rw [show U k l = (T l l - T k k)⁻¹ * ∑ r : Fin p,
            if k < r then if r ≤ l then T k r * U r l else 0 else 0 from by
              simpa [U] using utConjEntry_of_gt T hkl,
          mul_inv_cancel_left₀ (sub_ne_zero.mpr (hT_inj l k (ne_of_gt hkl)))]
      linear_combination hmul
    · rw [show U k k = 1 from utConjEntry_diag T k, one_mul, Finset.sum_eq_single k]
      · rw [show U k k = 1 from utConjEntry_diag T k, mul_one]
      · intro r _ hrk; rcases lt_or_gt_of_ne hrk with hlt | hgt
        · rw [hT_ut hlt, zero_mul]
        · rw [show U r k = 0 from utConjEntry_of_lt T hgt, mul_zero]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    · rw [show U k l = 0 from utConjEntry_of_lt T hlk, zero_mul]; symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rcases lt_or_ge r k with hrk | hkr
      · rw [hT_ut hrk, zero_mul]
      · rw [show U r l = 0 from utConjEntry_of_lt T (lt_of_lt_of_le hlk hkr), mul_zero]
  refine ⟨U, hU_unit, hU_unitri, ?_⟩
  rw [hcomm, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hU_unit), Matrix.mul_one]

private lemma exp_diagonal_complex {p : ℕ} (v : Fin p → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun k ↦ Complex.exp (v k)) := by
  have hdiag : (Matrix.diagonal v).IsUpperTriangular :=
    fun _ _ h ↦ Matrix.diagonal_apply_ne v (ne_of_gt h)
  ext k l; by_cases hkl : k = l
  · subst hkl
    rw [hdiag.exp_apply_diag k, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      Complex.exp_eq_exp_ℂ]
  · rw [Matrix.exp_diagonal, Matrix.diagonal_apply_ne _ hkl, Matrix.diagonal_apply_ne _ hkl]

/-- Sufficient arithmetic condition for non-resonant exponents at `a i`: if `Nat.Coprime n.natAbs m`
and `p ≤ m`, then `exp (2πi β_k^{(i)})` are pairwise distinct for `k : Fin p`. -/
theorem nonresonant_of_coprime_of_le (θ : Fin N → ℂ) {n : ℤ} {m p : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime n.natAbs m) (hpm : p ≤ m) (i : Fin N) :
    ∀ k l : Fin p, k ≠ l →
      Complex.exp (2 * Real.pi * Complex.I * exponent θ n m k i) ≠
        Complex.exp (2 * Real.pi * Complex.I * exponent θ n m l i) := by
  intro k l hkl heq
  obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hsub_eq : exponent θ n m k i - exponent θ n m l i = (q : ℂ) :=
    mul_left_cancel₀ h2pi_ne (by linear_combination hq)
  rw [exponent_sub_succ] at hsub_eq
  have hmulC : (((l : ℤ) - (k : ℤ) : ℤ) : ℂ) * (n : ℂ) = (q : ℂ) * (m : ℂ) := by
    have h1 := congrArg (· * (m : ℂ)) hsub_eq
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')] at h1
    simpa only [Int.cast_sub, Int.cast_natCast] using h1
  have hmulZ : ((l : ℤ) - (k : ℤ)) * n = q * (m : ℤ) := by exact_mod_cast hmulC
  have hdvdN : m ∣ ((l : ℤ) - (k : ℤ)).natAbs * n.natAbs := by
    simpa [Int.natAbs_mul] using
      Int.natAbs_dvd_natAbs.mpr (⟨q, by linarith⟩ : (m : ℤ) ∣ ((l : ℤ) - (k : ℤ)) * n)
  have hle : m ≤ ((l : ℤ) - (k : ℤ)).natAbs := Nat.le_of_dvd
    (Int.natAbs_pos.mpr (sub_ne_zero.mpr fun h ↦ hkl (Fin.ext (by omega)).symm))
    (hcop.symm.dvd_of_dvd_mul_right hdvdN)
  have hk := k.isLt; have hl := l.isLt; omega

/-- Under non-resonant exponents at `a i`, `monodromyMatrix` is conjugate to `monodromyDiag`. -/
theorem monodromyMatrix_conj_monodromyDiag (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ) (c : ℕ → ℂ)
    (i : Fin N)
    (hnonres : ∀ k l : Fin p, k ≠ l →
      Complex.exp (2 * Real.pi * Complex.I * exponent θ n m k i) ≠
        Complex.exp (2 * Real.pi * Complex.I * exponent θ n m l i)) :
    ∃ U : Matrix (Fin p) (Fin p) ℂ, IsUnit U ∧
      U * monodromyDiag θ n m p i * U⁻¹ = monodromyMatrix θ n m p c i := by
  obtain ⟨U, hU, _, hconj⟩ := exists_conj_diagonal_of_isUpperTriangular
    (monodromyMatrix θ n m p c i) (isUpperTriangular_monodromyMatrix θ n m p c i)
    (fun k l hkl ↦ by simpa only [monodromyMatrix_apply_diag] using hnonres k l hkl)
  exact ⟨U, hU, by simpa only [monodromyMatrix_apply_diag, monodromyDiag_def] using hconj⟩

/-- Under non-resonant exponents at `a i`, `NormedSpace.exp ((2πi) • B^{(i)})` is conjugate to
`monodromyDiag`. -/
theorem exp_schlesingerMatrix_conj_monodromyDiag (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (θ : Fin N → ℂ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha)) (i : Fin N)
    (hnonres : ∀ k l : Fin p, k ≠ l →
      Complex.exp (2 * Real.pi * Complex.I * exponent θ n m k i) ≠
        Complex.exp (2 * Real.pi * Complex.I * exponent θ n m l i)) :
    ∃ U : Matrix (Fin p) (Fin p) ℂ, IsUnit U ∧
      U * monodromyDiag θ n m p i * U⁻¹ =
        NormedSpace.exp ((2 * Real.pi * Complex.I) • schlesingerMatrix hm hN ha p θ n γ i) := by
  obtain ⟨U, hU, _, hconj⟩ := exists_conj_diagonal_of_isUpperTriangular
    (schlesingerMatrix hm hN ha p θ n γ i)
    (fun _ _ h ↦ schlesingerMatrix_apply_of_lt hm hN ha p θ n γ i h)
    (fun k l hkl heq ↦ by
      rw [schlesingerMatrix_apply_diag _ _ _ _ _ _ _ _ rfl,
        schlesingerMatrix_apply_diag _ _ _ _ _ _ _ _ rfl] at heq
      exact hnonres k l hkl (by rw [heq]))
  refine ⟨U, hU, ?_⟩
  have hsmul : (2 * Real.pi * Complex.I) • schlesingerMatrix hm hN ha p θ n γ i =
      U * Matrix.diagonal (fun k : Fin p ↦ 2 * Real.pi * Complex.I * exponent θ n m k i) * U⁻¹ := by
    rw [← hconj, ← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2; ext k l
    rw [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hkl
    · subst hkl; rw [schlesingerMatrix_apply_diag _ _ _ _ _ _ _ _ rfl]
    · simp
  rw [hsmul, Matrix.exp_conj U _ hU, exp_diagonal_complex, monodromyDiag_def]

/-- **Non-resonant conjugacy to `exp (2πi B^{(i)})` (Section 4, L865)**: whenever the exponents at
`a i` are non-resonant (e.g. `Nat.Coprime n.natAbs m` and `p ≤ m`), `monodromyMatrix` is conjugate
to `NormedSpace.exp ((2 * Real.pi * Complex.I) • schlesingerMatrix hm hN ha p θ n γ i)`. -/
theorem monodromyMatrix_conj_exp_schlesingerMatrix (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (θ : Fin N → ℂ) (n : ℤ)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha)) (c : ℕ → ℂ) (i : Fin N)
    (hnonres : ∀ k l : Fin p, k ≠ l →
      Complex.exp (2 * Real.pi * Complex.I * exponent θ n m k i) ≠
        Complex.exp (2 * Real.pi * Complex.I * exponent θ n m l i)) :
    ∃ P : Matrix (Fin p) (Fin p) ℂ, IsUnit P ∧
      P * NormedSpace.exp ((2 * Real.pi * Complex.I) • schlesingerMatrix hm hN ha p θ n γ i) *
        P⁻¹ = monodromyMatrix θ n m p c i := by
  obtain ⟨U₁, hU₁, hconj₁⟩ := exp_schlesingerMatrix_conj_monodromyDiag hm hN ha p θ n γ i hnonres
  obtain ⟨U₂, hU₂, hconj₂⟩ := monodromyMatrix_conj_monodromyDiag θ n m p c i hnonres
  have hU₁_det : IsUnit U₁.det := (Matrix.isUnit_iff_isUnit_det U₁).mp hU₁
  have hU₂_det : IsUnit U₂.det := (Matrix.isUnit_iff_isUnit_det U₂).mp hU₂
  have hP_inv : (U₂ * U₁⁻¹)⁻¹ = U₁ * U₂⁻¹ := Matrix.inv_eq_right_inv (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U₁⁻¹, Matrix.nonsing_inv_mul U₁ hU₁_det,
      Matrix.one_mul, Matrix.mul_nonsing_inv U₂ hU₂_det])
  refine ⟨U₂ * U₁⁻¹, hU₂.mul (Matrix.isUnit_nonsing_inv_iff.mpr hU₁), ?_⟩
  rw [← hconj₁, hP_inv]
  calc (U₂ * U₁⁻¹) * (U₁ * monodromyDiag θ n m p i * U₁⁻¹) * (U₁ * U₂⁻¹)
      = U₂ * ((U₁⁻¹ * U₁) * monodromyDiag θ n m p i * (U₁⁻¹ * U₁)) * U₂⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = monodromyMatrix θ n m p c i := by
          rw [Matrix.nonsing_inv_mul U₁ hU₁_det, Matrix.one_mul, Matrix.mul_one, hconj₂]

/-- Explicit diagonal formula for `exp (2πi B^{(\infty)})`, where `B^{(\infty)} = -∑_i B^{(i)}`
(Section 4, L866). -/
theorem exp_neg_sum_schlesingerMatrix_eq_diagonal (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (θ : Fin N → ℂ) {n : ℤ} (hn : n ≠ 0)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha))
    (hγ : ∀ r ∈ Finset.Icc 1 (p - 1), IsAffineCycle (γ r)) :
    NormedSpace.exp
        ((2 * Real.pi * Complex.I) • -(∑ i : Fin N, schlesingerMatrix hm hN ha p θ n γ i)) =
      Matrix.diagonal fun k : Fin p ↦
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ i : Fin N, exponent θ n m k i)) := by
  rw [neg_sum_schlesingerMatrix_eq_diagonal hm hN ha p θ hn γ hγ,
    show (2 * Real.pi * Complex.I) •
        (Matrix.diagonal fun k : Fin p ↦ -(∑ i : Fin N, exponent θ n m k i)) =
      Matrix.diagonal fun k : Fin p ↦
        -(2 * Real.pi * Complex.I * ∑ i : Fin N, exponent θ n m k i) from by
      ext k l; rw [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> ring, exp_diagonal_complex]

private lemma list_prod_isUpperTriangular {p : ℕ} (L : List (Matrix (Fin p) (Fin p) ℂ))
    (hL : ∀ A ∈ L, A.IsUpperTriangular) :
    L.prod.IsUpperTriangular ∧ ∀ k : Fin p, L.prod k k = (L.map (fun A ↦ A k k)).prod := by
  induction L with
  | nil => exact ⟨fun k l h ↦ by
      have hlt : l < k := h
      rw [List.prod_nil, Matrix.one_apply_ne (ne_of_gt hlt)], fun _ ↦ by simp⟩
  | cons A As ih =>
    have hA : A.IsUpperTriangular := hL A List.mem_cons_self
    obtain ⟨hAs_ut, hAs_diag⟩ := ih fun B hB ↦ hL B (List.mem_cons_of_mem A hB)
    refine ⟨fun k l hlk ↦ ?_, fun k ↦ by
      rw [List.prod_cons, List.map_cons, List.prod_cons,
        Matrix.mul_apply_diag_of_isUpperTriangular hA hAs_ut k, hAs_diag k]⟩
    rw [List.prod_cons, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rcases lt_or_ge r k with hrk | hkr
    · rw [hA hrk, zero_mul]
    · rw [hAs_ut (lt_of_lt_of_le hlk hkr), mul_zero]

/-- Any ordered product `M_prod` of the monodromy matrices `M_i` (`i ∈ l`, where `l` is a
permutation of `Fin N`) is upper-triangular, invertible, and has diagonal entries
`exp (2πi ∑_i β_k^{(i)})`. -/
theorem monodromyMatrix_list_prod_isUpperTriangular_and_diag (θ : Fin N → ℂ) (n : ℤ) (m p : ℕ)
    (c : Fin N → ℕ → ℂ) (l : List (Fin N)) (hl : l.Perm (List.finRange N)) :
    let M_prod := (l.map fun i ↦ monodromyMatrix θ n m p (c i) i).prod
    M_prod.IsUpperTriangular ∧ IsUnit M_prod ∧
    ∀ k : Fin p, M_prod k k =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin N, exponent θ n m k i) := by
  intro M_prod
  obtain ⟨hut, hdiag⟩ := list_prod_isUpperTriangular
    (l.map fun i ↦ monodromyMatrix θ n m p (c i) i) (fun A hA ↦ by
      rw [List.mem_map] at hA; rcases hA with ⟨i, _, rfl⟩
      exact isUpperTriangular_monodromyMatrix θ n m p (c i) i)
  have hunit : IsUnit M_prod := by
    have hprod_unit : ∀ (L : List (Matrix (Fin p) (Fin p) ℂ)),
        (∀ A ∈ L, IsUnit A) → IsUnit L.prod := fun L hL ↦ by
      induction L with
      | nil => simp
      | cons A As ih =>
        rw [List.prod_cons]
        exact (hL A List.mem_cons_self).mul (ih fun B hB ↦ hL B (List.mem_cons_of_mem A hB))
    exact hprod_unit _ fun A hA ↦ by
      rw [List.mem_map] at hA; rcases hA with ⟨i, _, rfl⟩
      exact isUnit_monodromyMatrix θ n m p (c i) i
  refine ⟨hut, hunit, fun k ↦ ?_⟩
  dsimp only [M_prod]; rw [hdiag k, List.map_map]
  rw [show ((fun A : Matrix (Fin p) (Fin p) ℂ ↦ A k k) ∘ fun i ↦ monodromyMatrix θ n m p (c i) i) =
    fun i ↦ Complex.exp (2 * Real.pi * Complex.I * exponent θ n m k i) from
    funext fun i ↦ monodromyMatrix_apply_diag θ n m p (c i) i k, (hl.map _).prod_eq]
  rw [show (List.map (fun i : Fin N ↦
      Complex.exp (2 * Real.pi * Complex.I * exponent θ n m k i)) (List.finRange N)).prod =
      ∏ i : Fin N, Complex.exp (2 * Real.pi * Complex.I * exponent θ n m k i) from by
    rw [← List.prod_toFinset _ (List.nodup_finRange N)]; congr 1; ext i; simp,
    ← Complex.exp_sum, Finset.mul_sum]

/-- **Monodromy at infinity `M_∞ = (∏_i M_i)⁻¹` (Section 4, L866)**: whenever the exponents at
infinity are non-resonant (`exp (2πi ∑_i β_k^{(i)})` pairwise distinct), for any ordering `l` of
`Fin N` the inverse product `M_∞ = (∏_{i ∈ l} M_i)⁻¹` is conjugate to
`NormedSpace.exp ((2πi) • B^{(\infty)})` with `B^{(\infty)} = -∑_i B^{(i)}`. -/
theorem monodromyMatrix_infty_conj_exp_neg_sum (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (θ : Fin N → ℂ) {n : ℤ} (hn : n ≠ 0)
    (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha))
    (hγ : ∀ r ∈ Finset.Icc 1 (p - 1), IsAffineCycle (γ r)) (c : Fin N → ℕ → ℂ)
    (l : List (Fin N)) (hl : l.Perm (List.finRange N))
    (hnonres_inf : ∀ k l' : Fin p, k ≠ l' →
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin N, exponent θ n m k i) ≠
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin N, exponent θ n m l' i)) :
    let M_infty := ((l.map fun i ↦ monodromyMatrix θ n m p (c i) i).prod)⁻¹
    ∃ U : Matrix (Fin p) (Fin p) ℂ, IsUnit U ∧
      U * NormedSpace.exp
          ((2 * Real.pi * Complex.I) • -(∑ i : Fin N, schlesingerMatrix hm hN ha p θ n γ i)) *
        U⁻¹ = M_infty := by
  intro M_infty
  obtain ⟨hut, _, hdiag⟩ := monodromyMatrix_list_prod_isUpperTriangular_and_diag θ n m p c l hl
  obtain ⟨U, hU, _, hconj⟩ := exists_conj_diagonal_of_isUpperTriangular
    (l.map fun i ↦ monodromyMatrix θ n m p (c i) i).prod hut
    (fun k l' hkl ↦ by rw [hdiag k, hdiag l']; exact hnonres_inf k l' hkl)
  have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  refine ⟨U, hU, ?_⟩
  rw [exp_neg_sum_schlesingerMatrix_eq_diagonal hm hN ha p θ hn γ hγ]
  dsimp only [M_infty]; symm; refine Matrix.inv_eq_right_inv ?_; rw [← hconj]
  let D₁ := Matrix.diagonal fun k : Fin p ↦ (l.map fun i ↦ monodromyMatrix θ n m p (c i) i).prod k k
  let D₂ := Matrix.diagonal fun k : Fin p ↦
    Complex.exp (-(2 * Real.pi * Complex.I * ∑ i : Fin N, exponent θ n m k i))
  have hD_inv : D₁ * D₂ = 1 := by
    dsimp only [D₁, D₂]; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext k; rw [hdiag k, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc (U * D₁ * U⁻¹) * (U * D₂ * U⁻¹)
      = U * (D₁ * (U⁻¹ * U) * D₂) * U⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.nonsing_inv_mul U hU_det, Matrix.mul_one, hD_inv, Matrix.mul_one,
            Matrix.mul_nonsing_inv U hU_det]

end NonResonantConjugacy

/-! ### 7. Joint non-vacuity witness for Theorem 9 -/

section NonVacuity

/-- **Concrete joint non-vacuity witness for Theorem 9 (`\label{thm_monodromy}`)**: for `m = 2`,
`N = 2`, `p = 3`, `a = ![0, 1]`, `n = 1`, `θ = ![1 / 4, 1 / 4]`, ALL hypotheses of Theorem 9 hold
simultaneously on a fundamental Fuchsian solution `Φ` over `Metric.ball z₀ ρ₀`, with
`Φ_cont 1 z₀ = Φ z₀ * monodromyMatrix θ 1 2 3 c 0` and genuinely non-diagonal monodromy
(`monodromyMatrix θ 1 2 3 c 0 0 1 ≠ 0`). -/
theorem monodromy_theorem_nonvacuity_witness :
    let m : ℕ := 2; let N : ℕ := 2; let p : ℕ := 3
    let a : Fin 2 → ℂ := ![0, 1]; let θ : Fin 2 → ℂ := ![1 / 4, 1 / 4]; let n : ℤ := 1
    let hm : 0 < m := by decide
    let hN : 0 < N := by decide
    let ha : Function.Injective a := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> simp [a] at hxy ⊢
    let z₀ : ℂ := a 0 + (finiteRadius ha : ℂ)
    ∃ (ρ : Path z₀ z₀) (L_cont : I → Fin 2 → ℂ → ℂ)
      (γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha))
      (κ_cont : I → ℕ → ℂ → ℂ) (c : ℕ → ℂ) (ρ₀ : ℝ),
      0 < ρ₀ ∧ IsSimpleLoopLogContinuation a 0 ρ (localLogBranch a z₀) L_cont ∧
      (∀ r ∈ Finset.Icc 1 (p - 1), IsAffineCycle (γ r)) ∧
      (∀ r ∈ Finset.Icc 1 (p - 1),
        TauCeti.IsAnalyticContinuationAlong (fun t ↦ κ_cont t r) ρ Set.univ) ∧
      (∀ r ∈ Finset.Icc 1 (p - 1),
        κ_cont 0 r =ᶠ[𝓝 z₀] kappaIntegral hm hN ha n (γ r) r) ∧
      (∀ r ∈ Finset.Icc 1 (p - 1),
        κ_cont 1 r =ᶠ[𝓝 z₀] fun z ↦
          kappaIntegral hm hN ha n (γ r) r z + c r * piPow (localLogBranch a z₀) n m r z) ∧
      IsFundamentalFuchsianSolution a (schlesingerMatrix hm hN ha p θ n γ) (Metric.ball z₀ ρ₀)
        (fuchsianSolutionMatrix hm hN ha p (localLogBranch a z₀) θ n γ) ∧
      fuchsianSolutionCont m p L_cont θ n κ_cont 1 z₀ =
        fuchsianSolutionMatrix hm hN ha p (localLogBranch a z₀) θ n γ z₀ *
          monodromyMatrix θ n m p c 0 ∧
      monodromyMatrix θ n m p c 0 0 1 ≠ 0 := by
  intro m N p a θ n hm hN ha z₀
  obtain ⟨ρ, L_cont, hL_cont⟩ := exists_simpleLoop_and_logContinuation ha 0
  have hr_pos : 0 < finiteRadius ha := finiteRadius_pos ha
  have hr_norm : ‖(finiteRadius ha : ℂ)‖ = finiteRadius ha := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  have hdist : ∀ j : Fin 2, finiteRadius ha ≤ ‖z₀ - a j‖ := fun j ↦ by
    fin_cases j
    · change finiteRadius ha ≤ ‖z₀ - a 0‖; simp [z₀, le_abs_self]
    · change finiteRadius ha ≤ ‖z₀ - a 1‖
      have h1 : ‖a 0 - a 1‖ ≤ ‖z₀ - a 1‖ + ‖(finiteRadius ha : ℂ)‖ := by
        simpa [z₀, add_sub_right_comm] using norm_sub_le (z₀ - a 1) (finiteRadius ha : ℂ)
      linarith [two_mul_finiteRadius_lt ha (by decide : (0 : Fin 2) ≠ 1), hr_norm]
  have hL_branch := isLogBranchOn_localLogBranch hr_pos hdist
  have hL_iff := (isLogBranchOn_iff a _ _).mp hL_branch
  have hz₀_base : z₀ ∈ superellipticBase a := mem_superellipticBase.mpr fun ⟨j, hj⟩ ↦
    hL_iff.1 z₀ (Metric.mem_ball_self hr_pos) j hj.symm
  let w₀ : ℂ := Complex.exp ((1 / 2 : ℂ) * ∑ j : Fin 2, localLogBranch a z₀ j z₀)
  let q₀ : affineSuperelliptic 2 a := ⟨(⟨z₀, hz₀_base⟩, w₀), by
    rw [mem_affineSuperelliptic]; dsimp only [w₀]; rw [← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * ∑ j : Fin 2, localLogBranch a z₀ j z₀) =
        ∑ j : Fin 2, localLogBranch a z₀ j z₀ by push_cast; ring, Complex.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ hL_iff.2.2 j z₀ (Metric.mem_ball_self hr_pos)⟩
  obtain ⟨ρ₀, hρ₀_pos, hball_sub, Γ, ζ_root, hΓ_aff, hΓ_avoid, hζ_pow, _, _, hκ_eq, _, _⟩ :=
    example_residues_case2 hm hN ha p θ (by decide : n ≠ 0) Metric.isOpen_ball
      (Metric.mem_ball_self hr_pos) (localLogBranch a z₀) hL_branch
      (fun _ : Fin 1 ↦ q₀) (Function.injective_of_subsingleton _) (fun _ ↦ rfl)
  let α : ℕ → ℂ := fun r ↦
    -((m : ℂ) / ((r : ℂ) * (n : ℂ))) * (2 * Real.pi * Complex.I) * (ζ_root 0 ^ ((r : ℤ) * n))
  let κ_cont : I → ℕ → ℂ → ℂ := fun t r z ↦ α r * piPow (L_cont t) n m r z
  let c : ℕ → ℂ := fun r ↦
    α r * (Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * (n : ℂ) / (m : ℂ))) - 1)
  have hκ_c : ∀ r ∈ Finset.Icc 1 (p - 1),
      TauCeti.IsAnalyticContinuationAlong (fun t ↦ κ_cont t r) ρ Set.univ := fun r _ ↦
    isAnalyticContinuationAlong_const_mul (α r) (isAnalyticContinuationAlong_piPow hL_cont n m r).1
  have hκ_0 : ∀ r ∈ Finset.Icc 1 (p - 1),
      κ_cont 0 r =ᶠ[𝓝 z₀] kappaIntegral hm hN ha n Γ r := fun r _ ↦ by
    filter_upwards [(isAnalyticContinuationAlong_piPow hL_cont n m r).2.1,
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ₀_pos)] with z hz0 hzb
    dsimp only [κ_cont, α]; rw [hz0, piPow_eq_pow, hκ_eq z hzb r]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; rfl
  have hκ_1 : ∀ r ∈ Finset.Icc 1 (p - 1),
      κ_cont 1 r =ᶠ[𝓝 z₀] fun z ↦
        kappaIntegral hm hN ha n Γ r z + c r * piPow (localLogBranch a z₀) n m r z := fun r _ ↦ by
    filter_upwards [(isAnalyticContinuationAlong_piPow hL_cont n m r).2.2,
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ₀_pos)] with z hz1 hzb
    dsimp only [κ_cont, c, α]; rw [hz1, hκ_eq z hzb r, ← piPow_eq_pow]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; ring
  have hc1_ne : c 1 ≠ 0 := by
    have hζ_ne : ζ_root 0 ≠ 0 := fun h0 ↦ by
      have hsq := hζ_pow 0; rw [h0] at hsq; norm_num [m] at hsq
    dsimp only [c, α]
    rw [show Complex.exp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) * (n : ℂ) / (m : ℂ))) = -1 by
      rw [show 2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) * (n : ℂ) / (m : ℂ)) =
        Real.pi * Complex.I by simp [m, n]; ring, Complex.exp_pi_mul_I]]
    simp only [Nat.cast_one, Int.cast_one, zpow_one, one_mul, m, n]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)) hζ_ne) (by norm_num)
  refine ⟨ρ, L_cont, fun _ ↦ Γ, κ_cont, c, ρ₀, hρ₀_pos, hL_cont, fun _ _ ↦ hΓ_aff, hκ_c, hκ_0,
    hκ_1, isFundamentalFuchsianSolution_fuchsianSolutionMatrix hm hN ha p θ (by decide : n ≠ 0)
      (fun _ ↦ Γ) (fun _ _ ↦ hΓ_aff) (Metric.ball z₀ ρ₀) (localLogBranch a z₀)
      (hL_branch.mono hball_sub) (fun z hz _ _ ↦ hΓ_avoid z hz),
    (monodromy_fuchsianSolutionMatrix hm hN ha p θ n hL_cont (fun _ ↦ Γ) κ_cont c
      hκ_c hκ_0 hκ_1).2.2.2, ?_⟩
  rw [monodromyMatrix_apply_of_gt θ n m p c 0 (by decide : (0 : Fin 3) < 1),
    show ((1 : Fin 3) : ℕ) - ((0 : Fin 3) : ℕ) = 1 from rfl, partitionWeight_one]
  exact mul_ne_zero hc1_ne (Complex.exp_ne_zero _)

end NonVacuity

end Papers.arxiv_2507_10692

end
