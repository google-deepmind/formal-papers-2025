module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alisson Tezzin, Bárbara Amaral, Jonte R.
   Hance, "Sufficiency of the counterfactual account of Lüders' rule to rule out ontological
   models of quantum mechanics", arXiv:2502.15615 (v3), https://arxiv.org/abs/2502.15615v3, DOI:
   https://doi.org/10.1103/65zd-1lys. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
public import TauCeti.Analysis.Normed.Operator.FiniteDimensional

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Finite-Dimensional Quantum Systems, Spectra, Functional Calculus, and Born Rule

Formalization of Section 2 of Tezzin, Amaral, and Hance (*Phys. Rev. A* 112, 052208,
`arXiv:2502.15615v3`). Observables are modeled as `selfAdjoint (H →L[ℂ] H)` and quantum states
as bounded density operators
`{ ρ : H →L[ℂ] H // QuantumInformation.IsDensityOperator (ρ : H →ₗ[ℂ] H) }`.

## Main declarations

- `Papers.arxiv_2502_15615.Observable`, `Papers.arxiv_2502_15615.QuantumState`: finite-
  dimensional Hilbert-space observables and density operators, with convex combinations, pure
  states, spectral decomposition into pure states (`QuantumState.eq_sum_pure`), and state
  separation of self-adjoint operators (`clm_eq_of_forall_expectationC`).
- `Papers.arxiv_2502_15615.expectationC`, `Papers.arxiv_2502_15615.expectation`:
  trace expectation $\langle \hat{A} \rangle_{\hat{\rho}} = \mathrm{tr}(\hat{\rho}\hat{A})$.
- `Papers.arxiv_2502_15615.Spectrum`, `Papers.arxiv_2502_15615.spectralProjVal`,
  `Papers.arxiv_2502_15615.spectralProj`, `Papers.arxiv_2502_15615.funcCalc`:
  real point spectrum equipped with the discrete standard Borel structure, spectral projections
  onto eigenspaces and point-spectral subspaces (`Module.End.pointSpectralSubspace`), functional
  calculus $g(\hat{A})$, and spectrum pushforward $\sigma(g(\hat{A})) = g(\sigma(\hat{A}))$.
- `Papers.arxiv_2502_15615.probVal`, `Papers.arxiv_2502_15615.prob`,
  `Papers.arxiv_2502_15615.bornMeasure`: Born-rule probabilities and probability measure on
  $\sigma(\hat{A})$, pushforward law for $g(\hat{A})$, and expectation formula.

## Source correspondence

- `main.tex` (`arXiv:2502.15615v3`, Section 2 `sec:notation`):
  - Eq. (1) (`eq:quantumExpectationFinite`, `ll. 97–100`): `expectationC`, `expectation`.
  - Eqs. (2)–(3) (`eq:quantumProbabilityValue`, `eq:quantumProbabilitySet`, `ll. 103–112`):
    `probVal`, `prob`, `bornMeasure`.
  - Eq. (4) (`ll. 114–118`): `funcCalc`, `spectral_decomposition`.
  - Eqs. (5)–(6) (`eq:pushforward`, `eq:functionExpectation`, `ll. 120–127`): `spectrum_funcCalc`,
    `spectralProj_funcCalc`, `prob_funcCalc`, `expectation_funcCalc`.
  - Eqs. (7)–(10) (`ll. 129–153`): `QuantumState.convexCombo`, `QuantumState.pure`,
    `QuantumState.eq_sum_pure`, `expectation_pure`, `prob_pure`.
  - Operator separation (`l. 817`): `clm_eq_of_forall_expectationC`,
    `observable_eq_of_forall_expectation`.

## Formalization Notes

None for Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2502_15615

open scoped InnerProductSpace ComplexOrder ComplexConjugate

section ObservablesAndStates

/-- Physical observables of a complex Hilbert space `H`: self-adjoint continuous linear
operators `selfAdjoint (H →L[ℂ] H)`. -/
abbrev Observable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Type _ :=
  selfAdjoint (H →L[ℂ] H)

/-- Quantum states of `H`: bounded linear operators that are positive density operators of trace
one (`QuantumInformation.IsDensityOperator`). -/
abbrev QuantumState (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ :=
  { ρ : H →L[ℂ] H // QuantumInformation.IsDensityOperator (ρ : H →ₗ[ℂ] H) }

lemma Observable.ext {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : Observable H} (h : A.1 = B.1) : A = B :=
  Subtype.ext h

lemma Observable.isSelfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Observable H) : IsSelfAdjoint A.1 :=
  A.2

lemma Observable.isSymmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Observable H) : (A.1 : H →ₗ[ℂ] H).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp A.isSelfAdjoint

lemma QuantumState.ext {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ₁ ρ₂ : QuantumState H} (h : ρ₁.1 = ρ₂.1) : ρ₁ = ρ₂ :=
  Subtype.ext h

lemma QuantumState.isDensityOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : QuantumState H) : QuantumInformation.IsDensityOperator (ρ.1 : H →ₗ[ℂ] H) :=
  ρ.2

lemma QuantumState.isPositive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : QuantumState H) : (ρ.1 : H →ₗ[ℂ] H).IsPositive :=
  ρ.isDensityOperator.isPositive

lemma QuantumState.clm_isPositive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : QuantumState H) : ρ.1.IsPositive :=
  (ContinuousLinearMap.isPositive_toLinearMap_iff ρ.1).mp ρ.isPositive

lemma QuantumState.isSelfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : QuantumState H) : IsSelfAdjoint ρ.1 :=
  ρ.clm_isPositive.isSelfAdjoint

lemma QuantumState.isSymmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : QuantumState H) : (ρ.1 : H →ₗ[ℂ] H).IsSymmetric :=
  ρ.isPositive.isSymmetric

@[simp]
lemma QuantumState.trace_eq_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : QuantumState H) : LinearMap.trace ℂ H (ρ.1 : H →ₗ[ℂ] H) = 1 :=
  ρ.isDensityOperator.trace_eq_one

lemma QuantumState.ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : QuantumState H) : ρ.1 ≠ 0 := by
  intro h
  exact ρ.isDensityOperator.ne_zero (by ext x; simp [h])

lemma QuantumState.nontrivial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : QuantumState H) : Nontrivial H := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact ρ.ne_zero (Subsingleton.elim _ _)

/-- Convex combination $p \hat{\rho}_1 + (1 - p) \hat{\rho}_2$ of two quantum states for
$p \in [0, 1]$. -/
def QuantumState.convexCombo {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ₁ ρ₂ : QuantumState H) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : QuantumState H :=
  ⟨(p : ℂ) • ρ₁.1 + ((1 - p : ℝ) : ℂ) • ρ₂.1, by
    rw [QuantumInformation.isDensityOperator_iff]
    refine ⟨?_, ?_⟩
    · have hp : (0 : ℂ) ≤ (p : ℂ) := Complex.nonneg_iff.mpr ⟨hp0, rfl⟩
      have hq : (0 : ℂ) ≤ ((1 - p : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hp1, rfl⟩
      simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul]
      exact (ρ₁.isPositive.smul_of_nonneg hp).add (ρ₂.isPositive.smul_of_nonneg hq)
    · simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
        map_add, map_smul, QuantumState.trace_eq_one, smul_eq_mul, mul_one, Complex.ofReal_sub,
        Complex.ofReal_one]
      ring⟩

@[simp]
lemma QuantumState.coe_convexCombo {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ₁ ρ₂ : QuantumState H) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (ρ₁.convexCombo ρ₂ hp0 hp1).1 = (p : ℂ) • ρ₁.1 + ((1 - p : ℝ) : ℂ) • ρ₂.1 :=
  rfl

/-- Pure state $|\psi\rangle\langle\psi|$ associated with a unit vector $\psi \in \mathcal{H}$. -/
noncomputable def QuantumState.pure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (ψ : H) (hψ : ‖ψ‖ = 1) : QuantumState H :=
  ⟨InnerProductSpace.rankOne ℂ ψ ψ, QuantumInformation.isDensityOperator_rankOne hψ⟩

@[simp]
lemma QuantumState.coe_pure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (ψ : H) (hψ : ‖ψ‖ = 1) :
    (QuantumState.pure ψ hψ).1 = InnerProductSpace.rankOne ℂ ψ ψ :=
  rfl

/-- Complex-valued trace expectation $\langle \hat{A} \rangle_{\hat{\rho}} \doteq
\mathrm{tr}(\hat{\rho} \hat{A})$ on all of $\mathcal{B}(\mathcal{H})$. -/
noncomputable def expectationC {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : QuantumState H) (A : H →L[ℂ] H) : ℂ :=
  LinearMap.trace ℂ H ((ρ.1 : H →ₗ[ℂ] H) * (A : H →ₗ[ℂ] H))

lemma expectationC_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : QuantumState H) (A : H →L[ℂ] H) :
    expectationC ρ A = LinearMap.trace ℂ H ((ρ.1 : H →ₗ[ℂ] H) * (A : H →ₗ[ℂ] H)) :=
  rfl

@[simp]
lemma expectationC_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : QuantumState H) : expectationC ρ 1 = 1 := by
  simp [expectationC_def]

@[simp]
lemma expectationC_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : QuantumState H) (A B : H →L[ℂ] H) :
    expectationC ρ (A + B) = expectationC ρ A + expectationC ρ B := by
  simp [expectationC_def, mul_add]

@[simp]
lemma expectationC_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : QuantumState H) (c : ℂ) (A : H →L[ℂ] H) :
    expectationC ρ (c • A) = c * expectationC ρ A := by
  simp [expectationC_def]

lemma expectationC_sum {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : QuantumState H) (s : Finset ι) (f : ι → (H →L[ℂ] H)) :
    expectationC ρ (∑ i ∈ s, f i) = ∑ i ∈ s, expectationC ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expectationC_def]
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

lemma expectationC_convexCombo {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ₁ ρ₂ : QuantumState H) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : H →L[ℂ] H) :
    expectationC (ρ₁.convexCombo ρ₂ hp0 hp1) A =
      (p : ℂ) * expectationC ρ₁ A + ((1 - p : ℝ) : ℂ) * expectationC ρ₂ A := by
  simp [expectationC_def, add_mul]

section ExpectationAndSeparation

lemma expectationC_pure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (ψ : H) (hψ : ‖ψ‖ = 1) (A : H →L[ℂ] H) :
    expectationC (QuantumState.pure ψ hψ) A = ⟪ψ, A ψ⟫_ℂ := by
  simp [expectationC_def, InnerProductSpace.trace_rankOne_mul]

section RealExpectation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Real expected value $\langle \hat{A} \rangle_{\hat{\rho}} \doteq \mathrm{tr}(\hat{\rho}\hat{A})$
of an observable $\hat{A} \in \mathcal{O}$ in a quantum state $\hat{\rho}$. -/
noncomputable def expectation (ρ : QuantumState H) (A : Observable H) : ℝ :=
  (expectationC ρ A.1).re

lemma expectation_def (ρ : QuantumState H) (A : Observable H) :
    expectation ρ A = (expectationC ρ A.1).re :=
  rfl

lemma expectation_add (ρ : QuantumState H) (A B : Observable H) :
    expectation ρ ⟨A.1 + B.1, A.2.add B.2⟩ = expectation ρ A + expectation ρ B := by
  simp [expectation_def]

lemma expectation_convexCombo (ρ₁ ρ₂ : QuantumState H) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Observable H) :
    expectation (ρ₁.convexCombo ρ₂ hp0 hp1) A =
      p * expectation ρ₁ A + (1 - p) * expectation ρ₂ A := by
  have hc := expectationC_convexCombo ρ₁ ρ₂ hp0 hp1 A.1
  have hre := congrArg Complex.re hc
  simpa [expectation_def, Complex.mul_re] using hre

end RealExpectation

section FiniteDimExpectation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

@[simp]
lemma coe_expectation (ρ : QuantumState H) (A : Observable H) :
    (expectation ρ A : ℂ) = expectationC ρ A.1 := by
  rw [expectation_def, expectationC_def]
  have hconj : starRingEnd ℂ (LinearMap.trace ℂ H ((ρ.1 : H →ₗ[ℂ] H) * (A.1 : H →ₗ[ℂ] H))) =
      LinearMap.trace ℂ H ((ρ.1 : H →ₗ[ℂ] H) * (A.1 : H →ₗ[ℂ] H)) := by
    simpa [ContinuousLinearMap.toLinearMap_mul] using
      ρ.isSelfAdjoint.conj_trace_mul A.isSelfAdjoint
  rwa [Complex.conj_eq_iff_re] at hconj

lemma expectation_pure (ψ : H) (hψ : ‖ψ‖ = 1) (A : Observable H) :
    expectation (QuantumState.pure ψ hψ) A = (⟪ψ, A.1 ψ⟫_ℂ).re := by
  simp [expectation_def, expectationC_pure]

lemma expectation_pure_coe (ψ : H) (hψ : ‖ψ‖ = 1) (A : Observable H) :
    (expectation (QuantumState.pure ψ hψ) A : ℂ) = ⟪ψ, A.1 ψ⟫_ℂ := by
  rw [coe_expectation, expectationC_pure]

end FiniteDimExpectation

/-- States separate bounded linear operators via complex trace expectations. -/
theorem clm_eq_of_forall_expectationC {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {A B : H →L[ℂ] H}
    (h : ∀ ρ : QuantumState H, expectationC ρ A = expectationC ρ B) : A = B := by
  have hinner : ∀ x : H, ⟪x, A x⟫_ℂ = ⟪x, B x⟫_ℂ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · let ψ : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hψ : ‖ψ‖ = 1 := by
        simp [ψ, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have heq := h (QuantumState.pure ψ hψ)
      simp only [expectationC_pure, ψ, ContinuousLinearMap.map_smul, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal] at heq
      have hn : ((‖x‖⁻¹ : ℝ) : ℂ) * ((‖x‖⁻¹ : ℝ) : ℂ) ≠ 0 := by
        simp [norm_ne_zero_iff.mpr hx]
      have heq' : (((‖x‖⁻¹ : ℝ) : ℂ) * ((‖x‖⁻¹ : ℝ) : ℂ)) * ⟪x, A x⟫_ℂ =
          (((‖x‖⁻¹ : ℝ) : ℂ) * ((‖x‖⁻¹ : ℝ) : ℂ)) * ⟪x, B x⟫_ℂ := by
        calc
          (((‖x‖⁻¹ : ℝ) : ℂ) * ((‖x‖⁻¹ : ℝ) : ℂ)) * ⟪x, A x⟫_ℂ
              = ((‖x‖⁻¹ : ℝ) : ℂ) * (((‖x‖⁻¹ : ℝ) : ℂ) * ⟪x, A x⟫_ℂ) := by ring
          _ = ((‖x‖⁻¹ : ℝ) : ℂ) * (((‖x‖⁻¹ : ℝ) : ℂ) * ⟪x, B x⟫_ℂ) := heq
          _ = (((‖x‖⁻¹ : ℝ) : ℂ) * ((‖x‖⁻¹ : ℝ) : ℂ)) * ⟪x, B x⟫_ℂ := by ring
      exact mul_left_cancel₀ hn heq'
  refine ContinuousLinearMap.coe_injective (ext_inner_map (A : H →ₗ[ℂ] H) (B : H →ₗ[ℂ] H) |>.mp ?_)
  intro x
  calc
    ⟪(A : H →ₗ[ℂ] H) x, x⟫_ℂ = starRingEnd ℂ ⟪x, A x⟫_ℂ := (inner_conj_symm (A x) x).symm
    _ = starRingEnd ℂ ⟪x, B x⟫_ℂ := by rw [hinner x]
    _ = ⟪(B : H →ₗ[ℂ] H) x, x⟫_ℂ := inner_conj_symm (B x) x

/-- States separate observables via real expectations. -/
theorem observable_eq_of_forall_expectation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H] {A B : Observable H}
    (h : ∀ ρ : QuantumState H, expectation ρ A = expectation ρ B) : A = B := by
  refine Observable.ext (clm_eq_of_forall_expectationC fun ρ ↦ ?_)
  rw [← coe_expectation, ← coe_expectation, h ρ]

/-- Spectral decomposition of a quantum state as a finite convex combination of pure states with
strictly positive weights. -/
theorem QuantumState.eq_sum_pure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (ρ : QuantumState H) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (ψ : Fin m → H) (hψ : ∀ i, ‖ψ i‖ = 1),
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
        ρ.1 = ∑ i, (p i : ℂ) • (QuantumState.pure (ψ i) (hψ i)).1 := by
  classical
  let b := ρ.isSymmetric.eigenvectorBasis rfl
  let μ := ρ.isSymmetric.eigenvalues rfl
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ ρ.isPositive.nonneg_eigenvalues rfl i
  have hbo : ∀ i j, ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hρ_sum : ρ.1 = ∑ i : Fin (Module.finrank ℂ H),
      (μ i : ℂ) • InnerProductSpace.rankOne ℂ (b i) (b i) := by
    ext x
    rw [← b.sum_repr' x]
    simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (ρ.1 : H →ₗ[ℂ] H) (b j) = (μ j : ℂ) • b j :=
      ρ.isSymmetric.apply_eigenvectorBasis rfl j
    rw [ContinuousLinearMap.coe_coe] at hj
    rw [hj, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hbo i j, hij]
    · intro hjmem
      exact absurd (Finset.mem_univ j) hjmem
  have hμ_sum : ∑ i, μ i = 1 := by
    have htr : LinearMap.trace ℂ H (ρ.1 : H →ₗ[ℂ] H) = ∑ i, (μ i : ℂ) := by
      rw [hρ_sum]
      simp [InnerProductSpace.trace_rankOne]
    rw [ρ.trace_eq_one, ← Complex.ofReal_sum, ← Complex.ofReal_one] at htr
    exact (Complex.ofReal_injective htr).symm
  let s : Finset (Fin (Module.finrank ℂ H)) := Finset.univ.filter (fun i ↦ 0 < μ i)
  let e := s.equivFin
  refine ⟨s.card, fun k ↦ μ (e.symm k).1, fun k ↦ b (e.symm k).1,
    fun k ↦ b.orthonormal.1 (e.symm k).1, fun k ↦ (Finset.mem_filter.mp (e.symm k).2).2, ?_, ?_⟩
  · calc
      ∑ k : Fin s.card, μ (e.symm k).1 = ∑ x : s, μ x.1 := e.symm.sum_comp (fun x : s ↦ μ x.1)
      _ = ∑ i ∈ s, μ i := Finset.sum_coe_sort s μ
      _ = ∑ i : Fin (Module.finrank ℂ H), μ i := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ his ↦ ?_
        have hle : μ i ≤ 0 := by simpa [s] using his
        exact le_antisymm hle (hμ_nn i)
      _ = 1 := hμ_sum
  · rw [hρ_sum]
    calc
      ∑ i : Fin (Module.finrank ℂ H), (μ i : ℂ) • InnerProductSpace.rankOne ℂ (b i) (b i)
          = ∑ i ∈ s, (μ i : ℂ) • InnerProductSpace.rankOne ℂ (b i) (b i) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ his ↦ ?_
            have hle : μ i ≤ 0 := by simpa [s] using his
            rw [le_antisymm hle (hμ_nn i), Complex.ofReal_zero, zero_smul]
      _ = ∑ x : s, (μ x.1 : ℂ) • InnerProductSpace.rankOne ℂ (b x.1) (b x.1) :=
          (Finset.sum_coe_sort s _).symm
      _ = ∑ k : Fin s.card, (μ (e.symm k).1 : ℂ) •
          (QuantumState.pure (b (e.symm k).1) (b.orthonormal.1 (e.symm k).1)).1 := by
          symm
          exact e.symm.sum_comp (fun x : s ↦
            (μ x.1 : ℂ) • InnerProductSpace.rankOne ℂ (b x.1) (b x.1))

end ExpectationAndSeparation

end ObservablesAndStates

section SpectrumDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real spectrum $\sigma(\hat{A})$ of an observable $\hat{A}$, equipped with the discrete
(power-set) measurable structure. -/
@[ext]
structure Spectrum (A : Observable H) : Type _ where
  /-- The underlying real eigenvalue. -/
  val : ℝ
  /-- Membership in `spectrum ℝ A.1`. -/
  mem : val ∈ spectrum ℝ A.1

@[simp]
lemma Spectrum.val_mk {A : Observable H} (α : ℝ) (hα : α ∈ spectrum ℝ A.1) :
    (Spectrum.mk α hα).val = α :=
  rfl

lemma Spectrum.val_injective {A : Observable H} :
    Function.Injective (Spectrum.val : Spectrum A → ℝ) :=
  fun _ _ h ↦ Spectrum.ext h

noncomputable instance instDecidableEqSpectrum (A : Observable H) : DecidableEq (Spectrum A) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) ⟨fun h ↦ Spectrum.ext h, congrArg Spectrum.val⟩

instance instMeasurableSpaceSpectrum (A : Observable H) : MeasurableSpace (Spectrum A) := ⊤

instance instDiscreteMeasurableSpaceSpectrum (A : Observable H) :
    DiscreteMeasurableSpace (Spectrum A) :=
  ⟨fun _ ↦ trivial⟩

end SpectrumDefs

section SpectrumAndProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

instance instFiniteSpectrum (A : Observable H) : Finite (Spectrum A) := by
  have hfin : (spectrum ℝ A.1).Finite := ContinuousLinearMap.finite_spectrum ℝ A.1
  let _ : Finite (spectrum ℝ A.1) := hfin.to_subtype
  exact Finite.of_injective (fun α : Spectrum A ↦ (⟨α.val, α.mem⟩ : spectrum ℝ A.1))
    fun _ _ h ↦ Spectrum.ext (congrArg Subtype.val h)

noncomputable instance instFintypeSpectrum (A : Observable H) : Fintype (Spectrum A) :=
  Fintype.ofFinite (Spectrum A)

lemma mem_spectrum_iff_hasEigenvalue (A : Observable H) (μ : ℝ) :
    μ ∈ spectrum ℝ A.1 ↔ Module.End.HasEigenvalue (A.1 : H →ₗ[ℂ] H) (μ : ℂ) := by
  rw [← spectrum.algebraMap_mem_iff ℂ, ContinuousLinearMap.spectrum_eq,
    Module.End.hasEigenvalue_iff_mem_spectrum]
  rfl

lemma spectrum_nonempty_of_nontrivial [Nontrivial H] (A : Observable H) :
    Nonempty (Spectrum A) := by
  have hpos : 0 < Module.finrank ℂ H := Module.finrank_pos
  let i : Fin (Module.finrank ℂ H) := ⟨0, hpos⟩
  have heig := A.isSymmetric.hasEigenvalue_eigenvalues rfl i
  exact ⟨⟨A.isSymmetric.eigenvalues rfl i, (mem_spectrum_iff_hasEigenvalue A _).mpr heig⟩⟩

/-- Spectral projection $\hat{\Pi}(\hat{A} = \alpha)$ onto the $\alpha$-eigenspace of $\hat{A}$. -/
noncomputable def spectralProjVal (A : Observable H) (α : Spectrum A) : H →L[ℂ] H :=
  (Module.End.eigenspace (A.1 : H →ₗ[ℂ] H) (α.val : ℂ)).starProjection

lemma spectralProjVal_def (A : Observable H) (α : Spectrum A) :
    spectralProjVal A α =
      (Module.End.eigenspace (A.1 : H →ₗ[ℂ] H) (α.val : ℂ)).starProjection :=
  rfl

lemma spectralProjVal_eq_cfc (A : Observable H) (α : Spectrum A) :
    spectralProjVal A α = cfc (Set.indicator {α.val} 1) A.1 := by
  have h := ContinuousLinearMap.cfc_indicator_eq_starProjection {α.val} A.isSelfAdjoint
  simpa [Module.End.pointSpectralSubspace_eq_iSup, spectralProjVal_def] using h.symm

lemma spectralProjVal_isStarProjection (A : Observable H) (α : Spectrum A) :
    IsStarProjection (spectralProjVal A α) :=
  ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mpr
    (Submodule.isSymmetricProjection_starProjection _)

lemma spectralProjVal_isSelfAdjoint (A : Observable H) (α : Spectrum A) :
    IsSelfAdjoint (spectralProjVal A α) :=
  (spectralProjVal_isStarProjection A α).isSelfAdjoint

lemma spectralProjVal_isIdempotentElem (A : Observable H) (α : Spectrum A) :
    IsIdempotentElem (spectralProjVal A α) :=
  (spectralProjVal_isStarProjection A α).isIdempotentElem

lemma spectralProjVal_isPositive (A : Observable H) (α : Spectrum A) :
    (spectralProjVal A α).IsPositive :=
  ContinuousLinearMap.IsPositive.of_isStarProjection (spectralProjVal_isStarProjection A α)

lemma spectralProjVal_mul_of_ne (A : Observable H) {α β : Spectrum A} (h : α ≠ β) :
    spectralProjVal A α * spectralProjVal A β = 0 := by
  have hval : (α.val : ℂ) ≠ (β.val : ℂ) := by
    intro heq
    exact h (Spectrum.ext (Complex.ofReal_injective heq))
  have horth : Module.End.eigenspace (A.1 : H →ₗ[ℂ] H) (α.val : ℂ) ⟂
      Module.End.eigenspace (A.1 : H →ₗ[ℂ] H) (β.val : ℂ) :=
    A.isSymmetric.orthogonalFamily_eigenspaces.isOrtho hval
  exact Submodule.IsOrtho.starProjection_comp_starProjection horth

lemma spectralProjVal_apply_eq_self_iff (A : Observable H) (α : Spectrum A) (x : H) :
    spectralProjVal A α x = x ↔ A.1 x = (α.val : ℂ) • x := by
  rw [spectralProjVal_def, Submodule.starProjection_eq_self_iff, Module.End.mem_eigenspace_iff]
  rfl

lemma spectralProjVal_minimal (A : Observable H) (α : Spectrum A) (ψ : H) :
    ‖ψ - spectralProjVal A α ψ‖ =
      ⨅ φ : Module.End.eigenspace (A.1 : H →ₗ[ℂ] H) (α.val : ℂ), ‖ψ - φ‖ :=
  Submodule.starProjection_minimal ψ

/-- `spectralProjVal A α ψ` is the unique minimizer of the distance to `ψ` in the
$\alpha$-eigenspace of $\hat{A}$. -/
lemma spectralProjVal_minimal_unique (A : Observable H) (α : Spectrum A) (ψ : H)
    {φ : Module.End.eigenspace (A.1 : H →ₗ[ℂ] H) (α.val : ℂ)}
    (hmin : ‖ψ - φ‖ = ‖ψ - spectralProjVal A α ψ‖) :
    (φ : H) = spectralProjVal A α ψ := by
  let K := Module.End.eigenspace (A.1 : H →ₗ[ℂ] H) (α.val : ℂ)
  have hmem : spectralProjVal A α ψ ∈ K :=
    K.range_starProjection ▸ LinearMap.mem_range_self (K.starProjection : H →ₗ[ℂ] H) ψ
  have hdiff : spectralProjVal A α ψ - (φ : H) ∈ K := K.sub_mem hmem φ.2
  have horth_orth : ψ - spectralProjVal A α ψ ∈ Kᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (K := K) ψ
  have horth : ⟪ψ - spectralProjVal A α ψ, spectralProjVal A α ψ - (φ : H)⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (horth_orth _ hdiff)
  have hsum : (ψ - spectralProjVal A α ψ) + (spectralProjVal A α ψ - (φ : H)) = ψ - (φ : H) :=
    sub_add_sub_cancel _ _ _
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hsum, hmin, ← sq, ← sq] at hsq
  have hz : ‖spectralProjVal A α ψ - (φ : H)‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

/-- Spectral projection $\hat{\Pi}(\hat{A} \in \Delta) \doteq \sum_{\alpha \in \Delta}
\hat{\Pi}(\hat{A} = \alpha)$ associated with $\Delta \subseteq \sigma(\hat{A})$. -/
noncomputable def spectralProj (A : Observable H) (Δ : Set (Spectrum A)) : H →L[ℂ] H :=
  ∑ α : Spectrum A, Δ.indicator (spectralProjVal A) α

lemma spectralProj_def (A : Observable H) (Δ : Set (Spectrum A)) :
    spectralProj A Δ = ∑ α : Spectrum A, Δ.indicator (spectralProjVal A) α :=
  rfl

@[simp]
lemma spectralProj_empty (A : Observable H) : spectralProj A ∅ = 0 := by
  simp [spectralProj_def]

@[simp]
lemma spectralProj_singleton (A : Observable H) (α : Spectrum A) :
    spectralProj A {α} = spectralProjVal A α := by
  classical
  simp [spectralProj_def, Set.indicator_apply]

lemma spectralProj_toLinearMap_eq_cfc (A : Observable H) (Δ : Set (Spectrum A)) :
    (spectralProj A Δ : H →ₗ[ℂ] H) = A.isSymmetric.cfc ((Spectrum.val '' Δ).indicator 1) := by
  classical
  have hpt : ∀ α : Spectrum A,
      (spectralProjVal A α : H →ₗ[ℂ] H) = A.isSymmetric.cfc (({α.val} : Set ℝ).indicator 1) := by
    intro α
    have h := A.isSymmetric.toContinuousLinearMap_cfc (({α.val} : Set ℝ).indicator 1)
    have hT : LinearMap.toContinuousLinearMap (A.1 : H →ₗ[ℂ] H) = A.1 := by ext; simp
    rw [hT] at h
    rw [spectralProjVal_eq_cfc, ← h]
    simp
  have hsum : (spectralProj A Δ : H →ₗ[ℂ] H) =
      ∑ α : Spectrum A,
        if α ∈ Δ then A.isSymmetric.cfc (({α.val} : Set ℝ).indicator 1) else 0 := by
    rw [spectralProj_def, ContinuousLinearMap.toLinearMap_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hα : α ∈ Δ
    · rw [Set.indicator_of_mem hα, hpt α]
      simp only [hα, ↓reduceIte]
    · simp [hα]
  rw [hsum]
  refine (A.isSymmetric.eq_cfc_iff _).mpr fun μ x hx ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hμ_mem : μ ∈ spectrum ℝ A.1 :=
    (mem_spectrum_iff_hasEigenvalue A μ).mpr (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩)
  let α₀ : Spectrum A := ⟨μ, hμ_mem⟩
  simp only [LinearMap.sum_apply]
  have hterm : ∀ α : Spectrum A,
      (if α ∈ Δ then A.isSymmetric.cfc (({α.val} : Set ℝ).indicator 1) else 0) x =
        if α = α₀ then (if α₀ ∈ Δ then (1 : ℂ) • x else 0) else 0 := by
    intro α
    by_cases h1 : α ∈ Δ <;> by_cases h2 : α = α₀
    · subst h2
      simp only [h1, ite_true, A.isSymmetric.cfc_apply_of_apply_eq_smul _ hx]
      simp [α₀]
    · have hne : μ ≠ α.val := fun heq ↦ h2 (Spectrum.ext heq.symm)
      simp only [h1, h2, ite_true, ite_false, A.isSymmetric.cfc_apply_of_apply_eq_smul _ hx]
      simp [hne]
    · subst h2
      simp [h1]
    · simp [h1, h2]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hα₀ : α₀ ∈ Δ
  · have hmem : μ ∈ Spectrum.val '' Δ := ⟨α₀, hα₀, rfl⟩
    simp [hα₀, hmem]
  · have hnot : μ ∉ Spectrum.val '' Δ := by
      rintro ⟨β, hβ, rfl⟩
      exact hα₀ hβ
    simp [hα₀, hnot]

lemma spectralProj_eq_pointSpectralSubspace (A : Observable H) (Δ : Set (Spectrum A)) :
    spectralProj A Δ =
      (Module.End.pointSpectralSubspace (A.1 : H →ₗ[ℂ] H) (Spectrum.val '' Δ)).starProjection := by
  apply ContinuousLinearMap.coe_injective
  rw [spectralProj_toLinearMap_eq_cfc, ← A.isSymmetric.coe_starProjection_pointSpectralSubspace]

lemma spectralProj_eq_cfc (A : Observable H) (Δ : Set (Spectrum A)) :
    spectralProj A Δ = cfc ((Spectrum.val '' Δ).indicator 1) A.1 := by
  rw [spectralProj_eq_pointSpectralSubspace,
    ContinuousLinearMap.cfc_indicator_eq_starProjection _ A.isSelfAdjoint]

lemma spectralProj_isStarProjection (A : Observable H) (Δ : Set (Spectrum A)) :
    IsStarProjection (spectralProj A Δ) := by
  rw [spectralProj_eq_pointSpectralSubspace]
  exact ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mpr
    (Submodule.isSymmetricProjection_starProjection _)

lemma spectralProj_isSelfAdjoint (A : Observable H) (Δ : Set (Spectrum A)) :
    IsSelfAdjoint (spectralProj A Δ) :=
  (spectralProj_isStarProjection A Δ).isSelfAdjoint

lemma spectralProj_isIdempotentElem (A : Observable H) (Δ : Set (Spectrum A)) :
    IsIdempotentElem (spectralProj A Δ) :=
  (spectralProj_isStarProjection A Δ).isIdempotentElem

lemma spectralProj_isPositive (A : Observable H) (Δ : Set (Spectrum A)) :
    (spectralProj A Δ).IsPositive :=
  ContinuousLinearMap.IsPositive.of_isStarProjection (spectralProj_isStarProjection A Δ)

@[simp]
lemma spectralProj_univ (A : Observable H) : spectralProj A Set.univ = 1 := by
  apply ContinuousLinearMap.coe_injective
  rw [spectralProj_toLinearMap_eq_cfc]
  change A.isSymmetric.cfc _ = (1 : H →ₗ[ℂ] H)
  rw [← A.isSymmetric.cfc_one]
  refine A.isSymmetric.cfc_congr fun μ hμ ↦ ?_
  have hmem : μ ∈ Set.range (Spectrum.val : Spectrum A → ℝ) :=
    ⟨⟨μ, (mem_spectrum_iff_hasEigenvalue A μ).mpr hμ⟩, rfl⟩
  rw [Set.image_univ]
  simp [hmem]

lemma spectralProj_sum_univ (A : Observable H) :
    ∑ α : Spectrum A, spectralProjVal A α = 1 := by
  simpa [spectralProj_def] using spectralProj_univ A

lemma spectralProj_inter (A : Observable H) (Δ₁ Δ₂ : Set (Spectrum A)) :
    spectralProj A (Δ₁ ∩ Δ₂) = spectralProj A Δ₁ * spectralProj A Δ₂ := by
  classical
  simp only [spectralProj_def, Set.indicator_apply, Finset.sum_mul, Finset.mul_sum]
  have hterm : ∀ α β : Spectrum A,
      (if α ∈ Δ₁ then spectralProjVal A α else 0) *
        (if β ∈ Δ₂ then spectralProjVal A β else 0) =
        if α = β then (if α ∈ Δ₁ ∩ Δ₂ then spectralProjVal A α else 0) else 0 := by
    intro α β
    by_cases hαβ : α = β
    · subst hαβ
      by_cases h1 : α ∈ Δ₁ <;> by_cases h2 : α ∈ Δ₂ <;>
        simp [h1, h2, (spectralProjVal_isIdempotentElem A α).eq]
    · by_cases h1 : α ∈ Δ₁ <;> by_cases h2 : β ∈ Δ₂ <;>
        simp [h1, h2, hαβ, spectralProjVal_mul_of_ne A hαβ]
  simp [hterm]

lemma spectralProj_mul_eq_zero_of_disjoint (A : Observable H) {Δ₁ Δ₂ : Set (Spectrum A)}
    (h : Disjoint Δ₁ Δ₂) : spectralProj A Δ₁ * spectralProj A Δ₂ = 0 := by
  rw [← spectralProj_inter, h.inter_eq, spectralProj_empty]

lemma spectralProj_union_of_disjoint (A : Observable H) {Δ₁ Δ₂ : Set (Spectrum A)}
    (h : Disjoint Δ₁ Δ₂) :
    spectralProj A (Δ₁ ∪ Δ₂) = spectralProj A Δ₁ + spectralProj A Δ₂ := by
  classical
  simp only [spectralProj_def, Set.indicator_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases h1 : α ∈ Δ₁ <;> by_cases h2 : α ∈ Δ₂
  · exact absurd h2 (Set.disjoint_left.mp h h1)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

lemma spectralProj_biUnion {ι : Type*} (A : Observable H) (s : Finset ι)
    (Δ : ι → Set (Spectrum A)) (hdisj : (s : Set ι).PairwiseDisjoint Δ) :
    spectralProj A (⋃ i ∈ s, Δ i) = ∑ i ∈ s, spectralProj A (Δ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, spectralProj_union_of_disjoint]
    · rw [ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert _ _)))]
    · exact Set.disjoint_iUnion₂_right.mpr fun j hj ↦
        hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) (fun heq ↦ hi (heq ▸ hj))

lemma spectralProj_compl (A : Observable H) (Δ : Set (Spectrum A)) :
    spectralProj A Δᶜ = 1 - spectralProj A Δ := by
  have h := spectralProj_union_of_disjoint A (disjoint_compl_right : Disjoint Δ Δᶜ)
  rw [Set.union_compl_self, spectralProj_univ] at h
  exact eq_sub_of_add_eq' h.symm

lemma spectralProj_compl_orth (A : Observable H) (Δ : Set (Spectrum A)) :
    (Module.End.pointSpectralSubspace (A.1 : H →ₗ[ℂ] H) (Spectrum.val '' Δ))ᗮ =
      Module.End.pointSpectralSubspace (A.1 : H →ₗ[ℂ] H) (Spectrum.val '' Δᶜ) := by
  rw [← Submodule.starProjection_inj]
  rw [← spectralProj_eq_pointSpectralSubspace, Submodule.starProjection_orthogonal',
    spectralProj_compl, spectralProj_eq_pointSpectralSubspace]

private lemma isSelfAdjoint_sum {ι R : Type*} [NonUnitalNonAssocSemiring R] [StarAddMonoid R]
    (s : Finset ι) {f : ι → R} (hf : ∀ i ∈ s, IsSelfAdjoint (f i)) :
    IsSelfAdjoint (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Functional calculus $g(\hat{A}) \doteq \sum_{\alpha \in \sigma(\hat{A})} g(\alpha)
\hat{\Pi}(\hat{A} = \alpha)$ as an observable. -/
noncomputable def funcCalc (A : Observable H) (g : Spectrum A → ℝ) : Observable H :=
  ⟨∑ α : Spectrum A, (g α : ℂ) • spectralProjVal A α,
    isSelfAdjoint_sum Finset.univ fun α _ ↦
      IsSelfAdjoint.smul (Complex.conj_ofReal (g α)) (spectralProjVal_isSelfAdjoint A α)⟩

lemma funcCalc_def (A : Observable H) (g : Spectrum A → ℝ) :
    (funcCalc A g).1 = ∑ α : Spectrum A, (g α : ℂ) • spectralProjVal A α :=
  rfl

lemma funcCalc_toLinearMap_eq_cfc (A : Observable H) (g : Spectrum A → ℝ) (f : ℝ → ℝ)
    (hf : ∀ α : Spectrum A, f α.val = g α) :
    ((funcCalc A g).1 : H →ₗ[ℂ] H) = A.isSymmetric.cfc f := by
  classical
  refine (A.isSymmetric.eq_cfc_iff _).mpr fun μ x hx ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hμ : μ ∈ spectrum ℝ A.1 :=
    (mem_spectrum_iff_hasEigenvalue A μ).mpr
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩)
  let α₀ : Spectrum A := ⟨μ, hμ⟩
  have hterm : ∀ α : Spectrum A,
      ((g α : ℂ) • (spectralProjVal A α : H →ₗ[ℂ] H)) x =
        if α = α₀ then (g α₀ : ℂ) • x else 0 := by
    intro α
    rw [LinearMap.smul_apply]
    by_cases hα : α = α₀
    · subst hα
      have hx_mem : x ∈ Module.End.eigenspace (A.1 : H →ₗ[ℂ] H) (α₀.val : ℂ) :=
        Module.End.mem_eigenspace_iff.mpr hx
      simp [spectralProjVal_def, Submodule.starProjection_eq_self_iff.mpr hx_mem]
    · have hval : (α.val : ℂ) ≠ (α₀.val : ℂ) := fun heq ↦
        hα (Spectrum.ext (Complex.ofReal_injective heq))
      have horth := A.isSymmetric.orthogonalFamily_eigenspaces.isOrtho hval
      have hx_orth : x ∈ (Module.End.eigenspace (A.1 : H →ₗ[ℂ] H) (α.val : ℂ))ᗮ :=
        (Submodule.isOrtho_iff_le.mp horth.symm) (Module.End.mem_eigenspace_iff.mpr hx)
      have hz : spectralProjVal A α x = 0 := by
        rw [spectralProjVal_def, Submodule.starProjection_apply_eq_zero_iff]
        exact hx_orth
      simp [hα, ContinuousLinearMap.coe_coe, hz]
  rw [funcCalc_def, ContinuousLinearMap.toLinearMap_sum]
  simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.sum_apply]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact congrArg (fun r : ℝ ↦ (r : ℂ) • x) (hf α₀).symm

/-- Spectral decomposition $\hat{A} = \sum_{\alpha \in \sigma(\hat{A})} \alpha
\hat{\Pi}(\hat{A} = \alpha)$. -/
theorem spectral_decomposition (A : Observable H) :
    A.1 = ∑ α : Spectrum A, (α.val : ℂ) • spectralProjVal A α := by
  have h := funcCalc_toLinearMap_eq_cfc A Spectrum.val _root_.id fun _ ↦ rfl
  rw [A.isSymmetric.cfc_id, ContinuousLinearMap.coe_inj] at h
  rw [← funcCalc_def, h]

@[simp]
lemma funcCalc_val (A : Observable H) : funcCalc A Spectrum.val = A :=
  Observable.ext (spectral_decomposition A).symm

/-- Spectral mapping theorem $\sigma(g(\hat{A})) = g(\sigma(\hat{A}))$. -/
theorem spectrum_funcCalc (A : Observable H) (g : Spectrum A → ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ (funcCalc A g).1 ↔ ∃ α : Spectrum A, g α = μ := by
  classical
  rw [mem_spectrum_iff_hasEigenvalue]
  constructor
  · intro hμ
    obtain ⟨v, hv_mem, hv0⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hsum : ∑ α : Spectrum A, spectralProjVal A α v = v := by
      have := congrArg (fun T : H →L[ℂ] H ↦ T v) (spectralProj_sum_univ A)
      simpa using this
    obtain ⟨α, -, hαv⟩ :
        ∃ α ∈ (Finset.univ : Finset (Spectrum A)), spectralProjVal A α v ≠ 0 := by
      by_contra! hzero
      apply hv0
      rw [← hsum]
      exact Finset.sum_eq_zero hzero
    have hmul : ∀ β : Spectrum A,
        spectralProjVal A α ((g β : ℂ) • spectralProjVal A β v) =
          if β = α then (g α : ℂ) • spectralProjVal A α v else 0 := by
      intro β
      rw [map_smul, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def]
      by_cases hβα : β = α
      · subst hβα
        simp [(spectralProjVal_isIdempotentElem A β).eq]
      · simp [hβα, spectralProjVal_mul_of_ne A (Ne.symm hβα)]
    have hleft :
        spectralProjVal A α ((funcCalc A g).1 v) = (g α : ℂ) • spectralProjVal A α v := by
      rw [funcCalc_def, sum_apply]
      simp_rw [smul_apply, map_sum, hmul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hright :
        spectralProjVal A α ((funcCalc A g).1 v) = (μ : ℂ) • spectralProjVal A α v := by
      have hv_eq : (funcCalc A g).1 v = (μ : ℂ) • v := hv_mem
      rw [hv_eq, map_smul]
    have hsmul : ((g α : ℂ) - (μ : ℂ)) • spectralProjVal A α v = 0 := by
      rw [sub_smul, ← hleft, hright, sub_self]
    rcases smul_eq_zero.mp hsmul with hc | hv_zero
    · exact ⟨α, Complex.ofReal_injective (sub_eq_zero.mp hc)⟩
    · exact absurd hv_zero hαv
  · rintro ⟨α, rfl⟩
    have heig : Module.End.HasEigenvalue (A.1 : H →ₗ[ℂ] H) (α.val : ℂ) :=
      (mem_spectrum_iff_hasEigenvalue A α.val).mp α.mem
    obtain ⟨v, hv_mem, hv0⟩ := heig.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv0⟩
    have hv_eig : (A.1 : H →ₗ[ℂ] H) v = (α.val : ℂ) • v :=
      Module.End.mem_eigenspace_iff.mp hv_mem
    let f : ℝ → ℝ := fun r ↦ if h : r ∈ spectrum ℝ A.1 then g ⟨r, h⟩ else 0
    have hf : ∀ β : Spectrum A, f β.val = g β := fun β ↦ dite_eq_left β.mem
    have hcfc := DFunLike.congr_fun (funcCalc_toLinearMap_eq_cfc A g f hf) v
    have happly := A.isSymmetric.cfc_apply_of_apply_eq_smul f hv_eig
    simpa [ContinuousLinearMap.coe_coe, hf α] using hcfc.trans happly

/-- Spectral projection pull-back $\hat{\Pi}(g(\hat{A}) \in \Gamma) =
\hat{\Pi}(\hat{A} \in g^{-1}(\Gamma))$. -/
theorem spectralProj_funcCalc (A : Observable H) (g : Spectrum A → ℝ)
    (Γ : Set (Spectrum (funcCalc A g))) :
    spectralProj (funcCalc A g) Γ =
      spectralProj A {α : Spectrum A | ∃ β ∈ Γ, g α = β.val} := by
  classical
  apply ContinuousLinearMap.coe_injective
  let f : ℝ → ℝ := fun r ↦ if h : r ∈ spectrum ℝ A.1 then g ⟨r, h⟩ else 0
  have hf : ∀ β : Spectrum A, f β.val = g β := fun β ↦ dite_eq_left β.mem
  have hfg : ((funcCalc A g).1 : H →ₗ[ℂ] H) = A.isSymmetric.cfc f :=
    funcCalc_toLinearMap_eq_cfc A g f hf
  have hc1 : (spectralProj (funcCalc A g) Γ : H →ₗ[ℂ] H) =
      (funcCalc A g).isSymmetric.cfc ((Spectrum.val '' Γ).indicator 1) :=
    spectralProj_toLinearMap_eq_cfc (funcCalc A g) Γ
  have hc2 : (spectralProj A {α : Spectrum A | ∃ β ∈ Γ, g α = β.val} : H →ₗ[ℂ] H) =
      A.isSymmetric.cfc ((Spectrum.val '' {α : Spectrum A | ∃ β ∈ Γ, g α = β.val}).indicator 1) :=
    spectralProj_toLinearMap_eq_cfc A _
  rw [hc1, hc2]
  have hcomp : ((funcCalc A g).isSymmetric.cfc ((Spectrum.val '' Γ).indicator 1)) =
      A.isSymmetric.cfc (((Spectrum.val '' Γ).indicator 1) ∘ f) := by
    have hsym : (A.isSymmetric.cfc f).IsSymmetric := A.isSymmetric.isSymmetric_cfc f
    have hc_eq := (A.isSymmetric.cfc_comp f ((Spectrum.val '' Γ).indicator 1)).symm
    have hc_eq' : ((funcCalc A g).isSymmetric.cfc ((Spectrum.val '' Γ).indicator 1)) =
        hsym.cfc ((Spectrum.val '' Γ).indicator 1) := by
      congr 1
    rw [hc_eq']
    exact hc_eq
  rw [hcomp]
  refine A.isSymmetric.cfc_congr fun μ hμ ↦ ?_
  have hμ_mem : μ ∈ spectrum ℝ A.1 := (mem_spectrum_iff_hasEigenvalue A μ).mpr hμ
  have hfμ : f μ = g ⟨μ, hμ_mem⟩ := hf ⟨μ, hμ_mem⟩
  simp only [Function.comp_apply, hfμ, Set.indicator_apply]
  have heq : (g ⟨μ, hμ_mem⟩ ∈ Spectrum.val '' Γ) ↔
      (μ ∈ Spectrum.val '' {α : Spectrum A | ∃ β ∈ Γ, g α = β.val}) := by
    constructor
    · rintro ⟨β, hβ, hval⟩
      exact ⟨⟨μ, hμ_mem⟩, ⟨β, hβ, hval.symm⟩, rfl⟩
    · rintro ⟨α, ⟨β, hβ, hval⟩, rfl⟩
      exact ⟨β, hβ, hval.symm⟩
  simp [heq]

end SpectrumAndProjections

section BornRule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Born-rule single-eigenvalue probability $P_{\hat{\rho}}[\hat{A} = \alpha] \doteq
\langle \hat{\Pi}(\hat{A} = \alpha) \rangle_{\hat{\rho}}$. -/
noncomputable def probVal (ρ : QuantumState H) (A : Observable H) (α : Spectrum A) : ℝ :=
  expectation ρ ⟨spectralProjVal A α, spectralProjVal_isSelfAdjoint A α⟩

lemma probVal_def (ρ : QuantumState H) (A : Observable H) (α : Spectrum A) :
    probVal ρ A α = expectation ρ ⟨spectralProjVal A α, spectralProjVal_isSelfAdjoint A α⟩ :=
  rfl

lemma coe_probVal (ρ : QuantumState H) (A : Observable H) (α : Spectrum A) :
    (probVal ρ A α : ℂ) = expectationC ρ (spectralProjVal A α) := by
  rw [probVal_def, coe_expectation]

/-- Born-rule set probability $P_{\hat{\rho}}[\hat{A} \in \Delta] \doteq
\sum_{\alpha \in \Delta} P_{\hat{\rho}}[\hat{A} = \alpha] =
\langle \hat{\Pi}(\hat{A} \in \Delta) \rangle_{\hat{\rho}}$. -/
noncomputable def prob (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A)) : ℝ :=
  expectation ρ ⟨spectralProj A Δ, spectralProj_isSelfAdjoint A Δ⟩

lemma prob_def (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A)) :
    prob ρ A Δ = expectation ρ ⟨spectralProj A Δ, spectralProj_isSelfAdjoint A Δ⟩ :=
  rfl

lemma coe_prob (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A)) :
    (prob ρ A Δ : ℂ) = expectationC ρ (spectralProj A Δ) := by
  rw [prob_def, coe_expectation]

lemma prob_eq_sum_probVal (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A)) :
    prob ρ A Δ = ∑ α : Spectrum A, Δ.indicator (probVal ρ A) α := by
  classical
  rw [← Complex.ofReal_inj, coe_prob, spectralProj_def, expectationC_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : α ∈ Δ
  · simp [hα, coe_probVal]
  · simp [hα, expectationC_def]

@[simp]
lemma prob_empty (ρ : QuantumState H) (A : Observable H) : prob ρ A ∅ = 0 := by
  simp [prob_def, expectation_def, expectationC_def]

@[simp]
lemma prob_singleton (ρ : QuantumState H) (A : Observable H) (α : Spectrum A) :
    prob ρ A {α} = probVal ρ A α := by
  simp [prob_def, probVal_def, spectralProj_singleton]

@[simp]
lemma prob_univ (ρ : QuantumState H) (A : Observable H) : prob ρ A Set.univ = 1 := by
  simp [prob_def, expectation_def, spectralProj_univ]

lemma probVal_nonneg (ρ : QuantumState H) (A : Observable H) (α : Spectrum A) :
    0 ≤ probVal ρ A α := by
  rw [probVal_def, expectation_def, expectationC_def]
  exact QuantumInformation.re_trace_mul_nonneg_of_isPositive ρ.isPositive
    ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr (spectralProjVal_isPositive A α))

lemma prob_nonneg (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A)) :
    0 ≤ prob ρ A Δ := by
  rw [prob_def, expectation_def, expectationC_def]
  exact QuantumInformation.re_trace_mul_nonneg_of_isPositive ρ.isPositive
    ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr (spectralProj_isPositive A Δ))

lemma prob_mono (ρ : QuantumState H) (A : Observable H) {Δ₁ Δ₂ : Set (Spectrum A)}
    (h : Δ₁ ⊆ Δ₂) : prob ρ A Δ₁ ≤ prob ρ A Δ₂ := by
  classical
  rw [prob_eq_sum_probVal, prob_eq_sum_probVal]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  by_cases h1 : α ∈ Δ₁
  · simp [h1, h h1]
  · by_cases h2 : α ∈ Δ₂
    · simp [h1, h2, probVal_nonneg]
    · simp [h1, h2]

lemma prob_le_one (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A)) :
    prob ρ A Δ ≤ 1 := by
  simpa using prob_mono ρ A (Set.subset_univ Δ)

lemma probVal_le_one (ρ : QuantumState H) (A : Observable H) (α : Spectrum A) :
    probVal ρ A α ≤ 1 := by
  rw [← prob_singleton]
  exact prob_le_one ρ A {α}

lemma prob_compl (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A)) :
    prob ρ A Δᶜ = 1 - prob ρ A Δ := by
  rw [← Complex.ofReal_inj, Complex.ofReal_sub, Complex.ofReal_one, coe_prob, coe_prob,
    spectralProj_compl, expectationC_def]
  simp [ContinuousLinearMap.toLinearMap_sub, mul_sub, expectationC_def]

lemma prob_union_of_disjoint (ρ : QuantumState H) (A : Observable H) {Δ₁ Δ₂ : Set (Spectrum A)}
    (h : Disjoint Δ₁ Δ₂) : prob ρ A (Δ₁ ∪ Δ₂) = prob ρ A Δ₁ + prob ρ A Δ₂ := by
  rw [← Complex.ofReal_inj, Complex.ofReal_add, coe_prob, coe_prob, coe_prob,
    spectralProj_union_of_disjoint A h, expectationC_add]

lemma prob_pure (ψ : H) (hψ : ‖ψ‖ = 1) (A : Observable H) (Δ : Set (Spectrum A)) :
    prob (QuantumState.pure ψ hψ) A Δ = (⟪ψ, spectralProj A Δ ψ⟫_ℂ).re :=
  expectation_pure ψ hψ ⟨spectralProj A Δ, spectralProj_isSelfAdjoint A Δ⟩

lemma probVal_pure (ψ : H) (hψ : ‖ψ‖ = 1) (A : Observable H) (α : Spectrum A) :
    probVal (QuantumState.pure ψ hψ) A α = (⟪ψ, spectralProjVal A α ψ⟫_ℂ).re :=
  expectation_pure ψ hψ ⟨spectralProjVal A α, spectralProjVal_isSelfAdjoint A α⟩

/-- Born-rule probability measure $P_{\hat{\rho}}[\hat{A} \in \cdot]$ on $\sigma(\hat{A})$. -/
noncomputable def bornMeasure (ρ : QuantumState H) (A : Observable H) :
    MeasureTheory.Measure (Spectrum A) :=
  MeasureTheory.Measure.sum fun α : Spectrum A ↦
    ENNReal.ofReal (probVal ρ A α) • MeasureTheory.Measure.dirac α

@[simp]
lemma bornMeasure_apply (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A)) :
    bornMeasure ρ A Δ = ENNReal.ofReal (prob ρ A Δ) := by
  classical
  rw [bornMeasure, MeasureTheory.Measure.sum_apply _ (MeasurableSet.of_discrete (s := Δ))]
  simp only [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply]
  rw [tsum_fintype, prob_eq_sum_probVal,
    ENNReal.ofReal_sum_of_nonneg (fun α _ ↦ by
      by_cases hα : α ∈ Δ
      · simp [hα, probVal_nonneg]
      · simp [hα])]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : α ∈ Δ <;> simp [hα]

lemma bornMeasure_real_apply (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A)) :
    (bornMeasure ρ A).real Δ = prob ρ A Δ := by
  rw [MeasureTheory.measureReal_def, bornMeasure_apply, ENNReal.toReal_ofReal (prob_nonneg ρ A Δ)]

instance instIsProbabilityMeasureBornMeasure (ρ : QuantumState H) (A : Observable H) :
    MeasureTheory.IsProbabilityMeasure (bornMeasure ρ A) where
  measure_univ := by simp

/-- Pushforward distribution of $g(\hat{A})$: $P_{\hat{\rho}}[g(\hat{A}) \in \Gamma] =
P_{\hat{\rho}}[\hat{A} \in g^{-1}(\Gamma)]$. -/
theorem prob_funcCalc (ρ : QuantumState H) (A : Observable H) (g : Spectrum A → ℝ)
    (Γ : Set (Spectrum (funcCalc A g))) :
    prob ρ (funcCalc A g) Γ = prob ρ A {α : Spectrum A | ∃ β ∈ Γ, g α = β.val} := by
  rw [← Complex.ofReal_inj, coe_prob, coe_prob, spectralProj_funcCalc]

/-- Expectation of a function of an observable: $\langle g(\hat{A}) \rangle_{\hat{\rho}} =
\sum_{\alpha \in \sigma(\hat{A})} g(\alpha) P_{\hat{\rho}}[\hat{A} = \alpha]$. -/
theorem expectation_funcCalc (ρ : QuantumState H) (A : Observable H) (g : Spectrum A → ℝ) :
    expectation ρ (funcCalc A g) = ∑ α : Spectrum A, g α * probVal ρ A α := by
  rw [← Complex.ofReal_inj, coe_expectation, funcCalc_def, expectationC_sum]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [expectationC_smul, coe_probVal]

/-- Expectation of an observable as a sum over its spectrum:
$\langle \hat{A} \rangle_{\hat{\rho}} = \sum_{\alpha \in \sigma(\hat{A})} \alpha
P_{\hat{\rho}}[\hat{A} = \alpha]$. -/
theorem expectation_eq_sum_probVal (ρ : QuantumState H) (A : Observable H) :
    expectation ρ A = ∑ α : Spectrum A, α.val * probVal ρ A α := by
  conv_lhs => rw [← funcCalc_val A]
  exact expectation_funcCalc ρ A Spectrum.val

end BornRule

end Papers.arxiv_2502_15615
