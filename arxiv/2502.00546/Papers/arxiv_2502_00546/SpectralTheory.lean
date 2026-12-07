module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alisson Tezzin, Bárbara Amaral, Jonte R.
   Hance, "Deterministic Underlying States are incompatible with a Counterfactual account of
   Lüders' rule", arXiv:2502.00546 (v3), https://arxiv.org/abs/2502.00546, DOI:
   https://doi.org/10.1103/mrqr-sdyf. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus

/-!
# Spectral Projections, Projective Measurements, and Commutativity

This module develops the finite-dimensional Hilbert-space spectral projection machinery for
`arXiv:2502.00546v3`:
1. Real point spectra `realSpectrum`, spectral orthogonal projections `spectralProj` onto
   eigenspaces, spectral projective measurements `spectralMeasurement`, resolution of the identity,
   and spectral decomposition.
2. Characterization of operator commutativity `[A, B] = 0` in terms of spectral projections.
3. Pure-state separation of complex linear operators (`ext_normalizedState_inner_self`) and
   Rehder's commutation criterion `P * Q * P = Q * P * Q ↔ Commute P Q` for star projections.

## Main declarations

- `Papers.arxiv_2502_00546.realSpectrum`: finite set of real eigenvalues of `A`.
- `Papers.arxiv_2502_00546.spectralProj`: spectral orthogonal projection onto the
  `α`-eigenspace of `A`.
- `Papers.arxiv_2502_00546.spectralMeasurement`: bundled finitely supported projective
  measurement for a symmetric observable.
- `Papers.arxiv_2502_00546.sum_spectralProj_eq_one`,
  `Papers.arxiv_2502_00546.sum_smul_spectralProj_eq_self`: resolution of the identity and
  spectral decomposition.
- `Papers.arxiv_2502_00546.commute_iff_forall_spectralProj`,
  `Papers.arxiv_2502_00546.commutatorOp_eq_zero_iff_forall_spectralProj`: compatibility iff
  all spectral projections commute.
- `Papers.arxiv_2502_00546.ext_normalizedState_inner_self`: pure states separate linear
  operators on complex inner product spaces.
- `Papers.arxiv_2502_00546.commute_iff_mul_mul_eq_of_isStarProjection`: Rehder's criterion for
  star projections.

## Source correspondence

- Compiled source `ImpossibilityTheorem.tex` (`arXiv:2502.00546v3`):
  - Quantum state update (lines 102–106): `realSpectrum`, `spectralProj`,
    `range_spectralProj_eq_eigenspace`, `isCompl_eigenspace_orthogonal`, `spectralMeasurement`,
    `isProjectiveMeasurement_spectralMeasurement`.
  - Proof of Lemma `lemma:compatibility` (Appendix, lines 323–336): `sum_spectralProj_eq_one`,
    `sum_smul_spectralProj_eq_self`, `ext_normalizedState_inner_self`,
    `commute_iff_mul_mul_eq_of_isStarProjection`, `commute_iff_forall_spectralProj`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2502_00546

section SpectralTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The finite set of real eigenvalues $\sigma(\hat{A})$ of a linear operator `A : H →ₗ[ℂ] H` on a
finite-dimensional complex inner product space. -/
noncomputable def realSpectrum (A : H →ₗ[ℂ] H) : Finset ℝ :=
  (Module.End.finite_restrictedPointSpectrum A ⊤).toFinset

/-- Definitional formula for `realSpectrum`. -/
lemma realSpectrum_def (A : H →ₗ[ℂ] H) :
    realSpectrum A = (Module.End.finite_restrictedPointSpectrum A ⊤).toFinset := by
  rfl

/-- Membership in `realSpectrum A` holds if and only if `(α : ℂ)` is an eigenvalue of `A`. -/
@[simp, grind =]
lemma mem_realSpectrum_iff {A : H →ₗ[ℂ] H} {α : ℝ} :
    α ∈ realSpectrum A ↔ Module.End.HasEigenvalue A (α : ℂ) := by
  rw [realSpectrum_def, Set.Finite.mem_toFinset, Module.End.restrictedPointSpectrum_top,
    Set.mem_ofPred_eq]
  exact Iff.rfl

/-- Every sorted eigenvalue of a symmetric operator lies in `realSpectrum A`. -/
lemma eigenvalues_mem_realSpectrum {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) {n : ℕ}
    (hn : Module.finrank ℂ H = n) (i : Fin n) :
    hA.eigenvalues hn i ∈ realSpectrum A :=
  mem_realSpectrum_iff.mpr (hA.hasEigenvalue_eigenvalues hn i)

/-- On a nontrivial space, the real spectrum of a symmetric operator is nonempty. -/
lemma realSpectrum_nonempty [Nontrivial H] {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) :
    (realSpectrum A).Nonempty :=
  ⟨hA.eigenvalues rfl ⟨0, Module.finrank_pos⟩, eigenvalues_mem_realSpectrum hA rfl _⟩

/-- The spectral orthogonal projection $\hat{\Pi}(\hat{A} = \alpha)$ onto the
$\alpha$-eigenspace of `A : H →ₗ[ℂ] H`. -/
noncomputable def spectralProj (A : H →ₗ[ℂ] H) (α : ℝ) : H →ₗ[ℂ] H :=
  ((Module.End.eigenspace A (α : ℂ)).starProjection : H →ₗ[ℂ] H)

/-- Definitional formula for `spectralProj`. -/
lemma spectralProj_def (A : H →ₗ[ℂ] H) (α : ℝ) :
    spectralProj A α = ((Module.End.eigenspace A (α : ℂ)).starProjection : H →ₗ[ℂ] H) := by
  rfl

/-- Evaluating `spectralProj A α` on a vector `x : H`. -/
@[simp, grind =]
lemma spectralProj_apply (A : H →ₗ[ℂ] H) (α : ℝ) (x : H) :
    spectralProj A α x = (Module.End.eigenspace A (α : ℂ)).starProjection x := by
  rfl

/-- Every `spectralProj A α` is a symmetric operator. -/
lemma spectralProj_isSymmetric (A : H →ₗ[ℂ] H) (α : ℝ) : (spectralProj A α).IsSymmetric := by
  rw [spectralProj_def]
  exact (Module.End.eigenspace A (α : ℂ)).starProjection_isSymmetric

/-- Every `spectralProj A α` is an idempotent linear operator. -/
lemma spectralProj_isIdempotentElem (A : H →ₗ[ℂ] H) (α : ℝ) :
    IsIdempotentElem (spectralProj A α) := by
  rw [IsIdempotentElem]
  ext x
  rw [mul_apply_eq_comp, spectralProj_apply, spectralProj_apply]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ x)

/-- Every `spectralProj A α` is a symmetric projection. -/
lemma spectralProj_isSymmetricProjection (A : H →ₗ[ℂ] H) (α : ℝ) :
    (spectralProj A α).IsSymmetricProjection :=
  ⟨spectralProj_isIdempotentElem A α, spectralProj_isSymmetric A α⟩

/-- Every `spectralProj A α` is a star projection. -/
lemma spectralProj_isStarProjection (A : H →ₗ[ℂ] H) (α : ℝ) :
    IsStarProjection (spectralProj A α) :=
  LinearMap.isStarProjection_iff_isSymmetricProjection.mpr
    (spectralProj_isSymmetricProjection A α)

/-- Every `spectralProj A α` is a positive operator. -/
lemma spectralProj_isPositive (A : H →ₗ[ℂ] H) (α : ℝ) : (spectralProj A α).IsPositive :=
  (spectralProj_isSymmetricProjection A α).isPositive

/-- `spectralProj A α` vanishes outside `realSpectrum A`. -/
lemma spectralProj_eq_zero_of_notMem {A : H →ₗ[ℂ] H} {α : ℝ} (hα : α ∉ realSpectrum A) :
    spectralProj A α = 0 := by
  rw [mem_realSpectrum_iff, Module.End.hasEigenvalue_iff, not_not] at hα
  rw [spectralProj_def, hα, Submodule.starProjection_bot]
  rfl

/-- An eigenvalue $\alpha$ has nonzero spectral projection if and only if
$\alpha \in \sigma(\hat{A})$. -/
lemma spectralProj_ne_zero_iff {A : H →ₗ[ℂ] H} {α : ℝ} :
    spectralProj A α ≠ 0 ↔ α ∈ realSpectrum A := by
  rw [mem_realSpectrum_iff, Module.End.hasEigenvalue_iff, not_iff_comm, not_not]
  constructor
  · intro h
    rw [spectralProj_def, h, Submodule.starProjection_bot]
    rfl
  · intro h
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxproj : spectralProj A α x = x := by
      rw [spectralProj_apply]
      exact Submodule.starProjection_eq_self_iff.mpr hx
    rw [h, LinearMap.zero_apply] at hxproj
    exact hxproj.symm

/-- `spectralProj A α` coincides with the indicator functional calculus $\chi_{\{\alpha\}}(\hat{A})$
for a symmetric operator `A`. -/
lemma spectralProj_eq_cfc {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (α : ℝ) :
    spectralProj A α = LinearMap.IsSymmetric.cfc hA (({α} : Set ℝ).indicator 1) := by
  have hsub : Module.End.pointSpectralSubspace A ({α} : Set ℝ) =
      Module.End.eigenspace A (α : ℂ) := by
    simp [Module.End.pointSpectralSubspace_eq_iSup]
  have hcoe := LinearMap.IsSymmetric.coe_starProjection_pointSpectralSubspace hA {α}
  rw [spectralProj_def, ← hsub]
  exact hcoe

/-- The range of `spectralProj A α` coincides with the `α`-eigenspace of `A`. -/
lemma range_spectralProj_eq_eigenspace (A : H →ₗ[ℂ] H) (α : ℝ) :
    LinearMap.range (spectralProj A α) = Module.End.eigenspace A (α : ℂ) := by
  ext x
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨ψ, rfl⟩
    rw [spectralProj_apply]
    exact Submodule.starProjection_apply_mem _ ψ
  · intro hx
    refine ⟨x, ?_⟩
    rw [spectralProj_apply]
    exact Submodule.starProjection_eq_self_iff.mpr hx

/-- The `α`-eigenspace and its orthogonal complement have trivial intersection and span `H`. -/
lemma isCompl_eigenspace_orthogonal (A : H →ₗ[ℂ] H) (α : ℝ) :
    IsCompl (Module.End.eigenspace A (α : ℂ)) (Module.End.eigenspace A (α : ℂ))ᗮ := by
  let U := Module.End.eigenspace A (α : ℂ)
  refine ⟨Submodule.disjoint_def.mpr fun x hx1 hx2 ↦ inner_self_eq_zero.mp (hx2 x hx1),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ Submodule.mem_sup.mpr
      ⟨U.starProjection x, U.starProjection_apply_mem x, x - U.starProjection x,
        U.sub_starProjection_mem_orthogonal x, add_sub_cancel _ _⟩)⟩

/-- Action of `spectralProj A α` on an ordered eigenvector of a symmetric operator `A`. -/
lemma spectralProj_apply_eigenvectorBasis {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) {n : ℕ}
    (hn : Module.finrank ℂ H = n) (α : ℝ) (i : Fin n) :
    spectralProj A α (hA.eigenvectorBasis hn i) =
      if hA.eigenvalues hn i = α then hA.eigenvectorBasis hn i else 0 := by
  rw [spectralProj_eq_cfc hA α, LinearMap.IsSymmetric.cfc_apply_eigenvectorBasis hA hn]
  by_cases h : hA.eigenvalues hn i = α
  · simp [h]
  · simp [h]

/-- Distinct spectral projections of a symmetric operator are mutually orthogonal. -/
lemma spectralProj_mul_of_ne {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) {α β : ℝ} (hαβ : α ≠ β) :
    spectralProj A α * spectralProj A β = 0 := by
  rw [spectralProj_eq_cfc hA α, spectralProj_eq_cfc hA β,
    ← LinearMap.IsSymmetric.cfc_mul hA]
  have hzero : ({α} : Set ℝ).indicator (1 : ℝ → ℝ) * ({β} : Set ℝ).indicator 1 = 0 := by
    ext x
    by_cases h1 : x = α
    · subst h1; simp [hαβ]
    · simp [h1]
  rw [hzero, LinearMap.IsSymmetric.cfc_zero hA]

/-- Spectral projections of a symmetric operator are pairwise orthogonal for arbitrary `α, β`. -/
lemma spectralProj_mul {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (α β : ℝ) :
    spectralProj A α * spectralProj A β = if α = β then spectralProj A α else 0 := by
  by_cases h : α = β
  · subst h
    simp [(spectralProj_isIdempotentElem A α).eq]
  · simp [h, spectralProj_mul_of_ne hA h]

/-- Resolution of the identity:
$\sum_{\alpha \in \sigma(\hat{A})} \hat{\Pi}(\hat{A} = \alpha) = 1$. -/
theorem sum_spectralProj_eq_one {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) :
    ∑ α ∈ realSpectrum A, spectralProj A α = 1 := by
  refine (hA.eigenvectorBasis rfl).toBasis.ext fun i ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.sum_apply,
    spectralProj_apply_eigenvectorBasis hA rfl, one_apply_eq_self]
  rw [Finset.sum_ite_eq]
  simp [eigenvalues_mem_realSpectrum hA rfl i]

/-- Spectral decomposition:
$\sum_{\alpha \in \sigma(\hat{A})} \alpha \hat{\Pi}(\hat{A} = \alpha) = \hat{A}$. -/
theorem sum_smul_spectralProj_eq_self {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) :
    ∑ α ∈ realSpectrum A, (α : ℂ) • spectralProj A α = A := by
  refine (hA.eigenvectorBasis rfl).toBasis.ext fun i ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.sum_apply, LinearMap.smul_apply,
    spectralProj_apply_eigenvectorBasis hA rfl, hA.apply_eigenvectorBasis rfl i]
  have hsum : (∑ α ∈ realSpectrum A, (α : ℂ) •
      (if hA.eigenvalues rfl i = α then hA.eigenvectorBasis rfl i else 0)) =
      ∑ α ∈ realSpectrum A, if hA.eigenvalues rfl i = α then
        (α : ℂ) • hA.eigenvectorBasis rfl i else 0 := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq]
  simp [eigenvalues_mem_realSpectrum hA rfl i]

/-- The spectral projection family of `A : H →ₗ[ℂ] H` packaged as a finitely supported function
`ℝ →₀ (H →ₗ[ℂ] H)`. -/
noncomputable def spectralMeasurement (A : H →ₗ[ℂ] H) : ℝ →₀ (H →ₗ[ℂ] H) :=
  Finsupp.onFinset (realSpectrum A) (spectralProj A)
    (fun _ hα ↦ by
      by_contra hnot
      exact hα (spectralProj_eq_zero_of_notMem hnot))

/-- Evaluation of `spectralMeasurement A` at any `α : ℝ` gives `spectralProj A α`. -/
@[simp, grind =]
lemma spectralMeasurement_apply (A : H →ₗ[ℂ] H) (α : ℝ) :
    spectralMeasurement A α = spectralProj A α := by
  rw [spectralMeasurement, Finsupp.onFinset_apply]

/-- Support of `spectralMeasurement A` is contained in `realSpectrum A`. -/
lemma support_spectralMeasurement_subset (A : H →ₗ[ℂ] H) :
    (spectralMeasurement A).support ⊆ realSpectrum A := by
  rw [spectralMeasurement]
  exact Finsupp.support_onFinset_subset

/-- The spectral projection family of a symmetric observable is a `QuantumInformation` projective
measurement. -/
theorem isProjectiveMeasurement_spectralMeasurement {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) :
    QuantumInformation.IsProjectiveMeasurement (spectralMeasurement A) := by
  refine (QuantumInformation.isProjectiveMeasurement_iff _).mpr ⟨fun α ↦ ?_, fun α β hαβ ↦ ?_, ?_⟩
  · rw [spectralMeasurement_apply]
    exact spectralProj_isStarProjection A α
  · rw [spectralMeasurement_apply, spectralMeasurement_apply]
    exact spectralProj_mul_of_ne hA hαβ
  · rw [Finsupp.sum_of_support_subset _ (support_spectralMeasurement_subset A) (fun _ T ↦ T)
      (fun _ _ ↦ rfl)]
    simp_rw [spectralMeasurement_apply]
    exact sum_spectralProj_eq_one hA

/-- Two symmetric observables commute if and only if all pairs of their spectral projections
commute. -/
theorem commute_iff_forall_spectralProj {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    Commute A B ↔
      ∀ α ∈ realSpectrum A, ∀ β ∈ realSpectrum B,
        Commute (spectralProj A α) (spectralProj B β) := by
  constructor
  · intro hAB α _ β _
    rw [spectralProj_eq_cfc hA α, spectralProj_eq_cfc hB β]
    have h1 : Commute (LinearMap.IsSymmetric.cfc hB (({β} : Set ℝ).indicator 1)) A :=
      (LinearMap.IsSymmetric.commute_cfc hB hAB (({β} : Set ℝ).indicator 1)).symm
    exact (LinearMap.IsSymmetric.commute_cfc hA h1 (({α} : Set ℝ).indicator 1)).symm
  · intro hcomm
    rw [← sum_smul_spectralProj_eq_self hA, ← sum_smul_spectralProj_eq_self hB]
    exact Commute.sum_left (realSpectrum A) _ _ fun α hα ↦
      Commute.sum_right (realSpectrum B) _ _ fun β hβ ↦
        (hcomm α hα β hβ).smul_left (α : ℂ) |>.smul_right (β : ℂ)

/-- Two symmetric observables have zero commutator `[A, B] = 0` if and only if all pairs of their
spectral projections commute. -/
theorem commutatorOp_eq_zero_iff_forall_spectralProj {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    QuantumInformation.commutatorOp A B = 0 ↔
      ∀ α ∈ realSpectrum A, ∀ β ∈ realSpectrum B,
        Commute (spectralProj A α) (spectralProj B β) := by
  rw [QuantumInformation.commutatorOp_eq_zero_iff_commute,
    commute_iff_forall_spectralProj hA hB]

/-- **Rehder's lemma**: two star projections `P, Q : H →ₗ[ℂ] H` commute if and only if
`P * Q * P = Q * P * Q`. -/
theorem commute_iff_mul_mul_eq_of_isStarProjection {P Q : H →ₗ[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    Commute P Q ↔ P * Q * P = Q * P * Q := by
  constructor
  · intro h
    calc
      P * Q * P = P * (P * Q) := by rw [mul_assoc, ← h.eq]
      _ = P * Q := by rw [← mul_assoc, hP.isIdempotentElem.eq]
      _ = Q * P := h.eq
      _ = Q * (Q * P) := by rw [← mul_assoc, hQ.isIdempotentElem.eq]
      _ = Q * P * Q := by rw [mul_assoc, ← h.eq]
  · intro hPQP
    let D : H →ₗ[ℂ] H := P * Q - Q * P
    have hD_symm : star D * D = 0 := by
      have hstarP : star P = P := hP.isSelfAdjoint.star_eq
      have hstarQ : star Q = Q := hQ.isSelfAdjoint.star_eq
      have hPP : P * P = P := hP.isIdempotentElem.eq
      have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
      have h1 : Q * P * (P * Q) = Q * P * Q := by
        calc
          Q * P * (P * Q) = Q * (P * P) * Q := by simp only [mul_assoc]
          _ = Q * P * Q := by rw [hPP]
      have h2 : Q * P * (Q * P) = P * Q * P := by
        calc
          Q * P * (Q * P) = Q * P * Q * P := (mul_assoc _ _ _).symm
          _ = P * Q * P * P := by rw [← hPQP]
          _ = P * Q * (P * P) := mul_assoc _ _ _
          _ = P * Q * P := by rw [hPP]
      have h3 : P * Q * (P * Q) = Q * P * Q := by
        calc
          P * Q * (P * Q) = P * Q * P * Q := (mul_assoc _ _ _).symm
          _ = Q * P * Q * Q := by rw [hPQP]
          _ = Q * P * (Q * Q) := mul_assoc _ _ _
          _ = Q * P * Q := by rw [hQQ]
      have h4 : P * Q * (Q * P) = P * Q * P := by
        calc
          P * Q * (Q * P) = P * (Q * Q) * P := by simp only [mul_assoc]
          _ = P * Q * P := by rw [hQQ]
      calc
        star D * D = (Q * P - P * Q) * (P * Q - Q * P) := by
          simp [D, star_sub, star_mul, hstarP, hstarQ]
        _ = Q * P * (P * Q) - Q * P * (Q * P) - P * Q * (P * Q) + P * Q * (Q * P) := by
          noncomm_ring
        _ = Q * P * Q - P * Q * P - Q * P * Q + P * Q * P := by rw [h1, h2, h3, h4]
        _ = 0 := by abel
    have hD0 : D = 0 := by
      ext x
      have hinner : ⟪D x, D x⟫_ℂ = 0 := by
        have hadj : ⟪D x, D x⟫_ℂ = ⟪x, (star D * D) x⟫_ℂ := by
          rw [mul_apply_eq_comp, LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right]
        rw [hadj, hD_symm, LinearMap.zero_apply, inner_zero_right]
      exact inner_self_eq_zero.mp hinner
    exact sub_eq_zero.mp hD0

end SpectralTheory

section PureStateSeparation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pure states separate complex linear operators: if `⟪ψ, C ψ⟫_ℂ = ⟪ψ, D ψ⟫_ℂ` for all
normalized states `ψ`, then `C = D`. -/
theorem ext_normalizedState_inner_self {C D : H →ₗ[ℂ] H}
    (h : ∀ ψ : H, QuantumInformation.IsNormalizedState ψ → ⟪ψ, C ψ⟫_ℂ = ⟪ψ, D ψ⟫_ℂ) :
    C = D := by
  rw [← ext_inner_map]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hunit : QuantumInformation.IsNormalizedState ((‖x‖⁻¹ : ℂ) • x) := by
      rw [← Complex.ofReal_inv, Complex.coe_smul]
      exact QuantumInformation.isNormalizedState_smul_inv_norm hx
    have hu := congrArg star (h ((‖x‖⁻¹ : ℂ) • x) hunit)
    rw [Complex.star_def, inner_conj_symm, inner_conj_symm] at hu
    simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, map_inv₀] at hu
    have hinv : (‖x‖⁻¹ : ℂ) * (‖x‖⁻¹ : ℂ) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hnx))
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr hnx))
    have hu' : (‖x‖⁻¹ : ℂ) * (‖x‖⁻¹ : ℂ) * ⟪C x, x⟫_ℂ =
        (‖x‖⁻¹ : ℂ) * (‖x‖⁻¹ : ℂ) * ⟪D x, x⟫_ℂ := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hu
    exact mul_left_cancel₀ hinv hu'

end PureStateSeparation

end Papers.arxiv_2502_00546
