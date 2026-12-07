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

public import Papers.arxiv_2502_15615.QuantumSystem

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Lüders' State Update Rule and Counterfactual Propositions

Formalization of Section 3 of Tezzin, Amaral, and Hance (*Phys. Rev. A* 112, 052208,
`arXiv:2502.15615v3`). Develops the orthogonal subspace splitting associated with spectral
projections, the unnormalized Lüders channel `ludersOp`, the normalized Lüders state update
`ludersUpdateVal` and `ludersUpdate`, its action on pure states, certainty after update,
pure-state convex decomposition consistency, and the disjoint-union and point-decomposition
identities.

## Main declarations

- `Papers.arxiv_2502_15615.spectralProj_minimal`,
  `Papers.arxiv_2502_15615.spectralProj_add_compl`,
  `Papers.arxiv_2502_15615.prob_pure_eq_one_iff`: orthogonal decomposition and closest-state
  approximation onto point-spectral subspaces.
- `Papers.arxiv_2502_15615.ludersOpVal`, `Papers.arxiv_2502_15615.ludersOp`: unnormalized
  Lüders operations $\hat{\Pi}(\hat{A}=\alpha)\hat{\rho}\hat{\Pi}(\hat{A}=\alpha)$ and
  $\sum_{\alpha \in \Delta}\hat{\Pi}(\hat{A}=\alpha)\hat{\rho}\hat{\Pi}(\hat{A}=\alpha)$.
- `Papers.arxiv_2502_15615.ludersUpdateVal`, `Papers.arxiv_2502_15615.ludersUpdate`:
  normalized Lüders state updates $T_{[\hat{A}=\alpha]}(\hat{\rho})$ and
  $T_{[\hat{A}\in\Delta]}(\hat{\rho})$ under positive outcome probability.
- `Papers.arxiv_2502_15615.condObsProb`: classical conditional probability
  $P_{\hat{\rho}}^{\hat{A}}(\Sigma \mid \Delta)$ within the spectrum of $\hat{A}$.
- `Papers.arxiv_2502_15615.ludersUpdate_eq_sum_disjoint`,
  `Papers.arxiv_2502_15615.ludersUpdate_eq_sum_points`,
  `Papers.arxiv_2502_15615.ludersUpdateVal_eq_sum_pure`: convex-mixture consistency identities.

## Source correspondence

- `main.tex` (`arXiv:2502.15615v3`, Section 3 `sec:stateUpdate`):
  - Orthogonal complement & minimal distance, Eqs. (11)–(13)
    (`eq:orthocomplement`, `eq:minimizeDistance`, `ll. 168–180`): `spectralProj_add_compl`,
    `spectralProj_inner_compl`, `spectralProj_minimal`, `spectralProj_minimal_unique`,
    `prob_pure_eq_one_iff`.
  - Pure-state and general-state Lüders update, Eqs. (14)–(16)
    (`eq:pureLudersMapping`, `eq:firstLuders`, `ll. 182–197`) and pure-state decomposition
    mixture, Eqs. (17)–(19) (`ll. 201–218`): `ludersUpdateVal`, `ludersUpdateVal_pure`,
    `ludersUpdateVal_eq_sum_pure`, `ludersUpdateVal_eq_sum_pure_weights`.
  - Conditional probability & consistency on composite events, Eqs. (20)–(23)
    (`eq:standardConditionalProbability`, `eq:convexUpdate`, `eq:convexUpdatePoints`,
    `eq:LudersFinal`, `ll. 220–239`): `condObsProb`, `ludersUpdate`, `ludersUpdate_eq_sum_disjoint`,
    `ludersUpdate_eq_sum_points`, `prob_ludersUpdate_same`, `prob_ludersUpdate_self`.

## Formalization Notes

None for Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2502_15615

open scoped InnerProductSpace ComplexOrder

section SpectralSubspaceSplitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Every vector splits orthogonally along a spectral projection and its complement:
$\hat{\Pi}(\hat{A} \in \Delta)\psi + \hat{\Pi}(\hat{A} \in \Delta^c)\psi = \psi$. -/
lemma spectralProj_add_compl (A : Observable H) (Δ : Set (Spectrum A)) (ψ : H) :
    spectralProj A Δ ψ + spectralProj A Δᶜ ψ = ψ := by
  rw [spectralProj_compl, sub_apply, one_apply_eq_self, add_sub_cancel]

/-- The spectral components $\hat{\Pi}(\hat{A} \in \Delta)\psi$ and
$\hat{\Pi}(\hat{A} \in \Delta^c)\psi$ are orthogonal. -/
lemma spectralProj_inner_compl (A : Observable H) (Δ : Set (Spectrum A)) (ψ : H) :
    ⟪spectralProj A Δ ψ, spectralProj A Δᶜ ψ⟫_ℂ = 0 := by
  have hmul : spectralProj A Δ * spectralProj A Δᶜ = 0 :=
    spectralProj_mul_eq_zero_of_disjoint A disjoint_compl_right
  have hsym : IsSelfAdjoint (spectralProj A Δ) := spectralProj_isSelfAdjoint A Δ
  calc
    ⟪spectralProj A Δ ψ, spectralProj A Δᶜ ψ⟫_ℂ
        = ⟪ψ, (ContinuousLinearMap.adjoint (spectralProj A Δ)) (spectralProj A Δᶜ ψ)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪ψ, (spectralProj A Δ * spectralProj A Δᶜ) ψ⟫_ℂ := by
          rw [← ContinuousLinearMap.star_eq_adjoint, hsym.star_eq]; rfl
    _ = 0 := by simp [hmul]

/-- Among vectors in the point-spectral subspace for $\Delta$, $\hat{\Pi}(\hat{A} \in \Delta)\psi$
minimizes the Hilbert-space distance to $\psi$. -/
lemma spectralProj_minimal (A : Observable H) (Δ : Set (Spectrum A)) (ψ : H) :
    ‖ψ - spectralProj A Δ ψ‖ =
      ⨅ φ : Module.End.pointSpectralSubspace (A.1 : H →ₗ[ℂ] H) (Spectrum.val '' Δ),
        ‖ψ - φ‖ := by
  rw [spectralProj_eq_pointSpectralSubspace]
  exact Submodule.starProjection_minimal ψ

/-- `spectralProj A Δ ψ` is the unique minimizer of the distance to `ψ` in the point-spectral
subspace for $\Delta$. -/
lemma spectralProj_minimal_unique (A : Observable H) (Δ : Set (Spectrum A)) (ψ : H)
    {φ : Module.End.pointSpectralSubspace (A.1 : H →ₗ[ℂ] H) (Spectrum.val '' Δ)}
    (hmin : ‖ψ - φ‖ = ‖ψ - spectralProj A Δ ψ‖) :
    (φ : H) = spectralProj A Δ ψ := by
  let K := Module.End.pointSpectralSubspace (A.1 : H →ₗ[ℂ] H) (Spectrum.val '' Δ)
  have hmem : spectralProj A Δ ψ ∈ K := by
    rw [spectralProj_eq_pointSpectralSubspace]
    exact K.range_starProjection ▸ LinearMap.mem_range_self (K.starProjection : H →ₗ[ℂ] H) ψ
  have hdiff : spectralProj A Δ ψ - (φ : H) ∈ K := K.sub_mem hmem φ.2
  have horth_orth : ψ - spectralProj A Δ ψ ∈ Kᗮ := by
    rw [spectralProj_eq_pointSpectralSubspace]
    exact Submodule.sub_starProjection_mem_orthogonal (K := K) ψ
  have horth : ⟪ψ - spectralProj A Δ ψ, spectralProj A Δ ψ - (φ : H)⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (horth_orth _ hdiff)
  have hsum : (ψ - spectralProj A Δ ψ) + (spectralProj A Δ ψ - (φ : H)) = ψ - (φ : H) :=
    sub_add_sub_cancel _ _ _
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hsum, hmin, ← sq, ← sq] at hsq
  have hz : ‖spectralProj A Δ ψ - (φ : H)‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

/-- A unit vector $\psi$ assigns Born probability $1$ to $[\hat{A} \in \Delta]$ if and only if
$\hat{\Pi}(\hat{A} \in \Delta)\psi = \psi$. -/
theorem prob_pure_eq_one_iff_spectralProj (ψ : H) (hψ : ‖ψ‖ = 1) (A : Observable H)
    (Δ : Set (Spectrum A)) :
    prob (QuantumState.pure ψ hψ) A Δ = 1 ↔ spectralProj A Δ ψ = ψ := by
  have hproj : IsStarProjection (spectralProj A Δ) := spectralProj_isStarProjection A Δ
  have hnorm : ‖spectralProj A Δ ψ‖ ^ 2 = prob (QuantumState.pure ψ hψ) A Δ := by
    rw [prob_pure]
    have hip : ⟪ψ, spectralProj A Δ ψ⟫_ℂ = ⟪spectralProj A Δ ψ, spectralProj A Δ ψ⟫_ℂ := by
      calc
        ⟪ψ, spectralProj A Δ ψ⟫_ℂ
            = ⟪ψ, (spectralProj A Δ * spectralProj A Δ) ψ⟫_ℂ := by
              rw [hproj.isIdempotentElem.eq]
        _ = ⟪ψ, spectralProj A Δ (spectralProj A Δ ψ)⟫_ℂ := rfl
        _ = ⟪(ContinuousLinearMap.adjoint (spectralProj A Δ)) ψ, spectralProj A Δ ψ⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪spectralProj A Δ ψ, spectralProj A Δ ψ⟫_ℂ := by
            rw [← ContinuousLinearMap.star_eq_adjoint, (spectralProj_isSelfAdjoint A Δ).star_eq]
    change ‖spectralProj A Δ ψ‖ ^ 2 = (⟪ψ, spectralProj A Δ ψ⟫_ℂ).re
    have hre : ⟪spectralProj A Δ ψ, spectralProj A Δ ψ⟫_ℂ =
        ((‖spectralProj A Δ ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hip, hre, Complex.ofReal_re]
  have hpyth : ‖spectralProj A Δ ψ‖ ^ 2 + ‖ψ - spectralProj A Δ ψ‖ ^ 2 = 1 := by
    have horth : ⟪spectralProj A Δ ψ, ψ - spectralProj A Δ ψ⟫_ℂ = 0 := by
      have hsub : ψ - spectralProj A Δ ψ = spectralProj A Δᶜ ψ := by
        rw [spectralProj_compl, sub_apply, one_apply_eq_self]
      rw [hsub]
      exact spectralProj_inner_compl A Δ ψ
    have hsum : spectralProj A Δ ψ + (ψ - spectralProj A Δ ψ) = ψ := add_sub_cancel _ _
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [hsum, hψ, mul_one, ← sq, ← sq] at hsq
    exact hsq.symm
  constructor
  · intro hp
    rw [hp] at hnorm
    have hz : ‖ψ - spectralProj A Δ ψ‖ ^ 2 = 0 := by linarith
    have hz0 : ‖ψ - spectralProj A Δ ψ‖ = 0 := sq_eq_zero_iff.mp hz
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz0)).symm
  · intro hfix
    rw [← hnorm, hfix, hψ, one_pow]

/-- A pure state $|\psi\rangle\langle\psi|$ assigns probability $1$ to $[\hat{A} \in \Delta]$ if
and only if $\psi$ lies in the point-spectral subspace for $\Delta$. -/
theorem prob_pure_eq_one_iff (ψ : H) (hψ : ‖ψ‖ = 1) (A : Observable H)
    (Δ : Set (Spectrum A)) :
    prob (QuantumState.pure ψ hψ) A Δ = 1 ↔
      ψ ∈ Module.End.pointSpectralSubspace (A.1 : H →ₗ[ℂ] H) (Spectrum.val '' Δ) := by
  rw [prob_pure_eq_one_iff_spectralProj, spectralProj_eq_pointSpectralSubspace,
    Submodule.starProjection_eq_self_iff]

/-- A pure state $|\psi\rangle\langle\psi|$ assigns probability $1$ to $[\hat{A} = \alpha]$ if
and only if $\psi$ is an $\alpha$-eigenvector of $\hat{A}$. -/
theorem probVal_pure_eq_one_iff (ψ : H) (hψ : ‖ψ‖ = 1) (A : Observable H)
    (α : Spectrum A) :
    probVal (QuantumState.pure ψ hψ) A α = 1 ↔
      A.1 ψ = (α.val : ℂ) • ψ := by
  rw [← prob_singleton, prob_pure_eq_one_iff_spectralProj, spectralProj_singleton,
    spectralProjVal_apply_eq_self_iff]

end SpectralSubspaceSplitting

section OperatorPositivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Conjugating a positive operator by a self-adjoint operator yields a positive operator. -/
lemma isPositive_mul_conj_of_isSelfAdjoint {P ρ : H →L[ℂ] H}
    (hP : IsSelfAdjoint P) (hρ : ρ.IsPositive) : (P * ρ * P).IsPositive := by
  have hlin : (ρ : H →ₗ[ℂ] H).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff ρ).mp hρ
  rw [← ContinuousLinearMap.isPositive_toLinearMap_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · intro x y
    calc
      ⟪(P * ρ * P : H →ₗ[ℂ] H) x, y⟫_ℂ
          = ⟪P (ρ (P x)), y⟫_ℂ := rfl
      _ = ⟪ρ (P x), (ContinuousLinearMap.adjoint P) y⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right _ _ _ |>.symm
      _ = ⟪ρ (P x), P y⟫_ℂ := by rw [← ContinuousLinearMap.star_eq_adjoint, hP.star_eq]
      _ = ⟪P x, ρ (P y)⟫_ℂ := hlin.isSymmetric (P x) (P y)
      _ = ⟪x, (ContinuousLinearMap.adjoint P) (ρ (P y))⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right _ _ _ |>.symm
      _ = ⟪x, (P * ρ * P : H →ₗ[ℂ] H) y⟫_ℂ := by
          rw [← ContinuousLinearMap.star_eq_adjoint, hP.star_eq]; rfl
  · have hre : 0 ≤ RCLike.re ⟪(ρ : H →ₗ[ℂ] H) (P x), P x⟫_ℂ := hlin.re_inner_nonneg_left (P x)
    have heq : ⟪((P * ρ * P : H →L[ℂ] H) : H →ₗ[ℂ] H) x, x⟫_ℂ =
        ⟪(ρ : H →ₗ[ℂ] H) (P x), P x⟫_ℂ := by
      calc
        ⟪((P * ρ * P : H →L[ℂ] H) : H →ₗ[ℂ] H) x, x⟫_ℂ
            = ⟪P (ρ (P x)), x⟫_ℂ := rfl
        _ = ⟪(ContinuousLinearMap.adjoint P) (ρ (P x)), x⟫_ℂ := by
            rw [← ContinuousLinearMap.star_eq_adjoint, hP.star_eq]
        _ = ⟪(ρ : H →ₗ[ℂ] H) (P x), P x⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [heq]
    exact hre

end OperatorPositivity

section TraceVanishing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- A positive operator with zero trace vanishes identically. -/
lemma eq_zero_of_isPositive_of_trace_eq_zero {T : H →L[ℂ] H} (hT : T.IsPositive)
    (htr : LinearMap.trace ℂ H (T : H →ₗ[ℂ] H) = 0) : T = 0 := by
  have hlin : (T : H →ₗ[ℂ] H).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff T).mp hT
  let b := hlin.isSymmetric.eigenvectorBasis rfl
  let μ := hlin.isSymmetric.eigenvalues rfl
  have hbo := orthonormal_iff_ite.mp b.orthonormal
  have hspec : (T : H →ₗ[ℂ] H) = ∑ i : Fin (Module.finrank ℂ H),
      (μ i : ℂ) • (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) := by
    ext x
    rw [← b.sum_repr' x]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (T : H →ₗ[ℂ] H) (b j) = (μ j : ℂ) • b j :=
      hlin.isSymmetric.apply_eigenvectorBasis rfl j
    rw [hj, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hbo i j, hij]
    · intro hjmem
      exact absurd (Finset.mem_univ j) hjmem
  have hsum : ∑ i : Fin (Module.finrank ℂ H), μ i = 0 := by
    have htr' : LinearMap.trace ℂ H (T : H →ₗ[ℂ] H) =
        ∑ i : Fin (Module.finrank ℂ H), (μ i : ℂ) := by
      have hcon := congrArg (LinearMap.trace ℂ H) hspec
      simpa [InnerProductSpace.trace_rankOne] using hcon
    rw [htr, ← Complex.ofReal_sum, ← Complex.ofReal_zero] at htr'
    exact (Complex.ofReal_injective htr').symm
  have hzero : ∀ i, μ i = 0 := by
    have hle := Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ hlin.nonneg_eigenvalues rfl i) |>.mp hsum
    exact fun i ↦ hle i (Finset.mem_univ i)
  ext x
  rw [← b.sum_repr' x]
  simp only [map_sum, map_smul, zero_apply, smul_zero, Finset.sum_const_zero]
  apply Finset.sum_eq_zero
  intro i _
  have hev : T (b i) = (μ i : ℂ) • b i :=
    hlin.isSymmetric.apply_eigenvectorBasis rfl i
  rw [hev, hzero i, Complex.ofReal_zero, zero_smul, smul_zero]

end TraceVanishing

section UnnormalizedLuders

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- If a positive operator $\hat{\rho}$ has $\mathrm{tr}(\hat{\rho} P) = 0$ for a star
projection $P$, then $P \hat{\rho} P = 0$. -/
lemma proj_mul_pos_mul_proj_eq_zero {P ρ : H →L[ℂ] H}
    (hP : IsStarProjection P) (hρ : ρ.IsPositive)
    (htr : LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) * (P : H →ₗ[ℂ] H)) = 0) :
    P * ρ * P = 0 := by
  refine eq_zero_of_isPositive_of_trace_eq_zero
    (isPositive_mul_conj_of_isSelfAdjoint hP.isSelfAdjoint hρ) ?_
  calc
    LinearMap.trace ℂ H ((P * ρ * P : H →L[ℂ] H) : H →ₗ[ℂ] H)
        = LinearMap.trace ℂ H ((P : H →ₗ[ℂ] H) * ((ρ : H →ₗ[ℂ] H) * (P : H →ₗ[ℂ] H))) := by
          simp [ContinuousLinearMap.toLinearMap_mul, mul_assoc]
    _ = LinearMap.trace ℂ H (((ρ : H →ₗ[ℂ] H) * (P : H →ₗ[ℂ] H)) * (P : H →ₗ[ℂ] H)) :=
        LinearMap.trace_mul_comm ℂ _ _
    _ = LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) * ((P * P : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
        simp [ContinuousLinearMap.toLinearMap_mul, mul_assoc]
    _ = LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) * (P : H →ₗ[ℂ] H)) := by
        rw [hP.isIdempotentElem.eq]
    _ = 0 := htr

/-- Unnormalized single-eigenvalue Lüders operator
$\hat{\Pi}(\hat{A} = \alpha) \hat{\rho} \hat{\Pi}(\hat{A} = \alpha)$. -/
noncomputable def ludersOpVal (A : Observable H) (α : Spectrum A) (ρ : H →L[ℂ] H) : H →L[ℂ] H :=
  spectralProjVal A α * ρ * spectralProjVal A α

lemma ludersOpVal_def (A : Observable H) (α : Spectrum A) (ρ : H →L[ℂ] H) :
    ludersOpVal A α ρ = spectralProjVal A α * ρ * spectralProjVal A α :=
  rfl

@[simp]
lemma ludersOpVal_zero (A : Observable H) (α : Spectrum A) : ludersOpVal A α 0 = 0 := by
  simp [ludersOpVal_def]

@[simp]
lemma ludersOpVal_add (A : Observable H) (α : Spectrum A) (ρ₁ ρ₂ : H →L[ℂ] H) :
    ludersOpVal A α (ρ₁ + ρ₂) = ludersOpVal A α ρ₁ + ludersOpVal A α ρ₂ := by
  simp [ludersOpVal_def, mul_add, add_mul]

@[simp]
lemma ludersOpVal_smul (A : Observable H) (α : Spectrum A) (c : ℂ) (ρ : H →L[ℂ] H) :
    ludersOpVal A α (c • ρ) = c • ludersOpVal A α ρ := by
  simp [ludersOpVal_def]

lemma ludersOpVal_sum {ι : Type*} (A : Observable H) (α : Spectrum A) (s : Finset ι)
    (f : ι → (H →L[ℂ] H)) :
    ludersOpVal A α (∑ i ∈ s, f i) = ∑ i ∈ s, ludersOpVal A α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

lemma ludersOpVal_isPositive (A : Observable H) (α : Spectrum A) {ρ : H →L[ℂ] H}
    (hρ : ρ.IsPositive) : (ludersOpVal A α ρ).IsPositive :=
  isPositive_mul_conj_of_isSelfAdjoint (spectralProjVal_isSelfAdjoint A α) hρ

lemma ludersOpVal_isSelfAdjoint (A : Observable H) (α : Spectrum A) {ρ : H →L[ℂ] H}
    (hρ : IsSelfAdjoint ρ) : IsSelfAdjoint (ludersOpVal A α ρ) := by
  rw [ludersOpVal_def, IsSelfAdjoint, star_mul, star_mul,
    (spectralProjVal_isSelfAdjoint A α).star_eq, hρ.star_eq, mul_assoc]

lemma trace_ludersOpVal (ρ : QuantumState H) (A : Observable H) (α : Spectrum A) :
    LinearMap.trace ℂ H (ludersOpVal A α ρ.1 : H →ₗ[ℂ] H) = (probVal ρ A α : ℂ) := by
  rw [ludersOpVal_def, coe_probVal, expectationC_def]
  calc
    LinearMap.trace ℂ H ((spectralProjVal A α * ρ.1 * spectralProjVal A α : H →L[ℂ] H) :
        H →ₗ[ℂ] H)
        = LinearMap.trace ℂ H
            ((spectralProjVal A α : H →ₗ[ℂ] H) *
              ((ρ.1 : H →ₗ[ℂ] H) * (spectralProjVal A α : H →ₗ[ℂ] H))) := by
          simp [ContinuousLinearMap.toLinearMap_mul, mul_assoc]
    _ = LinearMap.trace ℂ H
          (((ρ.1 : H →ₗ[ℂ] H) * (spectralProjVal A α : H →ₗ[ℂ] H)) *
            (spectralProjVal A α : H →ₗ[ℂ] H)) := LinearMap.trace_mul_comm ℂ _ _
    _ = LinearMap.trace ℂ H
          ((ρ.1 : H →ₗ[ℂ] H) * ((spectralProjVal A α * spectralProjVal A α : H →L[ℂ] H) :
            H →ₗ[ℂ] H)) := by simp [ContinuousLinearMap.toLinearMap_mul, mul_assoc]
    _ = LinearMap.trace ℂ H ((ρ.1 : H →ₗ[ℂ] H) * (spectralProjVal A α : H →ₗ[ℂ] H)) := by
        rw [(spectralProjVal_isIdempotentElem A α).eq]

lemma ludersOpVal_pure (ψ : H) (hψ : ‖ψ‖ = 1) (A : Observable H) (α : Spectrum A) :
    ludersOpVal A α (QuantumState.pure ψ hψ).1 =
      InnerProductSpace.rankOne ℂ (spectralProjVal A α ψ) (spectralProjVal A α ψ) := by
  ext x
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (spectralProjVal_isSelfAdjoint A α))
  calc
    ludersOpVal A α (QuantumState.pure ψ hψ).1 x
        = spectralProjVal A α ((InnerProductSpace.rankOne ℂ ψ ψ) (spectralProjVal A α x)) := rfl
    _ = ⟪ψ, spectralProjVal A α x⟫_ℂ • spectralProjVal A α ψ := by
        simp [InnerProductSpace.rankOne_apply]
    _ = ⟪(spectralProjVal A α : H →ₗ[ℂ] H) ψ, x⟫_ℂ • spectralProjVal A α ψ := by
        exact congrArg (· • spectralProjVal A α ψ) (hsym ψ x).symm
    _ = InnerProductSpace.rankOne ℂ (spectralProjVal A α ψ) (spectralProjVal A α ψ) x := by
        simp [InnerProductSpace.rankOne_apply]

/-- Unnormalized Lüders update operator
$\sum_{\alpha \in \Delta} \hat{\Pi}(\hat{A}=\alpha)\hat{\rho}\hat{\Pi}(\hat{A}=\alpha)$. -/
noncomputable def ludersOp (A : Observable H) (Δ : Set (Spectrum A)) (ρ : H →L[ℂ] H) :
    H →L[ℂ] H :=
  ∑ α : Spectrum A, Δ.indicator (fun α ↦ ludersOpVal A α ρ) α

lemma ludersOp_def (A : Observable H) (Δ : Set (Spectrum A)) (ρ : H →L[ℂ] H) :
    ludersOp A Δ ρ = ∑ α : Spectrum A, Δ.indicator (fun α ↦ ludersOpVal A α ρ) α :=
  rfl

@[simp]
lemma ludersOp_empty (A : Observable H) (ρ : H →L[ℂ] H) : ludersOp A ∅ ρ = 0 := by
  simp [ludersOp_def]

@[simp]
lemma ludersOp_singleton (A : Observable H) (α : Spectrum A) (ρ : H →L[ℂ] H) :
    ludersOp A {α} ρ = ludersOpVal A α ρ := by
  classical
  simp [ludersOp_def, Set.indicator_apply]

@[simp]
lemma ludersOp_zero (A : Observable H) (Δ : Set (Spectrum A)) : ludersOp A Δ 0 = 0 := by
  simp [ludersOp_def]

@[simp]
lemma ludersOp_add (A : Observable H) (Δ : Set (Spectrum A)) (ρ₁ ρ₂ : H →L[ℂ] H) :
    ludersOp A Δ (ρ₁ + ρ₂) = ludersOp A Δ ρ₁ + ludersOp A Δ ρ₂ := by
  classical
  simp only [ludersOp_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : α ∈ Δ <;> simp [hα]

@[simp]
lemma ludersOp_smul (A : Observable H) (Δ : Set (Spectrum A)) (c : ℂ) (ρ : H →L[ℂ] H) :
    ludersOp A Δ (c • ρ) = c • ludersOp A Δ ρ := by
  classical
  simp only [ludersOp_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : α ∈ Δ <;> simp [hα]

lemma ludersOp_sum {ι : Type*} (A : Observable H) (Δ : Set (Spectrum A)) (s : Finset ι)
    (f : ι → (H →L[ℂ] H)) :
    ludersOp A Δ (∑ i ∈ s, f i) = ∑ i ∈ s, ludersOp A Δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

lemma ludersOp_isPositive (A : Observable H) (Δ : Set (Spectrum A)) {ρ : H →L[ℂ] H}
    (hρ : ρ.IsPositive) : (ludersOp A Δ ρ).IsPositive := by
  classical
  rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, ludersOp_def,
    ContinuousLinearMap.toLinearMap_sum]
  refine LinearMap.isPositive_sum Finset.univ fun α _ ↦ ?_
  by_cases hα : α ∈ Δ
  · rw [Set.indicator_of_mem hα, ContinuousLinearMap.isPositive_toLinearMap_iff]
    exact ludersOpVal_isPositive A α hρ
  · rw [Set.indicator_of_notMem hα, ContinuousLinearMap.toLinearMap_zero]
    exact LinearMap.isPositive_zero

lemma ludersOp_union_of_disjoint (A : Observable H) {Δ₁ Δ₂ : Set (Spectrum A)}
    (hdisj : Disjoint Δ₁ Δ₂) (ρ : H →L[ℂ] H) :
    ludersOp A (Δ₁ ∪ Δ₂) ρ = ludersOp A Δ₁ ρ + ludersOp A Δ₂ ρ := by
  classical
  simp only [ludersOp_def, Set.indicator_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases h1 : α ∈ Δ₁ <;> by_cases h2 : α ∈ Δ₂
  · exact absurd h2 (Set.disjoint_left.mp hdisj h1)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

lemma ludersOp_biUnion {ι : Type*} (A : Observable H) (s : Finset ι)
    (Δ : ι → Set (Spectrum A)) (hdisj : (s : Set ι).PairwiseDisjoint Δ) (ρ : H →L[ℂ] H) :
    ludersOp A (⋃ i ∈ s, Δ i) ρ = ∑ i ∈ s, ludersOp A (Δ i) ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, ludersOp_union_of_disjoint]
    · rw [ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert _ _)))]
    · exact Set.disjoint_iUnion₂_right.mpr fun j hj ↦
        hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) (fun heq ↦ hi (heq ▸ hj))

lemma trace_ludersOp (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A)) :
    LinearMap.trace ℂ H (ludersOp A Δ ρ.1 : H →ₗ[ℂ] H) = (prob ρ A Δ : ℂ) := by
  classical
  rw [ludersOp_def, ContinuousLinearMap.toLinearMap_sum, map_sum, prob_eq_sum_probVal,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : α ∈ Δ
  · simp [hα, trace_ludersOpVal]
  · simp [hα]

lemma ludersOp_eq_zero_of_prob_eq_zero (ρ : QuantumState H) (A : Observable H)
    (Δ : Set (Spectrum A)) (hz : prob ρ A Δ = 0) :
    ludersOp A Δ ρ.1 = 0 := by
  refine eq_zero_of_isPositive_of_trace_eq_zero (ludersOp_isPositive A Δ ρ.clm_isPositive) ?_
  rw [trace_ludersOp, hz, Complex.ofReal_zero]

lemma re_trace_ludersOp_mul (ρ : H →L[ℂ] H) (A : Observable H) (Δ : Set (Spectrum A))
    (T : H →L[ℂ] H) :
    LinearMap.trace ℂ H ((ludersOp A Δ ρ : H →ₗ[ℂ] H) * (T : H →ₗ[ℂ] H)) =
      ∑ α : Spectrum A, Δ.indicator
        (fun α ↦ LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) *
          ((spectralProjVal A α * T * spectralProjVal A α : H →L[ℂ] H) : H →ₗ[ℂ] H))) α := by
  classical
  rw [ludersOp_def, ContinuousLinearMap.toLinearMap_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : α ∈ Δ
  · rw [Set.indicator_of_mem hα, Set.indicator_of_mem hα, ludersOpVal_def]
    calc
      LinearMap.trace ℂ H
          (((spectralProjVal A α * ρ * spectralProjVal A α : H →L[ℂ] H) : H →ₗ[ℂ] H) *
            (T : H →ₗ[ℂ] H))
          = LinearMap.trace ℂ H
              ((spectralProjVal A α : H →ₗ[ℂ] H) *
                (((ρ : H →ₗ[ℂ] H) * (spectralProjVal A α : H →ₗ[ℂ] H)) * (T : H →ₗ[ℂ] H))) := by
            simp [ContinuousLinearMap.toLinearMap_mul, mul_assoc]
      _ = LinearMap.trace ℂ H
            ((((ρ : H →ₗ[ℂ] H) * (spectralProjVal A α : H →ₗ[ℂ] H)) * (T : H →ₗ[ℂ] H)) *
              (spectralProjVal A α : H →ₗ[ℂ] H)) := LinearMap.trace_mul_comm ℂ _ _
      _ = LinearMap.trace ℂ H
            ((ρ : H →ₗ[ℂ] H) *
              ((spectralProjVal A α * T * spectralProjVal A α : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
          simp [ContinuousLinearMap.toLinearMap_mul, mul_assoc]
  · simp [hα]

end UnnormalizedLuders

section NormalizedLuders

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Normalized single-eigenvalue Lüders state update
$T_{[\hat{A} = \alpha]}(\hat{\rho}) \doteq
\hat{\Pi}(\hat{A}=\alpha)\hat{\rho}\hat{\Pi}(\hat{A}=\alpha) / P_{\hat{\rho}}[\hat{A}=\alpha]$
defined whenever $P_{\hat{\rho}}[\hat{A}=\alpha] > 0$. -/
noncomputable def ludersUpdateVal (ρ : QuantumState H) (A : Observable H) (α : Spectrum A)
    (hpos : 0 < probVal ρ A α) : QuantumState H :=
  ⟨((probVal ρ A α)⁻¹ : ℂ) • ludersOpVal A α ρ.1, by
    rw [QuantumInformation.isDensityOperator_iff]
    refine ⟨?_, ?_⟩
    · have hinv : (0 : ℂ) ≤ ((probVal ρ A α)⁻¹ : ℝ) :=
        Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hpos.le, rfl⟩
      rw [ContinuousLinearMap.toLinearMap_smul, ← Complex.ofReal_inv]
      exact ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
        (ludersOpVal_isPositive A α ρ.clm_isPositive)).smul_of_nonneg hinv
    · rw [ContinuousLinearMap.toLinearMap_smul, map_smul, trace_ludersOpVal, smul_eq_mul]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')⟩

@[simp]
lemma coe_ludersUpdateVal (ρ : QuantumState H) (A : Observable H) (α : Spectrum A)
    (hpos : 0 < probVal ρ A α) :
    (ludersUpdateVal ρ A α hpos).1 = ((probVal ρ A α)⁻¹ : ℂ) • ludersOpVal A α ρ.1 :=
  rfl

/-- Normalized Lüders state update
$T_{[\hat{A} \in \Delta]}(\hat{\rho}) \doteq \sum_{\alpha \in \Delta}
\hat{\Pi}(\hat{A}=\alpha)\hat{\rho}\hat{\Pi}(\hat{A}=\alpha) / P_{\hat{\rho}}[\hat{A}\in\Delta]$
defined whenever $P_{\hat{\rho}}[\hat{A} \in \Delta] > 0$. -/
noncomputable def ludersUpdate (ρ : QuantumState H) (A : Observable H)
    (Δ : Set (Spectrum A)) (hpos : 0 < prob ρ A Δ) : QuantumState H :=
  ⟨((prob ρ A Δ)⁻¹ : ℂ) • ludersOp A Δ ρ.1, by
    rw [QuantumInformation.isDensityOperator_iff]
    refine ⟨?_, ?_⟩
    · have hinv : (0 : ℂ) ≤ ((prob ρ A Δ)⁻¹ : ℝ) :=
        Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hpos.le, rfl⟩
      rw [ContinuousLinearMap.toLinearMap_smul, ← Complex.ofReal_inv]
      exact ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
        (ludersOp_isPositive A Δ ρ.clm_isPositive)).smul_of_nonneg hinv
    · rw [ContinuousLinearMap.toLinearMap_smul, map_smul, trace_ludersOp, smul_eq_mul]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')⟩

@[simp]
lemma coe_ludersUpdate (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (hpos : 0 < prob ρ A Δ) :
    (ludersUpdate ρ A Δ hpos).1 = ((prob ρ A Δ)⁻¹ : ℂ) • ludersOp A Δ ρ.1 :=
  rfl

lemma ludersUpdate_singleton (ρ : QuantumState H) (A : Observable H) (α : Spectrum A)
    (hpos : 0 < prob ρ A {α}) :
    ludersUpdate ρ A {α} hpos = ludersUpdateVal ρ A α (by simpa using hpos) := by
  ext x
  simp [coe_ludersUpdate, coe_ludersUpdateVal]

/-- Pure-state Lüders update equals the pure state generated by the normalized projected vector
$\hat{\Pi}(\hat{A}=\alpha)\psi / \sqrt{P_\psi[\hat{A}=\alpha]}$. -/
theorem ludersUpdateVal_pure (ψ : H) (hψ : ‖ψ‖ = 1) (A : Observable H) (α : Spectrum A)
    (hpos : 0 < probVal (QuantumState.pure ψ hψ) A α) :
    let φ : H := ((Real.sqrt (probVal (QuantumState.pure ψ hψ) A α))⁻¹ : ℂ) •
      spectralProjVal A α ψ
    ∃ hφ : ‖φ‖ = 1,
      ludersUpdateVal (QuantumState.pure ψ hψ) A α hpos = QuantumState.pure φ hφ := by
  have hnorm_sq : ‖spectralProjVal A α ψ‖ ^ 2 = probVal (QuantumState.pure ψ hψ) A α := by
    have hp : IsStarProjection (spectralProjVal A α) := spectralProjVal_isStarProjection A α
    have hip : ⟪ψ, spectralProjVal A α ψ⟫_ℂ =
        ⟪spectralProjVal A α ψ, spectralProjVal A α ψ⟫_ℂ := by
      calc
        ⟪ψ, spectralProjVal A α ψ⟫_ℂ
            = ⟪ψ, (spectralProjVal A α * spectralProjVal A α) ψ⟫_ℂ := by
              rw [hp.isIdempotentElem.eq]
        _ = ⟪ψ, spectralProjVal A α (spectralProjVal A α ψ)⟫_ℂ := rfl
        _ = ⟪(ContinuousLinearMap.adjoint (spectralProjVal A α)) ψ,
              spectralProjVal A α ψ⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪spectralProjVal A α ψ, spectralProjVal A α ψ⟫_ℂ := by
            rw [← ContinuousLinearMap.star_eq_adjoint, (spectralProjVal_isSelfAdjoint A α).star_eq]
    rw [probVal_pure]
    change ‖spectralProjVal A α ψ‖ ^ 2 = (⟪ψ, spectralProjVal A α ψ⟫_ℂ).re
    have hre : ⟪spectralProjVal A α ψ, spectralProjVal A α ψ⟫_ℂ =
        ((‖spectralProjVal A α ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hip, hre, Complex.ofReal_re]
  have hsqrt_pos : 0 < Real.sqrt (probVal (QuantumState.pure ψ hψ) A α) :=
    Real.sqrt_pos.mpr hpos
  have hnorm : ‖spectralProjVal A α ψ‖ = Real.sqrt (probVal (QuantumState.pure ψ hψ) A α) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  let φ : H := ((Real.sqrt (probVal (QuantumState.pure ψ hψ) A α))⁻¹ : ℂ) •
    spectralProjVal A α ψ
  have hφ : ‖φ‖ = 1 := by
    rw [norm_smul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_pos hsqrt_pos, hnorm, inv_mul_cancel₀ hsqrt_pos.ne']
  refine ⟨hφ, QuantumState.ext ?_⟩
  rw [coe_ludersUpdateVal, ludersOpVal_pure, QuantumState.coe_pure]
  ext x
  simp only [smul_apply, InnerProductSpace.rankOne_apply, inner_smul_left, map_smul]
  have hmul : ((Real.sqrt (probVal (QuantumState.pure ψ hψ) A α))⁻¹ : ℂ) *
      ((Real.sqrt (probVal (QuantumState.pure ψ hψ) A α))⁻¹ : ℂ) =
      ((probVal (QuantumState.pure ψ hψ) A α)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hpos.le, Complex.ofReal_inv]
  have hconj : starRingEnd ℂ ((Real.sqrt (probVal (QuantumState.pure ψ hψ) A α))⁻¹ : ℂ) =
      ((Real.sqrt (probVal (QuantumState.pure ψ hψ) A α))⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  rw [hconj, smul_smul, smul_smul, ← mul_assoc, hmul]

/-- Classical conditional probability $P_{\hat{\rho}}^{\hat{A}}(\Gamma \mid \Delta) \doteq
P_{\hat{\rho}}[\hat{A} \in \Gamma \cap \Delta] / P_{\hat{\rho}}[\hat{A} \in \Delta]$. -/
noncomputable def condObsProb (ρ : QuantumState H) (A : Observable H)
    (Γ Δ : Set (Spectrum A)) : ℝ :=
  prob ρ A (Γ ∩ Δ) / prob ρ A Δ

lemma condObsProb_def (ρ : QuantumState H) (A : Observable H) (Γ Δ : Set (Spectrum A)) :
    condObsProb ρ A Γ Δ = prob ρ A (Γ ∩ Δ) / prob ρ A Δ :=
  rfl

/-- Updating a state by $[\hat{A} \in \Delta]$ updates the distribution of $\hat{A}$ itself via
classical conditional probability:
$P_{T_{[\hat{A}\in\Delta]}(\hat{\rho})}[\hat{A} \in \Gamma] =
P_{\hat{\rho}}^{\hat{A}}(\Gamma \mid \Delta)$. -/
theorem prob_ludersUpdate_same (ρ : QuantumState H) (A : Observable H)
    (Δ Γ : Set (Spectrum A)) (hpos : 0 < prob ρ A Δ) :
    prob (ludersUpdate ρ A Δ hpos) A Γ = condObsProb ρ A Γ Δ := by
  classical
  rw [← Complex.ofReal_inj, coe_prob, expectationC_def, coe_ludersUpdate,
    ContinuousLinearMap.toLinearMap_smul, smul_mul_assoc, map_smul, re_trace_ludersOp_mul,
    smul_eq_mul, condObsProb_def, Complex.ofReal_div, div_eq_inv_mul, coe_prob, coe_prob,
    expectationC_def, expectationC_def]
  congr 1
  conv_rhs =>
    rw [spectralProj_def, ContinuousLinearMap.toLinearMap_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hαΔ : α ∈ Δ <;> by_cases hαΓ : α ∈ Γ
  · have hmul : spectralProjVal A α * spectralProj A Γ * spectralProjVal A α =
        spectralProjVal A α := by
      rw [spectralProj_def, Finset.mul_sum, Finset.sum_mul]
      have hterm : ∀ β : Spectrum A,
          spectralProjVal A α * Γ.indicator (spectralProjVal A) β * spectralProjVal A α =
            if β = α then spectralProjVal A α else 0 := by
        intro β
        by_cases hβα : β = α
        · subst hβα
          simp [hαΓ, (spectralProjVal_isIdempotentElem A β).eq]
        · by_cases hβΓ : β ∈ Γ
          · rw [Set.indicator_of_mem hβΓ, spectralProjVal_mul_of_ne A (Ne.symm hβα), zero_mul]
            simp [hβα]
          · simp [hβΓ, hβα]
      simp [hterm]
    simp only [Set.indicator_of_mem hαΔ, Set.indicator_of_mem (Set.mem_inter hαΓ hαΔ), hmul]
  · have hmul : spectralProjVal A α * spectralProj A Γ * spectralProjVal A α = 0 := by
      rw [spectralProj_def, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      by_cases hβΓ : β ∈ Γ
      · have hne : α ≠ β := fun heq ↦ hαΓ (heq ▸ hβΓ)
        rw [Set.indicator_of_mem hβΓ, spectralProjVal_mul_of_ne A hne, zero_mul]
      · simp [hβΓ]
    have hnot : α ∉ Γ ∩ Δ := fun h ↦ hαΓ h.1
    simp only [Set.indicator_of_mem hαΔ, Set.indicator_of_notMem hnot, hmul,
      ContinuousLinearMap.toLinearMap_zero, mul_zero, map_zero]
  · have hnot : α ∉ Γ ∩ Δ := fun h ↦ hαΔ h.2
    simp only [Set.indicator_of_notMem hαΔ, Set.indicator_of_notMem hnot,
      ContinuousLinearMap.toLinearMap_zero, mul_zero, map_zero]
  · have hnot : α ∉ Γ ∩ Δ := fun h ↦ hαΔ h.2
    simp only [Set.indicator_of_notMem hαΔ, Set.indicator_of_notMem hnot,
      ContinuousLinearMap.toLinearMap_zero, mul_zero, map_zero]

/-- The Lüders update $T_{[\hat{A}\in\Delta]}(\hat{\rho})$ guarantees that $[\hat{A}\in\Delta]$
holds with probability $1$. -/
theorem prob_ludersUpdate_self (ρ : QuantumState H) (A : Observable H) (Δ : Set (Spectrum A))
    (hpos : 0 < prob ρ A Δ) :
    prob (ludersUpdate ρ A Δ hpos) A Δ = 1 := by
  rw [prob_ludersUpdate_same, condObsProb_def, Set.inter_self, div_self hpos.ne']

/-- The single-eigenvalue Lüders update $T_{[\hat{A}=\alpha]}(\hat{\rho})$ guarantees outcome
$\alpha$ with probability $1$. -/
theorem probVal_ludersUpdateVal_self (ρ : QuantumState H) (A : Observable H) (α : Spectrum A)
    (hpos : 0 < probVal ρ A α) :
    probVal (ludersUpdateVal ρ A α hpos) A α = 1 := by
  rw [← prob_singleton, ← ludersUpdate_singleton ρ A α (by simpa using hpos)]
  exact prob_ludersUpdate_self ρ A {α} (by simpa using hpos)

/-- Pure-state convex decomposition consistency for Lüders' rule: if
$\hat{\rho} = \sum_i p_i |\psi_i\rangle\langle\psi_i|$ with $p_i > 0$, then
$T_{[\hat{A}=\alpha]}(\hat{\rho})$ is the convex combination of
$T_{[\hat{A}=\alpha]}(|\psi_i\rangle\langle\psi_i|)$ weighted by
$p_i P_{\psi_i}[\hat{A}=\alpha] / P_{\hat{\rho}}[\hat{A}=\alpha]$. -/
theorem ludersUpdateVal_eq_sum_pure {m : ℕ} (ρ : QuantumState H) (p : Fin m → ℝ)
    (ψ : Fin m → H) (hψ : ∀ i, ‖ψ i‖ = 1)
    (hdec : ρ.1 = ∑ i, (p i : ℂ) • (QuantumState.pure (ψ i) (hψ i)).1)
    (A : Observable H) (α : Spectrum A) (hpos : 0 < probVal ρ A α) :
    (ludersUpdateVal ρ A α hpos).1 =
      ∑ i : Fin m, if hi : 0 < probVal (QuantumState.pure (ψ i) (hψ i)) A α then
        ((p i * probVal (QuantumState.pure (ψ i) (hψ i)) A α / probVal ρ A α : ℝ) : ℂ) •
          (ludersUpdateVal (QuantumState.pure (ψ i) (hψ i)) A α hi).1
      else 0 := by
  classical
  rw [coe_ludersUpdateVal, hdec, ludersOpVal_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ludersOpVal_smul]
  by_cases hi : 0 < probVal (QuantumState.pure (ψ i) (hψ i)) A α
  · simp only [hi, ↓reduceDIte, coe_ludersUpdateVal, smul_smul]
    congr 1
    push_cast
    field_simp [hpos.ne', hi.ne']
  · simp only [hi, ↓reduceDIte]
    have hnn : 0 ≤ probVal (QuantumState.pure (ψ i) (hψ i)) A α := probVal_nonneg _ _ _
    have hzero : probVal (QuantumState.pure (ψ i) (hψ i)) A α = 0 :=
      le_antisymm (not_lt.mp hi) hnn
    have htr : LinearMap.trace ℂ H
        (((QuantumState.pure (ψ i) (hψ i)).1 : H →ₗ[ℂ] H) *
          (spectralProjVal A α : H →ₗ[ℂ] H)) = 0 := by
      rw [← expectationC_def, ← coe_probVal, hzero, Complex.ofReal_zero]
    have hlud0 : ludersOpVal A α (QuantumState.pure (ψ i) (hψ i)).1 = 0 :=
      proj_mul_pos_mul_proj_eq_zero (spectralProjVal_isStarProjection A α)
        (QuantumState.pure (ψ i) (hψ i)).clm_isPositive htr
    rw [hlud0, smul_zero, smul_zero]

/-- In `ludersUpdateVal_eq_sum_pure`, the convex coefficients are nonnegative (when `p_i > 0`) and
sum to `1`. -/
lemma ludersUpdateVal_eq_sum_pure_weights {m : ℕ} (ρ : QuantumState H) (p : Fin m → ℝ)
    (ψ : Fin m → H) (hψ : ∀ i, ‖ψ i‖ = 1) (hp : ∀ i, 0 < p i)
    (hdec : ρ.1 = ∑ i, (p i : ℂ) • (QuantumState.pure (ψ i) (hψ i)).1)
    (A : Observable H) (α : Spectrum A) (hpos : 0 < probVal ρ A α) :
    (∀ i, 0 ≤ p i * probVal (QuantumState.pure (ψ i) (hψ i)) A α / probVal ρ A α) ∧
      ∑ i : Fin m, p i * probVal (QuantumState.pure (ψ i) (hψ i)) A α / probVal ρ A α = 1 := by
  refine ⟨fun i ↦ div_nonneg (mul_nonneg (hp i).le (probVal_nonneg _ _ _)) hpos.le, ?_⟩
  have hprob : (probVal ρ A α : ℂ) =
      ∑ i : Fin m, (p i : ℂ) * (probVal (QuantumState.pure (ψ i) (hψ i)) A α : ℂ) := by
    rw [coe_probVal, expectationC_def, hdec]
    simp only [ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul,
      Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← expectationC_def, ← coe_probVal]
  have hprob_real : probVal ρ A α =
      ∑ i : Fin m, p i * probVal (QuantumState.pure (ψ i) (hψ i)) A α := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hprob
  rw [← Finset.sum_div, ← hprob_real, div_self hpos.ne']

/-- Disjoint-union consistency of Lüders' rule: for pairwise disjoint
$\Delta_i \subset \sigma(\hat{A})$, $T_{[\hat{A} \in \bigcup_i \Delta_i]}(\hat{\rho})$ is the
convex combination of $T_{[\hat{A} \in \Delta_i]}(\hat{\rho})$ weighted by conditional
probabilities. -/
theorem ludersUpdate_eq_sum_disjoint {ι : Type*} (ρ : QuantumState H) (A : Observable H)
    (s : Finset ι) (Δ : ι → Set (Spectrum A)) (hdisj : (s : Set ι).PairwiseDisjoint Δ)
    (hpos : 0 < prob ρ A (⋃ i ∈ s, Δ i)) :
    (ludersUpdate ρ A (⋃ i ∈ s, Δ i) hpos).1 =
      ∑ i ∈ s, if hi : 0 < prob ρ A (Δ i) then
        ((condObsProb ρ A (Δ i) (⋃ j ∈ s, Δ j) : ℝ) : ℂ) •
          (ludersUpdate ρ A (Δ i) hi).1
      else 0 := by
  classical
  rw [coe_ludersUpdate, ludersOp_biUnion A s Δ hdisj ρ.1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
  by_cases hi : 0 < prob ρ A (Δ i)
  · simp only [hi, ↓reduceDIte, coe_ludersUpdate, smul_smul, condObsProb_def]
    have hinter : Δ i ∩ (⋃ j ∈ s, Δ j) = Δ i :=
      Set.inter_eq_left.mpr (Set.subset_biUnion_of_mem hi_mem)
    rw [hinter]
    congr 1
    push_cast
    field_simp [hpos.ne', hi.ne']
  · simp only [hi, ↓reduceDIte]
    have hz : prob ρ A (Δ i) = 0 := le_antisymm (not_lt.mp hi) (prob_nonneg _ _ _)
    simp [ludersOp_eq_zero_of_prob_eq_zero ρ A (Δ i) hz]

/-- Point-decomposition consistency of Lüders' rule:
$T_{[\hat{A} \in \Delta]}(\hat{\rho}) = \sum_{\alpha \in \Delta}
P_{\hat{\rho}}^{\hat{A}}(\{\alpha\} \mid \Delta)\,T_{[\hat{A}=\alpha]}(\hat{\rho})$. -/
theorem ludersUpdate_eq_sum_points (ρ : QuantumState H) (A : Observable H)
    (Δ : Set (Spectrum A)) (hpos : 0 < prob ρ A Δ) :
    (ludersUpdate ρ A Δ hpos).1 =
      ∑ α : Spectrum A, Δ.indicator (fun α ↦
        if hα : 0 < probVal ρ A α then
          ((condObsProb ρ A {α} Δ : ℝ) : ℂ) • (ludersUpdateVal ρ A α hα).1
        else 0) α := by
  classical
  rw [coe_ludersUpdate, ludersOp_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hmem : α ∈ Δ
  · by_cases hval : 0 < probVal ρ A α
    · simp only [Set.indicator_of_mem hmem, hval, ↓reduceDIte, coe_ludersUpdateVal, smul_smul,
        condObsProb_def]
      have hinter : ({α} ∩ Δ : Set (Spectrum A)) = {α} :=
        Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hmem)
      rw [hinter, prob_singleton]
      congr 1
      push_cast
      field_simp [hpos.ne', hval.ne']
    · simp only [Set.indicator_of_mem hmem, hval, ↓reduceDIte]
      have hz : probVal ρ A α = 0 := le_antisymm (not_lt.mp hval) (probVal_nonneg _ _ _)
      have hz' : prob ρ A {α} = 0 := by simpa using hz
      have hop : ludersOpVal A α ρ.1 = 0 := by
        simpa [ludersOp_singleton] using ludersOp_eq_zero_of_prob_eq_zero ρ A {α} hz'
      simp [hop]
  · simp only [Set.indicator_of_notMem hmem, smul_zero]

end NormalizedLuders

end Papers.arxiv_2502_15615
