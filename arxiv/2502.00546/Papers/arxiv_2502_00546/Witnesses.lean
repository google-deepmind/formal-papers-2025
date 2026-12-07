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
public import Papers.arxiv_2502_00546.BornAndLuders
public import Papers.arxiv_2502_00546.CompatibilityLemma
public import Papers.arxiv_2502_00546.SpectralTheory
public import Papers.arxiv_2502_00546.UnderlyingStates

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement

/-!
# Concrete Qubit Witnesses and Eigenstate Order-Dependence

This module provides non-vacuity and concrete finite-dimensional witnesses for the main results of
`arXiv:2502.00546v3`:
1. General eigenstate order-dependence proposition (`seqProbPure_ne_of_eigenstate` and
   `seqProbPure_ne_of_prob_ne_one`): when `ψ` is an `α`-eigenstate of `A` assigning positive
   probability to `[B = β]` and `T_{[B=β]}(ψ)` does not assign probability `1` to `[A = α]`, the
   two sequential measurement orders give distinct probabilities.
2. Concrete positive witness on `QuantumInformation.QubitSpace 2` (`commutingTwoQubitObservables =
   {pauliZOp 0, pauliZOp 1}`): distinct symmetric observables with multiple eigenvalues admitting a
   state-updating deterministic underlying-state model.
3. Concrete negative witness on `QuantumInformation.QubitSpace 2`
   (`incompatibleTwoQubitObservables = {pauliZOp 0, pauliXOp 0}`): non-commuting symmetric
   observables with explicit order-dependent sequential probabilities (`1 / 2 ≠ 1 / 4`) on
   `|00⟩` and no state-updating deterministic underlying-state model.
4. Concrete mixed rank-two density-operator witness (`rhoMixed`) confirming unit Born probability
   for convex combinations of eigenstates.

## Main declarations

- `Papers.arxiv_2502_00546.seqProbPure_of_mem_eigenspace`,
  `Papers.arxiv_2502_00546.seqProbPure_ne_of_prob_ne_one`,
  `Papers.arxiv_2502_00546.seqProbPure_ne_of_eigenstate`: eigenstate order-dependence argument.
- `Papers.arxiv_2502_00546.commutingTwoQubitObservables`,
  `Papers.arxiv_2502_00546.admitsStateUpdating_commutingTwoQubitObservables`: non-degenerate
  positive multi-qubit model witness.
- `Papers.arxiv_2502_00546.incompatibleTwoQubitObservables`,
  `Papers.arxiv_2502_00546.seqProbPure_ket00_pauliZOp_pauliXOp_ne`,
  `Papers.arxiv_2502_00546.not_admitsStateUpdating_incompatibleTwoQubitObservables`: non-trivial
  negative incompatibility and order-dependence witness.
- `Papers.arxiv_2502_00546.rhoMixed`,
  `Papers.arxiv_2502_00546.probDensity_rhoMixed_pauliZOp_one`: rank-two mixed-state witness.

## Source correspondence

- Compiled source `ImpossibilityTheorem.tex` (`arXiv:2502.00546v3`):
  - Discussion eigenstate order-dependence calculation (lines 250–266):
    `seqProbPure_of_mem_eigenspace`, `seqProbPure_ne_of_prob_ne_one`,
    `seqProbPure_ne_of_eigenstate`.
  - Non-vacuity and concrete separation of Proposition `prop:impossibility` and
    Lemma `lemma:compatibility`: `commutingTwoQubitObservables`,
    `admitsStateUpdating_commutingTwoQubitObservables`, `incompatibleTwoQubitObservables`,
    `seqProbPure_ket00_pauliZOp_pauliXOp_ne`,
    `not_admitsStateUpdating_incompatibleTwoQubitObservables`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2502_00546

section EigenstateOrderDependence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- If `ψ` is a normalized eigenstate of `A` with eigenvalue `α`, measuring `A = α` followed by
`B = β` yields probability `probPure ψ B β`. -/
theorem seqProbPure_of_mem_eigenspace {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    {A : H →ₗ[ℂ] H} {α : ℝ} (hmem : ψ ∈ Module.End.eigenspace A (α : ℂ))
    (B : H →ₗ[ℂ] H) (β : ℝ) :
    seqProbPure ψ A α B β = probPure ψ B β := by
  have hp1 : probPure ψ A α = 1 := (probPure_eq_one_iff_mem_eigenspace hψ A α).mpr hmem
  have hproj : spectralProj A α ψ = ψ := by
    rw [spectralProj_apply]
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  have hlud : ludersPure A α ψ = ψ := by
    rw [ludersPure_def, hproj, hψ.norm_eq_one]
    simp
  rw [seqProbPure_def, condProbPure_def, hp1, one_mul, hlud]

/-- If `ψ` is a normalized `α`-eigenstate of `A`, `probPure ψ B β > 0`, and the Lüders-updated
state `ludersPure B β ψ` does not assign probability `1` to `[A = α]`, then `seqProbPure` depends
strictly on measurement order. -/
theorem seqProbPure_ne_of_prob_ne_one {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    {A : H →ₗ[ℂ] H} {α : ℝ} (hmem : ψ ∈ Module.End.eigenspace A (α : ℂ))
    {B : H →ₗ[ℂ] H} {β : ℝ} (hpos : 0 < probPure ψ B β)
    (hne : probPure (ludersPure B β ψ) A α ≠ 1) :
    seqProbPure ψ A α B β ≠ seqProbPure ψ B β A α := by
  rw [seqProbPure_of_mem_eigenspace hψ hmem, seqProbPure_def, condProbPure_def]
  intro heq
  have hmul : probPure ψ B β * 1 = probPure ψ B β * probPure (ludersPure B β ψ) A α := by
    simpa [mul_one] using heq
  exact hne (mul_left_cancel₀ hpos.ne' hmul).symm

/-- If `ψ` is a normalized `α`-eigenstate of `A`, `probPure ψ B β > 0`, and `ludersPure B β ψ`
does not lie in the `α`-eigenspace of `A`, then `seqProbPure` depends strictly on measurement
order. -/
theorem seqProbPure_ne_of_eigenstate {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    {A : H →ₗ[ℂ] H} {α : ℝ} (hmem : ψ ∈ Module.End.eigenspace A (α : ℂ))
    {B : H →ₗ[ℂ] H} {β : ℝ} (hpos : 0 < probPure ψ B β)
    (hnot : ludersPure B β ψ ∉ Module.End.eigenspace A (α : ℂ)) :
    seqProbPure ψ A α B β ≠ seqProbPure ψ B β A α :=
  seqProbPure_ne_of_prob_ne_one hψ hmem hpos
    (probPure_lt_one_of_notMem_eigenspace (isNormalizedState_ludersPure hpos) hnot).ne

end EigenstateOrderDependence

section TwoQubitWitnesses

/-- Computational basis state `|00⟩` in the two-qubit space `QubitSpace 2`. -/
noncomputable def ket00 : QuantumInformation.QubitSpace 2 :=
  QuantumInformation.ket (fun _ : Fin 2 ↦ false)

/-- Computational basis state `|10⟩` in `QubitSpace 2`. -/
noncomputable def ket10 : QuantumInformation.QubitSpace 2 :=
  QuantumInformation.ket (QuantumInformation.bitFlip (0 : Fin 2) (fun _ : Fin 2 ↦ false))

/-- Computational basis state `|01⟩` in `QubitSpace 2`. -/
noncomputable def ket01 : QuantumInformation.QubitSpace 2 :=
  QuantumInformation.ket (QuantumInformation.bitFlip (1 : Fin 2) (fun _ : Fin 2 ↦ false))

private lemma isNormalizedState_ket (x : Fin 2 → Bool) :
    QuantumInformation.IsNormalizedState (QuantumInformation.ket x) := by
  rw [QuantumInformation.isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ),
    QuantumInformation.inner_ket_left, QuantumInformation.ket_apply]
  simp

/-- `ket00` is a normalized state. -/
lemma isNormalizedState_ket00 : QuantumInformation.IsNormalizedState ket00 :=
  isNormalizedState_ket _

/-- `ket01` is a normalized state. -/
lemma isNormalizedState_ket01 : QuantumInformation.IsNormalizedState ket01 :=
  isNormalizedState_ket _

private lemma bitFlip_zero_ne :
    QuantumInformation.bitFlip (0 : Fin 2) (fun _ : Fin 2 ↦ false) ≠ fun _ : Fin 2 ↦ false :=
  QuantumInformation.bitFlip_ne_self _ _

/-- Positive commuting observable family `{pauliZOp 0, pauliZOp 1}` on `QubitSpace 2`. -/
def commutingTwoQubitObservables :
    Set (QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2) :=
  {QuantumInformation.pauliZOp (0 : Fin 2), QuantumInformation.pauliZOp (1 : Fin 2)}

/-- Every operator in `commutingTwoQubitObservables` is symmetric. -/
lemma isSymmetric_commutingTwoQubitObservables :
    ∀ A ∈ commutingTwoQubitObservables, A.IsSymmetric := by
  intro A hA
  rcases hA with rfl | rfl <;> exact QuantumInformation.isSymmetric_pauliZOp _

/-- `pauliZOp 0` and `pauliZOp 1` are distinct two-qubit observables. -/
lemma pauliZOp_zero_ne_one :
    QuantumInformation.pauliZOp (0 : Fin 2) ≠ QuantumInformation.pauliZOp (1 : Fin 2) := by
  intro h
  have hval := congrArg (fun T : QuantumInformation.QubitSpace 2 →ₗ[ℂ]
      QuantumInformation.QubitSpace 2 ↦ (T ket01).ofLp (fun i ↦ i = 1)) h
  have h01 : (fun i : Fin 2 ↦ decide (i = 1)) =
      QuantumInformation.bitFlip (1 : Fin 2) (fun _ : Fin 2 ↦ false) := by
    ext i
    fin_cases i <;> rfl
  simp only [ket01, QuantumInformation.pauliZOp_apply, QuantumInformation.ket_apply, h01,
    ite_true, mul_one] at hval
  norm_num at hval

/-- Both `+1` and `-1` lie in `realSpectrum (pauliZOp i)` for any `i : Fin 2`. -/
lemma pm_one_mem_realSpectrum_pauliZOp (i : Fin 2) :
    (1 : ℝ) ∈ realSpectrum (QuantumInformation.pauliZOp i) ∧
      (-1 : ℝ) ∈ realSpectrum (QuantumInformation.pauliZOp i) := by
  constructor
  · rw [mem_realSpectrum_iff]
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, isNormalizedState_ket00.ne_zero⟩
    rw [Module.End.mem_eigenspace_iff, ket00, QuantumInformation.pauliZOp_ket]
    simp
  · rw [mem_realSpectrum_iff]
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨?_, (isNormalizedState_ket (fun _ : Fin 2 ↦ true)).ne_zero⟩
    rw [Module.End.mem_eigenspace_iff, QuantumInformation.pauliZOp_ket]
    simp

/-- `commutingTwoQubitObservables` is pairwise compatible. -/
theorem pairwiseCompatible_commutingTwoQubitObservables :
    PairwiseCompatible commutingTwoQubitObservables := by
  rw [pairwiseCompatible_iff_forall_commute]
  intro A hA B hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
    exact (QuantumInformation.commutatorOp_eq_zero_iff_commute _ _).mp
      (QuantumInformation.commutatorOp_pauliZOp _ _)

/-- Positive non-vacuity witness: `{pauliZOp 0, pauliZOp 1}` admits a state-updating deterministic
underlying-state model. -/
theorem admitsStateUpdating_commutingTwoQubitObservables :
    AdmitsStateUpdatingHiddenVariableRep commutingTwoQubitObservables :=
  (prop_impossibility isSymmetric_commutingTwoQubitObservables).mpr
    pairwiseCompatible_commutingTwoQubitObservables

/-- Negative incompatible observable family `{pauliZOp 0, pauliXOp 0}` on `QubitSpace 2`. -/
def incompatibleTwoQubitObservables :
    Set (QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2) :=
  {QuantumInformation.pauliZOp (0 : Fin 2), QuantumInformation.pauliXOp (0 : Fin 2)}

/-- Every operator in `incompatibleTwoQubitObservables` is symmetric. -/
lemma isSymmetric_incompatibleTwoQubitObservables :
    ∀ A ∈ incompatibleTwoQubitObservables, A.IsSymmetric := by
  intro A hA
  rcases hA with rfl | rfl
  · exact QuantumInformation.isSymmetric_pauliZOp 0
  · exact QuantumInformation.isSymmetric_pauliXOp 0

/-- `pauliZOp 0` and `pauliXOp 0` do not commute on `QubitSpace 2`. -/
theorem not_commute_pauliZOp_pauliXOp :
    ¬ Commute (QuantumInformation.pauliZOp (0 : Fin 2)) (QuantumInformation.pauliXOp (0 : Fin 2)) :=
  fun hc ↦ QuantumInformation.commutatorOp_pauliZOp_pauliXOp_ket_ne_zero
    (by
      rw [(QuantumInformation.commutatorOp_eq_zero_iff_commute _ _).mpr hc]
      rfl)

/-- `incompatibleTwoQubitObservables` is not pairwise compatible. -/
theorem not_pairwiseCompatible_incompatibleTwoQubitObservables :
    ¬ PairwiseCompatible incompatibleTwoQubitObservables := by
  intro hcomp
  exact not_commute_pauliZOp_pauliXOp
    ((pairwiseCompatible_iff_forall_commute _).mp hcomp
      (QuantumInformation.pauliZOp 0) (Set.mem_insert _ _)
      (QuantumInformation.pauliXOp 0) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Negative non-vacuity witness: `{pauliZOp 0, pauliXOp 0}` admits no state-updating deterministic
underlying-state model. -/
theorem not_admitsStateUpdating_incompatibleTwoQubitObservables :
    ¬ AdmitsStateUpdatingHiddenVariableRep incompatibleTwoQubitObservables :=
  not_admitsStateUpdating_of_not_pairwiseCompatible
    isSymmetric_incompatibleTwoQubitObservables
    not_pairwiseCompatible_incompatibleTwoQubitObservables

/-- Explicit `+1` eigenvalue of `pauliXOp 0` on `QubitSpace 2`. -/
lemma one_mem_realSpectrum_pauliXOp :
    (1 : ℝ) ∈ realSpectrum (QuantumInformation.pauliXOp (0 : Fin 2)) := by
  rw [mem_realSpectrum_iff]
  have hne : ket00 + ket10 ≠ 0 := by
    intro h0
    have hval := congrArg (fun ψ : QuantumInformation.QubitSpace 2 ↦
      ψ.ofLp (fun _ : Fin 2 ↦ false)) h0
    simp only [PiLp.add_apply, ket00, ket10, QuantumInformation.ket_apply,
      bitFlip_zero_ne.symm, ite_true, ite_false, add_zero, WithLp.ofLp_zero,
      Pi.zero_apply] at hval
    exact one_ne_zero hval
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hne⟩
  rw [Module.End.mem_eigenspace_iff, map_add, ket00, ket10,
    QuantumInformation.pauliXOp_ket, QuantumInformation.pauliXOp_ket,
    QuantumInformation.bitFlip_bitFlip, add_comm, Complex.ofReal_one, one_smul]

/-- Spectral projection of `pauliZOp 0` at `+1` on `|00⟩` equals `|00⟩`. -/
lemma spectralProj_pauliZOp_one_ket00 :
    spectralProj (QuantumInformation.pauliZOp (0 : Fin 2)) 1 ket00 = ket00 := by
  have hmem : ket00 ∈ Module.End.eigenspace (QuantumInformation.pauliZOp (0 : Fin 2)) (1 : ℂ) := by
    rw [Module.End.mem_eigenspace_iff, ket00, QuantumInformation.pauliZOp_ket]
    simp
  rw [spectralProj_apply]
  exact Submodule.starProjection_eq_self_iff.mpr hmem

/-- Spectral projection of `pauliXOp 0` at `+1` on `|00⟩` equals `((1 / 2 : ℂ) • (ket00 + ket10))`.
-/
lemma spectralProj_pauliXOp_one_ket00 :
    spectralProj (QuantumInformation.pauliXOp (0 : Fin 2)) 1 ket00 =
      (1 / 2 : ℂ) • (ket00 + ket10) := by
  let v₁ : QuantumInformation.QubitSpace 2 := (1 / 2 : ℂ) • (ket00 + ket10)
  let v₂ : QuantumInformation.QubitSpace 2 := (1 / 2 : ℂ) • (ket00 - ket10)
  have hv₁ : v₁ ∈ Module.End.eigenspace (QuantumInformation.pauliXOp (0 : Fin 2)) (1 : ℂ) := by
    rw [Module.End.mem_eigenspace_iff, one_smul]
    simp only [v₁, map_smul, map_add, ket00, ket10, QuantumInformation.pauliXOp_ket,
      QuantumInformation.bitFlip_bitFlip, add_comm]
  have hv₂ : v₂ ∈ (Module.End.eigenspace (QuantumInformation.pauliXOp (0 : Fin 2)) (1 : ℂ))ᗮ := by
    intro w hw
    rw [Module.End.mem_eigenspace_iff, one_smul] at hw
    have hadj : ⟪w, ket10⟫_ℂ = ⟪w, ket00⟫_ℂ := by
      calc
        ⟪w, ket10⟫_ℂ = ⟪w, QuantumInformation.pauliXOp (0 : Fin 2) ket00⟫_ℂ := by
          rw [ket00, ket10, QuantumInformation.pauliXOp_ket]
        _ = ⟪QuantumInformation.pauliXOp (0 : Fin 2) w, ket00⟫_ℂ :=
          (QuantumInformation.isSymmetric_pauliXOp 0 w ket00).symm
        _ = ⟪w, ket00⟫_ℂ := by rw [hw]
    simp only [v₂, inner_smul_right, inner_sub_right, hadj, sub_self, mul_zero]
  have hsum : ket00 = v₁ + v₂ := by
    ext i
    simp only [v₁, v₂, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have huniq := existsUnique_add_orthogonal (QuantumInformation.pauliXOp (0 : Fin 2)) 1 ket00
  have hpair : ((spectralProj (QuantumInformation.pauliXOp (0 : Fin 2)) 1 ket00,
      ket00 - spectralProj (QuantumInformation.pauliXOp (0 : Fin 2)) 1 ket00)) = (v₁, v₂) := by
    refine huniq.unique ?_ ⟨hv₁, hv₂, hsum⟩
    exact ⟨by rw [spectralProj_apply]; exact Submodule.starProjection_apply_mem _ _,
      by rw [spectralProj_apply]; exact Submodule.sub_starProjection_mem_orthogonal _,
      (add_sub_cancel _ _).symm⟩
  exact congrArg Prod.fst hpair

private lemma spectralProj_pauliZOp_one_ket10 :
    spectralProj (QuantumInformation.pauliZOp (0 : Fin 2)) 1 ket10 = 0 := by
  have horth :
      ket10 ∈ (Module.End.eigenspace (QuantumInformation.pauliZOp (0 : Fin 2)) (1 : ℂ))ᗮ := by
    intro w hw
    rw [Module.End.mem_eigenspace_iff, one_smul] at hw
    have hZ10 : QuantumInformation.pauliZOp (0 : Fin 2) ket10 = -ket10 := by
      rw [ket10, QuantumInformation.pauliZOp_ket]
      simp
    have hneg : ⟪w, ket10⟫_ℂ = -⟪w, ket10⟫_ℂ := by
      calc
        ⟪w, ket10⟫_ℂ = ⟪QuantumInformation.pauliZOp (0 : Fin 2) w, ket10⟫_ℂ := by rw [hw]
        _ = ⟪w, QuantumInformation.pauliZOp (0 : Fin 2) ket10⟫_ℂ :=
          QuantumInformation.isSymmetric_pauliZOp 0 w ket10
        _ = ⟪w, -ket10⟫_ℂ := by rw [hZ10]
        _ = -⟪w, ket10⟫_ℂ := inner_neg_right _ _
    have h2 : (2 : ℂ) * ⟪w, ket10⟫_ℂ = 0 := by
      calc
        (2 : ℂ) * ⟪w, ket10⟫_ℂ = ⟪w, ket10⟫_ℂ - (-⟪w, ket10⟫_ℂ) := by ring
        _ = 0 := by rw [← hneg, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [spectralProj_apply]
  exact (Submodule.starProjection_apply_eq_zero_iff
    (K := Module.End.eigenspace (QuantumInformation.pauliZOp (0 : Fin 2)) (1 : ℂ))).mpr horth

private lemma inner_ket00_ket10 : ⟪ket00, ket10⟫_ℂ = 0 := by
  simp [ket00, ket10, QuantumInformation.inner_ket_left, QuantumInformation.ket_apply,
    bitFlip_zero_ne.symm]

/-- Exact Born probability $P_{|00\rangle}[X_0 = +1] = 1 / 2$. -/
lemma probPure_ket00_pauliXOp_one :
    probPure ket00 (QuantumInformation.pauliXOp (0 : Fin 2)) 1 = 1 / 2 := by
  rw [probPure_def, spectralProj_pauliXOp_one_ket00, inner_smul_right, inner_add_right,
    inner_ket00_ket10, add_zero, ket00, (isNormalizedState_ket _).inner_self_eq_one,
    mul_one]
  norm_num

/-- Concrete sequential probability calculation: $P_{|00\rangle}[Z_0 = +1, X_0 = +1] = 1 / 2$
whereas $P_{|00\rangle}[X_0 = +1, Z_0 = +1] = 1 / 4$. -/
theorem seqProbPure_ket00_pauliZOp_pauliXOp_ne :
    seqProbPure ket00 (QuantumInformation.pauliZOp (0 : Fin 2)) 1
        (QuantumInformation.pauliXOp (0 : Fin 2)) 1 = 1 / 2 ∧
      seqProbPure ket00 (QuantumInformation.pauliXOp (0 : Fin 2)) 1
        (QuantumInformation.pauliZOp (0 : Fin 2)) 1 = 1 / 4 ∧
      seqProbPure ket00 (QuantumInformation.pauliZOp (0 : Fin 2)) 1
        (QuantumInformation.pauliXOp (0 : Fin 2)) 1 ≠
      seqProbPure ket00 (QuantumInformation.pauliXOp (0 : Fin 2)) 1
        (QuantumInformation.pauliZOp (0 : Fin 2)) 1 := by
  have hmemZ : ket00 ∈ Module.End.eigenspace (QuantumInformation.pauliZOp (0 : Fin 2)) (1 : ℂ) := by
    rw [Module.End.mem_eigenspace_iff, ket00, QuantumInformation.pauliZOp_ket]
    simp
  have h1 : seqProbPure ket00 (QuantumInformation.pauliZOp (0 : Fin 2)) 1
      (QuantumInformation.pauliXOp (0 : Fin 2)) 1 = 1 / 2 := by
    rw [seqProbPure_of_mem_eigenspace isNormalizedState_ket00 hmemZ,
      probPure_ket00_pauliXOp_one]
  have h2 : seqProbPure ket00 (QuantumInformation.pauliXOp (0 : Fin 2)) 1
      (QuantumInformation.pauliZOp (0 : Fin 2)) 1 = 1 / 4 := by
    rw [seqProbPure_eq_inner, seqEffectOp_def, mul_apply_eq_comp, mul_apply_eq_comp,
      ← spectralProj_isSymmetric _ _ ket00 _, spectralProj_pauliXOp_one_ket00,
      map_smul, map_add, spectralProj_pauliZOp_one_ket00, spectralProj_pauliZOp_one_ket10,
      add_zero, inner_smul_left, inner_smul_right, inner_add_left,
      show ⟪ket10, ket00⟫_ℂ = 0 from by
        rw [← inner_conj_symm, inner_ket00_ket10, map_zero],
      add_zero, ket00, (isNormalizedState_ket _).inner_self_eq_one, mul_one]
    norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Genuine rank-two mixed density operator `(1 / 2) • |00⟩⟨00| + (1 / 2) • |01⟩⟨01|` on
`QubitSpace 2`. -/
noncomputable def rhoMixed :
    QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2 :=
  ((1 / 2 : ℝ) : ℂ) •
      (InnerProductSpace.rankOne ℂ ket00 ket00 :
        QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2) +
    ((1 / 2 : ℝ) : ℂ) •
      (InnerProductSpace.rankOne ℂ ket01 ket01 :
        QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2)

/-- `rhoMixed` is a valid density operator on `QubitSpace 2`. -/
lemma isDensityOperator_rhoMixed : QuantumInformation.IsDensityOperator rhoMixed := by
  rw [QuantumInformation.isDensityOperator_iff]
  have hc : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.le_def]
    constructor <;> norm_num
  have hpos00 : (((1 / 2 : ℝ) : ℂ) •
      (InnerProductSpace.rankOne ℂ ket00 ket00 :
        QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2)).IsPositive :=
    (QuantumInformation.isDensityOperator_rankOne isNormalizedState_ket00).isPositive.smul_of_nonneg
      hc
  have hpos01 : (((1 / 2 : ℝ) : ℂ) •
      (InnerProductSpace.rankOne ℂ ket01 ket01 :
        QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2)).IsPositive :=
    (QuantumInformation.isDensityOperator_rankOne isNormalizedState_ket01).isPositive.smul_of_nonneg
      hc
  refine ⟨hpos00.add hpos01, ?_⟩
  rw [rhoMixed, map_add, map_smul, map_smul, QuantumInformation.trace_rankOne_self_eq_norm_sq,
    QuantumInformation.trace_rankOne_self_eq_norm_sq, isNormalizedState_ket00.norm_eq_one,
    isNormalizedState_ket01.norm_eq_one]
  norm_num

/-- `rhoMixed` assigns Born probability `1` to `pauliZOp 0 = 1`, providing a non-pure witness of the
convex-combination eigenspace characterization. -/
theorem probDensity_rhoMixed_pauliZOp_one :
    probDensity rhoMixed (QuantumInformation.pauliZOp (0 : Fin 2)) 1 = 1 := by
  refine (probDensity_eq_one_iff_convex_comb isDensityOperator_rhoMixed
    (QuantumInformation.pauliZOp (0 : Fin 2)) 1).mpr ?_
  refine ⟨2, fun _ ↦ 1 / 2, ![ket00, ket01], fun _ ↦ by norm_num, by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i
    · dsimp
      refine ⟨isNormalizedState_ket00, ?_⟩
      rw [Module.End.mem_eigenspace_iff, ket00, QuantumInformation.pauliZOp_ket]
      simp
    · dsimp
      refine ⟨isNormalizedState_ket01, ?_⟩
      rw [Module.End.mem_eigenspace_iff, ket01, QuantumInformation.pauliZOp_ket]
      simp [QuantumInformation.bitFlip_ne]
  · simp [rhoMixed, Fin.sum_univ_two]

end TwoQubitWitnesses

end Papers.arxiv_2502_00546
