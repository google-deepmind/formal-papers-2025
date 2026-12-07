module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio Dimola, Nicola Rares Franco, Paolo
   Zunino, "Numerical Solution of Mixed-Dimensional PDEs Using a Neural Preconditioner",
   arXiv:2505.08491 (v1), https://arxiv.org/abs/2505.08491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2505_08491.BanachInversion
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Normed.Ring.StableSequence
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Topology.Order.Compact

/-!
# Operator Preconditioning and Unsupervised Learning for Parametrized Linear Systems

Formalization of Section 3 (`preprint.tex`, lines 309–422) of Dimola,
Franco, and Zunino (`arXiv:2505.08491v1`), under standard Lean axioms:
1. **Parametrized systems & bridges** (Eq. (12), Remark 3,
   lines 320–334): `paramSolution`, `existsUnique_paramSolution`,
   `mem_generalLinearSet_of_isCoercive`, `mem_generalLinearSet_dualizedMatrix_iff`, and
   `mem_generalLinearSet_dualizedMatrix`.
2. **Condition number & right preconditioning** (lines 342–349): `opCondNumber`,
   `opCondNumber_eq_conditionNumber`, `one_le_opCondNumber`, `opCondNumber_id`,
   `opCondNumber_comp_le`, `rightPreconditioned_eq_paramSolution_iff`, and
   `opCondNumber_optimal_rightPreconditioner`.
3. **Ideal preconditioner** (Lemma 1, lines 350–364):
   `idealPreconditioner`, `continuous_idealPreconditioner`, `exists_continuous_idealPreconditioner`,
   `exists_continuous_idealPreconditioner_of_existsUnique`, `not_exists_linear_idealPreconditioner`,
   and `exists_nonlinear_idealPreconditioner_Icc`.
4. **Dugundji implicit preconditioner** (Remark 4, lines 370–374):
   `exists_continuous_leftInverse_of_injective_rhs`, `not_exists_continuous_leftInverse_twoPoint`,
   `implicitPreconditioner`, `exists_dugundji_implicitPreconditioner`,
   `exists_dugundji_implicitPreconditioner_of_convex`, and
   `exists_implicitPreconditioner_nonlinear_and_ne`.
5. **Unsupervised learning & ERM** (Section 3.2, lines 377–422):
   `precond_eq_paramSolution_iff_residual_eq_zero`, `norm_sub_idealPreconditioner_bounds`,
   `exists_supervised_ne_unsupervised_minimizer_fin_two`, `singleRhsPopulationRisk`,
   `populationRisk`, `populationRisk_dirac_eq_singleRhsPopulationRisk`, `empiricalParamMeasure`,
   `empiricalRhsMeasure`, `empiricalParamMeasure_eq_empiricalFiniteMeasure`,
   `empiricalRhsMeasure_eq_empiricalFiniteMeasure`, `empiricalRisk`,
   `populationRisk_empiricalParamMeasure_eq_empiricalRisk`,
   `populationRisk_empiricalKernel_eq_empiricalRisk`,
   `exists_populationRisk_empiricalKernel_ne_empiricalRisk`, `exists_isLeast_empiricalRisk`,
   `exists_isLeast_empiricalRisk_closedBall`, `exists_isLeast_univ_of_continuous_coercive`,
   `exists_isLeast_empiricalRisk_univ_of_tendsto`, `exists_isLeast_regularizedEmpiricalRisk_univ`,
   and `exists_not_attained_empiricalRisk_univ`.
-/

public section

namespace Papers.arxiv_2505_08491

open ContinuousLinearMap ENNReal MeasureTheory Set Topology

/-! ### 1. Parametrized Abstract Linear Problem and Continuous-Discrete Bridges -/

section ParametrizedProblem
variable {P V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Parametrized solution map sending `μ : P` to `(A μ).inverse (b μ)`. -/
noncomputable def paramSolution (A : P → V →L[ℝ] StrongDual ℝ V)
    (b : P → StrongDual ℝ V) (μ : P) : V := (A μ).inverse (b μ)
@[grind =] theorem paramSolution_def (A : P → V →L[ℝ] StrongDual ℝ V)
    (b : P → StrongDual ℝ V) (μ : P) : paramSolution A b μ = (A μ).inverse (b μ) := by rfl

/-- `paramSolution A b μ` solves `A μ (paramSolution A b μ) = b μ` when `A μ` is invertible. -/
theorem apply_paramSolution {A : P → V →L[ℝ] StrongDual ℝ V} (b : P → StrongDual ℝ V) {μ : P}
    (hA : A μ ∈ generalLinearSet V (StrongDual ℝ V)) : A μ (paramSolution A b μ) = b μ :=
  self_apply_inverse_of_mem_generalLinearSet hA (b μ)

/-- Characterization `A μ u = b μ ↔ u = paramSolution A b μ` when `A μ` is invertible. -/
theorem eq_paramSolution_iff {A : P → V →L[ℝ] StrongDual ℝ V} {b : P → StrongDual ℝ V} {μ : P}
    (hA : A μ ∈ generalLinearSet V (StrongDual ℝ V)) {u : V} :
    A μ u = b μ ↔ u = paramSolution A b μ :=
  ⟨fun hu ↦ by rw [paramSolution_def, ← hu, inverse_apply_self_of_mem_generalLinearSet hA],
   fun hu ↦ hu ▸ apply_paramSolution b hA⟩

/-- Unique solvability of `A μ u = b μ` when `A μ ∈ generalLinearSet V (StrongDual ℝ V)`. -/
theorem existsUnique_paramSolution {A : P → V →L[ℝ] StrongDual ℝ V} (b : P → StrongDual ℝ V)
    {μ : P} (hA : A μ ∈ generalLinearSet V (StrongDual ℝ V)) : ∃! u : V, A μ u = b μ :=
  ⟨paramSolution A b μ, apply_paramSolution b hA, fun _ hu ↦ (eq_paramSolution_iff hA).mp hu⟩

/-- Right-preconditioned equation `((A μ).comp Q) z = b μ` holds iff `A μ (Q z) = b μ` and
`Q z = paramSolution A b μ` when `A μ` is invertible. -/
theorem rightPreconditioned_eq_paramSolution_iff {A : P → V →L[ℝ] StrongDual ℝ V}
    (b : P → StrongDual ℝ V) (Q : StrongDual ℝ V →L[ℝ] V) {μ : P}
    (hA : A μ ∈ generalLinearSet V (StrongDual ℝ V)) (z : StrongDual ℝ V) :
    ((A μ).comp Q) z = b μ ↔ A μ (Q z) = b μ ∧ Q z = paramSolution A b μ :=
  ⟨fun h ↦ ⟨h, (eq_paramSolution_iff hA).mp h⟩, fun h ↦ h.1⟩

/-- Zero-loss equivalence between supervised equality `precond (b μ, μ) = paramSolution A b μ` and
vanishing unsupervised residual `(id (b μ)) - A μ (precond (b μ, μ)) = 0`. -/
theorem precond_eq_paramSolution_iff_residual_eq_zero {A : P → V →L[ℝ] StrongDual ℝ V}
    (b : P → StrongDual ℝ V) (precond : StrongDual ℝ V × P → V) {μ : P}
    (hA : A μ ∈ generalLinearSet V (StrongDual ℝ V)) :
    precond (b μ, μ) = paramSolution A b μ ↔
      ContinuousLinearMap.id ℝ (StrongDual ℝ V) (b μ) - A μ (precond (b μ, μ)) = 0 := by
  rw [id_apply, sub_eq_zero, eq_comm (a := b μ)]; exact (eq_paramSolution_iff hA).symm
end ParametrizedProblem

/-- Continuous Lax–Milgram bridge: every coercive continuous bilinear form on a real Hilbert space
`V` belongs to `generalLinearSet V (StrongDual ℝ V)` with inverse `hB.solutionOfFunctional`. -/
theorem mem_generalLinearSet_of_isCoercive {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B) :
    B ∈ generalLinearSet V (StrongDual ℝ V) ∧ B.inverse = hB.solutionOfFunctional := by
  have hleft : hB.solutionOfFunctional.comp B = .id ℝ V :=
    ContinuousLinearMap.ext fun u ↦ (hB.eq_solutionOfFunctional (ℓ := B u) (fun _ ↦ rfl)).symm
  have hright : B.comp hB.solutionOfFunctional = .id ℝ (StrongDual ℝ V) :=
    ContinuousLinearMap.ext fun ℓ ↦ ContinuousLinearMap.ext fun v ↦
      hB.apply_solutionOfFunctional_eq ℓ v
  exact ⟨mem_generalLinearSet_iff.mpr ⟨hB.solutionOfFunctional, hleft, hright⟩,
    (eq_inverse_of_comp_eq_id hleft hright).symm⟩

/-- Discrete Euclidean matrix bridge: the dualized operator of `C : Matrix (Fin n) (Fin n) ℝ` on
`EuclideanSpace ℝ (Fin n)` belongs to `generalLinearSet` if and only if `IsUnit C`. -/
theorem mem_generalLinearSet_dualizedMatrix_iff {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.toContinuousLinearMap.comp
        C.toEuclideanLin.toContinuousLinearMap ∈
      generalLinearSet (EuclideanSpace ℝ (Fin n)) (StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ↔
      IsUnit C := by
  let E := EuclideanSpace ℝ (Fin n)
  let e : E ≃L[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv
  let φ := (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).toRingEquiv
  have hφ : C.toEuclideanLin = φ C := by rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]; rfl
  have hbij : Function.Bijective (e.toContinuousLinearMap.comp
      C.toEuclideanLin.toContinuousLinearMap) ↔ Function.Bijective C.toEuclideanLin :=
    ⟨fun h ↦ ⟨fun _ _ hxy ↦ h.1 (congrArg e hxy), fun y ↦
      let ⟨x, hx⟩ := h.2 (e y); ⟨x, e.injective hx⟩⟩, fun h ↦ e.bijective.comp h⟩
  rw [mem_generalLinearSet_iff_bijective, hbij, ← Module.End.isUnit_iff, hφ]
  exact ⟨fun h ↦ by simpa using h.map φ.symm, fun h ↦ h.map φ⟩

/-- Every nonsingular matrix `C` (`IsUnit C`) induces a dualized operator in `generalLinearSet`. -/
theorem mem_generalLinearSet_dualizedMatrix {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsUnit C) :
    (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.toContinuousLinearMap.comp
        C.toEuclideanLin.toContinuousLinearMap ∈
      generalLinearSet (EuclideanSpace ℝ (Fin n)) (StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :=
  (mem_generalLinearSet_dualizedMatrix_iff C).mpr hC

/-! ### 2. Operator Condition Number and Optimal Linear Right Preconditioning -/
section ConditionNumber
variable {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]

/-- Operator condition number $\kappa(B) = \|B\| \cdot \|B^{-1}\|$ of `B : V₁ →L[ℝ] V₂`. -/
noncomputable def opCondNumber (B : V₁ →L[ℝ] V₂) : ℝ := ‖B‖ * ‖B.inverse‖
theorem opCondNumber_def (B : V₁ →L[ℝ] V₂) : opCondNumber B = ‖B‖ * ‖B.inverse‖ := by rfl
/-- Nonnegativity of `opCondNumber`. -/
theorem opCondNumber_nonneg (B : V₁ →L[ℝ] V₂) : 0 ≤ opCondNumber B :=
  mul_nonneg (norm_nonneg B) (norm_nonneg B.inverse)

/-- Every `B ∈ generalLinearSet V₁ V₂` on a nontrivial normed space has `1 ≤ opCondNumber B`. -/
theorem one_le_opCondNumber [Nontrivial V₁] {B : V₁ →L[ℝ] V₂}
    (hB : B ∈ generalLinearSet V₁ V₂) : 1 ≤ opCondNumber B := by
  calc (1 : ℝ) = ‖B.inverse.comp B‖ := by
        rw [inverse_comp_self_of_mem_generalLinearSet hB, norm_id]
    _ ≤ ‖B.inverse‖ * ‖B‖ := B.inverse.opNorm_comp_le B
    _ = opCondNumber B := by rw [opCondNumber_def, mul_comm]

/-- On a nontrivial real normed space, the identity operator has condition number `1`. -/
@[simp] theorem opCondNumber_id [Nontrivial V₁] :
    opCondNumber (ContinuousLinearMap.id ℝ V₁) = 1 := by
  rw [opCondNumber_def, (eq_inverse_of_comp_eq_id (comp_id _) (comp_id _)).symm, norm_id, mul_one]

/-- On invertible endomorphisms `B : V₁ →L[ℝ] V₁`, `opCondNumber B` agrees with
`TauCeti.conditionNumber B`. -/
theorem opCondNumber_eq_conditionNumber {B : V₁ →L[ℝ] V₁} (hB : B ∈ generalLinearSet V₁ V₁) :
    opCondNumber B = TauCeti.conditionNumber B := by
  let u : (V₁ →L[ℝ] V₁)ˣ := ⟨B, B.inverse, self_comp_inverse_of_mem_generalLinearSet hB,
    inverse_comp_self_of_mem_generalLinearSet hB⟩
  rw [opCondNumber_def, TauCeti.conditionNumber_def, Ring.inverse_unit u]; rfl

/-- Submultiplicativity `opCondNumber (C.comp B) ≤ opCondNumber C * opCondNumber B`. -/
theorem opCondNumber_comp_le {B : V₁ →L[ℝ] V₂} {C : V₂ →L[ℝ] V₃}
    (hB : B ∈ generalLinearSet V₁ V₂) (hC : C ∈ generalLinearSet V₂ V₃) :
    opCondNumber (C.comp B) ≤ opCondNumber C * opCondNumber B := by
  have h_left : (B.inverse.comp C.inverse).comp (C.comp B) = .id ℝ V₁ := by
    rw [comp_assoc, ← comp_assoc C.inverse C B, inverse_comp_self_of_mem_generalLinearSet hC,
      id_comp, inverse_comp_self_of_mem_generalLinearSet hB]
  have h_right : (C.comp B).comp (B.inverse.comp C.inverse) = .id ℝ V₃ := by
    rw [comp_assoc, ← comp_assoc B B.inverse C.inverse,
      self_comp_inverse_of_mem_generalLinearSet hB, id_comp,
      self_comp_inverse_of_mem_generalLinearSet hC]
  rw [opCondNumber_def, (eq_inverse_of_comp_eq_id h_left h_right).symm, opCondNumber_def,
    opCondNumber_def]
  exact (mul_le_mul (C.opNorm_comp_le B) (B.inverse.opNorm_comp_le C.inverse)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

/-- Up to any linear isometry equivalence `U` of `StrongDual ℝ V`, the right preconditioner
`P := A.inverse.comp U.toContinuousLinearEquiv.toContinuousLinearMap` lies in `generalLinearSet`
and attains the global minimum condition number `1` over all invertible right preconditioners. -/
theorem opCondNumber_optimal_rightPreconditioner [Nontrivial V₁] {A : V₁ →L[ℝ] StrongDual ℝ V₁}
    (hA : A ∈ generalLinearSet V₁ (StrongDual ℝ V₁))
    (U : StrongDual ℝ V₁ ≃ₗᵢ[ℝ] StrongDual ℝ V₁) :
    let P : StrongDual ℝ V₁ →L[ℝ] V₁ :=
      A.inverse.comp U.toContinuousLinearEquiv.toContinuousLinearMap
    P ∈ generalLinearSet (StrongDual ℝ V₁) V₁ ∧ opCondNumber (A.comp P) = 1 ∧
      ∀ Q ∈ generalLinearSet (StrongDual ℝ V₁) V₁,
        opCondNumber (A.comp P) ≤ opCondNumber (A.comp Q) := by
  intro P; obtain ⟨x, y, hxy⟩ := exists_pair_ne V₁
  have : Nontrivial (StrongDual ℝ V₁) := ⟨A x, A y, fun h ↦ hxy (by
    rw [← inverse_apply_self_of_mem_generalLinearSet hA x,
      ← inverse_apply_self_of_mem_generalLinearSet hA y, h])⟩
  let uCLM : StrongDual ℝ V₁ →L[ℝ] StrongDual ℝ V₁ :=
    U.toContinuousLinearEquiv.toContinuousLinearMap
  let uSymm : StrongDual ℝ V₁ →L[ℝ] StrongDual ℝ V₁ :=
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hP : P ∈ generalLinearSet (StrongDual ℝ V₁) V₁ := comp_mem_generalLinearSet
    (inverse_mem_generalLinearSet hA) (equiv_mem_generalLinearSet U.toContinuousLinearEquiv)
  have hAP : A.comp P = uCLM := by
    rw [← comp_assoc, self_comp_inverse_of_mem_generalLinearSet hA, id_comp]
  have hu_l : uSymm.comp uCLM = .id ℝ _ := ContinuousLinearMap.ext fun f ↦ U.symm_apply_apply f
  have hu_r : uCLM.comp uSymm = .id ℝ _ := ContinuousLinearMap.ext fun f ↦ U.apply_symm_apply f
  have h1 : ‖uCLM‖ = 1 := U.toLinearIsometry.norm_toContinuousLinearMap
  have h2 : ‖uSymm‖ = 1 := U.symm.toLinearIsometry.norm_toContinuousLinearMap
  have hcond : opCondNumber (A.comp P) = 1 := by
    rw [hAP, opCondNumber_def, (eq_inverse_of_comp_eq_id hu_l hu_r).symm, h1, h2, mul_one]
  exact ⟨hP, hcond, fun Q hQ ↦ hcond ▸ one_le_opCondNumber (comp_mem_generalLinearSet hA hQ)⟩
end ConditionNumber

/-! ### 3. Ideal Matrix-Free Preconditioner: Continuity and Joint Nonlinearity -/

section IdealAndImplicitBasic
variable {P V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
/-- Ideal matrix-free preconditioner $\mathscr{P}(v, \mu) = (A^\mu)^{-1} v$. -/
noncomputable def idealPreconditioner (A : P → V →L[ℝ] StrongDual ℝ V) :
    StrongDual ℝ V × P → V := fun p ↦ (A p.2).inverse p.1
@[simp, grind =] theorem idealPreconditioner_apply (A : P → V →L[ℝ] StrongDual ℝ V)
    (v : StrongDual ℝ V) (μ : P) : idealPreconditioner A (v, μ) = (A μ).inverse v := by rfl
/-- Right-inverse identity `A μ (idealPreconditioner A (v, μ)) = v` when `A μ` is invertible. -/
theorem apply_idealPreconditioner {A : P → V →L[ℝ] StrongDual ℝ V} (v : StrongDual ℝ V) {μ : P}
    (hA : A μ ∈ generalLinearSet V (StrongDual ℝ V)) : A μ (idealPreconditioner A (v, μ)) = v :=
  self_apply_inverse_of_mem_generalLinearSet hA v
/-- Characterization `A μ x = v ↔ x = idealPreconditioner A (v, μ)` when `A μ` is invertible. -/
theorem eq_idealPreconditioner_iff {A : P → V →L[ℝ] StrongDual ℝ V} {v : StrongDual ℝ V} {μ : P}
    (hA : A μ ∈ generalLinearSet V (StrongDual ℝ V)) {x : V} :
    A μ x = v ↔ x = idealPreconditioner A (v, μ) :=
  ⟨fun hx ↦ by rw [idealPreconditioner_apply, ← hx, inverse_apply_self_of_mem_generalLinearSet hA],
   fun hx ↦ hx ▸ apply_idealPreconditioner v hA⟩
/-- Joint nonlinearity of `idealPreconditioner`: if `A` takes two distinct invertible values on
`S ⊆ P`, no `ℝ`-linear map `(StrongDual ℝ V × P) →ₗ[ℝ] V` agrees with `idealPreconditioner A` on
`Set.univ ×ˢ S`. -/
theorem not_exists_linear_idealPreconditioner [AddCommGroup P] [Module ℝ P]
    {A : P → V →L[ℝ] StrongDual ℝ V} {S : Set P} {μ₁ μ₂ : P} (hμ₁ : μ₁ ∈ S) (hμ₂ : μ₂ ∈ S)
    (hA₁ : A μ₁ ∈ generalLinearSet V (StrongDual ℝ V))
    (hA₂ : A μ₂ ∈ generalLinearSet V (StrongDual ℝ V)) (hne : A μ₁ ≠ A μ₂) :
    ¬ ∃ L : (StrongDual ℝ V × P) →ₗ[ℝ] V,
        ∀ (v : StrongDual ℝ V) (μ : P), μ ∈ S → idealPreconditioner A (v, μ) = L (v, μ) := by
  rintro ⟨L, hL⟩
  have hL0 : ∀ μ ∈ S, L (0, μ) = 0 := fun μ hμ ↦ by simpa using (hL 0 μ hμ).symm
  have hinv : (A μ₁).inverse = (A μ₂).inverse := ContinuousLinearMap.ext fun v ↦ by
    have hv : ∀ μ ∈ S, (A μ).inverse v = L (v, 0) := fun μ hμ ↦ by
      calc (A μ).inverse v = L ((v, 0) + (0, μ)) := by simpa using hL v μ hμ
        _ = L (v, 0) := by rw [map_add, hL0 μ hμ, add_zero]
    exact (hv μ₁ hμ₁).trans (hv μ₂ hμ₂).symm
  exact hne (by rw [← inverse_inverse_of_mem_generalLinearSet hA₁,
    ← inverse_inverse_of_mem_generalLinearSet hA₂, hinv])
/-- Implicit parameter-independent preconditioner $\hat{\mathscr{P}}(v, \mu) =
\mathscr{P}(v, g(v))$. -/
noncomputable def implicitPreconditioner (A : P → V →L[ℝ] StrongDual ℝ V)
    (g : StrongDual ℝ V → P) : StrongDual ℝ V × P → V := fun p ↦ idealPreconditioner A (p.1, g p.1)
@[simp, grind =] theorem implicitPreconditioner_apply (A : P → V →L[ℝ] StrongDual ℝ V)
    (g : StrongDual ℝ V → P) (v : StrongDual ℝ V) (μ : P) :
    implicitPreconditioner A g (v, μ) = idealPreconditioner A (v, g v) := by rfl
/-- Explicit `μ`-independence of `implicitPreconditioner A g` in its second argument. -/
theorem implicitPreconditioner_indep_param (A : P → V →L[ℝ] StrongDual ℝ V)
    (g : StrongDual ℝ V → P) (v : StrongDual ℝ V) (μ₁ μ₂ : P) :
    implicitPreconditioner A g (v, μ₁) = implicitPreconditioner A g (v, μ₂) := by rfl
/-- Exactness of `implicitPreconditioner A g` on `{b μ}` when `Function.LeftInverse g b`. -/
theorem apply_implicitPreconditioner_of_leftInverse {A : P → V →L[ℝ] StrongDual ℝ V}
    {b : P → StrongDual ℝ V} {g : StrongDual ℝ V → P}
    (hA_inv : ∀ μ : P, A μ ∈ generalLinearSet V (StrongDual ℝ V))
    (hgb : Function.LeftInverse g b) (μ : P) {v : StrongDual ℝ V}
    (hv : v ∈ ({b μ} : Set (StrongDual ℝ V))) :
    A μ (implicitPreconditioner A g (v, μ)) = v := by
  rcases mem_singleton_iff.mp hv with rfl
  rw [implicitPreconditioner_apply, hgb μ]; exact apply_idealPreconditioner (b μ) (hA_inv μ)
end IdealAndImplicitBasic

/-! ### 4. Continuity and Dugundji Extension Preconditioners -/
section ContinuityAndDugundji
variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Two-sided norm sandwich between supervised error and unsupervised residual when `0 < ‖A μ‖`. -/
theorem norm_sub_idealPreconditioner_bounds {A : P → V →L[ℝ] StrongDual ℝ V}
    (precond : StrongDual ℝ V × P → V) (v : StrongDual ℝ V) {μ : P}
    (hA : A μ ∈ generalLinearSet V (StrongDual ℝ V)) (hAnorm : 0 < ‖A μ‖) :
    ‖A μ‖⁻¹ * ‖v - A μ (precond (v, μ))‖ ≤ ‖precond (v, μ) - idealPreconditioner A (v, μ)‖ ∧
      ‖precond (v, μ) - idealPreconditioner A (v, μ)‖ ≤
        ‖(A μ).inverse‖ * ‖v - A μ (precond (v, μ))‖ := by
  have hres : v - A μ (precond (v, μ)) =
      -(A μ (precond (v, μ) - idealPreconditioner A (v, μ))) := by
    rw [map_sub, apply_idealPreconditioner v hA, neg_sub]
  have herr : precond (v, μ) - idealPreconditioner A (v, μ) =
      -((A μ).inverse (v - A μ (precond (v, μ)))) := by
    rw [map_sub, inverse_apply_self_of_mem_generalLinearSet hA, idealPreconditioner_apply, neg_sub]
  exact ⟨(inv_mul_le_iff₀ hAnorm).mpr (by rw [hres, norm_neg]; exact (A μ).le_opNorm _),
    by rw [herr, norm_neg]; exact (A μ).inverse.le_opNorm _⟩
variable [TopologicalSpace P]
/-- On a compact absolute retract `P`, any continuous injective forcing map `b : P → StrongDual ℝ V`
is a closed embedding whose inverse on `Set.range b` extends via Dugundji's theorem to a global
continuous left inverse `g : C(StrongDual ℝ V, P)`. -/
theorem exists_continuous_leftInverse_of_injective_rhs [CompactSpace P]
    (hP_ar : TopologicalSpace.IsAbsoluteRetractForMetrizable P) {b : P → StrongDual ℝ V}
    (hb_cont : Continuous b) (hb_inj : Function.Injective b) :
    Topology.IsClosedEmbedding b ∧ ∃ g : C(StrongDual ℝ V, P), Function.LeftInverse g b := by
  have hb_emb : Topology.IsClosedEmbedding b := hb_cont.isClosedEmbedding hb_inj
  obtain ⟨g, hg⟩ := hP_ar.exists_extension hb_emb.isClosed_range
    (hb_emb.isEmbedding.toHomeomorph.symm : C(↥(Set.range b), P))
  exact ⟨hb_emb, g, fun μ ↦ congr($(hg) ⟨b μ, mem_range_self μ⟩).trans
    (hb_emb.isEmbedding.toHomeomorph_symm_apply μ)⟩
variable [CompleteSpace V]
/-- Continuity of `idealPreconditioner A` on `StrongDual ℝ V × P` for any topological space `P` and
Banach space `V`, proved via `generalLinearInversion` and continuous bilinear evaluation. -/
@[continuity] theorem continuous_idealPreconditioner {A : P → V →L[ℝ] StrongDual ℝ V}
    (hA_cont : Continuous A) (hA_inv : ∀ μ : P, A μ ∈ generalLinearSet V (StrongDual ℝ V)) :
    Continuous (idealPreconditioner A) := by
  let invA : P → StrongDual ℝ V →L[ℝ] V :=
    Subtype.val ∘ generalLinearInversion ∘ fun μ ↦ ⟨A μ, hA_inv μ⟩
  have hinvA : Continuous invA :=
    continuous_subtype_val.comp (continuous_generalLinearInversion.comp (hA_cont.subtype_mk hA_inv))
  have heq : idealPreconditioner A =
      (fun q : (StrongDual ℝ V →L[ℝ] V) × StrongDual ℝ V ↦ q.1 q.2) ∘
        fun p : StrongDual ℝ V × P ↦ (invA p.2, p.1) := by ext ⟨v, μ⟩; simp [invA]
  rw [heq]
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := StrongDual ℝ V) (F := V)).continuous.comp
    ((hinvA.comp continuous_snd).prodMk continuous_fst)
/-- Existence of a continuous matrix-free preconditioner mapping every `(v, μ)` to the unique
solution `x` of `A μ x = v`. -/
theorem exists_continuous_idealPreconditioner {A : P → V →L[ℝ] StrongDual ℝ V}
    (hA_cont : Continuous A) (hA_inv : ∀ μ : P, A μ ∈ generalLinearSet V (StrongDual ℝ V)) :
    ∃ precond : StrongDual ℝ V × P → V, Continuous precond ∧
      (∀ (v : StrongDual ℝ V) (μ : P) (x : V), A μ x = v → precond (v, μ) = x) ∧
      (∀ (v : StrongDual ℝ V) (μ : P), A μ (precond (v, μ)) = v) :=
  ⟨idealPreconditioner A, continuous_idealPreconditioner hA_cont hA_inv,
    fun _ _ _ hx ↦ ((eq_idealPreconditioner_iff (hA_inv _)).mp hx).symm,
    fun v μ ↦ apply_idealPreconditioner v (hA_inv μ)⟩
/-- On a Banach space `V`, pointwise unique solvability `∀ μ v, ∃! x, A μ x = v` implies
`A μ ∈ generalLinearSet` via Banach's open mapping theorem, yielding a continuous exact matrix-free
preconditioner. -/
theorem exists_continuous_idealPreconditioner_of_existsUnique {A : P → V →L[ℝ] StrongDual ℝ V}
    (hA_cont : Continuous A) (hsol : ∀ (μ : P) (v : StrongDual ℝ V), ∃! x : V, A μ x = v) :
    ∃ precond : StrongDual ℝ V × P → V, Continuous precond ∧
      (∀ (v : StrongDual ℝ V) (μ : P) (x : V), A μ x = v → precond (v, μ) = x) ∧
      (∀ (v : StrongDual ℝ V) (μ : P), A μ (precond (v, μ)) = v) :=
  exists_continuous_idealPreconditioner hA_cont fun μ ↦
    mem_generalLinearSet_iff_bijective.mpr
      ((Function.bijective_iff_existsUnique (A μ)).mpr (hsol μ))
/-- Continuity of `implicitPreconditioner A g` when `A` and `g` are continuous. -/
@[continuity] theorem continuous_implicitPreconditioner {A : P → V →L[ℝ] StrongDual ℝ V}
    {g : StrongDual ℝ V → P} (hA_cont : Continuous A)
    (hA_inv : ∀ μ : P, A μ ∈ generalLinearSet V (StrongDual ℝ V))
    (hg_cont : Continuous g) : Continuous (implicitPreconditioner A g) :=
  (continuous_idealPreconditioner hA_cont hA_inv).comp
    (continuous_fst.prodMk (hg_cont.comp continuous_fst))
/-- Dugundji implicit preconditioner existence theorem for compact absolute-retract spaces `P`. -/
theorem exists_dugundji_implicitPreconditioner [CompactSpace P]
    (hP_ar : TopologicalSpace.IsAbsoluteRetractForMetrizable P) {A : P → V →L[ℝ] StrongDual ℝ V}
    (hA_cont : Continuous A) (hA_inv : ∀ μ : P, A μ ∈ generalLinearSet V (StrongDual ℝ V))
    {b : P → StrongDual ℝ V} (hb_cont : Continuous b) (hb_inj : Function.Injective b) :
    ∃ g : C(StrongDual ℝ V, P), Function.LeftInverse g b ∧
      Continuous (implicitPreconditioner A g) ∧
      (∀ v μ₁ μ₂, implicitPreconditioner A g (v, μ₁) = implicitPreconditioner A g (v, μ₂)) ∧
      (∀ μ, ∀ v ∈ ({b μ} : Set (StrongDual ℝ V)),
        A μ (implicitPreconditioner A g (v, μ)) = v) := by
  obtain ⟨-, g, hgb⟩ := exists_continuous_leftInverse_of_injective_rhs hP_ar hb_cont hb_inj
  exact ⟨g, hgb, continuous_implicitPreconditioner hA_cont hA_inv g.continuous,
    implicitPreconditioner_indep_param A g,
    fun μ _ hv ↦ apply_implicitPreconditioner_of_leftInverse hA_inv hgb μ hv⟩
end ContinuityAndDugundji

/-- Specialization of `exists_dugundji_implicitPreconditioner` to any nonempty compact metrizable
convex subset `C` of a locally convex real topological vector space `E`. -/
theorem exists_dugundji_implicitPreconditioner_of_convex {E V : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {C : Set E} [TopologicalSpace.MetrizableSpace ↥C]
    (hC_ne : C.Nonempty) (hC_compact : IsCompact C) (hC_conv : Convex ℝ C) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {A : ↥C → V →L[ℝ] StrongDual ℝ V} (hA_cont : Continuous A)
    (hA_inv : ∀ μ : ↥C, A μ ∈ generalLinearSet V (StrongDual ℝ V)) {b : ↥C → StrongDual ℝ V}
    (hb_cont : Continuous b) (hb_inj : Function.Injective b) :
    ∃ g : C(StrongDual ℝ V, ↥C), Function.LeftInverse g b ∧
      Continuous (implicitPreconditioner A g) ∧
      (∀ v μ₁ μ₂, implicitPreconditioner A g (v, μ₁) = implicitPreconditioner A g (v, μ₂)) ∧
      (∀ μ, ∀ v ∈ ({b μ} : Set (StrongDual ℝ V)),
        A μ (implicitPreconditioner A g (v, μ)) = v) := by
  have : CompactSpace ↥C := isCompact_iff_compactSpace.mp hC_compact
  exact exists_dugundji_implicitPreconditioner
    (TopologicalSpace.isAbsoluteRetractForMetrizable_of_convex hC_ne hC_conv)
    hA_cont hA_inv hb_cont hb_inj

/-- Counterexample to dropping convexity/`IsAbsoluteRetractForMetrizable`: on the compact two-point
metric space `({0, 1} : Set ℝ)` and Banach space `V = EuclideanSpace ℝ (Fin 2)`, there is a
continuous injective forcing map `b` admitting no continuous global left inverse on
`StrongDual ℝ V`. -/
theorem not_exists_continuous_leftInverse_twoPoint :
    let P := ↥({0, 1} : Set ℝ)
    let V := EuclideanSpace ℝ (Fin 2)
    CompactSpace P ∧ ∃ b : P → StrongDual ℝ V, Continuous b ∧ Function.Injective b ∧
      ¬ ∃ g : C(StrongDual ℝ V, P), Function.LeftInverse g b := by
  let P := ↥({0, 1} : Set ℝ)
  let V := EuclideanSpace ℝ (Fin 2)
  have hcomp : CompactSpace P :=
    isCompact_iff_compactSpace.mp ((Set.toFinite ({0, 1} : Set ℝ)).isCompact)
  let b : P → StrongDual ℝ V := fun μ ↦ (μ : ℝ) • EuclideanSpace.proj 0
  have hb_cont : Continuous b := continuous_subtype_val.smul continuous_const
  have hb_inj : Function.Injective b := fun μ₁ μ₂ h ↦ Subtype.ext <| by
    have hv := congrArg (fun f : StrongDual ℝ V ↦ f (WithLp.toLp 2 ![1, 0])) h
    change (μ₁ : ℝ) * 1 = (μ₂ : ℝ) * 1 at hv; linarith
  refine ⟨hcomp, b, hb_cont, hb_inj, fun ⟨g, hgb⟩ ↦ ?_⟩
  let γ : ℝ → ℝ := fun t ↦ (g (t • EuclideanSpace.proj 0) : ℝ)
  have hγ : Continuous γ :=
    continuous_subtype_val.comp (g.continuous.comp (continuous_id.smul continuous_const))
  have h0 : γ 0 = 0 := congrArg Subtype.val (hgb ⟨0, by simp⟩)
  have h1 : γ 1 = 1 := congrArg Subtype.val (hgb ⟨1, by simp⟩)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one' ℝ) hγ.continuousOn
    (show (1 / 2 : ℝ) ∈ Set.Icc (γ 0) (γ 1) by rw [h0, h1]; constructor <;> norm_num)
  rcases (g (t • EuclideanSpace.proj 0)).2 with ht0 | ht1 <;>
    [linarith [ht.symm.trans ht0]; linarith [ht.symm.trans ht1]]

private noncomputable def realScalarDualOp (c : ℝ) : ℝ →L[ℝ] StrongDual ℝ ℝ :=
  c • ContinuousLinearMap.smulRight (.id ℝ ℝ) (.id ℝ ℝ)

private theorem continuous_realScalarDualOp : Continuous realScalarDualOp :=
  continuous_id.smul continuous_const

private theorem realScalarDualOp_mem_generalLinearSet {c : ℝ} (hc : c ≠ 0) :
    realScalarDualOp c ∈ generalLinearSet ℝ (StrongDual ℝ ℝ) ∧
      (realScalarDualOp c).inverse = c⁻¹ • ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) := by
  let B : StrongDual ℝ ℝ →L[ℝ] ℝ := c⁻¹ • ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hleft : B.comp (realScalarDualOp c) = .id ℝ ℝ :=
    ContinuousLinearMap.ext fun x ↦ by simp [B, realScalarDualOp, hc]
  have hright : (realScalarDualOp c).comp B = .id ℝ (StrongDual ℝ ℝ) :=
    ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun y ↦ by
      have hv : v y = y * v 1 := by simpa [mul_comm] using v.map_smul y (1 : ℝ)
      change c * (c⁻¹ * v 1 * y) = v y; rw [hv]; field_simp [hc]
  exact ⟨mem_generalLinearSet_iff.mpr ⟨B, hleft, hright⟩,
    (eq_inverse_of_comp_eq_id hleft hright).symm⟩

/-- Concrete continuous invertible operator family on `ℝ` whose `idealPreconditioner` is jointly
nonlinear over `Set.Icc (1 : ℝ) 2`. -/
theorem exists_nonlinear_idealPreconditioner_Icc :
    ∃ A : ℝ → ℝ →L[ℝ] StrongDual ℝ ℝ,
      Continuous A ∧ (∀ μ : ℝ, A μ ∈ generalLinearSet ℝ (StrongDual ℝ ℝ)) ∧
      ¬ ∃ L : (StrongDual ℝ ℝ × ℝ) →ₗ[ℝ] ℝ, ∀ (v : StrongDual ℝ ℝ) (μ : ℝ),
          μ ∈ Set.Icc (1 : ℝ) 2 → idealPreconditioner A (v, μ) = L (v, μ) := by
  let A : ℝ → ℝ →L[ℝ] StrongDual ℝ ℝ := fun μ ↦ realScalarDualOp (1 + μ ^ 2)
  have hA : ∀ μ : ℝ, A μ ∈ generalLinearSet ℝ (StrongDual ℝ ℝ) := fun μ ↦
    (realScalarDualOp_mem_generalLinearSet (by positivity)).1
  have hne : A 1 ≠ A 2 := fun h ↦ by
    have hv := congrArg (fun T : ℝ →L[ℝ] StrongDual ℝ ℝ ↦ T 1 1) h
    simp [A, realScalarDualOp] at hv; norm_num at hv
  exact ⟨A, continuous_realScalarDualOp.comp (by fun_prop), hA,
    not_exists_linear_idealPreconditioner (by norm_num) (by norm_num) (hA 1) (hA 2) hne⟩

/-- Concrete witness on `V = ℝ` and `P = Set.Icc (1 : ℝ) 2` showing that `implicitPreconditioner`
differs from `idealPreconditioner`, is nonlinear in `v` for every `μ ∈ P`, and remains exact on
`{b μ}`. -/
theorem exists_implicitPreconditioner_nonlinear_and_ne :
    ∃ (A : ↥(Set.Icc (1 : ℝ) 2) → ℝ →L[ℝ] StrongDual ℝ ℝ)
      (b : ↥(Set.Icc (1 : ℝ) 2) → StrongDual ℝ ℝ)
      (g : C(StrongDual ℝ ℝ, ↥(Set.Icc (1 : ℝ) 2))),
      Continuous A ∧ (∀ μ, A μ ∈ generalLinearSet ℝ (StrongDual ℝ ℝ)) ∧
      Continuous b ∧ Function.Injective b ∧ Continuous (implicitPreconditioner A g) ∧
      implicitPreconditioner A g ≠ idealPreconditioner A ∧
      (∀ μ : ↥(Set.Icc (1 : ℝ) 2), ¬ ∃ L : StrongDual ℝ ℝ →ₗ[ℝ] ℝ,
        ∀ v : StrongDual ℝ ℝ, implicitPreconditioner A g (v, μ) = L v) ∧
      (∀ μ, ∀ v ∈ ({b μ} : Set (StrongDual ℝ ℝ)),
        A μ (implicitPreconditioner A g (v, μ)) = v) := by
  let A : ↥(Set.Icc (1 : ℝ) 2) → ℝ →L[ℝ] StrongDual ℝ ℝ := fun μ ↦ realScalarDualOp (μ : ℝ)
  let b : ↥(Set.Icc (1 : ℝ) 2) → StrongDual ℝ ℝ := fun μ ↦ (μ : ℝ) • .id ℝ ℝ
  have hA_cont : Continuous A := continuous_realScalarDualOp.comp continuous_subtype_val
  have hA_inv : ∀ μ, A μ ∈ generalLinearSet ℝ (StrongDual ℝ ℝ) :=
    fun μ ↦ (realScalarDualOp_mem_generalLinearSet (by linarith [μ.2.1])).1
  have hb_cont : Continuous b := continuous_subtype_val.smul continuous_const
  have hb_inj : Function.Injective b := fun _ _ h ↦ Subtype.ext <| by
    simpa [b] using congrArg (fun f : StrongDual ℝ ℝ ↦ f 1) h
  obtain ⟨g, hgb, hg_cont, -, hg_exact⟩ := exists_dugundji_implicitPreconditioner_of_convex
    ⟨1, by norm_num⟩ isCompact_Icc (convex_Icc 1 2) hA_cont hA_inv hb_cont hb_inj
  let μ₁ : ↥(Set.Icc (1 : ℝ) 2) := ⟨1, by norm_num⟩
  let μ₂ : ↥(Set.Icc (1 : ℝ) 2) := ⟨2, by norm_num⟩
  have hval : ∀ μ ν, implicitPreconditioner A g (b μ, ν) = 1 := fun μ _ ↦ by
    have hμ : (μ : ℝ) ≠ 0 := by linarith [μ.2.1]
    rw [implicitPreconditioner_apply, hgb μ, idealPreconditioner_apply]
    change (realScalarDualOp (μ : ℝ)).inverse (b μ) = 1
    rw [(realScalarDualOp_mem_generalLinearSet hμ).2]; simp [b, hμ]
  have hne : implicitPreconditioner A g ≠ idealPreconditioner A := fun heq ↦ by
    have hrhs : idealPreconditioner A (b μ₁, μ₂) = 1 / 2 := by
      rw [idealPreconditioner_apply]; change (realScalarDualOp 2).inverse (b μ₁) = 1 / 2
      rw [(realScalarDualOp_mem_generalLinearSet (c := 2) (by norm_num)).2]; simp [b, μ₁]
    have h12 : (1 : ℝ) = 1 / 2 := (hval μ₁ μ₂).symm.trans (congrFun heq (b μ₁, μ₂) |>.trans hrhs)
    norm_num at h12
  refine ⟨A, b, g, hA_cont, hA_inv, hb_cont, hb_inj, hg_cont, hne, fun μ ⟨L, hL⟩ ↦ ?_, hg_exact⟩
  have hb₂ : b μ₂ = (2 : ℝ) • b μ₁ := ContinuousLinearMap.ext fun _ ↦ by simp [b, μ₁, μ₂]
  have hL₂ : L (b μ₂) = 1 := (hL (b μ₂)).symm.trans (hval μ₂ μ)
  rw [hb₂, L.map_smul, smul_eq_mul, (hL (b μ₁)).symm.trans (hval μ₁ μ)] at hL₂; norm_num at hL₂

/-! ### 5. Unsupervised Residual Learning and Empirical Risk Minimization -/

/-- On `EuclideanSpace ℝ (Fin 2)` with a 1D scalar hypothesis class excluding `A.inverse`, the
unique minimizer of the supervised error (`3 / 5`) differs strictly from the unique minimizer of
the unsupervised residual (`9 / 17`). -/
theorem exists_supervised_ne_unsupervised_minimizer_fin_two :
    let E := EuclideanSpace ℝ (Fin 2)
    ∃ (A : E →L[ℝ] StrongDual ℝ E) (v : StrongDual ℝ E)
      (H : ℝ → StrongDual ℝ E →L[ℝ] E) (c_sup c_unsup : ℝ),
      A ∈ generalLinearSet E (StrongDual ℝ E) ∧ (∀ c : ℝ, H c ≠ A.inverse) ∧ c_sup ≠ c_unsup ∧
      (∀ c : ℝ, c ≠ c_sup → ‖H c_sup v - A.inverse v‖ < ‖H c v - A.inverse v‖) ∧
      (∀ c : ℝ, c ≠ c_unsup → ‖v - A (H c_unsup v)‖ < ‖v - A (H c v)‖) := by
  intro E; let e : E ≃ₗᵢ[ℝ] StrongDual ℝ E := InnerProductSpace.toDual ℝ E
  let diagOp : ℝ → E →L[ℝ] E := fun d ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
    |>.comp (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, d • EuclideanSpace.proj 1])
  have hd0 : ∀ d (u : E), (diagOp d u).ofLp 0 = u.ofLp 0 := fun _ _ ↦ rfl
  have hd1 : ∀ d (u : E), (diagOp d u).ofLp 1 = d * u.ofLp 1 := fun _ _ ↦ rfl
  let A : E →L[ℝ] StrongDual ℝ E := e.toContinuousLinearEquiv.toContinuousLinearMap.comp (diagOp 2)
  let Ainv : StrongDual ℝ E →L[ℝ] E :=
    (diagOp (1 / 2)).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hleft : Ainv.comp A = .id ℝ E := by
    ext x i; fin_cases i <;> simp [A, Ainv, hd0, hd1]
  have hright : A.comp Ainv = .id ℝ (StrongDual ℝ E) := ContinuousLinearMap.ext fun f ↦ by
    have hDA : diagOp 2 (diagOp (1 / 2) (e.symm f)) = e.symm f := by
      ext i; fin_cases i <;> simp [hd0, hd1]
    change e (diagOp 2 (diagOp (1 / 2) (e.symm f))) = f; rw [hDA, e.apply_symm_apply]
  have hA_inv : A.inverse = Ainv := (eq_inverse_of_comp_eq_id hleft hright).symm
  let w : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2]
  have hw : w.ofLp 0 = 1 ∧ w.ofLp 1 = 2 := ⟨rfl, rfl⟩
  let v : StrongDual ℝ E := e w
  let H : ℝ → StrongDual ℝ E →L[ℝ] E :=
    fun c ↦ c • e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hHv : ∀ c : ℝ, H c v = c • w := fun c ↦ by simp [H, v]
  have hAv : Ainv v = diagOp (1 / 2) w := by simp [Ainv, v]
  have hH_ne : ∀ c : ℝ, H c ≠ A.inverse := fun c hc ↦ by
    have h0 := congrArg (fun T : _ →L[ℝ] E ↦ (T v).ofLp 0) hc
    have h1 := congrArg (fun T : _ →L[ℝ] E ↦ (T v).ofLp 1) hc
    rw [hHv, hA_inv, hAv] at h0 h1
    change c * w.ofLp 0 = (diagOp (1 / 2) w).ofLp 0 at h0
    change c * w.ofLp 1 = (diagOp (1 / 2) w).ofLp 1 at h1
    rw [hw.1, hd0] at h0; rw [hw.2, hd1] at h1; linarith
  have hsup_sq : ∀ c : ℝ, ‖H c v - A.inverse v‖ ^ 2 = 5 * (c - 3 / 5) ^ 2 + 1 / 5 := fun c ↦ by
    rw [hHv, hA_inv, hAv, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (c * w.ofLp 0 - (diagOp (1 / 2) w).ofLp 0) ^ 2 +
      (c * w.ofLp 1 - (diagOp (1 / 2) w).ofLp 1) ^ 2 = _
    rw [hd0, hd1, hw.1, hw.2]; ring
  have hunsup_sq : ∀ c : ℝ, ‖v - A (H c v)‖ ^ 2 = 17 * (c - 9 / 17) ^ 2 + 4 / 17 := fun c ↦ by
    have hiso : v - A (H c v) = e (w - c • diagOp 2 w) := by simp [v, A, H]
    rw [hiso, e.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (w.ofLp 0 - c * (diagOp 2 w).ofLp 0) ^ 2 +
      (w.ofLp 1 - c * (diagOp 2 w).ofLp 1) ^ 2 = _
    rw [hd0, hd1, hw.1, hw.2]; ring
  refine ⟨A, v, H, 3 / 5, 9 / 17, mem_generalLinearSet_iff.mpr ⟨Ainv, hleft, hright⟩, hH_ne,
    by norm_num, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hlt : ‖H (3 / 5) v - A.inverse v‖ ^ 2 < ‖H c v - A.inverse v‖ ^ 2 := by
      rw [hsup_sq (3 / 5), hsup_sq c]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hc)]
    nlinarith [norm_nonneg (H (3 / 5) v - A.inverse v), norm_nonneg (H c v - A.inverse v)]
  · have hlt : ‖v - A (H (9 / 17) v)‖ ^ 2 < ‖v - A (H c v)‖ ^ 2 := by
      rw [hunsup_sq (9 / 17), hunsup_sq c]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hc)]
    nlinarith [norm_nonneg (v - A (H (9 / 17) v)), norm_nonneg (v - A (H c v))]

section RiskFunctional
variable {P V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] {N_P : ℕ} {N_K : Fin N_P → ℕ}

/-- Empirical unsupervised risk $\mathfrak{R}(\mathscr{P})$ over samples `μs` and `vs`. -/
noncomputable def empiricalRisk (A : P → V →L[ℝ] StrongDual ℝ V) (μs : Fin N_P → P)
    (vs : ∀ j : Fin N_P, Fin (N_K j) → StrongDual ℝ V) (precond : StrongDual ℝ V × P → V) : ℝ :=
  (N_P : ℝ)⁻¹ * ∑ j : Fin N_P, (N_K j : ℝ)⁻¹ *
    ∑ i : Fin (N_K j), ‖vs j i - A (μs j) (precond (vs j i, μs j))‖
theorem empiricalRisk_def (A : P → V →L[ℝ] StrongDual ℝ V) (μs : Fin N_P → P)
    (vs : ∀ j : Fin N_P, Fin (N_K j) → StrongDual ℝ V) (precond : StrongDual ℝ V × P → V) :
    empiricalRisk A μs vs precond = (N_P : ℝ)⁻¹ * ∑ j : Fin N_P, (N_K j : ℝ)⁻¹ *
      ∑ i : Fin (N_K j), ‖vs j i - A (μs j) (precond (vs j i, μs j))‖ := by rfl

/-- Nonnegativity of `empiricalRisk`. -/
theorem empiricalRisk_nonneg (A : P → V →L[ℝ] StrongDual ℝ V) (μs : Fin N_P → P)
    (vs : ∀ j : Fin N_P, Fin (N_K j) → StrongDual ℝ V) (precond : StrongDual ℝ V × P → V) :
    0 ≤ empiricalRisk A μs vs precond := by
  rw [empiricalRisk_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_P)) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (N_K j)))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

/-- `idealPreconditioner A` achieves zero `empiricalRisk` when each `A (μs j)` is invertible. -/
theorem empiricalRisk_idealPreconditioner_eq_zero {A : P → V →L[ℝ] StrongDual ℝ V}
    (μs : Fin N_P → P) (hA_inv : ∀ j : Fin N_P, A (μs j) ∈ generalLinearSet V (StrongDual ℝ V))
    (vs : ∀ j : Fin N_P, Fin (N_K j) → StrongDual ℝ V) :
    empiricalRisk A μs vs (idealPreconditioner A) = 0 := by
  rw [empiricalRisk_def]; simp [self_apply_inverse_of_mem_generalLinearSet (hA_inv _)]

private theorem continuous_finset_sum_real {Θ ι : Type*} [TopologicalSpace Θ] (s : Finset ι)
    {f : ι → Θ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Continuity of `θ ↦ empiricalRisk A μs vs (arch θ)` under pointwise continuity in `θ`. -/
theorem continuous_empiricalRisk {Θ : Type*} [TopologicalSpace Θ]
    (A : P → V →L[ℝ] StrongDual ℝ V) (μs : Fin N_P → P)
    (vs : ∀ j : Fin N_P, Fin (N_K j) → StrongDual ℝ V) (arch : Θ → StrongDual ℝ V × P → V)
    (harch : ∀ (j : Fin N_P) (i : Fin (N_K j)), Continuous (fun θ : Θ ↦ arch θ (vs j i, μs j))) :
    Continuous (fun θ : Θ ↦ empiricalRisk A μs vs (arch θ)) := by
  simp only [empiricalRisk_def]
  refine continuous_const.mul (continuous_finset_sum_real _ fun j _ ↦ ?_)
  refine continuous_const.mul (continuous_finset_sum_real _ fun i _ ↦ ?_)
  exact (continuous_const.sub ((A (μs j)).continuous.comp (harch j i))).norm

/-- Existence of an empirical risk minimizer on any nonempty compact parameter set `Θ_set`. -/
theorem exists_isLeast_empiricalRisk {Θ : Type*} [TopologicalSpace Θ] {Θ_set : Set Θ}
    (hΘ_compact : IsCompact Θ_set) (hΘ_ne : Θ_set.Nonempty) (A : P → V →L[ℝ] StrongDual ℝ V)
    (μs : Fin N_P → P) (vs : ∀ j : Fin N_P, Fin (N_K j) → StrongDual ℝ V)
    (arch : Θ → StrongDual ℝ V × P → V)
    (harch : ∀ (j : Fin N_P) (i : Fin (N_K j)), Continuous (fun θ : Θ ↦ arch θ (vs j i, μs j))) :
    ∃ θ_star ∈ Θ_set, IsLeast ((fun θ : Θ ↦ empiricalRisk A μs vs (arch θ)) '' Θ_set)
      (empiricalRisk A μs vs (arch θ_star)) := by
  obtain ⟨_, ⟨θ_star, hθ_mem, rfl⟩, hle⟩ :=
    (hΘ_compact.image (continuous_empiricalRisk A μs vs arch harch)).exists_isLeast
      (hΘ_ne.image _)
  exact ⟨θ_star, hθ_mem, ⟨mem_image_of_mem _ hθ_mem, hle⟩⟩

/-- Existence of an empirical risk minimizer on any nonempty closed Euclidean ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin t)) R` (`0 ≤ R`) in the finite-dimensional
parameter space $\mathbb{R}^t$. -/
theorem exists_isLeast_empiricalRisk_closedBall {t : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (A : P → V →L[ℝ] StrongDual ℝ V) (μs : Fin N_P → P)
    (vs : ∀ j : Fin N_P, Fin (N_K j) → StrongDual ℝ V)
    (arch : EuclideanSpace ℝ (Fin t) → StrongDual ℝ V × P → V)
    (harch : ∀ (j : Fin N_P) (i : Fin (N_K j)),
      Continuous (fun θ : EuclideanSpace ℝ (Fin t) ↦ arch θ (vs j i, μs j))) :
    ∃ θ_star ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin t)) R,
      IsLeast
        ((fun θ : EuclideanSpace ℝ (Fin t) ↦ empiricalRisk A μs vs (arch θ)) ''
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin t)) R)
        (empiricalRisk A μs vs (arch θ_star)) :=
  exists_isLeast_empiricalRisk (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin t)) R)
    ⟨0, Metric.mem_closedBall_self hR⟩ A μs vs arch harch

/-- Any continuous coercive functional `f : EuclideanSpace ℝ (Fin t) → ℝ`
(`Tendsto f cocompact atTop`) attains its global minimum over unconstrained $\mathbb{R}^t$. -/
theorem exists_isLeast_univ_of_continuous_coercive {t : ℕ}
    {f : EuclideanSpace ℝ (Fin t) → ℝ} (hf : Continuous f)
    (hcoer : Filter.Tendsto f (Filter.cocompact (EuclideanSpace ℝ (Fin t))) Filter.atTop) :
    ∃ θ_star : EuclideanSpace ℝ (Fin t), IsLeast (Set.range f) (f θ_star) := by
  have hmem : {θ : EuclideanSpace ℝ (Fin t) | f 0 ≤ f θ} ∈
      Filter.cocompact (EuclideanSpace ℝ (Fin t)) := hcoer.eventually_ge_atTop (f 0)
  rw [← Metric.cobounded_eq_cocompact,
    (Metric.hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin t))).mem_iff] at hmem
  rcases hmem with ⟨R, -, hR_sub⟩
  let R' := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  have hball_c : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin t)) R') :=
    isCompact_closedBall 0 R'
  have hball_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin t)) R').Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR'⟩
  obtain ⟨_, ⟨θ_star, hθ_ball, rfl⟩, hle⟩ :=
    (hball_c.image hf).exists_isLeast (hball_ne.image f)
  refine ⟨θ_star, ⟨θ_star, rfl⟩, ?_⟩
  rintro _ ⟨θ, rfl⟩
  by_cases hθ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin t)) R'
  · exact hle ⟨θ, hθ, rfl⟩
  · have hle0 : f θ_star ≤ f 0 := hle ⟨0, Metric.mem_closedBall_self hR', rfl⟩
    have hgt : R < dist θ 0 := by
      rw [Metric.mem_closedBall, not_le] at hθ
      exact lt_of_le_of_lt (le_max_left R 0) hθ
    have hθ_mem : θ ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin t)) R)ᶜ := by
      simpa [Metric.mem_closedBall, not_le] using hgt
    exact hle0.trans (hR_sub hθ_mem)

/-- Unconstrained global empirical risk minimizer over all of $\mathbb{R}^t$ whenever the risk
functional `θ ↦ empiricalRisk A μs vs (arch θ)` is coercive at infinity. -/
theorem exists_isLeast_empiricalRisk_univ_of_tendsto {t : ℕ}
    (A : P → V →L[ℝ] StrongDual ℝ V) (μs : Fin N_P → P)
    (vs : ∀ j : Fin N_P, Fin (N_K j) → StrongDual ℝ V)
    (arch : EuclideanSpace ℝ (Fin t) → StrongDual ℝ V × P → V)
    (harch : ∀ (j : Fin N_P) (i : Fin (N_K j)),
      Continuous (fun θ : EuclideanSpace ℝ (Fin t) ↦ arch θ (vs j i, μs j)))
    (hcoer : Filter.Tendsto (fun θ : EuclideanSpace ℝ (Fin t) ↦ empiricalRisk A μs vs (arch θ))
      (Filter.cocompact (EuclideanSpace ℝ (Fin t))) Filter.atTop) :
    ∃ θ_star : EuclideanSpace ℝ (Fin t),
      IsLeast (Set.range fun θ : EuclideanSpace ℝ (Fin t) ↦ empiricalRisk A μs vs (arch θ))
        (empiricalRisk A μs vs (arch θ_star)) :=
  exists_isLeast_univ_of_continuous_coercive (continuous_empiricalRisk A μs vs arch harch) hcoer

/-- Unconstrained global minimizer over all of $\mathbb{R}^t$ for the $\ell^2$-regularized
empirical risk `empiricalRisk A μs vs (arch θ) + lam * ‖θ‖ ^ 2` (`0 < lam`). -/
theorem exists_isLeast_regularizedEmpiricalRisk_univ {t : ℕ}
    (A : P → V →L[ℝ] StrongDual ℝ V) (μs : Fin N_P → P)
    (vs : ∀ j : Fin N_P, Fin (N_K j) → StrongDual ℝ V)
    (arch : EuclideanSpace ℝ (Fin t) → StrongDual ℝ V × P → V)
    (harch : ∀ (j : Fin N_P) (i : Fin (N_K j)),
      Continuous (fun θ : EuclideanSpace ℝ (Fin t) ↦ arch θ (vs j i, μs j)))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ θ_star : EuclideanSpace ℝ (Fin t),
      IsLeast
        (Set.range fun θ : EuclideanSpace ℝ (Fin t) ↦
          empiricalRisk A μs vs (arch θ) + lam * ‖θ‖ ^ 2)
        (empiricalRisk A μs vs (arch θ_star) + lam * ‖θ_star‖ ^ 2) := by
  have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin t) ↦
      empiricalRisk A μs vs (arch θ) + lam * ‖θ‖ ^ 2) :=
    (continuous_empiricalRisk A μs vs arch harch).add
      (continuous_const.mul (continuous_norm.pow 2))
  refine exists_isLeast_univ_of_continuous_coercive hcont ?_
  rw [Filter.tendsto_atTop]
  intro b
  rw [← Metric.cobounded_eq_cocompact,
    (Metric.hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin t))).eventually_iff]
  let R := Real.sqrt (max b 0 / lam) + 1
  refine ⟨R, trivial, fun θ hθ ↦ ?_⟩
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hθ
  have hR_pos : 0 < R := by positivity
  have hsq : max b 0 / lam ≤ ‖θ‖ ^ 2 := by
    have h1 : Real.sqrt (max b 0 / lam) ≤ ‖θ‖ := by linarith
    have h2 : 0 ≤ max b 0 / lam := by positivity
    rw [← Real.sq_sqrt h2]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hlam_sq : b ≤ lam * ‖θ‖ ^ 2 := by
    calc b ≤ max b 0 := le_max_left b 0
      _ = lam * (max b 0 / lam) := by field_simp
      _ ≤ lam * ‖θ‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hlam.le
  have hr_nn : 0 ≤ empiricalRisk A μs vs (arch θ) := empiricalRisk_nonneg A μs vs (arch θ)
  change b ≤ empiricalRisk A μs vs (arch θ) + lam * ‖θ‖ ^ 2
  linarith

/-- Counterexample showing that without compactness or coercivity, an unconstrained empirical risk
minimizer over $\mathbb{R}^t$ (`t = 1`) need not exist even for invertible `A` and smooth
continuous parameterization `arch`. -/
theorem exists_not_attained_empiricalRisk_univ :
    ∃ (A : Unit → ℝ →L[ℝ] StrongDual ℝ ℝ) (μs : Fin 1 → Unit)
      (vs : Fin 1 → Fin 1 → StrongDual ℝ ℝ)
      (arch : EuclideanSpace ℝ (Fin 1) → StrongDual ℝ ℝ × Unit → ℝ),
      (∀ μ, A μ ∈ generalLinearSet ℝ (StrongDual ℝ ℝ)) ∧
      (∀ j i, Continuous (fun θ : EuclideanSpace ℝ (Fin 1) ↦ arch θ (vs j i, μs j))) ∧
      ¬ ∃ θ_star : EuclideanSpace ℝ (Fin 1),
        IsLeast (Set.range fun θ : EuclideanSpace ℝ (Fin 1) ↦ empiricalRisk A μs vs (arch θ))
          (empiricalRisk A μs vs (arch θ_star)) := by
  let A : Unit → ℝ →L[ℝ] StrongDual ℝ ℝ := fun _ ↦ realScalarDualOp 1
  let μs : Fin 1 → Unit := fun _ ↦ ()
  let vs : Fin 1 → Fin 1 → StrongDual ℝ ℝ := fun _ _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let arch : EuclideanSpace ℝ (Fin 1) → StrongDual ℝ ℝ × Unit → ℝ :=
    fun θ _ ↦ 1 - 1 / (1 + (θ 0) ^ 2)
  refine ⟨A, μs, vs, arch, fun _ ↦ (realScalarDualOp_mem_generalLinearSet one_ne_zero).1,
    fun _ _ ↦ continuous_const.sub (continuous_const.div
      (continuous_const.add ((EuclideanSpace.proj 0).continuous.pow 2))
      (fun θ ↦ by positivity)), ?_⟩
  rintro ⟨θ_star, _, hle⟩
  let θ_next : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ |θ_star 0| + 1)
  have hval : ∀ θ : EuclideanSpace ℝ (Fin 1),
      empiricalRisk A μs vs (arch θ) = 1 + 1 / (1 + (θ 0) ^ 2) := by
    intro θ
    have hpos : 0 < 1 + 1 / (1 + (θ 0) ^ 2) := by positivity
    have hnorm : ‖vs 0 0 - A () (arch θ (vs 0 0, ()))‖ = 1 + 1 / (1 + (θ 0) ^ 2) := by
      have hmap : vs 0 0 - A () (arch θ (vs 0 0, ())) =
          (1 + 1 / (1 + (θ 0) ^ 2)) • ContinuousLinearMap.id ℝ ℝ := by
        ext
        simp only [vs, A, realScalarDualOp, arch, sub_apply, smul_apply, id_apply, smul_eq_mul,
          one_mul, smulRight_apply]
        ring
      rw [hmap, norm_smul, norm_id, Real.norm_eq_abs, abs_of_pos hpos, mul_one]
    simpa [empiricalRisk_def] using hnorm
  have hle_step : empiricalRisk A μs vs (arch θ_star) ≤ empiricalRisk A μs vs (arch θ_next) :=
    hle ⟨θ_next, rfl⟩
  rw [hval θ_star, hval θ_next] at hle_step
  have hden_lt : 1 + (θ_star 0) ^ 2 < 1 + (θ_next 0) ^ 2 := by
    have hsq : (θ_star 0) ^ 2 < (θ_next 0) ^ 2 := by
      have h0 : 0 ≤ |θ_star 0| := abs_nonneg (θ_star 0)
      have h1 : (θ_star 0) ^ 2 = |θ_star 0| ^ 2 := (sq_abs (θ_star 0)).symm
      have h2 : θ_next 0 = |θ_star 0| + 1 := rfl
      nlinarith
    linarith
  have hdiv_lt : 1 / (1 + (θ_next 0) ^ 2) < 1 / (1 + (θ_star 0) ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) hden_lt
  linarith

end RiskFunctional

section MeasureRisk
private theorem integral_empiricalAvg_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (xs : Fin n → α) (f : α → ℝ) :
    ∫ x, f x ∂((n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (xs i)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, f (xs i) := by
  have heq : ((n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (xs i)) =
      (TauCeti.Probability.empiricalFiniteMeasure xs : Measure α) := by
    rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, Fintype.card_fin, Finset.smul_sum]
  rw [heq, TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    Fintype.card_fin, smul_eq_mul]

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Empirical right-hand-side measure $M^{-1} \sum_i \delta_{v_i}$. -/
noncomputable def empiricalRhsMeasure [MeasurableSpace (StrongDual ℝ V)] {M : ℕ}
    (vs_j : Fin M → StrongDual ℝ V) : Measure (StrongDual ℝ V) :=
  (M : ℝ≥0∞)⁻¹ • ∑ i : Fin M, Measure.dirac (vs_j i)
theorem empiricalRhsMeasure_def [MeasurableSpace (StrongDual ℝ V)] {M : ℕ}
    (vs_j : Fin M → StrongDual ℝ V) :
    empiricalRhsMeasure vs_j = (M : ℝ≥0∞)⁻¹ • ∑ i : Fin M, Measure.dirac (vs_j i) := by rfl
/-- Identification of `empiricalRhsMeasure` with `TauCeti.Probability.empiricalFiniteMeasure`. -/
theorem empiricalRhsMeasure_eq_empiricalFiniteMeasure [MeasurableSpace (StrongDual ℝ V)] {M : ℕ}
    (vs_j : Fin M → StrongDual ℝ V) :
    empiricalRhsMeasure vs_j = (TauCeti.Probability.empiricalFiniteMeasure vs_j : Measure _) := by
  rw [empiricalRhsMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    Fintype.card_fin, Finset.smul_sum]
variable [MeasurableSpace P]
/-- Population unsupervised risk for a single forcing family `b μ` under parameter measure `ρ`. -/
noncomputable def singleRhsPopulationRisk (A : P → V →L[ℝ] StrongDual ℝ V)
    (b : P → StrongDual ℝ V) (ρ : Measure P) (precond : StrongDual ℝ V × P → V) : ℝ :=
  ∫ μ, ‖b μ - A μ (precond (b μ, μ))‖ ∂ρ
theorem singleRhsPopulationRisk_def (A : P → V →L[ℝ] StrongDual ℝ V) (b : P → StrongDual ℝ V)
    (ρ : Measure P) (precond : StrongDual ℝ V × P → V) :
    singleRhsPopulationRisk A b ρ precond = ∫ μ, ‖b μ - A μ (precond (b μ, μ))‖ ∂ρ := by rfl
/-- Empirical parameter measure $(N_{\mathcal{P}})^{-1} \sum_j \delta_{\mu_j}$. -/
noncomputable def empiricalParamMeasure {N_P : ℕ} (μs : Fin N_P → P) : Measure P :=
  (N_P : ℝ≥0∞)⁻¹ • ∑ j : Fin N_P, Measure.dirac (μs j)
theorem empiricalParamMeasure_def {N_P : ℕ} (μs : Fin N_P → P) :
    empiricalParamMeasure μs = (N_P : ℝ≥0∞)⁻¹ • ∑ j : Fin N_P, Measure.dirac (μs j) := by rfl
/-- Identification of `empiricalParamMeasure` with `TauCeti.Probability.empiricalFiniteMeasure`. -/
theorem empiricalParamMeasure_eq_empiricalFiniteMeasure {N_P : ℕ} (μs : Fin N_P → P) :
    empiricalParamMeasure μs = (TauCeti.Probability.empiricalFiniteMeasure μs : Measure P) := by
  rw [empiricalParamMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    Fintype.card_fin, Finset.smul_sum]
variable [MeasurableSpace (StrongDual ℝ V)]
/-- General population unsupervised risk over `ρ` and right-hand-side measures `ρK μ`. -/
noncomputable def populationRisk (A : P → V →L[ℝ] StrongDual ℝ V) (ρ : Measure P)
    (ρK : P → Measure (StrongDual ℝ V)) (precond : StrongDual ℝ V × P → V) : ℝ :=
  ∫ μ, (∫ v, ‖v - A μ (precond (v, μ))‖ ∂(ρK μ)) ∂ρ
theorem populationRisk_def (A : P → V →L[ℝ] StrongDual ℝ V) (ρ : Measure P)
    (ρK : P → Measure (StrongDual ℝ V)) (precond : StrongDual ℝ V × P → V) :
    populationRisk A ρ ρK precond = ∫ μ, (∫ v, ‖v - A μ (precond (v, μ))‖ ∂(ρK μ)) ∂ρ := by rfl
/-- Dirac singleton reduction: `populationRisk` with `ρK μ = Measure.dirac (b μ)` equals
`singleRhsPopulationRisk`. -/
theorem populationRisk_dirac_eq_singleRhsPopulationRisk [MeasurableSingletonClass (StrongDual ℝ V)]
    (A : P → V →L[ℝ] StrongDual ℝ V) (b : P → StrongDual ℝ V) (ρ : Measure P)
    (precond : StrongDual ℝ V × P → V) :
    populationRisk A ρ (fun μ ↦ Measure.dirac (b μ)) precond =
      singleRhsPopulationRisk A b ρ precond := by
  rw [populationRisk_def, singleRhsPopulationRisk_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun μ ↦
    integral_dirac (fun v ↦ ‖v - A μ (precond (v, μ))‖) (b μ))
/-- Nonnegativity of `populationRisk`. -/
theorem populationRisk_nonneg (A : P → V →L[ℝ] StrongDual ℝ V) (ρ : Measure P)
    (ρK : P → Measure (StrongDual ℝ V)) (precond : StrongDual ℝ V × P → V) :
    0 ≤ populationRisk A ρ ρK precond :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
/-- `idealPreconditioner A` achieves zero `populationRisk` when `A` is pointwise invertible. -/
theorem populationRisk_idealPreconditioner_eq_zero {A : P → V →L[ℝ] StrongDual ℝ V}
    (hA_inv : ∀ μ : P, A μ ∈ generalLinearSet V (StrongDual ℝ V)) (ρ : Measure P)
    (ρK : P → Measure (StrongDual ℝ V)) :
    populationRisk A ρ ρK (idealPreconditioner A) = 0 := by
  rw [populationRisk_def]; simp [self_apply_inverse_of_mem_generalLinearSet (hA_inv _)]
/-- Bochner-integral-to-double-sum identity: when `ρK (μs j) = empiricalRhsMeasure (vs j)` for each
`j`, `populationRisk A (empiricalParamMeasure μs) ρK precond = empiricalRisk A μs vs precond`. -/
theorem populationRisk_empiricalParamMeasure_eq_empiricalRisk [MeasurableSingletonClass P]
    [MeasurableSingletonClass (StrongDual ℝ V)] {N_P : ℕ} {N_K : Fin N_P → ℕ}
    (A : P → V →L[ℝ] StrongDual ℝ V) (μs : Fin N_P → P)
    (vs : ∀ j : Fin N_P, Fin (N_K j) → StrongDual ℝ V) (ρK : P → Measure (StrongDual ℝ V))
    (hρK : ∀ j : Fin N_P, ρK (μs j) = empiricalRhsMeasure (vs j))
    (precond : StrongDual ℝ V × P → V) :
    populationRisk A (empiricalParamMeasure μs) ρK precond = empiricalRisk A μs vs precond := by
  rw [populationRisk_def, empiricalParamMeasure_def, integral_empiricalAvg_dirac, empiricalRisk_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hρK j, empiricalRhsMeasure_def, integral_empiricalAvg_dirac]
/-- For pairwise distinct parameter samples (`Function.Injective μs`), `populationRisk` under
`empiricalParamMeasure μs` and the indicator-sum empirical kernel equals `empiricalRisk`. -/
theorem populationRisk_empiricalKernel_eq_empiricalRisk [MeasurableSingletonClass P]
    [MeasurableSingletonClass (StrongDual ℝ V)] {N_P : ℕ} {N_K : Fin N_P → ℕ}
    (A : P → V →L[ℝ] StrongDual ℝ V) {μs : Fin N_P → P} (hμs : Function.Injective μs)
    (vs : ∀ j : Fin N_P, Fin (N_K j) → StrongDual ℝ V) (precond : StrongDual ℝ V × P → V) :
    populationRisk A (empiricalParamMeasure μs)
        (fun μ ↦ ∑ j : Fin N_P, ({μs j} : Set P).indicator (fun _ ↦ empiricalRhsMeasure (vs j)) μ)
        precond =
      empiricalRisk A μs vs precond := by
  refine populationRisk_empiricalParamMeasure_eq_empiricalRisk A μs vs _ (fun j₀ ↦ ?_) precond
  rw [Finset.sum_eq_single j₀]
  · exact indicator_of_mem (mem_singleton (μs j₀)) _
  · exact fun j _ hj ↦
      indicator_of_notMem (fun hmem ↦ hj (hμs (mem_singleton_iff.mp hmem)).symm) _
  · exact fun hj₀ ↦ absurd (Finset.mem_univ j₀) hj₀
end MeasureRisk
/-- Counterexample on compact convex `P = ↥(Set.Icc (0 : ℝ) 1)` and Hilbert space
`V = EuclideanSpace ℝ (Fin 2)` showing that when an i.i.d. sample `μs : Fin 2 → P` repeats a
parameter (`μs 0 = μs 1`), `populationRisk` under the indicator-sum empirical kernel strictly
exceeds `empiricalRisk`. -/
theorem exists_populationRisk_empiricalKernel_ne_empiricalRisk :
    let P := ↥(Set.Icc (0 : ℝ) 1)
    let V := EuclideanSpace ℝ (Fin 2)
    ∃ (mV' : MeasurableSpace (StrongDual ℝ V)), @BorelSpace (StrongDual ℝ V) _ mV' ∧
      ∃ (A : P → V →L[ℝ] StrongDual ℝ V) (μs : Fin 2 → P)
        (vs : Fin 2 → Fin 1 → StrongDual ℝ V) (precond : StrongDual ℝ V × P → V),
        (∀ μ : P, IsCoercive (A μ)) ∧ Continuous A ∧ Continuous precond ∧
        @populationRisk P V _ _ _ mV' A (empiricalParamMeasure μs)
            (fun μ ↦ ∑ j : Fin 2,
              ({μs j} : Set P).indicator (fun _ ↦ @empiricalRhsMeasure V _ _ mV' 1 (vs j)) μ)
            precond ≠
          empiricalRisk A μs vs precond := by
  intro P V; let mV' : MeasurableSpace (StrongDual ℝ V) := borel (StrongDual ℝ V)
  have hBorel : @BorelSpace (StrongDual ℝ V) _ mV' := ⟨rfl⟩
  let mkSing : ∀ (m : MeasurableSpace (StrongDual ℝ V)) [@BorelSpace (StrongDual ℝ V) _ m],
      @MeasurableSingletonClass (StrongDual ℝ V) m := fun _ _ ↦ inferInstance
  have hSing : @MeasurableSingletonClass (StrongDual ℝ V) mV' := @mkSing mV' hBorel
  let A : P → V →L[ℝ] StrongDual ℝ V :=
    fun _ ↦ (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap
  let μ₀ : P := ⟨0, by norm_num⟩; let μs : Fin 2 → P := fun _ ↦ μ₀
  let v₀ : StrongDual ℝ V := EuclideanSpace.proj 0
  let vs : Fin 2 → Fin 1 → StrongDual ℝ V := fun _ _ ↦ v₀
  let precond : StrongDual ℝ V × P → V := fun _ ↦ 0
  have hv₀ : 0 < ‖v₀‖ := norm_pos_iff.mpr fun h0 ↦ one_ne_zero
    (congrArg (fun f : StrongDual ℝ V ↦ f (WithLp.toLp 2 ![1, 0])) h0 : (1 : ℝ) = 0)
  have hcoer : ∀ μ : P, IsCoercive (A μ) := fun _ ↦ ⟨1, zero_lt_one, fun u ↦ by
    change 1 * ‖u‖ * ‖u‖ ≤ InnerProductSpace.toDual ℝ V u u
    rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]; linarith⟩
  refine ⟨mV', hBorel, A, μs, vs, precond, hcoer, continuous_const, continuous_const, ?_⟩
  have hrhs : ∀ j : Fin 2, @empiricalRhsMeasure V _ _ mV' 1 (vs j) = @Measure.dirac _ mV' v₀ :=
    fun j ↦ by rw [@empiricalRhsMeasure_def V _ _ mV' 1]; simp [vs]
  have hkern : (∑ j : Fin 2,
      ({μ₀} : Set P).indicator (fun _ ↦ @empiricalRhsMeasure V _ _ mV' 1 (vs j)) μ₀) =
      (2 : ℝ≥0∞) • @Measure.dirac _ mV' v₀ := by
    rw [Fin.sum_univ_two, indicator_of_mem (mem_singleton μ₀), hrhs 0, ← two_smul ℝ≥0∞]
  have hpop : @populationRisk P V _ _ _ mV' A (empiricalParamMeasure μs)
      (fun μ ↦ ∑ j : Fin 2,
        ({μs j} : Set P).indicator (fun _ ↦ @empiricalRhsMeasure V _ _ mV' 1 (vs j)) μ) precond =
      2 * ‖v₀‖ := by
    rw [@populationRisk_def P V _ _ _ mV', empiricalParamMeasure_def, integral_empiricalAvg_dirac,
      Fin.sum_univ_two]
    dsimp only [μs, precond]; simp only [map_zero, sub_zero]
    rw [hkern, @integral_smul_measure _ _ _ _ mV', @integral_dirac _ _ _ _ _ mV' hSing]
    norm_num; ring
  have hemp : empiricalRisk A μs vs precond = ‖v₀‖ := by
    rw [empiricalRisk_def, Fin.sum_univ_two]; simp [vs, precond]; ring
  rw [hpop, hemp]; linarith

end Papers.arxiv_2505_08491
