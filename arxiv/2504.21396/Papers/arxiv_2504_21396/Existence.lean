module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Ehrhardt, Jochen Glück, Pavel
   Petrov, Stefan Tappe, "Square Root Operators and the Well-Posedness of Pseudodifferential
   Parabolic Models of Wave Phenomena", arXiv:2504.21396 (v1), https://arxiv.org/abs/2504.21396v1,
   DOI: https://doi.org/10.1016/j.aml.2025.109644. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21396.AccretiveRoot
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Existence of Square Roots, Contractive Generation, and PDPE Well-Posedness (`arxiv-2504.21396`)

Main operator-theoretic existence, semigroup generation, and Cauchy-problem well-posedness
results from Sections 2–3 of `arXiv:2504.21396v1`:

1. **Proposition 3.3**: if `A : H →ₗ.[ℂ] H` is closed and
   `A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ` for some `δ > 0`, then `A` has
   a square root `B = e^{i π / 4} • C` (`IsOperatorSquareRoot A B`) whose spectrum and numerical
   range lie in `firstQuadrant`, with `B.spectrum ⊆ _root_.closure (numericalRange B)` — and which
   is the unique square root of `A` with numerical range in `firstQuadrant`.
2. **Corollary 3.4**: for the constructed square root `B = A^{1/2}`
   (and any square root of `A` with numerical range in `firstQuadrant`), `(Complex.I • B)`
   generates a complex-linear contractive `C₀`-semigroup on `H`.
3. **Section 2 Cauchy problem well-posedness (Eq. (3))**: existence, uniqueness, explicit
   semigroup representation `u(x) = T_x u_0`, and uniform Lipschitz continuous dependence on
   initial data for both classical (`IsClassicalSolution`) and mild (`IsMildSolution`) solutions
   of `∂u/∂x = i A^{1/2} u` on `[0, ∞)`.

## Main declarations

- `Papers.arxiv_2504_21396.exists_squareRoot_of_upperStrip`: Proposition 3.3,
  including `HasSquareRoot A`.
- `Papers.arxiv_2504_21396.hasSquareRoot_of_upperStrip`: concise `HasSquareRoot A` corollary.
- `Papers.arxiv_2504_21396.exists_contractionSemigroup_I_smul_of_firstQuadrant`: Lumer–Phillips
  contractive `C₀`-semigroup generation for `Complex.I • B` when `B` is closed, `0 ∈ ρ(B)`, and
  `W(B) ⊆ firstQuadrant`.
- `Papers.arxiv_2504_21396.exists_contractionSemigroup_I_smul_squareRoot`: Corollary 3.4
  under the assumptions of Proposition 3.3.
- `Papers.arxiv_2504_21396.pdpe_classicalSolution_wellPosed`,
  `Papers.arxiv_2504_21396.pdpe_mildSolution_wellPosed`: Section 2 Cauchy problem existence,
  uniqueness, and uniform contractive continuous dependence on initial data.

## Source correspondence

- `arXiv_preprint-2.tex` (`arXiv:2504.21396v1`):
  - Section 2 (`arXiv_preprint-2.tex:166-180`): `pdpe_classicalSolution_wellPosed`,
    `pdpe_mildSolution_wellPosed`.
  - Section 3, Proposition 3.3 (`arXiv_preprint-2.tex:302-332`):
    `exists_squareRoot_of_upperStrip`, `hasSquareRoot_of_upperStrip`.
  - Section 3, Corollary 3.4 (`arXiv_preprint-2.tex:344-352`):
    `exists_contractionSemigroup_I_smul_of_firstQuadrant`,
    `exists_contractionSemigroup_I_smul_squareRoot`.

## Formalization Notes

None in Proposition 3.3 or Corollary 3.4 (note that because Proposition 3.1 fails without a
sectorial/numerical-range condition, Corollary 3.4 applies to the Kato square root `A^{1/2}`
constructed in Proposition 3.3, whose numerical range lies in `firstQuadrant`).
-/

public section

namespace Papers.arxiv_2504_21396

open Complex Filter Metric Set Topology TauCeti.Semigroups
open PaperLib.LinearPMap (numericalRange)
open scoped ComplexConjugate InnerProductSpace LinearPMap

/-! ### Existence of square roots under upper-half-plane numerical range -/

section SquareRootExistence

/-- Let `A : H →ₗ.[ℂ] H` be a linear operator on a complex Hilbert space `H` such that
`A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ` for some `δ > 0`. Then `A` is
closed and admits an operator square root `B : H →ₗ.[ℂ] H` (`IsOperatorSquareRoot A B`) such
that:
1. `B.spectrum ⊆ firstQuadrant` and `numericalRange B ⊆ firstQuadrant`,
2. `B.spectrum ⊆ _root_.closure (numericalRange B)`, and
3. `(0 : ℂ) ∈ B.resolventSet`. -/
theorem exists_squareRoot_of_upperStrip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    {δ : ℝ} (hδ : 0 < δ)
    (hA_strip : A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ) :
    ∃ B : H →ₗ.[ℂ] H,
      IsOperatorSquareRoot A B ∧
      B.spectrum ⊆ firstQuadrant ∧
      numericalRange B ⊆ firstQuadrant ∧
      B.spectrum ⊆ _root_.closure (numericalRange B) ∧
      (0 : ℂ) ∈ B.resolventSet := by
  have hspec_strip : A.spectrum ⊆ upperStrip δ := subset_union_left.trans hA_strip
  have hnum_strip : numericalRange A ⊆ upperStrip δ :=
    subset_closure.trans (subset_union_right.trans hA_strip)
  let T : H →ₗ.[ℂ] H := (-Complex.I) • A
  have hnegI_ne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hT_acc : T.IsAccretive := by
    rw [isAccretive_iff_numericalRange_subset_rightHalfPlane, numericalRange_smul]
    rintro _ ⟨w, hw, rfl⟩
    rw [neg_I_mul_mem_rightHalfPlane_iff]
    exact hδ.le.trans (mem_upperStrip_iff.mp (hnum_strip hw))
  have hA_zero_res : (0 : ℂ) ∈ A.resolventSet := by
    by_contra h0_not
    have h0_spec : (0 : ℂ) ∈ A.spectrum := (LinearPMap.mem_spectrum_iff A 0).mpr h0_not
    have h0_im : δ ≤ (0 : ℂ).im := mem_upperStrip_iff.mp (hspec_strip h0_spec)
    simp only [Complex.zero_im] at h0_im
    linarith
  have hT_zero_res : (0 : ℂ) ∈ T.resolventSet := by
    dsimp only [T]
    rw [mem_resolventSet_smul_iff hnegI_ne, mul_zero]
    exact hA_zero_res
  obtain ⟨C, hC_cl, hC_sq, hC_zero, hC_num, hC_spec_q, hC_spec_cl⟩ :=
    exists_accretive_quarterSector_sqrt hT_acc hT_zero_res
  let ω : ℂ := Complex.exp (Complex.I * (Real.pi / 4))
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hω_unit : IsUnit ω := hω_ne.isUnit
  let B : H →ₗ.[ℂ] H := ω • C
  have hB_cl : B.IsClosed := isClosed_smul hC_cl hω_ne
  have hB_sq : B.pow 2 = A := by
    dsimp only [B]
    rw [smul_pow_two ω hω_unit C, hC_sq]
    dsimp only [ω, T]
    rw [exp_I_pi_div_four_sq, smul_smul]
    have hI : Complex.I * (-Complex.I) = 1 := by simp
    rw [hI, one_smul]
  have hB_num_first : numericalRange B ⊆ firstQuadrant := by
    dsimp only [B]
    rw [numericalRange_smul]
    rintro _ ⟨z, hz, rfl⟩
    exact exp_I_pi_div_four_mul_mem_firstQuadrant_iff.mpr (hC_num hz)
  have hB_spec_first : B.spectrum ⊆ firstQuadrant := by
    dsimp only [B]
    rw [spectrum_smul C hω_ne]
    rintro _ ⟨z, hz, rfl⟩
    exact exp_I_pi_div_four_mul_mem_firstQuadrant_iff.mpr (hC_spec_q hz)
  have hB_spec_right : B.spectrum ⊆ rightHalfPlane := by
    intro z hz
    rw [mem_rightHalfPlane_iff]
    exact (mem_firstQuadrant_iff.mp (hB_spec_first hz)).1
  have hB_spec_cl : B.spectrum ⊆ _root_.closure (numericalRange B) := by
    dsimp only [B]
    rw [spectrum_smul C hω_ne, numericalRange_smul]
    rintro _ ⟨z, hz, rfl⟩
    have hcont : Continuous (fun w : ℂ ↦ ω * w) := continuous_const.mul continuous_id
    exact image_closure_subset_closure_image hcont ⟨z, hC_spec_cl hz, rfl⟩
  have hB_zero_res : (0 : ℂ) ∈ B.resolventSet := by
    dsimp only [B]
    rw [mem_resolventSet_smul_iff hω_ne, mul_zero]
    exact hC_zero
  exact ⟨B, (isOperatorSquareRoot_iff A B).mpr ⟨hB_cl, hB_sq, hB_spec_right⟩,
    hB_spec_first, hB_num_first, hB_spec_cl, hB_zero_res⟩

/-- Any operator `A : H →ₗ.[ℂ] H` on a complex Hilbert space satisfying
`A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ` for `δ > 0` admits an operator
square root (`HasSquareRoot A`). -/
theorem hasSquareRoot_of_upperStrip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    {δ : ℝ} (hδ : 0 < δ)
    (hA_strip : A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ) :
    HasSquareRoot A := by
  obtain ⟨B, hB, _⟩ := exists_squareRoot_of_upperStrip hδ hA_strip
  exact (hasSquareRoot_iff A).mpr ⟨B, hB⟩

end SquareRootExistence

/-! ### Contractive `C₀`-semigroup generation by `i A^{1/2}` -/

section SemigroupGeneration

/-- Any operator `B : H →ₗ.[ℂ] H` on a complex Hilbert space with `0 ∈ B.resolventSet` and
`numericalRange B ⊆ firstQuadrant` has `-(Complex.I • B)` `m`-accretive; hence `Complex.I • B`
generates a complex-linear contractive `C₀`-semigroup on `H`. -/
theorem exists_contractionSemigroup_I_smul_of_firstQuadrant {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →ₗ.[ℂ] H}
    (hB_num : numericalRange B ⊆ firstQuadrant)
    (hB_zero : (0 : ℂ) ∈ B.resolventSet) :
    ∃ S : ContractionSemigroup H,
      ∃ hS_cl : S.toStronglyContinuousSemigroup.IsComplexLinear,
        S.toStronglyContinuousSemigroup.generator = (Complex.I • B).restrictScalars ℝ ∧
        S.toStronglyContinuousSemigroup.complexGenerator hS_cl = Complex.I • B := by
  let T : H →ₗ.[ℂ] H := -(Complex.I • B)
  have hT_eq : T = (-Complex.I) • B :=
    LinearPMap.ext rfl fun x hx1 _ ↦ by
      change -(Complex.I • B ⟨x, hx1⟩) = (-Complex.I) • B ⟨x, hx1⟩
      rw [neg_smul]
  have hnegI_ne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hT_acc : T.IsAccretive := by
    rw [isAccretive_iff_numericalRange_subset_rightHalfPlane, hT_eq, numericalRange_smul]
    rintro _ ⟨z, hz, rfl⟩
    rw [neg_I_mul_mem_rightHalfPlane_iff]
    exact (mem_firstQuadrant_iff.mp (hB_num hz)).2
  have hT_zero : (0 : ℂ) ∈ T.resolventSet := by
    rw [hT_eq, mem_resolventSet_smul_iff hnegI_ne, mul_zero]
    exact hB_zero
  obtain ⟨hdense, hmdiss⟩ := isMDissipative_neg_restrictScalars_of_accretive hT_acc hT_zero
  have hnegT : -T = Complex.I • B := neg_neg _
  rw [hnegT] at hdense hmdiss
  obtain ⟨S, hS_gen⟩ := hmdiss.exists_contractionSemigroup_generator_eq hdense
  have hS_cl : S.toStronglyContinuousSemigroup.IsComplexLinear :=
    S.toStronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars hS_gen
  have hS_cgen : S.toStronglyContinuousSemigroup.complexGenerator hS_cl = Complex.I • B :=
    S.toStronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars hS_cl
      hS_gen
  exact ⟨S, hS_cl, hS_gen, hS_cgen⟩

/-- For any operator `A : H →ₗ.[ℂ] H` on a complex Hilbert space satisfying
`A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ` (`δ > 0`), there exists an
operator square root `B` of `A` (`IsOperatorSquareRoot A B`, `B.spectrum ⊆ firstQuadrant`,
`numericalRange B ⊆ firstQuadrant`) such that `Complex.I • B` generates a complex-linear
contractive `C₀`-semigroup `S` on `H`. -/
theorem exists_contractionSemigroup_I_smul_squareRoot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H}
    {δ : ℝ} (hδ : 0 < δ)
    (hA_strip : A.spectrum ∪ _root_.closure (numericalRange A) ⊆ upperStrip δ) :
    ∃ B : H →ₗ.[ℂ] H,
      IsOperatorSquareRoot A B ∧
      B.spectrum ⊆ firstQuadrant ∧
      numericalRange B ⊆ firstQuadrant ∧
      B.spectrum ⊆ _root_.closure (numericalRange B) ∧
      ∃ S : ContractionSemigroup H,
        ∃ hS_cl : S.toStronglyContinuousSemigroup.IsComplexLinear,
          S.toStronglyContinuousSemigroup.generator = (Complex.I • B).restrictScalars ℝ ∧
          S.toStronglyContinuousSemigroup.complexGenerator hS_cl = Complex.I • B := by
  obtain ⟨B, hB_root, hB_spec, hB_num, hB_cl_num, hB_zero⟩ :=
    exists_squareRoot_of_upperStrip hδ hA_strip
  obtain ⟨S, hS_cl, hS_gen, hS_cgen⟩ :=
    exists_contractionSemigroup_I_smul_of_firstQuadrant hB_num hB_zero
  exact ⟨B, hB_root, hB_spec, hB_num, hB_cl_num, S, hS_cl, hS_gen, hS_cgen⟩

end SemigroupGeneration

/-! ### Well-posedness of the abstract Cauchy problem `∂u/∂x = i B u` -/

section PDPEWellPosedness

/-- If `S` is a contractive `C₀`-semigroup on `H` generated by `(Complex.I • B).restrictScalars ℝ`,
then the abstract Cauchy problem `u'(x) = (i B) u(x)` on `[0, ∞)` is well-posed for classical
solutions:
1. *(Existence)* For every `u₀ ∈ B.domain`, `x ↦ S.realOperator x u₀` is a classical solution with
   initial state `u₀`.
2. *(Uniqueness)* Every classical solution `u` with initial state `u₀` satisfies
   `u(x) = S.realOperator x u₀` for all `x ≥ 0`.
3. *(Uniform contractive continuous dependence)* Any two classical solutions `u, v` satisfy
   `‖u x - v x‖ ≤ ‖u 0 - v 0‖` for all `x ≥ 0`. -/
theorem pdpe_classicalSolution_wellPosed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →ₗ.[ℂ] H}
    {S : ContractionSemigroup H}
    (hS_gen : S.toStronglyContinuousSemigroup.generator = (Complex.I • B).restrictScalars ℝ) :
    (∀ u₀ : H, u₀ ∈ B.domain →
      IsClassicalSolution ((Complex.I • B).restrictScalars ℝ) u₀
        (fun x : ℝ ↦ S.toStronglyContinuousSemigroup.realOperator x u₀)) ∧
    (∀ (u₀ : H) (u : ℝ → H),
      IsClassicalSolution ((Complex.I • B).restrictScalars ℝ) u₀ u →
      ∀ x : ℝ, 0 ≤ x → u x = S.toStronglyContinuousSemigroup.realOperator x u₀) ∧
    (∀ (u₀ v₀ : H) (u v : ℝ → H),
      IsClassicalSolution ((Complex.I • B).restrictScalars ℝ) u₀ u →
      IsClassicalSolution ((Complex.I • B).restrictScalars ℝ) v₀ v →
      ∀ x : ℝ, 0 ≤ x → ‖u x - v x‖ ≤ ‖u₀ - v₀‖) := by
  let S₀ := S.toStronglyContinuousSemigroup
  refine ⟨fun u₀ hu₀ ↦ ?_, fun u₀ u hu x hx ↦ ?_, fun u₀ v₀ u v hu hv x hx ↦ ?_⟩
  · have hu₀_IB : u₀ ∈ (Complex.I • B).domain := hu₀
    have hu₀_S : u₀ ∈ S₀.domain :=
      (S₀.mem_domain_iff_of_generator_eq_restrictScalars hS_gen).mpr hu₀_IB
    simpa only [← hS_gen] using S₀.isClassicalSolution_realOperator ⟨u₀, hu₀_S⟩
  · have hu' : IsClassicalSolution S₀.generator u₀ u := by rwa [hS_gen]
    exact hu'.eq_realOperator hx
  · have hu' : IsClassicalSolution S₀.generator u₀ u := by rwa [hS_gen]
    have hv' : IsClassicalSolution S₀.generator v₀ v := by rwa [hS_gen]
    rw [hu'.eq_realOperator hx, hv'.eq_realOperator hx, ← map_sub]
    calc ‖S₀.realOperator x (u₀ - v₀)‖
        ≤ ‖S₀.realOperator x‖ * ‖u₀ - v₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖u₀ - v₀‖ := mul_le_mul_of_nonneg_right (S.contracting_real x) (norm_nonneg _)
      _ = ‖u₀ - v₀‖ := one_mul _

/-- If `S` is a contractive `C₀`-semigroup on `H` generated by `(Complex.I • B).restrictScalars ℝ`,
then for every initial state `u₀ : H`, `x ↦ S.realOperator x u₀` is the unique mild solution of
`u'(x) = (i B) u(x)` on `[0, ∞)` and depends contractively (`‖u x - v x‖ ≤ ‖u₀ - v₀‖`) on `u₀`. -/
theorem pdpe_mildSolution_wellPosed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →ₗ.[ℂ] H}
    {S : ContractionSemigroup H}
    (hS_gen : S.toStronglyContinuousSemigroup.generator = (Complex.I • B).restrictScalars ℝ) :
    (∀ u₀ : H,
      IsMildSolution ((Complex.I • B).restrictScalars ℝ) u₀
        (fun x : ℝ ↦ S.toStronglyContinuousSemigroup.realOperator x u₀)) ∧
    (∀ (u₀ : H) (u : ℝ → H),
      IsMildSolution ((Complex.I • B).restrictScalars ℝ) u₀ u →
      ∀ x : ℝ, 0 ≤ x → u x = S.toStronglyContinuousSemigroup.realOperator x u₀) ∧
    (∀ (u₀ v₀ : H) (u v : ℝ → H),
      IsMildSolution ((Complex.I • B).restrictScalars ℝ) u₀ u →
      IsMildSolution ((Complex.I • B).restrictScalars ℝ) v₀ v →
      ∀ x : ℝ, 0 ≤ x → ‖u x - v x‖ ≤ ‖u₀ - v₀‖) := by
  let S₀ := S.toStronglyContinuousSemigroup
  refine ⟨fun u₀ ↦ ?_, fun u₀ u hu x hx ↦ ?_, fun u₀ v₀ u v hu hv x hx ↦ ?_⟩
  · simpa only [← hS_gen] using S₀.isMildSolution_realOperator u₀
  · have hu' : IsMildSolution S₀.generator u₀ u := by rwa [hS_gen]
    exact hu'.eq_realOperator hx
  · have hu' : IsMildSolution S₀.generator u₀ u := by rwa [hS_gen]
    have hv' : IsMildSolution S₀.generator v₀ v := by rwa [hS_gen]
    rw [hu'.eq_realOperator hx, hv'.eq_realOperator hx, ← map_sub]
    calc ‖S₀.realOperator x (u₀ - v₀)‖
        ≤ ‖S₀.realOperator x‖ * ‖u₀ - v₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖u₀ - v₀‖ := mul_le_mul_of_nonneg_right (S.contracting_real x) (norm_nonneg _)
      _ = ‖u₀ - v₀‖ := one_mul _

end PDPEWellPosedness

end Papers.arxiv_2504_21396
