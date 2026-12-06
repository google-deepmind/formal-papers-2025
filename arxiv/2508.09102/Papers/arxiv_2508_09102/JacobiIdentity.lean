module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García Meixide, "Covariance as a
   commutator", arXiv:2508.09102, https://arxiv.org/abs/2508.09102. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09102.CommutatorAlgebra

import Papers.arxiv_2508_09102.Errata

/-!
# Nested Commutators, Jacobi Identity, and Non-Vacuity Witnesses

This module proves Section 3 (`lem:pieces`, `thm:jacobi`) of
`arxiv.tex` (`arXiv:2508.09102`) for the functional-operator triple
`(expOp, mulOp, totalCenterOp)` in both the bounded nonparametric model `probMeasureModel 𝒳`
and the general $L^4(P)$ dominated model `dominatedBoundedModel P`, together with the
almost-everywhere $L^2(P)$ identity `thm_jacobi_ae` and explicit non-vacuity witnesses
(`nonvacuity_jacobi_symmBernoulli` and `nonvacuity_var_fin3`).

## Main declarations

- `Papers.arxiv_2508_09102.nestedCommCenterExpMul`, `nestedCommExpMulCenter`,
  `nestedCommMulCenterExp`
- `Papers.arxiv_2508_09102.lem_pieces_probMeasureModel`, `lem_pieces_dominated`
- `Papers.arxiv_2508_09102.thm_jacobi_probMeasureModel`, `thm_jacobi_dominated`,
  `thm_jacobi_ae`
- `Papers.arxiv_2508_09102.nonvacuity_jacobi_symmBernoulli`, `nonvacuity_var_fin3`

## Source correspondence

Source: `arxiv.tex` (`arXiv:2508.09102`).

- `\label{lem:pieces}` (`L242–L251`): `lem_pieces_probMeasureModel`, `lem_pieces_dominated`.
- `\label{thm:jacobi}` (`L254–L260`): `thm_jacobi_probMeasureModel`, `thm_jacobi_dominated`,
  `thm_jacobi_ae`, `nonvacuity_jacobi_symmBernoulli`.
- Example "Variance" (`L133–L151`) nontriviality: `nonvacuity_var_fin3`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace ProbabilityTheory Topology

namespace Papers.arxiv_2508_09102

section JacobiProof

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma cov_centerOp_eq {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[centerOp P (hX.toLp X), centerOp P (hY.toLp Y); P] = cov[X, Y; P] := by
  rw [covariance, covariance]
  have h0X : ∫ y, (centerOp P (hX.toLp X)) y ∂P = 0 := by
    rw [← expFunctional_apply]; exact expFunctional_centerOp P _
  have h0Y : ∫ y, (centerOp P (hY.toLp Y)) y ∂P = 0 := by
    rw [← expFunctional_apply]; exact expFunctional_centerOp P _
  have h_intX : expFunctional P (hX.toLp X) = ∫ y, X y ∂P := by
    rw [expFunctional_apply]; exact integral_congr_ae hX.coeFn_toLp
  have h_intY : expFunctional P (hY.toLp Y) = ∫ y, Y y ∂P := by
    rw [expFunctional_apply]; exact integral_congr_ae hY.coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [centerOp_ae_eq P (hX.toLp X), centerOp_ae_eq P (hY.toLp Y),
    hX.coeFn_toLp, hY.coeFn_toLp] with x hcx hcy hx hy
  rw [h0X, h0Y, sub_zero, sub_zero, hcx, hcy, hx, hy, h_intX, h_intY]

/-- First nested commutator $[T, [P, \otimes]](X, Y) := T(\mathrm{Cov}(X, Y)) -
\mathrm{Cov}_P(TX, TY)$ in $L^2(P)$ (`lem:pieces`, `arxiv.tex:246`). -/
@[expose] noncomputable def nestedCommCenterExpMul (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (X Y : 𝒳 → ℝ) : Lp ℝ 2 P :=
  totalCenterOp M P (etaOp (fun Q ↦ commExpMul Q (constRV X) (constRV Y))) -
    eta P cov[totalCenterOp M P (constRV X), totalCenterOp M P (constRV Y); P]

/-- Definitional unfolding of `nestedCommCenterExpMul`. -/
lemma nestedCommCenterExpMul_def (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (X Y : 𝒳 → ℝ) :
    nestedCommCenterExpMul M P X Y =
      totalCenterOp M P (etaOp (fun Q ↦ commExpMul Q (constRV X) (constRV Y))) -
        eta P cov[totalCenterOp M P (constRV X), totalCenterOp M P (constRV Y); P] :=
  rfl

/-- Second nested commutator $[P, [\otimes, T]](X, Y) := P([\otimes, T](X, Y)) -
[\otimes, T](PX, PY)$ in $L^2(P)$ (`lem:pieces`, `arxiv.tex:248`). -/
@[expose] noncomputable def nestedCommExpMulCenter (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (X Y : 𝒳 → ℝ)
    (hTP : MemLp (fun x ↦
      (totalCenterOp M P (etaOp (expOp (constRV X)))) x *
      (totalCenterOp M P (etaOp (expOp (constRV Y)))) x) 2 P) : Lp ℝ 2 P :=
  eta P (∫ x, commMulCenterFun M P (constRV X) (constRV Y) x ∂P) -
    (mulLp2 P hTP -
      totalCenterOp M P (etaOp (fun Q ↦ expOp (constRV X) Q * expOp (constRV Y) Q)))

/-- Definitional unfolding of `nestedCommExpMulCenter`. -/
lemma nestedCommExpMulCenter_def (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (X Y : 𝒳 → ℝ)
    (hTP : MemLp (fun x ↦
      (totalCenterOp M P (etaOp (expOp (constRV X)))) x *
      (totalCenterOp M P (etaOp (expOp (constRV Y)))) x) 2 P) :
    nestedCommExpMulCenter M P X Y hTP =
      eta P (∫ x, commMulCenterFun M P (constRV X) (constRV Y) x ∂P) -
        (mulLp2 P hTP -
          totalCenterOp M P (etaOp (fun Q ↦ expOp (constRV X) Q * expOp (constRV Y) Q))) :=
  rfl

/-- Third nested commutator $[\otimes, [T, P]](X, Y) := (T(PX))(T(PY)) - T(P(XY))$ in $L^2(P)$
(`lem:pieces`, `arxiv.tex:249`). -/
@[expose] noncomputable def nestedCommMulCenterExp (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (X Y : 𝒳 → ℝ)
    (hTP : MemLp (fun x ↦
      (totalCenterOp M P (etaOp (expOp (constRV X)))) x *
      (totalCenterOp M P (etaOp (expOp (constRV Y)))) x) 2 P) : Lp ℝ 2 P :=
  mulLp2 P hTP - totalCenterOp M P (etaOp (expOp (mulOp (constRV X) (constRV Y))))

/-- Definitional unfolding of `nestedCommMulCenterExp`. -/
lemma nestedCommMulCenterExp_def (M : Set (Measure 𝒳)) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (X Y : 𝒳 → ℝ)
    (hTP : MemLp (fun x ↦
      (totalCenterOp M P (etaOp (expOp (constRV X)))) x *
      (totalCenterOp M P (etaOp (expOp (constRV Y)))) x) 2 P) :
    nestedCommMulCenterExp M P X Y hTP =
      mulLp2 P hTP - totalCenterOp M P (etaOp (expOp (mulOp (constRV X) (constRV Y)))) :=
  rfl

private lemma integral_commMulCenterFun_eq_cov {M : Set (Measure 𝒳)} {P : Measure 𝒳}
    [IsProbabilityMeasure P] {X Y : 𝒳 → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hTX : totalCenterOp M P (constRV X) = centerOp P (hX.toLp X))
    (hTY : totalCenterOp M P (constRV Y) = centerOp P (hY.toLp Y)) :
    ∫ x, commMulCenterFun M P (constRV X) (constRV Y) x ∂P = cov[X, Y; P] := by
  have h1 : Integrable (fun x ↦ (totalCenterOp M P (constRV X)) x *
      (totalCenterOp M P (constRV Y)) x) P := by
    have : ENNReal.HolderTriple 2 2 1 :=
      ⟨by rw [inv_one, ENNReal.inv_two_add_inv_two]⟩
    exact (Lp.memLp _).integrable_mul (Lp.memLp _)
  have h2 : Integrable (fun x ↦ (totalCenterOp M P (mulOp (constRV X) (constRV Y))) x) P :=
    (Lp.memLp _).integrable one_le_two
  have h0 : ∫ x, (totalCenterOp M P (mulOp (constRV X) (constRV Y))) x ∂P = 0 := by
    rw [← expFunctional_apply]
    exact expFunctional_totalCenterOp_eq_zero M P _
  have h_cov : ∫ x, (centerOp P (hX.toLp X)) x * (centerOp P (hY.toLp Y)) x ∂P = cov[X, Y; P] := by
    have h0X : ∫ y, (centerOp P (hX.toLp X)) y ∂P = 0 := by
      rw [← expFunctional_apply]; exact expFunctional_centerOp P _
    have h0Y : ∫ y, (centerOp P (hY.toLp Y)) y ∂P = 0 := by
      rw [← expFunctional_apply]; exact expFunctional_centerOp P _
    rw [← cov_centerOp_eq hX hY, covariance]
    refine integral_congr_ae ?_
    filter_upwards with x
    rw [h0X, h0Y, sub_zero, sub_zero]
  simp_rw [commMulCenterFun_def]
  calc ∫ x, ((totalCenterOp M P (constRV X)) x * (totalCenterOp M P (constRV Y)) x -
          (totalCenterOp M P (mulOp (constRV X) (constRV Y))) x) ∂P
      = (∫ x, (totalCenterOp M P (constRV X)) x * (totalCenterOp M P (constRV Y)) x ∂P) -
          ∫ x, (totalCenterOp M P (mulOp (constRV X) (constRV Y))) x ∂P :=
        integral_sub h1 h2
    _ = ∫ x, (centerOp P (hX.toLp X)) x * (centerOp P (hY.toLp Y)) x ∂P := by
        rw [h0, sub_zero, hTX, hTY]
    _ = cov[X, Y; P] := h_cov

/-- Lemma `lem:pieces` (`arxiv.tex:242-251`) on `probMeasureModel 𝒳` for bounded measurable
variables $X, Y$. -/
theorem lem_pieces_probMeasureModel {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hY_meas : Measurable Y) (hY_bdd : ∃ C : ℝ, ∀ x, |Y x| ≤ C)
    (hX_memLp : MemLp X 2 P := memLp_of_bounded_measurable hX_meas hX_bdd 2)
    (hY_memLp : MemLp Y 2 P := memLp_of_bounded_measurable hY_meas hY_bdd 2)
    (hTP : MemLp (fun x ↦
      (totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (constRV X)))) x *
      (totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (constRV Y)))) x) 2 P :=
      memLp_totalCenterOp_etaOp_expOp_mul_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd) :
    nestedCommCenterExpMul (probMeasureModel 𝒳) P X Y =
      totalCenterOp (probMeasureModel 𝒳) P (etaOp (fun Q ↦ cov[X, Y; Q])) -
        eta P cov[X, Y; P] ∧
    nestedCommExpMulCenter (probMeasureModel 𝒳) P X Y hTP =
      eta P cov[X, Y; P] - mulLp2 P hTP +
        totalCenterOp (probMeasureModel 𝒳) P
          (etaOp (fun Q ↦ expOp (constRV X) Q * expOp (constRV Y) Q)) ∧
    nestedCommMulCenterExp (probMeasureModel 𝒳) P X Y hTP =
      mulLp2 P hTP -
        totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (mulOp (constRV X) (constRV Y)))) := by
  have hTX := totalCenterOp_constRV_probMeasureModel hX_meas hX_bdd hX_memLp
  have hTY := totalCenterOp_constRV_probMeasureModel hY_meas hY_bdd hY_memLp
  have hcov_fn : totalCenterOp (probMeasureModel 𝒳) P
        (etaOp (fun Q ↦ commExpMul Q (constRV X) (constRV Y))) =
      totalCenterOp (probMeasureModel 𝒳) P (etaOp (fun Q ↦ cov[X, Y; Q])) := by
    refine totalCenterOp_etaOp_congr (fun Q hQ ↦ ?_) ?_
    · have : IsProbabilityMeasure Q := hQ
      exact prop_cov_functional (memLp_of_bounded_measurable hX_meas hX_bdd 2)
        (memLp_of_bounded_measurable hY_meas hY_bdd 2)
    · exact prop_cov_functional hX_memLp hY_memLp
  refine ⟨?_, ?_, rfl⟩
  · rw [nestedCommCenterExpMul_def, hcov_fn, hTX, hTY, cov_centerOp_eq hX_memLp hY_memLp]
  · rw [nestedCommExpMulCenter_def, integral_commMulCenterFun_eq_cov hX_memLp hY_memLp hTX hTY]
    abel

/-- Lemma `lem:pieces` (`arxiv.tex:242-251`) on `dominatedBoundedModel P` for any
$X, Y \in L^4(P)$. -/
theorem lem_pieces_dominated {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hTP : MemLp (fun x ↦
      (totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV X)))) x *
      (totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV Y)))) x) 2 P :=
      memLp_totalCenterOp_etaOp_expOp_mul_dominated hX4 hY4) :
    nestedCommCenterExpMul (dominatedBoundedModel P) P X Y =
      totalCenterOp (dominatedBoundedModel P) P (etaOp (fun Q ↦ cov[X, Y; Q])) -
        eta P cov[X, Y; P] ∧
    nestedCommExpMulCenter (dominatedBoundedModel P) P X Y hTP =
      eta P cov[X, Y; P] - mulLp2 P hTP +
        totalCenterOp (dominatedBoundedModel P) P
          (etaOp (fun Q ↦ expOp (constRV X) Q * expOp (constRV Y) Q)) ∧
    nestedCommMulCenterExp (dominatedBoundedModel P) P X Y hTP =
      mulLp2 P hTP -
        totalCenterOp (dominatedBoundedModel P) P
          (etaOp (expOp (mulOp (constRV X) (constRV Y)))) := by
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  have hY2 : MemLp Y 2 P := hY4.mono_exponent (by norm_num)
  have hTX := totalCenterOp_constRV_dominated hX2
  have hTY := totalCenterOp_constRV_dominated hY2
  have hcov_fn : totalCenterOp (dominatedBoundedModel P) P
        (etaOp (fun Q ↦ commExpMul Q (constRV X) (constRV Y))) =
      totalCenterOp (dominatedBoundedModel P) P (etaOp (fun Q ↦ cov[X, Y; Q])) := by
    refine totalCenterOp_etaOp_congr (fun Q hQ ↦ ?_) ?_
    · have : IsProbabilityMeasure Q := (mem_dominatedBoundedModel_iff.mp hQ).1
      exact prop_cov_functional (memLp_two_of_dominatedBoundedModel hX2 hQ)
        (memLp_two_of_dominatedBoundedModel hY2 hQ)
    · exact prop_cov_functional hX2 hY2
  refine ⟨?_, ?_, rfl⟩
  · rw [nestedCommCenterExpMul_def, hcov_fn, hTX, hTY, cov_centerOp_eq hX2 hY2]
  · rw [nestedCommExpMulCenter_def, integral_commMulCenterFun_eq_cov hX2 hY2 hTX hTY]
    abel

/-- Theorem `thm:jacobi` (`arxiv.tex:254-260`) on `probMeasureModel 𝒳`:
$[T, [P, \otimes]] + [P, [\otimes, T]] + [\otimes, [T, P]] = 0$ in $L^2(P)$. -/
theorem thm_jacobi_probMeasureModel {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX_meas : Measurable X) (hX_bdd : ∃ C : ℝ, ∀ x, |X x| ≤ C)
    (hY_meas : Measurable Y) (hY_bdd : ∃ C : ℝ, ∀ x, |Y x| ≤ C)
    (hX_memLp : MemLp X 2 P := memLp_of_bounded_measurable hX_meas hX_bdd 2)
    (hY_memLp : MemLp Y 2 P := memLp_of_bounded_measurable hY_meas hY_bdd 2)
    (hTP : MemLp (fun x ↦
      (totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (constRV X)))) x *
      (totalCenterOp (probMeasureModel 𝒳) P (etaOp (expOp (constRV Y)))) x) 2 P :=
      memLp_totalCenterOp_etaOp_expOp_mul_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd) :
    nestedCommCenterExpMul (probMeasureModel 𝒳) P X Y +
      nestedCommExpMulCenter (probMeasureModel 𝒳) P X Y hTP +
      nestedCommMulCenterExp (probMeasureModel 𝒳) P X Y hTP = 0 := by
  obtain ⟨hp1, hp2, hp3⟩ := lem_pieces_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd
    hX_memLp hY_memLp hTP
  have hsub := totalCenterOp_cov_eq_sub_probMeasureModel P hX_meas hX_bdd hY_meas hY_bdd
  rw [hp1, hp2, hp3, hsub]
  abel

/-- Theorem `thm:jacobi` (`arxiv.tex:254-260`) on `dominatedBoundedModel P` for any
$X, Y \in L^4(P)$:
$[T, [P, \otimes]] + [P, [\otimes, T]] + [\otimes, [T, P]] = 0$ in $L^2(P)$. -/
theorem thm_jacobi_dominated {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hTP : MemLp (fun x ↦
      (totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV X)))) x *
      (totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV Y)))) x) 2 P :=
      memLp_totalCenterOp_etaOp_expOp_mul_dominated hX4 hY4) :
    nestedCommCenterExpMul (dominatedBoundedModel P) P X Y +
      nestedCommExpMulCenter (dominatedBoundedModel P) P X Y hTP +
      nestedCommMulCenterExp (dominatedBoundedModel P) P X Y hTP = 0 := by
  obtain ⟨hp1, hp2, hp3⟩ := lem_pieces_dominated hX4 hY4 hTP
  have hsub := totalCenterOp_cov_eq_sub_dominated P hX4 hY4
  rw [hp1, hp2, hp3, hsub]
  abel

/-- Almost-everywhere pointwise Jacobi identity for all $X, Y \in L^2(P)$ (`thm:jacobi`,
`arxiv.tex:254-260`), avoiding $L^4(P)$ closure requirements. -/
theorem thm_jacobi_ae {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X Y : 𝒳 → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (fun x ↦
      (((X x - ∫ y, X y ∂P) * (Y x - ∫ y, Y y ∂P) - cov[X, Y; P]) - cov[X, Y; P]) +
      (cov[X, Y; P] - (X x - ∫ y, X y ∂P) * (Y x - ∫ y, Y y ∂P) +
        ((X x - ∫ y, X y ∂P) * (∫ y, Y y ∂P) + (∫ y, X y ∂P) * (Y x - ∫ y, Y y ∂P))) +
      ((X x - ∫ y, X y ∂P) * (Y x - ∫ y, Y y ∂P) -
        (X x * Y x - ∫ y, X y * Y y ∂P))) =ᵐ[P] 0 := by
  have hcov : cov[X, Y; P] = (∫ y, X y * Y y ∂P) - (∫ y, X y ∂P) * (∫ y, Y y ∂P) := by
    rw [covariance_eq_sub hX hY]; rfl
  filter_upwards with x
  dsimp only [Pi.zero_apply]
  rw [hcov]
  ring

end JacobiProof

section NonVacuityWitnesses

private lemma cov_boolVarXYFun : cov[boolVarXFun, boolVarYFun; symmBoolProb] = 1 := by
  have : IsProbabilityMeasure symmBoolProb := isProbabilityMeasure_symmBoolProb
  rw [covariance]
  calc ∫ b, (boolVarXFun b - ∫ y, boolVarXFun y ∂symmBoolProb) *
          (boolVarYFun b - ∫ y, boolVarYFun y ∂symmBoolProb) ∂symmBoolProb
      = ∫ b, ((boolVarX : Bool → ℝ) b - ∫ y, (boolVarX : Bool → ℝ) y ∂symmBoolProb) *
          ((boolVarY : Bool → ℝ) b - ∫ y, (boolVarY : Bool → ℝ) y ∂symmBoolProb)
            ∂symmBoolProb := by
          have h_ex :
              ∫ y, boolVarXFun y ∂symmBoolProb = ∫ y, (boolVarX : Bool → ℝ) y ∂symmBoolProb :=
            integral_congr_ae boolVarX_ae_eq.symm
          have h_ey :
              ∫ y, boolVarYFun y ∂symmBoolProb = ∫ y, (boolVarY : Bool → ℝ) y ∂symmBoolProb :=
            integral_congr_ae boolVarY_ae_eq.symm
          refine integral_congr_ae ?_
          filter_upwards [boolVarX_ae_eq, boolVarY_ae_eq] with b hx hy
          rw [hx, hy, h_ex, h_ey]
    _ = cov[boolVarX, boolVarY; symmBoolProb] := by rw [covariance]
    _ = 1 := cov_boolVarXY

/-- Non-vacuity witness for `thm_jacobi_probMeasureModel` and `thm_jacobi_dominated` on `Bool`
under `symmBoolProb`: all three nested brackets are simultaneously nonzero, have covariance $1$,
and sum to zero. -/
theorem nonvacuity_jacobi_symmBernoulli :
    ∃ (P : Measure Bool) (hP : IsProbabilityMeasure P),
      have : IsProbabilityMeasure P := hP
      ∃ (X Y : Bool → ℝ)
        (hTP_np : MemLp (fun x ↦
          (totalCenterOp (probMeasureModel Bool) P (etaOp (expOp (constRV X)))) x *
          (totalCenterOp (probMeasureModel Bool) P (etaOp (expOp (constRV Y)))) x) 2 P)
        (hTP_dom : MemLp (fun x ↦
          (totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV X)))) x *
          (totalCenterOp (dominatedBoundedModel P) P (etaOp (expOp (constRV Y)))) x) 2 P),
        cov[X, Y; P] = 1 ∧
        nestedCommCenterExpMul (probMeasureModel Bool) P X Y ≠ 0 ∧
        nestedCommExpMulCenter (probMeasureModel Bool) P X Y hTP_np ≠ 0 ∧
        nestedCommMulCenterExp (probMeasureModel Bool) P X Y hTP_np ≠ 0 ∧
        nestedCommCenterExpMul (probMeasureModel Bool) P X Y +
          nestedCommExpMulCenter (probMeasureModel Bool) P X Y hTP_np +
          nestedCommMulCenterExp (probMeasureModel Bool) P X Y hTP_np = 0 ∧
        nestedCommCenterExpMul (dominatedBoundedModel P) P X Y +
          nestedCommExpMulCenter (dominatedBoundedModel P) P X Y hTP_dom +
          nestedCommMulCenterExp (dominatedBoundedModel P) P X Y hTP_dom = 0 := by
  have : IsProbabilityMeasure symmBoolProb := isProbabilityMeasure_symmBoolProb
  have hX_meas : Measurable boolVarXFun := measurable_of_finite _
  have hY_meas : Measurable boolVarYFun := measurable_of_finite _
  have hX_bdd : ∃ C : ℝ, ∀ b, |boolVarXFun b| ≤ C :=
    ⟨2, fun b ↦ by cases b <;> simp [boolVarXFun_apply]⟩
  have hY_bdd : ∃ C : ℝ, ∀ b, |boolVarYFun b| ≤ C :=
    ⟨3, fun b ↦ by cases b <;> simp [boolVarYFun_apply]⟩
  have hX4 : MemLp boolVarXFun 4 symmBoolProb := memLp_boolVarX 4
  have hY4 : MemLp boolVarYFun 4 symmBoolProb := memLp_boolVarY 4
  have hX2 : MemLp boolVarXFun 2 symmBoolProb := memLp_boolVarX 2
  have hY2 : MemLp boolVarYFun 2 symmBoolProb := memLp_boolVarY 2
  have hTP_np := memLp_totalCenterOp_etaOp_expOp_mul_probMeasureModel
    (P := symmBoolProb) hX_meas hX_bdd hY_meas hY_bdd
  have hTP_dom := memLp_totalCenterOp_etaOp_expOp_mul_dominated (P := symmBoolProb) hX4 hY4
  obtain ⟨hp1, hp2, hp3⟩ := lem_pieces_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd
    hX2 hY2 hTP_np
  have hp1_ne : nestedCommCenterExpMul (probMeasureModel Bool) symmBoolProb
      boolVarXFun boolVarYFun ≠ 0 := by
    intro h0
    have hint := congrArg (expFunctional symmBoolProb) h0
    rw [hp1, map_sub, expFunctional_totalCenterOp_eq_zero, expFunctional_eta, cov_boolVarXYFun,
      map_zero] at hint
    norm_num at hint
  have h_eval_X : (hX2.toLp boolVarXFun : Bool → ℝ) =ᵐ[symmBoolProb] boolVarXFun := hX2.coeFn_toLp
  have h_eval_Y : (hY2.toLp boolVarYFun : Bool → ℝ) =ᵐ[symmBoolProb] boolVarYFun := hY2.coeFn_toLp
  have h_int_X : ∫ b, boolVarXFun b ∂symmBoolProb = 1 := by
    rw [integral_congr_ae boolVarX_ae_eq.symm, ← expFunctional_apply]
    exact expFunctional_boolVarX
  have h_int_Y : ∫ b, boolVarYFun b ∂symmBoolProb = 2 := by
    rw [integral_congr_ae boolVarY_ae_eq.symm, ← expFunctional_apply]
    exact expFunctional_boolVarY
  have h_t_mul : (totalCenterOp (probMeasureModel Bool) symmBoolProb
        (etaOp (fun Q ↦ expOp (constRV boolVarXFun) Q * expOp (constRV boolVarYFun) Q)) :
        Bool → ℝ) =ᵐ[symmBoolProb] fun b ↦ if b then 3 else -3 := by
    have h_fn_eq : (fun Q : Measure Bool ↦
          expOp (constRV boolVarXFun) Q * expOp (constRV boolVarYFun) Q) =
        fun Q ↦ (∫ x, boolVarXFun x ∂Q) * (∫ x, boolVarYFun x ∂Q) := by
      funext Q; rw [expOp_apply, expOp_apply]; rfl
    rw [totalCenterOp_etaOp, h_fn_eq,
      scalarCanonicalGradient_mul_mean_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd hX2 hY2]
    filter_upwards [Lp.coeFn_add
        ((∫ x, boolVarYFun x ∂symmBoolProb) • centerOp symmBoolProb (hX2.toLp boolVarXFun))
        ((∫ x, boolVarXFun x ∂symmBoolProb) • centerOp symmBoolProb (hY2.toLp boolVarYFun)),
      Lp.coeFn_smul (∫ x, boolVarYFun x ∂symmBoolProb)
        (centerOp symmBoolProb (hX2.toLp boolVarXFun)),
      Lp.coeFn_smul (∫ x, boolVarXFun x ∂symmBoolProb)
        (centerOp symmBoolProb (hY2.toLp boolVarYFun)),
      centerOp_ae_eq symmBoolProb (hX2.toLp boolVarXFun),
      centerOp_ae_eq symmBoolProb (hY2.toLp boolVarYFun),
      h_eval_X, h_eval_Y] with b ha hsx hsy hcx hcy hx hy
    have hix : expFunctional symmBoolProb (hX2.toLp boolVarXFun) = 1 := by
      rw [expFunctional_apply, integral_congr_ae h_eval_X, h_int_X]
    have hiy : expFunctional symmBoolProb (hY2.toLp boolVarYFun) = 2 := by
      rw [expFunctional_apply, integral_congr_ae h_eval_Y, h_int_Y]
    rw [ha, Pi.add_apply, hsx, hsy, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hcx, hcy, hx, hy, hix, hiy, h_int_X, h_int_Y]
    cases b <;> simp [boolVarXFun_apply, boolVarYFun_apply] <;> norm_num
  have hp2_ne : nestedCommExpMulCenter (probMeasureModel Bool) symmBoolProb
      boolVarXFun boolVarYFun hTP_np ≠ 0 := by
    intro h0
    have h_ae : ((nestedCommExpMulCenter (probMeasureModel Bool) symmBoolProb
        boolVarXFun boolVarYFun hTP_np : Lp ℝ 2 symmBoolProb) : Bool → ℝ) =ᵐ[symmBoolProb]
        fun _ ↦ 0 := by
      rw [h0]
      exact Lp.coeFn_zero ℝ 2 symmBoolProb
    have hTX := (prop_cent_exp_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd hX2 hY2).2.1
    have hTY := (prop_cent_exp_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd hX2 hY2).2.2
    rw [commCenterExp_def] at hTX hTY
    have h_diff : ∀ᵐ b ∂symmBoolProb, (0 : ℝ) =
        1 - (boolVarXFun b - 1) * (boolVarYFun b - 2) + (if b then (3 : ℝ) else -3) := by
      have h_rhs := Lp.coeFn_add
        (eta symmBoolProb cov[boolVarXFun, boolVarYFun; symmBoolProb] - mulLp2 symmBoolProb hTP_np)
        (totalCenterOp (probMeasureModel Bool) symmBoolProb
          (etaOp (fun Q ↦ expOp (constRV boolVarXFun) Q * expOp (constRV boolVarYFun) Q)))
      have h_sub := Lp.coeFn_sub
        (eta symmBoolProb cov[boolVarXFun, boolVarYFun; symmBoolProb]) (mulLp2 symmBoolProb hTP_np)
      filter_upwards [h_ae, h_rhs, h_sub,
        eta_ae_eq_const symmBoolProb cov[boolVarXFun, boolVarYFun; symmBoolProb],
        mulLp2_ae_eq symmBoolProb hTP_np, hTX, hTY, h_t_mul]
        with b h0b hrb hsb heta hm htx hty htm
      have h0' : (0 : ℝ) = (nestedCommExpMulCenter (probMeasureModel Bool) symmBoolProb
          boolVarXFun boolVarYFun hTP_np) b := h0b.symm
      rw [hp2, hrb, Pi.add_apply, hsb, Pi.sub_apply, heta, hm, htx, hty, htm, cov_boolVarXYFun,
        h_int_X, h_int_Y] at h0'
      exact h0'
    have h_true := (ae_symmBoolProb_iff.mp h_diff).1
    simp [boolVarXFun_apply, boolVarYFun_apply] at h_true
    norm_num at h_true
  have hp3_ne : nestedCommMulCenterExp (probMeasureModel Bool) symmBoolProb
      boolVarXFun boolVarYFun hTP_np ≠ 0 := by
    intro h0
    have hsum := thm_jacobi_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd hX2 hY2 hTP_np
    rw [h0, add_zero] at hsum
    have hp2_eq : nestedCommExpMulCenter (probMeasureModel Bool) symmBoolProb
        boolVarXFun boolVarYFun hTP_np =
        -(nestedCommCenterExpMul (probMeasureModel Bool) symmBoolProb
          boolVarXFun boolVarYFun) := eq_neg_of_add_eq_zero_right hsum
    have hint := congrArg (expFunctional symmBoolProb) hp2_eq
    have hp1_int : expFunctional symmBoolProb
        (nestedCommCenterExpMul (probMeasureModel Bool) symmBoolProb
          boolVarXFun boolVarYFun) = -1 := by
      rw [hp1, map_sub, expFunctional_totalCenterOp_eq_zero, expFunctional_eta, cov_boolVarXYFun]
      norm_num
    have hp2_int : expFunctional symmBoolProb
        (nestedCommExpMulCenter (probMeasureModel Bool) symmBoolProb
          boolVarXFun boolVarYFun hTP_np) = 0 := by
      rw [hp2, map_add, map_sub, expFunctional_eta, expFunctional_totalCenterOp_eq_zero, add_zero,
        expFunctional_apply, integral_congr_ae (mulLp2_ae_eq symmBoolProb hTP_np)]
      have hTX := (prop_cent_exp_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd hX2 hY2).2.1
      have hTY := (prop_cent_exp_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd hX2 hY2).2.2
      rw [commCenterExp_def] at hTX hTY
      have h_mul_eq : ∫ x, (totalCenterOp (probMeasureModel Bool) symmBoolProb
          (etaOp (expOp (constRV boolVarXFun)))) x *
          (totalCenterOp (probMeasureModel Bool) symmBoolProb
          (etaOp (expOp (constRV boolVarYFun)))) x ∂symmBoolProb =
          cov[boolVarXFun, boolVarYFun; symmBoolProb] := by
        rw [covariance]
        refine integral_congr_ae ?_
        filter_upwards [hTX, hTY] with b hbx hby
        rw [hbx, hby]
      rw [h_mul_eq, sub_self]
    rw [map_neg, hp1_int, hp2_int] at hint
    norm_num at hint
  exact ⟨symmBoolProb, isProbabilityMeasure_symmBoolProb, boolVarXFun, boolVarYFun,
    hTP_np, hTP_dom, cov_boolVarXYFun, hp1_ne, hp2_ne, hp3_ne,
    thm_jacobi_probMeasureModel hX_meas hX_bdd hY_meas hY_bdd hX2 hY2 hTP_np,
    thm_jacobi_dominated hX4 hY4 hTP_dom⟩

/-- Non-vacuity witness for Example "Variance" (`arxiv.tex:133-151`) on uniform `Fin 3`, where
$X(i) = i$ has strictly non-constant centered square $(X - \mu_X)^2$, so
$T(\mathrm{Var}(X)) \ne 0$. -/
theorem nonvacuity_var_fin3 :
    let P : Measure (Fin 3) := (3⁻¹ : ℝ≥0∞) • Measure.count
    ∃ (hP : IsProbabilityMeasure P),
      have : IsProbabilityMeasure P := hP
      let X : Fin 3 → ℝ := fun i ↦ (i : ℝ)
      MemLp X 4 P ∧
      scalarCanonicalGradient (dominatedBoundedModel P) (fun Q ↦ Var[X; Q]) P ≠ 0 := by
  intro P
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp [P, Measure.count_univ, ENNReal.inv_mul_cancel]
  refine ⟨hP, ?_, ?_⟩
  · exact MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 2
      (Eventually.of_forall fun i ↦ by fin_cases i <;> norm_num)
  · intro h0
    have hX4 : MemLp (fun i : Fin 3 ↦ (i : ℝ)) 4 P :=
      MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 2
        (Eventually.of_forall fun i ↦ by fin_cases i <;> norm_num)
    have h_ae := (scalarCanonicalGradient_var_dominated hX4).2
    rw [h0] at h_ae
    have h_zero : ((0 : Lp ℝ 2 P) : Fin 3 → ℝ) =ᵐ[P] 0 := Lp.coeFn_zero ℝ 2 P
    have h_pt : (fun _ : Fin 3 ↦ (0 : ℝ)) =ᵐ[P]
        fun i ↦ ((i : ℝ) - ∫ y, (y : ℝ) ∂P) ^ 2 - Var[fun y : Fin 3 ↦ (y : ℝ); P] :=
      h_zero.symm.trans h_ae
    have hP_pos : ∀ i : Fin 3, P {i} ≠ 0 := fun i ↦ by simp [P]
    have h_all : ∀ i : Fin 3,
        (0 : ℝ) = ((i : ℝ) - ∫ y, (y : ℝ) ∂P) ^ 2 - Var[fun y : Fin 3 ↦ (y : ℝ); P] := by
      intro i
      by_contra hne
      have hnull : P {i} = 0 := by
        refine measure_mono_null (fun j hj ↦ ?_) (ae_iff.mp h_pt)
        rw [Set.mem_singleton_iff.mp hj]
        exact hne
      exact hP_pos i hnull
    have h0' := h_all 0
    have h1' := h_all 1
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at h0' h1'
    have hdiff : ((0 : ℝ) - ∫ y, (y : ℝ) ∂P) ^ 2 = ((1 : ℝ) - ∫ y, (y : ℝ) ∂P) ^ 2 := by
      linarith
    have hmu : ∫ y : Fin 3, (y : ℝ) ∂P = 1 := by
      dsimp only [P]
      rw [integral_smul_measure, integral_count, Fin.sum_univ_three]
      simp [ENNReal.toReal_inv]
      ring
    rw [hmu] at hdiff
    norm_num at hdiff

end NonVacuityWitnesses

end Papers.arxiv_2508_09102
