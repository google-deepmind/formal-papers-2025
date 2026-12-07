module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cassia, Kiril Hristov, "Constant maps
   in equivariant topological strings and geometric modeling of fluxes", arXiv:2502.20444 (v4),
   https://arxiv.org/abs/2502.20444v4, DOI: https://doi.org/10.1088/1751-8121/ae22ac. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20444.MesonicFiber

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mesonic Charge Constraint on Spindle Fibers and Conifold Reduction

Formalizes the fiber mesonic charge constraint of Section 5.2 of Luca Cassia and Kiril Hristov,
*Constant maps in equivariant topological strings and geometric modeling of fluxes*
(`arXiv:2502.20444v4`): the second-derivative operator
$\sum_k n_k \partial_{\epsilon_k} \partial_{\lambda^i} \log \mathbb{V}_X$ at a fiber-mesonic twist,
its fan-cokernel contraction identity recovering the reduced fluxes $p_\alpha = \sum_i v_\alpha^i
n_i$, the explicit rational reduction on the resolved conifold
($\epsilon_1 n_2 + \epsilon_2 n_1 = \epsilon_3 n_4 + \epsilon_4 n_3$ along $\epsilon_1 \epsilon_2 =
\epsilon_3 \epsilon_4$), and a counterexample separating the fiber generating function
$\log \mathbb{V}_X$ from the total-space generating function $\log \mathbb{V}_Y$.

## Main declarations

- `Papers.arxiv_2502_20444.fiberMesonicChargeRHS`,
  `Papers.arxiv_2502_20444.IsFiberMesonicChargeConstraint`,
  `Papers.arxiv_2502_20444.literalTotalMesonicChargeRHS`
- `Papers.arxiv_2502_20444.sum_fan_mul_fiberMesonicChargeRHS`,
  `Papers.arxiv_2502_20444.isFiberMesonicChargeConstraint_resolvedConifold_iff`,
  `Papers.arxiv_2502_20444.literalTotalMesonicChargeRHS_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2502.20444v4`, Section 5.2):
  `\label{eq:mesonicchargeconstraint}` (`main.tex` lines 1907–1922) and `main.tex` lines 1927–1935
  (resolved-conifold flux constraint).

## Formalization Notes

- In `arXiv:2502.20444v4`, Section 5.2 (`\label{eq:mesonicchargeconstraint}`, `main.tex` lines
  1907–1921), $\log \mathbb{V}_Y$ is printed in place of $\log \mathbb{V}_X$. Because the two
  spindle poles shift fiber equivariant parameters unequally ($\nu_\alpha^+ \ne \nu_\alpha^-$),
  using $\log \mathbb{V}_X$ (`IsFiberMesonicChargeConstraint`) validates the fan-cokernel
  contraction and the resolved-conifold relation $\epsilon_1 n_2 + \epsilon_2 n_1 = \epsilon_3 n_4
  + \epsilon_4 n_3$, while `literalTotalMesonicChargeRHS_counterexample` exhibits a regular
  Calabi–Yau conifold fibration over $\mathbb{WP}^1_{1,5}$ where the literal $\log \mathbb{V}_Y$
  expression evaluates to $-1964197 / 118015350 \ne 0 = n_4$.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2502_20444

open AlgebraicTopology Finset Matrix

/-! ### 1. Fiber Mesonic Charge Constraint and Fan-Cokernel Contraction -/

/-- Right-hand side of the intended fiber mesonic charge constraint using $\log \mathbb{V}_X$
(`\label{eq:mesonicchargeconstraint}` corrected). -/
def fiberMesonicChargeRHS {r n : ℕ} (QX : Matrix (Fin r) (Fin n) ℝ) (ηX : Fin r → ℝ)
    (lamMes ε nFlux : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k : Fin n, nFlux k * partialDeriv k
    (fun e ↦ partialDeriv i (fun l ↦ Real.log (equivariantIntersectionGenFun QX ηX l e)) lamMes) ε

/-- Coordinate unfolding of `fiberMesonicChargeRHS`. -/
theorem fiberMesonicChargeRHS_def {r n : ℕ} (QX : Matrix (Fin r) (Fin n) ℝ) (ηX : Fin r → ℝ)
    (lamMes ε nFlux : Fin n → ℝ) (i : Fin n) :
    fiberMesonicChargeRHS QX ηX lamMes ε nFlux i =
      ∑ k : Fin n, nFlux k * partialDeriv k (fun e ↦
        partialDeriv i (fun l ↦ Real.log (equivariantIntersectionGenFun QX ηX l e)) lamMes) ε :=
  rfl

/-- Intended fiber mesonic charge constraint
$n_i = \sum_k n_k \partial_{\epsilon_k} \partial_{\lambda^i} \log \mathbb{V}_X$
at $\lambda = \lambda_{\mathrm{mes.}}$ (`\label{eq:mesonicchargeconstraint}` corrected). -/
def IsFiberMesonicChargeConstraint {r n : ℕ} (QX : Matrix (Fin r) (Fin n) ℝ) (ηX : Fin r → ℝ)
    (lamMes ε nFlux : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, nFlux i = fiberMesonicChargeRHS QX ηX lamMes ε nFlux i

/-- Unfolding of `IsFiberMesonicChargeConstraint`. -/
theorem isFiberMesonicChargeConstraint_def {r n : ℕ} (QX : Matrix (Fin r) (Fin n) ℝ)
    (ηX : Fin r → ℝ) (lamMes ε nFlux : Fin n → ℝ) :
    IsFiberMesonicChargeConstraint QX ηX lamMes ε nFlux =
      ∀ i : Fin n, nFlux i = fiberMesonicChargeRHS QX ηX lamMes ε nFlux i := rfl

/-- Pointwise equivalence for `IsFiberMesonicChargeConstraint`. -/
@[simp, grind =]
theorem isFiberMesonicChargeConstraint_iff {r n : ℕ} (QX : Matrix (Fin r) (Fin n) ℝ)
    (ηX : Fin r → ℝ) (lamMes ε nFlux : Fin n → ℝ) :
    IsFiberMesonicChargeConstraint QX ηX lamMes ε nFlux ↔
      ∀ i : Fin n, nFlux i = fiberMesonicChargeRHS QX ηX lamMes ε nFlux i := Iff.rfl

/-- Literal right-hand side of `\label{eq:mesonicchargeconstraint}` (`main.tex` lines 1908–1909)
with $\log \mathbb{V}_Y$ in place of $\log \mathbb{V}_X$. -/
def literalTotalMesonicChargeRHS {r n : ℕ} (a b : ℝ) (nFlux : Fin n → ℝ)
    (QX : Matrix (Fin r) (Fin n) ℝ) (η0 : ℝ) (ηX : Fin r → ℝ) (lamPlus lamMinus : ℝ)
    (lamMes : Fin n → ℝ) (εPlus εMinus : ℝ) (ε : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k : Fin n, nFlux k * partialDeriv k (fun e ↦ partialDeriv (Fin.natAdd 2 i) (fun l ↦
    Real.log (equivariantIntersectionGenFun (spindleFibrationCharge a b nFlux QX) (Fin.cons η0 ηX)
      l (Fin.addCases ![εPlus, εMinus] e))) (Fin.addCases ![lamPlus, lamMinus] lamMes)) ε

/-- Coordinate unfolding of `literalTotalMesonicChargeRHS`. -/
theorem literalTotalMesonicChargeRHS_def {r n : ℕ} (a b : ℝ) (nFlux : Fin n → ℝ)
    (QX : Matrix (Fin r) (Fin n) ℝ) (η0 : ℝ) (ηX : Fin r → ℝ) (lamPlus lamMinus : ℝ)
    (lamMes : Fin n → ℝ) (εPlus εMinus : ℝ) (ε : Fin n → ℝ) (i : Fin n) :
    literalTotalMesonicChargeRHS a b nFlux QX η0 ηX lamPlus lamMinus lamMes εPlus εMinus ε i =
      ∑ k : Fin n, nFlux k * partialDeriv k (fun e ↦ partialDeriv (Fin.natAdd 2 i) (fun l ↦
        Real.log (equivariantIntersectionGenFun (spindleFibrationCharge a b nFlux QX)
          (Fin.cons η0 ηX) l (Fin.addCases ![εPlus, εMinus] e)))
          (Fin.addCases ![lamPlus, lamMinus] lamMes)) ε := rfl

private lemma diffAt_jkRes_root {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    {ε : Fin n → ℝ} (hreg : IsRegularEquivParam Q η ε) (i : Fin n) :
    DifferentiableAt ℝ (fun e ↦ jkResidue Q η (fun φ ↦ equivChernRoot Q e φ i) e) ε := by
  rw [show (fun e ↦ jkResidue Q η (fun φ ↦ equivChernRoot Q e φ i) e) = fun e ↦
    ∑ I ∈ jkPoles Q η, if hI : I.card = r then equivChernRoot Q e (polePoint Q I hI e) i *
      (|(poleSubmatrix Q I hI).det| * ∏ j ∈ univ \ I, equivChernRoot Q e (polePoint Q I hI e) j)⁻¹
    else 0 from funext fun e ↦ by simp [jkResidue_def, poleResidueTerm_def, div_eq_mul_inv]]
  refine DifferentiableAt.fun_sum fun I hI' ↦ ?_; split_ifs with hI
  · have hr (j : Fin n) :
        DifferentiableAt ℝ (fun x ↦ equivChernRoot Q x (polePoint Q I hI x) j) ε := by
      rw [show (fun x ↦ equivChernRoot Q x (polePoint Q I hI x) j) = fun x ↦ x j + ∑ a : Fin r,
          -(∑ b : Fin r, (poleSubmatrix Q I hI)ᵀ⁻¹ a b * x (I.orderIsoOfFin hI b).1) * Q a j from
        funext fun x ↦ by simp [equivChernRoot_def, polePoint_def, Matrix.mulVec, dotProduct]]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).differentiableAt.add
        (DifferentiableAt.fun_sum fun a _ ↦ ((DifferentiableAt.fun_sum fun b _ ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
            _).differentiableAt).const_mul _).neg).mul (differentiableAt_const _))
    exact (hr i).fun_mul ((((HasFDerivAt.finsetProd fun j _ ↦ (hr j).hasFDerivAt).const_mul
      _).differentiableAt).fun_inv (mul_ne_zero (abs_ne_zero.mpr (mem_jkPoles_iff.mp hI').2.1)
        (prod_ne_zero_iff.mpr fun j hj ↦ hreg I hI' hI j hj)))
  · exact differentiableAt_const _

private lemma differentiableAt_partialDeriv_log_genFun {r m k : ℕ}
    (Q : Matrix (Fin r) (Fin m) ℝ) (η : Fin r → ℝ) {lamMes : Fin m → ℝ}
    (hlam : IsMesonicTwist Q lamMes) {g : (Fin k → ℝ) → (Fin m → ℝ)} {ε : Fin k → ℝ}
    (hg : DifferentiableAt ℝ g ε) (hreg : IsRegularEquivParam Q η (g ε))
    (hne : mesonicEquivVolume Q η (g ε) ≠ 0) (j : Fin m) :
    DifferentiableAt ℝ (fun e ↦ partialDeriv j
      (fun l ↦ Real.log (equivariantIntersectionGenFun Q η l (g e))) lamMes) ε := by
  have hroot : DifferentiableAt ℝ
      ((fun x ↦ jkResidue Q η (fun φ ↦ equivChernRoot Q x φ j) x) ∘ g) ε :=
    (diffAt_jkRes_root Q η hreg j).comp ε hg
  have hmes0 : DifferentiableAt ℝ (mesonicEquivVolume Q η) (g ε) :=
    (differentiableAt_equivariantIntersectionGenFun Q η 0 hreg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by
        rw [genFun_of_isMesonicTwist η (fun _ ↦ by simp)]; simp)
  have hmes : DifferentiableAt ℝ ((mesonicEquivVolume Q η) ∘ g) ε := hmes0.comp ε hg
  exact (hroot.fun_mul (hmes.fun_inv hne)).congr_of_eventuallyEq
    ((hmes.continuousAt.eventually_ne hne).mono fun e he ↦ by
      have hgen : equivariantIntersectionGenFun Q η lamMes (g e) ≠ 0 := by
        rw [genFun_of_isMesonicTwist η hlam]
        exact mul_ne_zero (Real.exp_pos _).ne' he
      dsimp only [Function.comp_apply]
      rw [partialDeriv_log_genFun_of_isMesonicTwist η hlam hgen, div_eq_mul_inv])

/-- Fan-cokernel contraction of the fiber mesonic charge constraint (`main.tex` lines 1917–1922). -/
theorem sum_fan_mul_fiberMesonicChargeRHS {r n d : ℕ} {QX : Matrix (Fin r) (Fin n) ℝ}
    {v : Matrix (Fin n) (Fin d) ℝ} (hv : IsFanCokernel QX v) (ηX : Fin r → ℝ)
    {lamMes : Fin n → ℝ} (hlam : IsMesonicTwist QX lamMes) {ε : Fin n → ℝ}
    (hreg : IsRegularEquivParam QX ηX ε) (hne : equivariantIntersectionGenFun QX ηX lamMes ε ≠ 0)
    (nFlux : Fin n → ℝ) (α : Fin d) :
    ∑ i : Fin n, v i α * fiberMesonicChargeRHS QX ηX lamMes ε nFlux i =
      reducedFibrationCharge v nFlux α := by
  have hnhds := (differentiableAt_equivariantIntersectionGenFun QX ηX lamMes
    hreg).continuousAt.eventually_ne hne
  have hmes_ne : mesonicEquivVolume QX ηX ε ≠ 0 := fun hz ↦
    hne (by rw [genFun_of_isMesonicTwist ηX hlam ε, hz, mul_zero])
  have hdf (i : Fin n) : DifferentiableAt ℝ (fun e ↦ partialDeriv i (fun l ↦
      Real.log (equivariantIntersectionGenFun QX ηX l e)) lamMes) ε :=
    differentiableAt_partialDeriv_log_genFun QX ηX hlam differentiableAt_id hreg hmes_ne i
  have hsev : (fun e ↦ ∑ i, v i α * partialDeriv i (fun l ↦ Real.log (equivariantIntersectionGenFun
      QX ηX l e)) lamMes) =ᶠ[nhds ε] fun e ↦ effectiveEquivParam v e α :=
    hnhds.mono fun e he ↦ sum_mul_partialDeriv_log_genFun hv ηX hlam he α
  have hde (k : Fin n) : ∑ i, v i α * partialDeriv k (fun e ↦ partialDeriv i (fun l ↦
      Real.log (equivariantIntersectionGenFun QX ηX l e)) lamMes) ε = v k α := by
    have hL : HasFDerivAt (fun e ↦ ∑ i : Fin n, v i α * partialDeriv i (fun l ↦
        Real.log (equivariantIntersectionGenFun QX ηX l e)) lamMes)
        (∑ i : Fin n, v i α • fderiv ℝ (fun e ↦ partialDeriv i (fun l ↦
          Real.log (equivariantIntersectionGenFun QX ηX l e)) lamMes) ε) ε :=
      HasFDerivAt.fun_sum fun i _ ↦ (hdf i).hasFDerivAt.const_mul (v i α)
    have hR : HasFDerivAt (fun e ↦ effectiveEquivParam v e α)
        (∑ i : Fin n, v i α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) ε :=
      HasFDerivAt.fun_sum fun i _ ↦
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt).const_mul _
    have hpt := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single k 1))
      ((hL.congr_of_eventuallyEq hsev.symm).unique hR)
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ↓reduceIte] at hpt; simpa [partialDeriv_def] using hpt
  simp only [fiberMesonicChargeRHS_def, Finset.mul_sum, reducedFibrationCharge_apply]
  rw [Finset.sum_comm]; refine sum_congr rfl fun k _ ↦ ?_
  rw [show (∑ i, v i α * (nFlux k * partialDeriv k (fun e ↦ partialDeriv i (fun l ↦
      Real.log (equivariantIntersectionGenFun QX ηX l e)) lamMes) ε)) =
    nFlux k * ∑ i, v i α * partialDeriv k (fun e ↦ partialDeriv i (fun l ↦
      Real.log (equivariantIntersectionGenFun QX ηX l e)) lamMes) ε from by
      rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, hde k, mul_comm]

/-! ### 2. Resolved-Conifold Reduction and Total-Space Counterexample -/

private lemma jkPoles_conif {η : Fin 1 → ℝ} (hη : 0 < η 0) :
    jkPoles (Matrix.of ![![1, 1, -1, -1]]) η = {{(0 : Fin 4)}, {(1 : Fin 4)}} := by
  ext I; rw [mem_jkPoles_rank_one_pos _ hη, mem_insert, mem_singleton]; constructor
  · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp at hj ⊢ <;> linarith
  · rintro (rfl | rfl) <;> [exact ⟨0, by norm_num, rfl⟩; exact ⟨1, by norm_num, rfl⟩]

private lemma jkRes_conif {η : Fin 1 → ℝ} (hη : 0 < η 0) (f : (Fin 1 → ℝ) → ℝ) (e : Fin 4 → ℝ) :
    jkResidue (Matrix.of ![![1, 1, -1, -1]]) η f e =
      f (fun _ ↦ -e 0) / ((e 1 - e 0) * (e 2 + e 0) * (e 3 + e 0)) +
      f (fun _ ↦ -e 1) / ((e 0 - e 1) * (e 2 + e 1) * (e 3 + e 1)) := by
  let Q : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![1, 1, -1, -1]]
  rw [jkResidue_def, jkPoles_conif hη,
    sum_pair (by decide : ({(0 : Fin 4)} : Finset (Fin 4)) ≠ {1}),
    poleResidueTerm_rank_one Q 0 (by norm_num [Q]),
    poleResidueTerm_rank_one Q 1 (by norm_num [Q]),
    show (univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide,
    show (univ : Finset (Fin 4)).erase 1 = {0, 2, 3} by decide]
  simp only [Q, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_one, one_mul,
    div_one, prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    prod_pair (by decide : (2 : Fin 4) ≠ 3)]
  have h2 : (![(1 : ℝ), 1, -1, -1] : Fin 4 → ℝ) 2 = -1 := rfl
  have h3 : (![(1 : ℝ), 1, -1, -1] : Fin 4 → ℝ) 3 = -1 := rfl
  simp only [h2, h3]; ring_nf

private lemma conif_formulas {η : Fin 1 → ℝ} (hη : 0 < η 0) {e : Fin 4 → ℝ} (h01 : e 0 ≠ e 1)
    (h02 : e 0 + e 2 ≠ 0) (h03 : e 0 + e 3 ≠ 0) (h12 : e 1 + e 2 ≠ 0) (h13 : e 1 + e 3 ≠ 0) :
    let Q : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![1, 1, -1, -1]]
    mesonicEquivVolume Q η e = (e 0 + e 1 + e 2 + e 3) /
        ((e 0 + e 2) * (e 0 + e 3) * (e 1 + e 2) * (e 1 + e 3)) ∧
      jkResidue Q η (fun φ ↦ equivChernRoot Q e φ 0) e = 1 / ((e 1 + e 2) * (e 1 + e 3)) ∧
      jkResidue Q η (fun φ ↦ equivChernRoot Q e φ 1) e = 1 / ((e 0 + e 2) * (e 0 + e 3)) ∧
      jkResidue Q η (fun φ ↦ equivChernRoot Q e φ 2) e = 1 / ((e 0 + e 3) * (e 1 + e 3)) ∧
      jkResidue Q η (fun φ ↦ equivChernRoot Q e φ 3) e = 1 / ((e 0 + e 2) * (e 1 + e 2)) := by
  have hne01 := sub_ne_zero.mpr h01; have hne10 := sub_ne_zero.mpr h01.symm
  have h20 : e 2 + e 0 ≠ 0 := by rwa [add_comm]
  have h30 : e 3 + e 0 ≠ 0 := by rwa [add_comm]
  have h21 : e 2 + e 1 ≠ 0 := by rwa [add_comm]
  have h31 : e 3 + e 1 ≠ 0 := by rwa [add_comm]
  have h2 : (![(1 : ℝ), 1, -1, -1] : Fin 4 → ℝ) 2 = -1 := rfl
  have h3 : (![(1 : ℝ), 1, -1, -1] : Fin 4 → ℝ) 3 = -1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mesonicEquivVolume_def, equivariantVolume_def, jkRes_conif hη]
    simp only [Fin.sum_univ_one, Pi.zero_apply, mul_zero, Real.exp_zero]
    field_simp [hne01, hne10, h02, h03, h12, h13, h20, h30, h21, h31]; ring
  · rw [jkRes_conif hη]; simp [equivChernRoot_def]; field_simp [hne01, h12, h13, h21, h31]; ring
  · rw [jkRes_conif hη]; simp [equivChernRoot_def]; field_simp [hne10, h02, h03, h20, h30]; ring
  · rw [jkRes_conif hη]
    simp only [equivChernRoot_def, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, h2]
    field_simp [hne01, hne10, h02, h03, h12, h13, h20, h30, h21, h31]; ring
  · rw [jkRes_conif hη]
    simp only [equivChernRoot_def, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, h3]
    field_simp [hne01, hne10, h02, h03, h12, h13, h20, h30, h21, h31]; ring

private lemma dir_deriv_eq_sum {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε v : Fin n → ℝ} {d : ℝ}
    (hdiff : DifferentiableAt ℝ f ε) (hd : HasDerivAt (fun s : ℝ ↦ f (ε + s • v)) d 0) :
    ∑ k : Fin n, v k * partialDeriv k f ε = d := by
  have hγ : HasDerivAt (fun s : ℝ ↦ ε + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ε
  have hf' : HasFDerivAt f (fderiv ℝ f ε) (ε + (0 : ℝ) • v) := by simpa using hdiff.hasFDerivAt
  have huniq := HasDerivAt.unique (hf'.comp_hasDerivAt 0 hγ) hd
  rw [show v = ∑ k : Fin n, v k • Pi.single k (1 : ℝ) from
      funext fun j ↦ by simp [Pi.single_apply], map_sum] at huniq
  simpa [partialDeriv_def] using huniq

/-- Resolved-conifold reduction of the fiber mesonic charge constraint (`main.tex` lines
1927–1935): at $\epsilon_1 \epsilon_2 = \epsilon_3 \epsilon_4$, `IsFiberMesonicChargeConstraint`
is equivalent to $\epsilon_1 n_2 + \epsilon_2 n_1 = \epsilon_3 n_4 + \epsilon_4 n_3$. -/
theorem isFiberMesonicChargeConstraint_resolvedConifold_iff {η : Fin 1 → ℝ} (hη : 0 < η 0)
    {lamMes : Fin 4 → ℝ} (hlam : IsMesonicTwist (Matrix.of ![![1, 1, -1, -1]]) lamMes)
    {ε : Fin 4 → ℝ} (h01 : ε 0 ≠ ε 1) (h02 : ε 0 + ε 2 ≠ 0) (h03 : ε 0 + ε 3 ≠ 0)
    (h12 : ε 1 + ε 2 ≠ 0) (h13 : ε 1 + ε 3 ≠ 0) (hS : ε 0 + ε 1 + ε 2 + ε 3 ≠ 0)
    (hmes : ε 0 * ε 1 = ε 2 * ε 3) (nFlux : Fin 4 → ℝ) :
    IsFiberMesonicChargeConstraint (Matrix.of ![![1, 1, -1, -1]]) η lamMes ε nFlux ↔
      ε 0 * nFlux 1 + ε 1 * nFlux 0 = ε 2 * nFlux 3 + ε 3 * nFlux 2 := by
  let Q : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![1, 1, -1, -1]]
  let S (e : Fin 4 → ℝ) := e 0 + e 1 + e 2 + e 3
  let rat : Fin 4 → (Fin 4 → ℝ) → ℝ :=
    ![fun e ↦ (e 0 + e 2) * (e 0 + e 3) / S e, fun e ↦ (e 1 + e 2) * (e 1 + e 3) / S e,
      fun e ↦ (e 0 + e 2) * (e 1 + e 2) / S e, fun e ↦ (e 0 + e 3) * (e 1 + e 3) / S e]
  have hc (j : Fin 4) : Continuous (fun e : Fin 4 → ℝ ↦ e j) := continuous_apply j
  have hnhds : ∀ᶠ e in nhds ε, e 0 ≠ e 1 ∧ e 0 + e 2 ≠ 0 ∧ e 0 + e 3 ≠ 0 ∧ e 1 + e 2 ≠ 0 ∧
      e 1 + e 3 ≠ 0 ∧ S e ≠ 0 := by
    refine ((((((hc 0).sub (hc 1)).continuousAt.eventually_ne (sub_ne_zero.mpr h01)).mono
      fun e he ↦ sub_ne_zero.mp he).and (((hc 0).add (hc 2)).continuousAt.eventually_ne h02)).and
      ((((hc 0).add (hc 3)).continuousAt.eventually_ne h03).and
      (((hc 1).add (hc 2)).continuousAt.eventually_ne h12))).and
      ((((hc 1).add (hc 3)).continuousAt.eventually_ne h13).and
      ((((((hc 0).add (hc 1)).add (hc 2)).add (hc 3)).continuousAt.eventually_ne hS))) |>.mono
      fun _ ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨f, g⟩⟩ ↦ ⟨a, b, c, d, f, g⟩
  have hreq (i : Fin 4) : (fun e ↦ partialDeriv i (fun l ↦
      Real.log (equivariantIntersectionGenFun Q η l e)) lamMes) =ᶠ[nhds ε] rat i :=
    hnhds.mono fun e ⟨e01, e02, e03, e12, e13, eS⟩ ↦ by
      obtain ⟨hV, hr0, hr1, hr2, hr3⟩ := conif_formulas hη e01 e02 e03 e12 e13
      have hne : equivariantIntersectionGenFun Q η lamMes e ≠ 0 := by
        rw [genFun_of_isMesonicTwist η hlam e, hV]
        exact mul_ne_zero (Real.exp_pos _).ne'
          (div_ne_zero eS (mul_ne_zero (mul_ne_zero (mul_ne_zero e02 e03) e12) e13))
      dsimp only; rw [partialDeriv_log_genFun_of_isMesonicTwist η hlam hne i]
      fin_cases i
      · dsimp [rat, S]; rw [hr0, hV]; field_simp [e02, e03, e12, e13, eS]
      · dsimp [rat, S]; rw [hr1, hV]; field_simp [e02, e03, e12, e13, eS]
      · dsimp [rat, S]; rw [hr2, hV]; field_simp [e02, e03, e12, e13, eS]
      · dsimp [rat, S]; rw [hr3, hV]; field_simp [e02, e03, e12, e13, eS]
  have hdr (i : Fin 4) : DifferentiableAt ℝ (rat i) ε := by
    have hp (j : Fin 4) : DifferentiableAt ℝ (fun e : Fin 4 → ℝ ↦ e j) ε :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j).differentiableAt
    have hinv : DifferentiableAt ℝ (fun e ↦ (S e)⁻¹) ε :=
      ((((hp 0).fun_add (hp 1)).fun_add (hp 2)).fun_add (hp 3)).fun_inv hS
    fin_cases i <;> · dsimp [rat]; simp_rw [div_eq_mul_inv]
                      exact (((hp _).fun_add (hp _)).fun_mul ((hp _).fun_add (hp _))).fun_mul hinv
  have hlin (j : Fin 4) : HasDerivAt (fun s : ℝ ↦ (ε + s • nFlux) j) (nFlux j) 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (nFlux j)).const_add (ε j)
  let Δ := (nFlux 2 * ε 3 + ε 2 * nFlux 3 - (nFlux 0 * ε 1 + ε 0 * nFlux 1)) / S ε
  have hδ : HasDerivAt (fun s : ℝ ↦ ((ε + s • nFlux) 2 * (ε + s • nFlux) 3 -
      (ε + s • nFlux) 0 * (ε + s • nFlux) 1) / S (ε + s • nFlux)) Δ 0 := by
    have hnum := ((hlin 2).fun_mul (hlin 3)).fun_sub ((hlin 0).fun_mul (hlin 1))
    have hSd := (((hlin 0).fun_add (hlin 1)).fun_add (hlin 2)).fun_add (hlin 3)
    have hz : ε 2 * ε 3 - ε 0 * ε 1 = 0 := by linarith
    convert hnum.fun_div hSd (by simpa using hS) using 1
    simp only [Δ, S, zero_smul, add_zero, hz, zero_mul, sub_zero]; field_simp [hS]
  have hcl : ContinuousAt (fun s : ℝ ↦ ε + s • nFlux) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hSev : ∀ᶠ s : ℝ in nhds (0 : ℝ), S (ε + s • nFlux) ≠ 0 := by
    have hS0 : ContinuousAt (fun s : ℝ ↦ S (ε + s • nFlux)) 0 :=
      ((((hc 0).add (hc 1)).add (hc 2)).add (hc 3)).continuousAt.comp hcl
    exact hS0.eventually_ne (by simpa [S] using hS)
  have hrhs (i : Fin 4) : fiberMesonicChargeRHS Q η lamMes ε nFlux i =
      nFlux i + (![1, 1, -1, -1] : Fin 4 → ℝ) i * Δ := by
    have hdiff := (hdr i).congr_of_eventuallyEq (hreq i)
    have hreq0 : ∀ᶠ y in nhds ((fun s : ℝ ↦ ε + s • nFlux) 0),
        partialDeriv i (fun l ↦ Real.log (equivariantIntersectionGenFun Q η l y)) lamMes =
          rat i y := by
      dsimp only; rw [zero_smul, add_zero]; exact hreq i
    have hcev : (fun s : ℝ ↦ partialDeriv i (fun l ↦
        Real.log (equivariantIntersectionGenFun Q η l (ε + s • nFlux))) lamMes) =ᶠ[nhds (0 : ℝ)]
        fun s : ℝ ↦ rat i (ε + s • nFlux) :=
      hcl.eventually hreq0
    have hder : HasDerivAt (fun s : ℝ ↦ rat i (ε + s • nFlux))
        (nFlux i + (![1, 1, -1, -1] : Fin 4 → ℝ) i * Δ) (0 : ℝ) := by
      have hpm (i : Fin 4) (sg : ℝ) (heq : ∀ s, S (ε + s • nFlux) ≠ 0 →
          rat i (ε + s • nFlux) = (ε + s • nFlux) i + sg * (((ε + s • nFlux) 2 * (ε + s • nFlux) 3
            - (ε + s • nFlux) 0 * (ε + s • nFlux) 1) / S (ε + s • nFlux))) :
          HasDerivAt (fun s : ℝ ↦ rat i (ε + s • nFlux)) (nFlux i + sg * Δ) 0 :=
        ((hlin i).fun_add (hδ.const_mul sg)).congr_of_eventuallyEq (hSev.mono heq)
      fin_cases i
      · exact hpm 0 1 fun s hs ↦ by dsimp [rat, S] at hs ⊢; field_simp [hs]; ring
      · exact hpm 1 1 fun s hs ↦ by dsimp [rat, S] at hs ⊢; field_simp [hs]; ring
      · exact hpm 2 (-1) fun s hs ↦ by dsimp [rat, S] at hs ⊢; field_simp [hs]; ring
      · exact hpm 3 (-1) fun s hs ↦ by dsimp [rat, S] at hs ⊢; field_simp [hs]; ring
    exact dir_deriv_eq_sum hdiff (hder.congr_of_eventuallyEq hcev)
  rw [isFiberMesonicChargeConstraint_iff]; dsimp only [Q] at hrhs
  simp_rw [hrhs]; constructor
  · intro h; have h0 := h 0; simp only [Matrix.cons_val_zero, one_mul] at h0
    have := (div_eq_zero_iff.mp (by linarith : Δ = 0)).resolve_right hS; linarith
  · intro h i
    have hΔ : Δ = 0 := by dsimp [Δ]; rw [div_eq_zero_iff]; left; linarith
    rw [hΔ, mul_zero, add_zero]

private lemma hasDerivAt_lin0 (c m : ℝ) : HasDerivAt (fun s : ℝ ↦ c + m * s) m 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul m).const_add c

/-- Verified counterexample to the literal $\log \mathbb{V}_Y$ version of
`\label{eq:mesonicchargeconstraint}` (`main.tex` lines 1907–1921) on a regular Calabi–Yau
resolved-conifold fibration over $\mathbb{WP}^1_{1,5}$: `IsFiberMesonicChargeConstraint` holds,
while `literalTotalMesonicChargeRHS` at index $3$ equals $-1964197 / 118015350 \ne 0 = n_4$. -/
theorem literalTotalMesonicChargeRHS_counterexample :
    let QX : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![1, 1, -1, -1]]
    let nFlux : Fin 4 → ℝ := ![1, 2, 3, 0]; let ε : Fin 4 → ℝ := ![1, 4, 2, 2]
    let QY := spindleFibrationCharge 1 5 nFlux QX; let ηY : Fin 2 → ℝ := Fin.cons 1 ![1]
    let εY : Fin (2 + 4) → ℝ := Fin.addCases ![1, 2] ε
    IsCalabiYauCharge QY ∧ IsRegularEquivParam QY ηY εY ∧
      IsFiberMesonicChargeConstraint QX ![1] 0 ε nFlux ∧
      literalTotalMesonicChargeRHS 1 5 nFlux QX 1 ![1] 0 0 0 1 2 ε 3 = -1964197 / 118015350 ∧
      literalTotalMesonicChargeRHS 1 5 nFlux QX 1 ![1] 0 0 0 1 2 ε 3 ≠ nFlux 3 := by
  let QX : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![1, 1, -1, -1]]
  let nFlux : Fin 4 → ℝ := ![1, 2, 3, 0]; let ε : Fin 4 → ℝ := ![1, 4, 2, 2]
  let QY := spindleFibrationCharge 1 5 nFlux QX; let ηY : Fin (1 + 1) → ℝ := Fin.cons 1 ![1]
  have hn : ∀ i : Fin 4, 0 ≤ nFlux i := fun i ↦ by fin_cases i <;> norm_num [nFlux]
  have hCYX : IsCalabiYauCharge QX := fun c ↦ by fin_cases c; simp [QX, Fin.sum_univ_four]
  have hCYY : IsCalabiYauCharge QY := (isCalabiYauCharge_spindleFibrationCharge 1 5 nFlux
    hCYX).mpr (by simp [nFlux, Fin.sum_univ_four]; norm_num)
  have hregY : IsRegularEquivParam QY ηY (Fin.addCases ![1, 2] ε) := by
    intro J hJmem hJ j hj
    rw [jkPoles_spindleFibrationCharge QX zero_lt_one (by norm_num) hn zero_lt_one ![1],
      jkPoles_conif (by norm_num : (0 : ℝ) < (![(1 : ℝ)] 0)), mem_union, mem_image,
      mem_image] at hJmem
    let fE : Fin 4 ↪ Fin (2 + 4) := ⟨Fin.natAdd 2, Fin.natAdd_injective _ _⟩
    have hcase (p : Fin 2) (k : Fin 4) (hk : QX 0 k = 1)
        (hJeq : J = insert (Fin.castAdd 4 p) (({k} : Finset (Fin 4)).map fE)) :
        equivChernRoot QY (Fin.addCases ![1, 2] ε)
          (polePoint QY J hJ (Fin.addCases ![1, 2] ε)) j ≠ 0 := by
      subst hJeq
      have hI : ({k} : Finset (Fin 4)).card = 1 := card_singleton k
      have hdet : (poleSubmatrix QX {k} hI).det ≠ 0 := by
        rw [Matrix.det_fin_one, poleSubmatrix_apply,
          mem_singleton.mp (({k} : Finset (Fin 4)).orderIsoOfFin hI 0).2, hk]
        exact one_ne_zero
      rw [polePoint_spindleFibrationCharge QX zero_lt_one (by norm_num) nFlux p hI hdet hJ 1 2 ε]
      have hp : polePoint QX {k} hI (fun i ↦ ε i + nFlux i / (![1, 5] p) * (![1, 2] p)) =
          fun _ ↦ -(ε k + nFlux k / (![1, 5] p) * (![1, 2] p)) := by
        ext c; fin_cases c
        simpa [hk] using polePoint_rank_one QX k (hk ▸ one_ne_zero)
          (fun i ↦ ε i + nFlux i / (![1, 5] p) * (![1, 2] p))
      rw [hp]
      obtain ⟨hRP, hRM⟩ := equivChernRoot_spindleFibrationCharge one_ne_zero
        (by norm_num : (5 : ℝ) ≠ 0) nFlux QX 1 2 ε
        (fun _ ↦ -(ε k + nFlux k / (![1, 5] p) * (![1, 2] p)))
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j; rcases s with p' | i
      · rw [finSumFinEquiv_apply_left] at hj ⊢
        fin_cases p <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
            Matrix.cons_val_one] at hRP hRM hj ⊢
        · dsimp only [QY]; rw [congrFun hRP _, Fin.addCases_left]
          fin_cases p'
          · exact absurd (mem_insert_self _ _) (mem_sdiff.mp hj).2
          · norm_num
        · dsimp only [QY]; rw [congrFun hRM _, Fin.addCases_left]
          fin_cases p'
          · norm_num
          · exact absurd (mem_insert_self _ _) (mem_sdiff.mp hj).2
      · rw [finSumFinEquiv_apply_right] at hj ⊢
        have hik : i ≠ k := fun heq ↦ by
          subst heq
          exact (mem_sdiff.mp hj).2 (mem_insert_of_mem (mem_map_of_mem fE (mem_singleton_self i)))
        fin_cases p <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
            Matrix.cons_val_one] at hRP hRM ⊢
        · dsimp only [QY]
          rw [congrFun hRP _, Fin.addCases_right, equivChernRoot_def, Fin.sum_univ_one]
          fin_cases k
          · fin_cases i <;> [exact absurd (Fin.ext rfl) hik; skip; skip; skip] <;>
              norm_num [QX, nFlux, ε, fibrationShiftedEpsPlus_apply]
          · fin_cases i <;> [skip; exact absurd (Fin.ext rfl) hik; skip; skip] <;>
              norm_num [QX, nFlux, ε, fibrationShiftedEpsPlus_apply]
          · norm_num [QX] at hk
          · norm_num [QX] at hk
        · dsimp only [QY]
          rw [congrFun hRM _, Fin.addCases_right, equivChernRoot_def, Fin.sum_univ_one]
          fin_cases k
          · fin_cases i <;> [exact absurd (Fin.ext rfl) hik; skip; skip; skip] <;>
              norm_num [QX, nFlux, ε, fibrationShiftedEpsMinus_apply]
          · fin_cases i <;> [skip; exact absurd (Fin.ext rfl) hik; skip; skip] <;>
              norm_num [QX, nFlux, ε, fibrationShiftedEpsMinus_apply]
          · norm_num [QX] at hk
          · norm_num [QX] at hk
    rcases hJmem with ⟨I, hIm, hJeq⟩ | ⟨I, hIm, hJeq⟩ <;>
    · rw [mem_insert, mem_singleton] at hIm; rcases hIm with rfl | rfl
      · exact hcase _ 0 (by norm_num [QX]) hJeq.symm
      · exact hcase _ 1 (by norm_num [QX]) hJeq.symm
  have hfibC : IsFiberMesonicChargeConstraint QX ![1] 0 ε nFlux := by
    rw [isFiberMesonicChargeConstraint_resolvedConifold_iff (by norm_num : (0 : ℝ) < (![(1 : ℝ)] 0))
      (fun _ ↦ by simp)] <;> norm_num [ε, nFlux]
  have hval : literalTotalMesonicChargeRHS 1 5 nFlux QX 1 ![1] 0 0 0 1 2 ε 3 =
      -1964197 / 118015350 := by
    let F (e : Fin 4 → ℝ) := partialDeriv (Fin.natAdd 2 (3 : Fin 4)) (fun l ↦
      Real.log (equivariantIntersectionGenFun QY ηY l (Fin.addCases ![1, 2] e)))
      (Fin.addCases ![0, 0] (0 : Fin 4 → ℝ))
    have hlam0 : IsMesonicTwist QY (Fin.addCases ![0, 0] (0 : Fin 4 → ℝ)) := fun c ↦ by
      rw [Fin.sum_univ_add]; simp [Fin.sum_univ_two]
    have hnum_eq (e : Fin 4 → ℝ) : jkResidue QY ηY (fun φ ↦ equivChernRoot QY
        (Fin.addCases ![1, 2] e) φ (Fin.natAdd 2 3)) (Fin.addCases ![1, 2] e) =
        (jkResidue QX ![1] (fun φ ↦ equivChernRoot QX (fibrationShiftedEpsPlus nFlux 1 e 1) φ 3)
            (fibrationShiftedEpsPlus nFlux 1 e 1) -
          jkResidue QX ![1] (fun φ ↦ equivChernRoot QX (fibrationShiftedEpsMinus nFlux 5 e 2) φ 3)
            (fibrationShiftedEpsMinus nFlux 5 e 2)) / (-3) := by
      rw [jkResidue_spindleFibrationCharge QX zero_lt_one (by norm_num) hn zero_lt_one ![1]]
      have hP (φ : Fin 1 → ℝ) : equivChernRoot QY (Fin.addCases ![1, 2] e) (Fin.cons (-1 / 1) φ)
          (Fin.natAdd 2 3) = equivChernRoot QX (fibrationShiftedEpsPlus nFlux 1 e 1) φ 3 := by
        have h := congrFun (equivChernRoot_spindleFibrationCharge one_ne_zero
          (by norm_num : (5 : ℝ) ≠ 0) nFlux QX 1 2 e φ).1 (Fin.natAdd 2 3)
        rwa [Fin.addCases_right] at h
      have hM (φ : Fin 1 → ℝ) : equivChernRoot QY (Fin.addCases ![1, 2] e) (Fin.cons (-2 / 5) φ)
          (Fin.natAdd 2 3) = equivChernRoot QX (fibrationShiftedEpsMinus nFlux 5 e 2) φ 3 := by
        have h := congrFun (equivChernRoot_spindleFibrationCharge one_ne_zero
          (by norm_num : (5 : ℝ) ≠ 0) nFlux QX 1 2 e φ).2 (Fin.natAdd 2 3)
        rwa [Fin.addCases_right] at h
      rw [jkResidue_congr hP, jkResidue_congr hM]; norm_num; ring
    have hden_eq (e : Fin 4 → ℝ) : mesonicEquivVolume QY ηY (Fin.addCases ![1, 2] e) =
        (mesonicEquivVolume QX ![1] (fibrationShiftedEpsPlus nFlux 1 e 1) -
          mesonicEquivVolume QX ![1] (fibrationShiftedEpsMinus nFlux 5 e 2)) / (-3) := by
      have h := equivariantVolume_spindleFibration QX zero_lt_one (by norm_num : (0 : ℝ) < 5) hn
        zero_lt_one ![1] 0 0 1 2 e
      have h0 : Fin.cons (α := fun _ : Fin 2 ↦ ℝ) (0 : ℝ) (0 : Fin 1 → ℝ) = 0 := by
        ext c; fin_cases c <;> rfl
      rw [mesonicEquivVolume_def, mesonicEquivVolume_def, mesonicEquivVolume_def, ← h0, h,
        ← fibrationShiftedEpsPlus_def, ← fibrationShiftedEpsMinus_def]
      norm_num; ring
    let d3 (u : ℝ) := ((3 + 4 * u) * (6 + 5 * u))⁻¹
    let v (u : ℝ) := 3 * (3 + 2 * u) / (2 * (3 + 4 * u) * (6 + 5 * u) * (3 + u) ^ 2)
    have hVs (u : ℝ) (hu0 : 3 + u ≠ 0) (hu1 : 3 + 4 * u ≠ 0) (hu2 : 6 + 5 * u ≠ 0) :
        mesonicEquivVolume QX ![1] (ε + u • nFlux) = v u ∧
        jkResidue QX ![1] (fun φ ↦ equivChernRoot QX (ε + u • nFlux) φ 3) (ε + u • nFlux) =
          d3 u := by
      have h0 : (ε + u • nFlux) 0 = 1 + u := by simp [ε, nFlux]
      have h1 : (ε + u • nFlux) 1 = 4 + 2 * u := by simp [ε, nFlux]; ring
      have h2 : (ε + u • nFlux) 2 = 2 + 3 * u := by simp [ε, nFlux]; ring
      have h3 : (ε + u • nFlux) 3 = 2 := by simp [ε, nFlux]
      obtain ⟨hV, _, _, _, hr3⟩ := conif_formulas (by norm_num : (0 : ℝ) < (![(1 : ℝ)] 0))
        (e := ε + u • nFlux) (by rw [h0, h1]; intro h; apply hu0; linarith)
        (by rw [h0, h2]; convert hu1 using 1; ring) (by rw [h0, h3]; convert hu0 using 1; ring)
        (by rw [h1, h2]; convert hu2 using 1; ring)
        (by rw [h1, h3]; intro h; apply hu0; linarith)
      rw [hV, hr3, h0, h1, h2, h3]; dsimp only [d3, v]
      rw [show 1 + u + (2 + 3 * u) = 3 + 4 * u by ring, show 4 + 2 * u + (2 + 3 * u) = 6 + 5 * u
        by ring, show 1 + u + 2 = 3 + u by ring, show 4 + 2 * u + 2 = 2 * (3 + u) by ring]
      constructor
      · field_simp [hu0, hu1, hu2]; ring
      · field_simp [hu1, hu2]
    have hV0 : mesonicEquivVolume QY ηY (Fin.addCases ![1, 2] ε) ≠ 0 := by
      rw [hden_eq, show fibrationShiftedEpsPlus nFlux 1 ε 1 = ε + (1 : ℝ) • nFlux from by
        ext i; simp [fibrationShiftedEpsPlus_apply],
        show fibrationShiftedEpsMinus nFlux 5 ε 2 = ε + (2 / 5 : ℝ) • nFlux from by
        ext i; simp [fibrationShiftedEpsMinus_apply]; ring,
        (hVs 1 (by norm_num) (by norm_num) (by norm_num)).1,
        (hVs (2 / 5) (by norm_num) (by norm_num) (by norm_num)).1]; dsimp [v]; norm_num
    have hlinE : DifferentiableAt ℝ (fun e : Fin 4 → ℝ ↦
        Fin.addCases (motive := fun _ ↦ ℝ) ![1, 2] e) ε :=
      differentiableAt_pi.mpr fun j ↦ by
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j; rcases s with p | i
        · simp only [finSumFinEquiv_apply_left, Fin.addCases_left]; exact differentiableAt_const _
        · simp only [finSumFinEquiv_apply_right, Fin.addCases_right]
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).differentiableAt
    have hF_diff : DifferentiableAt ℝ F ε :=
      differentiableAt_partialDeriv_log_genFun QY ηY hlam0 hlinE hregY hV0 (Fin.natAdd 2 3)
    have hd_at (u₀ : ℝ) (h0 : 3 + u₀ ≠ 0) (h1 : 3 + 4 * u₀ ≠ 0) (h2 : 6 + 5 * u₀ ≠ 0) :
        HasDerivAt (fun s ↦ d3 (u₀ + s))
          (-(4 * (6 + 5 * u₀) + (3 + 4 * u₀) * 5) / ((3 + 4 * u₀) * (6 + 5 * u₀)) ^ 2) 0 ∧
        HasDerivAt (fun s ↦ v (u₀ + s))
          ((6 * (2 * (3 + 4 * u₀) * (6 + 5 * u₀) * (3 + u₀) ^ 2) - 3 * (3 + 2 * u₀) *
            (2 * (4 * (6 + 5 * u₀) + (3 + 4 * u₀) * 5) * (3 + u₀) ^ 2 +
              2 * (3 + 4 * u₀) * (6 + 5 * u₀) * (2 * (3 + u₀)))) /
            (2 * (3 + 4 * u₀) * (6 + 5 * u₀) * (3 + u₀) ^ 2) ^ 2) 0 := by
      have ha : HasDerivAt (fun s : ℝ ↦ 3 + 4 * (u₀ + s)) 4 0 := by
        simpa [mul_add, add_assoc] using hasDerivAt_lin0 (3 + 4 * u₀) 4
      have hb : HasDerivAt (fun s : ℝ ↦ 6 + 5 * (u₀ + s)) 5 0 := by
        simpa [mul_add, add_assoc] using hasDerivAt_lin0 (6 + 5 * u₀) 5
      have hc : HasDerivAt (fun s : ℝ ↦ (3 + (u₀ + s)) ^ 2) (2 * (3 + u₀)) 0 := by
        simpa using (by simpa [add_assoc] using hasDerivAt_lin0 (3 + u₀) 1 :
          HasDerivAt (fun s : ℝ ↦ 3 + (u₀ + s)) 1 0).fun_pow 2
      have hN : HasDerivAt (fun s : ℝ ↦ 3 * (3 + 2 * (u₀ + s))) 6 0 :=
        (((hasDerivAt_lin0 (3 + 2 * u₀) 2).const_mul 3).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by dsimp only; ring)).congr_deriv (by norm_num)
      have hD : HasDerivAt (fun s : ℝ ↦ 2 * (3 + 4 * (u₀ + s)) * (6 + 5 * (u₀ + s)) *
            (3 + (u₀ + s)) ^ 2)
          (2 * (4 * (6 + 5 * u₀) + (3 + 4 * u₀) * 5) * (3 + u₀) ^ 2 +
            2 * (3 + 4 * u₀) * (6 + 5 * u₀) * (2 * (3 + u₀))) 0 :=
        (((ha.const_mul 2).fun_mul hb).fun_mul hc).congr_deriv (by ring)
      refine ⟨?_, ?_⟩
      · exact ((ha.fun_mul hb).fun_inv (by simpa using mul_ne_zero h1 h2)).congr_deriv
          (by simp only [add_zero])
      · have hD0 : 2 * (3 + 4 * (u₀ + 0)) * (6 + 5 * (u₀ + 0)) * (3 + (u₀ + 0)) ^ 2 ≠ 0 := by
          simpa using mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2) (pow_ne_zero 2 h0)
        exact (hN.fun_div hD hD0).congr_deriv (by simp only [add_zero])
    have hF_dir : HasDerivAt (fun s : ℝ ↦ F (ε + s • nFlux)) (-1964197 / 118015350) 0 := by
      obtain ⟨hN1, hD1⟩ := hd_at 1 (by norm_num) (by norm_num) (by norm_num)
      obtain ⟨hN2, hD2⟩ := hd_at (2 / 5) (by norm_num) (by norm_num) (by norm_num)
      have hq : HasDerivAt (fun s : ℝ ↦ (d3 (1 + s) - d3 (2 / 5 + s)) /
          (v (1 + s) - v (2 / 5 + s))) (-1964197 / 118015350) 0 :=
        ((hN1.fun_sub hN2).fun_div (hD1.fun_sub hD2) (by dsimp [v]; norm_num)).congr_deriv
          (by dsimp [d3, v]; norm_num)
      have hvne_ev : ∀ᶠ s : ℝ in nhds (0 : ℝ), v (1 + s) - v (2 / 5 + s) ≠ 0 :=
        (hD1.fun_sub hD2).continuousAt.eventually_ne (by dsimp [v]; norm_num)
      have hev : (fun s : ℝ ↦ F (ε + s • nFlux)) =ᶠ[nhds (0 : ℝ)]
          fun s : ℝ ↦ (d3 (1 + s) - d3 (2 / 5 + s)) / (v (1 + s) - v (2 / 5 + s)) := by
        refine (Filter.Eventually.and
          (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)) hvne_ev).mono
          fun s ⟨hs, hvne⟩ ↦ ?_
        have hs1 : -(1 / 10 : ℝ) < s ∧ s < 1 / 10 := abs_lt.mp (by simpa [Real.dist_eq] using hs)
        have hPeq : fibrationShiftedEpsPlus nFlux 1 (ε + s • nFlux) 1 = ε + (1 + s) • nFlux := by
          ext i; simp [fibrationShiftedEpsPlus_apply]; ring
        have hMeq : fibrationShiftedEpsMinus nFlux 5 (ε + s • nFlux) 2 =
            ε + (2 / 5 + s) • nFlux := by ext i; simp [fibrationShiftedEpsMinus_apply]; ring
        obtain ⟨hVP, hrP⟩ := hVs (1 + s) (by linarith) (by linarith) (by linarith)
        obtain ⟨hVM, hrM⟩ := hVs (2 / 5 + s) (by linarith) (by linarith) (by linarith)
        have hVne : mesonicEquivVolume QY ηY (Fin.addCases ![1, 2] (ε + s • nFlux)) ≠ 0 := by
          rw [hden_eq, hPeq, hMeq, hVP, hVM]; exact div_ne_zero hvne (by norm_num)
        have hne : equivariantIntersectionGenFun QY ηY (Fin.addCases ![0, 0] 0)
            (Fin.addCases ![1, 2] (ε + s • nFlux)) ≠ 0 := by
          rw [genFun_of_isMesonicTwist ηY hlam0]; exact mul_ne_zero (Real.exp_pos _).ne' hVne
        dsimp only [F]; rw [partialDeriv_log_genFun_of_isMesonicTwist ηY hlam0 hne, hnum_eq,
          hden_eq, div_div_div_cancel_right₀ (by norm_num : (-3 : ℝ) ≠ 0), hPeq, hMeq, hVP, hVM,
          hrP, hrM]
      exact hq.congr_of_eventuallyEq hev
    exact dir_deriv_eq_sum hF_diff hF_dir
  exact ⟨hCYY, hregY, hfibC, hval, by rw [hval]; norm_num [nFlux]⟩

end Papers.arxiv_2502_20444
