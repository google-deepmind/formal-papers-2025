module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Galindo-Olarte, Joseph Nakao,
   Mirjeta Pasha, Jing-Mei Qiu, William Taitano, "A Nodal Discontinuous Galerkin Method with
   Rank-Adaptive Velocity Space Representation for the Multiscale BGK Model", arXiv:2508.16564,
   https://arxiv.org/abs/2508.16564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16564.MomentsAndLimiters
public import Papers.arxiv_2508_16564.NodalDG

import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Source Discrepancy Counterexamples and Repaired Nodal DG Identities

Records machine-checked counterexamples and sharp repaired statements on `UniformMesh`,
`momentUpwindPosFlux`, and `qcmDiscreteMaxwellian` for four notation/quadrature discrepancies:

## Main declarations

* `paperEq59LagrangeDenomTypo`, `exists_paperEq59_zero_denominator`: when the local Lagrange
  denominator uses an independent node index `p` instead of `q`, any choice `p ≠ q` (`1 ≤ k`)
  includes the factor `s = p ≠ q` with vanishing denominator `x^i_p - x^i_s = 0`, collapsing the
  polynomial product to `0` rather than satisfying `L^i_q(x^i_q) = 1`; setting `p = q` recovers
  `UniformMesh.cellLagrangePoly` and its cardinal nodal property.
* `unitIntervalMesh`, `exists_paperEq69_exact_integral_ne`, `exists_paperEq69_ndg2_pos_ne`,
  `collisionInner_repaired_exact_of_poly`: the nodal expression
  `(h_x w_p / ε(x^i_p)) (M(x^i_p) - C^i_p)` is the `(k + 1)`-point Gauss–Legendre quadrature
  approximation `UniformMesh.collisionQuadratureInner` rather than the exact `L^2(I_i)` inner
  product for general smooth `M`, while agreeing exactly whenever `(M - f_h) / ε` coincides on
  `I_i` with a polynomial of degree at most `k + 1`.
* `paperEq170MomentPolyFixedP`, `exists_paperEq170_fixedP_interp_ne`,
  `paperEq189MomentPosFluxFixedP`, `exists_paperEq189_moment_commutation_ne`,
  `exists_paperEq189_cell_balance_ne`: using fixed node index `p` instead of summation index `q`
  collapses the moment interpolant to a constant on each cell and violates kinetic-to-moment
  flux commutation and cellwise flux balance, whereas indexing by `q` recovers nodal
  interpolation, `UniformMesh.discreteMoments_nodalUpwindPosFlux_eq`, and periodic conservation.
* `paperEq299QCMMaxwellian`, `paperEq299QCMResidual`,
  `paperEq299QCMMaxwellian_energy_div_mass`, `exists_paperEq299_qcm_failure`: using kinetic
  temperature `T` instead of `T_M` in the QCM Gaussian factors locks the discrete energy-to-mass
  ratio on `[-1, 0, 1]^2` so the residual cannot vanish for generic non-equilibrium states, while
  `qcmDiscreteMaxwellian` (using `2 * T_M`) achieves exact `IsQCMCorrected` residual zero.

## Source correspondence

* `sec_algorithm.tex:59`: `paperEq59LagrangeDenomTypo`, `exists_paperEq59_zero_denominator`
  (repaired in `UniformMesh.cellLagrangePoly`).
* `sec_algorithm.tex:69`: `exists_paperEq69_exact_integral_ne`, `exists_paperEq69_ndg2_pos_ne`,
  `collisionInner_repaired_exact_of_poly` (repaired in `UniformMesh.collisionQuadratureInner`).
* `sec_algorithm.tex:170`: `paperEq170MomentPolyFixedP`, `exists_paperEq170_fixedP_interp_ne`
  (repaired in `UniformMesh.dgCellPoly`).
* `sec_algorithm.tex:189–206`, Eq. (33): `paperEq189MomentPosFluxFixedP`,
  `exists_paperEq189_moment_commutation_ne`, `exists_paperEq189_cell_balance_ne` (repaired in
  `UniformMesh.momentUpwindPosFlux`).
* `sec_algorithm.tex:299`: `paperEq299QCMMaxwellian`, `paperEq299QCMResidual`,
  `paperEq299QCMMaxwellian_energy_div_mass`, `exists_paperEq299_qcm_failure` (repaired in
  `qcmFactorX`, `qcmFactorY`, and `qcmDiscreteMaxwellian`).

## Formalization Notes

All four source discrepancies cataloged in `README.md#formalization-notes` are formalized
and resolved here with machine-checked counterexamples and repaired identities.

All declarations live in `namespace Papers.arxiv_2508_16564` and use standard Lean axioms.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2508_16564

open NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. Local Lagrange Basis Denominator Index Discrepancy -/

/-- Local Lagrange product on cell `I_i` written with node index `p` in the denominator factors
`(X - x^i_s) / (x^i_p - x^i_s)` over `s ≠ q`. -/
noncomputable def paperEq59LagrangeDenomTypo {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (p q : Fin (k + 1)) : ℝ[X] :=
  ∏ s ∈ Finset.univ.erase q,
    Polynomial.C (m.cellNodes k i p - m.cellNodes k i s)⁻¹ *
      (Polynomial.X - Polynomial.C (m.cellNodes k i s))

theorem paperEq59LagrangeDenomTypo_def {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx) :
    paperEq59LagrangeDenomTypo m k i = fun p q ↦
      ∏ s ∈ Finset.univ.erase q,
        Polynomial.C (m.cellNodes k i p - m.cellNodes k i s)⁻¹ *
          (Polynomial.X - Polynomial.C (m.cellNodes k i s)) := by rfl

@[simp, grind =]
theorem paperEq59LagrangeDenomTypo_apply {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (p q : Fin (k + 1)) :
    paperEq59LagrangeDenomTypo m k i p q =
      ∏ s ∈ Finset.univ.erase q,
        Polynomial.C (m.cellNodes k i p - m.cellNodes k i s)⁻¹ *
          (Polynomial.X - Polynomial.C (m.cellNodes k i s)) := by rfl

/-- Pointwise evaluation of `paperEq59LagrangeDenomTypo` equals
`∏_{s ≠ q} (x - x^i_s) / (x^i_p - x^i_s)`. -/
theorem paperEq59LagrangeDenomTypo_eval {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (p q : Fin (k + 1)) (x : ℝ) :
    (paperEq59LagrangeDenomTypo m k i p q).eval x =
      ∏ s ∈ Finset.univ.erase q,
        (x - m.cellNodes k i s) / (m.cellNodes k i p - m.cellNodes k i s) := by
  rw [paperEq59LagrangeDenomTypo_apply, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]; ring

/-- Replacing the denominator index `p` by `q` (`p = q`) recovers `UniformMesh.cellLagrangePoly`. -/
theorem paperEq59LagrangeDenomTypo_self_eq_cellLagrangePoly {nx : ℕ} (m : UniformMesh nx)
    (k : ℕ) (i : Fin nx) (q : Fin (k + 1)) :
    paperEq59LagrangeDenomTypo m k i q q = m.cellLagrangePoly k i q := by
  have hdeg : (paperEq59LagrangeDenomTypo m k i q q).natDegree ≤ k := by
    rw [paperEq59LagrangeDenomTypo_apply]
    refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun s _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (by compute_degree!)).trans ?_)
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ q),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hnode : ∀ r : Fin (k + 1),
      (paperEq59LagrangeDenomTypo m k i q q).eval (m.cellNodes k i r) =
        (m.cellLagrangePoly k i q).eval (m.cellNodes k i r) := fun r ↦ by
    rw [paperEq59LagrangeDenomTypo_eval, m.cellLagrangePoly_eval_node]
    by_cases hqr : q = r
    · subst hqr; rw [ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim]
      exact Finset.prod_eq_one fun s hs ↦ div_self <| sub_ne_zero.mpr fun heq ↦
        (Finset.mem_erase.mp hs).1 (m.injective_cellNodes k i heq).symm
    · rw [ite_eq_right_iff.mpr fun heq ↦ (hqr heq).elim]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hqr, Finset.mem_univ r⟩)
        (by rw [sub_self, zero_div])
  exact Polynomial.funext fun x ↦ by
    rw [← Lagrange.nodalReconstruct_eval_poly (m.injective_cellNodes k i) hdeg x,
      ← Lagrange.nodalReconstruct_eval_poly (m.injective_cellNodes k i)
        (m.natDegree_cellLagrangePoly_le k i q) x]
    simp_rw [hnode]

/-- Whenever `p ≠ q`, the factor `s = p` belongs to `{s | s ≠ q}` and has zero denominator
`x^i_p - x^i_p = 0`, collapsing `paperEq59LagrangeDenomTypo m k i p q` to the zero polynomial. -/
theorem paperEq59LagrangeDenomTypo_eq_zero_of_ne {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) {p q : Fin (k + 1)} (hpq : p ≠ q) :
    p ∈ Finset.univ.erase q ∧ m.cellNodes k i p - m.cellNodes k i p = 0 ∧
      paperEq59LagrangeDenomTypo m k i p q = 0 ∧
      (paperEq59LagrangeDenomTypo m k i p q).eval (m.cellNodes k i q) ≠ 1 := by
  have hp_mem : p ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩
  have hzero : paperEq59LagrangeDenomTypo m k i p q = 0 := by
    rw [paperEq59LagrangeDenomTypo_apply]
    exact Finset.prod_eq_zero hp_mem (by simp only [sub_self, inv_zero, map_zero, zero_mul])
  exact ⟨hp_mem, sub_self _, hzero, by rw [hzero, Polynomial.eval_zero]; exact zero_ne_one⟩

/-- On any `UniformMesh nx` with `1 ≤ k` and cell `i`, there exist distinct node indices `p ≠ q`
and a product factor `s ≠ q` (`s = p`) with vanishing denominator `x^i_p - x^i_s = 0`, collapsing
`paperEq59LagrangeDenomTypo` to `0` instead of satisfying `L^i_q(x^i_q) = 1`, whereas the
repaired `UniformMesh.cellLagrangePoly` has nonzero denominators and satisfies cardinal nodal
interpolation. -/
theorem exists_paperEq59_zero_denominator {nx : ℕ} (m : UniformMesh nx) {k : ℕ} (hk : 1 ≤ k)
    (i : Fin nx) :
    ∃ p q s : Fin (k + 1),
      p ≠ q ∧ s ≠ q ∧ m.cellNodes k i p - m.cellNodes k i s = 0 ∧
      paperEq59LagrangeDenomTypo m k i p q = 0 ∧
      (paperEq59LagrangeDenomTypo m k i p q).eval (m.cellNodes k i q) ≠ 1 ∧
      (∀ r : Fin (k + 1), r ≠ q → m.cellNodes k i q - m.cellNodes k i r ≠ 0) ∧
      (m.cellLagrangePoly k i q).eval (m.cellNodes k i q) = 1 ∧
      ∀ r : Fin (k + 1), r ≠ q → (m.cellLagrangePoly k i q).eval (m.cellNodes k i r) = 0 := by
  let p : Fin (k + 1) := ⟨0, by omega⟩
  let q : Fin (k + 1) := ⟨1, by omega⟩
  have hpq : p ≠ q := fun h ↦ by simpa [p, q] using congrArg Fin.val h
  obtain ⟨_, hsub, hzero, hne1⟩ := paperEq59LagrangeDenomTypo_eq_zero_of_ne m k i hpq
  refine ⟨p, q, p, hpq, hpq, hsub, hzero, hne1,
    fun r hrq heq ↦ hrq (m.injective_cellNodes k i (sub_eq_zero.mp heq)).symm, ?_, ?_⟩
  · rw [m.cellLagrangePoly_eval_node, ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim]
  · intro r hrq
    rw [m.cellLagrangePoly_eval_node, ite_eq_right_iff.mpr fun heq ↦ (hrq heq.symm).elim]

/-! ### 2. Collision Inner Product Quadrature vs. Exact `L^2(I_i)` Integral -/

/-- Single-element uniform mesh partitioning `[0, 1]`. -/
noncomputable def unitIntervalMesh : UniformMesh 1 :=
  { a := 0, b := 1, hab := zero_lt_one, hnx := Nat.one_pos }

@[simp, grind =] theorem unitIntervalMesh_a : unitIntervalMesh.a = 0 := by rfl
@[simp, grind =] theorem unitIntervalMesh_b : unitIntervalMesh.b = 1 := by rfl

/-- Cell width `1` of `unitIntervalMesh`. -/
theorem unitIntervalMesh_meshWidth : unitIntervalMesh.meshWidth = 1 := by
  simp [UniformMesh.meshWidth_apply]

/-- Left endpoint `0` of cell `0` in `unitIntervalMesh`. -/
theorem unitIntervalMesh_cellLeft_zero : unitIntervalMesh.cellLeft 0 = 0 := by
  simp [UniformMesh.cellLeft_apply]

/-- Right endpoint `1` of cell `0` in `unitIntervalMesh`. -/
theorem unitIntervalMesh_cellRight_zero : unitIntervalMesh.cellRight 0 = 1 := by
  simp [UniformMesh.cellRight_apply]

/-- Single Gauss–Legendre node `1 / 2` of cell `0` in `unitIntervalMesh` at degree `k = 0`. -/
theorem unitIntervalMesh_cellNodes_zero : unitIntervalMesh.cellNodes 0 0 0 = 1 / 2 := by
  rw [UniformMesh.cellNodes_apply, unitIntervalMesh_cellLeft_zero, unitIntervalMesh_cellRight_zero,
    Quadrature.gaussLegendreUnitNodes_zero_zero,
    NumericalAnalysis.DiscontinuousGalerkin.affineFromUnit_apply]; ring

private lemma cellLagrangePoly_zero_eq_one {nx : ℕ} (m : UniformMesh nx) (i : Fin nx) :
    m.cellLagrangePoly 0 i 0 = 1 := by
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext s; fin_cases s; simp
  rw [UniformMesh.cellLagrangePoly_apply, huniv, Lagrange.basis_singleton]

private lemma dgCellPoly_zero_coeff {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx) :
    m.dgCellPoly k i (fun _ ↦ 0) = 0 := by
  rw [UniformMesh.dgCellPoly_apply]; simp

private lemma poly_continuous_eval (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

/-- Direct scalar comparison on `[0, 1]` for `k = 0`, `ε = 1`, `f_h = 0`, and `M(x) = x ^ 2`:
the exact integral equals `1 / 3` whereas the midpoint Gauss–Legendre evaluation gives `1 / 4`. -/
theorem paperEq69_scalar_integral_vs_midpoint :
    (∫ x in (0 : ℝ)..1, ((x ^ 2 - 0) / 1) * (1 : ℝ)) = 1 / 3 ∧
      ((1 : ℝ) * 1 / 1) * ((1 / 2 : ℝ) ^ 2 - 0) = 1 / 4 ∧
      (∫ x in (0 : ℝ)..1, ((x ^ 2 - 0) / 1) * (1 : ℝ)) ≠
        ((1 : ℝ) * 1 / 1) * ((1 / 2 : ℝ) ^ 2 - 0) := by
  have hint : (∫ x in (0 : ℝ)..1, ((x ^ 2 - 0) / 1) * (1 : ℝ)) = 1 / 3 := by
    have hfun : (fun x : ℝ ↦ ((x ^ 2 - 0) / 1) * (1 : ℝ)) = fun x : ℝ ↦ x ^ 2 := by ext x; ring
    rw [hfun, integral_pow]; norm_num
  exact ⟨hint, by norm_num, by rw [hint]; norm_num⟩

/-- Counterexample on `UniformMesh 1` (`[0, 1]`, `k = 0`, `p = 0`, `ε(x) = 1`, `f_h = 0`,
`M(x) = x ^ 2`): the exact `L^2(I_0)` collision inner product equals `1 / 3`, whereas the nodal
quadrature expression `(h_x * w_0 / ε(x^0_0)) * (M(x^0_0) - C^0_0)` equals `1 / 4 ≠ 1 / 3`. -/
theorem exists_paperEq69_exact_integral_ne :
    ∃ (m : UniformMesh 1) (i : Fin 1) (p : Fin (0 + 1)) (ε M : ℝ → ℝ) (c : Fin (0 + 1) → ℝ),
      m.a = 0 ∧ m.b = 1 ∧ (∀ x, 0 < ε x) ∧
      (∫ x in (m.cellLeft i)..(m.cellRight i),
        ((M x - (m.dgCellPoly 0 i c).eval x) / ε x) * (m.cellLagrangePoly 0 i p).eval x) =
        1 / 3 ∧
      (m.meshWidth * glRefWeights 0 p / ε (m.cellNodes 0 i p)) *
        (M (m.cellNodes 0 i p) - c p) = 1 / 4 ∧
      (∫ x in (m.cellLeft i)..(m.cellRight i),
        ((M x - (m.dgCellPoly 0 i c).eval x) / ε x) * (m.cellLagrangePoly 0 i p).eval x) ≠
        (m.meshWidth * glRefWeights 0 p / ε (m.cellNodes 0 i p)) *
          (M (m.cellNodes 0 i p) - c p) := by
  refine ⟨unitIntervalMesh, 0, 0, fun _ ↦ 1, fun x ↦ x ^ 2, fun _ ↦ 0, unitIntervalMesh_a,
    unitIntervalMesh_b, fun _ ↦ one_pos, ?_, ?_, ?_⟩
  · rw [unitIntervalMesh_cellLeft_zero, unitIntervalMesh_cellRight_zero, dgCellPoly_zero_coeff,
      cellLagrangePoly_zero_eq_one]; simp_rw [Polynomial.eval_zero, Polynomial.eval_one]
    exact paperEq69_scalar_integral_vs_midpoint.1
  · rw [unitIntervalMesh_meshWidth, glRefWeights_apply,
      Quadrature.gaussLegendreUnitRule_zero_weights_zero, unitIntervalMesh_cellNodes_zero]; norm_num
  · rw [unitIntervalMesh_cellLeft_zero, unitIntervalMesh_cellRight_zero, dgCellPoly_zero_coeff,
      cellLagrangePoly_zero_eq_one, unitIntervalMesh_meshWidth, glRefWeights_apply,
      Quadrature.gaussLegendreUnitRule_zero_weights_zero, unitIntervalMesh_cellNodes_zero]
    simp_rw [Polynomial.eval_zero, Polynomial.eval_one]
    exact paperEq69_scalar_integral_vs_midpoint.2.2

/-- Higher-order strictly positive NDG2 (`k = 1`) counterexample on `UniformMesh 1` (`[0, 1]`):
even with `1 ≤ k`, strictly positive `ε(x) = 1 > 0`, and strictly positive smooth
`M(x) = 1 + (x - 1 / 2) ^ 4 > 0`, there exists a node `p : Fin 2` where the exact `L^2(I_0)`
collision inner product differs from `(h_x * w_p / ε(x^0_p)) * (M(x^0_p) - C^0_p)`. -/
theorem exists_paperEq69_ndg2_pos_ne :
    ∃ (m : UniformMesh 1) (i : Fin 1) (p : Fin (1 + 1)) (ε M : ℝ → ℝ) (c : Fin (1 + 1) → ℝ),
      (∀ x, 0 < ε x) ∧ (∀ x, 0 < M x) ∧
      (∫ x in (m.cellLeft i)..(m.cellRight i),
        ((M x - (m.dgCellPoly 1 i c).eval x) / ε x) * (m.cellLagrangePoly 1 i p).eval x) ≠
        (m.meshWidth * glRefWeights 1 p / ε (m.cellNodes 1 i p)) *
          (M (m.cellNodes 1 i p) - c p) := by
  let m := unitIntervalMesh
  let M : ℝ → ℝ := fun x ↦ 1 + (x - 1 / 2) ^ 4
  by_contra hAll; push Not at hAll
  have hEq : ∀ p : Fin 2, (∫ x in (0 : ℝ)..1, M x * (m.cellLagrangePoly 1 0 p).eval x) =
      glRefWeights 1 p * M (m.cellNodes 1 0 p) := fun p ↦ by
    have hp := hAll m 0 p (fun _ ↦ 1) M (fun _ ↦ 0) (fun _ ↦ one_pos) (fun x ↦ by positivity)
    rw [unitIntervalMesh_cellLeft_zero, unitIntervalMesh_cellRight_zero, dgCellPoly_zero_coeff,
      unitIntervalMesh_meshWidth] at hp
    simpa [one_mul, div_one, sub_zero] using hp
  have hcontM : Continuous M := by fun_prop
  have hL : ∑ p : Fin 2, (∫ x in (0 : ℝ)..1, M x * (m.cellLagrangePoly 1 0 p).eval x) =
      81 / 80 := by
    have hpart : (fun x : ℝ ↦ ∑ p : Fin 2, M x * (m.cellLagrangePoly 1 0 p).eval x) = M := by
      ext x; rw [← Finset.mul_sum, m.sum_cellLagrangePoly_eval_eq_one, mul_one]
    have hintSum : (∫ x in (0 : ℝ)..1, ∑ p : Fin 2, M x * (m.cellLagrangePoly 1 0 p).eval x) =
        ∑ p : Fin 2, (∫ x in (0 : ℝ)..1, M x * (m.cellLagrangePoly 1 0 p).eval x) :=
      intervalIntegral.integral_finsetSum fun p _ ↦
        (hcontM.mul (poly_continuous_eval (m.cellLagrangePoly 1 0 p))).intervalIntegrable 0 1
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ y + (y - 1 / 2) ^ 5 / 5) (M x) x := fun x _ ↦ by
      have hd2 : HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) ^ 5 / 5) ((x - 1 / 2) ^ 4) x := by
        convert (((hasDerivAt_id' x).sub_const (1 / 2)).pow 5).div_const 5 using 1; norm_num
      exact (hasDerivAt_id' x).add hd2
    rw [← hintSum, hpart, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcontM.intervalIntegrable 0 1)]; norm_num
  have hR : ∑ p : Fin 2, glRefWeights 1 p * M (m.cellNodes 1 0 p) = 145 / 144 := by
    have hcenter : m.cellCenter 0 = 1 / 2 := by simp [m, UniformMesh.cellCenter_apply]
    have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpow0 : (m.cellNodes 1 0 0 - 1 / 2) ^ 4 = 1 / 144 := by
      rw [m.cellNodes_eq_center_add, hcenter, unitIntervalMesh_meshWidth, one_mul,
        add_sub_cancel_left, glRefNodes_apply, Quadrature.gaussLegendreUnitNodes_one_zero]
      have h0 : ((Real.sqrt 3 - 1) / (2 * Real.sqrt 3) - 1 / 2) ^ 2 =
          1 / (4 * Real.sqrt 3 ^ 2) := by field_simp [hs]; ring
      calc _ = (((Real.sqrt 3 - 1) / (2 * Real.sqrt 3) - 1 / 2) ^ 2) ^ 2 := by ring
        _ = 1 / 144 := by rw [h0, hsq3]; norm_num
    have hpow1 : (m.cellNodes 1 0 1 - 1 / 2) ^ 4 = 1 / 144 := by
      rw [m.cellNodes_eq_center_add, hcenter, unitIntervalMesh_meshWidth, one_mul,
        add_sub_cancel_left, glRefNodes_apply, Quadrature.gaussLegendreUnitNodes_one_one]
      have h1 : ((Real.sqrt 3 + 1) / (2 * Real.sqrt 3) - 1 / 2) ^ 2 =
          1 / (4 * Real.sqrt 3 ^ 2) := by field_simp [hs]; ring
      calc _ = (((Real.sqrt 3 + 1) / (2 * Real.sqrt 3) - 1 / 2) ^ 2) ^ 2 := by ring
        _ = 1 / 144 := by rw [h1, hsq3]; norm_num
    rw [Fin.sum_univ_two, glRefWeights_apply, glRefWeights_apply,
      Quadrature.gaussLegendreUnitRule_one_weights_zero,
      Quadrature.gaussLegendreUnitRule_one_weights_one]
    dsimp only [M]; rw [hpow0, hpow1]; norm_num
  have hsumEq : (81 : ℝ) / 80 = 145 / 144 := by
    rw [← hL, ← hR]; exact Finset.sum_congr rfl fun p _ ↦ hEq p
  norm_num at hsumEq

/-- **Repaired collision inner-product identity**: `UniformMesh.collisionQuadratureInner` equals
`(h_x * w_p / ε(x^i_p)) * (M(x^i_p) - c_p)` identically, and agrees with the exact `L^2(I_i)`
collision inner product whenever `(M(x) - f_h(x)) / ε(x)` coincides on `I_i` with a polynomial of
degree at most `k + 1`. -/
theorem collisionInner_repaired_exact_of_poly {nx : ℕ} (m : UniformMesh nx) (k : ℕ) (i : Fin nx)
    (p : Fin (k + 1)) (ε M : ℝ → ℝ) (c : Fin (k + 1) → ℝ) {P : ℝ[X]}
    (hP : P.natDegree ≤ k + 1)
    (hEq : ∀ x ∈ Set.Icc (m.cellLeft i) (m.cellRight i),
      (M x - (m.dgCellPoly k i c).eval x) / ε x = P.eval x) :
    m.collisionQuadratureInner k i p ε M c =
        (m.meshWidth * glRefWeights k p / ε (m.cellNodes k i p)) *
          (M (m.cellNodes k i p) - c p) ∧
      (∫ x in (m.cellLeft i)..(m.cellRight i),
          ((M x - (m.dgCellPoly k i c).eval x) / ε x) * (m.cellLagrangePoly k i p).eval x) =
        m.collisionQuadratureInner k i p ε M c ∧
      (∫ x in (m.cellLeft i)..(m.cellRight i),
          ((M x - (m.dgCellPoly k i c).eval x) / ε x) * (m.cellLagrangePoly k i p).eval x) =
        (m.meshWidth * glRefWeights k p / ε (m.cellNodes k i p)) *
          (M (m.cellNodes k i p) - c p) := by
  have hquad := m.collisionQuadratureInner_eq k i p ε M c
  have hexact := (m.collisionInner_eq_of_poly k i p ε M c hP hEq).symm
  exact ⟨hquad, hexact, hexact.trans hquad⟩

/-! ### 3. Fixed-Node Index Discrepancy in Moment Interpolant and Moment Fluxes -/

/-- Moment polynomial on cell `I_i` using a fixed nodal value `u p` across every basis
polynomial `L^i_q` instead of indexing the coefficients by `q`. -/
noncomputable def paperEq170MomentPolyFixedP {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (p : Fin (k + 1)) (u : Fin (k + 1) → ℝ) : ℝ[X] :=
  ∑ q : Fin (k + 1), Polynomial.C (u p) * m.cellLagrangePoly k i q

/-- Unfolding identity for `paperEq170MomentPolyFixedP`. -/
theorem paperEq170MomentPolyFixedP_def {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (p : Fin (k + 1)) :
    paperEq170MomentPolyFixedP m k i p = fun u ↦
      ∑ q : Fin (k + 1), Polynomial.C (u p) * m.cellLagrangePoly k i q := by rfl

/-- Evaluation identity for `paperEq170MomentPolyFixedP`. -/
@[simp, grind =]
theorem paperEq170MomentPolyFixedP_apply {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (p : Fin (k + 1)) (u : Fin (k + 1) → ℝ) :
    paperEq170MomentPolyFixedP m k i p u =
      ∑ q : Fin (k + 1), Polynomial.C (u p) * m.cellLagrangePoly k i q := by rfl

/-- Summing fixed `u p` against the partition of unity `{L^i_q}` collapses
`paperEq170MomentPolyFixedP` to the constant value `u p` at every point `x`. -/
theorem paperEq170MomentPolyFixedP_eval {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (p : Fin (k + 1)) (u : Fin (k + 1) → ℝ) (x : ℝ) :
    (paperEq170MomentPolyFixedP m k i p u).eval x = u p := by
  rw [paperEq170MomentPolyFixedP_apply]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [← Finset.mul_sum, m.sum_cellLagrangePoly_eval_eq_one, mul_one]

/-- Whenever `u r ≠ u p`, `paperEq170MomentPolyFixedP` fails nodal interpolation at `x^i_r`,
whereas `UniformMesh.dgCellPoly` interpolates every node `x^i_r`. -/
theorem paperEq170MomentPolyFixedP_eval_node_ne {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (i : Fin nx) (p r : Fin (k + 1)) (u : Fin (k + 1) → ℝ) (hur : u r ≠ u p) :
    (paperEq170MomentPolyFixedP m k i p u).eval (m.cellNodes k i r) ≠ u r ∧
      (m.dgCellPoly k i u).eval (m.cellNodes k i r) = u r :=
  ⟨by rw [paperEq170MomentPolyFixedP_eval]; exact hur.symm, m.dgCellPoly_eval_node k i u r⟩

/-- Concrete NDG2 (`k = 1`) witness on `ndg2WitnessMesh`: `paperEq170MomentPolyFixedP` at
`p = 0` collapses identically to `1` and misses `u 1 = 3`, whereas `dgCellPoly` interpolates both
nodes. -/
theorem exists_paperEq170_fixedP_interp_ne :
    let u : Fin 2 → ℝ := ![1, 3]
    u 1 ≠ u 0 ∧
      (∀ x : ℝ, (paperEq170MomentPolyFixedP ndg2WitnessMesh 1 0 0 u).eval x = 1) ∧
      (paperEq170MomentPolyFixedP ndg2WitnessMesh 1 0 0 u).eval
        (ndg2WitnessMesh.cellNodes 1 0 1) ≠ u 1 ∧
      (∀ r : Fin 2, (ndg2WitnessMesh.dgCellPoly 1 0 u).eval
        (ndg2WitnessMesh.cellNodes 1 0 r) = u r) := by
  intro u
  have hne : u 1 ≠ u 0 := by norm_num [u]
  refine ⟨hne,
    fun x ↦ paperEq170MomentPolyFixedP_eval ndg2WitnessMesh 1 0 0 u x,
    (paperEq170MomentPolyFixedP_eval_node_ne ndg2WitnessMesh 1 0 0 1 u hne).1,
    fun r ↦ ndg2WitnessMesh.dgCellPoly_eval_node 1 0 u r⟩

/-- Literal fixed-`p` positive upwind moment flux operator where every term in the `q`-sum
evaluates `FPos` at fixed node `p` instead of the summation index `q`. -/
noncomputable def paperEq189MomentPosFluxFixedP {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (p : Fin (k + 1)) (i : Fin nx) (FPos : Fin nx → Fin (k + 1) → Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  fun comp ↦ -(1 / (m.meshWidth * glRefWeights k p)) *
    ∑ q : Fin (k + 1),
      (FPos i p comp * (refLagrangePoly k q).eval (1 / 2) *
          (refLagrangePoly k p).eval (1 / 2) -
        FPos (m.prevCell i) p comp * (refLagrangePoly k q).eval (1 / 2) *
          (refLagrangePoly k p).eval (-1 / 2) -
        FPos i p comp * glRefWeights k q * diffMatrix1D (glRefNodes k) q p)

/-- Unfolding identity for `paperEq189MomentPosFluxFixedP`. -/
theorem paperEq189MomentPosFluxFixedP_def {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (p : Fin (k + 1)) (i : Fin nx) :
    paperEq189MomentPosFluxFixedP m k p i = fun FPos comp ↦
      -(1 / (m.meshWidth * glRefWeights k p)) *
        ∑ q : Fin (k + 1),
          (FPos i p comp * (refLagrangePoly k q).eval (1 / 2) *
              (refLagrangePoly k p).eval (1 / 2) -
            FPos (m.prevCell i) p comp * (refLagrangePoly k q).eval (1 / 2) *
              (refLagrangePoly k p).eval (-1 / 2) -
            FPos i p comp * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) := by rfl

/-- Evaluation identity for `paperEq189MomentPosFluxFixedP`. -/
@[simp, grind =]
theorem paperEq189MomentPosFluxFixedP_apply {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (p : Fin (k + 1)) (i : Fin nx) (FPos : Fin nx → Fin (k + 1) → Fin 4 → ℝ) (comp : Fin 4) :
    paperEq189MomentPosFluxFixedP m k p i FPos comp =
      -(1 / (m.meshWidth * glRefWeights k p)) *
        ∑ q : Fin (k + 1),
          (FPos i p comp * (refLagrangePoly k q).eval (1 / 2) *
              (refLagrangePoly k p).eval (1 / 2) -
            FPos (m.prevCell i) p comp * (refLagrangePoly k q).eval (1 / 2) *
              (refLagrangePoly k p).eval (-1 / 2) -
            FPos i p comp * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) := by rfl

/-- Collapsing identity for `paperEq189MomentPosFluxFixedP`: factoring the `q`-independent
fluxes out of the sum reduces the operator to an interface difference at `p`. -/
theorem paperEq189MomentPosFluxFixedP_eq_collapsed {nx : ℕ} (m : UniformMesh nx) (k : ℕ)
    (p : Fin (k + 1)) (i : Fin nx) (FPos : Fin nx → Fin (k + 1) → Fin 4 → ℝ)
    (comp : Fin 4) :
    paperEq189MomentPosFluxFixedP m k p i FPos comp =
      -(1 / (m.meshWidth * glRefWeights k p)) *
        ((FPos i p comp - FPos (m.prevCell i) p comp) *
          (refLagrangePoly k p).eval (-1 / 2)) := by
  rw [paperEq189MomentPosFluxFixedP_apply]
  congr 1
  simp_rw [Finset.sum_sub_distrib]
  have h1 : (∑ q : Fin (k + 1),
      FPos i p comp * (refLagrangePoly k q).eval (1 / 2) *
        (refLagrangePoly k p).eval (1 / 2)) =
      FPos i p comp * (refLagrangePoly k p).eval (1 / 2) := by
    have hf : ∀ q : Fin (k + 1),
        FPos i p comp * (refLagrangePoly k q).eval (1 / 2) *
          (refLagrangePoly k p).eval (1 / 2) =
          (FPos i p comp * (refLagrangePoly k p).eval (1 / 2)) *
            (refLagrangePoly k q).eval (1 / 2) := fun _ ↦ by ring
    simp_rw [hf, ← Finset.mul_sum, sum_refLagrangePoly_eval_eq_one, mul_one]
  have h2 : (∑ q : Fin (k + 1),
      FPos (m.prevCell i) p comp * (refLagrangePoly k q).eval (1 / 2) *
        (refLagrangePoly k p).eval (-1 / 2)) =
      FPos (m.prevCell i) p comp * (refLagrangePoly k p).eval (-1 / 2) := by
    have hf : ∀ q : Fin (k + 1),
        FPos (m.prevCell i) p comp * (refLagrangePoly k q).eval (1 / 2) *
          (refLagrangePoly k p).eval (-1 / 2) =
          (FPos (m.prevCell i) p comp * (refLagrangePoly k p).eval (-1 / 2)) *
            (refLagrangePoly k q).eval (1 / 2) := fun _ ↦ by ring
    simp_rw [hf, ← Finset.mul_sum, sum_refLagrangePoly_eval_eq_one, mul_one]
  have h3 : (∑ q : Fin (k + 1),
      FPos i p comp * glRefWeights k q * diffMatrix1D (glRefNodes k) q p) =
      FPos i p comp *
        ((refLagrangePoly k p).eval (1 / 2) - (refLagrangePoly k p).eval (-1 / 2)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum,
      NumericalAnalysis.DiscontinuousGalerkin.diffMatrix1D_apply, ← refLagrangePoly_apply,
      sum_glRefWeights_mul_deriv_eq]
  rw [h1, h2, h3]; ring

private lemma glRefNodes_one_zero_val : glRefNodes 1 0 = -1 / (2 * Real.sqrt 3) := by
  rw [glRefNodes_apply, Quadrature.gaussLegendreUnitNodes_one_zero]
  have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hsqrt]; ring

private lemma glRefNodes_one_one_val : glRefNodes 1 1 = 1 / (2 * Real.sqrt 3) := by
  rw [glRefNodes_apply, Quadrature.gaussLegendreUnitNodes_one_one]
  have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hsqrt]; ring

private lemma refLagrangePoly_one_zero_eq :
    refLagrangePoly 1 0 = Polynomial.C (1 / 2) - Polynomial.C (Real.sqrt 3) * Polynomial.X := by
  let P : ℝ[X] := Polynomial.C (1 / 2) - Polynomial.C (Real.sqrt 3) * Polynomial.X
  have hdeg : P.natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1))
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hnode : ∀ r : Fin 2,
      (refLagrangePoly 1 0).eval (glRefNodes 1 r) = P.eval (glRefNodes 1 r) := by
    intro r
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) r with rfl | rfl
    · rw [refLagrangePoly_eval_node, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        glRefNodes_one_zero_val]
      have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsqrt]; ring
    · rw [refLagrangePoly_eval_node, ite_eq_right_iff.mpr (by decide)]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        glRefNodes_one_one_val]
      have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsqrt]; ring
  exact Polynomial.funext fun x ↦ by
    rw [← Lagrange.nodalReconstruct_eval_poly (injective_glRefNodes 1)
        (natDegree_refLagrangePoly_le 1 0) x,
      ← Lagrange.nodalReconstruct_eval_poly (injective_glRefNodes 1) hdeg x]
    simp_rw [hnode]

private lemma refLagrangePoly_one_one_eq :
    refLagrangePoly 1 1 = Polynomial.C (1 / 2) + Polynomial.C (Real.sqrt 3) * Polynomial.X := by
  let P : ℝ[X] := Polynomial.C (1 / 2) + Polynomial.C (Real.sqrt 3) * Polynomial.X
  have hdeg : P.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1))
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hnode : ∀ r : Fin 2,
      (refLagrangePoly 1 1).eval (glRefNodes 1 r) = P.eval (glRefNodes 1 r) := by
    intro r
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) r with rfl | rfl
    · rw [refLagrangePoly_eval_node, ite_eq_right_iff.mpr (by decide)]
      simp only [P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        glRefNodes_one_zero_val]
      have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsqrt]; ring
    · rw [refLagrangePoly_eval_node, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      simp only [P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        glRefNodes_one_one_val]
      have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsqrt]; ring
  exact Polynomial.funext fun x ↦ by
    rw [← Lagrange.nodalReconstruct_eval_poly (injective_glRefNodes 1)
        (natDegree_refLagrangePoly_le 1 1) x,
      ← Lagrange.nodalReconstruct_eval_poly (injective_glRefNodes 1) hdeg x]
    simp_rw [hnode]

private lemma refLagrangePoly_one_zero_eval_half :
    (refLagrangePoly 1 0).eval (1 / 2) = (1 - Real.sqrt 3) / 2 := by
  rw [refLagrangePoly_one_zero_eq]; simp; ring

private lemma refLagrangePoly_one_zero_eval_neg_half :
    (refLagrangePoly 1 0).eval (-1 / 2) = (1 + Real.sqrt 3) / 2 := by
  rw [refLagrangePoly_one_zero_eq]; simp; ring

private lemma refLagrangePoly_one_one_eval_half :
    (refLagrangePoly 1 1).eval (1 / 2) = (1 + Real.sqrt 3) / 2 := by
  rw [refLagrangePoly_one_one_eq]; simp; ring

private lemma refLagrangePoly_one_one_eval_neg_half :
    (refLagrangePoly 1 1).eval (-1 / 2) = (1 - Real.sqrt 3) / 2 := by
  rw [refLagrangePoly_one_one_eq]; simp; ring

private lemma diffMatrix1D_one_one_zero :
    diffMatrix1D (glRefNodes 1) 1 0 = -Real.sqrt 3 := by
  rw [diffMatrix1D_apply, ← refLagrangePoly_apply, refLagrangePoly_one_zero_eq]
  simp

/-- Counterexample on `ndg2WitnessMesh` (`k = 1`, `N_x = 4`, `N_v = 2`, `vx = vy = ![-1, 1]`):
for a non-constant nodal state `C` (`C i 0 ≠ C i 1`), `paperEq189MomentPosFluxFixedP` vanishes
identically at cell `0`, node `0`, whereas `discreteMoments` of `nodalUpwindPosFlux` equals
`6 / π ≠ 0`. In contrast, `UniformMesh.momentUpwindPosFlux` commutes identically with
`discreteMoments`. -/
theorem exists_paperEq189_moment_commutation_ne :
    let vx : Fin 2 → ℝ := ![-1, 1]
    let vy : Fin 2 → ℝ := ![-1, 1]
    let C : Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ q ↦ if q = 0 then 0 else 1
    let FPos : Fin 4 → Fin 2 → Fin 4 → ℝ := fun j q ↦ momentPosFluxMatrix 1 vx vy (C j q)
    (∀ i : Fin 4, C i 0 ≠ C i 1) ∧
      paperEq189MomentPosFluxFixedP ndg2WitnessMesh 1 0 0 FPos 0 = 0 ∧
      discreteMoments 1 vx vy (ndg2WitnessMesh.nodalUpwindPosFlux 1 vx 0 0 C) 0 =
        6 / Real.pi ∧
      paperEq189MomentPosFluxFixedP ndg2WitnessMesh 1 0 0 FPos ≠
        discreteMoments 1 vx vy (ndg2WitnessMesh.nodalUpwindPosFlux 1 vx 0 0 C) ∧
      ndg2WitnessMesh.momentUpwindPosFlux 1 0 0 FPos =
        discreteMoments 1 vx vy (ndg2WitnessMesh.nodalUpwindPosFlux 1 vx 0 0 C) := by
  intro vx vy C FPos
  have hC_ne : ∀ i : Fin 4, C i 0 ≠ C i 1 := fun i h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [C] at h00
  have hfixed : paperEq189MomentPosFluxFixedP ndg2WitnessMesh 1 0 0 FPos 0 = 0 := by
    rw [paperEq189MomentPosFluxFixedP_eq_collapsed]
    have hprev : FPos (ndg2WitnessMesh.prevCell 0) 0 0 = FPos 0 0 0 := rfl
    rw [hprev, sub_self, zero_mul, mul_zero]
  have hF0 : ∀ j : Fin 4, FPos j 0 0 = 0 := fun j ↦ by
    simp [FPos, momentPosFluxMatrix_apply, discreteMoments_apply_zero, gridDoubleIntegral_def, C]
  have hF1 : ∀ j : Fin 4, FPos j 1 0 = 1 := fun j ↦ by
    simp [FPos, momentPosFluxMatrix_apply, discreteMoments_apply_zero, gridDoubleIntegral_def,
      Fin.sum_univ_two, vx, C]
  have htrue : discreteMoments 1 vx vy (ndg2WitnessMesh.nodalUpwindPosFlux 1 vx 0 0 C) 0 =
      6 / Real.pi := by
    rw [ndg2WitnessMesh.discreteMoments_nodalUpwindPosFlux_eq]
    change ndg2WitnessMesh.momentUpwindPosFlux 1 0 0 FPos 0 = 6 / Real.pi
    rw [UniformMesh.momentUpwindPosFlux_apply, Fin.sum_univ_two]
    simp_rw [hF0, hF1]
    rw [ndg2WitnessMesh_meshWidth,
      show glRefWeights 1 0 = 1 / 2 from
        (glRefWeights_apply 1 0).trans Quadrature.gaussLegendreUnitRule_one_weights_zero,
      show glRefWeights 1 1 = 1 / 2 from
        (glRefWeights_apply 1 1).trans Quadrature.gaussLegendreUnitRule_one_weights_one,
      refLagrangePoly_one_zero_eval_half, refLagrangePoly_one_zero_eval_neg_half,
      refLagrangePoly_one_one_eval_half, diffMatrix1D_one_one_zero]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc -(1 / (Real.pi / 2 * (1 / 2))) *
          ((0 * ((1 - Real.sqrt 3) / 2) * ((1 - Real.sqrt 3) / 2) -
            0 * ((1 - Real.sqrt 3) / 2) * ((1 + Real.sqrt 3) / 2) -
            0 * (1 / 2) * diffMatrix1D (glRefNodes 1) 0 0) +
          (1 * ((1 + Real.sqrt 3) / 2) * ((1 - Real.sqrt 3) / 2) -
            1 * ((1 + Real.sqrt 3) / 2) * ((1 + Real.sqrt 3) / 2) -
            1 * (1 / 2) * (-Real.sqrt 3)))
        = -(4 / Real.pi) * (-(Real.sqrt 3 ^ 2 / 2)) := by ring
      _ = 6 / Real.pi := by rw [hsq3]; field_simp [hpi]; ring
  have hne : paperEq189MomentPosFluxFixedP ndg2WitnessMesh 1 0 0 FPos ≠
      discreteMoments 1 vx vy (ndg2WitnessMesh.nodalUpwindPosFlux 1 vx 0 0 C) := by
    intro h
    have h0 := congrFun h 0
    rw [hfixed, htrue] at h0
    have h6 : (6 : ℝ) / Real.pi ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
    exact h6 h0.symm
  exact ⟨hC_ne, hfixed, htrue, hne,
    (ndg2WitnessMesh.discreteMoments_nodalUpwindPosFlux_eq 1 1 vx vy 0 0 C).symm⟩

/-- Cellwise flux-balance counterexample on `ndg2WitnessMesh`: when `C` jumps across cell
interfaces, the mass-weighted cell sum of `paperEq189MomentPosFluxFixedP` evaluates to
`-(1 - √3) / 2`, failing to equal the true cellwise upwind boundary flux balance
`-(1 + √3) / 2` satisfied by `UniformMesh.momentUpwindPosFlux` (and
`sum_mass_smul_momentUpwindFlux_periodic`). -/
theorem exists_paperEq189_cell_balance_ne :
    let vx : Fin 2 → ℝ := ![-1, 1]
    let vy : Fin 2 → ℝ := ![-1, 1]
    let C : Fin 4 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun i q ↦ if i = 0 ∧ q = 1 then 1 else 0
    let FPos : Fin 4 → Fin 2 → Fin 4 → ℝ := fun j q ↦ momentPosFluxMatrix 1 vx vy (C j q)
    C 0 0 ≠ C 0 1 ∧
      (∑ p : Fin 2, ndg2WitnessMesh.dgMassEntry 1 0 p p *
        paperEq189MomentPosFluxFixedP ndg2WitnessMesh 1 p 0 FPos 0) = -(1 - Real.sqrt 3) / 2 ∧
      (∑ p : Fin 2, ndg2WitnessMesh.dgMassEntry 1 0 p p *
        ndg2WitnessMesh.momentUpwindPosFlux 1 p 0 FPos 0) = -(1 + Real.sqrt 3) / 2 ∧
      (∑ p : Fin 2, ndg2WitnessMesh.dgMassEntry 1 0 p p *
        paperEq189MomentPosFluxFixedP ndg2WitnessMesh 1 p 0 FPos 0) ≠
      (∑ p : Fin 2, ndg2WitnessMesh.dgMassEntry 1 0 p p *
        ndg2WitnessMesh.momentUpwindPosFlux 1 p 0 FPos 0) := by
  intro vx vy C FPos
  have hC_ne : C 0 0 ≠ C 0 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [C] at h00
  have hF00 : FPos 0 0 0 = 0 := by
    simp [FPos, momentPosFluxMatrix_apply, discreteMoments_apply_zero, gridDoubleIntegral_def, C]
  have hF01 : FPos 0 1 0 = 1 := by
    simp [FPos, momentPosFluxMatrix_apply, discreteMoments_apply_zero, gridDoubleIntegral_def,
      Fin.sum_univ_two, vx, C]
  have hprev : ndg2WitnessMesh.prevCell 0 = 3 := by
    rw [ndg2WitnessMesh.prevCell_eq_sub_one]; decide
  have hF30 : FPos (ndg2WitnessMesh.prevCell 0) 0 0 = 0 := by
    rw [hprev]
    simp [FPos, momentPosFluxMatrix_apply, discreteMoments_apply_zero, gridDoubleIntegral_def, C]
  have hF31 : FPos (ndg2WitnessMesh.prevCell 0) 1 0 = 0 := by
    rw [hprev]
    simp [FPos, momentPosFluxMatrix_apply, discreteMoments_apply_zero, gridDoubleIntegral_def, C]
  have hfixed_sum :
      (∑ p : Fin 2, ndg2WitnessMesh.dgMassEntry 1 0 p p *
        paperEq189MomentPosFluxFixedP ndg2WitnessMesh 1 p 0 FPos 0) = -(1 - Real.sqrt 3) / 2 := by
    have hterm : ∀ p : Fin 2,
        ndg2WitnessMesh.dgMassEntry 1 0 p p *
          paperEq189MomentPosFluxFixedP ndg2WitnessMesh 1 p 0 FPos 0 =
        -((FPos 0 p 0 - FPos (ndg2WitnessMesh.prevCell 0) p 0) *
          (refLagrangePoly 1 p).eval (-1 / 2)) := fun p ↦ by
      have hmpos : ndg2WitnessMesh.meshWidth * glRefWeights 1 p ≠ 0 :=
        mul_ne_zero ndg2WitnessMesh.meshWidth_ne_zero (glRefWeights_ne_zero 1 p)
      rw [ndg2WitnessMesh.dgMassEntry_diag, paperEq189MomentPosFluxFixedP_eq_collapsed,
        ← mul_assoc, mul_neg, mul_one_div, div_self hmpos, neg_one_mul]
    simp_rw [hterm]
    rw [Fin.sum_univ_two, hF00, hF30, hF01, hF31, refLagrangePoly_one_one_eval_neg_half]
    ring
  have htrue_sum :
      (∑ p : Fin 2, ndg2WitnessMesh.dgMassEntry 1 0 p p *
        ndg2WitnessMesh.momentUpwindPosFlux 1 p 0 FPos 0) = -(1 + Real.sqrt 3) / 2 := by
    simp_rw [ndg2WitnessMesh.momentUpwindPosFlux_eq_upwindPosFluxScalar,
      ndg2WitnessMesh.sum_mass_mul_upwindPosFluxScalar, max_eq_left zero_le_one]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hF00, hF30, hF01, hF31,
      refLagrangePoly_one_one_eval_half]
    ring
  have hne : (-(1 - Real.sqrt 3) / 2 : ℝ) ≠ -(1 + Real.sqrt 3) / 2 := by
    have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    intro h
    exact hsqrt (by linarith)
  exact ⟨hC_ne, hfixed_sum, htrue_sum, by rw [hfixed_sum, htrue_sum]; exact hne⟩

/-! ### 4. Uncorrected Kinetic Temperature `2T` vs. `2T_M` in QCM Gaussian Factors -/

/-- Literal QCM discrete Maxwellian matrix using kinetic temperature `T` in the Gaussian
exponents `exp(-(v - u_M)^2 / (2 * T))` while using `n_M / (2 * π * T_M)` in the scalar
normalization factor. -/
noncomputable def paperEq299QCMMaxwellian {nv : ℕ} (vx vy : Fin nv → ℝ)
    (T nM uxM uyM TM : ℝ) : Matrix (Fin nv) (Fin nv) ℝ :=
  qcmNormalization nM TM • Matrix.vecMulVec (qcmFactorX vx uxM T) (qcmFactorY vy uyM T)

/-- Unfolding identity for `paperEq299QCMMaxwellian`. -/
theorem paperEq299QCMMaxwellian_def {nv : ℕ} (vx vy : Fin nv → ℝ) (T nM uxM uyM TM : ℝ) :
    paperEq299QCMMaxwellian vx vy T nM uxM uyM TM =
      qcmNormalization nM TM • Matrix.vecMulVec (qcmFactorX vx uxM T) (qcmFactorY vy uyM T) := by
  rfl

/-- Entrywise evaluation of `paperEq299QCMMaxwellian`. -/
@[simp, grind =]
theorem paperEq299QCMMaxwellian_apply {nv : ℕ} (vx vy : Fin nv → ℝ)
    (T nM uxM uyM TM : ℝ) (m n : Fin nv) :
    paperEq299QCMMaxwellian vx vy T nM uxM uyM TM m n =
      qcmNormalization nM TM * (qcmFactorX vx uxM T m * qcmFactorY vy uyM T n) := by
  simp [paperEq299QCMMaxwellian_def, Matrix.vecMulVec_apply]

/-- Four-component nonlinear QCM residual evaluated with `paperEq299QCMMaxwellian`. -/
noncomputable def paperEq299QCMResidual {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (U : Fin 4 → ℝ) (T nM uxM uyM TM : ℝ) : Fin 4 → ℝ :=
  U - discreteMoments hv vx vy (paperEq299QCMMaxwellian vx vy T nM uxM uyM TM)

/-- Unfolding identity for `paperEq299QCMResidual`. -/
theorem paperEq299QCMResidual_def {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (U : Fin 4 → ℝ) (T nM uxM uyM TM : ℝ) :
    paperEq299QCMResidual hv vx vy U T nM uxM uyM TM =
      U - discreteMoments hv vx vy (paperEq299QCMMaxwellian vx vy T nM uxM uyM TM) := by rfl

/-- Componentwise evaluation of `paperEq299QCMResidual`. -/
@[simp, grind =]
theorem paperEq299QCMResidual_apply {nv : ℕ} (hv : ℝ) (vx vy : Fin nv → ℝ)
    (U : Fin 4 → ℝ) (T nM uxM uyM TM : ℝ) (j : Fin 4) :
    paperEq299QCMResidual hv vx vy U T nM uxM uyM TM j =
      U j - discreteMoments hv vx vy (paperEq299QCMMaxwellian vx vy T nM uxM uyM TM) j := by rfl

private lemma paperEq299QCMMaxwellian_mass_zero_drift (T nM TM : ℝ) :
    let vx : Fin 3 → ℝ := ![-1, 0, 1]
    let vy : Fin 3 → ℝ := ![-1, 0, 1]
    let α : ℝ := Real.exp (-1 / (2 * T))
    discreteMoments 1 vx vy (paperEq299QCMMaxwellian vx vy T nM 0 0 TM) 0 =
      qcmNormalization nM TM * (1 + 2 * α) ^ 2 := by
  intro vx vy α
  have hx0 : qcmFactorX vx 0 T 0 = α := by rw [qcmFactorX_apply]; simp [vx, α]
  have hx1 : qcmFactorX vx 0 T 1 = 1 := by rw [qcmFactorX_apply]; simp [vx]
  have hx2 : qcmFactorX vx 0 T 2 = α := by rw [qcmFactorX_apply]; simp [vx, α]
  have hy0 : qcmFactorY vy 0 T 0 = α := by rw [qcmFactorY_apply]; simp [vy, α]
  have hy1 : qcmFactorY vy 0 T 1 = 1 := by rw [qcmFactorY_apply]; simp [vy]
  have hy2 : qcmFactorY vy 0 T 2 = α := by rw [qcmFactorY_apply]; simp [vy, α]
  simp only [discreteMoments_apply_zero, gridDoubleIntegral_def, one_pow, one_mul,
    Fin.sum_univ_three, paperEq299QCMMaxwellian_apply, hx0, hx1, hx2, hy0, hy1, hy2]
  ring

private lemma paperEq299QCMMaxwellian_energy_zero_drift (T nM TM : ℝ) :
    let vx : Fin 3 → ℝ := ![-1, 0, 1]
    let vy : Fin 3 → ℝ := ![-1, 0, 1]
    let α : ℝ := Real.exp (-1 / (2 * T))
    discreteMoments 1 vx vy (paperEq299QCMMaxwellian vx vy T nM 0 0 TM) 3 =
      qcmNormalization nM TM * (2 * α * (1 + 2 * α)) := by
  intro vx vy α
  have hx0 : qcmFactorX vx 0 T 0 = α := by rw [qcmFactorX_apply]; simp [vx, α]
  have hx1 : qcmFactorX vx 0 T 1 = 1 := by rw [qcmFactorX_apply]; simp [vx]
  have hx2 : qcmFactorX vx 0 T 2 = α := by rw [qcmFactorX_apply]; simp [vx, α]
  have hy0 : qcmFactorY vy 0 T 0 = α := by rw [qcmFactorY_apply]; simp [vy, α]
  have hy1 : qcmFactorY vy 0 T 1 = 1 := by rw [qcmFactorY_apply]; simp [vy]
  have hy2 : qcmFactorY vy 0 T 2 = α := by rw [qcmFactorY_apply]; simp [vy, α]
  simp only [discreteMoments_apply_three, gridDoubleIntegral_def, one_pow, one_mul,
    Matrix.of_apply, Fin.sum_univ_three, paperEq299QCMMaxwellian_apply, hx0, hx1, hx2,
    hy0, hy1, hy2]
  norm_num [vx, vy]; ring

/-- On the `3 × 3` symmetric velocity grid `vx = vy = ![-1, 0, 1]` with `hv = 1` and zero drift
`u_M = (0, 0)`, holding kinetic temperature `T` fixed in the Gaussian factors locks the discrete
energy-to-mass ratio of `paperEq299QCMMaxwellian` to
`(2 * exp(-1 / (2 * T))) / (1 + 2 * exp(-1 / (2 * T)))` independently of `n_M ≠ 0` and
`T_M ≠ 0`. -/
theorem paperEq299QCMMaxwellian_energy_div_mass {T nM TM : ℝ}
    (hnM : nM ≠ 0) (hTM : TM ≠ 0) :
    discreteMoments 1 ![-1, 0, 1] ![-1, 0, 1]
        (paperEq299QCMMaxwellian ![-1, 0, 1] ![-1, 0, 1] T nM 0 0 TM) 3 /
      discreteMoments 1 ![-1, 0, 1] ![-1, 0, 1]
        (paperEq299QCMMaxwellian ![-1, 0, 1] ![-1, 0, 1] T nM 0 0 TM) 0 =
      (2 * Real.exp (-1 / (2 * T))) / (1 + 2 * Real.exp (-1 / (2 * T))) := by
  rw [paperEq299QCMMaxwellian_energy_zero_drift, paperEq299QCMMaxwellian_mass_zero_drift]
  have hc : qcmNormalization nM TM ≠ 0 := by
    rw [qcmNormalization_apply]
    exact div_ne_zero hnM (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hTM)
  have hα : 1 + 2 * Real.exp (-1 / (2 * T)) ≠ 0 := by positivity
  field_simp [hc, hα]

/-- Concrete `N_v = 3` non-equilibrium counterexample on `vx = vy = ![-1, 0, 1]`, `hv = 1`:
the strictly positive state `C = !![3, 2, 3; 2, 12, 2; 3, 2, 3]` has density `n = 32`, zero
drift `u = 0`, discrete energy `E = 16`, kinetic temperature `T = 1 / 2`, and is not a discrete
Maxwellian. Under the fixed-`2T` Gaussian exponents of `paperEq299QCMMaxwellian`, no choice of
`(n_M, u_{x,M}, u_{y,M}, T_M)` (and in particular no `(n_M, 0, 0, T_M)` with `T_M > 0`) makes
`paperEq299QCMResidual` vanish, whereas the repaired `qcmDiscreteMaxwellian` (using `2 * T_M` in
the Gaussian exponents) achieves exact `IsQCMCorrected` zero residual with `n_M > 0`, `T_M > 0`. -/
theorem exists_paperEq299_qcm_failure :
    let vx : Fin 3 → ℝ := ![-1, 0, 1]
    let vy : Fin 3 → ℝ := ![-1, 0, 1]
    let C : Matrix (Fin 3) (Fin 3) ℝ := !![3, 2, 3; 2, 12, 2; 3, 2, 3]
    let U : Fin 4 → ℝ := discreteMoments 1 vx vy C
    let T : ℝ := (1 / (2 * U 0)) *
      ∑ m : Fin 3, ∑ n : Fin 3, ((vx m) ^ 2 + (vy n) ^ 2) * C m n
    (∀ m n : Fin 3, 0 < C m n) ∧
      (∀ n' ux' uy' T' : ℝ, C ≠ qcmDiscreteMaxwellian vx vy n' ux' uy' T') ∧
      U = ![32, 0, 0, 16] ∧
      T = 1 / 2 ∧
      (∀ nM uxM uyM TM : ℝ, paperEq299QCMResidual 1 vx vy U T nM uxM uyM TM ≠ 0) ∧
      (∀ nM TM : ℝ, 0 < TM → paperEq299QCMResidual 1 vx vy U T nM 0 0 TM ≠ 0) ∧
      (∃ nM TM : ℝ, 0 < nM ∧ 0 < TM ∧ IsQCMCorrected 1 vx vy U nM 0 0 TM) := by
  intro vx vy C U T
  have hC_pos : ∀ m n : Fin 3, 0 < C m n := fun m n ↦ by
    fin_cases m <;> fin_cases n <;> norm_num [C]
  have hC_noneq : ∀ n' ux' uy' T' : ℝ, C ≠ qcmDiscreteMaxwellian vx vy n' ux' uy' T' := by
    intro n' ux' uy' T' hEq
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hEq
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) hEq
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) hEq
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 0) hEq
    simp only [qcmDiscreteMaxwellian_apply] at h00 h11 h01 h10
    have hLHS1 : C 0 0 * C 1 1 = 36 := by norm_num [C]
    have hLHS2 : C 0 1 * C 1 0 = 4 := by norm_num [C]
    have hdet : (36 : ℝ) = 4 := by
      calc (36 : ℝ) = C 0 0 * C 1 1 := hLHS1.symm
        _ = (qcmNormalization n' T' * (qcmFactorX vx ux' T' 0 * qcmFactorY vy uy' T' 0)) *
              (qcmNormalization n' T' * (qcmFactorX vx ux' T' 1 * qcmFactorY vy uy' T' 1)) := by
                rw [h00, h11]
        _ = (qcmNormalization n' T' * (qcmFactorX vx ux' T' 0 * qcmFactorY vy uy' T' 1)) *
              (qcmNormalization n' T' * (qcmFactorX vx ux' T' 1 * qcmFactorY vy uy' T' 0)) := by
                ring
        _ = C 0 1 * C 1 0 := by rw [← h01, ← h10]
        _ = 4 := hLHS2
    norm_num at hdet
  have hU0 : U 0 = 32 := by
    simp [U, discreteMoments_apply_zero, gridDoubleIntegral_def, Fin.sum_univ_three, C]
    norm_num
  have hU1 : U 1 = 0 := by
    simp [U, discreteMoments_apply_one, gridDoubleIntegral_def, Fin.sum_univ_three, vx, C]
    norm_num
  have hU2 : U 2 = 0 := by
    simp [U, discreteMoments_apply_two, gridDoubleIntegral_def, Fin.sum_univ_three, vy, C]
  have hU3 : U 3 = 16 := by
    simp [U, discreteMoments_apply_three, gridDoubleIntegral_def, Fin.sum_univ_three, vx, vy, C]
    norm_num
  have hU : U = ![32, 0, 0, 16] := by
    ext j; fin_cases j <;> simp [hU0, hU1, hU2, hU3]
  have hT : T = 1 / 2 := by
    have hsum : (∑ m : Fin 3, ∑ n : Fin 3, ((vx m) ^ 2 + (vy n) ^ 2) * C m n) = 32 := by
      simp [Fin.sum_univ_three, vx, vy, C]; norm_num
    rw [show T = (1 / (2 * U 0)) *
      ∑ m : Fin 3, ∑ n : Fin 3, ((vx m) ^ 2 + (vy n) ^ 2) * C m n from rfl, hU0, hsum]
    norm_num
  have himp : ∀ nM uxM uyM TM : ℝ,
      paperEq299QCMResidual 1 vx vy U T nM uxM uyM TM ≠ 0 := by
    intro nM uxM uyM TM hzero
    rw [hT] at hzero
    let M := paperEq299QCMMaxwellian vx vy (1 / 2) nM uxM uyM TM
    have hm0 : discreteMoments 1 vx vy M 0 = 32 := by
      have hz := congrFun hzero 0
      simp only [paperEq299QCMResidual_apply, Pi.zero_apply, sub_eq_zero] at hz
      exact hz.symm.trans hU0
    have hm1 : discreteMoments 1 vx vy M 1 = 0 := by
      have hz := congrFun hzero 1
      simp only [paperEq299QCMResidual_apply, Pi.zero_apply, sub_eq_zero] at hz
      exact hz.symm.trans hU1
    have hm2 : discreteMoments 1 vx vy M 2 = 0 := by
      have hz := congrFun hzero 2
      simp only [paperEq299QCMResidual_apply, Pi.zero_apply, sub_eq_zero] at hz
      exact hz.symm.trans hU2
    have hm3 : discreteMoments 1 vx vy M 3 = 16 := by
      have hz := congrFun hzero 3
      simp only [paperEq299QCMResidual_apply, Pi.zero_apply, sub_eq_zero] at hz
      exact hz.symm.trans hU3
    let c : ℝ := qcmNormalization nM TM
    let sx : ℝ := ∑ m : Fin 3, qcmFactorX vx uxM (1 / 2) m
    let sy : ℝ := ∑ n : Fin 3, qcmFactorY vy uyM (1 / 2) n
    have hsx_pos : 0 < sx := Finset.sum_pos
      (fun m _ ↦ by rw [qcmFactorX_apply]; exact Real.exp_pos _) Finset.univ_nonempty
    have hsy_pos : 0 < sy := Finset.sum_pos
      (fun n _ ↦ by rw [qcmFactorY_apply]; exact Real.exp_pos _) Finset.univ_nonempty
    have hm0_fac : discreteMoments 1 vx vy M 0 = c * sx * sy := by
      simp only [M, discreteMoments_apply_zero, gridDoubleIntegral_def, one_pow, one_mul,
        paperEq299QCMMaxwellian_apply, c, sx, sy, Fin.sum_univ_three]
      ring
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hm0_fac, hc0, zero_mul, zero_mul] at hm0
      norm_num at hm0
    have hnM_ne : nM ≠ 0 := by
      intro hn0
      apply hc_ne
      simp [c, qcmNormalization_apply, hn0]
    have hTM_ne : TM ≠ 0 := by
      intro hT0
      apply hc_ne
      simp [c, qcmNormalization_apply, hT0]
    have hm1_fac : discreteMoments 1 vx vy M 1 =
        c * (qcmFactorX vx uxM (1 / 2) 2 - qcmFactorX vx uxM (1 / 2) 0) * sy := by
      simp [M, discreteMoments_apply_one, gridDoubleIntegral_def,
        paperEq299QCMMaxwellian_apply, c, sy, Fin.sum_univ_three, vx]
      ring
    have hux : uxM = 0 := by
      rw [hm1_fac] at hm1
      have hdiff : qcmFactorX vx uxM (1 / 2) 2 - qcmFactorX vx uxM (1 / 2) 0 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hm1).resolve_right hsy_pos.ne')).resolve_left hc_ne
      have hexp : Real.exp (-((1 - uxM) ^ 2) / (2 * (1 / 2))) =
          Real.exp (-((-1 - uxM) ^ 2) / (2 * (1 / 2))) := by
        simpa [qcmFactorX_apply, vx] using sub_eq_zero.mp hdiff
      have harg := Real.exp_injective hexp
      nlinarith
    have hm2_fac : discreteMoments 1 vx vy M 2 =
        c * sx * (qcmFactorY vy uyM (1 / 2) 2 - qcmFactorY vy uyM (1 / 2) 0) := by
      simp [M, discreteMoments_apply_two, gridDoubleIntegral_def,
        paperEq299QCMMaxwellian_apply, c, sx, Fin.sum_univ_three, vy]
      ring
    have huy : uyM = 0 := by
      rw [hm2_fac] at hm2
      have hdiff : qcmFactorY vy uyM (1 / 2) 2 - qcmFactorY vy uyM (1 / 2) 0 = 0 :=
        (mul_eq_zero.mp hm2).resolve_left (mul_ne_zero hc_ne hsx_pos.ne')
      have hexp : Real.exp (-((1 - uyM) ^ 2) / (2 * (1 / 2))) =
          Real.exp (-((-1 - uyM) ^ 2) / (2 * (1 / 2))) := by
        simpa [qcmFactorY_apply, vy] using sub_eq_zero.mp hdiff
      have harg := Real.exp_injective hexp
      nlinarith
    have hratio := paperEq299QCMMaxwellian_energy_div_mass (T := 1 / 2) hnM_ne hTM_ne
    have hM0 : M = paperEq299QCMMaxwellian ![-1, 0, 1] ![-1, 0, 1] (1 / 2) nM 0 0 TM := by
      simp [M, vx, vy, hux, huy]
    have hm3_div_m0 : discreteMoments 1 ![-1, 0, 1] ![-1, 0, 1] M 3 /
        discreteMoments 1 ![-1, 0, 1] ![-1, 0, 1] M 0 = 1 / 2 := by
      change discreteMoments 1 vx vy M 3 / discreteMoments 1 vx vy M 0 = 1 / 2
      rw [hm3, hm0]; norm_num
    rw [← hM0, hm3_div_m0] at hratio
    have hpow : -(1 : ℝ) / (2 * (1 / 2)) = -1 := by norm_num
    rw [hpow] at hratio
    have hpos : 0 < 1 + 2 * Real.exp (-1) := by positivity
    have hcross : 2 * Real.exp (-1) = 1 := by
      have hmul : (1 / 2 : ℝ) * (1 + 2 * Real.exp (-1)) = 2 * Real.exp (-1) := by
        rw [hratio, div_mul_cancel₀ _ hpos.ne']
      linarith
    have he2 : Real.exp 1 = 2 := by
      have hmul := congrArg (· * Real.exp 1) hcross
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
      exact hmul.symm
    have hgt2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    linarith
  have hrep : ∃ nM TM : ℝ, 0 < nM ∧ 0 < TM ∧ IsQCMCorrected 1 vx vy U nM 0 0 TM := by
    let TM : ℝ := 1 / (2 * Real.log 2)
    let nM : ℝ := 8 * (2 * Real.pi * TM)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hTM_pos : 0 < TM := by positivity
    have hnM_pos : 0 < nM := by positivity
    have halpha : Real.exp (-(1 / (2 * TM))) = 1 / 2 := by
      have harg : -(1 / (2 * TM)) = -Real.log 2 := by
        dsimp only [TM]; field_simp [hlog2.ne']
      rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    have hx0 : qcmFactorX vx 0 TM 0 = 1 / 2 := by
      rw [qcmFactorX_apply, show vx 0 = -1 by rfl]
      simp only [sub_zero, even_two, Even.neg_pow, one_pow]
      rw [neg_div]; exact halpha
    have hx1 : qcmFactorX vx 0 TM 1 = 1 := by
      rw [qcmFactorX_apply]; simp [vx]
    have hx2 : qcmFactorX vx 0 TM 2 = 1 / 2 := by
      rw [qcmFactorX_apply, show vx 2 = 1 by rfl]
      simp only [sub_zero, one_pow]
      rw [neg_div]; exact halpha
    have hy0 : qcmFactorY vy 0 TM 0 = 1 / 2 := by
      rw [qcmFactorY_apply, show vy 0 = -1 by rfl]
      simp only [sub_zero, even_two, Even.neg_pow, one_pow]
      rw [neg_div]; exact halpha
    have hy1 : qcmFactorY vy 0 TM 1 = 1 := by
      rw [qcmFactorY_apply]; simp [vy]
    have hy2 : qcmFactorY vy 0 TM 2 = 1 / 2 := by
      rw [qcmFactorY_apply, show vy 2 = 1 by rfl]
      simp only [sub_zero, one_pow]
      rw [neg_div]; exact halpha
    have hc8 : qcmNormalization nM TM = 8 := by
      rw [qcmNormalization_apply]
      have hpiTM : 2 * Real.pi * TM ≠ 0 := by positivity
      dsimp only [nM]; field_simp [hpiTM]
    have hM_mom : discreteMoments 1 vx vy (qcmDiscreteMaxwellian vx vy nM 0 0 TM) =
        ![32, 0, 0, 16] := by
      ext j
      fin_cases j
      · change discreteMoments 1 vx vy (qcmDiscreteMaxwellian vx vy nM 0 0 TM) 0 = 32
        simp only [discreteMoments_apply_zero, gridDoubleIntegral_def, one_pow, one_mul,
          Fin.sum_univ_three, qcmDiscreteMaxwellian_apply, hc8, hx0, hx1, hx2, hy0, hy1, hy2]
        norm_num
      · change discreteMoments 1 vx vy (qcmDiscreteMaxwellian vx vy nM 0 0 TM) 1 = 0
        simp only [discreteMoments_apply_one, gridDoubleIntegral_def, one_pow, one_mul,
          Matrix.of_apply, Fin.sum_univ_three, vx, qcmDiscreteMaxwellian_apply, hc8, hx0, hx1,
          hx2, hy0, hy1, hy2]
        norm_num
      · change discreteMoments 1 vx vy (qcmDiscreteMaxwellian vx vy nM 0 0 TM) 2 = 0
        simp only [discreteMoments_apply_two, gridDoubleIntegral_def, one_pow, one_mul,
          Matrix.of_apply, Fin.sum_univ_three, vy, qcmDiscreteMaxwellian_apply, hc8, hx0, hx1,
          hx2, hy0, hy1, hy2]
        norm_num
      · change discreteMoments 1 vx vy (qcmDiscreteMaxwellian vx vy nM 0 0 TM) 3 = 16
        simp only [discreteMoments_apply_three, gridDoubleIntegral_def, one_pow, one_mul,
          Matrix.of_apply, Fin.sum_univ_three, vx, vy, qcmDiscreteMaxwellian_apply, hc8, hx0,
          hx1, hx2, hy0, hy1, hy2]
        norm_num
    refine ⟨nM, TM, hnM_pos, hTM_pos, ?_⟩
    rw [isQCMCorrected_iff, qcmResidual_def, hU, hM_mom, sub_self]
  exact ⟨hC_pos, hC_noneq, hU, hT, himp, fun nM TM _ ↦ himp nM 0 0 TM, hrep⟩

end Papers.arxiv_2508_16564
