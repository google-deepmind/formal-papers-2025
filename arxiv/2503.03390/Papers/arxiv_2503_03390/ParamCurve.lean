module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang,
   R. Magdalena-Benedicto, "Infinity Branches and Asymptotic Analysis of Algebraic Space Curves:
   New Techniques and Applications", arXiv:2503.03390v1, https://arxiv.org/abs/2503.03390v1.
   Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2503_03390.Defs

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Polynomial Parametric Space Curves, Properness, and Resultant Projection

This module develops the algebraic geometry of polynomial parametric space curves
`t ↦ (t ^ n, q₂(t), q₃(t))` over `ℂ`, together with the resultant projection property and
reversible linear coordinate shear used in the asymptote construction algorithms of
Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang, and R. Magdalena-Benedicto (*Infinity Branches and
Asymptotic Analysis of Algebraic Space Curves: New Techniques and Applications*,
`arXiv:2503.03390`). All results are proved under standard Lean axioms.

## Main declarations

* `paramMap`, `paramCurveIdeal`, `eval_paramMap`: polynomial parametrization
  `t ↦ (t ^ n, q₂(t), q₃(t))` and its vanishing ideal in `ℂ[x₁, x₂, x₃]`.
* `spaceCurveLocus_paramCurveIdeal`: exact affine zero locus
  `V(paramCurveIdeal n q₂ q₃) = Set.range (paramMap n q₂ q₃)` proved via Going-Up for integral
  extensions over `ℂ[t ^ n, q₂(t), q₃(t)] ⊆ ℂ[t]`.
* `isAlgebraicSpaceCurve_paramCurveIdeal`, `curveDegree_paramCurveIdeal_le`, `curveDegree_line`:
  every polynomial parametric curve satisfies `IsAlgebraicSpaceCurve`, has hyperplane degree at
  most `n` whenever `deg q₂, deg q₃ ≤ n`, and every affine line has degree `1`.
* `paramMap_comp_pow`, `paramCurveIdeal_comp_pow`, `IsProperParam`,
  `isProperParam_paramMap_of_no_nontrivial_root`, `isProperParam_paramMap_of_exponent_roots`:
  invariance under power reparametrization `t ↦ t ^ d` and a sufficient condition for generic
  injectivity (properness).
* `remark_R_algoritmo_resultant`, `mem_planeCurveLocus_resultant`: vanishing of the
  `x₃`-resultant on the `(x₁, x₂)`-projection of common zeros.
* `affineShear`, `shearAlgEquiv`, `projShearLinearEquiv`, `projShear`,
  `remark_R_algoritmo2_linear_coord_change`: reversible linear shear transforming non-standard
  points at infinity `(0 : 1 : m₃ : 0)` to standard form `(1 : c⁻¹ : m₃ * c⁻¹ : 0)`.

## Source correspondence

From `SpacialCurves-Method.tex` (`arXiv:2503.03390`):
* Equation (3.3): `paramMap`, `paramCurveIdeal`, `spaceCurveLocus_paramCurveIdeal`,
  `isAlgebraicSpaceCurve_paramCurveIdeal`, `curveDegree_paramCurveIdeal_le`, `IsProperParam`,
  `isProperParam_paramMap_of_no_nontrivial_root`.
* Section 3 (lines are degree-one curves): `curveDegree_line`.
* Remark 4 item 1: `remark_R_algoritmo_resultant`.
* Remark 6 item 3: `paramMap_comp_pow`, `paramCurveIdeal_comp_pow`,
  `IsProperParam`.
* Remark 7: `shearAlgEquiv`, `projShear`,
  `remark_R_algoritmo2_linear_coord_change`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2503_03390

/-! ### Polynomial Parametrization and Vanishing Ideal -/

/-- Polynomial parametrization `t ↦ (t ^ n, q₂(t), q₃(t))` in `ℂ³`. -/
@[nolint defsWithUnderscore]
noncomputable def paramMap (n : ℕ+) (q₂ q₃ : Polynomial ℂ) (t : ℂ) : Fin 3 → ℂ :=
  ![t ^ (n : ℕ), q₂.eval t, q₃.eval t]

theorem paramMap_def (n : ℕ+) (q₂ q₃ : Polynomial ℂ) (t : ℂ) :
    paramMap n q₂ q₃ t = ![t ^ (n : ℕ), q₂.eval t, q₃.eval t] := by
  rw [paramMap]

@[simp]
theorem paramMap_zero (n : ℕ+) (q₂ q₃ : Polynomial ℂ) (t : ℂ) :
    paramMap n q₂ q₃ t 0 = t ^ (n : ℕ) := by
  rw [paramMap_def]; rfl

@[simp]
theorem paramMap_one (n : ℕ+) (q₂ q₃ : Polynomial ℂ) (t : ℂ) :
    paramMap n q₂ q₃ t 1 = q₂.eval t := by
  rw [paramMap_def]; rfl

@[simp]
theorem paramMap_two (n : ℕ+) (q₂ q₃ : Polynomial ℂ) (t : ℂ) :
    paramMap n q₂ q₃ t 2 = q₃.eval t := by
  rw [paramMap_def]; rfl

/-- Vanishing ideal in `ℂ[x₁, x₂, x₃]` of the polynomial parametrization
`t ↦ (t ^ n, q₂(t), q₃(t))`, given by the kernel of the substitution homomorphism
`x₁ ↦ t ^ n, x₂ ↦ q₂(t), x₃ ↦ q₃(t)`. -/
@[nolint defsWithUnderscore]
noncomputable def paramCurveIdeal (n : ℕ+) (q₂ q₃ : Polynomial ℂ) :
    Ideal (MvPolynomial (Fin 3) ℂ) :=
  RingHom.ker (MvPolynomial.aeval ![Polynomial.X ^ (n : ℕ), q₂, q₃]).toRingHom

theorem paramCurveIdeal_def (n : ℕ+) (q₂ q₃ : Polynomial ℂ) :
    paramCurveIdeal n q₂ q₃ =
      RingHom.ker (MvPolynomial.aeval ![Polynomial.X ^ (n : ℕ), q₂, q₃]).toRingHom := by
  rw [paramCurveIdeal]

@[simp]
theorem mem_paramCurveIdeal_iff {n : ℕ+} {q₂ q₃ : Polynomial ℂ} {p : MvPolynomial (Fin 3) ℂ} :
    p ∈ paramCurveIdeal n q₂ q₃ ↔
      MvPolynomial.aeval ![Polynomial.X ^ (n : ℕ), q₂, q₃] p = 0 := by
  rw [paramCurveIdeal_def]
  rfl

/-- Evaluating a trivariate polynomial `p` at `paramMap n q₂ q₃ t` agrees with evaluating its
pullback `aeval ![X ^ n, q₂, q₃] p` at `t`. -/
theorem eval_paramMap (n : ℕ+) (q₂ q₃ : Polynomial ℂ) (t : ℂ) (p : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval (paramMap n q₂ q₃ t) p =
      (MvPolynomial.aeval ![Polynomial.X ^ (n : ℕ), q₂, q₃] p).eval t := by
  have hcomp :
      ((Polynomial.aeval t).comp
        (MvPolynomial.aeval (R := ℂ) ![Polynomial.X ^ (n : ℕ), q₂, q₃])) =
      MvPolynomial.aeval (paramMap n q₂ q₃ t) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [paramMap_def]
  have h := AlgHom.congr_fun hcomp p
  simpa [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using h.symm

/-! ### Integral Extensions and Going-Up Zero Locus -/

private lemma exists_pow_eq (n : ℕ+) (c : ℂ) : ∃ t : ℂ, t ^ (n : ℕ) = c := by
  have hlt : (Polynomial.C c : Polynomial ℂ).degree <
      (Polynomial.X ^ (n : ℕ) : Polynomial ℂ).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_C_le (Nat.cast_pos.mpr n.pos)
  have hdeg : (Polynomial.X ^ (n : ℕ) - Polynomial.C c : Polynomial ℂ).degree ≠ 0 := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    exact_mod_cast n.ne_zero
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (Polynomial.X ^ (n : ℕ) - Polynomial.C c) hdeg
  refine ⟨t, ?_⟩
  simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at ht
  exact ht

private lemma isIntegral_poly_over_subalgebra {A : Subalgebra ℂ (Polynomial ℂ)} {n : ℕ+}
    (hXn : Polynomial.X ^ (n : ℕ) ∈ A) : Algebra.IsIntegral A (Polynomial ℂ) := by
  have hX : IsIntegral A (Polynomial.X : Polynomial ℂ) := by
    refine ⟨Polynomial.X ^ (n : ℕ) - Polynomial.C ⟨Polynomial.X ^ (n : ℕ), hXn⟩, ?_, ?_⟩
    · apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow (n : ℕ))
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (Nat.cast_pos.mpr n.pos)
    · simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  refine ⟨fun f ↦ ?_⟩
  induction f using Polynomial.induction_on with
  | C c =>
      have hc : Polynomial.C c ∈ A := A.algebraMap_mem c
      simpa using (isIntegral_algebraMap (R := A) (A := Polynomial ℂ) (x := ⟨Polynomial.C c, hc⟩))
  | add p q hp hq => exact hp.add hq
  | monomial k a hk =>
      have heq : Polynomial.C a * Polynomial.X ^ (k + 1) =
          (Polynomial.C a * Polynomial.X ^ k) * Polynomial.X := by
        rw [pow_succ, mul_assoc]
      rw [heq]
      exact hk.mul hX

/-- The affine zero locus of `paramCurveIdeal n q₂ q₃` is exactly the image of `paramMap n q₂ q₃`,
proved via Going-Up for the integral extension `ℂ[t ^ n, q₂(t), q₃(t)] ⊆ ℂ[t]`. -/
theorem spaceCurveLocus_paramCurveIdeal (n : ℕ+) (q₂ q₃ : Polynomial ℂ) :
    spaceCurveLocus (paramCurveIdeal n q₂ q₃) = Set.range (paramMap n q₂ q₃) := by
  classical
  ext x
  constructor
  · intro hx
    rw [mem_spaceCurveLocus] at hx
    let Φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval ![Polynomial.X ^ (n : ℕ), q₂, q₃]
    let A : Subalgebra ℂ (Polynomial ℂ) := Φ.range
    have hXn : Polynomial.X ^ (n : ℕ) ∈ A := ⟨MvPolynomial.X 0, by simp [Φ]⟩
    have hInt : Algebra.IsIntegral A (Polynomial ℂ) := isIntegral_poly_over_subalgebra hXn
    have hwell : ∀ {p₁ p₂ : MvPolynomial (Fin 3) ℂ},
        Φ p₁ = Φ p₂ → MvPolynomial.eval x p₁ = MvPolynomial.eval x p₂ := by
      intro p₁ p₂ h
      have hmem : p₁ - p₂ ∈ paramCurveIdeal n q₂ q₃ := by
        rw [mem_paramCurveIdeal_iff]
        change Φ (p₁ - p₂) = 0
        rw [map_sub, h, sub_self]
      have hev := hx (p₁ - p₂) hmem
      rw [map_sub, sub_eq_zero] at hev
      exact hev
    have hspec : ∀ a : A, Φ (Classical.choose a.2) = a.1 := fun a ↦ Classical.choose_spec a.2
    let ψ : A →+* ℂ :=
      { toFun := fun a ↦ MvPolynomial.eval x (Classical.choose a.2)
        map_one' := by
          have h1 : Φ (Classical.choose (1 : A).2) = Φ 1 := by
            rw [hspec (1 : A), map_one]; rfl
          rw [hwell h1, map_one]
        map_mul' := fun a b ↦ by
          have hmul : Φ (Classical.choose (a * b).2) =
              Φ (Classical.choose a.2 * Classical.choose b.2) := by
            rw [hspec (a * b), map_mul, hspec a, hspec b]; rfl
          rw [hwell hmul, map_mul]
        map_zero' := by
          have h0 : Φ (Classical.choose (0 : A).2) = Φ 0 := by
            rw [hspec (0 : A), map_zero]; rfl
          rw [hwell h0, map_zero]
        map_add' := fun a b ↦ by
          have hadd : Φ (Classical.choose (a + b).2) =
              Φ (Classical.choose a.2 + Classical.choose b.2) := by
            rw [hspec (a + b), map_add, hspec a, hspec b]; rfl
          rw [hwell hadd, map_add] }
    have hψ_apply : ∀ p : MvPolynomial (Fin 3) ℂ,
        ψ ⟨Φ p, ⟨p, rfl⟩⟩ = MvPolynomial.eval x p := fun p ↦
      hwell (hspec ⟨Φ p, ⟨p, rfl⟩⟩)
    have hψ_surj : Function.Surjective ψ := fun c ↦
      ⟨⟨Φ (MvPolynomial.C c), ⟨MvPolynomial.C c, rfl⟩⟩, by rw [hψ_apply]; simp⟩
    let PA : Ideal A := RingHom.ker ψ
    have hPA_max : PA.IsMaximal := RingHom.ker_isMaximal_of_surjective ψ hψ_surj
    have hker : RingHom.ker (algebraMap A (Polynomial ℂ)) ≤ PA := by
      intro a ha
      have ha0 : a = 0 := Subtype.ext ha
      rw [ha0]
      exact PA.zero_mem
    obtain ⟨M, hM_max, hM_under⟩ :=
      Ideal.exists_ideal_over_maximal_of_isIntegral (R := A) (S := Polynomial ℂ) PA hker
    let g : Polynomial ℂ := Submodule.IsPrincipal.generator M
    have hM_span : M = Ideal.span {g} := (Ideal.span_singleton_generator M).symm
    have hg_ne : g ≠ 0 := by
      have hmem0 : (⟨Φ (MvPolynomial.X 0 - MvPolynomial.C (x 0)),
          ⟨MvPolynomial.X 0 - MvPolynomial.C (x 0), rfl⟩⟩ : A) ∈ PA := by
        change ψ _ = 0
        rw [hψ_apply]
        simp
      rw [← hM_under] at hmem0
      have hmemM : Polynomial.X ^ (n : ℕ) - Polynomial.C (x 0) ∈ M := by
        simpa [Ideal.mem_comap, Φ] using hmem0
      intro hg0
      rw [hM_span, hg0, Ideal.span_singleton_zero, Ideal.mem_bot] at hmemM
      have hlt : (Polynomial.C (x 0) : Polynomial ℂ).degree <
          (Polynomial.X ^ (n : ℕ) : Polynomial ℂ).degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (Nat.cast_pos.mpr n.pos)
      have hdeg :
          (Polynomial.X ^ (n : ℕ) - Polynomial.C (x 0) : Polynomial ℂ).degree = (n : ℕ) := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
      rw [hmemM, Polynomial.degree_zero] at hdeg
      exact WithBot.bot_ne_coe hdeg
    have hg_deg : g.degree ≠ 0 := by
      intro hg0
      have hgC : g = Polynomial.C (g.coeff 0) :=
        Polynomial.eq_C_of_degree_le_zero (le_of_eq hg0)
      have hc0 : g.coeff 0 ≠ 0 := fun h0 ↦ hg_ne (by rw [hgC, h0, map_zero])
      have hunit : IsUnit g := by
        rw [hgC]
        exact (IsUnit.mk0 (g.coeff 0) hc0).map Polynomial.C
      have htop : M = ⊤ := by
        rw [hM_span, Ideal.span_singleton_eq_top]
        exact hunit
      exact hM_max.ne_top htop
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root g hg_deg
    refine ⟨t, funext fun i ↦ ?_⟩
    let pi : MvPolynomial (Fin 3) ℂ := MvPolynomial.X i - MvPolynomial.C (x i)
    have hpi_PA : (⟨Φ pi, ⟨pi, rfl⟩⟩ : A) ∈ PA := by
      change ψ _ = 0
      rw [hψ_apply]
      simp [pi]
    rw [← hM_under] at hpi_PA
    have hpi_M : Φ pi ∈ M := hpi_PA
    rw [hM_span, Ideal.mem_span_singleton] at hpi_M
    obtain ⟨q, hq⟩ := hpi_M
    have hev0 : (Φ pi).eval t = 0 := by
      rw [hq, Polynomial.eval_mul, ht.eq_zero, zero_mul]
    have hev1 : MvPolynomial.eval (paramMap n q₂ q₃ t) pi = 0 := by
      rw [eval_paramMap]
      exact hev0
    simp only [pi, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hev1
    exact hev1
  · rintro ⟨t, rfl⟩
    rw [mem_spaceCurveLocus]
    intro p hp
    rw [eval_paramMap, mem_paramCurveIdeal_iff.mp hp, Polynomial.eval_zero]

/-! ### Algebraic Space Curve Verification and Degree Bound -/

private lemma coeff_aeval_X0_mul_X1_pow (g : Polynomial ℂ) (k : ℕ) (m : Fin 2 →₀ ℕ)
    (hm : m 1 ≠ k) :
    ((Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) g) *
      MvPolynomial.X (1 : Fin 2) ^ k).coeff m = 0 := by
  change (MvPolynomial.coeffAddMonoidHom m)
    ((Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) g) *
      MvPolynomial.X (1 : Fin 2) ^ k) = 0
  rw [Polynomial.as_sum_support_C_mul_X_pow g, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hterm :
      (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)
        (Polynomial.C (g.coeff j) * Polynomial.X ^ j)) *
        MvPolynomial.X (1 : Fin 2) ^ k =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) j + Finsupp.single (1 : Fin 2) k)
        (g.coeff j) := by
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, MvPolynomial.algebraMap_eq,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hterm]
  change (MvPolynomial.monomial _ _).coeff m = 0
  rw [MvPolynomial.coeff_monomial]
  refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
  have h1 := DFunLike.congr_fun heq (1 : Fin 2)
  simp at h1
  exact hm h1.symm

private lemma exists_elim_poly (n : ℕ+) (q : Polynomial ℂ) :
    ∃ p : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.aeval ![Polynomial.X ^ (n : ℕ), q] p = 0 ∧
        0 < MvPolynomial.degreeOf 1 p := by
  classical
  let ψ : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ := Polynomial.aeval (Polynomial.X ^ (n : ℕ))
  let S : Subalgebra ℂ (Polynomial ℂ) := ψ.range
  have hXn : Polynomial.X ^ (n : ℕ) ∈ S := ⟨Polynomial.X, by simp [ψ]⟩
  have hInt : Algebra.IsIntegral S (Polynomial ℂ) := isIntegral_poly_over_subalgebra hXn
  obtain ⟨P, hP_monic, hP_eval⟩ := hInt.isIntegral q
  have hP_pos : 0 < P.natDegree := by
    by_contra h0
    have hd0 : P.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic hd0
    rw [hP1, Polynomial.eval₂_one] at hP_eval
    exact one_ne_zero hP_eval
  let d : ℕ := P.natDegree
  let c : ℕ → Polynomial ℂ := fun i ↦
    if i = d then 1 else Classical.choose (P.coeff i).2
  have hc_spec : ∀ i, ψ (c i) = ((P.coeff i : S) : Polynomial ℂ) := by
    intro i
    by_cases hi : i = d
    · subst hi
      simp only [c, ↓reduceIte, map_one]
      have h1 : P.coeff P.natDegree = 1 := hP_monic.coeff_natDegree
      rw [h1]
      rfl
    · simp only [c, hi, ↓reduceIte]
      exact Classical.choose_spec (P.coeff i).2
  let embedX0 : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
  let p : MvPolynomial (Fin 2) ℂ :=
    ∑ i ∈ Finset.range (d + 1), embedX0 (c i) * MvPolynomial.X (1 : Fin 2) ^ i
  refine ⟨p, ?_, ?_⟩
  · have hcomp : ∀ g : Polynomial ℂ,
        MvPolynomial.aeval ![Polynomial.X ^ (n : ℕ), q] (embedX0 g) = ψ g := by
      intro g
      have heq :
          (MvPolynomial.aeval (R := ℂ) ![Polynomial.X ^ (n : ℕ), q]).comp embedX0 = ψ := by
        apply Polynomial.algHom_ext
        simp [embedX0, ψ]
      exact AlgHom.congr_fun heq g
    have hp_eval : MvPolynomial.aeval ![Polynomial.X ^ (n : ℕ), q] p =
        Polynomial.eval₂ (algebraMap S (Polynomial ℂ)) q P := by
      simp only [p, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, hcomp, hc_spec]
      rw [Polynomial.eval₂_eq_sum_range]
      rfl
    rw [hp_eval]
    exact hP_eval
  · have hcoeff : p.coeff (Finsupp.single (1 : Fin 2) d) = 1 := by
      change (MvPolynomial.coeffAddMonoidHom (Finsupp.single (1 : Fin 2) d)) p = 1
      simp only [p, map_sum]
      rw [Finset.sum_eq_single d]
      · change (embedX0 (c d) * MvPolynomial.X (1 : Fin 2) ^ d).coeff _ = 1
        simp only [c, ↓reduceIte, map_one, one_mul, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial, ↓reduceIte]
      · intro i _ hid
        exact coeff_aeval_X0_mul_X1_pow (c i) i (Finsupp.single (1 : Fin 2) d)
          (by simp [Ne.symm hid])
      · intro hd_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd_not
    have hmem : Finsupp.single (1 : Fin 2) d ∈ p.support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      exact one_ne_zero
    have hle : d ≤ MvPolynomial.degreeOf 1 p := by
      simpa using MvPolynomial.le_degreeOf_of_mem_support (1 : Fin 2) hmem
    exact lt_of_lt_of_le hP_pos hle

/-- Every polynomial parametric curve `V(paramCurveIdeal n q₂ q₃)` satisfies
`IsAlgebraicSpaceCurve`. -/
theorem isAlgebraicSpaceCurve_paramCurveIdeal (n : ℕ+) (q₂ q₃ : Polynomial ℂ) :
    IsAlgebraicSpaceCurve (paramCurveIdeal n q₂ q₃) := by
  rw [isAlgebraicSpaceCurve_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hfin
    have himg : ((fun x : Fin 3 → ℂ ↦ x 0) '' spaceCurveLocus (paramCurveIdeal n q₂ q₃)).Finite :=
      hfin.image _
    have huniv : (Set.univ : Set ℂ) ⊆
        (fun x : Fin 3 → ℂ ↦ x 0) '' spaceCurveLocus (paramCurveIdeal n q₂ q₃) := by
      intro c _
      obtain ⟨t, ht⟩ := exists_pow_eq n c
      refine ⟨paramMap n q₂ q₃ t, ?_, ?_⟩
      · rw [spaceCurveLocus_paramCurveIdeal]
        exact ⟨t, rfl⟩
      · simp [ht]
    exact Set.infinite_univ (himg.subset huniv)
  · intro c hsub
    let f : Polynomial ℂ := Polynomial.X ^ (n : ℕ) - Polynomial.C c
    have hf_ne : f ≠ 0 := by
      have hmon : f.Monic := by
        apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow (n : ℕ))
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (Nat.cast_pos.mpr n.pos)
      exact hmon.ne_zero
    have hT_fin : ({t : ℂ | t ^ (n : ℕ) = c}).Finite := by
      refine (f.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf_ne,
        Polynomial.IsRoot.def, f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero]
      exact ht
    have himg_fin : (q₂.eval '' {t : ℂ | t ^ (n : ℕ) = c}).Finite := hT_fin.image _
    have huniv : (Set.univ : Set ℂ) ⊆ q₂.eval '' {t : ℂ | t ^ (n : ℕ) = c} := by
      intro y _
      have hmem : (![c, y, 0] : Fin 3 → ℂ) ∈ spaceCurveLocus (paramCurveIdeal n q₂ q₃) :=
        hsub rfl
      rw [spaceCurveLocus_paramCurveIdeal] at hmem
      obtain ⟨t, ht⟩ := hmem
      refine ⟨t, ?_, ?_⟩
      · have h0 := congrFun ht 0
        simpa using h0
      · have h1 := congrFun ht 1
        simpa using h1
    exact Set.infinite_univ (himg_fin.subset huniv)
  · obtain ⟨p₁, hp₁, hdeg₁⟩ := exists_elim_poly n q₂
    refine ⟨p₁, ?_, hdeg₁⟩
    rw [mem_paramCurveIdeal_iff, MvPolynomial.aeval_rename]
    have hfun : (![Polynomial.X ^ (n : ℕ), q₂, q₃] ∘ (![0, 1] : Fin 2 → Fin 3)) =
        ![Polynomial.X ^ (n : ℕ), q₂] := by
      ext i; fin_cases i <;> rfl
    rw [hfun]
    exact hp₁
  · obtain ⟨p₂, hp₂, hdeg₂⟩ := exists_elim_poly n q₃
    refine ⟨p₂, ?_, hdeg₂⟩
    rw [mem_paramCurveIdeal_iff, MvPolynomial.aeval_rename]
    have hfun : (![Polynomial.X ^ (n : ℕ), q₂, q₃] ∘ (![0, 2] : Fin 2 → Fin 3)) =
        ![Polynomial.X ^ (n : ℕ), q₃] := by
      ext i; fin_cases i <;> rfl
    rw [hfun]
    exact hp₂

/-- If `deg q₂ ≤ n` and `deg q₃ ≤ n`, then the geometric hyperplane degree of the parametric space
curve `t ↦ (t ^ n, q₂(t), q₃(t))` is at most `n`. -/
theorem curveDegree_paramCurveIdeal_le {n : ℕ+} {q₂ q₃ : Polynomial ℂ}
    (hq₂ : q₂.natDegree ≤ (n : ℕ)) (hq₃ : q₃.natDegree ≤ (n : ℕ)) :
    curveDegree (spaceCurveLocus (paramCurveIdeal n q₂ q₃)) ≤ (n : ℕ∞) := by
  classical
  apply curveDegree_le_of_forall
  intro H hH hfin
  obtain ⟨a, b, -, rfl⟩ := (isAffineHyperplane_iff H).mp hH
  let P : Polynomial ℂ :=
    Polynomial.C (a 0) * Polynomial.X ^ (n : ℕ) +
      Polynomial.C (a 1) * q₂ + Polynomial.C (a 2) * q₃ - Polynomial.C b
  have hP_eval : ∀ t : ℂ,
      P.eval t = (∑ i : Fin 3, a i * paramMap n q₂ q₃ t i) - b := by
    intro t
    simp [P, Fin.sum_univ_three]
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hsub : spaceCurveLocus (paramCurveIdeal n q₂ q₃) ⊆
        {x : Fin 3 → ℂ | ∑ i : Fin 3, a i * x i = b} := by
      intro x hx
      rw [spaceCurveLocus_paramCurveIdeal] at hx
      obtain ⟨t, rfl⟩ := hx
      have h0 : P.eval t = 0 := by rw [hP0, Polynomial.eval_zero]
      rw [hP_eval, sub_eq_zero] at h0
      exact h0
    have hinf : (spaceCurveLocus (paramCurveIdeal n q₂ q₃)).Infinite :=
      ((isAlgebraicSpaceCurve_iff _).mp (isAlgebraicSpaceCurve_paramCurveIdeal n q₂ q₃)).1
    exact hinf (hfin.subset (fun x hx ↦ ⟨hx, hsub hx⟩))
  have hP_deg : P.natDegree ≤ (n : ℕ) := by
    have h1 : (Polynomial.C (a 0) * Polynomial.X ^ (n : ℕ)).natDegree ≤ (n : ℕ) :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h2 : (Polynomial.C (a 1) * q₂).natDegree ≤ (n : ℕ) :=
      (Polynomial.natDegree_C_mul_le _ _).trans hq₂
    have h3 : (Polynomial.C (a 2) * q₃).natDegree ≤ (n : ℕ) :=
      (Polynomial.natDegree_C_mul_le _ _).trans hq₃
    have h4 : (Polynomial.C b : Polynomial ℂ).natDegree ≤ (n : ℕ) := by simp
    exact (Polynomial.natDegree_sub_le_of_le
      (Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_add_le_of_degree_le h1 h2) h3) h4).trans (by simp)
  have hsub : spaceCurveLocus (paramCurveIdeal n q₂ q₃) ∩
      {x : Fin 3 → ℂ | ∑ i : Fin 3, a i * x i = b} ⊆
      paramMap n q₂ q₃ '' (P.roots.toFinset : Set ℂ) := by
    rintro x ⟨hx, hxH⟩
    rw [spaceCurveLocus_paramCurveIdeal] at hx
    obtain ⟨t, rfl⟩ := hx
    refine ⟨t, ?_, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
      Polynomial.IsRoot.def, hP_eval, sub_eq_zero]
    exact hxH
  calc (spaceCurveLocus (paramCurveIdeal n q₂ q₃) ∩
        {x : Fin 3 → ℂ | ∑ i : Fin 3, a i * x i = b}).encard
      ≤ (paramMap n q₂ q₃ '' (P.roots.toFinset : Set ℂ)).encard := Set.encard_le_encard hsub
    _ ≤ (P.roots.toFinset : Set ℂ).encard := Set.encard_image_le _ _
    _ = (P.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (P.roots.card : ℕ∞) := Nat.cast_le.mpr (Multiset.toFinset_card_le _)
    _ ≤ (P.natDegree : ℕ∞) := Nat.cast_le.mpr (Polynomial.card_roots' P)
    _ ≤ (n : ℕ∞) := Nat.cast_le.mpr hP_deg

/-! ### Reparametrization Invariance and Properness -/

/-- Replacing the parameter `t` by `t ^ d` in `paramMap` multiplies the leading exponent by `d`
and composes `q₂, q₃` with `X ^ d`. -/
theorem paramMap_comp_pow (n d : ℕ+) (q₂ q₃ : Polynomial ℂ) (t : ℂ) :
    paramMap (n * d) (q₂.comp (Polynomial.X ^ (d : ℕ)))
        (q₃.comp (Polynomial.X ^ (d : ℕ))) t =
      paramMap n q₂ q₃ (t ^ (d : ℕ)) := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, paramMap_zero, PNat.mul_coe]
    rw [mul_comm, pow_mul]
  · simp [Polynomial.eval_comp]
  · simp [Polynomial.eval_comp]

/-- Power reparametrization `t ↦ t ^ d` preserves the vanishing ideal `paramCurveIdeal`. -/
theorem paramCurveIdeal_comp_pow (n d : ℕ+) (q₂ q₃ : Polynomial ℂ) :
    paramCurveIdeal (n * d) (q₂.comp (Polynomial.X ^ (d : ℕ)))
        (q₃.comp (Polynomial.X ^ (d : ℕ))) =
      paramCurveIdeal n q₂ q₃ := by
  ext p
  rw [mem_paramCurveIdeal_iff, mem_paramCurveIdeal_iff]
  have hcomp :
      MvPolynomial.aeval
          ![Polynomial.X ^ ((n * d : ℕ+) : ℕ), q₂.comp (Polynomial.X ^ (d : ℕ)),
            q₃.comp (Polynomial.X ^ (d : ℕ))] p =
        (MvPolynomial.aeval ![Polynomial.X ^ (n : ℕ), q₂, q₃] p).comp
          (Polynomial.X ^ (d : ℕ)) := by
    have haeval : ∀ f : Polynomial ℂ,
        Polynomial.aeval (Polynomial.X ^ (d : ℕ)) f = f.comp (Polynomial.X ^ (d : ℕ)) :=
      fun _ ↦ rfl
    have heq :
        (Polynomial.aeval (Polynomial.X ^ (d : ℕ))).comp
            (MvPolynomial.aeval (R := ℂ) ![Polynomial.X ^ (n : ℕ), q₂, q₃]) =
          MvPolynomial.aeval
            ![Polynomial.X ^ ((n * d : ℕ+) : ℕ), q₂.comp (Polynomial.X ^ (d : ℕ)),
              q₃.comp (Polynomial.X ^ (d : ℕ))] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, AlgHom.comp_apply, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, map_pow, Polynomial.aeval_X, PNat.mul_coe]
        rw [← pow_mul, mul_comm]
      · simp [haeval]
      · simp [haeval]
    exact (AlgHom.congr_fun heq p).symm
  rw [hcomp]
  constructor
  · intro h0
    set f := MvPolynomial.aeval ![Polynomial.X ^ (n : ℕ), q₂, q₃] p
    by_contra hf
    have hroot : ∀ c : ℂ, f.eval c = 0 := by
      intro c
      obtain ⟨t, rfl⟩ := exists_pow_eq d c
      have h := congrArg (Polynomial.eval t) h0
      simpa [Polynomial.eval_comp] using h
    have huniv : (Set.univ : Set ℂ) ⊆ (f.roots.toFinset : Set ℂ) := by
      intro c _
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf,
        Polynomial.IsRoot.def]
      exact hroot c
    exact Set.infinite_univ ((f.roots.toFinset.finite_toSet).subset huniv)
  · intro h0
    rw [h0, Polynomial.zero_comp]

/-- A parametrization `Q : ℂ → Fin 3 → ℂ` is **proper** if it is injective outside a finite
exceptional subset of `ℂ`. -/
@[nolint defsWithUnderscore]
def IsProperParam (Q : ℂ → Fin 3 → ℂ) : Prop :=
  ∃ S : Set ℂ, S.Finite ∧ Set.InjOn Q Sᶜ

theorem isProperParam_iff (Q : ℂ → Fin 3 → ℂ) :
    IsProperParam Q ↔ ∃ S : Set ℂ, S.Finite ∧ Set.InjOn Q Sᶜ := by
  rw [IsProperParam]

/-- Scaling the variable of a polynomial `q` by `ζ` multiplies its `k`-th coefficient by
`ζ ^ k`. -/
theorem coeff_comp_C_mul_X (q : Polynomial ℂ) (ζ : ℂ) (k : ℕ) :
    (q.comp (Polynomial.C ζ * Polynomial.X)).coeff k = q.coeff k * ζ ^ k := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hr, add_mul]
  | monomial m a =>
      rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
      by_cases h : m = k
      · subst h; simp
      · simp [Ne.symm h]

/-- If no nontrivial `n`-th root of unity `ζ ≠ 1` leaves both `q₂(ζ X) = q₂(X)` and
`q₃(ζ X) = q₃(X)` invariant, then `paramMap n q₂ q₃` is a proper parametrization. -/
theorem isProperParam_paramMap_of_no_nontrivial_root {n : ℕ+} {q₂ q₃ : Polynomial ℂ}
    (h : ∀ ζ : ℂ, ζ ^ (n : ℕ) = 1 → ζ ≠ 1 →
      q₂.comp (Polynomial.C ζ * Polynomial.X) ≠ q₂ ∨
        q₃.comp (Polynomial.C ζ * Polynomial.X) ≠ q₃) :
    IsProperParam (paramMap n q₂ q₃) := by
  classical
  let U : Set ℂ := {ζ : ℂ | ζ ^ (n : ℕ) = 1 ∧ ζ ≠ 1}
  have hU_fin : U.Finite := by
    let f : Polynomial ℂ := Polynomial.X ^ (n : ℕ) - 1
    have hf : f ≠ 0 := by
      have hmon : f.Monic := by
        apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow (n : ℕ))
        rw [Polynomial.degree_X_pow, Polynomial.degree_one]
        exact Nat.cast_pos.mpr n.pos
      exact hmon.ne_zero
    refine (f.roots.toFinset.finite_toSet).subset fun ζ hζ ↦ ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf,
      Polynomial.IsRoot.def, f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, sub_eq_zero]
    exact hζ.1
  let E : ℂ → Set ℂ := fun ζ ↦ {t : ℂ | q₂.eval (ζ * t) = q₂.eval t ∧ q₃.eval (ζ * t) = q₃.eval t}
  have hE_fin : ∀ ζ ∈ U, (E ζ).Finite := by
    intro ζ hζ
    rcases h ζ hζ.1 hζ.2 with hq₂ | hq₃
    · let g : Polynomial ℂ := q₂.comp (Polynomial.C ζ * Polynomial.X) - q₂
      have hg : g ≠ 0 := sub_ne_zero.mpr hq₂
      refine (g.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hg,
        Polynomial.IsRoot.def, g, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero]
      exact ht.1
    · let g : Polynomial ℂ := q₃.comp (Polynomial.C ζ * Polynomial.X) - q₃
      have hg : g ≠ 0 := sub_ne_zero.mpr hq₃
      refine (g.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hg,
        Polynomial.IsRoot.def, g, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero]
      exact ht.2
  refine ⟨{0} ∪ ⋃ ζ ∈ U, E ζ, (Set.finite_singleton 0).union (hU_fin.biUnion hE_fin), ?_⟩
  intro t₁ ht₁ t₂ ht₂ heq
  have ht₁_ne : t₁ ≠ 0 := fun h0 ↦ ht₁ (Or.inl h0)
  have h0 : t₁ ^ (n : ℕ) = t₂ ^ (n : ℕ) := by
    simpa using congrFun heq 0
  have h1 : q₂.eval t₁ = q₂.eval t₂ := by
    simpa using congrFun heq 1
  have h2 : q₃.eval t₁ = q₃.eval t₂ := by
    simpa using congrFun heq 2
  set ζ : ℂ := t₂ / t₁
  have hζ_mul : ζ * t₁ = t₂ := div_mul_cancel₀ t₂ ht₁_ne
  have hζ_pow : ζ ^ (n : ℕ) = 1 := by
    rw [div_pow, ← h0, div_self (pow_ne_zero _ ht₁_ne)]
  by_cases hζ1 : ζ = 1
  · rw [← hζ_mul, hζ1, one_mul]
  · exfalso
    apply ht₁
    refine Or.inr (Set.mem_biUnion ⟨hζ_pow, hζ1⟩ ?_)
    exact ⟨by rw [hζ_mul, h1], by rw [hζ_mul, h2]⟩

/-- Exponent-based properness criterion: if `1` is the only `n`-th root of unity satisfying
`ζ ^ k = 1` for every nonzero monomial exponent `k` of `q₂` and `q₃`, then `paramMap n q₂ q₃`
is proper. -/
theorem isProperParam_paramMap_of_exponent_roots {n : ℕ+} {q₂ q₃ : Polynomial ℂ}
    (h : ∀ ζ : ℂ, ζ ^ (n : ℕ) = 1 →
      (∀ k : ℕ, q₂.coeff k ≠ 0 → ζ ^ k = 1) →
      (∀ k : ℕ, q₃.coeff k ≠ 0 → ζ ^ k = 1) → ζ = 1) :
    IsProperParam (paramMap n q₂ q₃) := by
  apply isProperParam_paramMap_of_no_nontrivial_root
  intro ζ hζ hne
  by_contra hboth
  push Not at hboth
  refine hne (h ζ hζ (fun k hk ↦ ?_) (fun k hk ↦ ?_))
  · have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) hboth.1
    rw [coeff_comp_C_mul_X] at hc
    exact mul_left_cancel₀ hk (hc.trans (mul_one _).symm)
  · have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) hboth.2
    rw [coeff_comp_C_mul_X] at hc
    exact mul_left_cancel₀ hk (hc.trans (mul_one _).symm)

/-! ### Affine Lines, Resultant Projection, and Linear Coordinate Shear -/

/-- Every affine line `t ↦ (t, m₂ t + c₂, m₃ t + c₃)` in `ℂ³` has geometric hyperplane degree
equal to `1`. -/
theorem curveDegree_line (m₂ c₂ m₃ c₃ : ℂ) :
    curveDegree (spaceCurveLocus (paramCurveIdeal 1
      (Polynomial.C m₂ * Polynomial.X + Polynomial.C c₂)
      (Polynomial.C m₃ * Polynomial.X + Polynomial.C c₃))) = 1 := by
  let q₂ : Polynomial ℂ := Polynomial.C m₂ * Polynomial.X + Polynomial.C c₂
  let q₃ : Polynomial ℂ := Polynomial.C m₃ * Polynomial.X + Polynomial.C c₃
  have hdeg₂ : q₂.natDegree ≤ (1 : ℕ+) := by
    refine Polynomial.natDegree_add_le_of_degree_le ?_ (by simp)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hdeg₃ : q₃.natDegree ≤ (1 : ℕ+) := by
    refine Polynomial.natDegree_add_le_of_degree_le ?_ (by simp)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  apply le_antisymm
  · exact curveDegree_paramCurveIdeal_le hdeg₂ hdeg₃
  · let H : Set (Fin 3 → ℂ) := {x : Fin 3 → ℂ | x 0 = 0}
    have hinter : spaceCurveLocus (paramCurveIdeal 1 q₂ q₃) ∩ H = {![0, c₂, c₃]} := by
      ext x
      simp only [Set.mem_inter_iff, spaceCurveLocus_paramCurveIdeal, Set.mem_range,
        Set.mem_ofPred_eq, Set.mem_singleton_iff, H]
      constructor
      · rintro ⟨⟨t, rfl⟩, ht0⟩
        have ht : t = 0 := by simpa using ht0
        subst ht
        ext i
        fin_cases i <;> simp [q₂, q₃]
      · rintro rfl
        refine ⟨⟨0, ?_⟩, rfl⟩
        ext i
        fin_cases i <;> simp [q₂, q₃]
    have hfin : (spaceCurveLocus (paramCurveIdeal 1 q₂ q₃) ∩ H).Finite := by
      rw [hinter]
      exact Set.finite_singleton _
    have hle := le_curveDegree_of_inter_finite (isAffineHyperplane_coordZero 0) hfin
    rw [hinter, Set.encard_singleton] at hle
    exact hle

/-- The `x₃`-resultant `Res_{x₃}(f₁, f₂) ∈ ℂ[x₁, x₂]` vanishes at `(x₁, x₂)` whenever
`(x₁, x₂, x₃)` is a common affine zero of `f₁` and `f₂` and at least one of `f₁, f₂` has
positive `x₃`-degree. -/
theorem remark_R_algoritmo_resultant (f₁ f₂ : Polynomial (MvPolynomial (Fin 2) ℂ))
    (hdeg : 0 < f₁.natDegree ∨ 0 < f₂.natDegree) (x : Fin 3 → ℂ)
    (hf₁ : f₁.eval₂ (MvPolynomial.eval ![x 0, x 1]) (x 2) = 0)
    (hf₂ : f₂.eval₂ (MvPolynomial.eval ![x 0, x 1]) (x 2) = 0) :
    MvPolynomial.eval ![x 0, x 1] (Polynomial.resultant f₁ f₂) = 0 := by
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f₁ f₂ le_rfl le_rfl
    (hdeg.imp Nat.ne_of_gt Nat.ne_of_gt)
  have h := congrArg (Polynomial.eval₂RingHom (MvPolynomial.eval ![x 0, x 1]) (x 2)) hpq
  simpa [Polynomial.coe_eval₂RingHom, map_add, map_mul, hf₁, hf₂] using h.symm

/-- Every common affine zero `(x₁, x₂, x₃)` of `f₁` and `f₂` (with at least one having positive
`x₃`-degree) projects onto the plane curve defined by `Polynomial.resultant f₁ f₂`. -/
theorem mem_planeCurveLocus_resultant (f₁ f₂ : Polynomial (MvPolynomial (Fin 2) ℂ))
    (hdeg : 0 < f₁.natDegree ∨ 0 < f₂.natDegree) (x : Fin 3 → ℂ)
    (hf₁ : f₁.eval₂ (MvPolynomial.eval ![x 0, x 1]) (x 2) = 0)
    (hf₂ : f₂.eval₂ (MvPolynomial.eval ![x 0, x 1]) (x 2) = 0) :
    ![x 0, x 1] ∈ planeCurveLocus (Polynomial.resultant f₁ f₂) := by
  rw [mem_planeCurveLocus]
  exact remark_R_algoritmo_resultant f₁ f₂ hdeg x hf₁ hf₂

/-- Affine shear `(x₁, x₂, x₃) ↦ (x₁ + c x₂, x₂, x₃)` in `ℂ³`. -/
@[nolint defsWithUnderscore]
def affineShear (c : ℂ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![x 0 + c * x 1, x 1, x 2]

theorem affineShear_def (c : ℂ) (x : Fin 3 → ℂ) :
    affineShear c x = ![x 0 + c * x 1, x 1, x 2] := by
  rw [affineShear]

@[simp]
theorem affineShear_zero (c : ℂ) (x : Fin 3 → ℂ) : affineShear c x 0 = x 0 + c * x 1 := by
  rw [affineShear_def]; rfl

@[simp]
theorem affineShear_one (c : ℂ) (x : Fin 3 → ℂ) : affineShear c x 1 = x 1 := by
  rw [affineShear_def]; rfl

@[simp]
theorem affineShear_two (c : ℂ) (x : Fin 3 → ℂ) : affineShear c x 2 = x 2 := by
  rw [affineShear_def]; rfl

theorem affineShear_comp (c₁ c₂ : ℂ) (x : Fin 3 → ℂ) :
    affineShear c₁ (affineShear c₂ x) = affineShear (c₁ + c₂) x := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, affineShear_zero, affineShear_one]
    ring
  · simp
  · simp

theorem affineShear_neg_cancel (c : ℂ) (x : Fin 3 → ℂ) :
    affineShear (-c) (affineShear c x) = x := by
  ext i
  fin_cases i <;> simp

private noncomputable def shearAlgHom (c : ℂ) :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1,
      MvPolynomial.X 1, MvPolynomial.X 2]

private lemma shearAlgHom_comp (c₁ c₂ : ℂ) :
    (shearAlgHom c₁).comp (shearAlgHom c₂) = shearAlgHom (c₁ + c₂) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [shearAlgHom, map_add, add_mul, add_assoc]
  · simp [shearAlgHom]
  · simp [shearAlgHom]

private lemma shearAlgHom_zero : shearAlgHom 0 = AlgHom.id ℂ (MvPolynomial (Fin 3) ℂ) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [shearAlgHom]

/-- The `ℂ`-algebra automorphism of `ℂ[x₁, x₂, x₃]` induced by the linear shear
`(x₁, x₂, x₃) ↦ (x₁ + c x₂, x₂, x₃)`. -/
@[nolint defsWithUnderscore]
noncomputable def shearAlgEquiv (c : ℂ) :
    MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  AlgEquiv.ofAlgHom (shearAlgHom c) (shearAlgHom (-c))
    (by rw [shearAlgHom_comp, add_neg_cancel, shearAlgHom_zero])
    (by rw [shearAlgHom_comp, neg_add_cancel, shearAlgHom_zero])

@[simp]
theorem shearAlgEquiv_X_zero (c : ℂ) :
    shearAlgEquiv c (MvPolynomial.X 0) =
      MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 := by
  change shearAlgHom c (MvPolynomial.X 0) = _
  simp [shearAlgHom]

@[simp]
theorem shearAlgEquiv_X_one (c : ℂ) :
    shearAlgEquiv c (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  change shearAlgHom c (MvPolynomial.X 1) = _
  simp [shearAlgHom]

@[simp]
theorem shearAlgEquiv_X_two (c : ℂ) :
    shearAlgEquiv c (MvPolynomial.X 2) = MvPolynomial.X 2 := by
  change shearAlgHom c (MvPolynomial.X 2) = _
  simp [shearAlgHom]

theorem shearAlgEquiv_symm (c : ℂ) : (shearAlgEquiv c).symm = shearAlgEquiv (-c) :=
  AlgEquiv.ext fun _ ↦ rfl

/-- Evaluation of `shearAlgEquiv c p` at `x` equals evaluation of `p` at `affineShear c x`. -/
theorem eval_shearAlgEquiv (c : ℂ) (x : Fin 3 → ℂ) (p : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval x (shearAlgEquiv c p) = MvPolynomial.eval (affineShear c x) p := by
  have hcomp :
      (MvPolynomial.aeval (R := ℂ) x).comp (shearAlgEquiv c).toAlgHom =
        MvPolynomial.aeval (affineShear c x) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  have h := AlgHom.congr_fun hcomp p
  simpa [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using h

/-- Pushing an ideal forward by `shearAlgEquiv c` pulls its zero locus back by `affineShear c`. -/
theorem mem_spaceCurveLocus_map_shearAlgEquiv (c : ℂ) (I : Ideal (MvPolynomial (Fin 3) ℂ))
    (x : Fin 3 → ℂ) :
    x ∈ spaceCurveLocus (I.map (shearAlgEquiv c).toRingHom) ↔
      affineShear c x ∈ spaceCurveLocus I := by
  simp only [mem_spaceCurveLocus]
  constructor
  · intro hx p hp
    rw [← eval_shearAlgEquiv]
    exact hx _ (Ideal.mem_map_of_mem _ hp)
  · intro hx q hq
    have hmem : (shearAlgEquiv c).symm q ∈ I := by
      rcases (Ideal.mem_map_iff_of_surjective _ (shearAlgEquiv c).surjective).mp hq with
        ⟨p, hp, rfl⟩
      simpa using hp
    have hev := hx _ hmem
    rw [← eval_shearAlgEquiv, AlgEquiv.apply_symm_apply] at hev
    exact hev

/-- Invertible projective linear shear `(v₀, v₁, v₂, v₃) ↦ (v₀ + c v₁, v₁, v₂, v₃)` on `ℂ⁴`. -/
@[nolint defsWithUnderscore]
def projShearLinearEquiv (c : ℂ) : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  { toFun := fun v ↦ ![v 0 + c * v 1, v 1, v 2, v 3]
    invFun := fun v ↦ ![v 0 - c * v 1, v 1, v 2, v 3]
    left_inv := fun v ↦ by ext i; fin_cases i <;> simp
    right_inv := fun v ↦ by ext i; fin_cases i <;> simp
    map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]; ring
    map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [mul_add]; ring }

theorem projShearLinearEquiv_apply (c : ℂ) (v : Fin 4 → ℂ) :
    projShearLinearEquiv c v = ![v 0 + c * v 1, v 1, v 2, v 3] := by
  rw [projShearLinearEquiv]
  rfl

/-- Projective linear shear `(x₁ : x₂ : x₃ : x₄) ↦ (x₁ + c x₂ : x₂ : x₃ : x₄)` on `ℙ³(ℂ)`. -/
@[nolint defsWithUnderscore]
noncomputable def projShear (c : ℂ) : ℙ ℂ (Fin 4 → ℂ) → ℙ ℂ (Fin 4 → ℂ) :=
  Projectivization.map (projShearLinearEquiv c).toLinearMap (projShearLinearEquiv c).injective

theorem projShear_mk (c : ℂ) {v : Fin 4 → ℂ} (hv : v ≠ 0) :
    projShear c (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (projShearLinearEquiv c v)
        (fun h ↦ hv ((projShearLinearEquiv c).injective (h.trans (map_zero _).symm))) := by
  rw [projShear, Projectivization.map_mk]
  rfl

/-- A nonzero linear shear `(x₁, x₂, x₃) ↦ (x₁ + c x₂, x₂, x₃)` induces a reversible `ℂ`-algebra
automorphism with inverse `shearAlgEquiv (-c)` and a reversible projective transformation mapping
the non-standard point at infinity `(0 : 1 : m₃ : 0)` to the standard-form point at infinity
`(1 : c⁻¹ : m₃ * c⁻¹ : 0)`. -/
theorem remark_R_algoritmo2_linear_coord_change {c : ℂ} (hc : c ≠ 0) (m₃ : ℂ) :
    projShear c
        (Projectivization.mk ℂ ![0, 1, m₃, 0]
          (by intro h; have := congrFun h 1; simp at this)) =
      Projectivization.mk ℂ ![1, c⁻¹, m₃ * c⁻¹, 0]
        (by intro h; have := congrFun h 0; simp at this) ∧
      (∀ L : ℙ ℂ (Fin 4 → ℂ), projShear (-c) (projShear c L) = L) ∧
      (shearAlgEquiv c).symm = shearAlgEquiv (-c) := by
  refine ⟨?_, ?_, shearAlgEquiv_symm c⟩
  · rw [projShear_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨c, ?_⟩
    ext i
    fin_cases i
    · simp [projShearLinearEquiv_apply]
    · simp [projShearLinearEquiv_apply, mul_inv_cancel₀ hc]
    · simp [projShearLinearEquiv_apply]
      field_simp [hc]
    · simp [projShearLinearEquiv_apply]
  · intro L
    induction L using Projectivization.ind with
    | h v hv =>
        rw [projShear_mk, projShear_mk, Projectivization.mk_eq_mk_iff']
        refine ⟨1, ?_⟩
        ext i
        fin_cases i <;> simp [projShearLinearEquiv_apply]

end Papers.arxiv_2503_03390
