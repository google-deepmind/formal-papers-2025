module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Florian Fürnsinn, Daniel
   Vargas-Montoya, Wadim Zudilin, "Galois Groups of Apéry-like Series Modulo Primes",
   arXiv:2510.23298, https://arxiv.org/abs/2510.23298, DOI:
   https://doi.org/10.1017/S0004972725100932. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23298.LaurentBridge

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Quadratic

/-!
# Galois Groups and Truncation Factorizations for the Almkvist–Zudilin Series Modulo Primes

This module formalizes under standard Lean axioms the Galois-group and polynomial-factorization
theorems for the Almkvist–Zudilin generating series modulo primes (Theorem 4 and Section 3.2)
from `arXiv:2510.23298`.

## Main declarations

* **Rational parameterization & quadratic extension (Section 3.2)**:
  - `azT`, `azFt`, `azDiscPoly`, `azDiscFt`, `azSqrtGen`: canonical realization of
    `t_ξ = x / ((1 + x)(1 - 8x))`, `𝔽_p(t_ξ)`, discriminant `81t_ξ^2 + 14t_ξ + 1`, and square-root
    generator `16 t_ξ x + 7 t_ξ + 1`.
  - `az_isQuadraticExtension`, `azSigma`, `azSigma_ne_one`, `azSigma_mul_self`, `azSigma_X`:
    quadratic extension and nontrivial Galois involution `σ_ξ : x ↦ -1 / (8x)` for every odd prime
    `p` (including `p = 3`).
* **Symmetry of `H_p` & Galois group over `𝔽_p(t_ξ)` (Section 3.2)**:
  - `HPoly_ratFunc_eq_azHom`, `HPoly_ratFunc_eq_azSigma_mul_pow`: palindromic Möbius symmetry
    `H_p = σ_ξ(H_p) * x^{p - 1}` for every odd prime `p`.
  - `az_franelSqField_isAbelianGalois`, `az_gal_of_mod_eight_eq_three_or_seven`,
    `az_gal_of_mod_eight_eq_five`, `az_gal_of_mod_eight_eq_one`: abelian Galois property and
    classification of `Gal(𝔽_p(x, h^2) / 𝔽_p(t_ξ))` modulo `8` for all odd primes `p`.
* **Main Almkvist–Zudilin theorem (Theorem 4)**:
  - `az_kummerRange_eq_squaresSubgroup`, `az_kummerRange_eq_top`, `azPoly_eq_sq`,
    `azPoly_eq_disc_mul_sq`, `thm_az`: `A_{ξ, p} = B_{ξ, p}^2` and
    `Gal(𝔽_p(t, f_ξ) / 𝔽_p(t)) = S` for `p ≡ 1, 3 (mod 8)` (including `p = 3`), versus
    `A_{ξ, p} = (81t^2 + 14t + 1) B_{ξ, p}^2` and `Gal(𝔽_p(t, f_ξ) / 𝔽_p(t)) = 𝔽_pˣ` for
    `p ≡ 5, 7 (mod 8)`.

## Source correspondence

`apery.tex`:
* Introduction, Theorem 4 (L292–303).
* Almkvist–Zudilin subsection, Section 3.2 (L528–547).

## Formalization notes

* Section 3.2 (L531): the prose states "`-1` is a square if and only if
  `p ≡ 1, 3 (mod 5)`" (a typographical slip for `p ≡ 1 (mod 4)`); the refutations at `p = 3, 5, 11`
  and repaired criterion `isSquare_neg_one_iff` are formalized in `QuadraticResidues.lean`, and all
  displayed Galois-group and factorization claims in Section 3.2 and Theorem 4 hold as stated for
  every odd prime `p`.
-/

public section

namespace Papers.arxiv_2510_23298

open IntermediateField Polynomial
open scoped LaurentSeries PowerSeries

section AZSetup

private theorem zmod_ne_zero_of_prime_ne {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q) :
    (q : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hdvd ↦ hpq ((Nat.prime_dvd_prime_iff_eq Fact.out hq).mp hdvd)

private theorem neZero_two_of_ne_two {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    [Algebra (ZMod p) F] : NeZero (2 : F) :=
  ⟨by
    have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
    simpa [map_ofNat] using (algebraMap (ZMod p) F).injective.ne h2⟩

private theorem eight_ratFunc_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (8 : RatFunc (ZMod p)) ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h8_z : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  simpa [map_ofNat] using (algebraMap (ZMod p) (RatFunc (ZMod p))).injective.ne h8_z

/-- Numerator polynomial `X` of the Almkvist–Zudilin rational substitution. -/
noncomputable def azNumPoly (p : ℕ) : (ZMod p)[X] :=
  Polynomial.X

/-- Definitional unfolding of `azNumPoly`. -/
theorem azNumPoly_def (p : ℕ) : azNumPoly p = Polynomial.X := by rfl

/-- Denominator polynomial `(1 + X)(1 - 8X)` of the Almkvist–Zudilin rational substitution. -/
noncomputable def azDenPoly (p : ℕ) : (ZMod p)[X] :=
  (1 + Polynomial.X) * (1 - 8 * Polynomial.X)

/-- Definitional unfolding of `azDenPoly`. -/
theorem azDenPoly_def (p : ℕ) :
    azDenPoly p = (1 + Polynomial.X) * (1 - 8 * Polynomial.X) := by rfl

/-- `azDenPoly p` has constant coefficient `1`, hence is nonzero for every prime `p`. -/
theorem azDenPoly_ne_zero (p : ℕ) [Fact p.Prime] : azDenPoly p ≠ 0 := by
  intro h0
  have hc := congrArg (fun P : (ZMod p)[X] ↦ P.coeff 0) h0
  rw [azDenPoly_def, Polynomial.mul_coeff_zero] at hc
  simp at hc

/-- Discriminant polynomial `81X^2 + 14X + 1` for the Almkvist–Zudilin sequence. -/
noncomputable def azDiscPoly (p : ℕ) : (ZMod p)[X] :=
  81 * Polynomial.X ^ 2 + 14 * Polynomial.X + 1

/-- Definitional unfolding of `azDiscPoly`. -/
theorem azDiscPoly_def (p : ℕ) :
    azDiscPoly p = 81 * Polynomial.X ^ 2 + 14 * Polynomial.X + 1 := by rfl

/-- Rational parameter `t_ξ = X / ((1 + X)(1 - 8X))` in `RatFunc (ZMod p)`. -/
noncomputable def azT (p : ℕ) [Fact p.Prime] : RatFunc (ZMod p) :=
  algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azNumPoly p) /
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azDenPoly p)

/-- Definitional unfolding of `azT`. -/
theorem azT_def (p : ℕ) [Fact p.Prime] :
    azT p =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azNumPoly p) /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azDenPoly p) := by rfl

/-- Explicit rational-function formula `azT p = X / ((1 + X)(1 - 8X))`. -/
theorem azT_eq (p : ℕ) [Fact p.Prime] :
    azT p = RatFunc.X / ((1 + RatFunc.X) * (1 - 8 * RatFunc.X)) := by
  rw [azT_def, azNumPoly_def, azDenPoly_def]
  simp [RatFunc.algebraMap_X, map_ofNat]

/-- `azT p` is nonzero for every prime `p`. -/
theorem azT_ne_zero (p : ℕ) [Fact p.Prime] : azT p ≠ 0 := by
  rw [azT_def]
  refine div_ne_zero ?_ ?_
  · rw [azNumPoly_def, RatFunc.algebraMap_X]
    exact RatFunc.X_ne_zero
  · simpa [_root_.map_eq_zero] using azDenPoly_ne_zero p

/-- Base subfield `𝔽_p(t_ξ) = (ZMod p)⟮azT p⟯` inside `RatFunc (ZMod p)`. -/
noncomputable abbrev azFt (p : ℕ) [Fact p.Prime] :
    IntermediateField (ZMod p) (RatFunc (ZMod p)) :=
  (ZMod p)⟮azT p⟯

private theorem azSubst_clear (p : ℕ) [Fact p.Prime] :
    (azDenPoly p : (ZMod p)⟦X⟧) * azSubst p = (azNumPoly p : (ZMod p)⟦X⟧) := by
  rw [azDenPoly_def, azNumPoly_def]
  exact (azSubst_spec p).2.2

private theorem azSeries_subst_den (p : ℕ) :
    (azSeries p).subst (azSubst p) = (azDenPoly p : (ZMod p)⟦X⟧) * franelSeries p ^ 2 := by
  rw [azDenPoly_def]
  exact azSeries_subst p

/-- Canonical `(ZMod p)`-algebra isomorphism `RatFunc (ZMod p) ≃ₐ[ZMod p] azFt p` sending
`X ↦ azT p`. -/
noncomputable def azSubstEquiv (p : ℕ) [Fact p.Prime] :
    RatFunc (ZMod p) ≃ₐ[ZMod p] azFt p :=
  ratFuncSubstEquiv (azDenPoly_ne_zero p) (azSubst_spec p).1
    (by rw [(azSubst_spec p).2.1]; exact one_ne_zero) (azSubst_clear p)

private theorem coe_azSubstEquiv (p : ℕ) [Fact p.Prime] (r : RatFunc (ZMod p)) :
    (azSubstEquiv p r : RatFunc (ZMod p)) =
      ratFuncSubstHom (azDenPoly_ne_zero p) (azSubst_spec p).1
        (by rw [(azSubst_spec p).2.1]; exact one_ne_zero) (azSubst_clear p) r :=
  coe_ratFuncSubstEquiv _ _ _ _ r

private theorem isSquare_azSubstEquiv_poly_iff (p : ℕ) [Fact p.Prime] (P : (ZMod p)[X]) :
    IsSquare (azSubstEquiv p (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) P)) ↔ IsSquare P :=
  isSquare_ratFuncSubstEquiv_iff _ _ _ _ P

/-- Discriminant element `81 t_ξ^2 + 14 t_ξ + 1` in `azFt p`. -/
noncomputable def azDiscFt (p : ℕ) [Fact p.Prime] : azFt p :=
  azSubstEquiv p (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azDiscPoly p))

/-- Definitional unfolding of `azDiscFt`. -/
theorem azDiscFt_def (p : ℕ) [Fact p.Prime] :
    azDiscFt p = azSubstEquiv p (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azDiscPoly p)) :=
  by rfl

/-- Coercing `azDiscFt p` into `RatFunc (ZMod p)` gives `81 * azT p ^ 2 + 14 * azT p + 1`. -/
theorem coe_azDiscFt (p : ℕ) [Fact p.Prime] :
    (azDiscFt p : RatFunc (ZMod p)) = 81 * azT p ^ 2 + 14 * azT p + 1 := by
  rw [azDiscFt_def, coe_azSubstEquiv, ratFuncSubstHom_algebraMap, ← azT_def, azDiscPoly_def]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X]

/-- Square-root generator `16 * azT p * X + 7 * azT p + 1` of `RatFunc (ZMod p)` over `azFt p`. -/
noncomputable def azSqrtGen (p : ℕ) [Fact p.Prime] : RatFunc (ZMod p) :=
  16 * azT p * RatFunc.X + 7 * azT p + 1

/-- Definitional unfolding of `azSqrtGen`. -/
theorem azSqrtGen_def (p : ℕ) [Fact p.Prime] :
    azSqrtGen p = 16 * azT p * RatFunc.X + 7 * azT p + 1 := by rfl

/-- The modulo-`p` Almkvist–Zudilin power series coerced into `(ZMod p)⸨X⸩`. -/
noncomputable def azLaurent (p : ℕ) : (ZMod p)⸨X⸩ :=
  ((azSeries p : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)

/-- Definitional unfolding of `azLaurent`. -/
theorem azLaurent_def (p : ℕ) :
    azLaurent p = ((azSeries p : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) := by rfl

/-- Intrinsic field extension `𝔽_p(t)(f_ξ) = (RatFunc (ZMod p))⟮azLaurent p⟯` inside
`(ZMod p)⸨X⸩`. -/
noncomputable abbrev azLaurentField (p : ℕ) [Fact p.Prime] :
    IntermediateField (RatFunc (ZMod p)) ((ZMod p)⸨X⸩) :=
  (RatFunc (ZMod p))⟮azLaurent p⟯

/-- Canonical generator `f_ξ` of `azLaurentField p` over `RatFunc (ZMod p)`. -/
noncomputable def azLaurentGen (p : ℕ) [Fact p.Prime] : azLaurentField p :=
  IntermediateField.AdjoinSimple.gen (RatFunc (ZMod p)) (azLaurent p)

/-- Definitional unfolding of `azLaurentGen`. -/
theorem azLaurentGen_def (p : ℕ) [Fact p.Prime] :
    azLaurentGen p = IntermediateField.AdjoinSimple.gen (RatFunc (ZMod p)) (azLaurent p) := by rfl

/-- Parameterized Almkvist–Zudilin element `(1 + X)(1 - 8X) * h^2` inside `franelSqField p`. -/
noncomputable def azParamElem (p : ℕ) [Fact p.Prime] : franelSqField p :=
  algebraMap (RatFunc (ZMod p)) (franelSqField p)
    (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azDenPoly p)) * franelSqGen p

/-- Definitional unfolding of `azParamElem`. -/
theorem azParamElem_def (p : ℕ) [Fact p.Prime] :
    azParamElem p =
      algebraMap (RatFunc (ZMod p)) (franelSqField p)
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azDenPoly p)) * franelSqGen p := by rfl

end AZSetup

section AZQuadraticAndSymmetry

private theorem eq_top_of_ratFunc_X_mem {K : Type*} [Field K]
    {Ft : IntermediateField K (RatFunc K)} {E : IntermediateField Ft (RatFunc K)}
    (hX : RatFunc.X ∈ E) : E = ⊤ := by
  have hadj : (K⟮(RatFunc.X : RatFunc K)⟯ : IntermediateField K (RatFunc K)) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective K[X] r
    have hpol : ∀ R : K[X], algebraMap K[X] (RatFunc K) R ∈
        (K⟮(RatFunc.X : RatFunc K)⟯ : IntermediateField K (RatFunc K)) := fun R ↦ by
      induction R using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact IntermediateField.add_mem _ hp hq
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C]
        exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ a)
          (IntermediateField.pow_mem _ (IntermediateField.mem_adjoin_simple_self _ _) n)
    exact IntermediateField.div_mem _ (hpol P) (hpol Q)
  have hle : K⟮(RatFunc.X : RatFunc K)⟯ ≤ E.restrictScalars K :=
    IntermediateField.adjoin_simple_le_iff.mpr ((IntermediateField.mem_restrictScalars K).mpr hX)
  rw [hadj] at hle
  have htop : E.restrictScalars K = ⊤ := top_le_iff.mp hle
  rw [eq_top_iff]
  intro r _
  exact (IntermediateField.mem_restrictScalars K).mp
    (by rw [htop]; exact IntermediateField.mem_top)

private theorem azDiscPoly_three_eq :
    azDiscPoly 3 = Polynomial.C (2 : ZMod 3) * Polynomial.X + Polynomial.C 1 := by
  have h81 : (81 : ZMod 3) = 0 := by decide
  have h14 : (14 : ZMod 3) = 2 := by decide
  rw [azDiscPoly_def, ← map_ofNat Polynomial.C 81, ← map_ofNat Polynomial.C 14,
    ← map_one Polynomial.C, h81, h14, map_zero, zero_mul, zero_add]

private theorem zmod3_two_mul_two : (2 : ZMod 3) * 2 = 1 := by decide

/-- For every odd prime `p` (including `p = 3`), `azDiscPoly p` is squarefree. -/
theorem azDiscPoly_squarefree {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Squarefree (azDiscPoly p) := by
  by_cases hp3 : p = 3
  · subst hp3
    have hder : (azDiscPoly 3).derivative = Polynomial.C (2 : ZMod 3) := by
      rw [azDiscPoly_three_eq, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_C, zero_mul,
        zero_add, mul_one, add_zero]
    have hsep : (azDiscPoly 3).Separable :=
      ⟨0, Polynomial.C (2 : ZMod 3), by
        rw [hder, zero_mul, zero_add, ← map_mul, zmod3_two_mul_two, map_one]⟩
    exact hsep.squarefree
  · have hquad : azDiscPoly p =
        Polynomial.C 81 * Polynomial.X ^ 2 + Polynomial.C 14 * Polynomial.X + Polynomial.C 1 := by
      rw [azDiscPoly_def, map_ofNat, map_ofNat, map_one]
    have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
    have hdisc_eq : discrim (81 : ZMod p) 14 1 = -((2 : ZMod p) ^ 7) := by
      rw [discrim]; norm_num
    have hdisc_ne : discrim (81 : ZMod p) 14 1 ≠ 0 := by
      rw [hdisc_eq]
      exact neg_ne_zero.mpr (pow_ne_zero 7 h2)
    rw [hquad]
    exact (Polynomial.separable_quadratic_of_isUnit_discrim hdisc_ne.isUnit).squarefree

/-- For every odd prime `p`, `0 < (azDiscPoly p).natDegree`. -/
theorem azDiscPoly_natDegree_pos {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    0 < (azDiscPoly p).natDegree := by
  by_cases hp3 : p = 3
  · subst hp3
    have h2_ne : (2 : ZMod 3) ≠ 0 := by decide +revert
    rw [azDiscPoly_three_eq, Polynomial.natDegree_linear h2_ne]
    decide
  · have h3 : (3 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_three hp3
    have h81 : (81 : ZMod p) ≠ 0 := by
      rw [show (81 : ZMod p) = (3 : ZMod p) ^ 4 by norm_num]; exact pow_ne_zero 4 h3
    have hquad : azDiscPoly p =
        Polynomial.C 81 * Polynomial.X ^ 2 + Polynomial.C 14 * Polynomial.X + Polynomial.C 1 := by
      rw [azDiscPoly_def, map_ofNat, map_ofNat, map_one]
    rw [hquad, Polynomial.natDegree_quadratic h81]
    decide

/-- For every odd prime `p`, `azDiscPoly p` is not a square in `(ZMod p)[X]`. -/
theorem not_isSquare_azDiscPoly {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ IsSquare (azDiscPoly p) :=
  not_isSquare_of_squarefree_of_natDegree_pos (azDiscPoly_squarefree hp2)
    (azDiscPoly_natDegree_pos hp2)

/-- For every odd prime `p`, `azDiscFt p` is not a square in `azFt p`. -/
theorem not_isSquare_azDiscFt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ IsSquare (azDiscFt p) := by
  rw [azDiscFt_def, isSquare_azSubstEquiv_poly_iff]
  exact not_isSquare_azDiscPoly hp2

/-- Square identity `(16 t_ξ X + 7 t_ξ + 1)^2 = 81 t_ξ^2 + 14 t_ξ + 1` in `RatFunc (ZMod p)`. -/
theorem azSqrtGen_sq (p : ℕ) [Fact p.Prime] :
    azSqrtGen p ^ 2 = algebraMap (azFt p) (RatFunc (ZMod p)) (azDiscFt p) := by
  change azSqrtGen p ^ 2 = (azDiscFt p : RatFunc (ZMod p))
  rw [azSqrtGen_def, coe_azDiscFt]
  set D : RatFunc (ZMod p) := (1 + RatFunc.X) * (1 - 8 * RatFunc.X)
  have hden : D ≠ 0 := by
    have hrf : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azDenPoly p) ≠ 0 := by
      simpa [_root_.map_eq_zero] using azDenPoly_ne_zero p
    rwa [azDenPoly_def, map_mul, map_add, map_sub, map_one, map_mul, map_ofNat,
      RatFunc.algebraMap_X] at hrf
  have htD : azT p * D = RatFunc.X := by
    rw [azT_eq]; exact div_mul_cancel₀ RatFunc.X hden
  apply mul_right_cancel₀ (pow_ne_zero 2 hden)
  have h1 : (16 * azT p * RatFunc.X + 7 * azT p + 1) ^ 2 * D ^ 2 =
      (16 * RatFunc.X ^ 2 + 7 * RatFunc.X + D) ^ 2 := by
    have hlin : (16 * azT p * RatFunc.X + 7 * azT p + 1) * D =
        16 * RatFunc.X ^ 2 + 7 * RatFunc.X + D := by
      linear_combination (16 * RatFunc.X + 7) * htD
    rw [← mul_pow, hlin]
  have h2 : (81 * azT p ^ 2 + 14 * azT p + 1) * D ^ 2 =
      81 * RatFunc.X ^ 2 + 14 * RatFunc.X * D + D ^ 2 := by
    linear_combination (81 * (azT p * D + RatFunc.X) + 14 * D) * htD
  rw [h1, h2]
  dsimp [D]
  ring

/-- For every odd prime `p`, adjoining `azSqrtGen p` to `azFt p` yields all of
`RatFunc (ZMod p)`. -/
theorem adjoin_azSqrtGen_eq_top {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (azFt p)⟮azSqrtGen p⟯ = ⊤ := by
  apply eq_top_of_ratFunc_X_mem
  have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h16_z : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = (2 : ZMod p) ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  have h16_rf : (16 : RatFunc (ZMod p)) ≠ 0 := by
    simpa [map_ofNat] using (algebraMap (ZMod p) (RatFunc (ZMod p))).injective.ne h16_z
  have h16t : (16 * azT p : RatFunc (ZMod p)) ≠ 0 := mul_ne_zero h16_rf (azT_ne_zero p)
  have hX_eq : (RatFunc.X : RatFunc (ZMod p)) =
      (16 * azT p)⁻¹ * (azSqrtGen p - 7 * azT p - 1) := by
    apply mul_left_cancel₀ h16t
    rw [← mul_assoc, mul_inv_cancel₀ h16t, one_mul, azSqrtGen_def]
    ring
  rw [hX_eq]
  let E := (azFt p)⟮azSqrtGen p⟯
  have ht_mem : azT p ∈ E :=
    E.algebraMap_mem ⟨azT p, IntermediateField.mem_adjoin_simple_self _ _⟩
  have h16_mem : (16 : RatFunc (ZMod p)) ∈ E := by simp
  have h7_mem : (7 : RatFunc (ZMod p)) ∈ E := by simp
  exact E.mul_mem (E.inv_mem (E.mul_mem h16_mem ht_mem))
    (E.sub_mem (E.sub_mem (IntermediateField.mem_adjoin_simple_self _ _)
      (E.mul_mem h7_mem ht_mem)) E.one_mem)

/-- For every odd prime `p` (`p ≠ 2`), `RatFunc (ZMod p)` is a quadratic extension of `azFt p`
(Section 3.2). -/
theorem az_isQuadraticExtension {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Algebra.IsQuadraticExtension (azFt p) (RatFunc (ZMod p)) :=
  isQuadraticExtension_of_sq_eq_and_adjoin_eq_top (azSqrtGen_sq p)
    (not_isSquare_azDiscFt hp2) (adjoin_azSqrtGen_eq_top hp2)

/-- The nontrivial `azFt p`-automorphism `σ_ξ` of `RatFunc (ZMod p)` for `p ≠ 2`. -/
noncomputable def azSigma {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    RatFunc (ZMod p) ≃ₐ[azFt p] RatFunc (ZMod p) :=
  quadConjEquiv (azSqrtGen_sq p) (not_isSquare_azDiscFt hp2) (adjoin_azSqrtGen_eq_top hp2)

/-- `azSigma hp2` sends `azSqrtGen p` to `-azSqrtGen p`. -/
@[simp]
theorem azSigma_apply_sqrtGen {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    azSigma hp2 (azSqrtGen p) = -azSqrtGen p :=
  quadConjEquiv_apply_s _ _ _

/-- `azSigma hp2` is nontrivial (`≠ 1`). -/
theorem azSigma_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    azSigma hp2 ≠ 1 := by
  have := neZero_two_of_ne_two (F := RatFunc (ZMod p)) hp2
  exact quadConjEquiv_ne_one _ _ _

/-- `azSigma hp2` is an involution (`σ_ξ * σ_ξ = 1`). -/
theorem azSigma_mul_self {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    azSigma hp2 * azSigma hp2 = 1 := by
  have hs_int : IsIntegral (azFt p) (azSqrtGen p) :=
    IsIntegral.of_pow (by decide : 0 < 2) (by rw [azSqrtGen_sq]; exact isIntegral_algebraMap)
  have htop : Algebra.adjoin (azFt p) ({azSqrtGen p} : Set (RatFunc (ZMod p))) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hs_int.isAlgebraic,
      adjoin_azSqrtGen_eq_top hp2, IntermediateField.top_toSubalgebra]
  refine AlgEquiv.coe_toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top htop
    (Set.eqOn_singleton.mpr ?_))
  change azSigma hp2 (azSigma hp2 (azSqrtGen p)) = azSqrtGen p
  rw [azSigma_apply_sqrtGen, map_neg, azSigma_apply_sqrtGen, neg_neg]

/-- Explicit Möbius formula `σ_ξ(X) = -1 / (8X)` for every odd prime `p` (Section 3.2). -/
theorem azSigma_X {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    azSigma hp2 RatFunc.X = -(1 / (8 * RatFunc.X)) := by
  have hs := azSigma_apply_sqrtGen hp2
  have ht_fix : azSigma hp2 (azT p) = azT p :=
    (azSigma hp2).commutes ⟨azT p, IntermediateField.mem_adjoin_simple_self _ _⟩
  have h16_fix : azSigma hp2 (16 : RatFunc (ZMod p)) = 16 := by
    rw [show (16 : RatFunc (ZMod p)) =
      algebraMap (azFt p) (RatFunc (ZMod p)) (algebraMap (ZMod p) (azFt p) 16) by
        rw [← IsScalarTower.algebraMap_apply, map_ofNat],
      (azSigma hp2).commutes]
  have h7_fix : azSigma hp2 (7 : RatFunc (ZMod p)) = 7 := by
    rw [show (7 : RatFunc (ZMod p)) =
      algebraMap (azFt p) (RatFunc (ZMod p)) (algebraMap (ZMod p) (azFt p) 7) by
        rw [← IsScalarTower.algebraMap_apply, map_ofNat],
      (azSigma hp2).commutes]
  rw [azSqrtGen_def, map_add, map_add, map_mul, map_mul, map_mul, map_one,
    h16_fix, h7_fix, ht_fix] at hs
  have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h16_rf : (16 : RatFunc (ZMod p)) ≠ 0 := by
    have h16_z : (16 : ZMod p) ≠ 0 := by
      rw [show (16 : ZMod p) = (2 : ZMod p) ^ 4 by norm_num]; exact pow_ne_zero 4 h2
    simpa [map_ofNat] using (algebraMap (ZMod p) (RatFunc (ZMod p))).injective.ne h16_z
  have h8_rf := eight_ratFunc_ne_zero hp2
  have h16t : (16 * azT p : RatFunc (ZMod p)) ≠ 0 := mul_ne_zero h16_rf (azT_ne_zero p)
  have hden : ((1 + RatFunc.X) * (1 - 8 * RatFunc.X) : RatFunc (ZMod p)) ≠ 0 := by
    have hrf : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azDenPoly p) ≠ 0 := by
      simpa [_root_.map_eq_zero] using azDenPoly_ne_zero p
    rwa [azDenPoly_def, map_mul, map_add, map_sub, map_one, map_mul, map_ofNat,
      RatFunc.algebraMap_X] at hrf
  have hx0 : (RatFunc.X : RatFunc (ZMod p)) ≠ 0 := RatFunc.X_ne_zero
  have htD : azT p * ((1 + RatFunc.X) * (1 - 8 * RatFunc.X)) = RatFunc.X := by
    rw [azT_eq]; exact div_mul_cancel₀ RatFunc.X hden
  have h8x : (8 * RatFunc.X : RatFunc (ZMod p)) ≠ 0 := mul_ne_zero h8_rf hx0
  have hlhs : 16 * azT p * azSigma hp2 RatFunc.X =
      -16 * azT p * RatFunc.X - 14 * azT p - 2 := by
    linear_combination hs
  apply mul_left_cancel₀ h16t
  apply mul_right_cancel₀ (mul_ne_zero hden h8x)
  have h1 : 16 * azT p * -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X)) *
      ((1 + RatFunc.X) * (1 - 8 * RatFunc.X) * (8 * RatFunc.X)) = -16 * RatFunc.X := by
    have hinv : ((1 : RatFunc (ZMod p)) / (8 * RatFunc.X)) * (8 * RatFunc.X) = 1 :=
      one_div_mul_cancel h8x
    linear_combination -16 * azT p * ((1 + RatFunc.X) * (1 - 8 * RatFunc.X)) * hinv - 16 * htD
  rw [hlhs, h1]
  linear_combination (-16 * RatFunc.X - 14) * (8 * RatFunc.X) * htD

/-- Any `(ZMod p)`-algebra endomorphism `σ₀` of `RatFunc (ZMod p)` sending `X ↦ -1 / (8X)`
satisfies `H_p = σ₀(H_p) * X^{p - 1}` for every odd prime `p` (Section 3.2). -/
theorem HPoly_ratFunc_eq_azHom {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (σ₀ : RatFunc (ZMod p) →ₐ[ZMod p] RatFunc (ZMod p))
    (hσX : σ₀ RatFunc.X = -(1 / (8 * RatFunc.X))) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) =
      σ₀ (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) * RatFunc.X ^ (p - 1) := by
  have h8_rf : (8 : RatFunc (ZMod p)) ≠ 0 := eight_ratFunc_ne_zero hp2
  have hx0 : (RatFunc.X : RatFunc (ZMod p)) ≠ 0 := RatFunc.X_ne_zero
  have hUV : σ₀ RatFunc.X =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (-8 : ZMod p)⁻¹) /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) Polynomial.X := by
    rw [hσX, RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C,
      map_inv₀, map_neg, map_ofNat]
    field_simp [h8_rf, hx0]
  have hhom := algHom_HPoly_mul_pow_eq_homog σ₀ Polynomial.X_ne_zero hUV
  rw [RatFunc.algebraMap_X] at hhom
  have hsum :
      (∑ n ∈ Finset.range p,
        Polynomial.C ((HPoly p).coeff n) * Polynomial.C (-8 : ZMod p)⁻¹ ^ n *
          Polynomial.X ^ (p - 1 - n)) = HPoly p := by
    refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans (HPoly_az_revPoly_eq hp2)
    rw [← map_pow, ← map_mul]
  rw [hsum] at hhom
  exact hhom.symm

/-- Symmetry `H_p = σ_ξ(H_p) * X^{p - 1}` in `RatFunc (ZMod p)` for every odd prime `p`
(Section 3.2, `apery.tex:531`). -/
theorem HPoly_ratFunc_eq_azSigma_mul_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) =
      azSigma hp2 (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) *
        RatFunc.X ^ (p - 1) :=
  HPoly_ratFunc_eq_azHom hp2 ((azSigma hp2).toAlgHom.restrictScalars (ZMod p)) (azSigma_X hp2)

private theorem HPoly_ratFunc_azSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) =
      algebraMap (ZMod p) (RatFunc (ZMod p)) ((1 : (ZMod p)ˣ) : ZMod p) *
        azSigma hp2 (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) *
        RatFunc.X ^ (p - 1) := by
  rw [Units.val_one, map_one, one_mul]
  exact HPoly_ratFunc_eq_azSigma_mul_pow hp2

end AZQuadraticAndSymmetry

section AZTowerAndMainTheorem

/-- The unit `X` in `(RatFunc (ZMod p))ˣ`. -/
noncomputable def azCUnit (p : ℕ) [Fact p.Prime] : (RatFunc (ZMod p))ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- Definitional value of `azCUnit p`. -/
@[simp]
theorem val_azCUnit (p : ℕ) [Fact p.Prime] :
    (azCUnit p : RatFunc (ZMod p)) = RatFunc.X := by rfl

private theorem HPoly_ratFunc_azSym_unit {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) =
      algebraMap (ZMod p) (RatFunc (ZMod p)) ((1 : (ZMod p)ˣ) : ZMod p) *
        azSigma hp2 (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) *
        (azCUnit p : RatFunc (ZMod p)) ^ (p - 1) :=
  HPoly_ratFunc_azSym hp2

/-- The norm unit `k_ξ = -1 / 8` in `(ZMod p)ˣ` for `p ≠ 2`. -/
noncomputable def azNormUnit {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (ZMod p)ˣ :=
  have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  Units.mk0 (-(8 : ZMod p)⁻¹) (neg_ne_zero.mpr (inv_ne_zero h8))

/-- Underlying value of `(azNormUnit hp2)⁻¹` is `-8`. -/
theorem val_inv_azNormUnit {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (((azNormUnit hp2)⁻¹ : (ZMod p)ˣ) : ZMod p) = -8 := by
  change (-(8 : ZMod p)⁻¹)⁻¹ = -8
  rw [inv_neg, inv_inv]

/-- Norm identity `X * σ_ξ(X) = -1 / 8` in `RatFunc (ZMod p)`. -/
theorem azCUnit_mul_sigma {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (azCUnit p : RatFunc (ZMod p)) * azSigma hp2 (azCUnit p : RatFunc (ZMod p)) =
      algebraMap (ZMod p) (RatFunc (ZMod p)) (azNormUnit hp2 : ZMod p) := by
  have h8_rf : (8 : RatFunc (ZMod p)) ≠ 0 := eight_ratFunc_ne_zero hp2
  have hx0 : (RatFunc.X : RatFunc (ZMod p)) ≠ 0 := RatFunc.X_ne_zero
  rw [val_azCUnit, azSigma_X]
  change _ = algebraMap (ZMod p) (RatFunc (ZMod p)) (-(8 : ZMod p)⁻¹)
  rw [map_neg, map_inv₀, map_ofNat]
  field_simp [h8_rf, hx0]

private theorem azNormUnit_inv_pow_eq_one_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (azNormUnit hp2)⁻¹ ^ ((p - 1) / 2) = 1 ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  rw [← mem_squaresSubgroup_iff_pow_div_two_eq_one hp2, mem_squaresSubgroup_iff_isSquare_val,
    val_inv_azNormUnit, isSquare_neg_eight_iff hp2]

private theorem franelSqField_three_algEquiv_ratFunc :
    (have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     Nonempty (RatFunc (ZMod 3) ≃ₐ[azFt 3] franelSqField 3)) := by
  dsimp only
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsScalarTower (azFt 3) (RatFunc (ZMod 3)) (franelSqField 3) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hw := congrArg Subtype.val (franelSqGen_pow_div_two (p := 3) (by decide))
  rw [show (3 - 1) / 2 = 1 by decide, pow_one, franelSqGen_def,
    IntermediateField.AdjoinSimple.coe_gen] at hw
  have hbot : franelSqField 3 = ⊥ :=
    le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.mem_bot.mpr ⟨_, hw.symm⟩)) bot_le
  let φ := IsScalarTower.toAlgHom (azFt 3) (RatFunc (ZMod 3)) (franelSqField 3)
  refine ⟨AlgEquiv.ofBijective φ ⟨(algebraMap (RatFunc (ZMod 3)) (franelSqField 3)).injective,
    fun y ↦ ?_⟩⟩
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp (by rw [← hbot]; exact y.2)
  exact ⟨r, Subtype.ext hr⟩

private theorem az_gal_three_card_eq_two :
    (have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     Nat.card (RatFunc (ZMod 3) ≃ₐ[azFt 3] RatFunc (ZMod 3)) = 2) := by
  dsimp only
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let s := azSqrtGen 3
  have hs2 : s ^ 2 = algebraMap (azFt 3) (RatFunc (ZMod 3)) (azDiscFt 3) := azSqrtGen_sq 3
  have hs_top : (azFt 3)⟮s⟯ = ⊤ := adjoin_azSqrtGen_eq_top (p := 3) (by decide)
  have hs_int : IsIntegral (azFt 3) s :=
    IsIntegral.of_pow (by decide : 0 < 2) (by rw [hs2]; exact isIntegral_algebraMap)
  have htop_sub : Algebra.adjoin (azFt 3) ({s} : Set (RatFunc (ZMod 3))) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hs_int.isAlgebraic,
      hs_top, IntermediateField.top_toSubalgebra]
  have htwo : ∀ τ : RatFunc (ZMod 3) ≃ₐ[azFt 3] RatFunc (ZMod 3),
      τ = 1 ∨ τ = azSigma (p := 3) (by decide) := fun τ ↦ by
    have hτs : (τ s) ^ 2 = s ^ 2 := by rw [← map_pow, hs2, τ.commutes, ← hs2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hτs with hpos | hneg
    · left
      exact AlgEquiv.coe_toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top htop_sub
        (Set.eqOn_singleton.mpr hpos))
    · right
      exact AlgEquiv.coe_toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top htop_sub
        (Set.eqOn_singleton.mpr (hneg.trans (azSigma_apply_sqrtGen (p := 3) (by decide)).symm)))
  have hne : (1 : RatFunc (ZMod 3) ≃ₐ[azFt 3] RatFunc (ZMod 3)) ≠ azSigma (p := 3) (by decide) :=
    (azSigma_ne_one (p := 3) (by decide)).symm
  classical
  let e : (RatFunc (ZMod 3) ≃ₐ[azFt 3] RatFunc (ZMod 3)) ≃ Bool :=
    { toFun := fun τ ↦ decide (τ = 1)
      invFun := fun b ↦ if b then 1 else azSigma (p := 3) (by decide)
      left_inv := fun τ ↦ by
        rcases htwo τ with rfl | rfl
        · simp
        · simp [hne.symm]
      right_inv := fun b ↦ by
        cases b
        · simp [hne.symm]
        · simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- `𝔽_p(x, h^2) / 𝔽_p(t_ξ)` is an abelian Galois extension for every odd prime `p`. -/
theorem az_franelSqField_isAbelianGalois {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsAbelianGalois (azFt p) (franelSqField p) := by
  have : IsScalarTower (azFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  by_cases hp3 : p = 3
  · subst hp3
    obtain ⟨e⟩ := franelSqField_three_algEquiv_ratFunc
    have hquad := az_isQuadraticExtension (p := 3) (by decide)
    have : FiniteDimensional (azFt 3) (RatFunc (ZMod 3)) :=
      Module.finite_of_finrank_pos (by rw [hquad.finrank_eq_two]; decide)
    have : FiniteDimensional (azFt 3) (franelSqField 3) :=
      Module.Finite.of_surjective e.toLinearMap e.surjective
    have hfin : Module.finrank (azFt 3) (franelSqField 3) = 2 := by
      rw [← e.toLinearEquiv.finrank_eq, hquad.finrank_eq_two]
    let ge := e.autCongr
    have hcard : Nat.card (franelSqField 3 ≃ₐ[azFt 3] franelSqField 3) = 2 := by
      rw [← Nat.card_congr ge.toEquiv, az_gal_three_card_eq_two]
    have : IsGalois (azFt 3) (franelSqField 3) :=
      IsGalois.of_card_aut_eq_finrank (azFt 3) (franelSqField 3) (hcard.trans hfin.symm)
    have : Finite (franelSqField 3 ≃ₐ[azFt 3] franelSqField 3) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
    have hcyc : IsCyclic (franelSqField 3 ≃ₐ[azFt 3] franelSqField 3) :=
      isCyclic_of_prime_card (by rw [hcard])
    obtain ⟨g, hg⟩ := hcyc
    have : IsMulCommutative (franelSqField 3 ≃ₐ[azFt 3] franelSqField 3) :=
      ⟨⟨fun a b ↦ by
        obtain ⟨i, rfl⟩ := hg a; obtain ⟨j, rfl⟩ := hg b
        rw [← zpow_add, ← zpow_add, add_comm]⟩⟩
    exact {}
  · have := az_isQuadraticExtension hp2
    exact isAbelianGalois_top_bottom (Ft := azFt p) (Fx := RatFunc (ZMod p))
      (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p) (franelSqGen_pow_div_two hp2)
      (adjoin_franelSqGen_eq_top p) (HPoly_ratFunc_not_pow_prime hp2 hp3)
      (c := azCUnit p) (HPoly_ratFunc_azSym hp2) (azSigma_ne_one hp2) (Or.inl rfl)

/-- First branch of Section 3.2 (`p ≡ 3, 7 (mod 8)`, including `p = 3`):
`Gal(𝔽_p(x, h^2) / 𝔽_p(t_ξ))` is isomorphic both to `Multiplicative (ZMod (p - 1))` and to
`Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)`. -/
theorem az_gal_of_mod_eight_eq_three_or_seven {p : ℕ} [Fact p.Prime]
    (hp : p % 8 = 3 ∨ p % 8 = 7) :
    Nonempty ((franelSqField p ≃ₐ[azFt p] franelSqField p) ≃*
        Multiplicative (ZMod (p - 1))) ∧
      Nonempty ((franelSqField p ≃ₐ[azFt p] franelSqField p) ≃*
        Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)) := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 3 := by omega
  have : IsScalarTower (azFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  by_cases hp3 : p = 3
  · subst hp3
    obtain ⟨e⟩ := franelSqField_three_algEquiv_ratFunc
    let ge := e.autCongr
    have hcard : Nat.card (franelSqField 3 ≃ₐ[azFt 3] franelSqField 3) = 2 := by
      rw [← Nat.card_congr ge.toEquiv, az_gal_three_card_eq_two]
    have : Finite (franelSqField 3 ≃ₐ[azFt 3] franelSqField 3) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
    have hcyc : IsCyclic (franelSqField 3 ≃ₐ[azFt 3] franelSqField 3) :=
      isCyclic_of_prime_card (by rw [hcard])
    let ez : (franelSqField 3 ≃ₐ[azFt 3] franelSqField 3) ≃* Multiplicative (ZMod (3 - 1)) :=
      (zmodCyclicMulEquiv hcyc).symm.trans (by rw [hcard])
    have : Subsingleton (ZMod ((3 - 1) / 2)) := by
      change Subsingleton (ZMod 1); infer_instance
    let ep : Multiplicative (ZMod (3 - 1)) ≃*
        Multiplicative (ZMod ((3 - 1) / 2) × ZMod 2) :=
      { toFun := fun x ↦ Multiplicative.ofAdd (0, x.toAdd)
        invFun := fun y ↦ Multiplicative.ofAdd y.toAdd.2
        left_inv := fun _ ↦ rfl
        right_inv := fun y ↦ by
          have h0 : y.toAdd.1 = 0 := Subsingleton.elim _ _
          change Multiplicative.ofAdd (0, y.toAdd.2) = y
          rw [← h0, Prod.mk.eta]
          rfl
        map_mul' := fun _ _ ↦ rfl }
    exact ⟨⟨ez⟩, ⟨ez.trans ep⟩⟩
  · have := az_isQuadraticExtension hp2
    exact ⟨mulEquiv_gal_top_bottom_zmod_of_mod_four_eq_three hp2 (HPoly_ratFunc_ne_zero p)
        (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
        (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_azSym hp2)
        (azSigma_ne_one hp2) (Or.inl rfl) (azCUnit_mul_sigma hp2) hp4,
      mulEquiv_gal_top_bottom_prod_of_mod_four_eq_three hp2 (HPoly_ratFunc_ne_zero p)
        (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
        (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_azSym hp2)
        (azSigma_ne_one hp2) (Or.inl rfl) (azCUnit_mul_sigma hp2) hp4⟩

/-- Second branch of Section 3.2 (`p ≡ 5 (mod 8)`):
`Gal(𝔽_p(x, h^2) / 𝔽_p(t_ξ))` is cyclic and isomorphic to `Multiplicative (ZMod (p - 1))`. -/
theorem az_gal_of_mod_eight_eq_five {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    IsCyclic (franelSqField p ≃ₐ[azFt p] franelSqField p) ∧
      Nonempty ((franelSqField p ≃ₐ[azFt p] franelSqField p) ≃*
        Multiplicative (ZMod (p - 1))) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp4 : p % 4 = 1 := by omega
  have hne : (azNormUnit hp2)⁻¹ ^ ((p - 1) / 2) ≠ 1 := by
    rw [Ne, azNormUnit_inv_pow_eq_one_iff hp2]; omega
  have : IsScalarTower (azFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := az_isQuadraticExtension hp2
  exact ⟨isCyclic_gal_top_bottom_of_mod_four_eq_one_of_ne hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_azSym hp2)
      (azSigma_ne_one hp2) (Or.inl rfl) (azCUnit_mul_sigma hp2) hp4 hne,
    mulEquiv_gal_top_bottom_zmod_of_mod_four_eq_one_of_ne hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_azSym hp2)
      (azSigma_ne_one hp2) (Or.inl rfl) (azCUnit_mul_sigma hp2) hp4 hne⟩

/-- Third branch of Section 3.2 (`p ≡ 1 (mod 8)`):
`Gal(𝔽_p(x, h^2) / 𝔽_p(t_ξ))` is not cyclic and is isomorphic to
`Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)`. -/
theorem az_gal_of_mod_eight_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 8 = 1) :
    ¬ IsCyclic (franelSqField p ≃ₐ[azFt p] franelSqField p) ∧
      Nonempty ((franelSqField p ≃ₐ[azFt p] franelSqField p) ≃*
        Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp4 : p % 4 = 1 := by omega
  have heq : (azNormUnit hp2)⁻¹ ^ ((p - 1) / 2) = 1 :=
    (azNormUnit_inv_pow_eq_one_iff hp2).mpr (Or.inl hp)
  have : IsScalarTower (azFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := az_isQuadraticExtension hp2
  exact ⟨not_isCyclic_gal_top_bottom_of_mod_four_eq_one_of_eq hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_azSym hp2)
      (azSigma_ne_one hp2) (Or.inl rfl) (azCUnit_mul_sigma hp2) hp4 heq,
    mulEquiv_gal_top_bottom_prod_of_pow_eq hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_azSym hp2)
      (azSigma_ne_one hp2) (Or.inl rfl) (azCUnit_mul_sigma hp2) heq⟩

private noncomputable def azRhoUnit (p : ℕ) [Fact p.Prime] : (RatFunc (ZMod p))ˣ :=
  Units.mk0 (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azDenPoly p))
    (by simpa [_root_.map_eq_zero] using azDenPoly_ne_zero p)

private theorem azParamElem_eq_unit_mul_gen (p : ℕ) [Fact p.Prime] :
    azParamElem p =
      algebraMap (RatFunc (ZMod p)) (franelSqField p) (azRhoUnit p : RatFunc (ZMod p)) *
        franelSqGen p := by rfl

private theorem azRhoUnit_inv_mul_sigma_mul_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (azRhoUnit p : RatFunc (ZMod p))⁻¹ * azSigma hp2 (azRhoUnit p : RatFunc (ZMod p)) *
        (azCUnit p : RatFunc (ZMod p)) ^ 2 =
      algebraMap (ZMod p) (RatFunc (ZMod p)) (azNormUnit hp2 : ZMod p) := by
  have h8_rf : (8 : RatFunc (ZMod p)) ≠ 0 := eight_ratFunc_ne_zero hp2
  have hx0 : (RatFunc.X : RatFunc (ZMod p)) ≠ 0 := RatFunc.X_ne_zero
  have hρ0 : ((1 + RatFunc.X) * (1 - 8 * RatFunc.X) : RatFunc (ZMod p)) ≠ 0 := by
    have h := (azRhoUnit p).ne_zero
    change algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azDenPoly p) ≠ 0 at h
    rwa [azDenPoly_def, map_mul, map_add, map_sub, map_one, map_mul, map_ofNat,
      RatFunc.algebraMap_X] at h
  change (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azDenPoly p))⁻¹ *
      azSigma hp2 (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azDenPoly p)) *
      RatFunc.X ^ 2 = algebraMap (ZMod p) (RatFunc (ZMod p)) (-(8 : ZMod p)⁻¹)
  have h8_fix : azSigma hp2 (8 : RatFunc (ZMod p)) = 8 := by
    rw [show (8 : RatFunc (ZMod p)) =
      algebraMap (azFt p) (RatFunc (ZMod p)) (algebraMap (ZMod p) (azFt p) 8) by
        rw [← IsScalarTower.algebraMap_apply, map_ofNat],
      (azSigma hp2).commutes]
  rw [azDenPoly_def, map_mul, map_add, map_sub, map_one, map_mul, map_ofNat,
    RatFunc.algebraMap_X, map_mul, map_add, map_sub, map_one, map_mul, h8_fix, azSigma_X,
    map_neg, map_inv₀, map_ofNat]
  have hinv : ((1 : RatFunc (ZMod p)) / (8 * RatFunc.X)) * (8 * RatFunc.X) = 1 :=
    one_div_mul_cancel (mul_ne_zero h8_rf hx0)
  have hfac1 : (1 + -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X))) * (8 * RatFunc.X) =
      -(1 - 8 * RatFunc.X) := by
    linear_combination -hinv
  have hfac2 : (1 - 8 * -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X))) * RatFunc.X =
      1 + RatFunc.X := by
    linear_combination hinv
  have hprod : (1 + -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X))) *
      (1 - 8 * -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X))) *
      RatFunc.X ^ 2 * 8 = -((1 + RatFunc.X) * (1 - 8 * RatFunc.X)) := by
    calc (1 + -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X))) *
            (1 - 8 * -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X))) *
            RatFunc.X ^ 2 * 8
        = ((1 + -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X))) * (8 * RatFunc.X)) *
            ((1 - 8 * -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X))) * RatFunc.X) := by ring
      _ = -(1 - 8 * RatFunc.X) * (1 + RatFunc.X) := by rw [hfac1, hfac2]
      _ = -((1 + RatFunc.X) * (1 - 8 * RatFunc.X)) := by ring
  apply mul_right_cancel₀ h8_rf
  have hrhs : -(8 : RatFunc (ZMod p))⁻¹ * 8 = -1 := by
    rw [neg_mul, inv_mul_cancel₀ h8_rf]
  have hlhs : ((1 + RatFunc.X) * (1 - 8 * RatFunc.X))⁻¹ *
      ((1 + -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X))) *
        (1 - 8 * -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X)))) *
      RatFunc.X ^ 2 * 8 = -1 := by
    calc ((1 + RatFunc.X) * (1 - 8 * RatFunc.X))⁻¹ *
          ((1 + -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X))) *
            (1 - 8 * -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X)))) *
          RatFunc.X ^ 2 * 8
        = ((1 + RatFunc.X) * (1 - 8 * RatFunc.X))⁻¹ *
            ((1 + -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X))) *
              (1 - 8 * -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X))) *
              RatFunc.X ^ 2 * 8) := by ring
      _ = ((1 + RatFunc.X) * (1 - 8 * RatFunc.X))⁻¹ *
            -((1 + RatFunc.X) * (1 - 8 * RatFunc.X)) := by rw [hprod]
      _ = -1 := by rw [mul_neg, inv_mul_cancel₀ hρ0]
  rw [hlhs, hrhs]

/-- Degree of `azLaurentField p` over `RatFunc (ZMod p)` in the half-degree case
`p ≡ 1, 3 (mod 8)` (including `p = 3`). -/
theorem finrank_azLaurentField_of_first_set {p : ℕ} [Fact p.Prime]
    (hp : p % 8 = 1 ∨ p % 8 = 3) :
    Module.finrank (RatFunc (ZMod p)) (azLaurentField p) = (p - 1) / 2 := by
  by_cases hp3 : p = 3
  · subst hp3
    have hser1 : azSeries 3 = 1 := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_azSeries, map_one]
      · rw [coeff_azSeries, azCoeff_zmod_three_of_pos (Nat.pos_of_ne_zero hn),
          PowerSeries.coeff_one]
        simp only [hn, ↓reduceIte]
    have hL1 : azLaurent 3 = 1 := by
      rw [azLaurent_def, hser1, PowerSeries.coe_one]
    have hbot : azLaurentField 3 = ⊥ :=
      le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr (by rw [hL1]; exact one_mem _))
        bot_le
    let e : RatFunc (ZMod 3) ≃ₗ[RatFunc (ZMod 3)] azLaurentField 3 :=
      LinearEquiv.ofBijective (Algebra.linearMap (RatFunc (ZMod 3)) (azLaurentField 3))
        ⟨(algebraMap (RatFunc (ZMod 3)) (azLaurentField 3)).injective, fun y ↦ by
          obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp (by rw [← hbot]; exact y.2)
          exact ⟨r, Subtype.ext hr⟩⟩
    rw [← e.finrank_eq, Module.finrank_self]
  · have hp2 : p ≠ 2 := by omega
    have : IsScalarTower (azFt p) (RatFunc (ZMod p)) (franelSqField p) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have := az_isQuadraticExtension hp2
    have heq : (azNormUnit hp2)⁻¹ ^ ((p - 1) / 2) = 1 :=
      (azNormUnit_inv_pow_eq_one_iff hp2).mpr hp
    have htr := finrank_adjoin_laurent_eq_param (F_ps := azSeries p) (azDenPoly_ne_zero p)
      (azSubst_spec p).1 (by rw [(azSubst_spec p).2.1]; exact one_ne_zero)
      (azSubst_clear p) (azSeries_subst_den p)
    change Module.finrank (RatFunc (ZMod p)) (azLaurentField p) =
      Module.finrank (azFt p) ((azFt p)⟮azParamElem p⟯) at htr
    rw [htr, (finrank_adjoin_f_eq_div_two_iff_exists_liftInvolution_fix (Ft := azFt p)
      (Fx := RatFunc (ZMod p)) (M := franelSqField p) hp2
      (HPoly_ratFunc_ne_zero p) (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_azSym_unit hp2)
      (azSigma_ne_one hp2) (Or.inl rfl) (azRhoUnit p)
      (azParamElem_eq_unit_mul_gen p)).mpr ⟨(azNormUnit hp2)⁻¹, heq, ?_⟩]
    have hap := liftInvolution_apply_f (Ft := azFt p) (Fx := RatFunc (ZMod p))
      (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_azSym_unit hp2)
      (azNormUnit hp2)⁻¹ heq (azRhoUnit p) (azParamElem_eq_unit_mul_gen p)
    have hmul : ((azNormUnit hp2)⁻¹ * azNormUnit hp2 : (ZMod p)ˣ) = 1 := inv_mul_cancel _
    rw [azRhoUnit_inv_mul_sigma_mul_sq hp2,
      ← IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) (franelSqField p),
      ← map_mul, ← Units.val_mul, hmul, Units.val_one, RingHom.map_one,
      one_mul] at hap
    exact hap

private noncomputable def azLiftInvolution {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = 1) :
    franelSqField p ≃ₐ[azFt p] franelSqField p :=
  have : IsScalarTower (azFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := az_isQuadraticExtension hp2
  liftInvolution (Ft := azFt p) (Fx := RatFunc (ZMod p)) (M := franelSqField p)
    hp2 (HPoly_ratFunc_ne_zero p) (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_azSym_unit hp2) u hu

private theorem azLiftInvolution_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = 1) :
    azLiftInvolution hp2 hp3 u hu ≠ 1 := fun h1 ↦ by
  have : IsScalarTower (azFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := az_isQuadraticExtension hp2
  have hmem : azLiftInvolution hp2 hp3 u hu ∈
      (AlgEquiv.restrictScalarsHom (azFt p) :
        (franelSqField p ≃ₐ[RatFunc (ZMod p)] franelSqField p) →*
          (franelSqField p ≃ₐ[azFt p] franelSqField p)).range :=
    h1.symm ▸ Subgroup.one_mem _
  exact liftInvolution_notMem_range_restrictScalarsHom (Ft := azFt p) (Fx := RatFunc (ZMod p))
    (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p) (franelSqGen_pow_div_two hp2)
    (adjoin_franelSqGen_eq_top p) (HPoly_ratFunc_not_pow_prime hp2 hp3)
    (HPoly_ratFunc_azSym_unit hp2) (azSigma_ne_one hp2) u hu hmem

private theorem azLiftInvolution_mul_self_neg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hu : (-(azNormUnit hp2)⁻¹) ^ ((p - 1) / 2) = 1) :
    azLiftInvolution hp2 hp3 (-(azNormUnit hp2)⁻¹) hu *
      azLiftInvolution hp2 hp3 (-(azNormUnit hp2)⁻¹) hu = 1 := by
  have : IsScalarTower (azFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := az_isQuadraticExtension hp2
  rw [← sq, azLiftInvolution, liftInvolution_sq_eq_one_iff (Ft := azFt p)
    (Fx := RatFunc (ZMod p)) (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_azSym_unit hp2)
    (azCUnit_mul_sigma hp2) (-(azNormUnit hp2)⁻¹) hu]
  exact Or.inr rfl

private theorem azLiftInvolution_apply_paramElem_neg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (hu : (-(azNormUnit hp2)⁻¹) ^ ((p - 1) / 2) = 1) :
    azLiftInvolution hp2 hp3 (-(azNormUnit hp2)⁻¹) hu (azParamElem p) =
      -azParamElem p := by
  have : IsScalarTower (azFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := az_isQuadraticExtension hp2
  have hap := liftInvolution_apply_f (Ft := azFt p) (Fx := RatFunc (ZMod p))
    (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_azSym_unit hp2)
    (-(azNormUnit hp2)⁻¹) hu (azRhoUnit p) (azParamElem_eq_unit_mul_gen p)
  have hmul : (-(azNormUnit hp2)⁻¹ * azNormUnit hp2 : (ZMod p)ˣ) = -1 := by
    rw [neg_mul, inv_mul_cancel]
  rw [azRhoUnit_inv_mul_sigma_mul_sq hp2,
    ← IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) (franelSqField p),
    ← map_mul, ← Units.val_mul, hmul, Units.val_neg, Units.val_one,
    RingHom.map_neg, RingHom.map_one, neg_one_mul] at hap
  exact hap

private theorem finrank_azParam_of_mod_eight_eq_five {p : ℕ} [Fact p.Prime] (h5 : p % 8 = 5) :
    Module.finrank (azFt p) ((azFt p)⟮azParamElem p⟯) = p - 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp4 : p % 4 = 1 := by omega
  have : IsScalarTower (azFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := az_isQuadraticExtension hp2
  have hne : (azNormUnit hp2)⁻¹ ^ ((p - 1) / 2) ≠ 1 := by
    rw [Ne, azNormUnit_inv_pow_eq_one_iff hp2]; omega
  have hcyc := (az_gal_of_mod_eight_eq_five h5).1
  obtain ⟨ι, ⟨hι1, hι2, ⟨σ₂, rfl⟩, hιw⟩, _⟩ :=
    existsUnique_involution_mem_range_neg_w_of_mod_four_eq_one_of_ne (Ft := azFt p)
      (Fx := RatFunc (ZMod p)) (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_azSym_unit hp2)
      (azSigma_ne_one hp2) (Or.inl rfl) (azCUnit_mul_sigma hp2) hp4 hne
  refine finrank_adjoin_f_eq_sub_one_of_cyclic_neg (Ft := azFt p) (Fx := RatFunc (ZMod p))
    (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_azSym_unit hp2)
    (azSigma_ne_one hp2) (Or.inl rfl) (azParamElem_eq_unit_mul_gen p) hcyc hι1 hι2 ?_
  change σ₂ (azParamElem p) = -azParamElem p
  change σ₂ (franelSqGen p) = -franelSqGen p at hιw
  rw [azParamElem_eq_unit_mul_gen, map_mul, σ₂.commutes, hιw, mul_neg]

private theorem finrank_azParam_of_mod_eight_eq_seven {p : ℕ} [Fact p.Prime] (h7 : p % 8 = 7) :
    Module.finrank (azFt p) ((azFt p)⟮azParamElem p⟯) = p - 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp4 : p % 4 = 3 := by omega
  have : IsScalarTower (azFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := az_isQuadraticExtension hp2
  have hcyc := isCyclic_gal_top_bottom_of_mod_four_eq_three (Ft := azFt p)
    (Fx := RatFunc (ZMod p)) (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_azSym_unit hp2)
    (azSigma_ne_one hp2) (Or.inl rfl) (azCUnit_mul_sigma hp2) hp4
  have hu_pos : (-(azNormUnit hp2)⁻¹) ^ ((p - 1) / 2) = 1 := by
    rw [← mem_squaresSubgroup_iff_pow_div_two_eq_one hp2, mem_squaresSubgroup_iff_isSquare_val,
      Units.val_neg, val_inv_azNormUnit, neg_neg, isSquare_eight_iff hp2]
    exact Or.inr h7
  exact finrank_adjoin_f_eq_sub_one_of_cyclic_neg (Ft := azFt p) (Fx := RatFunc (ZMod p))
    (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_azSym_unit hp2)
    (azSigma_ne_one hp2) (Or.inl rfl) (azParamElem_eq_unit_mul_gen p) hcyc
    (azLiftInvolution_ne_one hp2 hp3 _ hu_pos)
    (azLiftInvolution_mul_self_neg hp2 hp3 hu_pos)
    (azLiftInvolution_apply_paramElem_neg hp2 hp3 hu_pos)

/-- Degree of `azLaurentField p` over `RatFunc (ZMod p)` in the full-degree case
`p ≡ 5, 7 (mod 8)`. -/
theorem finrank_azLaurentField_of_second_set {p : ℕ} [Fact p.Prime]
    (hp : p % 8 = 5 ∨ p % 8 = 7) :
    Module.finrank (RatFunc (ZMod p)) (azLaurentField p) = p - 1 := by
  have htr := finrank_adjoin_laurent_eq_param (F_ps := azSeries p) (azDenPoly_ne_zero p)
    (azSubst_spec p).1 (by rw [(azSubst_spec p).2.1]; exact one_ne_zero)
    (azSubst_clear p) (azSeries_subst_den p)
  change Module.finrank (RatFunc (ZMod p)) (azLaurentField p) =
    Module.finrank (azFt p) ((azFt p)⟮azParamElem p⟯) at htr
  rw [htr]
  rcases hp with h5 | h7
  · exact finrank_azParam_of_mod_eight_eq_five h5
  · exact finrank_azParam_of_mod_eight_eq_seven h7

/-- Canonical Kummer ratio embedding `Gal(azLaurentField p / RatFunc (ZMod p)) →* (ZMod p)ˣ`. -/
noncomputable def azKummerHom (p : ℕ) [Fact p.Prime] :
    (azLaurentField p ≃ₐ[RatFunc (ZMod p)] azLaurentField p) →* (ZMod p)ˣ :=
  kummerRatioHom (RatFunc (ZMod p)) (azLaurentField p) p (azLaurentGen p)
    (seriesLaurentGen_pow_sub_one (constantCoeff_azSeries p)
      (azSeries_eq_azPoly_mul_pow p)).1
    ⟨(algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azPoly p))⁻¹,
      (seriesLaurentGen_pow_sub_one (constantCoeff_azSeries p)
        (azSeries_eq_azPoly_mul_pow p)).2.symm⟩

private theorem adjoin_azLaurentGen_eq_top (p : ℕ) [Fact p.Prime] :
    (RatFunc (ZMod p))⟮azLaurentGen p⟯ = ⊤ := by
  rw [azLaurentGen_def]
  exact IntermediateField.adjoin_adjoinSimple_gen_eq_top _

/-- `azKummerHom p` is injective. -/
theorem azKummerHom_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (azKummerHom p) :=
  kummerRatioHom_injective (RatFunc (ZMod p)) (azLaurentField p) p (azLaurentGen p) _ _
    (adjoin_azLaurentGen_eq_top p)

/-- Galois-group part of the first branch of Theorem 4 (`p ≡ 1, 3 (mod 8)`, including
`p = 3`): the image of `Gal(𝔽_p(t, f_ξ) / 𝔽_p(t))` in `(ZMod p)ˣ` is `squaresSubgroup p`. -/
theorem az_kummerRange_eq_squaresSubgroup {p : ℕ} [Fact p.Prime]
    (hp : p % 8 = 1 ∨ p % 8 = 3) :
    (azKummerHom p).range = squaresSubgroup p := by
  have hp2 : p ≠ 2 := by omega
  have : FiniteDimensional (RatFunc (ZMod p)) (azLaurentField p) :=
    seriesLaurentAdjoin_finiteDimensional (constantCoeff_azSeries p)
      (azSeries_eq_azPoly_mul_pow p)
  have : IsGalois (RatFunc (ZMod p)) (azLaurentField p) :=
    seriesLaurentAdjoin_isGalois (constantCoeff_azSeries p)
      (azSeries_eq_azPoly_mul_pow p)
  exact kummerRatioHom_range_eq_squaresSubgroup (RatFunc (ZMod p)) (azLaurentField p) p
    (azLaurentGen p) _ _ hp2 (adjoin_azLaurentGen_eq_top p)
    (finrank_azLaurentField_of_first_set hp)

/-- Galois-group part of the second branch of Theorem 4 (`p ≡ 5, 7 (mod 8)`):
the image of `Gal(𝔽_p(t, f_ξ) / 𝔽_p(t))` in `(ZMod p)ˣ` is the full group `⊤`. -/
theorem az_kummerRange_eq_top {p : ℕ} [Fact p.Prime]
    (hp : p % 8 = 5 ∨ p % 8 = 7) :
    (azKummerHom p).range = ⊤ := by
  have : FiniteDimensional (RatFunc (ZMod p)) (azLaurentField p) :=
    seriesLaurentAdjoin_finiteDimensional (constantCoeff_azSeries p)
      (azSeries_eq_azPoly_mul_pow p)
  have : IsGalois (RatFunc (ZMod p)) (azLaurentField p) :=
    seriesLaurentAdjoin_isGalois (constantCoeff_azSeries p)
      (azSeries_eq_azPoly_mul_pow p)
  exact kummerRatioHom_range_eq_top (RatFunc (ZMod p)) (azLaurentField p) p
    (azLaurentGen p) _ _ (adjoin_azLaurentGen_eq_top p)
    (finrank_azLaurentField_of_second_set hp)

/-- Factorization part of the first branch of Theorem 4 (`p ≡ 1, 3 (mod 8)`, including
`p = 3`): `azPoly p = B ^ 2` for some `B ∈ (ZMod p)[X]`. -/
theorem azPoly_eq_sq {p : ℕ} [Fact p.Prime] (hp : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ B : (ZMod p)[X], azPoly p = B ^ 2 := by
  have hp2 : p ≠ 2 := by omega
  have hdeg : Module.finrank (RatFunc (ZMod p)) (azLaurentField p) = (p - 1) / 2 ∨
      Module.finrank (RatFunc (ZMod p)) (azLaurentField p) = p - 1 :=
    Or.inl (finrank_azLaurentField_of_first_set hp)
  have hsq : IsSquare (azPoly p) :=
    (seriesLaurentKummer_range_eq_squaresSubgroup_iff hp2 (constantCoeff_azSeries p)
      (azSeries_eq_azPoly_mul_pow p) hdeg).mp (az_kummerRange_eq_squaresSubgroup hp)
  obtain ⟨B, hB⟩ := hsq
  exact ⟨B, by rw [hB, sq]⟩

/-- Factorization part of the second branch of Theorem 4 (`p ≡ 5, 7 (mod 8)`):
`azPoly p = (81X^2 + 14X + 1) * B ^ 2` for some `B ∈ (ZMod p)[X]`. -/
theorem azPoly_eq_disc_mul_sq {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5 ∨ p % 8 = 7) :
    ∃ B : (ZMod p)[X], azPoly p = (81 * Polynomial.X ^ 2 + 14 * Polynomial.X + 1) * B ^ 2 := by
  have hp2 : p ≠ 2 := by omega
  have := neZero_two_of_ne_two (F := azFt p) hp2
  have := az_isQuadraticExtension hp2
  have hdeg : Module.finrank (RatFunc (ZMod p)) (azLaurentField p) = (p - 1) / 2 ∨
      Module.finrank (RatFunc (ZMod p)) (azLaurentField p) = p - 1 :=
    Or.inr (finrank_azLaurentField_of_second_set hp)
  have hnot_sq : ¬ IsSquare (azPoly p) :=
    (seriesLaurentKummer_range_eq_top_iff hp2 (constantCoeff_azSeries p)
      (azSeries_eq_azPoly_mul_pow p) hdeg).mp (az_kummerRange_eq_top hp)
  let A_Ft : azFt p := azSubstEquiv p (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azPoly p))
  have hnot_Ft : ¬ IsSquare A_Ft := by
    dsimp [A_Ft]
    rw [isSquare_azSubstEquiv_poly_iff]
    exact hnot_sq
  have haev := aeval_trunc_eq_inv_pow_mul_HPoly_sq (azSeries_eq_azPoly_mul_pow p)
    (azDenPoly_ne_zero p) (azDenPoly_ne_zero p) (azSubst_spec p).1
    (by rw [(azSubst_spec p).2.1]; exact one_ne_zero)
    (azSubst_clear p) (azSeries_subst_den p)
  have hsq_Fx : IsSquare (algebraMap (azFt p) (RatFunc (ZMod p)) A_Ft) := by
    change IsSquare (A_Ft : RatFunc (ZMod p))
    dsimp [A_Ft]
    rw [coe_azSubstEquiv, ratFuncSubstHom_algebraMap, haev]
    have hp_odd := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
    have hp_pos := (Fact.out : p.Prime).pos
    refine ⟨(algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (azDenPoly p))⁻¹ ^ ((p - 1) / 2) *
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p), ?_⟩
    rw [← pow_two, mul_pow, ← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
  have hs_not : azSqrtGen p ∉ Set.range (algebraMap (azFt p) (RatFunc (ZMod p))) := by
    rintro ⟨u, hu⟩
    exact not_isSquare_azDiscFt hp2 ⟨u, (algebraMap (azFt p) (RatFunc (ZMod p))).injective
      (by rw [← azSqrtGen_sq, ← hu, sq, map_mul])⟩
  obtain ⟨_, v, hv⟩ := isSquare_mul_disc_of_not_isSquare (azSqrtGen_sq p) hs_not hsq_Fx hnot_Ft
  rw [← azDiscPoly_def]
  exact exists_eq_mul_sq_of_ratFuncSubstEquiv_eq_mul_sq (azDenPoly_ne_zero p)
    (azDiscPoly_squarefree hp2) (azSubst_spec p).1
    (by rw [(azSubst_spec p).2.1]; exact one_ne_zero) (azSubst_clear p) hv

/-- Complete statement of Theorem 4 (`apery.tex:292–303`) for all odd primes `p`. -/
theorem thm_az (p : ℕ) [Fact p.Prime] :
    ((p % 8 = 1 ∨ p % 8 = 3) →
        (∃ B : (ZMod p)[X], azPoly p = B ^ 2) ∧
          (azKummerHom p).range = squaresSubgroup p) ∧
      ((p % 8 = 5 ∨ p % 8 = 7) →
        (∃ B : (ZMod p)[X],
            azPoly p = (81 * Polynomial.X ^ 2 + 14 * Polynomial.X + 1) * B ^ 2) ∧
          (azKummerHom p).range = ⊤) :=
  ⟨fun hp ↦ ⟨azPoly_eq_sq hp, az_kummerRange_eq_squaresSubgroup hp⟩,
   fun hp ↦ ⟨azPoly_eq_disc_mul_sq hp, az_kummerRange_eq_top hp⟩⟩

end AZTowerAndMainTheorem

end Papers.arxiv_2510_23298
