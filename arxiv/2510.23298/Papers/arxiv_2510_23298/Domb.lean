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

public import Papers.arxiv_2510_23298.Apery
public import Papers.arxiv_2510_23298.AlmkvistZudilin

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Quadratic

/-!
# Galois Groups and Truncation Factorizations for the Domb Series Modulo Primes

This module formalizes under standard Lean axioms the Galois-group and polynomial-factorization
theorems for the alternating Domb generating series modulo primes (Theorem 3 and Section 3.1) from
`arXiv:2510.23298`, together with the `p = 11` counterexample, `p = 5` non-vacuity witness, and
sharp sign repair (`64t^2 + 20t + 1` vs `64t^2 - 20t + 1`) for the linear term of the quadratic
discriminant factor.

## Main declarations

* **Rational parameterization & quadratic extension (Section 3.1)**:
  - `dombT`, `dombFt`, `dombDiscPoly`, `dombDiscFt`, `dombSqrtGen`: canonical realization of
    `t_δ = x(1 + x) / (1 - 8x)`, `𝔽_p(t_δ)`, discriminant `64 t_δ^2 + 20 t_δ + 1` (the discriminant
    of `x^2 + (8 t_δ + 1) x - t_δ = 0`), and square-root generator `2x + 8 t_δ + 1`.
  - `domb_isQuadraticExtension`, `dombSigma`, `dombSigma_ne_one`, `dombSigma_mul_self`,
    `dombSigma_X`: quadratic extension and nontrivial involution `σ_δ : x ↦ (1 + x) / (8x - 1)` for
    `p ≠ 2, 3`.
* **Symmetry of `H_p` & Galois group over `𝔽_p(t_δ)` (Section 3.1)**:
  - `HPoly_ratFunc_dombSym`, `HPoly_ratFunc_eq_dombSigma_of_mod_six_eq_one`,
    `HPoly_ratFunc_eq_neg_dombSigma_of_mod_six_eq_five`: Möbius symmetry
    `H_p = ± σ_δ(H_p) * (8x - 1)^{p - 1}` deduced via `σ_δ = σ_ξ ∘ σ_α`.
  - `domb_franelSqField_isAbelianGalois`, `domb_gal_of_mod_twelve_eq_seven_or_eleven`,
    `domb_gal_of_mod_twelve_eq_five`, `domb_gal_of_mod_twelve_eq_one`: abelian Galois property and
    classification of `Gal(𝔽_p(x, h^2) / 𝔽_p(t_δ))` modulo `12`.
* **Sign discrepancy at `p = 11`, non-vacuity at `p = 5`, and repaired Theorem 3**:
  - `dombPoly_five_eq_minus_disc_mul_sq`: non-vacuity witness at `p = 5` (`5 ≡ 5 (mod 6)`), where
    `20 ≡ -20 ≡ 0 (mod 5)` so `A_{δ, 5} = (64t^2 - 20t + 1) B^2` holds.
  - `not_exists_dombPoly_eleven_eq_minus_disc_mul_sq`, `not_forall_dombPoly_minus_disc`: explicit
    counterexample at `p = 11` (`11 ≡ 5 (mod 6)`), proving `(64 * 3^2 - 20 * 3 + 1 : ZMod 11) = 0`
    whereas `(dombPoly 11).eval 3 = 10 ≠ 0`.
  - `domb_kummerRange_eq_squaresSubgroup`, `domb_kummerRange_eq_top`, `dombPoly_eq_sq`,
    `dombPoly_eq_disc_mul_sq`, `dombPoly_comp_neg_X_eq_minus_disc_mul_sq`, `thm_domb`: sharp
    repaired Theorem 3 for all primes `p`.

## Source correspondence

`apery.tex`:
* Introduction, Theorem 3 (L279–290).
* Domb subsection, Section 3.1 (L497–526).

## Formalization notes

* Theorem 3 (L288) and Section 3.1 (L500): the article defines the alternating
  Domb numbers `δ_n = (-1)^n ∑_{k=0}^n C(2k, k) C(2n - 2k, n - k) C(n, k)^2` (L249) with
  `f_δ(t_δ) = (1 - 8x) h(x)^2` under `t_δ = x(1 + x) / (1 - 8x)` (L274, L500). Solving
  `x^2 + (8 t_δ + 1) x - t_δ = 0` gives discriminant `(8 t_δ + 1)^2 + 4 t_δ = 64 t_δ^2 + 20 t_δ + 1`
  rather than `64 t_δ^2 - 20 t_δ + 1` (which is the discriminant for the unsigned sequence
  `|δ_n| = (-1)^n δ_n`, i.e. `A_{δ, p}(-t)`). At `p = 5` (`20 ≡ 0 (mod 5)`), both signs coincide
  (`dombPoly_five_eq_minus_disc_mul_sq`), whereas at `p = 11 ≡ 5 (mod 6)` the polynomial
  `64t^2 - 20t + 1` vanishes at `t = 3` while `A_{δ, 11}(3) = 10 ≠ 0`
  (`not_exists_dombPoly_eleven_eq_minus_disc_mul_sq`). Replacing `-20t` by `+20t` gives the exact
  factorization `A_{δ, p} = (64t^2 + 20t + 1) B_{δ, p}^2` for all primes `p ≡ 5 (mod 6)`
  (`dombPoly_eq_disc_mul_sq`), equivalently `A_{δ, p}(-t) = (64t^2 - 20t + 1) B_{δ, p}(-t)^2`
  (`dombPoly_comp_neg_X_eq_minus_disc_mul_sq`), while both Galois-group statements and the
  `p ≡ 1 (mod 6)` square factorization hold verbatim (`thm_domb`).
-/

public section

namespace Papers.arxiv_2510_23298

open IntermediateField Polynomial
open scoped LaurentSeries PowerSeries

section DombSetup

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

/-- Numerator polynomial `X(1 + X)` of the Domb rational substitution. -/
noncomputable def dombNumPoly (p : ℕ) : (ZMod p)[X] :=
  Polynomial.X * (1 + Polynomial.X)

/-- Definitional unfolding of `dombNumPoly`. -/
theorem dombNumPoly_def (p : ℕ) :
    dombNumPoly p = Polynomial.X * (1 + Polynomial.X) := by rfl

/-- Denominator polynomial `1 - 8X` of the Domb rational substitution. -/
noncomputable def dombDenPoly (p : ℕ) : (ZMod p)[X] :=
  1 - 8 * Polynomial.X

/-- Definitional unfolding of `dombDenPoly`. -/
theorem dombDenPoly_def (p : ℕ) : dombDenPoly p = 1 - 8 * Polynomial.X := by rfl

/-- `dombDenPoly p` has constant coefficient `1`, hence is nonzero for every prime `p`. -/
theorem dombDenPoly_ne_zero (p : ℕ) [Fact p.Prime] : dombDenPoly p ≠ 0 := by
  intro h0
  have hc := congrArg (fun P : (ZMod p)[X] ↦ P.coeff 0) h0
  rw [dombDenPoly_def] at hc
  simp at hc

/-- Repaired discriminant polynomial `64X^2 + 20X + 1` for the alternating Domb sequence. -/
noncomputable def dombDiscPoly (p : ℕ) : (ZMod p)[X] :=
  64 * Polynomial.X ^ 2 + 20 * Polynomial.X + 1

/-- Definitional unfolding of `dombDiscPoly`. -/
theorem dombDiscPoly_def (p : ℕ) :
    dombDiscPoly p = 64 * Polynomial.X ^ 2 + 20 * Polynomial.X + 1 := by rfl

/-- Rational parameter `t_δ = X(1 + X) / (1 - 8X)` in `RatFunc (ZMod p)`. -/
noncomputable def dombT (p : ℕ) [Fact p.Prime] : RatFunc (ZMod p) :=
  algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (dombNumPoly p) /
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (dombDenPoly p)

/-- Definitional unfolding of `dombT`. -/
theorem dombT_def (p : ℕ) [Fact p.Prime] :
    dombT p =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (dombNumPoly p) /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (dombDenPoly p) := by rfl

/-- Explicit rational-function formula `dombT p = X(1 + X) / (1 - 8X)`. -/
theorem dombT_eq (p : ℕ) [Fact p.Prime] :
    dombT p = RatFunc.X * (1 + RatFunc.X) / (1 - 8 * RatFunc.X) := by
  rw [dombT_def, dombNumPoly_def, dombDenPoly_def]
  simp [RatFunc.algebraMap_X, map_ofNat]

/-- Base subfield `𝔽_p(t_δ) = (ZMod p)⟮dombT p⟯` inside `RatFunc (ZMod p)`. -/
noncomputable abbrev dombFt (p : ℕ) [Fact p.Prime] :
    IntermediateField (ZMod p) (RatFunc (ZMod p)) :=
  (ZMod p)⟮dombT p⟯

private theorem dombSubst_clear (p : ℕ) [Fact p.Prime] :
    (dombDenPoly p : (ZMod p)⟦X⟧) * dombSubst p = (dombNumPoly p : (ZMod p)⟦X⟧) := by
  rw [dombDenPoly_def, dombNumPoly_def]
  exact (dombSubst_spec p).2.2

private theorem dombSeries_subst_den (p : ℕ) :
    (dombSeries p).subst (dombSubst p) =
      (dombDenPoly p : (ZMod p)⟦X⟧) * franelSeries p ^ 2 := by
  rw [dombDenPoly_def]
  exact dombSeries_subst p

/-- Canonical `(ZMod p)`-algebra isomorphism `RatFunc (ZMod p) ≃ₐ[ZMod p] dombFt p` sending
`X ↦ dombT p`. -/
noncomputable def dombSubstEquiv (p : ℕ) [Fact p.Prime] :
    RatFunc (ZMod p) ≃ₐ[ZMod p] dombFt p :=
  ratFuncSubstEquiv (dombDenPoly_ne_zero p) (dombSubst_spec p).1
    (by rw [(dombSubst_spec p).2.1]; exact one_ne_zero) (dombSubst_clear p)

private theorem coe_dombSubstEquiv (p : ℕ) [Fact p.Prime] (r : RatFunc (ZMod p)) :
    (dombSubstEquiv p r : RatFunc (ZMod p)) =
      ratFuncSubstHom (dombDenPoly_ne_zero p) (dombSubst_spec p).1
        (by rw [(dombSubst_spec p).2.1]; exact one_ne_zero) (dombSubst_clear p) r :=
  coe_ratFuncSubstEquiv _ _ _ _ r

private theorem isSquare_dombSubstEquiv_poly_iff (p : ℕ) [Fact p.Prime] (P : (ZMod p)[X]) :
    IsSquare (dombSubstEquiv p (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) P)) ↔ IsSquare P :=
  isSquare_ratFuncSubstEquiv_iff _ _ _ _ P

/-- Discriminant element `64 t_δ^2 + 20 t_δ + 1` in `dombFt p`. -/
noncomputable def dombDiscFt (p : ℕ) [Fact p.Prime] : dombFt p :=
  dombSubstEquiv p (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (dombDiscPoly p))

/-- Definitional unfolding of `dombDiscFt`. -/
theorem dombDiscFt_def (p : ℕ) [Fact p.Prime] :
    dombDiscFt p = dombSubstEquiv p (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (dombDiscPoly p)) :=
  by rfl

/-- Coercing `dombDiscFt p` into `RatFunc (ZMod p)` gives `64 * dombT p ^ 2 + 20 * dombT p + 1`. -/
theorem coe_dombDiscFt (p : ℕ) [Fact p.Prime] :
    (dombDiscFt p : RatFunc (ZMod p)) = 64 * dombT p ^ 2 + 20 * dombT p + 1 := by
  rw [dombDiscFt_def, coe_dombSubstEquiv, ratFuncSubstHom_algebraMap, ← dombT_def, dombDiscPoly_def]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X]

/-- Square-root generator `2X + 8 t_δ + 1` of `RatFunc (ZMod p)` over `dombFt p`. -/
noncomputable def dombSqrtGen (p : ℕ) [Fact p.Prime] : RatFunc (ZMod p) :=
  2 * RatFunc.X + 8 * dombT p + 1

/-- Definitional unfolding of `dombSqrtGen`. -/
theorem dombSqrtGen_def (p : ℕ) [Fact p.Prime] :
    dombSqrtGen p = 2 * RatFunc.X + 8 * dombT p + 1 := by rfl

/-- The modulo-`p` Domb power series coerced into `(ZMod p)⸨X⸩`. -/
noncomputable def dombLaurent (p : ℕ) : (ZMod p)⸨X⸩ :=
  ((dombSeries p : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)

/-- Definitional unfolding of `dombLaurent`. -/
theorem dombLaurent_def (p : ℕ) :
    dombLaurent p = ((dombSeries p : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) := by rfl

/-- Intrinsic field extension `𝔽_p(t)(f_δ) = (RatFunc (ZMod p))⟮dombLaurent p⟯` inside
`(ZMod p)⸨X⸩`. -/
noncomputable abbrev dombLaurentField (p : ℕ) [Fact p.Prime] :
    IntermediateField (RatFunc (ZMod p)) ((ZMod p)⸨X⸩) :=
  (RatFunc (ZMod p))⟮dombLaurent p⟯

/-- Canonical generator `f_δ` of `dombLaurentField p` over `RatFunc (ZMod p)`. -/
noncomputable def dombLaurentGen (p : ℕ) [Fact p.Prime] : dombLaurentField p :=
  IntermediateField.AdjoinSimple.gen (RatFunc (ZMod p)) (dombLaurent p)

/-- Definitional unfolding of `dombLaurentGen`. -/
theorem dombLaurentGen_def (p : ℕ) [Fact p.Prime] :
    dombLaurentGen p = IntermediateField.AdjoinSimple.gen (RatFunc (ZMod p)) (dombLaurent p) :=
  by rfl

/-- Parameterized Domb element `(1 - 8X) * h^2` inside `franelSqField p`. -/
noncomputable def dombParamElem (p : ℕ) [Fact p.Prime] : franelSqField p :=
  algebraMap (RatFunc (ZMod p)) (franelSqField p)
    (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (dombDenPoly p)) * franelSqGen p

/-- Definitional unfolding of `dombParamElem`. -/
theorem dombParamElem_def (p : ℕ) [Fact p.Prime] :
    dombParamElem p =
      algebraMap (RatFunc (ZMod p)) (franelSqField p)
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (dombDenPoly p)) * franelSqGen p := by rfl

end DombSetup

section DombQuadraticAndSymmetry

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

private theorem one_sub_eight_X_ne_zero (p : ℕ) [Fact p.Prime] :
    (1 - 8 * RatFunc.X : RatFunc (ZMod p)) ≠ 0 := by
  have hrf : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (dombDenPoly p) ≠ 0 := by
    simpa [_root_.map_eq_zero] using dombDenPoly_ne_zero p
  rwa [dombDenPoly_def, map_sub, map_one, map_mul, map_ofNat, RatFunc.algebraMap_X] at hrf

private theorem eight_X_sub_one_ne_zero (p : ℕ) [Fact p.Prime] :
    (8 * RatFunc.X - 1 : RatFunc (ZMod p)) ≠ 0 := by
  intro h0
  exact one_sub_eight_X_ne_zero p (by linear_combination -h0)

/-- For any prime `p ≠ 2, 3`, `dombDiscPoly p = 64X^2 + 20X + 1` is squarefree. -/
theorem dombDiscPoly_squarefree {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    Squarefree (dombDiscPoly p) := by
  have hquad : dombDiscPoly p =
      Polynomial.C 64 * Polynomial.X ^ 2 + Polynomial.C 20 * Polynomial.X + Polynomial.C 1 := by
    rw [dombDiscPoly_def, map_ofNat, map_ofNat, map_one]
  have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h3 : (3 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_three hp3
  have hdisc_eq : discrim (64 : ZMod p) 20 1 = (2 : ZMod p) ^ 4 * (3 : ZMod p) ^ 2 := by
    rw [discrim]; norm_num
  have hdisc_ne : discrim (64 : ZMod p) 20 1 ≠ 0 := by
    rw [hdisc_eq]
    exact mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 2 h3)
  rw [hquad]
  exact (Polynomial.separable_quadratic_of_isUnit_discrim hdisc_ne.isUnit).squarefree

/-- For `p ≠ 2`, `(dombDiscPoly p).natDegree = 2`. -/
theorem dombDiscPoly_natDegree {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (dombDiscPoly p).natDegree = 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h64 : (64 : ZMod p) ≠ 0 := by
    rw [show (64 : ZMod p) = (2 : ZMod p) ^ 6 by norm_num]; exact pow_ne_zero 6 h2
  have hquad : dombDiscPoly p =
      Polynomial.C 64 * Polynomial.X ^ 2 + Polynomial.C 20 * Polynomial.X + Polynomial.C 1 := by
    rw [dombDiscPoly_def, map_ofNat, map_ofNat, map_one]
  rw [hquad]
  exact Polynomial.natDegree_quadratic h64

/-- For `p ≠ 2, 3`, `dombDiscPoly p` is not a square in `(ZMod p)[X]`. -/
theorem not_isSquare_dombDiscPoly {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ IsSquare (dombDiscPoly p) :=
  not_isSquare_of_squarefree_of_natDegree_pos (dombDiscPoly_squarefree hp2 hp3)
    (by rw [dombDiscPoly_natDegree hp2]; decide)

/-- For `p ≠ 2, 3`, `dombDiscFt p` is not a square in `dombFt p`. -/
theorem not_isSquare_dombDiscFt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ IsSquare (dombDiscFt p) := by
  rw [dombDiscFt_def, isSquare_dombSubstEquiv_poly_iff]
  exact not_isSquare_dombDiscPoly hp2 hp3

/-- Square identity `(2X + 8 t_δ + 1)^2 = 64 t_δ^2 + 20 t_δ + 1` in `RatFunc (ZMod p)`. -/
theorem dombSqrtGen_sq (p : ℕ) [Fact p.Prime] :
    dombSqrtGen p ^ 2 = algebraMap (dombFt p) (RatFunc (ZMod p)) (dombDiscFt p) := by
  change dombSqrtGen p ^ 2 = (dombDiscFt p : RatFunc (ZMod p))
  rw [dombSqrtGen_def, coe_dombDiscFt]
  set D : RatFunc (ZMod p) := 1 - 8 * RatFunc.X
  have hden : D ≠ 0 := one_sub_eight_X_ne_zero p
  have htD : dombT p * D = RatFunc.X * (1 + RatFunc.X) := by
    rw [dombT_eq]; exact div_mul_cancel₀ _ hden
  apply mul_right_cancel₀ (pow_ne_zero 2 hden)
  have h1 : (2 * RatFunc.X + 8 * dombT p + 1) ^ 2 * D ^ 2 =
      ((2 * RatFunc.X + 1) * D + 8 * RatFunc.X * (1 + RatFunc.X)) ^ 2 := by
    have hlin : (2 * RatFunc.X + 8 * dombT p + 1) * D =
        (2 * RatFunc.X + 1) * D + 8 * RatFunc.X * (1 + RatFunc.X) := by
      linear_combination 8 * htD
    rw [← mul_pow, hlin]
  have h2 : (64 * dombT p ^ 2 + 20 * dombT p + 1) * D ^ 2 =
      64 * (RatFunc.X * (1 + RatFunc.X)) ^ 2 + 20 * RatFunc.X * (1 + RatFunc.X) * D + D ^ 2 := by
    linear_combination (64 * (dombT p * D + RatFunc.X * (1 + RatFunc.X)) + 20 * D) * htD
  rw [h1, h2]
  dsimp [D]
  ring

/-- For `p ≠ 2`, adjoining `dombSqrtGen p` to `dombFt p` yields all of `RatFunc (ZMod p)`. -/
theorem adjoin_dombSqrtGen_eq_top {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (dombFt p)⟮dombSqrtGen p⟯ = ⊤ := by
  apply eq_top_of_ratFunc_X_mem
  have h2_rf : (2 : RatFunc (ZMod p)) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
    simpa [map_ofNat] using (algebraMap (ZMod p) (RatFunc (ZMod p))).injective.ne h2
  have hX_eq : (RatFunc.X : RatFunc (ZMod p)) =
      (2 : RatFunc (ZMod p))⁻¹ * (dombSqrtGen p - 8 * dombT p - 1) := by
    apply mul_left_cancel₀ h2_rf
    rw [← mul_assoc, mul_inv_cancel₀ h2_rf, one_mul, dombSqrtGen_def]
    ring
  rw [hX_eq]
  let E := (dombFt p)⟮dombSqrtGen p⟯
  have ht_mem : dombT p ∈ E :=
    E.algebraMap_mem ⟨dombT p, IntermediateField.mem_adjoin_simple_self _ _⟩
  have h2_mem : (2 : RatFunc (ZMod p)) ∈ E := by simp
  have h8_mem : (8 : RatFunc (ZMod p)) ∈ E := by simp
  exact E.mul_mem (E.inv_mem h2_mem)
    (E.sub_mem (E.sub_mem (IntermediateField.mem_adjoin_simple_self _ _)
      (E.mul_mem h8_mem ht_mem)) E.one_mem)

/-- For `p ≠ 2, 3`, `RatFunc (ZMod p)` is a quadratic extension of `dombFt p`
(Section 3.1). -/
theorem domb_isQuadraticExtension {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    Algebra.IsQuadraticExtension (dombFt p) (RatFunc (ZMod p)) :=
  isQuadraticExtension_of_sq_eq_and_adjoin_eq_top (dombSqrtGen_sq p)
    (not_isSquare_dombDiscFt hp2 hp3) (adjoin_dombSqrtGen_eq_top hp2)

/-- The nontrivial `dombFt p`-automorphism `σ_δ` of `RatFunc (ZMod p)` for `p ≠ 2, 3`. -/
noncomputable def dombSigma {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    RatFunc (ZMod p) ≃ₐ[dombFt p] RatFunc (ZMod p) :=
  quadConjEquiv (dombSqrtGen_sq p) (not_isSquare_dombDiscFt hp2 hp3)
    (adjoin_dombSqrtGen_eq_top hp2)

/-- `dombSigma hp2 hp3` sends `dombSqrtGen p` to `-dombSqrtGen p`. -/
@[simp]
theorem dombSigma_apply_sqrtGen {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    dombSigma hp2 hp3 (dombSqrtGen p) = -dombSqrtGen p :=
  quadConjEquiv_apply_s _ _ _

/-- `dombSigma hp2 hp3` is nontrivial (`≠ 1`). -/
theorem dombSigma_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    dombSigma hp2 hp3 ≠ 1 := by
  have := neZero_two_of_ne_two (F := RatFunc (ZMod p)) hp2
  exact quadConjEquiv_ne_one _ _ _

/-- `dombSigma hp2 hp3` is an involution (`σ_δ * σ_δ = 1`). -/
theorem dombSigma_mul_self {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    dombSigma hp2 hp3 * dombSigma hp2 hp3 = 1 := by
  have hs_int : IsIntegral (dombFt p) (dombSqrtGen p) :=
    IsIntegral.of_pow (by decide : 0 < 2) (by rw [dombSqrtGen_sq]; exact isIntegral_algebraMap)
  have htop : Algebra.adjoin (dombFt p) ({dombSqrtGen p} : Set (RatFunc (ZMod p))) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hs_int.isAlgebraic,
      adjoin_dombSqrtGen_eq_top hp2, IntermediateField.top_toSubalgebra]
  refine AlgEquiv.coe_toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top htop
    (Set.eqOn_singleton.mpr ?_))
  change dombSigma hp2 hp3 (dombSigma hp2 hp3 (dombSqrtGen p)) = dombSqrtGen p
  rw [dombSigma_apply_sqrtGen, map_neg, dombSigma_apply_sqrtGen, neg_neg]

private theorem dombSigma_eight {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    dombSigma hp2 hp3 (8 : RatFunc (ZMod p)) = 8 := by
  rw [show (8 : RatFunc (ZMod p)) =
    algebraMap (dombFt p) (RatFunc (ZMod p)) (algebraMap (ZMod p) (dombFt p) 8) by
      rw [← IsScalarTower.algebraMap_apply, map_ofNat],
    (dombSigma hp2 hp3).commutes]

/-- Explicit Möbius formula `σ_δ(X) = (1 + X) / (8X - 1)` for `p ≠ 2, 3` (Section 3.1). -/
theorem dombSigma_X {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    dombSigma hp2 hp3 RatFunc.X = (1 + RatFunc.X) / (8 * RatFunc.X - 1) := by
  have hs := dombSigma_apply_sqrtGen hp2 hp3
  have ht_fix : dombSigma hp2 hp3 (dombT p) = dombT p :=
    (dombSigma hp2 hp3).commutes ⟨dombT p, IntermediateField.mem_adjoin_simple_self _ _⟩
  have h2_fix : dombSigma hp2 hp3 (2 : RatFunc (ZMod p)) = 2 := by
    rw [show (2 : RatFunc (ZMod p)) =
      algebraMap (dombFt p) (RatFunc (ZMod p)) (algebraMap (ZMod p) (dombFt p) 2) by
        rw [← IsScalarTower.algebraMap_apply, map_ofNat],
      (dombSigma hp2 hp3).commutes]
  rw [dombSqrtGen_def, map_add, map_add, map_mul, map_mul, map_one, h2_fix,
    dombSigma_eight hp2 hp3, ht_fix] at hs
  have h2_rf : (2 : RatFunc (ZMod p)) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
    simpa [map_ofNat] using (algebraMap (ZMod p) (RatFunc (ZMod p))).injective.ne h2
  have hden1 := one_sub_eight_X_ne_zero p
  have hden2 := eight_X_sub_one_ne_zero p
  have htD : dombT p * (1 - 8 * RatFunc.X) = RatFunc.X * (1 + RatFunc.X) := by
    rw [dombT_eq]; exact div_mul_cancel₀ _ hden1
  have hlhs : 2 * dombSigma hp2 hp3 RatFunc.X = -2 * RatFunc.X - 16 * dombT p - 2 := by
    linear_combination hs
  apply mul_left_cancel₀ h2_rf
  apply mul_right_cancel₀ (mul_ne_zero hden1 hden2)
  have h1 : (2 : RatFunc (ZMod p)) * ((1 + RatFunc.X) / (8 * RatFunc.X - 1)) *
      ((1 - 8 * RatFunc.X) * (8 * RatFunc.X - 1)) =
      2 * (1 + RatFunc.X) * (1 - 8 * RatFunc.X) := by
    have hc := div_mul_cancel₀ (1 + RatFunc.X : RatFunc (ZMod p)) hden2
    linear_combination 2 * (1 - 8 * RatFunc.X) * hc
  rw [hlhs, h1]
  linear_combination -16 * (8 * RatFunc.X - 1) * htD

private theorem ratFunc_algHom_ext {K : Type*} [Field K]
    {f g : RatFunc K →ₐ[K] RatFunc K} (hX : f RatFunc.X = g RatFunc.X) : f = g := by
  apply AlgHom.toRingHom_injective
  apply IsFractionRing.ringHom_ext (A := K[X])
  intro P
  have hpol : f.comp (IsScalarTower.toAlgHom K K[X] (RatFunc K)) =
      g.comp (IsScalarTower.toAlgHom K K[X] (RatFunc K)) := by
    apply Polynomial.algHom_ext
    simpa [RatFunc.algebraMap_X] using hX
  exact congr($hpol P)

/-- Composition identity `σ_δ = σ_ξ ∘ σ_α` in `End_{𝔽_p}(𝔽_p(x))` for `p ≠ 2, 3`. -/
theorem dombSigma_eq_azSigma_comp_aperySigma {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (r : RatFunc (ZMod p)) :
    dombSigma hp2 hp3 r = azSigma hp2 (aperySigma hp2 hp3 r) := by
  let φ_δ : RatFunc (ZMod p) →ₐ[ZMod p] RatFunc (ZMod p) :=
    (dombSigma hp2 hp3).toAlgHom.restrictScalars (ZMod p)
  let φ_α : RatFunc (ZMod p) →ₐ[ZMod p] RatFunc (ZMod p) :=
    (aperySigma hp2 hp3).toAlgHom.restrictScalars (ZMod p)
  let φ_ξ : RatFunc (ZMod p) →ₐ[ZMod p] RatFunc (ZMod p) :=
    (azSigma hp2).toAlgHom.restrictScalars (ZMod p)
  suffices h : φ_δ = φ_ξ.comp φ_α from congr($h r)
  apply ratFunc_algHom_ext
  change dombSigma hp2 hp3 RatFunc.X = azSigma hp2 (aperySigma hp2 hp3 RatFunc.X)
  have h8_rf := eight_ratFunc_ne_zero hp2
  have hx0 : (RatFunc.X : RatFunc (ZMod p)) ≠ 0 := RatFunc.X_ne_zero
  have h8_fix : azSigma hp2 (8 : RatFunc (ZMod p)) = 8 := by
    rw [show (8 : RatFunc (ZMod p)) =
      algebraMap (azFt p) (RatFunc (ZMod p)) (algebraMap (ZMod p) (azFt p) 8) by
        rw [← IsScalarTower.algebraMap_apply, map_ofNat],
      (azSigma hp2).commutes]
  rw [dombSigma_X, aperySigma_X, map_div₀, map_sub, map_add, map_one, map_mul,
    h8_fix, azSigma_X]
  have hinv : ((1 : RatFunc (ZMod p)) / (8 * RatFunc.X)) * (8 * RatFunc.X) = 1 :=
    one_div_mul_cancel (mul_ne_zero h8_rf hx0)
  have hnum : (1 - 8 * -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X))) * RatFunc.X =
      1 + RatFunc.X := by
    linear_combination hinv
  have hden : (8 + 8 * -((1 : RatFunc (ZMod p)) / (8 * RatFunc.X))) * RatFunc.X =
      8 * RatFunc.X - 1 := by
    linear_combination -hinv
  rw [← hnum, ← hden, mul_div_mul_right _ _ hx0]

/-- Uniform Möbius symmetry of `H_p` under `dombSigma` for `p ≠ 2, 3`:
`H_p = aperySign p * σ_δ(H_p) * (8X - 1)^{p - 1}` in `RatFunc (ZMod p)`. -/
theorem HPoly_ratFunc_dombSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) =
      algebraMap (ZMod p) (RatFunc (ZMod p)) (aperySign p : ZMod p) *
        dombSigma hp2 hp3 (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) *
        (8 * RatFunc.X - 1) ^ (p - 1) := by
  let H := algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)
  let a := algebraMap (ZMod p) (RatFunc (ZMod p)) (aperySign p : ZMod p)
  have hap := HPoly_ratFunc_aperySym hp2 hp3
  have haz := HPoly_ratFunc_eq_azSigma_mul_pow hp2
  change H = a * aperySigma hp2 hp3 H * (RatFunc.X + 1) ^ (p - 1) at hap
  change H = azSigma hp2 H * RatFunc.X ^ (p - 1) at haz
  have ha_fix : azSigma hp2 a = a := by
    change azSigma hp2 (algebraMap (ZMod p) (RatFunc (ZMod p)) (aperySign p : ZMod p)) =
      algebraMap (ZMod p) (RatFunc (ZMod p)) (aperySign p : ZMod p)
    rw [IsScalarTower.algebraMap_apply (ZMod p) (azFt p) (RatFunc (ZMod p)),
      (azSigma hp2).commutes]
  have haz_ap := congrArg (azSigma hp2) hap
  rw [map_mul, map_mul, map_pow, map_add, map_one, ha_fix, azSigma_X,
    ← dombSigma_eq_azSigma_comp_aperySigma hp2 hp3] at haz_ap
  have h8_z : (8 : ZMod p) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
    rw [show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  have h8_rf : (8 : RatFunc (ZMod p)) ≠ 0 := eight_ratFunc_ne_zero hp2
  have h8_pow : (8 : RatFunc (ZMod p)) ^ (p - 1) = 1 := by
    have hf := ZMod.pow_card_sub_one_eq_one h8_z
    simpa [map_pow, map_ofNat] using congrArg (algebraMap (ZMod p) (RatFunc (ZMod p))) hf
  have hx0 : (RatFunc.X : RatFunc (ZMod p)) ≠ 0 := RatFunc.X_ne_zero
  have hx_prod : (-((1 : RatFunc (ZMod p)) / (8 * RatFunc.X)) + 1) * RatFunc.X =
      (8 * RatFunc.X - 1) / 8 := by
    have hinv : ((1 : RatFunc (ZMod p)) / (8 * RatFunc.X)) * (8 * RatFunc.X) = 1 :=
      one_div_mul_cancel (mul_ne_zero h8_rf hx0)
    rw [eq_div_iff h8_rf]
    linear_combination -hinv
  have hcomb : H = a * dombSigma hp2 hp3 H * (8 * RatFunc.X - 1) ^ (p - 1) := by
    calc H = azSigma hp2 H * RatFunc.X ^ (p - 1) := haz
      _ = a * dombSigma hp2 hp3 H *
            ((-((1 : RatFunc (ZMod p)) / (8 * RatFunc.X)) + 1) * RatFunc.X) ^ (p - 1) := by
          rw [haz_ap, mul_pow]; ring
      _ = a * dombSigma hp2 hp3 H * (8 * RatFunc.X - 1) ^ (p - 1) := by
          rw [hx_prod, div_pow, h8_pow, div_one]
  exact hcomb

/-- First branch of the Domb `H_p` symmetry (`p ≡ 1 (mod 6)`, Section 3.1, L505):
`H_p = σ_δ(H_p) * (8X - 1)^{p - 1}`. -/
theorem HPoly_ratFunc_eq_dombSigma_of_mod_six_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 6 = 1) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) =
      dombSigma (by omega) (by omega)
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) *
        (8 * RatFunc.X - 1) ^ (p - 1) := by
  have h := HPoly_ratFunc_dombSym (p := p) (by omega) (by omega)
  simp only [aperySign_def, hp, ↓reduceIte, Units.val_one, map_one, one_mul] at h
  exact h

/-- Second branch of the Domb `H_p` symmetry (`p ≡ 5 (mod 6)`, Section 3.1, L505):
`H_p = -σ_δ(H_p) * (8X - 1)^{p - 1}`. -/
theorem HPoly_ratFunc_eq_neg_dombSigma_of_mod_six_eq_five {p : ℕ} [Fact p.Prime]
    (hp : p % 6 = 5) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) =
      -dombSigma (by omega) (by omega)
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) *
        (8 * RatFunc.X - 1) ^ (p - 1) := by
  have h := HPoly_ratFunc_dombSym (p := p) (by omega) (by omega)
  have hp' : p % 6 ≠ 1 := by omega
  simp only [aperySign_def, hp', ↓reduceIte, Units.val_neg, Units.val_one, map_neg, map_one,
    neg_one_mul] at h
  exact h

end DombQuadraticAndSymmetry

section DombTowerAndMainTheorem

/-- The unit `8X - 1` in `(RatFunc (ZMod p))ˣ`. -/
noncomputable def dombCUnit (p : ℕ) [Fact p.Prime] : (RatFunc (ZMod p))ˣ :=
  Units.mk0 (8 * RatFunc.X - 1) (eight_X_sub_one_ne_zero p)

/-- Definitional value of `dombCUnit p`. -/
@[simp]
theorem val_dombCUnit (p : ℕ) [Fact p.Prime] :
    (dombCUnit p : RatFunc (ZMod p)) = 8 * RatFunc.X - 1 := by rfl

private theorem HPoly_ratFunc_dombSym_unit {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) =
      algebraMap (ZMod p) (RatFunc (ZMod p)) (aperySign p : ZMod p) *
        dombSigma hp2 hp3 (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) *
        (dombCUnit p : RatFunc (ZMod p)) ^ (p - 1) :=
  HPoly_ratFunc_dombSym hp2 hp3

/-- The norm unit `k_δ = 9` in `(ZMod p)ˣ` for `p ≠ 3`. -/
noncomputable def dombNormUnit {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) : (ZMod p)ˣ :=
  have h3 : (3 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_three hp3
  have h9 : (9 : ZMod p) ≠ 0 := by
    rw [show (9 : ZMod p) = (3 : ZMod p) ^ 2 by norm_num]; exact pow_ne_zero 2 h3
  Units.mk0 9 h9

/-- Underlying value of `(dombNormUnit hp3)⁻¹` is `1 / 9`. -/
theorem val_inv_dombNormUnit {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) :
    (((dombNormUnit hp3)⁻¹ : (ZMod p)ˣ) : ZMod p) = (1 : ZMod p) / 9 := by
  change (9 : ZMod p)⁻¹ = (1 : ZMod p) / 9
  rw [one_div]

/-- Norm identity `(8X - 1) * σ_δ(8X - 1) = 9` in `RatFunc (ZMod p)`. -/
theorem dombCUnit_mul_sigma {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (dombCUnit p : RatFunc (ZMod p)) * dombSigma hp2 hp3 (dombCUnit p : RatFunc (ZMod p)) =
      algebraMap (ZMod p) (RatFunc (ZMod p)) (dombNormUnit hp3 : ZMod p) := by
  have hden := eight_X_sub_one_ne_zero p
  rw [val_dombCUnit, map_sub, map_mul, map_one, dombSigma_eight hp2 hp3, dombSigma_X]
  change _ = algebraMap (ZMod p) (RatFunc (ZMod p)) 9
  rw [map_ofNat]
  have hc := div_mul_cancel₀ (1 + RatFunc.X) hden
  linear_combination 8 * hc

private theorem dombNormUnit_inv_pow_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (dombNormUnit hp3)⁻¹ ^ ((p - 1) / 2) = 1 := by
  rw [← mem_squaresSubgroup_iff_pow_div_two_eq_one hp2, mem_squaresSubgroup_iff_isSquare_val,
    val_inv_dombNormUnit]
  exact isSquare_one_div_nine hp3

/-- For `p ≠ 2, 3`, `𝔽_p(x, h^2) / 𝔽_p(t_δ)` is an abelian Galois extension. -/
theorem domb_franelSqField_isAbelianGalois {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    IsAbelianGalois (dombFt p) (franelSqField p) := by
  have : IsScalarTower (dombFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := domb_isQuadraticExtension hp2 hp3
  exact isAbelianGalois_top_bottom (Ft := dombFt p) (Fx := RatFunc (ZMod p))
    (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p) (franelSqGen_pow_div_two hp2)
    (adjoin_franelSqGen_eq_top p) (HPoly_ratFunc_not_pow_prime hp2 hp3)
    (c := dombCUnit p) (HPoly_ratFunc_dombSym hp2 hp3) (dombSigma_ne_one hp2 hp3)
    (aperySign_eq_one_or_neg_one p)

/-- First branch of Section 3.1 (`p ≡ 7, 11 (mod 12)`):
`Gal(𝔽_p(x, h^2) / 𝔽_p(t_δ))` is isomorphic both to `Multiplicative (ZMod (p - 1))` and to
`Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)`. -/
theorem domb_gal_of_mod_twelve_eq_seven_or_eleven {p : ℕ} [Fact p.Prime]
    (hp : p % 12 = 7 ∨ p % 12 = 11) :
    Nonempty ((franelSqField p ≃ₐ[dombFt p] franelSqField p) ≃*
        Multiplicative (ZMod (p - 1))) ∧
      Nonempty ((franelSqField p ≃ₐ[dombFt p] franelSqField p) ≃*
        Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp4 : p % 4 = 3 := by omega
  have : IsScalarTower (dombFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := domb_isQuadraticExtension hp2 hp3
  exact ⟨mulEquiv_gal_top_bottom_zmod_of_mod_four_eq_three hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_dombSym hp2 hp3)
      (dombSigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
      (dombCUnit_mul_sigma hp2 hp3) hp4,
    mulEquiv_gal_top_bottom_prod_of_mod_four_eq_three hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_dombSym hp2 hp3)
      (dombSigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
      (dombCUnit_mul_sigma hp2 hp3) hp4⟩

/-- Second branch of Section 3.1 (`p ≡ 5 (mod 12)`):
`Gal(𝔽_p(x, h^2) / 𝔽_p(t_δ))` is cyclic and isomorphic to `Multiplicative (ZMod (p - 1))`. -/
theorem domb_gal_of_mod_twelve_eq_five {p : ℕ} [Fact p.Prime] (hp : p % 12 = 5) :
    IsCyclic (franelSqField p ≃ₐ[dombFt p] franelSqField p) ∧
      Nonempty ((franelSqField p ≃ₐ[dombFt p] franelSqField p) ≃*
        Multiplicative (ZMod (p - 1))) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp4 : p % 4 = 1 := by omega
  have hne : (dombNormUnit hp3)⁻¹ ^ ((p - 1) / 2) ≠ aperySign p := by
    have hp6 : p % 6 ≠ 1 := by omega
    rw [dombNormUnit_inv_pow_eq_one hp2 hp3, aperySign_def]
    simp only [hp6, ↓reduceIte]
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      linear_combination (by simpa using congrArg Units.val h : (1 : ZMod p) = -1)
    exact zmod_ne_zero_of_prime_ne Nat.prime_two hp2 h2
  have : IsScalarTower (dombFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := domb_isQuadraticExtension hp2 hp3
  exact ⟨isCyclic_gal_top_bottom_of_mod_four_eq_one_of_ne hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_dombSym hp2 hp3)
      (dombSigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
      (dombCUnit_mul_sigma hp2 hp3) hp4 hne,
    mulEquiv_gal_top_bottom_zmod_of_mod_four_eq_one_of_ne hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_dombSym hp2 hp3)
      (dombSigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
      (dombCUnit_mul_sigma hp2 hp3) hp4 hne⟩

/-- Third branch of Section 3.1 (`p ≡ 1 (mod 12)`):
`Gal(𝔽_p(x, h^2) / 𝔽_p(t_δ))` is not cyclic and is isomorphic to
`Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)`. -/
theorem domb_gal_of_mod_twelve_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 12 = 1) :
    ¬ IsCyclic (franelSqField p ≃ₐ[dombFt p] franelSqField p) ∧
      Nonempty ((franelSqField p ≃ₐ[dombFt p] franelSqField p) ≃*
        Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp4 : p % 4 = 1 := by omega
  have heq : (dombNormUnit hp3)⁻¹ ^ ((p - 1) / 2) = aperySign p := by
    have hp6 : p % 6 = 1 := by omega
    rw [dombNormUnit_inv_pow_eq_one hp2 hp3, aperySign_def]
    simp only [hp6, ↓reduceIte]
  have : IsScalarTower (dombFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := domb_isQuadraticExtension hp2 hp3
  exact ⟨not_isCyclic_gal_top_bottom_of_mod_four_eq_one_of_eq hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_dombSym hp2 hp3)
      (dombSigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
      (dombCUnit_mul_sigma hp2 hp3) hp4 heq,
    mulEquiv_gal_top_bottom_prod_of_pow_eq hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_dombSym hp2 hp3)
      (dombSigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
      (dombCUnit_mul_sigma hp2 hp3) heq⟩

private noncomputable def dombRhoUnit (p : ℕ) [Fact p.Prime] : (RatFunc (ZMod p))ˣ :=
  Units.mk0 (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (dombDenPoly p))
    (by simpa [_root_.map_eq_zero] using dombDenPoly_ne_zero p)

private theorem dombParamElem_eq_unit_mul_gen (p : ℕ) [Fact p.Prime] :
    dombParamElem p =
      algebraMap (RatFunc (ZMod p)) (franelSqField p) (dombRhoUnit p : RatFunc (ZMod p)) *
        franelSqGen p := by rfl

private theorem dombRhoUnit_inv_mul_sigma_mul_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) :
    (dombRhoUnit p : RatFunc (ZMod p))⁻¹ * dombSigma hp2 hp3 (dombRhoUnit p : RatFunc (ZMod p)) *
        (dombCUnit p : RatFunc (ZMod p)) ^ 2 =
      algebraMap (ZMod p) (RatFunc (ZMod p)) (dombNormUnit hp3 : ZMod p) := by
  have hden1 := one_sub_eight_X_ne_zero p
  have hden2 := eight_X_sub_one_ne_zero p
  change (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (dombDenPoly p))⁻¹ *
      dombSigma hp2 hp3 (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (dombDenPoly p)) *
      (8 * RatFunc.X - 1) ^ 2 = algebraMap (ZMod p) (RatFunc (ZMod p)) 9
  rw [dombDenPoly_def, map_sub, map_one, map_mul, map_ofNat, RatFunc.algebraMap_X,
    map_sub, map_one, map_mul, dombSigma_eight hp2 hp3, dombSigma_X, map_ofNat]
  have hc := div_mul_cancel₀ (1 + RatFunc.X : RatFunc (ZMod p)) hden2
  have hprod : (1 - (8 : RatFunc (ZMod p)) * ((1 + RatFunc.X) / (8 * RatFunc.X - 1))) *
      (8 * RatFunc.X - 1) ^ 2 = 9 * (1 - 8 * RatFunc.X) := by
    linear_combination -8 * (8 * RatFunc.X - 1) * hc
  rw [mul_assoc, hprod, mul_left_comm, inv_mul_cancel₀ hden1, mul_one]

/-- Degree of `dombLaurentField p` over `RatFunc (ZMod p)` for `p ≡ 1 (mod 6)`. -/
theorem finrank_dombLaurentField_of_mod_six_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 6 = 1) :
    Module.finrank (RatFunc (ZMod p)) (dombLaurentField p) = (p - 1) / 2 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have : IsScalarTower (dombFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := domb_isQuadraticExtension hp2 hp3
  have heq : (dombNormUnit hp3)⁻¹ ^ ((p - 1) / 2) = aperySign p := by
    rw [dombNormUnit_inv_pow_eq_one hp2 hp3, aperySign_def]
    simp only [hp, ↓reduceIte]
  have htr := finrank_adjoin_laurent_eq_param (F_ps := dombSeries p) (dombDenPoly_ne_zero p)
    (dombSubst_spec p).1 (by rw [(dombSubst_spec p).2.1]; exact one_ne_zero)
    (dombSubst_clear p) (dombSeries_subst_den p)
  change Module.finrank (RatFunc (ZMod p)) (dombLaurentField p) =
    Module.finrank (dombFt p) ((dombFt p)⟮dombParamElem p⟯) at htr
  rw [htr, (finrank_adjoin_f_eq_div_two_iff_exists_liftInvolution_fix (Ft := dombFt p)
    (Fx := RatFunc (ZMod p)) (M := franelSqField p) hp2
    (HPoly_ratFunc_ne_zero p) (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_dombSym_unit hp2 hp3)
    (dombSigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p) (dombRhoUnit p)
    (dombParamElem_eq_unit_mul_gen p)).mpr ⟨(dombNormUnit hp3)⁻¹, heq, ?_⟩]
  have hap := liftInvolution_apply_f (Ft := dombFt p) (Fx := RatFunc (ZMod p))
    (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_dombSym_unit hp2 hp3)
    (dombNormUnit hp3)⁻¹ heq (dombRhoUnit p) (dombParamElem_eq_unit_mul_gen p)
  have hmul : ((dombNormUnit hp3)⁻¹ * dombNormUnit hp3 : (ZMod p)ˣ) = 1 := inv_mul_cancel _
  rw [dombRhoUnit_inv_mul_sigma_mul_sq hp2 hp3,
    ← IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) (franelSqField p),
    ← map_mul, ← Units.val_mul, hmul, Units.val_one, RingHom.map_one, one_mul] at hap
  exact hap

private noncomputable def dombLiftInvolution {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = aperySign p) :
    franelSqField p ≃ₐ[dombFt p] franelSqField p :=
  have : IsScalarTower (dombFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := domb_isQuadraticExtension hp2 hp3
  liftInvolution (Ft := dombFt p) (Fx := RatFunc (ZMod p)) (M := franelSqField p)
    hp2 (HPoly_ratFunc_ne_zero p) (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_dombSym_unit hp2 hp3) u hu

private theorem dombLiftInvolution_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = aperySign p) :
    dombLiftInvolution hp2 hp3 u hu ≠ 1 := fun h1 ↦ by
  have : IsScalarTower (dombFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := domb_isQuadraticExtension hp2 hp3
  have hmem : dombLiftInvolution hp2 hp3 u hu ∈
      (AlgEquiv.restrictScalarsHom (dombFt p) :
        (franelSqField p ≃ₐ[RatFunc (ZMod p)] franelSqField p) →*
          (franelSqField p ≃ₐ[dombFt p] franelSqField p)).range :=
    h1.symm ▸ Subgroup.one_mem _
  exact liftInvolution_notMem_range_restrictScalarsHom (Ft := dombFt p) (Fx := RatFunc (ZMod p))
    (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p) (franelSqGen_pow_div_two hp2)
    (adjoin_franelSqGen_eq_top p) (HPoly_ratFunc_not_pow_prime hp2 hp3)
    (HPoly_ratFunc_dombSym_unit hp2 hp3) (dombSigma_ne_one hp2 hp3) u hu hmem

private theorem dombLiftInvolution_mul_self_neg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hu : (-(dombNormUnit hp3)⁻¹) ^ ((p - 1) / 2) = aperySign p) :
    dombLiftInvolution hp2 hp3 (-(dombNormUnit hp3)⁻¹) hu *
      dombLiftInvolution hp2 hp3 (-(dombNormUnit hp3)⁻¹) hu = 1 := by
  have : IsScalarTower (dombFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := domb_isQuadraticExtension hp2 hp3
  rw [← sq, dombLiftInvolution, liftInvolution_sq_eq_one_iff (Ft := dombFt p)
    (Fx := RatFunc (ZMod p)) (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_dombSym_unit hp2 hp3)
    (dombCUnit_mul_sigma hp2 hp3) (-(dombNormUnit hp3)⁻¹) hu]
  exact Or.inr rfl

private theorem dombLiftInvolution_apply_paramElem_neg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (hu : (-(dombNormUnit hp3)⁻¹) ^ ((p - 1) / 2) = aperySign p) :
    dombLiftInvolution hp2 hp3 (-(dombNormUnit hp3)⁻¹) hu (dombParamElem p) =
      -dombParamElem p := by
  have : IsScalarTower (dombFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := domb_isQuadraticExtension hp2 hp3
  have hap := liftInvolution_apply_f (Ft := dombFt p) (Fx := RatFunc (ZMod p))
    (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_dombSym_unit hp2 hp3)
    (-(dombNormUnit hp3)⁻¹) hu (dombRhoUnit p) (dombParamElem_eq_unit_mul_gen p)
  have hmul : (-(dombNormUnit hp3)⁻¹ * dombNormUnit hp3 : (ZMod p)ˣ) = -1 := by
    rw [neg_mul, inv_mul_cancel]
  rw [dombRhoUnit_inv_mul_sigma_mul_sq hp2 hp3,
    ← IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) (franelSqField p),
    ← map_mul, ← Units.val_mul, hmul, Units.val_neg, Units.val_one,
    RingHom.map_neg, RingHom.map_one, neg_one_mul] at hap
  exact hap

private theorem finrank_dombParam_of_mod_twelve_eq_five {p : ℕ} [Fact p.Prime]
    (h5 : p % 12 = 5) :
    Module.finrank (dombFt p) ((dombFt p)⟮dombParamElem p⟯) = p - 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp4 : p % 4 = 1 := by omega
  have : IsScalarTower (dombFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := domb_isQuadraticExtension hp2 hp3
  have hne : (dombNormUnit hp3)⁻¹ ^ ((p - 1) / 2) ≠ aperySign p := by
    have hp' : p % 6 ≠ 1 := by omega
    rw [dombNormUnit_inv_pow_eq_one hp2 hp3, aperySign_def]
    simp only [hp', ↓reduceIte]
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      linear_combination (by simpa using congrArg Units.val h : (1 : ZMod p) = -1)
    exact zmod_ne_zero_of_prime_ne Nat.prime_two hp2 h2
  have hcyc := (domb_gal_of_mod_twelve_eq_five h5).1
  obtain ⟨ι, ⟨hι1, hι2, ⟨σ₂, rfl⟩, hιw⟩, _⟩ :=
    existsUnique_involution_mem_range_neg_w_of_mod_four_eq_one_of_ne (Ft := dombFt p)
      (Fx := RatFunc (ZMod p)) (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_dombSym_unit hp2 hp3)
      (dombSigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
      (dombCUnit_mul_sigma hp2 hp3) hp4 hne
  refine finrank_adjoin_f_eq_sub_one_of_cyclic_neg (Ft := dombFt p) (Fx := RatFunc (ZMod p))
    (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_dombSym_unit hp2 hp3)
    (dombSigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
    (dombParamElem_eq_unit_mul_gen p) hcyc hι1 hι2 ?_
  change σ₂ (dombParamElem p) = -dombParamElem p
  change σ₂ (franelSqGen p) = -franelSqGen p at hιw
  rw [dombParamElem_eq_unit_mul_gen, map_mul, σ₂.commutes, hιw, mul_neg]

private theorem finrank_dombParam_of_mod_twelve_eq_eleven {p : ℕ} [Fact p.Prime]
    (h11 : p % 12 = 11) :
    Module.finrank (dombFt p) ((dombFt p)⟮dombParamElem p⟯) = p - 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp4 : p % 4 = 3 := by omega
  have : IsScalarTower (dombFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := domb_isQuadraticExtension hp2 hp3
  have hcyc := isCyclic_gal_top_bottom_of_mod_four_eq_three (Ft := dombFt p)
    (Fx := RatFunc (ZMod p)) (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_dombSym_unit hp2 hp3)
    (dombSigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
    (dombCUnit_mul_sigma hp2 hp3) hp4
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
  have hu_neg : (-(dombNormUnit hp3)⁻¹) ^ ((p - 1) / 2) = aperySign p := by
    have hp' : p % 6 ≠ 1 := by omega
    rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow, dombNormUnit_inv_pow_eq_one hp2 hp3,
      mul_one, aperySign_def]
    simp only [hp', ↓reduceIte]
  exact finrank_adjoin_f_eq_sub_one_of_cyclic_neg (Ft := dombFt p) (Fx := RatFunc (ZMod p))
    (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_dombSym_unit hp2 hp3)
    (dombSigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
    (dombParamElem_eq_unit_mul_gen p) hcyc
    (dombLiftInvolution_ne_one hp2 hp3 _ hu_neg)
    (dombLiftInvolution_mul_self_neg hp2 hp3 hu_neg)
    (dombLiftInvolution_apply_paramElem_neg hp2 hp3 hu_neg)

/-- Degree of `dombLaurentField p` over `RatFunc (ZMod p)` for `p ≡ 5 (mod 6)`. -/
theorem finrank_dombLaurentField_of_mod_six_eq_five {p : ℕ} [Fact p.Prime] (hp : p % 6 = 5) :
    Module.finrank (RatFunc (ZMod p)) (dombLaurentField p) = p - 1 := by
  have htr := finrank_adjoin_laurent_eq_param (F_ps := dombSeries p) (dombDenPoly_ne_zero p)
    (dombSubst_spec p).1 (by rw [(dombSubst_spec p).2.1]; exact one_ne_zero)
    (dombSubst_clear p) (dombSeries_subst_den p)
  change Module.finrank (RatFunc (ZMod p)) (dombLaurentField p) =
    Module.finrank (dombFt p) ((dombFt p)⟮dombParamElem p⟯) at htr
  rw [htr]
  rcases (show p % 12 = 5 ∨ p % 12 = 11 by omega) with h5 | h11
  · exact finrank_dombParam_of_mod_twelve_eq_five h5
  · exact finrank_dombParam_of_mod_twelve_eq_eleven h11

/-- Canonical Kummer ratio embedding `Gal(dombLaurentField p / RatFunc (ZMod p)) →* (ZMod p)ˣ`. -/
noncomputable def dombKummerHom (p : ℕ) [Fact p.Prime] :
    (dombLaurentField p ≃ₐ[RatFunc (ZMod p)] dombLaurentField p) →* (ZMod p)ˣ :=
  kummerRatioHom (RatFunc (ZMod p)) (dombLaurentField p) p (dombLaurentGen p)
    (seriesLaurentGen_pow_sub_one (constantCoeff_dombSeries p)
      (dombSeries_eq_dombPoly_mul_pow p)).1
    ⟨(algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (dombPoly p))⁻¹,
      (seriesLaurentGen_pow_sub_one (constantCoeff_dombSeries p)
        (dombSeries_eq_dombPoly_mul_pow p)).2.symm⟩

private theorem adjoin_dombLaurentGen_eq_top (p : ℕ) [Fact p.Prime] :
    (RatFunc (ZMod p))⟮dombLaurentGen p⟯ = ⊤ := by
  rw [dombLaurentGen_def]
  exact IntermediateField.adjoin_adjoinSimple_gen_eq_top _

/-- `dombKummerHom p` is injective. -/
theorem dombKummerHom_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (dombKummerHom p) :=
  kummerRatioHom_injective (RatFunc (ZMod p)) (dombLaurentField p) p (dombLaurentGen p) _ _
    (adjoin_dombLaurentGen_eq_top p)

/-- Galois-group part of the first branch of Theorem 3 (`p ≡ 1 (mod 6)`):
the image of `Gal(𝔽_p(t, f_δ) / 𝔽_p(t))` in `(ZMod p)ˣ` is `squaresSubgroup p`. -/
theorem domb_kummerRange_eq_squaresSubgroup {p : ℕ} [Fact p.Prime] (hp : p % 6 = 1) :
    (dombKummerHom p).range = squaresSubgroup p := by
  have hp2 : p ≠ 2 := by omega
  have : FiniteDimensional (RatFunc (ZMod p)) (dombLaurentField p) :=
    seriesLaurentAdjoin_finiteDimensional (constantCoeff_dombSeries p)
      (dombSeries_eq_dombPoly_mul_pow p)
  have : IsGalois (RatFunc (ZMod p)) (dombLaurentField p) :=
    seriesLaurentAdjoin_isGalois (constantCoeff_dombSeries p)
      (dombSeries_eq_dombPoly_mul_pow p)
  exact kummerRatioHom_range_eq_squaresSubgroup (RatFunc (ZMod p)) (dombLaurentField p) p
    (dombLaurentGen p) _ _ hp2 (adjoin_dombLaurentGen_eq_top p)
    (finrank_dombLaurentField_of_mod_six_eq_one hp)

/-- Galois-group part of the second branch of Theorem 3 (`p ≡ 5 (mod 6)`):
the image of `Gal(𝔽_p(t, f_δ) / 𝔽_p(t))` in `(ZMod p)ˣ` is the full group `⊤`. -/
theorem domb_kummerRange_eq_top {p : ℕ} [Fact p.Prime] (hp : p % 6 = 5) :
    (dombKummerHom p).range = ⊤ := by
  have : FiniteDimensional (RatFunc (ZMod p)) (dombLaurentField p) :=
    seriesLaurentAdjoin_finiteDimensional (constantCoeff_dombSeries p)
      (dombSeries_eq_dombPoly_mul_pow p)
  have : IsGalois (RatFunc (ZMod p)) (dombLaurentField p) :=
    seriesLaurentAdjoin_isGalois (constantCoeff_dombSeries p)
      (dombSeries_eq_dombPoly_mul_pow p)
  exact kummerRatioHom_range_eq_top (RatFunc (ZMod p)) (dombLaurentField p) p
    (dombLaurentGen p) _ _ (adjoin_dombLaurentGen_eq_top p)
    (finrank_dombLaurentField_of_mod_six_eq_five hp)

/-- Factorization part of the first branch of Theorem 3 (`p ≡ 1 (mod 6)`):
`dombPoly p = B ^ 2` for some `B ∈ (ZMod p)[X]`. -/
theorem dombPoly_eq_sq {p : ℕ} [Fact p.Prime] (hp : p % 6 = 1) :
    ∃ B : (ZMod p)[X], dombPoly p = B ^ 2 := by
  have hp2 : p ≠ 2 := by omega
  have hdeg : Module.finrank (RatFunc (ZMod p)) (dombLaurentField p) = (p - 1) / 2 ∨
      Module.finrank (RatFunc (ZMod p)) (dombLaurentField p) = p - 1 :=
    Or.inl (finrank_dombLaurentField_of_mod_six_eq_one hp)
  have hsq : IsSquare (dombPoly p) :=
    (seriesLaurentKummer_range_eq_squaresSubgroup_iff hp2 (constantCoeff_dombSeries p)
      (dombSeries_eq_dombPoly_mul_pow p) hdeg).mp (domb_kummerRange_eq_squaresSubgroup hp)
  obtain ⟨B, hB⟩ := hsq
  exact ⟨B, by rw [hB, sq]⟩

/-- Repaired factorization part of the second branch of Theorem 3 (`p ≡ 5 (mod 6)`):
`dombPoly p = (64X^2 + 20X + 1) * B ^ 2` for some `B ∈ (ZMod p)[X]`. -/
theorem dombPoly_eq_disc_mul_sq {p : ℕ} [Fact p.Prime] (hp : p % 6 = 5) :
    ∃ B : (ZMod p)[X], dombPoly p = (64 * Polynomial.X ^ 2 + 20 * Polynomial.X + 1) * B ^ 2 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have := neZero_two_of_ne_two (F := dombFt p) hp2
  have := domb_isQuadraticExtension hp2 hp3
  have hdeg : Module.finrank (RatFunc (ZMod p)) (dombLaurentField p) = (p - 1) / 2 ∨
      Module.finrank (RatFunc (ZMod p)) (dombLaurentField p) = p - 1 :=
    Or.inr (finrank_dombLaurentField_of_mod_six_eq_five hp)
  have hnot_sq : ¬ IsSquare (dombPoly p) :=
    (seriesLaurentKummer_range_eq_top_iff hp2 (constantCoeff_dombSeries p)
      (dombSeries_eq_dombPoly_mul_pow p) hdeg).mp (domb_kummerRange_eq_top hp)
  let A_Ft : dombFt p := dombSubstEquiv p (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (dombPoly p))
  have hnot_Ft : ¬ IsSquare A_Ft := by
    dsimp [A_Ft]
    rw [isSquare_dombSubstEquiv_poly_iff]
    exact hnot_sq
  have haev := aeval_trunc_eq_inv_pow_mul_HPoly_sq (dombSeries_eq_dombPoly_mul_pow p)
    (dombDenPoly_ne_zero p) (dombDenPoly_ne_zero p) (dombSubst_spec p).1
    (by rw [(dombSubst_spec p).2.1]; exact one_ne_zero)
    (dombSubst_clear p) (dombSeries_subst_den p)
  have hsq_Fx : IsSquare (algebraMap (dombFt p) (RatFunc (ZMod p)) A_Ft) := by
    change IsSquare (A_Ft : RatFunc (ZMod p))
    dsimp [A_Ft]
    rw [coe_dombSubstEquiv, ratFuncSubstHom_algebraMap, haev]
    have hp_odd := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
    have hp_pos := (Fact.out : p.Prime).pos
    refine ⟨(algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (dombDenPoly p))⁻¹ ^ ((p - 1) / 2) *
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p), ?_⟩
    rw [← pow_two, mul_pow, ← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
  have hs_not : dombSqrtGen p ∉ Set.range (algebraMap (dombFt p) (RatFunc (ZMod p))) := by
    rintro ⟨u, hu⟩
    exact not_isSquare_dombDiscFt hp2 hp3 ⟨u, (algebraMap (dombFt p) (RatFunc (ZMod p))).injective
      (by rw [← dombSqrtGen_sq, ← hu, sq, map_mul])⟩
  obtain ⟨_, v, hv⟩ := isSquare_mul_disc_of_not_isSquare (dombSqrtGen_sq p) hs_not hsq_Fx hnot_Ft
  rw [← dombDiscPoly_def]
  exact exists_eq_mul_sq_of_ratFuncSubstEquiv_eq_mul_sq (dombDenPoly_ne_zero p)
    (dombDiscPoly_squarefree hp2 hp3) (dombSubst_spec p).1
    (by rw [(dombSubst_spec p).2.1]; exact one_ne_zero) (dombSubst_clear p) hv

/-- Unsigned-Domb form (`t ↦ -t`) of the `p ≡ 5 (mod 6)` factorization:
`(dombPoly p).comp (-X) = (64X^2 - 20X + 1) * C ^ 2` for some `C ∈ (ZMod p)[X]`. -/
theorem dombPoly_comp_neg_X_eq_minus_disc_mul_sq {p : ℕ} [Fact p.Prime] (hp : p % 6 = 5) :
    ∃ C : (ZMod p)[X],
      (dombPoly p).comp (-Polynomial.X) =
        (64 * Polynomial.X ^ 2 - 20 * Polynomial.X + 1) * C ^ 2 := by
  obtain ⟨B, hB⟩ := dombPoly_eq_disc_mul_sq hp
  refine ⟨B.comp (-Polynomial.X), ?_⟩
  rw [hB, Polynomial.mul_comp, Polynomial.pow_comp]
  congr 1
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.ofNat_comp, Polynomial.X_comp, Polynomial.one_comp]
  ring

/-- Complete repaired statement of Theorem 3 (`apery.tex:279–290`). -/
theorem thm_domb (p : ℕ) [Fact p.Prime] :
    (p % 6 = 1 →
        (∃ B : (ZMod p)[X], dombPoly p = B ^ 2) ∧
          (dombKummerHom p).range = squaresSubgroup p) ∧
      (p % 6 = 5 →
        (∃ B : (ZMod p)[X],
            dombPoly p = (64 * Polynomial.X ^ 2 + 20 * Polynomial.X + 1) * B ^ 2) ∧
          (dombKummerHom p).range = ⊤) :=
  ⟨fun hp ↦ ⟨dombPoly_eq_sq hp, domb_kummerRange_eq_squaresSubgroup hp⟩,
   fun hp ↦ ⟨dombPoly_eq_disc_mul_sq hp, domb_kummerRange_eq_top hp⟩⟩

end DombTowerAndMainTheorem

section DombLinearSignErratum

/-- Non-vacuity witness at `p = 5` (`5 ≡ 5 (mod 6)`): because `20 ≡ -20 ≡ 0 (mod 5)`, the literal
polynomial factorization `dombPoly 5 = (64X^2 - 20X + 1) * B^2` holds over `ZMod 5`. -/
theorem dombPoly_five_eq_minus_disc_mul_sq :
    (have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
     5 % 6 = 5 ∧
       ∃ B : (ZMod 5)[X], dombPoly 5 = (64 * Polynomial.X ^ 2 - 20 * Polynomial.X + 1) * B ^ 2) :=
  by
  dsimp only
  have h20z : (20 : ZMod 5) = 0 := by decide
  have h20 : (20 : (ZMod 5)[X]) = 0 := by
    rw [← map_ofNat Polynomial.C 20, h20z, map_zero]
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨by decide, ?_⟩
  obtain ⟨B, hB⟩ := dombPoly_eq_disc_mul_sq (p := 5) (by decide)
  exact ⟨B, by rw [hB, h20, zero_mul, add_zero, sub_zero]⟩

private theorem step_domb11 {n : ℕ} (hn : 1 ≤ n) {a b c : ZMod 11}
    (h0 : (dombCoeff (n - 1) : ZMod 11) = a) (h1 : (dombCoeff n : ZMod 11) = b)
    (hrel : ((n + 1 : ZMod 11)) ^ 3 * c +
      2 * (2 * (n : ZMod 11) + 1) * (5 * (n : ZMod 11) ^ 2 + 5 * (n : ZMod 11) + 2) * b +
      64 * (n : ZMod 11) ^ 3 * a = 0)
    (hnz : ((n + 1 : ZMod 11)) ≠ 0) :
    (dombCoeff (n + 1) : ZMod 11) = c := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hrec := congrArg (fun z : ℤ ↦ (z : ZMod 11)) (dombCoeff_recurrence n hn)
  push_cast at hrec
  rw [h0, h1] at hrec
  have hdiff : ((n + 1 : ZMod 11)) ^ 3 * ((dombCoeff (n + 1) : ZMod 11) - c) = 0 := by
    linear_combination hrec - hrel
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero 3 hnz))

/-- Explicit evaluation `(dombPoly 11).eval 3 = 10` in `ZMod 11` via the three-term recurrence. -/
theorem dombPoly_eleven_eval_three : (dombPoly 11).eval (3 : ZMod 11) = 10 := by
  have h0 : (dombCoeff 0 : ZMod 11) = 1 := by rw [dombCoeff_zero]; rfl
  have h1 : (dombCoeff 1 : ZMod 11) = 7 := by rw [dombCoeff_one]; decide
  have h2 : (dombCoeff 2 : ZMod 11) = 6 := step_domb11 (by decide) h0 h1 (by decide) (by decide)
  have h3 : (dombCoeff 3 : ZMod 11) = 8 := step_domb11 (by decide) h1 h2 (by decide) (by decide)
  have h4 : (dombCoeff 4 : ZMod 11) = 10 := step_domb11 (by decide) h2 h3 (by decide) (by decide)
  have h5 : (dombCoeff 5 : ZMod 11) = 0 := step_domb11 (by decide) h3 h4 (by decide) (by decide)
  have h6 : (dombCoeff 6 : ZMod 11) = 2 := step_domb11 (by decide) h4 h5 (by decide) (by decide)
  have h7 : (dombCoeff 7 : ZMod 11) = 10 := step_domb11 (by decide) h5 h6 (by decide) (by decide)
  have h8 : (dombCoeff 8 : ZMod 11) = 7 := step_domb11 (by decide) h6 h7 (by decide) (by decide)
  have h9 : (dombCoeff 9 : ZMod 11) = 2 := step_domb11 (by decide) h7 h8 (by decide) (by decide)
  have h10 : (dombCoeff 10 : ZMod 11) = 1 := step_domb11 (by decide) h8 h9 (by decide) (by decide)
  have hsum : dombPoly 11 = ∑ k ∈ Finset.range 11,
      Polynomial.C ((dombPoly 11).coeff k) * Polynomial.X ^ k := by
    have : NeZero 11 := ⟨by decide⟩
    ext k
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < 11
    · rw [Finset.sum_eq_single k]
      · simp
      · intro n _ hnk; simp [Ne.symm hnk]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [coeff_dombPoly]
      simp only [hk, ↓reduceIte]
      rw [eq_comm]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have : k ≠ n := by have := Finset.mem_range.mp hn; omega
      simp [this]
  rw [hsum, Polynomial.eval_finsetSum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    coeff_dombPoly, show (0 : ℕ) < 11 by decide, show (1 : ℕ) < 11 by decide,
    show (2 : ℕ) < 11 by decide, show (3 : ℕ) < 11 by decide, show (4 : ℕ) < 11 by decide,
    show (5 : ℕ) < 11 by decide, show (6 : ℕ) < 11 by decide, show (7 : ℕ) < 11 by decide,
    show (8 : ℕ) < 11 by decide, show (9 : ℕ) < 11 by decide, show (10 : ℕ) < 11 by decide,
    ↓reduceIte, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  decide

/-- Counterexample at `p = 11` (`11 ≡ 5 (mod 6)`) refuting the `-20t` linear sign in
Theorem 3 (`apery.tex:288`): no `B ∈ (ZMod 11)[X]` satisfies
`dombPoly 11 = (64X^2 - 20X + 1) * B^2`. -/
theorem not_exists_dombPoly_eleven_eq_minus_disc_mul_sq :
    Nat.Prime 11 ∧ 11 % 6 = 5 ∧
      ¬ ∃ B : (ZMod 11)[X],
        dombPoly 11 = (64 * Polynomial.X ^ 2 - 20 * Polynomial.X + 1) * B ^ 2 := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨B, hB⟩
  have hev := congrArg (Polynomial.eval (3 : ZMod 11)) hB
  rw [dombPoly_eleven_eval_three, Polynomial.eval_mul, Polynomial.eval_pow] at hev
  have hroot :
      Polynomial.eval (3 : ZMod 11)
        (64 * Polynomial.X ^ 2 - 20 * Polynomial.X + 1 : (ZMod 11)[X]) = 0 := by
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    decide
  rw [hroot, zero_mul] at hev
  exact (by decide : (10 : ZMod 11) ≠ 0) hev

/-- Refutation of the universally quantified `-20t` factorization over primes `p ≡ 5 (mod 6)`. -/
theorem not_forall_dombPoly_minus_disc :
    ¬ ∀ p : ℕ, p.Prime → p % 6 = 5 →
      ∃ B : (ZMod p)[X], dombPoly p = (64 * Polynomial.X ^ 2 - 20 * Polynomial.X + 1) * B ^ 2 :=
  fun hall ↦
    not_exists_dombPoly_eleven_eq_minus_disc_mul_sq.2.2
      (hall 11 not_exists_dombPoly_eleven_eq_minus_disc_mul_sq.1
        not_exists_dombPoly_eleven_eq_minus_disc_mul_sq.2.1)

end DombLinearSignErratum

end Papers.arxiv_2510_23298
