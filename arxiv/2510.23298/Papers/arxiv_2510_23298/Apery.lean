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
# Galois Groups and Truncation Factorizations for the Apéry Series Modulo Primes

This module formalizes under standard Lean axioms the Galois-group and polynomial-factorization
theorems for the Apéry generating series modulo primes (Theorem 1 and Theorem 2) together with
the rational-parameter tower over `𝔽_p(t)` (Lemma 5, Lemma 7, Proposition 8 on the abelian
Galois property of `𝔽_p(x, h^2) / 𝔽_p(t)`, Lemma 9, and Proposition 10) from `arXiv:2510.23298`.

## Main declarations

* **Rational parameterization & quadratic extension (Lemma 5)**:
  - `aperyT`, `aperyFt`, `aperyDiscPoly`, `aperyDiscFt`, `aperySqrtGen`: canonical realization of
    `t = x(1 - 8x) / (1 + x)`, `𝔽_p(t)`, discriminant `t^2 - 34t + 1`, and square-root generator
    `16x + t - 1`.
  - `aperyT_three_eq_X`, `not_isQuadraticExtension_aperyFt_three`,
    `not_forall_odd_prime_apery_isQuadraticExtension`: disproof of Lemma 5 at the odd prime
    `p = 3`, where `t = x` and `[𝔽_3(x) : 𝔽_3(t)] = 1`.
  - `apery_isQuadraticExtension`, `apery_isQuadraticExtension_five`, `aperySigma`,
    `aperySigma_ne_one`, `aperySigma_sq`, `aperySigma_X`: sharp `p ≠ 2, 3` quadratic extension and
    nontrivial Galois involution `x ↦ (1 - 8x) / (8 + 8x)`, plus non-vacuity witness at `p = 5`.
* **Action on `H_p` & abelian Galois tower (Lemma 7, Lemma 9, Proposition 10)**:
  - `HPoly_ratFunc_eq_aperySigma_of_mod_six_eq_one`,
    `HPoly_ratFunc_eq_neg_aperySigma_of_mod_six_eq_five`: Möbius symmetry of `H_p` under `σ`.
  - `apery_franelSqField_isAbelianGalois`: `𝔽_p(x, h^2) / 𝔽_p(t)` is abelian Galois for every odd
    prime `p` (including `p = 3`).
  - `apery_exists_involution_notMem_range_iff`, `apery_liftInvolution_sq_eq_one_iff`: involution
    criterion `u = ±8 / 9` (Lemma 9).
  - `not_apery_gal_card_at_three`, `apery_gal_seven_nonvacuous`, `apery_gal_of_mod_four_eq_three`,
    `apery_gal_of_mod_twentyFour_eq_thirteen_or_seventeen`,
    `apery_gal_of_mod_twentyFour_eq_one_or_five`: `p = 3` counterexample, `p = 7` witness, and
    sharp `p ≠ 2, 3` Galois-group classification (Proposition 10).
* **Main Apéry theorems (Theorem 1 and Theorem 2)**:
  - `apery_kummerRange_eq_squaresSubgroup`, `apery_kummerRange_eq_top`, `thm_apery`: Galois group
    image `S` for `p ≡ 1, 5, 7, 11 (mod 24)` and `𝔽_pˣ` for `p ≡ 13, 17, 19, 23 (mod 24)`.
  - `aperyPoly_eq_sq`, `aperyPoly_eq_disc_mul_sq`, `thm_Ap`: polynomial factorization
    `A_p = B_p^2` vs `A_p = (t^2 - 34t + 1) B_p^2` in `(ZMod p)[X]`.

## Source correspondence

`apery.tex`:
* Introduction, Theorem 1 (L217–226) and Theorem 2 (L232–239).
* Apéry section, Lemma 5 (L321–328), Lemma 7 (L370–405), Proposition 8 (L408–420), Lemma 9
  (L422–429), Proposition 10 (L431–456), and proofs of Theorems 1 and 2 (L460–485).

## Formalization notes

* Apéry section (L318, L321–324, L422–440): the section fixes an "odd prime number `p`", but at
  `p = 3` one has `1 - 8x = 1 + x` in `𝔽_3[x]`, so `t = x(1 - 8x)/(1 + x) = x`, `[𝔽_3(x) : 𝔽_3(t)]
  = 1` (`not_isQuadraticExtension_aperyFt_three`), `9 = 0` in `𝔽_3`, and `|Gal(𝔽_3(x, h^2) /
  𝔽_3(t))| = 1 ≠ 2 = |ℤ/(3 - 1)ℤ|` despite `3 ≡ 3 (mod 4)` (`not_apery_gal_card_at_three`).
  Adding `p ≠ 3` repairs Lemma 5, Lemma 9, and Proposition 10, while the abelian Galois property
  still holds at `p = 3` (`apery_franelSqField_isAbelianGalois`). Note Theorem 1 and Theorem 2
  already exclude `p = 2, 3` via `p mod 24`.
-/

public section

namespace Papers.arxiv_2510_23298

open IntermediateField Polynomial
open scoped LaurentSeries PowerSeries

section AperySetup

private theorem zmod_ne_zero_of_prime_ne {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q) :
    (q : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hdvd ↦ hpq ((Nat.prime_dvd_prime_iff_eq Fact.out hq).mp hdvd)

private theorem neZero_two_of_ne_two {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    [Algebra (ZMod p) F] : NeZero (2 : F) :=
  ⟨by
    have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
    simpa [map_ofNat] using (algebraMap (ZMod p) F).injective.ne h2⟩

/-- Numerator polynomial `X(1 - 8X)` of the Apéry rational substitution. -/
noncomputable def aperyNumPoly (p : ℕ) : (ZMod p)[X] :=
  Polynomial.X * (1 - 8 * Polynomial.X)

/-- Definitional unfolding of `aperyNumPoly`. -/
theorem aperyNumPoly_def (p : ℕ) :
    aperyNumPoly p = Polynomial.X * (1 - 8 * Polynomial.X) := by rfl

/-- Denominator polynomial `1 + X` of the Apéry rational substitution. -/
noncomputable def aperyDenPoly (p : ℕ) : (ZMod p)[X] :=
  1 + Polynomial.X

/-- Definitional unfolding of `aperyDenPoly`. -/
theorem aperyDenPoly_def (p : ℕ) : aperyDenPoly p = 1 + Polynomial.X := by rfl

/-- `aperyDenPoly p` is nonzero for every prime `p`. -/
theorem aperyDenPoly_ne_zero (p : ℕ) [Fact p.Prime] : aperyDenPoly p ≠ 0 := by
  rw [aperyDenPoly_def, add_comm]
  exact Polynomial.X_add_C_ne_zero 1

/-- Discriminant polynomial `X^2 - 34X + 1` for the Apéry sequence. -/
noncomputable def aperyDiscPoly (p : ℕ) : (ZMod p)[X] :=
  Polynomial.X ^ 2 - 34 * Polynomial.X + 1

/-- Definitional unfolding of `aperyDiscPoly`. -/
theorem aperyDiscPoly_def (p : ℕ) :
    aperyDiscPoly p = Polynomial.X ^ 2 - 34 * Polynomial.X + 1 := by rfl

/-- Rational parameter `t = X(1 - 8X) / (1 + X)` in `RatFunc (ZMod p)`. -/
noncomputable def aperyT (p : ℕ) [Fact p.Prime] : RatFunc (ZMod p) :=
  algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (aperyNumPoly p) /
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (aperyDenPoly p)

/-- Definitional unfolding of `aperyT`. -/
theorem aperyT_def (p : ℕ) [Fact p.Prime] :
    aperyT p =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (aperyNumPoly p) /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (aperyDenPoly p) := by rfl

/-- Explicit rational-function formula `aperyT p = X(1 - 8X) / (1 + X)`. -/
theorem aperyT_eq (p : ℕ) [Fact p.Prime] :
    aperyT p = RatFunc.X * (1 - 8 * RatFunc.X) / (1 + RatFunc.X) := by
  rw [aperyT_def, aperyNumPoly_def, aperyDenPoly_def]
  simp [RatFunc.algebraMap_X, map_ofNat]

/-- Base subfield `𝔽_p(t) = (ZMod p)⟮aperyT p⟯` inside `RatFunc (ZMod p)`. -/
noncomputable abbrev aperyFt (p : ℕ) [Fact p.Prime] :
    IntermediateField (ZMod p) (RatFunc (ZMod p)) :=
  (ZMod p)⟮aperyT p⟯

private theorem aperySubst_clear (p : ℕ) [Fact p.Prime] :
    (aperyDenPoly p : (ZMod p)⟦X⟧) * aperySubst p = (aperyNumPoly p : (ZMod p)⟦X⟧) := by
  rw [aperyDenPoly_def, aperyNumPoly_def]
  exact (aperySubst_spec p).2.2

private theorem aperySeries_subst_den (p : ℕ) :
    (aperySeries p).subst (aperySubst p) =
      (aperyDenPoly p : (ZMod p)⟦X⟧) * franelSeries p ^ 2 := by
  rw [aperyDenPoly_def]
  exact aperySeries_subst p

/-- Canonical `(ZMod p)`-algebra isomorphism `RatFunc (ZMod p) ≃ₐ[ZMod p] aperyFt p` sending
`X ↦ aperyT p`. -/
noncomputable def aperySubstEquiv (p : ℕ) [Fact p.Prime] :
    RatFunc (ZMod p) ≃ₐ[ZMod p] aperyFt p :=
  ratFuncSubstEquiv (aperyDenPoly_ne_zero p) (aperySubst_spec p).1
    (by rw [(aperySubst_spec p).2.1]; exact one_ne_zero) (aperySubst_clear p)

private theorem coe_aperySubstEquiv (p : ℕ) [Fact p.Prime] (r : RatFunc (ZMod p)) :
    (aperySubstEquiv p r : RatFunc (ZMod p)) =
      ratFuncSubstHom (aperyDenPoly_ne_zero p) (aperySubst_spec p).1
        (by rw [(aperySubst_spec p).2.1]; exact one_ne_zero) (aperySubst_clear p) r :=
  coe_ratFuncSubstEquiv _ _ _ _ r

private theorem isSquare_aperySubstEquiv_poly_iff (p : ℕ) [Fact p.Prime] (P : (ZMod p)[X]) :
    IsSquare (aperySubstEquiv p (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) P)) ↔ IsSquare P :=
  isSquare_ratFuncSubstEquiv_iff _ _ _ _ P

/-- Discriminant element `t^2 - 34t + 1` in `aperyFt p`. -/
noncomputable def aperyDiscFt (p : ℕ) [Fact p.Prime] : aperyFt p :=
  aperySubstEquiv p (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (aperyDiscPoly p))

/-- Definitional unfolding of `aperyDiscFt`. -/
theorem aperyDiscFt_def (p : ℕ) [Fact p.Prime] :
    aperyDiscFt p =
      aperySubstEquiv p (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (aperyDiscPoly p)) := by rfl

/-- Coercing `aperyDiscFt p` into `RatFunc (ZMod p)` gives `aperyT p ^ 2 - 34 * aperyT p + 1`. -/
theorem coe_aperyDiscFt (p : ℕ) [Fact p.Prime] :
    (aperyDiscFt p : RatFunc (ZMod p)) = aperyT p ^ 2 - 34 * aperyT p + 1 := by
  rw [aperyDiscFt_def, coe_aperySubstEquiv, ratFuncSubstHom_algebraMap, ← aperyT_def,
    aperyDiscPoly_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X]

/-- Square-root generator `16X + t - 1` of `RatFunc (ZMod p)` over `aperyFt p`. -/
noncomputable def aperySqrtGen (p : ℕ) [Fact p.Prime] : RatFunc (ZMod p) :=
  16 * RatFunc.X + aperyT p - 1

/-- Definitional unfolding of `aperySqrtGen`. -/
theorem aperySqrtGen_def (p : ℕ) [Fact p.Prime] :
    aperySqrtGen p = 16 * RatFunc.X + aperyT p - 1 := by rfl

/-- The modulo-`p` Apéry power series coerced into `(ZMod p)⸨X⸩`. -/
noncomputable def aperyLaurent (p : ℕ) : (ZMod p)⸨X⸩ :=
  ((aperySeries p : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)

/-- Definitional unfolding of `aperyLaurent`. -/
theorem aperyLaurent_def (p : ℕ) :
    aperyLaurent p = ((aperySeries p : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) := by rfl

/-- Intrinsic field extension `𝔽_p(t)(f_α) = (RatFunc (ZMod p))⟮aperyLaurent p⟯` inside
`(ZMod p)⸨X⸩`. -/
noncomputable abbrev aperyLaurentField (p : ℕ) [Fact p.Prime] :
    IntermediateField (RatFunc (ZMod p)) ((ZMod p)⸨X⸩) :=
  (RatFunc (ZMod p))⟮aperyLaurent p⟯

/-- Canonical generator `f_α` of `aperyLaurentField p` over `RatFunc (ZMod p)`. -/
noncomputable def aperyLaurentGen (p : ℕ) [Fact p.Prime] : aperyLaurentField p :=
  IntermediateField.AdjoinSimple.gen (RatFunc (ZMod p)) (aperyLaurent p)

/-- Definitional unfolding of `aperyLaurentGen`. -/
theorem aperyLaurentGen_def (p : ℕ) [Fact p.Prime] :
    aperyLaurentGen p = IntermediateField.AdjoinSimple.gen (RatFunc (ZMod p)) (aperyLaurent p) :=
  by rfl

/-- Parameterized Apéry element `(1 + X) * h^2` inside `franelSqField p`. -/
noncomputable def aperyParamElem (p : ℕ) [Fact p.Prime] : franelSqField p :=
  algebraMap (RatFunc (ZMod p)) (franelSqField p)
    (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (aperyDenPoly p)) * franelSqGen p

/-- Definitional unfolding of `aperyParamElem`. -/
theorem aperyParamElem_def (p : ℕ) [Fact p.Prime] :
    aperyParamElem p =
      algebraMap (RatFunc (ZMod p)) (franelSqField p)
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (aperyDenPoly p)) * franelSqGen p := by rfl

end AperySetup

section QuadraticExtensionAndLemmaFive

private theorem adjoin_ratFunc_X_eq_top (K : Type*) [Field K] :
    (K⟮(RatFunc.X : RatFunc K)⟯ : IntermediateField K (RatFunc K)) = ⊤ := by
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

private theorem eq_top_of_ratFunc_X_mem {K : Type*} [Field K]
    {Ft : IntermediateField K (RatFunc K)} {E : IntermediateField Ft (RatFunc K)}
    (hX : RatFunc.X ∈ E) : E = ⊤ := by
  have hle : K⟮(RatFunc.X : RatFunc K)⟯ ≤ E.restrictScalars K :=
    IntermediateField.adjoin_simple_le_iff.mpr ((IntermediateField.mem_restrictScalars K).mpr hX)
  rw [adjoin_ratFunc_X_eq_top K] at hle
  have htop : E.restrictScalars K = ⊤ := top_le_iff.mp hle
  rw [eq_top_iff]
  intro r _
  exact (IntermediateField.mem_restrictScalars K).mp
    (by rw [htop]; exact IntermediateField.mem_top)

private theorem one_add_X_ratFunc_ne_zero (p : ℕ) [Fact p.Prime] :
    (1 + RatFunc.X : RatFunc (ZMod p)) ≠ 0 := by
  have hrf : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (aperyDenPoly p) ≠ 0 := by
    simpa [_root_.map_eq_zero] using aperyDenPoly_ne_zero p
  rwa [aperyDenPoly_def, map_add, map_one, RatFunc.algebraMap_X] at hrf

private theorem X_add_one_ratFunc_ne_zero (p : ℕ) [Fact p.Prime] :
    (RatFunc.X + 1 : RatFunc (ZMod p)) ≠ 0 := by
  rw [add_comm]
  exact one_add_X_ratFunc_ne_zero p

/-- At `p = 3`, `aperyT 3 = RatFunc.X` because `1 - 8X = 1 + X` in `(ZMod 3)[X]`. -/
theorem aperyT_three_eq_X :
    (have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; aperyT 3 = RatFunc.X) := by
  dsimp only
  have h8 : (8 : ZMod 3) = -1 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hnum : aperyNumPoly 3 = Polynomial.X * aperyDenPoly 3 := by
    rw [aperyNumPoly_def, aperyDenPoly_def, ← map_ofNat Polynomial.C 8, h8, map_neg, map_one]
    ring
  have hden0 : algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (aperyDenPoly 3) ≠ 0 := by
    simpa [_root_.map_eq_zero] using aperyDenPoly_ne_zero 3
  rw [aperyT_def, hnum, map_mul, mul_div_cancel_right₀ _ hden0, RatFunc.algebraMap_X]

/-- At `p = 3`, `aperyFt 3 = ⊤` inside `RatFunc (ZMod 3)`. -/
theorem aperyFt_three_eq_top :
    (have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; aperyFt 3 = ⊤) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  change (ZMod 3)⟮aperyT 3⟯ = ⊤
  rw [aperyT_three_eq_X]
  exact adjoin_ratFunc_X_eq_top (ZMod 3)

/-- At `p = 3`, `[𝔽_3(x) : 𝔽_3(t)] = 1`. -/
theorem finrank_aperyFt_three_eq_one :
    (have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     Module.finrank (aperyFt 3) (RatFunc (ZMod 3)) = 1) := by
  dsimp only
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have htop : aperyFt 3 = ⊤ := aperyFt_three_eq_top
  let e : aperyFt 3 ≃ₗ[aperyFt 3] RatFunc (ZMod 3) :=
    LinearEquiv.ofBijective (Algebra.linearMap (aperyFt 3) (RatFunc (ZMod 3)))
      ⟨(algebraMap (aperyFt 3) (RatFunc (ZMod 3))).injective,
        fun r ↦ ⟨⟨r, by rw [htop]; exact IntermediateField.mem_top⟩, rfl⟩⟩
  rw [← e.finrank_eq, Module.finrank_self]

/-- Counterexample refuting Lemma 5 at the odd prime `p = 3`:
`𝔽_3(x) / 𝔽_3(t)` is not a quadratic extension. -/
theorem not_isQuadraticExtension_aperyFt_three :
    (have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     3 ≠ 2 ∧ ¬ Algebra.IsQuadraticExtension (aperyFt 3) (RatFunc (ZMod 3))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨by decide, fun hq ↦ ?_⟩
  have h2 := hq.finrank_eq_two
  rw [finrank_aperyFt_three_eq_one] at h2
  omega

/-- Refutation of the unguarded odd-prime quantification of Lemma 5. -/
theorem not_forall_odd_prime_apery_isQuadraticExtension :
    ¬ ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      Algebra.IsQuadraticExtension (aperyFt p) (RatFunc (ZMod p)) := by
  intro hall
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact not_isQuadraticExtension_aperyFt_three.2 (hall 3 (by decide))

/-- For any prime `p ≠ 2, 3`, `aperyDiscPoly p = X^2 - 34X + 1` is squarefree. -/
theorem aperyDiscPoly_squarefree {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    Squarefree (aperyDiscPoly p) := by
  have hquad : aperyDiscPoly p =
      Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-34) * Polynomial.X + Polynomial.C 1 := by
    rw [aperyDiscPoly_def, map_one, map_neg, map_ofNat]; ring
  have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h3 : (3 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_three hp3
  have hdisc_eq : discrim (1 : ZMod p) (-34) 1 = (2 : ZMod p) ^ 7 * (3 : ZMod p) ^ 2 := by
    rw [discrim]; norm_num
  have hdisc_ne : discrim (1 : ZMod p) (-34) 1 ≠ 0 := by
    rw [hdisc_eq]
    exact mul_ne_zero (pow_ne_zero 7 h2) (pow_ne_zero 2 h3)
  rw [hquad]
  exact (Polynomial.separable_quadratic_of_isUnit_discrim hdisc_ne.isUnit).squarefree

/-- `aperyDiscPoly p` has `natDegree = 2` for every prime `p`. -/
theorem aperyDiscPoly_natDegree (p : ℕ) [Fact p.Prime] : (aperyDiscPoly p).natDegree = 2 := by
  have hquad : aperyDiscPoly p =
      Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-34) * Polynomial.X + Polynomial.C 1 := by
    rw [aperyDiscPoly_def, map_one, map_neg, map_ofNat]; ring
  rw [hquad]
  exact Polynomial.natDegree_quadratic one_ne_zero

/-- For `p ≠ 2, 3`, `aperyDiscPoly p` is not a square in `(ZMod p)[X]`. -/
theorem not_isSquare_aperyDiscPoly {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ IsSquare (aperyDiscPoly p) :=
  not_isSquare_of_squarefree_of_natDegree_pos (aperyDiscPoly_squarefree hp2 hp3)
    (by rw [aperyDiscPoly_natDegree]; decide)

/-- For `p ≠ 2, 3`, `aperyDiscFt p` is not a square in `aperyFt p`. -/
theorem not_isSquare_aperyDiscFt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ IsSquare (aperyDiscFt p) := by
  rw [aperyDiscFt_def, isSquare_aperySubstEquiv_poly_iff]
  exact not_isSquare_aperyDiscPoly hp2 hp3

/-- Square identity `(16X + t - 1)^2 = t^2 - 34t + 1` in `RatFunc (ZMod p)`. -/
theorem aperySqrtGen_sq (p : ℕ) [Fact p.Prime] :
    aperySqrtGen p ^ 2 = algebraMap (aperyFt p) (RatFunc (ZMod p)) (aperyDiscFt p) := by
  change aperySqrtGen p ^ 2 = (aperyDiscFt p : RatFunc (ZMod p))
  rw [aperySqrtGen_def, coe_aperyDiscFt, aperyT_eq]
  have h1x := one_add_X_ratFunc_ne_zero p
  field_simp [h1x]
  ring

/-- For `p ≠ 2`, adjoining `aperySqrtGen p` to `aperyFt p` yields all of `RatFunc (ZMod p)`. -/
theorem adjoin_aperySqrtGen_eq_top {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (aperyFt p)⟮aperySqrtGen p⟯ = ⊤ := by
  apply eq_top_of_ratFunc_X_mem
  have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h16_z : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = (2 : ZMod p) ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  have h16_rf : (16 : RatFunc (ZMod p)) ≠ 0 := by
    simpa [map_ofNat] using (algebraMap (ZMod p) (RatFunc (ZMod p))).injective.ne h16_z
  have hX_eq : (RatFunc.X : RatFunc (ZMod p)) =
      (16 : RatFunc (ZMod p))⁻¹ * (aperySqrtGen p - aperyT p + 1) := by
    rw [aperySqrtGen_def]; field_simp [h16_rf]; ring
  rw [hX_eq]
  let E := (aperyFt p)⟮aperySqrtGen p⟯
  have h16_mem : (16 : RatFunc (ZMod p)) ∈ E := by simp
  have ht_mem : aperyT p ∈ E :=
    E.algebraMap_mem ⟨aperyT p, IntermediateField.mem_adjoin_simple_self _ _⟩
  exact E.mul_mem (E.inv_mem h16_mem)
    (E.add_mem (E.sub_mem (IntermediateField.mem_adjoin_simple_self _ _) ht_mem) E.one_mem)

/-- Repaired Lemma 5: for any prime `p ≠ 2, 3`, `RatFunc (ZMod p)` is a quadratic
extension of `aperyFt p`. -/
theorem apery_isQuadraticExtension {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    Algebra.IsQuadraticExtension (aperyFt p) (RatFunc (ZMod p)) :=
  isQuadraticExtension_of_sq_eq_and_adjoin_eq_top (aperySqrtGen_sq p)
    (not_isSquare_aperyDiscFt hp2 hp3) (adjoin_aperySqrtGen_eq_top hp2)

/-- Non-vacuity witness for Lemma 5 at `p = 5`. -/
theorem apery_isQuadraticExtension_five :
    (have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
     Algebra.IsQuadraticExtension (aperyFt 5) (RatFunc (ZMod 5))) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact apery_isQuadraticExtension (by decide) (by decide)

/-- The nontrivial `aperyFt p`-automorphism `σ` of `RatFunc (ZMod p)` for `p ≠ 2, 3`. -/
noncomputable def aperySigma {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    RatFunc (ZMod p) ≃ₐ[aperyFt p] RatFunc (ZMod p) :=
  quadConjEquiv (aperySqrtGen_sq p) (not_isSquare_aperyDiscFt hp2 hp3)
    (adjoin_aperySqrtGen_eq_top hp2)

/-- `aperySigma hp2 hp3` sends `aperySqrtGen p` to `-aperySqrtGen p`. -/
@[simp]
theorem aperySigma_apply_sqrtGen {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    aperySigma hp2 hp3 (aperySqrtGen p) = -aperySqrtGen p :=
  quadConjEquiv_apply_s _ _ _

/-- `aperySigma hp2 hp3` is nontrivial (`≠ 1`). -/
theorem aperySigma_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    aperySigma hp2 hp3 ≠ 1 := by
  have := neZero_two_of_ne_two (F := RatFunc (ZMod p)) hp2
  exact quadConjEquiv_ne_one _ _ _

/-- `aperySigma hp2 hp3` is an involution (`σ * σ = 1`). -/
theorem aperySigma_mul_self {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    aperySigma hp2 hp3 * aperySigma hp2 hp3 = 1 := by
  have hs_int : IsIntegral (aperyFt p) (aperySqrtGen p) :=
    IsIntegral.of_pow (by decide : 0 < 2) (by rw [aperySqrtGen_sq]; exact isIntegral_algebraMap)
  have htop : Algebra.adjoin (aperyFt p) ({aperySqrtGen p} : Set (RatFunc (ZMod p))) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hs_int.isAlgebraic,
      adjoin_aperySqrtGen_eq_top hp2, IntermediateField.top_toSubalgebra]
  refine AlgEquiv.coe_toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top htop
    (Set.eqOn_singleton.mpr ?_))
  change aperySigma hp2 hp3 (aperySigma hp2 hp3 (aperySqrtGen p)) = aperySqrtGen p
  rw [aperySigma_apply_sqrtGen, map_neg, aperySigma_apply_sqrtGen, neg_neg]

/-- Explicit Möbius formula `σ(X) = (1 - 8X) / (8 + 8X)` (Lemma 5). -/
theorem aperySigma_X {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    aperySigma hp2 hp3 RatFunc.X = (1 - 8 * RatFunc.X) / (8 + 8 * RatFunc.X) := by
  have hs := aperySigma_apply_sqrtGen hp2 hp3
  have ht_fix : aperySigma hp2 hp3 (aperyT p) = aperyT p :=
    (aperySigma hp2 hp3).commutes ⟨aperyT p, IntermediateField.mem_adjoin_simple_self _ _⟩
  have h16_fix : aperySigma hp2 hp3 (16 : RatFunc (ZMod p)) = 16 := by
    rw [show (16 : RatFunc (ZMod p)) =
      algebraMap (aperyFt p) (RatFunc (ZMod p)) (algebraMap (ZMod p) (aperyFt p) 16) by
        rw [← IsScalarTower.algebraMap_apply, map_ofNat],
      (aperySigma hp2 hp3).commutes]
  rw [aperySqrtGen_def, map_sub, map_add, map_mul, map_one, h16_fix, ht_fix] at hs
  have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h16_rf : (16 : RatFunc (ZMod p)) ≠ 0 := by
    have h16_z : (16 : ZMod p) ≠ 0 := by
      rw [show (16 : ZMod p) = (2 : ZMod p) ^ 4 by norm_num]; exact pow_ne_zero 4 h2
    simpa [map_ofNat] using (algebraMap (ZMod p) (RatFunc (ZMod p))).injective.ne h16_z
  have h8_rf : (8 : RatFunc (ZMod p)) ≠ 0 := by
    have h8_z : (8 : ZMod p) ≠ 0 := by
      rw [show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]; exact pow_ne_zero 3 h2
    simpa [map_ofNat] using (algebraMap (ZMod p) (RatFunc (ZMod p))).injective.ne h8_z
  have h1x := one_add_X_ratFunc_ne_zero p
  have h88x : (8 + 8 * RatFunc.X : RatFunc (ZMod p)) ≠ 0 := by
    rw [show (8 + 8 * RatFunc.X : RatFunc (ZMod p)) = 8 * (1 + RatFunc.X) by ring]
    exact mul_ne_zero h8_rf h1x
  apply mul_left_cancel₀ h16_rf
  have hlhs : 16 * aperySigma hp2 hp3 RatFunc.X = -16 * RatFunc.X - 2 * aperyT p + 2 := by
    linear_combination hs
  rw [hlhs, aperyT_eq]
  field_simp [h1x, h88x]
  ring

end QuadraticExtensionAndLemmaFive

section SigmaHAndAbelianTower

/-- Sign unit `a₀ = +1` (`p % 6 = 1`) or `-1` (`p % 6 = 5`) in Lemma 7. -/
def aperySign (p : ℕ) : (ZMod p)ˣ :=
  if p % 6 = 1 then 1 else -1

/-- Definitional unfolding of `aperySign`. -/
theorem aperySign_def (p : ℕ) :
    aperySign p = if p % 6 = 1 then 1 else -1 := by rfl

/-- `aperySign p` is always `1` or `-1`. -/
theorem aperySign_eq_one_or_neg_one (p : ℕ) : aperySign p = 1 ∨ aperySign p = -1 := by
  rw [aperySign]
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Any `(ZMod p)`-algebra endomorphism `σ₀` of `RatFunc (ZMod p)` sending
`X ↦ (1 - 8X) / (8 + 8X)` satisfies `H_p = H_p(-1) * σ₀(H_p) * (X + 1)^{p - 1}` for `p ≠ 2, 3`. -/
theorem HPoly_ratFunc_eq_eval_neg_one_mul_aperyHom {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (σ₀ : RatFunc (ZMod p) →ₐ[ZMod p] RatFunc (ZMod p))
    (hσX : σ₀ RatFunc.X = (1 - 8 * RatFunc.X) / (8 + 8 * RatFunc.X)) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) =
      algebraMap (ZMod p) (RatFunc (ZMod p)) ((HPoly p).eval (-1)) *
        σ₀ (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) *
        (RatFunc.X + 1) ^ (p - 1) := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h8_z : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  have h8_rf : (8 : RatFunc (ZMod p)) ≠ 0 := by
    simpa [map_ofNat] using (algebraMap (ZMod p) (RatFunc (ZMod p))).injective.ne h8_z
  have hx1 := X_add_one_ratFunc_ne_zero p
  have h88x : (8 + 8 * RatFunc.X : RatFunc (ZMod p)) ≠ 0 := by
    rw [show (8 + 8 * RatFunc.X : RatFunc (ZMod p)) = 8 * (RatFunc.X + 1) by ring]
    exact mul_ne_zero h8_rf hx1
  have hUV : σ₀ RatFunc.X =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.C (8 : ZMod p)⁻¹ - Polynomial.X) /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (Polynomial.X + 1) := by
    rw [hσX, map_sub, map_add, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_one,
      ← RatFunc.algebraMap_eq_C, map_inv₀, map_ofNat, div_eq_div_iff h88x hx1]
    have h8inv : (8 : RatFunc (ZMod p))⁻¹ * 8 = 1 := inv_mul_cancel₀ h8_rf
    linear_combination -(1 + RatFunc.X) * h8inv
  have hV_ne : (Polynomial.X + 1 : (ZMod p)[X]) ≠ 0 := by
    simpa using Polynomial.X_add_C_ne_zero (1 : ZMod p)
  have hhom := algHom_HPoly_mul_pow_eq_homog σ₀ hV_ne hUV
  rw [← aperyMobiusPoly_def, map_add, RatFunc.algebraMap_X, map_one] at hhom
  conv_lhs => rw [HPoly_eq_eval_neg_one_mul_aperyMobiusPoly hp2 hp3]
  rw [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← hhom]
  ring

/-- Uniform Möbius symmetry of `H_p` under `aperySigma` for `p ≠ 2, 3`:
`H_p = aperySign p * σ(H_p) * (X + 1)^{p - 1}` in `RatFunc (ZMod p)`. -/
theorem HPoly_ratFunc_aperySym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) =
      algebraMap (ZMod p) (RatFunc (ZMod p)) (aperySign p : ZMod p) *
        aperySigma hp2 hp3 (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) *
        (RatFunc.X + 1) ^ (p - 1) := by
  let σ₀ : RatFunc (ZMod p) →ₐ[ZMod p] RatFunc (ZMod p) :=
    (aperySigma hp2 hp3).toAlgHom.restrictScalars (ZMod p)
  have h := HPoly_ratFunc_eq_eval_neg_one_mul_aperyHom hp2 hp3 σ₀ (aperySigma_X hp2 hp3)
  change _ = _ * aperySigma hp2 hp3 _ * _ at h
  conv_lhs => rw [h]
  rw [aperySign]
  rcases prime_mod_6_cases hp2 hp3 with h6 | h6
  · simp only [h6, ↓reduceIte, HPoly_eval_neg_one_of_mod_six_eq_one h6, Units.val_one]
  · have h6' : p % 6 ≠ 1 := by omega
    simp only [h6', ↓reduceIte, HPoly_eval_neg_one_of_mod_six_eq_five h6, Units.val_neg,
      Units.val_one]

/-- First branch of Lemma 7 (`p ≡ 1 (mod 6)`):
`H_p = σ(H_p) * (X + 1)^{p - 1}` in `RatFunc (ZMod p)`. -/
theorem HPoly_ratFunc_eq_aperySigma_of_mod_six_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 6 = 1) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) =
      aperySigma (by omega) (by omega)
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) *
        (RatFunc.X + 1) ^ (p - 1) := by
  have h := HPoly_ratFunc_aperySym (p := p) (by omega) (by omega)
  simp only [aperySign, hp, ↓reduceIte, Units.val_one, map_one, one_mul] at h
  exact h

/-- Second branch of Lemma 7 (`p ≡ 5 (mod 6)`):
`H_p = -σ(H_p) * (X + 1)^{p - 1}` in `RatFunc (ZMod p)`. -/
theorem HPoly_ratFunc_eq_neg_aperySigma_of_mod_six_eq_five {p : ℕ} [Fact p.Prime]
    (hp : p % 6 = 5) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) =
      -aperySigma (by omega) (by omega)
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) *
        (RatFunc.X + 1) ^ (p - 1) := by
  have h := HPoly_ratFunc_aperySym (p := p) (by omega) (by omega)
  have hp' : p % 6 ≠ 1 := by omega
  simp only [aperySign, hp', ↓reduceIte, Units.val_neg, Units.val_one, map_neg, map_one,
    neg_one_mul] at h
  exact h

/-- At `p = 3`, `franelSqField 3 = ⊥` over `RatFunc (ZMod 3)` because `h^2 = H_3(X)⁻¹`. -/
theorem franelSqField_three_eq_bot :
    (have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; franelSqField 3 = ⊥) := by
  dsimp only
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hw := congrArg Subtype.val (franelSqGen_pow_div_two (p := 3) (by decide))
  rw [show (3 - 1) / 2 = 1 by decide, pow_one, franelSqGen_def,
    IntermediateField.AdjoinSimple.coe_gen] at hw
  have hmem : franelLaurent 3 ^ 2 ∈
      (⊥ : IntermediateField (RatFunc (ZMod 3)) ((ZMod 3)⸨X⸩)) :=
    IntermediateField.mem_bot.mpr ⟨_, hw.symm⟩
  exact le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr hmem) bot_le

/-- At `p = 3`, `[franelSqField 3 : aperyFt 3] = 1` and `|Gal(franelSqField 3 / aperyFt 3)| = 1`. -/
theorem finrank_and_card_gal_apery_three :
    (have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     Module.finrank (aperyFt 3) (franelSqField 3) = 1 ∧
       Nat.card (franelSqField 3 ≃ₐ[aperyFt 3] franelSqField 3) = 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have htop : aperyFt 3 = ⊤ := aperyFt_three_eq_top
  have hbot : franelSqField 3 = ⊥ := franelSqField_three_eq_bot
  have hsurj : Function.Surjective (algebraMap (aperyFt 3) (franelSqField 3)) := fun y ↦ by
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp (by rw [← hbot]; exact y.2)
    refine ⟨⟨r, by rw [htop]; exact IntermediateField.mem_top⟩, Subtype.ext ?_⟩
    exact hr
  let e : aperyFt 3 ≃ₗ[aperyFt 3] franelSqField 3 :=
    LinearEquiv.ofBijective (Algebra.linearMap (aperyFt 3) (franelSqField 3))
      ⟨(algebraMap (aperyFt 3) (franelSqField 3)).injective, hsurj⟩
  have hfin : Module.finrank (aperyFt 3) (franelSqField 3) = 1 := by
    rw [← e.finrank_eq, Module.finrank_self]
  have hsub : Subsingleton (franelSqField 3 ≃ₐ[aperyFt 3] franelSqField 3) :=
    ⟨fun σ₁ σ₂ ↦ AlgEquiv.ext fun y ↦ by
      obtain ⟨u, rfl⟩ := hsurj y
      rw [σ₁.commutes, σ₂.commutes]⟩
  exact ⟨hfin, Nat.card_unique⟩

/-- `𝔽_p(x, h^2) / 𝔽_p(t)` is an abelian Galois extension for every odd prime `p`
(`apery.tex:408–410`). -/
theorem apery_franelSqField_isAbelianGalois {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsAbelianGalois (aperyFt p) (franelSqField p) := by
  have : IsScalarTower (aperyFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  by_cases hp3 : p = 3
  · subst hp3
    obtain ⟨hfin, hcard⟩ := finrank_and_card_gal_apery_three
    have : FiniteDimensional (aperyFt 3) (franelSqField 3) :=
      Module.finite_of_finrank_pos (by rw [hfin]; decide)
    have : IsGalois (aperyFt 3) (franelSqField 3) :=
      IsGalois.of_card_aut_eq_finrank (aperyFt 3) (franelSqField 3) (hcard.trans hfin.symm)
    have hsub : Subsingleton (franelSqField 3 ≃ₐ[aperyFt 3] franelSqField 3) :=
      Finite.card_le_one_iff_subsingleton.mp (by rw [hcard])
    have : IsMulCommutative (franelSqField 3 ≃ₐ[aperyFt 3] franelSqField 3) :=
      ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
    exact {}
  · have := apery_isQuadraticExtension hp2 hp3
    let c : (RatFunc (ZMod p))ˣ := Units.mk0 (RatFunc.X + 1) (X_add_one_ratFunc_ne_zero p)
    exact isAbelianGalois_top_bottom (Ft := aperyFt p) (Fx := RatFunc (ZMod p))
      (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p) (franelSqGen_pow_div_two hp2)
      (adjoin_franelSqGen_eq_top p) (HPoly_ratFunc_not_pow_prime hp2 hp3)
      (c := c) (HPoly_ratFunc_aperySym hp2 hp3) (aperySigma_ne_one hp2 hp3)
      (aperySign_eq_one_or_neg_one p)

end SigmaHAndAbelianTower

section InvolutionAndGalClassification

/-- The unit `X + 1` in `(RatFunc (ZMod p))ˣ`. -/
noncomputable def aperyCUnit (p : ℕ) [Fact p.Prime] : (RatFunc (ZMod p))ˣ :=
  Units.mk0 (RatFunc.X + 1) (X_add_one_ratFunc_ne_zero p)

/-- Definitional value of `aperyCUnit p`. -/
@[simp]
theorem val_aperyCUnit (p : ℕ) [Fact p.Prime] :
    (aperyCUnit p : RatFunc (ZMod p)) = RatFunc.X + 1 := by rfl

private theorem HPoly_ratFunc_aperySym_unit {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p) =
      algebraMap (ZMod p) (RatFunc (ZMod p)) (aperySign p : ZMod p) *
        aperySigma hp2 hp3 (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p)) *
        (aperyCUnit p : RatFunc (ZMod p)) ^ (p - 1) :=
  HPoly_ratFunc_aperySym hp2 hp3

/-- The norm unit `k_α = 9 / 8` in `(ZMod p)ˣ` for `p ≠ 2, 3`. -/
noncomputable def aperyNormUnit {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) : (ZMod p)ˣ :=
  have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h3 : (3 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_three hp3
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  have h9 : (9 : ZMod p) ≠ 0 := by
    rw [show (9 : ZMod p) = (3 : ZMod p) ^ 2 by norm_num]; exact pow_ne_zero 2 h3
  Units.mk0 ((9 : ZMod p) / 8) (div_ne_zero h9 h8)

/-- Underlying value of `(aperyNormUnit hp2 hp3)⁻¹` is `8 / 9`. -/
theorem val_inv_aperyNormUnit {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (((aperyNormUnit hp2 hp3)⁻¹ : (ZMod p)ˣ) : ZMod p) = (8 : ZMod p) / 9 := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h3 : (3 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_three hp3
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  have h9 : (9 : ZMod p) ≠ 0 := by
    rw [show (9 : ZMod p) = (3 : ZMod p) ^ 2 by norm_num]; exact pow_ne_zero 2 h3
  change ((9 : ZMod p) / 8)⁻¹ = (8 : ZMod p) / 9
  field_simp [h8, h9]

/-- Norm identity `(X + 1) * σ(X + 1) = 9 / 8` in `RatFunc (ZMod p)`. -/
theorem aperyCUnit_mul_sigma {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (aperyCUnit p : RatFunc (ZMod p)) * aperySigma hp2 hp3 (aperyCUnit p : RatFunc (ZMod p)) =
      algebraMap (ZMod p) (RatFunc (ZMod p)) (aperyNormUnit hp2 hp3 : ZMod p) := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_two hp2
  have h8_z : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  have h8_rf : (8 : RatFunc (ZMod p)) ≠ 0 := by
    simpa [map_ofNat] using (algebraMap (ZMod p) (RatFunc (ZMod p))).injective.ne h8_z
  have hx1 : (RatFunc.X + 1 : RatFunc (ZMod p)) ≠ 0 := (aperyCUnit p).ne_zero
  have h88x : (8 + 8 * RatFunc.X : RatFunc (ZMod p)) ≠ 0 := by
    rw [show (8 + 8 * RatFunc.X : RatFunc (ZMod p)) = 8 * (RatFunc.X + 1) by ring]
    exact mul_ne_zero h8_rf hx1
  rw [val_aperyCUnit, map_add, map_one, aperySigma_X]
  change _ = algebraMap (ZMod p) (RatFunc (ZMod p)) ((9 : ZMod p) / 8)
  have h1 : (1 - 8 * RatFunc.X) / (8 + 8 * RatFunc.X) + 1 =
      (9 : RatFunc (ZMod p)) / (8 + 8 * RatFunc.X) := by
    rw [div_add_one h88x]; ring
  rw [map_div₀, map_ofNat, map_ofNat, h1, ← mul_div_assoc, div_eq_div_iff h88x h8_rf]
  ring

/-- Prolongation of `aperySigma` to `franelSqField p` associated to `u : (ZMod p)ˣ` with
`u ^ ((p - 1) / 2) = aperySign p`. -/
noncomputable def aperyLiftInvolution {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = aperySign p) :
    franelSqField p ≃ₐ[aperyFt p] franelSqField p :=
  have : IsScalarTower (aperyFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := apery_isQuadraticExtension hp2 hp3
  liftInvolution (Ft := aperyFt p) (Fx := RatFunc (ZMod p)) (M := franelSqField p)
    hp2 (HPoly_ratFunc_ne_zero p) (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym_unit hp2 hp3) u hu

/-- Lemma 9 (prolongation form): for `p ≠ 2, 3`, `aperyLiftInvolution hp2 hp3 u hu`
is an involution if and only if `(u : ZMod p) = 8 / 9` or `(u : ZMod p) = -8 / 9`. -/
theorem apery_liftInvolution_sq_eq_one_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = aperySign p) :
    (aperyLiftInvolution hp2 hp3 u hu) ^ 2 = 1 ↔
      (u : ZMod p) = (8 : ZMod p) / 9 ∨ (u : ZMod p) = (-8 : ZMod p) / 9 := by
  have : IsScalarTower (aperyFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := apery_isQuadraticExtension hp2 hp3
  rw [aperyLiftInvolution, liftInvolution_sq_eq_one_iff (Ft := aperyFt p)
    (Fx := RatFunc (ZMod p)) (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym_unit hp2 hp3)
    (aperyCUnit_mul_sigma hp2 hp3) u hu]
  rw [Units.ext_iff, Units.ext_iff, Units.val_neg, val_inv_aperyNormUnit, neg_div]

/-- Lemma 9 (existence form): for `p ≠ 2, 3`, `Gal(franelSqField p / aperyFt p)`
contains an involution outside `Gal(franelSqField p / RatFunc (ZMod p))` if and only if
`(8 / 9 : (ZMod p)ˣ) ^ ((p - 1) / 2) = aperySign p` or
`(-8 / 9 : (ZMod p)ˣ) ^ ((p - 1) / 2) = aperySign p`. -/
theorem apery_exists_involution_notMem_range_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) :
    (∃ τ : franelSqField p ≃ₐ[aperyFt p] franelSqField p, τ * τ = 1 ∧
        τ ∉ (AlgEquiv.restrictScalarsHom (aperyFt p) :
          (franelSqField p ≃ₐ[RatFunc (ZMod p)] franelSqField p) →*
            (franelSqField p ≃ₐ[aperyFt p] franelSqField p)).range) ↔
      (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) = aperySign p ∨
        (-(aperyNormUnit hp2 hp3)⁻¹) ^ ((p - 1) / 2) = aperySign p := by
  have : IsScalarTower (aperyFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := apery_isQuadraticExtension hp2 hp3
  exact exists_involution_notMem_range_restrictScalarsHom_iff hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym hp2 hp3)
    (aperySigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p) (aperyCUnit_mul_sigma hp2 hp3)

/-- Counterexample refuting Proposition 10 at the odd prime `p = 3`:
`3 % 4 = 3`, yet `Gal(franelSqField 3 / aperyFt 3)` has cardinality `1` rather than `3 - 1 = 2`,
so it is not isomorphic to `Multiplicative (ZMod (3 - 1))`. -/
theorem not_apery_gal_card_at_three :
    (have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     3 ≠ 2 ∧ 3 % 4 = 3 ∧
       IsEmpty ((franelSqField 3 ≃ₐ[aperyFt 3] franelSqField 3) ≃*
         Multiplicative (ZMod (3 - 1)))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨by decide, by decide, ⟨fun e ↦ ?_⟩⟩
  have hc := Nat.card_congr e.toEquiv
  rw [finrank_and_card_gal_apery_three.2, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hc
  omega

private theorem aperyNormUnit_inv_pow_eq_aperySign_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) :
    (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) = aperySign p ↔
      p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 := by
  have hmem : (aperyNormUnit hp2 hp3)⁻¹ ∈ squaresSubgroup p ↔ p % 8 = 1 ∨ p % 8 = 7 := by
    rw [mem_squaresSubgroup_iff_isSquare_val, val_inv_aperyNormUnit,
      isSquare_eight_div_nine_iff hp2 hp3]
  rw [mem_squaresSubgroup_iff_pow_div_two_eq_one hp2] at hmem
  have hsq : ((aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2)) ^ 2 = 1 := by
    have hp_odd := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
    have hp_pos := (Fact.out : p.Prime).pos
    rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega, ← ZMod.card_units p, pow_card_eq_one]
  have hpm1 : (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) = 1 ∨
      (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) = -1 := by
    have hv : ((((aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p)) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
    exact (sq_eq_one_iff.mp hv).imp (fun h ↦ Units.ext h) (fun h ↦ Units.ext h)
  have hne1 : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      linear_combination -(by simpa using congrArg Units.val h : (-1 : ZMod p) = 1)
    exact zmod_ne_zero_of_prime_ne Nat.prime_two hp2 h2
  have h6 := mod_six_eq_mod_twentyFour_mod p
  have h8 := mod_eight_eq_mod_twentyFour_mod p
  rcases prime_mod_24_cases hp2 hp3 with h24 | h24 | h24 | h24 | h24 | h24 | h24 | h24
  · simp [aperySign, h24, h6, hmem.mpr (by omega)]
  · have hnot : (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) ≠ 1 := fun h1 ↦ by
      have := hmem.mp h1; omega
    simp [aperySign, h24, h6, hpm1.resolve_left hnot]
  · simp [aperySign, h24, h6, hmem.mpr (by omega)]
  · have hnot : (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) ≠ 1 := fun h1 ↦ by
      have := hmem.mp h1; omega
    simp [aperySign, h24, h6, hpm1.resolve_left hnot]
  · have hnot : (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) ≠ 1 := fun h1 ↦ by
      have := hmem.mp h1; omega
    simp [aperySign, h24, h6, hpm1.resolve_left hnot, hne1]
  · simp [aperySign, h24, h6, hmem.mpr (by omega), hne1.symm]
  · have hnot : (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) ≠ 1 := fun h1 ↦ by
      have := hmem.mp h1; omega
    simp [aperySign, h24, h6, hpm1.resolve_left hnot, hne1]
  · simp [aperySign, h24, h6, hmem.mpr (by omega), hne1.symm]

/-- First branch of repaired Proposition 10 (`p ≠ 2, 3` and `p ≡ 3 (mod 4)`):
`Gal(𝔽_p(x, h^2) / 𝔽_p(t))` is isomorphic both to `Multiplicative (ZMod (p - 1))` and to
`Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)`, with a unique involution outside
`Gal(𝔽_p(x, h^2) / 𝔽_p(x))`. -/
theorem apery_gal_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hp4 : p % 4 = 3) :
    Nonempty ((franelSqField p ≃ₐ[aperyFt p] franelSqField p) ≃*
        Multiplicative (ZMod (p - 1))) ∧
      Nonempty ((franelSqField p ≃ₐ[aperyFt p] franelSqField p) ≃*
        Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)) ∧
      ∃! ι : franelSqField p ≃ₐ[aperyFt p] franelSqField p, ι * ι = 1 ∧
        ι ∉ (AlgEquiv.restrictScalarsHom (aperyFt p) :
          (franelSqField p ≃ₐ[RatFunc (ZMod p)] franelSqField p) →*
            (franelSqField p ≃ₐ[aperyFt p] franelSqField p)).range := by
  have : IsScalarTower (aperyFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := apery_isQuadraticExtension hp2 hp3
  refine ⟨mulEquiv_gal_top_bottom_zmod_of_mod_four_eq_three hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym hp2 hp3)
      (aperySigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
      (aperyCUnit_mul_sigma hp2 hp3) hp4,
    mulEquiv_gal_top_bottom_prod_of_mod_four_eq_three hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym hp2 hp3)
      (aperySigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
      (aperyCUnit_mul_sigma hp2 hp3) hp4,
    existsUnique_involution_notMem_range_of_mod_four_eq_three hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym hp2 hp3)
      (aperySigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
      (aperyCUnit_mul_sigma hp2 hp3) hp4⟩

/-- Non-vacuity witness for Proposition 10 at `p = 7` (`7 ≡ 3 (mod 4)`). -/
theorem apery_gal_seven_nonvacuous :
    (have : Fact (Nat.Prime 7) := ⟨by decide⟩
     Nonempty ((franelSqField 7 ≃ₐ[aperyFt 7] franelSqField 7) ≃*
       Multiplicative (ZMod (7 - 1)))) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (apery_gal_of_mod_four_eq_three (by decide) (by decide) (by decide)).1

/-- Second branch of Proposition 10 (`p ≡ 13, 17 (mod 24)`):
`Gal(𝔽_p(x, h^2) / 𝔽_p(t))` is cyclic and isomorphic to `Multiplicative (ZMod (p - 1))`. -/
theorem apery_gal_of_mod_twentyFour_eq_thirteen_or_seventeen {p : ℕ} [Fact p.Prime]
    (hp : p % 24 = 13 ∨ p % 24 = 17) :
    IsCyclic (franelSqField p ≃ₐ[aperyFt p] franelSqField p) ∧
      Nonempty ((franelSqField p ≃ₐ[aperyFt p] franelSqField p) ≃*
        Multiplicative (ZMod (p - 1))) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp4 : p % 4 = 1 := by omega
  have hne : (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) ≠ aperySign p := by
    rw [Ne, aperyNormUnit_inv_pow_eq_aperySign_iff hp2 hp3]; omega
  have : IsScalarTower (aperyFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := apery_isQuadraticExtension hp2 hp3
  exact ⟨isCyclic_gal_top_bottom_of_mod_four_eq_one_of_ne hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym hp2 hp3)
      (aperySigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
      (aperyCUnit_mul_sigma hp2 hp3) hp4 hne,
    mulEquiv_gal_top_bottom_zmod_of_mod_four_eq_one_of_ne hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym hp2 hp3)
      (aperySigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
      (aperyCUnit_mul_sigma hp2 hp3) hp4 hne⟩

/-- Third branch of Proposition 10 (`p ≡ 1, 5 (mod 24)`):
`Gal(𝔽_p(x, h^2) / 𝔽_p(t))` is not cyclic and is isomorphic to
`Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)`. -/
theorem apery_gal_of_mod_twentyFour_eq_one_or_five {p : ℕ} [Fact p.Prime]
    (hp : p % 24 = 1 ∨ p % 24 = 5) :
    ¬ IsCyclic (franelSqField p ≃ₐ[aperyFt p] franelSqField p) ∧
      Nonempty ((franelSqField p ≃ₐ[aperyFt p] franelSqField p) ≃*
        Multiplicative (ZMod ((p - 1) / 2) × ZMod 2)) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp4 : p % 4 = 1 := by omega
  have heq : (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) = aperySign p := by
    rw [aperyNormUnit_inv_pow_eq_aperySign_iff hp2 hp3]; omega
  have : IsScalarTower (aperyFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := apery_isQuadraticExtension hp2 hp3
  exact ⟨not_isCyclic_gal_top_bottom_of_mod_four_eq_one_of_eq hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym hp2 hp3)
      (aperySigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
      (aperyCUnit_mul_sigma hp2 hp3) hp4 heq,
    mulEquiv_gal_top_bottom_prod_of_pow_eq hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym hp2 hp3)
      (aperySigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
      (aperyCUnit_mul_sigma hp2 hp3) heq⟩

end InvolutionAndGalClassification

section MainAperyTheorems

private theorem aperyParamElem_eq_unit_mul_gen (p : ℕ) [Fact p.Prime] :
    aperyParamElem p =
      algebraMap (RatFunc (ZMod p)) (franelSqField p) (aperyCUnit p : RatFunc (ZMod p)) *
        franelSqGen p := by
  rw [aperyParamElem_def, aperyDenPoly_def, map_add, map_one, RatFunc.algebraMap_X, add_comm,
    val_aperyCUnit]

private theorem aperyLiftInvolution_apply_paramElem {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = aperySign p) :
    aperyLiftInvolution hp2 hp3 u hu (aperyParamElem p) =
      algebraMap (ZMod p) (franelSqField p)
        ((u * aperyNormUnit hp2 hp3 : (ZMod p)ˣ) : ZMod p) * aperyParamElem p := by
  have : IsScalarTower (aperyFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := apery_isQuadraticExtension hp2 hp3
  rw [aperyLiftInvolution, liftInvolution_apply_f (Ft := aperyFt p) (Fx := RatFunc (ZMod p))
    (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym_unit hp2 hp3) u hu
    (aperyCUnit p) (aperyParamElem_eq_unit_mul_gen p)]
  have hnorm : (aperyCUnit p : RatFunc (ZMod p))⁻¹ *
      aperySigma hp2 hp3 (aperyCUnit p : RatFunc (ZMod p)) *
      (aperyCUnit p : RatFunc (ZMod p)) ^ 2 =
      algebraMap (ZMod p) (RatFunc (ZMod p)) (aperyNormUnit hp2 hp3 : ZMod p) := by
    have hc0 : (aperyCUnit p : RatFunc (ZMod p)) ≠ 0 := (aperyCUnit p).ne_zero
    calc (aperyCUnit p : RatFunc (ZMod p))⁻¹ *
          aperySigma hp2 hp3 (aperyCUnit p : RatFunc (ZMod p)) *
          (aperyCUnit p : RatFunc (ZMod p)) ^ 2
        = ((aperyCUnit p : RatFunc (ZMod p))⁻¹ * (aperyCUnit p : RatFunc (ZMod p))) *
            ((aperyCUnit p : RatFunc (ZMod p)) *
              aperySigma hp2 hp3 (aperyCUnit p : RatFunc (ZMod p))) := by ring
      _ = algebraMap (ZMod p) (RatFunc (ZMod p)) (aperyNormUnit hp2 hp3 : ZMod p) := by
          rw [inv_mul_cancel₀ hc0, one_mul, aperyCUnit_mul_sigma hp2 hp3]
  rw [hnorm, ← IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) (franelSqField p),
    ← map_mul, ← Units.val_mul]

/-- Degree of `aperyLaurentField p` over `RatFunc (ZMod p)` in the half-degree case
`p ≡ 1, 5, 7, 11 (mod 24)`. -/
theorem finrank_aperyLaurentField_of_first_set {p : ℕ} [Fact p.Prime]
    (hp : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11) :
    Module.finrank (RatFunc (ZMod p)) (aperyLaurentField p) = (p - 1) / 2 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have : IsScalarTower (aperyFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := apery_isQuadraticExtension hp2 hp3
  have heq : (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) = aperySign p :=
    (aperyNormUnit_inv_pow_eq_aperySign_iff hp2 hp3).mpr hp
  have htr := finrank_adjoin_laurent_eq_param (F_ps := aperySeries p) (aperyDenPoly_ne_zero p)
    (aperySubst_spec p).1 (by rw [(aperySubst_spec p).2.1]; exact one_ne_zero)
    (aperySubst_clear p) (aperySeries_subst_den p)
  change Module.finrank (RatFunc (ZMod p)) (aperyLaurentField p) =
    Module.finrank (aperyFt p) ((aperyFt p)⟮aperyParamElem p⟯) at htr
  rw [htr, (finrank_adjoin_f_eq_div_two_iff_exists_liftInvolution_fix (Ft := aperyFt p)
    (Fx := RatFunc (ZMod p)) (M := franelSqField p) hp2
    (HPoly_ratFunc_ne_zero p) (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym_unit hp2 hp3)
    (aperySigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p) (aperyCUnit p)
    (aperyParamElem_eq_unit_mul_gen p)).mpr ⟨(aperyNormUnit hp2 hp3)⁻¹, heq, ?_⟩]
  have hap := aperyLiftInvolution_apply_paramElem hp2 hp3 (aperyNormUnit hp2 hp3)⁻¹ heq
  have hmul : ((aperyNormUnit hp2 hp3)⁻¹ * aperyNormUnit hp2 hp3 : (ZMod p)ˣ) = 1 :=
    inv_mul_cancel _
  rw [hmul, Units.val_one, RingHom.map_one, one_mul] at hap
  exact hap

private theorem aperyLiftInvolution_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (u : (ZMod p)ˣ) (hu : u ^ ((p - 1) / 2) = aperySign p) :
    aperyLiftInvolution hp2 hp3 u hu ≠ 1 := fun h1 ↦ by
  have : IsScalarTower (aperyFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := apery_isQuadraticExtension hp2 hp3
  have hmem : aperyLiftInvolution hp2 hp3 u hu ∈
      (AlgEquiv.restrictScalarsHom (aperyFt p) :
        (franelSqField p ≃ₐ[RatFunc (ZMod p)] franelSqField p) →*
          (franelSqField p ≃ₐ[aperyFt p] franelSqField p)).range :=
    h1.symm ▸ Subgroup.one_mem _
  exact liftInvolution_notMem_range_restrictScalarsHom (Ft := aperyFt p) (Fx := RatFunc (ZMod p))
    (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p) (franelSqGen_pow_div_two hp2)
    (adjoin_franelSqGen_eq_top p) (HPoly_ratFunc_not_pow_prime hp2 hp3)
    (HPoly_ratFunc_aperySym_unit hp2 hp3) (aperySigma_ne_one hp2 hp3) u hu hmem

private theorem aperyLiftInvolution_mul_self_neg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (hu : (-(aperyNormUnit hp2 hp3)⁻¹) ^ ((p - 1) / 2) = aperySign p) :
    aperyLiftInvolution hp2 hp3 (-(aperyNormUnit hp2 hp3)⁻¹) hu *
      aperyLiftInvolution hp2 hp3 (-(aperyNormUnit hp2 hp3)⁻¹) hu = 1 := by
  rw [← sq, apery_liftInvolution_sq_eq_one_iff, Units.val_neg, val_inv_aperyNormUnit, neg_div]
  exact Or.inr rfl

private theorem aperyLiftInvolution_apply_paramElem_neg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (hu : (-(aperyNormUnit hp2 hp3)⁻¹) ^ ((p - 1) / 2) = aperySign p) :
    aperyLiftInvolution hp2 hp3 (-(aperyNormUnit hp2 hp3)⁻¹) hu (aperyParamElem p) =
      -aperyParamElem p := by
  have hap := aperyLiftInvolution_apply_paramElem hp2 hp3 (-(aperyNormUnit hp2 hp3)⁻¹) hu
  have hmul : (-(aperyNormUnit hp2 hp3)⁻¹ * aperyNormUnit hp2 hp3 : (ZMod p)ˣ) = -1 := by
    rw [neg_mul, inv_mul_cancel]
  rw [hmul, Units.val_neg, Units.val_one, RingHom.map_neg, RingHom.map_one, neg_one_mul] at hap
  exact hap

private theorem finrank_aperyParam_of_thirteen_or_seventeen {p : ℕ} [Fact p.Prime]
    (h13 : p % 24 = 13 ∨ p % 24 = 17) :
    Module.finrank (aperyFt p) ((aperyFt p)⟮aperyParamElem p⟯) = p - 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp4 : p % 4 = 1 := by omega
  have : IsScalarTower (aperyFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := apery_isQuadraticExtension hp2 hp3
  have hne : (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) ≠ aperySign p := by
    rw [Ne, aperyNormUnit_inv_pow_eq_aperySign_iff hp2 hp3]; omega
  have hcyc := (apery_gal_of_mod_twentyFour_eq_thirteen_or_seventeen h13).1
  obtain ⟨ι, ⟨hι1, hι2, ⟨σ₂, rfl⟩, hιw⟩, _⟩ :=
    existsUnique_involution_mem_range_neg_w_of_mod_four_eq_one_of_ne (Ft := aperyFt p)
      (Fx := RatFunc (ZMod p)) (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
      (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
      (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym_unit hp2 hp3)
      (aperySigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
      (aperyCUnit_mul_sigma hp2 hp3) hp4 hne
  refine finrank_adjoin_f_eq_sub_one_of_cyclic_neg (Ft := aperyFt p) (Fx := RatFunc (ZMod p))
    (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym_unit hp2 hp3)
    (aperySigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
    (aperyParamElem_eq_unit_mul_gen p) hcyc hι1 hι2 ?_
  change σ₂ (aperyParamElem p) = -aperyParamElem p
  change σ₂ (franelSqGen p) = -franelSqGen p at hιw
  rw [aperyParamElem_eq_unit_mul_gen, map_mul, σ₂.commutes, hιw, mul_neg]

private theorem neg_inv_aperyNormUnit_pow_of_nineteen_or_twentyThree {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (h19 : p % 24 = 19 ∨ p % 24 = 23) :
    (-(aperyNormUnit hp2 hp3)⁻¹) ^ ((p - 1) / 2) = aperySign p := by
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
  have hnot : (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) ≠ aperySign p := by
    rw [Ne, aperyNormUnit_inv_pow_eq_aperySign_iff hp2 hp3]; omega
  rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow, neg_one_mul]
  have hsq : ((aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega, ← ZMod.card_units p, pow_card_eq_one]
  have hv : ((((aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p)) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
  rcases sq_eq_one_iff.mp hv with h1 | h1 <;>
    rcases aperySign_eq_one_or_neg_one p with hs | hs
  · exact absurd ((Units.ext h1 : (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) = 1).trans hs.symm)
      hnot
  · rw [(Units.ext h1 : (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) = 1), hs]
  · rw [(Units.ext h1 : (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) = -1), hs, neg_neg]
  · exact absurd ((Units.ext h1 : (aperyNormUnit hp2 hp3)⁻¹ ^ ((p - 1) / 2) = -1).trans hs.symm)
      hnot

private theorem finrank_aperyParam_of_nineteen_or_twentyThree {p : ℕ} [Fact p.Prime]
    (h19 : p % 24 = 19 ∨ p % 24 = 23) :
    Module.finrank (aperyFt p) ((aperyFt p)⟮aperyParamElem p⟯) = p - 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp4 : p % 4 = 3 := by omega
  have : IsScalarTower (aperyFt p) (RatFunc (ZMod p)) (franelSqField p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := apery_isQuadraticExtension hp2 hp3
  have hcyc := isCyclic_gal_top_bottom_of_mod_four_eq_three (Ft := aperyFt p)
    (Fx := RatFunc (ZMod p)) (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym_unit hp2 hp3)
    (aperySigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
    (aperyCUnit_mul_sigma hp2 hp3) hp4
  have hu_neg := neg_inv_aperyNormUnit_pow_of_nineteen_or_twentyThree hp2 hp3 h19
  exact finrank_adjoin_f_eq_sub_one_of_cyclic_neg (Ft := aperyFt p) (Fx := RatFunc (ZMod p))
    (M := franelSqField p) hp2 (HPoly_ratFunc_ne_zero p)
    (franelSqGen_pow_div_two hp2) (adjoin_franelSqGen_eq_top p)
    (HPoly_ratFunc_not_pow_prime hp2 hp3) (HPoly_ratFunc_aperySym_unit hp2 hp3)
    (aperySigma_ne_one hp2 hp3) (aperySign_eq_one_or_neg_one p)
    (aperyParamElem_eq_unit_mul_gen p) hcyc
    (aperyLiftInvolution_ne_one hp2 hp3 _ hu_neg)
    (aperyLiftInvolution_mul_self_neg hp2 hp3 hu_neg)
    (aperyLiftInvolution_apply_paramElem_neg hp2 hp3 hu_neg)

/-- Degree of `aperyLaurentField p` over `RatFunc (ZMod p)` in the full-degree case
`p ≡ 13, 17, 19, 23 (mod 24)`. -/
theorem finrank_aperyLaurentField_of_second_set {p : ℕ} [Fact p.Prime]
    (hp : p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23) :
    Module.finrank (RatFunc (ZMod p)) (aperyLaurentField p) = p - 1 := by
  have htr := finrank_adjoin_laurent_eq_param (F_ps := aperySeries p) (aperyDenPoly_ne_zero p)
    (aperySubst_spec p).1 (by rw [(aperySubst_spec p).2.1]; exact one_ne_zero)
    (aperySubst_clear p) (aperySeries_subst_den p)
  change Module.finrank (RatFunc (ZMod p)) (aperyLaurentField p) =
    Module.finrank (aperyFt p) ((aperyFt p)⟮aperyParamElem p⟯) at htr
  rw [htr]
  rcases (show (p % 24 = 13 ∨ p % 24 = 17) ∨ (p % 24 = 19 ∨ p % 24 = 23) by omega) with h13 | h19
  · exact finrank_aperyParam_of_thirteen_or_seventeen h13
  · exact finrank_aperyParam_of_nineteen_or_twentyThree h19

/-- Canonical Kummer ratio embedding `Gal(aperyLaurentField p / RatFunc (ZMod p)) →* (ZMod p)ˣ`. -/
noncomputable def aperyKummerHom (p : ℕ) [Fact p.Prime] :
    (aperyLaurentField p ≃ₐ[RatFunc (ZMod p)] aperyLaurentField p) →* (ZMod p)ˣ :=
  kummerRatioHom (RatFunc (ZMod p)) (aperyLaurentField p) p (aperyLaurentGen p)
    (seriesLaurentGen_pow_sub_one (constantCoeff_aperySeries p)
      (aperySeries_eq_aperyPoly_mul_pow p)).1
    ⟨(algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (aperyPoly p))⁻¹,
      (seriesLaurentGen_pow_sub_one (constantCoeff_aperySeries p)
        (aperySeries_eq_aperyPoly_mul_pow p)).2.symm⟩

private theorem adjoin_aperyLaurentGen_eq_top (p : ℕ) [Fact p.Prime] :
    (RatFunc (ZMod p))⟮aperyLaurentGen p⟯ = ⊤ := by
  rw [aperyLaurentGen_def]
  exact IntermediateField.adjoin_adjoinSimple_gen_eq_top _

/-- `aperyKummerHom p` is injective (`apery.tex:209–214`). -/
theorem aperyKummerHom_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (aperyKummerHom p) :=
  kummerRatioHom_injective (RatFunc (ZMod p)) (aperyLaurentField p) p (aperyLaurentGen p) _ _
    (adjoin_aperyLaurentGen_eq_top p)

/-- First branch of Theorem 1: for `p ≡ 1, 5, 7, 11 (mod 24)`, the image of
`Gal(𝔽_p(t, f_α) / 𝔽_p(t))` in `(ZMod p)ˣ` is `squaresSubgroup p`. -/
theorem apery_kummerRange_eq_squaresSubgroup {p : ℕ} [Fact p.Prime]
    (hp : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11) :
    (aperyKummerHom p).range = squaresSubgroup p := by
  have hp2 : p ≠ 2 := by omega
  have : FiniteDimensional (RatFunc (ZMod p)) (aperyLaurentField p) :=
    seriesLaurentAdjoin_finiteDimensional (constantCoeff_aperySeries p)
      (aperySeries_eq_aperyPoly_mul_pow p)
  have : IsGalois (RatFunc (ZMod p)) (aperyLaurentField p) :=
    seriesLaurentAdjoin_isGalois (constantCoeff_aperySeries p)
      (aperySeries_eq_aperyPoly_mul_pow p)
  exact kummerRatioHom_range_eq_squaresSubgroup (RatFunc (ZMod p)) (aperyLaurentField p) p
    (aperyLaurentGen p) _ _ hp2 (adjoin_aperyLaurentGen_eq_top p)
    (finrank_aperyLaurentField_of_first_set hp)

/-- Second branch of Theorem 1: for `p ≡ 13, 17, 19, 23 (mod 24)`, the image of
`Gal(𝔽_p(t, f_α) / 𝔽_p(t))` in `(ZMod p)ˣ` is the full group `⊤`. -/
theorem apery_kummerRange_eq_top {p : ℕ} [Fact p.Prime]
    (hp : p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23) :
    (aperyKummerHom p).range = ⊤ := by
  have : FiniteDimensional (RatFunc (ZMod p)) (aperyLaurentField p) :=
    seriesLaurentAdjoin_finiteDimensional (constantCoeff_aperySeries p)
      (aperySeries_eq_aperyPoly_mul_pow p)
  have : IsGalois (RatFunc (ZMod p)) (aperyLaurentField p) :=
    seriesLaurentAdjoin_isGalois (constantCoeff_aperySeries p)
      (aperySeries_eq_aperyPoly_mul_pow p)
  exact kummerRatioHom_range_eq_top (RatFunc (ZMod p)) (aperyLaurentField p) p
    (aperyLaurentGen p) _ _ (adjoin_aperyLaurentGen_eq_top p)
    (finrank_aperyLaurentField_of_second_set hp)

/-- Complete statement of Theorem 1 (`apery.tex:217–226`). -/
theorem thm_apery (p : ℕ) [Fact p.Prime] :
    ((p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11) →
        (aperyKummerHom p).range = squaresSubgroup p) ∧
      ((p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23) →
        (aperyKummerHom p).range = ⊤) :=
  ⟨apery_kummerRange_eq_squaresSubgroup, apery_kummerRange_eq_top⟩

/-- First branch of Theorem 2: for `p ≡ 1, 5, 7, 11 (mod 24)`, `aperyPoly p = B ^ 2` for
some `B ∈ (ZMod p)[X]`. -/
theorem aperyPoly_eq_sq {p : ℕ} [Fact p.Prime]
    (hp : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11) :
    ∃ B : (ZMod p)[X], aperyPoly p = B ^ 2 := by
  have hp2 : p ≠ 2 := by omega
  have hdeg : Module.finrank (RatFunc (ZMod p)) (aperyLaurentField p) = (p - 1) / 2 ∨
      Module.finrank (RatFunc (ZMod p)) (aperyLaurentField p) = p - 1 :=
    Or.inl (finrank_aperyLaurentField_of_first_set hp)
  have hsq : IsSquare (aperyPoly p) :=
    (seriesLaurentKummer_range_eq_squaresSubgroup_iff hp2 (constantCoeff_aperySeries p)
      (aperySeries_eq_aperyPoly_mul_pow p) hdeg).mp (apery_kummerRange_eq_squaresSubgroup hp)
  obtain ⟨B, hB⟩ := hsq
  exact ⟨B, by rw [hB, sq]⟩

/-- Second branch of Theorem 2: for `p ≡ 13, 17, 19, 23 (mod 24)`,
`aperyPoly p = (X^2 - 34X + 1) * B ^ 2` for some `B ∈ (ZMod p)[X]`. -/
theorem aperyPoly_eq_disc_mul_sq {p : ℕ} [Fact p.Prime]
    (hp : p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23) :
    ∃ B : (ZMod p)[X], aperyPoly p = (Polynomial.X ^ 2 - 34 * Polynomial.X + 1) * B ^ 2 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have := neZero_two_of_ne_two (F := aperyFt p) hp2
  have := apery_isQuadraticExtension hp2 hp3
  have hdeg : Module.finrank (RatFunc (ZMod p)) (aperyLaurentField p) = (p - 1) / 2 ∨
      Module.finrank (RatFunc (ZMod p)) (aperyLaurentField p) = p - 1 :=
    Or.inr (finrank_aperyLaurentField_of_second_set hp)
  have hnot_sq : ¬ IsSquare (aperyPoly p) :=
    (seriesLaurentKummer_range_eq_top_iff hp2 (constantCoeff_aperySeries p)
      (aperySeries_eq_aperyPoly_mul_pow p) hdeg).mp (apery_kummerRange_eq_top hp)
  let A_Ft : aperyFt p :=
    aperySubstEquiv p (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (aperyPoly p))
  have hnot_Ft : ¬ IsSquare A_Ft := by
    dsimp [A_Ft]
    rw [isSquare_aperySubstEquiv_poly_iff]
    exact hnot_sq
  have haev := aeval_trunc_eq_inv_pow_mul_HPoly_sq (aperySeries_eq_aperyPoly_mul_pow p)
    (aperyDenPoly_ne_zero p) (aperyDenPoly_ne_zero p) (aperySubst_spec p).1
    (by rw [(aperySubst_spec p).2.1]; exact one_ne_zero)
    (aperySubst_clear p) (aperySeries_subst_den p)
  have hsq_Fx : IsSquare (algebraMap (aperyFt p) (RatFunc (ZMod p)) A_Ft) := by
    change IsSquare (A_Ft : RatFunc (ZMod p))
    dsimp [A_Ft]
    rw [coe_aperySubstEquiv, ratFuncSubstHom_algebraMap, haev]
    have hp_odd := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
    have hp_pos := (Fact.out : p.Prime).pos
    refine ⟨(algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (aperyDenPoly p))⁻¹ ^ ((p - 1) / 2) *
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (HPoly p), ?_⟩
    rw [← pow_two, mul_pow, ← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
  have hs_not : aperySqrtGen p ∉ Set.range (algebraMap (aperyFt p) (RatFunc (ZMod p))) := by
    rintro ⟨u, hu⟩
    exact not_isSquare_aperyDiscFt hp2 hp3 ⟨u, (algebraMap (aperyFt p) (RatFunc (ZMod p))).injective
      (by rw [← aperySqrtGen_sq, ← hu, sq, map_mul])⟩
  obtain ⟨_, v, hv⟩ := isSquare_mul_disc_of_not_isSquare (aperySqrtGen_sq p) hs_not hsq_Fx hnot_Ft
  rw [← aperyDiscPoly_def]
  exact exists_eq_mul_sq_of_ratFuncSubstEquiv_eq_mul_sq (aperyDenPoly_ne_zero p)
    (aperyDiscPoly_squarefree hp2 hp3) (aperySubst_spec p).1
    (by rw [(aperySubst_spec p).2.1]; exact one_ne_zero) (aperySubst_clear p) hv

/-- Complete statement of Theorem 2 (`apery.tex:232–239`). -/
theorem thm_Ap (p : ℕ) [Fact p.Prime] :
    ((p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11) →
        ∃ B : (ZMod p)[X], aperyPoly p = B ^ 2) ∧
      ((p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23) →
        ∃ B : (ZMod p)[X], aperyPoly p = (Polynomial.X ^ 2 - 34 * Polynomial.X + 1) * B ^ 2) :=
  ⟨aperyPoly_eq_sq, aperyPoly_eq_disc_mul_sq⟩

end MainAperyTheorems

end Papers.arxiv_2510_23298
