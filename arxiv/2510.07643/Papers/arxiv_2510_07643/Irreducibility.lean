module

public import Papers.arxiv_2510_07643.Defs
public import Papers.arxiv_2510_07643.EllipticCurveE0
public import Papers.arxiv_2510_07643.LowDegreeDivisors
public import Papers.arxiv_2510_07643.QuadraticAndConjugate
public import Papers.arxiv_2510_07643.StarEquation

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery Asiryan, "On the Irreducibility of
   the Cuboid Polynomial $P_{a,u}(t)$", arXiv:2510.07643 (v2), https://arxiv.org/abs/2510.07643.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Exclusion of All Factorization Patterns and Full Irreducibility of $P_{a,u}(t)$

This module completes the formalization of Valery Asiryan,
*On the Irreducibility of the Cuboid Polynomial $P_{a,u}(t)$* (`arXiv:2510.07643v2`), building
on the low-degree divisor exclusions in `LowDegreeDivisors` to cover Sections 1–2 and 5–8:

* General normal form for an even monic octic with an irreducible monic quartic factor
  (`even_monic_octic_normal_form_of_irreducible`) together with positive Eisenstein witnesses
  for both disjuncts (`even_monic_octic_normal_form_even_witness`,
  `even_monic_octic_normal_form_conjugate_witness`).
* Normal form of a $4+4$ factorization of $P_{a,u}(t)$ (`monic_quartic_factorization_normal_form`,
  `lem:types`), necessary condition $(\star)$ (`monic_quartic_factorization_implies_starEquation`,
  `thm:equiv`), and exclusion of all $4+4$ factorizations (`no_monic_quartic_factorization`,
  Section 1 Goal and Section 5 Main Result).
* Regrouping and impossibility of $2+2+4$, $2+2+2+2$, and $3+3+2$ factorizations
  (`others_to_two_plus_six`, `prop:others-to-26`, and `others_impossible`, `cor:others-impossible`).
* Full irreducibility `Irreducible (cuboidPoly a u)` in $\mathbb{Z}[t]$
  (`cuboidPoly_irreducible`, `thm:irreducible`) and concrete parameter witnesses.
* Explicit counterexamples documenting two minor edge-case slips in `cuboid_conjecture_1.tex`
  (`prop_torsion_E0_doubling_counterexample` for line 518, and
  `even_octic_reducible_involution_counterexample` for lines 96–98).
-/

public section

namespace Papers.arxiv_2510_07643

open Polynomial

/-! ### General Normal Form for Even Monic Octics (`lem:types`) -/

/-- If $P \in \mathbb{Z}[t]$ is an even monic octic factoring as $P = F G$ with monic quartics
$F, G \in \mathbb{Z}[t]$ and $F$ irreducible in $\mathbb{Z}[t]$, then either both $F$ and $G$
are even or $G(t) = F(-t)$ (a conjugate pair). -/
theorem even_monic_octic_normal_form_of_irreducible {P F G : Polynomial ℤ}
    (hP_even : P.comp (-X) = P) (hP_monic : P.Monic) (hP_deg : P.natDegree = 8)
    (hmF : F.Monic) (hmG : G.Monic) (hdF : F.natDegree = 4) (hdG : G.natDegree = 4)
    (hF_irr : Irreducible F) (hfac : P = F * G) :
    (∃ p q r s : ℤ, F = X ^ 4 + C p * X ^ 2 + C q ∧ G = X ^ 4 + C r * X ^ 2 + C s) ∨
      G = F.comp (-X) := by
  have hFeq := monic_natDegree_four_eq hmF hdF
  set c₃ : ℤ := F.coeff 3
  set c₂ : ℤ := F.coeff 2
  set c₁ : ℤ := F.coeff 1
  set c₀ : ℤ := F.coeff 0
  have hF_neg_eq : F.comp (-X) = X ^ 4 - C c₃ * X ^ 3 + C c₂ * X ^ 2 - C c₁ * X + C c₀ := by
    rw [hFeq]
    simp only [add_comp, X_pow_comp, mul_comp, C_comp, X_comp]
    ring
  by_cases hFeq_neg : F.comp (-X) = F
  · left
    have hc3 : c₃ = 0 := by
      have h3 := congr_arg (fun f : Polynomial ℤ ↦ f.coeff 3) hFeq_neg
      rw [hF_neg_eq, hFeq] at h3
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h3
      norm_num at h3
      linarith only [h3]
    have hc1 : c₁ = 0 := by
      have h1 := congr_arg (fun f : Polynomial ℤ ↦ f.coeff 1) hFeq_neg
      rw [hF_neg_eq, hFeq] at h1
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h1
      norm_num at h1
      linarith only [h1]
    have hF_even_eq : F = X ^ 4 + C c₂ * X ^ 2 + C c₀ := by
      rw [hFeq, hc3, hc1]
      simp
    have hGeq_neg : G.comp (-X) = G := by
      have hFG : F * G.comp (-X) = F * G := by
        calc F * G.comp (-X) = F.comp (-X) * G.comp (-X) := by rw [hFeq_neg]
          _ = (F * G).comp (-X) := (mul_comp F G (-X)).symm
          _ = P.comp (-X) := by rw [hfac]
          _ = P := hP_even
          _ = F * G := hfac
      exact mul_left_cancel₀ hmF.ne_zero hFG
    have hGeq := monic_natDegree_four_eq hmG hdG
    set d₃ : ℤ := G.coeff 3
    set d₂ : ℤ := G.coeff 2
    set d₁ : ℤ := G.coeff 1
    set d₀ : ℤ := G.coeff 0
    have hG_neg_eq : G.comp (-X) = X ^ 4 - C d₃ * X ^ 3 + C d₂ * X ^ 2 - C d₁ * X + C d₀ := by
      rw [hGeq]
      simp only [add_comp, X_pow_comp, mul_comp, C_comp, X_comp]
      ring
    have hd3 : d₃ = 0 := by
      have h3 := congr_arg (fun f : Polynomial ℤ ↦ f.coeff 3) hGeq_neg
      rw [hG_neg_eq, hGeq] at h3
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h3
      norm_num at h3
      linarith only [h3]
    have hd1 : d₁ = 0 := by
      have h1 := congr_arg (fun f : Polynomial ℤ ↦ f.coeff 1) hGeq_neg
      rw [hG_neg_eq, hGeq] at h1
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h1
      norm_num at h1
      linarith only [h1]
    have hG_even_eq : G = X ^ 4 + C d₂ * X ^ 2 + C d₀ := by
      rw [hGeq, hd3, hd1]
      simp
    exact ⟨c₂, c₀, d₂, d₀, hF_even_eq, hG_even_eq⟩
  · right
    have hF_rat_irr : Irreducible (F.map (Int.castRingHom ℚ)) :=
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmF.isPrimitive).mp hF_irr
    have hF_neg_monic : (F.comp (-X)).Monic := by
      rw [hF_neg_eq]
      have hrew : X ^ 4 - C c₃ * X ^ 3 + C c₂ * X ^ 2 - C c₁ * X + C c₀ =
          X ^ 4 + C (-c₃) * X ^ 3 + C c₂ * X ^ 2 + C (-c₁) * X + C c₀ := by
        simp only [map_neg]
        ring
      rw [hrew]
      monicity!
    have hdneg : (F.comp (-X)).natDegree = 4 := by
      rw [hF_neg_eq]
      compute_degree!
    have hF_neg_ne_F : F.map (Int.castRingHom ℚ) ≠ (F.comp (-X)).map (Int.castRingHom ℚ) :=
      fun heq => hFeq_neg (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective heq.symm)
    have hcop_FFneg : IsCoprime (F.map (Int.castRingHom ℚ))
        ((F.comp (-X)).map (Int.castRingHom ℚ)) := by
      refine hF_rat_irr.prime.coprime_iff_not_dvd.mpr ?_
      intro hdvd_self
      have hdeg_eq : (F.map (Int.castRingHom ℚ)).natDegree =
          ((F.comp (-X)).map (Int.castRingHom ℚ)).natDegree := by
        rw [hmF.natDegree_map, hF_neg_monic.natDegree_map, hdF, hdneg]
      have hassoc := Polynomial.associated_of_dvd_of_natDegree_le hdvd_self
        (hF_neg_monic.map (Int.castRingHom ℚ)).ne_zero (le_of_eq hdeg_eq.symm)
      exact hF_neg_ne_F (Polynomial.eq_of_monic_of_associated
        (hmF.map (Int.castRingHom ℚ)) (hF_neg_monic.map (Int.castRingHom ℚ)) hassoc)
    have hdvd_neg : F.comp (-X) ∣ P := by
      refine ⟨G.comp (-X), ?_⟩
      calc P = P.comp (-X) := hP_even.symm
        _ = (F * G).comp (-X) := by rw [hfac]
        _ = (F.comp (-X)) * (G.comp (-X)) := mul_comp F G (-X)
    have hdvd_prod_rat : (F * F.comp (-X)).map (Int.castRingHom ℚ) ∣
        P.map (Int.castRingHom ℚ) := by
      rw [Polynomial.map_mul]
      exact hcop_FFneg.mul_dvd (Polynomial.map_dvd _ ⟨G, hfac⟩) (Polynomial.map_dvd _ hdvd_neg)
    obtain ⟨U, hU⟩ := monic_dvd_of_map_rat_dvd (hmF.mul hF_neg_monic) hdvd_prod_rat
    have hU0 : U ≠ 0 := fun h => by
      rw [h] at hU
      simp only [mul_zero] at hU
      exact hP_monic.ne_zero hU
    have hdU : U.natDegree = 0 := by
      have hdeg := congr_arg Polynomial.natDegree hU
      rw [hP_deg, natDegree_mul (hmF.mul hF_neg_monic).ne_zero hU0,
        natDegree_mul hmF.ne_zero hF_neg_monic.ne_zero, hdF, hdneg] at hdeg
      omega
    have hlcU : U.leadingCoeff = 1 := by
      have hlc := congr_arg Polynomial.leadingCoeff hU
      rw [hP_monic.leadingCoeff, leadingCoeff_mul, (hmF.mul hF_neg_monic).leadingCoeff,
        one_mul] at hlc
      exact hlc.symm
    have hU1 : U = 1 := eq_one_of_monic_natDegree_zero hlcU hdU
    rw [hU1, mul_one] at hU
    exact mul_left_cancel₀ hmF.ne_zero (hfac.symm.trans hU)

private lemma irreducible_monic_quartic_of_eisenstein {f : Polynomial ℤ} {p : ℤ}
    (hp : Prime p) (hm : f.Monic) (hd : f.natDegree = 4)
    (hcoeff : ∀ n < 4, p ∣ f.coeff n) (h0 : ¬ (p ^ 2 ∣ f.coeff 0)) : Irreducible f := by
  have hdeg : f.degree = 4 := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
    rfl
  refine irreducible_of_eisenstein_criterion (P := Ideal.span {p})
    (Ideal.isPrime_span_singleton_of_prime hp) ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => hp.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    rw [hdeg] at hn
    have hn4 : n < 4 := WithBot.coe_lt_coe.mp hn
    exact Ideal.mem_span_singleton.mpr (hcoeff n hn4)
  · rw [hdeg]
    decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact h0

/-- Positive witness for the even-even branch of `even_monic_octic_normal_form_of_irreducible`:
$F = t^4 + 2$ and $G = t^4 + 3$ are irreducible in $\mathbb{Z}[t]$ by Eisenstein's criterion at
$p = 2$ and $p = 3$, and $P = FG$ is an even monic octic satisfying the even-even disjunct. -/
theorem even_monic_octic_normal_form_even_witness :
    let F : Polynomial ℤ := X ^ 4 + 2
    let G : Polynomial ℤ := X ^ 4 + 3
    let P : Polynomial ℤ := F * G
    P.comp (-X) = P ∧ P.Monic ∧ P.natDegree = 8 ∧
      F.Monic ∧ G.Monic ∧ F.natDegree = 4 ∧ G.natDegree = 4 ∧
      Irreducible F ∧ Irreducible G ∧ P = F * G ∧
      (∃ p q r s : ℤ, F = X ^ 4 + C p * X ^ 2 + C q ∧ G = X ^ 4 + C r * X ^ 2 + C s) := by
  dsimp only
  have hmF : ((X : Polynomial ℤ) ^ 4 + 2).Monic := by monicity!
  have hmG : ((X : Polynomial ℤ) ^ 4 + 3).Monic := by monicity!
  have hdF : ((X : Polynomial ℤ) ^ 4 + 2).natDegree = 4 := by compute_degree!
  have hdG : ((X : Polynomial ℤ) ^ 4 + 3).natDegree = 4 := by compute_degree!
  have hF_irr : Irreducible ((X : Polynomial ℤ) ^ 4 + 2) := by
    refine irreducible_monic_quartic_of_eisenstein
      (p := 2) (Int.prime_iff_natAbs_prime.mpr (by decide)) hmF hdF ?_ ?_
    · intro n hn
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
        · simp only [coeff_add, coeff_X_pow, ← map_ofNat C, coeff_C]
          decide
    · simp only [coeff_add, coeff_X_pow, ← map_ofNat C, coeff_C]
      decide
  have hG_irr : Irreducible ((X : Polynomial ℤ) ^ 4 + 3) := by
    refine irreducible_monic_quartic_of_eisenstein
      (p := 3) (Int.prime_iff_natAbs_prime.mpr (by decide)) hmG hdG ?_ ?_
    · intro n hn
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
        · simp only [coeff_add, coeff_X_pow, ← map_ofNat C, coeff_C]
          decide
    · simp only [coeff_add, coeff_X_pow, ← map_ofNat C, coeff_C]
      decide
  refine ⟨?_, hmF.mul hmG, ?_, hmF, hmG, hdF, hdG, hF_irr, hG_irr, rfl,
    ⟨0, 2, 0, 3, by simp, by simp⟩⟩
  · simp only [mul_comp, add_comp, X_pow_comp, ofNat_comp]
    ring
  · rw [natDegree_mul hmF.ne_zero hmG.ne_zero, hdF, hdG]

/-- Positive witness for the conjugate branch of `even_monic_octic_normal_form_of_irreducible`:
$F = t^4 + 2t + 2$ is irreducible in $\mathbb{Z}[t]$ by Eisenstein's criterion at $p = 2$,
$G = t^4 - 2t + 2 = F(-t)$, and $P = FG$ is an even monic octic satisfying the conjugate
disjunct. -/
theorem even_monic_octic_normal_form_conjugate_witness :
    let F : Polynomial ℤ := X ^ 4 + 2 * X + 2
    let G : Polynomial ℤ := X ^ 4 - 2 * X + 2
    let P : Polynomial ℤ := F * G
    P.comp (-X) = P ∧ P.Monic ∧ P.natDegree = 8 ∧
      F.Monic ∧ G.Monic ∧ F.natDegree = 4 ∧ G.natDegree = 4 ∧
      Irreducible F ∧ P = F * G ∧ G = F.comp (-X) := by
  dsimp only
  have hmF : ((X : Polynomial ℤ) ^ 4 + 2 * X + 2).Monic := by monicity!
  have hmG : ((X : Polynomial ℤ) ^ 4 - 2 * X + 2).Monic := by monicity!
  have hdF : ((X : Polynomial ℤ) ^ 4 + 2 * X + 2).natDegree = 4 := by compute_degree!
  have hdG : ((X : Polynomial ℤ) ^ 4 - 2 * X + 2).natDegree = 4 := by compute_degree!
  have hF_irr : Irreducible ((X : Polynomial ℤ) ^ 4 + 2 * X + 2) := by
    refine irreducible_monic_quartic_of_eisenstein
      (p := 2) (Int.prime_iff_natAbs_prime.mpr (by decide)) hmF hdF ?_ ?_
    · intro n hn
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
        · simp only [coeff_add, coeff_X_pow, ← map_ofNat C, coeff_C_mul, coeff_X, coeff_C]
          decide
    · simp only [coeff_add, coeff_X_pow, ← map_ofNat C, coeff_C_mul, coeff_X, coeff_C]
      decide
  have hG_eq : (X : Polynomial ℤ) ^ 4 - 2 * X + 2 =
      ((X : Polynomial ℤ) ^ 4 + 2 * X + 2).comp (-X) := by
    simp only [add_comp, X_pow_comp, mul_comp, ofNat_comp, X_comp]
    ring
  refine ⟨?_, hmF.mul hmG, ?_, hmF, hmG, hdF, hdG, hF_irr, rfl, hG_eq⟩
  · simp only [mul_comp, add_comp, sub_comp, X_pow_comp, ofNat_comp, X_comp]
    ring
  · rw [natDegree_mul hmF.ne_zero hmG.ne_zero, hdF, hdG]

/-! ### Normal Form (`lem:types`), Necessary Condition (`thm:equiv`), and $4+4$ (`thm:main`) -/

private lemma irreducible_quartic_factor_of_cuboidPoly {a u : ℤ} (ha : 0 < a) (hu : 0 < u)
    (hne : a ≠ u) (hcop : Int.gcd a u = 1) {F : Polynomial ℤ}
    (hmF : F.Monic) (hdF : F.natDegree = 4) (hdvd : F ∣ cuboidPoly a u) :
    Irreducible F := by
  refine ⟨fun huF => by have := natDegree_eq_zero_of_isUnit huF; omega, ?_⟩
  intro A B hAB
  have hA0 : A ≠ 0 := fun h => by
    rw [h] at hAB
    simp only [zero_mul] at hAB
    exact hmF.ne_zero hAB
  have hB0 : B ≠ 0 := fun h => by
    rw [h] at hAB
    simp only [mul_zero] at hAB
    exact hmF.ne_zero hAB
  have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
    have h := congr_arg Polynomial.leadingCoeff hAB
    rw [hmF.leadingCoeff, leadingCoeff_mul] at h
    exact h.symm
  have hdeg := congr_arg Polynomial.natDegree hAB
  rw [hdF, natDegree_mul hA0 hB0] at hdeg
  rcases (by omega : A.natDegree = 0 ∨ A.natDegree = 1 ∨ A.natDegree = 2 ∨
    A.natDegree = 3 ∨ A.natDegree = 4) with hdA0 | hdA1 | hdA2 | hdA3 | hdA4
  · left
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hlc with ha1 | ha1
    · rw [eq_one_of_monic_natDegree_zero ha1 hdA0]
      exact isUnit_one
    · have hAm1 : -A = 1 := by
        refine eq_one_of_monic_natDegree_zero ?_ (by rw [natDegree_neg]; exact hdA0)
        rw [Monic.def, leadingCoeff_neg, ha1, neg_neg]
      have hAeq : A = -1 := by linear_combination -hAm1
      rw [hAeq]
      exact isUnit_neg_one
  · exfalso
    obtain ⟨A₀, hmA₀, hdA₀, hdvdA⟩ := exists_monic_dvd_of_dvd hmF ⟨B, hAB⟩
    rw [hdA1] at hdA₀
    rw [monic_natDegree_one_eq hmA₀ hdA₀] at hdvdA
    exact no_linear_dvd_cuboidPoly ha hu hne (-A₀.coeff 0) (dvd_trans hdvdA hdvd)
  · exfalso
    exact no_quadratic_dvd_cuboidPoly ha hu hne hcop hdA2 (dvd_trans ⟨B, hAB⟩ hdvd)
  · exfalso
    exact no_cubic_dvd_cuboidPoly ha hu hne hcop hdA3 (dvd_trans ⟨B, hAB⟩ hdvd)
  · right
    have hdB0 : B.natDegree = 0 := by omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact hlc) with hb1 | hb1
    · rw [eq_one_of_monic_natDegree_zero hb1 hdB0]
      exact isUnit_one
    · have hBm1 : -B = 1 := by
        refine eq_one_of_monic_natDegree_zero ?_ (by rw [natDegree_neg]; exact hdB0)
        rw [Monic.def, leadingCoeff_neg, hb1, neg_neg]
      have hBeq : B = -1 := by linear_combination -hBm1
      rw [hBeq]
      exact isUnit_neg_one

/-- **Lemma (`lem:types`)**: For distinct coprime positive integers $a, u$, if $P_{a,u} = FG$
with monic $F, G \in \mathbb{Z}[t]$ and $\deg F = \deg G = 4$, then either both factors are even
or $G(t) = F(-t)$ (a conjugate pair). -/
theorem monic_quartic_factorization_normal_form {a u : ℤ} (ha : 0 < a) (hu : 0 < u)
    (hne : a ≠ u) (hcop : Int.gcd a u = 1) {F G : Polynomial ℤ}
    (hmF : F.Monic) (hmG : G.Monic) (hdF : F.natDegree = 4) (hdG : G.natDegree = 4)
    (hfac : cuboidPoly a u = F * G) :
    (∃ p q r s : ℤ, F = X ^ 4 + C p * X ^ 2 + C q ∧ G = X ^ 4 + C r * X ^ 2 + C s) ∨
      G = F.comp (-X) :=
  even_monic_octic_normal_form_of_irreducible (cuboidPoly_comp_neg_X a u) (cuboidPoly_monic a u)
    (cuboidPoly_natDegree a u) hmF hmG hdF hdG
    (irreducible_quartic_factor_of_cuboidPoly ha hu hne hcop hmF hdF ⟨G, hfac⟩) hfac

/-- **Theorem (`thm:equiv`)**: For distinct coprime positive integers $a, u$, if $P_{a,u}(t)$
factors in $\mathbb{Z}[t]$ as a product of two monic quartics, then there exists $X \in \mathbb{Z}$
satisfying $(\star)$. -/
theorem monic_quartic_factorization_implies_starEquation {a u : ℤ} (ha : 0 < a) (hu : 0 < u)
    (hne : a ≠ u) (hcop : Int.gcd a u = 1) {F G : Polynomial ℤ}
    (hmF : F.Monic) (hmG : G.Monic) (hdF : F.natDegree = 4) (hdG : G.natDegree = 4)
    (hfac : cuboidPoly a u = F * G) :
    ∃ X : ℤ, starEquation a u X := by
  rcases monic_quartic_factorization_normal_form ha hu hne hcop hmF hmG hdF hdG hfac with
    ⟨p, q, r, s, hF, hG⟩ | hG
  · rw [hF, hG] at hfac
    exact ⟨p - 3 * cuboidDelta a u, even_quartic_factorization_starEquation ha hu hne hfac⟩
  · exfalso
    set c₃ : ℤ := F.coeff 3
    set c₂ : ℤ := F.coeff 2
    set c₁ : ℤ := F.coeff 1
    set c₀ : ℤ := F.coeff 0
    have hFeq : F = X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ :=
      monic_natDegree_four_eq hmF hdF
    have hGeq : G = X ^ 4 - C c₃ * X ^ 3 + C c₂ * X ^ 2 - C c₁ * X + C c₀ := by
      rw [hG, hFeq]
      simp only [add_comp, X_pow_comp, mul_comp, C_comp, X_comp]
      ring
    rw [hFeq, hGeq] at hfac
    exact no_conjugate_quartic_factorization_of_pos ha hu hne c₃ c₂ c₁ c₀ hfac

/-- **Section 1 Goal & Section 5 Main Result**: For any coprime integers $a \neq u > 0$,
$P_{a,u}(t)$ does not factor in $\mathbb{Z}[t]$ as a product of two monic polynomials of degree
$4$. -/
theorem no_monic_quartic_factorization {a u : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (hcop : Int.gcd a u = 1) (F G : Polynomial ℤ)
    (hmF : F.Monic) (hmG : G.Monic) (hdF : F.natDegree = 4) (hdG : G.natDegree = 4) :
    cuboidPoly a u ≠ F * G := by
  intro hfac
  obtain ⟨X, hX⟩ :=
    monic_quartic_factorization_implies_starEquation ha hu hne hcop hmF hmG hdF hdG hfac
  exact not_starEquation ha hu hne hcop X hX

/-! ### Regrouping of Other Factorizations (`prop:others-to-26`, `cor:others-impossible`) -/

/-- **Proposition (`prop:others-to-26`)**: Any factorization of $P_{a,u}(t)$ of type
(a) $2+2+4$, (b) $2+2+2+2$, or (c) $3+3+2$ regroups to a factorization of type $2+6$. -/
theorem others_to_two_plus_six (a u : ℤ) :
    ((∀ Q₁ Q₂ H₄ : Polynomial ℤ, Q₁.natDegree = 2 → Q₂.natDegree = 2 → H₄.natDegree = 4 →
      cuboidPoly a u = Q₁ * Q₂ * H₄ →
      ∃ Q H : Polynomial ℤ, Q.natDegree = 2 ∧ H.natDegree = 6 ∧ cuboidPoly a u = Q * H) ∧
    (∀ Q₁ Q₂ Q₃ Q₄ : Polynomial ℤ, Q₁.natDegree = 2 → Q₂.natDegree = 2 →
      Q₃.natDegree = 2 → Q₄.natDegree = 2 →
      cuboidPoly a u = Q₁ * Q₂ * Q₃ * Q₄ →
      ∃ Q H : Polynomial ℤ, Q.natDegree = 2 ∧ H.natDegree = 6 ∧ cuboidPoly a u = Q * H) ∧
    (∀ F₃ G₃ Q₂ : Polynomial ℤ, F₃.natDegree = 3 → G₃.natDegree = 3 → Q₂.natDegree = 2 →
      cuboidPoly a u = F₃ * G₃ * Q₂ →
      ∃ Q H : Polynomial ℤ, Q.natDegree = 2 ∧ H.natDegree = 6 ∧ cuboidPoly a u = Q * H)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q₁ Q₂ H₄ hd1 hd2 hd4 hfac
    have hQ₂0 : Q₂ ≠ 0 := fun h => by
      rw [h] at hfac
      simp only [mul_zero, zero_mul] at hfac
      exact (cuboidPoly_monic a u).ne_zero hfac
    have hH₄0 : H₄ ≠ 0 := fun h => by
      rw [h] at hfac
      simp only [mul_zero] at hfac
      exact (cuboidPoly_monic a u).ne_zero hfac
    refine ⟨Q₁, Q₂ * H₄, hd1, ?_, by rw [hfac, mul_assoc]⟩
    rw [natDegree_mul hQ₂0 hH₄0, hd2, hd4]
  · intro Q₁ Q₂ Q₃ Q₄ hd1 hd2 hd3 hd4 hfac
    have hQ₂0 : Q₂ ≠ 0 := fun h => by
      rw [h] at hfac
      simp only [mul_zero, zero_mul] at hfac
      exact (cuboidPoly_monic a u).ne_zero hfac
    have hQ₃0 : Q₃ ≠ 0 := fun h => by
      rw [h] at hfac
      simp only [mul_zero, zero_mul] at hfac
      exact (cuboidPoly_monic a u).ne_zero hfac
    have hQ₄0 : Q₄ ≠ 0 := fun h => by
      rw [h] at hfac
      simp only [mul_zero] at hfac
      exact (cuboidPoly_monic a u).ne_zero hfac
    refine ⟨Q₁, Q₂ * Q₃ * Q₄, hd1, ?_, by rw [hfac]; ring⟩
    rw [natDegree_mul (mul_ne_zero hQ₂0 hQ₃0) hQ₄0, natDegree_mul hQ₂0 hQ₃0, hd2, hd3, hd4]
  · intro F₃ G₃ Q₂ hdF hdG hdQ hfac
    have hF0 : F₃ ≠ 0 := fun h => by
      rw [h] at hfac
      simp only [zero_mul] at hfac
      exact (cuboidPoly_monic a u).ne_zero hfac
    have hG0 : G₃ ≠ 0 := fun h => by
      rw [h] at hfac
      simp only [mul_zero, zero_mul] at hfac
      exact (cuboidPoly_monic a u).ne_zero hfac
    refine ⟨Q₂, F₃ * G₃, hdQ, ?_, by rw [hfac]; ring⟩
    rw [natDegree_mul hF0 hG0, hdF, hdG]

/-- **Corollary (`cor:others-impossible`)**: None of the patterns $2+2+4$, $2+2+2+2$, or $3+3+2$
can occur for $P_{a,u}(t)$ when $a, u > 0$ are distinct coprime integers. -/
theorem others_impossible {a u : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (hcop : Int.gcd a u = 1) :
    (∀ Q₁ Q₂ H₄ : Polynomial ℤ, Q₁.natDegree = 2 → Q₂.natDegree = 2 → H₄.natDegree = 4 →
      cuboidPoly a u ≠ Q₁ * Q₂ * H₄) ∧
    (∀ Q₁ Q₂ Q₃ Q₄ : Polynomial ℤ, Q₁.natDegree = 2 → Q₂.natDegree = 2 →
      Q₃.natDegree = 2 → Q₄.natDegree = 2 →
      cuboidPoly a u ≠ Q₁ * Q₂ * Q₃ * Q₄) ∧
    (∀ F₃ G₃ Q₂ : Polynomial ℤ, F₃.natDegree = 3 → G₃.natDegree = 3 → Q₂.natDegree = 2 →
      cuboidPoly a u ≠ F₃ * G₃ * Q₂) := by
  obtain ⟨h224, h2222, h332⟩ := others_to_two_plus_six a u
  refine ⟨?_, ?_, ?_⟩
  · intro Q₁ Q₂ H₄ hd1 hd2 hd4 hfac
    obtain ⟨Q, H, hdQ, hdH, h26⟩ := h224 Q₁ Q₂ H₄ hd1 hd2 hd4 hfac
    exact no_two_plus_six_factorization ha hu hne hcop ⟨Q, H, hdQ, hdH, h26⟩
  · intro Q₁ Q₂ Q₃ Q₄ hd1 hd2 hd3 hd4 hfac
    obtain ⟨Q, H, hdQ, hdH, h26⟩ := h2222 Q₁ Q₂ Q₃ Q₄ hd1 hd2 hd3 hd4 hfac
    exact no_two_plus_six_factorization ha hu hne hcop ⟨Q, H, hdQ, hdH, h26⟩
  · intro F₃ G₃ Q₂ hdF hdG hdQ hfac
    obtain ⟨Q, H, hdQ, hdH, h26⟩ := h332 F₃ G₃ Q₂ hdF hdG hdQ hfac
    exact no_two_plus_six_factorization ha hu hne hcop ⟨Q, H, hdQ, hdH, h26⟩

/-! ### Full Irreducibility in $\mathbb{Z}[t]$ (`thm:irreducible`) -/

/-- **Main Theorem (`thm:irreducible`)**: For any coprime integers $a \neq u > 0$, the cuboid
polynomial $P_{a,u}(t)$ is irreducible in $\mathbb{Z}[t]$. -/
theorem cuboidPoly_irreducible {a u : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (hcop : Int.gcd a u = 1) : Irreducible (cuboidPoly a u) := by
  refine ⟨fun huP => by
    have hdeg0 := natDegree_eq_zero_of_isUnit huP
    rw [cuboidPoly_natDegree] at hdeg0
    exact absurd hdeg0 (by decide), ?_⟩
  intro F G hFG
  have hmP := cuboidPoly_monic a u
  have hF0 : F ≠ 0 := fun h => by
    rw [h] at hFG
    simp only [zero_mul] at hFG
    exact hmP.ne_zero hFG
  have hG0 : G ≠ 0 := fun h => by
    rw [h] at hFG
    simp only [mul_zero] at hFG
    exact hmP.ne_zero hFG
  have hlc : F.leadingCoeff * G.leadingCoeff = 1 := by
    have h := congr_arg Polynomial.leadingCoeff hFG
    rw [hmP.leadingCoeff, leadingCoeff_mul] at h
    exact h.symm
  have hdeg := congr_arg Polynomial.natDegree hFG
  rw [cuboidPoly_natDegree, natDegree_mul hF0 hG0] at hdeg
  rcases (by omega : F.natDegree = 0 ∨ F.natDegree = 1 ∨ F.natDegree = 2 ∨ F.natDegree = 3 ∨
    F.natDegree = 4 ∨ F.natDegree = 5 ∨ F.natDegree = 6 ∨ F.natDegree = 7 ∨ F.natDegree = 8) with
    hd0 | hd1 | hd2 | hd3 | hd4 | hd5 | hd6 | hd7 | hd8
  · left
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hlc with hf1 | hf1
    · rw [eq_one_of_monic_natDegree_zero hf1 hd0]
      exact isUnit_one
    · have hFm1 : -F = 1 := by
        refine eq_one_of_monic_natDegree_zero ?_ (by rw [natDegree_neg]; exact hd0)
        rw [Monic.def, leadingCoeff_neg, hf1, neg_neg]
      have hFeq : F = -1 := by linear_combination -hFm1
      rw [hFeq]
      exact isUnit_neg_one
  · exfalso
    obtain ⟨F₀, hmF₀, hdF₀, hdvdF⟩ := exists_monic_dvd_of_dvd hmP ⟨G, hFG⟩
    rw [hd1] at hdF₀
    rw [monic_natDegree_one_eq hmF₀ hdF₀] at hdvdF
    exact no_linear_dvd_cuboidPoly ha hu hne (-F₀.coeff 0) hdvdF
  · exfalso
    exact no_quadratic_dvd_cuboidPoly ha hu hne hcop hd2 ⟨G, hFG⟩
  · exfalso
    exact no_cubic_dvd_cuboidPoly ha hu hne hcop hd3 ⟨G, hFG⟩
  · exfalso
    obtain ⟨F₀, hmF₀, hdF₀, hdvdF⟩ := exists_monic_dvd_of_dvd hmP ⟨G, hFG⟩
    rw [hd4] at hdF₀
    obtain ⟨G₀, hFG₀⟩ := hdvdF
    have hG₀_ne : G₀ ≠ 0 := fun h => by
      rw [h] at hFG₀
      simp only [mul_zero] at hFG₀
      exact hmP.ne_zero hFG₀
    have hmG₀ : G₀.Monic := by
      have := congr_arg Polynomial.leadingCoeff hFG₀
      rw [hmP.leadingCoeff, leadingCoeff_mul, hmF₀.leadingCoeff, one_mul] at this
      exact this.symm
    have hdG₀ : G₀.natDegree = 4 := by
      have := congr_arg Polynomial.natDegree hFG₀
      rw [cuboidPoly_natDegree, natDegree_mul hmF₀.ne_zero hG₀_ne, hdF₀] at this
      omega
    exact no_monic_quartic_factorization ha hu hne hcop F₀ G₀ hmF₀ hmG₀ hdF₀ hdG₀ hFG₀
  · exfalso
    have hdG3 : G.natDegree = 3 := by omega
    exact no_cubic_dvd_cuboidPoly ha hu hne hcop hdG3 ⟨F, by rw [mul_comm]; exact hFG⟩
  · exfalso
    have hdG2 : G.natDegree = 2 := by omega
    exact no_quadratic_dvd_cuboidPoly ha hu hne hcop hdG2 ⟨F, by rw [mul_comm]; exact hFG⟩
  · exfalso
    have hdG1 : G.natDegree = 1 := by omega
    obtain ⟨G₀, hmG₀, hdG₀, hdvdG⟩ := exists_monic_dvd_of_dvd hmP ⟨F, by rw [mul_comm]; exact hFG⟩
    rw [hdG1] at hdG₀
    rw [monic_natDegree_one_eq hmG₀ hdG₀] at hdvdG
    exact no_linear_dvd_cuboidPoly ha hu hne (-G₀.coeff 0) hdvdG
  · right
    have hdG0 : G.natDegree = 0 := by omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact hlc) with hg1 | hg1
    · rw [eq_one_of_monic_natDegree_zero hg1 hdG0]
      exact isUnit_one
    · have hGm1 : -G = 1 := by
        refine eq_one_of_monic_natDegree_zero ?_ (by rw [natDegree_neg]; exact hdG0)
        rw [Monic.def, leadingCoeff_neg, hg1, neg_neg]
      have hGeq : G = -1 := by linear_combination -hGm1
      rw [hGeq]
      exact isUnit_neg_one

/-- Concrete irreducibility witness for $(a, u) = (1, 2)$. -/
theorem cuboidPoly_irreducible_one_two : Irreducible (cuboidPoly 1 2) :=
  cuboidPoly_irreducible (by decide) (by decide) (by decide) (by decide)

/-- Concrete irreducibility witness for $(a, u) = (2, 3)$. -/
theorem cuboidPoly_irreducible_two_three : Irreducible (cuboidPoly 2 3) :=
  cuboidPoly_irreducible (by decide) (by decide) (by decide) (by decide)

/-- Concrete irreducibility witness for $(a, u) = (1, 3)$. -/
theorem cuboidPoly_irreducible_one_three : Irreducible (cuboidPoly 1 3) :=
  cuboidPoly_irreducible (by decide) (by decide) (by decide) (by decide)

/-- Concrete irreducibility witness for $(a, u) = (1, 5)$. -/
theorem cuboidPoly_irreducible_one_five : Irreducible (cuboidPoly 1 5) :=
  cuboidPoly_irreducible (by decide) (by decide) (by decide) (by decide)

/-! ### Explicit Counterexamples for Source Notes (`cuboid_conjecture_1.tex`) -/

/-- Counterexample for `cuboid_conjecture_1.tex:518` (`prop:torsion-E0`): on
$E_0 : y^2 = x(x+1)(x+9)$, $2 \cdot (-3, 6) = (0, 0) \neq (-1, 0)$ (whereas
$(3, 12) - (-3, 6) = (-1, 0)$). -/
theorem prop_torsion_E0_doubling_counterexample :
    2 • pointPm3 = pointT0 ∧ 2 • pointPm3 ≠ pointT1 := by
  refine ⟨two_nsmul_pointPm3, ?_⟩
  rw [two_nsmul_pointPm3]
  exact pointT0_ne_pointT1

/-- Counterexample for `cuboid_conjecture_1.tex:96–98` (`lem:types`): for a general even monic
octic $P = FG$ with reducible monic quartic factors $F, G \in \mathbb{Z}[t]$ (before excluding
quadratic factors), the involution $\tau : t \mapsto -t$ need neither fix $F, G$ individually
nor swap them: e.g., $F = (t^2 + 1)(t^2 + t + 1)$ and $G = (t^2 + 2)(t^2 - t + 1)$ satisfy
$(FG)(-t) = (FG)(t)$, yet $F(-t) \neq F(t)$ and $G \neq F(-t)$. -/
theorem even_octic_reducible_involution_counterexample :
    let F : Polynomial ℤ := (X ^ 2 + 1) * (X ^ 2 + X + 1)
    let G : Polynomial ℤ := (X ^ 2 + 2) * (X ^ 2 - X + 1)
    F.Monic ∧ G.Monic ∧ F.natDegree = 4 ∧ G.natDegree = 4 ∧
      (F * G).comp (-X) = F * G ∧ F.comp (-X) ≠ F ∧ G ≠ F.comp (-X) := by
  dsimp only
  refine ⟨by monicity!, by monicity!, by compute_degree!, by compute_degree!, ?_, ?_, ?_⟩
  · simp only [mul_comp, add_comp, sub_comp, X_pow_comp, one_comp, X_comp, ofNat_comp]
    ring
  · intro h
    have h1 : (((X : Polynomial ℤ) ^ 2 + 1) * (X ^ 2 + X + 1)).comp (-X) =
        X ^ 4 - X ^ 3 + 2 * X ^ 2 - X + 1 := by
      simp only [mul_comp, add_comp, X_pow_comp, one_comp, X_comp]
      ring
    have h2 : ((X : Polynomial ℤ) ^ 2 + 1) * (X ^ 2 + X + 1) =
        X ^ 4 + X ^ 3 + 2 * X ^ 2 + X + 1 := by ring
    rw [h1, h2] at h
    have hc3 := congr_arg (fun f : Polynomial ℤ ↦ f.coeff 3) h
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one] at hc3
    norm_num at hc3
  · intro h
    have hc0 := congr_arg (fun f : Polynomial ℤ ↦ f.coeff 0) h
    simp only [mul_comp, add_comp, X_pow_comp, one_comp, X_comp, mul_add, add_mul,
      sub_eq_add_neg, coeff_add] at hc0
    norm_num at hc0

end Papers.arxiv_2510_07643
