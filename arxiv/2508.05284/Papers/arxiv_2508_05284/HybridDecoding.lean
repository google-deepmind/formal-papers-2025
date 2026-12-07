module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Abbondati, Eleonora Guerrini, Romain
   Lebreton, "Simultaneous Rational Function Codes: Improved Analysis Beyond Half the Minimum
   Distance with Multiplicities and Poles", arXiv:2508.05284 (v1),
   https://arxiv.org/abs/2508.05284v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05284.Defs
public import Papers.arxiv_2508_05284.KeyEquationDecode
public import Papers.arxiv_2508_05284.ErrorModels
public import Papers.arxiv_2508_05284.DivisorBounds
public import Papers.arxiv_2508_05284.FailureAnalysis
public import PaperLib.InformationTheory.Coding.RationalFunction.PolynomialQuotient
public import PaperLib.InformationTheory.Coding.RationalFunction.SplitPolynomial
public import PaperLib.InformationTheory.Coding.RationalFunction.CoprimeTupleCount
public import Mathlib.Probability.Distributions.Uniform

/-!
# Hybrid Error-Model Decoding Failure Analysis

This module formalizes Section 3 of `arXiv:2508.05284v1` (`main.tex`, lines 1312–1637): the
hybrid error models `\HYB` and `\HYBd` splitting the error locator as `Λ = Λ_u * Λ_i` (with
fixed errors on `Λ_u` and random interleaved errors on `Λ_i`), the uniform quotient distribution
on `Ω_{Λ_i, ℓ}` (Lemma 3.1), the hybrid radius `t_max,i`, Constraint 3.5 (`cst: ParamHybridVers`),
Lemma 3.6 (`BaseLemmaRNHybrid`), Lemma 3.7 (`lm:boundfailureprobabilityhybrid`), Theorems 3.2
(`thm:main1hyb`) and 3.3 (`thm:main2hyb`), Example 3.4, and a joint non-vacuity witness
(`srf_decoding_joint_nonvacuous`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_05284.srfHybModel1Set`, `Papers.arxiv_2508_05284.srfHybModel1QuotMap`,
  `Papers.arxiv_2508_05284.bijOn_srfHybModel1QuotMap`,
  `Papers.arxiv_2508_05284.map_srfHybModel1QuotMap_uniformOfFinset`: Hybrid Model 1 (`\HYB`),
  bijection onto `Polynomial.coprimeTupleSet Λ_i 1 ℓ`, cardinality, and uniform pushforward
  (Lemma 3.1, `lm:randomuniform`).
* `Papers.arxiv_2508_05284.srfHybModel2Set`, `Papers.arxiv_2508_05284.ncard_srfHybModel2Set`,
  `Papers.arxiv_2508_05284.srfHybModel2Set_eq_biUnion`,
  `Papers.arxiv_2508_05284.disjoint_srfHybModel1Set`: Hybrid Model 2 (`\HYBd`), cardinality,
  and partition into Hybrid Model 1 level sets.
* `Papers.arxiv_2508_05284.srfHybTmax`,
  `Papers.arxiv_2508_05284.srfParamB_add_lt_zero_of_le_srfHybTmax`,
  `Papers.arxiv_2508_05284.srfHybBadSet`,
  `Papers.arxiv_2508_05284.srfKeyEqSpace_subset_span_of_srfHybBadSet_eq_zero`,
  `Papers.arxiv_2508_05284.sum_prob_coprimeTupleSet_hybBad_le`,
  `Papers.arxiv_2508_05284.prob_srfHybBadSet_ne_zero_le`: radius `t_max,i` (`def:DmaxHyb`),
  Constraint 3.5 (`cst: ParamHybridVers`), Lemma 3.6 (`BaseLemmaRNHybrid`), and Lemma 3.7
  (`lm:boundfailureprobabilityhybrid`).
* `Papers.arxiv_2508_05284.srfDecode_failProb_hybModel1_le`,
  `Papers.arxiv_2508_05284.srfDecode_failProb_hybModel2_le`,
  `Papers.arxiv_2508_05284.hybrid_example_parameters`,
  `Papers.arxiv_2508_05284.srf_decoding_joint_nonvacuous`: Theorems 3.2 (`thm:main1hyb`) and 3.3
  (`thm:main2hyb`), numerical verification of Example 3.4 (`main.tex:1443-1452`), and joint
  non-vacuity witness for the pole-free decoding bounds.

## Source correspondence

* `arXiv:2508.05284v1` (`main.tex`, lines 1312–1637):
  `lm:randomuniform`, `def:DmaxHyb`, `thm:main1hyb`, `thm:main2hyb`, `example`,
  `cst: ParamHybridVers`, `BaseLemmaRNHybrid`, and `lm:boundfailureprobabilityhybrid`.

## Formalization notes

* Example 3.4 (`main.tex:1448`, `arXiv:2508.05284v1`): for `t_u = 50` and
  `t_i = 74`, the total distance parameter `t = t_u + t_i` is `124` rather than `134`
  (`hybrid_example_parameters`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05284

open Polynomial

section PrivateHelpers

variable {F : Type*} [Field F]

private theorem one_lt_card_field_real [Fintype F] : (1 : ℝ) < (Fintype.card F : ℝ) :=
  Nat.one_lt_cast.mpr (Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩)

private theorem card_field_sub_one_pos [Fintype F] : (0 : ℝ) < (Fintype.card F : ℝ) - 1 :=
  sub_pos.mpr one_lt_card_field_real

private theorem one_sub_one_div_pow_pos {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 0 < k) :
    0 < 1 - 1 / q ^ k :=
  sub_pos.mpr ((div_lt_one (zero_lt_one.trans (one_lt_pow₀ hq hk.ne'))).mpr (one_lt_pow₀ hq hk.ne'))

private theorem prod_rootRatio_nonneg [Fintype F] [DecidableEq F]
    {ℓ k : ℕ} (hℓ : 0 < ℓ) (hk : 0 < k) (p : F[X]) :
    0 ≤ ∏ a ∈ p.roots.toFinset, (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + p.rootMultiplicity a)) /
        (1 - 1 / (Fintype.card F : ℝ) ^ k) :=
  Finset.prod_nonneg fun _ _ ↦ div_nonneg (one_sub_one_div_pow_pos one_lt_card_field_real
    (Nat.add_pos_left hℓ _)).le (one_sub_one_div_pow_pos one_lt_card_field_real hk).le

private theorem rootMultiplicity_eq_zero_of_not_X_sub_C_dvd (Λ : F[X]) (a : F)
    (hndvd : ¬ (X - C a ∣ Λ)) : Λ.rootMultiplicity a = 0 :=
  Polynomial.rootMultiplicity_eq_zero (mt Polynomial.dvd_iff_isRoot.mpr hndvd)

private theorem not_X_sub_C_dvd_of_isCoprime {Λ₁ Λ₂ : F[X]} (hcop : IsCoprime Λ₁ Λ₂)
    {a : F} (h₁ : X - C a ∣ Λ₁) : ¬ (X - C a ∣ Λ₂) := fun h₂ ↦
  (irreducible_X_sub_C a).not_isUnit (hcop.isUnit_of_dvd' h₁ h₂)

private theorem finset_gcd_mul_left {β : Type*} [DecidableEq F]
    (s : Finset β) (a : F[X]) (f : β → F[X]) :
    s.gcd (fun i ↦ a * f i) = normalize a * s.gcd f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.gcd_insert, Finset.gcd_insert, ih]
      have hassoc : Associated (a * f x) (normalize a * f x) :=
        (normalize_associated a).symm.mul_right (f x)
      rw [hassoc.gcd_eq_left, gcd_mul_left, normalize_idem]

private theorem isCoprime_of_gcd_eq_one [DecidableEq F] {a b : F[X]} (h : gcd a b = 1) :
    IsCoprime a b := by
  have hdvd : EuclideanDomain.gcd a b ∣ gcd a b :=
    dvd_gcd (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
  rw [h] at hdvd
  obtain ⟨u, hu⟩ := isUnit_of_dvd_one hdvd
  refine ⟨EuclideanDomain.gcdA a b * (u⁻¹ : F[X]ˣ),
    EuclideanDomain.gcdB a b * (u⁻¹ : F[X]ˣ), ?_⟩
  calc EuclideanDomain.gcdA a b * (u⁻¹ : F[X]ˣ) * a +
        EuclideanDomain.gcdB a b * (u⁻¹ : F[X]ˣ) * b
      = (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) * (u⁻¹ : F[X]ˣ) := by ring
    _ = 1 := by rw [← EuclideanDomain.gcd_eq_gcd_ab, ← hu, Units.mul_inv]

private theorem natDegree_mul_le_of_degree_lt {p q : F[X]} {m n : ℕ}
    (hpq : p * q ≠ 0) (hp : p.degree < (m : WithBot ℕ)) (hq : q.degree < (n : WithBot ℕ)) :
    ((p * q).natDegree : ℤ) ≤ (m : ℤ) + (n : ℤ) - 2 := by
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hpq
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hpq
  have hm : p.natDegree < m := (natDegree_lt_iff_degree_lt hp0).mpr hp
  have hn : q.natDegree < n := (natDegree_lt_iff_degree_lt hq0).mpr hq
  rw [natDegree_mul hp0 hq0]; omega

private theorem natDegree_sub_mul_le {g ψ f φ : F[X]} {d_f d_g t : ℕ}
    (hne : g * ψ - f * φ ≠ 0)
    (hg : g.degree < (d_g : WithBot ℕ)) (hψ : ψ.degree < ((d_f + t : ℕ) : WithBot ℕ))
    (hf : f.degree < (d_f : WithBot ℕ)) (hφ : φ.degree < ((d_g + t : ℕ) : WithBot ℕ)) :
    ((g * ψ - f * φ).natDegree : ℤ) ≤ (d_f : ℤ) + (d_g : ℤ) + (t : ℤ) - 2 := by
  by_cases hgv : g * ψ = 0
  · have hfv : f * φ ≠ 0 := fun h ↦ hne (by rw [hgv, h, sub_self])
    rw [hgv, zero_sub, natDegree_neg]
    have := natDegree_mul_le_of_degree_lt hfv hf hφ; omega
  · by_cases hfv : f * φ = 0
    · rw [hfv, sub_zero]
      have := natDegree_mul_le_of_degree_lt hgv hg hψ; omega
    · have h1 := natDegree_mul_le_of_degree_lt hgv hg hψ
      have h2 := natDegree_mul_le_of_degree_lt hfv hf hφ
      refine (Nat.cast_le.mpr (natDegree_sub_le _ _)).trans ?_
      rw [Nat.cast_max]; exact max_le (by omega) (by omega)

private theorem degree_mod_le_self (p m : F[X]) : (p % m).degree ≤ p.degree := by
  by_cases hm : m = 0
  · simp [hm]
  · by_cases hdeg : p.degree < m.degree
    · rw [mod_eq_self_iff hm |>.mpr hdeg]
    · exact (degree_mod_lt p hm).le.trans (not_lt.mp hdeg)

private theorem srfTruthLocator_comm {ι : Type*} [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α : ι → F) (lam : ι → ℕ) (R₁ R₂ : SrfWord F α lam ℓ) :
    srfTruthLocator hℓ α lam R₁ R₂ = srfTruthLocator hℓ α lam R₂ R₁ := by
  rw [srfTruthLocator_def, srfTruthLocator_def]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [srfErrorVal_comm]

private theorem isCoprime_of_dvd_right {a b c : F[X]} (h : IsCoprime a b) (hd : c ∣ b) :
    IsCoprime a c := by
  obtain ⟨k, rfl⟩ := hd
  exact h.of_mul_right_left

end PrivateHelpers

/-! ### 1. Hybrid Error Model 1 (`HYB_{Λ_u, Λ_i}`) and Uniform Projection -/

section HybridModel1

variable {F ι : Type*} [Field F]

/-- Hybrid Error Model 1 (`\HYB`, `main.tex:1350-1360`): error words `E` vanishing outside the
roots of `Λ_u * Λ_i`, fixed to `eps j` at every root `α j` of `Λ_u`, and satisfying
`vecTruncVal hℓ (α j) (lam j) (E j) = lam j - (Λ_u * Λ_i).rootMultiplicity (α j)` at every root
`α j` of `Λ_i`. -/
def srfHybModel1Set {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (Λ_u Λ_i : F[X]) (eps : SrfWord F α lam ℓ) : Set (SrfWord F α lam ℓ) :=
  {E | ∀ j : ι,
    (¬ (X - C (α j) ∣ Λ_u * Λ_i) → E j = 0) ∧
    (X - C (α j) ∣ Λ_u → E j = eps j) ∧
    (X - C (α j) ∣ Λ_i →
      Polynomial.vecTruncVal hℓ (α j) (lam j) (E j) =
        lam j - (Λ_u * Λ_i).rootMultiplicity (α j))}

/-- Definitional expansion of `srfHybModel1Set`. -/
theorem srfHybModel1Set_def {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (Λ_u Λ_i : F[X]) (eps : SrfWord F α lam ℓ) :
    srfHybModel1Set hℓ α lam Λ_u Λ_i eps = {E | ∀ j : ι,
      (¬ (X - C (α j) ∣ Λ_u * Λ_i) → E j = 0) ∧
      (X - C (α j) ∣ Λ_u → E j = eps j) ∧
      (X - C (α j) ∣ Λ_i →
        Polynomial.vecTruncVal hℓ (α j) (lam j) (E j) =
          lam j - (Λ_u * Λ_i).rootMultiplicity (α j))} := by rfl

/-- Membership characterization for `srfHybModel1Set`. -/
@[simp, grind =]
theorem mem_srfHybModel1Set_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (Λ_u Λ_i : F[X]) (eps E : SrfWord F α lam ℓ) :
    E ∈ srfHybModel1Set hℓ α lam Λ_u Λ_i eps ↔ ∀ j : ι,
      (¬ (X - C (α j) ∣ Λ_u * Λ_i) → E j = 0) ∧
      (X - C (α j) ∣ Λ_u → E j = eps j) ∧
      (X - C (α j) ∣ Λ_i →
        Polynomial.vecTruncVal hℓ (α j) (lam j) (E j) =
          lam j - (Λ_u * Λ_i).rootMultiplicity (α j)) := by rfl

/-- Under `IsCoprime Λ_u Λ_i`, `(Λ_u * Λ_i).Monic`, `Λ_u * Λ_i ∣ M`, and the valuation condition on
`eps`, `E ∈ srfHybModel1Set` iff `srfErrorLocator E 0 = Λ_u * Λ_i` and `E` agrees with `eps` on
roots of `Λ_u`. -/
theorem mem_srfHybModel1Set_iff_srfErrorLocator_eq [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {Λ_u Λ_i : F[X]}
    (hcop_ui : IsCoprime Λ_u Λ_i) (hΛum : Λ_u.Monic) (hΛim : Λ_i.Monic)
    (hΛd : Λ_u * Λ_i ∣ nodalModulus α lam) {eps : SrfWord F α lam ℓ}
    (heps : ∀ j : ι, X - C (α j) ∣ Λ_u →
      Polynomial.vecTruncVal hℓ (α j) (lam j) (eps j) = lam j - Λ_u.rootMultiplicity (α j))
    (E : SrfWord F α lam ℓ) :
    E ∈ srfHybModel1Set hℓ α lam Λ_u Λ_i eps ↔
      srfErrorLocator hℓ α lam E 0 = Λ_u * Λ_i ∧
        ∀ j : ι, X - C (α j) ∣ Λ_u → E j = eps j := by
  have hΛm : (Λ_u * Λ_i).Monic := hΛum.mul hΛim
  rw [← mem_srfErrModel1Set_iff_srfErrorLocator_eq hℓ hα lam hΛm hΛd E, mem_srfErrModel1Set_iff,
    mem_srfHybModel1Set_iff]
  refine ⟨fun hE ↦ ⟨fun j ↦ ⟨(hE j).1, fun hdvd ↦ ?_⟩, fun j hu ↦ (hE j).2.1 hu⟩,
    fun ⟨hE, hfix⟩ j ↦ ⟨(hE j).1, fun hu ↦ hfix j hu,
      fun hi ↦ (hE j).2 (hi.trans (dvd_mul_left Λ_i Λ_u))⟩⟩
  rcases (irreducible_X_sub_C (α j)).prime.dvd_mul.mp hdvd with hu | hi
  · rw [(hE j).2.1 hu, heps j hu,
      rootMultiplicity_mul hΛm.ne_zero,
      rootMultiplicity_eq_zero_of_not_X_sub_C_dvd Λ_i (α j)
        (not_X_sub_C_dvd_of_isCoprime hcop_ui hu),
      add_zero]
  · exact (hE j).2.2 hi

/-- Hybrid reduced quotient map `E ↦ (i ↦ (E_i / (M / (Λ_u * Λ_i))) mod Λ_i)`
(`main.tex:1367`). -/
def srfHybModel1QuotMap [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (Λ_u Λ_i : F[X]) (E : SrfWord F α lam ℓ) : Fin ℓ → F[X] ⧸ Ideal.span {Λ_i} :=
  fun i ↦ Ideal.Quotient.mk (Ideal.span {Λ_i})
    (srfRowInterp hα lam E i / (nodalModulus α lam / (Λ_u * Λ_i)))

/-- Definitional expansion of `srfHybModel1QuotMap`. -/
theorem srfHybModel1QuotMap_def [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (Λ_u Λ_i : F[X]) (E : SrfWord F α lam ℓ) :
    srfHybModel1QuotMap hα lam Λ_u Λ_i E = fun i ↦ Ideal.Quotient.mk (Ideal.span {Λ_i})
      (srfRowInterp hα lam E i / (nodalModulus α lam / (Λ_u * Λ_i))) := by rfl

/-- Coordinatewise evaluation of `srfHybModel1QuotMap`. -/
@[simp]
theorem srfHybModel1QuotMap_apply [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (Λ_u Λ_i : F[X]) (E : SrfWord F α lam ℓ) (i : Fin ℓ) :
    srfHybModel1QuotMap hα lam Λ_u Λ_i E i = Ideal.Quotient.mk (Ideal.span {Λ_i})
      (srfRowInterp hα lam E i / (nodalModulus α lam / (Λ_u * Λ_i))) := by rfl

/-- `srfHybModel1QuotMap` restricts to a bijection between `srfHybModel1Set hℓ α lam Λ_u Λ_i eps`
and `Polynomial.coprimeTupleSet Λ_i 1 ℓ` (`main.tex:1364-1380`). -/
theorem bijOn_srfHybModel1QuotMap [Fintype ι] [DecidableEq F] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {Λ_u Λ_i : F[X]}
    (hcop_ui : IsCoprime Λ_u Λ_i) (hΛum : Λ_u.Monic) (hΛim : Λ_i.Monic)
    (hΛd : Λ_u * Λ_i ∣ nodalModulus α lam) {eps : SrfWord F α lam ℓ}
    (heps : ∀ j : ι, X - C (α j) ∣ Λ_u →
      Polynomial.vecTruncVal hℓ (α j) (lam j) (eps j) = lam j - Λ_u.rootMultiplicity (α j)) :
    Set.BijOn (srfHybModel1QuotMap hα lam Λ_u Λ_i)
      (srfHybModel1Set hℓ α lam Λ_u Λ_i eps) (Polynomial.coprimeTupleSet Λ_i 1 ℓ) := by
  classical
  set Λ := Λ_u * Λ_i
  set Y := nodalModulus α lam / Λ
  have hΛm : Λ.Monic := hΛum.mul hΛim
  have hM_ne : nodalModulus α lam ≠ 0 := ne_zero_nodalModulus α lam
  have hΛY : Λ * Y = nodalModulus α lam := EuclideanDomain.mul_div_cancel' hΛm.ne_zero hΛd
  have hY_ne : Y ≠ 0 := fun h0 ↦ hM_ne (by rw [← hΛY, h0, mul_zero])
  have hY_sp : Y = Polynomial.splitPoly α (fun j ↦ lam j - Λ.rootMultiplicity (α j)) :=
    nodalModulus_div_eq_splitPoly hα hΛm hΛd
  have hΛi_d : Λ_i ∣ nodalModulus α lam := (dvd_mul_left Λ_i Λ_u).trans hΛd
  have hΛi_sp : Λ_i = Polynomial.splitPoly α (fun j ↦ Λ_i.rootMultiplicity (α j)) :=
    eq_splitPoly_rootMultiplicity_of_dvd_nodal hα hΛim hΛi_d
  have hloc_of : ∀ {E}, E ∈ srfHybModel1Set hℓ α lam Λ_u Λ_i eps →
      srfErrorLocator hℓ α lam E 0 = Λ ∧ srfTruthLocator hℓ α lam E 0 = Y := fun {E} hE ↦ by
    have hloc := ((mem_srfHybModel1Set_iff_srfErrorLocator_eq hℓ hα lam hcop_ui hΛum hΛim
      hΛd heps E).mp hE).1
    refine ⟨hloc, ?_⟩
    rw [← nodal_div_srfErrorLocator hℓ α lam E 0, hloc]
  refine ⟨fun E hE ↦ ?_, fun E₁ hE₁ E₂ hE₂ heq ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨hloc, hY⟩ := hloc_of hE
    have hfull : gcd Λ (Finset.univ.gcd fun i : Fin ℓ ↦ Polynomial.quotRem Λ
        (Ideal.Quotient.mk (Ideal.span {Λ}) (srfRowInterp hα lam E i / Y))) = 1 :=
      gcd_quotRem_eq_one_of_srfErrorLocator_eq hℓ hα lam E hloc.symm _ fun i ↦ by rw [hY]
    rw [Polynomial.mem_coprimeTupleSet_iff, Polynomial.tupleModGcd_def]
    set d := gcd Λ_i (Finset.univ.gcd fun i : Fin ℓ ↦
      Polynomial.quotRem Λ_i (srfHybModel1QuotMap hα lam Λ_u Λ_i E i))
    have hd_dvd_one : d ∣ 1 := by
      rw [← hfull]
      refine dvd_gcd ((gcd_dvd_left _ _).trans (dvd_mul_left Λ_i Λ_u)) (Finset.dvd_gcd fun i _ ↦ ?_)
      have hΛi_sub : Λ_i ∣
          Polynomial.quotRem Λ
            (Ideal.Quotient.mk (Ideal.span {Λ}) (srfRowInterp hα lam E i / Y)) -
          Polynomial.quotRem Λ_i (srfHybModel1QuotMap hα lam Λ_u Λ_i E i) := by
        have h1 : Λ ∣ Polynomial.quotRem Λ
            (Ideal.Quotient.mk (Ideal.span {Λ}) (srfRowInterp hα lam E i / Y)) -
            srfRowInterp hα lam E i / Y :=
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Polynomial.mk_quotRem Λ _))
        have h2 : Λ_i ∣ Polynomial.quotRem Λ_i (srfHybModel1QuotMap hα lam Λ_u Λ_i E i) -
            srfRowInterp hα lam E i / Y :=
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
            (Polynomial.mk_quotRem Λ_i (srfHybModel1QuotMap hα lam Λ_u Λ_i E i)))
        simpa using dvd_sub ((dvd_mul_left Λ_i Λ_u).trans h1) h2
      have hd_left : d ∣ Λ_i := gcd_dvd_left _ _
      have hd_right : d ∣ Polynomial.quotRem Λ_i (srfHybModel1QuotMap hα lam Λ_u Λ_i E i) :=
        (gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))
      simpa using dvd_add (hd_left.trans hΛi_sub) hd_right
    dsimp only [d]; rw [← normalize_gcd Λ_i _]
    exact normalize_eq_one.mpr (isUnit_of_dvd_one hd_dvd_one)
  · ext j i
    by_cases hu : X - C (α j) ∣ Λ_u
    · rw [((mem_srfHybModel1Set_iff hℓ α lam Λ_u Λ_i eps E₁).mp hE₁ j).2.1 hu,
        ((mem_srfHybModel1Set_iff hℓ α lam Λ_u Λ_i eps E₂).mp hE₂ j).2.1 hu]
    · by_cases hi : X - C (α j) ∣ Λ_i
      · have hΛu_rm : Λ_u.rootMultiplicity (α j) = 0 :=
          rootMultiplicity_eq_zero_of_not_X_sub_C_dvd Λ_u (α j) hu
        have hcop_pow : IsCoprime ((X - C (α j)) ^ Λ.rootMultiplicity (α j)) Λ_u :=
          ((irreducible_X_sub_C (α j)).coprime_iff_not_dvd.mpr hu).pow_left
        have hpow_Λi : (X - C (α j)) ^ Λ.rootMultiplicity (α j) ∣ Λ_i :=
          hcop_pow.dvd_of_dvd_mul_left (pow_rootMultiplicity_dvd Λ (α j))
        have hpow_Y : (X - C (α j)) ^ (lam j - Λ.rootMultiplicity (α j)) ∣ Y := by
          rw [hY_sp, Polynomial.splitPoly_def]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have hpow_lam : (X - C (α j)) ^ lam j ∣ Y * Λ_i := by
          rw [← Nat.sub_add_cancel (rootMultiplicity_le_of_dvd_nodal hα hΛd j), pow_add]
          exact mul_dvd_mul hpow_Y hpow_Λi
        have hΛi_dvd : Λ_i ∣
            srfRowInterp hα lam E₁ i / Y - srfRowInterp hα lam E₂ i / Y :=
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (by simpa using congrFun heq i))
        have hmul_dvd : Y * Λ_i ∣ srfRowInterp hα lam E₁ i - srfRowInterp hα lam E₂ i := by
          have hm := mul_dvd_mul_left Y hΛi_dvd
          have hd₁ := EuclideanDomain.mul_div_cancel' hY_ne
            ((hloc_of hE₁).2 ▸ srfTruthLocator_dvd_srfRowInterp hℓ hα lam E₁ i)
          have hd₂ := EuclideanDomain.mul_div_cancel' hY_ne
            ((hloc_of hE₂).2 ▸ srfTruthLocator_dvd_srfRowInterp hℓ hα lam E₂ i)
          rwa [mul_sub, hd₁, hd₂] at hm
        have hmk := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hpow_lam.trans hmul_dvd))
        rwa [mk_srfRowInterp, mk_srfRowInterp] at hmk
      · have hndvd : ¬ (X - C (α j) ∣ Λ_u * Λ_i) := fun h ↦
          ((irreducible_X_sub_C (α j)).prime.dvd_mul.mp h).elim hu hi
        rw [((mem_srfHybModel1Set_iff hℓ α lam Λ_u Λ_i eps E₁).mp hE₁ j).1 hndvd,
          ((mem_srfHybModel1Set_iff hℓ α lam Λ_u Λ_i eps E₂).mp hE₂ j).1 hndvd]
  · rw [Polynomial.mem_coprimeTupleSet_iff] at hw
    let q : Fin ℓ → F[X] := fun i ↦ Polynomial.quotRem Λ_i (w i)
    let E : SrfWord F α lam ℓ := fun j i ↦
      if X - C (α j) ∣ Λ_u then eps j i
      else if X - C (α j) ∣ Λ_i then
        Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (Y * q i)
      else 0
    have hE_mem : E ∈ srfHybModel1Set hℓ α lam Λ_u Λ_i eps := by
      rw [mem_srfHybModel1Set_iff]; intro j
      have hrm_le := rootMultiplicity_le_of_dvd_nodal hα hΛd j
      have hY_rm : Y.rootMultiplicity (α j) = lam j - Λ.rootMultiplicity (α j) := by
        rw [hY_sp, Polynomial.rootMultiplicity_splitPoly hα]
      have hY_dvd_pow : (X - C (α j)) ^ (lam j - Λ.rootMultiplicity (α j)) ∣ Y :=
        hY_rm ▸ Polynomial.pow_rootMultiplicity_dvd Y (α j)
      refine ⟨fun hndvd ↦ ?_, fun hu ↦ ?_, fun hi ↦ ?_⟩
      · have hnu : ¬ (X - C (α j) ∣ Λ_u) := fun h ↦ hndvd (h.trans (dvd_mul_right Λ_u Λ_i))
        have hni : ¬ (X - C (α j) ∣ Λ_i) := fun h ↦ hndvd (h.trans (dvd_mul_left Λ_i Λ_u))
        ext i; simp [E, hnu, hni]
      · ext i; simp [E, hu]
      · have hnu : ¬ (X - C (α j) ∣ Λ_u) := not_X_sub_C_dvd_of_isCoprime hcop_ui.symm hi
        have hE_eq : E j = fun i ↦
            Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (Y * q i) := by
          ext i; simp [E, hnu, hi]
        rw [hE_eq]
        set r := Λ.rootMultiplicity (α j)
        have hle_val : lam j - r ≤ Polynomial.vecTruncVal hℓ (α j) (lam j)
            (fun i ↦ Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (Y * q i)) := by
          rw [Polynomial.le_vecTruncVal_iff]; intro i
          rw [Polynomial.quotTruncVal_mk]
          exact (Polynomial.le_truncVal_iff _ _ _ _).mpr
            ⟨Nat.sub_le (lam j) r, hY_dvd_pow.trans (dvd_mul_right Y (q i))⟩
        refine le_antisymm ?_ hle_val; by_contra hgt
        have hr_pos : 0 < r := (Polynomial.rootMultiplicity_pos hΛm.ne_zero).mpr
          (Polynomial.dvd_iff_isRoot.mp (hi.trans (dvd_mul_left Λ_i Λ_u)))
        have hsucc_le : lam j - r + 1 ≤ lam j := by omega
        have hsucc_vec : lam j - r + 1 ≤ Polynomial.vecTruncVal hℓ (α j) (lam j)
            (fun i ↦ Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (Y * q i)) := by
          omega
        have hlin_dvd_q (i : Fin ℓ) : X - C (α j) ∣ q i := by
          have hi_le := (Polynomial.le_vecTruncVal_iff hℓ (α j) _ (lam j) _).mp hsucc_vec i
          rw [Polynomial.quotTruncVal_mk, Polynomial.le_truncVal_iff_of_le (α j) hsucc_le] at hi_le
          have hY_mul :
              (X - C (α j)) ^ (lam j - r) * (Y / (X - C (α j)) ^ (lam j - r)) = Y :=
            EuclideanDomain.mul_div_cancel' ((monic_X_sub_C (α j)).pow _).ne_zero hY_dvd_pow
          have hlin_not_Y : ¬ (X - C (α j) ∣ Y / (X - C (α j)) ^ (lam j - r)) := fun hd ↦ by
            have hm_ge := (Polynomial.le_rootMultiplicity_iff hY_ne).mpr
              (by rw [pow_succ, ← hY_mul]; exact mul_dvd_mul_left _ hd); omega
          have hd_mul : X - C (α j) ∣ (Y / (X - C (α j)) ^ (lam j - r)) * q i :=
            (mul_dvd_mul_iff_left ((monic_X_sub_C (α j)).pow (lam j - r)).ne_zero).mp
              (by rwa [← mul_assoc, ← pow_succ, hY_mul])
          exact ((Polynomial.irreducible_X_sub_C (α j)).prime.dvd_mul.mp hd_mul).resolve_left
            hlin_not_Y
        exact (Polynomial.irreducible_X_sub_C (α j)).not_isUnit (isUnit_of_dvd_one
          (by rw [← hw, Polynomial.dvd_tupleModGcd_iff]; exact ⟨hi, hlin_dvd_q⟩))
    refine ⟨E, hE_mem, funext fun i ↦ ?_⟩
    rw [srfHybModel1QuotMap_apply, ← Polynomial.mk_quotRem Λ_i (w i), Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    have hY_dvd_E := (hloc_of hE_mem).2 ▸ srfTruthLocator_dvd_srfRowInterp hℓ hα lam E i
    have hY_mul_E : Y * (srfRowInterp hα lam E i / Y) = srfRowInterp hα lam E i :=
      EuclideanDomain.mul_div_cancel' hY_ne hY_dvd_E
    rw [← mul_dvd_mul_iff_left hY_ne, mul_sub, hY_mul_E]
    have hYΛi_prod : Y * Λ_i = ∏ j : ι,
        (X - C (α j)) ^ ((lam j - Λ.rootMultiplicity (α j)) + Λ_i.rootMultiplicity (α j)) := by
      conv_lhs =>
        rw [hY_sp, hΛi_sp, Polynomial.splitPoly_def, Polynomial.splitPoly_def,
          ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [pow_add]
    rw [hYΛi_prod]
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hij ↦
      (Polynomial.pairwise_coprime_X_sub_C hα hij).pow) fun j _ ↦ ?_
    by_cases hi : X - C (α j) ∣ Λ_i
    · have hnu : ¬ (X - C (α j) ∣ Λ_u) := not_X_sub_C_dvd_of_isCoprime hcop_ui.symm hi
      have hrm_eq : Λ.rootMultiplicity (α j) = Λ_i.rootMultiplicity (α j) := by
        rw [show Λ = Λ_u * Λ_i by rfl, rootMultiplicity_mul hΛm.ne_zero,
          rootMultiplicity_eq_zero_of_not_X_sub_C_dvd Λ_u (α j) hnu, zero_add]
      rw [← hrm_eq, Nat.sub_add_cancel (rootMultiplicity_le_of_dvd_nodal hα hΛd j)]
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
        mk_srfRowInterp]
      simp [E, hnu, hi, q]
    · have hrm0 : Λ_i.rootMultiplicity (α j) = 0 :=
        rootMultiplicity_eq_zero_of_not_X_sub_C_dvd Λ_i (α j) hi
      rw [hrm0, add_zero]
      have hpow_Y : (X - C (α j)) ^ (lam j - Λ.rootMultiplicity (α j)) ∣ Y := by
        rw [hY_sp, Polynomial.splitPoly_def]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      exact hpow_Y.trans (dvd_sub hY_dvd_E (dvd_mul_right Y (q i)))

/-- `srfHybModel1Set hℓ α lam Λ_u Λ_i eps` is nonempty when `0 < ℓ`, `α` is injective,
`IsCoprime Λ_u Λ_i`, both factors are monic with `Λ_u * Λ_i ∣ nodalModulus α lam`, and `eps`
satisfies the valuation condition on roots of `Λ_u`. -/
theorem srfHybModel1Set_nonempty [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {Λ_u Λ_i : F[X]}
    (hcop_ui : IsCoprime Λ_u Λ_i) (hΛum : Λ_u.Monic) (hΛim : Λ_i.Monic)
    (hΛd : Λ_u * Λ_i ∣ nodalModulus α lam) {eps : SrfWord F α lam ℓ}
    (heps : ∀ j : ι, X - C (α j) ∣ Λ_u →
      Polynomial.vecTruncVal hℓ (α j) (lam j) (eps j) = lam j - Λ_u.rootMultiplicity (α j)) :
    (srfHybModel1Set hℓ α lam Λ_u Λ_i eps).Nonempty := by
  classical
  obtain ⟨w, hw⟩ := Polynomial.coprimeTupleSet_nonempty (F := F) (Λ := Λ_i) (η := 1) hℓ
    monic_one (one_dvd Λ_i)
  obtain ⟨E, hE, _⟩ := (bijOn_srfHybModel1QuotMap hℓ hα lam hcop_ui hΛum hΛim hΛd heps).surjOn hw
  exact ⟨E, hE⟩

/-- Over a finite field `F`, `srfHybModel1Set` is finite. -/
theorem srfHybModel1Set_finite [Finite ι] [Finite F] {ℓ : ℕ} (_hℓ : 0 < ℓ) (α : ι → F)
    (lam : ι → ℕ) (Λ_u Λ_i : F[X]) (eps : SrfWord F α lam ℓ) :
    (srfHybModel1Set _hℓ α lam Λ_u Λ_i eps).Finite := by
  have := Fintype.ofFinite ι
  have := finite_srfWord α lam ℓ; exact Set.toFinite _

/-- Exact cardinality
`(srfHybModel1Set hℓ α lam Λ_u Λ_i eps).ncard = (Polynomial.coprimeTupleSet Λ_i 1 ℓ).ncard`. -/
theorem ncard_srfHybModel1Set [Fintype ι] [DecidableEq F] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {Λ_u Λ_i : F[X]}
    (hcop_ui : IsCoprime Λ_u Λ_i) (hΛum : Λ_u.Monic) (hΛim : Λ_i.Monic)
    (hΛd : Λ_u * Λ_i ∣ nodalModulus α lam) {eps : SrfWord F α lam ℓ}
    (heps : ∀ j : ι, X - C (α j) ∣ Λ_u →
      Polynomial.vecTruncVal hℓ (α j) (lam j) (eps j) = lam j - Λ_u.rootMultiplicity (α j)) :
    (srfHybModel1Set hℓ α lam Λ_u Λ_i eps).ncard = (Polynomial.coprimeTupleSet Λ_i 1 ℓ).ncard :=
  Set.ncard_congr' (bijOn_srfHybModel1QuotMap hℓ hα lam hcop_ui hΛum hΛim hΛd heps).equiv

/-- **Lemma 3.1** (`main.tex:1364-1380`): uniform distribution on
`srfHybModel1Set` pushes forward via `srfHybModel1QuotMap` to the uniform distribution on
`Polynomial.coprimeTupleSet Λ_i 1 ℓ`. -/
theorem map_srfHybModel1QuotMap_uniformOfFinset [Fintype ι] [DecidableEq F]
    {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {Λ_u Λ_i : F[X]} (hcop_ui : IsCoprime Λ_u Λ_i) (hΛum : Λ_u.Monic) (hΛim : Λ_i.Monic)
    (hΛd : Λ_u * Λ_i ∣ nodalModulus α lam) {eps : SrfWord F α lam ℓ}
    (heps : ∀ j : ι, X - C (α j) ∣ Λ_u →
      Polynomial.vecTruncVal hℓ (α j) (lam j) (eps j) = lam j - Λ_u.rootMultiplicity (α j))
    (hfin₁ : (srfHybModel1Set hℓ α lam Λ_u Λ_i eps).Finite)
    (hfin_cop : (Polynomial.coprimeTupleSet Λ_i 1 ℓ).Finite) :
    @MeasureTheory.Measure.map (SrfWord F α lam ℓ) (Fin ℓ → F[X] ⧸ Ideal.span {Λ_i}) ⊤ ⊤
        (srfHybModel1QuotMap hα lam Λ_u Λ_i)
        (@MeasureTheory.Measure.uniformOfFinset _ ⊤ hfin₁.toFinset) =
      @MeasureTheory.Measure.uniformOfFinset _ ⊤ hfin_cop.toFinset := by
  refine bijOn_map_uniformOfFinset ?_
  simpa only [Set.Finite.coe_toFinset] using
    bijOn_srfHybModel1QuotMap hℓ hα lam hcop_ui hΛum hΛim hΛd heps

end HybridModel1

/-! ### 2. Hybrid Error Model 2 (`HYB_{Λ_u, ≤ Λ_{m,i}}`) and Partition -/

section HybridModel2

variable {F ι : Type*} [Field F]

/-- Hybrid Error Model 2 (`\HYBd`, `main.tex:1385-1391`): error words `E` vanishing outside
roots of `Λ_u * Λ_mi`, fixed to `eps j` at roots of `Λ_u`, and satisfying
`lam j - (Λ_u * Λ_mi).rootMultiplicity (α j) ≤ vecTruncVal hℓ (α j) (lam j) (E j)` at roots of
`Λ_mi`. -/
def srfHybModel2Set {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (Λ_u Λ_mi : F[X]) (eps : SrfWord F α lam ℓ) : Set (SrfWord F α lam ℓ) :=
  {E | ∀ j : ι,
    (¬ (X - C (α j) ∣ Λ_u * Λ_mi) → E j = 0) ∧
    (X - C (α j) ∣ Λ_u → E j = eps j) ∧
    (X - C (α j) ∣ Λ_mi →
      lam j - (Λ_u * Λ_mi).rootMultiplicity (α j) ≤
        Polynomial.vecTruncVal hℓ (α j) (lam j) (E j))}

/-- Definitional expansion of `srfHybModel2Set`. -/
theorem srfHybModel2Set_def {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (Λ_u Λ_mi : F[X]) (eps : SrfWord F α lam ℓ) :
    srfHybModel2Set hℓ α lam Λ_u Λ_mi eps = {E | ∀ j : ι,
      (¬ (X - C (α j) ∣ Λ_u * Λ_mi) → E j = 0) ∧
      (X - C (α j) ∣ Λ_u → E j = eps j) ∧
      (X - C (α j) ∣ Λ_mi →
        lam j - (Λ_u * Λ_mi).rootMultiplicity (α j) ≤
          Polynomial.vecTruncVal hℓ (α j) (lam j) (E j))} := by rfl

/-- Membership characterization for `srfHybModel2Set`. -/
@[simp, grind =]
theorem mem_srfHybModel2Set_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (Λ_u Λ_mi : F[X]) (eps E : SrfWord F α lam ℓ) :
    E ∈ srfHybModel2Set hℓ α lam Λ_u Λ_mi eps ↔ ∀ j : ι,
      (¬ (X - C (α j) ∣ Λ_u * Λ_mi) → E j = 0) ∧
      (X - C (α j) ∣ Λ_u → E j = eps j) ∧
      (X - C (α j) ∣ Λ_mi →
        lam j - (Λ_u * Λ_mi).rootMultiplicity (α j) ≤
          Polynomial.vecTruncVal hℓ (α j) (lam j) (E j)) := by rfl

private def hybModel2EquivErrModel2 {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α : ι → F) (lam : ι → ℕ) {Λ_u Λ_mi : F[X]} (hcop_ui : IsCoprime Λ_u Λ_mi)
    (hΛmi_ne : Λ_mi ≠ 0) (eps : SrfWord F α lam ℓ) :
    ↥(srfHybModel2Set hℓ α lam Λ_u Λ_mi eps) ≃ ↥(srfErrModel2Set hℓ α lam Λ_mi) :=
  let _ := Classical.decPred fun j : ι ↦ X - C (α j) ∣ Λ_u
  { toFun := fun E ↦ ⟨fun j ↦ if X - C (α j) ∣ Λ_u then 0 else E.1 j, by
      rw [mem_srfErrModel2Set_iff]; intro j
      have hE := (mem_srfHybModel2Set_iff hℓ α lam Λ_u Λ_mi eps E.1).mp E.2 j
      refine ⟨fun hni ↦ ?_, fun hi ↦ ?_⟩
      · by_cases hu : X - C (α j) ∣ Λ_u
        · simp [hu]
        · have hnd : ¬ (X - C (α j) ∣ Λ_u * Λ_mi) := fun h ↦
            ((irreducible_X_sub_C (α j)).prime.dvd_mul.mp h).elim hu hni
          simp [hu, hE.1 hnd]
      · have hnu : ¬ (X - C (α j) ∣ Λ_u) := not_X_sub_C_dvd_of_isCoprime hcop_ui.symm hi
        have hrm : (Λ_u * Λ_mi).rootMultiplicity (α j) = Λ_mi.rootMultiplicity (α j) := by
          have hne0 : Λ_u * Λ_mi ≠ 0 := mul_ne_zero (fun h0 ↦ hnu (h0 ▸ dvd_zero _)) hΛmi_ne
          rw [rootMultiplicity_mul hne0, rootMultiplicity_eq_zero_of_not_X_sub_C_dvd Λ_u (α j) hnu,
            zero_add]
        simpa [hnu, hrm] using hE.2.2 hi⟩
    invFun := fun E' ↦ ⟨fun j ↦ if X - C (α j) ∣ Λ_u then eps j else E'.1 j, by
      rw [mem_srfHybModel2Set_iff]; intro j
      have hE' := (mem_srfErrModel2Set_iff hℓ α lam Λ_mi E'.1).mp E'.2 j
      refine ⟨fun hnd ↦ ?_, fun hu ↦ ?_, fun hi ↦ ?_⟩
      · have hnu : ¬ (X - C (α j) ∣ Λ_u) := fun h ↦ hnd (h.trans (dvd_mul_right Λ_u Λ_mi))
        have hni : ¬ (X - C (α j) ∣ Λ_mi) := fun h ↦ hnd (h.trans (dvd_mul_left Λ_mi Λ_u))
        simp [hnu, hE'.1 hni]
      · simp [hu]
      · have hnu : ¬ (X - C (α j) ∣ Λ_u) := not_X_sub_C_dvd_of_isCoprime hcop_ui.symm hi
        have hrm : (Λ_u * Λ_mi).rootMultiplicity (α j) = Λ_mi.rootMultiplicity (α j) := by
          have hne0 : Λ_u * Λ_mi ≠ 0 := mul_ne_zero (fun h0 ↦ hnu (h0 ▸ dvd_zero _)) hΛmi_ne
          rw [rootMultiplicity_mul hne0, rootMultiplicity_eq_zero_of_not_X_sub_C_dvd Λ_u (α j) hnu,
            zero_add]
        simpa [hnu, hrm] using hE'.2 hi⟩
    left_inv := fun E ↦ Subtype.ext <| funext fun j ↦ by
      by_cases hu : X - C (α j) ∣ Λ_u
      · simp [hu, ((mem_srfHybModel2Set_iff hℓ α lam Λ_u Λ_mi eps E.1).mp E.2 j).2.1 hu]
      · simp [hu]
    right_inv := fun E' ↦ Subtype.ext <| funext fun j ↦ by
      by_cases hu : X - C (α j) ∣ Λ_u
      · have hni : ¬ (X - C (α j) ∣ Λ_mi) := not_X_sub_C_dvd_of_isCoprime hcop_ui hu
        simp [hu, ((mem_srfErrModel2Set_iff hℓ α lam Λ_mi E'.1).mp E'.2 j).1 hni]
      · simp [hu] }

/-- `srfHybModel2Set` is nonempty when `IsCoprime Λ_u Λ_mi` and `Λ_mi ≠ 0`. -/
theorem srfHybModel2Set_nonempty {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    {Λ_u Λ_mi : F[X]} (hcop_ui : IsCoprime Λ_u Λ_mi) (hΛmi_ne : Λ_mi ≠ 0)
    (eps : SrfWord F α lam ℓ) : (srfHybModel2Set hℓ α lam Λ_u Λ_mi eps).Nonempty := by
  classical
  exact ⟨((hybModel2EquivErrModel2 hℓ α lam hcop_ui hΛmi_ne eps).symm
    ⟨0, zero_mem_srfErrModel2Set hℓ α lam Λ_mi⟩).1, Subtype.prop _⟩

/-- Over a finite field `F`, `srfHybModel2Set` is finite. -/
theorem srfHybModel2Set_finite [Finite ι] [Finite F] {ℓ : ℕ} (_hℓ : 0 < ℓ) (α : ι → F)
    (lam : ι → ℕ) (Λ_u Λ_mi : F[X]) (eps : SrfWord F α lam ℓ) :
    (srfHybModel2Set _hℓ α lam Λ_u Λ_mi eps).Finite := by
  have := Fintype.ofFinite ι
  have := finite_srfWord α lam ℓ; exact Set.toFinite _

/-- Exact cardinality
`(srfHybModel2Set hℓ α lam Λ_u Λ_mi eps).ncard = Fintype.card F ^ (ℓ * Λ_mi.natDegree)`. -/
theorem ncard_srfHybModel2Set [Fintype ι] [Fintype F] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {Λ_u Λ_mi : F[X]}
    (hcop_ui : IsCoprime Λ_u Λ_mi) (hΛmi_m : Λ_mi.Monic) (hΛmi_d : Λ_mi ∣ nodalModulus α lam)
    (eps : SrfWord F α lam ℓ) :
    (srfHybModel2Set hℓ α lam Λ_u Λ_mi eps).ncard = Fintype.card F ^ (ℓ * Λ_mi.natDegree) := by
  classical
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (hybModel2EquivErrModel2 hℓ α lam hcop_ui hΛmi_m.ne_zero eps),
    Nat.card_coe_set_eq]
  exact ncard_srfErrModel2Set hℓ hα lam hΛmi_m hΛmi_d

/-- Partition of `srfHybModel2Set hℓ α lam Λ_u Λ_mi eps` into Hybrid Model 1 level sets indexed
by monic divisors `Λ_i ∣ Λ_mi` (`main.tex:1393`). -/
theorem srfHybModel2Set_eq_biUnion [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {Λ_u Λ_mi : F[X]}
    (hcop_ui : IsCoprime Λ_u Λ_mi) (hΛum : Λ_u.Monic) (hΛmi_m : Λ_mi.Monic)
    (hΛmd : Λ_u * Λ_mi ∣ nodalModulus α lam) {eps : SrfWord F α lam ℓ}
    (heps : ∀ j : ι, X - C (α j) ∣ Λ_u →
      Polynomial.vecTruncVal hℓ (α j) (lam j) (eps j) = lam j - Λ_u.rootMultiplicity (α j)) :
    srfHybModel2Set hℓ α lam Λ_u Λ_mi eps =
      ⋃ Λ_i ∈ (Polynomial.finite_monicDvd hΛmi_m.ne_zero).toFinset,
        srfHybModel1Set hℓ α lam Λ_u Λ_i eps := by
  ext E; simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun hE ↦ ?_, fun ⟨Λ_i, ⟨hΛim, hΛid⟩, hE⟩ ↦ ?_⟩
  · have hE' := (mem_srfHybModel2Set_iff hℓ α lam Λ_u Λ_mi eps E).mp hE
    set Λ := srfErrorLocator hℓ α lam E 0
    have hΛ_sp : Λ = Polynomial.splitPoly α (fun j ↦ lam j - srfErrorVal hℓ α lam E 0 j) := by
      dsimp only [Λ]; rw [srfErrorLocator_def, Polynomial.splitPoly_def]
    have hΛ_m_sp : Λ_u * Λ_mi = Polynomial.splitPoly α
        (fun j ↦ (Λ_u * Λ_mi).rootMultiplicity (α j)) :=
      eq_splitPoly_rootMultiplicity_of_dvd_nodal hα (hΛum.mul hΛmi_m) hΛmd
    have hΛ_dvd_Λm : Λ ∣ Λ_u * Λ_mi := by
      rw [hΛ_sp, hΛ_m_sp, Polynomial.splitPoly_dvd_splitPoly_iff hα]; intro j
      rw [show srfErrorVal hℓ α lam E 0 j = Polynomial.vecTruncVal hℓ (α j) (lam j) (E j) by
        simp [srfErrorVal_def]]
      have hrm_le := rootMultiplicity_le_of_dvd_nodal hα hΛmd j
      by_cases hu : X - C (α j) ∣ Λ_u
      · have hni : ¬ (X - C (α j) ∣ Λ_mi) := not_X_sub_C_dvd_of_isCoprime hcop_ui hu
        rw [(hE' j).2.1 hu, heps j hu,
          rootMultiplicity_mul (mul_ne_zero hΛum.ne_zero hΛmi_m.ne_zero),
          rootMultiplicity_eq_zero_of_not_X_sub_C_dvd Λ_mi (α j) hni, add_zero]
        omega
      · by_cases hi : X - C (α j) ∣ Λ_mi
        · have := (hE' j).2.2 hi; omega
        · have hnd : ¬ (X - C (α j) ∣ Λ_u * Λ_mi) := fun h ↦
            ((irreducible_X_sub_C (α j)).prime.dvd_mul.mp h).elim hu hi
          rw [(hE' j).1 hnd, Polynomial.vecTruncVal_zero, Nat.sub_self]; exact Nat.zero_le _
    have hΛu_dvd_Λ : Λ_u ∣ Λ := by
      have hΛu_d : Λ_u ∣ nodalModulus α lam := (dvd_mul_right Λ_u Λ_mi).trans hΛmd
      rw [eq_splitPoly_rootMultiplicity_of_dvd_nodal hα hΛum hΛu_d, hΛ_sp,
        Polynomial.splitPoly_dvd_splitPoly_iff hα]
      intro j
      rw [show srfErrorVal hℓ α lam E 0 j = Polynomial.vecTruncVal hℓ (α j) (lam j) (E j) by
        simp [srfErrorVal_def]]
      by_cases hu : X - C (α j) ∣ Λ_u
      · rw [(hE' j).2.1 hu, heps j hu]
        have := rootMultiplicity_le_of_dvd_nodal hα hΛu_d j; omega
      · rw [rootMultiplicity_eq_zero_of_not_X_sub_C_dvd Λ_u (α j) hu]; exact Nat.zero_le _
    set Λ_i := Λ / Λ_u
    have hΛ_eq : Λ_u * Λ_i = Λ := EuclideanDomain.mul_div_cancel' hΛum.ne_zero hΛu_dvd_Λ
    have hΛim : Λ_i.Monic := monic_div_of_dvd (monic_srfErrorLocator hℓ α lam E 0) hΛum hΛu_dvd_Λ
    have hΛid : Λ_i ∣ Λ_mi :=
      (mul_dvd_mul_iff_left hΛum.ne_zero).mp (hΛ_eq.symm ▸ hΛ_dvd_Λm)
    have hcop_u_i : IsCoprime Λ_u Λ_i := isCoprime_of_dvd_right hcop_ui hΛid
    have hΛd : Λ_u * Λ_i ∣ nodalModulus α lam := hΛ_eq.symm ▸ srfErrorLocator_dvd_nodal hℓ α lam E 0
    refine ⟨Λ_i, ⟨hΛim, hΛid⟩, (mem_srfHybModel1Set_iff_srfErrorLocator_eq hℓ hα lam hcop_u_i hΛum
      hΛim hΛd heps E).mpr ⟨hΛ_eq.symm, fun j hu ↦ (hE' j).2.1 hu⟩⟩
  · have hE' := (mem_srfHybModel1Set_iff hℓ α lam Λ_u Λ_i eps E).mp hE
    have hΛ_dvd : Λ_u * Λ_i ∣ Λ_u * Λ_mi := mul_dvd_mul_left Λ_u hΛid
    rw [mem_srfHybModel2Set_iff]; intro j
    refine ⟨fun hnd ↦ (hE' j).1 fun h ↦ hnd (h.trans hΛ_dvd), fun hu ↦ (hE' j).2.1 hu,
      fun him ↦ ?_⟩
    by_cases hi : X - C (α j) ∣ Λ_i
    · rw [(hE' j).2.2 hi]
      have hne_m : Λ_u * Λ_mi ≠ 0 := mul_ne_zero hΛum.ne_zero hΛmi_m.ne_zero
      have hle_rm := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hne_m hΛ_dvd (α j)
      omega
    · have hnu : ¬ (X - C (α j) ∣ Λ_u) := not_X_sub_C_dvd_of_isCoprime hcop_ui.symm him
      have hnd : ¬ (X - C (α j) ∣ Λ_u * Λ_i) := fun h ↦
        ((irreducible_X_sub_C (α j)).prime.dvd_mul.mp h).elim hnu hi
      rw [(hE' j).1 hnd, Polynomial.vecTruncVal_zero]; exact Nat.sub_le _ _

/-- Hybrid Model 1 level sets for distinct monic divisors `Λ_i` of `nodalModulus / Λ_u` are
disjoint. -/
theorem disjoint_srfHybModel1Set [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {Λ_u Λ₁ Λ₂ : F[X]} (hΛum : Λ_u.Monic)
    (hcop₁ : IsCoprime Λ_u Λ₁) (hΛ₁m : Λ₁.Monic) (hΛ₁d : Λ_u * Λ₁ ∣ nodalModulus α lam)
    (hcop₂ : IsCoprime Λ_u Λ₂) (hΛ₂m : Λ₂.Monic) (hΛ₂d : Λ_u * Λ₂ ∣ nodalModulus α lam)
    {eps : SrfWord F α lam ℓ}
    (heps : ∀ j : ι, X - C (α j) ∣ Λ_u →
      Polynomial.vecTruncVal hℓ (α j) (lam j) (eps j) = lam j - Λ_u.rootMultiplicity (α j))
    (hne : Λ₁ ≠ Λ₂) :
    Disjoint (srfHybModel1Set hℓ α lam Λ_u Λ₁ eps) (srfHybModel1Set hℓ α lam Λ_u Λ₂ eps) := by
  rw [Set.disjoint_left]; intro E hE₁ hE₂
  rw [mem_srfHybModel1Set_iff_srfErrorLocator_eq hℓ hα lam hcop₁ hΛum hΛ₁m hΛ₁d heps] at hE₁
  rw [mem_srfHybModel1Set_iff_srfErrorLocator_eq hℓ hα lam hcop₂ hΛum hΛ₂m hΛ₂d heps] at hE₂
  exact hne (mul_left_cancel₀ hΛum.ne_zero (hE₁.1.symm.trans hE₂.1))

end HybridModel2

/-! ### 3. Hybrid Decoding Radius, Bad-Multiplier Set, and `BaseLemmaRNHybrid` -/

section HybridRadiusAndBadSet

variable {F ι : Type*} [Field F]

/-- Maximum random error radius `t_{max,i} = (ℓ / (ℓ + 1)) * (L - d_f - d_g + 1 - 2 * t_u)`
(`def:DmaxHyb`, `main.tex:1399-1402`). -/
def srfHybTmax (L d_f d_g t_u ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) / ((ℓ : ℝ) + 1) * ((L : ℝ) - (d_f : ℝ) - (d_g : ℝ) + 1 - 2 * (t_u : ℝ))

/-- Definitional expansion of `srfHybTmax`. -/
theorem srfHybTmax_def (L d_f d_g t_u ℓ : ℕ) : srfHybTmax L d_f d_g t_u ℓ =
    (ℓ : ℝ) / ((ℓ : ℝ) + 1) * ((L : ℝ) - (d_f : ℝ) - (d_g : ℝ) + 1 - 2 * (t_u : ℝ)) := by rfl

/-- **Constraint 3.5** (`main.tex:1466-1469`): whenever `0 < ℓ`
and `(t_i : ℝ) ≤
  srfHybTmax L d_f d_g t_u ℓ`, we have `srfParamB L d_f d_g (t_u + t_i) + t_u < 0`. -/
theorem srfParamB_add_lt_zero_of_le_srfHybTmax {L d_f d_g t_u t_i ℓ : ℕ} (hℓ : 0 < ℓ)
    (hti : (t_i : ℝ) ≤ srfHybTmax L d_f d_g t_u ℓ) :
    srfParamB L d_f d_g (t_u + t_i) + (t_u : ℤ) < 0 := by
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  rw [srfHybTmax_def] at hti
  have hD_nonneg : 0 ≤ (L : ℝ) - (d_f : ℝ) - (d_g : ℝ) + 1 - 2 * (t_u : ℝ) :=
    nonneg_of_mul_nonneg_right ((Nat.cast_nonneg t_i).trans hti)
      (div_pos (Nat.cast_pos.mpr hℓ) hℓ1_pos)
  have hti_le : (t_i : ℝ) ≤ (L : ℝ) - (d_f : ℝ) - (d_g : ℝ) + 1 - 2 * (t_u : ℝ) :=
    hti.trans (mul_le_of_le_one_left hD_nonneg ((div_le_one hℓ1_pos).mpr (by linarith)))
  have hB_real : (srfParamB L d_f d_g (t_u + t_i) + (t_u : ℤ) : ℝ) < 0 := by
    rw [srfParamB_def]; push_cast; linarith
  exact_mod_cast hB_real

/-- Hybrid exponent identity
`q ^ (ℓ * (B + 1 + t_u)) * q ^ t_i = q ^ (-((ℓ + 1) * (t_{max,i} - t_i)))` for `0 < q`. -/
theorem rpow_hybParamB_mul_rpow_eq {q : ℝ} (hq : 0 < q) (L d_f d_g t_u t_i ℓ : ℕ) :
    q ^ ((ℓ : ℝ) * ((srfParamB L d_f d_g (t_u + t_i) : ℝ) + 1 + (t_u : ℝ))) * q ^ (t_i : ℝ) =
      q ^ (-(((ℓ : ℝ) + 1) * (srfHybTmax L d_f d_g t_u ℓ - (t_i : ℝ)))) := by
  rw [← Real.rpow_add hq]; congr 1
  have hℓ1 : (ℓ : ℝ) + 1 ≠ 0 := by positivity
  rw [srfParamB_def, srfHybTmax_def]; push_cast; field_simp [hℓ1]; ring

/-- Hybrid bad-multiplier `F`-submodule `S_E^h ⊆ F[X] ⧸ Ideal.span {Λ_i}` (`main.tex:1458-1461`):
`φ ∈ F[X] / Λ_i` such that `g * φ * E'_i ∈ F[X]_{Λ_i, B + ∂(Λ_u) + ∂(Λ_i)}`. -/
def srfHybBadSubmodule {ℓ : ℕ} (Λ_u Λ_i g : F[X])
    (E'_i : Fin ℓ → F[X] ⧸ Ideal.span {Λ_i}) (B : ℤ) :
    Submodule F (F[X] ⧸ Ideal.span {Λ_i}) :=
  srfBadSubmodule Λ_i g E'_i (B + (Λ_u.natDegree : ℤ))

/-- Hybrid bad-multiplier subset `S_E^h` as a `Set (F[X] ⧸ Ideal.span {Λ_i})`. -/
def srfHybBadSet {ℓ : ℕ} (Λ_u Λ_i g : F[X])
    (E'_i : Fin ℓ → F[X] ⧸ Ideal.span {Λ_i}) (B : ℤ) : Set (F[X] ⧸ Ideal.span {Λ_i}) :=
  (srfHybBadSubmodule Λ_u Λ_i g E'_i B : Set (F[X] ⧸ Ideal.span {Λ_i}))

/-- Identification `srfHybBadSet Λ_u Λ_i g E'_i B = srfBadSet Λ_i g E'_i (B + Λ_u.natDegree)`. -/
@[simp]
theorem srfHybBadSet_eq_srfBadSet {ℓ : ℕ} (Λ_u Λ_i g : F[X])
    (E'_i : Fin ℓ → F[X] ⧸ Ideal.span {Λ_i}) (B : ℤ) :
    srfHybBadSet Λ_u Λ_i g E'_i B = srfBadSet Λ_i g E'_i (B + (Λ_u.natDegree : ℤ)) := by
  rw [srfHybBadSet, srfHybBadSubmodule, coe_srfBadSubmodule]

/-- Membership characterization for `srfHybBadSet`. -/
@[grind =]
theorem mem_srfHybBadSet_iff {ℓ : ℕ} (Λ_u Λ_i g : F[X])
    (E'_i : Fin ℓ → F[X] ⧸ Ideal.span {Λ_i}) (B : ℤ) (φ : F[X] ⧸ Ideal.span {Λ_i}) :
    φ ∈ srfHybBadSet Λ_u Λ_i g E'_i B ↔ ∀ i : Fin ℓ,
      Ideal.Quotient.mk (Ideal.span {Λ_i}) g * φ * E'_i i ∈
        Polynomial.polyModDegLe Λ_i (B + (Λ_u.natDegree : ℤ) + (Λ_i.natDegree : ℤ)) := by
  simp [srfHybBadSet_eq_srfBadSet, mem_srfBadSet_iff, add_assoc]

/-- **Lemma 3.6** (`main.tex:1470-1486`): under Constraint 3.5
(`B + t_u < 0` and `Λ_u.natDegree ≤ t_u`), if `S_E^h = {0}`, then every
solution `(φ, ψ) ∈ srfKeyEqSpace` is a polynomial multiple of `(Λ * g, Λ * f)`. -/
theorem srfKeyEqSpace_subset_span_of_srfHybBadSet_eq_zero [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t_u t_i : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g) (hcop : IsCoprime g (nodalModulus α lam))
    (hc3_hyb : srfParamB (∑ j : ι, lam j) d_f d_g (t_u + t_i) + (t_u : ℤ) < 0)
    {Λ_u Λ_i : F[X]} (hΛum : Λ_u.Monic) (hΛim : Λ_i.Monic)
    (hΛ : Λ_u * Λ_i = srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R)
    (hΛu_deg : Λ_u.natDegree ≤ t_u)
    (E'_i : Fin ℓ → F[X] ⧸ Ideal.span {Λ_i})
    (hE'_i : ∀ i : Fin ℓ, E'_i i = Ideal.Quotient.mk (Ideal.span {Λ_i})
      (srfRowInterp hα lam (R - srfEval α lam ℓ f g) i /
        srfTruthLocator hℓ α lam (srfEval α lam ℓ f g) R))
    (hbad : srfHybBadSet Λ_u Λ_i g E'_i (srfParamB (∑ j : ι, lam j) d_f d_g (t_u + t_i)) = {0}) :
    (srfKeyEqSpace hα lam R d_f d_g (t_u + t_i) : Set (F[X] × (Fin ℓ → F[X]))) ⊆
      {v | ∃ p : F[X], v =
        (p * (srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R * g),
          fun i ↦ p * (srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R * f i))} := by
  classical
  set CWord := srfEval α lam ℓ f g
  set Λ := srfErrorLocator hℓ α lam CWord R
  set Y := srfTruthLocator hℓ α lam CWord R
  set M := nodalModulus α lam
  have hΛ_ne : Λ ≠ 0 := ne_zero_srfErrorLocator hℓ α lam CWord R
  have hY_ne : Y ≠ 0 := ne_zero_srfTruthLocator hℓ α lam CWord R
  have hΛY : Λ * Y = M := srfErrorLocator_mul_srfTruthLocator hℓ α lam CWord R
  have hdeg_sum : Λ.natDegree + Y.natDegree = ∑ j : ι, lam j := by
    rw [← natDegree_mul hΛ_ne hY_ne, hΛY, natDegree_nodalModulus]
  have hΛ_deg : Λ.natDegree = Λ_u.natDegree + Λ_i.natDegree := by
    rw [← hΛ, natDegree_mul hΛum.ne_zero hΛim.ne_zero]
  intro v hv
  have hv' := (mem_srfKeyEqSpace_iff hα lam R d_f d_g (t_u + t_i) v).mp hv
  have hpsi_spec (i : Fin ℓ) :
      let ψ' := (g * v.2 i - f i * v.1) / Y
      Y * ψ' = g * v.2 i - f i * v.1 ∧
        M ∣ (g * v.2 i - f i * v.1) - g * v.1 * srfRowInterp hα lam (R - CWord) i ∧
        Ideal.Quotient.mk (Ideal.span {Λ_i}) g * Ideal.Quotient.mk (Ideal.span {Λ_i}) v.1 *
          E'_i i = Ideal.Quotient.mk (Ideal.span {Λ_i}) ψ' ∧
        (ψ' ≠ 0 → (ψ'.natDegree : ℤ) ≤
          srfParamB (∑ j : ι, lam j) d_f d_g (t_u + t_i) + (Λ.natDegree : ℤ)) := by
    have hEi_dvd : Y ∣ srfRowInterp hα lam (R - CWord) i := by
      dsimp only [Y]; rw [srfRowInterp_sub, srfTruthLocator_comm hℓ α lam CWord R]
      exact srfTruthLocator_dvd_srfRowInterp_sub hℓ hα lam R CWord i
    have hM_dvd : M ∣ (g * v.2 i - f i * v.1) - g * v.1 * srfRowInterp hα lam (R - CWord) i := by
      rw [← Ideal.mem_span_singleton,
        show (g * v.2 i - f i * v.1) - g * v.1 * srfRowInterp hα lam (R - CWord) i =
          g * (v.2 i - v.1 * srfRowInterp hα lam R i) +
            v.1 * (g * srfRowInterp hα lam CWord i - f i) by rw [srfRowInterp_sub]; ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ g (hv'.1 i))
        (Ideal.mul_mem_left _ v.1 (srfRowInterp_srfEval_mul hα lam hcop i))
    have hY_dvd_num : Y ∣ g * v.2 i - f i * v.1 := by
      have hM_sub : Y ∣ (g * v.2 i - f i * v.1) - g * v.1 * srfRowInterp hα lam (R - CWord) i :=
        dvd_trans ⟨Λ, by rw [← hΛY, mul_comm]⟩ hM_dvd
      simpa using dvd_add hM_sub (dvd_mul_of_dvd_right hEi_dvd (g * v.1))
    set ψ' := (g * v.2 i - f i * v.1) / Y
    set qi := srfRowInterp hα lam (R - CWord) i / Y
    have hψ'_mul : Y * ψ' = g * v.2 i - f i * v.1 :=
      EuclideanDomain.mul_div_cancel' hY_ne hY_dvd_num
    have hqi_mul : Y * qi = srfRowInterp hα lam (R - CWord) i :=
      EuclideanDomain.mul_div_cancel' hY_ne hEi_dvd
    have hΛ_dvd : Λ ∣ ψ' - g * v.1 * qi := by
      have hmul_dvd : Y * Λ ∣ Y * (ψ' - g * v.1 * qi) := by
        rw [mul_comm Y Λ, hΛY, mul_sub, hψ'_mul,
          show Y * (g * v.1 * qi) = g * v.1 * (Y * qi) by ring, hqi_mul]
        exact hM_dvd
      exact (mul_dvd_mul_iff_left hY_ne).mp hmul_dvd
    have hΛi_dvd : Λ_i ∣ ψ' - g * v.1 * qi := (hΛ ▸ dvd_mul_left Λ_i Λ_u).trans hΛ_dvd
    refine ⟨hψ'_mul, hM_dvd, ?_, fun hψ0 ↦ ?_⟩
    · rw [hE'_i i, ← map_mul, ← map_mul, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact hΛi_dvd
    · have hnum_ne : g * v.2 i - f i * v.1 ≠ 0 := by rw [← hψ'_mul]; exact mul_ne_zero hY_ne hψ0
      have hdeg_num := natDegree_sub_mul_le hnum_ne hg (hv'.2.2 i) (hf i) hv'.2.1
      rw [← hψ'_mul, natDegree_mul hY_ne hψ0] at hdeg_num
      rw [srfParamB_def]; omega
  have hv1_bad : Ideal.Quotient.mk (Ideal.span {Λ_i}) v.1 ∈
      srfHybBadSet Λ_u Λ_i g E'_i (srfParamB (∑ j : ι, lam j) d_f d_g (t_u + t_i)) := by
    rw [mem_srfHybBadSet_iff]; intro i
    obtain ⟨_, _, hmk_eq, hdeg_le⟩ := hpsi_spec i
    set ψ' := (g * v.2 i - f i * v.1) / Y
    rw [hmk_eq, Polynomial.mem_polyModDegLe_iff]
    by_cases hψ0 : ψ' = 0
    · rw [hψ0, map_zero, Polynomial.quotRem_zero, degree_zero]; split_ifs <;> simp
    · have hψ'_le := hdeg_le hψ0
      have hnot : ¬ (srfParamB (∑ j : ι, lam j) d_f d_g (t_u + t_i) +
          (Λ_u.natDegree : ℤ) + (Λ_i.natDegree : ℤ) < 0) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, Polynomial.quotRem_mk]
      refine (degree_mod_le_self ψ' Λ_i).trans ?_
      rw [degree_eq_natDegree hψ0]
      exact_mod_cast (by omega : ψ'.natDegree ≤
        (srfParamB (∑ j : ι, lam j) d_f d_g (t_u + t_i) +
          (Λ_u.natDegree : ℤ) + (Λ_i.natDegree : ℤ)).toNat)
  rw [hbad, Set.mem_singleton_iff] at hv1_bad
  have hmul_eq : ∀ i : Fin ℓ, v.1 * f i = g * v.2 i := fun i ↦ by
    obtain ⟨hψ'_mul, _, hmk_eq, hdeg_le⟩ := hpsi_spec i
    set ψ' := (g * v.2 i - f i * v.1) / Y
    have hΛi_dvd_ψ' : Λ_i ∣ ψ' := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← hmk_eq, hv1_bad,
        mul_zero, zero_mul]
    have hψ'0 : ψ' = 0 := by
      by_contra hψ0
      have hΛi_le := natDegree_le_of_dvd hΛi_dvd_ψ' hψ0
      have hψ'_le := hdeg_le hψ0
      omega
    have hzero : g * v.2 i - f i * v.1 = 0 := by rw [← hψ'_mul, hψ'0, mul_zero]
    rw [mul_comm v.1 (f i), ← sub_eq_zero.mp hzero]
  obtain ⟨p, hp1, hp2⟩ := exists_mul_eq_of_isReducedTuple hred hmul_eq
  have hΛ_err : Λ = srfErrorLocator hℓ α lam (R - CWord) 0 := by
    rw [← srfErrorLocator_add_left hℓ α lam CWord (R - CWord), add_sub_cancel,
      srfErrorLocator_comm hℓ α lam R CWord]
  have hY_err : Y = srfTruthLocator hℓ α lam (R - CWord) 0 := by
    rw [← srfTruthLocator_add_left hℓ α lam CWord (R - CWord), add_sub_cancel,
      srfTruthLocator_comm hℓ α lam R CWord]
  have hcop_gΛ : IsCoprime (g * g) Λ :=
    let h1 : IsCoprime g Λ := (by rwa [hΛY] : IsCoprime g (Λ * Y)).of_mul_right_left
    h1.mul_left h1
  have hΛ_dvd_pq (i : Fin ℓ) : Λ ∣ p * (srfRowInterp hα lam (R - CWord) i / Y) := by
    obtain ⟨_, hM_dvd, _, _⟩ := hpsi_spec i
    rw [mul_comm (f i) v.1, hmul_eq i, sub_self, zero_sub, dvd_neg, hp1] at hM_dvd
    have hEi_dvd : Y ∣ srfRowInterp hα lam (R - CWord) i := by
      rw [hY_err]; exact srfTruthLocator_dvd_srfRowInterp hℓ hα lam (R - CWord) i
    have hqi_mul :
        Y * (srfRowInterp hα lam (R - CWord) i / Y) = srfRowInterp hα lam (R - CWord) i :=
      EuclideanDomain.mul_div_cancel' hY_ne hEi_dvd
    have hmul_dvd : Y * Λ ∣ Y * (g * g * (p * (srfRowInterp hα lam (R - CWord) i / Y))) := by
      rw [mul_comm Y Λ, hΛY,
        show Y * (g * g * (p * (srfRowInterp hα lam (R - CWord) i / Y))) =
          g * (p * g) * (Y * (srfRowInterp hα lam (R - CWord) i / Y)) by ring, hqi_mul]
      exact hM_dvd
    exact hcop_gΛ.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hY_ne).mp hmul_dvd)
  set Λ₀ := srfErrorLocator hℓ α lam (R - CWord) 0
  have hgcd1 : gcd Λ₀ (Finset.univ.gcd fun i : Fin ℓ ↦
      Polynomial.quotRem Λ₀ (srfErrorQuot hℓ hα lam (R - CWord) i)) = 1 :=
    gcd_srfErrorQuot_eq_one hℓ hα lam (R - CWord)
  have hq_eq (i : Fin ℓ) :
      Polynomial.quotRem Λ₀ (srfErrorQuot hℓ hα lam (R - CWord) i) =
        srfRowInterp hα lam (R - CWord) i / Y := by
    rw [quotRem_srfErrorQuot, hY_err]
  have hdvd_gcd : Λ₀ ∣ Finset.univ.gcd fun i : Fin ℓ ↦
      p * Polynomial.quotRem Λ₀ (srfErrorQuot hℓ hα lam (R - CWord) i) :=
    Finset.dvd_gcd fun i _ ↦ by rw [hq_eq i, ← hΛ_err]; exact hΛ_dvd_pq i
  rw [finset_gcd_mul_left] at hdvd_gcd
  have hΛ_dvd_p : Λ ∣ p := by
    rw [hΛ_err]
    exact (isCoprime_of_gcd_eq_one hgcd1).dvd_of_dvd_mul_right
      (hdvd_gcd.trans (mul_dvd_mul_right (normalize_associated p).dvd _))
  obtain ⟨a, ha⟩ := hΛ_dvd_p
  refine ⟨a, Prod.ext ?_ (funext fun i ↦ ?_)⟩
  · rw [hp1, ha]; ring
  · rw [hp2 i, ha]; ring

end HybridRadiusAndBadSet

/-! ### 4. Hybrid Failure Probability Bounds (`thm:main1hyb`, `thm:main2hyb`, and Example) -/

section HybridFailureBounds

/-- Summed bad-multiplier probability bound for the hybrid bad-multiplier set over nonzero
`φ : F[X] ⧸ Ideal.span {Λ_i}` (`main.tex:1497-1542`). -/
theorem sum_prob_coprimeTupleSet_hybBad_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Λ_u Λ_i g : F[X]} (hΛim : Λ_i.Monic) (hΛis : Λ_i.Splits) (hcop : IsCoprime g Λ_i)
    (B : ℤ) {t_u ℓ : ℕ} (hℓ : 0 < ℓ) (hΛu_deg : Λ_u.natDegree ≤ t_u)
    [Fintype (F[X] ⧸ Ideal.span {Λ_i})] [DecidableEq (F[X] ⧸ Ideal.span {Λ_i})]
    (hfin_cop : (Polynomial.coprimeTupleSet Λ_i 1 ℓ).Finite) :
    ∑ φ ∈ (Finset.univ : Finset (F[X] ⧸ Ideal.span {Λ_i})).filter (· ≠ 0),
        (@MeasureTheory.Measure.uniformOfFinset (Fin ℓ → F[X] ⧸ Ideal.span {Λ_i}) ⊤
            hfin_cop.toFinset).real
          {E'_i | ∀ i : Fin ℓ,
            Ideal.Quotient.mk (Ideal.span {Λ_i}) g * φ * E'_i i ∈
              Polynomial.polyModDegLe Λ_i (B + (Λ_u.natDegree : ℤ) + (Λ_i.natDegree : ℤ))} ≤
      (Fintype.card F : ℝ) ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_u : ℝ))) *
        (Fintype.card F : ℝ) ^ (Λ_i.natDegree : ℝ) *
        ∏ a ∈ Λ_i.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ_i.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := one_lt_card_field_real; have hq_pos : 0 < q := zero_lt_one.trans hq
  have hsum := sum_prob_coprimeTupleSet_bad_le hΛim hΛis hcop (B + (Λ_u.natDegree : ℤ)) hℓ
    hfin_cop
  simp only [add_assoc] at hsum ⊢
  refine hsum.trans ?_
  have hdeg_r : (Λ_u.natDegree : ℝ) ≤ (t_u : ℝ) := by exact_mod_cast hΛu_deg
  have hexp : (ℓ : ℝ) * (((B + (Λ_u.natDegree : ℤ) : ℤ) : ℝ) + 1) ≤
      (ℓ : ℝ) * ((B : ℝ) + (1 + (t_u : ℝ))) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg ℓ)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hq.le hexp) (Real.rpow_nonneg hq_pos.le _))
    (prod_rootRatio_nonneg hℓ hℓ Λ_i)

/-- **Lemma 3.7** (`main.tex:1497-1542`): probability
that `srfHybBadSet Λ_u Λ_i g E'_i B ≠ {0}` over `Polynomial.coprimeTupleSet Λ_i 1 ℓ`. -/
theorem prob_srfHybBadSet_ne_zero_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Λ_u Λ_i g : F[X]} (hΛim : Λ_i.Monic) (hΛis : Λ_i.Splits) (hcop : IsCoprime g Λ_i)
    (B : ℤ) {t_u ℓ : ℕ} (hℓ : 0 < ℓ) (hΛu_deg : Λ_u.natDegree ≤ t_u)
    (hfin_cop : (Polynomial.coprimeTupleSet Λ_i 1 ℓ).Finite) :
    (@MeasureTheory.Measure.uniformOfFinset (Fin ℓ → F[X] ⧸ Ideal.span {Λ_i}) ⊤
        hfin_cop.toFinset).real
      {E'_i | srfHybBadSet Λ_u Λ_i g E'_i B ≠ {0}} ≤
      ((Fintype.card F : ℝ) ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_u : ℝ))) /
        ((Fintype.card F : ℝ) - 1)) *
        (Fintype.card F : ℝ) ^ (Λ_i.natDegree : ℝ) *
        ∏ a ∈ Λ_i.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ_i.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := one_lt_card_field_real; have hq_pos : 0 < q := zero_lt_one.trans hq
  have hp := prob_srfBadSet_ne_zero_model1_le hΛim hΛis hcop (B + (Λ_u.natDegree : ℤ)) hℓ
    hfin_cop
  simp only [srfHybBadSet_eq_srfBadSet]
  refine hp.trans ?_
  have hdeg_r : (Λ_u.natDegree : ℝ) ≤ (t_u : ℝ) := by exact_mod_cast hΛu_deg
  have hexp : (ℓ : ℝ) * (((B + (Λ_u.natDegree : ℤ) : ℤ) : ℝ) + 1) ≤
      (ℓ : ℝ) * ((B : ℝ) + 1 + (t_u : ℝ)) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg ℓ)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq.le hexp)
      card_field_sub_one_pos.le) (Real.rpow_nonneg hq_pos.le _))
    (prod_rootRatio_nonneg hℓ hℓ Λ_i)

private theorem srfDecode_failProb_hybModel1_exact_le
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {d_f d_g t_u t_i : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g) (hcop : IsCoprime g (nodalModulus α lam))
    (hti : (t_i : ℝ) ≤ srfHybTmax (∑ j : ι, lam j) d_f d_g t_u ℓ)
    {Λ_u Λ_i : F[X]} (hcop_ui : IsCoprime Λ_u Λ_i) (hΛum : Λ_u.Monic) (hΛim : Λ_i.Monic)
    (hΛd : Λ_u * Λ_i ∣ nodalModulus α lam)
    (hΛu_deg : Λ_u.natDegree ≤ t_u) (hΛi_deg : Λ_i.natDegree ≤ t_i)
    {eps : SrfWord F α lam ℓ}
    (heps : ∀ j : ι, X - C (α j) ∣ Λ_u →
      Polynomial.vecTruncVal hℓ (α j) (lam j) (eps j) = lam j - Λ_u.rootMultiplicity (α j))
    (hfin₁ : (srfHybModel1Set hℓ α lam Λ_u Λ_i eps).Finite) :
    let C := srfEval α lam ℓ f g
    let B := srfParamB (∑ j : ι, lam j) d_f d_g (t_u + t_i)
    (@MeasureTheory.Measure.uniformOfFinset (SrfWord F α lam ℓ) ⊤ hfin₁.toFinset).real
        {E | ∀ ψ' φ', srfDecode hα lam (C + E) d_f d_g (t_u + t_i) = some (ψ', φ') →
          srfEval α lam ℓ ψ' φ' ≠ C} ≤
      ((Fintype.card F : ℝ) ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_u : ℝ))) /
        ((Fintype.card F : ℝ) - 1)) * (Fintype.card F : ℝ) ^ (Λ_i.natDegree : ℝ) *
        ∏ a ∈ Λ_i.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ_i.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
  intro C B
  classical
  have hc3_hyb : B + (t_u : ℤ) < 0 := srfParamB_add_lt_zero_of_le_srfHybTmax hℓ hti
  have hΛis : Λ_i.Splits := splits_of_dvd_nodal ((dvd_mul_left Λ_i Λ_u).trans hΛd)
  have hcop_Λi : IsCoprime g Λ_i :=
    let ⟨_, hk⟩ := (dvd_mul_left Λ_i Λ_u).trans hΛd; (hk ▸ hcop).of_mul_right_left
  have hfin_cop := coprimeTupleSet_finite (F := F) (η := (1 : F[X])) hΛim.ne_zero ℓ
  let FailSet : Set (SrfWord F α lam ℓ) :=
    {E | ∀ ψ' φ', srfDecode hα lam (C + E) d_f d_g (t_u + t_i) = some (ψ', φ') →
      srfEval α lam ℓ ψ' φ' ≠ C}
  let Bad : Set (Fin ℓ → F[X] ⧸ Ideal.span {Λ_i}) := {E'_i | srfHybBadSet Λ_u Λ_i g E'_i B ≠ {0}}
  let BadMapSet : Set (SrfWord F α lam ℓ) := srfHybModel1QuotMap hα lam Λ_u Λ_i ⁻¹' Bad
  have hsub : srfHybModel1Set hℓ α lam Λ_u Λ_i eps ∩ FailSet ⊆
      srfHybModel1Set hℓ α lam Λ_u Λ_i eps ∩ BadMapSet := by
    rintro E ⟨hE_mod, hE_fail⟩; refine ⟨hE_mod, fun hbad ↦ ?_⟩
    have hloc_E := ((mem_srfHybModel1Set_iff_srfErrorLocator_eq hℓ hα lam hcop_ui hΛum hΛim hΛd
      heps E).mp hE_mod).1
    have hloc_C : Λ_u * Λ_i = srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) (C + E) := by
      change Λ_u * Λ_i = srfErrorLocator hℓ α lam C (C + E)
      rw [srfErrorLocator_comm, srfErrorLocator_add_left, hloc_E]
    have hdist : srfDist hℓ α lam C (C + E) ≤ t_u + t_i := by
      rw [srfDist_def]; dsimp only [C]; rw [← hloc_C, natDegree_mul hΛum.ne_zero hΛim.ne_zero]
      exact Nat.add_le_add hΛu_deg hΛi_deg
    have hY : srfTruthLocator hℓ α lam C (C + E) = nodalModulus α lam / (Λ_u * Λ_i) := by
      rw [← nodal_div_srfErrorLocator hℓ α lam C (C + E)]; dsimp only [C]; rw [← hloc_C]
    have hE' (i : Fin ℓ) : srfHybModel1QuotMap hα lam Λ_u Λ_i E i =
        Ideal.Quotient.mk (Ideal.span {Λ_i}) (srfRowInterp hα lam ((C + E) - C) i /
          srfTruthLocator hℓ α lam C (C + E)) := by
      rw [srfHybModel1QuotMap_apply, add_sub_cancel_left, hY]
    have hsub_span := srfKeyEqSpace_subset_span_of_srfHybBadSet_eq_zero hℓ hα lam (C + E) hf hg
      hred hcop hc3_hyb hΛum hΛim hloc_C hΛu_deg (srfHybModel1QuotMap hα lam Λ_u Λ_i E) hE' hbad
    obtain ⟨ψ', φ', hdec, _, heval⟩ :=
      srfDecode_eq_some_of_subset_span hℓ hα lam (C + E) hf hg hred hcop hdist hsub_span
    exact hE_fail ψ' φ' hdec heval
  have hbij := bijOn_srfHybModel1QuotMap hℓ hα lam hcop_ui hΛum hΛim hΛd heps
  have hcard_bad : (srfHybModel1Set hℓ α lam Λ_u Λ_i eps ∩ BadMapSet).ncard =
      (Polynomial.coprimeTupleSet Λ_i 1 ℓ ∩ Bad).ncard :=
    Set.BijOn.ncard_eq ⟨fun x hx ↦ ⟨hbij.mapsTo hx.1, hx.2⟩, hbij.injOn.mono Set.inter_subset_left,
      fun y ⟨hy_t, hy_u⟩ ↦ let ⟨x, hx_s, hx_eq⟩ := hbij.surjOn hy_t
        ⟨x, ⟨hx_s, by simpa [BadMapSet, hx_eq] using hy_u⟩, hx_eq⟩⟩
  have hcard_le : (srfHybModel1Set hℓ α lam Λ_u Λ_i eps ∩ FailSet).ncard ≤
      (Polynomial.coprimeTupleSet Λ_i 1 ℓ ∩ Bad).ncard :=
    hcard_bad ▸ Set.ncard_le_ncard hsub (hfin₁.inter_of_left _)
  rw [uniformOfFinset_real_eq_ncard_div hfin₁]
  calc ((srfHybModel1Set hℓ α lam Λ_u Λ_i eps ∩ FailSet).ncard : ℝ) /
        ((srfHybModel1Set hℓ α lam Λ_u Λ_i eps).ncard : ℝ)
      ≤ ((Polynomial.coprimeTupleSet Λ_i 1 ℓ ∩ Bad).ncard : ℝ) /
          ((Polynomial.coprimeTupleSet Λ_i 1 ℓ).ncard : ℝ) := by
        rw [ncard_srfHybModel1Set hℓ hα lam hcop_ui hΛum hΛim hΛd heps]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
    _ = (@MeasureTheory.Measure.uniformOfFinset (Fin ℓ → F[X] ⧸ Ideal.span {Λ_i}) ⊤
          hfin_cop.toFinset).real Bad := (uniformOfFinset_real_eq_ncard_div hfin_cop Bad).symm
    _ ≤ _ := prob_srfHybBadSet_ne_zero_le hΛim hΛis hcop_Λi B hℓ hΛu_deg hfin_cop

/-- **Theorem 3.2** (`main.tex:1407-1423, 1545-1569`): decoding failure
probability upper bound for `srfDecode` under Hybrid Error Model 1. -/
theorem srfDecode_failProb_hybModel1_le
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {d_f d_g t_u t_i : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g) (hcop : IsCoprime g (nodalModulus α lam))
    (hti : (t_i : ℝ) ≤ srfHybTmax (∑ j : ι, lam j) d_f d_g t_u ℓ)
    {Λ_u Λ_i : F[X]} (hcop_ui : IsCoprime Λ_u Λ_i) (hΛum : Λ_u.Monic) (hΛim : Λ_i.Monic)
    (hΛd : Λ_u * Λ_i ∣ nodalModulus α lam)
    (hΛu_deg : Λ_u.natDegree ≤ t_u) (hΛi_deg : Λ_i.natDegree ≤ t_i)
    {eps : SrfWord F α lam ℓ}
    (heps : ∀ j : ι, X - C (α j) ∣ Λ_u →
      Polynomial.vecTruncVal hℓ (α j) (lam j) (eps j) = lam j - Λ_u.rootMultiplicity (α j))
    (hfin₁ : (srfHybModel1Set hℓ α lam Λ_u Λ_i eps).Finite) :
    let C := srfEval α lam ℓ f g
    (@MeasureTheory.Measure.uniformOfFinset (SrfWord F α lam ℓ) ⊤ hfin₁.toFinset).real
        {E | ∀ ψ' φ', srfDecode hα lam (C + E) d_f d_g (t_u + t_i) = some (ψ', φ') →
          srfEval α lam ℓ ψ' φ' ≠ C} ≤
      ((Fintype.card F : ℝ) ^
          (-(((ℓ : ℝ) + 1) * (srfHybTmax (∑ j : ι, lam j) d_f d_g t_u ℓ - (t_i : ℝ)))) /
        ((Fintype.card F : ℝ) - 1)) *
        ∏ a ∈ Λ_i.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ_i.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := one_lt_card_field_real; have hq_pos : 0 < q := zero_lt_one.trans hq
  have hdeg_rpow : q ^ (Λ_i.natDegree : ℝ) ≤ q ^ (t_i : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by exact_mod_cast hΛi_deg)
  refine (srfDecode_failProb_hybModel1_exact_le hℓ hα lam hf hg hred hcop hti hcop_ui hΛum hΛim
    hΛd hΛu_deg hΛi_deg heps hfin₁).trans ?_
  calc ((q ^ ((ℓ : ℝ) * ((srfParamB (∑ j : ι, lam j) d_f d_g (t_u + t_i) : ℝ) + 1 + (t_u : ℝ))) /
          (q - 1)) * q ^ (Λ_i.natDegree : ℝ)) *
          ∏ a ∈ Λ_i.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ_i.rootMultiplicity a)) / (1 - 1 / q ^ ℓ)
      ≤ ((q ^ ((ℓ : ℝ) * ((srfParamB (∑ j : ι, lam j) d_f d_g (t_u + t_i) : ℝ) + 1 + (t_u : ℝ))) /
          (q - 1)) * q ^ (t_i : ℝ)) *
          ∏ a ∈ Λ_i.roots.toFinset,
            (1 - 1 / q ^ (ℓ + Λ_i.rootMultiplicity a)) / (1 - 1 / q ^ ℓ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg_rpow
          (div_nonneg (Real.rpow_nonneg hq_pos.le _) card_field_sub_one_pos.le))
          (prod_rootRatio_nonneg hℓ hℓ Λ_i)
    _ = _ := by rw [div_mul_eq_mul_div, rpow_hybParamB_mul_rpow_eq hq_pos]

/-- **Theorem 3.3** (`main.tex:1424-1441, 1572-1637`): decoding failure
probability upper bound for `srfDecode` under Hybrid Error Model 2. -/
theorem srfDecode_failProb_hybModel2_le
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {d_f d_g t_u t_i : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g) (hcop : IsCoprime g (nodalModulus α lam))
    (hti : (t_i : ℝ) ≤ srfHybTmax (∑ j : ι, lam j) d_f d_g t_u ℓ)
    {Λ_u Λ_mi : F[X]} (hcop_ui : IsCoprime Λ_u Λ_mi) (hΛum : Λ_u.Monic) (hΛmi_m : Λ_mi.Monic)
    (hΛmd : Λ_u * Λ_mi ∣ nodalModulus α lam)
    (hΛu_deg : Λ_u.natDegree ≤ t_u) (hΛmi_deg : Λ_mi.natDegree ≤ t_i)
    {eps : SrfWord F α lam ℓ}
    (heps : ∀ j : ι, X - C (α j) ∣ Λ_u →
      Polynomial.vecTruncVal hℓ (α j) (lam j) (eps j) = lam j - Λ_u.rootMultiplicity (α j))
    (hfin₂ : (srfHybModel2Set hℓ α lam Λ_u Λ_mi eps).Finite) :
    let C := srfEval α lam ℓ f g
    (@MeasureTheory.Measure.uniformOfFinset (SrfWord F α lam ℓ) ⊤ hfin₂.toFinset).real
        {E | ∀ ψ' φ', srfDecode hα lam (C + E) d_f d_g (t_u + t_i) = some (ψ', φ') →
          srfEval α lam ℓ ψ' φ' ≠ C} ≤
      ((Fintype.card F : ℝ) ^
          (-(((ℓ : ℝ) + 1) * (srfHybTmax (∑ j : ι, lam j) d_f d_g t_u ℓ - (t_i : ℝ)))) /
        ((Fintype.card F : ℝ) - 1)) *
        ∏ a ∈ Λ_mi.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ_mi.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + 1)) := by
  intro C
  classical
  let q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := one_lt_card_field_real; have hq_pos : 0 < q := zero_lt_one.trans hq
  have hqm1_pos : (0 : ℝ) < q - 1 := card_field_sub_one_pos
  have hΛmi_splits : Λ_mi.Splits := splits_of_dvd_nodal ((dvd_mul_left Λ_mi Λ_u).trans hΛmd)
  let FailSet : Set (SrfWord F α lam ℓ) :=
    {E | ∀ ψ' φ', srfDecode hα lam (C + E) d_f d_g (t_u + t_i) = some (ψ', φ') →
      srfEval α lam ℓ ψ' φ' ≠ C}
  let D := (Polynomial.finite_monicDvd hΛmi_m.ne_zero).toFinset
  have hcard₂ : ((srfHybModel2Set hℓ α lam Λ_u Λ_mi eps).ncard : ℝ) =
      q ^ (ℓ * Λ_mi.natDegree) := by
    rw [ncard_srfHybModel2Set hℓ hα lam hcop_ui hΛmi_m ((dvd_mul_left Λ_mi Λ_u).trans hΛmd) eps]
    push_cast; rfl
  have hdisj : (D : Set F[X]).PairwiseDisjoint
      (fun Λ_i ↦ srfHybModel1Set hℓ α lam Λ_u Λ_i eps ∩ FailSet) := fun Λ₁ h₁ Λ₂ h₂ hne ↦ by
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, D] at h₁ h₂
    exact (disjoint_srfHybModel1Set hℓ hα lam hΛum (isCoprime_of_dvd_right hcop_ui h₁.2) h₁.1
      ((mul_dvd_mul_left Λ_u h₁.2).trans hΛmd) (isCoprime_of_dvd_right hcop_ui h₂.2) h₂.1
      ((mul_dvd_mul_left Λ_u h₂.2).trans hΛmd) heps hne).mono
      Set.inter_subset_left Set.inter_subset_left
  have hcard_sum : (srfHybModel2Set hℓ α lam Λ_u Λ_mi eps ∩ FailSet).ncard =
      ∑ Λ_i ∈ D, (srfHybModel1Set hℓ α lam Λ_u Λ_i eps ∩ FailSet).ncard := by
    rw [srfHybModel2Set_eq_biUnion hℓ hα lam hcop_ui hΛum hΛmi_m hΛmd heps, Set.iUnion₂_inter]
    exact ncard_biUnion_finset hdisj fun Λ_i _ ↦
      (srfHybModel1Set_finite hℓ α lam Λ_u Λ_i eps).inter_of_left _
  let B := srfParamB (∑ j : ι, lam j) d_f d_g (t_u + t_i)
  have hterm_le : ∀ Λ_i ∈ D, ((srfHybModel1Set hℓ α lam Λ_u Λ_i eps ∩ FailSet).ncard : ℝ) /
      q ^ (ℓ * Λ_mi.natDegree) ≤
      (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_u : ℝ))) / ((q - 1) * q ^ (ℓ * Λ_mi.natDegree))) *
        (q ^ ((ℓ + 1) * Λ_i.natDegree) *
          ∏ a ∈ Λ_i.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ_i.rootMultiplicity a))) := fun Λ_i hΛi ↦ by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, D] at hΛi
    have hcop_i : IsCoprime Λ_u Λ_i := isCoprime_of_dvd_right hcop_ui hΛi.2
    have hΛd : Λ_u * Λ_i ∣ nodalModulus α lam := (mul_dvd_mul_left Λ_u hΛi.2).trans hΛmd
    have hfin₁ := srfHybModel1Set_finite hℓ α lam Λ_u Λ_i eps
    have hcard₁_pos : 0 < ((srfHybModel1Set hℓ α lam Λ_u Λ_i eps).ncard : ℝ) := by
      exact_mod_cast (srfHybModel1Set_nonempty hℓ hα lam hcop_i hΛum hΛi.1 hΛd heps).ncard_pos
        hfin₁
    have hcard₁ : ((srfHybModel1Set hℓ α lam Λ_u Λ_i eps).ncard : ℝ) =
        q ^ (ℓ * Λ_i.natDegree) * ∏ _a ∈ Λ_i.roots.toFinset, (1 - 1 / q ^ ℓ) := by
      rw [ncard_srfHybModel1Set hℓ hα lam hcop_i hΛum hΛi.1 hΛd heps]
      simpa only [EuclideanDomain.div_one] using real_ncard_coprimeTupleSet_divisor ℓ hΛi.1
        (hΛmi_splits.of_dvd hΛmi_m.ne_zero hΛi.2) monic_one (one_dvd Λ_i)
    have hexact := srfDecode_failProb_hybModel1_exact_le hℓ hα lam hf hg hred hcop hti hcop_i
      hΛum hΛi.1 hΛd hΛu_deg ((natDegree_le_of_dvd hΛi.2 hΛmi_m.ne_zero).trans hΛmi_deg) heps
      hfin₁
    dsimp only at hexact; rw [uniformOfFinset_real_eq_ncard_div hfin₁ FailSet] at hexact
    have hμ_rel : ((srfHybModel1Set hℓ α lam Λ_u Λ_i eps ∩ FailSet).ncard : ℝ) /
          q ^ (ℓ * Λ_mi.natDegree) =
        ((srfHybModel1Set hℓ α lam Λ_u Λ_i eps).ncard : ℝ) / q ^ (ℓ * Λ_mi.natDegree) *
          (((srfHybModel1Set hℓ α lam Λ_u Λ_i eps ∩ FailSet).ncard : ℝ) /
            ((srfHybModel1Set hℓ α lam Λ_u Λ_i eps).ncard : ℝ)) := by
      field_simp [hcard₁_pos.ne']
    have hprod_ne : (∏ _a ∈ Λ_i.roots.toFinset, (1 - 1 / q ^ ℓ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (one_sub_one_div_pow_pos hq hℓ).ne'
    have hprod_div : (∏ _a ∈ Λ_i.roots.toFinset, (1 - 1 / q ^ ℓ)) *
          (∏ a ∈ Λ_i.roots.toFinset,
            (1 - 1 / q ^ (ℓ + Λ_i.rootMultiplicity a)) / (1 - 1 / q ^ ℓ)) =
        ∏ a ∈ Λ_i.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ_i.rootMultiplicity a)) := by
      rw [Finset.prod_div_distrib]; exact mul_div_cancel₀ _ hprod_ne
    calc ((srfHybModel1Set hℓ α lam Λ_u Λ_i eps ∩ FailSet).ncard : ℝ) / q ^ (ℓ * Λ_mi.natDegree)
        ≤ ((srfHybModel1Set hℓ α lam Λ_u Λ_i eps).ncard : ℝ) / q ^ (ℓ * Λ_mi.natDegree) *
            (((q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_u : ℝ))) / (q - 1)) * q ^ (Λ_i.natDegree : ℝ)) *
              ∏ a ∈ Λ_i.roots.toFinset,
                (1 - 1 / q ^ (ℓ + Λ_i.rootMultiplicity a)) / (1 - 1 / q ^ ℓ)) := by
          rw [hμ_rel]
          exact mul_le_mul_of_nonneg_left hexact (div_nonneg hcard₁_pos.le (by positivity))
      _ = (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_u : ℝ))) / ((q - 1) * q ^ (ℓ * Λ_mi.natDegree))) *
            ((q ^ (ℓ * Λ_i.natDegree) * q ^ (Λ_i.natDegree : ℝ)) *
              ((∏ _a ∈ Λ_i.roots.toFinset, (1 - 1 / q ^ ℓ)) *
                ∏ a ∈ Λ_i.roots.toFinset,
                  (1 - 1 / q ^ (ℓ + Λ_i.rootMultiplicity a)) / (1 - 1 / q ^ ℓ))) := by
          rw [hcard₁, ← div_div]; ring
      _ = _ := by
          rw [hprod_div, Real.rpow_natCast q Λ_i.natDegree, ← pow_add,
            show ℓ * Λ_i.natDegree + Λ_i.natDegree = (ℓ + 1) * Λ_i.natDegree by ring]
  have hconst_nonneg :
      0 ≤ q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_u : ℝ))) / ((q - 1) * q ^ (ℓ * Λ_mi.natDegree)) :=
    div_nonneg (Real.rpow_nonneg hq_pos.le _) (mul_nonneg hqm1_pos.le (by positivity))
  have hdeg_rpow : q ^ (Λ_mi.natDegree : ℝ) ≤ q ^ (t_i : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by exact_mod_cast hΛmi_deg)
  have hpow_div : q ^ ((ℓ + 1) * Λ_mi.natDegree) / q ^ (ℓ * Λ_mi.natDegree) =
      q ^ (Λ_mi.natDegree : ℝ) := by
    rw [Real.rpow_natCast, show (ℓ + 1) * Λ_mi.natDegree = ℓ * Λ_mi.natDegree + Λ_mi.natDegree by
      ring, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hq_pos.ne')]
  rw [uniformOfFinset_real_eq_ncard_div hfin₂, hcard₂, hcard_sum, Nat.cast_sum, Finset.sum_div]
  calc ∑ Λ_i ∈ D, ((srfHybModel1Set hℓ α lam Λ_u Λ_i eps ∩ FailSet).ncard : ℝ) /
          q ^ (ℓ * Λ_mi.natDegree)
      ≤ ∑ Λ_i ∈ D, (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_u : ℝ))) /
            ((q - 1) * q ^ (ℓ * Λ_mi.natDegree))) *
          (q ^ ((ℓ + 1) * Λ_i.natDegree) *
            ∏ a ∈ Λ_i.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ_i.rootMultiplicity a))) :=
        Finset.sum_le_sum hterm_le
    _ = (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_u : ℝ))) / ((q - 1) * q ^ (ℓ * Λ_mi.natDegree))) *
          ∑ Λ_i ∈ D, q ^ ((ℓ + 1) * Λ_i.natDegree) *
            ∏ a ∈ Λ_i.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ_i.rootMultiplicity a)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_u : ℝ))) / ((q - 1) * q ^ (ℓ * Λ_mi.natDegree))) *
          (q ^ ((ℓ + 1) * Λ_mi.natDegree) * ∏ a ∈ Λ_mi.roots.toFinset,
            (1 - 1 / q ^ (ℓ + Λ_mi.rootMultiplicity a)) / (1 - 1 / q ^ (ℓ + 1))) :=
        mul_le_mul_of_nonneg_left
          (sum_monicDivisors_model2_weight_le hΛmi_m hΛmi_splits hℓ) hconst_nonneg
    _ = ((q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_u : ℝ))) / (q - 1)) * q ^ (Λ_mi.natDegree : ℝ)) *
          ∏ a ∈ Λ_mi.roots.toFinset,
            (1 - 1 / q ^ (ℓ + Λ_mi.rootMultiplicity a)) / (1 - 1 / q ^ (ℓ + 1)) := by
        rw [← hpow_div, ← div_div]; ring
    _ ≤ ((q ^ ((ℓ : ℝ) * ((B : ℝ) + 1 + (t_u : ℝ))) / (q - 1)) * q ^ (t_i : ℝ)) *
          ∏ a ∈ Λ_mi.roots.toFinset,
            (1 - 1 / q ^ (ℓ + Λ_mi.rootMultiplicity a)) / (1 - 1 / q ^ (ℓ + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg_rpow
          (div_nonneg (Real.rpow_nonneg hq_pos.le _) hqm1_pos.le))
          (prod_rootRatio_nonneg hℓ (Nat.add_pos_left hℓ 1) Λ_mi)
    _ = _ := by rw [div_mul_eq_mul_div, rpow_hybParamB_mul_rpow_eq hq_pos]

/-- **Example 3.4** (`main.tex:1443-1452`): numerical parameters for
`L - d_f - d_g + 1 = 200`, `ℓ = 4`, `t_u = 50`, `t_i = 74`, verifying `srfTmax = 160`,
`srfHybTmax = 80`, `(74 : ℝ) ≤ srfHybTmax`, target exponent `-31`, and correcting the prose
arithmetic typo `t = 134` to `t_u + t_i = 124 ≠ 134`. -/
theorem hybrid_example_parameters {L d_f d_g : ℕ}
    (hL : (L : ℝ) - (d_f : ℝ) - (d_g : ℝ) + 1 = 200) :
    srfTmax L d_f d_g 4 = 160 ∧ srfHybTmax L d_f d_g 50 4 = 80 ∧
      (74 : ℝ) ≤ srfHybTmax L d_f d_g 50 4 ∧
      ((50 + 74 : ℕ) = 124 ∧ (50 + 74 : ℕ) ≠ 134) ∧
      -(((4 : ℝ) + 1) * (srfHybTmax L d_f d_g 50 4 - 74)) = -30 ∧
      ∀ q : ℝ, 0 < q →
        q ^ (-(((4 : ℝ) + 1) * (srfHybTmax L d_f d_g 50 4 - 74))) / q = q ^ (-31 : ℝ) := by
  have htmax : srfTmax L d_f d_g 4 = 160 := by rw [srfTmax_def, hL]; norm_num
  have hhyb : srfHybTmax L d_f d_g 50 4 = 80 := by rw [srfHybTmax_def, hL]; norm_num
  have hexp : -(((4 : ℝ) + 1) * (80 - 74)) = (-30 : ℝ) := by norm_num
  refine ⟨htmax, hhyb, by linarith, ⟨by decide, by decide⟩, by rw [hhyb, hexp], fun q hq ↦ ?_⟩
  rw [hhyb, hexp, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hq]; norm_num

/-- Joint intended-domain non-vacuity witness for Theorems 2.8, 2.9, 3.2, and 3.3 over `ZMod 5`
with `ι = Fin 5`, `lam _ = 3` (`L = 15`), `ℓ = 2`, `d_f = 2`, `d_g = 3`, irreducible denominator
`g = X ^ 2 + 2`, `t_u = 2`, `t_i = 4`, total distance `6 > 5 = ⌊(L - d_f - d_g + 1) / 2⌋`,
nonempty Error Models 1–2 and Hybrid Models 1–2, and Theorem 3.2 failure bound `< 1`. -/
theorem srf_decoding_joint_nonvacuous :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let α : Fin 5 → ZMod 5 := fun j ↦ (j.1 : ZMod 5)
    let lam : Fin 5 → ℕ := fun _ ↦ 3
    let f : Fin 2 → (ZMod 5)[X] := fun _ ↦ 1
    let g : (ZMod 5)[X] := X ^ 2 + C 2
    let Λ_u : (ZMod 5)[X] := X ^ 2
    let Λ_i : (ZMod 5)[X] := (X - C 1) * (X - C 2) ^ 3
    let eps : SrfWord (ZMod 5) α lam 2 := fun j ↦
      if j = 0 then (fun _ ↦ Ideal.Quotient.mk _ X) else 0
    have hℓ : 0 < (2 : ℕ) := by decide
    Function.Injective α ∧
      (∀ i : Fin 2, (f i).degree < ((2 : ℕ) : WithBot ℕ)) ∧
      g.degree < ((3 : ℕ) : WithBot ℕ) ∧
      IsReducedTuple f g ∧
      IsCoprime g (nodalModulus α lam) ∧
      ((6 : ℝ) ≤ srfTmax (∑ j : Fin 5, lam j) 2 3 2) ∧
      ((4 : ℝ) ≤ srfHybTmax (∑ j : Fin 5, lam j) 2 3 2 2) ∧
      ((∑ j : Fin 5, lam j - 2 - 3 + 1) / 2 < 2 + 4) ∧
      IsCoprime Λ_u Λ_i ∧ Λ_u.Monic ∧ Λ_i.Monic ∧
      Λ_u * Λ_i ∣ nodalModulus α lam ∧
      Λ_u.natDegree ≤ 2 ∧ Λ_i.natDegree ≤ 4 ∧ (Λ_u * Λ_i).natDegree ≤ 6 ∧
      (∀ j : Fin 5, X - C (α j) ∣ Λ_u →
        Polynomial.vecTruncVal hℓ (α j) (lam j) (eps j) = lam j - Λ_u.rootMultiplicity (α j)) ∧
      (srfErrModel1Set hℓ α lam (Λ_u * Λ_i)).Nonempty ∧
      (srfErrModel2Set hℓ α lam (Λ_u * Λ_i)).Nonempty ∧
      (srfHybModel1Set hℓ α lam Λ_u Λ_i eps).Nonempty ∧
      (srfHybModel2Set hℓ α lam Λ_u Λ_i eps).Nonempty ∧
      (((Fintype.card (ZMod 5) : ℝ) ^
            (-(((2 : ℝ) + 1) * (srfHybTmax (∑ j : Fin 5, lam j) 2 3 2 2 - (4 : ℝ)))) /
          ((Fintype.card (ZMod 5) : ℝ) - 1)) *
        ∏ a ∈ Λ_i.roots.toFinset,
          (1 - 1 / (Fintype.card (ZMod 5) : ℝ) ^ (2 + Λ_i.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card (ZMod 5) : ℝ) ^ 2)) < 1 := by
  intro _ α lam f g Λ_u Λ_i eps hℓ
  have hα : Function.Injective α := by
    intro a b hab; fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hg_deg_eq : g.degree = 2 := by
    dsimp only [g]
    have hlt : (C (2 : ZMod 5)).degree < (X ^ 2 : (ZMod 5)[X]).degree := by
      rw [degree_C (by decide : (2 : ZMod 5) ≠ 0), degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by decide)
    rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
    rfl
  have hg_ne : g ≠ 0 :=
    fun h0 ↦ by rw [h0, degree_zero] at hg_deg_eq; exact absurd hg_deg_eq (by decide)
  have hf_deg : ∀ i : Fin 2, (f i).degree < ((2 : ℕ) : WithBot ℕ) := fun _ ↦ by
    dsimp only [f]; rw [degree_one]; exact WithBot.coe_lt_coe.mpr (by decide)
  have hg_deg : g.degree < ((3 : ℕ) : WithBot ℕ) := by
    rw [hg_deg_eq]; exact WithBot.coe_lt_coe.mpr (by decide)
  have hred : IsReducedTuple f g :=
    (isReducedTuple_def f g).mpr ⟨hg_ne, fun _ _ hp ↦ isUnit_of_dvd_one (hp 0)⟩
  have hcop_g : IsCoprime g (nodalModulus α lam) := by
    rw [nodalModulus_def]
    refine IsCoprime.prod_right fun j _ ↦ IsCoprime.pow_right ?_
    refine ((irreducible_X_sub_C (α j)).coprime_iff_not_dvd.mpr fun h ↦ ?_).symm
    have hr := dvd_iff_isRoot.mp h
    simp only [g, IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at hr
    fin_cases j <;> revert hr <;> simp only [α] <;> decide
  have hL : ∑ j : Fin 5, lam j = 15 := by decide
  have htmax : srfTmax (∑ j : Fin 5, lam j) 2 3 2 = 22 / 3 := by
    rw [srfTmax_def, hL]; norm_num
  have hhyb_tmax : srfHybTmax (∑ j : Fin 5, lam j) 2 3 2 2 = 14 / 3 := by
    rw [srfHybTmax_def, hL]; norm_num
  have hΛu_eq : Λ_u = (X - C (0 : ZMod 5)) ^ 2 := by simp [Λ_u]
  have hcop01 : IsCoprime (X - C (0 : ZMod 5)) (X - C 1) :=
    (irreducible_X_sub_C (0 : ZMod 5)).coprime_iff_not_dvd.mpr fun h ↦ by
      have hr := dvd_iff_isRoot.mp h
      simp only [IsRoot.def, eval_sub, eval_X, eval_C] at hr
      revert hr; decide
  have hcop02 : IsCoprime (X - C (0 : ZMod 5)) (X - C 2) :=
    (irreducible_X_sub_C (0 : ZMod 5)).coprime_iff_not_dvd.mpr fun h ↦ by
      have hr := dvd_iff_isRoot.mp h
      simp only [IsRoot.def, eval_sub, eval_X, eval_C] at hr
      revert hr; decide
  have hcop_ui : IsCoprime Λ_u Λ_i := by
    rw [hΛu_eq]; exact (hcop01.pow_left).mul_right ((hcop02.pow_left).pow_right)
  have hΛum : Λ_u.Monic := by rw [hΛu_eq]; exact (monic_X_sub_C _).pow 2
  have hΛim : Λ_i.Monic := (monic_X_sub_C 1).mul ((monic_X_sub_C 2).pow 3)
  have hΛd : Λ_u * Λ_i ∣ nodalModulus α lam := by
    rw [nodalModulus_def, hΛu_eq]
    have h0 : (X - C (0 : ZMod 5)) ^ 2 ∣ ∏ j : Fin 5, (X - C (α j)) ^ lam j :=
      (pow_dvd_pow _ (by decide : 2 ≤ 3)).trans (by
        simpa only [α, lam, Fin.val_zero, Nat.cast_zero] using
          Finset.dvd_prod_of_mem (fun j ↦ (X - C (α j)) ^ lam j) (Finset.mem_univ (0 : Fin 5)))
    have h1 : X - C (1 : ZMod 5) ∣ ∏ j : Fin 5, (X - C (α j)) ^ lam j :=
      (dvd_pow_self (X - C (1 : ZMod 5)) (by decide : 3 ≠ 0)).trans (by
        simpa only [α, lam, Fin.val_one, Nat.cast_one] using
          Finset.dvd_prod_of_mem (fun j ↦ (X - C (α j)) ^ lam j) (Finset.mem_univ (1 : Fin 5)))
    have h2 : (X - C (2 : ZMod 5)) ^ 3 ∣ ∏ j : Fin 5, (X - C (α j)) ^ lam j := by
      simpa only [α, lam, Fin.val_two, Nat.cast_ofNat] using
        Finset.dvd_prod_of_mem (fun j ↦ (X - C (α j)) ^ lam j) (Finset.mem_univ (2 : Fin 5))
    have hcop_12 : IsCoprime (X - C (1 : ZMod 5)) ((X - C 2) ^ 3) :=
      ((irreducible_X_sub_C (1 : ZMod 5)).coprime_iff_not_dvd.mpr fun h ↦ by
        have hr := dvd_iff_isRoot.mp h
        simp only [IsRoot.def, eval_sub, eval_X, eval_C] at hr
        revert hr; decide).pow_right
    exact (hΛu_eq ▸ hcop_ui).mul_dvd h0 (hcop_12.mul_dvd h1 h2)
  have hΛu_deg : Λ_u.natDegree ≤ 2 := by rw [hΛu_eq, natDegree_pow, natDegree_X_sub_C]
  have hΛi_deg : Λ_i.natDegree ≤ 4 := by
    dsimp only [Λ_i]
    rw [natDegree_mul (X_sub_C_ne_zero 1) ((monic_X_sub_C 2).pow 3).ne_zero, natDegree_X_sub_C,
      natDegree_pow, natDegree_X_sub_C]
  have hΛ_deg : (Λ_u * Λ_i).natDegree ≤ 6 :=
    (natDegree_mul_le).trans (Nat.add_le_add hΛu_deg hΛi_deg)
  have heps : ∀ j : Fin 5, X - C (α j) ∣ Λ_u →
      Polynomial.vecTruncVal hℓ (α j) (lam j) (eps j) = lam j - Λ_u.rootMultiplicity (α j) := by
    intro j hj
    have hj0 : j = 0 := by
      have hr := dvd_iff_isRoot.mp hj
      simp only [Λ_u, IsRoot.def, eval_pow, eval_X, pow_eq_zero_iff (by decide : 2 ≠ 0)] at hr
      fin_cases j
      · rfl
      · exfalso; revert hr; simp only [α]; decide
      · exfalso; revert hr; simp only [α]; decide
      · exfalso; revert hr; simp only [α]; decide
      · exfalso; revert hr; simp only [α]; decide
    subst hj0
    have hrm_u0 : Λ_u.rootMultiplicity (α 0) = 2 := by
      rw [hΛu_eq, show α 0 = 0 from rfl, rootMultiplicity_X_sub_C_pow]
    have hval1 : Polynomial.truncVal (0 : ZMod 5) 3 X = 1 := by
      rw [Polynomial.truncVal_of_ne_zero X_ne_zero]
      nth_rw 1 [← sub_zero (X : (ZMod 5)[X])]
      rw [← map_zero C, rootMultiplicity_X_sub_C, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      decide
    have hvec1 : Polynomial.vecTruncVal hℓ (α 0) (lam 0) (eps 0) = 1 := by
      refine le_antisymm ?_
        ((Polynomial.le_vecTruncVal_iff hℓ (α 0) 1 (lam 0) (eps 0)).mpr fun _ ↦ by
          simpa [eps, α, lam] using hval1.ge)
      exact (Polynomial.vecTruncVal_le_quotTruncVal hℓ (α 0) (lam 0) (eps 0) 0).trans_eq (by
        simpa [eps, α, lam] using hval1)
    rw [hvec1, hrm_u0]; rfl
  have hroots : Λ_i.roots.toFinset = {1, 2} := by
    ext x; simp only [Multiset.mem_toFinset, mem_roots hΛim.ne_zero, IsRoot.def, Finset.mem_insert,
      Finset.mem_singleton, Λ_i, eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero,
      pow_eq_zero_iff (by decide : 3 ≠ 0), sub_eq_zero]
  have hrm1 : Λ_i.rootMultiplicity 1 = 1 := by
    have hnr : ¬ ((X - C (2 : ZMod 5)) ^ 3).IsRoot 1 := by
      simp only [IsRoot.def, eval_pow, eval_sub, eval_X, eval_C]; decide
    dsimp only [Λ_i]
    rw [rootMultiplicity_mul hΛim.ne_zero, rootMultiplicity_X_sub_C,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, rootMultiplicity_eq_zero hnr, add_zero]
  have hrm2 : Λ_i.rootMultiplicity 2 = 3 := by
    dsimp only [Λ_i]
    rw [rootMultiplicity_mul hΛim.ne_zero, rootMultiplicity_X_sub_C,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : (2 : ZMod 5) ≠ 1), zero_add,
      rootMultiplicity_X_sub_C_pow]
  have hbound : (((Fintype.card (ZMod 5) : ℝ) ^
          (-(((2 : ℝ) + 1) * (srfHybTmax (∑ j : Fin 5, lam j) 2 3 2 2 - (4 : ℝ)))) /
        ((Fintype.card (ZMod 5) : ℝ) - 1)) *
      ∏ a ∈ Λ_i.roots.toFinset,
        (1 - 1 / (Fintype.card (ZMod 5) : ℝ) ^ (2 + Λ_i.rootMultiplicity a)) /
          (1 - 1 / (Fintype.card (ZMod 5) : ℝ) ^ 2)) < 1 := by
    rw [hroots, Finset.prod_pair (by decide : (1 : ZMod 5) ≠ 2), hrm1, hrm2, hhyb_tmax, ZMod.card]
    norm_num
  exact ⟨hα, hf_deg, hg_deg, hred, hcop_g, by rw [htmax]; norm_num, by rw [hhyb_tmax]; norm_num,
    by rw [hL]; decide, hcop_ui, hΛum, hΛim, hΛd, hΛu_deg, hΛi_deg, hΛ_deg, heps,
    srfErrModel1Set_nonempty hℓ hα lam (hΛum.mul hΛim) hΛd,
    srfErrModel2Set_nonempty hℓ α lam (Λ_u * Λ_i),
    srfHybModel1Set_nonempty hℓ hα lam hcop_ui hΛum hΛim hΛd heps,
    srfHybModel2Set_nonempty hℓ α lam hcop_ui hΛim.ne_zero eps, hbound⟩

end HybridFailureBounds

end Papers.arxiv_2508_05284
