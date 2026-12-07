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

public import PaperLib.InformationTheory.Coding.RationalFunction.PolynomialQuotient
public import Papers.arxiv_2508_05284.Defs

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.GCDMonoid.Basic

/-!
# Key-Equation Subspace, Decoding Algorithm, and Bad-Multiplier Subspace

This module formalizes the Chinese Remainder row interpolation, linearized key-equation decoding
algorithm, failure characterization, bad-multiplier subspace, and unique decoding below half the
minimum distance for simultaneous multiplicity rational function codes over a field `F` under
standard Lean axioms:

1. **CRT row interpolation and reduced error quotients (`srfRowQuot`, `srfRowInterp`,
   `srfErrorQuot`, `gcd_srfErrorQuot_eq_one`)**: Chinese Remainder lifting of each received row
   `R_i` modulo `nodalModulus α lam`, congruence `g * R_i ≡ f_i (mod M)` on codewords,
   divisibility `Y ∣ R₁_i - R₂_i`, and coprimality `gcd(Λ, gcd_i quotRem Λ (E'_i)) = 1` for
   reduced error rows `E'_i = (E_i / Y) mod Λ`.
2. **Key-equation solution subspace and decoder (`srfKeyEqSpace`, `IsSrfMinKeySol`,
   `srfDecodeStep`, `srfDecode`, `not_mem_span_of_srfDecode_eq_none`)**: the `F`-subspace `S_R`
   of degree-bounded linearized key-equation solutions, minimal-degree decoding (`algoSRF`),
   failure condition `v_s ∉ v_C F[X]` (Lemma 2.3), and recovery of an `SRFRwE` solution when
   `S_R ⊆ v_C F[X]`.
3. **Bad-multiplier subspace and unique decoding (`srfParamB`, `srfBadSubmodule`, `srfBadSet`,
   `srfKeyEqSpace_subset_span_of_srfBadSet_eq_zero`, `fintypeCard_le_natCard_srfBadSet`,
   `srfDecode_eq_some_of_unicity_bound`)**: Constraint 2.12 (`c_3`, `B < 0`), Lemma 2.13
   (`BaseLemmaRN`), the finite-field cardinality bound `q ≤ |S_E|` when `S_E ≠ {0}`, and
   unconditional unique decoding when `2 * t ≤ L - d_f - d_g + 1` (Remark 2.14, `rmk:unicity`).

## Main declarations

* `Papers.arxiv_2508_05284.srfRowQuot`, `Papers.arxiv_2508_05284.srfRowInterp`,
  `Papers.arxiv_2508_05284.mk_srfRowInterp`, `Papers.arxiv_2508_05284.srfRowInterp_sub`,
  `Papers.arxiv_2508_05284.srfRowInterp_srfEval_mul`,
  `Papers.arxiv_2508_05284.srfTruthLocator_dvd_srfRowInterp_sub`.
* `Papers.arxiv_2508_05284.srfErrorQuot`,
  `Papers.arxiv_2508_05284.mk_srfTruthLocator_mul_srfErrorQuot`,
  `Papers.arxiv_2508_05284.gcd_srfErrorQuot_eq_one`.
* `Papers.arxiv_2508_05284.srfKeyEqSpace`, `Papers.arxiv_2508_05284.codewordKeyTuple`,
  `Papers.arxiv_2508_05284.codewordKeyTuple_mem_srfKeyEqSpace`,
  `Papers.arxiv_2508_05284.srfTupleDegree`, `Papers.arxiv_2508_05284.IsSrfMinKeySol`,
  `Papers.arxiv_2508_05284.srfDecodeStep`, `Papers.arxiv_2508_05284.srfDecode`,
  `Papers.arxiv_2508_05284.isSrfDecodeStep_of_mem_span`,
  `Papers.arxiv_2508_05284.not_mem_span_of_srfDecode_eq_none`,
  `Papers.arxiv_2508_05284.srfDecode_eq_some_of_subset_span`.
* `Papers.arxiv_2508_05284.srfParamB`, `Papers.arxiv_2508_05284.srfBadSubmodule`,
  `Papers.arxiv_2508_05284.srfBadSet`,
  `Papers.arxiv_2508_05284.srfKeyEqSpace_subset_span_of_srfBadSet_eq_zero`,
  `Papers.arxiv_2508_05284.exists_srfDecode_failure_implies_srfBadSet_ne_zero`,
  `Papers.arxiv_2508_05284.fintypeCard_le_natCard_srfBadSet`,
  `Papers.arxiv_2508_05284.srfDecode_eq_some_of_unicity_bound`.

## Source correspondence

* `arXiv:2508.05284v1` (`main.tex`):
  - Section 1.1 (lines 377–381) & Section 2.3 (lines 656–665): `srfRowQuot`, `srfRowInterp`,
    `srfErrorQuot`, `gcd_srfErrorQuot_eq_one`.
  - Section 2.1 (Algorithm 1, lines 546–602):
    `srfKeyEqSpace`, `IsSrfMinKeySol`, `srfDecodeStep`, `srfDecode`,
    `not_mem_span_of_srfDecode_eq_none`, `srfDecode_eq_some_of_subset_span`.
  - Section 2.5.1 (Constraint 2.12, lines 872–976):
    `srfParamB`, `srfBadSubmodule`, `srfBadSet`,
    `srfKeyEqSpace_subset_span_of_srfBadSet_eq_zero`,
    `exists_srfDecode_failure_implies_srfBadSet_ne_zero`, `fintypeCard_le_natCard_srfBadSet`,
    `srfDecode_eq_some_of_unicity_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05284

open Polynomial

/-! ### Private Algebraic Helpers -/

section PrivateHelpers

variable {F ι : Type*} [Field F]

private theorem degree_mod_le_self (p m : F[X]) : (p % m).degree ≤ p.degree := by
  by_cases hm : m = 0
  · subst hm; simp
  · by_cases hlt : p.degree < m.degree
    · rw [(mod_eq_self_iff hm).mpr hlt]
    · exact (degree_mod_lt p hm).le.trans (le_of_not_gt hlt)

private theorem degree_C_mul_le_self (c : F) (p : F[X]) : (C c * p).degree ≤ p.degree := by
  rw [← smul_eq_C_mul]
  exact degree_smul_le c p

private theorem quotRem_add (m : F[X]) (x y : F[X] ⧸ Ideal.span {m}) :
    Polynomial.quotRem m (x + y) = Polynomial.quotRem m x + Polynomial.quotRem m y := by
  by_cases hm : m = 0
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    subst hm
    simp [← map_add]
  · rw [← sub_eq_zero]
    refine eq_zero_of_dvd_of_degree_lt (p := m) ?_ ?_
    · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      simp [map_sub, map_add]
    · exact (degree_sub_le _ _).trans_lt
        (max_lt (degree_quotRem_lt hm _)
          ((degree_add_le _ _).trans_lt (max_lt (degree_quotRem_lt hm _) (degree_quotRem_lt hm _))))

private theorem quotRem_sub (m : F[X]) (x y : F[X] ⧸ Ideal.span {m}) :
    Polynomial.quotRem m (x - y) = Polynomial.quotRem m x - Polynomial.quotRem m y := by
  by_cases hm : m = 0
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    subst hm
    simp [← map_sub]
  · rw [← sub_eq_zero]
    refine eq_zero_of_dvd_of_degree_lt (p := m) ?_ ?_
    · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      simp [map_sub]
    · exact (degree_sub_le _ _).trans_lt
        (max_lt (degree_quotRem_lt hm _)
          ((degree_sub_le _ _).trans_lt (max_lt (degree_quotRem_lt hm _) (degree_quotRem_lt hm _))))

private theorem quotRem_smul (m : F[X]) (c : F) (x : F[X] ⧸ Ideal.span {m}) :
    Polynomial.quotRem m (c • x) = C c * Polynomial.quotRem m x := by
  have hsmul : c • x = Ideal.Quotient.mk (Ideal.span {m}) (C c) * x := by
    rw [Algebra.smul_def]; rfl
  by_cases hm : m = 0
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    subst hm
    rw [hsmul, ← map_mul, quotRem_mk, quotRem_mk, EuclideanDomain.mod_zero,
      EuclideanDomain.mod_zero]
  · rw [← sub_eq_zero]
    refine eq_zero_of_dvd_of_degree_lt (p := m) ?_ ?_
    · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      simp [hsmul, map_sub, map_mul]
    · exact (degree_sub_le _ _).trans_lt
        (max_lt (degree_quotRem_lt hm _)
          ((degree_C_mul_le_self c _).trans_lt (degree_quotRem_lt hm _)))

private theorem add_mem_polyModDegLe (m : F[X]) (C : ℤ)
    {x y : F[X] ⧸ Ideal.span {m}}
    (hx : x ∈ Polynomial.polyModDegLe m C) (hy : y ∈ Polynomial.polyModDegLe m C) :
    x + y ∈ Polynomial.polyModDegLe m C := by
  rw [Polynomial.mem_polyModDegLe_iff] at hx hy ⊢
  rw [quotRem_add]
  split_ifs at hx hy ⊢ with hC
  · simp [hx, hy]
  · exact (degree_add_le _ _).trans (max_le hx hy)

private theorem smul_mem_polyModDegLe (m : F[X]) (C : ℤ) (c : F)
    {x : F[X] ⧸ Ideal.span {m}} (hx : x ∈ Polynomial.polyModDegLe m C) :
    c • x ∈ Polynomial.polyModDegLe m C := by
  rw [Polynomial.mem_polyModDegLe_iff] at hx ⊢
  rw [quotRem_smul]
  split_ifs at hx ⊢ with hC
  · simp [hx]
  · exact (degree_C_mul_le_self c _).trans hx

private theorem prod_X_sub_C_pow_dvd_of_forall_dvd [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (e : ι → ℕ) {p : F[X]}
    (hdvd : ∀ j : ι, (X - C (α j)) ^ e j ∣ p) :
    (∏ j : ι, (X - C (α j)) ^ e j) ∣ p :=
  Finset.prod_dvd_of_coprime (fun _ _ _ _ hij ↦ (pairwise_coprime_X_sub_C hα hij).pow)
    fun j _ ↦ hdvd j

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

private theorem isUnit_mk_of_isCoprime {m g : F[X]} (hcop : IsCoprime g m) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {m}) g) := by
  obtain ⟨a, b, hab⟩ := hcop
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (Ideal.span {m}) a) ?_
  have hzero : Ideal.Quotient.mk (Ideal.span {m}) m = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  calc Ideal.Quotient.mk (Ideal.span {m}) g * Ideal.Quotient.mk (Ideal.span {m}) a
      = Ideal.Quotient.mk (Ideal.span {m}) (a * g + b * m) := by
        simp only [map_add, map_mul, hzero, mul_zero, add_zero]; ring
    _ = 1 := by rw [hab, map_one]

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
  rw [natDegree_mul hp0 hq0]
  omega

private theorem natDegree_sub_mul_le {g ψ f φ : F[X]} {d_f d_g t : ℕ}
    (hne : g * ψ - f * φ ≠ 0)
    (hg : g.degree < (d_g : WithBot ℕ)) (hψ : ψ.degree < ((d_f + t : ℕ) : WithBot ℕ))
    (hf : f.degree < (d_f : WithBot ℕ)) (hφ : φ.degree < ((d_g + t : ℕ) : WithBot ℕ)) :
    ((g * ψ - f * φ).natDegree : ℤ) ≤ (d_f : ℤ) + (d_g : ℤ) + (t : ℤ) - 2 := by
  by_cases hgv : g * ψ = 0
  · have hfv : f * φ ≠ 0 := fun h ↦ hne (by rw [hgv, h, sub_self])
    rw [hgv, zero_sub, natDegree_neg]
    have := natDegree_mul_le_of_degree_lt hfv hf hφ
    omega
  · by_cases hfv : f * φ = 0
    · rw [hfv, sub_zero]
      have := natDegree_mul_le_of_degree_lt hgv hg hψ
      omega
    · have h1 : ((g * ψ).natDegree : ℤ) ≤ (d_f : ℤ) + (d_g : ℤ) + (t : ℤ) - 2 := by
        have := natDegree_mul_le_of_degree_lt hgv hg hψ; omega
      have h2 : ((f * φ).natDegree : ℤ) ≤ (d_f : ℤ) + (d_g : ℤ) + (t : ℤ) - 2 := by
        have := natDegree_mul_le_of_degree_lt hfv hf hφ; omega
      refine (Nat.cast_le.mpr (natDegree_sub_le _ _)).trans ?_
      rw [Nat.cast_max]
      exact max_le h1 h2

private theorem degree_mul_lt_add_of_lt_of_le {p q : F[X]} {a b : ℕ}
    (hp : p.degree < (a : WithBot ℕ)) (hq : q.degree ≤ (b : WithBot ℕ)) :
    (p * q).degree < ((a + b : ℕ) : WithBot ℕ) := by
  rcases eq_or_ne p 0 with rfl | hp0; · simp
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  have ha : p.natDegree < a := (natDegree_lt_iff_degree_lt hp0).mpr hp
  have hb : q.natDegree ≤ b := natDegree_le_of_degree_le hq
  rw [degree_eq_natDegree (mul_ne_zero hp0 hq0), natDegree_mul hp0 hq0, Nat.cast_lt]
  omega

private theorem coe_add_max (d : ℕ) (a b : WithBot ℕ) :
    (d : WithBot ℕ) + max a b = max ((d : WithBot ℕ) + a) ((d : WithBot ℕ) + b) := by
  cases a with
  | bot => cases b <;> rfl
  | coe m =>
      cases b with
      | bot => rfl
      | coe n =>
          change ((d + max m n : ℕ) : WithBot ℕ) = ((max (d + m) (d + n) : ℕ) : WithBot ℕ)
          rw [Nat.add_max_add_left]

private theorem coe_add_finset_sup {β : Type*} (s : Finset β) (d : ℕ) (f : β → WithBot ℕ) :
    (d : WithBot ℕ) + s.sup f = s.sup fun i ↦ (d : WithBot ℕ) + f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sup_insert, Finset.sup_insert, coe_add_max, ih]

private theorem srfTruthLocator_comm [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α : ι → F) (lam : ι → ℕ) (R₁ R₂ : SrfWord F α lam ℓ) :
    srfTruthLocator hℓ α lam R₁ R₂ = srfTruthLocator hℓ α lam R₂ R₁ := by
  simp only [srfTruthLocator_def, srfErrorVal_comm hℓ α lam R₁ R₂]

end PrivateHelpers

/-! ### 1. CRT Row Interpolant and Reduced Error Row Quotient -/

section RowInterpolation

variable {F ι : Type*} [Field F]

/-- Chinese Remainder quotient class in `F[X] ⧸ Ideal.span {nodalModulus α lam}` associated with
the `i`-th row of a word `R : SrfWord F α lam ℓ`. -/
def srfRowQuot [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : SrfWord F α lam ℓ) (i : Fin ℓ) :
    F[X] ⧸ Ideal.span {nodalModulus α lam} :=
  (Polynomial.quotModPowEquivPi hα lam).symm fun j ↦ R j i

/-- Definitional expansion of `srfRowQuot`. -/
theorem srfRowQuot_def [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : SrfWord F α lam ℓ) (i : Fin ℓ) :
    srfRowQuot hα lam R i = (Polynomial.quotModPowEquivPi hα lam).symm fun j ↦ R j i := by rfl

/-- `srfRowQuot` of the zero word vanishes. -/
@[simp]
theorem srfRowQuot_zero [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (i : Fin ℓ) : srfRowQuot hα lam (0 : SrfWord F α lam ℓ) i = 0 := by
  rw [srfRowQuot_def]
  change (Polynomial.quotModPowEquivPi hα lam).symm 0 = 0
  exact map_zero _

/-- Additivity of `srfRowQuot` in the word argument. -/
theorem srfRowQuot_add [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R₁ R₂ : SrfWord F α lam ℓ) (i : Fin ℓ) :
    srfRowQuot hα lam (R₁ + R₂) i = srfRowQuot hα lam R₁ i + srfRowQuot hα lam R₂ i := by
  rw [srfRowQuot_def, srfRowQuot_def, srfRowQuot_def]
  change (Polynomial.quotModPowEquivPi hα lam).symm ((fun j ↦ R₁ j i) + (fun j ↦ R₂ j i)) = _
  exact map_add (Polynomial.quotModPowEquivPi hα lam).symm _ _

/-- Subtraction compatibility of `srfRowQuot` in the word argument. -/
theorem srfRowQuot_sub [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R₁ R₂ : SrfWord F α lam ℓ) (i : Fin ℓ) :
    srfRowQuot hα lam (R₁ - R₂) i = srfRowQuot hα lam R₁ i - srfRowQuot hα lam R₂ i := by
  rw [srfRowQuot_def, srfRowQuot_def, srfRowQuot_def]
  change (Polynomial.quotModPowEquivPi hα lam).symm ((fun j ↦ R₁ j i) - (fun j ↦ R₂ j i)) = _
  exact map_sub (Polynomial.quotModPowEquivPi hα lam).symm _ _

/-- Clearing the denominator of `srfRowQuot` on a `srfEval` codeword when `g` is coprime to
`nodalModulus α lam`. -/
theorem srfRowQuot_srfEval_mul [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hcop : IsCoprime g (nodalModulus α lam)) (i : Fin ℓ) :
    Ideal.Quotient.mk (Ideal.span {nodalModulus α lam}) g *
        srfRowQuot hα lam (srfEval α lam ℓ f g) i =
      Ideal.Quotient.mk (Ideal.span {nodalModulus α lam}) (f i) := by
  rw [srfRowQuot_def]
  have heq : Ideal.Quotient.mk (Ideal.span {∏ k : ι, (X - C (α k)) ^ lam k}) g *
      (Polynomial.quotModPowEquivPi hα lam).symm (fun k ↦ srfEval α lam ℓ f g k i) =
    Ideal.Quotient.mk (Ideal.span {∏ k : ι, (X - C (α k)) ^ lam k}) (f i) := by
    apply (Polynomial.quotModPowEquivPi hα lam).injective
    ext j
    rw [map_mul, Pi.mul_apply, Polynomial.quotModPowEquivPi_mk, RingEquiv.apply_symm_apply,
      Polynomial.quotModPowEquivPi_mk]
    exact mk_mul_srfEval hcop j i
  exact heq

/-- Unique CRT row interpolant `R_i ∈ F[X]` of degree `< deg(nodalModulus α lam)` for the `i`-th
row of `R : SrfWord F α lam ℓ`. -/
def srfRowInterp [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : SrfWord F α lam ℓ) (i : Fin ℓ) : F[X] :=
  Polynomial.quotRem (nodalModulus α lam) (srfRowQuot hα lam R i)

/-- Definitional expansion of `srfRowInterp`. -/
theorem srfRowInterp_def [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : SrfWord F α lam ℓ) (i : Fin ℓ) :
    srfRowInterp hα lam R i =
      Polynomial.quotRem (nodalModulus α lam) (srfRowQuot hα lam R i) := by rfl

/-- Local modular projection of `srfRowInterp hα lam R i` at `(α j, lam j)` recovers `R j i`. -/
@[simp]
theorem mk_srfRowInterp [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : SrfWord F α lam ℓ) (j : ι) (i : Fin ℓ) :
    Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (srfRowInterp hα lam R i) = R j i := by
  rw [srfRowInterp_def, srfRowQuot_def]
  simp only [nodalModulus_def, Polynomial.quotModPowEquivPi_def]
  exact Polynomial.mk_quotRem_quotProdEquivPi_symm
    (fun _ _ hij ↦ (pairwise_coprime_X_sub_C hα hij).pow) (fun j ↦ R j i) j

/-- Reducing `srfRowInterp hα lam R i` modulo `nodalModulus α lam` recovers `srfRowQuot`. -/
@[simp]
theorem mk_nodal_srfRowInterp [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : SrfWord F α lam ℓ) (i : Fin ℓ) :
    Ideal.Quotient.mk (Ideal.span {nodalModulus α lam}) (srfRowInterp hα lam R i) =
      srfRowQuot hα lam R i := by
  rw [srfRowInterp_def, Polynomial.mk_quotRem]

/-- `srfRowInterp hα lam R i` has degree strictly less than `nodalModulus α lam`. -/
theorem degree_srfRowInterp_lt [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : SrfWord F α lam ℓ) (i : Fin ℓ) :
    (srfRowInterp hα lam R i).degree < (nodalModulus α lam).degree := by
  rw [srfRowInterp_def]; exact Polynomial.degree_quotRem_lt (ne_zero_nodalModulus α lam) _

/-- `srfRowInterp` of the zero word is `0`. -/
@[simp]
theorem srfRowInterp_zero [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (i : Fin ℓ) : srfRowInterp hα lam (0 : SrfWord F α lam ℓ) i = 0 := by
  simp [srfRowInterp_def]

/-- Exact additivity of `srfRowInterp` in `F[X]`. -/
theorem srfRowInterp_add [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R₁ R₂ : SrfWord F α lam ℓ) (i : Fin ℓ) :
    srfRowInterp hα lam (R₁ + R₂) i = srfRowInterp hα lam R₁ i + srfRowInterp hα lam R₂ i := by
  rw [srfRowInterp_def, srfRowQuot_add, quotRem_add]; rfl

/-- Exact subtraction compatibility of `srfRowInterp` in `F[X]`. -/
theorem srfRowInterp_sub [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R₁ R₂ : SrfWord F α lam ℓ) (i : Fin ℓ) :
    srfRowInterp hα lam (R₁ - R₂) i = srfRowInterp hα lam R₁ i - srfRowInterp hα lam R₂ i := by
  rw [srfRowInterp_def, srfRowQuot_sub, quotRem_sub]; rfl

/-- Congruence `g * R_i ≡ f_i (mod nodalModulus α lam)` for `R = srfEval α lam ℓ f g` when
`IsCoprime g (nodalModulus α lam)`. -/
theorem srfRowInterp_srfEval_mul [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hcop : IsCoprime g (nodalModulus α lam)) (i : Fin ℓ) :
    g * srfRowInterp hα lam (srfEval α lam ℓ f g) i - f i ∈ Ideal.span {nodalModulus α lam} := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, mk_nodal_srfRowInterp,
    srfRowQuot_srfEval_mul hα lam hcop i, sub_self]

/-- Divisibility of row interpolant differences `R₁_i - R₂_i` by the truth locator
`srfTruthLocator hℓ α lam R₁ R₂`. -/
theorem srfTruthLocator_dvd_srfRowInterp_sub [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    (R₁ R₂ : SrfWord F α lam ℓ) (i : Fin ℓ) :
    srfTruthLocator hℓ α lam R₁ R₂ ∣ srfRowInterp hα lam R₁ i - srfRowInterp hα lam R₂ i := by
  rw [srfTruthLocator_def]
  refine prod_X_sub_C_pow_dvd_of_forall_dvd hα _ fun j ↦ ?_
  set μ := srfErrorVal hℓ α lam R₁ R₂ j
  have hμ_le : μ ≤ lam j := srfErrorVal_le hℓ α lam R₁ R₂ j
  have hval_le : μ ≤ Polynomial.quotTruncVal (α j) (lam j) (R₁ j i - R₂ j i) :=
    (le_srfErrorVal_iff hℓ α lam R₁ R₂ j μ).mp le_rfl i
  rw [← mk_srfRowInterp hα lam R₁ j i, ← mk_srfRowInterp hα lam R₂ j i, ← map_sub,
    Polynomial.quotTruncVal_mk] at hval_le
  exact (Polynomial.le_truncVal_iff_of_le (α j) hμ_le _).mp hval_le

/-- Divisibility of `srfRowInterp hα lam E i` by `srfTruthLocator hℓ α lam E 0`. -/
theorem srfTruthLocator_dvd_srfRowInterp [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    (E : SrfWord F α lam ℓ) (i : Fin ℓ) :
    srfTruthLocator hℓ α lam E 0 ∣ srfRowInterp hα lam E i := by
  simpa using srfTruthLocator_dvd_srfRowInterp_sub hℓ hα lam E 0 i

/-- Reduced error row quotient `E'_i = (E_i / Y) mod Λ` in `F[X] ⧸ Ideal.span {Λ}` for an
error word `E : SrfWord F α lam ℓ` with `Λ = srfErrorLocator hℓ α lam E 0` and
`Y = srfTruthLocator hℓ α lam E 0`. -/
def srfErrorQuot [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) (E : SrfWord F α lam ℓ) (i : Fin ℓ) :
    F[X] ⧸ Ideal.span {srfErrorLocator hℓ α lam E 0} :=
  Ideal.Quotient.mk (Ideal.span {srfErrorLocator hℓ α lam E 0})
    (srfRowInterp hα lam E i / srfTruthLocator hℓ α lam E 0)

/-- Definitional expansion of `srfErrorQuot`. -/
theorem srfErrorQuot_def [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) (E : SrfWord F α lam ℓ) (i : Fin ℓ) :
    srfErrorQuot hℓ hα lam E i =
      Ideal.Quotient.mk (Ideal.span {srfErrorLocator hℓ α lam E 0})
        (srfRowInterp hα lam E i / srfTruthLocator hℓ α lam E 0) := by rfl

/-- Canonical remainder of `srfErrorQuot hℓ hα lam E i` modulo `Λ` equals `E_i / Y`. -/
theorem quotRem_srfErrorQuot [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) (E : SrfWord F α lam ℓ) (i : Fin ℓ) :
    Polynomial.quotRem (srfErrorLocator hℓ α lam E 0) (srfErrorQuot hℓ hα lam E i) =
      srfRowInterp hα lam E i / srfTruthLocator hℓ α lam E 0 := by
  set Λ := srfErrorLocator hℓ α lam E 0
  set Y := srfTruthLocator hℓ α lam E 0
  set q := srfRowInterp hα lam E i / Y
  have hY_ne : Y ≠ 0 := ne_zero_srfTruthLocator hℓ α lam E 0
  have hΛ_ne : Λ ≠ 0 := ne_zero_srfErrorLocator hℓ α lam E 0
  have hmul : Y * q = srfRowInterp hα lam E i :=
    EuclideanDomain.mul_div_cancel' hY_ne (srfTruthLocator_dvd_srfRowInterp hℓ hα lam E i)
  have hdeg_lt : q.degree < Λ.degree := by
    have hlt := degree_srfRowInterp_lt hα lam E i
    have hprod : Λ * Y = nodalModulus α lam := srfErrorLocator_mul_srfTruthLocator hℓ α lam E 0
    rw [← hmul, ← hprod, degree_mul, degree_mul] at hlt
    rcases eq_or_ne q 0 with hq0 | hq0
    · rw [hq0, degree_zero, degree_eq_natDegree hΛ_ne]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hY_ne, degree_eq_natDegree hq0, degree_eq_natDegree hΛ_ne] at hlt
      have hlt' : Y.natDegree + q.natDegree < Λ.natDegree + Y.natDegree := by exact_mod_cast hlt
      rw [degree_eq_natDegree hq0, degree_eq_natDegree hΛ_ne]
      exact_mod_cast (by omega : q.natDegree < Λ.natDegree)
  rw [srfErrorQuot_def, Polynomial.quotRem_mk, (mod_eq_self_iff hΛ_ne).mpr hdeg_lt]

/-- Multiplying `quotRem Λ (srfErrorQuot E i)` by `Y` recovers `srfRowInterp E i` in `F[X]`. -/
theorem srfTruthLocator_mul_quotRem_srfErrorQuot [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    (E : SrfWord F α lam ℓ) (i : Fin ℓ) :
    srfTruthLocator hℓ α lam E 0 *
        Polynomial.quotRem (srfErrorLocator hℓ α lam E 0) (srfErrorQuot hℓ hα lam E i) =
      srfRowInterp hα lam E i := by
  rw [quotRem_srfErrorQuot]
  exact EuclideanDomain.mul_div_cancel' (ne_zero_srfTruthLocator hℓ α lam E 0)
    (srfTruthLocator_dvd_srfRowInterp hℓ hα lam E i)

/-- Reducing `Y * quotRem Λ (srfErrorQuot E i)` modulo `nodalModulus α lam` recovers `srfRowQuot`.
-/
theorem mk_srfTruthLocator_mul_srfErrorQuot [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    (E : SrfWord F α lam ℓ) (i : Fin ℓ) :
    Ideal.Quotient.mk (Ideal.span {nodalModulus α lam})
        (srfTruthLocator hℓ α lam E 0 *
          Polynomial.quotRem (srfErrorLocator hℓ α lam E 0) (srfErrorQuot hℓ hα lam E i)) =
      srfRowQuot hα lam E i := by
  rw [srfTruthLocator_mul_quotRem_srfErrorQuot, mk_nodal_srfRowInterp]

/-- Reducing `Y * quotRem Λ (srfErrorQuot E i)` at `(α j, lam j)` recovers `E j i`. -/
theorem mk_local_srfTruthLocator_mul_srfErrorQuot [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    (E : SrfWord F α lam ℓ) (j : ι) (i : Fin ℓ) :
    Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
        (srfTruthLocator hℓ α lam E 0 *
          Polynomial.quotRem (srfErrorLocator hℓ α lam E 0) (srfErrorQuot hℓ hα lam E i)) =
      E j i := by
  rw [srfTruthLocator_mul_quotRem_srfErrorQuot, mk_srfRowInterp]

/-- Coprimality `gcd Λ (Finset.univ.gcd fun i ↦ quotRem Λ (E'_i)) = 1` for the reduced error
row quotients `E' = srfErrorQuot hℓ hα lam E`. -/
theorem gcd_srfErrorQuot_eq_one [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    [DecidableEq F] (E : SrfWord F α lam ℓ) :
    gcd (srfErrorLocator hℓ α lam E 0)
        (Finset.univ.gcd fun i : Fin ℓ ↦
          Polynomial.quotRem (srfErrorLocator hℓ α lam E 0) (srfErrorQuot hℓ hα lam E i)) = 1 := by
  set Λ := srfErrorLocator hℓ α lam E 0
  set Y := srfTruthLocator hℓ α lam E 0
  set q : Fin ℓ → F[X] := fun i ↦ Polynomial.quotRem Λ (srfErrorQuot hℓ hα lam E i)
  set d := gcd Λ (Finset.univ.gcd q)
  suffices hu : IsUnit d by
    dsimp only [d] at hu ⊢
    rw [← normalize_gcd Λ (Finset.univ.gcd q)]
    exact normalize_eq_one.mpr hu
  by_contra hnu
  have hd_ne : d ≠ 0 := fun h0 ↦
    ne_zero_srfErrorLocator hℓ α lam E 0 (zero_dvd_iff.mp (h0 ▸ gcd_dvd_left Λ _))
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd_ne
  have hp_prime : Prime p := hp_irr.prime
  have hp_dvd_prod : p ∣ ∏ j : ι, (X - C (α j)) ^ (lam j - srfErrorVal hℓ α lam E 0 j) := by
    rw [← srfErrorLocator_def hℓ α lam E 0]; exact hp_dvd.trans (gcd_dvd_left _ _)
  obtain ⟨j, _, hj⟩ := (Prime.dvd_finsetProd_iff hp_prime _).mp hp_dvd_prod
  obtain ⟨r, hr⟩ := Prime.dvd_of_dvd_pow hp_prime hj
  have hr_unit : IsUnit r :=
    ((irreducible_X_sub_C (α j)).isUnit_or_isUnit hr).resolve_left hp_irr.not_isUnit
  have hlin_dvd_p : X - C (α j) ∣ p := ⟨(hr_unit.unit⁻¹ : F[X]ˣ), by
    rw [hr, mul_assoc]
    nth_rw 1 [← hr_unit.unit_spec]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
  have hlin_dvd_Λ : X - C (α j) ∣ Λ := hlin_dvd_p.trans (hp_dvd.trans (gcd_dvd_left _ _))
  have hlin_dvd_q : ∀ i : Fin ℓ, X - C (α j) ∣ q i := fun i ↦
    hlin_dvd_p.trans (hp_dvd.trans ((gcd_dvd_right _ _).trans
      (Finset.gcd_dvd (Finset.mem_univ i))))
  set μ := srfErrorVal hℓ α lam E 0 j
  have hμ_le : μ ≤ lam j := srfErrorVal_le hℓ α lam E 0 j
  have hμ_lt : μ < lam j := by
    by_contra hge
    have hμ_eq : μ = lam j := by omega
    have hcop_Λ : IsCoprime (X - C (α j)) Λ := by
      dsimp only [Λ]; rw [srfErrorLocator_def]
      refine IsCoprime.prod_right fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp [μ, hμ_eq, isCoprime_one_right]
      · exact (pairwise_coprime_X_sub_C hα (Ne.symm hkj)).pow_right
    obtain ⟨a, b, hab⟩ := hcop_Λ
    obtain ⟨u, hu⟩ := hlin_dvd_Λ
    exact (irreducible_X_sub_C (α j)).not_isUnit (isUnit_of_dvd_one ⟨a + b * u, by
      calc 1 = a * (X - C (α j)) + b * Λ := hab.symm
        _ = (X - C (α j)) * (a + b * u) := by rw [hu]; ring⟩)
  have hY_dvd : ∀ i : Fin ℓ, (X - C (α j)) ^ (μ + 1) ∣ srfRowInterp hα lam E i := fun i ↦ by
    have h1 : (X - C (α j)) ^ μ ∣ Y := by
      dsimp only [Y]; rw [srfTruthLocator_def]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    rw [← srfTruthLocator_mul_quotRem_srfErrorQuot hℓ hα lam E i, pow_succ]
    exact mul_dvd_mul h1 (hlin_dvd_q i)
  have hval_ge : ∀ i : Fin ℓ,
      μ + 1 ≤ Polynomial.quotTruncVal (α j) (lam j) (E j i - 0) := fun i ↦ by
    rw [sub_zero, ← mk_srfRowInterp hα lam E j i, Polynomial.quotTruncVal_mk]
    exact (Polynomial.le_truncVal_iff_of_le (α j) hμ_lt _).mpr (hY_dvd i)
  have hcontra : μ + 1 ≤ μ := (le_srfErrorVal_iff hℓ α lam E 0 j (μ + 1)).mpr hval_ge
  omega

/-- Transported form of `gcd_srfErrorQuot_eq_one` for an explicit modulus `Λ` equal to
`srfErrorLocator hℓ α lam E 0`. -/
theorem gcd_quotRem_eq_one_of_srfErrorLocator_eq [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    [DecidableEq F] (E : SrfWord F α lam ℓ) {Λ : F[X]}
    (hΛ : Λ = srfErrorLocator hℓ α lam E 0) (E' : Fin ℓ → F[X] ⧸ Ideal.span {Λ})
    (hE' : ∀ i : Fin ℓ, E' i =
      Ideal.Quotient.mk (Ideal.span {Λ})
        (srfRowInterp hα lam E i / srfTruthLocator hℓ α lam E 0)) :
    gcd Λ (Finset.univ.gcd fun i : Fin ℓ ↦ Polynomial.quotRem Λ (E' i)) = 1 := by
  subst hΛ
  have hfun : (fun i : Fin ℓ ↦ E' i) = srfErrorQuot hℓ hα lam E := funext fun i ↦ hE' i
  simp only [hfun]
  exact gcd_srfErrorQuot_eq_one hℓ hα lam E

end RowInterpolation

/-! ### 2. Key-Equation Solution Subspace and Decoding Algorithm -/

section KeyEquationAndDecoder

variable {F ι : Type*} [Field F]

/-- `F`-linear subspace `S_R` of degree-bounded linearized key-equation solutions `(φ, ψ)`
satisfying `ψ_i ≡ φ * R_i (mod nodalModulus α lam)`, `∂(φ) < d_g + t`, and
`∀ i, ∂(ψ_i) < d_f + t`. -/
def srfKeyEqSpace [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : SrfWord F α lam ℓ) (d_f d_g t : ℕ) :
    Submodule F (F[X] × (Fin ℓ → F[X])) where
  carrier := {v |
    (∀ i : Fin ℓ, v.2 i - v.1 * srfRowInterp hα lam R i ∈ Ideal.span {nodalModulus α lam}) ∧
    v.1.degree < ((d_g + t : ℕ) : WithBot ℕ) ∧
    ∀ i : Fin ℓ, (v.2 i).degree < ((d_f + t : ℕ) : WithBot ℕ)}
  zero_mem' := ⟨fun i ↦ by simp, by simp, fun i ↦ by simp⟩
  add_mem' {u v} hu hv := by
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      have hadd : (u.2 i + v.2 i) - (u.1 + v.1) * srfRowInterp hα lam R i =
          (u.2 i - u.1 * srfRowInterp hα lam R i) +
            (v.2 i - v.1 * srfRowInterp hα lam R i) := by ring
      rw [hadd]
      exact Ideal.add_mem _ (hu.1 i) (hv.1 i)
    · exact (degree_add_le _ _).trans_lt (max_lt hu.2.1 hv.2.1)
    · exact (degree_add_le _ _).trans_lt (max_lt (hu.2.2 i) (hv.2.2 i))
  smul_mem' c {v} hv := by
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_C_mul]
      have hsmul : C c * v.2 i - (C c * v.1) * srfRowInterp hα lam R i =
          C c * (v.2 i - v.1 * srfRowInterp hα lam R i) := by ring
      rw [hsmul]
      exact Ideal.mul_mem_left _ (C c) (hv.1 i)
    · exact (degree_smul_le c v.1).trans_lt hv.2.1
    · exact (degree_smul_le c (v.2 i)).trans_lt (hv.2.2 i)

/-- Membership characterization for `srfKeyEqSpace`. -/
@[simp, grind =]
theorem mem_srfKeyEqSpace_iff [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (R : SrfWord F α lam ℓ) (d_f d_g t : ℕ)
    (v : F[X] × (Fin ℓ → F[X])) :
    v ∈ srfKeyEqSpace hα lam R d_f d_g t ↔
      (∀ i : Fin ℓ,
        v.2 i - v.1 * srfRowInterp hα lam R i ∈ Ideal.span {nodalModulus α lam}) ∧
      v.1.degree < ((d_g + t : ℕ) : WithBot ℕ) ∧
      ∀ i : Fin ℓ, (v.2 i).degree < ((d_f + t : ℕ) : WithBot ℕ) := by
  rfl

/-- Target codeword key-equation tuple `v_C = (Λ * g, Λ * f)`. -/
def codewordKeyTuple {ℓ : ℕ} (Λ : F[X]) (f : Fin ℓ → F[X]) (g : F[X]) :
    F[X] × (Fin ℓ → F[X]) :=
  (Λ * g, fun i ↦ Λ * f i)

/-- Definitional expansion of `codewordKeyTuple`. -/
theorem codewordKeyTuple_def {ℓ : ℕ} (Λ : F[X]) (f : Fin ℓ → F[X]) (g : F[X]) :
    codewordKeyTuple Λ f g = (Λ * g, fun i ↦ Λ * f i) := by rfl

/-- First coordinate of `codewordKeyTuple`. -/
@[simp]
theorem codewordKeyTuple_fst {ℓ : ℕ} (Λ : F[X]) (f : Fin ℓ → F[X]) (g : F[X]) :
    (codewordKeyTuple Λ f g).1 = Λ * g := by rfl

/-- Second coordinate of `codewordKeyTuple`. -/
@[simp]
theorem codewordKeyTuple_snd {ℓ : ℕ} (Λ : F[X]) (f : Fin ℓ → F[X]) (g : F[X]) :
    (codewordKeyTuple Λ f g).2 = fun i ↦ Λ * f i := by rfl

/-- Nonzeroness of `codewordKeyTuple` when `Λ ≠ 0` and `g ≠ 0`. -/
theorem codewordKeyTuple_ne_zero {ℓ : ℕ} {Λ : F[X]} {f : Fin ℓ → F[X]} {g : F[X]}
    (hΛ : Λ ≠ 0) (hg : g ≠ 0) : codewordKeyTuple Λ f g ≠ 0 := fun hzero ↦
  mul_ne_zero hΛ hg (by rw [← codewordKeyTuple_fst Λ f g, hzero]; rfl)

/-- When `srfDist (srfEval f g) R ≤ t`, `codewordKeyTuple Λ f g` lies in `srfKeyEqSpace`. -/
theorem codewordKeyTuple_mem_srfKeyEqSpace [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hcop : IsCoprime g (nodalModulus α lam))
    (hdist : srfDist hℓ α lam (srfEval α lam ℓ f g) R ≤ t) :
    codewordKeyTuple (srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R) f g ∈
      srfKeyEqSpace hα lam R d_f d_g t := by
  set C := srfEval α lam ℓ f g
  set Λ := srfErrorLocator hℓ α lam C R
  have hΛ_deg : Λ.degree ≤ (t : WithBot ℕ) := by
    rw [degree_eq_natDegree (ne_zero_srfErrorLocator hℓ α lam C R)]
    exact WithBot.coe_le_coe.mpr (srfDist_def hℓ α lam C R ▸ hdist)
  rw [mem_srfKeyEqSpace_iff]
  refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · have h2 : nodalModulus α lam ∣ Λ * (srfRowInterp hα lam C i - srfRowInterp hα lam R i) := by
      rw [← srfErrorLocator_mul_srfTruthLocator hℓ α lam C R]
      exact mul_dvd_mul_left Λ (srfTruthLocator_dvd_srfRowInterp_sub hℓ hα lam C R i)
    have h2mem : (Λ * g) * (srfRowInterp hα lam C i - srfRowInterp hα lam R i) ∈
        Ideal.span {nodalModulus α lam} := by
      rw [mul_comm Λ g, mul_assoc]
      exact Ideal.mul_mem_left _ g (Ideal.mem_span_singleton.mpr h2)
    rw [codewordKeyTuple_snd, codewordKeyTuple_fst]
    dsimp only
    rw [show Λ * f i - (Λ * g) * srfRowInterp hα lam R i =
      (Λ * g) * (srfRowInterp hα lam C i - srfRowInterp hα lam R i) -
        Λ * (g * srfRowInterp hα lam C i - f i) by ring]
    exact Ideal.sub_mem _ h2mem (Ideal.mul_mem_left _ Λ (srfRowInterp_srfEval_mul hα lam hcop i))
  · rw [codewordKeyTuple_fst, mul_comm Λ g]
    exact degree_mul_lt_add_of_lt_of_le hg hΛ_deg
  · rw [codewordKeyTuple_snd]; dsimp only; rw [mul_comm Λ (f i)]
    exact degree_mul_lt_add_of_lt_of_le (hf i) hΛ_deg

/-- Combined polynomial degree `max ∂(φ) (max_i ∂(ψ_i))` of a key-equation pair `(φ, ψ)`. -/
def srfTupleDegree {ℓ : ℕ} (v : F[X] × (Fin ℓ → F[X])) : WithBot ℕ :=
  max v.1.degree (Finset.univ.sup fun i : Fin ℓ ↦ (v.2 i).degree)

/-- Definitional expansion of `srfTupleDegree`. -/
theorem srfTupleDegree_def {ℓ : ℕ} (v : F[X] × (Fin ℓ → F[X])) :
    srfTupleDegree v = max v.1.degree (Finset.univ.sup fun i : Fin ℓ ↦ (v.2 i).degree) := by rfl

/-- `srfTupleDegree v = ⊥` holds if and only if `v = 0`. -/
@[simp]
theorem srfTupleDegree_eq_bot_iff {ℓ : ℕ} (v : F[X] × (Fin ℓ → F[X])) :
    srfTupleDegree v = ⊥ ↔ v = 0 := by
  rw [srfTupleDegree_def, max_eq_bot, Finset.sup_eq_bot_iff, Prod.ext_iff, funext_iff]
  simp [degree_eq_bot]

/-- Polynomial scaling formula for `srfTupleDegree`. -/
theorem srfTupleDegree_mul {ℓ : ℕ} (p : F[X]) (v : F[X] × (Fin ℓ → F[X])) :
    srfTupleDegree (p * v.1, fun i ↦ p * v.2 i) = p.degree + srfTupleDegree v := by
  by_cases hp : p = 0
  · subst hp
    have hzero : (0 * v.1, fun i : Fin ℓ ↦ (0 : F[X]) * v.2 i) = 0 := by ext i <;> simp
    rw [hzero, (srfTupleDegree_eq_bot_iff 0).mpr rfl, degree_zero, WithBot.bot_add]
  · rw [srfTupleDegree_def, srfTupleDegree_def, degree_eq_natDegree hp]
    simp only [degree_mul, degree_eq_natDegree hp]
    rw [coe_add_max, coe_add_finset_sup]

/-- Predicate asserting that `v` is a nonzero minimal-degree element of `srfKeyEqSpace`. -/
def IsSrfMinKeySol [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : SrfWord F α lam ℓ) (d_f d_g t : ℕ) (v : F[X] × (Fin ℓ → F[X])) : Prop :=
  v ∈ srfKeyEqSpace hα lam R d_f d_g t ∧ v ≠ 0 ∧
    ∀ w ∈ srfKeyEqSpace hα lam R d_f d_g t, w ≠ 0 → srfTupleDegree v ≤ srfTupleDegree w

/-- Definitional expansion of `IsSrfMinKeySol`. -/
theorem isSrfMinKeySol_def [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : SrfWord F α lam ℓ) (d_f d_g t : ℕ) (v : F[X] × (Fin ℓ → F[X])) :
    IsSrfMinKeySol hα lam R d_f d_g t v ↔
      v ∈ srfKeyEqSpace hα lam R d_f d_g t ∧ v ≠ 0 ∧
        ∀ w ∈ srfKeyEqSpace hα lam R d_f d_g t, w ≠ 0 → srfTupleDegree v ≤ srfTupleDegree w := by
  rfl

/-- Existence of a minimal-degree nonzero solution whenever `srfKeyEqSpace` is nontrivial. -/
theorem exists_isSrfMinKeySol [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (R : SrfWord F α lam ℓ) (d_f d_g t : ℕ)
    (hne : ∃ w ∈ srfKeyEqSpace hα lam R d_f d_g t, w ≠ 0) :
    ∃ v, IsSrfMinKeySol hα lam R d_f d_g t v := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ w ∈ srfKeyEqSpace hα lam R d_f d_g t, w ≠ 0 ∧ srfTupleDegree w = (n : WithBot ℕ)
  have hP : ∃ n, P n := by
    obtain ⟨w, hw_mem, hw_ne⟩ := hne
    obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (mt (srfTupleDegree_eq_bot_iff w).mp hw_ne)
    exact ⟨n, w, hw_mem, hw_ne, hn.symm⟩
  obtain ⟨v, hv_mem, hv_ne, hv_deg⟩ := Nat.find_spec hP
  refine ⟨v, hv_mem, hv_ne, fun w hw_mem hw_ne ↦ ?_⟩
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp (mt (srfTupleDegree_eq_bot_iff w).mp hw_ne)
  rw [hv_deg, ← hm]
  exact WithBot.coe_le_coe.mpr (Nat.find_min' hP ⟨w, hw_mem, hw_ne, hm.symm⟩)

/-- Post-processing step of Algorithm `algoSRF` on a candidate solution `(φ, ψ)`:
cancel `η = gcd(φ, gcd_i ψ_i)` and check `η.natDegree ≤ t`, `φ'.degree < d_g`,
`∀ i, (ψ' i).degree < d_f`. -/
def srfDecodeStep {ℓ : ℕ} (d_f d_g t : ℕ) (v : F[X] × (Fin ℓ → F[X])) :
    Option ((Fin ℓ → F[X]) × F[X]) := by
  classical
  let η := gcd v.1 (Finset.univ.gcd v.2)
  exact if η.natDegree ≤ t ∧ (v.1 / η).degree < (d_g : WithBot ℕ) ∧
      ∀ i : Fin ℓ, (v.2 i / η).degree < (d_f : WithBot ℕ) then
    some (fun i ↦ v.2 i / η, v.1 / η) else none

/-- Definitional expansion of `srfDecodeStep`. -/
theorem srfDecodeStep_def {ℓ : ℕ} (d_f d_g t : ℕ) (v : F[X] × (Fin ℓ → F[X])) :
    srfDecodeStep d_f d_g t v = by
      classical
      let η := gcd v.1 (Finset.univ.gcd v.2)
      exact if η.natDegree ≤ t ∧ (v.1 / η).degree < (d_g : WithBot ℕ) ∧
          ∀ i : Fin ℓ, (v.2 i / η).degree < (d_f : WithBot ℕ) then
        some (fun i ↦ v.2 i / η, v.1 / η) else none := by rfl

/-- Chosen minimal-degree nonzero solution `v_s ∈ srfKeyEqSpace` used by `srfDecode`. -/
def srfChosenMinSol [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : SrfWord F α lam ℓ) (d_f d_g t : ℕ) :
    Option (F[X] × (Fin ℓ → F[X])) := by
  classical
  exact if h : ∃ v, IsSrfMinKeySol hα lam R d_f d_g t v then some (Classical.choose h) else none

/-- Definitional expansion of `srfChosenMinSol`. -/
theorem srfChosenMinSol_def [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : SrfWord F α lam ℓ) (d_f d_g t : ℕ) :
    srfChosenMinSol hα lam R d_f d_g t = by
      classical
      exact if h : ∃ v, IsSrfMinKeySol hα lam R d_f d_g t v then
        some (Classical.choose h) else none := by rfl

/-- Decoding algorithm `algoSRF` for `SRF_ℓ(M; d_f, d_g)` codes (`main.tex`, Algorithm 1). -/
def srfDecode [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : SrfWord F α lam ℓ) (d_f d_g t : ℕ) :
    Option ((Fin ℓ → F[X]) × F[X]) :=
  (srfChosenMinSol hα lam R d_f d_g t).bind (srfDecodeStep d_f d_g t)

/-- Definitional expansion of `srfDecode`. -/
theorem srfDecode_def [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : SrfWord F α lam ℓ) (d_f d_g t : ℕ) :
    srfDecode hα lam R d_f d_g t =
      (srfChosenMinSol hα lam R d_f d_g t).bind (srfDecodeStep d_f d_g t) := by rfl

private theorem exists_chosenMinSol_of_code [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hcop : IsCoprime g (nodalModulus α lam))
    (hdist : srfDist hℓ α lam (srfEval α lam ℓ f g) R ≤ t) :
    ∃ v, srfChosenMinSol hα lam R d_f d_g t = some v ∧ IsSrfMinKeySol hα lam R d_f d_g t v := by
  classical
  set Λ := srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R
  have hex : ∃ w ∈ srfKeyEqSpace hα lam R d_f d_g t, w ≠ 0 :=
    ⟨codewordKeyTuple Λ f g, codewordKeyTuple_mem_srfKeyEqSpace hℓ hα lam R hf hg hcop hdist,
      codewordKeyTuple_ne_zero (ne_zero_srfErrorLocator hℓ α lam _ R)
        ((isReducedTuple_def f g).mp hred).1⟩
  have hmin := exists_isSrfMinKeySol hα lam R d_f d_g t hex
  refine ⟨Classical.choose hmin, ?_, Classical.choose_spec hmin⟩
  rw [srfChosenMinSol_def]; split_ifs; rfl

/-- Any minimal-degree solution `v ∈ srfKeyEqSpace` lying in `v_C F[X]` produces a scalar unit
multiple of `(f, g)` under `srfDecodeStep`. -/
theorem srfDecodeStep_eq_some_of_mem_span [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g) (hcop : IsCoprime g (nodalModulus α lam))
    (hdist : srfDist hℓ α lam (srfEval α lam ℓ f g) R ≤ t)
    {v : F[X] × (Fin ℓ → F[X])} (hv_min : IsSrfMinKeySol hα lam R d_f d_g t v)
    (hv_span : ∃ p : F[X],
      v = (p * (srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R * g),
        fun i ↦ p * (srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R * f i))) :
    ∃ u : Fˣ, srfDecodeStep d_f d_g t v =
      some (fun i ↦ C (u : F) * f i, C (u : F) * g) := by
  classical
  set CWord := srfEval α lam ℓ f g
  set Λ := srfErrorLocator hℓ α lam CWord R
  set vC := codewordKeyTuple Λ f g
  have hΛ_ne : Λ ≠ 0 := ne_zero_srfErrorLocator hℓ α lam CWord R
  have hvC_mem := codewordKeyTuple_mem_srfKeyEqSpace hℓ hα lam R hf hg hcop hdist
  have hvC_ne : vC ≠ 0 := codewordKeyTuple_ne_zero hΛ_ne ((isReducedTuple_def f g).mp hred).1
  obtain ⟨p, hp⟩ := hv_span
  have hdeg_le : srfTupleDegree v ≤ srfTupleDegree vC := hv_min.2.2 vC hvC_mem hvC_ne
  have hp_ne : p ≠ 0 := fun hp0 ↦ hv_min.2.1 (by rw [hp, hp0]; ext i <;> simp)
  have hvC_bot : srfTupleDegree vC ≠ ⊥ := mt (srfTupleDegree_eq_bot_iff vC).mp hvC_ne
  have hp_deg0 : p.natDegree = 0 := by
    have hvc_eq : srfTupleDegree vC = (((srfTupleDegree vC).unbot hvC_bot : ℕ) : WithBot ℕ) :=
      (WithBot.coe_unbot _ hvC_bot).symm
    rw [hp, show (p * (Λ * g), fun i ↦ p * (Λ * f i)) = (p * vC.1, fun i ↦ p * vC.2 i) by rfl,
      srfTupleDegree_mul p vC, hvc_eq, degree_eq_natDegree hp_ne] at hdeg_le
    have hle' : p.natDegree + (srfTupleDegree vC).unbot hvC_bot ≤
        (srfTupleDegree vC).unbot hvC_bot := by exact_mod_cast hdeg_le
    omega
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hp_deg0
  set u : Fˣ := Units.mk0 c fun h0 ↦ hp_ne (by rw [← hc, h0, map_zero])
  have hp_eq : p = C (u : F) := hc.symm
  have hη : gcd v.1 (Finset.univ.gcd v.2) = Λ := by
    rw [hp, hp_eq]; dsimp only
    have hnorm : normalize (C (u : F) * Λ) = Λ := by
      rw [normalize_mul, normalize_eq_one.mpr (isUnit_C.mpr u.isUnit), one_mul]
      exact (monic_srfErrorLocator hℓ α lam CWord R).normalize_eq_self
    rw [show (fun i : Fin ℓ ↦ C (u : F) * (Λ * f i)) = fun i ↦ (C (u : F) * Λ) * f i by
      funext i; ring, finset_gcd_mul_left, hnorm]
    obtain ⟨w, hw⟩ := isUnit_C.mpr u.isUnit
    have hassoc : Associated (C (u : F) * (Λ * g)) (Λ * g) := ⟨w⁻¹, by
      rw [← hw, mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩
    rw [hassoc.gcd_eq_left, gcd_mul_left,
      (monic_srfErrorLocator hℓ α lam CWord R).normalize_eq_self,
      ((isReducedTuple_iff_gcd f g).mp hred).2, mul_one]
  have hφ' : v.1 / gcd v.1 (Finset.univ.gcd v.2) = C (u : F) * g := by
    rw [hη, hp, hp_eq]; dsimp only
    rw [show C (u : F) * (Λ * g) = Λ * (C (u : F) * g) by ring, mul_div_cancel_left₀ _ hΛ_ne]
  have hψ' : (fun i : Fin ℓ ↦ v.2 i / gcd v.1 (Finset.univ.gcd v.2)) =
      fun i ↦ C (u : F) * f i := by
    ext i; rw [hη, hp, hp_eq]; dsimp only
    rw [show C (u : F) * (Λ * f i) = Λ * (C (u : F) * f i) by ring, mul_div_cancel_left₀ _ hΛ_ne]
  have hcond : (gcd v.1 (Finset.univ.gcd v.2)).natDegree ≤ t ∧
      (v.1 / gcd v.1 (Finset.univ.gcd v.2)).degree < (d_g : WithBot ℕ) ∧
      ∀ i : Fin ℓ, (v.2 i / gcd v.1 (Finset.univ.gcd v.2)).degree < (d_f : WithBot ℕ) :=
    ⟨hη ▸ (srfDist_def hℓ α lam CWord R ▸ hdist),
      hφ' ▸ (degree_C_mul_le_self _ _).trans_lt hg,
      fun i ↦ (congrFun hψ' i) ▸ (degree_C_mul_le_self _ _).trans_lt (hf i)⟩
  refine ⟨u, ?_⟩
  rw [srfDecodeStep_def]
  change (if _ then some (_, _) else none) = _
  rw [ite_eq_left_iff.mpr fun hno ↦ absurd hcond hno]
  simp only [hψ', hφ']

/-- Whenever a minimal solution `v ∈ srfKeyEqSpace` lies in `v_C F[X]`, `srfDecodeStep`
succeeds. -/
theorem isSrfDecodeStep_of_mem_span [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g) (hcop : IsCoprime g (nodalModulus α lam))
    (hdist : srfDist hℓ α lam (srfEval α lam ℓ f g) R ≤ t)
    {v : F[X] × (Fin ℓ → F[X])} (hv_min : IsSrfMinKeySol hα lam R d_f d_g t v)
    (hv_span : ∃ p : F[X],
      v = (p * (srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R * g),
        fun i ↦ p * (srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R * f i))) :
    (srfDecodeStep d_f d_g t v).isSome := by
  obtain ⟨u, hu⟩ :=
    srfDecodeStep_eq_some_of_mem_span hℓ hα lam R hf hg hred hcop hdist hv_min hv_span
  rw [hu]; rfl

/-- If `srfDecode` returns `none` within distance `t`, the chosen minimal solution
`srfChosenMinSol` exists and does not lie in `v_C F[X]`. -/
theorem chosenMinSol_not_mem_span_of_srfDecode_eq_none [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g)
    (hcop : IsCoprime g (nodalModulus α lam))
    (hdist : srfDist hℓ α lam (srfEval α lam ℓ f g) R ≤ t)
    (hfail : srfDecode hα lam R d_f d_g t = none) :
    ∃ v, srfChosenMinSol hα lam R d_f d_g t = some v ∧
      IsSrfMinKeySol hα lam R d_f d_g t v ∧
      ¬ ∃ p : F[X],
        v = (p * (srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R * g),
          fun i ↦ p * (srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R * f i)) := by
  obtain ⟨v, hchosen, hv_min⟩ :=
    exists_chosenMinSol_of_code hℓ hα lam R hf hg hred hcop hdist
  refine ⟨v, hchosen, hv_min, fun hv_span ↦ ?_⟩
  have hsome := isSrfDecodeStep_of_mem_span hℓ hα lam R hf hg hred hcop hdist hv_min hv_span
  rw [srfDecode_def, hchosen, Option.bind_some] at hfail
  rw [hfail] at hsome
  simp at hsome

/-- **Lemma 2.3** (`lm:algofailureconditionPOLY`): if `srfDecode` fails (`= none`) on a codeword
within distance `t`, then `srfKeyEqSpace` is not contained in `v_C F[X]`. -/
theorem not_mem_span_of_srfDecode_eq_none [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g)
    (hcop : IsCoprime g (nodalModulus α lam))
    (hdist : srfDist hℓ α lam (srfEval α lam ℓ f g) R ≤ t)
    (hfail : srfDecode hα lam R d_f d_g t = none) :
    ¬ ((srfKeyEqSpace hα lam R d_f d_g t : Set (F[X] × (Fin ℓ → F[X]))) ⊆
      {v | ∃ p : F[X],
        v = (p * (srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R * g),
          fun i ↦ p * (srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R * f i))}) := by
  obtain ⟨v, _, hv_min, hv_not⟩ :=
    chosenMinSol_not_mem_span_of_srfDecode_eq_none hℓ hα lam R hf hg hred hcop hdist hfail
  intro hsub
  exact hv_not (hsub hv_min.1)

/-- If every solution in `srfKeyEqSpace` is a polynomial multiple of `(Λ * g, Λ * f)` and
`srfDist C R ≤ t`, then `srfDecode` succeeds and returns a valid `SRFRwE` solution evaluating
to `C`. -/
theorem srfDecode_eq_some_of_subset_span [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g)
    (hcop : IsCoprime g (nodalModulus α lam))
    (hdist : srfDist hℓ α lam (srfEval α lam ℓ f g) R ≤ t)
    (hsub : (srfKeyEqSpace hα lam R d_f d_g t : Set (F[X] × (Fin ℓ → F[X]))) ⊆
      {v | ∃ p : F[X],
        v = (p * (srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R * g),
          fun i ↦ p * (srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R * f i))}) :
    ∃ (ψ' : Fin ℓ → F[X]) (φ' : F[X]),
      srfDecode hα lam R d_f d_g t = some (ψ', φ') ∧
      IsSrfrweSolution hℓ α lam R d_f d_g t ψ' φ' ∧
      srfEval α lam ℓ ψ' φ' = srfEval α lam ℓ f g := by
  obtain ⟨v, hchosen, hv_min⟩ :=
    exists_chosenMinSol_of_code hℓ hα lam R hf hg hred hcop hdist
  obtain ⟨u, hu⟩ := srfDecodeStep_eq_some_of_mem_span hℓ hα lam R hf hg hred hcop hdist hv_min
    (hsub hv_min.1)
  refine ⟨fun i ↦ C (u : F) * f i, C (u : F) * g, ?_, ?_, srfEval_C_mul α lam ℓ u f g⟩
  · rw [srfDecode_def, hchosen, Option.bind_some, hu]
  · obtain ⟨w, hw⟩ := isUnit_C.mpr u.isUnit
    have hcu_cop : IsCoprime (C (u : F)) (nodalModulus α lam) :=
      ⟨↑(w⁻¹), 0, by rw [← hw, ← Units.val_mul, inv_mul_cancel, Units.val_one, zero_mul, add_zero]⟩
    rw [isSrfrweSolution_def]
    refine ⟨(isReducedTuple_C_mul u f g).mpr hred, (srfEval_C_mul α lam ℓ u f g) ▸ hdist,
      fun i ↦ (degree_C_mul_le_self _ _).trans_lt (hf i),
      (degree_C_mul_le_self _ _).trans_lt hg, IsCoprime.mul_left hcu_cop hcop⟩

end KeyEquationAndDecoder

/-! ### 3. Bad-Multiplier Subspace, Constraint `c_3`, `BaseLemmaRN`, and Unique Decoding -/

section BadMultiplierAndUnicity

variable {F ι : Type*} [Field F]

/-- Degree-margin parameter `B = d_f + d_g + t - L - 2`. Constraint `c_3` requires `B < 0`. -/
def srfParamB (L d_f d_g t : ℕ) : ℤ :=
  (d_f : ℤ) + (d_g : ℤ) + (t : ℤ) - (L : ℤ) - 2

/-- Definitional expansion of `srfParamB`. -/
theorem srfParamB_def (L d_f d_g t : ℕ) :
    srfParamB L d_f d_g t = (d_f : ℤ) + (d_g : ℤ) + (t : ℤ) - (L : ℤ) - 2 := by rfl

/-- Bad-multiplier `F`-submodule `S_E ⊆ F[X] ⧸ Ideal.span {Λ}` consisting of all classes `φ`
such that `g * φ * E'_i ∈ F[X]_{Λ, B + ∂(Λ)}` for every `i : Fin ℓ`. -/
def srfBadSubmodule {ℓ : ℕ} (Λ g : F[X]) (E' : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) (B : ℤ) :
    Submodule F (F[X] ⧸ Ideal.span {Λ}) where
  carrier := {φ | ∀ i : Fin ℓ,
    Ideal.Quotient.mk (Ideal.span {Λ}) g * φ * E' i ∈
      Polynomial.polyModDegLe Λ (B + (Λ.natDegree : ℤ))}
  zero_mem' i := by simp only [mul_zero, zero_mul]; exact Polynomial.zero_mem_polyModDegLe Λ _
  add_mem' {x y} hx hy i := by
    rw [show Ideal.Quotient.mk (Ideal.span {Λ}) g * (x + y) * E' i =
      Ideal.Quotient.mk (Ideal.span {Λ}) g * x * E' i +
        Ideal.Quotient.mk (Ideal.span {Λ}) g * y * E' i by ring]
    exact add_mem_polyModDegLe Λ _ (hx i) (hy i)
  smul_mem' c {x} hx i := by
    rw [show Ideal.Quotient.mk (Ideal.span {Λ}) g * (c • x) * E' i =
      c • (Ideal.Quotient.mk (Ideal.span {Λ}) g * x * E' i) by rw [mul_smul_comm, smul_mul_assoc]]
    exact smul_mem_polyModDegLe Λ _ c (hx i)

/-- Bad-multiplier subset `S_E` as a `Set (F[X] ⧸ Ideal.span {Λ})`. -/
def srfBadSet {ℓ : ℕ} (Λ g : F[X]) (E' : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) (B : ℤ) :
    Set (F[X] ⧸ Ideal.span {Λ}) :=
  (srfBadSubmodule Λ g E' B : Set (F[X] ⧸ Ideal.span {Λ}))

/-- Carrier coercion of `srfBadSubmodule` equals `srfBadSet`. -/
@[simp]
theorem coe_srfBadSubmodule {ℓ : ℕ} (Λ g : F[X])
    (E' : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) (B : ℤ) :
    (srfBadSubmodule Λ g E' B : Set (F[X] ⧸ Ideal.span {Λ})) = srfBadSet Λ g E' B := by rfl

/-- Membership characterization for `srfBadSubmodule`. -/
@[simp]
theorem mem_srfBadSubmodule_iff {ℓ : ℕ} (Λ g : F[X])
    (E' : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) (B : ℤ) (φ : F[X] ⧸ Ideal.span {Λ}) :
    φ ∈ srfBadSubmodule Λ g E' B ↔
      ∀ i : Fin ℓ, Ideal.Quotient.mk (Ideal.span {Λ}) g * φ * E' i ∈
        Polynomial.polyModDegLe Λ (B + (Λ.natDegree : ℤ)) := by rfl

/-- Membership characterization for `srfBadSet`. -/
@[simp, grind =]
theorem mem_srfBadSet_iff {ℓ : ℕ} (Λ g : F[X])
    (E' : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) (B : ℤ) (φ : F[X] ⧸ Ideal.span {Λ}) :
    φ ∈ srfBadSet Λ g E' B ↔
      ∀ i : Fin ℓ, Ideal.Quotient.mk (Ideal.span {Λ}) g * φ * E' i ∈
        Polynomial.polyModDegLe Λ (B + (Λ.natDegree : ℤ)) := by rfl

/-- Zero always belongs to `srfBadSet`. -/
theorem zero_mem_srfBadSet {ℓ : ℕ} (Λ g : F[X])
    (E' : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) (B : ℤ) :
    (0 : F[X] ⧸ Ideal.span {Λ}) ∈ srfBadSet Λ g E' B :=
  (srfBadSubmodule Λ g E' B).zero_mem

private theorem keyEq_psiPrime_spec [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hcop : IsCoprime g (nodalModulus α lam))
    {Λ : F[X]} (hΛ : Λ = srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R)
    (E' : Fin ℓ → F[X] ⧸ Ideal.span {Λ})
    (hE' : ∀ i : Fin ℓ, E' i =
      Ideal.Quotient.mk (Ideal.span {Λ})
        (srfRowInterp hα lam (R - srfEval α lam ℓ f g) i /
          srfTruthLocator hℓ α lam (srfEval α lam ℓ f g) R))
    {v : F[X] × (Fin ℓ → F[X])} (hv : v ∈ srfKeyEqSpace hα lam R d_f d_g t) (i : Fin ℓ) :
    let Y := srfTruthLocator hℓ α lam (srfEval α lam ℓ f g) R
    let ψ' := (g * v.2 i - f i * v.1) / Y
    Y * ψ' = g * v.2 i - f i * v.1 ∧
      Ideal.Quotient.mk (Ideal.span {Λ}) g * Ideal.Quotient.mk (Ideal.span {Λ}) v.1 * E' i =
        Ideal.Quotient.mk (Ideal.span {Λ}) ψ' ∧
      (ψ' ≠ 0 → (ψ'.natDegree : ℤ) ≤ srfParamB (∑ j : ι, lam j) d_f d_g t + (Λ.natDegree : ℤ)) := by
  set CWord := srfEval α lam ℓ f g
  set Y := srfTruthLocator hℓ α lam CWord R
  set M := nodalModulus α lam
  have hΛ_ne : Λ ≠ 0 := hΛ ▸ ne_zero_srfErrorLocator hℓ α lam CWord R
  have hY_ne : Y ≠ 0 := ne_zero_srfTruthLocator hℓ α lam CWord R
  have hΛY : Λ * Y = M := hΛ ▸ srfErrorLocator_mul_srfTruthLocator hℓ α lam CWord R
  have hdeg_sum : Λ.natDegree + Y.natDegree = ∑ j : ι, lam j := by
    rw [← natDegree_mul hΛ_ne hY_ne, hΛY, natDegree_nodalModulus]
  have hEi_dvd : Y ∣ srfRowInterp hα lam (R - CWord) i := by
    dsimp only [Y]
    rw [srfRowInterp_sub, srfTruthLocator_comm hℓ α lam CWord R]
    exact srfTruthLocator_dvd_srfRowInterp_sub hℓ hα lam R CWord i
  have hM_dvd : M ∣ (g * v.2 i - f i * v.1) - g * v.1 * srfRowInterp hα lam (R - CWord) i := by
    rw [← Ideal.mem_span_singleton,
      show (g * v.2 i - f i * v.1) - g * v.1 * srfRowInterp hα lam (R - CWord) i =
        g * (v.2 i - v.1 * srfRowInterp hα lam R i) +
          v.1 * (g * srfRowInterp hα lam CWord i - f i) by rw [srfRowInterp_sub]; ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ g (hv.1 i))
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
      rw [mul_comm Y Λ, hΛY, mul_sub, hψ'_mul, show Y * (g * v.1 * qi) = g * v.1 * (Y * qi) by
        ring, hqi_mul]
      exact hM_dvd
    exact (mul_dvd_mul_iff_left hY_ne).mp hmul_dvd
  refine ⟨hψ'_mul, ?_, fun hψ0 ↦ ?_⟩
  · rw [hE' i, ← map_mul, ← map_mul, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact hΛ_dvd
  · have hnum_ne : g * v.2 i - f i * v.1 ≠ 0 := by rw [← hψ'_mul]; exact mul_ne_zero hY_ne hψ0
    have hdeg_num := natDegree_sub_mul_le hnum_ne hg (hv.2.2 i) (hf i) hv.2.1
    rw [← hψ'_mul, natDegree_mul hY_ne hψ0] at hdeg_num
    rw [srfParamB_def]; omega

/-- Every key-equation solution `(φ, ψ) ∈ srfKeyEqSpace` projects modulo `Λ` into `srfBadSet`. -/
theorem mem_srfBadSet_of_mem_srfKeyEqSpace [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hcop : IsCoprime g (nodalModulus α lam))
    {Λ : F[X]} (hΛ : Λ = srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R)
    (E' : Fin ℓ → F[X] ⧸ Ideal.span {Λ})
    (hE' : ∀ i : Fin ℓ, E' i =
      Ideal.Quotient.mk (Ideal.span {Λ})
        (srfRowInterp hα lam (R - srfEval α lam ℓ f g) i /
          srfTruthLocator hℓ α lam (srfEval α lam ℓ f g) R))
    {v : F[X] × (Fin ℓ → F[X])} (hv : v ∈ srfKeyEqSpace hα lam R d_f d_g t) :
    Ideal.Quotient.mk (Ideal.span {Λ}) v.1 ∈
      srfBadSet Λ g E' (srfParamB (∑ j : ι, lam j) d_f d_g t) := by
  rw [mem_srfBadSet_iff]
  intro i
  obtain ⟨_, hmk_eq, hdeg_le⟩ := keyEq_psiPrime_spec hℓ hα lam R hf hg hcop hΛ E' hE' hv i
  set ψ' := (g * v.2 i - f i * v.1) / srfTruthLocator hℓ α lam (srfEval α lam ℓ f g) R
  rw [hmk_eq, Polynomial.mem_polyModDegLe_iff]
  by_cases hψ0 : ψ' = 0
  · rw [hψ0, map_zero, Polynomial.quotRem_zero, degree_zero]; split_ifs <;> simp
  · have hψ'_le := hdeg_le hψ0
    have hnot : ¬ (srfParamB (∑ j : ι, lam j) d_f d_g t + (Λ.natDegree : ℤ) < 0) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, Polynomial.quotRem_mk]
    refine (degree_mod_le_self ψ' Λ).trans ?_
    rw [degree_eq_natDegree hψ0]
    exact_mod_cast (by omega :
      ψ'.natDegree ≤ (srfParamB (∑ j : ι, lam j) d_f d_g t + (Λ.natDegree : ℤ)).toNat)

/-- **Lemma 2.13** (`BaseLemmaRN`, `main.tex:903-937`): under Constraint 2.12 (`c_3`,
`srfParamB < 0`), if `srfBadSet = {0}`, then every solution `(φ, ψ) ∈ srfKeyEqSpace` is a
polynomial multiple of `(Λ * g, Λ * f)`. -/
theorem srfKeyEqSpace_subset_span_of_srfBadSet_eq_zero [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g) (hcop : IsCoprime g (nodalModulus α lam))
    (hc3 : srfParamB (∑ j : ι, lam j) d_f d_g t < 0)
    {Λ : F[X]} (hΛ : Λ = srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R)
    (E' : Fin ℓ → F[X] ⧸ Ideal.span {Λ})
    (hE' : ∀ i : Fin ℓ, E' i =
      Ideal.Quotient.mk (Ideal.span {Λ})
        (srfRowInterp hα lam (R - srfEval α lam ℓ f g) i /
          srfTruthLocator hℓ α lam (srfEval α lam ℓ f g) R))
    (hbad : srfBadSet Λ g E' (srfParamB (∑ j : ι, lam j) d_f d_g t) = {0}) :
    (srfKeyEqSpace hα lam R d_f d_g t : Set (F[X] × (Fin ℓ → F[X]))) ⊆
      {v | ∃ p : F[X], v = (p * (Λ * g), fun i ↦ p * (Λ * f i))} := by
  set CWord := srfEval α lam ℓ f g
  set Y := srfTruthLocator hℓ α lam CWord R
  have hΛY : Λ * Y = nodalModulus α lam := hΛ ▸ srfErrorLocator_mul_srfTruthLocator hℓ α lam CWord R
  intro v hv
  have hv_bad : Ideal.Quotient.mk (Ideal.span {Λ}) v.1 ∈
      srfBadSet Λ g E' (srfParamB (∑ j : ι, lam j) d_f d_g t) :=
    mem_srfBadSet_of_mem_srfKeyEqSpace hℓ hα lam R hf hg hcop hΛ E' hE' hv
  rw [hbad, Set.mem_singleton_iff] at hv_bad
  have hΛ_dvd_v1 : Λ ∣ v.1 := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hv_bad)
  have hmul_eq : ∀ i : Fin ℓ, v.1 * f i = g * v.2 i := fun i ↦ by
    obtain ⟨hψ'_mul, hmk_eq, hdeg_le⟩ :=
      keyEq_psiPrime_spec hℓ hα lam R hf hg hcop hΛ E' hE' hv i
    set ψ' := (g * v.2 i - f i * v.1) / Y
    have hΛ_dvd_ψ' : Λ ∣ ψ' := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← hmk_eq, hv_bad,
        mul_zero, zero_mul]
    have hψ'0 : ψ' = 0 := by
      by_contra hψ0
      have hΛ_le := natDegree_le_of_dvd hΛ_dvd_ψ' hψ0
      have hψ'_le := hdeg_le hψ0
      omega
    have hzero : g * v.2 i - f i * v.1 = 0 := by rw [← hψ'_mul, hψ'0, mul_zero]
    rw [mul_comm v.1 (f i), ← sub_eq_zero.mp hzero]
  obtain ⟨p, hp1, hp2⟩ := exists_mul_eq_of_isReducedTuple hred hmul_eq
  have hcop_gΛ : IsCoprime g Λ := (by rwa [hΛY] : IsCoprime g (Λ * Y)).of_mul_right_left
  have hΛ_dvd_p : Λ ∣ p := hcop_gΛ.symm.dvd_of_dvd_mul_right (hp1 ▸ hΛ_dvd_v1)
  obtain ⟨a, ha⟩ := hΛ_dvd_p
  refine ⟨a, Prod.ext ?_ (funext fun i ↦ ?_)⟩
  · rw [hp1, ha]; ring
  · rw [hp2 i, ha]; ring

/-- Specialized form of `BaseLemmaRN` using `srfErrorQuot hℓ hα lam (R - srfEval α lam ℓ f g)`.
-/
theorem srfKeyEqSpace_subset_span_of_srfBadSet_srfErrorQuot_eq_zero [Fintype ι] {ℓ : ℕ}
    (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    (R : SrfWord F α lam ℓ) {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g) (hcop : IsCoprime g (nodalModulus α lam))
    (hc3 : srfParamB (∑ j : ι, lam j) d_f d_g t < 0)
    (hbad : srfBadSet (srfErrorLocator hℓ α lam (R - srfEval α lam ℓ f g) 0) g
      (srfErrorQuot hℓ hα lam (R - srfEval α lam ℓ f g))
      (srfParamB (∑ j : ι, lam j) d_f d_g t) = {0}) :
    (srfKeyEqSpace hα lam R d_f d_g t : Set (F[X] × (Fin ℓ → F[X]))) ⊆
      {v | ∃ p : F[X],
        v = (p * (srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R * g),
          fun i ↦ p * (srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) R * f i))} := by
  set CWord := srfEval α lam ℓ f g
  have hΛ : srfErrorLocator hℓ α lam (R - CWord) 0 = srfErrorLocator hℓ α lam CWord R := by
    rw [srfErrorLocator_comm hℓ α lam CWord R,
      ← srfErrorLocator_add_left hℓ α lam CWord (R - CWord), add_sub_cancel]
  have hY : srfTruthLocator hℓ α lam (R - CWord) 0 = srfTruthLocator hℓ α lam CWord R := by
    rw [srfTruthLocator_comm hℓ α lam CWord R,
      ← srfTruthLocator_add_left hℓ α lam CWord (R - CWord), add_sub_cancel]
  have hsub := srfKeyEqSpace_subset_span_of_srfBadSet_eq_zero hℓ hα lam R hf hg hred hcop hc3 hΛ
    (srfErrorQuot hℓ hα lam (R - CWord)) (fun i ↦ by rw [srfErrorQuot_def, hY]) hbad
  rwa [hΛ] at hsub

/-- Corollary of Lemmas 2.3 and 2.13: if `srfDecode` fails (`= none`) under Constraint 2.12
(`c_3`) and `srfDist ≤ t`, then the bad-multiplier subspace `srfBadSet` is nontrivial (`≠ {0}`). -/
theorem exists_srfDecode_failure_implies_srfBadSet_ne_zero [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g) (hcop : IsCoprime g (nodalModulus α lam))
    (hdist : srfDist hℓ α lam (srfEval α lam ℓ f g) R ≤ t)
    (hc3 : srfParamB (∑ j : ι, lam j) d_f d_g t < 0)
    (hfail : srfDecode hα lam R d_f d_g t = none) :
    srfBadSet (srfErrorLocator hℓ α lam (R - srfEval α lam ℓ f g) 0) g
      (srfErrorQuot hℓ hα lam (R - srfEval α lam ℓ f g))
      (srfParamB (∑ j : ι, lam j) d_f d_g t) ≠ {0} := fun hzero ↦
  not_mem_span_of_srfDecode_eq_none hℓ hα lam R hf hg hred hcop hdist hfail
    (srfKeyEqSpace_subset_span_of_srfBadSet_srfErrorQuot_eq_zero hℓ hα lam R hf hg hred hcop hc3
      hzero)

private theorem finite_polyQuot [Finite F] {Λ : F[X]} (hΛ : Λ ≠ 0) :
    Finite (F[X] ⧸ Ideal.span {Λ}) := by
  let _ : Fintype F := Fintype.ofFinite F
  exact (Nat.card_pos_iff.mp
    (by rw [Polynomial.natCard_polyQuot hΛ]; exact pow_pos Fintype.card_pos _)).2

/-- Linear-subspace cardinality bound (`main.tex:966-969`): over a finite field `F`, if `Λ ≠ 0`
and `srfBadSet Λ g E' B ≠ {0}`, then `Fintype.card F ≤ Nat.card (srfBadSet Λ g E' B)`. -/
theorem fintypeCard_le_natCard_srfBadSet [Fintype F] {ℓ : ℕ} {Λ g : F[X]}
    (hΛ : Λ ≠ 0) (E' : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) (B : ℤ)
    (hne : srfBadSet Λ g E' B ≠ {0}) :
    Fintype.card F ≤ Nat.card (srfBadSet Λ g E' B) := by
  have hfin_quot : Finite (F[X] ⧸ Ideal.span {Λ}) := finite_polyQuot hΛ
  have hfin_set : Finite (srfBadSet Λ g E' B) := Subtype.finite
  have hex : ∃ φ ∈ srfBadSet Λ g E' B, φ ≠ 0 := by
    by_contra hno; push Not at hno; apply hne; ext φ
    exact ⟨fun h ↦ hno φ h, fun h ↦ (Set.mem_singleton_iff.mp h).symm ▸ zero_mem_srfBadSet Λ g E' B⟩
  obtain ⟨φ₀, hφ₀_mem, hφ₀_ne⟩ := hex
  let ιMap : F → srfBadSet Λ g E' B := fun c ↦
    ⟨c • φ₀, (srfBadSubmodule Λ g E' B).smul_mem c hφ₀_mem⟩
  have hinj : Function.Injective ιMap := fun c₁ c₂ hc ↦ by
    have h1 : c₁ • φ₀ = c₂ • φ₀ := congrArg Subtype.val hc
    have h2 : (c₁ - c₂) • φ₀ = 0 := by rw [sub_smul, h1, sub_self]
    by_contra hne_c
    have h3 := congrArg ((c₁ - c₂)⁻¹ • ·) h2
    rw [smul_zero, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne_c), one_smul] at h3
    exact hφ₀_ne h3
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective ιMap hinj

/-- Nonzero-element cardinality lower bound `(Fintype.card F - 1) ≤ (srfBadSet \ {0}).ncard`
when `Λ ≠ 0` and `srfBadSet ≠ {0}` (`main.tex:974`). -/
theorem fintypeCard_sub_one_le_ncard_srfBadSet_diff_zero [Fintype F] {ℓ : ℕ} {Λ g : F[X]}
    (hΛ : Λ ≠ 0) (E' : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) (B : ℤ)
    (hne : srfBadSet Λ g E' B ≠ {0}) :
    Fintype.card F - 1 ≤ (srfBadSet Λ g E' B \ {0}).ncard := by
  have hfin_quot : Finite (F[X] ⧸ Ideal.span {Λ}) := finite_polyQuot hΛ
  have hfin_sub : (srfBadSet Λ g E' B \ {0}).Finite := Set.toFinite _
  have hcard := fintypeCard_le_natCard_srfBadSet hΛ E' B hne
  have hinsert : insert (0 : F[X] ⧸ Ideal.span {Λ}) (srfBadSet Λ g E' B \ {0}) =
      srfBadSet Λ g E' B := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (zero_mem_srfBadSet Λ g E' B)]
  have hncard : (srfBadSet Λ g E' B).ncard = (srfBadSet Λ g E' B \ {0}).ncard + 1 := by
    nth_rw 1 [← hinsert]
    exact Set.ncard_insert_of_notMem (by simp) hfin_sub
  rw [Nat.card_coe_set_eq] at hcard
  omega

/-- Indicator-sum linear-space inequality (`main.tex:966-976`): for `[Fintype F]`, `Λ ≠ 0`,
`(q - 1) * indicator (S_E ≠ {0}) ≤ ∑ φ ≠ 0, indicator (φ ∈ S_E)`. -/
theorem indicator_srfBadSet_ne_zero_le_sum [Fintype F] {ℓ : ℕ} {Λ g : F[X]}
    (hΛ : Λ ≠ 0) (E' : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) (B : ℤ)
    [Fintype (F[X] ⧸ Ideal.span {Λ})] [DecidableEq (F[X] ⧸ Ideal.span {Λ})]
    [DecidablePred (· ∈ srfBadSet Λ g E' B)] [Decidable (srfBadSet Λ g E' B ≠ {0})] :
    (if srfBadSet Λ g E' B ≠ {0} then Fintype.card F - 1 else 0) ≤
      ∑ φ ∈ (Finset.univ : Finset (F[X] ⧸ Ideal.span {Λ})).filter (· ≠ 0),
        if φ ∈ srfBadSet Λ g E' B then 1 else 0 := by
  split_ifs with hne
  · have hbound := fintypeCard_sub_one_le_ncard_srfBadSet_diff_zero hΛ E' B hne
    have hsum : ∑ φ ∈ (Finset.univ : Finset (F[X] ⧸ Ideal.span {Λ})).filter (· ≠ 0),
        (if φ ∈ srfBadSet Λ g E' B then 1 else 0) =
        ((Finset.univ.filter fun φ : F[X] ⧸ Ideal.span {Λ} ↦
          φ ∈ srfBadSet Λ g E' B ∧ φ ≠ 0)).card := by
      rw [Finset.sum_boole, Nat.cast_id]
      refine congrArg Finset.card ?_
      ext φ; simp [Finset.mem_filter, and_comm]
    have hset : ((Finset.univ.filter fun φ : F[X] ⧸ Ideal.span {Λ} ↦
        φ ∈ srfBadSet Λ g E' B ∧ φ ≠ 0) : Set (F[X] ⧸ Ideal.span {Λ})) =
        srfBadSet Λ g E' B \ {0} := by ext φ; simp [Set.mem_singleton_iff]
    rw [hsum, ← Set.ncard_coe_finset, hset]
    exact hbound
  · exact Nat.zero_le _

/-- Pure algebraic vanishing of `srfBadSet` when `B + Λ.natDegree < 0`, `IsCoprime g Λ`, and
`gcd Λ (gcd_i quotRem Λ (E'_i)) = 1`. -/
theorem srfBadSet_eq_zero_of_coprime_of_lt_zero [DecidableEq F] {ℓ : ℕ} {Λ g : F[X]}
    (E' : Fin ℓ → F[X] ⧸ Ideal.span {Λ}) {B : ℤ} (hcop_g : IsCoprime g Λ)
    (hcop_E : gcd Λ (Finset.univ.gcd fun i : Fin ℓ ↦ Polynomial.quotRem Λ (E' i)) = 1)
    (hlt : B + (Λ.natDegree : ℤ) < 0) :
    srfBadSet Λ g E' B = {0} := by
  ext φ
  rw [Set.mem_singleton_iff, mem_srfBadSet_iff]
  refine ⟨fun hφ ↦ ?_, fun h0 ↦ h0 ▸ zero_mem_srfBadSet Λ g E' B⟩
  have hdeg_sing := Polynomial.polyModDegLe_eq_singleton_zero_of_lt_zero Λ hlt
  have hφE : ∀ i : Fin ℓ, φ * E' i = 0 := fun i ↦ by
    have hi : Ideal.Quotient.mk (Ideal.span {Λ}) g * φ * E' i = 0 := by simpa [hdeg_sing] using hφ i
    rw [mul_assoc] at hi
    exact (isUnit_mk_of_isCoprime hcop_g).mul_right_eq_zero.mp hi
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective φ
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hdvd_gcd : Λ ∣ Finset.univ.gcd fun i : Fin ℓ ↦ p * Polynomial.quotRem Λ (E' i) :=
    Finset.dvd_gcd fun i _ ↦ by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_mul,
        Polynomial.mk_quotRem]
      exact hφE i
  rw [finset_gcd_mul_left] at hdvd_gcd
  exact (isCoprime_of_gcd_eq_one hcop_E).dvd_of_dvd_mul_right
    (hdvd_gcd.trans (mul_dvd_mul_right (normalize_associated p).dvd _))

/-- **Remark (`rmk:unicity`, `main.tex:941-959`)**: when `(2 * t : ℤ) ≤ L - d_f - d_g + 1` and
`srfDist C R ≤ t`, the bad-multiplier subspace `srfBadSet` reduces unconditionally to `{0}`. -/
theorem srfBadSet_eq_zero_of_unicity_bound [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hcop : IsCoprime g (nodalModulus α lam))
    (hdist : srfDist hℓ α lam (srfEval α lam ℓ f g) R ≤ t)
    (huniv : (2 * t : ℤ) ≤ (∑ j : ι, (lam j : ℤ)) - (d_f : ℤ) - (d_g : ℤ) + 1) :
    srfBadSet (srfErrorLocator hℓ α lam (R - srfEval α lam ℓ f g) 0) g
      (srfErrorQuot hℓ hα lam (R - srfEval α lam ℓ f g))
      (srfParamB (∑ j : ι, lam j) d_f d_g t) = {0} := by
  classical
  set CWord := srfEval α lam ℓ f g
  set E := R - CWord
  set Λ := srfErrorLocator hℓ α lam E 0
  have hΛ_eq : Λ = srfErrorLocator hℓ α lam CWord R := by
    dsimp only [Λ]
    rw [srfErrorLocator_comm hℓ α lam CWord R, ← srfErrorLocator_add_left hℓ α lam CWord E,
      add_sub_cancel]
  have hcop' : IsCoprime g (Λ * srfTruthLocator hℓ α lam CWord R) := by
    rwa [hΛ_eq, srfErrorLocator_mul_srfTruthLocator]
  have hΛ_deg : Λ.natDegree ≤ t := by rw [hΛ_eq]; exact srfDist_def hℓ α lam CWord R ▸ hdist
  have hL_cast : (∑ j : ι, (lam j : ℤ)) = ((∑ j : ι, lam j : ℕ) : ℤ) :=
    (Nat.cast_sum Finset.univ lam).symm
  have hlt : srfParamB (∑ j : ι, lam j) d_f d_g t + (Λ.natDegree : ℤ) < 0 := by
    rw [srfParamB_def]; omega
  exact srfBadSet_eq_zero_of_coprime_of_lt_zero (srfErrorQuot hℓ hα lam E) hcop'.of_mul_right_left
    (gcd_srfErrorQuot_eq_one hℓ hα lam E) hlt

/-- **Remark (`rmk:unicity`, `main.tex:941-959`)**: when `(2 * t : ℤ) ≤ L - d_f - d_g + 1` and
`srfDist C R ≤ t`, `srfDecode` succeeds unconditionally and recovers a valid `SRFRwE` solution
evaluating to `C`. -/
theorem srfDecode_eq_some_of_unicity_bound [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g) (hcop : IsCoprime g (nodalModulus α lam))
    (hdist : srfDist hℓ α lam (srfEval α lam ℓ f g) R ≤ t)
    (huniv : (2 * t : ℤ) ≤ (∑ j : ι, (lam j : ℤ)) - (d_f : ℤ) - (d_g : ℤ) + 1) :
    ∃ (ψ' : Fin ℓ → F[X]) (φ' : F[X]),
      srfDecode hα lam R d_f d_g t = some (ψ', φ') ∧
      IsSrfrweSolution hℓ α lam R d_f d_g t ψ' φ' ∧
      srfEval α lam ℓ ψ' φ' = srfEval α lam ℓ f g := by
  have hL_cast : (∑ j : ι, (lam j : ℤ)) = ((∑ j : ι, lam j : ℕ) : ℤ) :=
    (Nat.cast_sum Finset.univ lam).symm
  have hc3 : srfParamB (∑ j : ι, lam j) d_f d_g t < 0 := by rw [srfParamB_def]; omega
  have hbad := srfBadSet_eq_zero_of_unicity_bound hℓ hα lam R hcop hdist huniv
  have hsub := srfKeyEqSpace_subset_span_of_srfBadSet_srfErrorQuot_eq_zero hℓ hα lam R hf hg hred
    hcop hc3 hbad
  exact srfDecode_eq_some_of_subset_span hℓ hα lam R hf hg hred hcop hdist hsub

/-- **Remark (`rmk:unicity`, floor-division phrasing `main.tex:944`)**: if
`(t : ℤ) < ((∑ j : ι, lam j : ℤ) - d_f - d_g + 1) / 2`, then `srfDecode` succeeds unconditionally
and recovers an `SRFRwE` solution evaluating to `C`. -/
theorem srfDecode_eq_some_of_lt_floor_unicity [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g) (hcop : IsCoprime g (nodalModulus α lam))
    (hdist : srfDist hℓ α lam (srfEval α lam ℓ f g) R ≤ t)
    (huniv : (t : ℤ) < ((∑ j : ι, (lam j : ℤ)) - (d_f : ℤ) - (d_g : ℤ) + 1) / 2) :
    ∃ (ψ' : Fin ℓ → F[X]) (φ' : F[X]),
      srfDecode hα lam R d_f d_g t = some (ψ', φ') ∧
      IsSrfrweSolution hℓ α lam R d_f d_g t ψ' φ' ∧
      srfEval α lam ℓ ψ' φ' = srfEval α lam ℓ f g :=
  srfDecode_eq_some_of_unicity_bound hℓ hα lam R hf hg hred hcop hdist (by omega)

/-- Uniqueness of the `SRFRwE` codeword (and tuple up to `Fˣ`) when
`(2 * t : ℤ) ≤ ∑ j, lam j - d_f - d_g + 1`. -/
theorem srfEval_eq_of_isSrfrweSolution_of_unicity_bound [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : SrfWord F α lam ℓ)
    {d_f d_g t : ℕ} {f₁ f₂ : Fin ℓ → F[X]} {g₁ g₂ : F[X]}
    (h1 : IsSrfrweSolution hℓ α lam R d_f d_g t f₁ g₁)
    (h2 : IsSrfrweSolution hℓ α lam R d_f d_g t f₂ g₂)
    (huniv : (2 * t : ℤ) ≤ (∑ j : ι, (lam j : ℤ)) - (d_f : ℤ) - (d_g : ℤ) + 1) :
    srfEval α lam ℓ f₁ g₁ = srfEval α lam ℓ f₂ g₂ ∧
      ∃ u : Fˣ, g₂ = C (u : F) * g₁ ∧ ∀ i : Fin ℓ, f₂ i = C (u : F) * f₁ i := by
  rw [isSrfrweSolution_def] at h1 h2
  set C₁ := srfEval α lam ℓ f₁ g₁
  set C₂ := srfEval α lam ℓ f₂ g₂
  have hC₁ : C₁ ∈ srfCode α lam ℓ d_f d_g :=
    (mem_srfCode_iff α lam ℓ d_f d_g C₁).mpr ⟨f₁, g₁, h1.2.2.1, h1.2.2.2.1, h1.1, h1.2.2.2.2, rfl⟩
  have hC₂ : C₂ ∈ srfCode α lam ℓ d_f d_g :=
    (mem_srfCode_iff α lam ℓ d_f d_g C₂).mpr ⟨f₂, g₂, h2.2.2.1, h2.2.2.2.1, h2.1, h2.2.2.2.2, rfl⟩
  have hL_cast : (∑ j : ι, (lam j : ℤ)) = ((∑ j : ι, lam j : ℕ) : ℤ) :=
    (Nat.cast_sum Finset.univ lam).symm
  have heq : C₁ = C₂ := by
    by_contra hne
    have hmin := lt_srfDist_of_mem_srfCode hℓ hα lam hC₁ hC₂ hne
    have htri : srfDist hℓ α lam C₁ C₂ ≤ 2 * t := by
      calc srfDist hℓ α lam C₁ C₂
          ≤ srfDist hℓ α lam C₁ R + srfDist hℓ α lam R C₂ := srfDist_triangle hℓ α lam C₁ R C₂
        _ = srfDist hℓ α lam C₁ R + srfDist hℓ α lam C₂ R := by rw [srfDist_comm hℓ α lam R C₂]
        _ ≤ t + t := Nat.add_le_add h1.2.1 h2.2.1
        _ = 2 * t := by ring
    omega
  exact ⟨heq, unit_smul_of_srfEval_eq hα lam (by omega) h1.2.2.1 h1.2.2.2.1 h1.1 h1.2.2.2.2
    h2.2.2.1 h2.2.2.2.1 h2.1 h2.2.2.2.2 heq⟩

end BadMultiplierAndUnicity

end Papers.arxiv_2508_05284
