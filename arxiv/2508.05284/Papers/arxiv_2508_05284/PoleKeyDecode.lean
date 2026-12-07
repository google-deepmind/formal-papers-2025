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
public import Papers.arxiv_2508_05284.PoleAmbient
public import Papers.arxiv_2508_05284.PoleMinDist
public import PaperLib.InformationTheory.Coding.RationalFunction.PolynomialQuotient
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.GCDMonoid.Basic

/-!
# Key Equations, Reduced Key Equations, and Unique Decoding for SRF Codes with Poles

This module formalizes the linearized key equations, divisibility and reduction to reduced key
equations, decoding algorithm, failure characterization, and unique decoding below half the minimum
distance for simultaneous rational function codes with poles over a field `F` under standard Lean
axioms:

1. **Pole denominator modulus, CRT lifting, and key equations (`poleDenomModulus`,
   `poleValCrtPoly`, `poleRowInterp`, `srfPoleKeyEqSpace`,
   `poleCodewordKeyTuple_mem_srfPoleKeyEqSpace`)**: defines `M_∞ = ∏ j, (X - α_j)^{v_j}`, the
   CRT interpolants of `(X - α_j)^{v_j}` and `(R j).2 i`, the `F`-linear solution subspace
   `S_R^∞`, its local coordinatewise characterization, and membership of `(Λ g, Λ f)`.
2. **Divisibility `M_∞ ∣ φ` and reduced key equations
   (`poleDenomModulus_dvd_fst_of_mem_srfPoleKeyEqSpace`, `poleRedModulus`, `poleRedRowInterp`,
   `srfPoleRedKeyEqSpace`, `srfPoleKeyEqLinearEquivRed`)**: proves `M_∞ ∣ φ` for every solution
   `(φ, ψ) ∈ S_R^∞` when `R` is reduced, constructs the reduced modulus `M / M_∞` and reduced row
   interpolants `R'_i`, and establishes an `F`-linear equivalence between `srfPoleKeyEqSpace` and
   `srfPoleRedKeyEqSpace`.
3. **Algorithm 2, counterexample, repaired decoder, and unique decoding (`srfPoleDecodeRaw`,
   `srfPoleDecodeRaw_counterexample`, `srfPoleDecode`, `srfPoleDecodeStep_spec`,
   `not_mem_span_of_srfPoleDecode_eq_none`, `srfPoleKeyEqSpace_subset_span_of_unicity_bound`,
   `srfPoleDecode_eq_some_of_unicity_bound`)**: formalizes literal Algorithm 2, exhibits a
   counterexample over `ZMod 2` where the unguarded decoder outputs `φ' = 0`, adds the guard
   `φ' ≠ 0` to repair Algorithm 2 and Lemma 4.15, proves the Lemma 2.3 failure condition, and
   establishes Proposition 4.16 (unique decoding when `2 * t ≤ L - d_f - d_g + 1`).

## Main declarations

* `Papers.arxiv_2508_05284.poleDenomModulus`, `Papers.arxiv_2508_05284.poleValCrtPoly`,
  `Papers.arxiv_2508_05284.poleRowInterp`, `Papers.arxiv_2508_05284.srfPoleKeyEqSpace`,
  `Papers.arxiv_2508_05284.mem_srfPoleKeyEqSpace_iff_local`,
  `Papers.arxiv_2508_05284.poleCodewordKeyTuple_mem_srfPoleKeyEqSpace`.
* `Papers.arxiv_2508_05284.poleDenomModulus_dvd_fst_of_mem_srfPoleKeyEqSpace`,
  `Papers.arxiv_2508_05284.poleRedModulus`, `Papers.arxiv_2508_05284.poleRedRowInterp`,
  `Papers.arxiv_2508_05284.srfPoleRedKeyEqSpace`,
  `Papers.arxiv_2508_05284.srfPoleKeyEqLinearEquivRed`.
* `Papers.arxiv_2508_05284.IsSrfPoleMinKeySol`,
  `Papers.arxiv_2508_05284.srfPoleChosenMinSol`,
  `Papers.arxiv_2508_05284.srfPoleDecodeRawStep`, `Papers.arxiv_2508_05284.srfPoleDecodeRaw`,
  `Papers.arxiv_2508_05284.srfPoleDecodeRaw_counterexample`.
* `Papers.arxiv_2508_05284.srfPoleDecodeStep`, `Papers.arxiv_2508_05284.srfPoleDecode`,
  `Papers.arxiv_2508_05284.srfPoleDecodeStep_spec`,
  `Papers.arxiv_2508_05284.srfPoleDecodeStep_eq_some_of_mem_span`,
  `Papers.arxiv_2508_05284.not_mem_span_of_srfPoleDecode_eq_none`,
  `Papers.arxiv_2508_05284.srfPoleKeyEqSpace_subset_span_of_unicity_bound`,
  `Papers.arxiv_2508_05284.srfPoleDecode_eq_some_of_unicity_bound`,
  `Papers.arxiv_2508_05284.srfPoleDecode_eq_some_of_floor_unicity`.

## Source correspondence

* `arXiv:2508.05284v1` (`main.tex`, lines 1983–2150):
  - Section 4.1 (lines 1986–2033): `poleDenomModulus`, `poleValCrtPoly`,
    `poleRowInterp`, `srfPoleKeyEqSpace`, `mem_srfPoleKeyEqSpace_iff_local`,
    `poleCodewordKeyTuple_mem_srfPoleKeyEqSpace`.
  - Reduced key equations (lines 2034–2049):
    `poleDenomModulus_dvd_fst_of_mem_srfPoleKeyEqSpace`, `poleRedModulus`, `poleRedRowInterp`,
    `srfPoleRedKeyEqSpace`, `srfPoleKeyEqLinearEquivRed`.
  - Algorithm 2 & Lemma 4.15 (lines 2051–2092): `srfPoleDecodeRaw`,
    `srfPoleDecodeRaw_counterexample`, `srfPoleDecode`,
    `srfPoleDecodeStep_spec`, `not_mem_span_of_srfPoleDecode_eq_none`.
  - Proposition 4.16 (lines 2094–2146):
    `srfPoleKeyEqSpace_subset_span_of_unicity_bound`, `srfPoleDecode_eq_some_of_unicity_bound`,
    `srfPoleDecode_eq_some_of_floor_unicity`.

## Formalization notes

* Algorithm 2 and Lemma 4.15 (`main.tex` lines 2055–2090, `arXiv:2508.05284v1`): Algorithm 2
  checks `∂(η) ≤ t`, `∂(φ') < d_g`, and `∂(ψ') < d_f` without verifying `φ' ≠ 0`. Because
  `0.degree = ⊥ < (d_g : WithBot ℕ)`, a reduced received word with `v_j = λ_j` can have a minimal
  solution with `φ = 0` and return `φ' = 0`, refuting Lemma 4.15 (`srfPoleDecodeRaw_counterexample`
  over `ZMod 2`). Adding `φ' ≠ 0` in `srfPoleDecodeStep` / `srfPoleDecode` repairs both Algorithm 2
  and Lemma 4.15 (`srfPoleDecodeStep_spec`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05284

open Polynomial

/-! ### Private Helpers -/

section PrivateHelpers

variable {F ι : Type*} [Field F]

private abbrev qmk (a : F) (k : ℕ) : F[X] →+* F[X] ⧸ Ideal.span {(X - C a) ^ k} :=
  Ideal.Quotient.mk (Ideal.span {(X - C a) ^ k})

private lemma natDegree_prod_X_sub_C_pow [Fintype ι] (α : ι → F) (e : ι → ℕ) :
    (∏ j : ι, (X - C (α j)) ^ e j).natDegree = ∑ j : ι, e j := by
  rw [natDegree_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow _]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma prod_X_sub_C_pow_dvd_of_forall_dvd [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (e : ι → ℕ) {p : F[X]}
    (hp : ∀ j : ι, (X - C (α j)) ^ e j ∣ p) :
    (∏ j : ι, (X - C (α j)) ^ e j) ∣ p :=
  Finset.prod_dvd_of_coprime (fun _ _ _ _ hij ↦ (pairwise_coprime_X_sub_C hα hij).pow)
    fun j _ ↦ hp j

private lemma finset_gcd_mul_left {β : Type*} [DecidableEq F]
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

private lemma degree_C_mul_le_self (c : F) (p : F[X]) : (C c * p).degree ≤ p.degree := by
  rw [← smul_eq_C_mul]
  exact degree_smul_le c p

private lemma degree_mul_lt_add_of_lt_of_le {p q : F[X]} {a b : ℕ}
    (hp : p.degree < (a : WithBot ℕ)) (hq : q.degree ≤ (b : WithBot ℕ)) :
    (p * q).degree < ((a + b : ℕ) : WithBot ℕ) := by
  rcases eq_or_ne p 0 with rfl | hp0; · simp
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  have ha : p.natDegree < a := (natDegree_lt_iff_degree_lt hp0).mpr hp
  have hb : q.natDegree ≤ b := natDegree_le_of_degree_le hq
  rw [degree_eq_natDegree (mul_ne_zero hp0 hq0), natDegree_mul hp0 hq0, Nat.cast_lt]
  omega

private lemma natDegree_mul_le_of_degree_lt {p q : F[X]} {m n : ℕ}
    (hpq : p * q ≠ 0) (hp : p.degree < (m : WithBot ℕ)) (hq : q.degree < (n : WithBot ℕ)) :
    ((p * q).natDegree : ℤ) ≤ (m : ℤ) + (n : ℤ) - 2 := by
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hpq
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hpq
  have hm : p.natDegree < m := (natDegree_lt_iff_degree_lt hp0).mpr hp
  have hn : q.natDegree < n := (natDegree_lt_iff_degree_lt hq0).mpr hq
  rw [natDegree_mul hp0 hq0]
  omega

private lemma natDegree_sub_mul_le {g ψ f φ : F[X]} {d_f d_g t : ℕ}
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

private lemma quotModPow_mk_eq_zero_iff [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (e : ι → ℕ) (p : F[X]) :
    Ideal.Quotient.mk (Ideal.span {∏ j : ι, (X - C (α j)) ^ e j}) p = 0 ↔
      ∀ j : ι, Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ e j}) p = 0 := by
  rw [← (Polynomial.quotModPowEquivPi hα e).injective.eq_iff, map_zero,
    Polynomial.quotModPowEquivPi_mk, funext_iff]
  rfl

end PrivateHelpers

/-! ### 1. Pole Denominator Modulus, CRT Lifting, and Key Equations -/

section PoleKeyEquations

variable {F ι : Type*} [Field F]

/-- Pole denominator modulus `M_∞(X) = ∏ j : ι, (X - C (α j)) ^ (R j).1.1`. -/
def poleDenomModulus [Fintype ι] (α : ι → F) {lam : ι → ℕ} {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) : F[X] :=
  ∏ j : ι, (X - C (α j)) ^ (R j).1.1

/-- Definitional expansion of `poleDenomModulus`. -/
theorem poleDenomModulus_def [Fintype ι] (α : ι → F) {lam : ι → ℕ} {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) :
    poleDenomModulus α R = ∏ j : ι, (X - C (α j)) ^ (R j).1.1 := by rfl

/-- `poleDenomModulus α R` is monic. -/
theorem monic_poleDenomModulus [Fintype ι] (α : ι → F) {lam : ι → ℕ} {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) : (poleDenomModulus α R).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow _

/-- `poleDenomModulus α R` is nonzero. -/
theorem ne_zero_poleDenomModulus [Fintype ι] (α : ι → F) {lam : ι → ℕ} {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) : poleDenomModulus α R ≠ 0 :=
  (monic_poleDenomModulus α R).ne_zero

/-- The degree `(poleDenomModulus α R).natDegree` equals `∑ j : ι, (R j).1.1`. -/
@[simp, grind =]
theorem natDegree_poleDenomModulus [Fintype ι] (α : ι → F) {lam : ι → ℕ} {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) :
    (poleDenomModulus α R).natDegree = ∑ j : ι, (R j).1.1 :=
  natDegree_prod_X_sub_C_pow α fun j ↦ (R j).1.1

/-- `poleDenomModulus α R` divides `nodalModulus α lam`. -/
theorem poleDenomModulus_dvd_nodal [Fintype ι] (α : ι → F) {lam : ι → ℕ} {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) : poleDenomModulus α R ∣ nodalModulus α lam := by
  rw [poleDenomModulus_def, nodalModulus_def]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ pow_dvd_pow _ (R j).1.2

/-- CRT lifting `CRT_M((X - α_j) ^ v_j)` of the local pole power factors modulo
`nodalModulus α lam`. -/
def poleValCrtPoly [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) : F[X] :=
  Polynomial.quotRem (nodalModulus α lam)
    ((Polynomial.quotModPowEquivPi hα lam).symm fun j ↦
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) ((X - C (α j)) ^ (R j).1.1))

/-- Definitional expansion of `poleValCrtPoly`. -/
theorem poleValCrtPoly_def [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) :
    poleValCrtPoly hα lam R =
      Polynomial.quotRem (nodalModulus α lam)
        ((Polynomial.quotModPowEquivPi hα lam).symm fun j ↦
          Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
            ((X - C (α j)) ^ (R j).1.1)) := by rfl

/-- Local reduction of `poleValCrtPoly hα lam R` modulo `(X - C (α j)) ^ lam j`. -/
@[simp]
theorem mk_poleValCrtPoly [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (j : ι) :
    Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (poleValCrtPoly hα lam R) =
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) ((X - C (α j)) ^ (R j).1.1) := by
  rw [poleValCrtPoly_def]
  simp only [nodalModulus_def, Polynomial.quotModPowEquivPi_def]
  exact Polynomial.mk_quotRem_quotProdEquivPi_symm
    (fun _ _ hij ↦ (pairwise_coprime_X_sub_C hα hij).pow)
    (fun k ↦ Ideal.Quotient.mk (Ideal.span {(X - C (α k)) ^ lam k})
      ((X - C (α k)) ^ (R k).1.1)) j

/-- `poleValCrtPoly hα lam R` has degree strictly less than `nodalModulus α lam`. -/
theorem degree_poleValCrtPoly_lt [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) :
    (poleValCrtPoly hα lam R).degree < (nodalModulus α lam).degree := by
  rw [poleValCrtPoly_def]
  exact Polynomial.degree_quotRem_lt (ne_zero_nodalModulus α lam) _

/-- `poleDenomModulus α R` divides `poleValCrtPoly hα lam R`. -/
theorem poleDenomModulus_dvd_poleValCrtPoly [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) :
    poleDenomModulus α R ∣ poleValCrtPoly hα lam R := by
  rw [poleDenomModulus_def]
  refine prod_X_sub_C_pow_dvd_of_forall_dvd hα _ fun j ↦ ?_
  have hmk : qmk (α j) (lam j) (poleValCrtPoly hα lam R - (X - C (α j)) ^ (R j).1.1) = 0 := by
    rw [map_sub, mk_poleValCrtPoly, sub_self]
  have hdvd : (X - C (α j)) ^ lam j ∣ poleValCrtPoly hα lam R - (X - C (α j)) ^ (R j).1.1 :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
  have hpow : (X - C (α j)) ^ (R j).1.1 ∣ poleValCrtPoly hα lam R - (X - C (α j)) ^ (R j).1.1 :=
    (pow_dvd_pow (X - C (α j)) (R j).1.2).trans hdvd
  simpa using dvd_add hpow (dvd_refl _)

/-- CRT row interpolant `R_i ∈ F[X]` of degree `< ∂(nodalModulus α lam)` lifting the residue
coordinates `j ↦ (R j).2 i`. -/
def poleRowInterp [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (i : Fin ℓ) : F[X] :=
  Polynomial.quotRem (nodalModulus α lam)
    ((Polynomial.quotModPowEquivPi hα lam).symm fun j ↦ (R j).2 i)

/-- Definitional expansion of `poleRowInterp`. -/
theorem poleRowInterp_def [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (i : Fin ℓ) :
    poleRowInterp hα lam R i =
      Polynomial.quotRem (nodalModulus α lam)
        ((Polynomial.quotModPowEquivPi hα lam).symm fun j ↦ (R j).2 i) := by rfl

/-- Local reduction of `poleRowInterp hα lam R i` modulo `(X - C (α j)) ^ lam j` recovers
`(R j).2 i`. -/
@[simp]
theorem mk_poleRowInterp [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (j : ι) (i : Fin ℓ) :
    Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (poleRowInterp hα lam R i) =
      (R j).2 i := by
  rw [poleRowInterp_def]
  simp only [nodalModulus_def, Polynomial.quotModPowEquivPi_def]
  exact Polynomial.mk_quotRem_quotProdEquivPi_symm
    (fun _ _ hij ↦ (pairwise_coprime_X_sub_C hα hij).pow) (fun k ↦ (R k).2 i) j

/-- `poleRowInterp hα lam R i` has degree strictly less than `nodalModulus α lam`. -/
theorem degree_poleRowInterp_lt [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (i : Fin ℓ) :
    (poleRowInterp hα lam R i).degree < (nodalModulus α lam).degree := by
  rw [poleRowInterp_def]
  exact Polynomial.degree_quotRem_lt (ne_zero_nodalModulus α lam) _

/-- `F`-linear solution subspace `S_R^∞` of linearized key-equation pairs `(φ, ψ)` satisfying
`CRT_M((X - α_j)^{v_j}) * ψ_i ≡ φ * R_i (mod M)`, `∂(φ) < d_g + t`, and `∀ i, ∂(ψ_i) < d_f + t`.
-/
def srfPoleKeyEqSpace [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ) :
    Submodule F (F[X] × (Fin ℓ → F[X])) where
  carrier := {v |
    (∀ i : Fin ℓ,
      Ideal.Quotient.mk (Ideal.span {nodalModulus α lam})
        (poleValCrtPoly hα lam R * v.2 i - v.1 * poleRowInterp hα lam R i) = 0) ∧
    v.1.degree < ((d_g + t : ℕ) : WithBot ℕ) ∧
    ∀ i : Fin ℓ, (v.2 i).degree < ((d_f + t : ℕ) : WithBot ℕ)}
  zero_mem' := ⟨fun _ ↦ by simp, by simp, fun _ ↦ by simp⟩
  add_mem' {u v} hu hv := by
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      have hadd : poleValCrtPoly hα lam R * (u.2 i + v.2 i) -
          (u.1 + v.1) * poleRowInterp hα lam R i =
          (poleValCrtPoly hα lam R * u.2 i - u.1 * poleRowInterp hα lam R i) +
            (poleValCrtPoly hα lam R * v.2 i - v.1 * poleRowInterp hα lam R i) := by ring
      rw [hadd, map_add, hu.1 i, hv.1 i, add_zero]
    · exact (degree_add_le _ _).trans_lt (max_lt hu.2.1 hv.2.1)
    · exact (degree_add_le _ _).trans_lt (max_lt (hu.2.2 i) (hv.2.2 i))
  smul_mem' c {v} hv := by
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_C_mul]
      have hsmul : poleValCrtPoly hα lam R * (C c * v.2 i) -
          (C c * v.1) * poleRowInterp hα lam R i =
          C c * (poleValCrtPoly hα lam R * v.2 i - v.1 * poleRowInterp hα lam R i) := by ring
      rw [hsmul, map_mul, hv.1 i, mul_zero]
    · exact (degree_smul_le c v.1).trans_lt hv.2.1
    · exact (degree_smul_le c (v.2 i)).trans_lt (hv.2.2 i)

/-- Membership characterization for `srfPoleKeyEqSpace`. -/
@[simp, grind =]
theorem mem_srfPoleKeyEqSpace_iff [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ)
    (v : F[X] × (Fin ℓ → F[X])) :
    v ∈ srfPoleKeyEqSpace hα lam R d_f d_g t ↔
      (∀ i : Fin ℓ,
        Ideal.Quotient.mk (Ideal.span {nodalModulus α lam})
          (poleValCrtPoly hα lam R * v.2 i - v.1 * poleRowInterp hα lam R i) = 0) ∧
      v.1.degree < ((d_g + t : ℕ) : WithBot ℕ) ∧
      ∀ i : Fin ℓ, (v.2 i).degree < ((d_f + t : ℕ) : WithBot ℕ) := by rfl

/-- Local coordinatewise characterization of membership in `srfPoleKeyEqSpace`. -/
theorem mem_srfPoleKeyEqSpace_iff_local [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ)
    (d_f d_g t : ℕ) (φ : F[X]) (ψ : Fin ℓ → F[X]) :
    (φ, ψ) ∈ srfPoleKeyEqSpace hα lam R d_f d_g t ↔
      φ.degree < ((d_g + t : ℕ) : WithBot ℕ) ∧
      (∀ i : Fin ℓ, (ψ i).degree < ((d_f + t : ℕ) : WithBot ℕ)) ∧
      ∀ (j : ι) (i : Fin ℓ),
        Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j})
            ((X - C (α j)) ^ (R j).1.1 * ψ i) -
          Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) φ * (R j).2 i = 0 := by
  rw [mem_srfPoleKeyEqSpace_iff]
  dsimp only
  have hloc : (∀ i : Fin ℓ,
      Ideal.Quotient.mk (Ideal.span {nodalModulus α lam})
        (poleValCrtPoly hα lam R * ψ i - φ * poleRowInterp hα lam R i) = 0) ↔
      ∀ (j : ι) (i : Fin ℓ),
        qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * ψ i) -
          qmk (α j) (lam j) φ * (R j).2 i = 0 := by
    rw [nodalModulus_def]
    simp only [quotModPow_mk_eq_zero_iff hα lam]
    simp only [map_sub, map_mul, mk_poleValCrtPoly, mk_poleRowInterp]
    exact forall_comm
  rw [hloc, and_comm, and_assoc]

/-- Characterization of `srfPoleKeyEqSpace` in terms of `poleShiftedErrorCol`. -/
theorem mem_srfPoleKeyEqSpace_iff_poleShiftedErrorCol [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ)
    (d_f d_g t : ℕ) (v : F[X] × (Fin ℓ → F[X])) :
    v ∈ srfPoleKeyEqSpace hα lam R d_f d_g t ↔
      v.1.degree < ((d_g + t : ℕ) : WithBot ℕ) ∧
      (∀ i : Fin ℓ, (v.2 i).degree < ((d_f + t : ℕ) : WithBot ℕ)) ∧
      ∀ (j : ι) (i : Fin ℓ), poleShiftedErrorCol α lam R v.2 v.1 j i = 0 := by
  simpa only [poleShiftedErrorCol_def] using
    mem_srfPoleKeyEqSpace_iff_local hα lam R d_f d_g t v.1 v.2

/-- When `poleDist (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ ≤ t` for reduced `(f, g)` and `R`, the
target tuple `(Λ * g, Λ * f)` lies in `srfPoleKeyEqSpace hα lam R d_f d_g t`. -/
theorem poleCodewordKeyTuple_mem_srfPoleKeyEqSpace [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : PoleRawWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hR : IsReducedPoleRaw α lam R)
    (hdist : poleDist hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ ≤ t) :
    (poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ * g,
      fun i ↦ poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ * f i) ∈
      srfPoleKeyEqSpace hα lam R d_f d_g t := by
  set CWord := multiPrecEvalWord α lam ℓ f g
  set Λ := poleErrorLocator hℓ α lam CWord ⟦R⟧
  have hΛ_deg : Λ.degree ≤ (t : WithBot ℕ) := by
    rw [degree_eq_natDegree (ne_zero_poleErrorLocator hℓ α lam CWord ⟦R⟧)]
    exact WithBot.coe_le_coe.mpr (poleDist_def hℓ α lam CWord ⟦R⟧ ▸ hdist)
  rw [mem_srfPoleKeyEqSpace_iff_local]
  refine ⟨?_, fun i ↦ ?_, fun j i ↦ ?_⟩
  · rw [mul_comm Λ g]
    exact degree_mul_lt_add_of_lt_of_le hg hΛ_deg
  · rw [mul_comm Λ (f i)]
    exact degree_mul_lt_add_of_lt_of_le (hf i) hΛ_deg
  · set μ := poleErrorVal hℓ α lam CWord ⟦R⟧ j
    have hμ_le : μ ≤ lam j := poleErrorVal_le hℓ α lam CWord ⟦R⟧ j
    have hμ_eq : μ = Polynomial.vecTruncVal hℓ (α j) (lam j)
        (poleShiftedErrorCol α lam R f g j) := by
      dsimp only [μ, CWord]
      rw [poleErrorVal_comm, multiPrecEvalWord_def,
        poleErrorVal_mk_of_isReducedPoleRaw hℓ α lam hR
          (isReducedPoleRaw_multiPrecEval α lam ℓ hred) j,
        vecTruncVal_poleShiftedErrorCol_eq hℓ α lam R hred j]
    have hcol_ge : μ ≤ Polynomial.quotTruncVal (α j) (lam j)
        (poleShiftedErrorCol α lam R f g j i) := by
      rw [hμ_eq]
      exact Polynomial.vecTruncVal_le_quotTruncVal hℓ (α j) (lam j) _ i
    obtain ⟨_, y, hy⟩ := (Polynomial.le_quotTruncVal_iff (α j) μ (lam j) _).mp hcol_ge
    obtain ⟨q, hq⟩ : (X - C (α j)) ^ (lam j - μ) ∣ Λ := by
      dsimp only [Λ]
      rw [poleErrorLocator_def]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hzero : qmk (α j) (lam j) ((X - C (α j)) ^ lam j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hrew : qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * (Λ * f i)) -
        qmk (α j) (lam j) (Λ * g) * (R j).2 i =
        qmk (α j) (lam j) Λ * poleShiftedErrorCol α lam R f g j i := by
      simp only [poleShiftedErrorCol_def, map_mul]
      ring
    rw [hrew, hy, hq, map_mul]
    calc qmk (α j) (lam j) ((X - C (α j)) ^ (lam j - μ)) * qmk (α j) (lam j) q *
          (qmk (α j) (lam j) ((X - C (α j)) ^ μ) * y)
        = qmk (α j) (lam j) ((X - C (α j)) ^ (lam j - μ) * (X - C (α j)) ^ μ) *
            (qmk (α j) (lam j) q * y) := by rw [map_mul]; ring
      _ = 0 := by rw [← pow_add, Nat.sub_add_cancel hμ_le, hzero, zero_mul]

end PoleKeyEquations

/-! ### 2. Divisibility `M_∞ ∣ φ` and Reduced Key Equations -/

section ReducedPoleKeyEquations

variable {F ι : Type*} [Field F]

/-- When `R` is reduced, every solution `(φ, ψ) ∈ srfPoleKeyEqSpace` satisfies
`poleDenomModulus α R ∣ φ`. -/
theorem poleDenomModulus_dvd_fst_of_mem_srfPoleKeyEqSpace [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {ℓ : ℕ}
    {R : PoleRawWord F α lam ℓ} (hR : IsReducedPoleRaw α lam R)
    {d_f d_g t : ℕ} {v : F[X] × (Fin ℓ → F[X])}
    (hv : v ∈ srfPoleKeyEqSpace hα lam R d_f d_g t) :
    poleDenomModulus α R ∣ v.1 := by
  rw [poleDenomModulus_def]
  refine prod_X_sub_C_pow_dvd_of_forall_dvd hα _ fun j ↦ ?_
  by_cases hv0 : (R j).1.1 = 0
  · rw [hv0, pow_zero]; exact one_dvd _
  · obtain ⟨i₀, hi₀⟩ := (isReducedPoleRaw_def α lam R).mp hR j (Nat.pos_of_ne_zero hv0)
    have hloc := ((mem_srfPoleKeyEqSpace_iff_local hα lam R d_f d_g t v.1 v.2).mp hv).2.2 j i₀
    let r := Polynomial.quotRem ((X - C (α j)) ^ lam j) ((R j).2 i₀)
    have hmk_r : qmk (α j) (lam j) r = (R j).2 i₀ :=
      Polynomial.mk_quotRem ((X - C (α j)) ^ lam j) ((R j).2 i₀)
    rw [← hmk_r, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hloc
    have hpow_dvd : (X - C (α j)) ^ (R j).1.1 ∣ v.1 * r := by
      have h1 : (X - C (α j)) ^ (R j).1.1 ∣
          (X - C (α j)) ^ (R j).1.1 * v.2 i₀ - v.1 * r :=
        (pow_dvd_pow (X - C (α j)) (R j).1.2).trans hloc
      have h2 := dvd_sub (dvd_mul_right ((X - C (α j)) ^ (R j).1.1) (v.2 i₀)) h1
      simpa using h2
    have hcop : IsCoprime ((X - C (α j)) ^ (R j).1.1) r :=
      ((irreducible_X_sub_C (α j)).coprime_iff_not_dvd.mpr hi₀).pow_left
    exact hcop.dvd_of_dvd_mul_right hpow_dvd

/-- Reduced nodal modulus `M / M_∞ = nodalModulus α lam / poleDenomModulus α R`. -/
def poleRedModulus [Fintype ι] (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) : F[X] :=
  nodalModulus α lam / poleDenomModulus α R

/-- Definitional expansion of `poleRedModulus`. -/
theorem poleRedModulus_def [Fintype ι] (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) :
    poleRedModulus α lam R = nodalModulus α lam / poleDenomModulus α R := by rfl

/-- Product formula `poleRedModulus α lam R = ∏ j : ι, (X - C (α j)) ^ (lam j - (R j).1.1)`. -/
theorem poleRedModulus_eq_prod [Fintype ι] (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) :
    poleRedModulus α lam R = ∏ j : ι, (X - C (α j)) ^ (lam j - (R j).1.1) := by
  have hprod : poleDenomModulus α R * ∏ j : ι, (X - C (α j)) ^ (lam j - (R j).1.1) =
      nodalModulus α lam := by
    rw [poleDenomModulus_def, nodalModulus_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_add, Nat.add_sub_cancel' (R j).1.2]
  rw [poleRedModulus_def, ← hprod]
  exact mul_div_cancel_left₀ _ (ne_zero_poleDenomModulus α R)

/-- Factorization `poleDenomModulus α R * poleRedModulus α lam R = nodalModulus α lam`. -/
theorem poleDenomModulus_mul_poleRedModulus [Fintype ι] (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) :
    poleDenomModulus α R * poleRedModulus α lam R = nodalModulus α lam :=
  EuclideanDomain.mul_div_cancel' (ne_zero_poleDenomModulus α R) (poleDenomModulus_dvd_nodal α R)

/-- `poleRedModulus α lam R` is monic. -/
theorem monic_poleRedModulus [Fintype ι] (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) : (poleRedModulus α lam R).Monic := by
  rw [poleRedModulus_eq_prod]
  exact monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow _

/-- `poleRedModulus α lam R` is nonzero. -/
theorem ne_zero_poleRedModulus [Fintype ι] (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) : poleRedModulus α lam R ≠ 0 :=
  (monic_poleRedModulus α lam R).ne_zero

/-- Degree formula `(poleRedModulus α lam R).natDegree = ∑ j : ι, (lam j - (R j).1.1)`. -/
@[simp, grind =]
theorem natDegree_poleRedModulus [Fintype ι] (α : ι → F) (lam : ι → ℕ) {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) :
    (poleRedModulus α lam R).natDegree = ∑ j : ι, (lam j - (R j).1.1) := by
  rw [poleRedModulus_eq_prod]
  exact natDegree_prod_X_sub_C_pow α fun j ↦ lam j - (R j).1.1

/-- Reduced CRT row interpolant `R'_i ∈ F[X]` modulo `M / M_∞` matching
`(M_∞ / (X - α_j)^{v_j}) * r_{i,j} mod (X - α_j)^{λ_j - v_j}` at every `j`. -/
def poleRedRowInterp [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (i : Fin ℓ) : F[X] :=
  Polynomial.quotRem (∏ j : ι, (X - C (α j)) ^ (lam j - (R j).1.1))
    ((Polynomial.quotModPowEquivPi hα fun j ↦ lam j - (R j).1.1).symm fun j ↦
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ (lam j - (R j).1.1)})
        ((poleDenomModulus α R / (X - C (α j)) ^ (R j).1.1) *
          Polynomial.quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)))

/-- Definitional expansion of `poleRedRowInterp`. -/
theorem poleRedRowInterp_def [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (i : Fin ℓ) :
    poleRedRowInterp hα lam R i =
      Polynomial.quotRem (∏ j : ι, (X - C (α j)) ^ (lam j - (R j).1.1))
        ((Polynomial.quotModPowEquivPi hα fun j ↦ lam j - (R j).1.1).symm fun j ↦
          Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ (lam j - (R j).1.1)})
            ((poleDenomModulus α R / (X - C (α j)) ^ (R j).1.1) *
              Polynomial.quotRem ((X - C (α j)) ^ lam j) ((R j).2 i))) := by rfl

/-- Local modular reduction of `poleRedRowInterp hα lam R i` at `(α j, lam j - (R j).1.1)`. -/
@[simp]
theorem mk_poleRedRowInterp [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (j : ι) (i : Fin ℓ) :
    Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ (lam j - (R j).1.1)})
        (poleRedRowInterp hα lam R i) =
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ (lam j - (R j).1.1)})
        ((poleDenomModulus α R / (X - C (α j)) ^ (R j).1.1) *
          Polynomial.quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)) := by
  rw [poleRedRowInterp_def, Polynomial.quotModPowEquivPi_def]
  exact Polynomial.mk_quotRem_quotProdEquivPi_symm
    (fun _ _ hij ↦ (pairwise_coprime_X_sub_C hα hij).pow) _ j

/-- `poleRedRowInterp hα lam R i` has degree strictly less than `poleRedModulus α lam R`. -/
theorem degree_poleRedRowInterp_lt [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (i : Fin ℓ) :
    (poleRedRowInterp hα lam R i).degree < (poleRedModulus α lam R).degree := by
  rw [poleRedRowInterp_def]
  conv_rhs => rw [poleRedModulus_eq_prod]
  exact Polynomial.degree_quotRem_lt
    (by rw [← poleRedModulus_eq_prod]; exact ne_zero_poleRedModulus α lam R) _

/-- `F`-linear subspace of reduced key-equation solutions `(φ', ψ)` satisfying
`ψ_i ≡ φ' * R'_i (mod M / M_∞)`, `∂(M_∞ * φ') < d_g + t`, and `∀ i, ∂(ψ_i) < d_f + t`. -/
def srfPoleRedKeyEqSpace [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ) :
    Submodule F (F[X] × (Fin ℓ → F[X])) where
  carrier := {v |
    (∀ i : Fin ℓ,
      Ideal.Quotient.mk (Ideal.span {nodalModulus α lam / poleDenomModulus α R})
        (v.2 i - v.1 * poleRedRowInterp hα lam R i) = 0) ∧
    (poleDenomModulus α R * v.1).degree < ((d_g + t : ℕ) : WithBot ℕ) ∧
    ∀ i : Fin ℓ, (v.2 i).degree < ((d_f + t : ℕ) : WithBot ℕ)}
  zero_mem' := ⟨fun _ ↦ by simp, by simp, fun _ ↦ by simp⟩
  add_mem' {u v} hu hv := by
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      have hadd : (u.2 i + v.2 i) - (u.1 + v.1) * poleRedRowInterp hα lam R i =
          (u.2 i - u.1 * poleRedRowInterp hα lam R i) +
            (v.2 i - v.1 * poleRedRowInterp hα lam R i) := by ring
      rw [hadd, map_add, hu.1 i, hv.1 i, add_zero]
    · rw [Prod.fst_add, mul_add]
      exact (degree_add_le _ _).trans_lt (max_lt hu.2.1 hv.2.1)
    · exact (degree_add_le _ _).trans_lt (max_lt (hu.2.2 i) (hv.2.2 i))
  smul_mem' c {v} hv := by
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_C_mul]
      have hsmul : C c * v.2 i - (C c * v.1) * poleRedRowInterp hα lam R i =
          C c * (v.2 i - v.1 * poleRedRowInterp hα lam R i) := by ring
      rw [hsmul, map_mul, hv.1 i, mul_zero]
    · simp only [Prod.smul_fst, smul_eq_C_mul]
      rw [mul_left_comm]
      exact (degree_C_mul_le_self c _).trans_lt hv.2.1
    · exact (degree_smul_le c (v.2 i)).trans_lt (hv.2.2 i)

/-- Membership characterization for `srfPoleRedKeyEqSpace`. -/
@[simp, grind =]
theorem mem_srfPoleRedKeyEqSpace_iff [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ)
    (v : F[X] × (Fin ℓ → F[X])) :
    v ∈ srfPoleRedKeyEqSpace hα lam R d_f d_g t ↔
      (∀ i : Fin ℓ,
        Ideal.Quotient.mk (Ideal.span {nodalModulus α lam / poleDenomModulus α R})
          (v.2 i - v.1 * poleRedRowInterp hα lam R i) = 0) ∧
      (poleDenomModulus α R * v.1).degree < ((d_g + t : ℕ) : WithBot ℕ) ∧
      ∀ i : Fin ℓ, (v.2 i).degree < ((d_f + t : ℕ) : WithBot ℕ) := by rfl

/-- Degree-bound equivalence for `poleDenomModulus α R * φ'`. -/
theorem degree_poleDenomModulus_mul_lt_iff [Fintype ι] (α : ι → F) {lam : ι → ℕ} {ℓ : ℕ}
    (R : PoleRawWord F α lam ℓ) (d_g t : ℕ) (φ' : F[X]) :
    (poleDenomModulus α R * φ').degree < ((d_g + t : ℕ) : WithBot ℕ) ↔
      if (poleDenomModulus α R).natDegree ≤ d_g + t then
        φ'.degree < ((d_g + t - (poleDenomModulus α R).natDegree : ℕ) : WithBot ℕ)
      else φ' = 0 := by
  by_cases hφ0 : φ' = 0
  · subst hφ0; split_ifs <;> simp
  · have hM0 : poleDenomModulus α R ≠ 0 := ne_zero_poleDenomModulus α R
    have hmul0 : poleDenomModulus α R * φ' ≠ 0 := mul_ne_zero hM0 hφ0
    rw [degree_eq_natDegree hmul0, natDegree_mul hM0 hφ0, degree_eq_natDegree hφ0]
    split_ifs with hle
    · simp only [Nat.cast_lt]; omega
    · simp only [Nat.cast_lt, hφ0, iff_false, not_lt]; omega

/-- Membership characterization for `srfPoleRedKeyEqSpace` with explicit degree threshold
`d_g + t - ∂(M_∞)`. -/
theorem mem_srfPoleRedKeyEqSpace_iff_natDegree [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ)
    (d_f d_g t : ℕ) (v : F[X] × (Fin ℓ → F[X])) :
    v ∈ srfPoleRedKeyEqSpace hα lam R d_f d_g t ↔
      (∀ i : Fin ℓ,
        Ideal.Quotient.mk (Ideal.span {poleRedModulus α lam R})
          (v.2 i - v.1 * poleRedRowInterp hα lam R i) = 0) ∧
      (if (poleDenomModulus α R).natDegree ≤ d_g + t then
        v.1.degree < ((d_g + t - (poleDenomModulus α R).natDegree : ℕ) : WithBot ℕ)
      else v.1 = 0) ∧
      ∀ i : Fin ℓ, (v.2 i).degree < ((d_f + t : ℕ) : WithBot ℕ) := by
  rw [mem_srfPoleRedKeyEqSpace_iff, poleRedModulus_def,
    degree_poleDenomModulus_mul_lt_iff α R d_g t v.1]

/-- Key equivalence: `(M_∞ * φ', ψ) ∈ srfPoleKeyEqSpace` if and only if
`(φ', ψ) ∈ srfPoleRedKeyEqSpace`. -/
theorem mul_poleDenomModulus_mem_srfPoleKeyEqSpace_iff [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ)
    (d_f d_g t : ℕ) (φ' : F[X]) (ψ : Fin ℓ → F[X]) :
    (poleDenomModulus α R * φ', ψ) ∈ srfPoleKeyEqSpace hα lam R d_f d_g t ↔
      (φ', ψ) ∈ srfPoleRedKeyEqSpace hα lam R d_f d_g t := by
  rw [mem_srfPoleKeyEqSpace_iff_local, mem_srfPoleRedKeyEqSpace_iff]
  dsimp only
  have hcongr : (∀ (j : ι) (i : Fin ℓ),
      qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * ψ i) -
        qmk (α j) (lam j) (poleDenomModulus α R * φ') * (R j).2 i = 0) ↔
      ∀ i : Fin ℓ,
        Ideal.Quotient.mk (Ideal.span {nodalModulus α lam / poleDenomModulus α R})
          (ψ i - φ' * poleRedRowInterp hα lam R i) = 0 := by
    rw [forall_comm]
    refine forall_congr' fun i ↦ ?_
    rw [← poleRedModulus_def, poleRedModulus_eq_prod,
      quotModPow_mk_eq_zero_iff hα (fun j ↦ lam j - (R j).1.1)]
    refine forall_congr' fun j ↦ ?_
    let v := (R j).1.1
    let r := Polynomial.quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)
    let mInfJ := poleDenomModulus α R / (X - C (α j)) ^ v
    have hM_eq : (X - C (α j)) ^ v * mInfJ = poleDenomModulus α R :=
      EuclideanDomain.mul_div_cancel' ((monic_X_sub_C (α j)).pow v).ne_zero
        (by rw [poleDenomModulus_def]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    have hmk_r : qmk (α j) (lam j) r = (R j).2 i :=
      Polynomial.mk_quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)
    rw [← hmk_r, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hmk_red : Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ (lam j - v)})
        (ψ i - φ' * poleRedRowInterp hα lam R i) =
        Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ (lam j - v)})
          (ψ i - φ' * (mInfJ * r)) := by
      rw [map_sub, map_sub, map_mul, map_mul, mk_poleRedRowInterp]
    have hdvd_red : (X - C (α j)) ^ (lam j - v) ∣ ψ i - φ' * poleRedRowInterp hα lam R i ↔
        (X - C (α j)) ^ (lam j - v) ∣ ψ i - φ' * (mInfJ * r) := by
      simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, hmk_red]
    have halg : (X - C (α j)) ^ v * ψ i - poleDenomModulus α R * φ' * r =
        (X - C (α j)) ^ v * (ψ i - φ' * (mInfJ * r)) := by
      calc (X - C (α j)) ^ v * ψ i - poleDenomModulus α R * φ' * r
          = (X - C (α j)) ^ v * ψ i - ((X - C (α j)) ^ v * mInfJ) * φ' * r := by rw [hM_eq]
        _ = (X - C (α j)) ^ v * (ψ i - φ' * (mInfJ * r)) := by ring
    rw [halg]
    have hpow_dvd : (X - C (α j)) ^ lam j ∣ (X - C (α j)) ^ v * (ψ i - φ' * (mInfJ * r)) ↔
        (X - C (α j)) ^ (lam j - v) ∣ ψ i - φ' * (mInfJ * r) := by
      conv_lhs =>
        arg 1
        rw [← Nat.add_sub_cancel' (R j).1.2, pow_add]
      exact mul_dvd_mul_iff_left ((monic_X_sub_C (α j)).pow v).ne_zero
    exact hpow_dvd.trans hdvd_red.symm
  rw [hcongr]; tauto

/-- `F`-linear equivalence `srfPoleKeyEqSpace ≃ₗ[F] srfPoleRedKeyEqSpace` sending
`(φ, ψ) ↦ (φ / M_∞, ψ)` when `R` is reduced. -/
def srfPoleKeyEqLinearEquivRed [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} {R : PoleRawWord F α lam ℓ} (hR : IsReducedPoleRaw α lam R)
    (d_f d_g t : ℕ) :
    srfPoleKeyEqSpace hα lam R d_f d_g t ≃ₗ[F] srfPoleRedKeyEqSpace hα lam R d_f d_g t where
  toFun v := ⟨(v.1.1 / poleDenomModulus α R, v.1.2), by
    have hdvd := poleDenomModulus_dvd_fst_of_mem_srfPoleKeyEqSpace hα lam hR v.2
    have hmul : poleDenomModulus α R * (v.1.1 / poleDenomModulus α R) = v.1.1 :=
      EuclideanDomain.mul_div_cancel' (ne_zero_poleDenomModulus α R) hdvd
    rw [← mul_poleDenomModulus_mem_srfPoleKeyEqSpace_iff, hmul]
    exact v.2⟩
  invFun w := ⟨(poleDenomModulus α R * w.1.1, w.1.2),
    (mul_poleDenomModulus_mem_srfPoleKeyEqSpace_iff hα lam R d_f d_g t w.1.1 w.1.2).mpr w.2⟩
  map_add' u v := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    simp only [AddMemClass.coe_add, Prod.fst_add]
    have hM := ne_zero_poleDenomModulus α R
    have hu := EuclideanDomain.mul_div_cancel' hM
      (poleDenomModulus_dvd_fst_of_mem_srfPoleKeyEqSpace hα lam hR u.2)
    have hv := EuclideanDomain.mul_div_cancel' hM
      (poleDenomModulus_dvd_fst_of_mem_srfPoleKeyEqSpace hα lam hR v.2)
    have huv := EuclideanDomain.mul_div_cancel' hM
      (poleDenomModulus_dvd_fst_of_mem_srfPoleKeyEqSpace hα lam hR (u + v).2)
    apply mul_left_cancel₀ hM
    calc poleDenomModulus α R * ((u.1.1 + v.1.1) / poleDenomModulus α R)
        = u.1.1 + v.1.1 := huv
      _ = poleDenomModulus α R * (u.1.1 / poleDenomModulus α R + v.1.1 / poleDenomModulus α R) := by
        rw [mul_add, hu, hv]
  map_smul' c v := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    simp only [SetLike.val_smul, Prod.smul_fst, smul_eq_C_mul, RingHom.id_apply]
    have hM := ne_zero_poleDenomModulus α R
    have hv := EuclideanDomain.mul_div_cancel' hM
      (poleDenomModulus_dvd_fst_of_mem_srfPoleKeyEqSpace hα lam hR v.2)
    have hcv := EuclideanDomain.mul_div_cancel' hM
      (poleDenomModulus_dvd_fst_of_mem_srfPoleKeyEqSpace hα lam hR (c • v).2)
    simp only [SetLike.val_smul, Prod.smul_fst, smul_eq_C_mul] at hcv
    apply mul_left_cancel₀ hM
    calc poleDenomModulus α R * ((C c * v.1.1) / poleDenomModulus α R)
        = C c * v.1.1 := hcv
      _ = poleDenomModulus α R * (C c * (v.1.1 / poleDenomModulus α R)) := by
        rw [← mul_left_comm, hv]
  left_inv v := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact EuclideanDomain.mul_div_cancel' (ne_zero_poleDenomModulus α R)
      (poleDenomModulus_dvd_fst_of_mem_srfPoleKeyEqSpace hα lam hR v.2)
  right_inv w := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact mul_div_cancel_left₀ _ (ne_zero_poleDenomModulus α R)

/-- Forward action of `srfPoleKeyEqLinearEquivRed`. -/
@[simp]
theorem srfPoleKeyEqLinearEquivRed_apply [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} {R : PoleRawWord F α lam ℓ} (hR : IsReducedPoleRaw α lam R)
    (d_f d_g t : ℕ) (v : srfPoleKeyEqSpace hα lam R d_f d_g t) :
    (srfPoleKeyEqLinearEquivRed hα lam hR d_f d_g t v : F[X] × (Fin ℓ → F[X])) =
      (v.1.1 / poleDenomModulus α R, v.1.2) := by rfl

/-- Inverse action of `srfPoleKeyEqLinearEquivRed`. -/
@[simp]
theorem srfPoleKeyEqLinearEquivRed_symm_apply [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {ℓ : ℕ} {R : PoleRawWord F α lam ℓ}
    (hR : IsReducedPoleRaw α lam R) (d_f d_g t : ℕ)
    (w : srfPoleRedKeyEqSpace hα lam R d_f d_g t) :
    ((srfPoleKeyEqLinearEquivRed hα lam hR d_f d_g t).symm w : F[X] × (Fin ℓ → F[X])) =
      (poleDenomModulus α R * w.1.1, w.1.2) := by rfl

end ReducedPoleKeyEquations

/-! ### 3. Algorithm 2, Counterexample, Repaired Decoder, and Unique Decoding -/

section PoleDecodingAndUnicity

variable {F ι : Type*} [Field F]

/-- Predicate asserting that `v` is a nonzero minimal-degree element of `srfPoleKeyEqSpace`. -/
def IsSrfPoleMinKeySol [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ) (v : F[X] × (Fin ℓ → F[X])) : Prop :=
  v ∈ srfPoleKeyEqSpace hα lam R d_f d_g t ∧ v ≠ 0 ∧
    ∀ w ∈ srfPoleKeyEqSpace hα lam R d_f d_g t, w ≠ 0 → srfTupleDegree v ≤ srfTupleDegree w

/-- Definitional expansion of `IsSrfPoleMinKeySol`. -/
theorem isSrfPoleMinKeySol_def [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ)
    (v : F[X] × (Fin ℓ → F[X])) :
    IsSrfPoleMinKeySol hα lam R d_f d_g t v ↔
      v ∈ srfPoleKeyEqSpace hα lam R d_f d_g t ∧ v ≠ 0 ∧
        ∀ w ∈ srfPoleKeyEqSpace hα lam R d_f d_g t, w ≠ 0 →
          srfTupleDegree v ≤ srfTupleDegree w := by rfl

/-- Existence of a minimal-degree nonzero solution whenever `srfPoleKeyEqSpace` is nontrivial. -/
theorem exists_isSrfPoleMinKeySol [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ)
    (hne : ∃ w ∈ srfPoleKeyEqSpace hα lam R d_f d_g t, w ≠ 0) :
    ∃ v, IsSrfPoleMinKeySol hα lam R d_f d_g t v := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ w ∈ srfPoleKeyEqSpace hα lam R d_f d_g t, w ≠ 0 ∧ srfTupleDegree w = (n : WithBot ℕ)
  have hP : ∃ n, P n := by
    obtain ⟨w, hw_mem, hw_ne⟩ := hne
    obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (mt (srfTupleDegree_eq_bot_iff w).mp hw_ne)
    exact ⟨n, w, hw_mem, hw_ne, hn.symm⟩
  obtain ⟨v, hv_mem, hv_ne, hv_deg⟩ := Nat.find_spec hP
  refine ⟨v, hv_mem, hv_ne, fun w hw_mem hw_ne ↦ ?_⟩
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp (mt (srfTupleDegree_eq_bot_iff w).mp hw_ne)
  rw [hv_deg, ← hm]
  exact WithBot.coe_le_coe.mpr (Nat.find_min' hP ⟨w, hw_mem, hw_ne, hm.symm⟩)

/-- Chosen minimal-degree nonzero solution `v_s ∈ srfPoleKeyEqSpace` used by Algorithm 2. -/
def srfPoleChosenMinSol [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ) :
    Option (F[X] × (Fin ℓ → F[X])) := by
  classical
  exact if h : ∃ v, IsSrfPoleMinKeySol hα lam R d_f d_g t v then some (Classical.choose h) else none

/-- Definitional expansion of `srfPoleChosenMinSol`. -/
theorem srfPoleChosenMinSol_def [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ) :
    srfPoleChosenMinSol hα lam R d_f d_g t = by
      classical
      exact if h : ∃ v, IsSrfPoleMinKeySol hα lam R d_f d_g t v then
        some (Classical.choose h) else none := by rfl

/-- Literal Algorithm 2 post-processing step (`algoSRFpoles`, `main.tex` lines 2064–2068),
checking `η.natDegree ≤ t`, `(v.1 / η).degree < d_g`, and `∀ i, (v.2 i / η).degree < d_f` without
guarding `v.1 / η ≠ 0`. -/
def srfPoleDecodeRawStep [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ) (v : F[X] × (Fin ℓ → F[X])) :
    Option ((Fin ℓ → F[X]) × F[X]) := by
  classical
  let η := gcd v.1 (Finset.univ.gcd v.2)
  exact if v ∈ srfPoleKeyEqSpace hα lam R d_f d_g t ∧
      η.natDegree ≤ t ∧ (v.1 / η).degree < (d_g : WithBot ℕ) ∧
      ∀ i : Fin ℓ, (v.2 i / η).degree < (d_f : WithBot ℕ) then
    some (fun i ↦ v.2 i / η, v.1 / η) else none

/-- Definitional expansion of `srfPoleDecodeRawStep`. -/
theorem srfPoleDecodeRawStep_def [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ)
    (v : F[X] × (Fin ℓ → F[X])) :
    srfPoleDecodeRawStep hα lam R d_f d_g t v = by
      classical
      let η := gcd v.1 (Finset.univ.gcd v.2)
      exact if v ∈ srfPoleKeyEqSpace hα lam R d_f d_g t ∧
          η.natDegree ≤ t ∧ (v.1 / η).degree < (d_g : WithBot ℕ) ∧
          ∀ i : Fin ℓ, (v.2 i / η).degree < (d_f : WithBot ℕ) then
        some (fun i ↦ v.2 i / η, v.1 / η) else none := by rfl

/-- Literal Algorithm 2 (`algoSRFpoles`, `main.tex` lines 2055–2069) without the `φ' ≠ 0` guard.
-/
def srfPoleDecodeRaw [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ) :
    Option ((Fin ℓ → F[X]) × F[X]) :=
  (srfPoleChosenMinSol hα lam R d_f d_g t).bind (srfPoleDecodeRawStep hα lam R d_f d_g t)

/-- Definitional expansion of `srfPoleDecodeRaw`. -/
theorem srfPoleDecodeRaw_def [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ) :
    srfPoleDecodeRaw hα lam R d_f d_g t =
      (srfPoleChosenMinSol hα lam R d_f d_g t).bind
        (srfPoleDecodeRawStep hα lam R d_f d_g t) := by rfl

private lemma srfPoleDecodeRaw_counterexample_aux
    (α : Fin 1 → F) (hα : Function.Injective α) (lam : Fin 1 → ℕ)
    (R : PoleRawWord F α lam 1) (hlam1 : ∀ j, lam j = 1)
    (hR1 : ∀ j i, (R j).1.1 = 1 ∧ (R j).2 i = 1) :
    IsReducedPoleRaw α lam R ∧
      ∃ (ψ' : Fin 1 → F[X]) (φ' : F[X]),
        srfPoleDecodeRaw hα lam R 1 1 0 = some (ψ', φ') ∧
        φ' = 0 ∧ ¬ IsReducedTuple ψ' φ' := by
  classical
  have hR : IsReducedPoleRaw α lam R := by
    rw [isReducedPoleRaw_def]
    intro j _
    refine ⟨0, ?_⟩
    have hR0 : (R j).2 0 = qmk (α j) (lam j) 1 := (hR1 j 0).2
    have hdeg1 : (1 : F[X]).degree < ((X - C (α j)) ^ lam j).degree := by
      rw [hlam1 j, pow_one, degree_one, degree_X_sub_C]
      exact zero_lt_one
    have hq1 : Polynomial.quotRem ((X - C (α j)) ^ lam j) ((R j).2 0) = 1 := by
      rw [hR0, Polynomial.quotRem_mk,
        (mod_eq_self_iff ((monic_X_sub_C (α j)).pow (lam j)).ne_zero).mpr hdeg1]
    rw [hq1]
    intro hdvd
    exact (irreducible_X_sub_C (α j)).not_isUnit (isUnit_of_dvd_one hdvd)
  have hv0_mem : ((0 : F[X]), fun _ : Fin 1 ↦ (1 : F[X])) ∈
      srfPoleKeyEqSpace hα lam R 1 1 0 := by
    rw [mem_srfPoleKeyEqSpace_iff_local]
    refine ⟨by simp, fun _ ↦ by simp, fun j i ↦ ?_⟩
    have hpow : (R j).1.1 = lam j := by rw [(hR1 j i).1, hlam1 j]
    have hzero : qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1) = 0 := by
      rw [hpow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [mul_one, hzero, map_zero (qmk (α j) (lam j)), zero_mul, sub_self]
  have hv0_ne : ((0 : F[X]), fun _ : Fin 1 ↦ (1 : F[X])) ≠ 0 := by
    intro h
    have h1 := congrFun (congrArg Prod.snd h) 0
    simp at h1
  have hmin : ∃ v, IsSrfPoleMinKeySol hα lam R 1 1 0 v :=
    exists_isSrfPoleMinKeySol hα lam R 1 1 0 ⟨_, hv0_mem, hv0_ne⟩
  let v := Classical.choose hmin
  have hv_spec : IsSrfPoleMinKeySol hα lam R 1 1 0 v := Classical.choose_spec hmin
  have hv1_zero : v.1 = 0 := by
    have hv_loc :=
      ((mem_srfPoleKeyEqSpace_iff_local hα lam R 1 1 0 v.1 v.2).mp hv_spec.1).2.2 0 0
    have hpow : (R 0).1.1 = lam 0 := by rw [(hR1 0 0).1, hlam1 0]
    have hzero : qmk (α 0) (lam 0) ((X - C (α 0)) ^ (R 0).1.1) = 0 := by
      rw [hpow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_mul, hzero, zero_mul, zero_sub, neg_eq_zero, (hR1 0 0).2, mul_one,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hlam1 0, pow_one] at hv_loc
    have hv_deg : v.1.degree < (1 : WithBot ℕ) := by
      simpa using ((mem_srfPoleKeyEqSpace_iff hα lam R 1 1 0 v).mp hv_spec.1).2.1
    exact eq_zero_of_dvd_of_degree_lt hv_loc (by rwa [degree_X_sub_C])
  have hv2_ne : v.2 0 ≠ 0 := by
    intro h0
    apply hv_spec.2.1
    exact Prod.ext hv1_zero (funext fun i ↦ by fin_cases i; exact h0)
  have hv2_deg : (v.2 0).natDegree = 0 := by
    have hd : (v.2 0).degree < ((1 + 0 : ℕ) : WithBot ℕ) := hv_spec.1.2.2 0
    rw [degree_eq_natDegree hv2_ne, Nat.cast_lt] at hd
    omega
  have hv2_unit : IsUnit (v.2 0) := by
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hv2_deg
    have hc_ne : c ≠ 0 := fun h0 ↦ hv2_ne (by rw [← hc, h0, map_zero])
    rw [← hc]
    exact isUnit_C.mpr (Ne.isUnit hc_ne)
  have hv2_norm : normalize (v.2 0) = 1 := normalize_eq_one.mpr hv2_unit
  have hgcd_univ : Finset.univ.gcd v.2 = 1 := by
    rw [Finset.univ_unique, Finset.gcd_singleton, Fin.default_eq_zero, hv2_norm]
  have hη : gcd v.1 (Finset.univ.gcd v.2) = 1 := by
    rw [hv1_zero, hgcd_univ, gcd_zero_left, normalize_one]
  have hchosen : srfPoleChosenMinSol hα lam R 1 1 0 = some v := by
    rw [srfPoleChosenMinSol_def]
    split_ifs
    · rfl
  have hstep : srfPoleDecodeRawStep hα lam R 1 1 0 v = some (fun i ↦ v.2 i / 1, 0) := by
    rw [srfPoleDecodeRawStep_def]
    have hcond : v ∈ srfPoleKeyEqSpace hα lam R 1 1 0 ∧
        (gcd v.1 (Finset.univ.gcd v.2)).natDegree ≤ 0 ∧
        (v.1 / gcd v.1 (Finset.univ.gcd v.2)).degree < ((1 : ℕ) : WithBot ℕ) ∧
        ∀ i : Fin 1,
          (v.2 i / gcd v.1 (Finset.univ.gcd v.2)).degree < ((1 : ℕ) : WithBot ℕ) := by
      refine ⟨hv_spec.1, ?_, ?_, fun i ↦ ?_⟩
      · rw [hη, natDegree_one]
      · rw [hη, hv1_zero, EuclideanDomain.zero_div, degree_zero]
        exact WithBot.bot_lt_coe 1
      · fin_cases i
        dsimp only
        rw [hη, EuclideanDomain.div_one]
        simpa using hv_spec.1.2.2 0
    change (if _ then some (_, _) else none) = _
    rw [ite_eq_left_iff.mpr fun hno ↦ absurd hcond hno]
    simp only [hη]
    rw [hv1_zero, EuclideanDomain.zero_div]
  have hmain : srfPoleDecodeRaw hα lam R 1 1 0 = some (fun i ↦ v.2 i / 1, 0) := by
    rw [srfPoleDecodeRaw_def, hchosen, Option.bind_some, hstep]
  refine ⟨hR, fun i ↦ v.2 i / 1, 0, hmain, rfl,
    fun hred ↦ ((isReducedTuple_def _ _).mp hred).1 rfl⟩

/-- **Counterexample to unguarded Algorithm 2 and Lemma 4.15**: over `ZMod 2` with `ι = Fin 1`,
`ℓ = 1`, `α = 0`, `lam = 1`, `d_f = 1`, `d_g = 1`, `t = 0`, and `R = (1, 1)`, `R` is reduced yet
`srfPoleDecodeRaw` returns `some (ψ', φ')` with `φ' = 0` and `¬ IsReducedTuple ψ' φ'`. -/
theorem srfPoleDecodeRaw_counterexample :
    IsReducedPoleRaw (fun _ : Fin 1 ↦ (0 : ZMod 2)) (fun _ ↦ 1)
        (fun _ : Fin 1 ↦ (⟨1, le_rfl⟩, fun _ : Fin 1 ↦ 1)) ∧
      ∃ (ψ' : Fin 1 → (ZMod 2)[X]) (φ' : (ZMod 2)[X]),
        srfPoleDecodeRaw (α := fun _ : Fin 1 ↦ (0 : ZMod 2))
          (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ ↦ 1)
          (fun _ : Fin 1 ↦ (⟨1, le_rfl⟩, fun _ : Fin 1 ↦ 1)) 1 1 0 = some (ψ', φ') ∧
        φ' = 0 ∧ ¬ IsReducedTuple ψ' φ' :=
  srfPoleDecodeRaw_counterexample_aux _ _ _ _ (fun _ ↦ rfl) (fun _ _ ↦ ⟨rfl, rfl⟩)

/-- Repaired Algorithm 2 post-processing step adding the `v.1 / η ≠ 0` denominator guard. -/
def srfPoleDecodeStep [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ) (v : F[X] × (Fin ℓ → F[X])) :
    Option ((Fin ℓ → F[X]) × F[X]) := by
  classical
  let η := gcd v.1 (Finset.univ.gcd v.2)
  exact if v ∈ srfPoleKeyEqSpace hα lam R d_f d_g t ∧
      η.natDegree ≤ t ∧ v.1 / η ≠ 0 ∧ (v.1 / η).degree < (d_g : WithBot ℕ) ∧
      ∀ i : Fin ℓ, (v.2 i / η).degree < (d_f : WithBot ℕ) then
    some (fun i ↦ v.2 i / η, v.1 / η) else none

/-- Definitional expansion of `srfPoleDecodeStep`. -/
theorem srfPoleDecodeStep_def [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ)
    (v : F[X] × (Fin ℓ → F[X])) :
    srfPoleDecodeStep hα lam R d_f d_g t v = by
      classical
      let η := gcd v.1 (Finset.univ.gcd v.2)
      exact if v ∈ srfPoleKeyEqSpace hα lam R d_f d_g t ∧
          η.natDegree ≤ t ∧ v.1 / η ≠ 0 ∧ (v.1 / η).degree < (d_g : WithBot ℕ) ∧
          ∀ i : Fin ℓ, (v.2 i / η).degree < (d_f : WithBot ℕ) then
        some (fun i ↦ v.2 i / η, v.1 / η) else none := by rfl

/-- Repaired Algorithm 2 (`algoSRFpoles`, `main.tex` lines 2055–2069) with the `φ' ≠ 0` guard. -/
def srfPoleDecode [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ) :
    Option ((Fin ℓ → F[X]) × F[X]) :=
  (srfPoleChosenMinSol hα lam R d_f d_g t).bind (srfPoleDecodeStep hα lam R d_f d_g t)

/-- Definitional expansion of `srfPoleDecode`. -/
theorem srfPoleDecode_def [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (R : PoleRawWord F α lam ℓ) (d_f d_g t : ℕ) :
    srfPoleDecode hα lam R d_f d_g t =
      (srfPoleChosenMinSol hα lam R d_f d_g t).bind
        (srfPoleDecodeStep hα lam R d_f d_g t) := by rfl

private lemma poleErrorLocator_dvd_of_mul_shiftedErrorCol_eq_zero [Fintype ι] {ℓ : ℕ}
    (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {R : PoleRawWord F α lam ℓ} (hR : IsReducedPoleRaw α lam R)
    {f : Fin ℓ → F[X]} {g : F[X]} (hred : IsReducedTuple f g) {p : F[X]}
    (hmul : ∀ (j : ι) (i : Fin ℓ),
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) p *
        poleShiftedErrorCol α lam R f g j i = 0) :
    poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ ∣ p := by
  by_cases hp : p = 0
  · subst hp; exact dvd_zero _
  rw [poleErrorLocator_def]
  refine prod_X_sub_C_pow_dvd_of_forall_dvd hα _ fun j ↦ ?_
  set CWord := multiPrecEvalWord α lam ℓ f g
  set μ := poleErrorVal hℓ α lam CWord ⟦R⟧ j
  by_cases hμ_ge : lam j ≤ μ
  · rw [Nat.sub_eq_zero_of_le hμ_ge, pow_zero]; exact one_dvd _
  · have hμ_lt : μ < lam j := Nat.lt_of_not_le hμ_ge
    have hμ_eq : μ = Polynomial.vecTruncVal hℓ (α j) (lam j)
        (poleShiftedErrorCol α lam R f g j) := by
      dsimp only [μ, CWord]
      rw [poleErrorVal_comm, multiPrecEvalWord_def,
        poleErrorVal_mk_of_isReducedPoleRaw hℓ α lam hR
          (isReducedPoleRaw_multiPrecEval α lam ℓ hred) j,
        vecTruncVal_poleShiftedErrorCol_eq hℓ α lam R hred j]
    obtain ⟨i₀, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
      fun i : Fin ℓ ↦ Polynomial.quotTruncVal (α j) (lam j) (poleShiftedErrorCol α lam R f g j i)
    have hq_val : Polynomial.quotTruncVal (α j) (lam j)
        (poleShiftedErrorCol α lam R f g j i₀) = μ := by
      rw [hμ_eq]; exact hi₀.2.symm
    let q₀ := Polynomial.quotRem ((X - C (α j)) ^ lam j)
      (poleShiftedErrorCol α lam R f g j i₀)
    have hq₀_mk : qmk (α j) (lam j) q₀ = poleShiftedErrorCol α lam R f g j i₀ :=
      Polynomial.mk_quotRem ((X - C (α j)) ^ lam j) _
    have htv_q₀ : Polynomial.truncVal (α j) (lam j) q₀ = μ := by
      rwa [← Polynomial.quotTruncVal_mk, hq₀_mk]
    have hq₀_ne : q₀ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.truncVal_zero] at htv_q₀
      omega
    have hrm_q₀ : q₀.rootMultiplicity (α j) = μ := by
      rw [Polynomial.truncVal_of_ne_zero hq₀_ne] at htv_q₀
      omega
    have hdvd_mul : (X - C (α j)) ^ lam j ∣ p * q₀ := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, hq₀_mk]
      exact hmul j i₀
    have hle_rm := (le_rootMultiplicity_iff (mul_ne_zero hp hq₀_ne)).mpr hdvd_mul
    rw [rootMultiplicity_mul (mul_ne_zero hp hq₀_ne), hrm_q₀] at hle_rm
    exact (le_rootMultiplicity_iff hp).mp (by omega)

/-- **Lemma 4.15 (repaired)** (`lm:succeedsImpliesCorrectbad primes`): when `R` is reduced and
`srfPoleDecodeStep hα lam R d_f d_g t v = some (ψ', φ')`, `(ψ', φ')` is a reduced tuple within
degree bounds whose `multiPrecEvalWord` has `poleDist` at most `t` from `⟦R⟧`. -/
theorem srfPoleDecodeStep_spec [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {R : PoleRawWord F α lam ℓ} (hR : IsReducedPoleRaw α lam R)
    {d_f d_g t : ℕ} {v : F[X] × (Fin ℓ → F[X])}
    {ψ' : Fin ℓ → F[X]} {φ' : F[X]}
    (hstep : srfPoleDecodeStep hα lam R d_f d_g t v = some (ψ', φ')) :
    IsReducedTuple ψ' φ' ∧
      φ'.degree < (d_g : WithBot ℕ) ∧
      (∀ i : Fin ℓ, (ψ' i).degree < (d_f : WithBot ℕ)) ∧
      poleDist hℓ α lam (multiPrecEvalWord α lam ℓ ψ' φ') ⟦R⟧ ≤ t := by
  classical
  rw [srfPoleDecodeStep_def] at hstep
  dsimp only at hstep
  split_ifs at hstep with hcond
  rcases Option.some.inj hstep with ⟨rfl, rfl⟩
  rcases hcond with ⟨hv_mem, hη_deg, hφ'_ne, hφ'_deg, hψ'_deg⟩
  set η := gcd v.1 (Finset.univ.gcd v.2)
  have hη_ne : η ≠ 0 := fun h0 ↦ hφ'_ne (by rw [h0, EuclideanDomain.div_zero])
  have hη_mul_φ' : η * (v.1 / η) = v.1 :=
    EuclideanDomain.mul_div_cancel' hη_ne (gcd_dvd_left _ _)
  have hη_mul_ψ' : ∀ i : Fin ℓ, η * (v.2 i / η) = v.2 i := fun i ↦
    EuclideanDomain.mul_div_cancel' hη_ne
      ((gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ i)))
  have hred : IsReducedTuple (fun i ↦ v.2 i / η) (v.1 / η) := by
    rw [isReducedTuple_def]
    refine ⟨hφ'_ne, fun d hd_g hd_f ↦ ?_⟩
    have hdvd_η : η * d ∣ η := by
      refine dvd_gcd ?_ (Finset.dvd_gcd fun i _ ↦ ?_)
      · rw [← hη_mul_φ']; exact mul_dvd_mul_left η hd_g
      · rw [← hη_mul_ψ' i]; exact mul_dvd_mul_left η (hd_f i)
    obtain ⟨k, hk⟩ := hdvd_η
    have h1 : η * 1 = η * (d * k) := by rw [mul_one, ← mul_assoc, ← hk]
    exact isUnit_of_dvd_one ⟨k, mul_left_cancel₀ hη_ne h1⟩
  have hmul_zero : ∀ (j : ι) (i : Fin ℓ),
      qmk (α j) (lam j) η * poleShiftedErrorCol α lam R (fun i ↦ v.2 i / η) (v.1 / η) j i = 0 := by
    intro j i
    have hloc := ((mem_srfPoleKeyEqSpace_iff_local hα lam R d_f d_g t v.1 v.2).mp hv_mem).2.2 j i
    have hrew : qmk (α j) (lam j) η *
        poleShiftedErrorCol α lam R (fun i ↦ v.2 i / η) (v.1 / η) j i =
        qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * v.2 i) -
          qmk (α j) (lam j) v.1 * (R j).2 i := by
      calc qmk (α j) (lam j) η *
            poleShiftedErrorCol α lam R (fun i ↦ v.2 i / η) (v.1 / η) j i
          = qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * (η * (v.2 i / η))) -
              qmk (α j) (lam j) (η * (v.1 / η)) * (R j).2 i := by
            simp only [poleShiftedErrorCol_def, map_mul]; ring
        _ = qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * v.2 i) -
              qmk (α j) (lam j) v.1 * (R j).2 i := by
            rw [hη_mul_ψ' i, hη_mul_φ']
    rw [hrew, hloc]
  have hΛ_dvd : poleErrorLocator hℓ α lam
      (multiPrecEvalWord α lam ℓ (fun i ↦ v.2 i / η) (v.1 / η)) ⟦R⟧ ∣ η :=
    poleErrorLocator_dvd_of_mul_shiftedErrorCol_eq_zero hℓ hα lam hR hred hmul_zero
  have hdist_le : poleDist hℓ α lam
      (multiPrecEvalWord α lam ℓ (fun i ↦ v.2 i / η) (v.1 / η)) ⟦R⟧ ≤ t := by
    rw [poleDist_def]
    exact (natDegree_le_of_dvd hΛ_dvd hη_ne).trans hη_deg
  exact ⟨hred, hφ'_deg, hψ'_deg, hdist_le⟩

/-- Soundness of `srfPoleDecode`: whenever `R` is reduced and `srfPoleDecode` returns
`some (ψ', φ')`, the output is a reduced tuple within degree bounds at `poleDist ≤ t` from `⟦R⟧`.
-/
theorem srfPoleDecode_spec [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {R : PoleRawWord F α lam ℓ} (hR : IsReducedPoleRaw α lam R)
    {d_f d_g t : ℕ} {ψ' : Fin ℓ → F[X]} {φ' : F[X]}
    (hdec : srfPoleDecode hα lam R d_f d_g t = some (ψ', φ')) :
    IsReducedTuple ψ' φ' ∧
      φ'.degree < (d_g : WithBot ℕ) ∧
      (∀ i : Fin ℓ, (ψ' i).degree < (d_f : WithBot ℕ)) ∧
      poleDist hℓ α lam (multiPrecEvalWord α lam ℓ ψ' φ') ⟦R⟧ ≤ t := by
  rw [srfPoleDecode_def] at hdec
  obtain ⟨v, _, hv_step⟩ := Option.bind_eq_some_iff.mp hdec
  exact srfPoleDecodeStep_spec hℓ hα lam hR hv_step

private theorem exists_chosenPoleMinSol_of_code [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : PoleRawWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hR : IsReducedPoleRaw α lam R)
    (hdist : poleDist hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ ≤ t) :
    ∃ v, srfPoleChosenMinSol hα lam R d_f d_g t = some v ∧
      IsSrfPoleMinKeySol hα lam R d_f d_g t v := by
  classical
  set Λ := poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧
  have hex : ∃ w ∈ srfPoleKeyEqSpace hα lam R d_f d_g t, w ≠ 0 := by
    refine ⟨(Λ * g, fun i ↦ Λ * f i),
      poleCodewordKeyTuple_mem_srfPoleKeyEqSpace hℓ hα lam R hf hg hred hR hdist, ?_⟩
    intro h0
    have hfst : Λ * g = 0 := congrArg Prod.fst h0
    exact mul_ne_zero (ne_zero_poleErrorLocator hℓ α lam _ ⟦R⟧)
      ((isReducedTuple_def f g).mp hred).1 hfst
  have hmin := exists_isSrfPoleMinKeySol hα lam R d_f d_g t hex
  refine ⟨Classical.choose hmin, ?_, Classical.choose_spec hmin⟩
  rw [srfPoleChosenMinSol_def]; split_ifs; rfl

/-- Any minimal-degree solution `v ∈ srfPoleKeyEqSpace` lying in `v_C F[X]` produces a scalar
unit multiple of `(f, g)` under `srfPoleDecodeStep`. -/
theorem srfPoleDecodeStep_eq_some_of_mem_span [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : PoleRawWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hR : IsReducedPoleRaw α lam R)
    (hdist : poleDist hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ ≤ t)
    {v : F[X] × (Fin ℓ → F[X])} (hv_min : IsSrfPoleMinKeySol hα lam R d_f d_g t v)
    (hv_span : ∃ p : F[X],
      v = (p * (poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ * g),
        fun i ↦ p * (poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ * f i))) :
    ∃ u : Fˣ, srfPoleDecodeStep hα lam R d_f d_g t v =
      some (fun i ↦ C (u : F) * f i, C (u : F) * g) := by
  classical
  set CWord := multiPrecEvalWord α lam ℓ f g
  set Λ := poleErrorLocator hℓ α lam CWord ⟦R⟧
  set vC : F[X] × (Fin ℓ → F[X]) := (Λ * g, fun i ↦ Λ * f i)
  have hΛ_ne : Λ ≠ 0 := ne_zero_poleErrorLocator hℓ α lam CWord ⟦R⟧
  have hg_ne : g ≠ 0 := ((isReducedTuple_def f g).mp hred).1
  have hvC_mem := poleCodewordKeyTuple_mem_srfPoleKeyEqSpace hℓ hα lam R hf hg hred hR hdist
  have hvC_ne : vC ≠ 0 := fun h0 ↦ mul_ne_zero hΛ_ne hg_ne (congrArg Prod.fst h0)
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
      exact (monic_poleErrorLocator hℓ α lam CWord ⟦R⟧).normalize_eq_self
    rw [show (fun i : Fin ℓ ↦ C (u : F) * (Λ * f i)) = fun i ↦ (C (u : F) * Λ) * f i by
      funext i; ring, finset_gcd_mul_left, hnorm]
    obtain ⟨w, hw⟩ := isUnit_C.mpr u.isUnit
    have hassoc : Associated (C (u : F) * (Λ * g)) (Λ * g) := ⟨w⁻¹, by
      rw [← hw, mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩
    rw [hassoc.gcd_eq_left, gcd_mul_left,
      (monic_poleErrorLocator hℓ α lam CWord ⟦R⟧).normalize_eq_self,
      ((isReducedTuple_iff_gcd f g).mp hred).2, mul_one]
  have hφ' : v.1 / gcd v.1 (Finset.univ.gcd v.2) = C (u : F) * g := by
    rw [hη, hp, hp_eq]; dsimp only
    rw [show C (u : F) * (Λ * g) = Λ * (C (u : F) * g) by ring, mul_div_cancel_left₀ _ hΛ_ne]
  have hψ' : (fun i : Fin ℓ ↦ v.2 i / gcd v.1 (Finset.univ.gcd v.2)) =
      fun i ↦ C (u : F) * f i := by
    ext i; rw [hη, hp, hp_eq]; dsimp only
    rw [show C (u : F) * (Λ * f i) = Λ * (C (u : F) * f i) by ring, mul_div_cancel_left₀ _ hΛ_ne]
  have hφ'_ne : v.1 / gcd v.1 (Finset.univ.gcd v.2) ≠ 0 := by
    rw [hφ']
    exact mul_ne_zero (C_ne_zero.mpr u.ne_zero) hg_ne
  have hcond : v ∈ srfPoleKeyEqSpace hα lam R d_f d_g t ∧
      (gcd v.1 (Finset.univ.gcd v.2)).natDegree ≤ t ∧
      v.1 / gcd v.1 (Finset.univ.gcd v.2) ≠ 0 ∧
      (v.1 / gcd v.1 (Finset.univ.gcd v.2)).degree < (d_g : WithBot ℕ) ∧
      ∀ i : Fin ℓ, (v.2 i / gcd v.1 (Finset.univ.gcd v.2)).degree < (d_f : WithBot ℕ) :=
    ⟨hv_min.1, hη ▸ (poleDist_def hℓ α lam CWord ⟦R⟧ ▸ hdist), hφ'_ne,
      hφ' ▸ (degree_C_mul_le_self _ _).trans_lt hg,
      fun i ↦ (congrFun hψ' i) ▸ (degree_C_mul_le_self _ _).trans_lt (hf i)⟩
  refine ⟨u, ?_⟩
  rw [srfPoleDecodeStep_def]
  change (if _ then some (_, _) else none) = _
  rw [ite_eq_left_iff.mpr fun hno ↦ absurd hcond hno]
  simp only [hψ', hφ']

/-- Whenever a minimal solution `v ∈ srfPoleKeyEqSpace` lies in `v_C F[X]`, `srfPoleDecodeStep`
succeeds. -/
theorem isSrfPoleDecodeStep_of_mem_span [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : PoleRawWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hR : IsReducedPoleRaw α lam R)
    (hdist : poleDist hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ ≤ t)
    {v : F[X] × (Fin ℓ → F[X])} (hv_min : IsSrfPoleMinKeySol hα lam R d_f d_g t v)
    (hv_span : ∃ p : F[X],
      v = (p * (poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ * g),
        fun i ↦ p * (poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ * f i))) :
    (srfPoleDecodeStep hα lam R d_f d_g t v).isSome := by
  obtain ⟨u, hu⟩ :=
    srfPoleDecodeStep_eq_some_of_mem_span hℓ hα lam R hf hg hred hR hdist hv_min hv_span
  rw [hu]; rfl

/-- If `srfPoleDecode` returns `none` within distance `t`, the chosen minimal solution
`srfPoleChosenMinSol` exists and does not lie in `v_C F[X]`. -/
theorem chosenMinPoleSol_not_mem_span_of_srfPoleDecode_eq_none [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : PoleRawWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hR : IsReducedPoleRaw α lam R)
    (hdist : poleDist hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ ≤ t)
    (hfail : srfPoleDecode hα lam R d_f d_g t = none) :
    ∃ v, srfPoleChosenMinSol hα lam R d_f d_g t = some v ∧
      IsSrfPoleMinKeySol hα lam R d_f d_g t v ∧
      ¬ ∃ p : F[X],
        v = (p * (poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ * g),
          fun i ↦ p * (poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ * f i)) := by
  obtain ⟨v, hchosen, hv_min⟩ :=
    exists_chosenPoleMinSol_of_code hℓ hα lam R hf hg hred hR hdist
  refine ⟨v, hchosen, hv_min, fun hv_span ↦ ?_⟩
  have hsome := isSrfPoleDecodeStep_of_mem_span hℓ hα lam R hf hg hred hR hdist hv_min hv_span
  rw [srfPoleDecode_def, hchosen, Option.bind_some] at hfail
  rw [hfail] at hsome
  simp at hsome

/-- **Lemma 2.3 analogue (poles)** (`main.tex:2092`): if `srfPoleDecode` fails (`= none`) on a
reduced received word `R` within distance `t` of a codeword `multiPrecEvalWord α lam ℓ f g`, then
`srfPoleKeyEqSpace` is not contained in `v_C F[X]`. -/
theorem not_mem_span_of_srfPoleDecode_eq_none [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : PoleRawWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hR : IsReducedPoleRaw α lam R)
    (hdist : poleDist hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ ≤ t)
    (hfail : srfPoleDecode hα lam R d_f d_g t = none) :
    ¬ ((srfPoleKeyEqSpace hα lam R d_f d_g t : Set (F[X] × (Fin ℓ → F[X]))) ⊆
      {v | ∃ p : F[X],
        v = (p * (poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ * g),
          fun i ↦ p * (poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ * f i))}) := by
  obtain ⟨v, _, hv_min, hv_not⟩ :=
    chosenMinPoleSol_not_mem_span_of_srfPoleDecode_eq_none hℓ hα lam R hf hg hred hR hdist hfail
  intro hsub
  exact hv_not (hsub hv_min.1)

/-- If every solution in `srfPoleKeyEqSpace` is a polynomial multiple of `(Λ * g, Λ * f)` and
`poleDist (multiPrecEvalWord f g) ⟦R⟧ ≤ t`, then `srfPoleDecode` succeeds and recovers a reduced
tuple evaluating to `multiPrecEvalWord α lam ℓ f g`. -/
theorem srfPoleDecode_eq_some_of_subset_span [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : PoleRawWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hR : IsReducedPoleRaw α lam R)
    (hdist : poleDist hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ ≤ t)
    (hsub : (srfPoleKeyEqSpace hα lam R d_f d_g t : Set (F[X] × (Fin ℓ → F[X]))) ⊆
      {v | ∃ p : F[X],
        v = (p * (poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ * g),
          fun i ↦ p * (poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ * f i))}) :
    ∃ (ψ' : Fin ℓ → F[X]) (φ' : F[X]),
      srfPoleDecode hα lam R d_f d_g t = some (ψ', φ') ∧
      IsReducedTuple ψ' φ' ∧
      φ'.degree < (d_g : WithBot ℕ) ∧
      (∀ i : Fin ℓ, (ψ' i).degree < (d_f : WithBot ℕ)) ∧
      poleDist hℓ α lam (multiPrecEvalWord α lam ℓ ψ' φ') ⟦R⟧ ≤ t ∧
      multiPrecEvalWord α lam ℓ ψ' φ' = multiPrecEvalWord α lam ℓ f g := by
  obtain ⟨v, hchosen, hv_min⟩ :=
    exists_chosenPoleMinSol_of_code hℓ hα lam R hf hg hred hR hdist
  obtain ⟨u, hu⟩ := srfPoleDecodeStep_eq_some_of_mem_span hℓ hα lam R hf hg hred hR hdist hv_min
    (hsub hv_min.1)
  have heval : multiPrecEvalWord α lam ℓ (fun i ↦ C (u : F) * f i) (C (u : F) * g) =
      multiPrecEvalWord α lam ℓ f g := by
    have hfun : (fun i : Fin ℓ ↦ C (u : F) * f i) = fun i ↦ f i * C (u : F) :=
      funext fun i ↦ mul_comm _ _
    rw [hfun, mul_comm (C (u : F)) g]
    exact multiPrecEvalWord_mul_unit α lam ℓ f ((isReducedTuple_def f g).mp hred).1
      (isUnit_C.mpr u.isUnit)
  refine ⟨fun i ↦ C (u : F) * f i, C (u : F) * g, ?_, (isReducedTuple_C_mul u f g).mpr hred,
    (degree_C_mul_le_self _ _).trans_lt hg, fun i ↦ (degree_C_mul_le_self _ _).trans_lt (hf i),
    heval ▸ hdist, heval⟩
  rw [srfPoleDecode_def, hchosen, Option.bind_some, hu]

/-- **Proposition 4.16** (`Unicity`, `main.tex:2099-2146`): when `R` is reduced,
`poleDist (multiPrecEvalWord f g) ⟦R⟧ ≤ t`, and `(2 * t : ℤ) ≤ ∑ j, lam j - d_f - d_g + 1`, every
solution in `srfPoleKeyEqSpace` is a polynomial multiple of `(Λ * g, Λ * f)`. -/
theorem srfPoleKeyEqSpace_subset_span_of_unicity_bound [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : PoleRawWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hR : IsReducedPoleRaw α lam R)
    (hdist : poleDist hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ ≤ t)
    (huniv : (2 * t : ℤ) ≤ (∑ j : ι, (lam j : ℤ)) - (d_f : ℤ) - (d_g : ℤ) + 1) :
    (srfPoleKeyEqSpace hα lam R d_f d_g t : Set (F[X] × (Fin ℓ → F[X]))) ⊆
      {v | ∃ p : F[X],
        v = (p * (poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ * g),
          fun i ↦ p * (poleErrorLocator hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ * f i))} := by
  set CWord := multiPrecEvalWord α lam ℓ f g
  set Λ := poleErrorLocator hℓ α lam CWord ⟦R⟧
  have hΛ_ne : Λ ≠ 0 := ne_zero_poleErrorLocator hℓ α lam CWord ⟦R⟧
  have hΛ_deg : Λ.natDegree ≤ t := poleDist_def hℓ α lam CWord ⟦R⟧ ▸ hdist
  have hvC_mem := poleCodewordKeyTuple_mem_srfPoleKeyEqSpace hℓ hα lam R hf hg hred hR hdist
  have hΛg_dvd : poleDenomModulus α R ∣ Λ * g :=
    poleDenomModulus_dvd_fst_of_mem_srfPoleKeyEqSpace hα lam hR hvC_mem
  intro v hv
  have hv1_dvd : poleDenomModulus α R ∣ v.1 :=
    poleDenomModulus_dvd_fst_of_mem_srfPoleKeyEqSpace hα lam hR hv
  have hmul_eq : ∀ i : Fin ℓ, v.1 * f i = g * v.2 i := fun i ↦ by
    have hM_dvd : nodalModulus α lam ∣ Λ * (v.1 * f i - g * v.2 i) := by
      rw [nodalModulus_def]
      refine prod_X_sub_C_pow_dvd_of_forall_dvd hα lam fun j ↦ ?_
      let vj := (R j).1.1
      let r := Polynomial.quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)
      have hmk_r : qmk (α j) (lam j) r = (R j).2 i :=
        Polynomial.mk_quotRem ((X - C (α j)) ^ lam j) ((R j).2 i)
      have hv_loc := ((mem_srfPoleKeyEqSpace_iff_local hα lam R d_f d_g t v.1 v.2).mp hv).2.2 j i
      have hvc_loc := ((mem_srfPoleKeyEqSpace_iff_local hα lam R d_f d_g t
        (Λ * g) (fun i ↦ Λ * f i)).mp hvC_mem).2.2 j i
      rw [← hmk_r, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton] at hv_loc hvc_loc
      have hvj_dvd : (X - C (α j)) ^ vj ∣ poleDenomModulus α R := by
        rw [poleDenomModulus_def]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hpow_dvd : (X - C (α j)) ^ vj * (X - C (α j)) ^ lam j ∣
          v.1 * ((X - C (α j)) ^ vj * (Λ * f i) - (Λ * g) * r) -
          (Λ * g) * ((X - C (α j)) ^ vj * v.2 i - v.1 * r) :=
        dvd_sub (mul_dvd_mul (hvj_dvd.trans hv1_dvd) hvc_loc)
          (mul_dvd_mul (hvj_dvd.trans hΛg_dvd) hv_loc)
      have halg : v.1 * ((X - C (α j)) ^ vj * (Λ * f i) - (Λ * g) * r) -
          (Λ * g) * ((X - C (α j)) ^ vj * v.2 i - v.1 * r) =
          (X - C (α j)) ^ vj * (Λ * (v.1 * f i - g * v.2 i)) := by ring
      rw [halg] at hpow_dvd
      exact (mul_dvd_mul_iff_left ((monic_X_sub_C (α j)).pow vj).ne_zero).mp hpow_dvd
    have hzero : Λ * (v.1 * f i - g * v.2 i) = 0 := by
      by_contra hne
      have hsub_ne : g * v.2 i - f i * v.1 ≠ 0 := by
        intro h0
        apply hne
        have h1 : v.1 * f i - g * v.2 i = 0 := by
          rw [mul_comm (f i) v.1, sub_eq_zero] at h0
          rw [h0, sub_self]
        rw [h1, mul_zero]
      have hdeg_num := natDegree_sub_mul_le hsub_ne hg (hv.2.2 i) (hf i) hv.2.1
      have hsub_eq : v.1 * f i - g * v.2 i = -(g * v.2 i - f i * v.1) := by ring
      have hsub_ne' : v.1 * f i - g * v.2 i ≠ 0 := right_ne_zero_of_mul hne
      have hdeg_prod : ((Λ * (v.1 * f i - g * v.2 i)).natDegree : ℤ) ≤
          (Λ.natDegree : ℤ) + ((d_f : ℤ) + (d_g : ℤ) + (t : ℤ) - 2) := by
        rw [natDegree_mul hΛ_ne hsub_ne', hsub_eq, natDegree_neg]
        omega
      have hL_le := Nat.cast_le (α := ℤ).mpr (natDegree_le_of_dvd hM_dvd hne)
      rw [natDegree_nodalModulus] at hL_le
      have hL_cast : ((∑ j : ι, lam j : ℕ) : ℤ) = ∑ j : ι, (lam j : ℤ) := Nat.cast_sum _ _
      omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hΛ_ne)
  obtain ⟨p, hp1, hp2⟩ := exists_mul_eq_of_isReducedTuple hred hmul_eq
  have hmul_shifted : ∀ (j : ι) (i : Fin ℓ),
      qmk (α j) (lam j) p * poleShiftedErrorCol α lam R f g j i = 0 := fun j i ↦ by
    have hloc := ((mem_srfPoleKeyEqSpace_iff_local hα lam R d_f d_g t v.1 v.2).mp hv).2.2 j i
    have hrew : qmk (α j) (lam j) p * poleShiftedErrorCol α lam R f g j i =
        qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * v.2 i) -
          qmk (α j) (lam j) v.1 * (R j).2 i := by
      calc qmk (α j) (lam j) p * poleShiftedErrorCol α lam R f g j i
          = qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * (p * f i)) -
              qmk (α j) (lam j) (p * g) * (R j).2 i := by
            simp only [poleShiftedErrorCol_def, map_mul]; ring
        _ = qmk (α j) (lam j) ((X - C (α j)) ^ (R j).1.1 * v.2 i) -
              qmk (α j) (lam j) v.1 * (R j).2 i := by
            rw [← hp2 i, ← hp1]
    rw [hrew, hloc]
  obtain ⟨a, ha⟩ := poleErrorLocator_dvd_of_mul_shiftedErrorCol_eq_zero hℓ hα lam hR hred
    hmul_shifted
  refine ⟨a, Prod.ext ?_ (funext fun i ↦ ?_)⟩
  · rw [hp1, ha]; ring
  · rw [hp2 i, ha]; ring

/-- **Proposition 4.16** (`Unicity`, `main.tex:2099-2146`): when `R` is reduced,
`poleDist (multiPrecEvalWord f g) ⟦R⟧ ≤ t`, and `(2 * t : ℤ) ≤ ∑ j, lam j - d_f - d_g + 1`,
`srfPoleDecode` succeeds unconditionally and recovers `multiPrecEvalWord α lam ℓ f g`. -/
theorem srfPoleDecode_eq_some_of_unicity_bound [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : PoleRawWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hR : IsReducedPoleRaw α lam R)
    (hdist : poleDist hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ ≤ t)
    (huniv : (2 * t : ℤ) ≤ (∑ j : ι, (lam j : ℤ)) - (d_f : ℤ) - (d_g : ℤ) + 1) :
    ∃ (ψ' : Fin ℓ → F[X]) (φ' : F[X]),
      srfPoleDecode hα lam R d_f d_g t = some (ψ', φ') ∧
      IsReducedTuple ψ' φ' ∧
      φ'.degree < (d_g : WithBot ℕ) ∧
      (∀ i : Fin ℓ, (ψ' i).degree < (d_f : WithBot ℕ)) ∧
      poleDist hℓ α lam (multiPrecEvalWord α lam ℓ ψ' φ') ⟦R⟧ ≤ t ∧
      multiPrecEvalWord α lam ℓ ψ' φ' = multiPrecEvalWord α lam ℓ f g :=
  srfPoleDecode_eq_some_of_subset_span hℓ hα lam R hf hg hred hR hdist
    (srfPoleKeyEqSpace_subset_span_of_unicity_bound hℓ hα lam R hf hg hred hR hdist huniv)

/-- **Proposition 4.16** (floor-division phrasing `main.tex:2101`): when
`(t : ℤ) ≤ (∑ j, lam j - d_f - d_g + 1) / 2`, `srfPoleDecode` succeeds unconditionally and
recovers `multiPrecEvalWord α lam ℓ f g`. -/
theorem srfPoleDecode_eq_some_of_floor_unicity [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) (R : PoleRawWord F α lam ℓ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ)) (hred : IsReducedTuple f g)
    (hR : IsReducedPoleRaw α lam R)
    (hdist : poleDist hℓ α lam (multiPrecEvalWord α lam ℓ f g) ⟦R⟧ ≤ t)
    (huniv : (t : ℤ) ≤ ((∑ j : ι, (lam j : ℤ)) - (d_f : ℤ) - (d_g : ℤ) + 1) / 2) :
    ∃ (ψ' : Fin ℓ → F[X]) (φ' : F[X]),
      srfPoleDecode hα lam R d_f d_g t = some (ψ', φ') ∧
      IsReducedTuple ψ' φ' ∧
      φ'.degree < (d_g : WithBot ℕ) ∧
      (∀ i : Fin ℓ, (ψ' i).degree < (d_f : WithBot ℕ)) ∧
      poleDist hℓ α lam (multiPrecEvalWord α lam ℓ ψ' φ') ⟦R⟧ ≤ t ∧
      multiPrecEvalWord α lam ℓ ψ' φ' = multiPrecEvalWord α lam ℓ f g :=
  srfPoleDecode_eq_some_of_unicity_bound hℓ hα lam R hf hg hred hR hdist (by omega)

end PoleDecodingAndUnicity

end Papers.arxiv_2508_05284
