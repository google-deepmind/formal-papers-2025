module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "A Fresh Look at Bivariate
   Binomial Distributions", arXiv:2512.04132, https://arxiv.org/abs/2512.04132, DOI:
   https://doi.org/10.46298/entics.17042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04132.Defs
public import Papers.arxiv_2512_04132.BivBinomialDefs
public import Papers.arxiv_2512_04132.Preliminaries

import Mathlib.Data.Fintype.BigOperators
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bivariate Binomial Distribution: Combinatorics, Examples, Marginals, and Convolution

Formalization of Section 3 (Lemma 3.2, Example 3.4, Remark 3.5, Lemma 3.6, Proposition 3.7, and
Erratum 4) of Bart Jacobs, *A Fresh Look at Bivariate Binomial Distributions* (`arXiv:2512.04132`),
under standard Lean axioms.

## Main declarations

- `sum_multisetCoeff_marginalHeadsN_eq_prod_choose`,
  `sum_multisetCoeff_marginalHeads_eq_choose_mul_choose`: Lemma 3.2.
- `exTwoCoin`, `not_isNonEntwined_exTwoCoin`, `multinomialPMF_two_exTwoCoin_values`,
  `bivBinomialPMF_two_exTwoCoin_values`: Example 3.4.
- `bivBinAltLiteralWeight`, `bivBinAltLiteralWeight_one_exTwoCoin_sum_ne_one`,
  `not_forall_bivBinAltLiteralWeight_sum_eq_one`, `marginalTails`, `flipTwoCoin`,
  `map_marginalTails_multinomialPMF_eq_bivBinomialNatPMF`,
  `toReal_map_marginalTailsFin_multinomialSubPMF`: Remark 3.5(1) and Erratum 4 (disproving the
  literal repeated-`γ(0,0)` expression and
  proving the corrected Bayramoğlu–Elmastaş marginal-tails formula).
- `filter_marginalHeads_eq_image_of_le`, `filter_marginalHeads_eq_image_of_lt`,
  `bivBinomialPMF_apply_of_le`, `bivBinomialPMF_apply_of_lt`: Remark 3.5(2).
- `map_fst_bivBinomialPMF`, `map_snd_bivBinomialPMF`, `map_fst_bivBinomialNatPMF`,
  `map_snd_bivBinomialNatPMF`, `bivBinomialPMF_pmfProd`, `IsNonEntwined.bivBinomialPMF`:
  Lemma 3.6.
- `pmfConv_bivBinomialNatPMF`, `bivBinomialNatPMF_zero`, `bivBinomialNatPMF_one`,
  `bivBinomialNatPMF_eq_pmfConvPow`: Proposition 3.7.

## Formalization Notes

- `\label{BivBinAltEqn}` (`bivariate-binomial.tex:1403-1412`, Eq. (13)) prints
  `\gamma(0,0)^i \cdot \gamma(0,0)^{k-i} \cdot \gamma(0,0)^{l-i} \cdot \gamma(0,0)^{K-k-l+i}`
  with `\gamma(0,0)` repeated four times instead of `\gamma(0,0)^i \cdot \gamma(0,1)^{k-i} \cdot
  \gamma(1,0)^{l-i} \cdot \gamma(1,1)^{K-k-l+i}`. The literal expression fails to sum to `1`
  (e.g. `3/2 ≠ 1` at `K = 1`, `γ = exTwoCoin`) and differs from the marginal-tails distribution.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_04132

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Lemma 3.2 (`MarginalHeadsCoefficientLem`) -/

private lemma prod_ite_pow_eq_pow_sum {ι R : Type*} [CommMonoid R] (s : Finset ι)
    (p : ι → Prop) [DecidablePred p] (x : R) (a : ι → ℕ) :
    ∏ i ∈ s, (if p i then x ^ a i else 1) = x ^ (∑ i ∈ s, if p i then a i else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    by_cases h : p i <;> simp [h, pow_add]

private lemma sum_ite_count_eq_marginalHeadsN (N : ℕ) (φ : Multiset (Fin N → Fin 2)) (i : Fin N) :
    (∑ b : Fin N → Fin 2, if b i = 1 then φ.count b else 0) = marginalHeadsN N φ i := by
  rw [marginalHeadsN_apply, count_map_eq_sum_filter, Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ φ.toFinset)]
  intro b _ hb
  have hnot : b ∉ φ := fun h ↦ hb (Multiset.mem_toFinset.mpr h)
  simp [Multiset.count_eq_zero_of_notMem hnot]

/-- Natural-number marginal-heads coefficient sum for arbitrary `K N : ℕ` and target head-count
vector `m : Fin N → ℕ`: summing `multisetCoeff φ` over multisets of size `K` with marginal
heads `m` equals `∏ i, K.choose (m i)`. -/
theorem sum_multisetCoeff_marginalHeadsN_nat_eq_prod_choose (K N : ℕ) (m : Fin N → ℕ) :
    ∑ φ ∈ (multisetCardFinset (Fin N → Fin 2) K).filter
      (fun φ ↦ marginalHeadsN N φ = m),
      multisetCoeff φ = ∏ i : Fin N, K.choose (m i) := by
  classical
  let P : MvPolynomial (Fin N) ℕ := ∏ i : Fin N, (1 + MvPolynomial.X i)
  have hP : P = ∑ b : Fin N → Fin 2,
      ∏ i : Fin N, if b i = 1 then (MvPolynomial.X i : MvPolynomial (Fin N) ℕ) else 1 := by
    calc
      P = ∏ i : Fin N, ∑ c : Fin 2,
            if c = 1 then (MvPolynomial.X i : MvPolynomial (Fin N) ℕ) else 1 :=
          Finset.prod_congr rfl fun i _ ↦ by rw [Fin.sum_univ_two]; simp [add_comm]
      _ = _ := Fintype.prod_sum _
  have hLHS : P ^ K = ∑ k ∈ Finset.piAntidiag Finset.univ K,
      MvPolynomial.C (Nat.multinomial Finset.univ k) *
        ∏ i : Fin N, MvPolynomial.X i ^ (∑ b : Fin N → Fin 2, if b i = 1 then k b else 0) := by
    rw [hP, Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← MvPolynomial.C_eq_natCast, Nat.cast_id]
    congr 1
    calc
      ∏ b : Fin N → Fin 2,
          (∏ i : Fin N, if b i = 1 then (MvPolynomial.X i : MvPolynomial (Fin N) ℕ) else 1) ^ k b
          = ∏ b : Fin N → Fin 2, ∏ i : Fin N,
              if b i = 1 then (MvPolynomial.X i : MvPolynomial (Fin N) ℕ) ^ k b else 1 :=
            Finset.prod_congr rfl fun b _ ↦ by
              rw [← Finset.prod_pow]
              exact Finset.prod_congr rfl fun i _ ↦ by by_cases hbi : b i = 1 <;> simp [hbi]
      _ = ∏ i : Fin N, ∏ b : Fin N → Fin 2,
            if b i = 1 then (MvPolynomial.X i : MvPolynomial (Fin N) ℕ) ^ k b else 1 :=
          Finset.prod_comm
      _ = _ := Finset.prod_congr rfl fun i _ ↦
            prod_ite_pow_eq_pow_sum Finset.univ (fun b ↦ b i = 1) (MvPolynomial.X i) k
  have hRHS : P ^ K = ∑ f : Fin N → Fin (K + 1),
      MvPolynomial.C (∏ i : Fin N, K.choose (f i).1) *
        ∏ i : Fin N, MvPolynomial.X i ^ (f i).1 := by
    calc
      P ^ K = ∏ i : Fin N, (MvPolynomial.X i + 1 : MvPolynomial (Fin N) ℕ) ^ K := by
        simp [P, Finset.prod_pow, add_comm]
      _ = ∏ i : Fin N, ∑ j : Fin (K + 1),
            MvPolynomial.C (K.choose j.1) * (MvPolynomial.X i : MvPolynomial (Fin N) ℕ) ^ j.1 :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [add_pow, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [one_pow, mul_one]
            rw [← MvPolynomial.C_eq_natCast, Nat.cast_id, mul_comm]
      _ = ∑ f : Fin N → Fin (K + 1), ∏ i : Fin N,
            MvPolynomial.C (K.choose (f i).1) *
              (MvPolynomial.X i : MvPolynomial (Fin N) ℕ) ^ (f i).1 := Fintype.prod_sum _
      _ = _ := Finset.sum_congr rfl fun f _ ↦ by rw [Finset.prod_mul_distrib, map_prod]
  let d : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm m
  have hL : ∑ φ ∈ (multisetCardFinset (Fin N → Fin 2) K).filter
        (fun φ ↦ marginalHeadsN N φ = m), multisetCoeff φ = (P ^ K).coeff d := by
    rw [hLHS, MvPolynomial.coeff_sum, Finset.sum_filter, multisetCardFinset_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Equiv.coe_toEmbedding, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_univ_X_pow]
    let φ := (multisetEquivFun (Fin N → Fin 2)).symm k
    have hk_fun : (fun b ↦ φ.count b) = k := funext fun b ↦ count_multisetEquivFun_symm k b
    have hm_eq : (∀ i : Fin N, (∑ b : Fin N → Fin 2, if b i = 1 then k b else 0) = d i) ↔
        marginalHeadsN N φ = m := by
      simp_rw [← hk_fun, sum_ite_count_eq_marginalHeadsN, funext_iff]
      exact ⟨fun h i ↦ by simpa [d] using h i, fun h i ↦ by simpa [d] using h i⟩
    have hmc : multisetCoeff φ = Nat.multinomial Finset.univ k := by
      rw [multisetCoeff_eq_natMultinomial]
      exact Nat.multinomial_congr fun b _ ↦ count_multisetEquivFun_symm k b
    have hcoe : (multisetEquivFun (Fin N → Fin 2)).symm.toEquiv k = φ := rfl
    rw [hcoe]
    split_ifs
    · exact hmc.trans (mul_one _).symm
    · exact absurd (hm_eq.mpr ‹_›) ‹_›
    · exact absurd (hm_eq.mp ‹_›) ‹_›
    · exact (mul_zero _).symm
  have hR : (P ^ K).coeff d = ∏ i : Fin N, K.choose (m i) := by
    rw [hRHS, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_univ_X_pow]
    by_cases hm : ∀ i : Fin N, m i ≤ K
    · let n : Fin N → Fin (K + 1) := fun i ↦ ⟨m i, Nat.lt_succ_of_le (hm i)⟩
      rw [Finset.sum_eq_single n]
      · split_ifs with h
        · simp [n]
        · exact absurd (fun i ↦ by simp [n, d]) h
      · intro f _ hfn
        split_ifs with h
        · exact absurd (funext fun i ↦ Fin.ext (by simpa [n, d] using h i)) hfn
        · simp
      · intro h; exact absurd (Finset.mem_univ n) h
    · push Not at hm
      rcases hm with ⟨i₀, hi₀⟩
      rw [Finset.sum_eq_zero]
      · exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Nat.choose_eq_zero_of_lt hi₀)).symm
      · intro f _
        split_ifs with h
        · have hle : (f i₀).1 ≤ K := Nat.lt_succ_iff.mp (f i₀).2
          have hEq : (f i₀).1 = m i₀ := by simpa [d] using h i₀
          omega
        · simp
  exact hL.trans hR

/-- For all `K N : ℕ` and `n : Fin N → Fin (K + 1)`, summing `multisetCoeff φ` over multisets of
size `K` in `Fin N → Fin 2` with marginal heads `(n i).1` equals `∏ i, K.choose (n i).1`. -/
theorem sum_multisetCoeff_marginalHeadsN_eq_prod_choose (K N : ℕ) (n : Fin N → Fin (K + 1)) :
    ∑ φ ∈ (multisetCardFinset (Fin N → Fin 2) K).filter
      (fun φ ↦ marginalHeadsN N φ = fun i ↦ (n i).1),
      multisetCoeff φ = ∏ i : Fin N, K.choose (n i).1 :=
  sum_multisetCoeff_marginalHeadsN_nat_eq_prod_choose K N (fun i ↦ (n i).1)

/-- Marginal-heads coefficient sum identity stated with an explicit `1 ≤ N` hypothesis. -/
theorem sum_multisetCoeff_marginalHeadsN_eq_prod_choose_of_pos (K N : ℕ) (_hN : 1 ≤ N)
    (n : Fin N → Fin (K + 1)) :
    ∑ φ ∈ (multisetCardFinset (Fin N → Fin 2) K).filter
      (fun φ ↦ marginalHeadsN N φ = fun i ↦ (n i).1),
      multisetCoeff φ = ∏ i : Fin N, K.choose (n i).1 :=
  sum_multisetCoeff_marginalHeadsN_eq_prod_choose K N n

/-- Real-valued marginal-heads coefficient sum identity for `N`-dimensional coins. -/
theorem sum_multisetCoeff_marginalHeadsN_real_eq_prod_choose (K N : ℕ)
    (n : Fin N → Fin (K + 1)) :
    ∑ φ ∈ (multisetCardFinset (Fin N → Fin 2) K).filter
      (fun φ ↦ marginalHeadsN N φ = fun i ↦ (n i).1),
      (multisetCoeff φ : ℝ) = ∏ i : Fin N, (K.choose (n i).1 : ℝ) := by
  exact_mod_cast sum_multisetCoeff_marginalHeadsN_eq_prod_choose K N n

private def fin2FunEquivProd : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

private def multisetEquivOfEquiv {X Y : Type*} (e : X ≃ Y) : Multiset X ≃ Multiset Y where
  toFun φ := φ.map e
  invFun ψ := ψ.map e.symm
  left_inv φ := by simp
  right_inv ψ := by simp

private lemma multisetCoeff_map_equiv {X Y : Type*} [Finite X] [DecidableEq X]
    [Finite Y] [DecidableEq Y] (e : X ≃ Y) (φ : Multiset X) :
    multisetCoeff (φ.map e) = multisetCoeff φ := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have h1 := prod_factorial_mul_multisetCoeff (φ.map e)
  have h2 := prod_factorial_mul_multisetCoeff φ
  rw [Multiset.card_map] at h1
  have hprod : ∏ y : Y, ((φ.map e).count y).factorial = ∏ x : X, (φ.count x).factorial := by
    symm; refine Fintype.prod_equiv e _ _ fun x ↦ ?_
    rw [Multiset.count_map_eq_count' _ _ e.injective]
  rw [hprod] at h1
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _) (h1.trans h2.symm)

private lemma marginalHeads_map_fin2FunEquivProd (φ : Multiset (Fin 2 → Fin 2)) :
    marginalHeads (φ.map fin2FunEquivProd) = (marginalHeadsN 2 φ 0, marginalHeadsN 2 φ 1) := by
  simp only [marginalHeads_def, marginalHeadsN_apply, Multiset.map_map]; rfl

/-- Two-dimensional (`N = 2`) marginal-heads coefficient sum identity on `ℕ`. -/
theorem sum_multisetCoeff_marginalHeads_nat_eq_choose_mul_choose (K n₁ n₂ : ℕ) :
    ∑ φ ∈ (multisetCardFinset (Fin 2 × Fin 2) K).filter
      (fun φ ↦ marginalHeads φ = (n₁, n₂)),
      multisetCoeff φ = K.choose n₁ * K.choose n₂ := by
  classical
  let eM := multisetEquivOfEquiv fin2FunEquivProd
  let S₁ := (multisetCardFinset (Fin 2 → Fin 2) K).filter (fun φ ↦ marginalHeadsN 2 φ = ![n₁, n₂])
  let S₂ := (multisetCardFinset (Fin 2 × Fin 2) K).filter (fun φ ↦ marginalHeads φ = (n₁, n₂))
  have hmem : ∀ φ : Multiset (Fin 2 → Fin 2), φ ∈ S₁ ↔ eM φ ∈ S₂ := fun φ ↦ by
    simp only [S₁, S₂, Finset.mem_filter, mem_multisetCardFinset, eM, multisetEquivOfEquiv,
      Equiv.coe_fn_mk, Multiset.card_map, marginalHeads_map_fin2FunEquivProd]
    refine ⟨fun ⟨hc, hm⟩ ↦ ⟨hc, by rw [hm]; rfl⟩, fun ⟨hc, hm⟩ ↦ ⟨hc, funext fun i ↦ ?_⟩⟩
    fin_cases i
    · exact congrArg Prod.fst hm
    · exact congrArg Prod.snd hm
  have hsum : ∑ φ ∈ S₁, multisetCoeff φ = ∑ ψ ∈ S₂, multisetCoeff ψ := by
    refine Finset.sum_bij (fun φ _ ↦ eM φ) (fun φ hφ ↦ (hmem φ).mp hφ)
      (fun _ _ _ _ h ↦ eM.injective h)
      (fun ψ hψ ↦ ⟨eM.symm ψ, (hmem (eM.symm ψ)).mpr (by simpa using hψ), by simp⟩)
      (fun φ _ ↦ (multisetCoeff_map_equiv fin2FunEquivProd φ).symm)
  rw [← hsum]
  simpa [Fin.prod_univ_two] using
    sum_multisetCoeff_marginalHeadsN_nat_eq_prod_choose K 2 ![n₁, n₂]

/-- Two-dimensional (`N = 2`) marginal-heads coefficient sum identity on `Fin (K + 1)`. -/
theorem sum_multisetCoeff_marginalHeads_eq_choose_mul_choose (K : ℕ) (n₁ n₂ : Fin (K + 1)) :
    ∑ φ ∈ (multisetCardFinset (Fin 2 × Fin 2) K).filter
      (fun φ ↦ marginalHeads φ = (n₁.1, n₂.1)),
      multisetCoeff φ = K.choose n₁.1 * K.choose n₂.1 :=
  sum_multisetCoeff_marginalHeads_nat_eq_choose_mul_choose K n₁.1 n₂.1

/-! ### Example 3.4 (`BivBinEx`) -/

/-- Concrete two-coin distribution
`γ = (3/8)|0,0⟩ + (5/12)|0,1⟩ + (1/12)|1,0⟩ + (1/8)|1,1⟩`. -/
noncomputable def exTwoCoin : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype
    (fun b : Fin 2 × Fin 2 ↦
      if b = (0, 0) then ENNReal.ofReal (3 / 8)
      else if b = (0, 1) then ENNReal.ofReal (5 / 12)
      else if b = (1, 0) then ENNReal.ofReal (1 / 12)
      else ENNReal.ofReal (1 / 8))
    (by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.isValue, Prod.mk.injEq, zero_ne_one, and_false, ↓reduceIte,
        and_self, one_ne_zero, and_true]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)

/-- Definitional evaluation for `exTwoCoin`. -/
lemma exTwoCoin_def (b : Fin 2 × Fin 2) :
    exTwoCoin b =
      if b = (0, 0) then ENNReal.ofReal (3 / 8)
      else if b = (0, 1) then ENNReal.ofReal (5 / 12)
      else if b = (1, 0) then ENNReal.ofReal (1 / 12)
      else ENNReal.ofReal (1 / 8) := by rfl

/-- Evaluation of `exTwoCoin` at `(0, 0)`. -/
@[simp] lemma exTwoCoin_zero_zero : exTwoCoin (0, 0) = ENNReal.ofReal (3 / 8) := by
  simp [exTwoCoin_def]

/-- Evaluation of `exTwoCoin` at `(0, 1)`. -/
@[simp] lemma exTwoCoin_zero_one : exTwoCoin (0, 1) = ENNReal.ofReal (5 / 12) := by
  simp [exTwoCoin_def]

/-- Evaluation of `exTwoCoin` at `(1, 0)`. -/
@[simp] lemma exTwoCoin_one_zero : exTwoCoin (1, 0) = ENNReal.ofReal (1 / 12) := by
  simp [exTwoCoin_def]

/-- Evaluation of `exTwoCoin` at `(1, 1)`. -/
@[simp] lemma exTwoCoin_one_one : exTwoCoin (1, 1) = ENNReal.ofReal (1 / 8) := by
  simp [exTwoCoin_def]

/-- Real probabilities of `exTwoCoin` on all four outcomes. -/
lemma toReal_exTwoCoin :
    (exTwoCoin (0, 0)).toReal = 3 / 8 ∧ (exTwoCoin (0, 1)).toReal = 5 / 12 ∧
      (exTwoCoin (1, 0)).toReal = 1 / 12 ∧ (exTwoCoin (1, 1)).toReal = 1 / 8 := by
  rw [exTwoCoin_zero_zero, exTwoCoin_zero_one, exTwoCoin_one_zero, exTwoCoin_one_one,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The concrete two-coin distribution `exTwoCoin` is entwined (not a product of its
marginals). -/
theorem not_isNonEntwined_exTwoCoin : ¬ IsNonEntwined exTwoCoin := by
  rw [isNonEntwined_fin2_iff]
  rcases toReal_exTwoCoin with ⟨h00, h01, h10, h11⟩
  rw [h00, h01, h10, h11]
  norm_num

private lemma multisetCoeff_two_singleton (a : Fin 2 × Fin 2) :
    multisetCoeff (2 • ({a} : Multiset (Fin 2 × Fin 2))) = 1 := by
  have h := prod_factorial_mul_multisetCoeff (2 • ({a} : Multiset (Fin 2 × Fin 2)))
  have hprod : ∏ x : Fin 2 × Fin 2, ((2 • ({a} : Multiset (Fin 2 × Fin 2))).count x).factorial =
      2 := by
    rw [Finset.prod_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp only [Multiset.card_nsmul, Multiset.card_singleton, mul_one, Nat.factorial_two] at h
  rw [hprod] at h; omega

private lemma multisetCoeff_add_singletons {a b : Fin 2 × Fin 2} (hab : a ≠ b) :
    multisetCoeff ({a} + {b} : Multiset (Fin 2 × Fin 2)) = 2 := by
  have h := prod_factorial_mul_multisetCoeff ({a} + {b} : Multiset (Fin 2 × Fin 2))
  have hprod : ∏ x : Fin 2 × Fin 2, (({a} + {b} : Multiset (Fin 2 × Fin 2)).count x).factorial =
      1 := by
    refine Finset.prod_eq_one fun x _ ↦ ?_
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · by_cases hxb : x = b
      · subst hxb; simp [Ne.symm hab]
      · simp [hxa, hxb]
  simp only [Multiset.card_add, Multiset.card_singleton, Nat.reduceAdd, Nat.factorial_two] at h
  rw [hprod, one_mul] at h; exact h

private lemma toReal_multinomialPMF_two_nsmul_singleton (γ : PMF (Fin 2 × Fin 2))
    (a : Fin 2 × Fin 2) :
    (multinomialPMF 2 γ (2 • ({a} : Multiset (Fin 2 × Fin 2)))).toReal = (γ a).toReal ^ 2 := by
  rw [toReal_multinomialPMF_apply, ite_eq_left (by simp), multisetCoeff_two_singleton,
    Nat.cast_one, one_mul, Finset.prod_eq_single a]
  · simp
  · intro x _ hxa; simp [hxa]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma toReal_multinomialPMF_two_add_singletons (γ : PMF (Fin 2 × Fin 2))
    {a b : Fin 2 × Fin 2} (hab : a ≠ b) :
    (multinomialPMF 2 γ ({a} + {b} : Multiset (Fin 2 × Fin 2))).toReal =
      2 * (γ a).toReal * (γ b).toReal := by
  rw [toReal_multinomialPMF_apply, ite_eq_left (by simp), multisetCoeff_add_singletons hab]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hprod :
      ∏ x : Fin 2 × Fin 2, (γ x).toReal ^ (({a} + {b} : Multiset (Fin 2 × Fin 2)).count x) =
        (γ a).toReal * (γ b).toReal := by
    rw [← Finset.insert_erase (Finset.mem_univ a), Finset.prod_insert (Finset.notMem_erase _ _),
      ← Finset.insert_erase hb, Finset.prod_insert (Finset.notMem_erase _ _),
      Finset.prod_eq_one]
    · simp [hab, hab.symm]
    · intro x hx
      have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
      simp [hxa, hxb]
  rw [hprod]; norm_num [mul_assoc]

/-- Exact real values of `multinomialPMF 2 exTwoCoin` on all 10 two-element multisets. -/
theorem toReal_multinomialPMF_two_exTwoCoin_values :
    (multinomialPMF 2 exTwoCoin (2 • {(0, 0)})).toReal = 9 / 64 ∧
      (multinomialPMF 2 exTwoCoin ({(0, 0)} + {(0, 1)})).toReal = 5 / 16 ∧
      (multinomialPMF 2 exTwoCoin (2 • {(0, 1)})).toReal = 25 / 144 ∧
      (multinomialPMF 2 exTwoCoin ({(0, 0)} + {(1, 0)})).toReal = 1 / 16 ∧
      (multinomialPMF 2 exTwoCoin ({(0, 1)} + {(1, 0)})).toReal = 5 / 72 ∧
      (multinomialPMF 2 exTwoCoin (2 • {(1, 0)})).toReal = 1 / 144 ∧
      (multinomialPMF 2 exTwoCoin ({(0, 0)} + {(1, 1)})).toReal = 3 / 32 ∧
      (multinomialPMF 2 exTwoCoin ({(0, 1)} + {(1, 1)})).toReal = 5 / 48 ∧
      (multinomialPMF 2 exTwoCoin ({(1, 0)} + {(1, 1)})).toReal = 1 / 48 ∧
      (multinomialPMF 2 exTwoCoin (2 • {(1, 1)})).toReal = 1 / 64 := by
  rcases toReal_exTwoCoin with ⟨h00, h01, h10, h11⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first
      | rw [toReal_multinomialPMF_two_nsmul_singleton]
      | rw [toReal_multinomialPMF_two_add_singletons _ (by decide)]) <;>
    (simp only [h00, h01, h10, h11]; norm_num)

/-- Exact `ℝ≥0∞` values of `multinomialPMF 2 exTwoCoin` on all 10 two-element multisets. -/
theorem multinomialPMF_two_exTwoCoin_values :
    multinomialPMF 2 exTwoCoin (2 • {(0, 0)}) = 9 / 64 ∧
      multinomialPMF 2 exTwoCoin ({(0, 0)} + {(0, 1)}) = 5 / 16 ∧
      multinomialPMF 2 exTwoCoin (2 • {(0, 1)}) = 25 / 144 ∧
      multinomialPMF 2 exTwoCoin ({(0, 0)} + {(1, 0)}) = 1 / 16 ∧
      multinomialPMF 2 exTwoCoin ({(0, 1)} + {(1, 0)}) = 5 / 72 ∧
      multinomialPMF 2 exTwoCoin (2 • {(1, 0)}) = 1 / 144 ∧
      multinomialPMF 2 exTwoCoin ({(0, 0)} + {(1, 1)}) = 3 / 32 ∧
      multinomialPMF 2 exTwoCoin ({(0, 1)} + {(1, 1)}) = 5 / 48 ∧
      multinomialPMF 2 exTwoCoin ({(1, 0)} + {(1, 1)}) = 1 / 48 ∧
      multinomialPMF 2 exTwoCoin (2 • {(1, 1)}) = 1 / 64 := by
  rcases toReal_multinomialPMF_two_exTwoCoin_values with
    ⟨m00, m01, m02, m10, m11a, m20, m11b, m12, m21, m22⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
      (ENNReal.div_ne_top (by simp) (by simp))).mp ?_ <;>
    (first | rw [m00] | rw [m01] | rw [m02] | rw [m10] | rw [m11a] |
      rw [m20] | rw [m11b] | rw [m12] | rw [m21] | rw [m22]) <;>
    simp [ENNReal.toReal_div]

private lemma counts4_two_coin (φ : Multiset (Fin 2 × Fin 2)) :
    φ.count (0, 0) + φ.count (0, 1) + φ.count (1, 0) + φ.count (1, 1) = φ.card := by
  have h := card_eq_sum_count φ
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h
  omega

private lemma multiset_ext_two {φ ψ : Multiset (Fin 2 × Fin 2)}
    (h00 : φ.count (0, 0) = ψ.count (0, 0)) (h01 : φ.count (0, 1) = ψ.count (0, 1))
    (h10 : φ.count (1, 0) = ψ.count (1, 0)) (h11 : φ.count (1, 1) = ψ.count (1, 1)) :
    φ = ψ := by
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> assumption

private lemma mem_filter_marginalHeads_iff_counts {K n₁ n₂ : ℕ} (φ : Multiset (Fin 2 × Fin 2)) :
    φ ∈ (multisetCardFinset (Fin 2 × Fin 2) K).filter (fun φ ↦ marginalHeads φ = (n₁, n₂)) ↔
      φ.count (0, 0) + φ.count (0, 1) + φ.count (1, 0) + φ.count (1, 1) = K ∧
        φ.count (1, 0) + φ.count (1, 1) = n₁ ∧ φ.count (0, 1) + φ.count (1, 1) = n₂ := by
  rw [Finset.mem_filter, mem_multisetCardFinset, ← counts4_two_coin φ, marginalHeads_eq_counts,
    Prod.ext_iff]

private lemma filter_marginalHeads_two_one_one :
    (multisetCardFinset (Fin 2 × Fin 2) 2).filter (fun φ ↦ marginalHeads φ = (1, 1)) =
      {({(0, 1)} + {(1, 0)} : Multiset (Fin 2 × Fin 2)), ({(0, 0)} + {(1, 1)})} := by
  ext φ
  rw [mem_filter_marginalHeads_iff_counts, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, h1, h2⟩
    by_cases h11 : φ.count (1, 1) = 0
    · left
      have hc : ({(0, 1)} + {(1, 0)} : Multiset (Fin 2 × Fin 2)).count (0, 0) = 0 ∧
          ({(0, 1)} + {(1, 0)} : Multiset (Fin 2 × Fin 2)).count (0, 1) = 1 ∧
          ({(0, 1)} + {(1, 0)} : Multiset (Fin 2 × Fin 2)).count (1, 0) = 1 ∧
          ({(0, 1)} + {(1, 0)} : Multiset (Fin 2 × Fin 2)).count (1, 1) = 0 := by decide
      exact multiset_ext_two (by omega) (by omega) (by omega) (by omega)
    · right
      have hc : ({(0, 0)} + {(1, 1)} : Multiset (Fin 2 × Fin 2)).count (0, 0) = 1 ∧
          ({(0, 0)} + {(1, 1)} : Multiset (Fin 2 × Fin 2)).count (0, 1) = 0 ∧
          ({(0, 0)} + {(1, 1)} : Multiset (Fin 2 × Fin 2)).count (1, 0) = 0 ∧
          ({(0, 0)} + {(1, 1)} : Multiset (Fin 2 × Fin 2)).count (1, 1) = 1 := by decide
      exact multiset_ext_two (by omega) (by omega) (by omega) (by omega)
  · rintro (rfl | rfl) <;> decide

private lemma bivBinomial_two_singleton_eq (n₁ n₂ : Fin 3)
    (ψ : Multiset (Fin 2 × Fin 2)) (c00 c01 c10 c11 : ℕ)
    (huniq : ∀ a b c d : ℕ, a + b + c + d = 2 → c + d = n₁.1 → b + d = n₂.1 →
      a = c00 ∧ b = c01 ∧ c = c10 ∧ d = c11)
    (h00 : ψ.count (0, 0) = c00 := by decide) (h01 : ψ.count (0, 1) = c01 := by decide)
    (h10 : ψ.count (1, 0) = c10 := by decide) (h11 : ψ.count (1, 1) = c11 := by decide)
    (hsum : c00 + c01 + c10 + c11 = 2 := by rfl)
    (h1 : c10 + c11 = n₁.1 := by rfl) (h2 : c01 + c11 = n₂.1 := by rfl) :
    (bivBinomialPMF 2 exTwoCoin (n₁, n₂)).toReal = (multinomialPMF 2 exTwoCoin ψ).toReal := by
  have hfilt : (multisetCardFinset (Fin 2 × Fin 2) 2).filter
      (fun φ ↦ marginalHeads φ = (n₁.1, n₂.1)) = {ψ} := by
    ext φ
    rw [mem_filter_marginalHeads_iff_counts, Finset.mem_singleton]
    refine ⟨fun ⟨hs, ha, hb⟩ ↦ ?_, fun h ↦ h ▸ by rw [h00, h01, h10, h11]; exact ⟨hsum, h1, h2⟩⟩
    rcases huniq _ _ _ _ hs ha hb with ⟨e0, e1, e2, e3⟩
    exact multiset_ext_two (e0.trans h00.symm) (e1.trans h01.symm)
      (e2.trans h10.symm) (e3.trans h11.symm)
  rw [toReal_bivBinomialPMF_apply, hfilt, Finset.sum_singleton]

/-- Exact real values of `bivBinomialPMF 2 exTwoCoin` on all 9 points of `Fin 3 × Fin 3`. -/
theorem toReal_bivBinomialPMF_two_exTwoCoin_values :
    (bivBinomialPMF 2 exTwoCoin (0, 0)).toReal = 9 / 64 ∧
      (bivBinomialPMF 2 exTwoCoin (0, 1)).toReal = 5 / 16 ∧
      (bivBinomialPMF 2 exTwoCoin (0, 2)).toReal = 25 / 144 ∧
      (bivBinomialPMF 2 exTwoCoin (1, 0)).toReal = 1 / 16 ∧
      (bivBinomialPMF 2 exTwoCoin (1, 1)).toReal = 47 / 288 ∧
      (bivBinomialPMF 2 exTwoCoin (1, 2)).toReal = 5 / 48 ∧
      (bivBinomialPMF 2 exTwoCoin (2, 0)).toReal = 1 / 144 ∧
      (bivBinomialPMF 2 exTwoCoin (2, 1)).toReal = 1 / 48 ∧
      (bivBinomialPMF 2 exTwoCoin (2, 2)).toReal = 1 / 64 := by
  rcases toReal_multinomialPMF_two_exTwoCoin_values with
    ⟨m00, m01, m02, m10, m11a, m20, m11b, m12, m21, m22⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bivBinomial_two_singleton_eq 0 0 (2 • {(0, 0)}) 2 0 0 0
      (fun _ _ _ _ _ _ _ ↦ by omega), m00]
  · rw [bivBinomial_two_singleton_eq 0 1 ({(0, 0)} + {(0, 1)}) 1 1 0 0
      (fun _ _ _ _ _ _ _ ↦ by omega), m01]
  · rw [bivBinomial_two_singleton_eq 0 2 (2 • {(0, 1)}) 0 2 0 0
      (fun _ _ _ _ _ _ _ ↦ by omega), m02]
  · rw [bivBinomial_two_singleton_eq 1 0 ({(0, 0)} + {(1, 0)}) 1 0 1 0
      (fun _ _ _ _ _ _ _ ↦ by omega), m10]
  · rw [toReal_bivBinomialPMF_apply]
    change ∑ φ ∈ (multisetCardFinset (Fin 2 × Fin 2) 2).filter
        (fun φ ↦ marginalHeads φ = (1, 1)), (multinomialPMF 2 exTwoCoin φ).toReal = 47 / 288
    rw [filter_marginalHeads_two_one_one, Finset.sum_pair (by decide), m11a, m11b]; norm_num
  · rw [bivBinomial_two_singleton_eq 1 2 ({(0, 1)} + {(1, 1)}) 0 1 0 1
      (fun _ _ _ _ _ _ _ ↦ by omega), m12]
  · rw [bivBinomial_two_singleton_eq 2 0 (2 • {(1, 0)}) 0 0 2 0
      (fun _ _ _ _ _ _ _ ↦ by omega), m20]
  · rw [bivBinomial_two_singleton_eq 2 1 ({(1, 0)} + {(1, 1)}) 0 0 1 1
      (fun _ _ _ _ _ _ _ ↦ by omega), m21]
  · rw [bivBinomial_two_singleton_eq 2 2 (2 • {(1, 1)}) 0 0 0 2
      (fun _ _ _ _ _ _ _ ↦ by omega), m22]

/-- Exact `ℝ≥0∞` values of `bivBinomialPMF 2 exTwoCoin` on all 9 points of `Fin 3 × Fin 3`. -/
theorem bivBinomialPMF_two_exTwoCoin_values :
    bivBinomialPMF 2 exTwoCoin (0, 0) = 9 / 64 ∧
      bivBinomialPMF 2 exTwoCoin (0, 1) = 5 / 16 ∧
      bivBinomialPMF 2 exTwoCoin (0, 2) = 25 / 144 ∧
      bivBinomialPMF 2 exTwoCoin (1, 0) = 1 / 16 ∧
      bivBinomialPMF 2 exTwoCoin (1, 1) = 47 / 288 ∧
      bivBinomialPMF 2 exTwoCoin (1, 2) = 5 / 48 ∧
      bivBinomialPMF 2 exTwoCoin (2, 0) = 1 / 144 ∧
      bivBinomialPMF 2 exTwoCoin (2, 1) = 1 / 48 ∧
      bivBinomialPMF 2 exTwoCoin (2, 2) = 1 / 64 := by
  rcases toReal_bivBinomialPMF_two_exTwoCoin_values with
    ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
      (ENNReal.div_ne_top (by simp) (by simp))).mp ?_ <;>
    (first | rw [b00] | rw [b01] | rw [b02] | rw [b10] | rw [b11] |
      rw [b12] | rw [b20] | rw [b21] | rw [b22]) <;>
    simp [ENNReal.toReal_div]

/-! ### Remark 3.5 (`FormulationRem`) and Erratum 4 -/

/-- Literal source coefficient at `(k, l)` where `γ(0,0)` is repeated four times instead of
`γ(0,0), γ(0,1), γ(1,0), γ(1,1)`. -/
noncomputable def bivBinAltLiteralWeight (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) (k l : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (k + l - K) (min k l),
    ((K.factorial : ℝ) /
      ((i.factorial : ℝ) * ((k - i).factorial : ℝ) *
        ((l - i).factorial : ℝ) * ((K + i - (k + l)).factorial : ℝ))) *
    (γ (0, 0)).toReal ^ i * (γ (0, 0)).toReal ^ (k - i) *
    (γ (0, 0)).toReal ^ (l - i) * (γ (0, 0)).toReal ^ (K + i - (k + l))

/-- Definitional equation for `bivBinAltLiteralWeight`. -/
lemma bivBinAltLiteralWeight_def (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) (k l : ℕ) :
    bivBinAltLiteralWeight K γ k l =
      ∑ i ∈ Finset.Icc (k + l - K) (min k l),
        ((K.factorial : ℝ) /
          ((i.factorial : ℝ) * ((k - i).factorial : ℝ) *
            ((l - i).factorial : ℝ) * ((K + i - (k + l)).factorial : ℝ))) *
        (γ (0, 0)).toReal ^ i * (γ (0, 0)).toReal ^ (k - i) *
        (γ (0, 0)).toReal ^ (l - i) * (γ (0, 0)).toReal ^ (K + i - (k + l)) := by rfl

/-- Evaluation of `bivBinAltLiteralWeight` at `K = 1` and `γ = exTwoCoin`: every point of
`Fin 2 × Fin 2` gets weight `3 / 8`, so the total weight is `3 / 2 ≠ 1`. -/
theorem bivBinAltLiteralWeight_one_exTwoCoin_sum_ne_one :
    (∑ p : Fin 2 × Fin 2, bivBinAltLiteralWeight 1 exTwoCoin p.1.1 p.2.1) ≠ 1 := by
  have hval : ∀ p : Fin 2 × Fin 2, bivBinAltLiteralWeight 1 exTwoCoin p.1.1 p.2.1 = 3 / 8 := by
    intro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [bivBinAltLiteralWeight_def] <;> norm_num
  rw [Finset.sum_congr rfl fun p _ ↦ hval p]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Universal refutation: the literal repeated-`γ(0,0)` formula fails to define a probability
distribution (its weights do not sum to `1` in general). -/
theorem not_forall_bivBinAltLiteralWeight_sum_eq_one :
    ¬ (∀ (K : ℕ) (γ : PMF (Fin 2 × Fin 2)),
      ∑ p : Fin (K + 1) × Fin (K + 1), bivBinAltLiteralWeight K γ p.1.1 p.2.1 = 1) := by
  intro h
  exact bivBinAltLiteralWeight_one_exTwoCoin_sum_ne_one (h 1 exTwoCoin)

/-- Additive monoid homomorphism `tails : Multiset (Fin 2 × Fin 2) →+ ℕ × ℕ` counting `0`
(tails) in each marginal multiset. -/
def marginalTails : Multiset (Fin 2 × Fin 2) →+ ℕ × ℕ where
  toFun φ := ((φ.map Prod.fst).count 0, (φ.map Prod.snd).count 0)
  map_zero' := by simp
  map_add' φ ψ := by simp [Prod.mk_add_mk]

/-- Definitional equation for `marginalTails`. -/
lemma marginalTails_def :
    (marginalTails : Multiset (Fin 2 × Fin 2) → ℕ × ℕ) =
      fun φ ↦ ((φ.map Prod.fst).count 0, (φ.map Prod.snd).count 0) := by rfl

/-- Pointwise evaluation of `marginalTails`. -/
@[simp]
lemma marginalTails_apply (φ : Multiset (Fin 2 × Fin 2)) :
    marginalTails φ = ((φ.map Prod.fst).count 0, (φ.map Prod.snd).count 0) := by rfl

/-- Explicit count formula `tails(φ) = (φ(0,0) + φ(0,1), φ(0,0) + φ(1,0))`. -/
theorem marginalTails_eq_counts (φ : Multiset (Fin 2 × Fin 2)) :
    marginalTails φ = (φ.count (0, 0) + φ.count (0, 1), φ.count (0, 0) + φ.count (1, 0)) := by
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rcases a with ⟨a1, a2⟩
    have hcons : (a1, a2) ::ₘ s = {(a1, a2)} + s := by simp
    rw [hcons, map_add, ih]
    fin_cases a1 <;> fin_cases a2 <;>
      simp [marginalTails_apply, Prod.mk_add_mk] <;> omega

/-- First coordinate bound for `marginalTails`. -/
lemma marginalTails_fst_le (φ : Multiset (Fin 2 × Fin 2)) : (marginalTails φ).1 ≤ φ.card := by
  rw [marginalTails_apply]
  exact (Multiset.count_le_card 0 _).trans_eq (Multiset.card_map _ _)

/-- Second coordinate bound for `marginalTails`. -/
lemma marginalTails_snd_le (φ : Multiset (Fin 2 × Fin 2)) : (marginalTails φ).2 ≤ φ.card := by
  rw [marginalTails_apply]
  exact (Multiset.count_le_card 0 _).trans_eq (Multiset.card_map _ _)

/-- Marginal tails map restricted to `K`-element multisets, landing in
`Fin (K + 1) × Fin (K + 1)`. -/
def marginalTailsFin (K : ℕ) (φ : {φ : Multiset (Fin 2 × Fin 2) // φ.card = K}) :
    Fin (K + 1) × Fin (K + 1) :=
  (⟨(marginalTails φ.1).1, Nat.lt_succ_of_le ((marginalTails_fst_le φ.1).trans_eq φ.2)⟩,
   ⟨(marginalTails φ.1).2, Nat.lt_succ_of_le ((marginalTails_snd_le φ.1).trans_eq φ.2)⟩)

/-- Definitional equation for `marginalTailsFin`. -/
lemma marginalTailsFin_def (K : ℕ) (φ : {φ : Multiset (Fin 2 × Fin 2) // φ.card = K}) :
    marginalTailsFin K φ =
      (⟨(marginalTails φ.1).1, Nat.lt_succ_of_le ((marginalTails_fst_le φ.1).trans_eq φ.2)⟩,
       ⟨(marginalTails φ.1).2, Nat.lt_succ_of_le ((marginalTails_snd_le φ.1).trans_eq φ.2)⟩) := by
  rfl

/-- Coercing `marginalTailsFin` to `ℕ × ℕ` recovers `marginalTails`. -/
@[simp]
lemma prod_map_val_marginalTailsFin (K : ℕ)
    (φ : {φ : Multiset (Fin 2 × Fin 2) // φ.card = K}) :
    Prod.map Fin.val Fin.val (marginalTailsFin K φ) = marginalTails φ.1 := by rfl

/-- Bit-flip involution `(a, b) ↦ (1 - a, 1 - b)` on `Fin 2 × Fin 2`. -/
def flipTwoCoin (p : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  (1 - p.1, 1 - p.2)

/-- Definitional equation for `flipTwoCoin`. -/
lemma flipTwoCoin_def (p : Fin 2 × Fin 2) : flipTwoCoin p = (1 - p.1, 1 - p.2) := by rfl

/-- Pointwise evaluation of `flipTwoCoin`. -/
@[simp]
lemma flipTwoCoin_apply (p : Fin 2 × Fin 2) : flipTwoCoin p = (1 - p.1, 1 - p.2) := by rfl

/-- `flipTwoCoin` is an involution. -/
lemma flipTwoCoin_involutive : Function.Involutive flipTwoCoin := by
  rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

private def flipTwoCoinEquiv : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) where
  toFun := flipTwoCoin
  invFun := flipTwoCoin
  left_inv := flipTwoCoin_involutive
  right_inv := flipTwoCoin_involutive

private lemma map_flipTwoCoin_apply (γ : PMF (Fin 2 × Fin 2)) (a b : Fin 2) :
    (γ.map flipTwoCoin) (a, b) = γ (1 - a, 1 - b) := by
  rw [PMF.map_apply, tsum_eq_single (1 - a, 1 - b)]
  · split_ifs with h
    · rfl
    · exfalso; apply h; fin_cases a <;> fin_cases b <;> rfl
  · rintro ⟨c, d⟩ hcd
    split_ifs with h
    · exfalso; apply hcd
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
    · rfl

/-- Marginal heads after flipping every outcome equals marginal tails before flipping. -/
theorem marginalHeads_map_flipTwoCoin (φ : Multiset (Fin 2 × Fin 2)) :
    marginalHeads (φ.map flipTwoCoin) = marginalTails φ := by
  induction φ using Multiset.induction_on with
  | empty => simp [Prod.zero_eq_mk]
  | cons a s ih =>
    rcases a with ⟨a1, a2⟩
    have hcons : (a1, a2) ::ₘ s = {(a1, a2)} + s := by simp
    rw [hcons, Multiset.map_add, map_add, map_add, ih]
    fin_cases a1 <;> fin_cases a2 <;> simp [marginalHeads_eq_counts]

private lemma multinomialPMF_map_equiv {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y) (K : ℕ) (ω : PMF X) :
    (multinomialPMF K ω).map (Multiset.map e) = multinomialPMF K (ω.map e) := by
  classical
  ext ψ
  let eM := multisetEquivOfEquiv e
  rw [PMF.map_apply, tsum_eq_single (eM.symm ψ)]
  · have hcard : (eM.symm ψ).card = ψ.card := by simp [eM, multisetEquivOfEquiv]
    have hsymm : eM (eM.symm ψ) = ψ := eM.apply_symm_apply ψ
    split_ifs with h
    · rw [multinomialPMF_apply, multinomialPMF_apply, hcard]
      by_cases hc : ψ.card = K
      · rw [ite_eq_left hc, ite_eq_left hc]
        have hcoeff : multisetCoeff (eM.symm ψ) = multisetCoeff ψ :=
          (multisetCoeff_map_equiv e (eM.symm ψ)).symm.trans (congrArg multisetCoeff hsymm)
        rw [hcoeff]; congr 1
        refine Fintype.prod_equiv e _ _ fun x ↦ ?_
        have hmap : (ω.map e) (e x) = ω x := by
          rw [PMF.map_apply, tsum_eq_single x]
          · simp
          · intro x' hx'; simp [e.injective.eq_iff, hx'.symm]
        have hcnt : ψ.count (e x) = (eM.symm ψ).count x :=
          (congrArg (fun m : Multiset Y ↦ m.count (e x)) hsymm.symm).trans
            (Multiset.count_map_eq_count' _ _ e.injective x)
        rw [hmap, hcnt]
      · simp [hc]
    · exact absurd hsymm.symm h
  · intro φ hφ
    have hne : ψ ≠ Multiset.map e φ := fun h ↦
      hφ (by rw [← eM.symm_apply_apply φ]; congr 1; exact h.symm)
    simp [hne]

/-- Pushing `multinomialPMF K γ` along `marginalTails` equals `bivBinomialNatPMF K (γ.map
flipTwoCoin)`. -/
theorem map_marginalTails_multinomialPMF_eq_bivBinomialNatPMF (K : ℕ)
    (γ : PMF (Fin 2 × Fin 2)) :
    (multinomialPMF K γ).map marginalTails = bivBinomialNatPMF K (γ.map flipTwoCoin) := by
  have hcomp : (marginalTails : Multiset (Fin 2 × Fin 2) → ℕ × ℕ) =
      marginalHeads ∘ Multiset.map flipTwoCoin :=
    funext fun φ ↦ (marginalHeads_map_flipTwoCoin φ).symm
  rw [hcomp, ← PMF.map_comp, bivBinomialNatPMF_def]
  congr 1; exact multinomialPMF_map_equiv flipTwoCoinEquiv K γ

/-- Pushing `multinomialSubPMF K γ` along `marginalTailsFin K` equals
`bivBinomialPMF K (γ.map flipTwoCoin)`. -/
theorem map_marginalTailsFin_multinomialSubPMF_eq_bivBinomialPMF (K : ℕ)
    (γ : PMF (Fin 2 × Fin 2)) :
    (multinomialSubPMF K γ).map (marginalTailsFin K) = bivBinomialPMF K (γ.map flipTwoCoin) := by
  have hinj : Function.Injective
      (Prod.map (Fin.val : Fin (K + 1) → ℕ) (Fin.val : Fin (K + 1) → ℕ)) :=
    (Fin.val_injective (n := K + 1)).prodMap Fin.val_injective
  ext n
  have hmap : ((multinomialSubPMF K γ).map (marginalTailsFin K)).map (Prod.map Fin.val Fin.val) =
      (bivBinomialPMF K (γ.map flipTwoCoin)).map (Prod.map Fin.val Fin.val) := by
    rw [PMF.map_comp, map_val_bivBinomialPMF,
      ← map_marginalTails_multinomialPMF_eq_bivBinomialNatPMF, ← map_val_multinomialSubPMF K γ,
      PMF.map_comp]
    rfl
  have hpt := congrArg (fun p : PMF (ℕ × ℕ) ↦ p (Prod.map Fin.val Fin.val n)) hmap
  rw [PMF.map_apply, PMF.map_apply, tsum_eq_single n, tsum_eq_single n] at hpt
  · simpa using hpt
  · intro m hm; split_ifs with h <;> [exact absurd (hinj h).symm hm; rfl]
  · intro m hm; split_ifs with h <;> [exact absurd (hinj h).symm hm; rfl]

/-- Corrected Bayramoğlu–Elmastaş weight at `(k, l)` for `K` tosses of `γ`. -/
noncomputable def bayramogluElmastasWeight (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) (k l : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (k + l - K) (min k l),
    ((K.factorial : ℝ) /
      ((i.factorial : ℝ) * ((k - i).factorial : ℝ) *
        ((l - i).factorial : ℝ) * ((K + i - (k + l)).factorial : ℝ))) *
    (γ (0, 0)).toReal ^ i * (γ (0, 1)).toReal ^ (k - i) *
    (γ (1, 0)).toReal ^ (l - i) * (γ (1, 1)).toReal ^ (K + i - (k + l))

/-- Definitional equation for `bayramogluElmastasWeight`. -/
lemma bayramogluElmastasWeight_def (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) (k l : ℕ) :
    bayramogluElmastasWeight K γ k l =
      ∑ i ∈ Finset.Icc (k + l - K) (min k l),
        ((K.factorial : ℝ) /
          ((i.factorial : ℝ) * ((k - i).factorial : ℝ) *
            ((l - i).factorial : ℝ) * ((K + i - (k + l)).factorial : ℝ))) *
        (γ (0, 0)).toReal ^ i * (γ (0, 1)).toReal ^ (k - i) *
        (γ (1, 0)).toReal ^ (l - i) * (γ (1, 1)).toReal ^ (K + i - (k + l)) := by rfl

/-- Corrected Bayramoğlu–Elmastaş formula for the marginal-tails distribution: pushing
`multinomialSubPMF K γ` along `marginalTailsFin K` has real probabilities given by
`bayramogluElmastasWeight K γ k.1 l.1`. -/
theorem toReal_map_marginalTailsFin_multinomialSubPMF (K : ℕ) (γ : PMF (Fin 2 × Fin 2))
    (k l : Fin (K + 1)) :
    (((multinomialSubPMF K γ).map (marginalTailsFin K)) (k, l)).toReal =
      bayramogluElmastasWeight K γ k.1 l.1 := by
  rw [map_marginalTailsFin_multinomialSubPMF_eq_bivBinomialPMF, toReal_bivBinomialPMF_apply]
  let tailVec : ℕ → Multiset (Fin 2 × Fin 2) := fun i ↦
    i • ({(1, 1)} : Multiset (Fin 2 × Fin 2)) + (k.1 - i) • {(1, 0)} +
      (l.1 - i) • {(0, 1)} + (K + i - (k.1 + l.1)) • {(0, 0)}
  have hk_le : k.1 ≤ K := Nat.lt_succ_iff.mp k.2
  have hl_le : l.1 ≤ K := Nat.lt_succ_iff.mp l.2
  have hfilt : (multisetCardFinset (Fin 2 × Fin 2) K).filter
      (fun φ ↦ marginalHeads φ = (k.1, l.1)) =
      (Finset.Icc (k.1 + l.1 - K) (min k.1 l.1)).image tailVec := by
    ext φ; rw [mem_filter_marginalHeads_iff_counts]; simp_rw [Finset.mem_image, Finset.mem_Icc]
    refine ⟨fun ⟨hsum, h1, h2⟩ ↦ ⟨φ.count (1, 1), ⟨by omega, le_min (by omega) (by omega)⟩,
      by apply multiset_ext_two <;> simp [tailVec, Multiset.count_add, Multiset.count_nsmul] <;>
        omega⟩, fun ⟨i, ⟨hi1, hi2⟩, hfl⟩ ↦ ?_⟩
    subst hfl; have hik : i ≤ k.1 := le_trans hi2 (min_le_left _ _)
    have hil : i ≤ l.1 := le_trans hi2 (min_le_right _ _)
    refine ⟨?_, ?_, ?_⟩ <;> simp [tailVec, Multiset.count_add, Multiset.count_nsmul] <;> omega
  have hinj : Set.InjOn tailVec (Finset.Icc (k.1 + l.1 - K) (min k.1 l.1)) := fun i _ j _ hij ↦ by
    simpa [tailVec] using congrArg (fun φ : Multiset (Fin 2 × Fin 2) ↦ φ.count (1, 1)) hij
  rw [hfilt, Finset.sum_image (fun i hi j hj h ↦ hinj hi hj h), bayramogluElmastasWeight_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hik : i ≤ k.1 := le_trans hi.2 (min_le_left _ _)
  have hil : i ≤ l.1 := le_trans hi.2 (min_le_right _ _)
  have hcard : (tailVec i).card = K := by
    simp only [tailVec, Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton, mul_one]
    omega
  rw [toReal_multinomialPMF_apply, ite_eq_left hcard]
  have hcoeff : (multisetCoeff (tailVec i) : ℝ) = (K.factorial : ℝ) /
      ((i.factorial : ℝ) * ((k.1 - i).factorial : ℝ) *
        ((l.1 - i).factorial : ℝ) * ((K + i - (k.1 + l.1)).factorial : ℝ)) := by
    have hnat := prod_factorial_mul_multisetCoeff (tailVec i)
    rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, hcard]
      at hnat
    simp only [tailVec, Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton,
      Prod.mk.injEq, Fin.isValue, zero_ne_one, and_self, ↓reduceIte, mul_zero, zero_add,
      and_true, mul_one, add_zero, one_ne_zero, and_false] at hnat
    have hpos : (i.factorial : ℝ) * ((k.1 - i).factorial : ℝ) *
        ((l.1 - i).factorial : ℝ) * ((K + i - (k.1 + l.1)).factorial : ℝ) ≠ 0 := by positivity
    apply (eq_div_iff hpos).mpr
    have hreal : ((K + i - (k.1 + l.1)).factorial : ℝ) * ((l.1 - i).factorial : ℝ) *
        (((k.1 - i).factorial : ℝ) * (i.factorial : ℝ)) * (multisetCoeff (tailVec i) : ℝ) =
        (K.factorial : ℝ) := by exact_mod_cast hnat
    linarith
  have hprod : ∏ p : Fin 2 × Fin 2, ((γ.map flipTwoCoin) p).toReal ^ (tailVec i).count p =
      (γ (0, 0)).toReal ^ i * (γ (0, 1)).toReal ^ (k.1 - i) *
        (γ (1, 0)).toReal ^ (l.1 - i) * (γ (1, 1)).toReal ^ (K + i - (k.1 + l.1)) := by
    rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
      map_flipTwoCoin_apply, map_flipTwoCoin_apply, map_flipTwoCoin_apply, map_flipTwoCoin_apply]
    simp only [tailVec, Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton,
      Prod.mk.injEq, Fin.isValue, zero_ne_one, and_self, ↓reduceIte, mul_zero, zero_add,
      and_true, mul_one, add_zero, one_ne_zero, and_false]
    change (γ (1, 1)).toReal ^ (K + i - (k.1 + l.1)) * (γ (1, 0)).toReal ^ (l.1 - i) *
        ((γ (0, 1)).toReal ^ (k.1 - i) * (γ (0, 0)).toReal ^ i) = _
    ring
  rw [hcoeff, hprod]; ring

/-- Corrected Bayramoğlu–Elmastaş formula on `ℕ × ℕ` for `(multinomialPMF K γ).map marginalTails`
at `(k, l)` with `k ≤ K` and `l ≤ K`. -/
theorem toReal_map_marginalTails_multinomialPMF (K : ℕ) (γ : PMF (Fin 2 × Fin 2))
    {k l : ℕ} (hk : k ≤ K) (hl : l ≤ K) :
    (((multinomialPMF K γ).map marginalTails) (k, l)).toReal =
      bayramogluElmastasWeight K γ k l := by
  rw [map_marginalTails_multinomialPMF_eq_bivBinomialNatPMF,
    bivBinomialNatPMF_apply_of_le K _ hk hl,
    ← map_marginalTailsFin_multinomialSubPMF_eq_bivBinomialPMF]
  exact toReal_map_marginalTailsFin_multinomialSubPMF K γ ⟨k, Nat.lt_succ_of_le hk⟩
    ⟨l, Nat.lt_succ_of_le hl⟩

/-- Counterexample: the literal repeated-`γ(0,0)` formula differs from the true marginal-tails
probability at `K = 1, γ = exTwoCoin, (k, l) = (0, 1)` (`3/8 ≠ 1/12`). -/
theorem bivBinAltLiteralWeight_one_exTwoCoin_ne_marginalTails :
    bivBinAltLiteralWeight 1 exTwoCoin 0 1 ≠
      (((multinomialSubPMF 1 exTwoCoin).map (marginalTailsFin 1)) (0, 1)).toReal := by
  rw [toReal_map_marginalTailsFin_multinomialSubPMF]
  simp [bivBinAltLiteralWeight_def, bayramogluElmastasWeight_def]; norm_num

/-- Universal refutation: the literal repeated-`γ(0,0)` formula differs from the marginal-tails
distribution in general. -/
theorem not_forall_bivBinAltLiteralWeight_eq_marginalTails :
    ¬ (∀ (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) (k l : Fin (K + 1)),
      bivBinAltLiteralWeight K γ k.1 l.1 =
        (((multinomialSubPMF K γ).map (marginalTailsFin K)) (k, l)).toReal) :=
  fun h ↦ bivBinAltLiteralWeight_one_exTwoCoin_ne_marginalTails (h 1 exTwoCoin 0 1)

/-- Case `n₁ ≤ n₂ ≤ K` of the marginal-heads fiber characterization: exact `Finset.Icc`
parametrization of multisets of size `K` with marginal heads `(n₁, n₂)`. -/
theorem filter_marginalHeads_eq_image_of_le {K n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) (h2K : n₂ ≤ K) :
    (multisetCardFinset (Fin 2 × Fin 2) K).filter (fun φ ↦ marginalHeads φ = (n₁, n₂)) =
      (Finset.Icc 0 (min n₁ (K - n₂))).image fun i ↦
        (K - n₂ - i) • ({(0, 0)} : Multiset (Fin 2 × Fin 2)) +
          (n₂ - n₁ + i) • {(0, 1)} + i • {(1, 0)} + (n₁ - i) • {(1, 1)} := by
  ext φ; rw [mem_filter_marginalHeads_iff_counts]; simp_rw [Finset.mem_image, Finset.mem_Icc]
  refine ⟨fun ⟨hsum, h1, h2⟩ ↦ ⟨φ.count (1, 0), ⟨Nat.zero_le _, le_min (by omega) (by omega)⟩,
    by apply multiset_ext_two <;> simp [Multiset.count_add, Multiset.count_nsmul] <;> omega⟩,
    fun ⟨i, ⟨_, hi⟩, hfl⟩ ↦ ?_⟩
  subst hfl; have hin : i ≤ n₁ := le_trans hi (min_le_left _ _)
  have hiK : i ≤ K - n₂ := le_trans hi (min_le_right _ _)
  refine ⟨?_, ?_, ?_⟩ <;> simp [Multiset.count_add, Multiset.count_nsmul] <;> omega

/-- Case `n₂ < n₁ ≤ K` of the marginal-heads fiber characterization: exact `Finset.Icc`
parametrization of multisets of size `K` with marginal heads `(n₁, n₂)`. -/
theorem filter_marginalHeads_eq_image_of_lt {K n₁ n₂ : ℕ} (h21 : n₂ < n₁) (h1K : n₁ ≤ K) :
    (multisetCardFinset (Fin 2 × Fin 2) K).filter (fun φ ↦ marginalHeads φ = (n₁, n₂)) =
      (Finset.Icc 0 (min n₂ (K - n₁))).image fun i ↦
        (K - n₁ - i) • ({(0, 0)} : Multiset (Fin 2 × Fin 2)) +
          i • {(0, 1)} + (n₁ - n₂ + i) • {(1, 0)} + (n₂ - i) • {(1, 1)} := by
  ext φ; rw [mem_filter_marginalHeads_iff_counts]; simp_rw [Finset.mem_image, Finset.mem_Icc]
  refine ⟨fun ⟨hsum, h1, h2⟩ ↦ ⟨φ.count (0, 1), ⟨Nat.zero_le _, le_min (by omega) (by omega)⟩,
    by apply multiset_ext_two <;> simp [Multiset.count_add, Multiset.count_nsmul] <;> omega⟩,
    fun ⟨i, ⟨_, hi⟩, hfl⟩ ↦ ?_⟩
  subst hfl; have hin : i ≤ n₂ := le_trans hi (min_le_left _ _)
  have hiK : i ≤ K - n₁ := le_trans hi (min_le_right _ _)
  refine ⟨?_, ?_, ?_⟩ <;> simp [Multiset.count_add, Multiset.count_nsmul] <;> omega

/-- Explicit `i`-indexed sum formula for `bivBinomialPMF K γ n` when `n.1 ≤ n.2`. -/
theorem bivBinomialPMF_apply_of_le (K : ℕ) (γ : PMF (Fin 2 × Fin 2))
    {n : Fin (K + 1) × Fin (K + 1)} (h12 : n.1.1 ≤ n.2.1) :
    bivBinomialPMF K γ n =
      ∑ i ∈ Finset.Icc 0 (min n.1.1 (K - n.2.1)),
        multinomialPMF K γ
          ((K - n.2.1 - i) • ({(0, 0)} : Multiset (Fin 2 × Fin 2)) +
            (n.2.1 - n.1.1 + i) • {(0, 1)} + i • {(1, 0)} + (n.1.1 - i) • {(1, 1)}) := by
  rw [bivBinomialPMF_apply, filter_marginalHeads_eq_image_of_le h12 (Nat.lt_succ_iff.mp n.2.2),
    Finset.sum_image]
  intro i _ j _ hij
  simpa using congrArg (fun φ : Multiset (Fin 2 × Fin 2) ↦ φ.count (1, 0)) hij

/-- Explicit `i`-indexed sum formula for `bivBinomialPMF K γ n` when `n.2 < n.1`. -/
theorem bivBinomialPMF_apply_of_lt (K : ℕ) (γ : PMF (Fin 2 × Fin 2))
    {n : Fin (K + 1) × Fin (K + 1)} (h21 : n.2.1 < n.1.1) :
    bivBinomialPMF K γ n =
      ∑ i ∈ Finset.Icc 0 (min n.2.1 (K - n.1.1)),
        multinomialPMF K γ
          ((K - n.1.1 - i) • ({(0, 0)} : Multiset (Fin 2 × Fin 2)) +
            i • {(0, 1)} + (n.1.1 - n.2.1 + i) • {(1, 0)} + (n.2.1 - i) • {(1, 1)}) := by
  rw [bivBinomialPMF_apply, filter_marginalHeads_eq_image_of_lt h21 (Nat.lt_succ_iff.mp n.1.2),
    Finset.sum_image]
  intro i _ j _ hij
  simpa using congrArg (fun φ : Multiset (Fin 2 × Fin 2) ↦ φ.count (0, 1)) hij

/-! ### Lemma 3.6 (`BivBinMarginalLem`) -/

private lemma multinomialPMF_zero {X : Type*} [Fintype X] [DecidableEq X] (ω : PMF X) :
    multinomialPMF 0 ω = PMF.pure 0 := by
  ext φ; rw [multinomialPMF_apply, PMF.pure_apply]
  by_cases h : φ = 0
  · subst h; simp [multisetCoeff_def]
  · simp [h]

private lemma multinomialPMF_one {X : Type*} [Fintype X] [DecidableEq X] (ω : PMF X) :
    multinomialPMF 1 ω = ω.map (fun x ↦ ({x} : Multiset X)) := by
  ext φ; rw [multinomialPMF_apply, PMF.map_apply]
  by_cases hc : φ.card = 1
  · rcases Multiset.card_eq_one.mp hc with ⟨a, rfl⟩
    simp only [Multiset.card_singleton, ↓reduceIte]
    rw [tsum_eq_single a]
    · have hcoeff : multisetCoeff ({a} : Multiset X) = 1 := by
        have h := prod_factorial_mul_multisetCoeff ({a} : Multiset X)
        have hp : ∏ x : X, (({a} : Multiset X).count x).factorial = 1 :=
          Finset.prod_eq_one fun x _ ↦ by by_cases hxa : x = a <;> simp [hxa]
        simp only [Multiset.card_singleton, Nat.factorial_one] at h; rw [hp, one_mul] at h; exact h
      have hprod : ∏ x : X, ω x ^ ({a} : Multiset X).count x = ω a := by
        rw [Finset.prod_eq_single a]
        · simp
        · intro x _ hxa; simp [hxa]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp [hcoeff, hprod]
    · intro b hb; split_ifs with h <;> [exact absurd (by simpa [eq_comm] using h) hb; rfl]
  · rw [ite_eq_right hc]
    refine (tsum_eq_zero_iff.mpr fun a ↦ ?_).symm
    split_ifs with h <;> [exact absurd (by simp [h]) hc; rfl]

private lemma map_multisetMap_multinomialPMF {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (f : X → Y) (K : ℕ) (ω : PMF X) :
    (multinomialPMF K ω).map (Multiset.map f) = multinomialPMF K (ω.map f) := by
  induction K with
  | zero => rw [multinomialPMF_zero, multinomialPMF_zero, PMF.pure_map, Multiset.map_zero]
  | succ K _ =>
    have hadd : (multinomialPMF (K + 1) ω).map (Multiset.mapAddMonoidHom f) =
        (pmfConv (multinomialPMF K ω) (multinomialPMF 1 ω)).map (Multiset.mapAddMonoidHom f) := by
      rw [pmfConv_multinomialPMF]
    change (multinomialPMF (K + 1) ω).map (Multiset.mapAddMonoidHom f) = _
    rw [hadd, map_pmfConv, ← pmfConv_multinomialPMF K 1 (ω.map f)]
    congr 1
    change (multinomialPMF 1 ω).map (Multiset.map f) = multinomialPMF 1 (ω.map f)
    rw [multinomialPMF_one, multinomialPMF_one, PMF.map_comp, PMF.map_comp]; rfl

private lemma map_proj_bivBinomialNatPMF (K : ℕ) (γ : PMF (Fin 2 × Fin 2))
    (p : ℕ × ℕ → ℕ) (f : Fin 2 × Fin 2 → Fin 2)
    (hpf : p ∘ (marginalHeads : Multiset (Fin 2 × Fin 2) → ℕ × ℕ) =
      (fun ψ : Multiset (Fin 2) ↦ ψ.count 1) ∘ Multiset.map f) :
    (bivBinomialNatPMF K γ).map p = binomialNatPMF K (coinBias (γ.map f)) := by
  rw [bivBinomialNatPMF_def, PMF.map_comp, hpf, ← PMF.map_comp, map_multisetMap_multinomialPMF,
    ← map_val_multinomialSubPMF K (γ.map f), PMF.map_comp]
  have hcomp : ((fun ψ : Multiset (Fin 2) ↦ ψ.count 1) ∘ Subtype.val) =
      Fin.val ∘ (binCountEquiv K).symm := funext fun φ ↦ by simp [binCountEquiv_symm_apply]
  rw [hcomp, ← PMF.map_comp, map_binCountEquiv_symm_multinomialSubPMF, flipEquiv_symm_apply,
    binomialNatPMF_def]

/-- First marginal of `bivBinomialNatPMF K γ`: pushing along `Prod.fst` yields
`binomialNatPMF K (coinBias (γ.map Prod.fst))`. -/
theorem map_fst_bivBinomialNatPMF (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    (bivBinomialNatPMF K γ).map Prod.fst = binomialNatPMF K (coinBias (γ.map Prod.fst)) :=
  map_proj_bivBinomialNatPMF K γ Prod.fst Prod.fst (funext fun φ ↦ by simp [marginalHeads_def])

/-- Second marginal of `bivBinomialNatPMF K γ`: pushing along `Prod.snd` yields
`binomialNatPMF K (coinBias (γ.map Prod.snd))`. -/
theorem map_snd_bivBinomialNatPMF (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    (bivBinomialNatPMF K γ).map Prod.snd = binomialNatPMF K (coinBias (γ.map Prod.snd)) :=
  map_proj_bivBinomialNatPMF K γ Prod.snd Prod.snd (funext fun φ ↦ by simp [marginalHeads_def])

private lemma pmf_map_injective {X Y : Type*} {f : X → Y} (hf : Function.Injective f)
    {μ ν : PMF X} (h : μ.map f = ν.map f) : μ = ν := by
  ext x; have hx := congrArg (fun p : PMF Y ↦ p (f x)) h
  rw [PMF.map_apply, PMF.map_apply, tsum_eq_single x, tsum_eq_single x] at hx
  · simpa using hx
  · intro x' hx'; simp [hf.ne hx'.symm]
  · intro x' hx'; simp [hf.ne hx'.symm]

/-- First marginal of `bivBinomialPMF K γ`: pushing along `Prod.fst` yields
`binomialPMF K (coinBias (γ.map Prod.fst))`. -/
theorem map_fst_bivBinomialPMF (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    (bivBinomialPMF K γ).map Prod.fst = binomialPMF K (coinBias (γ.map Prod.fst)) := by
  apply pmf_map_injective Fin.val_injective
  rw [PMF.map_comp, ← binomialNatPMF_def, ← map_fst_bivBinomialNatPMF, ← map_val_bivBinomialPMF,
    PMF.map_comp]; rfl

/-- Second marginal of `bivBinomialPMF K γ`: pushing along `Prod.snd` yields
`binomialPMF K (coinBias (γ.map Prod.snd))`. -/
theorem map_snd_bivBinomialPMF (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    (bivBinomialPMF K γ).map Prod.snd = binomialPMF K (coinBias (γ.map Prod.snd)) := by
  apply pmf_map_injective Fin.val_injective
  rw [PMF.map_comp, ← binomialNatPMF_def, ← map_snd_bivBinomialNatPMF, ← map_val_bivBinomialPMF,
    PMF.map_comp]; rfl

/-- Bivariate binomial of a product of two coins equals the product of their marginal
binomials. -/
theorem bivBinomialPMF_pmfProd (K : ℕ) (γ₁ γ₂ : PMF (Fin 2)) :
    bivBinomialPMF K (pmfProd γ₁ γ₂) =
      pmfProd (binomialPMF K (coinBias γ₁)) (binomialPMF K (coinBias γ₂)) := by
  ext ⟨n₁, n₂⟩; rw [bivBinomialPMF_apply]
  have hterm : ∀ φ ∈ (multisetCardFinset (Fin 2 × Fin 2) K).filter
      (fun φ ↦ marginalHeads φ = (n₁.1, n₂.1)),
      multinomialPMF K (pmfProd γ₁ γ₂) φ = (multisetCoeff φ : ℝ≥0∞) *
        ((γ₁ 1 ^ n₁.1 * γ₁ 0 ^ (K - n₁.1)) * (γ₂ 1 ^ n₂.1 * γ₂ 0 ^ (K - n₂.1))) := by
    intro φ hφ
    rcases Finset.mem_filter.mp hφ with ⟨hmem, hm⟩
    have hc : φ.card = K := mem_multisetCardFinset.mp hmem
    have hsum := counts4_two_coin φ; rw [hc] at hsum; rw [marginalHeads_eq_counts] at hm
    have h1 : φ.count (1, 0) + φ.count (1, 1) = n₁.1 := congrArg Prod.fst hm
    have h2 : φ.count (0, 1) + φ.count (1, 1) = n₂.1 := congrArg Prod.snd hm
    have h1' : φ.count (0, 0) + φ.count (0, 1) = K - n₁.1 := by omega
    have h2' : φ.count (0, 0) + φ.count (1, 0) = K - n₂.1 := by omega
    rw [multinomialPMF_apply, ite_eq_left hc]; congr 1
    rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [pmfProd_apply, mul_pow]
    calc (γ₁ 0 ^ φ.count (0, 0) * γ₂ 0 ^ φ.count (0, 0)) *
          (γ₁ 0 ^ φ.count (0, 1) * γ₂ 1 ^ φ.count (0, 1)) *
          ((γ₁ 1 ^ φ.count (1, 0) * γ₂ 0 ^ φ.count (1, 0)) *
            (γ₁ 1 ^ φ.count (1, 1) * γ₂ 1 ^ φ.count (1, 1)))
        = (γ₁ 1 ^ (φ.count (1, 0) + φ.count (1, 1)) * γ₁ 0 ^ (φ.count (0, 0) + φ.count (0, 1))) *
            (γ₂ 1 ^ (φ.count (0, 1) + φ.count (1, 1)) *
              γ₂ 0 ^ (φ.count (0, 0) + φ.count (1, 0))) := by simp only [pow_add]; ring
      _ = _ := by rw [h1, h1', h2, h2']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_multisetCoeff_marginalHeads_eq_choose_mul_choose K n₁ n₂, Nat.cast_mul]
  have hg : ∀ γ : PMF (Fin 2), γ = flipPMF (coinBias γ) := fun γ ↦ by
    simpa [flipEquiv_apply, flipEquiv_symm_apply] using (flipEquiv.apply_symm_apply γ).symm
  have hbin : ∀ (r : unitInterval) (m : Fin (K + 1)), binomialPMF K r m =
      (K.choose m.1 : ℝ≥0∞) * (flipPMF r 1 ^ m.1 * flipPMF r 0 ^ (K - m.1)) := fun r m ↦ by
    rw [binomialPMF_apply, flipPMF_one, flipPMF_zero, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_pow r.2.1, ← ENNReal.ofReal_pow (sub_nonneg.mpr r.2.2),
      ← ENNReal.ofReal_mul (pow_nonneg r.2.1 _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_assoc]
  rw [pmfProd_apply, hbin (coinBias γ₁) n₁, hbin (coinBias γ₂) n₂, ← hg γ₁, ← hg γ₂]; ring

/-- If a two-coin distribution `γ` is non-entwined, then `bivBinomialPMF K γ` is also
non-entwined. -/
theorem IsNonEntwined.bivBinomialPMF {K : ℕ} {γ : PMF (Fin 2 × Fin 2)}
    (hγ : IsNonEntwined γ) : IsNonEntwined (bivBinomialPMF K γ) := by
  rw [isNonEntwined_iff, map_fst_bivBinomialPMF, map_snd_bivBinomialPMF,
    ← bivBinomialPMF_pmfProd]
  congr 1; exact (isNonEntwined_iff γ).mp hγ

/-! ### Proposition 3.7 (`BivBinConvolutionProp`) -/

/-- Bivariate binomial distributions on `ℕ × ℕ` with the same underlying two-coin distribution
are closed under convolution. -/
theorem pmfConv_bivBinomialNatPMF (K L : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    pmfConv (bivBinomialNatPMF K γ) (bivBinomialNatPMF L γ) = bivBinomialNatPMF (K + L) γ := by
  rw [bivBinomialNatPMF_def, bivBinomialNatPMF_def, bivBinomialNatPMF_def,
    ← map_pmfConv marginalHeads, pmfConv_multinomialPMF]

/-- Zero-toss bivariate binomial on `ℕ × ℕ` is the point mass at `(0, 0)`. -/
@[simp] theorem bivBinomialNatPMF_zero (γ : PMF (Fin 2 × Fin 2)) :
    bivBinomialNatPMF 0 γ = PMF.pure (0, 0) := by
  rw [bivBinomialNatPMF_def, multinomialPMF_zero, PMF.pure_map, map_zero]; rfl

/-- Single-toss bivariate binomial on `ℕ × ℕ` recovers `γ` embedded into `ℕ × ℕ`. -/
@[simp] theorem bivBinomialNatPMF_one (γ : PMF (Fin 2 × Fin 2)) :
    bivBinomialNatPMF 1 γ = γ.map (Prod.map Fin.val Fin.val) := by
  rw [bivBinomialNatPMF_def, multinomialPMF_one, PMF.map_comp]
  congr 1; funext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [marginalHeads_eq_counts]

/-- `bivBinomialNatPMF K γ` equals the `K`-fold iterated convolution of `γ` pushed into
`ℕ × ℕ`. -/
theorem bivBinomialNatPMF_eq_pmfConvPow (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    bivBinomialNatPMF K γ = pmfConvPow K (γ.map (Prod.map Fin.val Fin.val)) := by
  induction K with
  | zero => rw [bivBinomialNatPMF_zero, pmfConvPow_zero]; rfl
  | succ K ih => rw [← pmfConv_bivBinomialNatPMF K 1 γ, ih, bivBinomialNatPMF_one, pmfConvPow_succ]

end Papers.arxiv_2512_04132
