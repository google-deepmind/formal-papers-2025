module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "A Fresh Look at Bivariate
   Binomial Distributions", arXiv:2512.04132v4, https://arxiv.org/abs/2512.04132, DOI:
   https://doi.org/10.46298/entics.17042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2512_04132.Defs
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Data.Fintype.BigOperators
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multinomial, Marginal Heads, and Bivariate Binomial Definitions

Definitions and evaluation APIs for multinomial distributions on multisets, marginal heads maps,
bivariate/multivariate binomial distributions, and coordinate mean observables from Sections 2.4,
3, and 4 of Bart Jacobs, *A Fresh Look at Bivariate Binomial Distributions* (`arXiv:2512.04132v4`),
built directly on `TauCeti.Probability.multinomialMeasure` and `Multiset.countPerms`.

## Main declarations

- `multisetCoeff`, `multisetEquivFun`, `multisetCardFinset`, `pmfToStdSimplex`,
  `restrictSupportPMF`, `multinomialFinSuppPMF`, `multinomialPMF`, `multinomialSubPMF`:
  multinomial coefficients and distributions for finite-support distributions on arbitrary
  carriers and on finite carriers, bridged directly to `TauCeti.Probability.multinomialMeasure`.
- `marginalHeads`, `marginalHeadsFin`, `marginalHeadsN`, `marginalHeadsNFin`: two-dimensional and
  `N`-dimensional marginal heads homomorphisms.
- `bivBinomialPMF`, `bivBinomialNatPMF`, `multivarBinomialPMF`: bivariate and multivariate binomial
  distributions as pushforwards of multinomial distributions along marginal heads.
- `projTwoCoin`, `projFin`, `meanPairTwoCoin`, `meanPairBivBin`: coordinate projection observables
  and mean pairs.

## Source correspondence

- `bivariate-binomial.tex` (`arXiv:2512.04132v4`):
  - Equation (9): `multisetCoeff`, `multinomialFinSuppPMF`, `multinomialPMF`, `multinomialSubPMF`.
  - Definition 3.1 and Equation (10): `marginalHeads`, `marginalHeads_eq_counts`,
    `marginalHeadsFin`, `marginalHeadsN`, `marginalHeadsNFin`.
  - Definition 3.3 and Equation (12): `bivBinomialPMF`, `bivBinomialNatPMF`,
    `bivBinomialPMF_apply`, `multivarBinomialPMF`.
  - Equations (15)–(16): `projTwoCoin`, `projFin`, `meanPairTwoCoin`, `meanPairBivBin`.

## Formalization Notes

None in the definitions formalized in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_04132

open MeasureTheory ProbabilityTheory Convexity
open scoped ENNReal NNReal

/-! ### Multisets of fixed size and multinomial distributions -/

/-- Multinomial coefficient `(φ)` of a multiset `φ`, equal to `φ.card! / ∏ x, (φ.count x)!`. -/
noncomputable def multisetCoeff {X : Type*} [DecidableEq X] (φ : Multiset X) : ℕ :=
  φ.countPerms

/-- Definitional equation for `multisetCoeff`. -/
lemma multisetCoeff_def {X : Type*} [DecidableEq X] (φ : Multiset X) :
    multisetCoeff φ = φ.countPerms := by rfl

/-- `multisetCoeff` equals `Nat.multinomial Finset.univ (fun x ↦ φ.count x)` on a `Fintype`. -/
theorem multisetCoeff_eq_natMultinomial {X : Type*} [Fintype X] [DecidableEq X]
    (φ : Multiset X) :
    multisetCoeff φ = Nat.multinomial Finset.univ (fun x ↦ φ.count x) := by
  have h1 : φ.countPerms = φ.toFinsupp.multinomial := rfl
  rw [multisetCoeff, h1, ← Finsupp.multinomial_of_support_subset (Finset.subset_univ _)]
  exact Nat.multinomial_congr fun _ _ ↦ rfl

/-- Factorial identity `(∏ x, (φ.count x)!) * multisetCoeff φ = φ.card!` on a `Fintype`. -/
theorem prod_factorial_mul_multisetCoeff {X : Type*} [Fintype X] [DecidableEq X]
    (φ : Multiset X) :
    (∏ x : X, (φ.count x).factorial) * multisetCoeff φ = φ.card.factorial := by
  rw [multisetCoeff_eq_natMultinomial, Nat.multinomial_spec]
  have hsum : ∑ x : X, φ.count x = φ.card := by
    rw [← Finset.sum_subset (Finset.subset_univ φ.toFinset)]
    · exact Multiset.toFinset_sum_count_eq φ
    · intro x _ hx
      exact Multiset.count_eq_zero_of_notMem (fun h ↦ hx (Multiset.mem_toFinset.mpr h))
  rw [hsum]

/-- Additive equivalence `Multiset X ≃+ (X → ℕ)` for a finite type `X`. -/
noncomputable def multisetEquivFun (X : Type*) [Fintype X] [DecidableEq X] :
    Multiset X ≃+ (X → ℕ) where
  toFun φ x := φ.count x
  invFun k := Multiset.toFinsupp.symm (Finsupp.equivFunOnFinite.symm k)
  left_inv φ := by
    apply Multiset.toFinsupp.injective
    ext x
    simp
  right_inv k := by
    funext x
    simp
  map_add' φ ψ := by
    funext x
    simp

/-- Definitional equation for `multisetEquivFun`. -/
lemma multisetEquivFun_def (X : Type*) [Fintype X] [DecidableEq X] (φ : Multiset X) (x : X) :
    multisetEquivFun X φ x = φ.count x := by rfl

/-- Forward application of `multisetEquivFun`: multiplicity function `x ↦ φ.count x`. -/
@[simp]
lemma multisetEquivFun_apply {X : Type*} [Fintype X] [DecidableEq X]
    (φ : Multiset X) (x : X) :
    multisetEquivFun X φ x = φ.count x := by rfl

/-- Inverse application of `multisetEquivFun`: count of `x` recovers `k x`. -/
@[simp]
lemma count_multisetEquivFun_symm {X : Type*} [Fintype X] [DecidableEq X]
    (k : X → ℕ) (x : X) :
    ((multisetEquivFun X).symm k).count x = k x := by
  rw [← multisetEquivFun_apply, AddEquiv.apply_symm_apply]

/-- Cardinality of `(multisetEquivFun X).symm k` equals `∑ x, k x`. -/
@[simp]
lemma card_multisetEquivFun_symm {X : Type*} [Fintype X] [DecidableEq X] (k : X → ℕ) :
    ((multisetEquivFun X).symm k).card = ∑ x, k x := by
  have h := Multiset.toFinset_sum_count_eq ((multisetEquivFun X).symm k)
  rw [← h, Finset.sum_subset (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun x _ ↦ count_multisetEquivFun_symm k x
  · intro x _ hx
    exact Multiset.count_eq_zero_of_notMem (fun h' ↦ hx (Multiset.mem_toFinset.mpr h'))

/-- Cardinality of a multiset equals the sum of its counts on a `Fintype`. -/
lemma card_eq_sum_count {X : Type*} [Fintype X] [DecidableEq X] (φ : Multiset X) :
    φ.card = ∑ x : X, φ.count x := by
  have h := card_multisetEquivFun_symm (multisetEquivFun X φ)
  simpa only [AddEquiv.symm_apply_apply, multisetEquivFun_apply] using h

/-- Finite set of all multisets on `X` of cardinality `K`. -/
noncomputable def multisetCardFinset (X : Type*) [Fintype X] [DecidableEq X] (K : ℕ) :
    Finset (Multiset X) :=
  (Finset.piAntidiag (Finset.univ : Finset X) K).map
    (multisetEquivFun X).symm.toEquiv.toEmbedding

/-- Definitional equation for `multisetCardFinset`. -/
lemma multisetCardFinset_def (X : Type*) [Fintype X] [DecidableEq X] (K : ℕ) :
    multisetCardFinset X K =
      (Finset.piAntidiag (Finset.univ : Finset X) K).map
        (multisetEquivFun X).symm.toEquiv.toEmbedding := by rfl

/-- Membership characterization for `multisetCardFinset`. -/
@[simp]
lemma mem_multisetCardFinset {X : Type*} [Fintype X] [DecidableEq X] {K : ℕ}
    {φ : Multiset X} :
    φ ∈ multisetCardFinset X K ↔ φ.card = K := by
  rw [multisetCardFinset, Finset.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact (card_multisetEquivFun_symm k).trans (Finset.mem_piAntidiag.mp hk).1
  · intro hcard
    refine ⟨multisetEquivFun X φ, ?_, AddEquiv.symm_apply_apply _ _⟩
    rw [Finset.mem_piAntidiag]
    exact ⟨(card_eq_sum_count φ).symm.trans hcard, fun x _ ↦ Finset.mem_univ x⟩

/-- Convert a discrete probability distribution `ω : PMF X` on a finite type to a point of the
canonical nonnegative standard simplex `Convexity.StdSimplex ℝ≥0 X`. -/
noncomputable def pmfToStdSimplex {X : Type*} [Fintype X] (ω : PMF X) :
    Convexity.StdSimplex ℝ≥0 X where
  weights := Finsupp.equivFunOnFinite.symm fun x ↦ (ω x).toNNReal
  nonneg := zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ x : X, (ω x).toNNReal = 1
    apply NNReal.eq
    push_cast
    exact ω.sum_toReal_eq_one

/-- Definitional weight equation for `pmfToStdSimplex`. -/
lemma pmfToStdSimplex_def {X : Type*} [Fintype X] (ω : PMF X) (x : X) :
    (pmfToStdSimplex ω).weights x = (ω x).toNNReal := by rfl

/-- Real value of the weights of `pmfToStdSimplex`. -/
@[simp]
lemma coe_pmfToStdSimplex_weights {X : Type*} [Fintype X] (ω : PMF X) (x : X) :
    ((pmfToStdSimplex ω).weights x : ℝ) = (ω x).toReal := by rfl

/-- `ℝ≥0∞` value of the weights of `pmfToStdSimplex`. -/
@[simp]
lemma coe_ennreal_pmfToStdSimplex_weights {X : Type*} [Fintype X] (ω : PMF X) (x : X) :
    ((pmfToStdSimplex ω).weights x : ℝ≥0∞) = ω x := by
  change ((ω x).toNNReal : ℝ≥0∞) = ω x
  exact ENNReal.coe_toNNReal (ω.apply_ne_top x)

/-- Restrict a finitely supported probability mass function `ω : PMF X` to `hω.toFinset`. -/
noncomputable def restrictSupportPMF {X : Type*} (ω : PMF X)
    (hω : ω.support.Finite) : PMF hω.toFinset :=
  PMF.ofFintype (fun x : hω.toFinset ↦ ω x.1) (by
    have hsum : ∑ x ∈ hω.toFinset, ω x = ∑' x : X, ω x :=
      (tsum_eq_sum (s := hω.toFinset) fun x hx ↦ by
        by_contra hne
        exact hx (hω.mem_toFinset.mpr hne)).symm
    rw [Finset.sum_coe_sort hω.toFinset (fun x ↦ ω x), hsum, ω.tsum_coe])

/-- Definitional equation for `restrictSupportPMF`. -/
lemma restrictSupportPMF_def {X : Type*} (ω : PMF X) (hω : ω.support.Finite) (x : hω.toFinset) :
    restrictSupportPMF ω hω x = ω x.1 := by rfl

/-- Pointwise evaluation of `restrictSupportPMF`. -/
@[simp]
lemma restrictSupportPMF_apply {X : Type*} (ω : PMF X) (hω : ω.support.Finite)
    (x : hω.toFinset) :
    restrictSupportPMF ω hω x = ω x.1 := by rfl

private lemma multisetCoeff_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (ψ : Multiset α) :
    multisetCoeff (ψ.map f) = multisetCoeff ψ := by
  have hl : (∏ b ∈ (ψ.map f).toFinsupp.support, ((ψ.map f).toFinsupp b).factorial) *
      multisetCoeff (ψ.map f) =
      (∑ b ∈ (ψ.map f).toFinsupp.support, (ψ.map f).toFinsupp b).factorial := by
    change (∏ b ∈ (ψ.map f).toFinsupp.support, ((ψ.map f).toFinsupp b).factorial) *
        Nat.multinomial (ψ.map f).toFinsupp.support (ψ.map f).toFinsupp =
      (∑ b ∈ (ψ.map f).toFinsupp.support, (ψ.map f).toFinsupp b).factorial
    exact Nat.multinomial_spec (ψ.map f).toFinsupp.support (ψ.map f).toFinsupp
  have hr : (∏ a ∈ ψ.toFinsupp.support, (ψ.toFinsupp a).factorial) * multisetCoeff ψ =
      (∑ a ∈ ψ.toFinsupp.support, ψ.toFinsupp a).factorial := by
    change (∏ a ∈ ψ.toFinsupp.support, (ψ.toFinsupp a).factorial) *
        Nat.multinomial ψ.toFinsupp.support ψ.toFinsupp =
      (∑ a ∈ ψ.toFinsupp.support, ψ.toFinsupp a).factorial
    exact Nat.multinomial_spec ψ.toFinsupp.support ψ.toFinsupp
  have hsupp_map : (ψ.map f).toFinsupp.support = (ψ.map f).toFinset := by
    ext b
    simp
  have hsupp_psi : ψ.toFinsupp.support = ψ.toFinset := by
    ext a
    simp
  have hprod : (∏ b ∈ (ψ.map f).toFinsupp.support, ((ψ.map f).toFinsupp b).factorial) =
      ∏ a ∈ ψ.toFinsupp.support, (ψ.toFinsupp a).factorial := by
    have hsupp : (ψ.map f).toFinsupp.support = ψ.toFinsupp.support.image f := by
      rw [hsupp_map, hsupp_psi, Multiset.toFinset_map]
    rw [hsupp, Finset.prod_image (fun a _ a' _ haa' ↦ hf haa')]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [Multiset.count_map_eq_count' f ψ hf a]
  have hsum : (∑ b ∈ (ψ.map f).toFinsupp.support, (ψ.map f).toFinsupp b) =
      ∑ a ∈ ψ.toFinsupp.support, ψ.toFinsupp a := by
    have hsum1 : (∑ b ∈ (ψ.map f).toFinsupp.support, (ψ.map f).toFinsupp b) = (ψ.map f).card := by
      rw [hsupp_map]
      exact Multiset.toFinset_sum_count_eq (ψ.map f)
    have hsum2 : (∑ a ∈ ψ.toFinsupp.support, ψ.toFinsupp a) = ψ.card := by
      rw [hsupp_psi]
      exact Multiset.toFinset_sum_count_eq ψ
    rw [hsum1, hsum2, Multiset.card_map]
  have hmul : (∏ a ∈ ψ.toFinsupp.support, (ψ.toFinsupp a).factorial) * multisetCoeff (ψ.map f) =
      (∏ a ∈ ψ.toFinsupp.support, (ψ.toFinsupp a).factorial) * multisetCoeff ψ := by
    calc (∏ a ∈ ψ.toFinsupp.support, (ψ.toFinsupp a).factorial) * multisetCoeff (ψ.map f)
        = (∏ b ∈ (ψ.map f).toFinsupp.support, ((ψ.map f).toFinsupp b).factorial) *
            multisetCoeff (ψ.map f) := by rw [hprod]
      _ = (∑ b ∈ (ψ.map f).toFinsupp.support, (ψ.map f).toFinsupp b).factorial := hl
      _ = (∑ a ∈ ψ.toFinsupp.support, ψ.toFinsupp a).factorial := by rw [hsum]
      _ = (∏ a ∈ ψ.toFinsupp.support, (ψ.toFinsupp a).factorial) * multisetCoeff ψ := hr.symm
  have hpos : 0 < ∏ a ∈ ψ.toFinsupp.support, (ψ.toFinsupp a).factorial :=
    Finset.prod_pos fun a _ ↦ Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

/-- Multinomial distribution `mn[K](ω) ∈ PMF (Multiset X)` for any carrier `X` and
finite-support distribution `ω : PMF X`, defined by pushing forward
`TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex (restrictSupportPMF ω hω))` along
`Multiset.map Subtype.val`. -/
noncomputable def multinomialFinSuppPMF {X : Type*} [DecidableEq X]
    (K : ℕ) (ω : PMF X) (hω : ω.support.Finite) : PMF (Multiset X) :=
  let ωS := restrictSupportPMF ω hω
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ωS)) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure K (pmfToStdSimplex ωS)
  ((TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ωS)).toPMF.map
    (multisetEquivFun hω.toFinset).symm).map (Multiset.map Subtype.val)

/-- Definitional equation for `multinomialFinSuppPMF`. -/
lemma multinomialFinSuppPMF_def {X : Type*} [DecidableEq X]
    (K : ℕ) (ω : PMF X) (hω : ω.support.Finite) :
    let ωS := restrictSupportPMF ω hω
    let _ : IsProbabilityMeasure
        (TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ωS)) :=
      TauCeti.Probability.isProbabilityMeasure_multinomialMeasure K (pmfToStdSimplex ωS)
    multinomialFinSuppPMF K ω hω =
      ((TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ωS)).toPMF.map
        (multisetEquivFun hω.toFinset).symm).map (Multiset.map Subtype.val) := by rfl

/-- Explicit `ℝ≥0∞` probability mass of `multinomialFinSuppPMF` for a finite-support distribution
on an arbitrary carrier `X`. -/
lemma multinomialFinSuppPMF_apply {X : Type*} [DecidableEq X]
    (K : ℕ) (ω : PMF X) (hω : ω.support.Finite) (φ : Multiset X) :
    multinomialFinSuppPMF K ω hω φ =
      if φ.card = K ∧ ∀ x ∈ φ, x ∈ hω.toFinset then
        (multisetCoeff φ : ℝ≥0∞) * ∏ x ∈ hω.toFinset, ω x ^ φ.count x
      else 0 := by
  let ωS := restrictSupportPMF ω hω
  have : IsProbabilityMeasure
      (TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ωS)) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure K (pmfToStdSimplex ωS)
  rw [multinomialFinSuppPMF_def, PMF.map_apply]
  by_cases hsupp : ∀ x ∈ φ, x ∈ hω.toFinset
  · let φS : Multiset hω.toFinset :=
      φ.pmap (fun x hx ↦ ⟨x, hx⟩) hsupp
    have hmap : φS.map Subtype.val = φ := by
      rw [Multiset.map_pmap]
      exact (Multiset.pmap_eq_map (p := fun x ↦ x ∈ hω.toFinset) (fun x ↦ x) φ hsupp).trans
        (Multiset.map_id' φ)
    have hinj : Function.Injective (Multiset.map (Subtype.val : hω.toFinset → X)) :=
      Multiset.map_injective Subtype.val_injective
    rw [tsum_eq_single φS]
    · simp only [hmap, ite_true, PMF.map_apply]
      rw [tsum_eq_single (multisetEquivFun hω.toFinset φS)]
      · rw [ite_eq_left (AddEquiv.symm_apply_apply _ _).symm, Measure.toPMF_apply,
          TauCeti.Probability.multinomialMeasure_singleton]
        have hsum : ∑ x : hω.toFinset, multisetEquivFun hω.toFinset φS x = φS.card := by
          simp only [multisetEquivFun_apply]
          exact (card_eq_sum_count φS).symm
        have hcardS : φS.card = φ.card := by rw [← hmap, Multiset.card_map]
        rw [hsum, hcardS]
        by_cases hc : φ.card = K
        · rw [ite_eq_left hc, ite_eq_left ⟨hc, hsupp⟩,
            TauCeti.Probability.multinomialWeight_def]
          have hfun : (multisetEquivFun hω.toFinset φS : hω.toFinset → ℕ) =
              fun x ↦ φS.count x := funext fun x ↦ multisetEquivFun_apply φS x
          rw [hfun]
          have hcoeff : Nat.multinomial Finset.univ (fun x : hω.toFinset ↦ φS.count x) =
              multisetCoeff φ := by
            rw [← multisetCoeff_eq_natMultinomial, ← hmap,
              multisetCoeff_map_injective Subtype.val_injective]
          rw [hcoeff]
          congr 1
          rw [← Finset.prod_coe_sort hω.toFinset (fun x ↦ ω x ^ φ.count x)]
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          rw [coe_ennreal_pmfToStdSimplex_weights, restrictSupportPMF_apply, ← hmap,
            Multiset.count_map_eq_count' Subtype.val φS Subtype.val_injective x]
        · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc h.1)]
      · intro k hk
        have hne : φS ≠ (multisetEquivFun hω.toFinset).symm k := fun h ↦ hk (by simp [h])
        rw [ite_eq_right hne]
    · intro ψ hψ
      have hne : φ ≠ ψ.map Subtype.val := fun h ↦ hψ (hinj (hmap.trans h).symm)
      rw [ite_eq_right hne]
  · rw [ite_eq_right (fun h ↦ hsupp h.2)]
    refine tsum_eq_zero_iff.mpr fun ψ ↦ ?_
    have hne : φ ≠ ψ.map Subtype.val := by
      intro h
      apply hsupp
      intro x hx
      rw [h, Multiset.mem_map] at hx
      rcases hx with ⟨y, _, rfl⟩
      exact y.2
    rw [ite_eq_right hne]

/-- Explicit real probability mass of `multinomialFinSuppPMF` for a finite-support distribution
on an arbitrary carrier `X`. -/
lemma toReal_multinomialFinSuppPMF_apply {X : Type*} [DecidableEq X]
    (K : ℕ) (ω : PMF X) (hω : ω.support.Finite) (φ : Multiset X) :
    (multinomialFinSuppPMF K ω hω φ).toReal =
      if φ.card = K ∧ ∀ x ∈ φ, x ∈ hω.toFinset then
        (multisetCoeff φ : ℝ) * ∏ x ∈ hω.toFinset, (ω x).toReal ^ φ.count x
      else 0 := by
  rw [multinomialFinSuppPMF_apply]
  by_cases h : φ.card = K ∧ ∀ x ∈ φ, x ∈ hω.toFinset
  · rw [ite_eq_left h, ite_eq_left h, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [ENNReal.toReal_pow]
  · rw [ite_eq_right h, ite_eq_right h, ENNReal.toReal_zero]

/-- Support of `multinomialFinSuppPMF K ω hω` lies in multisets of cardinality `K`. -/
lemma card_eq_of_mem_support_multinomialFinSuppPMF {X : Type*} [DecidableEq X]
    {K : ℕ} {ω : PMF X} {hω : ω.support.Finite} {φ : Multiset X}
    (hφ : φ ∈ (multinomialFinSuppPMF K ω hω).support) :
    φ.card = K := by
  by_contra hc
  have h0 : multinomialFinSuppPMF K ω hω φ = 0 := by
    rw [multinomialFinSuppPMF_apply, ite_eq_right (fun h ↦ hc h.1)]
  exact ((multinomialFinSuppPMF K ω hω).mem_support_iff φ).mp hφ h0

/-- Support of `multinomialFinSuppPMF K ω hω` consists of multisets whose elements lie in
`ω.support`. -/
lemma mem_support_of_mem_support_multinomialFinSuppPMF {X : Type*} [DecidableEq X]
    {K : ℕ} {ω : PMF X} {hω : ω.support.Finite} {φ : Multiset X}
    (hφ : φ ∈ (multinomialFinSuppPMF K ω hω).support) {x : X} (hx : x ∈ φ) :
    x ∈ ω.support := by
  by_contra hnx
  have h0 : multinomialFinSuppPMF K ω hω φ = 0 := by
    rw [multinomialFinSuppPMF_apply, ite_eq_right (fun h ↦ hnx (hω.mem_toFinset.mp (h.2 x hx)))]
  exact ((multinomialFinSuppPMF K ω hω).mem_support_iff φ).mp hφ h0

/-- Multinomial distribution `mn[K](ω) ∈ PMF (Multiset X)` on a finite carrier `X`, defined as
the pushforward of `TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω)`. -/
noncomputable def multinomialPMF {X : Type*} [Fintype X] [DecidableEq X]
    (K : ℕ) (ω : PMF X) : PMF (Multiset X) :=
  let _ : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω)) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure K (pmfToStdSimplex ω)
  (TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω)).toPMF.map
    (multisetEquivFun X).symm

/-- Definitional equation for `multinomialPMF`. -/
lemma multinomialPMF_def {X : Type*} [Fintype X] [DecidableEq X] (K : ℕ) (ω : PMF X) :
    let _ : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω)) :=
      TauCeti.Probability.isProbabilityMeasure_multinomialMeasure K (pmfToStdSimplex ω)
    multinomialPMF K ω =
      (TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω)).toPMF.map
        (multisetEquivFun X).symm := by rfl

/-- Explicit `ℝ≥0∞` probability mass of `multinomialPMF`. -/
@[simp]
lemma multinomialPMF_apply {X : Type*} [Fintype X] [DecidableEq X]
    (K : ℕ) (ω : PMF X) (φ : Multiset X) :
    multinomialPMF K ω φ =
      if φ.card = K then (multisetCoeff φ : ℝ≥0∞) * ∏ x : X, ω x ^ φ.count x else 0 := by
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω)) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure K (pmfToStdSimplex ω)
  rw [multinomialPMF_def, PMF.map_apply, tsum_eq_single (multisetEquivFun X φ)]
  · rw [ite_eq_left (AddEquiv.symm_apply_apply _ _).symm, Measure.toPMF_apply,
      TauCeti.Probability.multinomialMeasure_singleton]
    have hsum : ∑ x : X, multisetEquivFun X φ x = φ.card := by
      simp only [multisetEquivFun_apply]
      exact (card_eq_sum_count φ).symm
    rw [hsum]
    by_cases hc : φ.card = K
    · rw [ite_eq_left hc, ite_eq_left hc, TauCeti.Probability.multinomialWeight_def,
        multisetCoeff_eq_natMultinomial]
      have hfun : (multisetEquivFun X φ : X → ℕ) = fun x ↦ φ.count x :=
        funext fun x ↦ multisetEquivFun_apply φ x
      rw [hfun]
      congr 1
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [coe_ennreal_pmfToStdSimplex_weights]
    · simp [hc]
  · intro k hk
    have hne : φ ≠ (multisetEquivFun X).symm k := fun h ↦ hk (by simp [h])
    simp [hne]

/-- Explicit real probability mass of `multinomialPMF`. -/
lemma toReal_multinomialPMF_apply {X : Type*} [Fintype X] [DecidableEq X]
    (K : ℕ) (ω : PMF X) (φ : Multiset X) :
    (multinomialPMF K ω φ).toReal =
      if φ.card = K then (multisetCoeff φ : ℝ) * ∏ x : X, (ω x).toReal ^ φ.count x else 0 := by
  rw [multinomialPMF_apply]
  by_cases hc : φ.card = K
  · rw [ite_eq_left hc, ite_eq_left hc, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [ENNReal.toReal_pow]
  · simp [hc]

/-- On a `Fintype` carrier, `multinomialFinSuppPMF` coincides with `multinomialPMF`. -/
theorem multinomialFinSuppPMF_eq_multinomialPMF {X : Type*} [Fintype X] [DecidableEq X]
    (K : ℕ) (ω : PMF X) (hω : ω.support.Finite) :
    multinomialFinSuppPMF K ω hω = multinomialPMF K ω := by
  ext φ
  rw [multinomialFinSuppPMF_apply, multinomialPMF_apply]
  by_cases hc : φ.card = K
  · by_cases hsupp : ∀ x ∈ φ, x ∈ hω.toFinset
    · rw [ite_eq_left ⟨hc, hsupp⟩, ite_eq_left hc]
      congr 1
      rw [← Finset.prod_subset (Finset.subset_univ hω.toFinset)]
      intro x _ hx
      have hcnt : φ.count x = 0 := Multiset.count_eq_zero_of_notMem (fun h ↦ hx (hsupp x h))
      simp [hcnt]
    · rw [ite_eq_right (fun h ↦ hsupp h.2), ite_eq_left hc]
      push Not at hsupp
      rcases hsupp with ⟨x, hxφ, hx0⟩
      have hx' : x ∉ ω.support := fun h ↦ hx0 (hω.mem_toFinset.mpr h)
      rw [PMF.mem_support_iff, not_not] at hx'
      have h0 : ∏ y : X, ω y ^ φ.count y = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x) (by
          simp [hx', (Multiset.count_pos.mpr hxφ).ne'])
      simp [h0]
  · rw [ite_eq_right (fun h ↦ hc h.1), ite_eq_right hc]

/-- Measure bridge: pushing `multinomialPMF K ω` to count vectors `X → ℕ` recovers
`TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω)`. -/
theorem toMeasure_map_multisetEquivFun_multinomialPMF {X : Type*} [Fintype X] [DecidableEq X]
    (K : ℕ) (ω : PMF X) :
    ((multinomialPMF K ω).map (multisetEquivFun X)).toMeasure =
      TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω) := by
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω)) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure K (pmfToStdSimplex ω)
  have hpmf : (multinomialPMF K ω).map (multisetEquivFun X) =
      (TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω)).toPMF := by
    ext k
    rw [PMF.map_apply, tsum_eq_single ((multisetEquivFun X).symm k)]
    · rw [ite_eq_left (AddEquiv.apply_symm_apply _ _).symm, multinomialPMF_apply,
        Measure.toPMF_apply, TauCeti.Probability.multinomialMeasure_singleton,
        card_multisetEquivFun_symm]
      by_cases hk : ∑ x : X, k x = K
      · rw [ite_eq_left hk, ite_eq_left hk, TauCeti.Probability.multinomialWeight_def,
          multisetCoeff_eq_natMultinomial]
        congr 1
        · congr 1
          refine Nat.multinomial_congr fun x _ ↦ ?_
          exact count_multisetEquivFun_symm k x
        · refine Finset.prod_congr rfl fun x _ ↦ ?_
          rw [count_multisetEquivFun_symm k x, coe_ennreal_pmfToStdSimplex_weights]
      · simp [hk]
    · intro φ hφ
      have hne : k ≠ multisetEquivFun X φ :=
        fun h ↦ hφ ((multisetEquivFun X).symm_apply_eq.mpr h).symm
      simp [hne]
  rw [hpmf, Measure.toPMF_toMeasure]

/-- Support of `multinomialPMF K ω` lies in multisets of cardinality `K`. -/
lemma card_eq_of_mem_support_multinomialPMF {X : Type*} [Fintype X] [DecidableEq X]
    {K : ℕ} {ω : PMF X} {φ : Multiset X}
    (hφ : φ ∈ (multinomialPMF K ω).support) :
    φ.card = K := by
  by_contra hc
  have h0 : multinomialPMF K ω φ = 0 := by simp [multinomialPMF_apply, hc]
  exact ((multinomialPMF K ω).mem_support_iff φ).mp hφ h0

/-- Multinomial distribution restricted to the finite type `{φ : Multiset X // φ.card = K}`. -/
noncomputable def multinomialSubPMF {X : Type*} [Fintype X] [DecidableEq X]
    (K : ℕ) (ω : PMF X) : PMF {φ : Multiset X // φ.card = K} :=
  let _ : Fintype {φ : Multiset X // φ.card = K} :=
    Fintype.ofEquiv (multisetCardFinset X K)
      (Equiv.subtypeEquivRight fun _ ↦ mem_multisetCardFinset)
  PMF.ofFintype (fun φ ↦ multinomialPMF K ω φ.1) (by
    have hsum := (multinomialPMF K ω).tsum_coe
    rw [tsum_eq_sum (s := multisetCardFinset X K)] at hsum
    · rw [← hsum]
      calc ∑ a : {φ : Multiset X // φ.card = K}, multinomialPMF K ω a.1
          = ∑ a : multisetCardFinset X K, multinomialPMF K ω a.1 :=
            (Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ mem_multisetCardFinset)
              (fun a ↦ multinomialPMF K ω a.1) (fun a ↦ multinomialPMF K ω a.1)
              (fun _ ↦ rfl)).symm
        _ = ∑ b ∈ multisetCardFinset X K, multinomialPMF K ω b :=
            Finset.sum_coe_sort (multisetCardFinset X K) (fun φ ↦ multinomialPMF K ω φ)
    · intro φ hφ
      rw [mem_multisetCardFinset] at hφ
      simp [multinomialPMF_apply, hφ])

/-- Definitional evaluation for `multinomialSubPMF`. -/
lemma multinomialSubPMF_def {X : Type*} [Fintype X] [DecidableEq X]
    (K : ℕ) (ω : PMF X) (φ : {φ : Multiset X // φ.card = K}) :
    multinomialSubPMF K ω φ = multinomialPMF K ω φ.1 := by
  simp only [multinomialSubPMF, PMF.ofFintype_apply]

/-- Pointwise evaluation of `multinomialSubPMF`. -/
@[simp]
lemma multinomialSubPMF_apply {X : Type*} [Fintype X] [DecidableEq X]
    (K : ℕ) (ω : PMF X) (φ : {φ : Multiset X // φ.card = K}) :
    multinomialSubPMF K ω φ = multinomialPMF K ω φ.1 :=
  multinomialSubPMF_def K ω φ

/-- Pushing `multinomialSubPMF` along `Subtype.val` recovers `multinomialPMF`. -/
@[simp]
lemma map_val_multinomialSubPMF {X : Type*} [Fintype X] [DecidableEq X]
    (K : ℕ) (ω : PMF X) :
    (multinomialSubPMF K ω).map Subtype.val = multinomialPMF K ω := by
  ext φ
  rw [PMF.map_apply]
  by_cases hc : φ.card = K
  · rw [tsum_eq_single (⟨φ, hc⟩ : {ψ : Multiset X // ψ.card = K})]
    · simp
    · intro ψ hψ
      have hne : φ ≠ ψ.1 := fun h ↦ hψ (Subtype.ext h.symm)
      simp [hne]
  · rw [multinomialPMF_apply, ite_eq_right hc]
    refine tsum_eq_zero_iff.mpr fun ψ ↦ ?_
    have hne : φ ≠ ψ.1 := fun h ↦ hc (h ▸ ψ.2)
    simp [hne]

/-! ### Marginal heads and bivariate / multivariate binomial distributions -/

/-- Additive monoid homomorphism `heads : Multiset (Fin 2 × Fin 2) →+ ℕ × ℕ` counting the
multiplicity of `1` (heads) in each marginal multiset. -/
def marginalHeads : Multiset (Fin 2 × Fin 2) →+ ℕ × ℕ where
  toFun φ := ((φ.map Prod.fst).count 1, (φ.map Prod.snd).count 1)
  map_zero' := by simp
  map_add' φ ψ := by simp [Prod.mk_add_mk]

/-- Definitional equation for `marginalHeads`. -/
lemma marginalHeads_def :
    (marginalHeads : Multiset (Fin 2 × Fin 2) → ℕ × ℕ) =
      fun φ ↦ ((φ.map Prod.fst).count 1, (φ.map Prod.snd).count 1) := by rfl

/-- Explicit count formula `heads(φ) = (φ(1,0) + φ(1,1), φ(0,1) + φ(1,1))`. -/
theorem marginalHeads_eq_counts (φ : Multiset (Fin 2 × Fin 2)) :
    marginalHeads φ = (φ.count (1, 0) + φ.count (1, 1), φ.count (0, 1) + φ.count (1, 1)) := by
  induction φ using Multiset.induction_on with
  | empty =>
    rw [map_zero]
    simp [Prod.zero_eq_mk]
  | cons a s ih =>
    rcases a with ⟨a1, a2⟩
    have hcons : (a1, a2) ::ₘ s = {(a1, a2)} + s := by simp
    rw [hcons, map_add, ih]
    fin_cases a1 <;> fin_cases a2 <;>
      simp [marginalHeads, Prod.mk_add_mk] <;> omega

/-- First coordinate of `marginalHeads φ` is bounded by `φ.card`. -/
lemma marginalHeads_fst_le (φ : Multiset (Fin 2 × Fin 2)) : (marginalHeads φ).1 ≤ φ.card := by
  change (φ.map Prod.fst).count 1 ≤ φ.card
  exact (Multiset.count_le_card 1 _).trans_eq (Multiset.card_map _ _)

/-- Second coordinate of `marginalHeads φ` is bounded by `φ.card`. -/
lemma marginalHeads_snd_le (φ : Multiset (Fin 2 × Fin 2)) : (marginalHeads φ).2 ≤ φ.card := by
  change (φ.map Prod.snd).count 1 ≤ φ.card
  exact (Multiset.count_le_card 1 _).trans_eq (Multiset.card_map _ _)

/-- Marginal heads map restricted to `K`-element multisets, landing in
`Fin (K + 1) × Fin (K + 1)`. -/
def marginalHeadsFin (K : ℕ) (φ : {φ : Multiset (Fin 2 × Fin 2) // φ.card = K}) :
    Fin (K + 1) × Fin (K + 1) :=
  (⟨(marginalHeads φ.1).1, Nat.lt_succ_of_le ((marginalHeads_fst_le φ.1).trans_eq φ.2)⟩,
   ⟨(marginalHeads φ.1).2, Nat.lt_succ_of_le ((marginalHeads_snd_le φ.1).trans_eq φ.2)⟩)

/-- Definitional equation for `marginalHeadsFin`. -/
lemma marginalHeadsFin_def (K : ℕ) (φ : {φ : Multiset (Fin 2 × Fin 2) // φ.card = K}) :
    marginalHeadsFin K φ =
      (⟨(marginalHeads φ.1).1, Nat.lt_succ_of_le ((marginalHeads_fst_le φ.1).trans_eq φ.2)⟩,
       ⟨(marginalHeads φ.1).2, Nat.lt_succ_of_le ((marginalHeads_snd_le φ.1).trans_eq φ.2)⟩) := by
  rfl

/-- Coercing `marginalHeadsFin` to `ℕ × ℕ` recovers `marginalHeads`. -/
@[simp]
lemma prod_map_val_marginalHeadsFin (K : ℕ)
    (φ : {φ : Multiset (Fin 2 × Fin 2) // φ.card = K}) :
    Prod.map Fin.val Fin.val (marginalHeadsFin K φ) = marginalHeads φ.1 := by rfl

/-- `N`-ary marginal heads homomorphism `Multiset (Fin N → Fin 2) →+ (Fin N → ℕ)`. -/
def marginalHeadsN (N : ℕ) : Multiset (Fin N → Fin 2) →+ (Fin N → ℕ) where
  toFun φ i := (φ.map fun b ↦ b i).count 1
  map_zero' := by funext i; simp
  map_add' φ ψ := by funext i; simp

/-- Definitional equation for `marginalHeadsN`. -/
lemma marginalHeadsN_def (N : ℕ) :
    (marginalHeadsN N : Multiset (Fin N → Fin 2) → (Fin N → ℕ)) =
      fun φ i ↦ (φ.map fun b ↦ b i).count 1 := by rfl

/-- Evaluation of `marginalHeadsN`. -/
@[simp]
lemma marginalHeadsN_apply (N : ℕ) (φ : Multiset (Fin N → Fin 2)) (i : Fin N) :
    marginalHeadsN N φ i = (φ.map fun b ↦ b i).count 1 := by rfl

/-- Coordinate bound for `marginalHeadsN`. -/
lemma marginalHeadsN_le (N : ℕ) (φ : Multiset (Fin N → Fin 2)) (i : Fin N) :
    marginalHeadsN N φ i ≤ φ.card :=
  (Multiset.count_le_card 1 _).trans_eq (Multiset.card_map _ _)

/-- `N`-ary marginal heads map on `K`-element multisets, landing in `Fin N → Fin (K + 1)`. -/
def marginalHeadsNFin (N K : ℕ) (φ : {φ : Multiset (Fin N → Fin 2) // φ.card = K}) :
    Fin N → Fin (K + 1) :=
  fun i ↦ ⟨marginalHeadsN N φ.1 i, Nat.lt_succ_of_le ((marginalHeadsN_le N φ.1 i).trans_eq φ.2)⟩

/-- Definitional equation for `marginalHeadsNFin`. -/
lemma marginalHeadsNFin_def (N K : ℕ)
    (φ : {φ : Multiset (Fin N → Fin 2) // φ.card = K}) (i : Fin N) :
    marginalHeadsNFin N K φ i =
      ⟨marginalHeadsN N φ.1 i, Nat.lt_succ_of_le ((marginalHeadsN_le N φ.1 i).trans_eq φ.2)⟩ := by
  rfl

/-- Bivariate binomial distribution `bvbn[K](γ) ∈ PMF (Fin (K + 1) × Fin (K + 1))` for a two-coin
distribution `γ ∈ PMF (Fin 2 × Fin 2)` and toss count `K`. -/
noncomputable def bivBinomialPMF (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    PMF (Fin (K + 1) × Fin (K + 1)) :=
  (multinomialSubPMF K γ).map (marginalHeadsFin K)

/-- Definitional equation for `bivBinomialPMF`. -/
lemma bivBinomialPMF_def (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    bivBinomialPMF K γ = (multinomialSubPMF K γ).map (marginalHeadsFin K) := by rfl

/-- Bivariate binomial distribution pushed forward into `ℕ × ℕ`. -/
noncomputable def bivBinomialNatPMF (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) : PMF (ℕ × ℕ) :=
  (multinomialPMF K γ).map marginalHeads

/-- Definitional equation for `bivBinomialNatPMF`. -/
lemma bivBinomialNatPMF_def (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    bivBinomialNatPMF K γ = (multinomialPMF K γ).map marginalHeads := by rfl

/-- Bridge: pushing `bivBinomialPMF K γ` into `ℕ × ℕ` equals `bivBinomialNatPMF K γ`. -/
theorem map_val_bivBinomialPMF (K : ℕ) (γ : PMF (Fin 2 × Fin 2)) :
    (bivBinomialPMF K γ).map (Prod.map Fin.val Fin.val) = bivBinomialNatPMF K γ := by
  rw [bivBinomialPMF, bivBinomialNatPMF, PMF.map_comp, ← map_val_multinomialSubPMF K γ,
    PMF.map_comp]
  rfl

/-- Explicit fiber-sum formula for `bivBinomialPMF`. -/
theorem bivBinomialPMF_apply (K : ℕ) (γ : PMF (Fin 2 × Fin 2))
    (n : Fin (K + 1) × Fin (K + 1)) :
    bivBinomialPMF K γ n =
      ∑ φ ∈ (multisetCardFinset (Fin 2 × Fin 2) K).filter
        (fun φ ↦ marginalHeads φ = (n.1.1, n.2.1)), multinomialPMF K γ φ := by
  rw [bivBinomialPMF, PMF.map_apply]
  trans ∑' φ : Multiset (Fin 2 × Fin 2),
      if φ.card = K ∧ marginalHeads φ = (n.1.1, n.2.1) then multinomialPMF K γ φ else 0
  · rw [tsum_eq_sum (s := multisetCardFinset (Fin 2 × Fin 2) K)]
    · rw [← Finset.sum_coe_sort (multisetCardFinset (Fin 2 × Fin 2) K)]
      have : Fintype {φ : Multiset (Fin 2 × Fin 2) // φ.card = K} :=
        Fintype.ofEquiv (multisetCardFinset (Fin 2 × Fin 2) K)
          (Equiv.subtypeEquivRight fun _ ↦ mem_multisetCardFinset)
      rw [tsum_fintype]
      refine
        (Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ mem_multisetCardFinset) _ _ ?_).symm
      intro φ
      have hcard : φ.1.card = K := mem_multisetCardFinset.mp φ.2
      have heq : n = marginalHeadsFin K ((Equiv.subtypeEquivRight
          (fun _ ↦ mem_multisetCardFinset)) φ) ↔ marginalHeads φ.1 = (n.1.1, n.2.1) := by
        constructor
        · intro h; rw [h]; rfl
        · intro h
          rcases n with ⟨n1, n2⟩
          ext
          · exact (congrArg Prod.fst h).symm
          · exact (congrArg Prod.snd h).symm
      simp only [multinomialSubPMF_apply, Equiv.subtypeEquivRight_apply_coe, hcard, true_and, heq]
    · intro φ hφ
      rw [mem_multisetCardFinset] at hφ
      simp [hφ]
  · rw [tsum_eq_sum (s := (multisetCardFinset (Fin 2 × Fin 2) K).filter
        (fun φ ↦ marginalHeads φ = (n.1.1, n.2.1)))]
    · refine Finset.sum_congr rfl fun φ hφ ↦ ?_
      rcases Finset.mem_filter.mp hφ with ⟨hmem, hheads⟩
      rw [mem_multisetCardFinset] at hmem
      simp [hmem, hheads]
    · intro φ hφ
      simp only [Finset.mem_filter, mem_multisetCardFinset, not_and] at hφ
      split_ifs with h
      · exact absurd h.2 (hφ h.1)
      · rfl

/-- Explicit real fiber-sum formula for `bivBinomialPMF`. -/
lemma toReal_bivBinomialPMF_apply (K : ℕ) (γ : PMF (Fin 2 × Fin 2))
    (n : Fin (K + 1) × Fin (K + 1)) :
    (bivBinomialPMF K γ n).toReal =
      ∑ φ ∈ (multisetCardFinset (Fin 2 × Fin 2) K).filter
        (fun φ ↦ marginalHeads φ = (n.1.1, n.2.1)), (multinomialPMF K γ φ).toReal := by
  rw [bivBinomialPMF_apply, ENNReal.toReal_sum (fun φ _ ↦ (multinomialPMF K γ).apply_ne_top φ)]

/-- Evaluation of `bivBinomialNatPMF` at `(n₁, n₂) ∈ ℕ × ℕ` with `n₁ ≤ K` and `n₂ ≤ K`. -/
lemma bivBinomialNatPMF_apply_of_le (K : ℕ) (γ : PMF (Fin 2 × Fin 2))
    {n₁ n₂ : ℕ} (h1 : n₁ ≤ K) (h2 : n₂ ≤ K) :
    bivBinomialNatPMF K γ (n₁, n₂) =
      bivBinomialPMF K γ (⟨n₁, Nat.lt_succ_of_le h1⟩, ⟨n₂, Nat.lt_succ_of_le h2⟩) := by
  rw [← map_val_bivBinomialPMF, PMF.map_apply, tsum_fintype]
  let p : Fin (K + 1) × Fin (K + 1) := (⟨n₁, Nat.lt_succ_of_le h1⟩, ⟨n₂, Nat.lt_succ_of_le h2⟩)
  rw [Finset.sum_eq_single p]
  · simp [p]
  · intro q _ hqp
    have hne : (n₁, n₂) ≠ Prod.map Fin.val Fin.val q := fun h ↦ by
      apply hqp
      ext
      · exact (congrArg Prod.fst h).symm
      · exact (congrArg Prod.snd h).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ p) h

/-- `bivBinomialNatPMF K γ (n₁, n₂) = 0` whenever `K < n₁` or `K < n₂`. -/
lemma bivBinomialNatPMF_apply_of_gt (K : ℕ) (γ : PMF (Fin 2 × Fin 2))
    {n₁ n₂ : ℕ} (h : K < n₁ ∨ K < n₂) :
    bivBinomialNatPMF K γ (n₁, n₂) = 0 := by
  rw [← map_val_bivBinomialPMF, PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  have hne : (n₁, n₂) ≠ Prod.map Fin.val Fin.val q := fun heq ↦ by
    rcases h with h1 | h2
    · have : n₁ = q.1.1 := congrArg Prod.fst heq
      omega
    · have : n₂ = q.2.1 := congrArg Prod.snd heq
      omega
  simp [hne]

/-- `N`-dimensional multivariate binomial distribution `PMF (Fin N → Fin (K + 1))`. -/
noncomputable def multivarBinomialPMF (N K : ℕ) (γ : PMF (Fin N → Fin 2)) :
    PMF (Fin N → Fin (K + 1)) :=
  (multinomialSubPMF K γ).map (marginalHeadsNFin N K)

/-- Definitional equation for `multivarBinomialPMF`. -/
lemma multivarBinomialPMF_def (N K : ℕ) (γ : PMF (Fin N → Fin 2)) :
    multivarBinomialPMF N K γ = (multinomialSubPMF K γ).map (marginalHeadsNFin N K) := by rfl

/-! ### Coordinate observables and mean pairs -/

/-- Coordinate projection observable `π_i : Fin 2 × Fin 2 → ℝ` for `i : Fin 2`. -/
def projTwoCoin (i : Fin 2) (b : Fin 2 × Fin 2) : ℝ :=
  if i = 0 then (b.1.1 : ℝ) else (b.2.1 : ℝ)

/-- Definitional equation for `projTwoCoin`. -/
lemma projTwoCoin_def (i : Fin 2) (b : Fin 2 × Fin 2) :
    projTwoCoin i b = if i = 0 then (b.1.1 : ℝ) else (b.2.1 : ℝ) := by rfl

/-- First projection observable on `Fin 2 × Fin 2`. -/
@[simp]
lemma projTwoCoin_zero (b : Fin 2 × Fin 2) : projTwoCoin 0 b = (b.1.1 : ℝ) := by rfl

/-- Second projection observable on `Fin 2 × Fin 2`. -/
@[simp]
lemma projTwoCoin_one (b : Fin 2 × Fin 2) : projTwoCoin 1 b = (b.2.1 : ℝ) := by rfl

/-- Coordinate projection observable `Π_i : Fin (K + 1) × Fin (K + 1) → ℝ` for `i : Fin 2`. -/
def projFin (K : ℕ) (i : Fin 2) (p : Fin (K + 1) × Fin (K + 1)) : ℝ :=
  if i = 0 then (p.1.1 : ℝ) else (p.2.1 : ℝ)

/-- Definitional equation for `projFin`. -/
lemma projFin_def (K : ℕ) (i : Fin 2) (p : Fin (K + 1) × Fin (K + 1)) :
    projFin K i p = if i = 0 then (p.1.1 : ℝ) else (p.2.1 : ℝ) := by rfl

/-- First projection observable on `Fin (K + 1) × Fin (K + 1)`. -/
@[simp]
lemma projFin_zero (K : ℕ) (p : Fin (K + 1) × Fin (K + 1)) :
    projFin K 0 p = (p.1.1 : ℝ) := by rfl

/-- Second projection observable on `Fin (K + 1) × Fin (K + 1)`. -/
@[simp]
lemma projFin_one (K : ℕ) (p : Fin (K + 1) × Fin (K + 1)) :
    projFin K 1 p = (p.2.1 : ℝ) := by rfl

/-- Mean vector `(γ ⊨ π₁, γ ⊨ π₂) ∈ ℝ × ℝ` of a two-coin distribution `γ`. -/
noncomputable def meanPairTwoCoin (γ : PMF (Fin 2 × Fin 2)) : ℝ × ℝ :=
  (validity γ (projTwoCoin 0), validity γ (projTwoCoin 1))

/-- Definitional equation for `meanPairTwoCoin`. -/
lemma meanPairTwoCoin_def (γ : PMF (Fin 2 × Fin 2)) :
    meanPairTwoCoin γ = (validity γ (projTwoCoin 0), validity γ (projTwoCoin 1)) := by rfl

/-- Mean vector `(σ ⊨ Π₁, σ ⊨ Π₂) ∈ ℝ × ℝ` of a distribution `σ` on `{0, ..., K} × {0, ..., K}`. -/
noncomputable def meanPairBivBin (K : ℕ) (σ : PMF (Fin (K + 1) × Fin (K + 1))) : ℝ × ℝ :=
  (validity σ (projFin K 0), validity σ (projFin K 1))

/-- Definitional equation for `meanPairBivBin`. -/
lemma meanPairBivBin_def (K : ℕ) (σ : PMF (Fin (K + 1) × Fin (K + 1))) :
    meanPairBivBin K σ = (validity σ (projFin K 0), validity σ (projFin K 1)) := by rfl

end Papers.arxiv_2512_04132
