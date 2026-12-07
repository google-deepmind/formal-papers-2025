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
public import PaperLib.InformationTheory.Coding.RationalFunction.PolynomialQuotient
public import PaperLib.InformationTheory.Coding.RationalFunction.SplitPolynomial
public import PaperLib.InformationTheory.Coding.RationalFunction.CoprimeTupleCount
public import Mathlib.Probability.Distributions.Uniform

/-!
# Error Models 1 and 2 for Simultaneous Rational Function Codes

This module formalizes Error Models 1 (`\ERR`) and 2 (`\ERRd`) over a finite field `F` under
standard Lean axioms (`main.tex`, lines 628–740), together with shared algebraic, finiteness, and
discrete uniform measure helpers used across failure-probability modules.

## Main declarations

* `Papers.arxiv_2508_05284.srfErrModel1Set`, `Papers.arxiv_2508_05284.srfErrModel1QuotMap`,
  `Papers.arxiv_2508_05284.bijOn_srfErrModel1QuotMap`,
  `Papers.arxiv_2508_05284.srfErrModel1Set_nonempty`,
  `Papers.arxiv_2508_05284.srfErrModel1Set_finite`,
  `Papers.arxiv_2508_05284.coprimeTupleSet_finite`,
  `Papers.arxiv_2508_05284.ncard_srfErrModel1Set`,
  `Papers.arxiv_2508_05284.map_srfErrModel1QuotMap_uniformOfFinset`: Error Model 1 level sets,
  bijection onto `Polynomial.coprimeTupleSet Λ 1 ℓ`, cardinality, and discrete uniform pushforward.
* `Papers.arxiv_2508_05284.srfErrModel2Set`,
  `Papers.arxiv_2508_05284.zero_mem_srfErrModel2Set`,
  `Papers.arxiv_2508_05284.srfErrModel2Set_nonempty`,
  `Papers.arxiv_2508_05284.srfErrModel2Set_finite`,
  `Papers.arxiv_2508_05284.ncard_srfErrModel2Set`,
  `Papers.arxiv_2508_05284.srfErrModel2Set_eq_biUnion`,
  `Papers.arxiv_2508_05284.disjoint_srfErrModel1Set`: Error Model 2 sets, cardinality, and
  disjoint partition into Error Model 1 level sets.

## Source correspondence

* `arXiv:2508.05284v1` (`main.tex`, lines 628–740): Error Models
  `\ERR` and `\ERRd`, quotient projection onto `Ω_{Λ,ℓ}`, and partition over monic divisors.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05284

open Polynomial

/-! ### Shared Algebraic, Finiteness, and Uniform-Measure Helpers -/

section SharedHelpers

variable {F ι : Type*} [Field F]

private theorem two_le_card_field [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩

private theorem one_lt_card_field_real [Fintype F] : (1 : ℝ) < (Fintype.card F : ℝ) :=
  Nat.one_lt_cast.mpr (two_le_card_field (F := F))

private theorem one_sub_one_div_pow_pos {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 0 < k) :
    0 < 1 - 1 / q ^ k :=
  sub_pos.mpr ((div_lt_one (zero_lt_one.trans (one_lt_pow₀ hq hk.ne'))).mpr (one_lt_pow₀ hq hk.ne'))

/-- Finiteness of `F[X] ⧸ Ideal.span {m}` for any nonzero polynomial `m` over a finite field. -/
theorem finite_polyQuot [Finite F] {m : F[X]} (hm : m ≠ 0) :
    Finite (F[X] ⧸ Ideal.span {m}) := by
  let _ : Fintype F := Fintype.ofFinite F
  exact (Nat.card_pos_iff.mp (by rw [Polynomial.natCard_polyQuot hm]; positivity)).2

/-- Finiteness of `SrfWord F α lam ℓ` over a finite index type `ι` and finite field `F`. -/
theorem finite_srfWord [Finite ι] [Finite F] (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ) :
    Finite (SrfWord F α lam ℓ) := by
  have _ : ∀ j : ι, Finite (F[X] ⧸ Ideal.span {(X - C (α j)) ^ lam j}) := fun j ↦
    finite_polyQuot ((monic_X_sub_C (α j)).pow (lam j)).ne_zero
  exact Pi.finite

/-- Equality between `nodalModulus α lam` and `Polynomial.splitPoly α lam`. -/
theorem nodalModulus_eq_splitPoly [Fintype ι] (α : ι → F) (lam : ι → ℕ) :
    nodalModulus α lam = Polynomial.splitPoly α lam := by
  rw [nodalModulus_def, Polynomial.splitPoly_def]

/-- Any divisor `Λ` of `nodalModulus α lam` splits over `F`. -/
theorem splits_of_dvd_nodal [Fintype ι] {α : ι → F} {lam : ι → ℕ} {Λ : F[X]}
    (hΛd : Λ ∣ nodalModulus α lam) : Λ.Splits :=
  (by rw [nodalModulus_eq_splitPoly]; exact Polynomial.splits_splitPoly α lam :
    (nodalModulus α lam).Splits).of_dvd (ne_zero_nodalModulus α lam) hΛd

private theorem rootMultiplicity_eq_zero_of_not_X_sub_C_dvd (Λ : F[X]) (a : F)
    (hndvd : ¬ (X - C a ∣ Λ)) : Λ.rootMultiplicity a = 0 :=
  Polynomial.rootMultiplicity_eq_zero (mt Polynomial.dvd_iff_isRoot.mpr hndvd)

/-- Every divisor `Λ` of `nodalModulus α lam` satisfies `Λ.rootMultiplicity (α j) ≤ lam j`. -/
theorem rootMultiplicity_le_of_dvd_nodal [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) {lam : ι → ℕ} {Λ : F[X]} (hΛd : Λ ∣ nodalModulus α lam)
    (j : ι) : Λ.rootMultiplicity (α j) ≤ lam j := by
  have h := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd
    (ne_zero_nodalModulus α lam) hΛd (α j)
  rwa [nodalModulus_eq_splitPoly, Polynomial.rootMultiplicity_splitPoly hα] at h

/-- Any monic divisor `Λ` of `nodalModulus α lam` equals `splitPoly` at its root
multiplicities. -/
theorem eq_splitPoly_rootMultiplicity_of_dvd_nodal [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) {lam : ι → ℕ} {Λ : F[X]} (hΛm : Λ.Monic)
    (hΛd : Λ ∣ nodalModulus α lam) :
    Λ = Polynomial.splitPoly α (fun j ↦ Λ.rootMultiplicity (α j)) := by
  rw [nodalModulus_eq_splitPoly] at hΛd
  obtain ⟨d, _, hd⟩ := (Polynomial.monic_dvd_splitPoly_iff hα lam hΛm).mp hΛd
  rwa [show (fun j ↦ Λ.rootMultiplicity (α j)) = d from
    funext fun j ↦ by rw [hd, Polynomial.rootMultiplicity_splitPoly hα]]

/-- Complement formula `nodalModulus α lam / Λ = splitPoly α (lam j - Λ.rootMultiplicity (α j))`
for monic `Λ ∣ nodalModulus α lam`. -/
theorem nodalModulus_div_eq_splitPoly [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) {lam : ι → ℕ} {Λ : F[X]} (hΛm : Λ.Monic)
    (hΛd : Λ ∣ nodalModulus α lam) : nodalModulus α lam / Λ =
      Polynomial.splitPoly α (fun j ↦ lam j - Λ.rootMultiplicity (α j)) := by
  rw [nodalModulus_eq_splitPoly]
  conv_lhs => rhs; rw [eq_splitPoly_rootMultiplicity_of_dvd_nodal hα hΛm hΛd]
  exact Polynomial.splitPoly_div_splitPoly α (rootMultiplicity_le_of_dvd_nodal hα hΛd)

/-- Quotient `Λ / η` of monic polynomials with `η ∣ Λ` is monic. -/
theorem monic_div_of_dvd {Λ η : F[X]} (hΛm : Λ.Monic) (hηm : η.Monic) (hηd : η ∣ Λ) :
    (Λ / η).Monic := by
  have hlc : η.leadingCoeff * (Λ / η).leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, EuclideanDomain.mul_div_cancel' hηm.ne_zero hηd, hΛm.leadingCoeff]
  rwa [hηm.leadingCoeff, one_mul] at hlc

/-- For monic splitting `Λ`, `Λ.natDegree` equals the sum of root multiplicities over
`Λ.roots.toFinset`. -/
theorem natDegree_eq_sum_roots_of_splits [DecidableEq F] {Λ : F[X]}
    (hΛm : Λ.Monic) (hΛs : Λ.Splits) :
    Λ.natDegree = ∑ a ∈ Λ.roots.toFinset, Λ.rootMultiplicity a := by
  conv_lhs => rw [Polynomial.splits_eq_splitPoly_roots hΛm hΛs, Polynomial.natDegree_splitPoly]
  exact Finset.sum_coe_sort Λ.roots.toFinset fun a ↦ Λ.rootMultiplicity a

/-- Multiplying the canonical remainder `quotRem B x` by nonzero `A` has degree `< (A * B).degree`.
-/
theorem degree_mul_quotRem_lt {A B : F[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (x : F[X] ⧸ Ideal.span {B}) : (A * Polynomial.quotRem B x).degree < (A * B).degree := by
  rw [degree_mul, degree_mul]
  exact WithBot.add_lt_add_left (degree_ne_bot.mpr hA) (Polynomial.degree_quotRem_lt hB x)

/-- Real measure of an event under `Measure.uniformOfFinset` on discrete `⊤` equals the
cardinality ratio. -/
theorem uniformOfFinset_real_eq_ncard_div {α : Type*} {S : Set α}
    (hS : S.Finite) (A : Set α) :
    (@MeasureTheory.Measure.uniformOfFinset α ⊤ hS.toFinset).real A =
      ((S ∩ A).ncard : ℝ) / (S.ncard : ℝ) := by
  classical
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ← Set.ncard_eq_toFinset_card S hS, ← Set.ncard_coe_finset,
    show (({x ∈ hS.toFinset | x ∈ A} : Finset α) : Set α) = S ∩ A by ext x; simp]

/-- Pushforward of `Measure.uniformOfFinset` along a bijection on discrete `⊤`. -/
theorem bijOn_map_uniformOfFinset {α β : Type*} {f : α → β} {s : Finset α} {t : Finset β}
    (hbij : Set.BijOn f (s : Set α) (t : Set β)) :
    @MeasureTheory.Measure.map α β ⊤ ⊤ f
        (@MeasureTheory.Measure.uniformOfFinset α ⊤ s) =
      @MeasureTheory.Measure.uniformOfFinset β ⊤ t := by
  classical
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  have hm : Measurable f := fun _ _ ↦ trivial
  ext A _
  rw [MeasureTheory.Measure.map_apply hm trivial,
    MeasureTheory.Measure.uniformOfFinset_apply,
    MeasureTheory.Measure.uniformOfFinset_apply]
  congr 1
  · congr 1
    refine Finset.card_bij (fun a _ ↦ f a) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_coe.mp (hbij.mapsTo (Finset.mem_coe.mpr ha.1)), ha.2⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_filter] at ha₁ ha₂
      exact hbij.injOn (Finset.mem_coe.mpr ha₁.1) (Finset.mem_coe.mpr ha₂.1) heq
    · intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨a, ha, rfl⟩ := hbij.surjOn (Finset.mem_coe.mpr hb.1)
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp ha, hb.2⟩, rfl⟩
  · congr 1
    rw [← Set.ncard_coe_finset s, ← Set.ncard_coe_finset t]
    exact Set.ncard_congr' hbij.equiv

/-- Cardinality of a finite pairwise-disjoint indexed union of finite sets equals the sum of
cardinalities. -/
theorem ncard_biUnion_finset {α β : Type*} {s : Finset α} {f : α → Set β}
    (hdisj : (s : Set α).PairwiseDisjoint f) (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hdisj
      have hdj : Disjoint (f a) (⋃ x ∈ s, f x) := Set.disjoint_iUnion₂_right.mpr fun b hb ↦
        hdisj.2 b hb (ne_of_mem_of_not_mem hb ha).symm
      have hfs : (⋃ x ∈ s, f x).Finite := by
        simpa only [Finset.mem_coe] using
          s.finite_toSet.biUnion fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
        Set.ncard_union_eq hdj (hfin a (Finset.mem_insert_self a s)) hfs,
        ih hdisj.1 fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)]

end SharedHelpers

/-! ### 1. Error Model 1 (`ERR_Λ`) -/

section ErrorModel1

variable {F ι : Type*} [Field F]

/-- Error Model 1 (`\ERR`, `main.tex:642-649`): error words `E` whose columns vanish outside
roots of `Λ` and satisfy `ν_{α_j}(E_j) = λ_j - ν_{α_j}(Λ)` at every root `α_j` of `Λ`. -/
def srfErrModel1Set {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (Λ : F[X]) : Set (SrfWord F α lam ℓ) :=
  {E | ∀ j : ι, (¬ (X - C (α j) ∣ Λ) → E j = 0) ∧ (X - C (α j) ∣ Λ →
    Polynomial.vecTruncVal hℓ (α j) (lam j) (E j) = lam j - Λ.rootMultiplicity (α j))}

/-- Definitional expansion of `srfErrModel1Set`. -/
theorem srfErrModel1Set_def {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (Λ : F[X]) : srfErrModel1Set hℓ α lam Λ = {E | ∀ j : ι, (¬ (X - C (α j) ∣ Λ) → E j = 0) ∧
      (X - C (α j) ∣ Λ → Polynomial.vecTruncVal hℓ (α j) (lam j) (E j) =
        lam j - Λ.rootMultiplicity (α j))} := by rfl

/-- Membership characterization for `srfErrModel1Set`. -/
@[simp, grind =]
theorem mem_srfErrModel1Set_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (Λ : F[X]) (E : SrfWord F α lam ℓ) : E ∈ srfErrModel1Set hℓ α lam Λ ↔ ∀ j : ι,
      (¬ (X - C (α j) ∣ Λ) → E j = 0) ∧ (X - C (α j) ∣ Λ → Polynomial.vecTruncVal hℓ (α j)
        (lam j) (E j) = lam j - Λ.rootMultiplicity (α j)) := by rfl

/-- `E ∈ srfErrModel1Set hℓ α lam Λ` iff `srfErrorLocator hℓ α lam E 0 = Λ`. -/
theorem mem_srfErrModel1Set_iff_srfErrorLocator_eq [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {Λ : F[X]}
    (hΛm : Λ.Monic) (hΛd : Λ ∣ nodalModulus α lam) (E : SrfWord F α lam ℓ) :
    E ∈ srfErrModel1Set hℓ α lam Λ ↔ srfErrorLocator hℓ α lam E 0 = Λ := by
  have hloc_sp : srfErrorLocator hℓ α lam E 0 =
      Polynomial.splitPoly α (fun j ↦ lam j - srfErrorVal hℓ α lam E 0 j) := by
    rw [srfErrorLocator_def, Polynomial.splitPoly_def]
  have hval_eq (j : ι) : srfErrorVal hℓ α lam E 0 j =
      Polynomial.vecTruncVal hℓ (α j) (lam j) (E j) := by simp [srfErrorVal_def]
  rw [mem_srfErrModel1Set_iff, hloc_sp]
  conv_rhs => rw [eq_splitPoly_rootMultiplicity_of_dvd_nodal hα hΛm hΛd]
  refine ⟨fun hE ↦ ?_, fun hsp j ↦ ?_⟩
  · congr 1; funext j; rw [hval_eq j]
    by_cases hdvd : X - C (α j) ∣ Λ
    · have := rootMultiplicity_le_of_dvd_nodal hα hΛd j; rw [(hE j).2 hdvd]; omega
    · rw [(hE j).1 hdvd, Polynomial.vecTruncVal_zero, Nat.sub_self,
        rootMultiplicity_eq_zero_of_not_X_sub_C_dvd Λ (α j) hdvd]
  · have hj := congrFun (Polynomial.splitPoly_inj hα hsp) j; rw [hval_eq j] at hj
    have := Polynomial.vecTruncVal_le hℓ (α j) (lam j) (E j)
    have := rootMultiplicity_le_of_dvd_nodal hα hΛd j
    refine ⟨fun hndvd ↦ ?_, fun _ ↦ by omega⟩
    rw [rootMultiplicity_eq_zero_of_not_X_sub_C_dvd Λ (α j) hndvd] at hj
    exact (Polynomial.vecTruncVal_eq_self_iff hℓ (α j) (lam j) (E j)).mp (by omega)

/-- Reduced quotient map `E ↦ (i ↦ (E_i / (M / Λ)) mod Λ)` (`main.tex:660-665`). -/
def srfErrModel1QuotMap [Fintype ι] {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {ℓ : ℕ} (Λ : F[X]) (E : SrfWord F α lam ℓ) : Fin ℓ → F[X] ⧸ Ideal.span {Λ} :=
  fun i ↦ Ideal.Quotient.mk (Ideal.span {Λ}) (srfRowInterp hα lam E i / (nodalModulus α lam / Λ))

/-- Definitional expansion of `srfErrModel1QuotMap`. -/
theorem srfErrModel1QuotMap_def [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (Λ : F[X]) (E : SrfWord F α lam ℓ) :
    srfErrModel1QuotMap hα lam Λ E = fun i ↦ Ideal.Quotient.mk (Ideal.span {Λ})
      (srfRowInterp hα lam E i / (nodalModulus α lam / Λ)) := by rfl

/-- Coordinatewise evaluation of `srfErrModel1QuotMap`. -/
@[simp]
theorem srfErrModel1QuotMap_apply [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ : ℕ} (Λ : F[X]) (E : SrfWord F α lam ℓ) (i : Fin ℓ) :
    srfErrModel1QuotMap hα lam Λ E i = Ideal.Quotient.mk (Ideal.span {Λ})
      (srfRowInterp hα lam E i / (nodalModulus α lam / Λ)) := by rfl

/-- `srfErrModel1QuotMap hα lam Λ` restricts to a bijection between `srfErrModel1Set hℓ α lam Λ`
and `Polynomial.coprimeTupleSet Λ 1 ℓ` (`main.tex:663-669`). -/
theorem bijOn_srfErrModel1QuotMap [Fintype ι] [DecidableEq F] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {Λ : F[X]}
    (hΛm : Λ.Monic) (hΛd : Λ ∣ nodalModulus α lam) :
    Set.BijOn (srfErrModel1QuotMap hα lam Λ) (srfErrModel1Set hℓ α lam Λ)
      (Polynomial.coprimeTupleSet Λ 1 ℓ) := by
  set Y := nodalModulus α lam / Λ
  have hM_ne : nodalModulus α lam ≠ 0 := ne_zero_nodalModulus α lam
  have hΛY : Λ * Y = nodalModulus α lam := EuclideanDomain.mul_div_cancel' hΛm.ne_zero hΛd
  have hY_ne : Y ≠ 0 := fun h0 ↦ hM_ne (by rw [← hΛY, h0, mul_zero])
  have hY_sp : Y = Polynomial.splitPoly α (fun j ↦ lam j - Λ.rootMultiplicity (α j)) :=
    nodalModulus_div_eq_splitPoly hα hΛm hΛd
  have hY_of : ∀ {E}, E ∈ srfErrModel1Set hℓ α lam Λ → srfTruthLocator hℓ α lam E 0 = Y :=
    fun hE ↦ by rw [← nodal_div_srfErrorLocator hℓ α lam _ 0,
      (mem_srfErrModel1Set_iff_srfErrorLocator_eq hℓ hα lam hΛm hΛd _).mp hE]
  refine ⟨fun E hE ↦ ?_, fun E₁ hE₁ E₂ hE₂ heq ↦ ?_, fun w hw ↦ ?_⟩
  · have hloc := ((mem_srfErrModel1Set_iff_srfErrorLocator_eq hℓ hα lam hΛm hΛd E).mp hE).symm
    rw [Polynomial.mem_coprimeTupleSet_iff, Polynomial.tupleModGcd_def]
    exact gcd_quotRem_eq_one_of_srfErrorLocator_eq hℓ hα lam E hloc _
      fun i ↦ by rw [srfErrModel1QuotMap_apply, hY_of hE]
  · ext j i
    have hΛ_dvd : Λ ∣ srfRowInterp hα lam E₁ i / Y - srfRowInterp hα lam E₂ i / Y :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (by simpa using congrFun heq i))
    have hM_dvd : nodalModulus α lam ∣ srfRowInterp hα lam E₁ i - srfRowInterp hα lam E₂ i := by
      have hm := mul_dvd_mul_left Y hΛ_dvd
      have hd₁ := EuclideanDomain.mul_div_cancel' hY_ne
        (hY_of hE₁ ▸ srfTruthLocator_dvd_srfRowInterp hℓ hα lam E₁ i)
      have hd₂ := EuclideanDomain.mul_div_cancel' hY_ne
        (hY_of hE₂ ▸ srfTruthLocator_dvd_srfRowInterp hℓ hα lam E₂ i)
      rwa [mul_comm Y Λ, hΛY, mul_sub, hd₁, hd₂] at hm
    have hmk := Ideal.Quotient.eq.mpr
      (Ideal.mem_span_singleton.mpr ((pow_X_sub_C_dvd_nodalModulus α lam j).trans hM_dvd))
    rwa [mk_srfRowInterp, mk_srfRowInterp] at hmk
  · rw [Polynomial.mem_coprimeTupleSet_iff] at hw
    let q : Fin ℓ → F[X] := fun i ↦ Polynomial.quotRem Λ (w i)
    let E : SrfWord F α lam ℓ := fun j i ↦
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (Y * q i)
    have hdeg_q (i : Fin ℓ) : (Y * q i).degree < (nodalModulus α lam).degree := by
      rw [← hΛY, mul_comm Λ Y]; exact degree_mul_quotRem_lt hY_ne hΛm.ne_zero (w i)
    have hinterp (i : Fin ℓ) : srfRowInterp hα lam E i = Y * q i := by
      have hM_dvd : nodalModulus α lam ∣ srfRowInterp hα lam E i - Y * q i := by
        rw [nodalModulus_def]; refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hij ↦
          (Polynomial.pairwise_coprime_X_sub_C hα hij).pow) fun j _ ↦ ?_
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
          mk_srfRowInterp, sub_self]
      exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hM_dvd
        ((Polynomial.degree_sub_le _ _).trans_lt (max_lt (degree_srfRowInterp_lt hα lam E i)
          (hdeg_q i))))
    refine ⟨E, (mem_srfErrModel1Set_iff hℓ α lam Λ E).mpr fun j ↦ ?_, funext fun i ↦ by
      rw [srfErrModel1QuotMap_apply, hinterp i, mul_div_cancel_left₀ _ hY_ne,
        Polynomial.mk_quotRem]⟩
    set r := Λ.rootMultiplicity (α j); have hr_le := rootMultiplicity_le_of_dvd_nodal hα hΛd j
    have hY_rm : Y.rootMultiplicity (α j) = lam j - r := by
      rw [hY_sp, Polynomial.rootMultiplicity_splitPoly hα]
    have hY_dvd_pow : (X - C (α j)) ^ (lam j - r) ∣ Y :=
      hY_rm ▸ Polynomial.pow_rootMultiplicity_dvd Y (α j)
    refine ⟨fun hndvd ↦ ?_, fun hdvd ↦ ?_⟩
    · rw [show r = 0 from rootMultiplicity_eq_zero_of_not_X_sub_C_dvd Λ (α j) hndvd, Nat.sub_zero]
        at hY_dvd_pow
      exact funext fun i ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (hY_dvd_pow.trans (dvd_mul_right Y (q i))))
    · have hle_val : lam j - r ≤ Polynomial.vecTruncVal hℓ (α j) (lam j) (E j) := by
        rw [Polynomial.le_vecTruncVal_iff]; intro i
        rw [show E j i = Ideal.Quotient.mk _ (Y * q i) by rfl, Polynomial.quotTruncVal_mk]
        exact (Polynomial.le_truncVal_iff _ _ _ _).mpr
          ⟨Nat.sub_le (lam j) r, hY_dvd_pow.trans (dvd_mul_right Y (q i))⟩
      refine le_antisymm ?_ hle_val; by_contra hgt
      have hr_pos := (Polynomial.rootMultiplicity_pos hΛm.ne_zero).mpr
        (Polynomial.dvd_iff_isRoot.mp hdvd)
      have hsucc_le : lam j - r + 1 ≤ lam j := by omega
      have hsucc_vec : lam j - r + 1 ≤ Polynomial.vecTruncVal hℓ (α j) (lam j) (E j) := by omega
      have hlin_dvd_q (i : Fin ℓ) : X - C (α j) ∣ q i := by
        have hi_le := (Polynomial.le_vecTruncVal_iff hℓ (α j) _ (lam j) (E j)).mp hsucc_vec i
        rw [show E j i = Ideal.Quotient.mk _ (Y * q i) by rfl, Polynomial.quotTruncVal_mk,
          Polynomial.le_truncVal_iff_of_le (α j) hsucc_le] at hi_le
        have hY_mul : (X - C (α j)) ^ (lam j - r) * (Y / (X - C (α j)) ^ (lam j - r)) = Y :=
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
        (by rw [← hw, Polynomial.dvd_tupleModGcd_iff]; exact ⟨hdvd, hlin_dvd_q⟩))

/-- `srfErrModel1Set hℓ α lam Λ` is nonempty when `0 < ℓ`, `α` injective, `Λ.Monic`, `Λ ∣ M`. -/
theorem srfErrModel1Set_nonempty [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {Λ : F[X]} (hΛm : Λ.Monic)
    (hΛd : Λ ∣ nodalModulus α lam) : (srfErrModel1Set hℓ α lam Λ).Nonempty := by
  classical
  obtain ⟨w, hw⟩ := Polynomial.coprimeTupleSet_nonempty (F := F) (Λ := Λ) (η := 1) hℓ
    monic_one (one_dvd Λ)
  obtain ⟨E, hE, _⟩ := (bijOn_srfErrModel1QuotMap hℓ hα lam hΛm hΛd).surjOn hw; exact ⟨E, hE⟩

/-- Over a finite field `F`, `srfErrModel1Set hℓ α lam Λ` is finite. -/
theorem srfErrModel1Set_finite [Finite ι] [Finite F] {ℓ : ℕ} (_hℓ : 0 < ℓ) (α : ι → F)
    (lam : ι → ℕ) (Λ : F[X]) : (srfErrModel1Set _hℓ α lam Λ).Finite := by
  have := Fintype.ofFinite ι
  have := finite_srfWord α lam ℓ; exact Set.toFinite _

/-- Over a finite field `F`, `Polynomial.coprimeTupleSet Λ η ℓ` is finite for any `Λ ≠ 0`. -/
theorem coprimeTupleSet_finite [Finite F] [DecidableEq F] {Λ η : F[X]} (hΛ : Λ ≠ 0) (ℓ : ℕ) :
    (Polynomial.coprimeTupleSet Λ η ℓ).Finite := by
  have := finite_polyQuot hΛ; exact Set.toFinite _

/-- Exact cardinality
`(srfErrModel1Set hℓ α lam Λ).ncard = (Polynomial.coprimeTupleSet Λ 1 ℓ).ncard`. -/
theorem ncard_srfErrModel1Set [Fintype ι] [DecidableEq F] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {Λ : F[X]}
    (hΛm : Λ.Monic) (hΛd : Λ ∣ nodalModulus α lam) :
    (srfErrModel1Set hℓ α lam Λ).ncard = (Polynomial.coprimeTupleSet Λ 1 ℓ).ncard :=
  Set.ncard_congr' (bijOn_srfErrModel1QuotMap hℓ hα lam hΛm hΛd).equiv

/-- Uniform distribution pushforward along `srfErrModel1QuotMap` using discrete `⊤`. -/
theorem map_srfErrModel1QuotMap_uniformOfFinset [Fintype ι] [DecidableEq F]
    {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {Λ : F[X]} (hΛm : Λ.Monic) (hΛd : Λ ∣ nodalModulus α lam)
    (hfin₁ : (srfErrModel1Set hℓ α lam Λ).Finite)
    (hfin_cop : (Polynomial.coprimeTupleSet Λ 1 ℓ).Finite) :
    @MeasureTheory.Measure.map (SrfWord F α lam ℓ) (Fin ℓ → F[X] ⧸ Ideal.span {Λ}) ⊤ ⊤
        (srfErrModel1QuotMap hα lam Λ) (@MeasureTheory.Measure.uniformOfFinset _ ⊤ hfin₁.toFinset) =
      @MeasureTheory.Measure.uniformOfFinset _ ⊤ hfin_cop.toFinset := by
  refine bijOn_map_uniformOfFinset ?_
  simpa only [Set.Finite.coe_toFinset] using bijOn_srfErrModel1QuotMap hℓ hα lam hΛm hΛd

end ErrorModel1

/-! ### 2. Error Model 2 (`ERR_{≤ Λ_m}`) -/

section ErrorModel2

variable {F ι : Type*} [Field F]

/-- Error Model 2 (`\ERRd`, `main.tex:722-727`): error words `E` whose columns vanish outside
roots of `Λ_m` and satisfy `λ_j - ν_{α_j}(Λ_m) ≤ ν_{α_j}(E_j)` at every root `α_j` of `Λ_m`. -/
def srfErrModel2Set {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (Λ_m : F[X]) : Set (SrfWord F α lam ℓ) :=
  {E | ∀ j : ι, (¬ (X - C (α j) ∣ Λ_m) → E j = 0) ∧ (X - C (α j) ∣ Λ_m →
    lam j - Λ_m.rootMultiplicity (α j) ≤ Polynomial.vecTruncVal hℓ (α j) (lam j) (E j))}

/-- Definitional expansion of `srfErrModel2Set`. -/
theorem srfErrModel2Set_def {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (Λ_m : F[X]) : srfErrModel2Set hℓ α lam Λ_m = {E | ∀ j : ι,
      (¬ (X - C (α j) ∣ Λ_m) → E j = 0) ∧ (X - C (α j) ∣ Λ_m → lam j - Λ_m.rootMultiplicity (α j)
        ≤ Polynomial.vecTruncVal hℓ (α j) (lam j) (E j))} := by rfl

/-- Membership characterization for `srfErrModel2Set`. -/
@[simp, grind =]
theorem mem_srfErrModel2Set_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (Λ_m : F[X]) (E : SrfWord F α lam ℓ) : E ∈ srfErrModel2Set hℓ α lam Λ_m ↔ ∀ j : ι,
      (¬ (X - C (α j) ∣ Λ_m) → E j = 0) ∧ (X - C (α j) ∣ Λ_m → lam j - Λ_m.rootMultiplicity (α j)
        ≤ Polynomial.vecTruncVal hℓ (α j) (lam j) (E j)) := by rfl

/-- The zero word always belongs to `srfErrModel2Set hℓ α lam Λ_m`. -/
theorem zero_mem_srfErrModel2Set {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (Λ_m : F[X]) : (0 : SrfWord F α lam ℓ) ∈ srfErrModel2Set hℓ α lam Λ_m := by
  rw [mem_srfErrModel2Set_iff]; refine fun j ↦ ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
  change lam j - Λ_m.rootMultiplicity (α j) ≤ Polynomial.vecTruncVal hℓ (α j) (lam j) 0
  rw [Polynomial.vecTruncVal_zero]; exact Nat.sub_le _ _

/-- `srfErrModel2Set hℓ α lam Λ_m` is nonempty. -/
theorem srfErrModel2Set_nonempty {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (Λ_m : F[X]) : (srfErrModel2Set hℓ α lam Λ_m).Nonempty :=
  ⟨0, zero_mem_srfErrModel2Set hℓ α lam Λ_m⟩

/-- Over a finite field `F`, `srfErrModel2Set hℓ α lam Λ_m` is finite. -/
theorem srfErrModel2Set_finite [Finite ι] [Finite F] {ℓ : ℕ} (_hℓ : 0 < ℓ) (α : ι → F)
    (lam : ι → ℕ) (Λ_m : F[X]) : (srfErrModel2Set _hℓ α lam Λ_m).Finite := by
  have := Fintype.ofFinite ι
  have := finite_srfWord α lam ℓ; exact Set.toFinite _

/-- Exact cardinality
`(srfErrModel2Set hℓ α lam Λ_m).ncard = Fintype.card F ^ (ℓ * Λ_m.natDegree)`. -/
theorem ncard_srfErrModel2Set [Fintype ι] [Fintype F] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {Λ_m : F[X]} (hΛm : Λ_m.Monic)
    (hΛmd : Λ_m ∣ nodalModulus α lam) :
    (srfErrModel2Set hℓ α lam Λ_m).ncard = Fintype.card F ^ (ℓ * Λ_m.natDegree) := by
  classical
  let r : ι → ℕ := fun j ↦ Λ_m.rootMultiplicity (α j)
  have hr_le := rootMultiplicity_le_of_dvd_nodal hα hΛmd
  have hΛ_deg : Λ_m.natDegree = ∑ j : ι, r j := by
    conv_lhs =>
      rw [eq_splitPoly_rootMultiplicity_of_dvd_nodal hα hΛm hΛmd, Polynomial.natDegree_splitPoly]
  let S : (j : ι) → Set (F[X] ⧸ Ideal.span {(X - C (α j)) ^ lam j}) := fun j ↦
    {x | lam j - r j ≤ Polynomial.quotTruncVal (α j) (lam j) x}
  have hset_eq : srfErrModel2Set hℓ α lam Λ_m =
      Set.pi Set.univ fun j : ι ↦ Set.pi Set.univ fun _ : Fin ℓ ↦ S j := by
    ext E; simp only [mem_srfErrModel2Set_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_ofPred_eq, S]
    refine forall_congr' fun j ↦ ⟨fun hj i ↦ ?_, fun hj ↦ ⟨fun hndvd ↦ ?_,
        fun _ ↦ (Polynomial.le_vecTruncVal_iff _ _ _ _ _).mpr hj⟩⟩
    · by_cases hdvd : X - C (α j) ∣ Λ_m
      · exact (Polynomial.le_vecTruncVal_iff hℓ (α j) (lam j - r j) (lam j) (E j)).mp
          (hj.2 hdvd) i
      · rw [hj.1 hdvd, Pi.zero_apply, Polynomial.quotTruncVal_zero]; exact Nat.sub_le _ _
    · have hr0 : r j = 0 := rootMultiplicity_eq_zero_of_not_X_sub_C_dvd Λ_m (α j) hndvd
      have hvec : Polynomial.vecTruncVal hℓ (α j) (lam j) (E j) = lam j := by
        refine le_antisymm (Polynomial.vecTruncVal_le hℓ (α j) (lam j) (E j)) ?_
        rw [Polynomial.le_vecTruncVal_iff]; exact fun i ↦ by simpa [hr0] using hj i
      exact (Polynomial.vecTruncVal_eq_self_iff hℓ (α j) (lam j) (E j)).mp hvec
  have hS_card (j : ι) : (S j).ncard = Fintype.card F ^ r j := by
    let m : F[X] := (X - C (α j)) ^ lam j; let m₁ : F[X] := (X - C (α j)) ^ (lam j - r j)
    let m₂ : F[X] := (X - C (α j)) ^ r j
    have hm_ne : m ≠ 0 := ((monic_X_sub_C (α j)).pow (lam j)).ne_zero
    have hm₁_ne : m₁ ≠ 0 := ((monic_X_sub_C (α j)).pow (lam j - r j)).ne_zero
    have hm₂_ne : m₂ ≠ 0 := ((monic_X_sub_C (α j)).pow (r j)).ne_zero
    have hm_eq : m = m₁ * m₂ := by dsimp [m, m₁, m₂]; rw [← pow_add, Nat.sub_add_cancel (hr_le j)]
    let e : S j ≃ (F[X] ⧸ Ideal.span {m₂}) :=
      { toFun := fun x ↦ Ideal.Quotient.mk (Ideal.span {m₂}) (Polynomial.quotRem m x.1 / m₁)
        invFun := fun y ↦ ⟨Ideal.Quotient.mk (Ideal.span {m}) (m₁ * Polynomial.quotRem m₂ y), by
          change lam j - r j ≤ Polynomial.quotTruncVal (α j) (lam j) _
          rw [Polynomial.quotTruncVal_mk, Polynomial.le_truncVal_iff]
          exact ⟨Nat.sub_le _ _, dvd_mul_right m₁ _⟩⟩
        left_inv := fun x ↦ Subtype.ext <| by
          dsimp only
          have hx : m₁ ∣ Polynomial.quotRem m x.1 := by
            have h := x.2; change lam j - r j ≤ Polynomial.quotTruncVal (α j) (lam j) x.1 at h
            rwa [← Polynomial.mk_quotRem m x.1, Polynomial.quotTruncVal_mk,
              Polynomial.le_truncVal_iff_of_le (α j) (Nat.sub_le _ _)] at h
          have hdm : m₁ * (Polynomial.quotRem m x.1 / m₁ % m₂) = Polynomial.quotRem m x.1 % m := by
            conv_rhs => rhs; rw [hm_eq]
            rw [← mul_mod_mul_left, EuclideanDomain.mul_div_cancel' hm₁_ne hx]
          rw [Polynomial.quotRem_mk, hdm,
            (mod_eq_self_iff hm_ne).mpr (Polynomial.degree_quotRem_lt hm_ne x.1),
            Polynomial.mk_quotRem]
        right_inv := fun y ↦ by
          dsimp only; rw [Polynomial.quotRem_mk, hm_eq, mul_mod_mul_left,
            (mod_eq_self_iff hm₂_ne).mpr (Polynomial.degree_quotRem_lt hm₂_ne y),
            mul_div_cancel_left₀ _ hm₁_ne, Polynomial.mk_quotRem] }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Polynomial.natCard_polyQuot hm₂_ne]; simp [m₂]
  have hcol_card (j : ι) : (Set.pi Set.univ fun _ : Fin ℓ ↦ S j).ncard =
      (Fintype.card F ^ r j) ^ ℓ := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi fun _ : Fin ℓ ↦ S j),
      Nat.card_fun, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin, hS_card j]
  rw [hset_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.Set.univPi fun j : ι ↦ Set.pi Set.univ fun _ : Fin ℓ ↦ S j),
    Nat.card_pi]
  simp only [Nat.card_coe_set_eq, hcol_card, ← pow_mul, mul_comm _ ℓ]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hΛ_deg]

/-- Partition of `srfErrModel2Set hℓ α lam Λ_m` into Error Model 1 sets
(`main.tex:729-730, 1207`). -/
theorem srfErrModel2Set_eq_biUnion [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {Λ_m : F[X]} (hΛm : Λ_m.Monic)
    (hΛmd : Λ_m ∣ nodalModulus α lam) :
    srfErrModel2Set hℓ α lam Λ_m =
      ⋃ Λ ∈ (Polynomial.finite_monicDvd hΛm.ne_zero).toFinset, srfErrModel1Set hℓ α lam Λ := by
  ext E; simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun hE ↦ ?_, fun ⟨Λ, ⟨_, hΛ_d⟩, hE⟩ ↦ ?_⟩
  · refine ⟨srfErrorLocator hℓ α lam E 0, ⟨monic_srfErrorLocator hℓ α lam E 0, ?_⟩,
      (mem_srfErrModel1Set_iff_srfErrorLocator_eq hℓ hα lam
        (monic_srfErrorLocator hℓ α lam E 0) (srfErrorLocator_dvd_nodal hℓ α lam E 0) E).mpr rfl⟩
    rw [show srfErrorLocator hℓ α lam E 0 =
        Polynomial.splitPoly α (fun j ↦ lam j - srfErrorVal hℓ α lam E 0 j) by
      rw [srfErrorLocator_def, Polynomial.splitPoly_def]]
    conv_rhs => rw [eq_splitPoly_rootMultiplicity_of_dvd_nodal hα hΛm hΛmd]
    rw [Polynomial.splitPoly_dvd_splitPoly_iff hα]; intro j
    rw [show srfErrorVal hℓ α lam E 0 j = Polynomial.vecTruncVal hℓ (α j) (lam j) (E j) by
      simp [srfErrorVal_def]]
    rw [mem_srfErrModel2Set_iff] at hE
    by_cases hdvd : X - C (α j) ∣ Λ_m
    · have := (hE j).2 hdvd; have := rootMultiplicity_le_of_dvd_nodal hα hΛmd j; omega
    · rw [(hE j).1 hdvd, Polynomial.vecTruncVal_zero, Nat.sub_self]; exact Nat.zero_le _
  · rw [mem_srfErrModel1Set_iff] at hE; rw [mem_srfErrModel2Set_iff]; intro j
    refine ⟨fun hndvd ↦ (hE j).1 fun hd ↦ hndvd (hd.trans hΛ_d), fun _ ↦ ?_⟩
    by_cases hdvdΛ : X - C (α j) ∣ Λ
    · rw [(hE j).2 hdvdΛ]
      have := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hΛm.ne_zero hΛ_d (α j); omega
    · rw [(hE j).1 hdvdΛ, Polynomial.vecTruncVal_zero]; exact Nat.sub_le _ _

/-- Error Model 1 level sets for distinct monic divisors of `nodalModulus α lam` are disjoint. -/
theorem disjoint_srfErrModel1Set [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {Λ₁ Λ₂ : F[X]}
    (hΛ₁m : Λ₁.Monic) (hΛ₁d : Λ₁ ∣ nodalModulus α lam)
    (hΛ₂m : Λ₂.Monic) (hΛ₂d : Λ₂ ∣ nodalModulus α lam) (hne : Λ₁ ≠ Λ₂) :
    Disjoint (srfErrModel1Set hℓ α lam Λ₁) (srfErrModel1Set hℓ α lam Λ₂) := by
  rw [Set.disjoint_left]; intro E hE₁ hE₂
  rw [mem_srfErrModel1Set_iff_srfErrorLocator_eq hℓ hα lam hΛ₁m hΛ₁d] at hE₁
  rw [mem_srfErrModel1Set_iff_srfErrorLocator_eq hℓ hα lam hΛ₂m hΛ₂d] at hE₂
  exact hne (hE₁.symm.trans hE₂)

end ErrorModel2

end Papers.arxiv_2508_05284
