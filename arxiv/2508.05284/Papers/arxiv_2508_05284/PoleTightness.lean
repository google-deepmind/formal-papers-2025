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

public import Papers.arxiv_2508_05284.PoleAmbient
public import Papers.arxiv_2508_05284.PoleMinDist
public import PaperLib.InformationTheory.Coding.RationalFunction.PolynomialQuotient

import Papers.arxiv_2508_05284.Defs

/-!
# Minimum-Distance Tightness and Uniform-Multiplicity Corollary for SRF Codes with Poles

This module formalizes the subset-sum threshold constraint (`Constraint 4.11`), tightness
construction (`Lemma 4.12`), unit-multiplicity remark (`Remark 4.13`), non-uniform non-vacuity
witness (`subsetSumThresholdPoles_nondegenerate_witness`), and uniform-multiplicity corollary
(`Corollary 4.14`) counterexample and sharp repair for simultaneous rational function codes with
poles over a field `F` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_05284.SubsetSumThresholdPoles`,
  `Papers.arxiv_2508_05284.subsetSumThresholdPoles_of_lam_eq_one`,
  `Papers.arxiv_2508_05284.subsetSumThresholdPoles_nondegenerate_witness`,
  `Papers.arxiv_2508_05284.exists_ne_zero_ne_one_of_two_lt_card`,
  `Papers.arxiv_2508_05284.exists_srfPoleCode_poleDist_eq`,
  `Papers.arxiv_2508_05284.corollary_unrepaired_counterexample`,
  `Papers.arxiv_2508_05284.subsetSumThresholdPoles_of_uniform`.

## Source correspondence

* `arXiv:2508.05284v1` (`main.tex`, lines 1899–1982):
  - Constraint 4.11 (lines 1899–1908), Lemma 4.12
    (lines 1912–1961), Remark 4.13 (lines 1963–1965):
    `SubsetSumThresholdPoles`, `subsetSumThresholdPoles_of_lam_eq_one`,
    `exists_srfPoleCode_poleDist_eq`.
  - Corollary 4.14 (lines 1967–1981): `corollary_unrepaired_counterexample`,
    `subsetSumThresholdPoles_of_uniform`.

## Formalization notes

* Uniform-multiplicity Corollary 4.14 (`main.tex` lines 1967–1981): `0 < λ < min(d_f, d_g)` and
  `L ≥ d_f + d_g - 1` alone do not guarantee `SubsetSumThresholdPoles` when both remainders
  `(d_f - 1) % k` and `(d_g - 1) % k` are nonzero (counterexample `ι = Fin 3, k = 3, d_f = d_g = 5`
  in `corollary_unrepaired_counterexample`); adding the sharp condition `(d_f - 1) / k +
  (d_g - 1) / k + 2 ≤ Fintype.card ι` repairs the corollary (`subsetSumThresholdPoles_of_uniform`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05284

open Polynomial

section PrivateHelpers

private abbrev qmk {F : Type*} [Field F] (a : F) (k : ℕ) :
    F[X] →+* F[X] ⧸ Ideal.span {(X - C a) ^ k} :=
  Ideal.Quotient.mk (Ideal.span {(X - C a) ^ k})

private lemma not_X_sub_C_dvd_div_rootMultiplicity {F : Type*} [Field F]
    {g : F[X]} (hg : g ≠ 0) (a : F) : ¬ (X - C a ∣ g / (X - C a) ^ g.rootMultiplicity a) :=
  fun hdvd ↦ by
    have hmul : (X - C a) ^ g.rootMultiplicity a * (g / (X - C a) ^ g.rootMultiplicity a) = g :=
      EuclideanDomain.mul_div_cancel' ((monic_X_sub_C a).pow _).ne_zero
        (pow_rootMultiplicity_dvd g a)
    have hle := (le_rootMultiplicity_iff hg).mpr
      (by rw [pow_succ, ← hmul]; exact mul_dvd_mul_left _ hdvd)
    omega

private lemma isUnit_mk_of_not_X_sub_C_dvd {F : Type*} [Field F]
    (a : F) {p : F[X]} (hp : ¬ (X - C a ∣ p)) (k : ℕ) : IsUnit (qmk a k p) := by
  obtain ⟨u, v, huv⟩ := ((irreducible_X_sub_C a).coprime_iff_not_dvd.mpr hp).pow_left.symm
  have hmk := congrArg (qmk a k) huv
  have hzero : qmk a k ((X - C a) ^ k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_add, map_mul, map_mul, hzero, mul_zero, add_zero, map_one] at hmk
  exact isUnit_iff_exists_inv.mpr ⟨qmk a k u, by rw [mul_comm]; exact hmk⟩

private lemma quotTruncVal_unit_mul {F : Type*} [Field F] (a : F) (k : ℕ)
    {u x : F[X] ⧸ Ideal.span {(X - C a) ^ k}} (hu : IsUnit u) :
    quotTruncVal a k (u * x) = quotTruncVal a k x := by
  apply le_antisymm
  · set m := quotTruncVal a k (u * x)
    have hmul := (le_quotTruncVal_iff a m k (u * x)).mp le_rfl
    refine (le_quotTruncVal_iff a m k x).mpr ⟨hmul.1, ?_⟩
    obtain ⟨y, hy⟩ := hmul.2
    obtain ⟨u_inv, hu_inv⟩ := hu.exists_left_inv
    refine ⟨u_inv * y, ?_⟩
    calc x = (u_inv * u) * x := by rw [hu_inv, one_mul]
      _ = u_inv * (u * x) := by ring
      _ = qmk a k ((X - C a) ^ m) * (u_inv * y) := by rw [hy]; ring
  · set m := quotTruncVal a k x
    have hx := (le_quotTruncVal_iff a m k x).mp le_rfl
    refine (le_quotTruncVal_iff a m k (u * x)).mpr ⟨hx.1, ?_⟩
    obtain ⟨y, hy⟩ := hx.2
    refine ⟨u * y, ?_⟩
    calc u * x = u * (qmk a k ((X - C a) ^ m) * y) := by rw [hy]
      _ = qmk a k ((X - C a) ^ m) * (u * y) := by ring

private lemma exists_disjoint_subsets_card_eq {ι : Type*} [Fintype ι]
    {a b : ℕ} (hab : a + b ≤ Fintype.card ι) :
    ∃ S₀ S_inf : Finset ι, Disjoint S₀ S_inf ∧ S₀.card = a ∧ S_inf.card = b := by
  classical
  have ha : a ≤ (Finset.univ : Finset ι).card := by rw [Finset.card_univ]; omega
  obtain ⟨S₀, _, hS₀⟩ := Finset.exists_subset_card_eq ha
  have hdiff : b ≤ (Finset.univ \ S₀).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS₀]; omega
  obtain ⟨S_inf, hS_inf_sub, hS_inf⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨S₀, S_inf, Finset.disjoint_left.mpr fun j hj₀ hj₁ ↦ ?_, hS₀, hS_inf⟩
  exact (Finset.mem_sdiff.mp (hS_inf_sub hj₁)).2 hj₀

private lemma X_sub_C_dvd_X_sub_C_iff {F : Type*} [Field F] {a b : F} :
    X - C a ∣ X - C b ↔ a = b := by
  rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero, eq_comm]

private lemma not_X_sub_C_dvd_prod_pow {F ι : Type*} [Field F] {α : ι → F}
    (hα : Function.Injective α) (e : ι → ℕ) {S : Finset ι} {j : ι} (hj : j ∉ S) :
    ¬ (X - C (α j) ∣ ∏ k ∈ S, (X - C (α k)) ^ e k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty]
      exact mt isUnit_of_dvd_one (irreducible_X_sub_C (α j)).not_isUnit
  | insert a S ha ih =>
      rw [Finset.mem_insert, not_or] at hj
      rw [Finset.prod_insert ha]
      intro hdvd
      rcases (irreducible_X_sub_C (α j)).prime.dvd_mul.mp hdvd with h1 | h2
      · exact hj.1 (hα (X_sub_C_dvd_X_sub_C_iff.mp
          ((irreducible_X_sub_C (α j)).prime.dvd_of_dvd_pow h1)))
      · exact ih hj.2 h2

private lemma isCoprime_X_sub_C_pow_of_ne {F : Type*} [Field F] {a b : F} (hab : a ≠ b)
    (m n : ℕ) : IsCoprime ((X - C a) ^ m) ((X - C b) ^ n) :=
  ((irreducible_X_sub_C a).coprime_iff_not_dvd.mpr fun h ↦
    hab (X_sub_C_dvd_X_sub_C_iff.mp h)).pow_left.pow_right

private lemma natDegree_factor_prod {F ι : Type*} [Field F] (α : ι → F) (lam : ι → ℕ)
    (a : ι) (S : Finset ι) (δ : ℕ) :
    ((X - C (α a)) ^ δ * ∏ k ∈ S, (X - C (α k)) ^ lam k).natDegree = δ + ∑ k ∈ S, lam k := by
  rw [natDegree_mul ((monic_X_sub_C (α a)).pow _).ne_zero
      (monic_prod_of_monic _ _ fun k _ ↦ (monic_X_sub_C (α k)).pow _).ne_zero,
    natDegree_pow, natDegree_X_sub_C, mul_one,
    natDegree_prod_of_monic _ _ fun k _ ↦ (monic_X_sub_C (α k)).pow _]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one]

private lemma rootMultiplicity_factor_prod {F ι : Type*} [Field F] {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {a : ι} {S : Finset ι} (ha : a ∉ S) (δ : ℕ) :
    ((X - C (α a)) ^ δ * ∏ k ∈ S, (X - C (α k)) ^ lam k).rootMultiplicity (α a) = δ := by
  have hP_ne : (∏ k ∈ S, (X - C (α k)) ^ lam k) ≠ 0 :=
    (monic_prod_of_monic _ _ fun k _ ↦ (monic_X_sub_C (α k)).pow _).ne_zero
  rw [rootMultiplicity_mul (mul_ne_zero ((monic_X_sub_C (α a)).pow _).ne_zero hP_ne),
    rootMultiplicity_X_sub_C_pow,
    rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr (not_X_sub_C_dvd_prod_pow hα lam ha)),
    add_zero]

private lemma not_X_sub_C_dvd_factor_prod {F ι : Type*} [Field F] {α : ι → F}
    (hα : Function.Injective α) (lam : ι → ℕ) {a j : ι} {S : Finset ι}
    (hne : j ≠ a) (hj : j ∉ S) (δ : ℕ) :
    ¬ (X - C (α j) ∣ (X - C (α a)) ^ δ * ∏ k ∈ S, (X - C (α k)) ^ lam k) := by
  intro hdvd
  rcases (irreducible_X_sub_C (α j)).prime.dvd_mul.mp hdvd with h1 | h2
  · exact hne (hα (X_sub_C_dvd_X_sub_C_iff.mp
      ((irreducible_X_sub_C (α j)).prime.dvd_of_dvd_pow h1)))
  · exact not_X_sub_C_dvd_prod_pow hα lam hj h2

private lemma isReducedTuple_const_of_isCoprime {F : Type*} [Field F] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {f g : F[X]} (hg : g ≠ 0) (hcop : IsCoprime f g) :
    IsReducedTuple (fun _ : Fin ℓ ↦ f) g := by
  rw [isReducedTuple_def]
  refine ⟨hg, fun d hdg hdf ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := hcop
  exact isUnit_of_dvd_one
    (huv ▸ dvd_add (dvd_mul_of_dvd_right (hdf ⟨0, hℓ⟩) u) (dvd_mul_of_dvd_right hdg v))

end PrivateHelpers

/-! ### 1. Subset-Sum Threshold Constraint and Tightness Construction -/

section Tightness

/-- Subset-sum threshold constraint (`Constraint 4.11`) on `(lam, d_f, d_g)` guaranteeing tightness
of the minimum distance bound `L - d_f - d_g + 2` for `srfPoleCode`. -/
structure SubsetSumThresholdPoles {ι : Type*} [Fintype ι] (lam : ι → ℕ) (d_f d_g : ℕ) where
  /-- Subset of evaluation indices saturating the numerator degree `d_f - 1`. -/
  S₀ : Finset ι
  /-- Subset of evaluation indices saturating the denominator degree `d_g - 1`. -/
  SInf : Finset ι
  /-- Residual evaluation index carrying the remainder `δ₀ < lam η` for `d_f - 1`. -/
  η : ι
  /-- Residual evaluation index carrying the remainder `δInf < lam γ` for `d_g - 1`. -/
  γ : ι
  /-- Remainder `0 ≤ δ₀ < lam η` in `d_f - 1 = δ₀ + ∑ j ∈ S₀, lam j`. -/
  δ₀ : ℕ
  /-- Remainder `0 ≤ δInf < lam γ` in `d_g - 1 = δInf + ∑ j ∈ SInf, lam j`. -/
  δInf : ℕ
  disjoint_S : Disjoint S₀ SInf
  η_notMem : η ∉ S₀ ∧ η ∉ SInf
  γ_notMem : γ ∉ S₀ ∧ γ ∉ SInf
  df_eq : d_f - 1 = δ₀ + ∑ j ∈ S₀, lam j
  δ₀_lt : δ₀ < lam η
  dg_eq : d_g - 1 = δInf + ∑ j ∈ SInf, lam j
  δInf_lt : δInf < lam γ
  ne_of_pos : 0 < δ₀ → 0 < δInf → η ≠ γ
  df_pos : 0 < d_f
  dg_pos : 0 < d_g
  sum_le : d_f + d_g ≤ (∑ j : ι, lam j) + 1

/-- **Remark 4.13** (`main.tex` line 1963): when all multiplicities equal `1` and
`d_f + d_g ≤ |ι| + 1` with `0 < d_f, 0 < d_g`, `SubsetSumThresholdPoles` always holds. -/
theorem subsetSumThresholdPoles_of_lam_eq_one {ι : Type*} [Fintype ι] (lam : ι → ℕ)
    (hlam : ∀ j : ι, lam j = 1) {d_f d_g : ℕ} (hdf : 0 < d_f) (hdg : 0 < d_g)
    (hL : d_f + d_g ≤ Fintype.card ι + 1) :
    Nonempty (SubsetSumThresholdPoles lam d_f d_g) := by
  classical
  obtain ⟨S₀, S_inf, hdisj, hS₀, hS_inf⟩ :=
    exists_disjoint_subsets_card_eq (ι := ι) (a := d_f - 1) (b := d_g - 1) (by omega)
  have hpos : 0 < (Finset.univ \ (S₀ ∪ S_inf)).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_union_of_disjoint hdisj, hS₀, hS_inf]
    omega
  obtain ⟨η, hη⟩ := Finset.card_pos.mp hpos
  have hη' : η ∉ S₀ ∧ η ∉ S_inf := by
    simpa [Finset.mem_sdiff, Finset.mem_union, not_or] using hη
  refine ⟨⟨S₀, S_inf, η, η, 0, 0, hdisj, hη', hη', ?_, ?_, ?_, ?_, fun h _ ↦ by omega,
    hdf, hdg, ?_⟩⟩
  · simp [Finset.sum_congr rfl fun j _ ↦ hlam j, hS₀]
  · simp [hlam η]
  · simp [Finset.sum_congr rfl fun j _ ↦ hlam j, hS_inf]
  · simp [hlam η]
  · simpa [Finset.sum_congr rfl fun j _ ↦ hlam j] using hL

/-- Existence of a field element distinct from `0` and `1` whenever `2 < Fintype.card F`. -/
theorem exists_ne_zero_ne_one_of_two_lt_card {F : Type*} [Field F] [Fintype F]
    (hF : 2 < Fintype.card F) : ∃ β : F, β ≠ 0 ∧ β ≠ 1 := by
  classical
  have hpos : 0 < (Finset.univ \ ({0, 1} : Finset F)).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have h2 : ({0, 1} : Finset F).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    omega
  obtain ⟨β, hβ⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hβ
  exact ⟨β, hβ.1, hβ.2⟩

private lemma exists_srfPoleCode_poleDist_eq_of_beta {F ι : Type*} [Field F] [Fintype ι] {ℓ : ℕ}
    (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {d_f d_g : ℕ}
    (hβ : ∃ β : F, β ≠ 0 ∧ β ≠ 1) (hcst : SubsetSumThresholdPoles lam d_f d_g) :
    ∃ w₁ ∈ srfPoleCode α lam ℓ d_f d_g, ∃ w₂ ∈ srfPoleCode α lam ℓ d_f d_g,
      w₁ ≠ w₂ ∧ poleDist hℓ α lam w₁ w₂ = ∑ j : ι, lam j + 2 - d_f - d_g := by
  classical
  obtain ⟨β, hβ0, hβ1⟩ := hβ
  let f₁ : F[X] :=
    (X - C (α hcst.η)) ^ hcst.δ₀ * ∏ j ∈ hcst.S₀, (X - C (α j)) ^ lam j
  let f₂ : F[X] := C β * f₁
  let g : F[X] :=
    (X - C (α hcst.γ)) ^ hcst.δInf * ∏ j ∈ hcst.SInf, (X - C (α j)) ^ lam j
  have hf₁_ne : f₁ ≠ 0 :=
    (((monic_X_sub_C (α hcst.η)).pow _).mul
      (monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow _)).ne_zero
  have hg_ne : g ≠ 0 :=
    (((monic_X_sub_C (α hcst.γ)).pow _).mul
      (monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow _)).ne_zero
  have hf₁_deg : f₁.degree < (d_f : WithBot ℕ) := by
    rw [degree_eq_natDegree hf₁_ne, natDegree_factor_prod, ← hcst.df_eq, Nat.cast_lt]
    have := hcst.df_pos; omega
  have hf₂_deg : f₂.degree < (d_f : WithBot ℕ) := by rwa [degree_C_mul hβ0]
  have hg_deg : g.degree < (d_g : WithBot ℕ) := by
    rw [degree_eq_natDegree hg_ne, natDegree_factor_prod, ← hcst.dg_eq, Nat.cast_lt]
    have := hcst.dg_pos; omega
  have hcop₁ : IsCoprime f₁ g := by
    refine IsCoprime.mul_left ?_ (IsCoprime.prod_left fun j hj ↦ IsCoprime.mul_right ?_ ?_)
    · by_cases h0 : hcst.δ₀ = 0
      · rw [h0, pow_zero]; exact isCoprime_one_left
      · refine IsCoprime.mul_right ?_ (IsCoprime.prod_right fun j hj ↦ ?_)
        · by_cases h1 : hcst.δInf = 0
          · rw [h1, pow_zero]; exact isCoprime_one_right
          · exact isCoprime_X_sub_C_pow_of_ne (hα.ne (hcst.ne_of_pos
              (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h1))) _ _
        · exact isCoprime_X_sub_C_pow_of_ne
            (hα.ne (show hcst.η ≠ j from fun heq ↦ hcst.η_notMem.2 (heq ▸ hj))) _ _
    · exact isCoprime_X_sub_C_pow_of_ne
        (hα.ne (show j ≠ hcst.γ from fun heq ↦ hcst.γ_notMem.1 (heq ▸ hj))) _ _
    · exact IsCoprime.prod_right fun k hk ↦ isCoprime_X_sub_C_pow_of_ne
        (hα.ne (show j ≠ k from fun heq ↦ Finset.disjoint_left.mp hcst.disjoint_S hj (heq ▸ hk)))
        _ _
  have hcop₂ : IsCoprime f₂ g := by
    obtain ⟨u, v, huv⟩ := hcop₁
    refine ⟨C β⁻¹ * u, v, ?_⟩
    dsimp [f₂]
    calc C β⁻¹ * u * (C β * f₁) + v * g
        = (C β⁻¹ * C β) * (u * f₁) + v * g := by ring
      _ = u * f₁ + v * g := by rw [← map_mul, inv_mul_cancel₀ hβ0, map_one, one_mul]
      _ = 1 := huv
  have hred₁ : IsReducedTuple (fun _ : Fin ℓ ↦ f₁) g :=
    isReducedTuple_const_of_isCoprime hℓ hg_ne hcop₁
  have hred₂ : IsReducedTuple (fun _ : Fin ℓ ↦ f₂) g :=
    isReducedTuple_const_of_isCoprime hℓ hg_ne hcop₂
  let w₁ : PoleWord F α lam ℓ := multiPrecEvalWord α lam ℓ (fun _ ↦ f₁) g
  let w₂ : PoleWord F α lam ℓ := multiPrecEvalWord α lam ℓ (fun _ ↦ f₂) g
  have hw₁ : w₁ ∈ srfPoleCode α lam ℓ d_f d_g :=
    (mem_srfPoleCode_iff _ _ _ _ _ _).mpr ⟨fun _ ↦ f₁, g, fun _ ↦ hf₁_deg, hg_deg, hred₁, rfl⟩
  have hw₂ : w₂ ∈ srfPoleCode α lam ℓ d_f d_g :=
    (mem_srfPoleCode_iff _ _ _ _ _ _).mpr ⟨fun _ ↦ f₂, g, fun _ ↦ hf₂_deg, hg_deg, hred₂, rfl⟩
  have hval_formula : ∀ j : ι, poleErrorVal hℓ α lam w₁ w₂ j =
      truncVal (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g * f₁) := by
    intro j
    rw [show w₁ = multiPrecEvalWord α lam ℓ (fun _ ↦ f₁) g from rfl,
      show w₂ = multiPrecEvalWord α lam ℓ (fun _ ↦ f₂) g from rfl,
      multiPrecEvalWord_def, multiPrecEvalWord_def,
      poleErrorVal_mk_of_isReducedPoleRaw hℓ α lam
        (isReducedPoleRaw_multiPrecEval α lam ℓ hred₁)
        (isReducedPoleRaw_multiPrecEval α lam ℓ hred₂)]
    let v := truncVal (α j) (lam j) g
    let gStar := g / (X - C (α j)) ^ g.rootMultiplicity (α j)
    have hu_g : IsUnit (qmk (α j) (lam j) gStar) :=
      isUnit_mk_of_not_X_sub_C_dvd (α j) (not_X_sub_C_dvd_div_rootMultiplicity hg_ne (α j))
        (lam j)
    have hu_β : IsUnit (qmk (α j) (lam j) (C (β - 1))) :=
      (isUnit_C.mpr (sub_ne_zero.mpr hβ1).isUnit).map _
    have hcoord : ∀ i : Fin ℓ,
        quotTruncVal (α j) (lam j)
            (poleRawRelErrorCol α lam (multiPrecEval α lam ℓ (fun _ ↦ f₁) g)
              (multiPrecEval α lam ℓ (fun _ ↦ f₂) g) j i) =
          truncVal (α j) (lam j) ((X - C (α j)) ^ v * f₁) := fun i ↦ by
      have hclear₁ := mk_pow_truncVal_mul_sub_multiPrecLocalEval α lam (fun _ ↦ f₁) hg_ne j i
      have hclear₂ := mk_pow_truncVal_mul_sub_multiPrecLocalEval α lam (fun _ ↦ f₂) hg_ne j i
      rw [mul_sub, sub_eq_zero] at hclear₁ hclear₂
      have hmul : qmk (α j) (lam j) gStar *
          poleRawRelErrorCol α lam (multiPrecEval α lam ℓ (fun _ ↦ f₁) g)
            (multiPrecEval α lam ℓ (fun _ ↦ f₂) g) j i =
          qmk (α j) (lam j) (C (β - 1)) * qmk (α j) (lam j) ((X - C (α j)) ^ v * f₁) := by
        rw [poleRawRelErrorCol_def, multiPrecEval_fst, multiPrecEval_fst,
          multiPrecEval_snd, multiPrecEval_snd, mul_sub]
        have hL : qmk (α j) (lam j) gStar *
            (qmk (α j) (lam j) ((X - C (α j)) ^ v) *
              multiPrecLocalEval α lam (fun _ ↦ f₂) g j i) =
            qmk (α j) (lam j) ((X - C (α j)) ^ v) * qmk (α j) (lam j) f₂ := by
          rw [← mul_assoc, mul_comm (qmk (α j) (lam j) gStar), mul_assoc, hclear₂]
        have hR : qmk (α j) (lam j) gStar *
            (qmk (α j) (lam j) ((X - C (α j)) ^ v) *
              multiPrecLocalEval α lam (fun _ ↦ f₁) g j i) =
            qmk (α j) (lam j) ((X - C (α j)) ^ v) * qmk (α j) (lam j) f₁ := by
          rw [← mul_assoc, mul_comm (qmk (α j) (lam j) gStar), mul_assoc, hclear₁]
        rw [hL, hR]; simp only [f₂, map_sub, map_mul, map_one]; ring
      rw [← quotTruncVal_unit_mul (α j) (lam j) hu_g, hmul,
        quotTruncVal_unit_mul (α j) (lam j) hu_β, quotTruncVal_mk]
    exact le_antisymm
      (hcoord ⟨0, hℓ⟩ ▸ vecTruncVal_le_quotTruncVal hℓ (α j) (lam j) _ ⟨0, hℓ⟩)
      ((le_vecTruncVal_iff hℓ (α j) _ (lam j) _).mpr fun i ↦ (hcoord i).symm.le)
  have hval_S₀ : ∀ j ∈ hcst.S₀, poleErrorVal hℓ α lam w₁ w₂ j = lam j := fun j hj ↦ by
    rw [hval_formula j, truncVal_eq_self_iff]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj) _) _
  have hval_S_inf : ∀ j ∈ hcst.SInf, poleErrorVal hℓ α lam w₁ w₂ j = lam j := fun j hj ↦ by
    have htv_g : truncVal (α j) (lam j) g = lam j :=
      (truncVal_eq_self_iff (α j) (lam j) g).mpr
        (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj) _)
    rw [hval_formula j, htv_g, truncVal_X_sub_C_pow_mul]
    exact min_eq_right (Nat.le_add_right _ _)
  have htv_g_γ : truncVal (α hcst.γ) (lam hcst.γ) g = hcst.δInf := by
    rw [truncVal_of_ne_zero hg_ne, rootMultiplicity_factor_prod hα lam hcst.γ_notMem.2 hcst.δInf,
      min_eq_left hcst.δInf_lt.le]
  have h0_eq : hcst.η = hcst.γ → hcst.δ₀ = 0 ∨ hcst.δInf = 0 := fun hηγ ↦ by
    by_contra h; push Not at h
    exact hcst.ne_of_pos (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2) hηγ
  have hval_η : poleErrorVal hℓ α lam w₁ w₂ hcst.η =
      if hcst.η = hcst.γ then hcst.δ₀ + hcst.δInf else hcst.δ₀ := by
    rw [hval_formula hcst.η, truncVal_X_sub_C_pow_mul, truncVal_of_ne_zero hf₁_ne,
      rootMultiplicity_factor_prod hα lam hcst.η_notMem.1 hcst.δ₀, min_eq_left hcst.δ₀_lt.le]
    split_ifs with hηγ
    · rw [show truncVal (α hcst.η) (lam hcst.η) g = hcst.δInf from hηγ ▸ htv_g_γ]
      rcases h0_eq hηγ with h0 | h0 <;> simp only [h0, zero_add, add_zero]
      · exact min_eq_left (hηγ ▸ hcst.δInf_lt.le)
      · exact min_eq_left hcst.δ₀_lt.le
    · have hg' : truncVal (α hcst.η) (lam hcst.η) g = 0 := by
        rw [truncVal_of_ne_zero hg_ne, rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr
          (not_X_sub_C_dvd_factor_prod hα lam hηγ hcst.η_notMem.2 hcst.δInf)), zero_min]
      rw [hg', zero_add, min_eq_left hcst.δ₀_lt.le]
  have hη_lt : poleErrorVal hℓ α lam w₁ w₂ hcst.η < lam hcst.η := by
    rw [hval_η]; split_ifs with hηγ
    · rcases h0_eq hηγ with h0 | h0
      · simp [h0, hηγ, hcst.δInf_lt]
      · simp [h0, hcst.δ₀_lt]
    · exact hcst.δ₀_lt
  have hne : w₁ ≠ w₂ := fun heq ↦ by
    have hself := poleErrorVal_self hℓ α lam w₁ hcst.η
    rw [← heq] at hη_lt; omega
  have hS₀_sum : ∑ j ∈ hcst.S₀, poleErrorVal hℓ α lam w₁ w₂ j = ∑ j ∈ hcst.S₀, lam j :=
    Finset.sum_congr rfl hval_S₀
  have hS_inf_sum : ∑ j ∈ hcst.SInf, poleErrorVal hℓ α lam w₁ w₂ j =
      ∑ j ∈ hcst.SInf, lam j := Finset.sum_congr rfl hval_S_inf
  have hY_ge : d_f + d_g - 2 ≤ ∑ j : ι, poleErrorVal hℓ α lam w₁ w₂ j := by
    have := hcst.df_eq; have := hcst.dg_eq; have := hcst.df_pos; have := hcst.dg_pos
    by_cases hηγ : hcst.η = hcst.γ
    · have hsum_sub : ∑ j ∈ insert hcst.η (hcst.S₀ ∪ hcst.SInf), poleErrorVal hℓ α lam w₁ w₂ j =
          d_f + d_g - 2 := by
        have hnot : hcst.η ∉ hcst.S₀ ∪ hcst.SInf := by
          simp [Finset.mem_union, hcst.η_notMem.1, hcst.η_notMem.2]
        rw [Finset.sum_insert hnot, Finset.sum_union hcst.disjoint_S, hval_η,
          ite_eq_left_iff.mpr fun h ↦ absurd hηγ h, hS₀_sum, hS_inf_sum]; omega
      exact hsum_sub ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · have hval_γ : poleErrorVal hℓ α lam w₁ w₂ hcst.γ = hcst.δInf := by
        have hf₁' : truncVal (α hcst.γ) (lam hcst.γ) f₁ = 0 := by
          rw [truncVal_of_ne_zero hf₁_ne, rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr
            (not_X_sub_C_dvd_factor_prod hα lam (Ne.symm hηγ) hcst.γ_notMem.1 hcst.δ₀)),
            zero_min]
        rw [hval_formula hcst.γ, htv_g_γ, truncVal_X_sub_C_pow_mul, hf₁', add_zero,
          min_eq_left hcst.δInf_lt.le]
      have hsum_sub : ∑ j ∈ insert hcst.η (insert hcst.γ (hcst.S₀ ∪ hcst.SInf)),
            poleErrorVal hℓ α lam w₁ w₂ j = d_f + d_g - 2 := by
        have hnot_γ : hcst.γ ∉ hcst.S₀ ∪ hcst.SInf := by
          simp [Finset.mem_union, hcst.γ_notMem.1, hcst.γ_notMem.2]
        have hnot_η : hcst.η ∉ insert hcst.γ (hcst.S₀ ∪ hcst.SInf) := by
          simp [Finset.mem_insert, Finset.mem_union, hηγ, hcst.η_notMem.1, hcst.η_notMem.2]
        rw [Finset.sum_insert hnot_η, Finset.sum_insert hnot_γ, Finset.sum_union hcst.disjoint_S,
          hval_η, ite_eq_right_iff.mpr fun h ↦ absurd h hηγ, hval_γ, hS₀_sum, hS_inf_sum]; omega
      exact hsum_sub ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hD_le : poleDist hℓ α lam w₁ w₂ ≤ ∑ j : ι, lam j + 2 - d_f - d_g := by
    have hsum := poleDist_add_natDegree_poleTruthLocator hℓ α lam w₁ w₂
    rw [natDegree_poleTruthLocator] at hsum
    have := hcst.df_pos; have := hcst.dg_pos; have := hcst.sum_le
    omega
  have hD_ge := le_poleDist_add_of_mem_srfPoleCode hℓ hα lam hw₁ hw₂ hne
  exact ⟨w₁, hw₁, w₂, hw₂, hne, by omega⟩

private lemma exists_witness_of_const_pairs {F ι : Type*} [Field F] [Fintype ι] {ℓ : ℕ}
    (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {d_f d_g : ℕ}
    (hdf : 0 < d_f) (hdg : 0 < d_g) (hsum : d_f + d_g ≤ (∑ j : ι, lam j) + 1)
    {f₁ f₂ g₁ g₂ : F[X]} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (hf₁_deg : f₁.degree < (d_f : WithBot ℕ)) (hf₂_deg : f₂.degree < (d_f : WithBot ℕ))
    (hg₁_deg : g₁.degree < (d_g : WithBot ℕ)) (hg₂_deg : g₂.degree < (d_g : WithBot ℕ))
    (hcop₁ : IsCoprime f₁ g₁) (hcop₂ : IsCoprime f₂ g₂) (hne_cross : f₁ * g₂ ≠ f₂ * g₁)
    (hY_ge : d_f + d_g - 2 ≤ ∑ j : ι,
      poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ f₁) g₁)
        (multiPrecEvalWord α lam ℓ (fun _ ↦ f₂) g₂) j) :
    ∃ w₁ ∈ srfPoleCode α lam ℓ d_f d_g, ∃ w₂ ∈ srfPoleCode α lam ℓ d_f d_g,
      w₁ ≠ w₂ ∧ poleDist hℓ α lam w₁ w₂ = ∑ j : ι, lam j + 2 - d_f - d_g := by
  have hred₁ : IsReducedTuple (fun _ : Fin ℓ ↦ f₁) g₁ :=
    isReducedTuple_const_of_isCoprime hℓ hg₁ hcop₁
  have hred₂ : IsReducedTuple (fun _ : Fin ℓ ↦ f₂) g₂ :=
    isReducedTuple_const_of_isCoprime hℓ hg₂ hcop₂
  let w₁ : PoleWord F α lam ℓ := multiPrecEvalWord α lam ℓ (fun _ ↦ f₁) g₁
  let w₂ : PoleWord F α lam ℓ := multiPrecEvalWord α lam ℓ (fun _ ↦ f₂) g₂
  have hw₁ : w₁ ∈ srfPoleCode α lam ℓ d_f d_g :=
    (mem_srfPoleCode_iff _ _ _ _ _ _).mpr ⟨fun _ ↦ f₁, g₁, fun _ ↦ hf₁_deg, hg₁_deg, hred₁, rfl⟩
  have hw₂ : w₂ ∈ srfPoleCode α lam ℓ d_f d_g :=
    (mem_srfPoleCode_iff _ _ _ _ _ _).mpr ⟨fun _ ↦ f₂, g₂, fun _ ↦ hf₂_deg, hg₂_deg, hred₂, rfl⟩
  have hne : w₁ ≠ w₂ := fun heq ↦ by
    have hrep := congrArg PoleWord.rep heq
    rw [rep_multiPrecEvalWord α lam ℓ hred₁, rep_multiPrecEvalWord α lam ℓ hred₂] at hrep
    exact hne_cross (crossMul_eq_of_multiPrecEval_eq hα lam hg₁ hg₂ (fun _ ↦ hf₁_deg)
      (fun _ ↦ hf₂_deg) hg₁_deg hg₂_deg hsum hrep ⟨0, hℓ⟩)
  have hD_le : poleDist hℓ α lam w₁ w₂ ≤ ∑ j : ι, lam j + 2 - d_f - d_g := by
    have hsum_loc := poleDist_add_natDegree_poleTruthLocator hℓ α lam w₁ w₂
    rw [natDegree_poleTruthLocator] at hsum_loc
    have hY_ge' : d_f + d_g - 2 ≤ ∑ j : ι, poleErrorVal hℓ α lam w₁ w₂ j := hY_ge
    omega
  have hD_ge := le_poleDist_add_of_mem_srfPoleCode hℓ hα lam hw₁ hw₂ hne
  exact ⟨w₁, hw₁, w₂, hw₂, hne, by omega⟩

private lemma poleErrorVal_const_same_den {F ι : Type*} [Field F] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α : ι → F) (lam : ι → ℕ) (f₁ f₂ g : F[X]) (hg : g ≠ 0)
    (hred₁ : IsReducedTuple (fun _ : Fin ℓ ↦ f₁) g)
    (hred₂ : IsReducedTuple (fun _ : Fin ℓ ↦ f₂) g) (j : ι) :
    poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ f₁) g)
        (multiPrecEvalWord α lam ℓ (fun _ ↦ f₂) g) j =
      truncVal (α j) (lam j) ((X - C (α j)) ^ truncVal (α j) (lam j) g * (f₂ - f₁)) := by
  rw [multiPrecEvalWord_def, multiPrecEvalWord_def,
    poleErrorVal_mk_of_isReducedPoleRaw hℓ α lam
      (isReducedPoleRaw_multiPrecEval α lam ℓ hred₁)
      (isReducedPoleRaw_multiPrecEval α lam ℓ hred₂)]
  let v := truncVal (α j) (lam j) g
  let gStar := g / (X - C (α j)) ^ g.rootMultiplicity (α j)
  have hu_g : IsUnit (qmk (α j) (lam j) gStar) :=
    isUnit_mk_of_not_X_sub_C_dvd (α j) (not_X_sub_C_dvd_div_rootMultiplicity hg (α j)) (lam j)
  have hcoord : ∀ i : Fin ℓ,
      quotTruncVal (α j) (lam j)
          (poleRawRelErrorCol α lam (multiPrecEval α lam ℓ (fun _ ↦ f₁) g)
            (multiPrecEval α lam ℓ (fun _ ↦ f₂) g) j i) =
        truncVal (α j) (lam j) ((X - C (α j)) ^ v * (f₂ - f₁)) := fun i ↦ by
    have hclear₁ := mk_pow_truncVal_mul_sub_multiPrecLocalEval α lam (fun _ ↦ f₁) hg j i
    have hclear₂ := mk_pow_truncVal_mul_sub_multiPrecLocalEval α lam (fun _ ↦ f₂) hg j i
    rw [mul_sub, sub_eq_zero] at hclear₁ hclear₂
    have hmul : qmk (α j) (lam j) gStar *
        poleRawRelErrorCol α lam (multiPrecEval α lam ℓ (fun _ ↦ f₁) g)
          (multiPrecEval α lam ℓ (fun _ ↦ f₂) g) j i =
        qmk (α j) (lam j) ((X - C (α j)) ^ v * (f₂ - f₁)) := by
      rw [poleRawRelErrorCol_def, multiPrecEval_fst, multiPrecEval_fst,
        multiPrecEval_snd, multiPrecEval_snd, mul_sub]
      have hL : qmk (α j) (lam j) gStar *
          (qmk (α j) (lam j) ((X - C (α j)) ^ v) *
            multiPrecLocalEval α lam (fun _ ↦ f₂) g j i) =
          qmk (α j) (lam j) ((X - C (α j)) ^ v) * qmk (α j) (lam j) f₂ := by
        rw [← mul_assoc, mul_comm (qmk (α j) (lam j) gStar), mul_assoc, hclear₂]
      have hR : qmk (α j) (lam j) gStar *
          (qmk (α j) (lam j) ((X - C (α j)) ^ v) *
            multiPrecLocalEval α lam (fun _ ↦ f₁) g j i) =
          qmk (α j) (lam j) ((X - C (α j)) ^ v) * qmk (α j) (lam j) f₁ := by
        rw [← mul_assoc, mul_comm (qmk (α j) (lam j) gStar), mul_assoc, hclear₁]
      rw [hL, hR]; simp only [map_mul, map_sub]; ring
    rw [← quotTruncVal_unit_mul (α j) (lam j) hu_g, hmul, quotTruncVal_mk]
  exact le_antisymm
    (hcoord ⟨0, hℓ⟩ ▸ vecTruncVal_le_quotTruncVal hℓ (α j) (lam j) _ ⟨0, hℓ⟩)
    ((le_vecTruncVal_iff hℓ (α j) _ (lam j) _).mpr fun i ↦ (hcoord i).symm.le)

private lemma poleErrorVal_const_same_num_one_add {F ι : Type*} [Field F] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α : ι → F) (lam : ι → ℕ) (f p : F[X]) (hp_ne : 1 + p ≠ 0)
    (hred₁ : IsReducedTuple (fun _ : Fin ℓ ↦ f) 1)
    (hred₂ : IsReducedTuple (fun _ : Fin ℓ ↦ f) (1 + p))
    (j : ι) (hj : ¬ (X - C (α j) ∣ 1 + p)) :
    poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ f) 1)
        (multiPrecEvalWord α lam ℓ (fun _ ↦ f) (1 + p)) j =
      truncVal (α j) (lam j) (p * f) := by
  rw [multiPrecEvalWord_def, multiPrecEvalWord_def,
    poleErrorVal_mk_of_isReducedPoleRaw hℓ α lam
      (isReducedPoleRaw_multiPrecEval α lam ℓ hred₁)
      (isReducedPoleRaw_multiPrecEval α lam ℓ hred₂)]
  have hrm1 : (1 : F[X]).rootMultiplicity (α j) = 0 := by simp
  have hrm2 : (1 + p).rootMultiplicity (α j) = 0 :=
    rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr hj)
  have htv1 : truncVal (α j) (lam j) 1 = 0 := by
    rw [truncVal_of_ne_zero one_ne_zero, hrm1, zero_min]
  have htv2 : truncVal (α j) (lam j) (1 + p) = 0 := by
    rw [truncVal_of_ne_zero hp_ne, hrm2, zero_min]
  have hu2 : IsUnit (qmk (α j) (lam j) (1 + p)) := isUnit_mk_of_not_X_sub_C_dvd (α j) hj (lam j)
  have hcoord : ∀ i : Fin ℓ,
      quotTruncVal (α j) (lam j)
          (poleRawRelErrorCol α lam (multiPrecEval α lam ℓ (fun _ ↦ f) 1)
            (multiPrecEval α lam ℓ (fun _ ↦ f) (1 + p)) j i) =
        truncVal (α j) (lam j) (p * f) := fun i ↦ by
    have hclear₁ := mk_pow_truncVal_mul_sub_multiPrecLocalEval α lam (fun _ ↦ f) one_ne_zero j i
    have hclear₂ := mk_pow_truncVal_mul_sub_multiPrecLocalEval α lam (fun _ ↦ f) hp_ne j i
    rw [htv1, pow_zero, map_one, one_mul, hrm1, pow_zero, EuclideanDomain.div_one, map_one,
      one_mul, sub_eq_zero] at hclear₁
    rw [htv2, pow_zero, map_one, one_mul, hrm2, pow_zero, EuclideanDomain.div_one,
      sub_eq_zero] at hclear₂
    have hmul : qmk (α j) (lam j) (1 + p) *
        poleRawRelErrorCol α lam (multiPrecEval α lam ℓ (fun _ ↦ f) 1)
          (multiPrecEval α lam ℓ (fun _ ↦ f) (1 + p)) j i =
        qmk (α j) (lam j) (-(p * f)) := by
      rw [poleRawRelErrorCol_def, multiPrecEval_fst, multiPrecEval_fst,
        multiPrecEval_snd, multiPrecEval_snd, htv1, htv2, pow_zero, map_one, one_mul, one_mul,
        mul_sub, hclear₂, hclear₁]
      simp only [map_neg, map_mul, map_add, map_one]; ring
    rw [← quotTruncVal_unit_mul (α j) (lam j) hu2, hmul, quotTruncVal_mk, truncVal_neg]
  exact le_antisymm
    (hcoord ⟨0, hℓ⟩ ▸ vecTruncVal_le_quotTruncVal hℓ (α j) (lam j) _ ⟨0, hℓ⟩)
    ((le_vecTruncVal_iff hℓ (α j) _ (lam j) _).mpr fun i ↦ (hcoord i).symm.le)

private lemma natDegree_add_one_eq_of_pos_deg {F : Type*} [Field F] {p : F[X]}
    (hp : 0 < p.natDegree) :
    (1 + p).natDegree = p.natDegree ∧ 1 + p ≠ 0 := by
  have hdeg_lt : (1 : F[X]).degree < p.degree := by
    rw [degree_one, degree_eq_natDegree (fun h0 ↦ by simp [h0] at hp)]
    exact WithBot.coe_pos.mpr hp
  have hdeg : (1 + p).degree = p.degree := by
    rw [add_comm]; exact degree_add_eq_left_of_degree_lt hdeg_lt
  have hne : 1 + p ≠ 0 := fun h0 ↦ by
    rw [h0, degree_zero, degree_eq_natDegree (fun hp0 ↦ by simp [hp0] at hp)] at hdeg
    exact absurd hdeg (by simp)
  exact ⟨by rw [← Nat.cast_inj (R := WithBot ℕ), ← degree_eq_natDegree hne, hdeg,
    degree_eq_natDegree (fun hp0 ↦ by simp [hp0] at hp)], hne⟩

private lemma exists_srfPoleCode_poleDist_eq_of_two {F ι : Type*} [Field F] [Fintype ι] {ℓ : ℕ}
    (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {d_f d_g : ℕ}
    (hnbeta : ¬ ∃ β : F, β ≠ 0 ∧ β ≠ 1) (hcst : SubsetSumThresholdPoles lam d_f d_g) :
    ∃ w₁ ∈ srfPoleCode α lam ℓ d_f d_g, ∃ w₂ ∈ srfPoleCode α lam ℓ d_f d_g,
      w₁ ≠ w₂ ∧ poleDist hℓ α lam w₁ w₂ = ∑ j : ι, lam j + 2 - d_f - d_g := by
  classical
  have hF2 : ∀ x : F, x = 0 ∨ x = 1 := fun x ↦ by
    by_contra h; push Not at h; exact hnbeta ⟨x, h.1, h.2⟩
  have hcard_le : Fintype.card ι ≤ 2 := by
    have himg : Finset.univ.image α ⊆ ({0, 1} : Finset F) := fun x hx ↦ by
      rcases hF2 x with rfl | rfl <;> simp
    rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hα]
    exact (Finset.card_le_card himg).trans ((Finset.card_insert_le _ _).trans (by simp))
  have hdf := hcst.df_pos
  have hdg := hcst.dg_pos
  have hsum := hcst.sum_le
  by_cases hdg1 : d_g = 1
  · let f₂ : F[X] := (X - C (α hcst.η)) ^ hcst.δ₀ * ∏ j ∈ hcst.S₀, (X - C (α j)) ^ lam j
    have hf₂_ne : f₂ ≠ 0 :=
      (((monic_X_sub_C (α hcst.η)).pow _).mul
        (monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow _)).ne_zero
    have hf₂_deg : f₂.degree < (d_f : WithBot ℕ) := by
      rw [degree_eq_natDegree hf₂_ne, natDegree_factor_prod, ← hcst.df_eq, Nat.cast_lt]; omega
    have hred₁ := isReducedTuple_const_of_isCoprime hℓ (f := (0 : F[X])) (g := (1 : F[X]))
      one_ne_zero (isCoprime_zero_left.mpr isUnit_one)
    have hred₂ := isReducedTuple_const_of_isCoprime hℓ (f := f₂) (g := (1 : F[X]))
      one_ne_zero isCoprime_one_right
    have hY_ge : d_f + d_g - 2 ≤ ∑ j : ι,
        poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 0) 1)
          (multiPrecEvalWord α lam ℓ (fun _ ↦ f₂) 1) j := by
      have hval : ∀ j : ι,
          poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 0) 1)
              (multiPrecEvalWord α lam ℓ (fun _ ↦ f₂) 1) j = truncVal (α j) (lam j) f₂ := fun j ↦ by
        have hrm1 : (1 : F[X]).rootMultiplicity (α j) = 0 := by simp
        rw [poleErrorVal_const_same_den hℓ α lam 0 f₂ 1 one_ne_zero hred₁ hred₂ j,
          truncVal_of_ne_zero one_ne_zero, hrm1, Nat.zero_min, pow_zero, one_mul, sub_zero]
      have hsub : ∑ j ∈ insert hcst.η hcst.S₀,
          poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 0) 1)
            (multiPrecEvalWord α lam ℓ (fun _ ↦ f₂) 1) j = d_f + d_g - 2 := by
        rw [Finset.sum_insert hcst.η_notMem.1, hval hcst.η, truncVal_of_ne_zero hf₂_ne,
          rootMultiplicity_factor_prod hα lam hcst.η_notMem.1 hcst.δ₀, min_eq_left hcst.δ₀_lt.le]
        have hS₀_sum : ∑ j ∈ hcst.S₀,
            poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 0) 1)
              (multiPrecEvalWord α lam ℓ (fun _ ↦ f₂) 1) j = ∑ j ∈ hcst.S₀, lam j :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [hval j, truncVal_eq_self_iff]
            exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj) _
        have hsum₀ := hcst.df_eq
        omega
      exact hsub ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact exists_witness_of_const_pairs hℓ hα lam hdf hdg hsum one_ne_zero one_ne_zero
      (by simp) hf₂_deg (by simp [hdg1]) (by simp [hdg1])
      (isCoprime_zero_left.mpr isUnit_one) isCoprime_one_right (by simpa using hf₂_ne.symm) hY_ge
  · have hdg2 : 2 ≤ d_g := by omega
    by_cases hcard1 : ∀ j : ι, j = hcst.η
    · have hS₀_empty : hcst.S₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
        (hcard1 j ▸ hcst.η_notMem.1) hj
      have hS_inf_empty : hcst.SInf = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
        (hcard1 j ▸ hcst.η_notMem.2) hj
      have hηγ : hcst.η = hcst.γ := (hcard1 hcst.γ).symm
      have hdf1 : d_f = 1 := by
        by_contra hdf_ne
        have hδ₀_pos : 0 < hcst.δ₀ := by have := hcst.df_eq; simp [hS₀_empty] at this; omega
        have hδ_inf_pos : 0 < hcst.δInf := by
          have := hcst.dg_eq; simp [hS_inf_empty] at this; omega
        exact hcst.ne_of_pos hδ₀_pos hδ_inf_pos hηγ
      have hB_lt : d_g - 1 < lam hcst.γ := by
        have hB_eq : d_g - 1 = hcst.δInf := by simpa [hS_inf_empty] using hcst.dg_eq
        rw [hB_eq]; exact hcst.δInf_lt
      let p : F[X] := (X - C (α hcst.γ)) ^ (d_g - 1)
      have hp_deg_pos : 0 < p.natDegree := by
        dsimp [p]; rw [natDegree_pow, natDegree_X_sub_C, mul_one]; omega
      obtain ⟨hg₂_deg_eq, hg₂_ne⟩ := natDegree_add_one_eq_of_pos_deg hp_deg_pos
      have hg₂_deg : (1 + p).degree < (d_g : WithBot ℕ) := by
        rw [degree_eq_natDegree hg₂_ne, hg₂_deg_eq, Nat.cast_lt]
        dsimp [p]; rw [natDegree_pow, natDegree_X_sub_C, mul_one]; omega
      have hndvd : ¬ (X - C (α hcst.γ) ∣ 1 + p) := fun h ↦ by
        have hdvd_p : X - C (α hcst.γ) ∣ p := dvd_pow_self _ (by omega)
        exact (irreducible_X_sub_C (α hcst.γ)).not_isUnit (isUnit_of_dvd_one (by
          simpa using dvd_sub h hdvd_p))
      have hred₁ := isReducedTuple_const_of_isCoprime hℓ (f := (1 : F[X])) (g := (1 : F[X]))
        one_ne_zero isCoprime_one_left
      have hred₂ := isReducedTuple_const_of_isCoprime hℓ (f := (1 : F[X])) hg₂_ne isCoprime_one_left
      have hp_ne : p ≠ 0 := ((monic_X_sub_C (α hcst.γ)).pow _).ne_zero
      have hY_ge : d_f + d_g - 2 ≤ ∑ j : ι,
          poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) 1)
            (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) (1 + p)) j := by
        have hγ : poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) 1)
            (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) (1 + p)) hcst.γ = d_g - 1 := by
          rw [poleErrorVal_const_same_num_one_add hℓ α lam 1 p hg₂_ne hred₁ hred₂ hcst.γ hndvd,
            mul_one, truncVal_of_ne_zero hp_ne, rootMultiplicity_X_sub_C_pow, min_eq_left hB_lt.le]
        have hle := Finset.single_le_sum (f := fun j ↦ poleErrorVal hℓ α lam
            (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) 1)
            (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) (1 + p)) j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ hcst.γ)
        omega
      exact exists_witness_of_const_pairs hℓ hα lam hdf hdg hsum one_ne_zero hg₂_ne
        (by simpa using WithBot.coe_pos.mpr hdf) (by simpa using WithBot.coe_pos.mpr hdf)
        (by simpa using WithBot.coe_pos.mpr hdg) hg₂_deg isCoprime_one_left
        isCoprime_one_left (fun h ↦ hp_ne (by linear_combination h)) hY_ge
    · push Not at hcard1
      obtain ⟨j₁, hj₁_ne⟩ := hcard1
      let j₀ := hcst.η
      have hj₀₁ : j₀ ≠ j₁ := hj₁_ne.symm
      have hall : ∀ j : ι, j = j₀ ∨ j = j₁ := fun j ↦ by
        by_contra h; push Not at h
        have hcard3 : 3 ≤ Fintype.card ι := by
          have hsub : ({j₀, j₁, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
          have h3 : ({j₀, j₁, j} : Finset ι).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hj₀₁, h.1.symm]),
              Finset.card_insert_of_notMem (by simp [h.2.symm]), Finset.card_singleton]
          exact h3 ▸ (Finset.card_le_card hsub).trans (by simp)
        omega
      have hL_eq : ∑ j : ι, lam j = lam j₀ + lam j₁ := by
        have huniv : (Finset.univ : Finset ι) = {j₀, j₁} := by
          ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact hall j
        rw [huniv, Finset.sum_pair hj₀₁]
      by_cases hdf1 : d_f = 1
      · have hB_lt : d_g - 1 < lam j₀ + lam j₁ := by
          have hS_inf_sum : ∑ j ∈ hcst.SInf, lam j ≤ ∑ j ∈ Finset.univ.erase hcst.γ, lam j :=
            Finset.sum_le_sum_of_subset fun j hj ↦
              Finset.mem_erase.mpr ⟨fun heq ↦ hcst.γ_notMem.2 (heq ▸ hj), Finset.mem_univ _⟩
          have hrem : ∑ j ∈ Finset.univ.erase hcst.γ, lam j + lam hcst.γ = lam j₀ + lam j₁ := by
            rw [Finset.sum_erase_add _ _ (Finset.mem_univ _), hL_eq]
          have := hcst.dg_eq; have := hcst.δInf_lt; omega
        let B := d_g - 1
        let b₀ := min B (lam j₀)
        let b₁ := B - b₀
        have hb₀ : b₀ ≤ lam j₀ := min_le_right _ _
        have hb₁ : b₁ ≤ lam j₁ := by dsimp [b₀, b₁]; omega
        have hB_pos : 0 < B := by dsimp [B]; omega
        let p : F[X] := (X - C (α j₀)) ^ b₀ * (X - C (α j₁)) ^ b₁
        have hp_ne : p ≠ 0 := mul_ne_zero ((monic_X_sub_C _).pow _).ne_zero
          ((monic_X_sub_C _).pow _).ne_zero
        have hp_deg : p.natDegree = B := by
          dsimp [p]; rw [natDegree_mul ((monic_X_sub_C _).pow _).ne_zero
            ((monic_X_sub_C _).pow _).ne_zero, natDegree_pow, natDegree_X_sub_C, natDegree_pow,
            natDegree_X_sub_C]; dsimp [b₀, b₁]; omega
        obtain ⟨hg₂_deg_eq, hg₂_ne⟩ := natDegree_add_one_eq_of_pos_deg (hp_deg ▸ hB_pos)
        have hg₂_deg : (1 + p).degree < (d_g : WithBot ℕ) := by
          rw [degree_eq_natDegree hg₂_ne, hg₂_deg_eq, hp_deg, Nat.cast_lt]; dsimp [B]; omega
        have hred₁ := isReducedTuple_const_of_isCoprime hℓ (f := (1 : F[X])) (g := (1 : F[X]))
          one_ne_zero isCoprime_one_left
        have hred₂ := isReducedTuple_const_of_isCoprime hℓ (f := (1 : F[X])) hg₂_ne
          isCoprime_one_left
        have hndvd₀ : 0 < b₀ → ¬ (X - C (α j₀) ∣ 1 + p) := fun hpos hdvd ↦ by
          have hdvd_p : X - C (α j₀) ∣ p :=
            dvd_mul_of_dvd_left (dvd_pow_self _ hpos.ne') _
          exact (irreducible_X_sub_C (α j₀)).not_isUnit (isUnit_of_dvd_one (by
            simpa using dvd_sub hdvd hdvd_p))
        have hndvd₁ : 0 < b₁ → ¬ (X - C (α j₁) ∣ 1 + p) := fun hpos hdvd ↦ by
          have hdvd_p : X - C (α j₁) ∣ p :=
            dvd_mul_of_dvd_right (dvd_pow_self _ hpos.ne') _
          exact (irreducible_X_sub_C (α j₁)).not_isUnit (isUnit_of_dvd_one (by
            simpa using dvd_sub hdvd hdvd_p))
        have hval_b₀ : b₀ ≤ poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) 1)
            (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) (1 + p)) j₀ := by
          by_cases h0 : b₀ = 0
          · simp [h0]
          · rw [poleErrorVal_const_same_num_one_add hℓ α lam 1 p hg₂_ne hred₁ hred₂ j₀
                (hndvd₀ (Nat.pos_of_ne_zero h0)), mul_one, truncVal_of_ne_zero hp_ne]
            have hrm : p.rootMultiplicity (α j₀) = b₀ := by
              dsimp [p]
              rw [rootMultiplicity_mul hp_ne, rootMultiplicity_X_sub_C_pow,
                rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr fun hdvd ↦
                  hj₀₁ (hα (X_sub_C_dvd_X_sub_C_iff.mp
                    ((irreducible_X_sub_C (α j₀)).prime.dvd_of_dvd_pow hdvd)))), add_zero]
            rw [hrm, min_eq_left hb₀]
        have hval_b₁ : b₁ ≤ poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) 1)
            (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) (1 + p)) j₁ := by
          by_cases h1 : b₁ = 0
          · simp [h1]
          · rw [poleErrorVal_const_same_num_one_add hℓ α lam 1 p hg₂_ne hred₁ hred₂ j₁
                (hndvd₁ (Nat.pos_of_ne_zero h1)), mul_one, truncVal_of_ne_zero hp_ne]
            have hrm : p.rootMultiplicity (α j₁) = b₁ := by
              dsimp [p]
              rw [rootMultiplicity_mul hp_ne, rootMultiplicity_X_sub_C_pow,
                rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr fun hdvd ↦
                  hj₀₁.symm (hα (X_sub_C_dvd_X_sub_C_iff.mp
                    ((irreducible_X_sub_C (α j₁)).prime.dvd_of_dvd_pow hdvd)))), zero_add]
            rw [hrm, min_eq_left hb₁]
        have hY_ge : d_f + d_g - 2 ≤ ∑ j : ι,
            poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) 1)
              (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) (1 + p)) j := by
          have hsum_pair : ∑ j ∈ ({j₀, j₁} : Finset ι),
              poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) 1)
                (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) (1 + p)) j ≤
              ∑ j : ι, poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) 1)
                (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) (1 + p)) j :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          rw [Finset.sum_pair hj₀₁] at hsum_pair
          have : b₀ + b₁ = B := by dsimp [b₀, b₁]; omega
          omega
        exact exists_witness_of_const_pairs hℓ hα lam hdf hdg hsum one_ne_zero hg₂_ne
          (by simpa using WithBot.coe_pos.mpr hdf) (by simpa using WithBot.coe_pos.mpr hdf)
          (by simpa using WithBot.coe_pos.mpr hdg) hg₂_deg isCoprime_one_left
          isCoprime_one_left (fun h ↦ hp_ne (by linear_combination h)) hY_ge
      · have hdf2 : 2 ≤ d_f := by omega
        have hlam₀_pos : 1 ≤ lam j₀ := Nat.zero_lt_of_lt hcst.δ₀_lt
        have hlam₁_pos : 1 ≤ lam j₁ := by
          by_contra h0; have hlam₁0 : lam j₁ = 0 := by omega
          have hγ_eq : hcst.γ = j₀ := by
            rcases hall hcst.γ with h | h
            · exact h
            · have := h ▸ hcst.δInf_lt; omega
          have hS₀_le : ∑ j ∈ hcst.S₀, lam j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rcases hall j with rfl | rfl
            · exact absurd hj hcst.η_notMem.1
            · exact hlam₁0
          have hS_inf_le : ∑ j ∈ hcst.SInf, lam j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rcases hall j with rfl | rfl
            · exact absurd hj hcst.η_notMem.2
            · exact hlam₁0
          have hδ₀_pos : 0 < hcst.δ₀ := by have := hcst.df_eq; omega
          have hδ_inf_pos : 0 < hcst.δInf := by have := hcst.dg_eq; omega
          exact hcst.ne_of_pos hδ₀_pos hδ_inf_pos hγ_eq.symm
        let A := d_f - 1
        let B := d_g - 1
        have hAB_lt : A + B < lam j₀ + lam j₁ := by omega
        have mk_primal : ∀ (a₀ a₁ b₀ b₁ : ℕ), a₀ + a₁ = A → b₀ + b₁ = B →
            a₀ + b₀ ≤ lam j₀ → a₁ + b₁ ≤ lam j₁ → (0 < b₀ → 0 < a₀) → (0 < b₁ → 0 < a₁) →
            ∃ w₁ ∈ srfPoleCode α lam ℓ d_f d_g, ∃ w₂ ∈ srfPoleCode α lam ℓ d_f d_g,
              w₁ ≠ w₂ ∧ poleDist hℓ α lam w₁ w₂ = ∑ j : ι, lam j + 2 - d_f - d_g := by
          intro a₀ a₁ b₀ b₁ ha_sum hb_sum hab₀ hab₁ hba₀ hba₁
          let q : F[X] := (X - C (α j₀)) ^ a₀ * (X - C (α j₁)) ^ a₁
          let g : F[X] := (X - C (α j₀)) ^ b₀ * (X - C (α j₁)) ^ b₁
          have hq_ne : q ≠ 0 := mul_ne_zero ((monic_X_sub_C _).pow _).ne_zero
            ((monic_X_sub_C _).pow _).ne_zero
          have hg_ne : g ≠ 0 := mul_ne_zero ((monic_X_sub_C _).pow _).ne_zero
            ((monic_X_sub_C _).pow _).ne_zero
          have hq_deg : q.natDegree = A := by
            dsimp [q]; rw [natDegree_mul ((monic_X_sub_C _).pow _).ne_zero
              ((monic_X_sub_C _).pow _).ne_zero, natDegree_pow, natDegree_X_sub_C, natDegree_pow,
              natDegree_X_sub_C]; omega
          have hg_deg_nat : g.natDegree = B := by
            dsimp [g]; rw [natDegree_mul ((monic_X_sub_C _).pow _).ne_zero
              ((monic_X_sub_C _).pow _).ne_zero, natDegree_pow, natDegree_X_sub_C, natDegree_pow,
              natDegree_X_sub_C]; omega
          obtain ⟨hf₂_deg_eq, hf₂_ne⟩ :=
            natDegree_add_one_eq_of_pos_deg (by rw [hq_deg]; dsimp [A]; omega)
          have hf₂_deg : (1 + q).degree < (d_f : WithBot ℕ) := by
            rw [degree_eq_natDegree hf₂_ne, hf₂_deg_eq, hq_deg, Nat.cast_lt]; dsimp [A]; omega
          have hg_deg : g.degree < (d_g : WithBot ℕ) := by
            rw [degree_eq_natDegree hg_ne, hg_deg_nat, Nat.cast_lt]; dsimp [B]; omega
          have hcop₂ : IsCoprime (1 + q) g := by
            refine IsCoprime.mul_right ?_ ?_
            · by_cases hb₀ : b₀ = 0
              · rw [hb₀, pow_zero]; exact isCoprime_one_right
              · refine ((irreducible_X_sub_C (α j₀)).coprime_iff_not_dvd.mpr
                  fun hdvd ↦ ?_).symm.pow_right
                have hdvd_q : X - C (α j₀) ∣ q :=
                  dvd_mul_of_dvd_left (dvd_pow_self _ (hba₀ (Nat.pos_of_ne_zero hb₀)).ne') _
                exact (irreducible_X_sub_C (α j₀)).not_isUnit (isUnit_of_dvd_one (by
                  simpa using dvd_sub hdvd hdvd_q))
            · by_cases hb₁ : b₁ = 0
              · rw [hb₁, pow_zero]; exact isCoprime_one_right
              · refine ((irreducible_X_sub_C (α j₁)).coprime_iff_not_dvd.mpr
                  fun hdvd ↦ ?_).symm.pow_right
                have hdvd_q : X - C (α j₁) ∣ q :=
                  dvd_mul_of_dvd_right (dvd_pow_self _ (hba₁ (Nat.pos_of_ne_zero hb₁)).ne') _
                exact (irreducible_X_sub_C (α j₁)).not_isUnit (isUnit_of_dvd_one (by
                  simpa using dvd_sub hdvd hdvd_q))
          have hred₁ := isReducedTuple_const_of_isCoprime hℓ (f := (1 : F[X])) hg_ne
            isCoprime_one_left
          have hred₂ := isReducedTuple_const_of_isCoprime hℓ (f := 1 + q) hg_ne hcop₂
          have hval₀ : poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) g)
              (multiPrecEvalWord α lam ℓ (fun _ ↦ 1 + q) g) j₀ = a₀ + b₀ := by
            rw [poleErrorVal_const_same_den hℓ α lam 1 (1 + q) g hg_ne hred₁ hred₂ j₀,
              show 1 + q - 1 = q by ring, truncVal_X_sub_C_pow_mul, truncVal_of_ne_zero hg_ne,
              truncVal_of_ne_zero hq_ne]
            have hrm_g : g.rootMultiplicity (α j₀) = b₀ := by
              dsimp [g]; rw [rootMultiplicity_mul hg_ne, rootMultiplicity_X_sub_C_pow,
                rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr fun hdvd ↦
                  hj₀₁ (hα (X_sub_C_dvd_X_sub_C_iff.mp
                    ((irreducible_X_sub_C (α j₀)).prime.dvd_of_dvd_pow hdvd)))), add_zero]
            have hrm_q : q.rootMultiplicity (α j₀) = a₀ := by
              dsimp [q]; rw [rootMultiplicity_mul hq_ne, rootMultiplicity_X_sub_C_pow,
                rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr fun hdvd ↦
                  hj₀₁ (hα (X_sub_C_dvd_X_sub_C_iff.mp
                    ((irreducible_X_sub_C (α j₀)).prime.dvd_of_dvd_pow hdvd)))), add_zero]
            rw [hrm_g, hrm_q, min_eq_left (by omega), min_eq_left (by omega),
              min_eq_left (by omega), add_comm b₀ a₀]
          have hval₁ : poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) g)
              (multiPrecEvalWord α lam ℓ (fun _ ↦ 1 + q) g) j₁ = a₁ + b₁ := by
            rw [poleErrorVal_const_same_den hℓ α lam 1 (1 + q) g hg_ne hred₁ hred₂ j₁,
              show 1 + q - 1 = q by ring, truncVal_X_sub_C_pow_mul, truncVal_of_ne_zero hg_ne,
              truncVal_of_ne_zero hq_ne]
            have hrm_g : g.rootMultiplicity (α j₁) = b₁ := by
              dsimp [g]; rw [rootMultiplicity_mul hg_ne, rootMultiplicity_X_sub_C_pow,
                rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr fun hdvd ↦
                  hj₀₁.symm (hα (X_sub_C_dvd_X_sub_C_iff.mp
                    ((irreducible_X_sub_C (α j₁)).prime.dvd_of_dvd_pow hdvd)))), zero_add]
            have hrm_q : q.rootMultiplicity (α j₁) = a₁ := by
              dsimp [q]; rw [rootMultiplicity_mul hq_ne, rootMultiplicity_X_sub_C_pow,
                rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr fun hdvd ↦
                  hj₀₁.symm (hα (X_sub_C_dvd_X_sub_C_iff.mp
                    ((irreducible_X_sub_C (α j₁)).prime.dvd_of_dvd_pow hdvd)))), zero_add]
            rw [hrm_g, hrm_q, min_eq_left (by omega), min_eq_left (by omega),
              min_eq_left (by omega), add_comm b₁ a₁]
          have hY_ge : d_f + d_g - 2 ≤ ∑ j : ι,
              poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) g)
                (multiPrecEvalWord α lam ℓ (fun _ ↦ 1 + q) g) j := by
            have hsum_pair : ∑ j ∈ ({j₀, j₁} : Finset ι),
                poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) g)
                  (multiPrecEvalWord α lam ℓ (fun _ ↦ 1 + q) g) j ≤
                ∑ j : ι, poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ 1) g)
                  (multiPrecEvalWord α lam ℓ (fun _ ↦ 1 + q) g) j :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            rw [Finset.sum_pair hj₀₁, hval₀, hval₁] at hsum_pair
            omega
          exact exists_witness_of_const_pairs hℓ hα lam hdf hdg hsum hg_ne hg_ne
            (by simpa using WithBot.coe_pos.mpr hdf) hf₂_deg hg_deg hg_deg isCoprime_one_left hcop₂
            (fun h ↦ hq_ne (mul_right_cancel₀ hg_ne (by linear_combination -h))) hY_ge
        by_cases hle₀ : A + B ≤ lam j₀
        · exact mk_primal A 0 B 0 rfl rfl hle₀ (by omega) (fun _ ↦ by dsimp [A]; omega)
            (fun h ↦ by omega)
        · by_cases hle₁ : A + B ≤ lam j₁
          · exact mk_primal 0 A 0 B (zero_add A) (zero_add B) (by omega) hle₁ (fun h ↦ by omega)
              (fun _ ↦ by dsimp [A]; omega)
          · by_cases hA2 : 2 ≤ A
            · let a₀ := min (lam j₀) (A - 1)
              let a₁ := A - a₀
              let b₀ := min B (lam j₀ - a₀)
              let b₁ := B - b₀
              exact mk_primal a₀ a₁ b₀ b₁ (by dsimp [a₀, a₁]; omega) (by dsimp [b₀, b₁]; omega)
                (by dsimp [a₀, b₀]; omega) (by dsimp [a₀, a₁, b₀, b₁]; omega)
                (fun _ ↦ by dsimp [a₀]; omega) (fun _ ↦ by dsimp [a₀, a₁]; omega)
            · have hA1 : A = 1 := by omega
              have hB2 : 2 ≤ B := by omega
              let b₀ := min (lam j₀) (B - 1)
              let b₁ := B - b₀
              let a₀ := min A (lam j₀ - b₀)
              let a₁ := A - a₀
              have hb₀_pos : 0 < b₀ := by dsimp [b₀]; omega
              have hb₁_pos : 0 < b₁ := by dsimp [b₀, b₁]; omega
              have hab₀ : a₀ + b₀ ≤ lam j₀ := by dsimp [a₀, b₀]; omega
              have hab₁ : a₁ + b₁ ≤ lam j₁ := by dsimp [a₀, a₁, b₀, b₁]; omega
              let f : F[X] := (X - C (α j₀)) ^ a₀ * (X - C (α j₁)) ^ a₁
              let p : F[X] := (X - C (α j₀)) ^ b₀ * (X - C (α j₁)) ^ b₁
              have hf_ne : f ≠ 0 := mul_ne_zero ((monic_X_sub_C _).pow _).ne_zero
                ((monic_X_sub_C _).pow _).ne_zero
              have hp_ne : p ≠ 0 := mul_ne_zero ((monic_X_sub_C _).pow _).ne_zero
                ((monic_X_sub_C _).pow _).ne_zero
              have hf_deg_nat : f.natDegree = A := by
                dsimp [f]; rw [natDegree_mul ((monic_X_sub_C _).pow _).ne_zero
                  ((monic_X_sub_C _).pow _).ne_zero, natDegree_pow, natDegree_X_sub_C,
                    natDegree_pow,
                  natDegree_X_sub_C]; dsimp [a₀, a₁]; omega
              have hp_deg_nat : p.natDegree = B := by
                dsimp [p]; rw [natDegree_mul ((monic_X_sub_C _).pow _).ne_zero
                  ((monic_X_sub_C _).pow _).ne_zero, natDegree_pow, natDegree_X_sub_C,
                    natDegree_pow,
                  natDegree_X_sub_C]; dsimp [b₀, b₁]; omega
              have hf_deg : f.degree < (d_f : WithBot ℕ) := by
                rw [degree_eq_natDegree hf_ne, hf_deg_nat, Nat.cast_lt]; dsimp [A]; omega
              obtain ⟨hg₂_deg_eq, hg₂_ne⟩ :=
                natDegree_add_one_eq_of_pos_deg (by rw [hp_deg_nat]; omega)
              have hg₂_deg : (1 + p).degree < (d_g : WithBot ℕ) := by
                rw [degree_eq_natDegree hg₂_ne, hg₂_deg_eq, hp_deg_nat,
                  Nat.cast_lt]; dsimp [B]; omega
              have hndvd₀ : ¬ (X - C (α j₀) ∣ 1 + p) := fun hdvd ↦ by
                have hdvd_p : X - C (α j₀) ∣ p :=
                  dvd_mul_of_dvd_left (dvd_pow_self _ hb₀_pos.ne') _
                exact (irreducible_X_sub_C (α j₀)).not_isUnit (isUnit_of_dvd_one (by
                  simpa using dvd_sub hdvd hdvd_p))
              have hndvd₁ : ¬ (X - C (α j₁) ∣ 1 + p) := fun hdvd ↦ by
                have hdvd_p : X - C (α j₁) ∣ p :=
                  dvd_mul_of_dvd_right (dvd_pow_self _ hb₁_pos.ne') _
                exact (irreducible_X_sub_C (α j₁)).not_isUnit (isUnit_of_dvd_one (by
                  simpa using dvd_sub hdvd hdvd_p))
              have hcop₂ : IsCoprime f (1 + p) :=
                IsCoprime.mul_left
                  (((irreducible_X_sub_C (α j₀)).coprime_iff_not_dvd.mpr hndvd₀).pow_left)
                  (((irreducible_X_sub_C (α j₁)).coprime_iff_not_dvd.mpr hndvd₁).pow_left)
              have hred₁ := isReducedTuple_const_of_isCoprime hℓ (f := f) (g := (1 : F[X]))
                one_ne_zero isCoprime_one_right
              have hred₂ := isReducedTuple_const_of_isCoprime hℓ hg₂_ne hcop₂
              have hval₀ : poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ f) 1)
                  (multiPrecEvalWord α lam ℓ (fun _ ↦ f) (1 + p)) j₀ = a₀ + b₀ := by
                rw [poleErrorVal_const_same_num_one_add hℓ α lam f p hg₂_ne hred₁ hred₂ j₀ hndvd₀,
                  truncVal_of_ne_zero (mul_ne_zero hp_ne hf_ne),
                    rootMultiplicity_mul (mul_ne_zero hp_ne hf_ne)]
                have hrm_p : p.rootMultiplicity (α j₀) = b₀ := by
                  dsimp [p]; rw [rootMultiplicity_mul hp_ne, rootMultiplicity_X_sub_C_pow,
                    rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr fun hdvd ↦
                      hj₀₁ (hα (X_sub_C_dvd_X_sub_C_iff.mp
                        ((irreducible_X_sub_C (α j₀)).prime.dvd_of_dvd_pow hdvd)))), add_zero]
                have hrm_f : f.rootMultiplicity (α j₀) = a₀ := by
                  dsimp [f]; rw [rootMultiplicity_mul hf_ne, rootMultiplicity_X_sub_C_pow,
                    rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr fun hdvd ↦
                      hj₀₁ (hα (X_sub_C_dvd_X_sub_C_iff.mp
                        ((irreducible_X_sub_C (α j₀)).prime.dvd_of_dvd_pow hdvd)))), add_zero]
                rw [hrm_p, hrm_f, add_comm b₀ a₀, min_eq_left hab₀]
              have hval₁ : poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ f) 1)
                  (multiPrecEvalWord α lam ℓ (fun _ ↦ f) (1 + p)) j₁ = a₁ + b₁ := by
                rw [poleErrorVal_const_same_num_one_add hℓ α lam f p hg₂_ne hred₁ hred₂ j₁ hndvd₁,
                  truncVal_of_ne_zero (mul_ne_zero hp_ne hf_ne),
                    rootMultiplicity_mul (mul_ne_zero hp_ne hf_ne)]
                have hrm_p : p.rootMultiplicity (α j₁) = b₁ := by
                  dsimp [p]; rw [rootMultiplicity_mul hp_ne, rootMultiplicity_X_sub_C_pow,
                    rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr fun hdvd ↦
                      hj₀₁.symm (hα (X_sub_C_dvd_X_sub_C_iff.mp
                        ((irreducible_X_sub_C (α j₁)).prime.dvd_of_dvd_pow hdvd)))), zero_add]
                have hrm_f : f.rootMultiplicity (α j₁) = a₁ := by
                  dsimp [f]; rw [rootMultiplicity_mul hf_ne, rootMultiplicity_X_sub_C_pow,
                    rootMultiplicity_eq_zero (mt dvd_iff_isRoot.mpr fun hdvd ↦
                      hj₀₁.symm (hα (X_sub_C_dvd_X_sub_C_iff.mp
                        ((irreducible_X_sub_C (α j₁)).prime.dvd_of_dvd_pow hdvd)))), zero_add]
                rw [hrm_p, hrm_f, add_comm b₁ a₁, min_eq_left hab₁]
              have hY_ge : d_f + d_g - 2 ≤ ∑ j : ι,
                  poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ f) 1)
                    (multiPrecEvalWord α lam ℓ (fun _ ↦ f) (1 + p)) j := by
                have hsum_pair : ∑ j ∈ ({j₀, j₁} : Finset ι),
                    poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ f) 1)
                      (multiPrecEvalWord α lam ℓ (fun _ ↦ f) (1 + p)) j ≤
                    ∑ j : ι, poleErrorVal hℓ α lam (multiPrecEvalWord α lam ℓ (fun _ ↦ f) 1)
                      (multiPrecEvalWord α lam ℓ (fun _ ↦ f) (1 + p)) j :=
                  Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                rw [Finset.sum_pair hj₀₁, hval₀, hval₁] at hsum_pair
                dsimp [a₀, a₁, b₀, b₁, A, B] at hsum_pair ⊢; omega
              exact exists_witness_of_const_pairs hℓ hα lam hdf hdg hsum one_ne_zero hg₂_ne
                hf_deg hf_deg (by simpa using WithBot.coe_pos.mpr hdg) hg₂_deg isCoprime_one_right
                hcop₂ (fun h ↦ hp_ne (mul_left_cancel₀ hf_ne (by linear_combination h))) hY_ge

/-- Tightness of the minimum distance bound (**Lemma 4.12**):
under `SubsetSumThresholdPoles lam d_f d_g` over any field `F`, there exist distinct codewords
`w₁, w₂ ∈ srfPoleCode α lam ℓ d_f d_g` achieving
`poleDist hℓ α lam w₁ w₂ = ∑ j : ι, lam j + 2 - d_f - d_g`. -/
theorem exists_srfPoleCode_poleDist_eq {F ι : Type*} [Field F] [Fintype ι] {ℓ : ℕ}
    (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {d_f d_g : ℕ}
    (hcst : SubsetSumThresholdPoles lam d_f d_g) :
    ∃ w₁ ∈ srfPoleCode α lam ℓ d_f d_g, ∃ w₂ ∈ srfPoleCode α lam ℓ d_f d_g,
      w₁ ≠ w₂ ∧ poleDist hℓ α lam w₁ w₂ = ∑ j : ι, lam j + 2 - d_f - d_g := by
  by_cases hβ : ∃ β : F, β ≠ 0 ∧ β ≠ 1
  · exact exists_srfPoleCode_poleDist_eq_of_beta hℓ hα lam hβ hcst
  · exact exists_srfPoleCode_poleDist_eq_of_two hℓ hα lam hβ hcst

end Tightness

/-! ### 2. Uniform-Multiplicity Corollary and Counterexample -/

section UniformMultiplicity

/-- Counterexample showing that the uniform-multiplicity hypotheses `L ≥ d_f + d_g - 1` and
`0 < k < min d_f d_g` of **Corollary 4.14** (`main.tex` lines 1967–1981) do not suffice for
`SubsetSumThresholdPoles` without checking both nonzero remainders: for `ι = Fin 3`, `k = 3`,
`d_f = 5`, `d_g = 5`, `9 ≥ 9` and `0 < 3 < 5`, yet `SubsetSumThresholdPoles lam 5 5` is empty. -/
theorem corollary_unrepaired_counterexample :
    let lam : Fin 3 → ℕ := fun _ ↦ 3
    (5 + 5 - 1 ≤ ∑ j : Fin 3, lam j) ∧ (0 < 3 ∧ 3 < min 5 5) ∧
      IsEmpty (SubsetSumThresholdPoles lam 5 5) := by
  intro lam
  refine ⟨by decide, by decide, ⟨fun w ↦ ?_⟩⟩
  have hdf : 4 = w.δ₀ + 3 * w.S₀.card := by
    simpa [lam, Finset.sum_const, smul_eq_mul, mul_comm] using w.df_eq
  have hdg : 4 = w.δInf + 3 * w.SInf.card := by
    simpa [lam, Finset.sum_const, smul_eq_mul, mul_comm] using w.dg_eq
  have hδ₀ : w.δ₀ < 3 := w.δ₀_lt
  have hδ_inf : w.δInf < 3 := w.δInf_lt
  have hS₀_card : w.S₀.card = 1 := by omega
  have hS_inf_card : w.SInf.card = 1 := by omega
  have hrem_card : (Finset.univ \ (w.S₀ ∪ w.SInf)).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint w.disjoint_S, hS₀_card, hS_inf_card]
  have hη_mem : w.η ∈ Finset.univ \ (w.S₀ ∪ w.SInf) := by
    simp [Finset.mem_sdiff, Finset.mem_union, w.η_notMem.1, w.η_notMem.2]
  have hγ_mem : w.γ ∈ Finset.univ \ (w.S₀ ∪ w.SInf) := by
    simp [Finset.mem_sdiff, Finset.mem_union, w.γ_notMem.1, w.γ_notMem.2]
  have hηγ : w.η = w.γ := Finset.card_le_one.mp hrem_card.le w.η hη_mem w.γ hγ_mem
  exact w.ne_of_pos (by omega) (by omega) hηγ

/-- Repaired uniform-multiplicity corollary: when `∀ j, lam j = k`, `0 < k < min d_f d_g`,
`d_f + d_g - 1 ≤ ∑ j, lam j`, and `(d_f - 1) / k + (d_g - 1) / k + 2 ≤ Fintype.card ι` whenever
both `(d_f - 1) % k` and `(d_g - 1) % k` are positive, `SubsetSumThresholdPoles lam d_f d_g`
holds. -/
theorem subsetSumThresholdPoles_of_uniform {ι : Type*} [Fintype ι] (lam : ι → ℕ)
    (k d_f d_g : ℕ) (hlam : ∀ j : ι, lam j = k) (hk_pos : 0 < k) (hk_lt : k < min d_f d_g)
    (hL : d_f + d_g - 1 ≤ ∑ j : ι, lam j)
    (hrem : 0 < (d_f - 1) % k → 0 < (d_g - 1) % k →
      (d_f - 1) / k + (d_g - 1) / k + 2 ≤ Fintype.card ι) :
    Nonempty (SubsetSumThresholdPoles lam d_f d_g) := by
  classical
  set q₀ := (d_f - 1) / k
  set δ₀ := (d_f - 1) % k
  set q_inf := (d_g - 1) / k
  set δ_inf := (d_g - 1) % k
  have hdf_pos : 0 < d_f := by have := lt_of_lt_of_le hk_lt (min_le_left _ _); omega
  have hdg_pos : 0 < d_g := by have := lt_of_lt_of_le hk_lt (min_le_right _ _); omega
  have hdiv₀ : δ₀ + q₀ * k = d_f - 1 := by
    simpa [q₀, δ₀, mul_comm] using Nat.mod_add_div (d_f - 1) k
  have hdiv_inf : δ_inf + q_inf * k = d_g - 1 := by
    simpa [q_inf, δ_inf, mul_comm] using Nat.mod_add_div (d_g - 1) k
  have hδ₀_lt : δ₀ < k := Nat.mod_lt _ hk_pos
  have hδ_inf_lt : δ_inf < k := Nat.mod_lt _ hk_pos
  have hL_eq : ∑ j : ι, lam j = Fintype.card ι * k := by
    simp [Finset.sum_congr rfl fun j _ ↦ hlam j]
  have hq_lt : q₀ + q_inf < Fintype.card ι := by
    have hsum_eq : (q₀ + q_inf) * k + δ₀ + δ_inf + 1 = d_f + d_g - 1 := by
      have : (q₀ + q_inf) * k = q₀ * k + q_inf * k := add_mul _ _ _
      omega
    exact Nat.lt_of_mul_lt_mul_right (by omega : (q₀ + q_inf) * k < Fintype.card ι * k)
  obtain ⟨S₀, S_inf, hdisj, hS₀, hS_inf⟩ :=
    exists_disjoint_subsets_card_eq (ι := ι) (a := q₀) (b := q_inf) hq_lt.le
  have hcard_rem : (Finset.univ \ (S₀ ∪ S_inf)).card = Fintype.card ι - (q₀ + q_inf) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_union_of_disjoint hdisj, hS₀, hS_inf]
  have hpts : ∃ η γ : ι, (η ∉ S₀ ∧ η ∉ S_inf) ∧ (γ ∉ S₀ ∧ γ ∉ S_inf) ∧
      (0 < δ₀ → 0 < δ_inf → η ≠ γ) := by
    obtain ⟨η, hη⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ (S₀ ∪ S_inf)).card)
    have hη' : η ∉ S₀ ∧ η ∉ S_inf := by
      simpa [Finset.mem_sdiff, Finset.mem_union, not_or] using hη
    by_cases hboth : 0 < δ₀ ∧ 0 < δ_inf
    · have h2 := hrem hboth.1 hboth.2
      obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hη]; omega :
        0 < ((Finset.univ \ (S₀ ∪ S_inf)).erase η).card)
      have hγ' : γ ∉ S₀ ∧ γ ∉ S_inf := by
        have h := (Finset.mem_erase.mp hγ).2
        simpa [Finset.mem_sdiff, Finset.mem_union, not_or] using h
      exact ⟨η, γ, hη', hγ', fun _ _ ↦ (Finset.mem_erase.mp hγ).1.symm⟩
    · exact ⟨η, η, hη', hη', fun h1 h2 ↦ (hboth ⟨h1, h2⟩).elim⟩
  obtain ⟨η, γ, hη', hγ', hne⟩ := hpts
  refine ⟨⟨S₀, S_inf, η, γ, δ₀, δ_inf, hdisj, hη', hγ', ?_, ?_, ?_, ?_, hne,
    hdf_pos, hdg_pos, by omega⟩⟩
  · simp [Finset.sum_congr rfl fun j _ ↦ hlam j, hS₀, hdiv₀.symm]
  · simpa [hlam η] using hδ₀_lt
  · simp [Finset.sum_congr rfl fun j _ ↦ hlam j, hS_inf, hdiv_inf.symm]
  · simpa [hlam γ] using hδ_inf_lt

end UniformMultiplicity

/-- Non-degenerate non-uniform witness for `SubsetSumThresholdPoles` over `ι = Fin 4` with
`lam = (2, 3, 2, 2)` (`L = 9`), `d_f = 4`, `d_g = 4`, satisfying `SubsetSumThresholdPoles` outside
both the unit-multiplicity and uniform-multiplicity special cases. -/
theorem subsetSumThresholdPoles_nondegenerate_witness :
    let lam : Fin 4 → ℕ := fun j ↦ if j = 1 then 3 else 2
    (∀ j : Fin 4, 0 < lam j) ∧ (∃ i j : Fin 4, lam i ≠ lam j) ∧ 1 < min 4 4 ∧
      Nonempty (SubsetSumThresholdPoles lam 4 4) := by
  intro lam
  refine ⟨fun j ↦ by fin_cases j <;> decide, ⟨0, 1, by decide⟩, by decide,
    ⟨⟨{0}, {2}, 1, 3, 1, 1, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, fun _ _ ↦ by decide, by decide, by decide, by decide⟩⟩⟩

end Papers.arxiv_2508_05284
