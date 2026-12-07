module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, "A generalization of Dumas
   irreducibility criterion", arXiv:2505.08549, https://arxiv.org/abs/2505.08549, DOI:
   https://doi.org/10.1007/s00013-026-02249-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_08549.NewtonFactorization
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Constant-Term Valuation Decomposition and `ℤ_{(p)}` Localization Bridge

This module formalizes Section 3 (Lemmas 8 and 9) of Jitender Singh,
*"A generalization of Dumas irreducibility criterion"* (`arXiv:2505.08549v3`), together with the
localization bridge from `ℤ` to `ℤ_{(p)}` and a nonconstant-factor witness illustrating why `0`
cannot be omitted from `{0, v(a_l)}` in Lemma 8.

## Main declarations

* **Constant-term valuation decomposition (`\label{L:2}`, `\label{L:3}`)**:
  `Papers.«arxiv-2505.08549».generalized_dumas_constant_term_valuation`,
  `Papers.«arxiv-2505.08549».generalized_dumas_constant_term_valuation_of_nonunit`,
  `Papers.«arxiv-2505.08549».dumas_constant_term_valuation_zero`.
* **Integer localization bridge & counterexample**:
  `Papers.«arxiv-2505.08549».IntLocalAtPrime`,
  `Papers.«arxiv-2505.08549».irreducible_algebraMap_intLocalAtPrime`,
  `Papers.«arxiv-2505.08549».addVal_intLocalAtPrime_algebraMap`,
  `Papers.«arxiv-2505.08549».isPrimitive_map_intLocalAtPrime`,
  `Papers.«arxiv-2505.08549».irreducible_iff_irreducible_map_intLocalAtPrime`,
  `Papers.«arxiv-2505.08549».lemma8_literal_counterexample_nonconstant`,
  `Papers.«arxiv-2505.08549».dumas_constant_term_valuation_zero_int`.

## Source correspondence

* Lemma 8 (`\label{L:2}`): `lemma8_literal_counterexample_nonconstant`,
  `generalized_dumas_constant_term_valuation`,
  `generalized_dumas_constant_term_valuation_of_nonunit`.
* Lemma 9 (`\label{L:3}`): `dumas_constant_term_valuation_zero`,
  `dumas_constant_term_valuation_zero_int`.

-/

public section

open IsDiscreteValuationRing Polynomial TauCeti

namespace Papers.arxiv_2505_08549

/-! ### 1. Constant-Term Valuation Decomposition (`\label{L:2}`, `\label{L:3}`) -/

section ConstantTermValuation

private theorem untop₀_coeff_zero_add_sum_neg_ratNewtonSlopes_eq_zero
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {f f₁ f₂ : R[X]} (hf_mul : f = f₁ * f₂) (ha₀ : f.coeff 0 ≠ 0)
    {j : ℕ} (hi : IsDiscreteValuationRing.addVal R (f.coeff j) = 0) :
    ((IsDiscreteValuationRing.addVal R (f₁.coeff 0)).toNat : ℝ) +
      ∑ r ∈ ((f.map (algebraMap R (FractionRing R))).ratNewtonSlopes
          (IsDiscreteValuationRing.realAddVal R (FractionRing R))).filter (· < 0),
        ((f₁.map (algebraMap R (FractionRing R))).newtonLatticeMultiplicity
          (IsDiscreteValuationRing.realAddVal R (FractionRing R)) r : ℝ) * r.num = 0 := by
  set F := f.map (algebraMap R (FractionRing R))
  set F₁ := f₁.map (algebraMap R (FractionRing R))
  set F₂ := f₂.map (algebraMap R (FractionRing R))
  have hinj := IsFractionRing.injective R (FractionRing R)
  have hv_zero : ∀ x : FractionRing R,
      IsDiscreteValuationRing.realAddVal R (FractionRing R) x = ⊤ → x = 0 :=
    fun _ ↦ IsDiscreteValuationRing.realAddVal_eq_top_iff.mp
  have hf₁0_ne : f₁.coeff 0 ≠ 0 :=
    fun h0 ↦ ha₀ (by rw [hf_mul, Polynomial.mul_coeff_zero, h0, zero_mul])
  have hf₂0_ne : f₂.coeff 0 ≠ 0 :=
    fun h0 ↦ ha₀ (by rw [hf_mul, Polynomial.mul_coeff_zero, h0, mul_zero])
  have hF₁0_ne : F₁.coeff 0 ≠ 0 := by simp [F₁, Polynomial.coeff_map, hf₁0_ne]
  have hF₁_ne : F₁ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr fun h0 ↦ hf₁0_ne (by simp [h0])
  have hF₂_ne : F₂ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr fun h0 ↦ hf₂0_ne (by simp [h0])
  have hF_mul : F = F₁ * F₂ := by simp [F, F₁, F₂, hf_mul]
  set w₁ : ℕ := (IsDiscreteValuationRing.addVal R (f₁.coeff 0)).toNat
  have hw₁_eq : IsDiscreteValuationRing.addVal R (f₁.coeff 0) = (w₁ : ℕ∞) :=
    (ENat.natCast_toNat (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hf₁0_ne)).symm
  set negSlopes :=
    (F₁.newtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).filter (· < 0)
  set k₀ : ℕ := negSlopes.card
  have htr₁ : F₁.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hF₁0_ne
  have hF₁_nonneg (n : ℕ) : (0 : WithTop ℝ) ≤
      F₁.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R)) n := by
    have h0 : (fun m : ℕ ↦ (((0 + 0 * (m : ℝ) : ℝ) : WithTop ℝ))) ≤
        F₁.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R)) :=
      le_newtonPolygon (isConvexSeq_affine 0 0) fun m ↦ by
        simp only [F₁, Polynomial.coeff_map, IsDiscreteValuationRing.realAddVal_algebraMap,
          zero_mul, add_zero, WithTop.coe_zero]
        cases IsDiscreteValuationRing.addVal R (f₁.coeff m) <;> simp
    simpa using h0 n
  have hex_zero :
      ∃ s : ℕ, F₁.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R)) s = 0 := by
    have hcoeff_j := congrArg (IsDiscreteValuationRing.addVal R)
      (by rw [hf_mul, Polynomial.coeff_mul] : f.coeff j = _); rw [hi] at hcoeff_j
    have hex_term : ∃ x ∈ Finset.antidiagonal j,
        IsDiscreteValuationRing.addVal R (f₁.coeff x.1 * f₂.coeff x.2) = 0 := by
      by_contra! hne
      have hpos : ∀ x ∈ Finset.antidiagonal j,
          1 ≤ IsDiscreteValuationRing.addVal R (f₁.coeff x.1 * f₂.coeff x.2) := fun x hx ↦ by
        have h0 := hne x hx
        cases hvx : IsDiscreteValuationRing.addVal R (f₁.coeff x.1 * f₂.coeff x.2) with
        | top => exact le_top
        | coe m => rw [hvx] at h0; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h0)
      have hsum := (IsDiscreteValuationRing.addVal R).map_le_sum (s := Finset.antidiagonal j)
        (f := fun x ↦ f₁.coeff x.1 * f₂.coeff x.2) hpos
      rw [← hcoeff_j] at hsum; exact not_lt_of_ge hsum (zero_lt_one : (0 : ℕ∞) < 1)
    obtain ⟨⟨s, t⟩, _, hst⟩ := hex_term
    rw [IsDiscreteValuationRing.addVal_mul, add_eq_zero] at hst
    refine ⟨s, le_antisymm ((F₁.newtonPolygon_le _ s).trans_eq ?_) (hF₁_nonneg s)⟩
    simp [F₁, Polynomial.coeff_map, IsDiscreteValuationRing.realAddVal_algebraMap, hst.1]
  obtain ⟨s, hs0⟩ := hex_zero
  have hk₀_le_deg : k₀ ≤ F₁.natDegree := by
    have h1 := Multiset.card_le_card (Multiset.filter_le (· < 0)
      (F₁.newtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))))
    rw [Polynomial.card_newtonSlopes F₁ _ hv_zero, htr₁, Nat.sub_zero] at h1; exact h1
  have hk₀_fin :
      F₁.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R)) k₀ ≠ ⊤ :=
    (Polynomial.newtonPolygon_ne_top_iff _ hv_zero hF₁_ne).mpr ⟨htr₁ ▸ Nat.zero_le _, hk₀_le_deg⟩
  obtain ⟨l₀, u₀, hface₀⟩ := Polynomial.exists_isFiniteFace_newtonPolygon
    (Polynomial.newtonPolygon_ne_top_of_ne_zero hv_zero hF₁_ne) 0
  have hl₀_eq : l₀ = k₀ := by
    rw [Polynomial.left_eq_natTrailingDegree_add_card_filter_newtonSlopes_lt hv_zero hface₀,
      htr₁, zero_add]
  subst hl₀_eq
  have hF₁_at_k₀ :
      F₁.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R)) k₀ = 0 := by
    obtain ⟨c₀, hc₀, hleast₀, _⟩ :=
      (F₁.isLowerConvexEnvelope_newtonPolygon
        _).exists_isSupportingLine_isLeast_isGreatest_of_isFiniteFace hface₀
    have hline₀ : IsSupportingLine
        (F₁.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R))) 0 c₀ :=
      isSupportingLine_iff_forall.mpr
        ((F₁.isLowerConvexEnvelope_newtonPolygon _).greatest (isConvexSeq_affine c₀ 0)
          (isSupportingLine_iff_forall.mp hc₀))
    have hle_s := isSupportingLine_iff_forall.mp hline₀ s
    rw [hs0, zero_mul, add_zero, ← WithTop.coe_zero, WithTop.coe_le_coe] at hle_s
    have heq_k₀ := mem_supportingFace.mp
      ((F₁.isLowerConvexEnvelope_newtonPolygon _).supportingFace_subset hc₀ hleast₀.1)
    rw [zero_mul, add_zero] at heq_k₀
    refine le_antisymm ?_ (hF₁_nonneg k₀)
    rw [heq_k₀, ← WithTop.coe_zero, WithTop.coe_le_coe]; exact hle_s
  have hsum_k₀ := eq_coe_add_sum_unitSlope hk₀_fin (Nat.zero_le k₀)
  rw [hF₁_at_k₀, Polynomial.newtonPolygon_apply_zero, ← WithTop.coe_zero,
    WithTop.coe_eq_coe] at hsum_k₀
  have hneg_multiset :
      (∑ i ∈ Finset.Ico 0 k₀,
        unitSlope (F₁.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R))) i) =
        negSlopes.sum := by
    let Sneg := (F₁.finite_finiteEdges_newtonPolygon
        (IsDiscreteValuationRing.realAddVal R (FractionRing R))).toFinset.filter
      (fun i ↦ unitSlope
        (F₁.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R))) i < 0)
    have hsub_Ico : Sneg ⊆ Finset.Ico 0 k₀ := fun i hi_mem ↦ by
      simp only [Sneg, Finset.mem_filter, Set.Finite.mem_toFinset] at hi_mem
      simp only [Finset.mem_Ico, Nat.zero_le, true_and]
      by_contra! hki
      have := unitSlope_nonneg_of_ge_zero_point (f := f₁) hF₁_nonneg hF₁_at_k₀ hi_mem.1 hki
      linarith [hi_mem.2]
    have hcard_eq : (Finset.Ico 0 k₀).card ≤ Sneg.card := by
      rw [Nat.card_Ico, Nat.sub_zero]
      have hcard_Sneg : Sneg.card = k₀ := by
        dsimp only [Sneg, k₀, negSlopes]
        rw [Polynomial.newtonSlopes_def, Multiset.filter_map, Multiset.card_map,
          ← Finset.filter_val, Finset.card_val]
        simp only [Function.comp_apply]
      omega
    have hIco : Finset.Ico 0 k₀ = Sneg := (Finset.eq_of_subset_of_card_le hsub_Ico hcard_eq).symm
    rw [hIco]; dsimp only [Sneg, negSlopes]
    rw [Polynomial.newtonSlopes_def, Multiset.filter_map, ← Finset.filter_val, Finset.sum_map_val]
    simp only [Function.comp_apply]
  have hsub_F :
      (F₁.ratNewtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).filter (· < 0) ⊆
      (F.ratNewtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).filter (· < 0) :=
    Finset.filter_subset_filter _ (Polynomial.ratNewtonSlopes_subset_of_dvd
      (Polynomial.newtonPolygon_ne_top_of_ne_zero hv_zero (hF_mul ▸ mul_ne_zero hF₁_ne hF₂_ne))
      ⟨F₂, hF_mul⟩)
  classical
  have hint := IsDiscreteValuationRing.exists_int_realAddVal (O := R) (K := FractionRing R)
  have htoFinset : negSlopes.toFinset =
      ((F₁.ratNewtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).filter
        (· < 0)).image ((↑) : ℚ → ℝ) := by
    ext s; simp only [negSlopes, Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_image,
      Finset.mem_filter, Polynomial.mem_ratNewtonSlopes_iff]
    constructor
    · rintro ⟨hs, hs_neg⟩; obtain ⟨r, rfl⟩ := Polynomial.exists_rat_eq_of_mem_newtonSlopes hint hs
      exact ⟨r, ⟨hs, Rat.cast_lt_zero.mp hs_neg⟩, rfl⟩
    · rintro ⟨r, ⟨hr, hr_neg⟩, rfl⟩; exact ⟨hr, Rat.cast_lt_zero.mpr hr_neg⟩
  have hms_sum : negSlopes.sum = ∑ s ∈ negSlopes.toFinset, (negSlopes.count s : ℝ) * s := by
    have h := Finset.sum_multiset_map_count negSlopes id; simpa [nsmul_eq_mul] using h
  have hsum_rat : negSlopes.sum =
      ∑ r ∈ (F.ratNewtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).filter
        (· < 0),
        (F₁.newtonLatticeMultiplicity
          (IsDiscreteValuationRing.realAddVal R (FractionRing R)) r : ℝ) * r.num := by
    rw [hms_sum, htoFinset, Finset.sum_image (fun r₁ _ r₂ _ h ↦ Rat.cast_injective h)]
    calc ∑ r ∈ (F₁.ratNewtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).filter
            (· < 0), (negSlopes.count (r : ℝ) : ℝ) * (r : ℝ)
        = ∑ r ∈ (F₁.ratNewtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).filter
            (· < 0), (F₁.newtonLatticeMultiplicity
              (IsDiscreteValuationRing.realAddVal R (FractionRing R)) r : ℝ) * r.num := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr_neg : (r : ℝ) < 0 := Rat.cast_lt_zero.mpr (Finset.mem_filter.mp hr).2
          dsimp only [negSlopes]; rw [Multiset.count_filter, ite_eq_left hr_neg,
            ← Polynomial.newtonLatticeMultiplicity_mul_den hint F₁ r, Nat.cast_mul, mul_assoc]
          have hr_eq : (r.den : ℝ) * (r : ℝ) = r.num := by
            rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num r
          rw [hr_eq]
      _ = ∑ r ∈ (F.ratNewtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).filter
            (· < 0), (F₁.newtonLatticeMultiplicity
              (IsDiscreteValuationRing.realAddVal R (FractionRing R)) r : ℝ) * r.num := by
          refine Finset.sum_subset hsub_F fun r hr_mem hnot ↦ ?_
          have hnot_mem : r ∉
              F₁.ratNewtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R)) :=
            fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hr_mem).2⟩)
          have hm0 : F₁.newtonLatticeMultiplicity
              (IsDiscreteValuationRing.realAddVal R (FractionRing R)) r = 0 := by
            by_contra! hpos; exact hnot_mem ((Polynomial.newtonLatticeMultiplicity_pos_iff hint).mp
              (Nat.pos_of_ne_zero hpos))
          simp [hm0]
  have huntop_w₁ :
      ((IsDiscreteValuationRing.realAddVal R (FractionRing R)) (F₁.coeff 0)).untop₀ = (w₁ : ℝ) := by
    simp [F₁, Polynomial.coeff_map, IsDiscreteValuationRing.realAddVal_algebraMap, hw₁_eq]
  linarith [hsum_k₀, hneg_multiset, hsum_rat, huntop_w₁]

private theorem coeff_zero_toNat_eq_of_at_most_two_neg_slopes
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {f f₁ f₂ : R[X]} (hf_mul : f = f₁ * f₂) (ha₀ : f.coeff 0 ≠ 0)
    {j : ℕ} (hi : IsDiscreteValuationRing.addVal R (f.coeff j) = 0)
    {q₁ q₂ : ℚ} {a b : ℕ} (hq₁_neg : q₁ < 0) (hq₁_lt_q₂ : q₁ < q₂)
    (hq₁_num : q₁.num = -(a : ℤ)) (hq₂_num : q₂.num = -(b : ℤ))
    (hmult₁ : (f.map (algebraMap R (FractionRing R))).newtonLatticeMultiplicity
      (IsDiscreteValuationRing.realAddVal R (FractionRing R)) q₁ = 1)
    (hmult₂ : 0 < b → (f.map (algebraMap R (FractionRing R))).newtonLatticeMultiplicity
      (IsDiscreteValuationRing.realAddVal R (FractionRing R)) q₂ = 1)
    (hneg : ∀ q ∈ (f.map (algebraMap R (FractionRing R))).ratNewtonSlopes
      (IsDiscreteValuationRing.realAddVal R (FractionRing R)),
      q < 0 → q = q₁ ∨ (0 < b ∧ q = q₂)) :
    ∃ m₁ m₂ : ℕ, m₁ ≤ 1 ∧ (b = 0 ∨ m₂ ≤ 1) ∧
      (IsDiscreteValuationRing.addVal R (f₁.coeff 0)).toNat = m₁ * a + m₂ * b := by
  set F := f.map (algebraMap R (FractionRing R))
  set F₁ := f₁.map (algebraMap R (FractionRing R))
  set F₂ := f₂.map (algebraMap R (FractionRing R))
  have hinj := IsFractionRing.injective R (FractionRing R)
  have hv_zero : ∀ x : FractionRing R,
      IsDiscreteValuationRing.realAddVal R (FractionRing R) x = ⊤ → x = 0 :=
    fun _ ↦ IsDiscreteValuationRing.realAddVal_eq_top_iff.mp
  have hf₁0_ne : f₁.coeff 0 ≠ 0 :=
    fun h0 ↦ ha₀ (by rw [hf_mul, Polynomial.mul_coeff_zero, h0, zero_mul])
  have hf₂0_ne : f₂.coeff 0 ≠ 0 :=
    fun h0 ↦ ha₀ (by rw [hf_mul, Polynomial.mul_coeff_zero, h0, mul_zero])
  have hF₁_ne : F₁ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr fun h0 ↦ hf₁0_ne (by simp [h0])
  have hF₂_ne : F₂ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr fun h0 ↦ hf₂0_ne (by simp [h0])
  have hF_mul : F = F₁ * F₂ := by simp [F, F₁, F₂, hf_mul]
  have hF₁_neg_sum := untop₀_coeff_zero_add_sum_neg_ratNewtonSlopes_eq_zero hf_mul ha₀ hi
  have hsub_F :
      (F₁.ratNewtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).filter (· < 0) ⊆
      (F.ratNewtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).filter (· < 0) :=
    Finset.filter_subset_filter _ (Polynomial.ratNewtonSlopes_subset_of_dvd
      (Polynomial.newtonPolygon_ne_top_of_ne_zero hv_zero (hF_mul ▸ mul_ne_zero hF₁_ne hF₂_ne))
      ⟨F₂, hF_mul⟩)
  have hS_eq :
      (F.ratNewtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).filter (· < 0) ⊆
        {q₁, q₂} := fun q hq ↦ by
    obtain ⟨hq_mem, hq_neg⟩ := Finset.mem_filter.mp hq
    rcases hneg q hq_mem hq_neg with rfl | ⟨_, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hsum_eq :
      ∑ q ∈ (F.ratNewtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).filter
        (· < 0),
        (F₁.newtonLatticeMultiplicity
          (IsDiscreteValuationRing.realAddVal R (FractionRing R)) q : ℝ) * q.num =
        (F₁.newtonLatticeMultiplicity
          (IsDiscreteValuationRing.realAddVal R (FractionRing R)) q₁ : ℝ) * q₁.num +
          (F₁.newtonLatticeMultiplicity
            (IsDiscreteValuationRing.realAddVal R (FractionRing R)) q₂ : ℝ) * q₂.num := by
    rw [Finset.sum_subset hS_eq, Finset.sum_pair hq₁_lt_q₂.ne]
    intro q hq hnot; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq_eq | hq_eq
    · rw [hq_eq] at hnot ⊢
      have hnot_mem : q₁ ∉
          F₁.ratNewtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R)) := fun hm ↦
        hnot (hsub_F (Finset.mem_filter.mpr ⟨hm, hq₁_neg⟩))
      have hm0 : F₁.newtonLatticeMultiplicity
          (IsDiscreteValuationRing.realAddVal R (FractionRing R)) q₁ = 0 := by
        by_contra! hpos; exact hnot_mem ((Polynomial.newtonLatticeMultiplicity_pos_iff
          (IsDiscreteValuationRing.exists_int_realAddVal)).mp (Nat.pos_of_ne_zero hpos))
      simp [hm0]
    · rw [hq_eq] at hnot ⊢
      by_cases hb0 : b = 0
      · simp [hq₂_num, hb0]
      · have hq₂_neg : q₂ < 0 := by
          have : (q₂.num : ℚ) / (q₂.den : ℚ) < 0 := div_neg_of_neg_of_pos
            (by rw [hq₂_num]; exact_mod_cast (by omega : -(b : ℤ) < 0))
            (Nat.cast_pos.mpr q₂.den_pos)
          rwa [Rat.num_div_den] at this
        have hnot_mem : q₂ ∉
            F₁.ratNewtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R)) := fun hm ↦
          hnot (hsub_F (Finset.mem_filter.mpr ⟨hm, hq₂_neg⟩))
        have hm0 : F₁.newtonLatticeMultiplicity
            (IsDiscreteValuationRing.realAddVal R (FractionRing R)) q₂ = 0 := by
          by_contra! hpos; exact hnot_mem ((Polynomial.newtonLatticeMultiplicity_pos_iff
            (IsDiscreteValuationRing.exists_int_realAddVal)).mp (Nat.pos_of_ne_zero hpos))
        simp [hm0]
  rw [hsum_eq, hq₁_num, hq₂_num] at hF₁_neg_sum; push_cast at hF₁_neg_sum
  refine ⟨F₁.newtonLatticeMultiplicity (IsDiscreteValuationRing.realAddVal R (FractionRing R)) q₁,
    F₁.newtonLatticeMultiplicity (IsDiscreteValuationRing.realAddVal R (FractionRing R)) q₂,
    ?_, ?_, ?_⟩
  · rw [← hmult₁]; exact Polynomial.newtonLatticeMultiplicity_le_of_dvd
      (Polynomial.newtonPolygon_ne_top_of_ne_zero hv_zero (hF_mul ▸ mul_ne_zero hF₁_ne hF₂_ne))
      ⟨F₂, hF_mul⟩ q₁
  · by_cases hb0 : b = 0
    · exact Or.inl hb0
    · right; rw [← hmult₂ (Nat.pos_of_ne_zero hb0)]
      exact Polynomial.newtonLatticeMultiplicity_le_of_dvd
        (Polynomial.newtonPolygon_ne_top_of_ne_zero hv_zero (hF_mul ▸ mul_ne_zero hF₁_ne hF₂_ne))
        ⟨F₂, hF_mul⟩ q₂
  · exact_mod_cast (by linarith :
      ((IsDiscreteValuationRing.addVal R (f₁.coeff 0)).toNat : ℝ) =
        (F₁.newtonLatticeMultiplicity
          (IsDiscreteValuationRing.realAddVal R (FractionRing R)) q₁ : ℝ) * (a : ℝ) +
          (F₁.newtonLatticeMultiplicity
            (IsDiscreteValuationRing.realAddVal R (FractionRing R)) q₂ : ℝ) * (b : ℝ))

/-- **Constant-term valuation decomposition over a discrete valuation ring when `1 ≤ l`.**
Let `R` be a discrete valuation ring and `f : R[X]` with `f.coeff 0 ≠ 0`. Suppose there exist
indices `1 ≤ l` and `l + 1 ≤ j ≤ f.natDegree` such that:
1. `addVal R (f.coeff j) = 0`,
2. `((j - i : ℕ) : ℕ∞) * addVal R (f.coeff l) < ((j - l : ℕ) : ℕ∞) * addVal R (f.coeff i)` for
   all `i < j` with `i ≠ l`,
3. `Nat.Coprime (addVal R (f.coeff l)).toNat (j - l)`,
4. `((l : ℕ) : ℕ∞) * addVal R (f.coeff 0) + ((i : ℕ) : ℕ∞) * addVal R (f.coeff l) <`
   `((l : ℕ) : ℕ∞) * addVal R (f.coeff i) + ((i : ℕ) : ℕ∞) * addVal R (f.coeff 0)` for all
   `0 < i < l`, and
5. `Nat.Coprime ((addVal R (f.coeff 0)).toNat - (addVal R (f.coeff l)).toNat) l` whenever `1 < l`.
Then for every factorization `f = f₁ * f₂` in `R[X]`, the pair `(v(f₁(0)), v(f₂(0)))` belongs to
`{(v(a₀), 0), (0, v(a₀)), (v(a_l), v(a₀) - v(a_l)), (v(a₀) - v(a_l), v(a_l))}`. -/
theorem generalized_dumas_constant_term_valuation {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (f : R[X]) (ha₀ : f.coeff 0 ≠ 0) (l j : ℕ)
    (hl : 1 ≤ l) (hlj : l + 1 ≤ j) (hj : j ≤ f.natDegree)
    (hi : IsDiscreteValuationRing.addVal R (f.coeff j) = 0)
    (hii : ∀ i < j, i ≠ l →
      ((j - i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff l) <
        ((j - l : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff i))
    (hiii : Nat.Coprime (IsDiscreteValuationRing.addVal R (f.coeff l)).toNat (j - l))
    (hiv : ∀ i, 0 < i → i < l →
      ((l : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff 0) +
        ((i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff l) <
      ((l : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff i) +
        ((i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff 0))
    (hv_cop : 1 < l →
      Nat.Coprime
        ((IsDiscreteValuationRing.addVal R (f.coeff 0)).toNat -
          (IsDiscreteValuationRing.addVal R (f.coeff l)).toNat) l)
    {f₁ f₂ : R[X]} (hf_mul : f = f₁ * f₂) :
    (IsDiscreteValuationRing.addVal R (f₁.coeff 0) = IsDiscreteValuationRing.addVal R (f.coeff 0) ∧
        IsDiscreteValuationRing.addVal R (f₂.coeff 0) = 0) ∨
      (IsDiscreteValuationRing.addVal R (f₁.coeff 0) = 0 ∧
        IsDiscreteValuationRing.addVal R (f₂.coeff 0) =
          IsDiscreteValuationRing.addVal R (f.coeff 0)) ∨
      (IsDiscreteValuationRing.addVal R (f₁.coeff 0) =
          IsDiscreteValuationRing.addVal R (f.coeff l) ∧
        IsDiscreteValuationRing.addVal R (f₂.coeff 0) =
          IsDiscreteValuationRing.addVal R (f.coeff 0) -
            IsDiscreteValuationRing.addVal R (f.coeff l)) ∨
      (IsDiscreteValuationRing.addVal R (f₁.coeff 0) =
          IsDiscreteValuationRing.addVal R (f.coeff 0) -
            IsDiscreteValuationRing.addVal R (f.coeff l) ∧
        IsDiscreteValuationRing.addVal R (f₂.coeff 0) =
          IsDiscreteValuationRing.addVal R (f.coeff l)) := by
  have hlt0 := hii 0 (by omega) (by omega)
  have hvl_ne_top : IsDiscreteValuationRing.addVal R (f.coeff l) ≠ ⊤ := fun htop ↦ by
    rw [htop, ENat.mul_top (Nat.cast_ne_zero.mpr (by omega))] at hlt0; exact not_top_lt hlt0
  set v₀ : ℕ := (IsDiscreteValuationRing.addVal R (f.coeff 0)).toNat
  set vₗ : ℕ := (IsDiscreteValuationRing.addVal R (f.coeff l)).toNat
  have hv₀_eq : IsDiscreteValuationRing.addVal R (f.coeff 0) = (v₀ : ℕ∞) :=
    (ENat.natCast_toNat (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ha₀)).symm
  have hvl_eq : IsDiscreteValuationRing.addVal R (f.coeff l) = (vₗ : ℕ∞) :=
    (ENat.natCast_toNat hvl_ne_top).symm
  have hv_lt : j * vₗ < (j - l) * v₀ := by
    have h1 := hlt0; rw [Nat.sub_zero, hv₀_eq, hvl_eq] at h1; exact_mod_cast h1
  have hvl_lt_v₀ : vₗ < v₀ := (Nat.mul_lt_mul_left (by omega : 0 < j)).mp
    (lt_of_lt_of_le hv_lt (Nat.mul_le_mul_right v₀ (Nat.sub_le j l)))
  set d : ℕ := j - l; have hd_pos : 0 < d := by omega
  have hj_eq : (j : ℝ) = (l : ℝ) + (d : ℝ) :=
    (congrArg (Nat.cast : ℕ → ℝ) (by omega : j = l + d)).trans (Nat.cast_add l d)
  have hcop₁ : Nat.Coprime (v₀ - vₗ) l := by
    rcases eq_or_lt_of_le hl with rfl | hl1
    · exact Nat.coprime_one_right _
    · exact hv_cop hl1
  set F := f.map (algebraMap R (FractionRing R))
  let q₁ : ℚ := (-((v₀ - vₗ : ℕ) : ℤ) : ℚ) / ((l : ℤ) : ℚ)
  let q₂ : ℚ := (-(vₗ : ℤ) : ℚ) / ((d : ℤ) : ℚ)
  have hq₁_den : q₁.den = l := by
    have hcop_int : Nat.Coprime (-((v₀ - vₗ : ℕ) : ℤ)).natAbs l := by simpa using hcop₁
    have := Rat.den_div_eq_of_coprime (a := -((v₀ - vₗ : ℕ) : ℤ)) (b := (l : ℤ))
      (by exact_mod_cast (by omega : 0 < l)) (by simpa using hcop_int)
    dsimp only [q₁]; exact_mod_cast this
  obtain ⟨hq₂_den, _, hH₂_le, hseg₂, hslope_ge_zero⟩ :=
    supporting_right_segment_data (by omega : l < j) hi hvl_eq
      (fun i hi_lt hi_ne ↦ (hii i hi_lt hi_ne).le) hiii
  have hq₁_neg : q₁ < 0 := by
    dsimp only [q₁]; exact div_neg_of_neg_of_pos
      (by exact_mod_cast (by omega : -((v₀ - vₗ : ℕ) : ℤ) < 0)) (by positivity)
  have hq₂_nonpos : q₂ ≤ 0 := by
    dsimp only [q₂]; exact div_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast (by omega : -(vₗ : ℤ) ≤ 0)) (by positivity)
  have hq₁_lt_q₂ : q₁ < q₂ := by
    dsimp only [q₁, q₂]
    rw [div_lt_div_iff₀ (by positivity : (0 : ℚ) < ((l : ℤ) : ℚ))
      (by positivity : (0 : ℚ) < ((d : ℤ) : ℚ))]
    have hmul_lt : l * vₗ < d * (v₀ - vₗ) := by
      rw [show j = l + d by omega, add_mul] at hv_lt; rw [Nat.mul_sub_left_distrib]; omega
    have hmul_ltQ : ((l : ℚ) * (vₗ : ℚ)) < (d : ℚ) * ((v₀ - vₗ : ℕ) : ℚ) := by
      exact_mod_cast hmul_lt
    push_cast; linarith
  let σ₁ : ℝ := (q₁ : ℝ); let σ₂ : ℝ := (q₂ : ℝ)
  have hσ₁_lt_σ₂ : σ₁ < σ₂ := Rat.cast_lt.mpr hq₁_lt_q₂
  have hσ₂_nonpos : σ₂ ≤ 0 := Rat.cast_nonpos.mpr hq₂_nonpos
  have hσ₁_mul : σ₁ * (l : ℝ) = -((v₀ - vₗ : ℕ) : ℝ) := by
    have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [σ₁, q₁]; push_cast; field_simp [hlR]
  have hσ₂_mul : σ₂ * (d : ℝ) = -(vₗ : ℝ) := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    dsimp only [σ₂, q₂]; push_cast; field_simp [hdR]
  let H₁ : ℕ → WithTop ℝ := fun n ↦ (((v₀ : ℝ) + σ₁ * (n : ℝ) : ℝ) : WithTop ℝ)
  have hH₁_le : H₁ ≤ F.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R)) := by
    refine le_newtonPolygon (isConvexSeq_affine _ σ₁) fun n ↦ ?_
    simp only [H₁, F, Polynomial.coeff_map, IsDiscreteValuationRing.realAddVal_algebraMap]
    rcases eq_or_ne (f.coeff n) 0 with hfn0 | hfn_ne
    · simp [hfn0]
    · set v_n : ℕ := (IsDiscreteValuationRing.addVal R (f.coeff n)).toNat
      have hvn_eq : IsDiscreteValuationRing.addVal R (f.coeff n) = (v_n : ℕ∞) :=
        (ENat.natCast_toNat (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hfn_ne)).symm
      rw [hvn_eq, ENat.map_natCast, WithTop.coe_le_coe]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [v_n, v₀]
      · rcases lt_trichotomy n l with hnl | rfl | hln
        · rw [← mul_le_mul_iff_of_pos_right (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < l)]
          have hnat := hiv n hn_pos hnl; rw [hv₀_eq, hvl_eq, hvn_eq] at hnat; norm_cast at hnat
          have hreal : (l : ℝ) * (v₀ : ℝ) + (n : ℝ) * (vₗ : ℝ) ≤
              (l : ℝ) * (v_n : ℝ) + (n : ℝ) * (v₀ : ℝ) := by exact_mod_cast hnat.le
          calc ((v₀ : ℝ) + σ₁ * (n : ℝ)) * (l : ℝ)
              = (l : ℝ) * (v₀ : ℝ) + (σ₁ * (l : ℝ)) * (n : ℝ) := by ring
            _ = (l : ℝ) * (v₀ : ℝ) + (-((v₀ - vₗ : ℕ) : ℝ)) * (n : ℝ) := by rw [hσ₁_mul]
            _ = (l : ℝ) * (v₀ : ℝ) + (n : ℝ) * (vₗ : ℝ) - (n : ℝ) * (v₀ : ℝ) := by
                rw [Nat.cast_sub hvl_lt_v₀.le]; ring
            _ ≤ (v_n : ℝ) * (l : ℝ) := by linarith
        · have hsubR : ((v₀ - vₗ : ℕ) : ℝ) = (v₀ : ℝ) - (vₗ : ℝ) := Nat.cast_sub hvl_lt_v₀.le
          linarith [hσ₁_mul, hsubR]
        · have hsubR : ((v₀ - vₗ : ℕ) : ℝ) = (v₀ : ℝ) - (vₗ : ℝ) := Nat.cast_sub hvl_lt_v₀.le
          have hAt_l : (v₀ : ℝ) + σ₁ * (l : ℝ) = (vₗ : ℝ) := by linarith [hσ₁_mul, hsubR]
          have hstep : (v₀ : ℝ) + σ₁ * (n : ℝ) < (vₗ : ℝ) + σ₂ * ((n : ℝ) - (l : ℝ)) := by
            have hnlR : (0 : ℝ) < (n : ℝ) - (l : ℝ) := by
              have : (l : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hln; linarith
            nlinarith
          rcases lt_trichotomy n j with hnj | hnj_eq | hjn
          · have hnat := hii n hnj (by omega); rw [hvl_eq, hvn_eq] at hnat; norm_cast at hnat
            have hreal : ((j - n : ℕ) : ℝ) * (vₗ : ℝ) ≤ (d : ℝ) * (v_n : ℝ) := by
              exact_mod_cast hnat.le
            rw [Nat.cast_sub hnj.le] at hreal
            have hline₂ :
                ((vₗ : ℝ) + σ₂ * ((n : ℝ) - (l : ℝ))) * (d : ℝ) ≤ (v_n : ℝ) * (d : ℝ) := by
              calc ((vₗ : ℝ) + σ₂ * ((n : ℝ) - (l : ℝ))) * (d : ℝ)
                  = (vₗ : ℝ) * (d : ℝ) + (σ₂ * (d : ℝ)) * ((n : ℝ) - (l : ℝ)) := by ring
                _ = ((j : ℝ) - (n : ℝ)) * (vₗ : ℝ) := by rw [hσ₂_mul, hj_eq]; ring
                _ ≤ (v_n : ℝ) * (d : ℝ) := by linarith
            exact (le_of_lt hstep).trans
              ((mul_le_mul_iff_of_pos_right (Nat.cast_pos.mpr hd_pos : (0 : ℝ) < d)).mp hline₂)
          · subst hnj_eq
            have hval_j0 : v_n = 0 := by
              have : ((v_n : ℕ) : ℕ∞) = 0 := hvn_eq ▸ hi; exact_mod_cast this
            have hline₂ : (vₗ : ℝ) + σ₂ * ((n : ℝ) - (l : ℝ)) = 0 := by
              rw [hj_eq]; ring_nf; linarith [hσ₂_mul]
            rw [hval_j0, Nat.cast_zero]; linarith
          · have hvn_nonneg : (0 : ℝ) ≤ (v_n : ℝ) := Nat.cast_nonneg _
            have hnjR : (0 : ℝ) ≤ (n : ℝ) - (j : ℝ) := by
              have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hjn.le; linarith
            have hline₂ : (vₗ : ℝ) + σ₂ * ((n : ℝ) - (l : ℝ)) ≤ 0 := by
              have : (vₗ : ℝ) + σ₂ * ((n : ℝ) - (l : ℝ)) =
                  (vₗ : ℝ) + σ₂ * (d : ℝ) + σ₂ * ((n : ℝ) - (j : ℝ)) := by rw [hj_eq]; ring
              rw [this, hσ₂_mul]; nlinarith
            linarith
  have hF0_eq :
      F.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R)) 0 = H₁ 0 :=
    le_antisymm ((F.newtonPolygon_le _ 0).trans_eq (by simp [F, H₁, hv₀_eq])) (hH₁_le 0)
  have hFl_eq :
      F.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R)) l = H₁ l := by
    refine le_antisymm ?_ (hH₁_le l)
    refine (F.newtonPolygon_le _ l).trans_eq ?_
    have hsubR : ((v₀ - vₗ : ℕ) : ℝ) = (v₀ : ℝ) - (vₗ : ℝ) := Nat.cast_sub hvl_lt_v₀.le
    simp only [F, H₁, Polynomial.coeff_map, IsDiscreteValuationRing.realAddVal_algebraMap,
      hvl_eq, ENat.map_natCast, WithTop.coe_eq_coe]
    linarith [hσ₁_mul, hsubR]
  have hseg₁ (n : ℕ) (hn : n ≤ l) :
      F.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R)) n = H₁ n :=
    (F.isConvexSeq_newtonPolygon _).eq_affine_of_affine_le hF0_eq hFl_eq (Nat.zero_le n) hn
      (hH₁_le n)
  obtain ⟨m₁, m₂, hm₁_le, hm₂_or, hw₁_nat⟩ :=
    coeff_zero_toNat_eq_of_at_most_two_neg_slopes hf_mul ha₀ hi hq₁_neg hq₁_lt_q₂
      (rat_num_eq_neg_of_den_eq (by omega) hq₁_den) (rat_num_eq_neg_of_den_eq hd_pos hq₂_den)
      (by
        refine newtonLatticeMultiplicity_segment_eq_one (by omega : 0 < l)
          (by simpa using hq₁_den) hH₁_le hF0_eq hFl_eq (fun _ _ hk0 ↦ by omega)
          (fun k hk hlk ↦ ?_)
        rcases lt_or_ge k j with hkj | hjk
        · have h1 := hseg₂ k hlk hkj.le; have h2 := hseg₂ (k + 1) (by omega) hkj
          have hsk2 : unitSlope
              (F.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R))) k = σ₂ := by
            rw [unitSlope_def, h1, h2]
            simp only [WithTop.untop₀_coe, Nat.cast_add, Nat.cast_one]; ring
          linarith [hσ₁_lt_σ₂]
        · have := hslope_ge_zero k hk hjk; have : σ₁ < 0 := Rat.cast_lt_zero.mpr hq₁_neg; linarith)
      (fun hvₗ_pos ↦ by
        have hσ₂_neg : σ₂ < 0 := by
          dsimp only [σ₂, q₂]; push_cast
          exact div_neg_of_neg_of_pos (by exact_mod_cast (by omega : -(vₗ : ℤ) < 0))
            (Nat.cast_pos.mpr hd_pos)
        refine newtonLatticeMultiplicity_segment_eq_one (by omega : l < j)
          hq₂_den hH₂_le (hseg₂ l le_rfl (by omega)) (hseg₂ j (by omega) le_rfl)
          (fun k _ hkl ↦ ?_) (fun k hk hjk ↦ ?_)
        · have h1 := hseg₁ k hkl.le; have h2 := hseg₁ (k + 1) hkl
          have hsk1 : unitSlope
              (F.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R))) k = σ₁ := by
            rw [unitSlope_def, h1, h2]
            simp only [H₁, WithTop.untop₀_coe, Nat.cast_add, Nat.cast_one]; ring
          linarith [hσ₁_lt_σ₂]
        · have := hslope_ge_zero k hk hjk; linarith)
      (fun q hq hq_neg ↦ by
        obtain ⟨k, hk, hqk⟩ := (Polynomial.mem_newtonSlopes F _).mp
          (Polynomial.mem_ratNewtonSlopes_iff.mp hq)
        have hkj : k < j := by
          by_contra! hjk; have := hslope_ge_zero k hk hjk
          have : (q : ℝ) < 0 := Rat.cast_lt_zero.mpr hq_neg; linarith
        rcases lt_or_ge k l with hkl | hlk
        · left; have h1 := hseg₁ k hkl.le; have h2 := hseg₁ (k + 1) hkl
          have hsk : unitSlope
              (F.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R))) k = σ₁ := by
            rw [unitSlope_def, h1, h2]
            simp only [H₁, WithTop.untop₀_coe, Nat.cast_add, Nat.cast_one]; ring
          exact Rat.cast_injective (hqk.symm.trans hsk)
        · have h1 := hseg₂ k hlk hkj.le; have h2 := hseg₂ (k + 1) (by omega) hkj
          have hsk : unitSlope
              (F.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R))) k = σ₂ := by
            rw [unitSlope_def, h1, h2]
            simp only [WithTop.untop₀_coe, Nat.cast_add, Nat.cast_one]; ring
          have hq_eq : q = q₂ := Rat.cast_injective (hqk.symm.trans hsk)
          subst hq_eq; refine Or.inr ⟨?_, rfl⟩
          by_contra! hvl0; have hvₗ_eq0 : vₗ = 0 := by omega
          have hq₂0 : q₂ = 0 := by simp [q₂, hvₗ_eq0]
          linarith [hq₂0, hq_neg])
  set w₁ : ℕ := (IsDiscreteValuationRing.addVal R (f₁.coeff 0)).toNat
  set w₂ : ℕ := (IsDiscreteValuationRing.addVal R (f₂.coeff 0)).toNat
  have hf₁0_ne : f₁.coeff 0 ≠ 0 :=
    fun h0 ↦ ha₀ (by rw [hf_mul, Polynomial.mul_coeff_zero, h0, zero_mul])
  have hf₂0_ne : f₂.coeff 0 ≠ 0 :=
    fun h0 ↦ ha₀ (by rw [hf_mul, Polynomial.mul_coeff_zero, h0, mul_zero])
  have hw₁_eq : IsDiscreteValuationRing.addVal R (f₁.coeff 0) = (w₁ : ℕ∞) :=
    (ENat.natCast_toNat (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hf₁0_ne)).symm
  have hw₂_eq : IsDiscreteValuationRing.addVal R (f₂.coeff 0) = (w₂ : ℕ∞) :=
    (ENat.natCast_toNat (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hf₂0_ne)).symm
  have hw_sum : w₁ + w₂ = v₀ := by
    have hmul0 : IsDiscreteValuationRing.addVal R (f.coeff 0) =
        IsDiscreteValuationRing.addVal R (f₁.coeff 0) +
          IsDiscreteValuationRing.addVal R (f₂.coeff 0) := by
      rw [hf_mul, Polynomial.mul_coeff_zero, IsDiscreteValuationRing.addVal_mul]
    rw [hv₀_eq, hw₁_eq, hw₂_eq] at hmul0; exact_mod_cast hmul0.symm
  have hdiff_eq : IsDiscreteValuationRing.addVal R (f.coeff 0) -
      IsDiscreteValuationRing.addVal R (f.coeff l) = ((v₀ - vₗ : ℕ) : ℕ∞) := by
    rw [hv₀_eq, hvl_eq, ← ENat.natCast_sub]
  rcases hm₂_or with hvₗ0 | hm₂_le
  · rw [hvₗ0, Nat.sub_zero, mul_zero, add_zero] at hw₁_nat
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm₁_le with hm₁0 | hm₁1
    · rw [hm₁0, zero_mul] at hw₁_nat; right; left
      exact ⟨by rw [hw₁_eq, hw₁_nat, Nat.cast_zero], by rw [hw₂_eq, hv₀_eq]; congr 1; omega⟩
    · rw [hm₁1, one_mul] at hw₁_nat; left
      exact ⟨by rw [hw₁_eq, hv₀_eq, hw₁_nat], by rw [hw₂_eq, show w₂ = 0 by omega, Nat.cast_zero]⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm₁_le with hm₁0 | hm₁1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm₂_le with hm₂0 | hm₂1
    · rw [hm₁0, hm₂0, zero_mul, zero_mul, add_zero] at hw₁_nat; right; left
      exact ⟨by rw [hw₁_eq, hw₁_nat, Nat.cast_zero], by rw [hw₂_eq, hv₀_eq]; congr 1; omega⟩
    · rw [hm₁0, hm₂1, zero_mul, one_mul, zero_add] at hw₁_nat; right; right; left
      exact ⟨by rw [hw₁_eq, hvl_eq, hw₁_nat], by rw [hw₂_eq, hdiff_eq]; congr 1; omega⟩
    · rw [hm₁1, hm₂0, one_mul, zero_mul, add_zero] at hw₁_nat; right; right; right
      exact ⟨by rw [hw₁_eq, hdiff_eq, hw₁_nat], by rw [hw₂_eq, hvl_eq]; congr 1; omega⟩
    · rw [hm₁1, hm₂1, one_mul, one_mul] at hw₁_nat
      have hw₁_v₀ : w₁ = v₀ := by omega
      left; exact ⟨by rw [hw₁_eq, hv₀_eq, hw₁_v₀],
        by rw [hw₂_eq, show w₂ = 0 by omega, Nat.cast_zero]⟩

/-- **Non-unit constant-term form of the constant-term valuation decomposition.** Under the
hypotheses of `generalized_dumas_constant_term_valuation`, if both `f₁(0)` and `f₂(0)` are non-units
in `R` (i.e., `0 < addVal R (f₁.coeff 0)` and `0 < addVal R (f₂.coeff 0)`), then either
`addVal R (f₁.coeff 0) = addVal R (f.coeff l)` or `addVal R (f₂.coeff 0) = addVal R (f.coeff l)`. -/
theorem generalized_dumas_constant_term_valuation_of_nonunit {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (f : R[X]) (ha₀ : f.coeff 0 ≠ 0) (l j : ℕ)
    (hl : 1 ≤ l) (hlj : l + 1 ≤ j) (hj : j ≤ f.natDegree)
    (hi : IsDiscreteValuationRing.addVal R (f.coeff j) = 0)
    (hii : ∀ i < j, i ≠ l →
      ((j - i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff l) <
        ((j - l : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff i))
    (hiii : Nat.Coprime (IsDiscreteValuationRing.addVal R (f.coeff l)).toNat (j - l))
    (hiv : ∀ i, 0 < i → i < l →
      ((l : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff 0) +
        ((i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff l) <
      ((l : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff i) +
        ((i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff 0))
    (hv_cop : 1 < l →
      Nat.Coprime
        ((IsDiscreteValuationRing.addVal R (f.coeff 0)).toNat -
          (IsDiscreteValuationRing.addVal R (f.coeff l)).toNat) l)
    {f₁ f₂ : R[X]} (hf_mul : f = f₁ * f₂)
    (hf₁_nu : 0 < IsDiscreteValuationRing.addVal R (f₁.coeff 0))
    (hf₂_nu : 0 < IsDiscreteValuationRing.addVal R (f₂.coeff 0)) :
    IsDiscreteValuationRing.addVal R (f₁.coeff 0) = IsDiscreteValuationRing.addVal R (f.coeff l) ∨
      IsDiscreteValuationRing.addVal R (f₂.coeff 0) =
        IsDiscreteValuationRing.addVal R (f.coeff l) := by
  rcases generalized_dumas_constant_term_valuation f ha₀ l j hl hlj hj hi hii hiii hiv hv_cop hf_mul
    with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
  · exact absurd h2 hf₂_nu.ne'
  · exact absurd h1 hf₁_nu.ne'
  · exact Or.inl h1
  · exact Or.inr h2

/-- **Constant-term valuation dichotomy over a discrete valuation ring when `l = 0`.** Over a
discrete valuation ring `R`, if `f : R[X]` satisfies `v(a_j) = 0`, `v(a_0) / j < v(a_i) / (j - i)`
for `1 ≤ i ≤ j - 1`, and `gcd(v(a_0), j) = 1` for some `1 ≤ j ≤ f.natDegree`, then every
factorization `f = f₁ * f₂` in `R[X]` satisfies `addVal R (f₁.coeff 0) = addVal R (f.coeff 0)` or
`addVal R (f₂.coeff 0) = addVal R (f.coeff 0)`. -/
theorem dumas_constant_term_valuation_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (f : R[X]) (j : ℕ)
    (hj1 : 1 ≤ j)
    (hi : IsDiscreteValuationRing.addVal R (f.coeff j) = 0)
    (hii : ∀ i < j, i ≠ 0 →
      ((j - i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff 0) <
        (j : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff i))
    (hiii : Nat.Coprime (IsDiscreteValuationRing.addVal R (f.coeff 0)).toNat j)
    {f₁ f₂ : R[X]} (hf_mul : f = f₁ * f₂) :
    IsDiscreteValuationRing.addVal R (f₁.coeff 0) =
        IsDiscreteValuationRing.addVal R (f.coeff 0) ∨
      IsDiscreteValuationRing.addVal R (f₂.coeff 0) =
        IsDiscreteValuationRing.addVal R (f.coeff 0) := by
  rcases eq_or_ne (f.coeff 0) 0 with ha₀ | ha₀
  · have hmul0 : f₁.coeff 0 * f₂.coeff 0 = 0 := by
      rw [← Polynomial.mul_coeff_zero, ← hf_mul, ha₀]
    rw [ha₀, IsDiscreteValuationRing.addVal_zero]
    rcases mul_eq_zero.mp hmul0 with h1 | h2
    · exact Or.inl (by simp [h1])
    · exact Or.inr (by simp [h2])
  · set v₀ : ℕ := (IsDiscreteValuationRing.addVal R (f.coeff 0)).toNat
    have hv₀_eq : IsDiscreteValuationRing.addVal R (f.coeff 0) = (v₀ : ℕ∞) :=
      (ENat.natCast_toNat (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp ha₀)).symm
    set F := f.map (algebraMap R (FractionRing R))
    set w₁ : ℕ := (IsDiscreteValuationRing.addVal R (f₁.coeff 0)).toNat
    set w₂ : ℕ := (IsDiscreteValuationRing.addVal R (f₂.coeff 0)).toNat
    have hf₁0_ne : f₁.coeff 0 ≠ 0 :=
      fun h0 ↦ ha₀ (by rw [hf_mul, Polynomial.mul_coeff_zero, h0, zero_mul])
    have hf₂0_ne : f₂.coeff 0 ≠ 0 :=
      fun h0 ↦ ha₀ (by rw [hf_mul, Polynomial.mul_coeff_zero, h0, mul_zero])
    have hw₁_eq : IsDiscreteValuationRing.addVal R (f₁.coeff 0) = (w₁ : ℕ∞) :=
      (ENat.natCast_toNat (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hf₁0_ne)).symm
    have hw₂_eq : IsDiscreteValuationRing.addVal R (f₂.coeff 0) = (w₂ : ℕ∞) :=
      (ENat.natCast_toNat (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hf₂0_ne)).symm
    have hw_sum : w₁ + w₂ = v₀ := by
      have hmul0 : IsDiscreteValuationRing.addVal R (f.coeff 0) =
          IsDiscreteValuationRing.addVal R (f₁.coeff 0) +
            IsDiscreteValuationRing.addVal R (f₂.coeff 0) := by
        rw [hf_mul, Polynomial.mul_coeff_zero, IsDiscreteValuationRing.addVal_mul]
      rw [hv₀_eq, hw₁_eq, hw₂_eq] at hmul0; exact_mod_cast hmul0.symm
    rcases Nat.eq_zero_or_pos v₀ with hv₀0 | hv₀_pos
    · rw [hv₀0] at hw_sum; left; rw [hw₁_eq, hv₀_eq]; congr 1; omega
    · obtain ⟨hq_den, _, hH_le, hseg, hslope_ge_zero⟩ :=
        supporting_right_segment_data (by omega : 0 < j) hi hv₀_eq
          (fun i hi_lt hi_ne ↦ by simpa using (hii i hi_lt hi_ne).le) (by simpa using hiii)
      simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, sub_zero] at hq_den hH_le hseg
      let q : ℚ := (-(v₀ : ℤ) : ℚ) / ((j : ℤ) : ℚ); let σ : ℝ := (q : ℝ)
      have hq_neg : q < 0 := by
        dsimp only [q]; exact div_neg_of_neg_of_pos
          (by exact_mod_cast (by omega : -(v₀ : ℤ) < 0)) (by positivity)
      have hF0_eq : F.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R)) 0 =
          (((v₀ : ℝ) + σ * ((0 : ℕ) : ℝ) : ℝ) : WithTop ℝ) := by
        have h0 := hseg 0 le_rfl (by omega)
        simpa only [Nat.cast_zero, mul_zero, add_zero] using h0
      obtain ⟨m₁, _, hm₁_le, _, hw₁_nat⟩ :=
        coeff_zero_toNat_eq_of_at_most_two_neg_slopes (q₁ := q) (q₂ := 0) (a := v₀) (b := 0)
          hf_mul ha₀ hi hq_neg hq_neg (rat_num_eq_neg_of_den_eq (by omega) hq_den) rfl
          (newtonLatticeMultiplicity_segment_eq_one (by omega : 0 < j) hq_den
            hH_le hF0_eq (hseg j (Nat.zero_le j) le_rfl)
            (fun _ _ hk0 ↦ by omega)
            (fun k hk hjk ↦ by
              have := hslope_ge_zero k hk hjk
              have : (q : ℝ) < 0 := Rat.cast_lt_zero.mpr hq_neg; linarith))
          (fun h0 ↦ absurd h0 (Nat.lt_irrefl 0))
          (fun r hr hr_neg ↦ by
            obtain ⟨k, hk, hrk⟩ := (Polynomial.mem_newtonSlopes F _).mp
              (Polynomial.mem_ratNewtonSlopes_iff.mp hr)
            have hkj : k < j := by
              by_contra! hjk; have := hslope_ge_zero k hk hjk
              have : (r : ℝ) < 0 := Rat.cast_lt_zero.mpr hr_neg; linarith
            have h1 := hseg k (Nat.zero_le k) hkj.le
            have h2 := hseg (k + 1) (Nat.zero_le _) hkj
            have hsk : unitSlope
                (F.newtonPolygon
                  (IsDiscreteValuationRing.realAddVal R (FractionRing R))) k = σ := by
              rw [unitSlope_def, h1, h2]
              simp only [WithTop.untop₀_coe, Nat.cast_add, Nat.cast_one]; ring
            exact Or.inl (Rat.cast_injective (hrk.symm.trans hsk)))
      rw [mul_zero, add_zero] at hw₁_nat
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm₁_le with hm0 | hm1
      · rw [hm0, zero_mul] at hw₁_nat; right; rw [hw₂_eq, hv₀_eq]; congr 1; omega
      · rw [hm1, one_mul] at hw₁_nat; left
        change w₁ = v₀ at hw₁_nat; rw [hw₁_eq, hv₀_eq, hw₁_nat]

end ConstantTermValuation

/-! ### 2. Localization Bridge from `ℤ` to `ℤ_{(p)}` -/

section IntLocalizationBridge

instance instIsPrimeSpanInt (p : ℕ) [hp : Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp.out)

/-- The localization `ℤ_{(p)}` of `ℤ` at the prime ideal `(p)`. -/
abbrev IntLocalAtPrime (p : ℕ) [Fact p.Prime] :=
  Localization.AtPrime (Ideal.span {(p : ℤ)})

instance instIsDiscreteValuationRingIntLocalAtPrime (p : ℕ) [hp : Fact p.Prime] :
    IsDiscreteValuationRing (IntLocalAtPrime p) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
    ((Submodule.ne_bot_iff _).mpr
      ⟨(p : ℤ), Ideal.mem_span_singleton_self _, Int.natCast_ne_zero.mpr hp.out.ne_zero⟩)
    (IntLocalAtPrime p)

/-- The image of `p : ℤ` in `ℤ_{(p)}` is a uniformizer (irreducible element). -/
theorem irreducible_algebraMap_intLocalAtPrime (p : ℕ) [hp : Fact p.Prime] :
    Irreducible (algebraMap ℤ (IntLocalAtPrime p) (p : ℤ)) :=
  irreducible_algebraMap_atPrime_of_prime (Nat.prime_iff_prime_int.mp hp.out)

/-- The DVR additive valuation on `ℤ_{(p)}` restricts on `ℤ` to `padicValInt p` (and `⊤` at `0`). -/
theorem addVal_intLocalAtPrime_algebraMap (p : ℕ) [hp : Fact p.Prime] (a : ℤ) :
    IsDiscreteValuationRing.addVal (IntLocalAtPrime p)
        (algebraMap ℤ (IntLocalAtPrime p) a) =
      if a = 0 then ⊤ else (padicValInt p a : ℕ∞) := by
  split_ifs with ha
  · subst ha; simp
  · set k : ℕ := padicValInt p a
    obtain ⟨b, hb_eq⟩ := padicValInt_dvd (p := p) a
    have hb_not_dvd : ¬ ((p : ℤ) ∣ b) := by
      rintro ⟨c, rfl⟩
      have hdvd_succ : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ k * ((p : ℤ) * c) :=
        ⟨c, by rw [pow_succ]; ring⟩
      have hle := (padicValInt_dvd_iff (p := p) (k + 1) ((p : ℤ) ^ k * ((p : ℤ) * c))).mp hdvd_succ
      rcases hle with h0 | hle
      · exact ha (hb_eq.trans h0)
      · rw [← hb_eq] at hle; dsimp only [k] at hle; omega
    let P : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hb_mem : b ∈ P.primeCompl := by
      simpa [P, Ideal.mem_span_singleton] using hb_not_dvd
    let u : (IntLocalAtPrime p)ˣ :=
      (IsLocalization.map_units (IntLocalAtPrime p) ⟨b, hb_mem⟩).unit
    have hmul : algebraMap ℤ (IntLocalAtPrime p) a =
        (u : IntLocalAtPrime p) * (algebraMap ℤ (IntLocalAtPrime p) (p : ℤ)) ^ k := by
      rw [hb_eq, map_mul, map_pow, mul_comm, IsUnit.unit_spec]
    rw [hmul, IsDiscreteValuationRing.addVal_def' u (irreducible_algebraMap_intLocalAtPrime p) k]

/-- Primitivity in `ℤ[X]` is preserved under base change to `ℤ_{(p)}[X]`. -/
theorem isPrimitive_map_intLocalAtPrime (p : ℕ) [hp : Fact p.Prime] {f : ℤ[X]}
    (hf : f.IsPrimitive) :
    (f.map (algebraMap ℤ (IntLocalAtPrime p))).IsPrimitive := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hinj : Function.Injective (algebraMap ℤ (IntLocalAtPrime p)) :=
    IsLocalization.injective (IntLocalAtPrime p) P.primeCompl_le_nonZeroDivisors
  have hϖ := irreducible_algebraMap_intLocalAtPrime p
  refine Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun c hc ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc_ne
  · rw [map_zero, zero_dvd_iff] at hc
    exact absurd (Polynomial.map_injective _ hinj (hc.trans (Polynomial.map_zero _).symm))
      hf.ne_zero
  · obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc_ne hϖ
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · exfalso
      have hϖ_dvd : Polynomial.C (algebraMap ℤ (IntLocalAtPrime p) (p : ℤ)) ∣
          f.map (algebraMap ℤ (IntLocalAtPrime p)) := by
        refine dvd_trans ?_ hc; rw [map_mul, map_pow]
        exact dvd_mul_of_dvd_right (dvd_pow_self _ hk_pos.ne') _
      have hp_dvd_f : Polynomial.C (p : ℤ) ∣ f := by
        rw [Polynomial.C_dvd_iff_dvd_coeff]; intro n
        have hdvd_n := (Polynomial.C_dvd_iff_dvd_coeff
          (r := algebraMap ℤ (IntLocalAtPrime p) (p : ℤ))
          (φ := f.map (algebraMap ℤ (IntLocalAtPrime p)))).mp hϖ_dvd n
        rw [Polynomial.coeff_map] at hdvd_n
        have hval_ge : 1 ≤ IsDiscreteValuationRing.addVal (IntLocalAtPrime p)
            (algebraMap ℤ (IntLocalAtPrime p) (f.coeff n)) := by
          rw [← IsDiscreteValuationRing.addVal_uniformizer hϖ]
          exact IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hdvd_n
        rw [addVal_intLocalAtPrime_algebraMap] at hval_ge
        split_ifs at hval_ge with hfn0
        · simp [hfn0]
        · have hk1 : 1 ≤ padicValInt p (f.coeff n) := by exact_mod_cast hval_ge
          simpa using (padicValInt_dvd_iff (p := p) 1 (f.coeff n)).mpr (Or.inr hk1)
      have hp_unit : IsUnit (p : ℤ) :=
        Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hf (p : ℤ) hp_dvd_f
      exact (Nat.prime_iff_prime_int.mp hp.out).not_isUnit hp_unit

/-- **Gauss's lemma over `ℤ_{(p)}`.** A primitive integer polynomial `f : ℤ[X]` is irreducible in
`ℤ[X]` if and only if its image in `ℤ_{(p)}[X]` is irreducible. -/
theorem irreducible_iff_irreducible_map_intLocalAtPrime (p : ℕ) [hp : Fact p.Prime] {f : ℤ[X]}
    (hf : f.IsPrimitive) :
    Irreducible f ↔ Irreducible (f.map (algebraMap ℤ (IntLocalAtPrime p))) := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hu : ∀ y : P.primeCompl, IsUnit (algebraMap ℤ ℚ y) := fun ⟨y, hy⟩ ↦
    IsUnit.mk0 _ (mt IsFractionRing.to_map_eq_zero_iff.mp
      (nonZeroDivisors.ne_zero (P.primeCompl_le_nonZeroDivisors hy)))
  let _ : Algebra (IntLocalAtPrime p) ℚ := RingHom.toAlgebra (IsLocalization.lift hu)
  have _ := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := IntLocalAtPrime p) (A := ℚ)
    (RingHom.ext fun x ↦ (IsLocalization.lift_eq hu x).symm)
  have : IsFractionRing (IntLocalAtPrime p) ℚ :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl
      (IntLocalAtPrime p) ℚ
  have hf_loc := isPrimitive_map_intLocalAtPrime p hf
  rw [hf.irreducible_iff_irreducible_map_fraction_map (K := ℚ),
    hf_loc.irreducible_iff_irreducible_map_fraction_map (K := ℚ), Polynomial.map_map]
  have hcomp : (algebraMap (IntLocalAtPrime p) ℚ).comp (algebraMap ℤ (IntLocalAtPrime p)) =
      algebraMap ℤ ℚ :=
    RingHom.ext fun x ↦ IsLocalization.lift_eq hu x
  rw [hcomp]

/-- **Witness showing that `0` cannot be omitted from `{0, v(a_l)}` in Lemma 8 even when both
factors are nonconstant.** Over `IntLocalAtPrime 2` (`ℤ_{(2)}`) with `l = 1`, `j = 2`, `n = 3`,
the primitive polynomial
`f = (8 + 6 * X + X ^ 2) * (1 + 2 * X) = 8 + 22 * X + 13 * X ^ 2 + 2 * X ^ 3` satisfies all
hypotheses (`addVal (IntLocalAtPrime 2) (f.coeff 2) = 0`,
`(2 - 0) * addVal (IntLocalAtPrime 2) (f.coeff 1) = 2 < 3 =`
`(2 - 1) * addVal (IntLocalAtPrime 2) (f.coeff 0)`,
and `Nat.Coprime (addVal (IntLocalAtPrime 2) (f.coeff 1)).toNat (2 - 1)`), and both factors
`f₁ = 8 + 6 * X + X ^ 2` and `f₂ = 1 + 2 * X` are nonconstant, yet
`addVal (IntLocalAtPrime 2) (f₁.coeff 0) = 3 ≠ 1` and
`addVal (IntLocalAtPrime 2) (f₂.coeff 0) = 0 ≠ 1` while
`addVal (IntLocalAtPrime 2) (f.coeff 1) = 1`. -/
theorem lemma8_literal_counterexample_nonconstant :
    let φ := algebraMap ℤ (IntLocalAtPrime 2)
    let f₁ : (IntLocalAtPrime 2)[X] := (8 + 6 * X + X ^ 2 : ℤ[X]).map φ
    let f₂ : (IntLocalAtPrime 2)[X] := (1 + 2 * X : ℤ[X]).map φ
    let f : (IntLocalAtPrime 2)[X] := f₁ * f₂
    f.natDegree = 3 ∧ f.IsPrimitive ∧
      1 ≤ f₁.natDegree ∧ 1 ≤ f₂.natDegree ∧
      IsDiscreteValuationRing.addVal (IntLocalAtPrime 2) (f.coeff 2) = 0 ∧
      (∀ i < 2, i ≠ 1 →
        ((2 - i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal (IntLocalAtPrime 2) (f.coeff 1) <
          ((2 - 1 : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal (IntLocalAtPrime 2) (f.coeff i)) ∧
      Nat.Coprime (IsDiscreteValuationRing.addVal (IntLocalAtPrime 2) (f.coeff 1)).toNat (2 - 1) ∧
      IsDiscreteValuationRing.addVal (IntLocalAtPrime 2) (f.coeff 1) = 1 ∧
      IsDiscreteValuationRing.addVal (IntLocalAtPrime 2) (f₁.coeff 0) ≠
        IsDiscreteValuationRing.addVal (IntLocalAtPrime 2) (f.coeff 1) ∧
      IsDiscreteValuationRing.addVal (IntLocalAtPrime 2) (f₂.coeff 0) ≠
        IsDiscreteValuationRing.addVal (IntLocalAtPrime 2) (f.coeff 1) := by
  intro φ f₁ f₂ f
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Ideal ℤ := Ideal.span {((2 : ℕ) : ℤ)}
  have hinj : Function.Injective φ :=
    IsLocalization.injective (IntLocalAtPrime 2) P.primeCompl_le_nonZeroDivisors
  let g₁ : ℤ[X] := 8 + 6 * X + X ^ 2
  let g₂ : ℤ[X] := 1 + 2 * X
  let g : ℤ[X] := 8 + 22 * X + 13 * X ^ 2 + 2 * X ^ 3
  have hg_mul : g₁ * g₂ = g := by dsimp only [g₁, g₂, g]; ring
  have hf_map : f = g.map φ := by dsimp only [f, f₁, f₂]; rw [← Polynomial.map_mul, hg_mul]
  have hg₁_deg : g₁.natDegree = 2 := by dsimp only [g₁]; compute_degree!
  have hg₂_deg : g₂.natDegree = 1 := by dsimp only [g₂]; compute_degree!
  have hg_deg : g.natDegree = 3 := by dsimp only [g]; compute_degree!
  have hg2 : g.coeff 2 = 13 := by
    dsimp only [g]; norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hg3 : g.coeff 3 = 2 := by
    dsimp only [g]; norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hg_prim : g.IsPrimitive := by
    refine Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun c hc ↦ ?_
    have hc2 : c ∣ g.coeff 2 := (Polynomial.C_dvd_iff_dvd_coeff (r := c) (φ := g)).mp hc 2
    have hc3 : c ∣ g.coeff 3 := (Polynomial.C_dvd_iff_dvd_coeff (r := c) (φ := g)).mp hc 3
    rw [hg2] at hc2; rw [hg3] at hc3
    have hcop13 : IsCoprime (13 : ℤ) (2 : ℤ) := ⟨1, -6, by norm_num⟩
    exact hcop13.isUnit_of_dvd' hc2 hc3
  have hval_8 : IsDiscreteValuationRing.addVal (IntLocalAtPrime 2) (φ 8) = 3 := by
    rw [addVal_intLocalAtPrime_algebraMap, ite_eq_right (by norm_num)]
    have h8 : padicValInt 2 8 = 3 := by
      rw [← Nat.cast_ofNat (n := 8), padicValInt.of_nat, show (8 : ℕ) = 2 ^ 3 by norm_num,
        Nat.multiplicity_prime_pow]
    exact_mod_cast h8
  have hval_22 : IsDiscreteValuationRing.addVal (IntLocalAtPrime 2) (φ 22) = 1 := by
    rw [addVal_intLocalAtPrime_algebraMap, ite_eq_right (by norm_num)]
    have h22 : padicValInt 2 22 = 1 := by
      rw [← Nat.cast_ofNat (n := 22), padicValInt.of_nat, show (22 : ℕ) = 2 ^ 1 * 11 by norm_num,
        Nat.multiplicity_mul (by norm_num) (by norm_num), Nat.multiplicity_prime_pow,
        multiplicity_eq_zero_of_not_dvd (by omega), add_zero]
    exact_mod_cast h22
  have hval_13 : IsDiscreteValuationRing.addVal (IntLocalAtPrime 2) (φ 13) = 0 := by
    rw [addVal_intLocalAtPrime_algebraMap, ite_eq_right (by norm_num), Nat.cast_eq_zero,
      padicValInt.eq_zero_of_not_dvd (by omega)]
  have hfc0 : f.coeff 0 = φ 8 := by
    rw [hf_map, Polynomial.coeff_map]; dsimp only [g]
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hfc1 : f.coeff 1 = φ 22 := by
    rw [hf_map, Polynomial.coeff_map]; dsimp only [g]
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hfc2 : f.coeff 2 = φ 13 := by rw [hf_map, Polynomial.coeff_map, hg2]
  have hf₁0 : f₁.coeff 0 = φ 8 := by
    rw [Polynomial.coeff_map]
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hf₂0 : f₂.coeff 0 = φ 1 := by
    rw [Polynomial.coeff_map]; simp [Polynomial.coeff_X]
  exact ⟨by rw [hf_map, Polynomial.natDegree_map_eq_of_injective hinj, hg_deg],
    hf_map ▸ isPrimitive_map_intLocalAtPrime 2 hg_prim,
    by rw [Polynomial.natDegree_map_eq_of_injective hinj, hg₁_deg]; omega,
    by rw [Polynomial.natDegree_map_eq_of_injective hinj, hg₂_deg],
    by rw [hfc2, hval_13],
    fun i hi_lt hi_ne ↦ by
      have hi0 : i = 0 := by omega
      subst hi0; rw [hfc0, hfc1, hval_8, hval_22]; decide,
    by simp [hfc1],
    by rw [hfc1, hval_22],
    by rw [hf₁0, hfc1, hval_8, hval_22]; decide,
    by rw [hf₂0, hfc1, map_one, IsDiscreteValuationRing.addVal_one, hval_22]; decide⟩

/-- **Integer specialization of the `l = 0` constant-term valuation dichotomy.** For a prime `p`,
a polynomial `f : ℤ[X]`, and an index `1 ≤ j` with `¬ ((p : ℤ) ∣ f.coeff j)`,
`(j - i) * padicValInt p (f.coeff 0) < j * padicValInt p (f.coeff i)` whenever `0 < i < j` and
`f.coeff i ≠ 0`, and `Nat.Coprime (padicValInt p (f.coeff 0)) j`, any factorization `f = f₁ * f₂`
in `ℤ[X]` satisfies `padicValInt p (f₁.coeff 0) = padicValInt p (f.coeff 0)` or
`padicValInt p (f₂.coeff 0) = padicValInt p (f.coeff 0)`. -/
theorem dumas_constant_term_valuation_zero_int (p : ℕ) [hp : Fact p.Prime] (f : ℤ[X]) (j : ℕ)
    (hj1 : 1 ≤ j) (hi : ¬ ((p : ℤ) ∣ f.coeff j))
    (hii : ∀ i, 0 < i → i < j → f.coeff i ≠ 0 →
      (j - i) * padicValInt p (f.coeff 0) < j * padicValInt p (f.coeff i))
    (hiii : Nat.Coprime (padicValInt p (f.coeff 0)) j)
    {f₁ f₂ : ℤ[X]} (hf_mul : f = f₁ * f₂) :
    padicValInt p (f₁.coeff 0) = padicValInt p (f.coeff 0) ∨
      padicValInt p (f₂.coeff 0) = padicValInt p (f.coeff 0) := by
  have hfj_ne : f.coeff j ≠ 0 := fun h0 ↦ hi (h0 ▸ dvd_zero _)
  have hval_j : IsDiscreteValuationRing.addVal (IntLocalAtPrime p)
      ((f.map (algebraMap ℤ (IntLocalAtPrime p))).coeff j) = 0 := by
    rw [Polynomial.coeff_map, addVal_intLocalAtPrime_algebraMap, ite_eq_right hfj_ne,
      Nat.cast_eq_zero, padicValInt.eq_zero_of_not_dvd hi]
  have hval_0 : IsDiscreteValuationRing.addVal (IntLocalAtPrime p)
      ((f.map (algebraMap ℤ (IntLocalAtPrime p))).coeff 0) =
      if f.coeff 0 = 0 then ⊤ else (padicValInt p (f.coeff 0) : ℕ∞) := by
    rw [Polynomial.coeff_map, addVal_intLocalAtPrime_algebraMap]
  have hcop :
      Nat.Coprime
        (IsDiscreteValuationRing.addVal (IntLocalAtPrime p)
          ((f.map (algebraMap ℤ (IntLocalAtPrime p))).coeff 0)).toNat j := by
    rw [hval_0]
    split_ifs with h0
    · simp only [h0, padicValInt.zero, Nat.coprime_zero_left] at hiii
      rw [hiii]; exact Nat.coprime_one_right 1
    · simpa using hiii
  have hdich := dumas_constant_term_valuation_zero
    (f.map (algebraMap ℤ (IntLocalAtPrime p))) j hj1 hval_j
    (fun i hi_lt hi_ne ↦ by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, addVal_intLocalAtPrime_algebraMap,
        addVal_intLocalAtPrime_algebraMap]
      split_ifs with h0 hfi0 hfi0
      · simp [h0] at hiii; omega
      · simp [h0] at hiii; omega
      · rw [ENat.mul_top (Nat.cast_ne_zero.mpr (by omega))]; exact ENat.natCast_lt_top _
      · exact_mod_cast hii i (Nat.pos_of_ne_zero hi_ne) hi_lt hfi0)
    hcop (f₁ := f₁.map (algebraMap ℤ (IntLocalAtPrime p)))
    (f₂ := f₂.map (algebraMap ℤ (IntLocalAtPrime p))) (by rw [← Polynomial.map_mul, hf_mul])
  rcases eq_or_ne (f.coeff 0) 0 with ha₀ | ha₀
  · have hmul0 : f₁.coeff 0 * f₂.coeff 0 = 0 := by
      rw [← Polynomial.mul_coeff_zero, ← hf_mul, ha₀]
    rcases mul_eq_zero.mp hmul0 with h1 | h2
    · exact Or.inl (by simp [h1, ha₀])
    · exact Or.inr (by simp [h2, ha₀])
  · have hf₁0 : f₁.coeff 0 ≠ 0 :=
      fun h0 ↦ ha₀ (by rw [hf_mul, Polynomial.mul_coeff_zero, h0, zero_mul])
    have hf₂0 : f₂.coeff 0 ≠ 0 :=
      fun h0 ↦ ha₀ (by rw [hf_mul, Polynomial.mul_coeff_zero, h0, mul_zero])
    rcases hdich with h1 | h2
    · left
      rw [Polynomial.coeff_map, Polynomial.coeff_map, addVal_intLocalAtPrime_algebraMap,
        addVal_intLocalAtPrime_algebraMap, ite_eq_right hf₁0, ite_eq_right ha₀] at h1
      exact_mod_cast h1
    · right
      rw [Polynomial.coeff_map, Polynomial.coeff_map, addVal_intLocalAtPrime_algebraMap,
        addVal_intLocalAtPrime_algebraMap, ite_eq_right hf₂0, ite_eq_right ha₀] at h2
      exact_mod_cast h2

end IntLocalizationBridge

end Papers.arxiv_2505_08549
