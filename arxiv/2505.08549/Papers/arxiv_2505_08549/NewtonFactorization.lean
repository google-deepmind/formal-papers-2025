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

public import PaperLib.NumberTheory.NewtonPolygon.Perturbation
public import PaperLib.NumberTheory.NewtonPolygon.ResidualPolynomial
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Newton-Polygon Factorization over Discrete Valuation Domains

This module formalizes the discrete valuation ring (DVR) Newton-polygon factorization results of
Jitender Singh, *"A generalization of Dumas irreducibility criterion"* (`arXiv:2505.08549v3`,
Sections 1–2): Dumas's product theorem (`\label{th:B}`), lattice-point counts on segments
(`\label{L:1}`), generalized Dumas factorization and irreducibility (`\label{th:1}`,
`\label{th:A}`, `\label{c:1}`), and sharpness constructions (Remark after `\label{th:1}`).

## Main declarations

* **Dumas product theorem (`\label{th:B}`)**:
  `Papers.«arxiv-2505.08549».dumas_newtonPolygon_mul`,
  `Papers.«arxiv-2505.08549».dumas_newtonSlopes_mul`.
* **Lattice points on line segments (`\label{L:1}`)**:
  `Papers.«arxiv-2505.08549».latticePointCount_segment`,
  `Papers.«arxiv-2505.08549».no_interior_latticePoints_iff_coprime`.
* **Generalized Dumas factorization and irreducibility (`\label{th:1}`, `\label{th:A}`,
  `\label{c:1}`)**:
  `Papers.«arxiv-2505.08549».generalized_dumas_factor_degree`,
  `Papers.«arxiv-2505.08549».generalized_dumas_irreducible_of_eq`,
  `Papers.«arxiv-2505.08549».dumas_irreducible_dvr`,
  `Papers.«arxiv-2505.08549».generalized_dumas_factor_degree_of_le`,
  `Papers.«arxiv-2505.08549».generalized_dumas_irreducible_of_le`.
* **Sharpness of the factor-degree bound (Remark after `\label{th:1}`)**:
  `Papers.«arxiv-2505.08549».sharpness_generalized_dumas_dvr`,
  `Papers.«arxiv-2505.08549».remark_theorem1_counterexample_small_j`,
  `Papers.«arxiv-2505.08549».sharpness_generalized_dumas_poly_localization`.

## Source correspondence

* Theorem B (`\label{th:B}`): `dumas_newtonPolygon_mul`, `dumas_newtonSlopes_mul`.
* Lemma 7 (`\label{L:1}`): `latticePointCount_segment`, `no_interior_latticePoints_iff_coprime`.
* Theorem 1 (`\label{th:1}`): `generalized_dumas_factor_degree`,
  `generalized_dumas_irreducible_of_eq`.
* Theorem A (`\label{th:A}`): `dumas_irreducible_dvr`.
* Remark after Theorem 1: `sharpness_generalized_dumas_dvr`,
  `sharpness_generalized_dumas_poly_localization`.
* Corollary 2 (`\label{c:1}`): `generalized_dumas_factor_degree_of_le`,
  `generalized_dumas_irreducible_of_le`.

-/

public section

open IsDiscreteValuationRing Polynomial TauCeti

namespace Papers.arxiv_2505_08549

/-! ### Shared Paper-Internal Helpers -/

/-- The image of a prime element `ϖ` of an integral domain `A` in `A_{(ϖ)}` is irreducible. -/
theorem irreducible_algebraMap_atPrime_of_prime {A : Type*} [CommRing A] [IsDomain A]
    {ϖ : A} (hϖ : Prime ϖ) :
    let P : Ideal A := Ideal.span {ϖ}
    let _ : P.IsPrime := (Ideal.span_singleton_prime hϖ.ne_zero).mpr hϖ
    Irreducible (algebraMap A (Localization.AtPrime P) ϖ) := by
  intro P hP; let R := Localization.AtPrime P
  have hinj : Function.Injective (algebraMap A R) :=
    IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
  have hϖ_nu : ¬ IsUnit (algebraMap A R ϖ) := by
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
      IsLocalization.AtPrime.to_map_mem_maximal_iff R P ϖ]
    exact Ideal.mem_span_singleton_self ϖ
  refine ⟨hϖ_nu, fun a b hab ↦ ?_⟩
  obtain ⟨⟨a₁, s₁⟩, ha⟩ := IsLocalization.mk'_surjective P.primeCompl a
  obtain ⟨⟨b₁, s₂⟩, hb⟩ := IsLocalization.mk'_surjective P.primeCompl b
  dsimp only at ha hb
  have hs₁ : ¬ (ϖ ∣ (s₁ : A)) := fun h ↦ s₁.2 (Ideal.mem_span_singleton.mpr h)
  have hs₂ : ¬ (ϖ ∣ (s₂ : A)) := fun h ↦ s₂.2 (Ideal.mem_span_singleton.mpr h)
  have heqA : ϖ * (s₁ : A) * (s₂ : A) = a₁ * b₁ := by
    apply hinj
    have ha' : a * algebraMap A R s₁ = algebraMap A R a₁ := by
      rw [← ha, mul_comm, IsLocalization.mk'_spec']
    have hb' : b * algebraMap A R s₂ = algebraMap A R b₁ := by
      rw [← hb, mul_comm, IsLocalization.mk'_spec']
    calc algebraMap A R (ϖ * (s₁ : A) * (s₂ : A))
        = (algebraMap A R ϖ * algebraMap A R s₁) * algebraMap A R s₂ := by simp [mul_assoc]
      _ = (a * algebraMap A R s₁) * (b * algebraMap A R s₂) := by rw [hab]; ring
      _ = algebraMap A R (a₁ * b₁) := by rw [ha', hb', map_mul]
  have hdvd : ϖ ∣ a₁ * b₁ := ⟨(s₁ : A) * (s₂ : A), by rw [← mul_assoc]; exact heqA.symm⟩
  rcases hϖ.dvd_mul.mp hdvd with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · right
    have hcancel : (s₁ : A) * (s₂ : A) = c * b₁ :=
      mul_left_cancel₀ hϖ.ne_zero (by rw [← mul_assoc, ← mul_assoc]; exact heqA)
    have hb₁_mem : b₁ ∈ P.primeCompl := by
      simp only [P, Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]; intro hpb
      rcases hϖ.dvd_mul.mp (hcancel ▸ dvd_mul_of_dvd_right hpb c) with h1 | h2
      · exact hs₁ h1
      · exact hs₂ h2
    rw [← hb]; refine isUnit_iff_exists_inv.mpr
      ⟨IsLocalization.mk' (Localization.AtPrime P) (s₂ : A) ⟨b₁, hb₁_mem⟩, ?_⟩
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul, one_mul]
    congr 1; exact mul_comm b₁ (s₂ : A)
  · left
    have hcancel : (s₁ : A) * (s₂ : A) = a₁ * c :=
      mul_left_cancel₀ hϖ.ne_zero (by
        calc ϖ * ((s₁ : A) * (s₂ : A)) = ϖ * (s₁ : A) * (s₂ : A) := (mul_assoc _ _ _).symm
          _ = a₁ * (ϖ * c) := heqA
          _ = ϖ * (a₁ * c) := by ring)
    have ha₁_mem : a₁ ∈ P.primeCompl := by
      simp only [P, Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]; intro hpa
      rcases hϖ.dvd_mul.mp (hcancel ▸ dvd_mul_of_dvd_left hpa c) with h1 | h2
      · exact hs₁ h1
      · exact hs₂ h2
    rw [← ha]; refine isUnit_iff_exists_inv.mpr
      ⟨IsLocalization.mk' (Localization.AtPrime P) (s₁ : A) ⟨a₁, ha₁_mem⟩, ?_⟩
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul, one_mul]
    congr 1; exact mul_comm a₁ (s₁ : A)

/-- Numerator of a negative rational `-(v : ℤ) / (d : ℤ)` whose denominator equals `d`. -/
theorem rat_num_eq_neg_of_den_eq {v d : ℕ} (hd : 0 < d) :
    let q : ℚ := (-(v : ℤ) : ℚ) / ((d : ℤ) : ℚ)
    q.den = d → q.num = -(v : ℤ) := by
  intro q hq_den
  have h1 : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  rw [hq_den] at h1; dsimp only [q] at h1
  have hdQ : ((d : ℤ) : ℚ) ≠ 0 := by positivity
  have h2 : (q.num : ℚ) = -((v : ℤ) : ℚ) := by
    calc (q.num : ℚ) = ((q.num : ℚ) / (d : ℚ)) * (d : ℚ) := (div_mul_cancel₀ _ hdQ).symm
      _ = (-((v : ℤ) : ℚ) / ((d : ℤ) : ℚ)) * ((d : ℤ) : ℚ) := by rw [h1]; norm_cast
      _ = -((v : ℤ) : ℚ) := div_mul_cancel₀ _ hdQ
  exact_mod_cast h2

/-- Unit slopes of a nonnegative Newton polygon are nonnegative to the right of a zero vertex. -/
theorem unitSlope_nonneg_of_ge_zero_point
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {f : R[X]} {j : ℕ}
    (hnonneg : ∀ n : ℕ, (0 : WithTop ℝ) ≤ (f.map (algebraMap R (FractionRing R))).newtonPolygon
      (IsDiscreteValuationRing.realAddVal R (FractionRing R)) n)
    (hFj_zero : (f.map (algebraMap R (FractionRing R))).newtonPolygon
      (IsDiscreteValuationRing.realAddVal R (FractionRing R)) j = 0)
    {k : ℕ} (hk : k ∈ finiteEdges ((f.map (algebraMap R (FractionRing R))).newtonPolygon
      (IsDiscreteValuationRing.realAddVal R (FractionRing R)))) (hkj : j ≤ k) :
    0 ≤ unitSlope ((f.map (algebraMap R (FractionRing R))).newtonPolygon
      (IsDiscreteValuationRing.realAddVal R (FractionRing R))) k := by
  set F := f.map (algebraMap R (FractionRing R)); obtain ⟨_, hk1_ne⟩ := mem_finiteEdges.mp hk
  have hj_fin : j ∈ finiteEdges
      (F.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R))) :=
    mem_finiteEdges.mpr ⟨by simp [hFj_zero],
      (F.isConvexSeq_newtonPolygon _).ne_top_of_le_of_le (by simp [hFj_zero]) hk1_ne
        (Nat.le_succ j) (Nat.add_le_add_right hkj 1)⟩
  have hj_slope : 0 ≤ unitSlope
      (F.newtonPolygon (IsDiscreteValuationRing.realAddVal R (FractionRing R))) j := by
    rw [unitSlope_def, hFj_zero, WithTop.untop₀_zero, sub_zero]
    have h1 := hnonneg (j + 1); obtain ⟨_, hj1_ne⟩ := mem_finiteEdges.mp hj_fin
    rw [← WithTop.coe_untop₀_of_ne_top hj1_ne, ← WithTop.coe_zero, WithTop.coe_le_coe] at h1
    exact h1
  exact hj_slope.trans ((F.isConvexSeq_newtonPolygon _).monotoneOn hj_fin hk hkj)

/-- An isolated affine segment `[a, b]` of rational slope `q` with `q.den = b - a` has lattice
multiplicity `1`. -/
theorem newtonLatticeMultiplicity_segment_eq_one
    {K : Type*} [Field K] {v : AddValuation K (WithTop ℝ)} {F : K[X]}
    {a b : ℕ} (hab : a < b) {q : ℚ} (hq_den : q.den = b - a) {c : ℝ}
    (hH_le : (fun n : ℕ ↦ (((c + (q : ℝ) * (n : ℝ) : ℝ) : WithTop ℝ))) ≤ F.newtonPolygon v)
    (hFa : F.newtonPolygon v a = (((c + (q : ℝ) * (a : ℝ) : ℝ) : WithTop ℝ)))
    (hFb : F.newtonPolygon v b = (((c + (q : ℝ) * (b : ℝ) : ℝ) : WithTop ℝ)))
    (hleft : ∀ k ∈ finiteEdges (F.newtonPolygon v), k < a →
      unitSlope (F.newtonPolygon v) k < (q : ℝ))
    (hright : ∀ k ∈ finiteEdges (F.newtonPolygon v), b ≤ k →
      (q : ℝ) < unitSlope (F.newtonPolygon v) k) :
    F.newtonLatticeMultiplicity v q = 1 := by
  let σ : ℝ := (q : ℝ)
  have hseg (n : ℕ) (han : a ≤ n) (hnb : n ≤ b) :
      F.newtonPolygon v n = (((c + σ * (n : ℝ) : ℝ) : WithTop ℝ)) :=
    (F.isConvexSeq_newtonPolygon v).eq_affine_of_affine_le hFa hFb han hnb (hH_le n)
  have hcount : (F.newtonSlopes v).count σ = b - a := by
    rw [Polynomial.newtonSlopes_def, Multiset.count_map]; simp_rw [eq_comm (a := σ)]
    rw [← Finset.filter_val, Finset.card_val]
    have hfilter : (F.finite_finiteEdges_newtonPolygon v).toFinset.filter
        (fun k ↦ unitSlope (F.newtonPolygon v) k = σ) = Finset.Ico a b := by
      ext k; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_Ico]
      constructor
      · rintro ⟨hk, hsk⟩; refine ⟨?_, ?_⟩
        · by_contra! hka; have := hleft k hk hka; linarith
        · by_contra! hbk; have := hright k hk hbk; linarith
      · rintro ⟨hak, hkb⟩
        have h1 := hseg k hak hkb.le; have h2 := hseg (k + 1) (by omega) hkb
        refine ⟨mem_finiteEdges.mpr ⟨h1 ▸ WithTop.coe_ne_top, h2 ▸ WithTop.coe_ne_top⟩, ?_⟩
        rw [unitSlope_def, h1, h2]; simp only [WithTop.untop₀_coe, Nat.cast_add, Nat.cast_one]; ring
    rw [hfilter, Nat.card_Ico]
  rw [Polynomial.newtonLatticeMultiplicity_def, hcount, hq_den, Nat.div_self (by omega)]

/-- Supporting-line data for the rightmost negative-slope segment `[l, j]` (`l < j`) of `f` over
a discrete valuation ring `R`. -/
theorem supporting_right_segment_data
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {f : R[X]} {l j vₗ : ℕ} (hlj : l < j)
    (hi : IsDiscreteValuationRing.addVal R (f.coeff j) = 0)
    (hvl_eq : IsDiscreteValuationRing.addVal R (f.coeff l) = (vₗ : ℕ∞))
    (hii : ∀ i < j, i ≠ l →
      ((j - i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff l) ≤
        ((j - l : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff i))
    (hiii : Nat.Coprime vₗ (j - l)) :
    let d : ℕ := j - l
    let q : ℚ := (-(vₗ : ℤ) : ℚ) / ((d : ℤ) : ℚ)
    let σ : ℝ := (q : ℝ)
    let F := f.map (algebraMap R (FractionRing R))
    let v := IsDiscreteValuationRing.realAddVal R (FractionRing R)
    q.den = d ∧ d ≤ (F.newtonSlopes v).count σ ∧
      (fun n : ℕ ↦ (((vₗ : ℝ) - σ * (l : ℝ) + σ * (n : ℝ) : ℝ) : WithTop ℝ)) ≤
        F.newtonPolygon v ∧
      (∀ n, l ≤ n → n ≤ j →
        F.newtonPolygon v n = (((vₗ : ℝ) - σ * (l : ℝ) + σ * (n : ℝ) : ℝ) : WithTop ℝ)) ∧
      (∀ k ∈ finiteEdges (F.newtonPolygon v), j ≤ k →
        0 ≤ unitSlope (F.newtonPolygon v) k) := by
  intro d q σ F v; have hd_pos : 0 < d := by omega
  have hq_den : q.den = d := by
    have hcop_int : Nat.Coprime (-(vₗ : ℤ)).natAbs d := by simpa using hiii
    have := Rat.den_div_eq_of_coprime (a := -(vₗ : ℤ)) (b := (d : ℤ))
      (by exact_mod_cast hd_pos) (by simpa using hcop_int)
    dsimp only [q]; exact_mod_cast this
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hσ_mul : σ * (d : ℝ) = -(vₗ : ℝ) := by dsimp only [σ, q]; push_cast; field_simp [hdR]
  have hj_eq : (j : ℝ) = (l : ℝ) + (d : ℝ) :=
    (congrArg (Nat.cast : ℕ → ℝ) (by omega : j = l + d)).trans (Nat.cast_add l d)
  let H : ℕ → WithTop ℝ := fun n ↦ (((vₗ : ℝ) - σ * (l : ℝ) + σ * (n : ℝ) : ℝ) : WithTop ℝ)
  have hH_le : H ≤ F.newtonPolygon v := by
    refine le_newtonPolygon (isConvexSeq_affine _ σ) fun n ↦ ?_
    simp only [H, F, v, Polynomial.coeff_map, IsDiscreteValuationRing.realAddVal_algebraMap]
    rcases eq_or_ne (f.coeff n) 0 with hfn0 | hfn_ne
    · simp [hfn0]
    · set v_n : ℕ := (IsDiscreteValuationRing.addVal R (f.coeff n)).toNat
      have hvn_eq : IsDiscreteValuationRing.addVal R (f.coeff n) = (v_n : ℕ∞) :=
        (ENat.natCast_toNat (mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hfn_ne)).symm
      rw [hvn_eq, ENat.map_natCast, WithTop.coe_le_coe,
        ← mul_le_mul_iff_of_pos_right (Nat.cast_pos.mpr hd_pos : (0 : ℝ) < d)]
      have hlin : ((vₗ : ℝ) - σ * (l : ℝ) + σ * (n : ℝ)) * (d : ℝ) =
          (vₗ : ℝ) * ((j : ℝ) - (n : ℝ)) := by
        calc ((vₗ : ℝ) - σ * (l : ℝ) + σ * (n : ℝ)) * (d : ℝ)
            = (vₗ : ℝ) * (d : ℝ) + (σ * (d : ℝ)) * ((n : ℝ) - (l : ℝ)) := by ring
          _ = (vₗ : ℝ) * ((l : ℝ) + (d : ℝ) - (n : ℝ)) := by rw [hσ_mul]; ring
          _ = (vₗ : ℝ) * ((j : ℝ) - (n : ℝ)) := by rw [hj_eq]
      rw [hlin]
      rcases lt_trichotomy n j with hnj | hnj_eq | hjn
      · rcases eq_or_ne n l with rfl | hnl
        · have hv_eq : vₗ = v_n := by exact_mod_cast hvl_eq.symm.trans hvn_eq
          rw [hv_eq, hj_eq, add_sub_cancel_left]
        · have hnat := hii n hnj hnl; rw [hvl_eq, hvn_eq] at hnat; norm_cast at hnat
          have hreal : ((j - n : ℕ) : ℝ) * (vₗ : ℝ) ≤ (d : ℝ) * (v_n : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub hnj.le] at hreal; linarith
      · subst hnj_eq; simp only [sub_self, mul_zero]; positivity
      · have hneg : (vₗ : ℝ) * ((j : ℝ) - (n : ℝ)) ≤ 0 := by
          have : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hjn
          nlinarith [Nat.cast_nonneg (α := ℝ) vₗ]
        have hnonneg : (0 : ℝ) ≤ (v_n : ℝ) * (d : ℝ) := by positivity
        linarith
  have hFl_eq : F.newtonPolygon v l = H l := le_antisymm ((F.newtonPolygon_le v l).trans_eq (by
    simp only [F, H, v, Polynomial.coeff_map, IsDiscreteValuationRing.realAddVal_algebraMap,
      hvl_eq, ENat.map_natCast, WithTop.coe_eq_coe]; ring)) (hH_le l)
  have hFj_eq : F.newtonPolygon v j = H j := by
    refine le_antisymm ?_ (hH_le j)
    refine (F.newtonPolygon_le v j).trans_eq ?_
    simp only [F, H, v, Polynomial.coeff_map, IsDiscreteValuationRing.realAddVal_algebraMap,
      hi, ENat.map_zero]
    have hzero : (vₗ : ℝ) - σ * (l : ℝ) + σ * (j : ℝ) = 0 := by
      calc (vₗ : ℝ) - σ * (l : ℝ) + σ * (j : ℝ)
          = (vₗ : ℝ) + σ * ((j : ℝ) - (l : ℝ)) := by ring
        _ = (vₗ : ℝ) + σ * (d : ℝ) := by rw [hj_eq]; ring
        _ = 0 := by rw [hσ_mul]; ring
    rw [Nat.cast_zero, WithTop.coe_eq_coe]; exact hzero.symm
  have hseg (n : ℕ) (hln : l ≤ n) (hnj : n ≤ j) : F.newtonPolygon v n = H n :=
    (F.isConvexSeq_newtonPolygon v).eq_affine_of_affine_le hFl_eq hFj_eq hln hnj (hH_le n)
  have hd_le_count : d ≤ (F.newtonSlopes v).count σ := by
    have hsub : Finset.Ico l j ⊆
        (F.finite_finiteEdges_newtonPolygon v).toFinset.filter
          (fun k ↦ unitSlope (F.newtonPolygon v) k = σ) := by
      intro k hk; obtain ⟨hlk, hkj⟩ := Finset.mem_Ico.mp hk
      have h1 := hseg k hlk hkj.le; have h2 := hseg (k + 1) (by omega) hkj
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨mem_finiteEdges.mpr ⟨h1 ▸ WithTop.coe_ne_top, h2 ▸ WithTop.coe_ne_top⟩, ?_⟩
      rw [unitSlope_def, h1, h2]
      simp only [H, WithTop.untop₀_coe, Nat.cast_add, Nat.cast_one]; ring
    have hcard := Finset.card_le_card hsub; rw [Nat.card_Ico] at hcard
    have hcount : ((F.finite_finiteEdges_newtonPolygon v).toFinset.filter
        (fun k ↦ unitSlope (F.newtonPolygon v) k = σ)).card = (F.newtonSlopes v).count σ := by
      rw [Polynomial.newtonSlopes_def, Multiset.count_map]; simp_rw [eq_comm (a := σ)]
      rw [← Finset.filter_val, Finset.card_val]
    omega
  have hnonneg_poly (n : ℕ) : (0 : WithTop ℝ) ≤ F.newtonPolygon v n := by
    have h0 : (fun m : ℕ ↦ (((0 + 0 * (m : ℝ) : ℝ) : WithTop ℝ))) ≤ F.newtonPolygon v :=
      le_newtonPolygon (isConvexSeq_affine 0 0) fun m ↦ by
        simp only [F, v, Polynomial.coeff_map, IsDiscreteValuationRing.realAddVal_algebraMap,
          zero_mul, add_zero, WithTop.coe_zero]
        cases IsDiscreteValuationRing.addVal R (f.coeff m) <;> simp
    simpa using h0 n
  have hFj_zero : F.newtonPolygon v j = 0 := by
    rw [hFj_eq]; simp only [H, hj_eq, WithTop.coe_eq_zero]; ring_nf; linarith [hσ_mul]
  exact ⟨hq_den, hd_le_count, hH_le, hseg, fun k hk hjk ↦
    unitSlope_nonneg_of_ge_zero_point (f := f) hnonneg_poly hFj_zero hk hjk⟩

/-! ### 1. Dumas's Newton Polygon Product Theorem (`\label{th:B}`) -/

section DumasProduct

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- **Dumas's Newton polygon product theorem (`\label{th:B}`, Minkowski sum form).** Over a
discrete valuation ring `R`, the Newton polygon of a product `f₁ * f₂` over `FractionRing R` is
the Minkowski sum of the Newton polygons of `f₁` and `f₂`. -/
theorem dumas_newtonPolygon_mul (f₁ f₂ : R[X]) :
    ((f₁ * f₂).map (algebraMap R (FractionRing R))).newtonPolygon
        (IsDiscreteValuationRing.realAddVal R (FractionRing R)) =
      minkowskiSum
        ((f₁.map (algebraMap R (FractionRing R))).newtonPolygon
          (IsDiscreteValuationRing.realAddVal R (FractionRing R)))
        ((f₂.map (algebraMap R (FractionRing R))).newtonPolygon
          (IsDiscreteValuationRing.realAddVal R (FractionRing R))) := by
  rw [Polynomial.map_mul]; exact Polynomial.newtonPolygon_mul _ _ _

/-- **Dumas's Newton slope additivity (`\label{th:B}`, general nonzero form).** For any two nonzero
polynomials `f₁, f₂ : R[X]` over a discrete valuation ring `R`, the finite Newton slope multiset of
`f₁ * f₂` is the multiset sum of those of `f₁` and `f₂`. -/
theorem dumas_newtonSlopes_mul {f₁ f₂ : R[X]} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    ((f₁ * f₂).map (algebraMap R (FractionRing R))).newtonSlopes
        (IsDiscreteValuationRing.realAddVal R (FractionRing R)) =
      (f₁.map (algebraMap R (FractionRing R))).newtonSlopes
          (IsDiscreteValuationRing.realAddVal R (FractionRing R)) +
        (f₂.map (algebraMap R (FractionRing R))).newtonSlopes
          (IsDiscreteValuationRing.realAddVal R (FractionRing R)) := by
  have hinj := IsFractionRing.injective R (FractionRing R)
  have hv : ∀ x : FractionRing R,
      IsDiscreteValuationRing.realAddVal R (FractionRing R) x = ⊤ → x = 0 :=
    fun _ ↦ IsDiscreteValuationRing.realAddVal_eq_top_iff.mp
  rw [Polynomial.map_mul]
  exact Polynomial.newtonSlopes_mul _ _ _
    (Polynomial.newtonPolygon_ne_top_of_ne_zero hv ((Polynomial.map_ne_zero_iff hinj).mpr hf₁))
    (Polynomial.newtonPolygon_ne_top_of_ne_zero hv ((Polynomial.map_ne_zero_iff hinj).mpr hf₂))

end DumasProduct

/-! ### 2. Lattice Points on Line Segments (`\label{L:1}`) -/

section LatticePoints

/-- **Lattice point count on a closed integer segment (`\label{L:1}`).** The set `S` of integer
lattice points on the closed segment joining `(x₁, y₁)` and `(x₂, y₂)` in `ℚ²` is finite and has
cardinality `1 + Nat.gcd (x₁ - x₂).natAbs (y₁ - y₂).natAbs`. -/
theorem latticePointCount_segment (x₁ y₁ x₂ y₂ : ℤ) :
    let S : Set (ℤ × ℤ) := {p : ℤ × ℤ | ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      (p.1 : ℚ) = x₁ + t * (x₂ - x₁) ∧ (p.2 : ℚ) = y₁ + t * (y₂ - y₁)}
    S.Finite ∧ S.ncard = 1 + Nat.gcd (x₁ - x₂).natAbs (y₁ - y₂).natAbs := by
  intro S; set dx : ℤ := x₂ - x₁; set dy : ℤ := y₂ - y₁
  rw [show Nat.gcd (x₁ - x₂).natAbs (y₁ - y₂).natAbs = Nat.gcd dx.natAbs dy.natAbs by
    rw [show (x₁ - x₂).natAbs = dx.natAbs by rw [← Int.natAbs_neg]; congr 1; ring,
      show (y₁ - y₂).natAbs = dy.natAbs by rw [← Int.natAbs_neg]; congr 1; ring]]
  set d : ℕ := Nat.gcd dx.natAbs dy.natAbs
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hdx0 : (x₂ : ℚ) - (x₁ : ℚ) = 0 := by
      exact_mod_cast Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left hd0)
    have hdy0 : (y₂ : ℚ) - (y₁ : ℚ) = 0 := by
      exact_mod_cast Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right hd0)
    have hS : S = {(x₁, y₁)} := by
      ext ⟨px, py⟩
      simp only [S, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, hdx0, hdy0]
      exact ⟨fun ⟨_, _, _, hpx, hpy⟩ ↦
        ⟨by simp only [mul_zero, add_zero, Int.cast_inj] at hpx; exact hpx,
         by simp only [mul_zero, add_zero, Int.cast_inj] at hpy; exact hpy⟩,
        fun ⟨hpx, hpy⟩ ↦ ⟨0, le_rfl, zero_le_one, by simp [hpx], by simp [hpy]⟩⟩
    rw [hS, hd0, add_zero]; exact ⟨Set.finite_singleton _, Set.ncard_singleton _⟩
  · set ux : ℤ := dx / (d : ℤ); set uy : ℤ := dy / (d : ℤ)
    have hux : (d : ℤ) * ux = dx :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
    have huy : (d : ℤ) * uy = dy :=
      Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
    have hcop : Nat.Coprime ux.natAbs uy.natAbs := by
      rw [show ux.natAbs = dx.natAbs / d from Nat.eq_div_of_mul_eq_right hdpos.ne'
            (by have := congrArg Int.natAbs hux; simpa [Int.natAbs_mul] using this),
          show uy.natAbs = dy.natAbs / d from Nat.eq_div_of_mul_eq_right hdpos.ne'
            (by have := congrArg Int.natAbs huy; simpa [Int.natAbs_mul] using this)]
      exact Nat.coprime_div_gcd_div_gcd hdpos
    have hxy_ne : ux ≠ 0 ∨ uy ≠ 0 := by by_contra! hboth; simp [hboth.1, hboth.2] at hcop
    let f : ℕ → ℤ × ℤ := fun i ↦ (x₁ + (i : ℤ) * ux, y₁ + (i : ℤ) * uy)
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      simp only [f, Prod.mk.injEq, add_right_inj] at hij
      rcases hxy_ne with hux0 | huy0
      · exact Nat.cast_injective (mul_right_cancel₀ hux0 hij.1)
      · exact Nat.cast_injective (mul_right_cancel₀ huy0 hij.2)
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
    have hS : S = ((Finset.range (d + 1)).image f : Set (ℤ × ℤ)) := by
      ext ⟨px, py⟩
      simp only [S, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
        Set.mem_Iio, f, Prod.mk.injEq]
      constructor
      · rintro ⟨t, ht0, ht1, hpx, hpy⟩
        have hnum_nonneg : 0 ≤ t.num := Rat.num_nonneg.mpr ht0
        have hnum_le_den : t.num ≤ (t.den : ℤ) := by
          have : (t.num : ℚ) / (t.den : ℚ) ≤ 1 := by simpa [Rat.num_div_den] using ht1
          exact_mod_cast (div_le_one (Nat.cast_pos.mpr t.den_pos)).mp this
        have hrel (p x u : ℤ) (hp : (p : ℚ) = x + t * ((d : ℤ) * u : ℤ)) :
            (p - x) * (t.den : ℤ) = t.num * (d : ℤ) * u := by
          have hdenQ : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_pos.ne'
          have h1 : ((p - x : ℤ) : ℚ) * (t.den : ℚ) = (t.num : ℚ) * ((d : ℤ) * u : ℤ) := by
            rw [← Rat.num_div_den t] at hp; push_cast at hp ⊢; field_simp [hdenQ] at hp; linarith
          push_cast at h1
          have h2 : (((p - x) * (t.den : ℤ) : ℤ) : ℚ) =
              ((t.num * ((d : ℤ) * u) : ℤ) : ℚ) := by push_cast; exact h1
          exact (Int.cast_injective h2).trans (mul_assoc _ _ _).symm
        rw [show (x₂ : ℚ) - (x₁ : ℚ) = ((d : ℤ) * ux : ℤ) by exact_mod_cast hux.symm] at hpx
        rw [show (y₂ : ℚ) - (y₁ : ℚ) = ((d : ℤ) * uy : ℤ) by exact_mod_cast huy.symm] at hpy
        have hrel_x := hrel px x₁ ux hpx; have hrel_y := hrel py y₁ uy hpy
        have hdvd_den (p x u : ℤ) (hr : (p - x) * (t.den : ℤ) = t.num * (d : ℤ) * u) :
            t.den ∣ d * u.natAbs := by
          have hdvd1 : t.den ∣ t.num.natAbs * (d * u.natAbs) := by
            have h1 := congrArg Int.natAbs hr
            simp only [Int.natAbs_mul, Int.natAbs_natCast, mul_assoc] at h1
            exact ⟨(p - x).natAbs, by linarith [h1]⟩
          exact (Nat.Coprime.symm t.reduced).dvd_of_dvd_mul_left hdvd1
        obtain ⟨m, hm⟩ : t.den ∣ d := by
          have h1 : t.den ∣ Nat.gcd (d * ux.natAbs) (d * uy.natAbs) :=
            Nat.dvd_gcd (hdvd_den px x₁ ux hrel_x) (hdvd_den py y₁ uy hrel_y)
          rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at h1; exact h1
        have hdenZ : (t.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_pos.ne'
        refine ⟨t.num.toNat * m, ?_, ?_, ?_⟩
        · have hnum_lt : t.num.toNat ≤ t.den := by
            exact_mod_cast (Int.toNat_of_nonneg hnum_nonneg ▸ hnum_le_den :
              (t.num.toNat : ℤ) ≤ t.den)
          have : t.num.toNat * m ≤ d := by rw [hm]; exact Nat.mul_le_mul_right m hnum_lt
          omega
        · have h1 : (px - x₁) * (t.den : ℤ) =
              ((t.num.toNat * m : ℕ) : ℤ) * ux * (t.den : ℤ) := by
            rw [hrel_x, hm, Nat.cast_mul, Nat.cast_mul, Int.ofNat_toNat,
              max_eq_left hnum_nonneg]; ring
          linarith [mul_right_cancel₀ hdenZ h1]
        · have h1 : (py - y₁) * (t.den : ℤ) =
              ((t.num.toNat * m : ℕ) : ℤ) * uy * (t.den : ℤ) := by
            rw [hrel_y, hm, Nat.cast_mul, Nat.cast_mul, Int.ofNat_toNat,
              max_eq_left hnum_nonneg]; ring
          linarith [mul_right_cancel₀ hdenZ h1]
      · rintro ⟨i, hi, rfl, rfl⟩
        refine ⟨(i : ℚ) / (d : ℚ), by positivity, ?_, ?_, ?_⟩
        · rw [div_le_one (Nat.cast_pos.mpr hdpos)]; exact_mod_cast Nat.lt_succ_iff.mp hi
        · rw [show (x₂ : ℚ) - (x₁ : ℚ) = (d : ℚ) * (ux : ℚ) by exact_mod_cast hux.symm]
          push_cast; field_simp [hdQ]
        · rw [show (y₂ : ℚ) - (y₁ : ℚ) = (d : ℚ) * (uy : ℚ) by exact_mod_cast huy.symm]
          push_cast; field_simp [hdQ]
    rw [hS]; refine ⟨Finset.finite_toSet _, ?_⟩
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hf_inj, Finset.card_range, add_comm]

/-- **Characterization of lattice-point-free segments (`\label{L:1}`, remark).** A non-degenerate
closed integer segment joining `(x₁, y₁)` and `(x₂, y₂)` contains no lattice points other than its
endpoints if and only if `(x₁ - x₂).natAbs` and `(y₁ - y₂).natAbs` are coprime. -/
theorem no_interior_latticePoints_iff_coprime {x₁ y₁ x₂ y₂ : ℤ} (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    {p : ℤ × ℤ | ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
        (p.1 : ℚ) = x₁ + t * (x₂ - x₁) ∧ (p.2 : ℚ) = y₁ + t * (y₂ - y₁)} =
      {(x₁, y₁), (x₂, y₂)} ↔
    Nat.Coprime (x₁ - x₂).natAbs (y₁ - y₂).natAbs := by
  set S : Set (ℤ × ℤ) := {p : ℤ × ℤ | ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
    (p.1 : ℚ) = x₁ + t * (x₂ - x₁) ∧ (p.2 : ℚ) = y₁ + t * (y₂ - y₁)}
  obtain ⟨hfin, hcard⟩ := latticePointCount_segment x₁ y₁ x₂ y₂
  have hsub : {(x₁, y₁), (x₂, y₂)} ⊆ S := fun p hp ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ⟨0, le_rfl, zero_le_one, by simp, by simp⟩
    · exact ⟨1, zero_le_one, le_rfl, by simp, by simp⟩
  have hpair_card : ({(x₁, y₁), (x₂, y₂)} : Set (ℤ × ℤ)).ncard = 2 := Set.ncard_pair hne
  have hcard' : S.ncard = 1 + Nat.gcd (x₁ - x₂).natAbs (y₁ - y₂).natAbs := hcard
  constructor
  · intro hEq; have h2 : 2 = 1 + Nat.gcd (x₁ - x₂).natAbs (y₁ - y₂).natAbs := by
      rw [← hcard', hEq, hpair_card]
    exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  · intro hcop
    have hS2 : S.ncard ≤ ({(x₁, y₁), (x₂, y₂)} : Set (ℤ × ℤ)).ncard := by
      rw [hcard', hcop.gcd_eq_one, hpair_card]
    exact (Set.eq_of_subset_of_ncard_le hsub hS2 hfin).symm

end LatticePoints

/-! ### 3. Generalized Dumas Factorization and Irreducibility (`\label{th:1}`, `\label{th:A}`,
`\label{c:1}`) -/

section GeneralizedDumas

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private lemma addVal_coeff_l_ne_top_of_coprime {f : R[X]} {l j : ℕ} (hd2 : 2 ≤ j - l)
    (hiii : Nat.Coprime (IsDiscreteValuationRing.addVal R (f.coeff l)).toNat (j - l)) :
    IsDiscreteValuationRing.addVal R (f.coeff l) ≠ ⊤ := by
  intro htop; rw [htop, ENat.toNat_top] at hiii
  have h1 : j - l = 1 := (Nat.coprime_zero_left (j - l)).mp hiii; omega

private theorem natDegree_ge_of_supporting_segment {f : R[X]} {l j : ℕ}
    (hlj : l + 1 ≤ j) (hj : j ≤ f.natDegree)
    (hi : IsDiscreteValuationRing.addVal R (f.coeff j) = 0)
    (hii : ∀ i < j, i ≠ l →
      ((j - i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff l) ≤
        ((j - l : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff i))
    (hiii : Nat.Coprime (IsDiscreteValuationRing.addVal R (f.coeff l)).toNat (j - l))
    {f₁ f₂ : R[X]} (hf_mul : f = f₁ * f₂) :
    j - l ≤ f₁.natDegree ∨ j - l ≤ f₂.natDegree := by
  have hfj_ne : f.coeff j ≠ 0 := fun h0 ↦ by simp [h0] at hi
  have hf_ne : f ≠ 0 := fun h0 ↦ hfj_ne (by simp [h0])
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ hf_ne (by simp [hf_mul, h0])
  have hf₂_ne : f₂ ≠ 0 := fun h0 ↦ hf_ne (by simp [hf_mul, h0])
  have hdeg_sum : f₁.natDegree + f₂.natDegree = f.natDegree := by
    rw [hf_mul, Polynomial.natDegree_mul hf₁_ne hf₂_ne]
  set d : ℕ := j - l; have hd_pos : 0 < d := by omega
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with hd1 | hd2
  · have : f₁.natDegree + f₂.natDegree ≥ 1 := by omega
    omega
  · set v_l : ℕ := (IsDiscreteValuationRing.addVal R (f.coeff l)).toNat
    have hvl_eq : IsDiscreteValuationRing.addVal R (f.coeff l) = (v_l : ℕ∞) :=
      (ENat.natCast_toNat (addVal_coeff_l_ne_top_of_coprime hd2 hiii)).symm
    obtain ⟨hq_den, hd_le_count, _, _, _⟩ :=
      supporting_right_segment_data (by omega : l < j) hi hvl_eq hii hiii
    set F := f.map (algebraMap R (FractionRing R))
    set F₁ := f₁.map (algebraMap R (FractionRing R))
    set F₂ := f₂.map (algebraMap R (FractionRing R))
    have hinj := IsFractionRing.injective R (FractionRing R)
    have hv_zero : ∀ x : FractionRing R,
        IsDiscreteValuationRing.realAddVal R (FractionRing R) x = ⊤ → x = 0 :=
      fun _ ↦ IsDiscreteValuationRing.realAddVal_eq_top_iff.mp
    let q : ℚ := (-(v_l : ℤ) : ℚ) / ((d : ℤ) : ℚ); let σ : ℝ := (q : ℝ)
    have hq_den' : q.den = d := hq_den
    have hd_le' :
        d ≤ (F.newtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).count σ :=
      hd_le_count
    have hcount_add :
        (F.newtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).count σ =
          (F₁.newtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).count σ +
            (F₂.newtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R))).count σ := by
      have hF_mul : F = F₁ * F₂ := by simp [F, F₁, F₂, hf_mul]
      rw [hF_mul, Polynomial.newtonSlopes_mul _ _ _
        (Polynomial.newtonPolygon_ne_top_of_ne_zero hv_zero
          ((Polynomial.map_ne_zero_iff hinj).mpr hf₁_ne))
        (Polynomial.newtonPolygon_ne_top_of_ne_zero hv_zero
          ((Polynomial.map_ne_zero_iff hinj).mpr hf₂_ne)),
        Multiset.count_add]
    have hpos_or :
        0 < (F₁.newtonSlopes
          (IsDiscreteValuationRing.realAddVal R (FractionRing R))).count σ ∨
        0 < (F₂.newtonSlopes
          (IsDiscreteValuationRing.realAddVal R (FractionRing R))).count σ := by
      omega
    have hbound_of_pos : ∀ (g : R[X]), g ≠ 0 →
        0 < ((g.map (algebraMap R (FractionRing R))).newtonSlopes
          (IsDiscreteValuationRing.realAddVal R (FractionRing R))).count σ → d ≤ g.natDegree := by
      intro g hg hpos; set G := g.map (algebraMap R (FractionRing R))
      have hdvd : d ∣ (G.newtonSlopes
          (IsDiscreteValuationRing.realAddVal R (FractionRing R))).count σ := by
        rw [← hq_den']
        exact Polynomial.den_dvd_count_newtonSlopes
          (IsDiscreteValuationRing.exists_int_realAddVal) G q
      have hle1 := Nat.le_of_dvd hpos hdvd
      have hle2 := Multiset.count_le_card σ
        (G.newtonSlopes (IsDiscreteValuationRing.realAddVal R (FractionRing R)))
      have hle3 : (G.newtonSlopes
          (IsDiscreteValuationRing.realAddVal R (FractionRing R))).card ≤ G.natDegree := by
        rw [Polynomial.card_newtonSlopes G _ hv_zero]; exact Nat.sub_le _ _
      have hdegG : G.natDegree = g.natDegree := Polynomial.natDegree_map_eq_of_injective hinj g
      omega
    rcases hpos_or with hpos₁ | hpos₂
    · exact Or.inl (hbound_of_pos f₁ hf₁_ne hpos₁)
    · exact Or.inr (hbound_of_pos f₂ hf₂_ne hpos₂)

/-- **Generalized Dumas factorization theorem (`\label{th:1}`, part 1).** Let `R` be a discrete
valuation ring and `f : R[X]` (primitivity is not required for the degree bound). Suppose there
exist indices `l, j` with `l + 1 ≤ j` and `j ≤ f.natDegree` such that:
1. `addVal R (f.coeff j) = 0`,
2. `((j - i : ℕ) : ℕ∞) * addVal R (f.coeff l) < ((j - l : ℕ) : ℕ∞) * addVal R (f.coeff i)` for
   all `i < j` with `i ≠ l`, and
3. `Nat.Coprime (addVal R (f.coeff l)).toNat (j - l)`.
Then every factorization `f = f₁ * f₂` in `R[X]` satisfies `j - l ≤ f₁.natDegree` or
`j - l ≤ f₂.natDegree`. -/
theorem generalized_dumas_factor_degree (f : R[X]) (l j : ℕ)
    (hlj : l + 1 ≤ j) (hj : j ≤ f.natDegree)
    (hi : IsDiscreteValuationRing.addVal R (f.coeff j) = 0)
    (hii : ∀ i < j, i ≠ l →
      ((j - i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff l) <
        ((j - l : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff i))
    (hiii : Nat.Coprime (IsDiscreteValuationRing.addVal R (f.coeff l)).toNat (j - l))
    {f₁ f₂ : R[X]} (hf_mul : f = f₁ * f₂) :
    j - l ≤ f₁.natDegree ∨ j - l ≤ f₂.natDegree :=
  natDegree_ge_of_supporting_segment hlj hj hi
    (fun i hi_lt hi_ne ↦ (hii i hi_lt hi_ne).le) hiii hf_mul

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem isUnit_of_isPrimitive_of_dvd_of_natDegree_eq_zero {f g : R[X]}
    (hf_prim : f.IsPrimitive) (hdvd : g ∣ f) (hg_deg : g.natDegree = 0) : IsUnit g := by
  have hg_prim : g.IsPrimitive := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr
    fun c hc ↦ Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hf_prim c (dvd_trans hc hdvd)
  rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg] at hg_prim ⊢
  exact Polynomial.isUnit_C.mpr
    (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hg_prim (g.coeff 0) dvd_rfl)

/-- **Generalized Dumas irreducibility criterion over a discrete valuation ring.** When
`j = f.natDegree` and `l = 0`, any primitive polynomial `f : R[X]` satisfying the strict slope
and coprimality conditions is irreducible in `R[X]`. -/
theorem generalized_dumas_irreducible_of_eq (f : R[X]) (hf : f.IsPrimitive)
    (hdeg : 1 ≤ f.natDegree)
    (hi : IsDiscreteValuationRing.addVal R (f.coeff f.natDegree) = 0)
    (hii : ∀ i < f.natDegree, i ≠ 0 →
      ((f.natDegree - i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff 0) <
        (f.natDegree : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff i))
    (hiii : Nat.Coprime (IsDiscreteValuationRing.addVal R (f.coeff 0)).toNat f.natDegree) :
    Irreducible f := by
  have hf_ne : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun f₁ f₂ hmul ↦ ?_⟩
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ hf_ne (by simp [hmul, h0])
  have hf₂_ne : f₂ ≠ 0 := fun h0 ↦ hf_ne (by simp [hmul, h0])
  have hdeg_sum : f₁.natDegree + f₂.natDegree = f.natDegree := by
    rw [hmul, Polynomial.natDegree_mul hf₁_ne hf₂_ne]
  have hge := generalized_dumas_factor_degree f 0 f.natDegree hdeg le_rfl hi
    (fun i hi_lt hi_ne ↦ by simpa using hii i hi_lt hi_ne) (by simpa using hiii) hmul
  rw [Nat.sub_zero] at hge
  rcases hge with h1 | h2
  · right; have h20 : f₂.natDegree = 0 := Nat.eq_zero_of_le_zero (by linarith [h1, hdeg_sum])
    exact isUnit_of_isPrimitive_of_dvd_of_natDegree_eq_zero hf ⟨f₁, by rw [hmul, mul_comm]⟩ h20
  · left; have h10 : f₁.natDegree = 0 := Nat.eq_zero_of_le_zero (by linarith [h2, hdeg_sum])
    exact isUnit_of_isPrimitive_of_dvd_of_natDegree_eq_zero hf ⟨f₂, hmul⟩ h10

/-- **Dumas's irreducibility criterion over a discrete valuation ring.** A primitive polynomial
`f : R[X]` over a discrete valuation ring `R` such that `v(a_n) = 0`,
`v(a_0) / n < v(a_i) / (n - i)` for `1 ≤ i ≤ n - 1`, and `gcd(v(a_0), n) = 1` (where
`n = f.natDegree`) is irreducible in `R[X]`. -/
theorem dumas_irreducible_dvr (f : R[X]) (hf : f.IsPrimitive)
    (hi : IsDiscreteValuationRing.addVal R (f.coeff f.natDegree) = 0)
    (hii : ∀ i < f.natDegree, i ≠ 0 →
      ((f.natDegree - i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff 0) <
        (f.natDegree : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff i))
    (hiii : Nat.Coprime (IsDiscreteValuationRing.addVal R (f.coeff 0)).toNat f.natDegree) :
    Irreducible f := by
  have hdeg : 1 ≤ f.natDegree := by
    by_contra! h0; have hdeg0 : f.natDegree = 0 := by omega
    have hi0 : IsDiscreteValuationRing.addVal R (f.coeff 0) = 0 := hdeg0 ▸ hi
    rw [hdeg0, hi0, ENat.toNat_zero] at hiii; exact Nat.not_coprime_zero_zero hiii
  exact generalized_dumas_irreducible_of_eq f hf hdeg hi hii hiii

/-- **Non-strict factor-degree bound over a discrete valuation ring.** Replacing the strict slope
condition by the non-strict bound `v(a_l) ≤ ((j - l) / j) * v(a_i)` for all `i < j` with `i ≠ l`,
every factorization `f = f₁ * f₂` in `R[X]` still has a factor of degree at least `j - l`. -/
theorem generalized_dumas_factor_degree_of_le (f : R[X]) (l j : ℕ)
    (hlj : l + 1 ≤ j) (hj : j ≤ f.natDegree)
    (hi : IsDiscreteValuationRing.addVal R (f.coeff j) = 0)
    (hii : ∀ i < j, i ≠ l →
      (j : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff l) ≤
        ((j - l : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff i))
    (hiii : Nat.Coprime (IsDiscreteValuationRing.addVal R (f.coeff l)).toNat (j - l))
    {f₁ f₂ : R[X]} (hf_mul : f = f₁ * f₂) :
    j - l ≤ f₁.natDegree ∨ j - l ≤ f₂.natDegree := by
  refine natDegree_ge_of_supporting_segment hlj hj hi (fun i hi_lt hi_ne ↦ ?_) hiii hf_mul
  exact (mul_le_mul_left (Nat.cast_le.mpr (Nat.sub_le j i)) _).trans (hii i hi_lt hi_ne)

/-- **Non-strict irreducibility criterion over a discrete valuation ring.** When `j = f.natDegree`
and `l = 0`, any primitive polynomial `f : R[X]` satisfying `v(a_n) = 0`, `v(a_0) ≤ v(a_i)` for
`1 ≤ i ≤ n - 1`, and `gcd(v(a_0), n) = 1` is irreducible in `R[X]`. -/
theorem generalized_dumas_irreducible_of_le (f : R[X]) (hf : f.IsPrimitive)
    (hdeg : 1 ≤ f.natDegree)
    (hi : IsDiscreteValuationRing.addVal R (f.coeff f.natDegree) = 0)
    (hii : ∀ i < f.natDegree, i ≠ 0 →
      (f.natDegree : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff 0) ≤
        (f.natDegree : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff i))
    (hiii : Nat.Coprime (IsDiscreteValuationRing.addVal R (f.coeff 0)).toNat f.natDegree) :
    Irreducible f := by
  have hf_ne : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun f₁ f₂ hmul ↦ ?_⟩
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ hf_ne (by simp [hmul, h0])
  have hf₂_ne : f₂ ≠ 0 := fun h0 ↦ hf_ne (by simp [hmul, h0])
  have hdeg_sum : f₁.natDegree + f₂.natDegree = f.natDegree := by
    rw [hmul, Polynomial.natDegree_mul hf₁_ne hf₂_ne]
  have hge := generalized_dumas_factor_degree_of_le f 0 f.natDegree hdeg le_rfl hi
    (fun i hi_lt hi_ne ↦ by simpa using hii i hi_lt hi_ne) (by simpa using hiii) hmul
  rw [Nat.sub_zero] at hge
  rcases hge with h1 | h2
  · right; have h20 : f₂.natDegree = 0 := Nat.eq_zero_of_le_zero (by linarith [h1, hdeg_sum])
    exact isUnit_of_isPrimitive_of_dvd_of_natDegree_eq_zero hf ⟨f₁, by rw [hmul, mul_comm]⟩ h20
  · left; have h10 : f₁.natDegree = 0 := Nat.eq_zero_of_le_zero (by linarith [h2, hdeg_sum])
    exact isUnit_of_isPrimitive_of_dvd_of_natDegree_eq_zero hf ⟨f₂, hmul⟩ h10

end GeneralizedDumas

/-! ### 4. Sharpness of the Factor-Degree Bound (Remark after `\label{th:1}`) -/

section Sharpness

/-- **Sharpness of the factor-degree bound over any discrete valuation ring.** Over any discrete
valuation ring `R` with uniformizer `ϖ` and indices `1 ≤ l < j` satisfying `l ≠ j - l` and
`(j - l) ^ 2 < j`, the polynomial
`f = (1 + X ^ (j - l)) * (C (ϖ ^ l) + C (ϖ ^ (j - l - 1)) * X ^ l +`
`C (1 - ϖ ^ (j - l - 1)) * X ^ j + X ^ (j + l))`
is primitive of degree `2 * j`, satisfies the generalized Dumas valuation and coprimality
hypotheses, and admits the factor `1 + X ^ (j - l)` of exact degree `j - l`. -/
theorem sharpness_generalized_dumas_dvr {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) {l j : ℕ}
    (hl : 1 ≤ l) (hlj : l < j) (hne : l ≠ j - l) (hsq : (j - l) ^ 2 < j) :
    let g₁ : R[X] := 1 + X ^ (j - l)
    let g₂ : R[X] := C (ϖ ^ l) + C (ϖ ^ (j - l - 1)) * X ^ l +
      C (1 - ϖ ^ (j - l - 1)) * X ^ j + X ^ (j + l)
    let f : R[X] := g₁ * g₂
    f.natDegree = 2 * j ∧ f.IsPrimitive ∧
      IsDiscreteValuationRing.addVal R (f.coeff j) = 0 ∧
      (∀ i < j, i ≠ l →
        ((j - i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff l) <
          ((j - l : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff i)) ∧
      Nat.Coprime (IsDiscreteValuationRing.addVal R (f.coeff l)).toNat (j - l) ∧
      g₁ ∣ f ∧ g₁.natDegree = j - l := by
  intro g₁ g₂ f; set d : ℕ := j - l; have hd_pos : 0 < d := by omega
  have hg₁_monic : g₁.Monic := by
    dsimp only [g₁]; rw [add_comm]; exact Polynomial.monic_X_pow_add_C 1 hd_pos.ne'
  have hg₁_deg : g₁.natDegree = d := by
    dsimp only [g₁]; rw [add_comm]; exact Polynomial.natDegree_X_pow_add_C
  have hg₂_lt : (C (ϖ ^ l) + C (ϖ ^ (j - l - 1)) * X ^ l +
      C (1 - ϖ ^ (j - l - 1)) * X ^ j : R[X]).degree < ((X ^ (j + l) : R[X])).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.degree_C_le).trans_lt (WithBot.coe_lt_coe.mpr (Nat.add_pos_right j hl))
      · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.lt_add_of_pos_left (by omega : 0 < j)))
    · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_add_of_pos_right hl))
  have hg₂_monic : g₂.Monic := by
    dsimp only [g₂]; rw [add_comm]
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one (j + l) ?_ ?_
    · have hdeg : (X ^ (j + l) + (C (ϖ ^ l) + C (ϖ ^ (j - l - 1)) * X ^ l +
          C (1 - ϖ ^ (j - l - 1)) * X ^ j)).degree = ((j + l : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_add_eq_left_of_degree_lt hg₂_lt, Polynomial.degree_X_pow]
      exact (Polynomial.natDegree_eq_of_degree_eq_some hdeg).le
    · have hdeg_lt : (C (ϖ ^ l) + C (ϖ ^ (j - l - 1)) * X ^ l +
          C (1 - ϖ ^ (j - l - 1)) * X ^ j : R[X]).degree < ((j + l : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_X_pow] at hg₂_lt; exact hg₂_lt
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_eq_zero_of_degree_lt hdeg_lt, add_zero]
  have hg₂_deg : g₂.natDegree = j + l := by
    have hdeg : g₂.degree = ((j + l : ℕ) : WithBot ℕ) := by
      dsimp only [g₂]
      rw [add_comm, Polynomial.degree_add_eq_left_of_degree_lt hg₂_lt, Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hf_monic : f.Monic := hg₁_monic.mul hg₂_monic
  have hf_deg : f.natDegree = 2 * j := by
    change (g₁ * g₂).natDegree = 2 * j
    rw [hg₁_monic.natDegree_mul hg₂_monic, hg₁_deg, hg₂_deg]; omega
  have hf_expand : f =
      C (ϖ ^ l) + C (ϖ ^ l) * X ^ d + C (ϖ ^ (d - 1)) * X ^ l +
        X ^ j + X ^ (j + l) + C (1 - ϖ ^ (d - 1)) * X ^ (2 * j - l) + X ^ (2 * j) := by
    dsimp only [f, g₁, g₂, d]
    have hx1 : (X ^ d : R[X]) * X ^ l = X ^ j := by rw [← pow_add, show d + l = j by omega]
    calc (1 + X ^ d) * (C (ϖ ^ l) + C (ϖ ^ (d - 1)) * X ^ l +
            C (1 - ϖ ^ (d - 1)) * X ^ j + X ^ (j + l))
        = C (ϖ ^ l) + C (ϖ ^ l) * X ^ d + C (ϖ ^ (d - 1)) * X ^ l +
            (C (1 - ϖ ^ (d - 1)) + C (ϖ ^ (d - 1))) * X ^ j +
            X ^ (j + l) + C (1 - ϖ ^ (d - 1)) * (X ^ d * X ^ j) + X ^ d * X ^ (j + l) := by
          linear_combination (Polynomial.C (ϖ ^ (d - 1)) : R[X]) * hx1
      _ = _ := by
          rw [← map_add, sub_add_cancel, map_one, one_mul, ← pow_add X d j, ← pow_add X d (j + l),
            show d + j = 2 * j - l by omega, show d + (j + l) = 2 * j by omega]
  have hcoeff_lt (i : ℕ) (hij : i < j) :
      f.coeff i = (if i = 0 then ϖ ^ l else 0) + (if i = d then ϖ ^ l else 0) +
        (if i = l then ϖ ^ (d - 1) else 0) := by
    rw [hf_expand]; simp only [Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]
    have h1 : i ≠ j := by omega
    have h2 : i ≠ j + l := by omega
    have h3 : i ≠ 2 * j - l := by omega
    have h4 : i ≠ 2 * j := by omega
    simp [h1, h2, h3, h4]
  have hcoeff_j : f.coeff j = 1 := by
    rw [hf_expand]; simp only [Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]
    have h1 : j ≠ 0 := by omega
    have h2 : j ≠ d := by omega
    have h3 : j ≠ l := by omega
    have h4 : j ≠ 2 * j - l := by omega
    have h5 : j ≠ 2 * j := by omega
    have h6 : l ≠ 0 := by omega
    simp [h1, h2, h3, h4, h5, h6]
  have hval_j : IsDiscreteValuationRing.addVal R (f.coeff j) = 0 := by
    rw [hcoeff_j, IsDiscreteValuationRing.addVal_one]
  have hval_l : IsDiscreteValuationRing.addVal R (f.coeff l) = ((d - 1 : ℕ) : ℕ∞) := by
    rw [hcoeff_lt l hlj]
    have h1 : l ≠ 0 := by omega
    simp [h1, hne, hϖ.addVal_pow]
  have hval_0 : IsDiscreteValuationRing.addVal R (f.coeff 0) = (l : ℕ∞) := by
    rw [hcoeff_lt 0 (by omega)]
    have h1 : (0 : ℕ) ≠ d := by omega
    have h2 : (0 : ℕ) ≠ l := by omega
    simp [h1, h2, hϖ.addVal_pow]
  have hval_d : IsDiscreteValuationRing.addVal R (f.coeff d) = (l : ℕ∞) := by
    rw [hcoeff_lt d (by omega)]
    have h1 : d ≠ 0 := by omega
    simp [h1, hne.symm, hϖ.addVal_pow]
  refine ⟨hf_deg, hf_monic.isPrimitive, hval_j, fun i hi_lt hi_ne ↦ ?_, ?_, ⟨g₂, rfl⟩, hg₁_deg⟩
  · rw [hval_l]
    by_cases hi0 : i = 0
    · subst hi0; rw [hval_0, Nat.sub_zero]; norm_cast
      have hsq' : d * d < j := by simpa [sq] using hsq
      have hj_eq : j = l + d := by omega
      set m : ℕ := d - 1; have hd1 : d = m + 1 := (Nat.sub_add_cancel hd_pos).symm
      rw [hj_eq, hd1] at hsq' ⊢; nlinarith
    · by_cases hid : i = d
      · subst hid; rw [hval_d, show j - d = l by omega]; norm_cast
        have hmul_id : l * (d - 1) + l = d * l := by
          conv_rhs => rw [← Nat.sub_add_cancel hd_pos]
          ring
        omega
      · have hci0 : f.coeff i = 0 := by rw [hcoeff_lt i hi_lt]; simp [hi0, hid, hi_ne]
        rw [hci0, IsDiscreteValuationRing.addVal_zero,
          ENat.mul_top (Nat.cast_ne_zero.mpr hd_pos.ne')]
        exact ENat.natCast_lt_top _
  · rw [hval_l, ENat.toNat_natCast, ← show d - 1 + 1 = d from Nat.sub_add_cancel hd_pos]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

/-- **Counterexample to the omitted `(j - l) ^ 2 < j` condition in the sharpness family.** For
`l = 1` and `j = 4`, `(4 - 1) ^ 2 = 9 ≮ 4`, and the sharpness polynomial fails the strict slope
inequality at `i = 0` because `v(a_1) / (4 - 1) = 2 / 3 > 1 / 4 = v(a_0) / 4`. -/
theorem remark_theorem1_counterexample_small_j {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) :
    let f : R[X] := (1 + X ^ 3) * (C ϖ + C (ϖ ^ 2) * X + C (1 - ϖ ^ 2) * X ^ 4 + X ^ 5)
    ¬ (((4 - 0 : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff 1) <
      ((4 - 1 : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff 0)) := by
  intro f
  have hf_expand : f =
      C ϖ + C ϖ * X ^ 3 + C (ϖ ^ 2) * X + X ^ 4 + X ^ 5 + C (1 - ϖ ^ 2) * X ^ 7 + X ^ 8 := by
    dsimp only [f]
    have hx4 : (X ^ 3 : R[X]) * X = X ^ 4 := by rw [← pow_succ]
    have hx7 : (X ^ 3 : R[X]) * X ^ 4 = X ^ 7 := by rw [← pow_add]
    have hx8 : (X ^ 3 : R[X]) * X ^ 5 = X ^ 8 := by rw [← pow_add]
    calc (1 + X ^ 3) * (C ϖ + C (ϖ ^ 2) * X + C (1 - ϖ ^ 2) * X ^ 4 + X ^ 5)
        = C ϖ + C ϖ * X ^ 3 + C (ϖ ^ 2) * X + (C (1 - ϖ ^ 2) + C (ϖ ^ 2)) * X ^ 4 +
            X ^ 5 + C (1 - ϖ ^ 2) * (X ^ 3 * X ^ 4) + X ^ 3 * X ^ 5 := by
          linear_combination (Polynomial.C (ϖ ^ 2) : R[X]) * hx4
      _ = _ := by rw [← map_add, sub_add_cancel, map_one, one_mul, hx7, hx8]
  have hc0 : f.coeff 0 = ϖ := by
    rw [hf_expand]; simp only [Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    simp [show (0 : ℕ) ≠ 3 by omega, show (0 : ℕ) ≠ 4 by omega, show (0 : ℕ) ≠ 5 by omega,
      show (0 : ℕ) ≠ 7 by omega, show (0 : ℕ) ≠ 8 by omega]
  have hc1 : f.coeff 1 = ϖ ^ 2 := by
    rw [hf_expand]; simp only [Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    simp [show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 3 by omega, show (1 : ℕ) ≠ 4 by omega,
      show (1 : ℕ) ≠ 5 by omega, show (1 : ℕ) ≠ 7 by omega, show (1 : ℕ) ≠ 8 by omega]
  rw [hc0, hc1, IsDiscreteValuationRing.addVal_uniformizer hϖ, hϖ.addVal_pow]
  exact not_lt_of_ge
    (by decide : ((4 - 1 : ℕ) : ℕ∞) * 1 ≤ ((4 - 0 : ℕ) : ℕ∞) * ((2 : ℕ) * 1))

/-- **Concrete instantiation of the sharpness witness on `F[X]_{(X)}`.** For any field `F`, let
`R := Localization.AtPrime (Ideal.span {(X : F[X])})` (representing `F[1/x]_{(1/x)}` via
`X ↦ 1/x`) and `ϖ := algebraMap F[X] R X`. Then `R` is a discrete valuation ring, `ϖ` is a
uniformizer of `R`, and the `l = 3, j = 5` sharpness polynomial satisfies all generalized Dumas
hypotheses and admits a factor of exact degree `j - l = 2`. -/
theorem sharpness_generalized_dumas_poly_localization (F : Type*) [Field F] :
    let P : Ideal F[X] := Ideal.span {(X : F[X])}
    let _ : P.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
    let R := Localization.AtPrime P
    let _ : IsDiscreteValuationRing R :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain F[X]
        ((Submodule.ne_bot_iff _).mpr
          ⟨X, Ideal.mem_span_singleton_self X, Polynomial.X_ne_zero⟩) R
    let ϖ : R := algebraMap F[X] R X
    Irreducible ϖ ∧
      let g₁ : R[X] := 1 + X ^ 2
      let g₂ : R[X] := C (ϖ ^ 3) + C ϖ * X ^ 3 + C (1 - ϖ) * X ^ 5 + X ^ 8
      let f : R[X] := g₁ * g₂
      f.natDegree = 10 ∧ f.IsPrimitive ∧
        IsDiscreteValuationRing.addVal R (f.coeff 5) = 0 ∧
        (∀ i < 5, i ≠ 3 →
          ((5 - i : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff 3) <
            ((5 - 3 : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal R (f.coeff i)) ∧
        Nat.Coprime (IsDiscreteValuationRing.addVal R (f.coeff 3)).toNat (5 - 3) ∧
        g₁ ∣ f ∧ g₁.natDegree = 2 := by
  intro P hP R hDVR ϖ
  have hϖ : Irreducible ϖ := irreducible_algebraMap_atPrime_of_prime Polynomial.prime_X
  refine ⟨hϖ, ?_⟩
  simpa using sharpness_generalized_dumas_dvr hϖ (l := 3) (j := 5)
    (by omega) (by omega) (by omega) (by omega)

end Sharpness

end Papers.arxiv_2505_08549
