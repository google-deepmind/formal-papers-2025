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
public import PaperLib.InformationTheory.Coding.RationalFunction.PolynomialQuotient
public import PaperLib.InformationTheory.Coding.RationalFunction.CoprimeTupleCount
public import Mathlib.Probability.Distributions.Uniform

/-!
# Failure Probability Bounds for Simultaneous Rational Function Codes

Probabilistic decoding failure analysis of `srfDecode` (`algoSRF`) under Error Models 1 (`\ERR`)
and 2 (`\ERRd`) over a finite field `F` under standard Lean axioms (`main.tex`, lines 766–1310).

## Main declarations

* `Papers.arxiv_2508_05284.sum_prob_coprimeTupleSet_bad_le`: summed bad-multiplier probability
  bound over nonzero `φ : F[X] ⧸ Ideal.span {Λ}` for arbitrary `B' : ℤ`.
* `Papers.arxiv_2508_05284.prob_srfBadSet_ne_zero_model1_le`: Lemma 2.17
  (`lm:boundfailureprobability`) bounding `P(srfBadSet Λ g E' B ≠ {0})`.
* `Papers.arxiv_2508_05284.srfDecode_failProb_model1_le`: Theorem 2.8 (`thm:main1`) under Error
  Model 1.
* `Papers.arxiv_2508_05284.srfDecode_failProb_model2_le`: Theorem 2.9 (`thm:main2`) under Error
  Model 2.

## Source correspondence

* `arXiv:2508.05284v1` (`main.tex`, lines 766–1310):
  Lemma 2.17 (`lm:boundfailureprobability`) and Theorems 2.8 (`thm:main1`) and 2.9 (`thm:main2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05284

open Polynomial

/-! ### 1. Summed Bad-Multiplier Bound and Lemma 2.17 -/

section BadMultiplierBounds

private theorem one_lt_card_field_real {F : Type*} [Field F] [Fintype F] :
    (1 : ℝ) < (Fintype.card F : ℝ) :=
  Nat.one_lt_cast.mpr (Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩)

private theorem card_field_sub_one_pos {F : Type*} [Field F] [Fintype F] :
    (0 : ℝ) < (Fintype.card F : ℝ) - 1 :=
  sub_pos.mpr one_lt_card_field_real

private theorem one_sub_one_div_pow_pos {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 0 < k) :
    0 < 1 - 1 / q ^ k :=
  sub_pos.mpr ((div_lt_one (zero_lt_one.trans (one_lt_pow₀ hq hk.ne'))).mpr (one_lt_pow₀ hq hk.ne'))

private theorem prod_rootRatio_nonneg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ℓ k : ℕ} (hℓ : 0 < ℓ) (hk : 0 < k) (p : F[X]) :
    0 ≤ ∏ a ∈ p.roots.toFinset, (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + p.rootMultiplicity a)) /
        (1 - 1 / (Fintype.card F : ℝ) ^ k) :=
  Finset.prod_nonneg fun _ _ ↦ div_nonneg (one_sub_one_div_pow_pos one_lt_card_field_real
    (Nat.add_pos_left hℓ _)).le (one_sub_one_div_pow_pos one_lt_card_field_real hk).le

/-- Summed bad-multiplier probability bound over nonzero `φ : F[X] ⧸ Ideal.span {Λ}`
(`main.tex:1118-1184`), parameterized by arbitrary `B' : ℤ`. -/
theorem sum_prob_coprimeTupleSet_bad_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Λ g : F[X]} (hΛm : Λ.Monic) (hΛs : Λ.Splits) (hcop : IsCoprime g Λ)
    (B' : ℤ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    [Fintype (F[X] ⧸ Ideal.span {Λ})] [DecidableEq (F[X] ⧸ Ideal.span {Λ})]
    (hfin_cop : (Polynomial.coprimeTupleSet Λ 1 ℓ).Finite) :
    ∑ φ ∈ (Finset.univ : Finset (F[X] ⧸ Ideal.span {Λ})).filter (· ≠ 0),
        (@MeasureTheory.Measure.uniformOfFinset (Fin ℓ → F[X] ⧸ Ideal.span {Λ}) ⊤
            hfin_cop.toFinset).real
          {E' | ∀ i : Fin ℓ,
            Ideal.Quotient.mk (Ideal.span {Λ}) g * φ * E' i ∈
              Polynomial.polyModDegLe Λ (B' + (Λ.natDegree : ℤ))} ≤
      (Fintype.card F : ℝ) ^ ((ℓ : ℝ) * ((B' : ℝ) + 1)) *
        (Fintype.card F : ℝ) ^ (Λ.natDegree : ℝ) *
        ∏ a ∈ Λ.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
  let q : ℝ := (Fintype.card F : ℝ); have hq : 1 < q := one_lt_card_field_real
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hden_pos : ∀ p : F[X], 0 < ∏ _a ∈ p.roots.toFinset, (1 - 1 / q ^ ℓ) := fun _ ↦
    Finset.prod_pos fun _ _ ↦ one_sub_one_div_pow_pos hq hℓ
  let nz := (Finset.univ : Finset (F[X] ⧸ Ideal.span {Λ})).filter (· ≠ 0)
  let D := (Polynomial.finite_monicDvd hΛm.ne_zero).toFinset
  let G : F[X] ⧸ Ideal.span {Λ} → F[X] := fun φ ↦ Polynomial.tupleModGcd Λ (fun _ : Fin 1 ↦ φ)
  have hmaps : ∀ φ ∈ nz, G φ ∈ D := fun φ _ ↦ (Set.Finite.mem_toFinset _).mpr
    ⟨Polynomial.tupleModGcd_monic hΛm.ne_zero _, Polynomial.tupleModGcd_dvd_left _ _⟩
  have hterm : ∀ φ ∈ nz,
      (@MeasureTheory.Measure.uniformOfFinset (Fin ℓ → F[X] ⧸ Ideal.span {Λ}) ⊤
          hfin_cop.toFinset).real
        {E' | ∀ i : Fin ℓ, Ideal.Quotient.mk (Ideal.span {Λ}) g * φ * E' i ∈
            Polynomial.polyModDegLe Λ (B' + (Λ.natDegree : ℤ))} ≤
      q ^ ((ℓ : ℤ) * (B' + 1)) / ∏ _a ∈ (Λ / G φ).roots.toFinset, (1 - 1 / q ^ ℓ) :=
    fun φ hφ ↦ by
      have hp := prob_coprimeTupleSet_mul_mem_polyModDegLe_le hΛm hΛs hcop
        (B' + (Λ.natDegree : ℤ)) hℓ (Finset.mem_filter.mp hφ).2 hfin_cop
      dsimp only at hp
      rw [show (ℓ : ℤ) * (B' + (Λ.natDegree : ℤ) - (Λ.natDegree : ℤ) + 1) = (ℓ : ℤ) * (B' + 1)
        by ring] at hp
      refine hp.trans ?_; split_ifs
      · exact div_nonneg (zpow_nonneg hq_pos.le _) (hden_pos _).le
      · exact le_rfl
  calc ∑ φ ∈ nz,
        (@MeasureTheory.Measure.uniformOfFinset (Fin ℓ → F[X] ⧸ Ideal.span {Λ}) ⊤
            hfin_cop.toFinset).real
          {E' | ∀ i : Fin ℓ, Ideal.Quotient.mk (Ideal.span {Λ}) g * φ * E' i ∈
              Polynomial.polyModDegLe Λ (B' + (Λ.natDegree : ℤ))}
      ≤ ∑ φ ∈ nz, q ^ ((ℓ : ℤ) * (B' + 1)) / ∏ _a ∈ (Λ / G φ).roots.toFinset, (1 - 1 / q ^ ℓ) :=
        Finset.sum_le_sum hterm
    _ = ∑ η ∈ D, ∑ _φ ∈ nz.filter (fun φ ↦ G φ = η),
          q ^ ((ℓ : ℤ) * (B' + 1)) / ∏ _a ∈ (Λ / η).roots.toFinset, (1 - 1 / q ^ ℓ) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        exact Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun φ hφ ↦ by
          rw [(Finset.mem_filter.mp hφ).2]
    _ ≤ ∑ η ∈ D, ((Polynomial.coprimeTupleSet Λ η 1).ncard : ℝ) *
          (q ^ ((ℓ : ℤ) * (B' + 1)) / ∏ _a ∈ (Λ / η).roots.toFinset, (1 - 1 / q ^ ℓ)) := by
        refine Finset.sum_le_sum fun η _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (zpow_nonneg hq_pos.le _) (hden_pos _).le)
        have hfin1 := coprimeTupleSet_finite (F := F) (η := η) hΛm.ne_zero 1
        have hfib_le : (nz.filter (fun φ ↦ G φ = η)).card ≤
            (Polynomial.coprimeTupleSet Λ η 1).ncard := by
          rw [Set.ncard_eq_toFinset_card _ hfin1]
          exact Finset.card_le_card_of_injOn (fun (φ : F[X] ⧸ Ideal.span {Λ}) (_ : Fin 1) ↦ φ)
            (fun φ hφ ↦ (Set.Finite.mem_toFinset _).mpr
              ((Polynomial.mem_coprimeTupleSet_iff Λ η 1 _).mpr (Finset.mem_filter.mp hφ).2))
            fun _ _ _ _ h ↦ congrFun h 0
        exact_mod_cast hfib_le
    _ = q ^ ((ℓ : ℤ) * (B' + 1)) *
          ∑ η ∈ D, q ^ (Λ / η).natDegree * (∏ _a ∈ (Λ / η).roots.toFinset, (1 - 1 / q)) /
            (∏ _a ∈ (Λ / η).roots.toFinset, (1 - 1 / q ^ ℓ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η hη ↦ ?_
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, D] at hη
        rw [real_ncard_coprimeTupleSet_divisor 1 hΛm hΛs hη.1 hη.2, one_mul, pow_one]; ring
    _ = q ^ ((ℓ : ℝ) * ((B' : ℝ) + 1)) * q ^ (Λ.natDegree : ℝ) *
          ∏ a ∈ Λ.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ.rootMultiplicity a)) / (1 - 1 / q ^ ℓ) := by
        rw [sum_monicDivisors_euler_ratio_eq hΛm hΛs hℓ, ← Real.rpow_intCast q,
          ← Real.rpow_natCast q Λ.natDegree, ← mul_assoc]; push_cast; rfl

/-- **Lemma 2.17** (`main.tex:1103-1185`): probability that
`srfBadSet Λ g E' B ≠ {0}` over `Polynomial.coprimeTupleSet Λ 1 ℓ`. -/
theorem prob_srfBadSet_ne_zero_model1_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Λ g : F[X]} (hΛm : Λ.Monic) (hΛs : Λ.Splits) (hcop : IsCoprime g Λ)
    (B : ℤ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hfin_cop : (Polynomial.coprimeTupleSet Λ 1 ℓ).Finite) :
    (@MeasureTheory.Measure.uniformOfFinset (Fin ℓ → F[X] ⧸ Ideal.span {Λ}) ⊤
        hfin_cop.toFinset).real
      {E' | srfBadSet Λ g E' B ≠ {0}} ≤
      ((Fintype.card F : ℝ) ^ ((ℓ : ℝ) * ((B : ℝ) + 1)) /
        ((Fintype.card F : ℝ) - 1)) *
        (Fintype.card F : ℝ) ^ (Λ.natDegree : ℝ) *
        ∏ a ∈ Λ.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
  classical
  let _ : Fintype (F[X] ⧸ Ideal.span {Λ}) := @Fintype.ofFinite _ (finite_polyQuot hΛm.ne_zero)
  let q : ℝ := (Fintype.card F : ℝ)
  have hqm1_pos : (0 : ℝ) < q - 1 := card_field_sub_one_pos
  have hcop_pos : 0 < ((Polynomial.coprimeTupleSet Λ 1 ℓ).ncard : ℝ) := by
    exact_mod_cast (Polynomial.coprimeTupleSet_nonempty hℓ monic_one (one_dvd Λ)).ncard_pos
      hfin_cop
  let nz := (Finset.univ : Finset (F[X] ⧸ Ideal.span {Λ})).filter (· ≠ 0)
  let badE : (F[X] ⧸ Ideal.span {Λ}) → Set (Fin ℓ → F[X] ⧸ Ideal.span {Λ}) := fun φ ↦
    {E' | ∀ i : Fin ℓ, Ideal.Quotient.mk (Ideal.span {Λ}) g * φ * E' i ∈
      Polynomial.polyModDegLe Λ (B + (Λ.natDegree : ℤ))}
  have hsum_nat :
      ∑ E' ∈ hfin_cop.toFinset, (if srfBadSet Λ g E' B ≠ {0} then Fintype.card F - 1 else 0) ≤
      ∑ E' ∈ hfin_cop.toFinset, ∑ φ ∈ nz, if φ ∈ srfBadSet Λ g E' B then 1 else 0 :=
    Finset.sum_le_sum fun E' _ ↦ indicator_srfBadSet_ne_zero_le_sum hΛm.ne_zero E' B
  have hlhs_nat :
      ∑ E' ∈ hfin_cop.toFinset, (if srfBadSet Λ g E' B ≠ {0} then Fintype.card F - 1 else 0) =
      (Fintype.card F - 1) *
        (Polynomial.coprimeTupleSet Λ 1 ℓ ∩ {E' | srfBadSet Λ g E' B ≠ {0}}).ncard := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm,
      ← Set.ncard_coe_finset, show (Finset.filter (fun E' ↦ srfBadSet Λ g E' B ≠ {0})
        hfin_cop.toFinset : Set (Fin ℓ → F[X] ⧸ Ideal.span {Λ})) =
          Polynomial.coprimeTupleSet Λ 1 ℓ ∩ {E' | srfBadSet Λ g E' B ≠ {0}} by ext E'; simp]
  have hrhs_nat :
      (∑ E' ∈ hfin_cop.toFinset, ∑ φ ∈ nz, if φ ∈ srfBadSet Λ g E' B then 1 else 0) =
      ∑ φ ∈ nz, (Polynomial.coprimeTupleSet Λ 1 ℓ ∩ badE φ).ncard := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset,
      show (Finset.filter (fun E' ↦ φ ∈ srfBadSet Λ g E' B) hfin_cop.toFinset :
        Set (Fin ℓ → F[X] ⧸ Ideal.span {Λ})) = Polynomial.coprimeTupleSet Λ 1 ℓ ∩ badE φ by
          ext E'; simp [badE, mem_srfBadSet_iff]]
  rw [hlhs_nat, hrhs_nat] at hsum_nat
  have hsum_real : (q - 1) *
      ((Polynomial.coprimeTupleSet Λ 1 ℓ ∩ {E' | srfBadSet Λ g E' B ≠ {0}}).ncard : ℝ) ≤
      ∑ φ ∈ nz, ((Polynomial.coprimeTupleSet Λ 1 ℓ ∩ badE φ).ncard : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsum_nat; dsimp only [q]
    rwa [Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one, Nat.cast_sum] at h
  have hprob_le :
      (@MeasureTheory.Measure.uniformOfFinset (Fin ℓ → F[X] ⧸ Ideal.span {Λ}) ⊤
          hfin_cop.toFinset).real {E' | srfBadSet Λ g E' B ≠ {0}} ≤
      (1 / (q - 1)) * ∑ φ ∈ nz,
        (@MeasureTheory.Measure.uniformOfFinset (Fin ℓ → F[X] ⧸ Ideal.span {Λ}) ⊤
            hfin_cop.toFinset).real (badE φ) := by
    simp only [uniformOfFinset_real_eq_ncard_div hfin_cop, ← Finset.sum_div]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hqm1_pos]
    calc ((Polynomial.coprimeTupleSet Λ 1 ℓ ∩ {E' | srfBadSet Λ g E' B ≠ {0}}).ncard : ℝ) /
          ((Polynomial.coprimeTupleSet Λ 1 ℓ).ncard : ℝ) * (q - 1)
        = ((q - 1) *
            ((Polynomial.coprimeTupleSet Λ 1 ℓ ∩ {E' | srfBadSet Λ g E' B ≠ {0}}).ncard : ℝ)) /
            ((Polynomial.coprimeTupleSet Λ 1 ℓ).ncard : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hsum_real hcop_pos.le
  calc (@MeasureTheory.Measure.uniformOfFinset (Fin ℓ → F[X] ⧸ Ideal.span {Λ}) ⊤
          hfin_cop.toFinset).real {E' | srfBadSet Λ g E' B ≠ {0}}
      ≤ (1 / (q - 1)) * (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1)) * q ^ (Λ.natDegree : ℝ) *
          ∏ a ∈ Λ.roots.toFinset,
            (1 - 1 / q ^ (ℓ + Λ.rootMultiplicity a)) / (1 - 1 / q ^ ℓ)) :=
        hprob_le.trans (mul_le_mul_of_nonneg_left
          (sum_prob_coprimeTupleSet_bad_le hΛm hΛs hcop B hℓ hfin_cop)
          (div_nonneg zero_le_one hqm1_pos.le))
    _ = _ := by ring

end BadMultiplierBounds

/-! ### 2. Decoding Failure Bounds (Theorems 2.8 and 2.9) -/

section MainFailureBounds

private theorem srfDecode_failProb_model1_exact_le
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g) (hcop : IsCoprime g (nodalModulus α lam))
    (ht : (t : ℝ) ≤ srfTmax (∑ j : ι, lam j) d_f d_g ℓ)
    {Λ : F[X]} (hΛm : Λ.Monic) (hΛd : Λ ∣ nodalModulus α lam) (hΛ_deg : Λ.natDegree ≤ t)
    (hfin₁ : (srfErrModel1Set hℓ α lam Λ).Finite) :
    let C := srfEval α lam ℓ f g; let B := srfParamB (∑ j : ι, lam j) d_f d_g t
    (@MeasureTheory.Measure.uniformOfFinset (SrfWord F α lam ℓ) ⊤ hfin₁.toFinset).real
        {E | ∀ ψ' φ', srfDecode hα lam (C + E) d_f d_g t = some (ψ', φ') →
          srfEval α lam ℓ ψ' φ' ≠ C} ≤
      ((Fintype.card F : ℝ) ^ ((ℓ : ℝ) * ((B : ℝ) + 1)) /
        ((Fintype.card F : ℝ) - 1)) * (Fintype.card F : ℝ) ^ (Λ.natDegree : ℝ) *
        ∏ a ∈ Λ.roots.toFinset, (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ.rootMultiplicity a)) /
          (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
  intro C B
  classical
  have hc3 : B < 0 := srfParamB_lt_zero_of_le_srfTmax hℓ ht
  have hΛs : Λ.Splits := splits_of_dvd_nodal hΛd
  have hcop_Λ : IsCoprime g Λ := let ⟨_, hk⟩ := hΛd; (hk ▸ hcop).of_mul_right_left
  have hfin_cop := coprimeTupleSet_finite (F := F) (η := (1 : F[X])) hΛm.ne_zero ℓ
  let FailSet : Set (SrfWord F α lam ℓ) :=
    {E | ∀ ψ' φ', srfDecode hα lam (C + E) d_f d_g t = some (ψ', φ') → srfEval α lam ℓ ψ' φ' ≠ C}
  let Bad : Set (Fin ℓ → F[X] ⧸ Ideal.span {Λ}) := {E' | srfBadSet Λ g E' B ≠ {0}}
  let BadMapSet : Set (SrfWord F α lam ℓ) := srfErrModel1QuotMap hα lam Λ ⁻¹' Bad
  have hsub : srfErrModel1Set hℓ α lam Λ ∩ FailSet ⊆ srfErrModel1Set hℓ α lam Λ ∩ BadMapSet := by
    rintro E ⟨hE_mod, hE_fail⟩; refine ⟨hE_mod, fun hbad ↦ ?_⟩
    have hloc_E := (mem_srfErrModel1Set_iff_srfErrorLocator_eq hℓ hα lam hΛm hΛd E).mp hE_mod
    have hloc_C : Λ = srfErrorLocator hℓ α lam (srfEval α lam ℓ f g) (C + E) := by
      change Λ = srfErrorLocator hℓ α lam C (C + E)
      rw [srfErrorLocator_comm, srfErrorLocator_add_left, hloc_E]
    have hdist : srfDist hℓ α lam C (C + E) ≤ t := by
      rw [srfDist_def]; dsimp only [C]; rw [← hloc_C]; exact hΛ_deg
    have hY : srfTruthLocator hℓ α lam C (C + E) = nodalModulus α lam / Λ := by
      rw [← nodal_div_srfErrorLocator hℓ α lam C (C + E)]; dsimp only [C]; rw [← hloc_C]
    have hE' (i : Fin ℓ) : srfErrModel1QuotMap hα lam Λ E i = Ideal.Quotient.mk (Ideal.span {Λ})
        (srfRowInterp hα lam ((C + E) - C) i / srfTruthLocator hℓ α lam C (C + E)) := by
      rw [srfErrModel1QuotMap_apply, add_sub_cancel_left, hY]
    have hsub_span := srfKeyEqSpace_subset_span_of_srfBadSet_eq_zero hℓ hα lam (C + E) hf hg
      hred hcop hc3 hloc_C (srfErrModel1QuotMap hα lam Λ E) hE' hbad
    rw [hloc_C] at hsub_span
    obtain ⟨ψ', φ', hdec, _, heval⟩ :=
      srfDecode_eq_some_of_subset_span hℓ hα lam (C + E) hf hg hred hcop hdist hsub_span
    exact hE_fail ψ' φ' hdec heval
  have hbij := bijOn_srfErrModel1QuotMap hℓ hα lam hΛm hΛd
  have hcard_bad : (srfErrModel1Set hℓ α lam Λ ∩ BadMapSet).ncard =
      (Polynomial.coprimeTupleSet Λ 1 ℓ ∩ Bad).ncard :=
    Set.BijOn.ncard_eq ⟨fun x hx ↦ ⟨hbij.mapsTo hx.1, hx.2⟩, hbij.injOn.mono Set.inter_subset_left,
      fun y ⟨hy_t, hy_u⟩ ↦ let ⟨x, hx_s, hx_eq⟩ := hbij.surjOn hy_t
        ⟨x, ⟨hx_s, by simpa [BadMapSet, hx_eq] using hy_u⟩, hx_eq⟩⟩
  have hcard_le : (srfErrModel1Set hℓ α lam Λ ∩ FailSet).ncard ≤
      (Polynomial.coprimeTupleSet Λ 1 ℓ ∩ Bad).ncard :=
    hcard_bad ▸ Set.ncard_le_ncard hsub (hfin₁.inter_of_left _)
  rw [uniformOfFinset_real_eq_ncard_div hfin₁]
  calc ((srfErrModel1Set hℓ α lam Λ ∩ FailSet).ncard : ℝ) /
        ((srfErrModel1Set hℓ α lam Λ).ncard : ℝ)
      ≤ ((Polynomial.coprimeTupleSet Λ 1 ℓ ∩ Bad).ncard : ℝ) /
          ((Polynomial.coprimeTupleSet Λ 1 ℓ).ncard : ℝ) := by
        rw [ncard_srfErrModel1Set hℓ hα lam hΛm hΛd]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
    _ = (@MeasureTheory.Measure.uniformOfFinset (Fin ℓ → F[X] ⧸ Ideal.span {Λ}) ⊤
          hfin_cop.toFinset).real Bad := (uniformOfFinset_real_eq_ncard_div hfin_cop Bad).symm
    _ ≤ _ := prob_srfBadSet_ne_zero_model1_le hΛm hΛs hcop_Λ B hℓ hfin_cop

/-- **Theorem 2.8** (`main.tex:766-785, 1187-1194`): decoding failure
probability upper bound for `srfDecode` under Error Model 1 (`srfErrModel1Set hℓ α lam Λ`). -/
theorem srfDecode_failProb_model1_le
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g) (hcop : IsCoprime g (nodalModulus α lam))
    (ht : (t : ℝ) ≤ srfTmax (∑ j : ι, lam j) d_f d_g ℓ)
    {Λ : F[X]} (hΛm : Λ.Monic) (hΛd : Λ ∣ nodalModulus α lam) (hΛ_deg : Λ.natDegree ≤ t)
    (hfin₁ : (srfErrModel1Set hℓ α lam Λ).Finite) :
    let C := srfEval α lam ℓ f g
    (@MeasureTheory.Measure.uniformOfFinset (SrfWord F α lam ℓ) ⊤ hfin₁.toFinset).real
        {E | ∀ ψ' φ', srfDecode hα lam (C + E) d_f d_g t = some (ψ', φ') →
          srfEval α lam ℓ ψ' φ' ≠ C} ≤
      ((Fintype.card F : ℝ) ^
          (-(((ℓ : ℝ) + 1) * (srfTmax (∑ j : ι, lam j) d_f d_g ℓ - (t : ℝ)))) /
        ((Fintype.card F : ℝ) - 1)) *
        ∏ a ∈ Λ.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := one_lt_card_field_real; have hq_pos : 0 < q := zero_lt_one.trans hq
  have hdeg_rpow : q ^ (Λ.natDegree : ℝ) ≤ q ^ (t : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by exact_mod_cast hΛ_deg)
  refine (srfDecode_failProb_model1_exact_le hℓ hα lam hf hg hred hcop ht hΛm hΛd hΛ_deg
    hfin₁).trans ?_
  calc ((q ^ ((ℓ : ℝ) * ((srfParamB (∑ j : ι, lam j) d_f d_g t : ℝ) + 1)) / (q - 1)) *
          q ^ (Λ.natDegree : ℝ)) *
          ∏ a ∈ Λ.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ.rootMultiplicity a)) / (1 - 1 / q ^ ℓ)
      ≤ ((q ^ ((ℓ : ℝ) * ((srfParamB (∑ j : ι, lam j) d_f d_g t : ℝ) + 1)) / (q - 1)) *
          q ^ (t : ℝ)) *
          ∏ a ∈ Λ.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ.rootMultiplicity a)) / (1 - 1 / q ^ ℓ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg_rpow
          (div_nonneg (Real.rpow_nonneg hq_pos.le _) card_field_sub_one_pos.le))
          (prod_rootRatio_nonneg hℓ hℓ Λ)
    _ = _ := by rw [div_mul_eq_mul_div, rpow_paramB_mul_rpow_eq hq_pos]

/-- **Theorem 2.9** (`main.tex:791-808, 1236-1307`): decoding failure
probability upper bound for `srfDecode` under Error Model 2 (`srfErrModel2Set hℓ α lam Λ_m`). -/
theorem srfDecode_failProb_model2_le
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {d_f d_g t : ℕ} {f : Fin ℓ → F[X]} {g : F[X]}
    (hf : ∀ i : Fin ℓ, (f i).degree < (d_f : WithBot ℕ))
    (hg : g.degree < (d_g : WithBot ℕ))
    (hred : IsReducedTuple f g) (hcop : IsCoprime g (nodalModulus α lam))
    (ht : (t : ℝ) ≤ srfTmax (∑ j : ι, lam j) d_f d_g ℓ)
    {Λ_m : F[X]} (hΛm : Λ_m.Monic) (hΛmd : Λ_m ∣ nodalModulus α lam)
    (hΛm_deg : Λ_m.natDegree ≤ t)
    (hfin₂ : (srfErrModel2Set hℓ α lam Λ_m).Finite) :
    let C := srfEval α lam ℓ f g
    (@MeasureTheory.Measure.uniformOfFinset (SrfWord F α lam ℓ) ⊤ hfin₂.toFinset).real
        {E | ∀ ψ' φ', srfDecode hα lam (C + E) d_f d_g t = some (ψ', φ') →
          srfEval α lam ℓ ψ' φ' ≠ C} ≤
      ((Fintype.card F : ℝ) ^
          (-(((ℓ : ℝ) + 1) * (srfTmax (∑ j : ι, lam j) d_f d_g ℓ - (t : ℝ)))) /
        ((Fintype.card F : ℝ) - 1)) *
        ∏ a ∈ Λ_m.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ_m.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + 1)) := by
  intro C
  classical
  let q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := one_lt_card_field_real; have hq_pos : 0 < q := zero_lt_one.trans hq
  have hqm1_pos : (0 : ℝ) < q - 1 := card_field_sub_one_pos
  have hΛm_splits : Λ_m.Splits := splits_of_dvd_nodal hΛmd
  let FailSet : Set (SrfWord F α lam ℓ) :=
    {E | ∀ ψ' φ', srfDecode hα lam (C + E) d_f d_g t = some (ψ', φ') → srfEval α lam ℓ ψ' φ' ≠ C}
  let D := (Polynomial.finite_monicDvd hΛm.ne_zero).toFinset
  have hcard₂ : ((srfErrModel2Set hℓ α lam Λ_m).ncard : ℝ) = q ^ (ℓ * Λ_m.natDegree) := by
    rw [ncard_srfErrModel2Set hℓ hα lam hΛm hΛmd]; push_cast; rfl
  have hdisj : (D : Set F[X]).PairwiseDisjoint (fun Λ ↦ srfErrModel1Set hℓ α lam Λ ∩ FailSet) :=
    fun Λ₁ h₁ Λ₂ h₂ hne ↦ by
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, D] at h₁ h₂
      exact (disjoint_srfErrModel1Set hℓ hα lam h₁.1 (h₁.2.trans hΛmd) h₂.1 (h₂.2.trans hΛmd)
        hne).mono Set.inter_subset_left Set.inter_subset_left
  have hcard_sum : (srfErrModel2Set hℓ α lam Λ_m ∩ FailSet).ncard =
      ∑ Λ ∈ D, (srfErrModel1Set hℓ α lam Λ ∩ FailSet).ncard := by
    rw [srfErrModel2Set_eq_biUnion hℓ hα lam hΛm hΛmd, Set.iUnion₂_inter]
    exact ncard_biUnion_finset hdisj fun Λ _ ↦ (srfErrModel1Set_finite hℓ α lam Λ).inter_of_left _
  let B := srfParamB (∑ j : ι, lam j) d_f d_g t
  have hterm_le : ∀ Λ ∈ D, ((srfErrModel1Set hℓ α lam Λ ∩ FailSet).ncard : ℝ) /
      q ^ (ℓ * Λ_m.natDegree) ≤
      (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1)) / ((q - 1) * q ^ (ℓ * Λ_m.natDegree))) *
        (q ^ ((ℓ + 1) * Λ.natDegree) *
          ∏ a ∈ Λ.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ.rootMultiplicity a))) := fun Λ hΛ ↦ by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, D] at hΛ
    have hΛd : Λ ∣ nodalModulus α lam := hΛ.2.trans hΛmd
    have hfin₁ := srfErrModel1Set_finite hℓ α lam Λ
    have hcard₁_pos : 0 < ((srfErrModel1Set hℓ α lam Λ).ncard : ℝ) := by
      exact_mod_cast (srfErrModel1Set_nonempty hℓ hα lam hΛ.1 hΛd).ncard_pos hfin₁
    have hcard₁ : ((srfErrModel1Set hℓ α lam Λ).ncard : ℝ) =
        q ^ (ℓ * Λ.natDegree) * ∏ _a ∈ Λ.roots.toFinset, (1 - 1 / q ^ ℓ) := by
      rw [ncard_srfErrModel1Set hℓ hα lam hΛ.1 hΛd]
      simpa only [EuclideanDomain.div_one] using real_ncard_coprimeTupleSet_divisor ℓ hΛ.1
        (hΛm_splits.of_dvd hΛm.ne_zero hΛ.2) monic_one (one_dvd Λ)
    have hexact := srfDecode_failProb_model1_exact_le hℓ hα lam hf hg hred hcop ht hΛ.1 hΛd
      ((natDegree_le_of_dvd hΛ.2 hΛm.ne_zero).trans hΛm_deg) hfin₁
    dsimp only at hexact; rw [uniformOfFinset_real_eq_ncard_div hfin₁ FailSet] at hexact
    have hμ_rel : ((srfErrModel1Set hℓ α lam Λ ∩ FailSet).ncard : ℝ) / q ^ (ℓ * Λ_m.natDegree) =
        ((srfErrModel1Set hℓ α lam Λ).ncard : ℝ) / q ^ (ℓ * Λ_m.natDegree) *
          (((srfErrModel1Set hℓ α lam Λ ∩ FailSet).ncard : ℝ) /
            ((srfErrModel1Set hℓ α lam Λ).ncard : ℝ)) := by field_simp [hcard₁_pos.ne']
    have hprod_ne : (∏ _a ∈ Λ.roots.toFinset, (1 - 1 / q ^ ℓ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (one_sub_one_div_pow_pos hq hℓ).ne'
    have hprod_div : (∏ _a ∈ Λ.roots.toFinset, (1 - 1 / q ^ ℓ)) *
          (∏ a ∈ Λ.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ.rootMultiplicity a)) / (1 - 1 / q ^ ℓ)) =
        ∏ a ∈ Λ.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ.rootMultiplicity a)) := by
      rw [Finset.prod_div_distrib]; exact mul_div_cancel₀ _ hprod_ne
    calc ((srfErrModel1Set hℓ α lam Λ ∩ FailSet).ncard : ℝ) / q ^ (ℓ * Λ_m.natDegree)
        ≤ ((srfErrModel1Set hℓ α lam Λ).ncard : ℝ) / q ^ (ℓ * Λ_m.natDegree) *
            (((q ^ ((ℓ : ℝ) * ((B : ℝ) + 1)) / (q - 1)) * q ^ (Λ.natDegree : ℝ)) *
              ∏ a ∈ Λ.roots.toFinset,
                (1 - 1 / q ^ (ℓ + Λ.rootMultiplicity a)) / (1 - 1 / q ^ ℓ)) := by
          rw [hμ_rel]
          exact mul_le_mul_of_nonneg_left hexact (div_nonneg hcard₁_pos.le (by positivity))
      _ = (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1)) / ((q - 1) * q ^ (ℓ * Λ_m.natDegree))) *
            ((q ^ (ℓ * Λ.natDegree) * q ^ (Λ.natDegree : ℝ)) *
              ((∏ _a ∈ Λ.roots.toFinset, (1 - 1 / q ^ ℓ)) *
                ∏ a ∈ Λ.roots.toFinset,
                  (1 - 1 / q ^ (ℓ + Λ.rootMultiplicity a)) / (1 - 1 / q ^ ℓ))) := by
          rw [hcard₁, ← div_div]; ring
      _ = _ := by
          rw [hprod_div, Real.rpow_natCast q Λ.natDegree, ← pow_add,
            show ℓ * Λ.natDegree + Λ.natDegree = (ℓ + 1) * Λ.natDegree by ring]
  have hconst_nonneg : 0 ≤ q ^ ((ℓ : ℝ) * ((B : ℝ) + 1)) / ((q - 1) * q ^ (ℓ * Λ_m.natDegree)) :=
    div_nonneg (Real.rpow_nonneg hq_pos.le _) (mul_nonneg hqm1_pos.le (by positivity))
  have hdeg_rpow : q ^ (Λ_m.natDegree : ℝ) ≤ q ^ (t : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by exact_mod_cast hΛm_deg)
  have hpow_div : q ^ ((ℓ + 1) * Λ_m.natDegree) / q ^ (ℓ * Λ_m.natDegree) =
      q ^ (Λ_m.natDegree : ℝ) := by
    rw [Real.rpow_natCast, show (ℓ + 1) * Λ_m.natDegree = ℓ * Λ_m.natDegree + Λ_m.natDegree by
      ring, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hq_pos.ne')]
  rw [uniformOfFinset_real_eq_ncard_div hfin₂, hcard₂, hcard_sum, Nat.cast_sum, Finset.sum_div]
  calc ∑ Λ ∈ D, ((srfErrModel1Set hℓ α lam Λ ∩ FailSet).ncard : ℝ) / q ^ (ℓ * Λ_m.natDegree)
      ≤ ∑ Λ ∈ D, (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1)) / ((q - 1) * q ^ (ℓ * Λ_m.natDegree))) *
          (q ^ ((ℓ + 1) * Λ.natDegree) *
            ∏ a ∈ Λ.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ.rootMultiplicity a))) :=
        Finset.sum_le_sum hterm_le
    _ = (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1)) / ((q - 1) * q ^ (ℓ * Λ_m.natDegree))) *
          ∑ Λ ∈ D, q ^ ((ℓ + 1) * Λ.natDegree) *
            ∏ a ∈ Λ.roots.toFinset, (1 - 1 / q ^ (ℓ + Λ.rootMultiplicity a)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (q ^ ((ℓ : ℝ) * ((B : ℝ) + 1)) / ((q - 1) * q ^ (ℓ * Λ_m.natDegree))) *
          (q ^ ((ℓ + 1) * Λ_m.natDegree) * ∏ a ∈ Λ_m.roots.toFinset,
            (1 - 1 / q ^ (ℓ + Λ_m.rootMultiplicity a)) / (1 - 1 / q ^ (ℓ + 1))) :=
        mul_le_mul_of_nonneg_left
          (sum_monicDivisors_model2_weight_le hΛm hΛm_splits hℓ) hconst_nonneg
    _ = ((q ^ ((ℓ : ℝ) * ((B : ℝ) + 1)) / (q - 1)) * q ^ (Λ_m.natDegree : ℝ)) *
          ∏ a ∈ Λ_m.roots.toFinset,
            (1 - 1 / q ^ (ℓ + Λ_m.rootMultiplicity a)) / (1 - 1 / q ^ (ℓ + 1)) := by
        rw [← hpow_div, ← div_div]; ring
    _ ≤ ((q ^ ((ℓ : ℝ) * ((B : ℝ) + 1)) / (q - 1)) * q ^ (t : ℝ)) *
          ∏ a ∈ Λ_m.roots.toFinset,
            (1 - 1 / q ^ (ℓ + Λ_m.rootMultiplicity a)) / (1 - 1 / q ^ (ℓ + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg_rpow
          (div_nonneg (Real.rpow_nonneg hq_pos.le _) hqm1_pos.le))
          (prod_rootRatio_nonneg hℓ (Nat.add_pos_left hℓ 1) Λ_m)
    _ = _ := by rw [div_mul_eq_mul_div, rpow_paramB_mul_rpow_eq hq_pos]

end MainFailureBounds

end Papers.arxiv_2508_05284
