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
public import PaperLib.InformationTheory.Coding.RationalFunction.PolynomialQuotient
public import PaperLib.InformationTheory.Coding.RationalFunction.SplitPolynomial
public import PaperLib.InformationTheory.Coding.RationalFunction.CoprimeTupleCount
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Algebra.Field.ZMod

/-!
# Euler Products, Divisor Sums, Root-Product Bounds, and Single-Multiplier Probability

This module formalizes Lemmas 2.6, 2.15, and 2.16, the maximum decoding radius `t_max`, the
Section 2.4 root-product counterexample and sharp repair (Lemma 2.10), and Remark 2.11 over a
finite field `F` under standard Lean axioms (`main.tex`, lines 673–1292).

## Main declarations

* `Papers.arxiv_2508_05284.ncard_coprimeTupleSet_divisor`,
  `Papers.arxiv_2508_05284.real_ncard_coprimeTupleSet_divisor`: Lemma 2.6 (`lm:EulerFormula`).
* `Papers.arxiv_2508_05284.sum_monicDivisors_prod_roots_eq`,
  `Papers.arxiv_2508_05284.sum_monicDivisors_euler_ratio_eq`,
  `Papers.arxiv_2508_05284.sum_monicDivisors_model2_weight_le`: Lemma 2.16
  (`lm:sumOverDivisorsPOLY`) and geometric divisor-sum bounds for Error Models 1 and 2.
* `Papers.arxiv_2508_05284.srfTmax`,
  `Papers.arxiv_2508_05284.srfParamB_lt_zero_of_le_srfTmax`,
  `Papers.arxiv_2508_05284.rpow_paramB_mul_rpow_eq`,
  `Papers.arxiv_2508_05284.rootProd_bound_counterexample`,
  `Papers.arxiv_2508_05284.rootProd_le_inv_one_sub`,
  `Papers.arxiv_2508_05284.remark_example_parameters`: maximum radius `t_max`, Lemma 2.10
  counterexample and repair, and Remark 2.11 numerical verification.
* `Papers.arxiv_2508_05284.unitMkOfIsCoprime`,
  `Papers.arxiv_2508_05284.prob_coprimeTupleSet_mul_mem_polyModDegLe_le`: coprime-element unit
  construction and Lemma 2.15 (`lm:probagpe`) for arbitrary monic splitting modulus `Λ` and `C : ℤ`.

## Source correspondence

* `arXiv:2508.05284v1` (`main.tex`, lines 673–1292):
  `lm:EulerFormula`, `tmaxPoly`, Lemma 2.10 and Remark 2.11 (lines 817–853),
  `lm:probagpe` (lines 981–1059), and `lm:sumOverDivisorsPOLY` (lines 1062–1099).

## Formalization notes

* Lemma 2.10 (`main.tex` lines 817–841, `arXiv:2508.05284v1`): omits `n < q ^ f(ℓ)`.
  Over `ZMod 3` with `n = 3`, `ℓ = 1`, `f(1) = 1 / 2`, the claimed bound is negative while the
  product is positive (`rootProd_bound_counterexample`); adding `(Fintype.card ι : ℝ) < q ^ f_val`
  repairs it (`rootProd_le_inv_one_sub`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05284

open Polynomial

/-! ### 1. Euler Product Formula and Divisor-Sum Identities -/

section EulerAndDivisorSums

variable {F : Type*} [Field F]

private theorem one_lt_card_field_real [Fintype F] : (1 : ℝ) < (Fintype.card F : ℝ) :=
  Nat.one_lt_cast.mpr (Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩)

private theorem card_field_sub_one_pos [Fintype F] : (0 : ℝ) < (Fintype.card F : ℝ) - 1 :=
  sub_pos.mpr one_lt_card_field_real

private theorem one_sub_one_div_pow_pos {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 0 < k) :
    0 < 1 - 1 / q ^ k :=
  sub_pos.mpr ((div_lt_one (zero_lt_one.trans (one_lt_pow₀ hq hk.ne'))).mpr (one_lt_pow₀ hq hk.ne'))

private theorem sum_Icc_one_pow (r : ℝ) (hr : 1 < r) (ν : ℕ) :
    ∑ k ∈ Finset.Icc 1 ν, r ^ k = (r ^ ν - 1) / (1 - 1 / r) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  have hden0 : 1 - 1 / r ≠ 0 := by simpa using (one_sub_one_div_pow_pos hr Nat.one_pos).ne'
  induction ν with
  | zero => simp
  | succ ν ih =>
      have hIcc : Finset.Icc 1 (ν + 1) = insert (ν + 1) (Finset.Icc 1 ν) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]; field_simp [hr0, hden0]; ring

/-- **Lemma 2.6** (`main.tex:673-685`), natural-number cardinality. -/
theorem ncard_coprimeTupleSet_divisor [Fintype F] [DecidableEq F] {Λ η : F[X]} (ℓ : ℕ)
    (hΛm : Λ.Monic) (hΛs : Λ.Splits) (hηm : η.Monic) (hηd : η ∣ Λ) :
    (Polynomial.coprimeTupleSet Λ η ℓ).ncard =
      ∏ a ∈ (Λ / η).roots.toFinset,
        (Fintype.card F ^ ℓ - 1) * Fintype.card F ^ (ℓ * ((Λ / η).rootMultiplicity a - 1)) :=
  Polynomial.ncard_coprimeTupleSet ℓ hΛm hΛs hηm hηd

/-- **Lemma 2.6** (`main.tex:673-685`), real-valued Euler product. -/
theorem real_ncard_coprimeTupleSet_divisor [Fintype F] [DecidableEq F] {Λ η : F[X]} (ℓ : ℕ)
    (hΛm : Λ.Monic) (hΛs : Λ.Splits) (hηm : η.Monic) (hηd : η ∣ Λ) :
    ((Polynomial.coprimeTupleSet Λ η ℓ).ncard : ℝ) =
      (Fintype.card F : ℝ) ^ (ℓ * (Λ / η).natDegree) *
        ∏ _a ∈ (Λ / η).roots.toFinset, (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) :=
  Polynomial.real_ncard_coprimeTupleSet ℓ hΛm hΛs hηm hηd

/-- **Lemma 2.16** (`main.tex:1062-1099`): divisor sum. -/
theorem sum_monicDivisors_prod_roots_eq [DecidableEq F] {Λ : F[X]}
    (hΛm : Λ.Monic) (hΛs : Λ.Splits) (f : ℕ → ℝ) (hf0 : f 0 = 1) :
    ∑ η ∈ (Polynomial.finite_monicDvd hΛm.ne_zero).toFinset,
        ∏ a ∈ η.roots.toFinset, f (η.rootMultiplicity a) =
      ∏ a ∈ Λ.roots.toFinset, (1 + ∑ k ∈ Finset.Icc 1 (Λ.rootMultiplicity a), f k) :=
  Polynomial.sum_monicDivisors_prod_roots hΛm hΛs f hf0

/-- Reusable geometric divisor-sum identity for Error Model 1 (`main.tex:1139-1184`). -/
theorem sum_monicDivisors_euler_ratio_eq [Fintype F] [DecidableEq F] {Λ : F[X]}
    (hΛm : Λ.Monic) (hΛs : Λ.Splits) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∑ η ∈ (Polynomial.finite_monicDvd hΛm.ne_zero).toFinset,
        (Fintype.card F : ℝ) ^ (Λ / η).natDegree *
          (∏ _a ∈ (Λ / η).roots.toFinset, (1 - 1 / (Fintype.card F : ℝ))) /
          (∏ _a ∈ (Λ / η).roots.toFinset, (1 - 1 / (Fintype.card F : ℝ) ^ ℓ)) =
      (Fintype.card F : ℝ) ^ Λ.natDegree *
        ∏ a ∈ Λ.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
  let q : ℝ := (Fintype.card F : ℝ); have hq : 1 < q := one_lt_card_field_real
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hq1_ne : 1 - 1 / q ≠ 0 := by simpa using (one_sub_one_div_pow_pos hq Nat.one_pos).ne'
  have hqℓ_ne : 1 - 1 / q ^ ℓ ≠ 0 := (one_sub_one_div_pow_pos hq hℓ).ne'
  have hqℓm1 : q ^ ℓ - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq hℓ.ne').ne'
  have hqm1 : q - 1 ≠ 0 := card_field_sub_one_pos.ne'
  let S := (Polynomial.finite_monicDvd hΛm.ne_zero).toFinset
  have hinv_mem : ∀ η ∈ S, Λ / η ∈ S := fun η hη ↦ by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S] at hη ⊢
    exact ⟨monic_div_of_dvd hΛm hη.1 hη.2,
      ⟨η, by rw [mul_comm, EuclideanDomain.mul_div_cancel' hη.1.ne_zero hη.2]⟩⟩
  have hinv_invol : ∀ η ∈ S, Λ / (Λ / η) = η := fun η hη ↦ by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S] at hη
    have hmul : (Λ / η) * η = Λ := by
      rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' hη.1.ne_zero hη.2
    nth_rw 1 [← hmul]; exact mul_div_cancel_left₀ _ (monic_div_of_dvd hΛm hη.1 hη.2).ne_zero
  have hreindex :
      (∑ η ∈ S, q ^ (Λ / η).natDegree * (∏ _a ∈ (Λ / η).roots.toFinset, (1 - 1 / q)) /
        (∏ _a ∈ (Λ / η).roots.toFinset, (1 - 1 / q ^ ℓ))) =
      ∑ η ∈ S, ∏ a ∈ η.roots.toFinset,
        ((1 - 1 / q) / (1 - 1 / q ^ ℓ) * q ^ (η.rootMultiplicity a)) := by
    refine Finset.sum_bij' (fun η _ ↦ Λ / η) (fun η _ ↦ Λ / η) hinv_mem hinv_mem
      hinv_invol hinv_invol fun η hη ↦ ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S] at hη
    have hμs : (Λ / η).Splits := hΛs.of_dvd hΛm.ne_zero
      ⟨η, by rw [mul_comm, EuclideanDomain.mul_div_cancel' hη.1.ne_zero hη.2]⟩
    rw [natDegree_eq_sum_roots_of_splits (monic_div_of_dvd hΛm hη.1 hη.2) hμs,
      ← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib, Finset.prod_div_distrib]; ring
  rw [hreindex]; dsimp only [S]
  rw [Polynomial.sum_monicDivisors_prod_roots_any hΛm hΛs
    (fun k ↦ (1 - 1 / q) / (1 - 1 / q ^ ℓ) * q ^ k)]
  have hfac : ∀ a ∈ Λ.roots.toFinset,
      (1 + ∑ k ∈ Finset.Icc 1 (Λ.rootMultiplicity a), (1 - 1 / q) / (1 - 1 / q ^ ℓ) * q ^ k) =
      q ^ (Λ.rootMultiplicity a) *
        ((1 - 1 / q ^ (ℓ + Λ.rootMultiplicity a)) / (1 - 1 / q ^ ℓ)) := fun a _ ↦ by
    rw [← Finset.mul_sum, sum_Icc_one_pow q hq, pow_add]
    field_simp [hq0, hq1_ne, hqℓ_ne, hqℓm1, hqm1, pow_ne_zero ℓ hq0,
      pow_ne_zero (Λ.rootMultiplicity a) hq0]; ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← natDegree_eq_sum_roots_of_splits hΛm hΛs]

/-- Reusable geometric divisor-sum upper bound for Error Model 2 (`main.tex:1240-1292`). -/
theorem sum_monicDivisors_model2_weight_le [Fintype F] [DecidableEq F] {Λ_m : F[X]}
    (hΛm : Λ_m.Monic) (hΛs : Λ_m.Splits) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∑ η ∈ (Polynomial.finite_monicDvd hΛm.ne_zero).toFinset,
        (Fintype.card F : ℝ) ^ ((ℓ + 1) * η.natDegree) *
          ∏ a ∈ η.roots.toFinset, (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + η.rootMultiplicity a)) ≤
      (Fintype.card F : ℝ) ^ ((ℓ + 1) * Λ_m.natDegree) *
        ∏ a ∈ Λ_m.roots.toFinset,
          (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + Λ_m.rootMultiplicity a)) /
            (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + 1)) := by
  let q : ℝ := (Fintype.card F : ℝ); have hq : 1 < q := one_lt_card_field_real
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1_gt : 1 < q ^ (ℓ + 1) := one_lt_pow₀ hq (Nat.add_pos_left hℓ 1).ne'
  have hden1_pos : 0 < 1 - 1 / q ^ (ℓ + 1) := one_sub_one_div_pow_pos hq (Nat.add_pos_left hℓ 1)
  have hrew :
      (∑ η ∈ (Polynomial.finite_monicDvd hΛm.ne_zero).toFinset, q ^ ((ℓ + 1) * η.natDegree) *
          ∏ a ∈ η.roots.toFinset, (1 - 1 / q ^ (ℓ + η.rootMultiplicity a))) =
      ∑ η ∈ (Polynomial.finite_monicDvd hΛm.ne_zero).toFinset, ∏ a ∈ η.roots.toFinset,
        (q ^ ((ℓ + 1) * η.rootMultiplicity a) * (1 - 1 / q ^ (ℓ + η.rootMultiplicity a))) := by
    refine Finset.sum_congr rfl fun η hη ↦ ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hη
    rw [natDegree_eq_sum_roots_of_splits hη.1 (hΛs.of_dvd hΛm.ne_zero hη.2), Finset.mul_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  rw [hrew, Polynomial.sum_monicDivisors_prod_roots_any hΛm hΛs
    (fun k ↦ q ^ ((ℓ + 1) * k) * (1 - 1 / q ^ (ℓ + k)))]
  have hfac_nonneg : ∀ a ∈ Λ_m.roots.toFinset, 0 ≤ 1 + ∑ k ∈ Finset.Icc 1
      (Λ_m.rootMultiplicity a), q ^ ((ℓ + 1) * k) * (1 - 1 / q ^ (ℓ + k)) := fun a _ ↦
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity)
      (one_sub_one_div_pow_pos hq (Nat.add_pos_left hℓ k)).le)
  have hfac_le : ∀ a ∈ Λ_m.roots.toFinset,
      1 + ∑ k ∈ Finset.Icc 1 (Λ_m.rootMultiplicity a),
        q ^ ((ℓ + 1) * k) * (1 - 1 / q ^ (ℓ + k)) ≤
      q ^ ((ℓ + 1) * Λ_m.rootMultiplicity a) *
        ((1 - 1 / q ^ (ℓ + Λ_m.rootMultiplicity a)) / (1 - 1 / q ^ (ℓ + 1))) := fun a ha ↦ by
    set ν := Λ_m.rootMultiplicity a
    have hν_pos : 1 ≤ ν := (Polynomial.rootMultiplicity_pos hΛm.ne_zero).mpr
      ((Polynomial.mem_roots hΛm.ne_zero).mp (Multiset.mem_toFinset.mp ha))
    have hsum_le : ∑ k ∈ Finset.Icc 1 ν, q ^ ((ℓ + 1) * k) * (1 - 1 / q ^ (ℓ + k)) ≤
        (1 - 1 / q ^ (ℓ + ν)) * ∑ k ∈ Finset.Icc 1 ν, (q ^ (ℓ + 1)) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_le : k ≤ ν := (Finset.mem_Icc.mp hk).2
      have hinv_le : 1 / q ^ (ℓ + ν) ≤ 1 / q ^ (ℓ + k) :=
        one_div_le_one_div_of_le (pow_pos hq_pos _) (pow_le_pow_right₀ hq.le (by omega))
      rw [mul_comm (1 - 1 / q ^ (ℓ + ν)), ← pow_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [sum_Icc_one_pow (q ^ (ℓ + 1)) hq1_gt ν] at hsum_le
    have hone_le : 1 ≤ (1 - 1 / q ^ (ℓ + ν)) / (1 - 1 / q ^ (ℓ + 1)) := by
      rw [one_le_div hden1_pos]
      have hinv_le : 1 / q ^ (ℓ + ν) ≤ 1 / q ^ (ℓ + 1) :=
        one_div_le_one_div_of_le (zero_lt_one.trans hq1_gt) (pow_le_pow_right₀ hq.le (by omega))
      linarith
    have hring : ((1 - 1 / q ^ (ℓ + ν)) / (1 - 1 / q ^ (ℓ + 1))) +
        (1 - 1 / q ^ (ℓ + ν)) * (((q ^ (ℓ + 1)) ^ ν - 1) / (1 - 1 / q ^ (ℓ + 1))) =
        q ^ ((ℓ + 1) * ν) * ((1 - 1 / q ^ (ℓ + ν)) / (1 - 1 / q ^ (ℓ + 1))) := by
      rw [← pow_mul]; field_simp [hden1_pos.ne']; ring
    linarith
  calc ∏ a ∈ Λ_m.roots.toFinset,
        (1 + ∑ k ∈ Finset.Icc 1 (Λ_m.rootMultiplicity a), q ^ ((ℓ + 1) * k) * (1 - 1 / q ^ (ℓ + k)))
      ≤ ∏ a ∈ Λ_m.roots.toFinset, (q ^ ((ℓ + 1) * Λ_m.rootMultiplicity a) *
          ((1 - 1 / q ^ (ℓ + Λ_m.rootMultiplicity a)) / (1 - 1 / q ^ (ℓ + 1)))) :=
        Finset.prod_le_prod₀ hfac_nonneg hfac_le
    _ = q ^ ((ℓ + 1) * Λ_m.natDegree) * ∏ a ∈ Λ_m.roots.toFinset,
          (1 - 1 / q ^ (ℓ + Λ_m.rootMultiplicity a)) / (1 - 1 / q ^ (ℓ + 1)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
          ← natDegree_eq_sum_roots_of_splits hΛm hΛs]

end EulerAndDivisorSums

/-! ### 2. Maximum Radius `srfTmax`, Root-Product Counterexample + Repair, and Remark -/

section RadiusAndRootProduct

/-- Maximum decoding radius `t_max = (ℓ / (ℓ + 1)) * (L - d_f - d_g + 1)`
(`tmaxPoly`, `main.tex:746-749`). -/
def srfTmax (L d_f d_g ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) / ((ℓ : ℝ) + 1) * ((L : ℝ) - (d_f : ℝ) - (d_g : ℝ) + 1)

/-- Definitional expansion of `srfTmax`. -/
theorem srfTmax_def (L d_f d_g ℓ : ℕ) : srfTmax L d_f d_g ℓ =
    (ℓ : ℝ) / ((ℓ : ℝ) + 1) * ((L : ℝ) - (d_f : ℝ) - (d_g : ℝ) + 1) := by rfl

/-- Any radius `t ≤ srfTmax L d_f d_g ℓ` (`0 < ℓ`) satisfies Constraint `c_3` (`srfParamB < 0`). -/
theorem srfParamB_lt_zero_of_le_srfTmax {L d_f d_g ℓ t : ℕ} (hℓ : 0 < ℓ)
    (ht : (t : ℝ) ≤ srfTmax L d_f d_g ℓ) : srfParamB L d_f d_g t < 0 := by
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  rw [srfTmax_def] at ht
  have hD_nonneg : 0 ≤ (L : ℝ) - (d_f : ℝ) - (d_g : ℝ) + 1 :=
    nonneg_of_mul_nonneg_right ((Nat.cast_nonneg t).trans ht)
      (div_pos (Nat.cast_pos.mpr hℓ) hℓ1_pos)
  have ht_le_D : (t : ℝ) ≤ (L : ℝ) - (d_f : ℝ) - (d_g : ℝ) + 1 :=
    ht.trans (mul_le_of_le_one_left hD_nonneg ((div_le_one hℓ1_pos).mpr (by linarith)))
  have hB_real : (srfParamB L d_f d_g t : ℝ) < 0 := by rw [srfParamB_def]; push_cast; linarith
  exact_mod_cast hB_real

/-- Exponent identity `q ^ (ℓ * (B + 1)) * q ^ t = q ^ (-((ℓ + 1) * (t_max - t)))` for `0 < q`. -/
theorem rpow_paramB_mul_rpow_eq {q : ℝ} (hq : 0 < q) (L d_f d_g ℓ t : ℕ) :
    q ^ ((ℓ : ℝ) * ((srfParamB L d_f d_g t : ℝ) + 1)) * q ^ (t : ℝ) =
      q ^ (-(((ℓ : ℝ) + 1) * (srfTmax L d_f d_g ℓ - (t : ℝ)))) := by
  rw [← Real.rpow_add hq]; congr 1
  have hℓ1 : (ℓ : ℝ) + 1 ≠ 0 := by positivity
  rw [srfParamB_def, srfTmax_def]; push_cast; field_simp [hℓ1]; ring

/-- Counterexample (`main.tex` lines 817–841) showing the unlabelled root-product lemma fails when
`n ≥ q ^ f(ℓ)`: over `ZMod 3`, `ι = Fin 3`, `ℓ = 1`, `f_val = 1 / 2`. -/
theorem rootProd_bound_counterexample :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let α : Fin 3 → ZMod 3 := fun j ↦ (j : ZMod 3); let lam : Fin 3 → ℕ := fun _ ↦ 1
    let η : (ZMod 3)[X] := nodalModulus α lam; let q : ℝ := (Fintype.card (ZMod 3) : ℝ)
    let n : ℕ := Fintype.card (Fin 3); let ℓ : ℕ := 1; let f_val : ℝ := 1 / 2
    Function.Injective α ∧ η.Monic ∧ η ∣ nodalModulus α lam ∧ 0 < ℓ ∧ 0 < f_val ∧
      1 / (1 - (n : ℝ) / q ^ f_val) < ∏ a ∈ η.roots.toFinset,
        (1 - 1 / q ^ (ℓ + η.rootMultiplicity a)) / (1 - 1 / q ^ f_val) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩; intro _ α lam η q n ℓ f_val
  have hα : Function.Injective α := fun i j hij ↦ Fin.ext <| by
    have h := congrArg ZMod.val hij; simp only [α] at h; exact (show (i : ℕ) = (j : ℕ) from h)
  refine ⟨hα, monic_nodalModulus α lam, dvd_rfl, Nat.one_pos, by norm_num, ?_⟩
  have hq : q = 3 := by simp [q]
  have hn : (n : ℝ) = 3 := by simp [n]
  have hq3_pos : (0 : ℝ) < (3 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  have hq3_gt1 : 1 < (3 : ℝ) ^ ((1 : ℝ) / 2) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hq3_lt3 : (3 : ℝ) ^ ((1 : ℝ) / 2) < (3 : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (3 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hlhs_neg : 1 / (1 - (n : ℝ) / q ^ f_val) < 0 := by
    rw [hq, hn]; dsimp only [f_val]
    have : 1 < (3 : ℝ) / (3 : ℝ) ^ ((1 : ℝ) / 2) := (one_lt_div hq3_pos).mpr hq3_lt3
    exact div_neg_of_pos_of_neg zero_lt_one (by linarith)
  have hrhs_pos : 0 < ∏ a ∈ η.roots.toFinset,
      (1 - 1 / q ^ (ℓ + η.rootMultiplicity a)) / (1 - 1 / q ^ f_val) :=
    Finset.prod_pos fun a _ ↦ div_pos
      (by rw [hq]; exact one_sub_one_div_pow_pos (by norm_num) (by omega))
      (by rw [hq]; dsimp only [f_val]
          have : 1 / (3 : ℝ) ^ ((1 : ℝ) / 2) < 1 := (div_lt_one hq3_pos).mpr hq3_gt1; linarith)
  exact hlhs_neg.trans hrhs_pos

/-- Repaired **Lemma 2.10** (`main.tex:817-829`) under `(Fintype.card ι : ℝ) < q ^ f_val`. -/
theorem rootProd_le_inv_one_sub {F ι : Type*} [Field F] [Fintype ι] [Fintype F] [DecidableEq F]
    {α : ι → F} (lam : ι → ℕ) {η : F[X]} (hηd : η ∣ nodalModulus α lam)
    (ℓ : ℕ) {f_val : ℝ} (hf_pos : 0 < f_val)
    (hnq : (Fintype.card ι : ℝ) < (Fintype.card F : ℝ) ^ f_val) :
    ∏ a ∈ η.roots.toFinset,
        (1 - 1 / (Fintype.card F : ℝ) ^ (ℓ + η.rootMultiplicity a)) /
          (1 - 1 / (Fintype.card F : ℝ) ^ f_val) ≤
      1 / (1 - (Fintype.card ι : ℝ) / (Fintype.card F : ℝ) ^ f_val) := by
  have hsub : η.roots.toFinset ⊆ Finset.univ.image α := fun a ha ↦ by
    have ha_root := Multiset.mem_of_le (nodalModulus_eq_splitPoly α lam ▸
      Polynomial.roots.le_of_dvd (ne_zero_nodalModulus α lam) hηd) (Multiset.mem_toFinset.mp ha)
    obtain ⟨j, rfl, _⟩ := (Polynomial.mem_roots_splitPoly_iff α lam a).mp ha_root
    exact Finset.mem_image_of_mem α (Finset.mem_univ j)
  exact Real.prod_one_sub_div_one_sub_rpow_le η.roots.toFinset (Fintype.card ι)
    ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans Finset.card_univ.le))
    (Fintype.card F : ℝ) one_lt_card_field_real f_val hf_pos hnq
    fun a ↦ ℓ + η.rootMultiplicity a

/-- Numerical example from **Remark 2.11** (`main.tex:845-853`):
`L - d_f - d_g + 1 = 20, ℓ = 4, t = 10`. -/
theorem remark_example_parameters {L d_f d_g : ℕ}
    (hL : (L : ℝ) - (d_f : ℝ) - (d_g : ℝ) + 1 = 20) :
    srfTmax L d_f d_g 4 = 16 ∧ (10 : ℝ) ≤ srfTmax L d_f d_g 4 ∧
      -(((4 : ℝ) + 1) * (srfTmax L d_f d_g 4 - 10)) = -30 ∧
      ∀ q : ℝ, 0 < q →
        q ^ (-(((4 : ℝ) + 1) * (srfTmax L d_f d_g 4 - 10))) / q = q ^ (-31 : ℝ) := by
  have htmax : srfTmax L d_f d_g 4 = 16 := by rw [srfTmax_def, hL]; norm_num
  have hexp : -(((4 : ℝ) + 1) * (16 - 10)) = (-30 : ℝ) := by norm_num
  refine ⟨htmax, by linarith, by rw [htmax, hexp], fun q hq ↦ ?_⟩
  rw [htmax, hexp, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hq]; norm_num

end RadiusAndRootProduct

/-! ### 3. Single-Multiplier Probability Bound (`lm:probagpe`) -/

section SingleMultiplierProb

/-- Unit in `F[X] ⧸ Ideal.span {m}` induced by `IsCoprime g m`. -/
def unitMkOfIsCoprime {F : Type*} [Field F] {g m : F[X]}
    (hcop : IsCoprime g m) : (F[X] ⧸ Ideal.span {m})ˣ :=
  let a := hcop.choose; let b := hcop.choose_spec.choose
  have hab : a * g + b * m = 1 := hcop.choose_spec.choose_spec
  ⟨Ideal.Quotient.mk (Ideal.span {m}) g, Ideal.Quotient.mk (Ideal.span {m}) a,
    by rw [← map_mul, mul_comm, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq,
         Ideal.mem_span_singleton]; exact ⟨-b, by linear_combination hab⟩,
    by rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq,
         Ideal.mem_span_singleton]; exact ⟨-b, by linear_combination hab⟩⟩

/-- Coercion of `unitMkOfIsCoprime` to `F[X] ⧸ Ideal.span {m}` is `Ideal.Quotient.mk`. -/
@[simp]
theorem coe_unitMkOfIsCoprime {F : Type*} [Field F] {g m : F[X]} (hcop : IsCoprime g m) :
    ((unitMkOfIsCoprime hcop : (F[X] ⧸ Ideal.span {m})ˣ) : F[X] ⧸ Ideal.span {m}) =
      Ideal.Quotient.mk (Ideal.span {m}) g := by rfl

private def interSubtypeEquiv {α : Type*} (S T : Set α) : ↥(S ∩ T) ≃ {x : S | x.1 ∈ T} :=
  ⟨fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem mem_coprimeTupleSet_factor_of_dvd {F : Type*} [Field F] [DecidableEq F]
    {Λ m : F[X]} (hm_d : m ∣ Λ) {ℓ : ℕ} {x : Fin ℓ → F[X] ⧸ Ideal.span {Λ}}
    (hx : x ∈ Polynomial.coprimeTupleSet Λ 1 ℓ) :
    (fun i ↦ Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hm_d) (x i)) ∈
      Polynomial.coprimeTupleSet m 1 ℓ := by
  rw [Polynomial.mem_coprimeTupleSet_iff] at hx ⊢
  have hmk₁ : (fun i ↦ Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr hm_d) (x i)) =
      fun i ↦ Ideal.Quotient.mk (Ideal.span {m}) (Polynomial.quotRem Λ (x i)) :=
    funext fun i ↦ by nth_rw 1 [← Polynomial.mk_quotRem Λ (x i), Ideal.Quotient.factor_mk]
  have hx_mk : x = fun i ↦ Ideal.Quotient.mk (Ideal.span {Λ}) (Polynomial.quotRem Λ (x i)) :=
    funext fun i ↦ (Polynomial.mk_quotRem Λ (x i)).symm
  have hgcd1 : gcd Λ (Finset.univ.gcd fun i ↦ Polynomial.quotRem Λ (x i)) = 1 := by
    conv_lhs => rw [← Polynomial.tupleModGcd_mk Λ, ← hx_mk]; exact hx
  have hdvd1 : gcd m (Finset.univ.gcd fun i ↦ Polynomial.quotRem Λ (x i)) ∣ 1 :=
    hgcd1 ▸ dvd_gcd ((gcd_dvd_left _ _).trans hm_d) (gcd_dvd_right _ _)
  rw [hmk₁, Polynomial.tupleModGcd_mk]
  exact (associated_of_dvd_dvd hdvd1 (one_dvd _)).eq_of_normalized
    (normalize_gcd _ _) normalize_one

private theorem polyModDegLe_mul_gcd_iff {F : Type*} [Field F] [DecidableEq F]
    {Λ : F[X]} (hΛm : Λ.Monic) (C : ℤ) (φ x : F[X] ⧸ Ideal.span {Λ}) :
    let η := Polynomial.tupleModGcd Λ (fun _ : Fin 1 ↦ φ)
    let m := Λ / η; let uφ := Polynomial.quotRem Λ φ / η
    have hm_d : m ∣ Λ := ⟨η, by
      rw [mul_comm, EuclideanDomain.mul_div_cancel'
        (Polynomial.tupleModGcd_monic hΛm.ne_zero _).ne_zero
        (Polynomial.tupleModGcd_dvd_left _ _)]⟩
    φ * x ∈ Polynomial.polyModDegLe Λ C ↔ Ideal.Quotient.mk (Ideal.span {m}) uφ *
      Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hm_d) x ∈
        Polynomial.polyModDegLe m (C - (η.natDegree : ℤ)) := by
  intro η m uφ hm_d
  have hηm : η.Monic := Polynomial.tupleModGcd_monic hΛm.ne_zero _
  have hη_mul : η * m = Λ :=
    EuclideanDomain.mul_div_cancel' hηm.ne_zero (Polynomial.tupleModGcd_dvd_left _ _)
  have hφ_mul : η * uφ = Polynomial.quotRem Λ φ :=
    EuclideanDomain.mul_div_cancel' hηm.ne_zero (Polynomial.tupleModGcd_dvd_quotRem Λ _ 0)
  have hrem_eq : Polynomial.quotRem Λ (φ * x) =
      η * Polynomial.quotRem m (Ideal.Quotient.mk (Ideal.span {m}) uφ *
        Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hm_d) x) := by
    nth_rw 1 [← Polynomial.mk_quotRem Λ φ, ← hφ_mul, ← Polynomial.mk_quotRem Λ x]
    rw [← map_mul, mul_assoc, Polynomial.quotRem_mk]
    nth_rw 2 [← Polynomial.mk_quotRem Λ x]
    rw [Ideal.Quotient.factor_mk, ← map_mul, Polynomial.quotRem_mk]
    conv_lhs => rhs; rw [← hη_mul]
    exact mul_mod_mul_left
  rw [Polynomial.mem_polyModDegLe_iff, Polynomial.mem_polyModDegLe_iff, hrem_eq]
  set q := Polynomial.quotRem m (Ideal.Quotient.mk (Ideal.span {m}) uφ *
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hm_d) x)
  rcases eq_or_ne q 0 with hq0 | hq0
  · rw [hq0, mul_zero, degree_zero]; split_ifs <;> simp
  · have hηq_ne : η * q ≠ 0 := mul_ne_zero hηm.ne_zero hq0
    have hdeg_ηq : (η * q).degree = ((η.natDegree + q.natDegree : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hηq_ne, natDegree_mul hηm.ne_zero hq0]
    split_ifs with h1 h2 h3
    · simp [hηq_ne, hq0]
    · exfalso; omega
    · rw [hdeg_ηq]; simp only [hq0, iff_false, not_le]
      exact_mod_cast (by omega : C.toNat < η.natDegree + q.natDegree)
    · rw [hdeg_ηq, degree_eq_natDegree hq0]; norm_cast; omega

private def factorFiberEquivPowLinear {F : Type*} [Field F] [DecidableEq F]
    (a : F) {μ ν : ℕ} (hμ : 1 ≤ μ) (hμν : μ ≤ ν) (ℓ : ℕ) :
    Polynomial.coprimeTupleSet ((X - C a) ^ ν) 1 ℓ ≃
      Polynomial.coprimeTupleSet ((X - C a) ^ μ) 1 ℓ ×
        (Fin ℓ → F[X] ⧸ Ideal.span {(X - C a) ^ (ν - μ)}) :=
  let mν : F[X] := (X - C a) ^ ν; let mμ : F[X] := (X - C a) ^ μ
  let mκ : F[X] := (X - C a) ^ (ν - μ)
  have hmν_ne : mν ≠ 0 := ((monic_X_sub_C a).pow ν).ne_zero
  have hmμ_ne : mμ ≠ 0 := ((monic_X_sub_C a).pow μ).ne_zero
  have hmκ_ne : mκ ≠ 0 := ((monic_X_sub_C a).pow (ν - μ)).ne_zero
  have hmν_eq : mν = mμ * mκ := by dsimp [mν, mμ, mκ]; rw [← pow_add, Nat.add_sub_of_le hμν]
  have hmμ_dvd : mμ ∣ mν := pow_dvd_pow (X - C a) hμν
  have hle_span := Ideal.span_singleton_le_span_singleton.mpr hmμ_dvd
  { toFun := fun x ↦ (⟨fun i ↦ Ideal.Quotient.factor hle_span (x.1 i),
        mem_coprimeTupleSet_factor_of_dvd hmμ_dvd x.2⟩,
      fun i ↦ Ideal.Quotient.mk (Ideal.span {mκ}) (Polynomial.quotRem mν (x.1 i) / mμ))
    invFun := fun yz ↦ ⟨fun i ↦ Ideal.Quotient.mk (Ideal.span {mν})
        (Polynomial.quotRem mμ (yz.1.1 i) + mμ * Polynomial.quotRem mκ (yz.2 i)), by
      rw [Polynomial.mem_coprimeTupleSet_iff, Polynomial.tupleModGcd_mk, ← normalize_gcd _ _,
        normalize_eq_one, gcd_isUnit_iff]; refine IsCoprime.pow_left ?_
      rw [(irreducible_X_sub_C a).prime.coprime_iff_not_dvd, Finset.dvd_gcd_iff]; intro hlin
      have hlin_mμ : X - C a ∣ mμ := dvd_pow_self _ (by omega)
      have hy_gcd : X - C a ∣ Polynomial.tupleModGcd mμ yz.1.1 :=
        (Polynomial.dvd_tupleModGcd_iff _ _ _).mpr ⟨hlin_mμ, fun i ↦
          (dvd_add_left (hlin_mμ.trans (dvd_mul_right mμ _))).mp (hlin i (Finset.mem_univ i))⟩
      have hy := yz.1.2; rw [Polynomial.mem_coprimeTupleSet_iff] at hy; rw [hy] at hy_gcd
      exact (irreducible_X_sub_C a).not_isUnit (isUnit_of_dvd_one hy_gcd)⟩
    left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by
      dsimp only; set r := Polynomial.quotRem mν (x.1 i)
      have hr_lt := Polynomial.degree_quotRem_lt hmν_ne (x.1 i)
      have hfac_rem : Polynomial.quotRem mμ (Ideal.Quotient.factor hle_span (x.1 i)) = r % mμ := by
        nth_rw 1 [← Polynomial.mk_quotRem mν (x.1 i), Ideal.Quotient.factor_mk,
          Polynomial.quotRem_mk]
      have hdiv_lt : (r / mμ).degree < mκ.degree := by
        rcases eq_or_ne (r / mμ) 0 with hq0 | hq0
        · rw [hq0, degree_zero, degree_eq_natDegree hmκ_ne]; exact WithBot.bot_lt_coe _
        · have hmod_lt : (r % mμ).degree < (mμ * (r / mμ)).degree :=
            (Polynomial.degree_mod_lt r hmμ_ne).trans_le (by
              rw [degree_eq_natDegree hmμ_ne, degree_eq_natDegree (mul_ne_zero hmμ_ne hq0),
                natDegree_mul hmμ_ne hq0]; exact_mod_cast Nat.le_add_right _ _)
          have hr_deg : r.degree = (mμ * (r / mμ)).degree := by
            nth_rw 1 [← EuclideanDomain.div_add_mod r mμ]
            exact Polynomial.degree_add_eq_left_of_degree_lt hmod_lt
          rw [hr_deg, hmν_eq, degree_mul, degree_mul] at hr_lt
          exact (WithBot.add_lt_add_iff_left (degree_ne_bot.mpr hmμ_ne)).mp hr_lt
      rw [hfac_rem, Polynomial.quotRem_mk, (mod_eq_self_iff hmκ_ne).mpr hdiv_lt,
        add_comm, EuclideanDomain.div_add_mod, Polynomial.mk_quotRem]
    right_inv := fun yz ↦ Prod.ext (Subtype.ext <| funext fun i ↦ by
      dsimp only; conv_rhs => rw [← Polynomial.mk_quotRem mμ (yz.1.1 i)]
      rw [Ideal.Quotient.factor_mk, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-Polynomial.quotRem mκ (yz.2 i), by ring⟩) (funext fun i ↦ by
      dsimp only
      set r₁ := Polynomial.quotRem mμ (yz.1.1 i); set r₂ := Polynomial.quotRem mκ (yz.2 i)
      have hdeg₁ : r₁.degree < mν.degree := (Polynomial.degree_quotRem_lt hmμ_ne _).trans_le (by
        rw [degree_eq_natDegree hmμ_ne, degree_eq_natDegree hmν_ne]
        exact_mod_cast (by simp [mμ, mν, hμν] : mμ.natDegree ≤ mν.natDegree))
      have hp_lt : (r₁ + mμ * r₂).degree < mν.degree := (Polynomial.degree_add_le _ _).trans_lt
        (max_lt hdeg₁ (hmν_eq ▸ degree_mul_quotRem_lt hmμ_ne hmκ_ne (yz.2 i)))
      have hmod_p : (r₁ + mμ * r₂) % mμ = r₁ := by
        have h1 : (r₁ + mμ * r₂) % mμ = r₁ % mμ := by
          rw [← sub_eq_zero, ← Polynomial.sub_mod, EuclideanDomain.mod_eq_zero]; exact ⟨r₂, by ring⟩
        rw [h1, (mod_eq_self_iff hmμ_ne).mpr (Polynomial.degree_quotRem_lt hmμ_ne (yz.1.1 i))]
      have hdiv_p : (r₁ + mμ * r₂) / mμ = r₂ := by
        have hdm := EuclideanDomain.div_add_mod (r₁ + mμ * r₂) mμ; rw [hmod_p] at hdm
        exact mul_left_cancel₀ hmμ_ne (by linear_combination hdm)
      rw [Polynomial.quotRem_mk, (mod_eq_self_iff hmν_ne).mpr hp_lt, hdiv_p,
        Polynomial.mk_quotRem]) }

private theorem coprimeTupleSet_card_factor_ratio {F : Type*} [Field F] [DecidableEq F]
    {Λ m : F[X]} (hΛm : Λ.Monic) (hΛs : Λ.Splits) (hm_m : m.Monic) (hm_d : m ∣ Λ)
    (ℓ : ℕ) (A : Set (Fin ℓ → F[X] ⧸ Ideal.span {m})) :
    let π := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hm_d)
    (Polynomial.coprimeTupleSet Λ 1 ℓ ∩ {x | (fun i ↦ π (x i)) ∈ A}).ncard *
        (Polynomial.coprimeTupleSet m 1 ℓ).ncard =
      (Polynomial.coprimeTupleSet m 1 ℓ ∩ A).ncard * (Polynomial.coprimeTupleSet Λ 1 ℓ).ncard := by
  intro π
  classical
  have hm_s : m.Splits := hΛs.of_dvd hΛm.ne_zero hm_d
  have hm_sub : m.roots.toFinset ⊆ Λ.roots.toFinset := fun a ha ↦ Multiset.mem_toFinset.mpr
    (Multiset.mem_of_le (Polynomial.roots.le_of_dvd hΛm.ne_zero hm_d) (Multiset.mem_toFinset.mp ha))
  let eSub : {x : Λ.roots.toFinset // (x : F) ∈ m.roots.toFinset} ≃ m.roots.toFinset :=
    ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun a ↦ ⟨⟨a.1, hm_sub a.2⟩, a.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eFib : (a : m.roots.toFinset) →
      Polynomial.coprimeTupleSet ((X - C (a : F)) ^ Λ.rootMultiplicity (a : F)) 1 ℓ ≃
        Polynomial.coprimeTupleSet ((X - C (a : F)) ^ m.rootMultiplicity (a : F)) 1 ℓ ×
          (Fin ℓ → F[X] ⧸ Ideal.span
            {(X - C (a : F)) ^ (Λ.rootMultiplicity (a : F) - m.rootMultiplicity (a : F))}) :=
    fun a ↦ factorFiberEquivPowLinear (a : F) ((Polynomial.rootMultiplicity_pos hm_m.ne_zero).mpr
      ((Polynomial.mem_roots hm_m.ne_zero).mp (Multiset.mem_toFinset.mp a.2)))
      (Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hΛm.ne_zero hm_d (a : F)) ℓ
  let Fiber := ((a : m.roots.toFinset) → Fin ℓ → F[X] ⧸ Ideal.span
      {(X - C (a : F)) ^ (Λ.rootMultiplicity (a : F) - m.rootMultiplicity (a : F))}) ×
    ((a : {x : Λ.roots.toFinset // (x : F) ∉ m.roots.toFinset}) →
      Polynomial.coprimeTupleSet ((X - C (a.1 : F)) ^ Λ.rootMultiplicity (a.1 : F)) 1 ℓ)
  let eFac := Polynomial.coprimeTupleSetFactorProdEquiv ℓ hm_m hm_s
  let eMain : Polynomial.coprimeTupleSet Λ 1 ℓ ≃ Polynomial.coprimeTupleSet m 1 ℓ × Fiber :=
    (Polynomial.coprimeTupleSetFactorProdEquiv ℓ hΛm hΛs).trans <|
    (Equiv.piEquivPiSubtypeProd (fun a : Λ.roots.toFinset ↦ (a : F) ∈ m.roots.toFinset) _).trans <|
    (Equiv.prodCongr (((Equiv.piCongrLeft _ eSub).trans (Equiv.piCongrRight eFib)).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)) (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr eFac.symm (Equiv.refl _))
  have hfst (x : Polynomial.coprimeTupleSet Λ 1 ℓ) : (eMain x).1.1 = fun i ↦ π (x.1 i) := by
    have hEq : (eMain x).1 = ⟨fun i ↦ π (x.1 i), mem_coprimeTupleSet_factor_of_dvd hm_d x.2⟩ := by
      apply eFac.injective; ext a i
      have hfst_def : (eMain x).1 = eFac.symm (fun a ↦ (eFib a
          (Polynomial.coprimeTupleSetFactorProdEquiv ℓ hΛm hΛs x ⟨a.1, hm_sub a.2⟩)).1) := rfl
      rw [hfst_def, Equiv.apply_symm_apply, Polynomial.coe_coprimeTupleSetFactorProdEquiv]
      dsimp only [eFib, factorFiberEquivPowLinear, Equiv.coe_fn_mk]
      rw [Polynomial.coe_coprimeTupleSetFactorProdEquiv]
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.1 i)
      rw [← hp, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk,
        Ideal.Quotient.factor_mk]
    exact congrArg Subtype.val hEq
  have hsub_eq : {x : Polynomial.coprimeTupleSet Λ 1 ℓ | (fun i ↦ π (x.1 i)) ∈ A} ≃
      {y : Polynomial.coprimeTupleSet m 1 ℓ | y.1 ∈ A} × Fiber :=
    { toFun := fun x ↦ (⟨(eMain x.1).1, by simp only [Set.mem_ofPred_eq, hfst]; exact x.2⟩,
        (eMain x.1).2)
      invFun := fun p ↦ ⟨eMain.symm (p.1.1, p.2), by
        simp only [Set.mem_ofPred_eq, ← hfst, eMain.apply_symm_apply]; exact p.1.2⟩
      left_inv := fun x ↦ Subtype.ext (eMain.symm_apply_apply x.1)
      right_inv := fun ⟨⟨y, hy⟩, z⟩ ↦ by
        dsimp only; have h := eMain.apply_symm_apply (y, z)
        have h1 : (eMain (eMain.symm (y, z))).1 = y := congrArg Prod.fst h
        have h2 : (eMain (eMain.symm (y, z))).2 = z := congrArg Prod.snd h
        exact Prod.ext (Subtype.ext h1) h2 }
  have hcard_tot : (Polynomial.coprimeTupleSet Λ 1 ℓ).ncard =
      (Polynomial.coprimeTupleSet m 1 ℓ).ncard * Nat.card Fiber := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr eMain, Nat.card_prod, Nat.card_coe_set_eq]
  have hcard_sub : (Polynomial.coprimeTupleSet Λ 1 ℓ ∩ {x | (fun i ↦ π (x i)) ∈ A}).ncard =
      (Polynomial.coprimeTupleSet m 1 ℓ ∩ A).ncard * Nat.card Fiber := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr ((interSubtypeEquiv _ _).trans hsub_eq),
      Nat.card_prod, ← Nat.card_congr (interSubtypeEquiv (Polynomial.coprimeTupleSet m 1 ℓ) A),
      Nat.card_coe_set_eq]
  rw [hcard_sub, hcard_tot]; ring

/-- **Lemma 2.15** (`main.tex:981-1059`), generalized to arbitrary monic
splitting modulus `Λ` and cutoff `C : ℤ`. -/
theorem prob_coprimeTupleSet_mul_mem_polyModDegLe_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Λ g : F[X]} (hΛm : Λ.Monic) (hΛs : Λ.Splits) (hcop : IsCoprime g Λ)
    (C : ℤ) {ℓ : ℕ} (hℓ : 0 < ℓ) {φ : F[X] ⧸ Ideal.span {Λ}} (hφ : φ ≠ 0)
    (hfin_cop : (Polynomial.coprimeTupleSet Λ 1 ℓ).Finite) :
    let η := Polynomial.tupleModGcd Λ (fun _ : Fin 1 ↦ φ)
    (@MeasureTheory.Measure.uniformOfFinset (Fin ℓ → F[X] ⧸ Ideal.span {Λ}) ⊤
        hfin_cop.toFinset).real
      {E' | ∀ i : Fin ℓ,
        Ideal.Quotient.mk (Ideal.span {Λ}) g * φ * E' i ∈ Polynomial.polyModDegLe Λ C} ≤
      if C - (η.natDegree : ℤ) < 0 then 0
      else ((Fintype.card F : ℝ) ^ ((ℓ : ℤ) * (C - (Λ.natDegree : ℤ) + 1))) /
        ∏ _a ∈ (Λ / η).roots.toFinset, (1 - 1 / (Fintype.card F : ℝ) ^ ℓ) := by
  intro η
  classical
  let q : ℝ := (Fintype.card F : ℝ)
  have hq0 : q ≠ 0 := (zero_lt_one.trans (one_lt_card_field_real (F := F))).ne'
  have hηm : η.Monic := Polynomial.tupleModGcd_monic hΛm.ne_zero _
  have hηd : η ∣ Λ := Polynomial.tupleModGcd_dvd_left _ _; set m := Λ / η
  have hη_mul : η * m = Λ := EuclideanDomain.mul_div_cancel' hηm.ne_zero hηd
  have hm_m : m.Monic := monic_div_of_dvd hΛm hηm hηd
  have hm_d : m ∣ Λ := ⟨η, by rw [mul_comm, hη_mul]⟩
  have hm_s : m.Splits := hΛs.of_dvd hΛm.ne_zero hm_d
  have hm_ne1 : m ≠ 1 := fun hm1 ↦ by
    have hΛη : Λ = η := by rw [← hη_mul, hm1, mul_one]
    have hΛ_dvd_φ : Λ ∣ Polynomial.quotRem Λ φ := by
      conv_lhs => rw [hΛη]
      exact Polynomial.tupleModGcd_dvd_quotRem Λ (fun _ : Fin 1 ↦ φ) 0
    exact hφ ((Polynomial.quotRem_eq_zero_iff Λ φ).mp (Polynomial.eq_zero_of_dvd_of_degree_lt
      hΛ_dvd_φ (Polynomial.degree_quotRem_lt hΛm.ne_zero φ)))
  set uφ := Polynomial.quotRem Λ φ / η
  have hφ_mul : η * uφ = Polynomial.quotRem Λ φ :=
    EuclideanDomain.mul_div_cancel' hηm.ne_zero
      (Polynomial.tupleModGcd_dvd_quotRem Λ (fun _ : Fin 1 ↦ φ) 0)
  have hcop_uφ : IsCoprime uφ m := by
    rw [← gcd_isUnit_iff]
    have hd_dvd : η * gcd uφ m ∣ η := by
      rw [Polynomial.dvd_tupleModGcd_iff]
      refine ⟨hη_mul ▸ mul_dvd_mul_left η (gcd_dvd_right uφ m), fun _ ↦ ?_⟩
      rw [← hφ_mul]; exact mul_dvd_mul_left η (gcd_dvd_left uφ m)
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hηm.ne_zero).mp (by simpa using hd_dvd))
  let π := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hm_d)
  let ug := unitMkOfIsCoprime hcop; let uu := unitMkOfIsCoprime hcop_uφ
  let S_bad : Set (Fin ℓ → F[X] ⧸ Ideal.span {Λ}) :=
    {E' | ∀ i : Fin ℓ,
      Ideal.Quotient.mk (Ideal.span {Λ}) g * φ * E' i ∈ Polynomial.polyModDegLe Λ C}
  let A : Set (Fin ℓ → F[X] ⧸ Ideal.span {m}) :=
    {y | ∀ i : Fin ℓ, Ideal.Quotient.mk (Ideal.span {m}) uφ * y i ∈
      Polynomial.polyModDegLe m (C - (η.natDegree : ℤ))}
  have hshift_eq : (Polynomial.coprimeTupleSet Λ 1 ℓ ∩ S_bad).ncard =
      (Polynomial.coprimeTupleSet Λ 1 ℓ ∩ {x | (fun i ↦ π (x i)) ∈ A}).ncard := by
    let eShift := Polynomial.coprimeTupleSetMulUnitEquiv Λ 1 ℓ ug
    have he_mem : ∀ E' : Polynomial.coprimeTupleSet Λ 1 ℓ,
        E'.1 ∈ S_bad ↔ (fun i ↦ π ((eShift E').1 i)) ∈ A := fun E' ↦ forall_congr' fun i ↦ by
      rw [Polynomial.coe_coprimeTupleSetMulUnitEquiv, coe_unitMkOfIsCoprime]
      rw [show Ideal.Quotient.mk (Ideal.span {Λ}) g * φ * E'.1 i =
        φ * (Ideal.Quotient.mk (Ideal.span {Λ}) g * E'.1 i) by ring]
      exact polyModDegLe_mul_gcd_iff hΛm C φ _
    let eMid : {E' : Polynomial.coprimeTupleSet Λ 1 ℓ | E'.1 ∈ S_bad} ≃
        {F' : Polynomial.coprimeTupleSet Λ 1 ℓ | (fun i ↦ π (F'.1 i)) ∈ A} :=
      { toFun := fun x ↦ ⟨eShift x.1, (he_mem x.1).mp x.2⟩
        invFun := fun x ↦ ⟨eShift.symm x.1, (he_mem (eShift.symm x.1)).mpr
          (by simpa only [Equiv.apply_symm_apply, Set.mem_ofPred_eq] using x.2)⟩
        left_inv := fun x ↦ Subtype.ext (eShift.symm_apply_apply x.1)
        right_inv := fun x ↦ Subtype.ext (eShift.apply_symm_apply x.1) }
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr <| ((interSubtypeEquiv (Polynomial.coprimeTupleSet Λ 1 ℓ) S_bad).trans
      eMid).trans (interSubtypeEquiv (Polynomial.coprimeTupleSet Λ 1 ℓ)
      {x | (fun i ↦ π (x i)) ∈ A}).symm
  rw [uniformOfFinset_real_eq_ncard_div hfin_cop S_bad, hshift_eq]
  split_ifs with hneg
  · have hemp : Polynomial.coprimeTupleSet Λ 1 ℓ ∩ {x | (fun i ↦ π (x i)) ∈ A} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro x ⟨hx_cop, hx_A⟩
      have hsing := Polynomial.polyModDegLe_eq_singleton_zero_of_lt_zero m hneg
      have hπ0 (i : Fin ℓ) : π (x i) = 0 := by
        have h := hx_A i; simp only [hsing, Set.mem_singleton_iff] at h
        exact uu.mul_right_eq_zero.mp h
      have hm_dvd_1 : m ∣ (1 : F[X]) := by
        rw [Polynomial.mem_coprimeTupleSet_iff] at hx_cop
        rw [← hx_cop, Polynomial.dvd_tupleModGcd_iff]; refine ⟨hm_d, fun i ↦ ?_⟩
        have hpi := hπ0 i; nth_rw 1 [← Polynomial.mk_quotRem Λ (x i)] at hpi
        rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton] at hpi
      exact hm_ne1 (hm_m.eq_one_of_isUnit (isUnit_of_dvd_one hm_dvd_1))
    rw [hemp, Set.ncard_empty, Nat.cast_zero, zero_div]
  · have hratio := coprimeTupleSet_card_factor_ratio hΛm hΛs hm_m hm_d ℓ A
    have hpos_m : 0 < ((Polynomial.coprimeTupleSet m 1 ℓ).ncard : ℝ) := by
      exact_mod_cast (Polynomial.coprimeTupleSet_nonempty hℓ monic_one (one_dvd m)).ncard_pos
        (coprimeTupleSet_finite hm_m.ne_zero ℓ)
    have hpos_Λ : 0 < ((Polynomial.coprimeTupleSet Λ 1 ℓ).ncard : ℝ) := by
      exact_mod_cast (Polynomial.coprimeTupleSet_nonempty hℓ monic_one (one_dvd Λ)).ncard_pos
        hfin_cop
    have hratio_real :
        ((Polynomial.coprimeTupleSet Λ 1 ℓ ∩ {x | (fun i ↦ π (x i)) ∈ A}).ncard : ℝ) /
          ((Polynomial.coprimeTupleSet Λ 1 ℓ).ncard : ℝ) =
        ((Polynomial.coprimeTupleSet m 1 ℓ ∩ A).ncard : ℝ) /
          ((Polynomial.coprimeTupleSet m 1 ℓ).ncard : ℝ) := by
      rw [div_eq_div_iff hpos_Λ.ne' hpos_m.ne']; exact_mod_cast hratio
    rw [hratio_real]
    have hA_card : A.ncard = (Polynomial.polyModDegLe m (C - (η.natDegree : ℤ))).ncard ^ ℓ := by
      let T : Set (F[X] ⧸ Ideal.span {m}) :=
        {y | Ideal.Quotient.mk (Ideal.span {m}) uφ * y ∈
          Polynomial.polyModDegLe m (C - (η.natDegree : ℤ))}
      have hT_card : T.ncard = (Polynomial.polyModDegLe m (C - (η.natDegree : ℤ))).ncard :=
        Set.ncard_congr' ⟨fun y ↦ ⟨(uu : F[X] ⧸ Ideal.span {m}) * y.1, y.2⟩,
          fun z ↦ ⟨(uu⁻¹ : (F[X] ⧸ Ideal.span {m})ˣ) * z.1, by
            change (uu : F[X] ⧸ Ideal.span {m}) *
              ((uu⁻¹ : (F[X] ⧸ Ideal.span {m})ˣ) * z.1) ∈ Polynomial.polyModDegLe m _
            rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]; exact z.2⟩,
          fun y ↦ Subtype.ext (by
            dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]),
          fun z ↦ Subtype.ext (by
            dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul])⟩
      have hA_pi : A = Set.pi Set.univ fun _ : Fin ℓ ↦ T := by ext y; simp [A, T]
      rw [hA_pi, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi fun _ : Fin ℓ ↦ T),
        Nat.card_fun, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin, hT_card]
    have hnum_le : ((Polynomial.coprimeTupleSet m 1 ℓ ∩ A).ncard : ℝ) ≤
        q ^ (ℓ * (C - (η.natDegree : ℤ) + 1).toNat) := by
      have _ : Finite (Fin ℓ → F[X] ⧸ Ideal.span {m}) := by
        have := finite_polyQuot hm_m.ne_zero; exact Pi.finite
      have hsub := Set.ncard_le_ncard
        (Set.inter_subset_right (s := Polynomial.coprimeTupleSet m 1 ℓ) (t := A)) (Set.toFinite A)
      have hpoly_le : (Polynomial.polyModDegLe m (C - (η.natDegree : ℤ))).ncard ≤
          Fintype.card F ^ (C - (η.natDegree : ℤ) + 1).toNat := by
        rw [Polynomial.ncard_polyModDegLe hm_m.ne_zero (C - (η.natDegree : ℤ))]
        split_ifs <;> first | exfalso; omega | exact le_rfl |
          exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
      have hA_le : A.ncard ≤ Fintype.card F ^ (ℓ * (C - (η.natDegree : ℤ) + 1).toNat) := by
        rw [hA_card, mul_comm, pow_mul]; exact Nat.pow_le_pow_left hpoly_le ℓ
      dsimp only [q]; exact_mod_cast hsub.trans hA_le
    have hden_eq : ((Polynomial.coprimeTupleSet m 1 ℓ).ncard : ℝ) =
        q ^ (ℓ * m.natDegree) * ∏ _a ∈ m.roots.toFinset, (1 - 1 / q ^ ℓ) := by
      simpa only [EuclideanDomain.div_one] using
        real_ncard_coprimeTupleSet_divisor ℓ hm_m hm_s monic_one (one_dvd m)
    have hexp : (((ℓ * (C - (η.natDegree : ℤ) + 1).toNat : ℕ) : ℤ) -
          ((ℓ * m.natDegree : ℕ) : ℤ)) = (ℓ : ℤ) * (C - (Λ.natDegree : ℤ) + 1) := by
      have hdeg_Λ : Λ.natDegree = η.natDegree + m.natDegree := by
        rw [← hη_mul, natDegree_mul hηm.ne_zero hm_m.ne_zero]
      have htoNat : ((C - (η.natDegree : ℤ) + 1).toNat : ℤ) = C - (η.natDegree : ℤ) + 1 := by omega
      push_cast; rw [htoNat, hdeg_Λ]; push_cast; ring
    calc ((Polynomial.coprimeTupleSet m 1 ℓ ∩ A).ncard : ℝ) /
          ((Polynomial.coprimeTupleSet m 1 ℓ).ncard : ℝ)
        ≤ q ^ (ℓ * (C - (η.natDegree : ℤ) + 1).toNat) /
            (q ^ (ℓ * m.natDegree) * ∏ _a ∈ m.roots.toFinset, (1 - 1 / q ^ ℓ)) :=
          hden_eq ▸ div_le_div_of_nonneg_right hnum_le (hden_eq ▸ hpos_m.le)
      _ = q ^ ((ℓ : ℤ) * (C - (Λ.natDegree : ℤ) + 1)) /
            ∏ _a ∈ m.roots.toFinset, (1 - 1 / q ^ ℓ) := by
          rw [← div_div]; congr 1
          rw [← zpow_natCast q (ℓ * _), ← zpow_natCast q (ℓ * m.natDegree), ← zpow_sub₀ hq0, hexp]

end SingleMultiplierProb

end Papers.arxiv_2508_05284
