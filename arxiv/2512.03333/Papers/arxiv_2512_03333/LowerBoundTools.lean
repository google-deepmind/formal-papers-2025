module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Haoxuan Chen, Yuehaw Khoo, Lexing
   Ying, "Sketch Tomography: Hybridizing Classical Shadow and Matrix Product State",
   arXiv:2512.03333 (v2), https://arxiv.org/abs/2512.03333. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic

/-!
# Information-Theoretic Lower Bound Tools: Varshamov–Gilbert Lemma and Fano's Method

This module formalizes the binary Varshamov–Gilbert packing lemma, Fano's multiple-hypothesis
testing lower bound, and the symmetric Bernoulli relative-entropy bound from `arXiv:2512.03333v2`
(Section 7), all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `varshamov_gilbert_binary`, `sum_abs_sub_eq_card_filter`,
  `sum_abs_sub_ge_of_varshamov_gilbert`: existence of `2 ^ (D / 8) + 1` binary strings in
  `Fin D → Fin 2` starting at `0` with pairwise Hamming and `ℓ₁` separation at least `D / 8`.
* `fano_method_ennreal`, `fano_method`, `exists_measureReal_ne_ge_fano`,
  `exists_measureReal_ne_ge_fano_ennreal`: Fano's testing lower bound in extended-nonnegative
  and real forms.
* `binaryKL_symm_le`, `toReal_binaryKL_symm_le`: symmetric Bernoulli KL bound `≤ 4 * γ`.

## Source correspondence

* `sn-article.tex`: `\label{lem: Fano's method}` (L1184–1194), `\label{thm: VG lemma}`
  (L1197–1205), `\label{eqn: VG lemma l1 norm difference}` (L1202), and the symmetric Bernoulli
  relative-entropy bound (L1286–1291).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03333

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal

/-! ### 1. Binary Varshamov–Gilbert Lemma -/

section VarshamovGilbert

private lemma hammingBallVolume_binary_lt {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.hammingBallVolume 2 (8 * m) (m - 1) < 2 ^ (7 * m) := by
  have h1 : 2 ^ (7 * m + 1) * TauCeti.hammingBallVolume 2 (8 * m) (m - 1) ≤
      ∑ j ∈ Finset.range (8 * m + 1), (8 * m).choose j * 2 ^ (8 * m - j) := by
    rw [TauCeti.hammingBallVolume_def, Nat.sub_add_cancel hm, Finset.mul_sum]
    have hterm : ∑ j ∈ Finset.range m, 2 ^ (7 * m + 1) * ((8 * m).choose j * (2 - 1) ^ j) ≤
        ∑ j ∈ Finset.range m, (8 * m).choose j * 2 ^ (8 * m - j) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      simp only [Nat.reduceSub, one_pow, mul_one]
      rw [mul_comm (2 ^ (7 * m + 1))]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    exact hterm.trans (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  have hbin : ∑ j ∈ Finset.range (8 * m + 1), (8 * m).choose j * 2 ^ (8 * m - j) =
      (1 + 2) ^ (8 * m) := by
    rw [add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  have hpow : (1 + 2) ^ (8 * m) < 2 ^ (7 * m + 1) * 2 ^ (7 * m) := by
    calc (1 + 2) ^ (8 * m) = (3 ^ 8) ^ m := by rw [show (1 + 2 : ℕ) = 3 by decide, pow_mul]
      _ = 6561 ^ m := by norm_num
      _ < 16384 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
      _ = 2 ^ (14 * m) := by rw [show (16384 : ℕ) = 2 ^ 14 by norm_num, ← pow_mul]
      _ < 2 ^ (14 * m + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ = 2 ^ (7 * m + 1) * 2 ^ (7 * m) := by
          rw [← pow_add, show 7 * m + 1 + 7 * m = 14 * m + 1 by omega]
  exact Nat.lt_of_mul_lt_mul_left (h1.trans_lt (hbin ▸ hpow))

private lemma xorFin2_shift_ne_iff (x y c : Fin 2) :
    ((if x = c then (0 : Fin 2) else 1) ≠ (if y = c then (0 : Fin 2) else 1)) ↔ x ≠ y := by
  fin_cases x <;> fin_cases y <;> fin_cases c <;> decide

/-- **Binary Varshamov–Gilbert lemma**: whenever `D > 0` is divisible by `8`, there exist
`2 ^ (D / 8) + 1` binary strings in `Fin D → Fin 2` starting with the all-zero string and
pairwise separated in Hamming distance by at least `D / 8`. -/
theorem varshamov_gilbert_binary {D : ℕ} (hD_pos : 0 < D) (hD_div : 8 ∣ D) :
    ∃ τ : Fin (2 ^ (D / 8) + 1) → (Fin D → Fin 2),
      τ 0 = (fun _ ↦ 0) ∧
      ∀ j k : Fin (2 ^ (D / 8) + 1), j ≠ k →
        D / 8 ≤ (Finset.univ.filter fun l : Fin D ↦ τ j l ≠ τ k l).card := by
  classical
  obtain ⟨m, rfl⟩ := hD_div
  have hm : 1 ≤ m := by omega
  rw [Nat.mul_div_right m (by decide)]
  obtain ⟨C, ⟨c₀, hc₀⟩, hC_sep, _, hC_card⟩ :=
    TauCeti.exists_code_gilbert_bound (ι := Fin (8 * m)) (α := Fin 2) hm
  simp only [Fintype.card_fin] at hC_card
  have hvol := hammingBallVolume_binary_lt hm
  have hcard_ge : 2 ^ m + 1 ≤ Nat.card C := by
    by_contra hlt; push Not at hlt
    have hmul : Nat.card C * TauCeti.hammingBallVolume 2 (8 * m) (m - 1) < 2 ^ (8 * m) := by
      calc Nat.card C * TauCeti.hammingBallVolume 2 (8 * m) (m - 1)
          ≤ 2 ^ m * TauCeti.hammingBallVolume 2 (8 * m) (m - 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ < 2 ^ m * 2 ^ (7 * m) := (Nat.mul_lt_mul_left (pow_pos (by decide) m)).mpr hvol
        _ = 2 ^ (8 * m) := by rw [← pow_add, show m + 7 * m = 8 * m by omega]
    omega
  let S : Finset (Fin (8 * m) → Fin 2) := C.toFinset
  have hS_card : 2 ^ m + 1 ≤ S.card := by
    simpa [S, Set.toFinset_card, Nat.card_eq_fintype_card] using hcard_ge
  have hS_erase : 2 ^ m ≤ (S.erase c₀).card := by
    have hc₀S : c₀ ∈ S := Set.mem_toFinset.mpr hc₀
    have := Finset.card_erase_of_mem hc₀S
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hS_erase
  let e : Fin (2 ^ m) ≃ T := (T.equivFinOfCardEq hT_card).symm
  let raw : Fin (2 ^ m + 1) → (Fin (8 * m) → Fin 2) :=
    Fin.cons c₀ (fun i : Fin (2 ^ m) ↦ (e i).1)
  let shift : (Fin (8 * m) → Fin 2) → (Fin (8 * m) → Fin 2) :=
    fun x l ↦ if x l = c₀ l then 0 else 1
  refine ⟨fun j ↦ shift (raw j), by ext l; simp [raw, shift], ?_⟩
  have hraw_mem : ∀ j, raw j ∈ C := fun j ↦ by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · simpa [raw] using hc₀
    · exact Set.mem_toFinset.mp (Finset.mem_of_mem_erase (hT_sub (e i).2))
  have hraw_inj : Function.Injective raw := fun j₁ j₂ heq ↦ by
    rcases Fin.eq_zero_or_eq_succ j₁ with rfl | ⟨i₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j₂ with rfl | ⟨i₂, rfl⟩
    · rfl
    · exact absurd (by simpa [raw] using heq.symm) (Finset.ne_of_mem_erase (hT_sub (e i₂).2))
    · exact absurd (by simpa [raw] using heq) (Finset.ne_of_mem_erase (hT_sub (e i₁).2))
    · simp only [raw, Fin.cons_succ] at heq; rw [e.injective (Subtype.ext heq)]
  intro j k hjk
  have hfilter : (Finset.univ.filter fun l : Fin (8 * m) ↦ shift (raw j) l ≠ shift (raw k) l) =
      Finset.univ.filter fun l : Fin (8 * m) ↦ raw j l ≠ raw k l := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, shift]
    exact xorFin2_shift_ne_iff _ _ _
  rw [hfilter]
  exact hC_sep (raw j) (hraw_mem j) (raw k) (hraw_mem k) (fun h ↦ hjk (hraw_inj h))

private lemma abs_sub_fin2_eq_ite (x y : Fin 2) :
    |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| = if x ≠ y then (1 : ℝ) else 0 := by
  fin_cases x <;> fin_cases y <;> norm_num

/-- On binary vectors in `Fin D → Fin 2`, the `ℓ₁` distance equals the Hamming distance. -/
theorem sum_abs_sub_eq_card_filter {D : ℕ} (u v : Fin D → Fin 2) :
    ∑ l : Fin D, |((u l : ℕ) : ℝ) - ((v l : ℕ) : ℝ)| =
      ((Finset.univ.filter fun l : Fin D ↦ u l ≠ v l).card : ℝ) := by
  simp_rw [abs_sub_fin2_eq_ite]; rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- **`ℓ₁` Varshamov–Gilbert corollary**: under `0 < D` and `8 ∣ D`, there exist
`2 ^ (D / 8) + 1` binary vectors starting at `0` whose pairwise `ℓ₁` separation is at least
`D / 8`. -/
theorem sum_abs_sub_ge_of_varshamov_gilbert {D : ℕ} (hD_pos : 0 < D) (hD_div : 8 ∣ D) :
    ∃ τ : Fin (2 ^ (D / 8) + 1) → (Fin D → Fin 2),
      τ 0 = (fun _ ↦ 0) ∧
      ∀ j k : Fin (2 ^ (D / 8) + 1), j ≠ k →
        (D : ℝ) / 8 ≤ ∑ l : Fin D, |((τ j l : ℕ) : ℝ) - ((τ k l : ℕ) : ℝ)| := by
  obtain ⟨τ, hτ0, hτ_sep⟩ := varshamov_gilbert_binary hD_pos hD_div
  refine ⟨τ, hτ0, fun j k hjk ↦ ?_⟩
  rw [sum_abs_sub_eq_card_filter, show (D : ℝ) / 8 = ((D / 8 : ℕ) : ℝ) by
    rw [Nat.cast_div hD_div (by norm_num)]; norm_num]
  exact Nat.cast_le.mpr (hτ_sep j k hjk)

end VarshamovGilbert

/-! ### 2. Binary KL Elementary Bounds and Fano's Method -/

section FanoAndBinaryKL

private noncomputable def klReal (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

private lemma klReal_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ klReal p q := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp only [klReal, zero_mul, sub_zero, zero_add, one_mul, one_div, Real.log_inv,
      Left.nonneg_neg_iff]
    exact Real.log_nonpos (by linarith) (by linarith)
  rcases hp1.eq_or_lt with rfl | hp_lt
  · simp only [klReal, sub_self, zero_mul, add_zero, one_mul]
    exact Real.log_nonneg ((one_le_div hq0).mpr hq1.le)
  have hp1' : 0 < 1 - p := sub_pos.mpr hp_lt
  have h1 : p * Real.log (q / p) ≤ q - p := by
    simpa [mul_sub, mul_div_cancel₀ _ hp_pos.ne'] using
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq0 hp_pos)) hp0
  have h2 : (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ (1 - q) - (1 - p) := by
    simpa [mul_sub, mul_div_cancel₀ _ hp1'.ne'] using
      mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hq1) hp1')) hp1'.le
  rw [klReal, show Real.log (p / q) = -Real.log (q / p) by rw [← Real.log_inv, inv_div],
    show Real.log ((1 - p) / (1 - q)) = -Real.log ((1 - q) / (1 - p)) by
      rw [← Real.log_inv, inv_div]]
  linarith

private lemma klReal_anti_right {p q₁ q₂ : ℝ} (hq1 : 0 < q₁) (hq12 : q₁ ≤ q₂) (hq2p : q₂ ≤ p)
    (hp1 : p ≤ 1) (hq21 : q₂ < 1) : klReal p q₂ ≤ klReal p q₁ := by
  have hp_pos : 0 < p := hq1.trans_le (hq12.trans hq2p)
  have hq2_pos : 0 < q₂ := hq1.trans_le hq12
  have h1q1 : 0 < 1 - q₁ := by linarith
  have h1q2 : 0 < 1 - q₂ := by linarith
  have hterm1 : (q₂ - q₁) / q₂ ≤ Real.log (p / q₁) - Real.log (p / q₂) := by
    have hdiv : Real.log (p / q₁) - Real.log (p / q₂) = -Real.log (q₁ / q₂) := by
      rw [← Real.log_div (div_pos hp_pos hq1).ne' (div_pos hp_pos hq2_pos).ne',
        show (p / q₁) / (p / q₂) = (q₁ / q₂)⁻¹ by field_simp [hp_pos.ne', hq1.ne', hq2_pos.ne'],
        Real.log_inv]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq1 hq2_pos)
    rw [show q₁ / q₂ - 1 = -((q₂ - q₁) / q₂) by field_simp [hq2_pos.ne']; ring] at hlog
    linarith
  have hterm2 : (1 - p) * (-(q₂ - q₁) / (1 - q₂)) ≤
      (1 - p) * (Real.log ((1 - p) / (1 - q₁)) - Real.log ((1 - p) / (1 - q₂))) := by
    rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
    · simp
    · have hp1' : 0 < 1 - p := sub_pos.mpr hp1_lt
      refine mul_le_mul_of_nonneg_left ?_ hp1'.le
      have hdiv : Real.log ((1 - p) / (1 - q₁)) - Real.log ((1 - p) / (1 - q₂)) =
          -Real.log ((1 - q₁) / (1 - q₂)) := by
        rw [← Real.log_div (div_pos hp1' h1q1).ne' (div_pos hp1' h1q2).ne',
          show ((1 - p) / (1 - q₁)) / ((1 - p) / (1 - q₂)) = ((1 - q₁) / (1 - q₂))⁻¹ by
            field_simp [hp1'.ne', h1q1.ne', h1q2.ne'], Real.log_inv]
      have hlog := Real.log_le_sub_one_of_pos (div_pos h1q1 h1q2)
      rw [show (1 - q₁) / (1 - q₂) - 1 = (q₂ - q₁) / (1 - q₂) by
        field_simp [h1q2.ne']; ring] at hlog
      rw [hdiv, neg_div]; linarith
  have hmul1 := mul_le_mul_of_nonneg_left hterm1 hp_pos.le
  have hcomb : 0 ≤ p * ((q₂ - q₁) / q₂) + (1 - p) * (-(q₂ - q₁) / (1 - q₂)) := by
    rw [show p * ((q₂ - q₁) / q₂) + (1 - p) * (-(q₂ - q₁) / (1 - q₂)) =
        (q₂ - q₁) * (p - q₂) / (q₂ * (1 - q₂)) by field_simp [hq2_pos.ne', h1q2.ne']; ring]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hq12) (sub_nonneg.mpr hq2p))
      (mul_pos hq2_pos h1q2).le
  rw [klReal, klReal]; linarith

private lemma klReal_mono_left {q p₁ p₂ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hqp : q ≤ p₁)
    (hp12 : p₁ ≤ p₂) (hp2 : p₂ ≤ 1) : klReal p₁ q ≤ klReal p₂ q := by
  have hp1_pos : 0 < p₁ := hq0.trans_le hqp
  have hp2_pos : 0 < p₂ := hp1_pos.trans_le hp12
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rcases eq_or_lt_of_le (hp12.trans hp2) with rfl | hp1_lt
  · have : p₂ = 1 := le_antisymm hp2 hp12; subst this; exact le_rfl
  have h1p1 : 0 < 1 - p₁ := sub_pos.mpr hp1_lt
  have htan_pos : 0 ≤ (p₂ - p₁) * (Real.log (p₁ / q) - Real.log ((1 - p₁) / (1 - q))) := by
    have hl1 : 0 ≤ Real.log (p₁ / q) := Real.log_nonneg ((one_le_div hq0).mpr hqp)
    have hl2 : Real.log ((1 - p₁) / (1 - q)) ≤ 0 :=
      Real.log_nonpos (div_nonneg h1p1.le h1q.le) ((div_le_one h1q).mpr (by linarith))
    exact mul_nonneg (sub_nonneg.mpr hp12) (by linarith)
  have hconv : 0 ≤ klReal p₂ q - klReal p₁ q -
      (p₂ - p₁) * (Real.log (p₁ / q) - Real.log ((1 - p₁) / (1 - q))) := by
    rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
    · have hdiv : Real.log (1 / q) - Real.log (p₁ / q) = -Real.log p₁ := by
        rw [← Real.log_div (div_pos one_pos hq0).ne' (div_pos hp1_pos hq0).ne',
          show (1 / q) / (p₁ / q) = p₁⁻¹ by field_simp [hq0.ne', hp1_pos.ne'], Real.log_inv]
      have hdiff : klReal 1 q - klReal p₁ q -
          (1 - p₁) * (Real.log (p₁ / q) - Real.log ((1 - p₁) / (1 - q))) = -Real.log p₁ := by
        simp only [klReal, sub_self, zero_mul, add_zero, one_mul]; linarith
      rw [hdiff, Left.nonneg_neg_iff]; exact Real.log_nonpos hp1_pos.le hp1_lt.le
    · have h1p2 : 0 < 1 - p₂ := sub_pos.mpr hp2_lt
      have hl1 : Real.log (p₂ / q) - Real.log (p₁ / q) = Real.log (p₂ / p₁) := by
        rw [← Real.log_div (div_pos hp2_pos hq0).ne' (div_pos hp1_pos hq0).ne']
        congr 1; field_simp [hq0.ne', hp1_pos.ne']
      have hl2 : Real.log ((1 - p₂) / (1 - q)) - Real.log ((1 - p₁) / (1 - q)) =
          Real.log ((1 - p₂) / (1 - p₁)) := by
        rw [← Real.log_div (div_pos h1p2 h1q).ne' (div_pos h1p1 h1q).ne']
        congr 1; field_simp [h1q.ne', hp1_lt.ne', h1p1.ne']
      have hid : klReal p₂ q - klReal p₁ q -
          (p₂ - p₁) * (Real.log (p₁ / q) - Real.log ((1 - p₁) / (1 - q))) = klReal p₂ p₁ := by
        rw [klReal, klReal, klReal]; linear_combination p₂ * hl1 + (1 - p₂) * hl2
      rw [hid]; exact klReal_nonneg hp2_pos.le hp2 hp1_pos hp1_lt
  linarith

private lemma klReal_tangent_lower_bound {M : ℕ} (hM : 2 ≤ M) {u q₀ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hq0 : 0 < q₀) (hq1 : q₀ < 1) :
    Real.log M + Real.log q₀ - u * Real.log (((M : ℝ) - 1) * q₀ / (1 - q₀)) ≤
      klReal (1 - u) (1 / M) := by
  have hM0 : (0 : ℝ) < M := by positivity
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have h1q : 0 < 1 - q₀ := sub_pos.mpr hq1
  have h1M : 0 < 1 - (1 : ℝ) / M := by rw [sub_pos, div_lt_one hM0]; exact hM1
  have hnn : 0 ≤ klReal (1 - u) q₀ := klReal_nonneg (by linarith) (by linarith) hq0 hq1
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp only [sub_zero, zero_mul] at hnn ⊢
    have hsplit : klReal 1 (1 / (M : ℝ)) - klReal 1 q₀ = Real.log M + Real.log q₀ := by
      simp only [klReal, sub_self, zero_mul, add_zero, one_mul, one_div, Real.log_inv]; ring
    linarith
  · have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have ht1 : Real.log ((1 - u) / (1 / (M : ℝ))) - Real.log ((1 - u) / q₀) =
        Real.log M + Real.log q₀ := by
      rw [← Real.log_div (div_pos h1u (div_pos one_pos hM0)).ne' (div_pos h1u hq0).ne',
        show ((1 - u) / (1 / (M : ℝ))) / ((1 - u) / q₀) = (M : ℝ) * q₀ by
          field_simp [h1u.ne', hM0.ne', hq0.ne'], Real.log_mul hM0.ne' hq0.ne']
    have ht2 : Real.log (u / (1 - 1 / (M : ℝ))) - Real.log (u / (1 - q₀)) =
        -Real.log (((M : ℝ) - 1) / ((M : ℝ) * (1 - q₀))) := by
      rw [← Real.log_div (div_pos hu_pos h1M).ne' (div_pos hu_pos h1q).ne', ← Real.log_inv]
      congr 1; field_simp [hu_pos.ne', hM0.ne', h1q.ne']
    have ht3 : Real.log M + Real.log q₀ + Real.log (((M : ℝ) - 1) / ((M : ℝ) * (1 - q₀))) =
        Real.log (((M : ℝ) - 1) * q₀ / (1 - q₀)) := by
      rw [← Real.log_mul hM0.ne' hq0.ne',
        ← Real.log_mul (mul_pos hM0 hq0).ne' (div_pos (by linarith) (mul_pos hM0 h1q)).ne']
      congr 1; field_simp [hM0.ne', h1q.ne']
    have hid : klReal (1 - u) (1 / (M : ℝ)) - klReal (1 - u) q₀ =
        Real.log M + Real.log q₀ - u * Real.log (((M : ℝ) - 1) * q₀ / (1 - q₀)) := by
      rw [klReal, klReal, sub_sub_cancel]; linear_combination (1 - u) * ht1 + u * ht2 - u * ht3
    linarith

private lemma log_two_bounds : (0.693147 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.693148 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma log_seven_bounds : (1.9456 : ℝ) < Real.log 7 ∧ Real.log 7 < 1.9585 := by
  have hlo := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hhi := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 6)
  have h7 : Real.log (7 : ℝ) = Real.log 2 + Real.log 3 + Real.log (1 + 1 / 6) := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 := log_two_bounds
  norm_num at hlo hhi
  exact ⟨by linarith [Real.log_three_gt_d9], by linarith [Real.log_three_lt_d9]⟩

private lemma fano_small_M_of_bounds {M : ℕ} (hM2 : 2 ≤ M) {s l lo hi : ℝ}
    (hs_pos : 0 < s) (hsqrt : Real.sqrt M ≤ s) (hl_hi : Real.log M ≤ l)
    (hlo_pos : 0 < lo) (hlo : lo ≤ Real.log M + Real.log (3 / 4))
    (hhi : Real.log (3 * ((M : ℝ) - 1)) ≤ hi)
    (hnum : (s / (1 + s)) * (1 - 1 / (2 * l)) ≤ lo / hi) :
    (Real.sqrt M / (1 + Real.sqrt M)) * (1 - 1 / (2 * Real.log M)) ≤
      (Real.log M + Real.log (3 / 4)) / Real.log (3 * ((M : ℝ) - 1)) := by
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM1
  have hlog2 : (1 : ℝ) / 2 < Real.log M := by
    have := Real.log_le_log (by norm_num) (by exact_mod_cast hM2 : (2 : ℝ) ≤ M)
    linarith [log_two_bounds.1]
  have hfac_nn : 0 ≤ 1 - 1 / (2 * Real.log M) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hfac_le : 1 - 1 / (2 * Real.log M) ≤ 1 - 1 / (2 * l) := by
    have hinv : 1 / (2 * l) ≤ 1 / (2 * Real.log M) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have hrat_le : Real.sqrt M / (1 + Real.sqrt M) ≤ s / (1 + s) := by
    rw [div_le_div_iff₀ (by linarith [Real.sqrt_nonneg M]) (by linarith)]; nlinarith
  have h3M : (1 : ℝ) < 3 * ((M : ℝ) - 1) := by linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM2]
  have hlog3M_pos : 0 < Real.log (3 * ((M : ℝ) - 1)) := Real.log_pos h3M
  calc (Real.sqrt M / (1 + Real.sqrt M)) * (1 - 1 / (2 * Real.log M))
      ≤ (s / (1 + s)) * (1 - 1 / (2 * Real.log M)) := mul_le_mul_of_nonneg_right hrat_le hfac_nn
    _ ≤ (s / (1 + s)) * (1 - 1 / (2 * l)) :=
        mul_le_mul_of_nonneg_left hfac_le (div_nonneg hs_pos.le (by linarith))
    _ ≤ lo / hi := hnum
    _ ≤ lo / Real.log (3 * ((M : ℝ) - 1)) := div_le_div_of_nonneg_left hlo_pos.le hlog3M_pos hhi
    _ ≤ (Real.log M + Real.log (3 / 4)) / Real.log (3 * ((M : ℝ) - 1)) :=
        div_le_div_of_nonneg_right hlo hlog3M_pos.le

private lemma fano_small_M_const_bound {M : ℕ} (hM2 : 2 ≤ M) (hM7 : M ≤ 7) :
    (Real.sqrt M / (1 + Real.sqrt M)) * (1 - 1 / (2 * Real.log M)) ≤
      (Real.log M + Real.log (3 / 4)) / Real.log (3 * ((M : ℝ) - 1)) := by
  have h2 := log_two_bounds; have h7 := log_seven_bounds
  have h3lo := Real.log_three_gt_d9; have h3hi := Real.log_three_lt_d9
  have h5lo := Real.log_five_gt_d9; have h5hi := Real.log_five_lt_d9
  have h34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_four_eq]
  have h15 : Real.log (15 : ℝ) = Real.log 3 + Real.log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h18 : Real.log (18 : ℝ) = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 9 by norm_num, Real.log_mul (by norm_num) (by norm_num), h9]
  interval_cases M
  · exact fano_small_M_of_bounds (by norm_num) (s := 1.5) (l := 0.7) (lo := 0.4) (hi := 1.1)
      (by norm_num) (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by norm_num; linarith)
      (by norm_num) (by norm_num; rw [h34]; linarith) (by norm_num; linarith) (by norm_num)
  · exact fano_small_M_of_bounds (by norm_num) (s := 1.75) (l := 1.1) (lo := 0.81) (hi := 1.8)
      (by norm_num) (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by norm_num; linarith)
      (by norm_num) (by norm_num; rw [h34]; linarith) (by norm_num; rw [h6]; linarith)
      (by norm_num)
  · exact fano_small_M_of_bounds (by norm_num) (s := 2) (l := 1.39) (lo := 1.09) (hi := 2.2)
      (by norm_num) (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      (by norm_num; rw [Real.log_four_eq]; linarith) (by norm_num)
      (by norm_num; rw [Real.log_four_eq, h34]; linarith) (by norm_num; rw [h9]; linarith)
      (by norm_num)
  · exact fano_small_M_of_bounds (by norm_num) (s := 2.25) (l := 1.61) (lo := 1.32) (hi := 2.49)
      (by norm_num) (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by norm_num; linarith)
      (by norm_num) (by norm_num; rw [h34]; linarith) (by norm_num; rw [h12]; linarith)
      (by norm_num)
  · exact fano_small_M_of_bounds (by norm_num) (s := 2.5) (l := 1.80) (lo := 1.50) (hi := 2.71)
      (by norm_num) (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      (by norm_num; rw [h6]; linarith) (by norm_num) (by norm_num; rw [h6, h34]; linarith)
      (by norm_num; rw [h15]; linarith) (by norm_num)
  · exact fano_small_M_of_bounds (by norm_num) (s := 2.65) (l := 1.96) (lo := 1.65) (hi := 2.90)
      (by norm_num) (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (by norm_num; linarith)
      (by norm_num) (by norm_num; rw [h34]; linarith) (by norm_num; rw [h18]; linarith)
      (by norm_num)

private lemma fano_large_M_finish {M : ℕ} (hM : 8 ≤ M) {u α_star : ℝ}
    (hu0 : 0 ≤ u) (hα : 0 < α_star)
    (htan : Real.log M + Real.log (1 / (1 + Real.sqrt M)) -
      u * Real.log (((M : ℝ) - 1) * (1 / (1 + Real.sqrt M)) / (1 - 1 / (1 + Real.sqrt M))) ≤
        α_star) :
    (Real.sqrt M / (1 + Real.sqrt M)) *
      (1 - 3 * α_star / Real.log M - 1 / (2 * Real.log M)) ≤ u := by
  have hM_real : (8 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by linarith
  have hs_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hs_ge2 : 2 ≤ Real.sqrt M := Real.le_sqrt_of_sq_le (by linarith)
  have h1s_pos : 0 < 1 + Real.sqrt M := by linarith
  have hlogM_gt2 : 2 < Real.log M := by
    have hexp2 : Real.exp 2 < (M : ℝ) := by
      have he := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) hexp2)
  have hlogM_pos : 0 < Real.log M := by linarith
  rw [show ((M : ℝ) - 1) * (1 / (1 + Real.sqrt M)) / (1 - 1 / (1 + Real.sqrt M)) =
      ((M : ℝ) - 1) / Real.sqrt M by field_simp [h1s_pos.ne', hs_pos.ne']; ring] at htan
  have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_pos.le
  have hlog_sqrt : Real.log (Real.sqrt M) = Real.log M / 2 := by
    have hpow := Real.log_pow (Real.sqrt M) 2; rw [hsq] at hpow; push_cast at hpow; linarith
  have hlog_coeff_le : Real.log (((M : ℝ) - 1) / Real.sqrt M) ≤ Real.log M / 2 := by
    have hle1 : ((M : ℝ) - 1) / Real.sqrt M ≤ Real.sqrt M := by rw [div_le_iff₀ hs_pos]; nlinarith
    exact (Real.log_le_log (div_pos (by linarith) hs_pos) hle1).trans_eq hlog_sqrt
  have hlog_1s : Real.log (1 + Real.sqrt M) ≤ Real.log M / 2 + 1 / Real.sqrt M := by
    rw [show 1 + Real.sqrt M = Real.sqrt M * (1 + 1 / Real.sqrt M) by
        field_simp [hs_pos.ne']; ring,
      Real.log_mul hs_pos.ne' (by positivity), hlog_sqrt]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Real.sqrt M)]
  have hlog_inv : Real.log (1 / (1 + Real.sqrt M)) = -Real.log (1 + Real.sqrt M) := by
    rw [one_div, Real.log_inv]
  have hu_mul : Real.log M / 2 - 1 / Real.sqrt M - α_star ≤ u * (Real.log M / 2) := by
    linarith [mul_le_mul_of_nonneg_left hlog_coeff_le hu0]
  have hu_div : 1 - 2 / (Real.sqrt M * Real.log M) - 2 * α_star / Real.log M ≤ u := by
    have hdiv := (div_le_div_iff_of_pos_right (by linarith : 0 < Real.log M / 2)).mpr hu_mul
    rw [show (Real.log M / 2 - 1 / Real.sqrt M - α_star) / (Real.log M / 2) =
        1 - 2 / (Real.sqrt M * Real.log M) - 2 * α_star / Real.log M by
          field_simp [hlogM_pos.ne', hs_pos.ne'],
      show u * (Real.log M / 2) / (Real.log M / 2) = u by field_simp [hlogM_pos.ne']] at hdiv
    exact hdiv
  have halpha_cmp : 2 * α_star / Real.log M ≤
      (Real.sqrt M / (1 + Real.sqrt M)) * (3 * α_star / Real.log M) := by
    have hrat : (2 : ℝ) / 3 ≤ Real.sqrt M / (1 + Real.sqrt M) := by
      rw [div_le_div_iff₀ (by norm_num) h1s_pos]; linarith
    calc 2 * α_star / Real.log M = (2 / 3) * (3 * α_star / Real.log M) := by ring
      _ ≤ (Real.sqrt M / (1 + Real.sqrt M)) * (3 * α_star / Real.log M) :=
          mul_le_mul_of_nonneg_right hrat (div_nonneg (by linarith) hlogM_pos.le)
  have hconst_cmp : 2 / (Real.sqrt M * Real.log M) ≤
      1 / (1 + Real.sqrt M) + (Real.sqrt M / (1 + Real.sqrt M)) * (1 / (2 * Real.log M)) := by
    have hden_pos : 0 < Real.sqrt M * (1 + Real.sqrt M) * Real.log M := by positivity
    rw [← sub_nonneg, show 1 / (1 + Real.sqrt M) +
        (Real.sqrt M / (1 + Real.sqrt M)) * (1 / (2 * Real.log M)) -
        2 / (Real.sqrt M * Real.log M) =
        (Real.sqrt M * Real.log M + (M : ℝ) / 2 - 2 * (1 + Real.sqrt M)) /
          (Real.sqrt M * (1 + Real.sqrt M) * Real.log M) by
            field_simp [h1s_pos.ne', hlogM_pos.ne', hs_pos.ne']; linarith [hsq]]
    exact div_nonneg (by nlinarith) hden_pos.le
  have hrat_split : Real.sqrt M / (1 + Real.sqrt M) = 1 - 1 / (1 + Real.sqrt M) := by
    field_simp [h1s_pos.ne']; ring
  linarith [show (Real.sqrt M / (1 + Real.sqrt M)) *
      (1 - 3 * α_star / Real.log M - 1 / (2 * Real.log M)) =
    Real.sqrt M / (1 + Real.sqrt M) -
      (Real.sqrt M / (1 + Real.sqrt M)) * (3 * α_star / Real.log M) -
      (Real.sqrt M / (1 + Real.sqrt M)) * (1 / (2 * Real.log M)) by ring]

private lemma fano_large_u_bound {M : ℕ} (hM : 2 ≤ M) {u α_star : ℝ}
    (hα : 0 < α_star) (hu : 1 - u < 1 / (M : ℝ)) :
    (Real.sqrt M / (1 + Real.sqrt M)) *
      (1 - 3 * α_star / Real.log M - 1 / (2 * Real.log M)) ≤ u := by
  have hM_pos : (0 : ℝ) < M := by positivity
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM1
  have hs_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hrat_pos : 0 < Real.sqrt M / (1 + Real.sqrt M) := div_pos hs_pos (by linarith)
  have hrat_lt1 : Real.sqrt M / (1 + Real.sqrt M) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hu_gt : ((M : ℝ) - 1) / M < u := by
    rw [show ((M : ℝ) - 1) / M = 1 - 1 / M by field_simp [hM_pos.ne']]; linarith
  have hM_bound : (Real.sqrt M / (1 + Real.sqrt M)) * (1 - 1 / (2 * Real.log M)) ≤
      ((M : ℝ) - 1) / M := by
    rcases (show M = 2 ∨ 3 ≤ M by omega) with rfl | hM3
    · have hlog2_lt1 : Real.log (2 : ℝ) < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hfac_lt : 1 - 1 / (2 * Real.log (2 : ℝ)) < 1 / 2 := by
        have := one_div_lt_one_div_of_lt (by positivity) (by linarith : 2 * Real.log (2 : ℝ) < 2)
        linarith
      rcases le_or_gt (1 - 1 / (2 * Real.log (2 : ℝ))) 0 with hnonpos | hpos
      · have := mul_nonpos_of_nonneg_of_nonpos hrat_pos.le hnonpos; norm_num at this ⊢; linarith
      · have := mul_le_mul hrat_lt1.le hfac_lt.le hpos.le zero_le_one
        norm_num at this ⊢; linarith
    · have hM3_real : (3 : ℝ) ≤ M := by exact_mod_cast hM3
      have hs_le : Real.sqrt M ≤ (M : ℝ) - 1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      have hrat_le : Real.sqrt M / (1 + Real.sqrt M) ≤ ((M : ℝ) - 1) / M := by
        rw [div_le_div_iff₀ (by linarith) hM_pos]; nlinarith
      have hfac_le1 : 1 - 1 / (2 * Real.log M) ≤ 1 := by
        have : 0 < 1 / (2 * Real.log M) := div_pos one_pos (by linarith); linarith
      exact (mul_le_of_le_one_right hrat_pos.le hfac_le1).trans hrat_le
  have halpha_nn : 0 ≤ 3 * α_star / Real.log M := div_nonneg (by linarith) hlogM_pos.le
  have hsub := mul_le_mul_of_nonneg_left (by linarith :
    1 - 3 * α_star / Real.log M - 1 / (2 * Real.log M) ≤ 1 - 1 / (2 * Real.log M)) hrat_pos.le
  linarith

/-- **Fano's method (extended-nonnegative KL sum)**: for `M ≥ 2` and `M + 1` probability
measures `{P_j}_{j=0}^M` with `∑_{j=1}^M D_{\mathrm{KL}}(P_j ‖ P_0) ≤ ENNReal.ofReal (M * α_*)`,
every measurable classifier `Ψ : Ω → Fin (M + 1)` incurs worst-case error probability at least
`(√M / (1 + √M)) * (1 - 3 α_* / log M - 1 / (2 log M))`. -/
theorem fano_method_ennreal {M : ℕ} (hM : 2 ≤ M) {Ω : Type*} [MeasurableSpace Ω]
    (P : Fin (M + 1) → Measure Ω) [∀ j, IsProbabilityMeasure (P j)] {α_star : ℝ}
    (hα : 0 < α_star)
    (hkl : ∑ j : Fin M, InformationTheory.klDiv (P j.succ) (P 0) ≤
      ENNReal.ofReal ((M : ℝ) * α_star))
    (Ψ : Ω → Fin (M + 1)) (hΨ : Measurable Ψ) :
    ((Real.sqrt M) / (1 + Real.sqrt M)) *
        (1 - 3 * α_star / Real.log M - 1 / (2 * Real.log M)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (M + 1) ↦ (P j).real {ω | Ψ ω ≠ j}) := by
  let u : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (M + 1) ↦ (P j).real {ω | Ψ ω ≠ j})
  change _ ≤ u
  have hM_pos : (0 : ℝ) < M := by positivity
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM1
  have hs_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hrat_pos : 0 < Real.sqrt M / (1 + Real.sqrt M) := div_pos hs_pos (by linarith)
  have hrat_lt1 : Real.sqrt M / (1 + Real.sqrt M) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hu0 : 0 ≤ u :=
    measureReal_nonneg.trans (Finset.le_sup' (fun j ↦ (P j).real {ω | Ψ ω ≠ j}) (mem_univ 0))
  by_cases hu1 : 1 ≤ u
  · have hfac_lt1 : 1 - 3 * α_star / Real.log M - 1 / (2 * Real.log M) < 1 := by
      have : 0 < 3 * α_star / Real.log M := div_pos (by linarith) hlogM_pos
      have : 0 < 1 / (2 * Real.log M) := div_pos one_pos (by linarith)
      linarith
    linarith [mul_le_of_le_one_right hrat_pos.le hfac_lt1.le]
  push Not at hu1
  let E : Fin M → Set Ω := fun j ↦ {ω | Ψ ω = j.succ}
  have hE_meas : ∀ j : Fin M, MeasurableSet (E j) := fun j ↦ hΨ (measurableSet_singleton j.succ)
  let p : Fin M → ℝ := fun j ↦ (P j.succ).real (E j)
  let q : Fin M → ℝ := fun j ↦ (P 0).real (E j)
  have hp_eq : ∀ j : Fin M, p j = 1 - (P j.succ).real {ω | Ψ ω ≠ j.succ} := fun j ↦ by
    rw [show {ω | Ψ ω ≠ j.succ} = (E j)ᶜ by ext ω; simp [E],
      measureReal_compl (hE_meas j), probReal_univ]; ring
  have hp_ge : ∀ j : Fin M, 1 - u ≤ p j := fun j ↦ by
    have hj := Finset.le_sup' (fun k : Fin (M + 1) ↦ (P k).real {ω | Ψ ω ≠ k}) (mem_univ j.succ)
    linarith [hp_eq j]
  have hp_pos : ∀ j : Fin M, 0 < p j := fun j ↦ by linarith [hp_ge j]
  have hp_le1 : ∀ j : Fin M, p j ≤ 1 := fun _ ↦ by simp [p]
  have hq_le1 : ∀ j : Fin M, q j ≤ 1 := fun _ ↦ by simp [q]
  have hkl_ne_top : ∀ j : Fin M, InformationTheory.klDiv (P j.succ) (P 0) ≠ ⊤ := fun j ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (f := fun i : Fin M ↦ InformationTheory.klDiv (P i.succ) (P 0))
        (fun _ _ ↦ bot_le) (mem_univ j)).trans hkl)
  have hbin_le : ∀ j : Fin M,
      InformationTheory.binaryKL ⟨p j, (hp_pos j).le, hp_le1 j⟩
        ⟨q j, measureReal_nonneg, hq_le1 j⟩ ≤
        InformationTheory.klDiv (P j.succ) (P 0) :=
    fun j ↦ InformationTheory.binaryKL_measureReal_le_klDiv (P j.succ) (P 0) (hE_meas j)
  have hq_pos : ∀ j : Fin M, 0 < q j := fun j ↦ by
    refine lt_of_le_of_ne measureReal_nonneg fun h0 ↦ ?_
    have hne : (⟨p j, (hp_pos j).le, hp_le1 j⟩ : unitInterval) ≠ 0 := fun hpz ↦ by
      have : p j = 0 := congrArg Subtype.val hpz; linarith [hp_pos j]
    have htop := hbin_le j
    rw [show (⟨q j, measureReal_nonneg, hq_le1 j⟩ : unitInterval) = 0 from
      Subtype.ext h0.symm, InformationTheory.binaryKL_zero_right,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at htop
    exact hkl_ne_top j (top_le_iff.mp htop)
  have hq_sum_le1 : ∑ j : Fin M, q j ≤ 1 := by
    have hdisj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint E :=
      fun i _ j _ hij ↦
        Set.disjoint_left.mpr fun ω hi hj ↦ hij (Fin.succ_injective _ (hi.symm.trans hj))
    have hle_univ : ∑ j : Fin M, (P 0) (E j) ≤ (P 0) Set.univ :=
      (measure_biUnion_finset hdisj fun j _ ↦ hE_meas j) ▸ measure_mono (Set.subset_univ _)
    have htoReal := ENNReal.toReal_mono (measure_ne_top (P 0) Set.univ) hle_univ
    rw [ENNReal.toReal_sum (fun j _ ↦ measure_ne_top (P 0) (E j))] at htoReal
    simpa only [q, Measure.real, measure_univ, ENNReal.toReal_one] using htoReal
  have hq_lt1 : ∀ j : Fin M, q j < 1 := fun j ↦ by
    have ⟨k, hkj⟩ : ∃ k : Fin M, k ≠ j := by
      by_cases hj0 : j = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by simp [hj0, Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hj0⟩
    have h2 : q j + q k ≤ ∑ i : Fin M, q i := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({j, k} : Finset _))
        (f := q) (fun _ _ _ ↦ measureReal_nonneg)
      simpa [Finset.sum_pair hkj.symm] using hle
    linarith [h2, hq_pos k, hq_sum_le1]
  have hbin_sum_le : ∑ j : Fin M, klReal (p j) (q j) ≤ (M : ℝ) * α_star := by
    have hterm : ∀ j : Fin M, klReal (p j) (q j) ≤
        (InformationTheory.klDiv (P j.succ) (P 0)).toReal := fun j ↦ by
      have hform := InformationTheory.binaryKL_of_pos_of_lt_one
        ⟨p j, (hp_pos j).le, hp_le1 j⟩ (q := ⟨q j, measureReal_nonneg, hq_le1 j⟩)
        (hq_pos j) (hq_lt1 j)
      have hnn := klReal_nonneg (hp_pos j).le (hp_le1 j) (hq_pos j) (hq_lt1 j)
      have h1 : klReal (p j) (q j) =
          (InformationTheory.binaryKL ⟨p j, (hp_pos j).le, hp_le1 j⟩
            ⟨q j, measureReal_nonneg, hq_le1 j⟩).toReal := by
        rw [hform]; change klReal (p j) (q j) = (ENNReal.ofReal (klReal (p j) (q j))).toReal
        rw [ENNReal.toReal_ofReal hnn]
      exact h1.le.trans (ENNReal.toReal_mono (hkl_ne_top j) (hbin_le j))
    have hsum1 : ∑ j : Fin M, klReal (p j) (q j) ≤
        ∑ j : Fin M, (InformationTheory.klDiv (P j.succ) (P 0)).toReal :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    have hsum2 : ∑ j : Fin M, (InformationTheory.klDiv (P j.succ) (P 0)).toReal =
        (∑ j : Fin M, InformationTheory.klDiv (P j.succ) (P 0)).toReal :=
      (ENNReal.toReal_sum fun j _ ↦ hkl_ne_top j).symm
    have hsum3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
    rw [ENNReal.toReal_ofReal (mul_nonneg hM_pos.le hα.le)] at hsum3
    linarith
  have hs_ne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hls1 := InformationTheory.sum_mul_log_div_le hs_ne
    (a := p) (b := q) (fun j _ ↦ (hp_pos j).le) (fun j _ ↦ hq_pos j)
  have hls2 := InformationTheory.sum_mul_log_div_le hs_ne
    (a := fun j ↦ 1 - p j) (b := fun j ↦ 1 - q j)
    (fun j _ ↦ sub_nonneg.mpr (hp_le1 j)) (fun j _ ↦ sub_pos.mpr (hq_lt1 j))
  let p_bar : ℝ := (∑ j : Fin M, p j) / M
  let q_bar : ℝ := (∑ j : Fin M, q j) / M
  have hp_sum : ∑ j : Fin M, p j = (M : ℝ) * p_bar := by
    simp only [p_bar]; field_simp [hM_pos.ne']
  have hq_sum : ∑ j : Fin M, q j = (M : ℝ) * q_bar := by
    simp only [q_bar]; field_simp [hM_pos.ne']
  have h1p_sum : ∑ j : Fin M, (1 - p j) = (M : ℝ) * (1 - p_bar) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      p_bar]; field_simp [hM_pos.ne']
  have h1q_sum : ∑ j : Fin M, (1 - q j) = (M : ℝ) * (1 - q_bar) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      q_bar]; field_simp [hM_pos.ne']
  have hkl_bar : klReal p_bar q_bar ≤ α_star := by
    rw [show (∑ j : Fin M, p j) / (∑ j : Fin M, q j) = p_bar / q_bar by
      rw [hp_sum, hq_sum]; field_simp [hM_pos.ne'], hp_sum] at hls1
    rw [show (∑ j : Fin M, (1 - p j)) / (∑ j : Fin M, (1 - q j)) = (1 - p_bar) / (1 - q_bar) by
      rw [h1p_sum, h1q_sum]; field_simp [hM_pos.ne'], h1p_sum] at hls2
    have hcomb : ∑ j : Fin M, p j * Real.log (p j / q j) +
        ∑ j : Fin M, (1 - p j) * Real.log ((1 - p j) / (1 - q j)) =
        ∑ j : Fin M, klReal (p j) (q j) := by rw [← Finset.sum_add_distrib]; rfl
    have hM_mul : (M : ℝ) * klReal p_bar q_bar =
        (M : ℝ) * p_bar * Real.log (p_bar / q_bar) +
          (M : ℝ) * (1 - p_bar) * Real.log ((1 - p_bar) / (1 - q_bar)) := by rw [klReal]; ring
    exact le_of_mul_le_mul_left (by linarith) hM_pos
  have hp_bar_ge : 1 - u ≤ p_bar := by
    have : (M : ℝ) * (1 - u) ≤ ∑ j : Fin M, p j := by
      calc (M : ℝ) * (1 - u) = ∑ _j : Fin M, (1 - u) := by simp [Finset.sum_const]; ring
        _ ≤ ∑ j : Fin M, p j := Finset.sum_le_sum fun j _ ↦ hp_ge j
    exact (le_div_iff₀ hM_pos).mpr (by linarith)
  have hp_bar_le1 : p_bar ≤ 1 := (div_le_one hM_pos).mpr <|
    (Finset.sum_le_sum fun j _ ↦ hp_le1 j).trans_eq (by simp [Finset.sum_const])
  have hq_bar_pos : 0 < q_bar := div_pos (Finset.sum_pos (fun j _ ↦ hq_pos j) hs_ne) hM_pos
  have hq_bar_le : q_bar ≤ 1 / M := div_le_div_of_nonneg_right hq_sum_le1 hM_pos.le
  by_cases hcase : 1 - u < 1 / (M : ℝ)
  · exact fano_large_u_bound hM hα hcase
  · push Not at hcase
    have h1M_lt1 : 1 / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr hM1
    have hkl_1u : klReal (1 - u) (1 / M) ≤ α_star :=
      (klReal_mono_left (div_pos one_pos hM_pos) h1M_lt1 hcase hp_bar_ge hp_bar_le1).trans
        ((klReal_anti_right hq_bar_pos hq_bar_le (hcase.trans hp_bar_ge) hp_bar_le1 h1M_lt1).trans
          hkl_bar)
    rcases le_or_gt M 7 with hM7 | hM8
    · have htan := (klReal_tangent_lower_bound hM hu0 hu1 (by norm_num : (0 : ℝ) < 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1)).trans hkl_1u
      rw [show ((M : ℝ) - 1) * (3 / 4) / (1 - 3 / 4) = 3 * ((M : ℝ) - 1) by ring] at htan
      have hM_ge2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
      have hlog3M_pos : 0 < Real.log (3 * ((M : ℝ) - 1)) := Real.log_pos (by linarith)
      have hdiv : (Real.log M + Real.log (3 / 4)) / Real.log (3 * ((M : ℝ) - 1)) -
          α_star / Real.log (3 * ((M : ℝ) - 1)) ≤ u := by
        have h2 := (div_le_div_iff_of_pos_right hlog3M_pos).mpr (by linarith :
          Real.log M + Real.log (3 / 4) - α_star ≤ u * Real.log (3 * ((M : ℝ) - 1)))
        rw [mul_div_cancel_right₀ _ hlog3M_pos.ne'] at h2
        linarith [show (Real.log M + Real.log (3 / 4) - α_star) / Real.log (3 * ((M : ℝ) - 1)) =
          (Real.log M + Real.log (3 / 4)) / Real.log (3 * ((M : ℝ) - 1)) -
            α_star / Real.log (3 * ((M : ℝ) - 1)) by ring]
      have halpha_cmp : α_star / Real.log (3 * ((M : ℝ) - 1)) ≤
          (Real.sqrt M / (1 + Real.sqrt M)) * (3 * α_star / Real.log M) := by
        have hs_gt1 : 1 < Real.sqrt M := Real.lt_sqrt_of_sq_lt (by linarith)
        have hrat_gt : (1 : ℝ) / 3 ≤ Real.sqrt M / (1 + Real.sqrt M) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
        calc α_star / Real.log (3 * ((M : ℝ) - 1))
            ≤ α_star / Real.log M :=
              div_le_div_of_nonneg_left hα.le hlogM_pos (Real.log_le_log hM_pos (by linarith))
          _ = (1 / 3) * (3 * α_star / Real.log M) := by ring
          _ ≤ (Real.sqrt M / (1 + Real.sqrt M)) * (3 * α_star / Real.log M) :=
              mul_le_mul_of_nonneg_right hrat_gt (div_nonneg (by linarith) hlogM_pos.le)
      have hconst := fano_small_M_const_bound hM hM7
      linarith [show (Real.sqrt M / (1 + Real.sqrt M)) *
          (1 - 3 * α_star / Real.log M - 1 / (2 * Real.log M)) =
        (Real.sqrt M / (1 + Real.sqrt M)) * (1 - 1 / (2 * Real.log M)) -
          (Real.sqrt M / (1 + Real.sqrt M)) * (3 * α_star / Real.log M) by ring]
    · have hq0_lt1 : 1 / (1 + Real.sqrt M) < 1 := by rw [div_lt_one (by linarith)]; linarith
      exact fano_large_M_finish (by omega) hu0 hα <| (klReal_tangent_lower_bound hM hu0 hu1
        (by positivity : 0 < 1 / (1 + Real.sqrt M)) hq0_lt1).trans hkl_1u

/-- **Fano's method (finite real KL average)**: for `M ≥ 2` and `M + 1` probability measures
`{P_j}_{j=0}^M` with finite divergences `D_{\mathrm{KL}}(P_j ‖ P_0) ≠ ⊤` satisfying
`(1 / M) ∑_{j=1}^M D_{\mathrm{KL}}(P_j ‖ P_0) ≤ α_*`, every measurable classifier
`Ψ : Ω → Fin (M + 1)` incurs worst-case error probability at least
`(√M / (1 + √M)) * (1 - 3 α_* / log M - 1 / (2 log M))`. -/
theorem fano_method {M : ℕ} (hM : 2 ≤ M) {Ω : Type*} [MeasurableSpace Ω]
    (P : Fin (M + 1) → Measure Ω) [∀ j, IsProbabilityMeasure (P j)] {α_star : ℝ}
    (hα : 0 < α_star) (hfin : ∀ j : Fin M, InformationTheory.klDiv (P j.succ) (P 0) ≠ ⊤)
    (hkl : (1 / (M : ℝ)) * ∑ j : Fin M, (InformationTheory.klDiv (P j.succ) (P 0)).toReal ≤
      α_star)
    (Ψ : Ω → Fin (M + 1)) (hΨ : Measurable Ψ) :
    ((Real.sqrt M) / (1 + Real.sqrt M)) *
        (1 - 3 * α_star / Real.log M - 1 / (2 * Real.log M)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (M + 1) ↦ (P j).real {ω | Ψ ω ≠ j}) := by
  have hM_pos : (0 : ℝ) < M := by positivity
  have hsum_real : ∑ j : Fin M, (InformationTheory.klDiv (P j.succ) (P 0)).toReal ≤
      (M : ℝ) * α_star := by
    have := mul_le_mul_of_nonneg_left hkl hM_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul] at this
  have hsum_enn : ∑ j : Fin M, InformationTheory.klDiv (P j.succ) (P 0) ≤
      ENNReal.ofReal ((M : ℝ) * α_star) := by
    calc ∑ j : Fin M, InformationTheory.klDiv (P j.succ) (P 0)
        = ∑ j : Fin M, ENNReal.ofReal ((InformationTheory.klDiv (P j.succ) (P 0)).toReal) :=
          Finset.sum_congr rfl fun j _ ↦ (ENNReal.ofReal_toReal (hfin j)).symm
      _ = ENNReal.ofReal (∑ j : Fin M, (InformationTheory.klDiv (P j.succ) (P 0)).toReal) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).symm
      _ ≤ ENNReal.ofReal ((M : ℝ) * α_star) := ENNReal.ofReal_le_ofReal hsum_real
  exact fano_method_ennreal hM P hα hsum_enn Ψ hΨ

/-- Existential form of `fano_method`: some hypothesis `j : Fin (M + 1)` suffers error
probability at least `(√M / (1 + √M)) * (1 - 3 α_* / log M - 1 / (2 log M))`. -/
theorem exists_measureReal_ne_ge_fano {M : ℕ} (hM : 2 ≤ M) {Ω : Type*} [MeasurableSpace Ω]
    (P : Fin (M + 1) → Measure Ω) [∀ j, IsProbabilityMeasure (P j)] {α_star : ℝ}
    (hα : 0 < α_star) (hfin : ∀ j : Fin M, InformationTheory.klDiv (P j.succ) (P 0) ≠ ⊤)
    (hkl : (1 / (M : ℝ)) * ∑ j : Fin M, (InformationTheory.klDiv (P j.succ) (P 0)).toReal ≤
      α_star)
    (Ψ : Ω → Fin (M + 1)) (hΨ : Measurable Ψ) :
    ∃ j : Fin (M + 1),
      ((Real.sqrt M) / (1 + Real.sqrt M)) *
        (1 - 3 * α_star / Real.log M - 1 / (2 * Real.log M)) ≤
        (P j).real {ω | Ψ ω ≠ j} := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin (M + 1) ↦ (P j).real {ω | Ψ ω ≠ j})
  exact ⟨j, hj ▸ fano_method hM P hα hfin hkl Ψ hΨ⟩

/-- Existential form of `fano_method_ennreal`. -/
theorem exists_measureReal_ne_ge_fano_ennreal {M : ℕ} (hM : 2 ≤ M) {Ω : Type*}
    [MeasurableSpace Ω] (P : Fin (M + 1) → Measure Ω) [∀ j, IsProbabilityMeasure (P j)]
    {α_star : ℝ} (hα : 0 < α_star)
    (hkl : ∑ j : Fin M, InformationTheory.klDiv (P j.succ) (P 0) ≤
      ENNReal.ofReal ((M : ℝ) * α_star))
    (Ψ : Ω → Fin (M + 1)) (hΨ : Measurable Ψ) :
    ∃ j : Fin (M + 1),
      ((Real.sqrt M) / (1 + Real.sqrt M)) *
        (1 - 3 * α_star / Real.log M - 1 / (2 * Real.log M)) ≤
        (P j).real {ω | Ψ ω ≠ j} := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin (M + 1) ↦ (P j).real {ω | Ψ ω ≠ j})
  exact ⟨j, hj ▸ fano_method_ennreal hM P hα hkl Ψ hΨ⟩

/-- Symmetric Bernoulli KL bound (extended-nonnegative form): for `0 ≤ γ ≤ 1 / 4`,
`binaryKL ((1 + √γ) / 2) ((1 - √γ) / 2) ≤ ENNReal.ofReal (4 * γ)`. -/
theorem binaryKL_symm_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4) {p q : unitInterval}
    (hp : (p : ℝ) = (1 + Real.sqrt γ) / 2) (hq : (q : ℝ) = (1 - Real.sqrt γ) / 2) :
    InformationTheory.binaryKL p q ≤ ENNReal.ofReal (4 * γ) := by
  set t := Real.sqrt γ
  have ht0 : 0 ≤ t := Real.sqrt_nonneg γ
  have ht1 : t ≤ 1 / 2 := by
    have h := Real.sqrt_le_sqrt hγ1
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [← show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h14] at h
  have hsq : t ^ 2 = γ := Real.sq_sqrt hγ0
  have h1mt_pos : 0 < 1 - t := by linarith
  have h1pt_pos : 0 < 1 + t := by linarith
  have hkl := InformationTheory.binaryKL_of_pos_of_lt_one p (by linarith : 0 < (q : ℝ))
    (by linarith : (q : ℝ) < 1)
  have h1p : (1 - (p : ℝ)) / (1 - (q : ℝ)) = ((1 + t) / (1 - t))⁻¹ := by
    rw [hp, hq, inv_div, div_eq_div_iff (by linarith) (by linarith)]; ring
  have hratio : (p : ℝ) / (q : ℝ) = (1 + t) / (1 - t) := by
    rw [hp, hq]; field_simp [h1mt_pos.ne']
  have hval : (p : ℝ) * Real.log ((p : ℝ) / q) +
      (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) =
      t * Real.log ((1 + t) / (1 - t)) := by rw [hratio, h1p, Real.log_inv, hp]; ring
  have hlog : Real.log ((1 + t) / (1 - t)) ≤ 4 * t := by
    have hl := Real.log_le_sub_one_of_pos (div_pos h1pt_pos h1mt_pos)
    have hsub : (1 + t) / (1 - t) - 1 = 2 * t / (1 - t) := by field_simp [h1mt_pos.ne']; ring
    have hdiv : 2 * t / (1 - t) ≤ 4 * t := by rw [div_le_iff₀ h1mt_pos]; nlinarith
    linarith
  have hbound : t * Real.log ((1 + t) / (1 - t)) ≤ 4 * γ := by
    calc t * Real.log ((1 + t) / (1 - t)) ≤ t * (4 * t) := mul_le_mul_of_nonneg_left hlog ht0
      _ = 4 * γ := by rw [← hsq]; ring
  rw [hkl, hval]
  exact ENNReal.ofReal_le_ofReal hbound

/-- Symmetric Bernoulli KL bound (`toReal` form): for `0 ≤ γ ≤ 1 / 4`,
`(binaryKL ((1 + √γ) / 2) ((1 - √γ) / 2)).toReal ≤ 4 * γ`. -/
theorem toReal_binaryKL_symm_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4) {p q : unitInterval}
    (hp : (p : ℝ) = (1 + Real.sqrt γ) / 2) (hq : (q : ℝ) = (1 - Real.sqrt γ) / 2) :
    (InformationTheory.binaryKL p q).toReal ≤ 4 * γ := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (binaryKL_symm_le hγ0 hγ1 hp hq)
  rwa [ENNReal.toReal_ofReal (by linarith)] at h

end FanoAndBinaryKL

end Papers.arxiv_2512_03333
