module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stromberg, "Compact Schemes for
   $A^+B$, $A^+AB$ and $AA^+B$", arXiv:2511.12855, https://arxiv.org/abs/2511.12855. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order-Independent Jeannerod–Rump IEEE-754 Binade Inner-Product Error Bounds

This module formalizes the IEEE-754 binary floating-point inner-product error bound `(A.16)`
from Appendix A ("Note on machine arithmetic") of Marc Stromberg,
*Compact Schemes for $A^+B$, $A^+AB$ and $AA^+B$* (`arXiv:2511.12855v2`), proved unconditionally
under standard Lean axioms:

1. **Evaluation trees & IEEE-754 binade arithmetic**: `BinadeDotTree`, `evalBinadeDotTree`,
   `flBinadeSum`, and `flBinadeDot`.
2. **Order-independent Jeannerod–Rump bound `(A.16)`**: `jeannerod_rump_binade_dot_bound` and
   `jeannerod_rump_seq_binade_dot_bound`, showing
   $|\mathrm{fl}(x^T y) - x^T y| \le n u |x|^T |y|$ for any evaluation order and any precision
   $p \ge 1$ without requiring $nu < 1$.
3. **Higham `flDot` bridge**: `flBinadeDot_eq_flDot` and `flBinadeDot_higham_bound`.

## Main declarations

- `Papers.«arxiv-2511.12855».BinadeDotTree`: binary evaluation trees for inner products.
- `Papers.«arxiv-2511.12855».evalBinadeDotTree`, `Papers.«arxiv-2511.12855».flBinadeDot`:
  tree-ordered and sequential IEEE-754 binade inner-product evaluators.
- `Papers.«arxiv-2511.12855».jeannerod_rump_binade_dot_bound`: order-independent
  Jeannerod–Rump inner-product error bound `(A.16)`.
- `Papers.«arxiv-2511.12855».flBinadeDot_eq_flDot`,
  `Papers.«arxiv-2511.12855».flBinadeDot_higham_bound`: connection to `FloatingPoint.flDot`.

## Source correspondence

- Appendix A (`compact.tex`, lines 536–537): equation `(A.16)`.
-/

public section

open FloatingPoint

namespace Papers.arxiv_2511_12855

/-! ### Jeannerod–Rump Inner-Product Bound `(A.16)` -/

section JeannerodRump

private lemma two_pow_pred_mul_zpow_local {p : ℕ} (hp : 1 ≤ p) (e : ℤ) :
    (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ e := by
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

private lemma two_pow_mul_zpow_local (p : ℕ) (e : ℤ) :
    (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (2 : ℝ) ^ (e + 1) := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

private lemma isBinaryFloat_grid_decomp {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x)
    (hx0 : x ≠ 0) :
    ∃ m : ℤ, 2 ^ (p - 1) ≤ m.natAbs ∧ m.natAbs < 2 ^ p ∧
      x = (m : ℝ) * (2 : ℝ) ^ (binadeExponent x + 1 - (p : ℤ)) := by
  rw [isBinaryFloat_iff] at hx
  rcases hx with rfl | ⟨e, m, hlo, hhi, rfl⟩
  · exact absurd rfl hx0
  · have hm_ne : (m : ℝ) ≠ 0 := by
      exact_mod_cast Int.natAbs_pos.mp (lt_of_lt_of_le (by positivity) hlo)
    have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
    have hexp : binadeExponent ((m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))) = e := by
      rw [binadeExponent_eq_iff (mul_ne_zero hm_ne hu_pos.ne'), abs_mul, abs_of_pos hu_pos,
        show |(m : ℝ)| = (m.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      exact ⟨by rw [← two_pow_pred_mul_zpow_local hp e]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hu_pos.le,
             by rw [← two_pow_mul_zpow_local p e]
                exact mul_lt_mul_of_pos_right (by exact_mod_cast hhi) hu_pos⟩
    exact ⟨m, hlo, hhi, by rw [hexp]⟩

private lemma exists_int_mul_zpow_of_le_binadeExponent {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) {e : ℤ} (he : x = 0 ∨ e ≤ binadeExponent x) :
    ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
  rcases he with rfl | hle
  · exact ⟨0, by simp⟩
  · by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0]⟩
    · obtain ⟨m₀, _, _, hx_eq⟩ := isBinaryFloat_grid_decomp hp hx hx0
      set d : ℕ := (binadeExponent x - e).toNat
      have hd : (d : ℤ) = binadeExponent x - e := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
      refine ⟨m₀ * (2 ^ d : ℤ), ?_⟩
      rw [hx_eq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc, ← zpow_natCast, hd,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; ring

private lemma isBinaryFloat_of_int_mul_zpow {p : ℕ} (hp : 1 ≤ p) {e : ℤ} {m : ℤ} {x : ℝ}
    (hx_eq : x = (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)))
    (hlo : (2 : ℝ) ^ e ≤ |x|) (hhi : |x| < (2 : ℝ) ^ (e + 1)) : IsBinaryFloat p x := by
  rw [isBinaryFloat_iff]
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
  have habs : |x| = (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
    rw [hx_eq, abs_mul, abs_of_pos hu_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hlo' : (2 ^ (p - 1) : ℝ) ≤ (m.natAbs : ℝ) :=
    le_of_mul_le_mul_right (by rwa [two_pow_pred_mul_zpow_local hp e, ← habs]) hu_pos
  have hhi' : (m.natAbs : ℝ) < (2 ^ p : ℝ) :=
    lt_of_mul_lt_mul_right (by rwa [two_pow_mul_zpow_local p e, ← habs]) hu_pos.le
  exact Or.inr ⟨e, m, by exact_mod_cast hlo', by exact_mod_cast hhi', hx_eq⟩

private lemma rnBinade_add_eq_self_of_le_binadeExponent {p : ℕ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hea : a = 0 ∨ binadeExponent (a + b) ≤ binadeExponent a)
    (heb : b = 0 ∨ binadeExponent (a + b) ≤ binadeExponent b) :
    rnBinade p (a + b) = a + b := by
  by_cases hz : a + b = 0
  · simp [hz]
  · set e := binadeExponent (a + b)
    obtain ⟨ma, ha_eq⟩ := exists_int_mul_zpow_of_le_binadeExponent hp ha hea
    obtain ⟨mb, hb_eq⟩ := exists_int_mul_zpow_of_le_binadeExponent hp hb heb
    have hab_eq : a + b = ((ma + mb : ℤ) : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
      push_cast; rw [ha_eq, hb_eq]; ring
    exact rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_of_int_mul_zpow hp hab_eq
      (zpow_binadeExponent_le_abs hz) (abs_lt_zpow_binadeExponent_add_one hz))

private lemma rnBinade_sub_le_of_int_mul_ulp (p : ℕ) {z : ℝ} (hz : z ≠ 0) (m : ℤ) :
    |rnBinade p z - z| ≤ |(m : ℝ) * binadeUlp p z - z| := by
  set u_z := binadeUlp p z
  have hu_pos : 0 < u_z := binadeUlp_pos p hz
  rw [rnBinade_of_ne_zero p hz,
    show (roundEven (z / u_z) : ℝ) * u_z - z = ((roundEven (z / u_z) : ℝ) - z / u_z) * u_z by
      field_simp [hu_pos.ne'],
    show (m : ℝ) * u_z - z = ((m : ℝ) - z / u_z) * u_z by field_simp [hu_pos.ne'],
    abs_mul, abs_mul, abs_of_pos hu_pos, abs_sub_comm, abs_sub_comm (m : ℝ)]
  exact mul_le_mul_of_nonneg_right (roundEven_nearest (z / u_z) m) hu_pos.le

private lemma rnBinade_nearest_grid_pos {p : ℕ} (hp : 1 ≤ p) {z : ℝ} (hzpos : 0 < z) {w : ℝ}
    (hw : IsBinaryFloat p w) : |rnBinade p z - z| ≤ |w - z| := by
  have hz : z ≠ 0 := hzpos.ne'; set e := binadeExponent z
  have hu_eq : binadeUlp p z = (2 : ℝ) ^ (e + 1 - (p : ℤ)) := binadeUlp_of_ne_zero p hz
  by_cases hw_ge : w = 0 ∨ e ≤ binadeExponent w
  · obtain ⟨m, hw_eq⟩ := exists_int_mul_zpow_of_le_binadeExponent hp hw hw_ge
    rw [hw_eq, ← hu_eq]; exact rnBinade_sub_le_of_int_mul_ulp p hz m
  · push Not at hw_ge; obtain ⟨hw0, hw_lt⟩ := hw_ge
    have hw_abs_lt : |w| < (2 : ℝ) ^ e :=
      lt_of_lt_of_le (abs_lt_zpow_binadeExponent_add_one hw0)
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
    have hz_abs_ge : (2 : ℝ) ^ e ≤ z := by
      simpa [abs_of_pos hzpos] using zpow_binadeExponent_le_abs hz
    have hhalf_lt : |rnBinade p z - z| < (2 : ℝ) ^ e := by
      calc |rnBinade p z - z| ≤ binadeUlp p z / 2 := abs_rnBinade_sub_le_half_ulp p z
        _ = (2 : ℝ) ^ e * unitRoundoff p := by
            rw [binadeUlp_eq_zpow_mul_machineEps p hz, machineEps_eq_two_mul_unitRoundoff]; ring
        _ ≤ (2 : ℝ) ^ e * (1 / 2) :=
            mul_le_mul_of_nonneg_left (unitRoundoff_le_half hp) (by positivity)
        _ < (2 : ℝ) ^ e := by linarith [show (0 : ℝ) < (2 : ℝ) ^ e by positivity]
    rcases le_or_gt w 0 with hw_np | hw_pos
    · have : z ≤ |w - z| := by rw [abs_of_nonpos (by linarith)]; linarith
      linarith
    · obtain ⟨m, hm_eq⟩ := exists_int_mul_zpow_of_le_binadeExponent hp
        (isBinaryFloat_zpow_two hp e) (Or.inr (by rw [binadeExponent_zpow_two]))
      rw [← hu_eq] at hm_eq
      have hnear : |rnBinade p z - z| ≤ |(2 : ℝ) ^ e - z| := by
        rw [hm_eq]; exact rnBinade_sub_le_of_int_mul_ulp p hz m
      rw [abs_of_pos hw_pos] at hw_abs_lt
      have h_rhs : |(2 : ℝ) ^ e - z| ≤ |w - z| := by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      exact le_trans hnear h_rhs

private lemma rnBinade_nearest_grid {p : ℕ} (hp : 1 ≤ p) (z : ℝ) {w : ℝ}
    (hw : IsBinaryFloat p w) : |rnBinade p z - z| ≤ |w - z| := by
  rcases lt_trichotomy z 0 with hzneg | rfl | hzpos
  · have h := rnBinade_nearest_grid_pos hp (neg_pos.mpr hzneg) hw.neg
    rwa [rnBinade_neg, show -rnBinade p z - -z = -(rnBinade p z - z) by ring,
      show -w - -z = -(w - z) by ring, abs_neg, abs_neg] at h
  · simp
  · exact rnBinade_nearest_grid_pos hp hzpos hw

private lemma two_zpow_eq_two_mul_pred (e : ℤ) : (2 : ℝ) ^ e = 2 * (2 : ℝ) ^ (e - 1) := by
  calc (2 : ℝ) ^ e = (2 : ℝ) ^ ((e - 1) + 1) := by congr 1; ring
    _ = (2 : ℝ) ^ (e - 1) * (2 : ℝ) ^ (1 : ℤ) := zpow_add₀ (by norm_num) _ _
    _ = 2 * (2 : ℝ) ^ (e - 1) := by norm_num; ring

private lemma isBinaryFloat_of_abs_eq_zpow {p : ℕ} (hp : 1 ≤ p) {w : ℝ} {e : ℤ}
    (hw : |w| = (2 : ℝ) ^ e) : IsBinaryFloat p w := by
  rcases abs_cases w with ⟨hpos, _⟩ | ⟨hneg, _⟩
  · rw [hpos] at hw; rw [hw]; exact isBinaryFloat_zpow_two hp e
  · rw [hneg] at hw; rw [show w = -((2 : ℝ) ^ e) by linarith]
    exact (isBinaryFloat_zpow_two hp e).neg

private lemma exists_int_mul_zpow_sub_one_of_le {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) {e : ℤ} (he : x = 0 ∨ e - 1 ≤ binadeExponent x) :
    ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ (e - (p : ℤ)) := by
  obtain ⟨m, hm⟩ := exists_int_mul_zpow_of_le_binadeExponent hp hx (e := e - 1) he
  exact ⟨m, by rwa [show e - 1 + 1 - (p : ℤ) = e - (p : ℤ) by ring] at hm⟩

private lemma binade_round_add_cross_bound {p : ℕ} (hp : 1 ≤ p) {a b M₁ M₂ : ℝ} {n₁ n₂ : ℕ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hn₁ : 1 ≤ n₁) (hn₁₂ : n₁ ≤ n₂) (hM₂ : 0 ≤ M₂)
    (ha_abs : |a| ≤ (1 + (n₁ : ℝ) * unitRoundoff p) * M₁)
    (hb_abs : |b| ≤ (1 + (n₂ : ℝ) * unitRoundoff p) * M₂)
    (hz : a + b ≠ 0) (hM_lt : M₁ + M₂ < (2 : ℝ) ^ binadeExponent (a + b)) :
    |rnBinade p (a + b) - (a + b)| ≤
      (n₂ : ℝ) * unitRoundoff p * M₁ + (n₁ : ℝ) * unitRoundoff p * M₂ := by
  set u := unitRoundoff p
  set e := binadeExponent (a + b)
  have hu_nn : 0 ≤ u := (unitRoundoff_pos p).le
  have hn₁_ge : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
  have hn₁₂_r : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₁₂
  have hM₁_nn : 0 ≤ M₁ := by
    have h0 : 0 ≤ (1 + (n₁ : ℝ) * u) * M₁ := le_trans (abs_nonneg a) ha_abs
    have hpos : 0 < 1 + (n₁ : ℝ) * u := by positivity
    nlinarith only [h0, hpos]
  have he_lo : (2 : ℝ) ^ e ≤ |a + b| := zpow_binadeExponent_le_abs hz
  have hr_zpow : |rnBinade p (a + b) - (a + b)| ≤ u * (2 : ℝ) ^ e := by
    calc |rnBinade p (a + b) - (a + b)| ≤ binadeUlp p (a + b) / 2 :=
          abs_rnBinade_sub_le_half_ulp p (a + b)
      _ = u * (2 : ℝ) ^ e := by
          rw [binadeUlp_eq_zpow_mul_machineEps p hz, machineEps_eq_two_mul_unitRoundoff]; ring
  have hr_le_a : |rnBinade p (a + b) - (a + b)| ≤ |a| := by
    simpa using rnBinade_nearest_grid hp (a + b) hb
  have hr_le_b : |rnBinade p (a + b) - (a + b)| ≤ |b| := by
    simpa [add_comm] using rnBinade_nearest_grid hp (a + b) ha
  have h2e_eq : (2 : ℝ) ^ e = (2 ^ p : ℝ) * (2 : ℝ) ^ (e - (p : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  have hup_u : (2 : ℝ) ^ (e - (p : ℤ)) = u * (2 : ℝ) ^ e := by
    rw [show u = unitRoundoff p from rfl, unitRoundoff_def,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  by_cases hn1_ge1 : 1 ≤ (n₁ : ℝ) * u
  · by_cases hcase1 : (1 + (n₁ : ℝ) * u) * M₁ ≤ (n₂ : ℝ) * u * M₁ + (n₁ : ℝ) * u * M₂
    · exact le_trans hr_le_a (le_trans ha_abs hcase1)
    · push Not at hcase1
      have hn2_ge1 : 1 ≤ (n₂ : ℝ) * u :=
        le_trans hn1_ge1 (mul_le_mul_of_nonneg_right hn₁₂_r hu_nn)
      have hM21 : M₂ ≤ M₁ := by
        have h1 : (1 + (n₁ : ℝ) * u) * M₁ ≤ ((n₂ : ℝ) * u + (n₁ : ℝ) * u) * M₁ :=
          mul_le_mul_of_nonneg_right (by linarith only [hn2_ge1]) hM₁_nn
        have hpos : 0 < (n₁ : ℝ) * u := lt_of_lt_of_le zero_lt_one hn1_ge1
        nlinarith only [hcase1, h1, hpos]
      have hcross := mul_le_mul_of_nonneg_left hM21 (mul_nonneg (Nat.cast_nonneg n₂) hu_nn)
      have hcross2 := mul_le_mul_of_nonneg_right hn1_ge1 hM₂
      exact le_trans hr_le_b (by linarith only [hb_abs, hcross, hcross2])
  · push Not at hn1_ge1
    by_cases hn2_ge1 : 1 ≤ (n₂ : ℝ) * u
    · have hn12_lt : n₁ < n₂ := by
        by_contra hle; push Not at hle
        have := mul_le_mul_of_nonneg_right (by exact_mod_cast hle : (n₂ : ℝ) ≤ (n₁ : ℝ)) hu_nn
        linarith only [hn1_ge1, hn2_ge1, this]
      by_cases hn2_ge2u : 2 ≤ (n₂ : ℝ) * u
      · have h2M1 : |a| ≤ (n₂ : ℝ) * u * M₁ :=
          le_trans ha_abs (mul_le_mul_of_nonneg_right (by linarith only [hn1_ge1, hn2_ge2u]) hM₁_nn)
        have hM2_nn : 0 ≤ (n₁ : ℝ) * u * M₂ :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg n₁) hu_nn) hM₂
        exact le_trans hr_le_a (by linarith only [h2M1, hM2_nn])
      · push Not at hn2_ge2u
        have h2e_ub : (2 : ℝ) ^ e ≤ (1 + (n₁ : ℝ) * u) * M₁ + (1 + (n₂ : ℝ) * u) * M₂ :=
          le_trans he_lo (le_trans (abs_add_le a b) (add_le_add ha_abs hb_abs))
        have hu2e_ub : u * (2 : ℝ) ^ e ≤
            u * (1 + (n₁ : ℝ) * u) * M₁ + u * (1 + (n₂ : ℝ) * u) * M₂ := by
          have := mul_le_mul_of_nonneg_left h2e_ub hu_nn; linarith only [this]
        have hn1_p1 : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast hn12_lt
        have hu1_le_n2 : u * (1 + (n₁ : ℝ) * u) ≤ (n₂ : ℝ) * u := by
          calc u * (1 + (n₁ : ℝ) * u) ≤ u * (n₂ : ℝ) :=
                mul_le_mul_of_nonneg_left (by linarith only [hn1_ge1, hn1_p1, hn₁_ge]) hu_nn
            _ = (n₂ : ℝ) * u := mul_comm _ _
        by_cases hp2 : 2 ≤ p
        · have hu_le_q : u ≤ 1 / 4 := by
            rw [show u = unitRoundoff p from rfl, unitRoundoff_def]
            exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega : -(p : ℤ) ≤ -2))
              (by norm_num)
          by_cases hlam_ge : 1 + (n₂ : ℝ) * u ≤ (n₁ : ℝ)
          · have hu2_le_n1 : u * (1 + (n₂ : ℝ) * u) ≤ (n₁ : ℝ) * u := by
              calc u * (1 + (n₂ : ℝ) * u) ≤ u * (n₁ : ℝ) := mul_le_mul_of_nonneg_left hlam_ge hu_nn
                _ = (n₁ : ℝ) * u := mul_comm _ _
            have hm1 := mul_le_mul_of_nonneg_right hu1_le_n2 hM₁_nn
            have hm2 := mul_le_mul_of_nonneg_right hu2_le_n1 hM₂
            exact le_trans hr_zpow (by linarith only [hu2e_ub, hm1, hm2])
          · push Not at hlam_ge
            have hden_pos : 0 < 1 + (n₂ : ℝ) * u := by positivity
            set lam := (n₁ : ℝ) / (1 + (n₂ : ℝ) * u)
            have hlam_pos : 0 < lam := div_pos (by positivity) hden_pos
            have hlam_lt1 : lam < 1 := (div_lt_one hden_pos).mpr hlam_ge
            have hlam_M2 : lam * (u * (1 + (n₂ : ℝ) * u)) = (n₁ : ℝ) * u := by
              rw [show lam = (n₁ : ℝ) / (1 + (n₂ : ℝ) * u) from rfl]; field_simp [hden_pos.ne']
            have hlam_M1 : (1 + (n₁ : ℝ) * u) * (1 - lam * (1 - u)) ≤ (n₂ : ℝ) * u := by
              have hlam_eq : lam * (1 + (n₂ : ℝ) * u) = (n₁ : ℝ) := by
                rw [show lam = (n₁ : ℝ) / (1 + (n₂ : ℝ) * u) from rfl]
                field_simp [hden_pos.ne']
              refine le_of_mul_le_mul_right ?_ hden_pos
              have hid' : (1 + (n₁ : ℝ) * u) * (1 - lam * (1 - u)) * (1 + (n₂ : ℝ) * u) =
                  (1 + (n₁ : ℝ) * u) * (1 + (n₂ : ℝ) * u - (n₁ : ℝ) * (1 - u)) := by
                calc _ = (1 + (n₁ : ℝ) * u) *
                      ((1 + (n₂ : ℝ) * u) - lam * (1 + (n₂ : ℝ) * u) * (1 - u)) := by ring
                  _ = _ := by rw [hlam_eq]
              rw [hid']
              rcases hn₁.eq_or_lt with rfl | hn1_gt1
              · rw [Nat.cast_one, one_mul]
                have hd : (n₂ : ℝ) * u * (1 + (n₂ : ℝ) * u) -
                    (1 + u) * (1 + (n₂ : ℝ) * u - 1 * (1 - u)) =
                    ((n₂ : ℝ) * u - 1) * ((n₂ : ℝ) * u + 1 - u) + (1 - 2 * u - u ^ 2) := by
                  ring
                have hp1 : 0 ≤ ((n₂ : ℝ) * u - 1) * ((n₂ : ℝ) * u + 1 - u) :=
                  mul_nonneg (sub_nonneg.mpr hn2_ge1) (by linarith only [hn2_ge1, hu_le_q])
                have hp2' : 0 ≤ 1 - 2 * u - u ^ 2 := by nlinarith only [hu_nn, hu_le_q]
                linarith only [hd, hp1, hp2']
              · have hn1_2 : (2 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn1_gt1
                have hd : (n₂ : ℝ) * u * (1 + (n₂ : ℝ) * u) -
                    (1 + (n₁ : ℝ) * u) * (1 + (n₂ : ℝ) * u - (n₁ : ℝ) * (1 - u)) =
                    ((n₂ : ℝ) * u - 1) * ((n₂ : ℝ) * u + 1 - (n₁ : ℝ) * u) +
                    ((n₁ : ℝ) * (1 - u) * (1 + (n₁ : ℝ) * u) - 2 * ((n₁ : ℝ) * u)) := by
                  ring
                have hp1 : 0 ≤ ((n₂ : ℝ) * u - 1) * ((n₂ : ℝ) * u + 1 - (n₁ : ℝ) * u) :=
                  mul_nonneg (sub_nonneg.mpr hn2_ge1) (by linarith only [hn2_ge1, hn1_ge1])
                have hnu_nn : 0 ≤ (n₁ : ℝ) * u := mul_nonneg (by positivity) hu_nn
                have h_prod : 3 / 2 ≤ (n₁ : ℝ) * (1 - u) := by nlinarith only [hn1_2, hu_le_q]
                have hp2' : 0 ≤ (n₁ : ℝ) * (1 - u) * (1 + (n₁ : ℝ) * u) - 2 * ((n₁ : ℝ) * u) := by
                  nlinarith only [h_prod, hnu_nn, hn1_ge1]
                linarith only [hd, hp1, hp2']
            have hcomb : |rnBinade p (a + b) - (a + b)| ≤
                lam * (u * (2 : ℝ) ^ e) + (1 - lam) * |a| := by
              have h1 := mul_le_mul_of_nonneg_left hr_zpow hlam_pos.le
              have h2 := mul_le_mul_of_nonneg_left hr_le_a (sub_nonneg.mpr hlam_lt1.le)
              linarith only [h1, h2]
            have hid : lam * (u * (1 + (n₁ : ℝ) * u) * M₁ + u * (1 + (n₂ : ℝ) * u) * M₂) +
                (1 - lam) * ((1 + (n₁ : ℝ) * u) * M₁) =
                ((1 + (n₁ : ℝ) * u) * (1 - lam * (1 - u))) * M₁ + (n₁ : ℝ) * u * M₂ := by
              rw [← hlam_M2]; ring
            have h1 := mul_le_mul_of_nonneg_left hu2e_ub hlam_pos.le
            have h2 := mul_le_mul_of_nonneg_left ha_abs (sub_nonneg.mpr hlam_lt1.le)
            have h3 := mul_le_mul_of_nonneg_right hlam_M1 hM₁_nn
            linarith only [hcomb, h1, h2, hid, h3]
        · have hp1 : p = 1 := by omega
          subst hp1
          have hu_half : u = 1 / 2 := by
            rw [show u = unitRoundoff 1 from rfl, unitRoundoff_def]; norm_num
          rw [hu_half] at hn1_ge1 hn2_ge1 hn2_ge2u ⊢
          have hn1_1 : n₁ = 1 := by
            have : n₁ < 2 := by exact_mod_cast (by linarith only [hn1_ge1] : (n₁ : ℝ) < 2)
            omega
          have hn2_23 : n₂ = 2 ∨ n₂ = 3 := by
            have : 2 ≤ n₂ ∧ n₂ < 4 :=
              ⟨by exact_mod_cast (by linarith only [hn2_ge1] : (2 : ℝ) ≤ (n₂ : ℝ)),
               by exact_mod_cast (by linarith only [hn2_ge2u] : (n₂ : ℝ) < 4)⟩
            omega
          rcases hn2_23 with rfl | rfl
          · rw [hn1_1]; push_cast
            by_cases h_easy : (1 / 2 : ℝ) * (2 : ℝ) ^ e ≤ 2 * (1 / 2) * M₁ + 1 * (1 / 2) * M₂
            · exact le_trans (by rwa [hu_half] at hr_zpow) h_easy
            · push Not at h_easy
              have he_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
              have h2e_split := two_zpow_eq_two_mul_pred e
              have h_bf1_step : ∀ {w : ℝ}, IsBinaryFloat 1 w → ∀ {k : ℤ},
                  |w| < (2 : ℝ) ^ (k + 1) → |w| ≤ (2 : ℝ) ^ k := by
                intro w hw k hlt
                by_cases hw0 : w = 0
                · rw [hw0, abs_zero]; positivity
                · obtain ⟨m, hlo, hhi, hweq⟩ := isBinaryFloat_grid_decomp (by decide) hw hw0
                  simp at hlo hhi
                  have hm1 : m.natAbs = 1 := by omega
                  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (binadeExponent w + 1 - (1 : ℤ)) := by
                    positivity
                  have hwabs : |w| = (2 : ℝ) ^ binadeExponent w := by
                    conv_lhs => rw [hweq]
                    rw [abs_mul, Nat.cast_one, abs_of_pos h2pos, ← Int.cast_abs,
                      Int.abs_eq_natAbs, hm1]
                    push_cast; rw [one_mul]; congr 1; ring
                  rw [hwabs] at hlt ⊢
                  exact zpow_le_zpow_right₀ (by norm_num) (by
                    have : binadeExponent w < k + 1 :=
                      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
                    omega)
              rw [hn1_1, hu_half] at ha_abs; rw [hu_half] at hb_abs; push_cast at ha_abs hb_abs
              have ha_half : |a| ≤ (2 : ℝ) ^ (e - 1) :=
                h_bf1_step ha (by
                  rw [show e - 1 + 1 = e by ring]
                  linarith only [ha_abs, h_easy, hM₂, he_pos])
              rcases le_total M₂ M₁ with hM21 | hM12
              · have hb_half : |b| ≤ (2 : ℝ) ^ (e - 1) :=
                  h_bf1_step hb (by
                    rw [show e - 1 + 1 = e by ring]
                    linarith only [hb_abs, h_easy, hM21, he_pos])
                have hab_eq2e : |a + b| = (2 : ℝ) ^ e :=
                  le_antisymm
                    (le_trans (abs_add_le a b) (by linarith only [ha_half, hb_half, h2e_split]))
                    he_lo
                rw [rnBinade_eq_self_of_isBinaryFloat (by decide)
                  (isBinaryFloat_of_abs_eq_zpow (by decide) hab_eq2e), sub_self, abs_zero]
                linarith only [hM₁_nn, hM₂]
              · exact le_trans hr_le_a (by linarith only [ha_abs, hM12])
          · rw [hn1_1, hu_half] at ha_abs; rw [hn1_1]; push_cast at ha_abs ⊢; norm_num at ha_abs ⊢
            have hm2_nn : 0 ≤ (1 / 2 : ℝ) * M₂ := by positivity
            exact le_trans hr_le_a (by linarith only [ha_abs, hm2_nn])
    · push Not at hn2_ge1
      have h_exp_le : ∀ {x M : ℝ} {nx : ℕ}, (nx : ℝ) * u < 1 → 0 ≤ M →
          |x| ≤ (1 + (nx : ℝ) * u) * M → M < (2 : ℝ) ^ e → x = 0 ∨ binadeExponent x ≤ e := by
        intro x M nx hnxu hM_nn hx_b hM_e
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · refine Or.inr ?_; by_contra hgt; push Not at hgt
          have h2e : (2 : ℝ) ^ (e + 1) = 2 * (2 : ℝ) ^ e := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
          have hge2 : (2 : ℝ) ^ (e + 1) ≤ |x| :=
            le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
              (zpow_binadeExponent_le_abs hx0)
          have hprod : (nx : ℝ) * u * M ≤ M := by
            simpa using mul_le_mul_of_nonneg_right hnxu.le hM_nn
          have hx_b' : |x| ≤ M + (nx : ℝ) * u * M := by linarith only [hx_b]
          linarith only [h2e, hge2, hx_b', hM_e, hprod]
      have hea_le := h_exp_le hn1_ge1 hM₁_nn ha_abs (by linarith only [hM_lt, hM₂])
      have heb_le := h_exp_le hn2_ge1 hM₂ hb_abs (by linarith only [hM_lt, hM₁_nn])
      by_cases heab_eq : (a = 0 ∨ e ≤ binadeExponent a) ∧ (b = 0 ∨ e ≤ binadeExponent b)
      · rw [rnBinade_add_eq_self_of_le_binadeExponent hp ha hb heab_eq.1 heab_eq.2,
          sub_self, abs_zero]; positivity
      · by_cases heab_half :
            (a = 0 ∨ e - 1 ≤ binadeExponent a) ∧ (b = 0 ∨ e - 1 ≤ binadeExponent b)
        · obtain ⟨ma, hma⟩ := exists_int_mul_zpow_sub_one_of_le hp ha heab_half.1
          obtain ⟨mb, hmb⟩ := exists_int_mul_zpow_sub_one_of_le hp hb heab_half.2
          set m := ma + mb
          have hab_eq : a + b = (m : ℝ) * (2 : ℝ) ^ (e - (p : ℤ)) := by
            have : (m : ℝ) = (ma : ℝ) + (mb : ℝ) := Int.cast_add ma mb
            rw [this, hma, hmb]; ring
          have hup_pos : (0 : ℝ) < (2 : ℝ) ^ (e - (p : ℤ)) := by positivity
          have habs_m : |a + b| = (m.natAbs : ℝ) * (2 : ℝ) ^ (e - (p : ℤ)) := by
            rw [hab_eq, abs_mul, abs_of_pos hup_pos, ← Int.cast_abs, Int.abs_eq_natAbs,
              Int.cast_natCast]
          have hm_ge : 2 ^ p ≤ m.natAbs := by
            have : (2 ^ p : ℝ) ≤ (m.natAbs : ℝ) :=
              le_of_mul_le_mul_right (by rwa [← h2e_eq, ← habs_m]) hup_pos
            exact_mod_cast this
          rcases hm_ge.eq_or_lt with hm_eq | hm_gt
          · have habs_2e : |a + b| = (2 : ℝ) ^ e := by
              rw [habs_m, ← hm_eq]; push_cast; exact h2e_eq.symm
            rw [rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_of_abs_eq_zpow hp habs_2e),
              sub_self, abs_zero]; positivity
          · have habs_ge_u : (2 : ℝ) ^ e * (1 + u) ≤ |a + b| := by
              have hm1 : ((2 ^ p + 1 : ℕ) : ℝ) ≤ (m.natAbs : ℝ) :=
                by exact_mod_cast Nat.succ_le_of_lt hm_gt
              calc (2 : ℝ) ^ e * (1 + u) =
                    (2 ^ p : ℝ) * (2 : ℝ) ^ (e - (p : ℤ)) + 1 * (2 : ℝ) ^ (e - (p : ℤ)) := by
                      rw [← h2e_eq, hup_u]; ring
                _ = ((2 ^ p + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (e - (p : ℤ)) := by push_cast; ring
                _ ≤ (m.natAbs : ℝ) * (2 : ℝ) ^ (e - (p : ℤ)) :=
                    mul_le_mul_of_nonneg_right hm1 hup_pos.le
                _ = |a + b| := habs_m.symm
            have hsum_ge : (2 : ℝ) ^ e * (1 + u) ≤
                (1 + (n₁ : ℝ) * u) * M₁ + (1 + (n₂ : ℝ) * u) * M₂ :=
              le_trans habs_ge_u (le_trans (abs_add_le a b) (add_le_add ha_abs hb_abs))
            have he_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
            have hup1 : (2 ^ p : ℝ) * u = 1 := mul_right_cancel₀ he_pos.ne' (by
              calc (2 ^ p : ℝ) * u * (2 : ℝ) ^ e = (2 ^ p : ℝ) * (u * (2 : ℝ) ^ e) := by ring
                _ = (2 ^ p : ℝ) * (2 : ℝ) ^ (e - (p : ℤ)) := by rw [← hup_u]
                _ = 1 * (2 : ℝ) ^ e := by rw [← h2e_eq]; ring)
            rcases hn₁.eq_or_lt with hn1_eq1 | hn1_gt1
            · rcases (le_trans hn₁ hn₁₂).eq_or_lt with hn2_eq1 | hn2_gt1
              · rw [← hn1_eq1, ← hn2_eq1] at hsum_ge; push_cast at hsum_ge
                have h2e_le : (2 : ℝ) ^ e ≤ M₁ + M₂ :=
                  le_of_mul_le_mul_right (by linarith only [hsum_ge])
                    (by positivity : (0 : ℝ) < 1 + u)
                linarith only [h2e_le, hM_lt]
              · have hn2_2 : (2 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn2_gt1
                rw [← hn1_eq1] at ha_abs hsum_ge ⊢; push_cast at ha_abs hsum_ge ⊢
                have hu_lt1 : u < 1 := by
                  rw [← hn1_eq1, Nat.cast_one, one_mul] at hn1_ge1; exact hn1_ge1
                rcases eq_or_ne ma 0 with hma_zero | hma0
                · have ha0 : a = 0 := by simp [hma, hma_zero]
                  have ha0_abs : |a| = 0 := by simp [ha0]
                  exact le_trans hr_le_a (by rw [ha0_abs]; positivity)
                · have habs_a : |a| = (ma.natAbs : ℝ) * (u * (2 : ℝ) ^ e) := by
                    rw [hma, abs_mul, abs_of_pos hup_pos, ← Int.cast_abs, Int.abs_eq_natAbs,
                      Int.cast_natCast, hup_u]
                  have habs_b : |b| = (mb.natAbs : ℝ) * (u * (2 : ℝ) ^ e) := by
                    rw [hmb, abs_mul, abs_of_pos hup_pos, ← Int.cast_abs, Int.abs_eq_natAbs,
                      Int.cast_natCast, hup_u]
                  have hm_ab : 2 ^ p + 1 ≤ ma.natAbs + mb.natAbs :=
                    le_trans (Nat.succ_le_of_lt hm_gt) (Int.natAbs_add_le ma mb)
                  have h1u_pos : 0 < 1 + u := by positivity
                  have h1nu_pos : 0 < 1 + (n₂ : ℝ) * u := by positivity
                  have hden_pos : 0 < (1 + u) * (1 + (n₂ : ℝ) * u) := mul_pos h1u_pos h1nu_pos
                  have h_combine : ∀ (A B : ℝ), A * (u * (2 : ℝ) ^ e) ≤ (1 + u) * M₁ →
                      B * (2 : ℝ) ^ e ≤ (1 + (n₂ : ℝ) * u) * M₂ →
                      (1 + u) * (1 + (n₂ : ℝ) * u) * (u * (2 : ℝ) ^ e) ≤
                        (n₂ : ℝ) * u * (1 + (n₂ : ℝ) * u) * (A * (u * (2 : ℝ) ^ e)) +
                        u * (1 + u) * (B * (2 : ℝ) ^ e) →
                      u * (2 : ℝ) ^ e ≤ (n₂ : ℝ) * u * M₁ + 1 * u * M₂ := by
                    intro A B hA hB hP
                    have hc1 := mul_le_mul_of_nonneg_left hA
                      (mul_nonneg (mul_nonneg (by positivity) hu_nn) h1nu_pos.le :
                        0 ≤ (n₂ : ℝ) * u * (1 + (n₂ : ℝ) * u))
                    have hc2 := mul_le_mul_of_nonneg_left hB
                      (mul_nonneg hu_nn h1u_pos.le : 0 ≤ u * (1 + u))
                    have hrhs_eq : (n₂ : ℝ) * u * (1 + (n₂ : ℝ) * u) * ((1 + u) * M₁) +
                        u * (1 + u) * ((1 + (n₂ : ℝ) * u) * M₂) =
                        (1 + u) * (1 + (n₂ : ℝ) * u) * ((n₂ : ℝ) * u * M₁ + 1 * u * M₂) := by
                      ring
                    exact le_of_mul_le_mul_left (by linarith only [hP, hc1, hc2, hrhs_eq]) hden_pos
                  have ha_abs1 : |a| ≤ (1 + u) * M₁ := by linarith only [ha_abs]
                  rcases Nat.eq_or_lt_of_le (Int.natAbs_pos.mpr hma0) with hma1 | hma_gt1
                  · have ha_ge : 1 * (u * (2 : ℝ) ^ e) ≤ (1 + u) * M₁ := by
                      rwa [habs_a, ← hma1, Nat.cast_one] at ha_abs1
                    have hmb_ge : 2 ^ p ≤ mb.natAbs := by omega
                    have hb_ge : 1 * (2 : ℝ) ^ e ≤ (1 + (n₂ : ℝ) * u) * M₂ := by
                      calc 1 * (2 : ℝ) ^ e = (2 ^ p : ℝ) * (u * (2 : ℝ) ^ e) := by
                            rw [← hup_u, h2e_eq]; ring
                        _ ≤ (mb.natAbs : ℝ) * (u * (2 : ℝ) ^ e) :=
                            mul_le_mul_of_nonneg_right (by exact_mod_cast hmb_ge) (by positivity)
                        _ = |b| := habs_b.symm
                        _ ≤ (1 + (n₂ : ℝ) * u) * M₂ := hb_abs
                    refine le_trans hr_zpow (h_combine 1 1 ha_ge hb_ge ?_)
                    have hdiff : (n₂ : ℝ) * u * (1 + (n₂ : ℝ) * u) * (1 * (u * (2 : ℝ) ^ e)) +
                        u * (1 + u) * (1 * (2 : ℝ) ^ e) -
                        (1 + u) * (1 + (n₂ : ℝ) * u) * (u * (2 : ℝ) ^ e) =
                        u * (2 : ℝ) ^ e * ((n₂ : ℝ) * ((n₂ : ℝ) - 1) * u ^ 2) := by ring
                    have hpos_f : 0 ≤ u * (2 : ℝ) ^ e * ((n₂ : ℝ) * ((n₂ : ℝ) - 1) * u ^ 2) :=
                      mul_nonneg (by positivity) (mul_nonneg
                        (mul_nonneg (by positivity) (by linarith only [hn2_2])) (sq_nonneg u))
                    linarith only [hdiff, hpos_f]
                  · set k : ℝ := (ma.natAbs : ℝ)
                    have hk2 : 2 ≤ k := by
                      dsimp [k]; exact_mod_cast (by omega : 2 ≤ ma.natAbs)
                    have ha_ge : k * (u * (2 : ℝ) ^ e) ≤ (1 + u) * M₁ := by
                      rwa [habs_a] at ha_abs1
                    have hmb_ge : ((2 ^ p + 1 : ℕ) : ℝ) - k ≤ (mb.natAbs : ℝ) := by
                      have hcast : ((2 ^ p + 1 : ℕ) : ℝ) ≤ (ma.natAbs : ℝ) + (mb.natAbs : ℝ) :=
                        by exact_mod_cast hm_ab
                      linarith only [hcast]
                    have hb_ge : (1 - (k - 1) * u) * (2 : ℝ) ^ e ≤ (1 + (n₂ : ℝ) * u) * M₂ := by
                      calc (1 - (k - 1) * u) * (2 : ℝ) ^ e =
                            (((2 ^ p + 1 : ℕ) : ℝ) - k) * (u * (2 : ℝ) ^ e) := by
                              push_cast; linear_combination -(2 : ℝ) ^ e * hup1
                        _ ≤ (mb.natAbs : ℝ) * (u * (2 : ℝ) ^ e) :=
                            mul_le_mul_of_nonneg_right hmb_ge (by positivity)
                        _ = |b| := habs_b.symm
                        _ ≤ (1 + (n₂ : ℝ) * u) * M₂ := hb_abs
                    refine le_trans hr_zpow (h_combine k (1 - (k - 1) * u) ha_ge hb_ge ?_)
                    have hd1 : 0 ≤ ((n₂ : ℝ) - 1) * (k - 1) * u :=
                      mul_nonneg (mul_nonneg (by linarith only [hn2_2]) (by linarith only [hk2]))
                        hu_nn
                    have hd2_fac : (n₂ : ℝ) ^ 2 * k - (n₂ : ℝ) - k + 1 =
                        ((n₂ : ℝ) - 1) * (((n₂ : ℝ) + 1) * k - 1) := by ring
                    have hk_pos : 0 ≤ ((n₂ : ℝ) + 1) * k - 1 := by nlinarith only [hn2_2, hk2]
                    have hd2 : 0 ≤ ((n₂ : ℝ) ^ 2 * k - (n₂ : ℝ) - k + 1) * u ^ 2 := by
                      rw [hd2_fac]
                      exact mul_nonneg (mul_nonneg (by linarith only [hn2_2]) hk_pos) (sq_nonneg u)
                    have hdiff : (n₂ : ℝ) * u * (1 + (n₂ : ℝ) * u) * (k * (u * (2 : ℝ) ^ e)) +
                        u * (1 + u) * ((1 - (k - 1) * u) * (2 : ℝ) ^ e) -
                        (1 + u) * (1 + (n₂ : ℝ) * u) * (u * (2 : ℝ) ^ e) =
                        u * (2 : ℝ) ^ e * (((n₂ : ℝ) - 1) * (k - 1) * u +
                          ((n₂ : ℝ) ^ 2 * k - (n₂ : ℝ) - k + 1) * u ^ 2) := by ring
                    have hpos_f : 0 ≤ u * (2 : ℝ) ^ e * (((n₂ : ℝ) - 1) * (k - 1) * u +
                        ((n₂ : ℝ) ^ 2 * k - (n₂ : ℝ) - k + 1) * u ^ 2) :=
                      mul_nonneg (by positivity) (add_nonneg hd1 hd2)
                    linarith only [hdiff, hpos_f]
            · have hn1_2 : (2 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn1_gt1
              have h2e_le : (2 : ℝ) ^ e ≤
                  (1 + (n₁ : ℝ) * u) * M₁ + (1 + (n₂ : ℝ) * u) * M₂ :=
                le_trans he_lo (le_trans (abs_add_le a b) (add_le_add ha_abs hb_abs))
              have h1_le : u * (1 + (n₁ : ℝ) * u) ≤ (n₂ : ℝ) * u := by
                calc u * (1 + (n₁ : ℝ) * u) ≤ u * (n₂ : ℝ) :=
                      mul_le_mul_of_nonneg_left (by linarith only [hn1_ge1, hn1_2, hn₁₂_r]) hu_nn
                  _ = (n₂ : ℝ) * u := mul_comm _ _
              have h2_le : u * (1 + (n₂ : ℝ) * u) ≤ (n₁ : ℝ) * u := by
                calc u * (1 + (n₂ : ℝ) * u) ≤ u * (n₁ : ℝ) :=
                      mul_le_mul_of_nonneg_left (by linarith only [hn2_ge1, hn1_2]) hu_nn
                  _ = (n₁ : ℝ) * u := mul_comm _ _
              have hmul_u : u * (2 : ℝ) ^ e ≤
                  u * (1 + (n₁ : ℝ) * u) * M₁ + u * (1 + (n₂ : ℝ) * u) * M₂ := by
                have := mul_le_mul_of_nonneg_left h2e_le hu_nn; linarith only [this]
              have hm1 := mul_le_mul_of_nonneg_right h1_le hM₁_nn
              have hm2 := mul_le_mul_of_nonneg_right h2_le hM₂
              exact le_trans hr_zpow (by linarith only [hmul_u, hm1, hm2])
        · rw [not_and_or] at heab_half
          have h_small_exp : ∀ {x y Mx My : ℝ} {nx ny : ℕ},
              IsBinaryFloat p x → IsBinaryFloat p y → 1 ≤ nx → 1 ≤ ny →
              (nx : ℝ) * u < 1 → (ny : ℝ) * u < 1 →
              |x| ≤ (1 + (nx : ℝ) * u) * Mx → |y| ≤ (1 + (ny : ℝ) * u) * My →
              (2 : ℝ) ^ e ≤ |x + y| → |rnBinade p (x + y) - (x + y)| ≤ u * (2 : ℝ) ^ e →
              (x = 0 ∨ binadeExponent x ≤ e) → ¬ (y = 0 ∨ e - 1 ≤ binadeExponent y) →
              |rnBinade p (x + y) - (x + y)| ≤ (ny : ℝ) * u * Mx + (nx : ℝ) * u * My := by
            intro x y Mx My nx ny hx_bf hy_bf hnx hny hnxu hnyu hx_b hy_b hxy_lo
              hxy_zpow hex_le hey_not
            push Not at hey_not
            obtain ⟨hy0, hey_lt⟩ := hey_not
            have hy_lt_half : |y| < (2 : ℝ) ^ (e - 1) :=
              lt_of_lt_of_le (abs_lt_zpow_binadeExponent_add_one hy0)
                (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
            have h2e_split := two_zpow_eq_two_mul_pred e
            have hx_gt_half : (2 : ℝ) ^ (e - 1) < |x| := by
              have : (2 : ℝ) ^ e ≤ |x| + |y| := le_trans hxy_lo (abs_add_le x y)
              linarith only [this, hy_lt_half, h2e_split]
            have hx0 : x ≠ 0 := by
              rintro rfl; rw [abs_zero] at hx_gt_half
              have : (0 : ℝ) < (2 : ℝ) ^ (e - 1) := by positivity
              linarith only [hx_gt_half, this]
            have hex_ge : e - 1 ≤ binadeExponent x := by
              by_contra hlt; push Not at hlt
              have : |x| < (2 : ℝ) ^ (e - 1) :=
                lt_of_lt_of_le (abs_lt_zpow_binadeExponent_add_one hx0)
                  (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
              linarith only [this, hx_gt_half]
            have hex_cases : binadeExponent x = e ∨ binadeExponent x = e - 1 := by
              rcases hex_le with rfl | hle
              · exact absurd rfl hx0
              · omega
            have hnx1 : (1 : ℝ) ≤ (nx : ℝ) := by exact_mod_cast hnx
            have hny1 : (1 : ℝ) ≤ (ny : ℝ) := by exact_mod_cast hny
            have hMx_nn : 0 ≤ Mx := by
              have h0 := le_trans (abs_nonneg x) hx_b
              have hpos : 0 < 1 + (nx : ℝ) * u := by positivity
              nlinarith only [h0, hpos]
            have hMy_nn : 0 ≤ My := by
              have h0 := le_trans (abs_nonneg y) hy_b
              have hpos : 0 < 1 + (ny : ℝ) * u := by positivity
              nlinarith only [h0, hpos]
            rcases hex_cases with hex_e | hex_em1
            · have h2e_le_Mx : (2 : ℝ) ^ e ≤ (1 + (nx : ℝ) * u) * Mx :=
                le_trans (by rw [← hex_e]; exact zpow_binadeExponent_le_abs hx0) hx_b
              rcases Nat.eq_or_lt_of_le hny with rfl | hny2
              · have h_near_y : |rnBinade p (x + y) - (x + y)| ≤ |y| := by
                  simpa using rnBinade_nearest_grid hp (x + y) hx_bf
                have hden_pos : 0 < 1 + (nx : ℝ) * u := by positivity
                set lam := 1 / (1 + (nx : ℝ) * u)
                have hlam_pos : 0 < lam := div_pos zero_lt_one hden_pos
                have hnx_u_nn : 0 ≤ (nx : ℝ) * u := mul_nonneg (by positivity) hu_nn
                have hlam_le1 : lam ≤ 1 := (div_le_one hden_pos).mpr (by linarith only [hnx_u_nn])
                have hlam_mul : lam * (1 + (nx : ℝ) * u) = 1 := by
                  rw [show lam = 1 / (1 + (nx : ℝ) * u) from rfl]; field_simp [hden_pos.ne']
                have hcomb : |rnBinade p (x + y) - (x + y)| ≤
                    lam * (u * (2 : ℝ) ^ e) + (1 - lam) * |y| := by
                  have ha1 := mul_le_mul_of_nonneg_left hxy_zpow hlam_pos.le
                  have hb1 := mul_le_mul_of_nonneg_left h_near_y (sub_nonneg.mpr hlam_le1)
                  linarith only [ha1, hb1]
                have hx_term : lam * (u * (2 : ℝ) ^ e) ≤ 1 * u * Mx := by
                  have hm := mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left h2e_le_Mx hu_nn) hlam_pos.le
                  have heq : lam * (u * ((1 + (nx : ℝ) * u) * Mx)) = 1 * u * Mx := by
                    calc lam * (u * ((1 + (nx : ℝ) * u) * Mx)) =
                          (lam * (1 + (nx : ℝ) * u)) * (u * Mx) := by ring
                      _ = 1 * u * Mx := by rw [hlam_mul]; ring
                  linarith only [hm, heq]
                have hy_term : (1 - lam) * |y| ≤ (nx : ℝ) * u * My := by
                  have hm := mul_le_mul_of_nonneg_left hy_b (sub_nonneg.mpr hlam_le1)
                  have h1_lam : (1 - lam) * (1 + (1 : ℝ) * u) ≤ (nx : ℝ) * u := by
                    have heq : (1 - lam) * (1 + (nx : ℝ) * u) = (nx : ℝ) * u := by
                      calc (1 - lam) * (1 + (nx : ℝ) * u) =
                            (1 + (nx : ℝ) * u) - lam * (1 + (nx : ℝ) * u) := by ring
                        _ = (nx : ℝ) * u := by rw [hlam_mul]; ring
                    have hle : 1 + (1 : ℝ) * u ≤ 1 + (nx : ℝ) * u := by
                      have := mul_le_mul_of_nonneg_right hnx1 hu_nn; linarith only [this]
                    exact le_trans
                      (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hlam_le1)) heq.le
                  have hmy := mul_le_mul_of_nonneg_right h1_lam hMy_nn
                  rw [Nat.cast_one] at hm
                  linarith only [hm, hmy]
                rw [Nat.cast_one]
                linarith only [hcomb, hx_term, hy_term]
              · have hny2' : (2 : ℝ) ≤ (ny : ℝ) := by exact_mod_cast hny2
                have hhalf_Mx : (2 : ℝ) ^ e ≤ 2 * Mx := by nlinarith only [h2e_le_Mx, hnxu, hMx_nn]
                have h1 := mul_le_mul_of_nonneg_left hhalf_Mx hu_nn
                have h2 : 2 * (u * Mx) ≤ (ny : ℝ) * u * Mx + (nx : ℝ) * u * My := by
                  have hny_m : 2 * (u * Mx) ≤ (ny : ℝ) * (u * Mx) :=
                    mul_le_mul_of_nonneg_right hny2' (mul_nonneg hu_nn hMx_nn)
                  have h3 : 0 ≤ (nx : ℝ) * u * My :=
                    mul_nonneg (mul_nonneg (by positivity) hu_nn) hMy_nn
                  linarith only [hny_m, h3]
                linarith only [hxy_zpow, h1, h2]
            · have hx_grid_max : |x| ≤ (2 : ℝ) ^ e - u * (2 : ℝ) ^ e := by
                obtain ⟨m, _, hm_hi, hx_eq⟩ := isBinaryFloat_grid_decomp hp hx_bf hx0
                rw [hex_em1, show e - 1 + 1 - (p : ℤ) = e - (p : ℤ) by ring] at hx_eq
                have h2ep_pos : (0 : ℝ) < (2 : ℝ) ^ (e - (p : ℤ)) := by positivity
                have hm_le : (m.natAbs : ℝ) ≤ (2 : ℝ) ^ p - 1 := by
                  have h1 : (m.natAbs : ℝ) + 1 ≤ (2 : ℝ) ^ p :=
                    by exact_mod_cast (hm_hi : m.natAbs + 1 ≤ 2 ^ p)
                  linarith only [h1]
                have hu2e : u * (2 : ℝ) ^ e = (2 : ℝ) ^ (e - (p : ℤ)) := by
                  rw [show u = unitRoundoff p from rfl, unitRoundoff_def,
                    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
                have h2p2e : (2 : ℝ) ^ p * (2 : ℝ) ^ (e - (p : ℤ)) = (2 : ℝ) ^ e := by
                  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
                have habs_x : |x| = (m.natAbs : ℝ) * (2 : ℝ) ^ (e - (p : ℤ)) := by
                  rw [hx_eq, abs_mul, abs_of_pos h2ep_pos, ← Int.cast_abs, Int.abs_eq_natAbs,
                    Int.cast_natCast]
                have hmul := mul_le_mul_of_nonneg_right hm_le h2ep_pos.le
                linarith only [habs_x, hmul, hu2e, h2p2e]
              have hnear_sum : |rnBinade p (x + y) - (x + y)| ≤ |x| + |y| - (2 : ℝ) ^ e := by
                rcases le_total 0 (x + y) with hxy_nn | hxy_np
                · rw [abs_of_nonneg hxy_nn] at hxy_lo
                  have h1 := rnBinade_nearest_grid hp (x + y) (isBinaryFloat_zpow_two hp e)
                  conv_rhs at h1 => rw [abs_of_nonpos (by linarith only [hxy_lo])]
                  linarith only [h1, le_abs_self x, le_abs_self y]
                · rw [abs_of_nonpos hxy_np] at hxy_lo
                  have h1 := rnBinade_nearest_grid hp (x + y) (isBinaryFloat_zpow_two hp e).neg
                  conv_rhs at h1 => rw [abs_of_nonneg (by linarith only [hxy_lo])]
                  linarith only [h1, neg_abs_le x, neg_abs_le y]
              have h2_Mx : (2 : ℝ) ^ (e - 1) < 2 * Mx := by
                have hlt_Mx : (2 : ℝ) ^ (e - 1) < (1 + (nx : ℝ) * u) * Mx :=
                  lt_of_lt_of_le hx_gt_half hx_b
                nlinarith only [hlt_Mx, hnxu, hMx_nn]
              have hu_Mx : u * Mx ≤ (ny : ℝ) * u * Mx := by
                have h := mul_le_mul_of_nonneg_right hny1 (mul_nonneg hu_nn hMx_nn)
                linarith only [h]
              have hu_My : u * My ≤ (nx : ℝ) * u * My := by
                have h := mul_le_mul_of_nonneg_right hnx1 (mul_nonneg hu_nn hMy_nn)
                linarith only [h]
              have hx1 : |x| ≤ Mx + (nx : ℝ) * u * Mx := by linarith only [hx_b]
              have hy1 : |y| ≤ My + (ny : ℝ) * u * My := by linarith only [hy_b]
              rcases le_or_gt nx ny with hnxy | hnyx
              · have hnxy' : (nx : ℝ) ≤ (ny : ℝ) := by exact_mod_cast hnxy
                rcases le_or_gt ((2 : ℝ) ^ e) (Mx + My) with hMsum | hMsum
                · have h1 := mul_le_mul_of_nonneg_left hMsum hu_nn
                  linarith only [hxy_zpow, h1, hu_Mx, hu_My]
                · rcases le_or_gt My Mx with hMyx | hMxy
                  · have hdiff : 0 ≤ ((ny : ℝ) - (nx : ℝ)) * u * (Mx - My) :=
                      mul_nonneg (mul_nonneg (sub_nonneg.mpr hnxy') hu_nn) (sub_nonneg.mpr hMyx)
                    linarith only [hnear_sum, hx1, hy1, hMsum, hdiff]
                  · rcases le_or_gt My ((2 : ℝ) ^ (e - 1)) with hMy_le | hMy_gt
                    · have h1 : ((ny : ℝ) - (nx : ℝ)) * u * (My - Mx) ≤ 1 * (My - Mx) :=
                        mul_le_mul_of_nonneg_right (by nlinarith only [hnyu, hnx1, hu_nn])
                          (sub_nonneg.mpr hMxy.le)
                      linarith only [hnear_sum, hx1, hy1, h1, hMy_le, h2e_split]
                    · rcases Nat.eq_or_lt_of_le hny with rfl | hny2
                      · have : nx = 1 := by omega
                        subst this; linarith only [hnear_sum, hx1, hy1, hMsum]
                      · have hny2' : (2 : ℝ) ≤ (ny : ℝ) := by exact_mod_cast hny2
                        have h2e_lt : (2 : ℝ) ^ e ≤ 2 * Mx + My := by
                          linarith only [h2_Mx, hMy_gt, h2e_split]
                        have h1 := mul_le_mul_of_nonneg_left h2e_lt hu_nn
                        have h2 : 2 * (u * Mx) ≤ (ny : ℝ) * u * Mx := by
                          have := mul_le_mul_of_nonneg_right hny2' (mul_nonneg hu_nn hMx_nn)
                          linarith only [this]
                        linarith only [hxy_zpow, h1, h2, hu_My]
              · have hnyx' : (ny : ℝ) ≤ (nx : ℝ) := by exact_mod_cast hnyx.le
                have hy_nx : |y| ≤ (1 + (nx : ℝ) * u) * My := le_trans hy_b
                  (mul_le_mul_of_nonneg_right (by nlinarith only [hnyx', hu_nn]) hMy_nn)
                have hy_lo : u * (2 : ℝ) ^ e ≤ |y| := by
                  have : 0 ≤ |rnBinade p (x + y) - (x + y)| := abs_nonneg _
                  linarith only [hnear_sum, hx_grid_max, this]
                have h_large_err :
                    (nx : ℝ) * |rnBinade p (x + y) - (x + y)| ≥ u * (2 : ℝ) ^ e →
                    |rnBinade p (x + y) - (x + y)| ≤ (ny : ℝ) * u * Mx + (nx : ℝ) * u * My := by
                  intro herr_big
                  have h1 : (nx : ℝ) * (u * (2 : ℝ) ^ e + |rnBinade p (x + y) - (x + y)|) ≤
                      (nx : ℝ) * ((1 + (nx : ℝ) * u) * My) :=
                    mul_le_mul_of_nonneg_left (by linarith only [hnear_sum, hx_grid_max, hy_nx])
                      (by positivity)
                  have h1_div : u * (2 : ℝ) ^ e + |rnBinade p (x + y) - (x + y)| ≤
                      (1 + (nx : ℝ) * u) * My := le_of_mul_le_mul_left h1 (by positivity)
                  have h1_mul : ((nx : ℝ) - 1) *
                      (u * (2 : ℝ) ^ e + |rnBinade p (x + y) - (x + y)|) ≤
                      ((nx : ℝ) - 1) * ((1 + (nx : ℝ) * u) * My) :=
                    mul_le_mul_of_nonneg_left h1_div (by linarith only [hnx1])
                  have h2 : (2 : ℝ) ^ e + |rnBinade p (x + y) - (x + y)| ≤
                      (1 + (nx : ℝ) * u) * Mx + (1 + (nx : ℝ) * u) * My := by
                    linarith only [hnear_sum, hx_b, hy_nx]
                  have h5 : (1 + (nx : ℝ) * u) * (2 : ℝ) ^ e ≤
                      (1 + (nx : ℝ) * u) * (Mx + (nx : ℝ) * My) := by
                    ring_nf at h1_mul h2 herr_big ⊢; linarith only [h1_mul, h2, herr_big]
                  have h6 := mul_le_mul_of_nonneg_left
                    (le_of_mul_le_mul_left h5 (by positivity)) hu_nn
                  linarith only [hxy_zpow, h6, hu_Mx]
                rcases Nat.eq_or_lt_of_le (by omega : 2 ≤ nx) with hnx_eq2 | hnx3
                · have hny_eq1 : ny = 1 := by omega
                  subst hnx_eq2 hny_eq1
                  rcases le_or_gt |rnBinade p (x + y) - (x + y)| ((1 / 2) * (u * (2 : ℝ) ^ e)) with
                    herr_lo | herr_hi
                  · have h1 : (1 + 2 * u) * ((1 / 2) * (2 : ℝ) ^ e) ≤
                        (1 + 2 * u) * (Mx + 2 * My) := by
                      have hMy2 : |y| ≤ (1 + 2 * u) * My := by
                        simp only [Nat.cast_one] at hy_b; nlinarith only [hy_b, hu_nn, hMy_nn]
                      have hMy2_nn : 0 ≤ (1 + 2 * u) * My := by positivity
                      ring_nf at hx_gt_half h2e_split hx_b hMy2 hy_lo hMy2_nn ⊢
                      linarith only [hx_gt_half, h2e_split, hx_b, hMy2, hy_lo, hMy2_nn]
                    have h2 := mul_le_mul_of_nonneg_left
                      (le_of_mul_le_mul_left h1 (by positivity)) hu_nn
                    push_cast; ring_nf at herr_lo h2 ⊢; linarith only [herr_lo, h2]
                  · refine h_large_err ?_; push_cast; linarith only [herr_hi]
                · have hnx3' : (3 : ℝ) ≤ (nx : ℝ) := by exact_mod_cast hnx3
                  rcases le_or_gt |rnBinade p (x + y) - (x + y)| ((1 / 3) * (u * (2 : ℝ) ^ e)) with
                    herr_lo | herr_hi
                  · have h0 : 0 ≤ (nx : ℝ) * u * My :=
                      mul_nonneg (mul_nonneg (by positivity) hu_nn) hMy_nn
                    rcases le_or_gt ((nx : ℝ) * u) (1 / 2) with hnxu_lo | hnxu_hi
                    · have h1 : (1 / 3) * (2 : ℝ) ^ e ≤ Mx := by
                        have hlt_Mx : (2 : ℝ) ^ (e - 1) < (1 + (nx : ℝ) * u) * Mx :=
                          lt_of_lt_of_le hx_gt_half hx_b
                        nlinarith only [hlt_Mx, hnxu_lo, hMx_nn, h2e_split]
                      have h2 := mul_le_mul_of_nonneg_left h1 hu_nn
                      ring_nf at herr_lo h2 ⊢; linarith only [herr_lo, h2, hu_Mx, h0]
                    · have hMy_lo : (1 / 2) * (u * (2 : ℝ) ^ e) ≤ My := by
                        have h2_My : u * (2 : ℝ) ^ e ≤ 2 * My := by
                          nlinarith only [hy_lo, hy_b, hnyu, hMy_nn]
                        linarith only [h2_My]
                      have h1 : (1 / 4) * (2 : ℝ) ^ e ≤ Mx := by linarith only [h2_Mx, h2e_split]
                      have h2 := mul_le_mul_of_nonneg_left h1 hu_nn
                      have h3 : (1 / 2) * My ≤ (nx : ℝ) * u * My :=
                        mul_le_mul_of_nonneg_right hnxu_hi.le hMy_nn
                      have hu2e_nn : 0 ≤ u * (2 : ℝ) ^ e := by positivity
                      ring_nf at herr_lo h2 hu_Mx h3 hMy_lo hu2e_nn ⊢
                      linarith only [herr_lo, h2, hu_Mx, h3, hMy_lo, hu2e_nn]
                  · refine h_large_err ?_
                    have h := mul_le_mul_of_nonneg_left herr_hi.le
                      (by positivity : (0 : ℝ) ≤ (nx : ℝ))
                    have hu2e_nn : 0 ≤ u * (2 : ℝ) ^ e := by positivity
                    nlinarith only [h, hnx3', hu2e_nn]
          have hn₂ : 1 ≤ n₂ := le_trans hn₁ hn₁₂
          rcases heab_half with ha_not | hb_not
          · rw [add_comm a b, add_comm ((n₂ : ℝ) * u * M₁)]
            exact h_small_exp hb ha hn₂ hn₁ hn2_ge1 hn1_ge1 hb_abs ha_abs
              (by rwa [add_comm b a]) (by rwa [add_comm b a]) heb_le ha_not
          · exact h_small_exp ha hb hn₁ hn₂ hn1_ge1 hn2_ge1 ha_abs hb_abs he_lo
              hr_zpow hea_le hb_not

private lemma binade_add_step_bound {p : ℕ} (hp : 1 ≤ p) {a b S₁ S₂ M₁ M₂ : ℝ} {n₁ n₂ : ℕ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hS₁ : |S₁| ≤ M₁) (hS₂ : |S₂| ≤ M₂)
    (haS : |a - S₁| ≤ (n₁ : ℝ) * unitRoundoff p * M₁)
    (hbS : |b - S₂| ≤ (n₂ : ℝ) * unitRoundoff p * M₂) :
    |rnBinade p (a + b) - (S₁ + S₂)| ≤
      ((n₁ + n₂ : ℕ) : ℝ) * unitRoundoff p * (M₁ + M₂) := by
  set u := unitRoundoff p
  have hu_nn : 0 ≤ u := (unitRoundoff_pos p).le
  have ha_abs : |a| ≤ (1 + (n₁ : ℝ) * u) * M₁ := by
    have := abs_sub_abs_le_abs_sub a S₁; linarith only [this, hS₁, haS]
  have hb_abs : |b| ≤ (1 + (n₂ : ℝ) * u) * M₂ := by
    have := abs_sub_abs_le_abs_sub b S₂; linarith only [this, hS₂, hbS]
  have htri : |rnBinade p (a + b) - (S₁ + S₂)| ≤
      |rnBinade p (a + b) - (a + b)| + |a - S₁| + |b - S₂| := by
    rw [show rnBinade p (a + b) - (S₁ + S₂) =
      (rnBinade p (a + b) - (a + b)) + (a - S₁) + (b - S₂) by ring]
    exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
  have h_of_round_le : |rnBinade p (a + b) - (a + b)| ≤ u * (M₁ + M₂) →
      |rnBinade p (a + b) - (S₁ + S₂)| ≤ ((n₁ + n₂ : ℕ) : ℝ) * u * (M₁ + M₂) := by
    intro hr
    have hn₁_ge : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
    have hn₂_ge : (1 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₂
    have h3 : u * M₁ ≤ (n₂ : ℝ) * u * M₁ :=
      mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right hn₂_ge hu_nn) hM₁
    have h4 : u * M₂ ≤ (n₁ : ℝ) * u * M₂ :=
      mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right hn₁_ge hu_nn) hM₂
    rw [Nat.cast_add]; ring_nf at htri hr haS hbS h3 h4 ⊢
    linarith only [htri, hr, haS, hbS, h3, h4]
  by_cases hz : a + b = 0
  · refine h_of_round_le ?_
    rw [hz, rnBinade_zero, sub_zero, abs_zero]
    exact mul_nonneg hu_nn (add_nonneg hM₁ hM₂)
  · set e := binadeExponent (a + b)
    have hr_zpow : |rnBinade p (a + b) - (a + b)| ≤ u * (2 : ℝ) ^ e := by
      calc |rnBinade p (a + b) - (a + b)| ≤ binadeUlp p (a + b) / 2 :=
            abs_rnBinade_sub_le_half_ulp p (a + b)
        _ = u * (2 : ℝ) ^ e := by
            rw [binadeUlp_eq_zpow_mul_machineEps p hz, machineEps_eq_two_mul_unitRoundoff]; ring
    by_cases hM_ge : (2 : ℝ) ^ e ≤ M₁ + M₂
    · exact h_of_round_le (le_trans hr_zpow (mul_le_mul_of_nonneg_left hM_ge hu_nn))
    · push Not at hM_ge
      have hcross : |rnBinade p (a + b) - (a + b)| ≤
          (n₂ : ℝ) * u * M₁ + (n₁ : ℝ) * u * M₂ := by
        rcases le_total n₁ n₂ with hn12 | hn21
        · exact binade_round_add_cross_bound hp ha hb hn₁ hn12 hM₂ ha_abs hb_abs hz hM_ge
        · have hz_ba : b + a ≠ 0 := by rwa [add_comm b a]
          have hM_ba : M₂ + M₁ < (2 : ℝ) ^ binadeExponent (b + a) := by
            rwa [add_comm b a, add_comm M₂ M₁]
          rw [add_comm a b, add_comm ((n₂ : ℝ) * u * M₁)]
          exact binade_round_add_cross_bound hp hb ha hn₂ hn21 hM₁ hb_abs ha_abs hz_ba hM_ba
      rw [Nat.cast_add]; ring_nf at htri hcross haS hbS ⊢; linarith only [htri, hcross, haS, hbS]

/-- Binary evaluation tree for an inner product over `Fin n`, representing any parenthesization
and ordering of floating-point products and additions. -/
inductive BinadeDotTree (n : ℕ) : Type
  | empty : BinadeDotTree n
  | leaf (i : Fin n) : BinadeDotTree n
  | node (left right : BinadeDotTree n) : BinadeDotTree n

/-- Index subset covered by a `BinadeDotTree n`. -/
@[expose, nolint defsWithUnderscore] def BinadeDotTree.indices {n : ℕ} :
    BinadeDotTree n → Finset (Fin n)
  | .empty => ∅
  | .leaf i => {i}
  | .node left right => left.indices ∪ right.indices

@[simp] theorem BinadeDotTree.indices_empty {n : ℕ} :
    (BinadeDotTree.empty : BinadeDotTree n).indices = ∅ := rfl
@[simp] theorem BinadeDotTree.indices_leaf {n : ℕ} (i : Fin n) :
    (BinadeDotTree.leaf i : BinadeDotTree n).indices = {i} := rfl
@[simp] theorem BinadeDotTree.indices_node {n : ℕ} (left right : BinadeDotTree n) :
    (BinadeDotTree.node left right).indices = left.indices ∪ right.indices := rfl

/-- Disjointness invariant ensuring each leaf index in a `BinadeDotTree n` is summed once. -/
@[expose, nolint defsWithUnderscore] def BinadeDotTree.Valid {n : ℕ} : BinadeDotTree n → Prop
  | .empty => True
  | .leaf _ => True
  | .node left right => left.Valid ∧ right.Valid ∧ Disjoint left.indices right.indices

@[simp] theorem BinadeDotTree.valid_empty {n : ℕ} : (BinadeDotTree.empty : BinadeDotTree n).Valid :=
  trivial
@[simp] theorem BinadeDotTree.valid_leaf {n : ℕ} (i : Fin n) :
    (BinadeDotTree.leaf i : BinadeDotTree n).Valid := trivial
@[simp] theorem BinadeDotTree.valid_node {n : ℕ} (left right : BinadeDotTree n) :
    (BinadeDotTree.node left right).Valid ↔
      left.Valid ∧ right.Valid ∧ Disjoint left.indices right.indices := Iff.rfl

/-- Floating-point evaluation of a `BinadeDotTree n` at radix-2 precision `p` using `rnBinade p`. -/
@[expose, nolint defsWithUnderscore] noncomputable def evalBinadeDotTree {n : ℕ} (p : ℕ)
    (x y : Fin n → ℝ) : BinadeDotTree n → ℝ
  | .empty => 0
  | .leaf i => rnBinade p (x i * y i)
  | .node left right =>
      rnBinade p (evalBinadeDotTree p x y left + evalBinadeDotTree p x y right)

@[simp] theorem evalBinadeDotTree_empty {n : ℕ} (p : ℕ) (x y : Fin n → ℝ) :
    evalBinadeDotTree p x y .empty = 0 := rfl
@[simp] theorem evalBinadeDotTree_leaf {n : ℕ} (p : ℕ) (x y : Fin n → ℝ) (i : Fin n) :
    evalBinadeDotTree p x y (.leaf i) = rnBinade p (x i * y i) := rfl
@[simp] theorem evalBinadeDotTree_node {n : ℕ} (p : ℕ) (x y : Fin n → ℝ)
    (left right : BinadeDotTree n) : evalBinadeDotTree p x y (.node left right) =
      rnBinade p (evalBinadeDotTree p x y left + evalBinadeDotTree p x y right) := rfl

/-- Every evaluation tree produces a precision-`p` binary float when `1 ≤ p`. -/
theorem isBinaryFloat_evalBinadeDotTree {n : ℕ} {p : ℕ} (hp : 1 ≤ p) (x y : Fin n → ℝ) :
    ∀ t : BinadeDotTree n, IsBinaryFloat p (evalBinadeDotTree p x y t)
  | .empty => isBinaryFloat_zero p
  | .leaf i => isBinaryFloat_rnBinade hp (x i * y i)
  | .node left right =>
      isBinaryFloat_rnBinade hp (evalBinadeDotTree p x y left + evalBinadeDotTree p x y right)

private lemma evalBinadeDotTree_eq_zero_of_indices_empty {n : ℕ} (p : ℕ) (x y : Fin n → ℝ) :
    ∀ t : BinadeDotTree n, t.indices = ∅ → evalBinadeDotTree p x y t = 0
  | .empty, _ => rfl
  | .leaf _, ht => by simp at ht
  | .node l r, ht => by
      simp only [BinadeDotTree.indices_node, Finset.union_eq_empty] at ht
      simp [evalBinadeDotTree_eq_zero_of_indices_empty p x y l ht.1,
        evalBinadeDotTree_eq_zero_of_indices_empty p x y r ht.2]

/-- **Jeannerod–Rump forward error bound on `t.indices`**: for any valid binary evaluation tree
`t : BinadeDotTree n` at precision `1 ≤ p` on precision-`p` binary float vectors `x, y`,
`|evalBinadeDotTree p x y t - ∑ i ∈ t.indices, x i * y i| ≤
  t.indices.card * unitRoundoff p * ∑ i ∈ t.indices, |x i| * |y i|`. -/
theorem jeannerod_rump_binade_dot_subset_bound {n : ℕ} {p : ℕ} (hp : 1 ≤ p)
    {x y : Fin n → ℝ} (hx : ∀ i, IsBinaryFloat p (x i)) (hy : ∀ i, IsBinaryFloat p (y i)) :
    ∀ (t : BinadeDotTree n), t.Valid →
      |evalBinadeDotTree p x y t - ∑ i ∈ t.indices, x i * y i| ≤
        (t.indices.card : ℝ) * unitRoundoff p * ∑ i ∈ t.indices, |x i| * |y i|
  | .empty, _ => by simp
  | .leaf i, _ => by
      rw [evalBinadeDotTree_leaf, BinadeDotTree.indices_leaf, Finset.card_singleton, Nat.cast_one,
        one_mul, Finset.sum_singleton, Finset.sum_singleton, ← abs_mul]
      exact (isFloatRound_rnBinade p (x i * y i)).abs_sub_le
  | .node left right, ⟨hvl, hvr, hdisj⟩ => by
      have ih₁ := jeannerod_rump_binade_dot_subset_bound hp hx hy left hvl
      have ih₂ := jeannerod_rump_binade_dot_subset_bound hp hx hy right hvr
      rw [evalBinadeDotTree_node, BinadeDotTree.indices_node,
        Finset.card_union_of_disjoint hdisj, Finset.sum_union hdisj, Finset.sum_union hdisj]
      rcases left.indices.eq_empty_or_nonempty with hle | hs₁
      · rw [hle, evalBinadeDotTree_eq_zero_of_indices_empty p x y left hle, zero_add,
          Finset.card_empty, Finset.sum_empty,
          rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_evalBinadeDotTree hp x y right)]
        simpa [hle] using ih₂
      · rcases right.indices.eq_empty_or_nonempty with hre | hs₂
        · rw [hre, evalBinadeDotTree_eq_zero_of_indices_empty p x y right hre, add_zero,
            Finset.card_empty, Finset.sum_empty,
            rnBinade_eq_self_of_isBinaryFloat hp (isBinaryFloat_evalBinadeDotTree hp x y left)]
          simpa [hre] using ih₁
        · exact binade_add_step_bound hp (isBinaryFloat_evalBinadeDotTree hp x y left)
            (isBinaryFloat_evalBinadeDotTree hp x y right) (Finset.one_le_card.mpr hs₁)
            (Finset.one_le_card.mpr hs₂) (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul]))
            (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul]))
            ih₁ ih₂

/-- **Jeannerod–Rump inner-product bound `(A.16)`**: for any `1 ≤ p`,
precision-`p` binary float vectors `x y : Fin n → ℝ`, and valid tree `t` covering `Finset.univ`,
`|evalBinadeDotTree p x y t - ∑ i, x i * y i| ≤ n * unitRoundoff p * ∑ i, |x i| * |y i|`. -/
theorem jeannerod_rump_binade_dot_bound {n : ℕ} {p : ℕ} (hp : 1 ≤ p)
    {x y : Fin n → ℝ} (hx : ∀ i, IsBinaryFloat p (x i)) (hy : ∀ i, IsBinaryFloat p (y i))
    (t : BinadeDotTree n) (ht : t.Valid) (huniv : t.indices = Finset.univ) :
    |evalBinadeDotTree p x y t - ∑ i : Fin n, x i * y i| ≤
      (n : ℝ) * unitRoundoff p * ∑ i : Fin n, |x i| * |y i| := by
  have h := jeannerod_rump_binade_dot_subset_bound hp hx hy t ht
  rwa [huniv, Finset.card_univ, Fintype.card_fin] at h

/-- Sequential left-to-right floating-point summation using `rnBinade p`. -/
@[nolint defsWithUnderscore]
noncomputable def flBinadeSum (p : ℕ) : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | 1, v => v 0
  | _ + 2, v => rnBinade p (flBinadeSum p (Fin.init v) + v (Fin.last _))

/-- Sequential left-to-right floating-point inner product using `rnBinade p`. -/
@[nolint defsWithUnderscore]
noncomputable def flBinadeDot {n : ℕ} (p : ℕ) (x y : Fin n → ℝ) : ℝ :=
  flBinadeSum p (fun i ↦ rnBinade p (x i * y i))
/-- Definitional unfolding of `flBinadeDot`. -/
theorem flBinadeDot_def {n : ℕ} (p : ℕ) (x y : Fin n → ℝ) :
    flBinadeDot p x y = flBinadeSum p (fun i ↦ rnBinade p (x i * y i)) := by rfl

/-- Embed a `BinadeDotTree k` into `BinadeDotTree (k + 1)` along `Fin.castSucc`. -/
@[expose, nolint defsWithUnderscore] def mapCastSuccTree {k : ℕ} :
    BinadeDotTree k → BinadeDotTree (k + 1)
  | .empty => .empty
  | .leaf i => .leaf i.castSucc
  | .node left right => .node (mapCastSuccTree left) (mapCastSuccTree right)

private lemma indices_mapCastSuccTree {k : ℕ} :
    ∀ t : BinadeDotTree k, (mapCastSuccTree t).indices = t.indices.image Fin.castSucc
  | .empty => by simp [mapCastSuccTree]
  | .leaf i => by simp [mapCastSuccTree]
  | .node l r => by
      simp [mapCastSuccTree, indices_mapCastSuccTree l, indices_mapCastSuccTree r,
        Finset.image_union]

private lemma valid_mapCastSuccTree {k : ℕ} :
    ∀ {t : BinadeDotTree k}, t.Valid → (mapCastSuccTree t).Valid
  | .empty, _ => trivial
  | .leaf _, _ => trivial
  | .node l r, ⟨hvl, hvr, hdisj⟩ => by
      refine ⟨valid_mapCastSuccTree hvl, valid_mapCastSuccTree hvr, ?_⟩
      rw [indices_mapCastSuccTree l, indices_mapCastSuccTree r]
      refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, hj, hji⟩
      rw [Fin.castSucc_inj] at hji; subst hji; exact Finset.disjoint_left.mp hdisj hi hj

private lemma evalBinadeDotTree_mapCastSuccTree {k : ℕ} (p : ℕ) (x y : Fin (k + 1) → ℝ) :
    ∀ t : BinadeDotTree k,
      evalBinadeDotTree p x y (mapCastSuccTree t) = evalBinadeDotTree p (Fin.init x) (Fin.init y) t
  | .empty => rfl
  | .leaf _ => rfl
  | .node l r => by
      simp [mapCastSuccTree, evalBinadeDotTree_mapCastSuccTree p x y l,
        evalBinadeDotTree_mapCastSuccTree p x y r]

/-- Canonical left-associated binary evaluation tree on `Fin n`. -/
@[expose, nolint defsWithUnderscore] def seqBinadeDotTree : (n : ℕ) → BinadeDotTree n
  | 0 => .empty
  | 1 => .leaf 0
  | m + 2 =>
      BinadeDotTree.node (mapCastSuccTree (seqBinadeDotTree (m + 1))) (.leaf (Fin.last (m + 1)))

private lemma indices_seqBinadeDotTree : ∀ n : ℕ, (seqBinadeDotTree n).indices = Finset.univ
  | 0 => rfl
  | 1 => by ext i; fin_cases i; simp [seqBinadeDotTree]
  | m + 2 => by
      simp only [seqBinadeDotTree, BinadeDotTree.indices_node, indices_mapCastSuccTree,
        indices_seqBinadeDotTree (m + 1), BinadeDotTree.indices_leaf]
      ext i; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      exact Fin.lastCases (Or.inr rfl) (fun j ↦ Or.inl ⟨j, rfl⟩) i

private lemma valid_seqBinadeDotTree : ∀ n : ℕ, (seqBinadeDotTree n).Valid
  | 0 => trivial
  | 1 => trivial
  | m + 2 => by
      refine ⟨valid_mapCastSuccTree (valid_seqBinadeDotTree (m + 1)), trivial, ?_⟩
      rw [indices_mapCastSuccTree, BinadeDotTree.indices_leaf, Finset.disjoint_singleton_right,
        Finset.mem_image]
      rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi

private lemma evalBinadeDotTree_seqBinadeDotTree :
    ∀ (n p : ℕ) (x y : Fin n → ℝ), evalBinadeDotTree p x y (seqBinadeDotTree n) = flBinadeDot p x y
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | m + 2, p, x, y => by
      simp only [seqBinadeDotTree, evalBinadeDotTree_node, evalBinadeDotTree_mapCastSuccTree,
        evalBinadeDotTree_leaf, evalBinadeDotTree_seqBinadeDotTree (m + 1) p]; rfl

/-- **Jeannerod–Rump inner-product bound for sequential evaluation (`flBinadeDot`)**. -/
theorem jeannerod_rump_seq_binade_dot_bound {n : ℕ} {p : ℕ} (hp : 1 ≤ p)
    {x y : Fin n → ℝ} (hx : ∀ i, IsBinaryFloat p (x i)) (hy : ∀ i, IsBinaryFloat p (y i)) :
    |flBinadeDot p x y - ∑ i : Fin n, x i * y i| ≤
      (n : ℝ) * unitRoundoff p * ∑ i : Fin n, |x i| * |y i| := by
  rw [← evalBinadeDotTree_seqBinadeDotTree]
  exact jeannerod_rump_binade_dot_bound hp hx hy (seqBinadeDotTree n)
    (valid_seqBinadeDotTree n) (indices_seqBinadeDotTree n)

private lemma flBinadeSum_eq_flSum :
    ∀ {n : ℕ} (p : ℕ) (v : Fin n → ℝ),
      ∃ η : Fin n → ℝ, (∀ i, |η i| ≤ unitRoundoff p) ∧ flBinadeSum p v = flSum v η
  | 0, _, v => ⟨0, fun i ↦ Fin.elim0 i, (flSum_zero v 0).symm⟩
  | 1, p, v => ⟨0, fun _ ↦ by simpa using (unitRoundoff_pos p).le, (flSum_one v 0).symm⟩
  | m + 2, p, v => by
      obtain ⟨η₀, hη₀, heq₀⟩ := flBinadeSum_eq_flSum p (Fin.init v)
      obtain ⟨δ_last, hδ_last, heq_last⟩ := (isFloatRound_iff _ _ _).mp
        (isFloatRound_rnBinade p (flBinadeSum p (Fin.init v) + v (Fin.last (m + 1))))
      refine ⟨Fin.snoc η₀ δ_last,
        fun i ↦ Fin.lastCases (by simpa using hδ_last) (fun j ↦ by simpa using hη₀ j) i, ?_⟩
      rw [flBinadeSum, heq_last, heq₀, flSum_succ_succ, Fin.init_snoc, Fin.snoc_last]

/-- **Bridge to `FloatingPoint.flDot`**: `flBinadeDot p x y` equals `flDot x y δ η` for product
and addition perturbations bounded by `unitRoundoff p`. -/
theorem flBinadeDot_eq_flDot {n : ℕ} (p : ℕ) (x y : Fin n → ℝ) :
    ∃ δ η : Fin n → ℝ, (∀ i, |δ i| ≤ unitRoundoff p) ∧ (∀ i, |η i| ≤ unitRoundoff p) ∧
      flBinadeDot p x y = flDot x y δ η := by
  choose δ hδ hprod_eq using fun i : Fin n ↦
    (isFloatRound_iff _ _ _).mp (isFloatRound_rnBinade p (x i * y i))
  obtain ⟨η, hη, hsum_eq⟩ := flBinadeSum_eq_flSum p (fun i ↦ rnBinade p (x i * y i))
  refine ⟨δ, η, hδ, hη, ?_⟩
  rw [flBinadeDot_def, hsum_eq, flDot_def]; congr 1; ext i; exact hprod_eq i

/-- **Higham's `((1 + u)^n - 1)` error bound on `flBinadeDot`** via `abs_dot_sub_flDot_le_mul`. -/
theorem flBinadeDot_higham_bound {n : ℕ} (p : ℕ) (x y : Fin n → ℝ) :
    |flBinadeDot p x y - ∑ i : Fin n, x i * y i| ≤
      ((1 + unitRoundoff p) ^ n - 1) * ∑ i : Fin n, |x i| * |y i| := by
  obtain ⟨δ, η, hδ, hη, heq⟩ := flBinadeDot_eq_flDot p x y
  rw [heq, abs_sub_comm]; exact abs_dot_sub_flDot_le_mul x y δ η (unitRoundoff_pos p).le hδ hη

end JeannerodRump

end Papers.arxiv_2511_12855
