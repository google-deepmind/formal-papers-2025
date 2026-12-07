module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Vanessa Jelmyer, "The
   Two-Step Property and the Mathematics of Musical Scale Size", arXiv:2512.09956 (v2),
   https://arxiv.org/abs/2512.09956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09956.LogTwoThree

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Step Structure of Convergent Pythagorean Scales

This module formalizes the step-ratio structure of the $b_i$-note Pythagorean scale $P_{b_i}$
from Clader's 2018 theorem (`Theorem \ref{thm:old}` in `2StepProperty.tex`) and proves that
$P_{b_i}$ has the $2$-step property for every $i \ge 2$:

- **Type A** ($i \ge 1$ odd): every step ratio in $P_{b_i}$ belongs to $\{I_i, J_i\}$.
- **Type B** ($i \ge 2$ even): every step ratio in $P_{b_i}$ belongs to $\{I_i^{-1}, J_i^{-1}\}$.
- **Two-step property** ($i \ge 2$): $P_{b_i}$ has the $2$-step property
  (`convergent_hasTwoStepProperty`).
- **Deletion filtering** ($1 \le n \le m$): $P_n$ is obtained from $P_m$ by deleting the notes
  $3^b / 2^a$ with $n \le b < m$ (`pythagoreanScale_eq_filter`).

## Main declarations

- `Papers.arxiv_2512_09956.ScaleBlockType`, `Papers.arxiv_2512_09956.scaleBlockType`:
  classification of $P_{b_i}$ into Type A ($i$ odd) or Type B ($i$ even).
- `Papers.arxiv_2512_09956.scaleNoteOfExp`: the canonical note
  $3^b / 2^{\lfloor b \log_2 3 \rfloor} \in [1, 2]$ for exponent $b \ge 0$.
- `Papers.arxiv_2512_09956.pythagoreanScale_eq_of_pairwise_lt`: uniqueness of a strictly
  increasing list representing `pythagoreanScaleFinset n`.
- `Papers.arxiv_2512_09956.pythagoreanScale_convDen_eq`: explicit step-sequence representation
  of $P_{b_i}$ for all $i \ge 1$.
- `Papers.arxiv_2512_09956.convergent_step_values`: every step ratio in $P_{b_i}$ lies in
  $\{I_i, J_i\}$ (odd $i$) or $\{I_i^{-1}, J_i^{-1}\}$ (even $i$).
- `Papers.arxiv_2512_09956.convergent_hasTwoStepProperty`: $P_{b_i}$ has the $2$-step
  property for all $i \ge 2$.
- `Papers.arxiv_2512_09956.pythagoreanScale_eq_filter`: $P_n$ as a filtered sublist of $P_m$.

## Source correspondence

- `2StepProperty.tex` (Section 2.2, Theorem `\ref{thm:old}`,
  lines 238–250).

## Formalization notes

- Theorem `\ref{thm:old}` in `2StepProperty.tex` (line 244) states that $P_{b_i}$ has the
  $2$-step property for all $i \ge 1$; at $i = 1$, $b_1 = 1$ and $P_1 = \{1, 2\}$ has $1$
  distinct step ratio rather than $2$ (`not_hasTwoStepProperty_one`), while for all $i \ge 2$
  the $2$-step property holds (`convergent_hasTwoStepProperty`). See
  `Papers/arxiv_2512_09956/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2512_09956

/-! ### Canonical note indexing and uniqueness of sorted scales -/

/-- The unique note $3^b / 2^{\lfloor b \log_2(3) \rfloor} \in [1, 2]$ with $3$-exponent `b`
(giving `1` at `b = 0`). -/
noncomputable def scaleNoteOfExp (b : ℕ) : ℚ :=
  pythagoreanNote b (pythagoreanExponent b)

/-- Definitional equality for `scaleNoteOfExp`. -/
theorem scaleNoteOfExp_def (b : ℕ) :
    scaleNoteOfExp b = pythagoreanNote b (pythagoreanExponent b) := rfl

/-- At `b = 0`, `scaleNoteOfExp 0 = 1`. -/
@[simp]
theorem scaleNoteOfExp_zero : scaleNoteOfExp 0 = 1 := by
  rw [scaleNoteOfExp_def, pythagoreanExponent_zero, pythagoreanNote_zero_zero]

/-- For every `b < n`, `scaleNoteOfExp b` lies in `pythagoreanScaleFinset n`. -/
theorem scaleNoteOfExp_mem_finset {b n : ℕ} (hb : b < n) :
    scaleNoteOfExp b ∈ pythagoreanScaleFinset n := by
  rw [mem_pythagoreanScaleFinset_iff]
  rcases Nat.eq_zero_or_pos b with rfl | hb1
  · exact ⟨0, 0, hb, by simp [scaleNoteOfExp_zero]⟩
  · obtain ⟨h1, h2⟩ := (pythagoreanNote_mem_Icc_iff hb1 (pythagoreanExponent b)).mpr rfl
    exact ⟨b, pythagoreanExponent b, hb, h1, h2, rfl⟩

/-- `scaleNoteOfExp` is injective. -/
theorem scaleNoteOfExp_injective : Function.Injective scaleNoteOfExp := by
  intro b₁ b₂ h
  exact (pythagoreanNote_inj h).1

/-- Any strictly increasing list of length `n + 1` whose elements all belong to
`pythagoreanScaleFinset n` coincides with `pythagoreanScale n`. -/
theorem pythagoreanScale_eq_of_pairwise_lt {n : ℕ} (hn : 1 ≤ n) {L : List ℚ}
    (hpair : L.Pairwise (· < ·)) (hlen : L.length = n + 1)
    (hmem : ∀ q ∈ L, q ∈ pythagoreanScaleFinset n) :
    pythagoreanScale n = L := by
  have hnodup : L.Nodup := hpair.imp (fun h ↦ h.ne)
  have hsub : L.toFinset ⊆ pythagoreanScaleFinset n := by
    intro q hq
    exact hmem q (List.mem_toFinset.mp hq)
  have hcard : L.toFinset.card = (pythagoreanScaleFinset n).card := by
    rw [List.toFinset_card_of_nodup hnodup, hlen, card_pythagoreanScaleFinset hn]
  have heq_finset : pythagoreanScaleFinset n = L.toFinset :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hperm : (pythagoreanScale n).Perm L := by
    rw [List.perm_ext_iff_of_nodup (nodup_pythagoreanScale n) hnodup]
    intro q
    rw [mem_pythagoreanScale, heq_finset, List.mem_toFinset]
  exact hperm.eq_of_pairwise'
    ((pairwise_lt_pythagoreanScale n).imp (fun h ↦ h.le))
    (hpair.imp (fun h ↦ h.le))

/-! ### Alternating sign of convergent errors and positivity of step logarithms -/

private lemma convergent_pos_of_pos {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    0 < (x.convergent m : ℝ) := by
  induction m generalizing x with
  | zero =>
    rw [Real.convergent_zero, Rat.cast_intCast]
    have h1 : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
    have h1R : (1 : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h1
    linarith
  | succ m ih =>
    rw [Real.convergent_succ]
    push_cast
    have hfl : (1 : ℝ) ≤ (⌊x⌋ : ℝ) := by
      exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hx)
    rcases eq_or_ne (Int.fract x) 0 with hfr | hfr
    · rw [hfr, inv_zero, Real.convergent_of_zero, Rat.cast_zero, inv_zero, add_zero]
      linarith
    · have hne_fl : x ≠ (⌊x⌋ : ℝ) := fun heq ↦ hfr (sub_eq_zero.mpr heq)
      have hy : 1 ≤ (Int.fract x)⁻¹ :=
        (one_le_inv₀ (Int.fract_pos.mpr hne_fl)).mpr (Int.fract_lt_one x).le
      have hrec : 0 < ((Int.fract x)⁻¹.convergent m : ℝ) := ih hy
      have hinv : 0 < ((Int.fract x)⁻¹.convergent m : ℝ)⁻¹ := inv_pos.mpr hrec
      linarith

private lemma convergent_alternating_of_irrational {x : ℝ} (hx_irr : Irrational x) (hx1 : 1 ≤ x)
    (m : ℕ) :
    (Even m → (x.convergent m : ℝ) < x) ∧ (Odd m → x < (x.convergent m : ℝ)) := by
  induction m generalizing x with
  | zero =>
    refine ⟨fun _ ↦ ?_, fun hodd ↦ absurd hodd (by decide)⟩
    rw [Real.convergent_zero, Rat.cast_intCast]
    exact lt_of_le_of_ne (Int.floor_le x) (hx_irr.ne_int ⌊x⌋).symm
  | succ m ih =>
    have hne_fl : x ≠ (⌊x⌋ : ℝ) := hx_irr.ne_int ⌊x⌋
    have hfr_pos : 0 < Int.fract x := Int.fract_pos.mpr hne_fl
    have hy1 : 1 ≤ (Int.fract x)⁻¹ :=
      (one_le_inv₀ hfr_pos).mpr (Int.fract_lt_one x).le
    have hy_irr : Irrational (Int.fract x)⁻¹ :=
      Irrational.inv (Irrational.sub_intCast hx_irr ⌊x⌋)
    obtain ⟨ih_even, ih_odd⟩ := ih hy_irr hy1
    have hconv_pos : 0 < ((Int.fract x)⁻¹.convergent m : ℝ) := convergent_pos_of_pos hy1 m
    constructor
    · intro heven
      have hodd : Odd m := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      have hy_lt : (Int.fract x)⁻¹ < ((Int.fract x)⁻¹.convergent m : ℝ) := ih_odd hodd
      have hinv_lt : ((Int.fract x)⁻¹.convergent m : ℝ)⁻¹ < Int.fract x := by
        simpa using inv_strictAnti₀ (inv_pos.mpr hfr_pos) hy_lt
      rw [Real.convergent_succ]
      push_cast
      linarith [Int.self_sub_floor x]
    · intro hodd
      have heven : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      have hlt_y : ((Int.fract x)⁻¹.convergent m : ℝ) < (Int.fract x)⁻¹ := ih_even heven
      have hlt_inv : Int.fract x < ((Int.fract x)⁻¹.convergent m : ℝ)⁻¹ := by
        simpa using inv_strictAnti₀ hconv_pos hlt_y
      rw [Real.convergent_succ]
      push_cast
      linarith [Int.self_sub_floor x]

/-- Sign alternation of the convergent linear-form error `b_m * log₂(3) - a_m`: positive for
even `m`, negative for odd `m`. -/
theorem convergent_error_sign (m : ℕ) :
    (Even m → 0 < (convDen m : ℝ) * log2Three - (convNum m : ℝ)) ∧
    (Odd m → (convDen m : ℝ) * log2Three - (convNum m : ℝ) < 0) := by
  have hx1 : 1 ≤ log2Three := by
    linarith [div_lt_log2Three_of_pow_lt (p := 84) (q := 53) (by norm_num) (by norm_num)]
  obtain ⟨heven, hodd⟩ := convergent_alternating_of_irrational irrational_logb_two_three hx1 m
  have hb_pos : (0 : ℝ) < (convDen m : ℝ) := by exact_mod_cast convDen_pos m
  have hcast : (((Real.logb 2 3).convergent m : ℚ) : ℝ) = (convNum m : ℝ) / (convDen m : ℝ) := by
    change ((log2Three.convergent m : ℚ) : ℝ) = _
    rw [← Rat.num_div_den (log2Three.convergent m)]
    push_cast
    rfl
  constructor
  · intro hm
    have h1 := heven hm
    rw [hcast, div_lt_iff₀ hb_pos] at h1
    change _ < log2Three * (convDen m : ℝ) at h1
    linarith
  · intro hm
    have h1 := hodd hm
    rw [hcast, lt_div_iff₀ hb_pos] at h1
    change log2Three * (convDen m : ℝ) < _ at h1
    linarith

/-- For odd `i ≥ 1`, both `stepI i` and `stepJ i` exceed `1`; for even `i ≥ 2`, both
`(stepI i)⁻¹` and `(stepJ i)⁻¹` exceed `1`. -/
theorem step_gt_one_of_parity {i : ℕ} (hi : 1 ≤ i) :
    (Odd i → 1 < stepI i ∧ 1 < stepJ i) ∧
    (Even i → 1 < (stepI i)⁻¹ ∧ 1 < (stepJ i)⁻¹) := by
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  have hlogI := logb_two_stepI i
  have hlogJ := logb_two_stepJ i
  have hlog_pos_iff : ∀ q : ℚ, 0 < q → (1 < q ↔ 0 < Real.logb 2 (q : ℝ)) := by
    intro q hq
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have h1 : (1 : ℚ) < q ↔ (1 : ℝ) < (q : ℝ) := by exact_mod_cast Iff.rfl
    rw [h1, ← Real.logb_lt_logb_iff h2gt1 zero_lt_one hqR, Real.logb_one]
  constructor
  · intro hodd
    have heven_pred : Even (i - 1) := by
      rcases Nat.exists_eq_add_of_le hi with ⟨m, rfl⟩
      rw [Nat.add_comm 1 m, Nat.add_sub_cancel] at *
      exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
    have hI_log : 0 < Real.logb 2 (stepI i : ℝ) := by
      rw [hlogI]
      exact (convergent_error_sign (i - 1)).1 heven_pred
    have hJ_log : 0 < Real.logb 2 (stepJ i : ℝ) := by
      have hi_err : (convDen i : ℝ) * log2Three - (convNum i : ℝ) < 0 :=
        (convergent_error_sign i).2 hodd
      linarith
    exact ⟨(hlog_pos_iff _ (stepI_pos i)).mpr hI_log,
      (hlog_pos_iff _ (stepJ_pos i)).mpr hJ_log⟩
  · intro heven
    have hodd_pred : Odd (i - 1) := by
      rcases Nat.exists_eq_add_of_le hi with ⟨m, rfl⟩
      rw [Nat.add_comm 1 m, Nat.add_sub_cancel] at *
      exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
    have hI_log : Real.logb 2 (stepI i : ℝ) < 0 := by
      rw [hlogI]
      exact (convergent_error_sign (i - 1)).2 hodd_pred
    have hJ_log : Real.logb 2 (stepJ i : ℝ) < 0 := by
      have hi_err : 0 < (convDen i : ℝ) * log2Three - (convNum i : ℝ) :=
        (convergent_error_sign i).1 heven
      linarith
    have hI_inv : 0 < Real.logb 2 (((stepI i)⁻¹ : ℚ) : ℝ) := by
      rw [Rat.cast_inv, Real.logb_inv]
      linarith
    have hJ_inv : 0 < Real.logb 2 (((stepJ i)⁻¹ : ℚ) : ℝ) := by
      rw [Rat.cast_inv, Real.logb_inv]
      linarith
    exact ⟨(hlog_pos_iff _ (inv_pos.mpr (stepI_pos i))).mpr hI_inv,
      (hlog_pos_iff _ (inv_pos.mpr (stepJ_pos i))).mpr hJ_inv⟩

/-- For every `i : ℕ`, the convergent step ratios `stepI i` and `stepJ i` are distinct. -/
theorem stepI_ne_stepJ (i : ℕ) : stepI i ≠ stepJ i := by
  intro heq
  have hlog : Real.logb 2 (stepI i : ℝ) = Real.logb 2 (stepJ i : ℝ) :=
    congrArg (fun q : ℚ ↦ Real.logb 2 (q : ℝ)) heq
  rw [logb_two_stepI, logb_two_stepJ] at hlog
  have hmul : (convDen i : ℝ) * log2Three = (convNum i : ℝ) := by linarith
  have hden_ne : (convDen i : ℝ) ≠ 0 := by exact_mod_cast (convDen_pos i).ne'
  have hrat : log2Three = (((convNum i : ℚ) / (convDen i : ℚ) : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, eq_div_iff hden_ne, mul_comm]
    exact hmul
  exact irrational_logb_two_three.ne_rat _ hrat

/-- Octave-normalized bounds and exact exponents for the next note $b_m$ after $P_{b_m}$
(`Remark \ref{rmk:whyCF}`, lines 407–418 of `2StepProperty.tex`):
- for even $m \ge 2$, $3^{b_m} > 2^{a_m}$ and $1 < 3^{b_m} / 2^{a_m} < 2$ with
  `pythagoreanExponent (convDen m) = convNum m`;
- for odd $m \ge 1$, $3^{b_m} < 2^{a_m}$ and $1 < 3^{b_m} / 2^{a_m - 1} < 2$ with
  `pythagoreanExponent (convDen m) = convNum m - 1`. -/
theorem convergent_nextNote_bounds (m : ℕ) :
    (Even m → 2 ≤ m →
      pythagoreanExponent (convDen m) = convNum m ∧
      1 < pythagoreanNote (convDen m) (convNum m) ∧
      pythagoreanNote (convDen m) (convNum m) < 2) ∧
    (Odd m →
      pythagoreanExponent (convDen m) = convNum m - 1 ∧
      1 < pythagoreanNote (convDen m) (convNum m - 1) ∧
      pythagoreanNote (convDen m) (convNum m - 1) < 2) := by
  have hx1 : 1 ≤ log2Three := by
    linarith [div_lt_log2Three_of_pow_lt (p := 84) (q := 53) (by norm_num) (by norm_num)]
  have hb_pos : (0 : ℝ) < (convDen m : ℝ) := by exact_mod_cast convDen_pos m
  have hb1_pos : (0 : ℝ) < (convDen (m + 1) : ℝ) := by exact_mod_cast convDen_pos (m + 1)
  have hcast1 :
      (((Real.logb 2 3).convergent (m + 1) : ℚ) : ℝ) =
        (convNum (m + 1) : ℝ) / (convDen (m + 1) : ℝ) := by
    change ((log2Three.convergent (m + 1) : ℚ) : ℝ) = _
    rw [← Rat.num_div_den (log2Three.convergent (m + 1))]
    push_cast
    rfl
  have hdetR :
      (convNum m : ℝ) * (convDen (m + 1) : ℝ) - (convDen m : ℝ) * (convNum (m + 1) : ℝ) =
        (-1 : ℝ) ^ (m + 1) := by
    exact_mod_cast convDet m
  have hstrict_of_exp : ∀ a : ℤ, pythagoreanExponent (convDen m) = a →
      1 < pythagoreanNote (convDen m) a ∧ pythagoreanNote (convDen m) a < 2 := by
    intro a ha
    obtain ⟨h1, h2⟩ := (pythagoreanNote_mem_Icc_iff (convDen_pos m) a).mpr ha.symm
    have hne1 : pythagoreanNote (convDen m) a ≠ 1 := by
      intro heq
      rw [← pythagoreanNote_zero_zero] at heq
      exact (convDen_pos m).ne' (pythagoreanNote_inj heq).1
    have hne2 : pythagoreanNote (convDen m) a ≠ 2 := by
      intro heq
      rw [← pythagoreanNote_zero_neg_one] at heq
      exact (convDen_pos m).ne' (pythagoreanNote_inj heq).1
    exact ⟨lt_of_le_of_ne h1 hne1.symm, lt_of_le_of_ne h2 hne2⟩
  constructor
  · intro hm hm2
    have hodd1 : Odd (m + 1) := hm.add_one
    have hb1_gt1 : (1 : ℝ) < (convDen (m + 1) : ℝ) := by
      have hle := le_convDen (m + 1)
      exact_mod_cast (by omega : 1 < convDen (m + 1))
    have halt := (convergent_alternating_of_irrational irrational_logb_two_three hx1 (m + 1)).2
      hodd1
    rw [hcast1, lt_div_iff₀ hb1_pos] at halt
    change log2Three * (convDen (m + 1) : ℝ) < (convNum (m + 1) : ℝ) at halt
    have hmul_lt :
        ((convDen m : ℝ) * log2Three) * (convDen (m + 1) : ℝ) <
          (convDen m : ℝ) * (convNum (m + 1) : ℝ) := by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left halt hb_pos
    have hneg1 : (-1 : ℝ) ^ (m + 1) = -1 := hodd1.neg_one_pow
    have hupper_mul :
        ((convDen m : ℝ) * log2Three) * (convDen (m + 1) : ℝ) <
          ((convNum m : ℝ) + 1) * (convDen (m + 1) : ℝ) := by
      linarith
    have hupper : (convDen m : ℝ) * log2Three < (convNum m : ℝ) + 1 :=
      lt_of_mul_lt_mul_right hupper_mul hb1_pos.le
    have hlower : (convNum m : ℝ) ≤ (convDen m : ℝ) * log2Three := by
      linarith [(convergent_error_sign m).1 hm]
    have hexp : pythagoreanExponent (convDen m) = convNum m := by
      rw [pythagoreanExponent_def, ← log2Three_def, Int.floor_eq_iff]
      exact ⟨hlower, hupper⟩
    exact ⟨hexp, hstrict_of_exp (convNum m) hexp⟩
  · intro hm
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact absurd hm (by decide))
    have hb1_gt1 : (1 : ℝ) < (convDen (m + 1) : ℝ) := by
      have hle := le_convDen (m + 1)
      exact_mod_cast (by omega : 1 < convDen (m + 1))
    have heven1 : Even (m + 1) := hm.add_one
    have halt := (convergent_alternating_of_irrational irrational_logb_two_three hx1 (m + 1)).1
      heven1
    rw [hcast1, div_lt_iff₀ hb1_pos] at halt
    change (convNum (m + 1) : ℝ) < log2Three * (convDen (m + 1) : ℝ) at halt
    have hmul_lt :
        (convDen m : ℝ) * (convNum (m + 1) : ℝ) <
          ((convDen m : ℝ) * log2Three) * (convDen (m + 1) : ℝ) := by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left halt hb_pos
    have hpos1 : (-1 : ℝ) ^ (m + 1) = 1 := heven1.neg_one_pow
    have hlower_mul :
        (((convNum m - 1 : ℤ) : ℝ)) * (convDen (m + 1) : ℝ) <
          ((convDen m : ℝ) * log2Three) * (convDen (m + 1) : ℝ) := by
      push_cast
      linarith
    have hlower : ((convNum m - 1 : ℤ) : ℝ) ≤ (convDen m : ℝ) * log2Three :=
      (lt_of_mul_lt_mul_right hlower_mul hb1_pos.le).le
    have hupper : (convDen m : ℝ) * log2Three < ((convNum m - 1 : ℤ) : ℝ) + 1 := by
      push_cast
      linarith [(convergent_error_sign m).2 hm]
    have hexp : pythagoreanExponent (convDen m) = convNum m - 1 := by
      rw [pythagoreanExponent_def, ← log2Three_def, Int.floor_eq_iff]
      exact ⟨hlower, hupper⟩
    exact ⟨hexp, hstrict_of_exp (convNum m - 1) hexp⟩

/-! ### Step-sequence reconstruction and block types -/

/-- The two block types in Clader's convergent Pythagorean scale theorem (`Theorem \ref{thm:old}`):
- `typeA`: each of the $b_{i-1}$ blocks consists of $k_i$ or $k_i - 1$ steps of size $I_i$
  followed by one step of size $J_i$;
- `typeB`: each of the $b_{i-1}$ blocks consists of one step of size $J_i^{-1}$ followed by
  $k_i$ or $k_i - 1$ steps of size $I_i^{-1}$. -/
inductive ScaleBlockType
  | typeA
  | typeB
  deriving DecidableEq, Repr

/-- The block type (`typeA` for odd `i`, `typeB` for even `i`) of the $b_i$-note Pythagorean
scale. -/
def scaleBlockType (i : ℕ) : ScaleBlockType :=
  if Odd i then .typeA else .typeB

/-- For odd `i`, `scaleBlockType i = .typeA`. -/
@[simp]
theorem scaleBlockType_of_odd {i : ℕ} (h : Odd i) : scaleBlockType i = .typeA := by
  simp [scaleBlockType, h]

/-- For even `i`, `scaleBlockType i = .typeB`. -/
@[simp]
theorem scaleBlockType_of_even {i : ℕ} (h : Even i) : scaleBlockType i = .typeB := by
  simp [scaleBlockType, Nat.not_odd_iff_even.mpr h]

/-- `scaleBlockType i = .typeA` if and only if `i` is odd. -/
theorem scaleBlockType_eq_typeA_iff (i : ℕ) : scaleBlockType i = .typeA ↔ Odd i := by
  by_cases h : Odd i
  · simp [h]
  · simp [scaleBlockType, h]

/-- `scaleBlockType i = .typeB` if and only if `i` is even. -/
theorem scaleBlockType_eq_typeB_iff (i : ℕ) : scaleBlockType i = .typeB ↔ Even i := by
  by_cases h : Even i
  · simp [h]
  · have hodd : Odd i := Nat.not_even_iff_odd.mp h
    simp [h, hodd]

/-- Reconstruct a list of notes from a starting note `q₀` and a list of successive step ratios. -/
def notesFromSteps (q₀ : ℚ) : List ℚ → List ℚ
  | [] => [q₀]
  | r :: rs => q₀ :: notesFromSteps (q₀ * r) rs

/-- Base case `notesFromSteps q₀ [] = [q₀]`. -/
@[simp]
theorem notesFromSteps_nil (q₀ : ℚ) : notesFromSteps q₀ [] = [q₀] := rfl

/-- Cons step `notesFromSteps q₀ (r :: rs) = q₀ :: notesFromSteps (q₀ * r) rs`. -/
@[simp]
theorem notesFromSteps_cons (q₀ r : ℚ) (rs : List ℚ) :
    notesFromSteps q₀ (r :: rs) = q₀ :: notesFromSteps (q₀ * r) rs := rfl

/-- `notesFromSteps q₀ rs` is never empty. -/
theorem notesFromSteps_ne_nil (q₀ : ℚ) (rs : List ℚ) : notesFromSteps q₀ rs ≠ [] := by
  cases rs <;> simp

/-- Length of `notesFromSteps q₀ rs` is `rs.length + 1`. -/
@[simp]
theorem length_notesFromSteps (q₀ : ℚ) (rs : List ℚ) :
    (notesFromSteps q₀ rs).length = rs.length + 1 := by
  induction rs generalizing q₀ with
  | nil => rfl
  | cons r rs ih => simp [notesFromSteps, ih]

/-- Head of `notesFromSteps q₀ rs` is `q₀`. -/
@[simp]
theorem head_notesFromSteps (q₀ : ℚ) (rs : List ℚ) :
    (notesFromSteps q₀ rs).head (by cases rs <;> simp [notesFromSteps]) = q₀ := by
  cases rs <;> rfl

/-- Last element of `notesFromSteps q₀ rs` is `q₀ * rs.prod`. -/
theorem getLast_notesFromSteps (q₀ : ℚ) (rs : List ℚ) :
    (notesFromSteps q₀ rs).getLast (by cases rs <;> simp [notesFromSteps]) = q₀ * rs.prod := by
  induction rs generalizing q₀ with
  | nil => simp [notesFromSteps]
  | cons r rs ih =>
    cases rs with
    | nil => simp [notesFromSteps]
    | cons r₂ rs₂ =>
      change (notesFromSteps (q₀ * r) (r₂ :: rs₂)).getLast
        (by simp [notesFromSteps]) = q₀ * (r * (r₂ :: rs₂).prod)
      rw [ih (q₀ * r), mul_assoc]

/-- `stepRatios (notesFromSteps q₀ rs) = rs` whenever `q₀ ≠ 0` and every step ratio is nonzero. -/
theorem stepRatios_notesFromSteps {q₀ : ℚ} (hq₀ : q₀ ≠ 0) {rs : List ℚ}
    (hrs : ∀ r ∈ rs, r ≠ 0) :
    stepRatios (notesFromSteps q₀ rs) = rs := by
  induction rs generalizing q₀ with
  | nil => rfl
  | cons r rs ih =>
    have hr : r ≠ 0 := hrs r (List.mem_cons_self ..)
    cases rs with
    | nil =>
      simp [notesFromSteps, mul_div_cancel_left₀ _ hq₀]
    | cons r₂ rs₂ =>
      simp only [notesFromSteps, stepRatios_cons_cons, mul_div_cancel_left₀ _ hq₀,
        List.cons.injEq, true_and]
      exact ih (mul_ne_zero hq₀ hr) (fun x hx ↦ hrs x (List.mem_cons_of_mem r hx))

/-- `notesFromSteps q₀ rs` is strictly increasing whenever `0 < q₀` and every step ratio exceeds
`1`. -/
theorem pairwise_lt_notesFromSteps {q₀ : ℚ} (hq₀ : 0 < q₀) {rs : List ℚ}
    (hrs : ∀ r ∈ rs, 1 < r) :
    (notesFromSteps q₀ rs).Pairwise (· < ·) := by
  induction rs generalizing q₀ with
  | nil => simp [notesFromSteps]
  | cons r rs ih =>
    have hr : 1 < r := hrs r (List.mem_cons_self ..)
    have hq₁ : q₀ < q₀ * r := lt_mul_of_one_lt_right hq₀ hr
    have htail := ih (mul_pos hq₀ (zero_lt_one.trans hr))
      (fun x hx ↦ hrs x (List.mem_cons_of_mem r hx))
    simp only [notesFromSteps, List.pairwise_cons]
    refine ⟨fun y hy ↦ ?_, htail⟩
    cases rs with
    | nil =>
      simp only [notesFromSteps, List.mem_singleton] at hy
      rwa [hy]
    | cons r₂ rs₂ =>
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hq₁
      · exact hq₁.trans (List.rel_of_pairwise_cons htail hy')

/-- All elements of `notesFromSteps q₀ rs` lie in `[q₀, q₀ * rs.prod]` when `0 < q₀` and every
step ratio exceeds `1`. -/
theorem mem_notesFromSteps_Icc {q₀ : ℚ} (hq₀ : 0 < q₀) {rs : List ℚ}
    (hrs : ∀ r ∈ rs, 1 < r) {q : ℚ} (hq : q ∈ notesFromSteps q₀ rs) :
    q₀ ≤ q ∧ q ≤ q₀ * rs.prod := by
  induction rs generalizing q₀ with
  | nil =>
    simp only [notesFromSteps, List.mem_singleton] at hq
    subst hq
    simp
  | cons r rs ih =>
    have hr : 1 < r := hrs r (List.mem_cons_self ..)
    have hprod_ge : 1 ≤ rs.prod :=
      List.one_le_prod (fun x hx ↦ (hrs x (List.mem_cons_of_mem r hx)).le)
    simp only [notesFromSteps, List.mem_cons] at hq
    rcases hq with rfl | hq'
    · refine ⟨le_rfl, ?_⟩
      rw [List.prod_cons]
      exact le_mul_of_one_le_right hq₀.le
        (one_le_mul_of_one_le_of_one_le hr.le hprod_ge)
    · obtain ⟨h1, h2⟩ := ih (mul_pos hq₀ (zero_lt_one.trans hr))
        (fun x hx ↦ hrs x (List.mem_cons_of_mem r hx)) hq'
      refine ⟨(le_mul_of_one_le_right hq₀.le hr.le).trans h1, ?_⟩
      rwa [List.prod_cons, ← mul_assoc]

/-! ### Orbit generation and step values of $P_{b_i}$ -/

/-- Coprimality of consecutive convergent denominators `b_{i-1}` and `b_i`. -/
theorem coprime_convDen_pred (i : ℕ) :
    Nat.Coprime (convDen (i - 1)) (convDen i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [convNum_convDen_zero_one.2.1]
  · have hdet := convDet (i - 1)
    have hidx : i - 1 + 1 = i := Nat.sub_add_cancel hi
    rw [hidx] at hdet
    have hcop : IsCoprime ((convDen (i - 1) : ℕ) : ℤ) ((convDen i : ℕ) : ℤ) := by
      set u : ℤ := (-1 : ℤ) ^ i
      have hu : u * u = 1 := by rw [← mul_pow]; simp
      refine ⟨-convNum i * u, convNum (i - 1) * u, ?_⟩
      linear_combination u * hdet + hu
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast,
      Int.natAbs_natCast] at hcop
    exact hcop

private lemma convDen_pred_le {i : ℕ} (hi : 1 ≤ i) : convDen (i - 1) ≤ convDen i := by
  rcases eq_or_lt_of_le hi with rfl | hgt
  · simp [convNum_convDen_zero_one.2.1, convNum_convDen_zero_one.2.2.2]
  · have hlt := convDen_lt_succ (i := i - 1) (by omega)
    rw [Nat.sub_add_cancel hi] at hlt
    exact hlt.le

/-- The sequence of `3`-exponents `β_t` (`0 ≤ t < b_i`) generated by stepping through $P_{b_i}$
in increasing order: `(t * b_{i-1}) % b_i` for odd `i` (Type A) and
`(t * (b_i - b_{i-1})) % b_i` for even `i` (Type B). -/
noncomputable def orbitExp (i t : ℕ) : ℕ :=
  if Odd i then
    (t * convDen (i - 1)) % convDen i
  else
    (t * (convDen i - convDen (i - 1))) % convDen i

/-- Definitional equality for `orbitExp`. -/
theorem orbitExp_def (i t : ℕ) :
    orbitExp i t =
      if Odd i then
        (t * convDen (i - 1)) % convDen i
      else
        (t * (convDen i - convDen (i - 1))) % convDen i := rfl

/-- The `t`-th step ratio (`0 ≤ t < b_i`) in the sorted scale $P_{b_i}$. -/
noncomputable def orbitStep (i t : ℕ) : ℚ :=
  if Odd i then
    if orbitExp i t < convDen i - convDen (i - 1) then stepI i else stepJ i
  else
    if orbitExp i t < convDen (i - 1) then (stepJ i)⁻¹ else (stepI i)⁻¹

/-- Definitional equality for `orbitStep`. -/
theorem orbitStep_def (i t : ℕ) :
    orbitStep i t =
      if Odd i then
        if orbitExp i t < convDen i - convDen (i - 1) then stepI i else stepJ i
      else
        if orbitExp i t < convDen (i - 1) then (stepJ i)⁻¹ else (stepI i)⁻¹ := rfl

/-- The list of `b_i` consecutive step ratios of $P_{b_i}$ for `i ≥ 1`. -/
noncomputable def convergentStepList (i : ℕ) : List ℚ :=
  (List.range (convDen i)).map (orbitStep i)

/-- Definitional equality for `convergentStepList`. -/
theorem convergentStepList_def (i : ℕ) :
    convergentStepList i = (List.range (convDen i)).map (orbitStep i) := rfl

/-- Strict upper bound `orbitExp i t < b_i`. -/
theorem orbitExp_lt {i : ℕ} (t : ℕ) : orbitExp i t < convDen i := by
  unfold orbitExp
  split_ifs <;> exact Nat.mod_lt _ (convDen_pos i)

/-- `orbitExp i 0 = 0`. -/
@[simp]
theorem orbitExp_zero (i : ℕ) : orbitExp i 0 = 0 := by
  simp [orbitExp]

/-- `orbitExp i (convDen i) = 0`. -/
@[simp]
theorem orbitExp_convDen (i : ℕ) : orbitExp i (convDen i) = 0 := by
  unfold orbitExp
  split_ifs <;> simp

private lemma orbitExp_succ_A {i : ℕ} (hi : 1 ≤ i) (hodd : Odd i) (t : ℕ) :
    orbitExp i (t + 1) =
      if orbitExp i t < convDen i - convDen (i - 1) then
        orbitExp i t + convDen (i - 1)
      else
        orbitExp i t + convDen (i - 1) - convDen i := by
  have hb_le := convDen_pred_le hi
  have hlt := orbitExp_lt (i := i) t
  simp only [orbitExp, hodd, ↓reduceIte] at hlt ⊢
  rw [Nat.add_mul, one_mul, Nat.add_mod]
  rcases eq_or_lt_of_le hb_le with heq | hlt_pred
  · have hmod0 : convDen (i - 1) % convDen i = 0 := by rw [heq, Nat.mod_self]
    rw [hmod0, add_zero, Nat.mod_eq_of_lt hlt]
    split_ifs with hcond <;> omega
  · rw [Nat.mod_eq_of_lt hlt_pred]
    split_ifs with hcond
    · exact Nat.mod_eq_of_lt (by omega)
    · have hge : convDen i ≤ (t * convDen (i - 1)) % convDen i + convDen (i - 1) := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]

private lemma orbitExp_succ_B {i : ℕ} (hi : 1 ≤ i) (heven : Even i) (t : ℕ) :
    orbitExp i (t + 1) =
      if orbitExp i t < convDen (i - 1) then
        orbitExp i t + (convDen i - convDen (i - 1))
      else
        orbitExp i t - convDen (i - 1) := by
  have hb_le := convDen_pred_le hi
  have hnot_odd : ¬Odd i := Nat.not_odd_iff_even.mpr heven
  have hlt := orbitExp_lt (i := i) t
  simp only [orbitExp, hnot_odd, ↓reduceIte] at hlt ⊢
  have hdiff_lt : convDen i - convDen (i - 1) < convDen i :=
    Nat.sub_lt (convDen_pos i) (convDen_pos (i - 1))
  rw [Nat.add_mul, one_mul, Nat.add_mod, Nat.mod_eq_of_lt hdiff_lt]
  split_ifs with hcond
  · exact Nat.mod_eq_of_lt (by omega)
  · have hge :
        convDen i ≤
          (t * (convDen i - convDen (i - 1))) % convDen i + (convDen i - convDen (i - 1)) := by
      omega
    rw [Nat.mod_eq_sub_mod hge]
    have hsub_eq :
        (t * (convDen i - convDen (i - 1))) % convDen i + (convDen i - convDen (i - 1)) -
          convDen i =
        (t * (convDen i - convDen (i - 1))) % convDen i - convDen (i - 1) := by omega
    rw [hsub_eq, Nat.mod_eq_of_lt (by omega)]

private lemma coprime_convDen_sub_pred {i : ℕ} (hi : 1 ≤ i) :
    Nat.Coprime (convDen i - convDen (i - 1)) (convDen i) := by
  have hcop := coprime_convDen_pred i
  have hb_le := convDen_pred_le hi
  rw [Nat.coprime_comm] at hcop ⊢
  rwa [Nat.coprime_self_sub_right hb_le]

/-- `orbitExp i` is injective on `Finset.range (convDen i)`. -/
theorem orbitExp_injOn {i : ℕ} (hi : 1 ≤ i) :
    Set.InjOn (orbitExp i) ↑(Finset.range (convDen i)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rw [Finset.coe_range, Set.mem_Iio] at ht₁ ht₂
  wlog hle : t₁ ≤ t₂
  · exact (this hi ht₂ ht₁ heq.symm (by omega)).symm
  have hdvd_mul : ∀ s : ℕ, (t₁ * s) % convDen i = (t₂ * s) % convDen i →
      convDen i ∣ (t₂ - t₁) * s := by
    intro s hmod
    have hmod_eq : t₁ * s ≡ t₂ * s [MOD convDen i] := hmod
    have hdiff : convDen i ∣ t₂ * s - t₁ * s :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right s hle)).mp hmod_eq
    rwa [← Nat.sub_mul] at hdiff
  have hdvd : convDen i ∣ t₂ - t₁ := by
    unfold orbitExp at heq
    split_ifs at heq with hodd
    · exact (coprime_convDen_pred i).symm.dvd_of_dvd_mul_right (hdvd_mul _ heq)
    · exact (coprime_convDen_sub_pred hi).symm.dvd_of_dvd_mul_right (hdvd_mul _ heq)
  have hzero : t₂ - t₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

private lemma convergentStepList_gt_one {i : ℕ} (hi : 1 ≤ i) :
    ∀ r ∈ convergentStepList i, 1 < r := by
  intro r hr
  simp only [convergentStepList, List.mem_map, List.mem_range] at hr
  rcases hr with ⟨t, _, rfl⟩
  unfold orbitStep
  split_ifs with hodd
  · exact (step_gt_one_of_parity hi).1 hodd |>.1
  · exact (step_gt_one_of_parity hi).1 hodd |>.2
  · exact (step_gt_one_of_parity hi).2 (Nat.not_odd_iff_even.mp hodd) |>.2
  · exact (step_gt_one_of_parity hi).2 (Nat.not_odd_iff_even.mp hodd) |>.1

/-- Product of `f` over `List.range n` equals `∏ t ∈ Finset.range n, f t`. -/
theorem list_range_map_prod {α : Type*} [CommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).prod = ∏ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih, Finset.prod_range_succ]

/-- The product of all `b_i` step ratios in `convergentStepList i` equals `2`. -/
theorem convergentStepList_prod_eq_two {i : ℕ} (hi : 1 ≤ i) :
    (convergentStepList i).prod = 2 := by
  have hb_le := convDen_pred_le hi
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  have hprod_pos : 0 < (convergentStepList i).prod :=
    List.prod_pos (fun r hr ↦ zero_lt_one.trans (convergentStepList_gt_one hi r hr))
  suffices hlog : Real.logb 2 ((convergentStepList i).prod : ℝ) = Real.logb 2 (2 : ℝ) by
    have hprodR_pos : (0 : ℝ) < ((convergentStepList i).prod : ℝ) := by exact_mod_cast hprod_pos
    have hR : ((convergentStepList i).prod : ℝ) = (2 : ℝ) :=
      (Real.logb_injOn_pos h2gt1) hprodR_pos (by norm_num) hlog
    exact_mod_cast hR
  rw [Real.logb_self_eq_one h2gt1]
  by_cases hodd : Odd i
  · set S := (Finset.range (convDen i)).filter
      (fun t ↦ ¬orbitExp i t < convDen i - convDen (i - 1))
    have htel : ∑ t ∈ Finset.range (convDen i),
        ((orbitExp i (t + 1) : ℤ) - (orbitExp i t : ℤ)) = 0 := by
      rw [Finset.sum_range_sub (fun t ↦ (orbitExp i t : ℤ)), orbitExp_convDen, orbitExp_zero]
      simp
    have hstepZ : ∀ t ∈ Finset.range (convDen i),
        ((orbitExp i (t + 1) : ℤ) - (orbitExp i t : ℤ)) =
          (convDen (i - 1) : ℤ) - if t ∈ S then (convDen i : ℤ) else 0 := by
      intro t ht
      rw [orbitExp_succ_A hi hodd]
      by_cases hcond : orbitExp i t < convDen i - convDen (i - 1)
      · have hnotS : t ∉ S := fun h ↦ (Finset.mem_filter.mp h).2 hcond
        simp [hcond, hnotS]
      · have hinS : t ∈ S := Finset.mem_filter.mpr ⟨ht, hcond⟩
        have hge : convDen i ≤ orbitExp i t + convDen (i - 1) := by omega
        have hsub : ((orbitExp i t + convDen (i - 1) - convDen i : ℕ) : ℤ) =
            (orbitExp i t : ℤ) + (convDen (i - 1) : ℤ) - (convDen i : ℤ) := by
          zify [hge]
        simp [hcond, hinS, hsub]; ring
    have hsum_ite : ∑ t ∈ Finset.range (convDen i),
        (if t ∈ S then (convDen i : ℤ) else 0) = (S.card : ℤ) * (convDen i : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    rw [Finset.sum_congr rfl hstepZ, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, hsum_ite] at htel
    have hcardS : S.card = convDen (i - 1) := by
      have hpos : (0 : ℤ) < (convDen i : ℤ) := by exact_mod_cast convDen_pos i
      have heq : (S.card : ℤ) * (convDen i : ℤ) = (convDen (i - 1) : ℤ) * (convDen i : ℤ) := by
        linarith
      exact_mod_cast mul_right_cancel₀ hpos.ne' heq
    have hprod_eq : (convergentStepList i).prod =
        (stepI i) ^ (convDen i - convDen (i - 1)) * (stepJ i) ^ (convDen (i - 1)) := by
      unfold convergentStepList
      rw [list_range_map_prod]
      have hterm : ∀ t ∈ Finset.range (convDen i),
          orbitStep i t = if t ∈ S then stepJ i else stepI i := by
        intro t ht
        simp only [orbitStep, hodd, ↓reduceIte, S, Finset.mem_filter, ht, true_and]
        split_ifs <;> rfl
      rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hfilter_eq : (Finset.range (convDen i)).filter (fun t ↦ t ∈ S) = S := by
        ext t; simp [S]
      have hcard_compl : ((Finset.range (convDen i)).filter (fun t ↦ t ∉ S)).card =
          convDen i - convDen (i - 1) := by
        have hsum_c := Finset.card_filter_add_card_filter_not
          (s := Finset.range (convDen i)) (p := fun t ↦ t ∈ S)
        rw [hfilter_eq, hcardS, Finset.card_range] at hsum_c
        omega
      rw [hfilter_eq, hcardS, hcard_compl, mul_comm]
    rw [hprod_eq, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow,
      Real.logb_mul (pow_ne_zero _ (by exact_mod_cast (stepI_pos i).ne'))
        (pow_ne_zero _ (by exact_mod_cast (stepJ_pos i).ne')),
      Real.logb_pow, Real.logb_pow, Nat.cast_sub hb_le, logb_step_combination hi,
      Even.neg_one_pow (Odd.add_odd hodd (by decide : Odd 1))]
  · have heven : Even i := Nat.not_odd_iff_even.mp hodd
    set S := (Finset.range (convDen i)).filter (fun t ↦ orbitExp i t < convDen (i - 1))
    have htel : ∑ t ∈ Finset.range (convDen i),
        ((orbitExp i (t + 1) : ℤ) - (orbitExp i t : ℤ)) = 0 := by
      rw [Finset.sum_range_sub (fun t ↦ (orbitExp i t : ℤ)), orbitExp_convDen, orbitExp_zero]
      simp
    have hstepZ : ∀ t ∈ Finset.range (convDen i),
        ((orbitExp i (t + 1) : ℤ) - (orbitExp i t : ℤ)) =
          (if t ∈ S then (convDen i : ℤ) else 0) - (convDen (i - 1) : ℤ) := by
      intro t ht
      rw [orbitExp_succ_B hi heven]
      by_cases hcond : orbitExp i t < convDen (i - 1)
      · have hinS : t ∈ S := Finset.mem_filter.mpr ⟨ht, hcond⟩
        have hsub : ((orbitExp i t + (convDen i - convDen (i - 1)) : ℕ) : ℤ) =
            (orbitExp i t : ℤ) + (convDen i : ℤ) - (convDen (i - 1) : ℤ) := by
          zify [hb_le]; ring
        simp [hcond, hinS, hsub]; ring
      · have hnotS : t ∉ S := by simp [S, hcond]
        have hge : convDen (i - 1) ≤ orbitExp i t := by omega
        have hsub : ((orbitExp i t - convDen (i - 1) : ℕ) : ℤ) =
            (orbitExp i t : ℤ) - (convDen (i - 1) : ℤ) := by
          zify [hge]
        simp [hcond, hnotS, hsub]
    have hsum_ite : ∑ t ∈ Finset.range (convDen i),
        (if t ∈ S then (convDen i : ℤ) else 0) = (S.card : ℤ) * (convDen i : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    rw [Finset.sum_congr rfl hstepZ, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, hsum_ite] at htel
    have hcardS : S.card = convDen (i - 1) := by
      have hpos : (0 : ℤ) < (convDen i : ℤ) := by exact_mod_cast convDen_pos i
      have heq : (S.card : ℤ) * (convDen i : ℤ) = (convDen (i - 1) : ℤ) * (convDen i : ℤ) := by
        linarith
      exact_mod_cast mul_right_cancel₀ hpos.ne' heq
    have hprod_eq : (convergentStepList i).prod =
        ((stepI i)⁻¹) ^ (convDen i - convDen (i - 1)) * ((stepJ i)⁻¹) ^ (convDen (i - 1)) := by
      unfold convergentStepList
      rw [list_range_map_prod]
      have hterm : ∀ t ∈ Finset.range (convDen i),
          orbitStep i t = if t ∈ S then (stepJ i)⁻¹ else (stepI i)⁻¹ := by
        intro t ht
        simp only [orbitStep, hodd, ↓reduceIte, S, Finset.mem_filter, ht, true_and]
      rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hfilter_eq : (Finset.range (convDen i)).filter (fun t ↦ t ∈ S) = S := by
        ext t; simp [S]
      have hcard_compl : ((Finset.range (convDen i)).filter (fun t ↦ t ∉ S)).card =
          convDen i - convDen (i - 1) := by
        have hsum_c := Finset.card_filter_add_card_filter_not
          (s := Finset.range (convDen i)) (p := fun t ↦ t ∈ S)
        rw [hfilter_eq, hcardS, Finset.card_range] at hsum_c
        omega
      rw [hfilter_eq, hcardS, hcard_compl, mul_comm]
    rw [hprod_eq, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_inv, Rat.cast_inv,
      Real.logb_mul (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast (stepI_pos i).ne')))
        (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast (stepJ_pos i).ne'))),
      Real.logb_pow, Real.logb_pow, Real.logb_inv, Real.logb_inv, Nat.cast_sub hb_le]
    have hcomb := logb_step_combination hi
    rw [Odd.neg_one_pow (Even.add_odd heven (by decide : Odd 1))] at hcomb
    linarith

/-- Indexing into `notesFromSteps q₀ rs` at `k + 1` multiplies the `k`-th note by `rs[k]`. -/
theorem notesFromSteps_getElem_succ (q₀ : ℚ) (rs : List ℚ) (k : ℕ) (hk : k < rs.length) :
    (notesFromSteps q₀ rs)[k + 1]'(by simp; omega) =
      ((notesFromSteps q₀ rs)[k]'(by simp; omega)) * rs[k] := by
  induction rs generalizing q₀ k with
  | nil => simp at hk
  | cons r rs ih =>
    cases k with
    | zero =>
      cases rs <;> simp [notesFromSteps]
    | succ k =>
      simp only [notesFromSteps, List.getElem_cons_succ]
      exact ih (q₀ * r) k (by simpa using hk)

/-- The sorted $b_i$-note Pythagorean scale $P_{b_i}$ is generated from `1` by the step list
`convergentStepList i`. -/
theorem pythagoreanScale_convDen_eq {i : ℕ} (hi : 1 ≤ i) :
    pythagoreanScale (convDen i) = notesFromSteps 1 (convergentStepList i) := by
  have hb_pos : 1 ≤ convDen i := convDen_pos i
  have hrs := convergentStepList_gt_one hi
  have hprod := convergentStepList_prod_eq_two hi
  have hlen : (notesFromSteps 1 (convergentStepList i)).length = convDen i + 1 := by
    simp [convergentStepList]
  have hpair := pairwise_lt_notesFromSteps zero_lt_one hrs
  have hpref : ∀ (t : ℕ) (ht : t ≤ convDen i),
      ∃ a : ℤ,
        ((notesFromSteps 1 (convergentStepList i))[t]'(by rw [hlen]; omega)) =
          pythagoreanNote (orbitExp i t) a := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨0, ?_⟩
      have hne_nil : convergentStepList i ≠ [] := by
        intro hnil
        have : (convergentStepList i).length = 0 := by rw [hnil]; rfl
        simp [convergentStepList] at this
        omega
      obtain ⟨r, rs, hrs_eq⟩ := List.exists_cons_of_ne_nil hne_nil
      simp only [hrs_eq, notesFromSteps, List.getElem_cons_zero, orbitExp_zero,
        pythagoreanNote_zero_zero]
    | succ t ih =>
      obtain ⟨a, ha⟩ := ih (by omega)
      have htk : t < (convergentStepList i).length := by simp [convergentStepList]; omega
      have hidx_eq :
          (notesFromSteps 1 (convergentStepList i))[t + 1]'(by rw [hlen]; omega) =
          ((notesFromSteps 1 (convergentStepList i))[t]'(by rw [hlen]; omega)) * orbitStep i t := by
        rw [notesFromSteps_getElem_succ 1 (convergentStepList i) t htk]
        simp [convergentStepList]
      rw [hidx_eq, ha]
      unfold orbitStep
      by_cases hodd : Odd i
      · simp only [hodd, ↓reduceIte]
        rw [orbitExp_succ_A hi hodd]
        split_ifs with hcond
        · refine ⟨a + convNum (i - 1), ?_⟩
          rw [stepI_def]
          exact pythagoreanNote_mul _ _ _ _
        · have hge : convDen i ≤ orbitExp i t + convDen (i - 1) := by omega
          refine ⟨a + convNum (i - 1) - convNum i, ?_⟩
          rw [stepJ_def, ← mul_div_assoc, pythagoreanNote_mul, pythagoreanNote_div hge]
      · have heven : Even i := Nat.not_odd_iff_even.mp hodd
        simp only [hodd, ↓reduceIte]
        rw [orbitExp_succ_B hi heven]
        split_ifs with hcond
        · have hb_le := convDen_pred_le hi
          have hge : convDen (i - 1) ≤ orbitExp i t + convDen i := by omega
          refine ⟨a + convNum i - convNum (i - 1), ?_⟩
          rw [stepJ_def, inv_div, ← mul_div_assoc, pythagoreanNote_mul, pythagoreanNote_div hge]
          congr 1; omega
        · have hge : convDen (i - 1) ≤ orbitExp i t := by omega
          refine ⟨a - convNum (i - 1), ?_⟩
          rw [stepI_def, ← div_eq_mul_inv, pythagoreanNote_div hge]
  refine pythagoreanScale_eq_of_pairwise_lt hb_pos hpair hlen fun q hq ↦ ?_
  obtain ⟨h1, h2⟩ := mem_notesFromSteps_Icc zero_lt_one hrs hq
  rw [hprod, one_mul] at h2
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hq
  rw [hlen] at ht
  obtain ⟨a, ha⟩ := hpref t (by omega)
  rw [ha] at h1 h2 ⊢
  rw [mem_pythagoreanScaleFinset_iff]
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | ht_lt
  · rw [orbitExp_convDen] at h1 h2 ⊢
    exact ⟨0, a, hb_pos, h1, h2, rfl⟩
  · exact ⟨orbitExp i t, a, orbitExp_lt t, h1, h2, rfl⟩

/-- **Clader (2018), Theorem 1 (`Theorem \ref{thm:old}` in `2StepProperty.tex`)**:
For every $i \ge 1$, the step ratios of the $b_i$-note Pythagorean scale $P_{b_i}$ take only
the two values $\{I_i, J_i\}$ when $i$ is odd (Type A) or $\{I_i^{-1}, J_i^{-1}\}$ when $i$
is even (Type B). -/
theorem convergent_step_values {i : ℕ} (hi : 1 ≤ i) :
    ∀ r ∈ stepRatios (pythagoreanScale (convDen i)),
      if Odd i then r = stepI i ∨ r = stepJ i
      else r = (stepI i)⁻¹ ∨ r = (stepJ i)⁻¹ := by
  rw [pythagoreanScale_convDen_eq hi,
    stepRatios_notesFromSteps one_ne_zero
      (fun r hr ↦ (zero_lt_one.trans (convergentStepList_gt_one hi r hr)).ne')]
  intro r hr
  simp only [convergentStepList, List.mem_map, List.mem_range] at hr
  rcases hr with ⟨t, _, rfl⟩
  unfold orbitStep
  split_ifs with hodd
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **Sharp repair of `Theorem \ref{thm:old}`**: for every $i \ge 2$, the $b_i$-note Pythagorean
scale $P_{b_i}$ has the $2$-step property. -/
theorem convergent_hasTwoStepProperty {i : ℕ} (hi : 2 ≤ i) :
    HasTwoStepProperty (convDen i) := by
  have hi1 : 1 ≤ i := by omega
  have hlen_scale := length_pythagoreanScale (convDen_pos i)
  have hb_lt : convDen (i - 1) < convDen i := by
    have h := convDen_lt_succ (i := i - 1) (by omega)
    rwa [Nat.sub_add_cancel hi1] at h
  have hprod : (stepRatios (pythagoreanScale (convDen i))).prod = 2 := by
    rw [pythagoreanScale_convDen_eq hi1,
      stepRatios_notesFromSteps one_ne_zero
        (fun r hr ↦ (zero_lt_one.trans (convergentStepList_gt_one hi1 r hr)).ne')]
    exact convergentStepList_prod_eq_two hi1
  have hvals := convergent_step_values hi1
  rw [hasTwoStepProperty_iff, stepCount_def]
  by_cases hodd : Odd i
  · have hne : stepI i ≠ stepJ i := by
      intro heq
      rw [stepI_def, stepJ_def] at heq
      have hmul : pythagoreanNote (convDen (i - 1)) (convNum (i - 1)) *
          pythagoreanNote (convDen i) (convNum i) =
          pythagoreanNote (convDen (i - 1)) (convNum (i - 1)) := by
        conv_lhs => rw [heq]
        exact div_mul_cancel₀ _ (pythagoreanNote_pos (convDen i) (convNum i)).ne'
      rw [pythagoreanNote_mul] at hmul
      have h0 := (pythagoreanNote_inj hmul).1
      have hpos := convDen_pos i
      omega
    have hmemI : stepI i ∈ stepRatios (pythagoreanScale (convDen i)) := by
      by_contra hnotI
      have hallJ : ∀ r ∈ stepRatios (pythagoreanScale (convDen i)), r = stepJ i := by
        intro r hr
        rcases by simpa [hodd] using hvals r hr with rfl | rfl
        · exact absurd hr hnotI
        · rfl
      have hprodJ : (stepRatios (pythagoreanScale (convDen i))).prod =
          (stepJ i) ^ (convDen i) := by
        rw [List.prod_eq_pow_length _ (stepJ i) hallJ, length_stepRatios, hlen_scale,
          Nat.add_sub_cancel]
      have h2eq : (stepJ i) ^ (convDen i) = 2 := hprodJ.symm.trans hprod
      have hlog : Real.logb 2 (((stepJ i) ^ (convDen i) : ℚ) : ℝ) = Real.logb 2 (2 : ℝ) := by
        exact_mod_cast congrArg (fun q : ℚ ↦ Real.logb 2 (q : ℝ)) h2eq
      rw [Rat.cast_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
      have hcomb := logb_step_combination hi1
      rw [Even.neg_one_pow (Odd.add_odd hodd (by decide : Odd 1))] at hcomb
      have hJ_val : Real.logb 2 (stepJ i : ℝ) = 1 / (convDen i : ℝ) := by
        have hbR : (convDen i : ℝ) ≠ 0 := by exact_mod_cast (convDen_pos i).ne'
        field_simp at hlog ⊢
        linarith
      have hI_val : ((convDen i : ℝ) - (convDen (i - 1) : ℝ)) *
          Real.logb 2 (stepI i : ℝ) =
          ((convDen i : ℝ) - (convDen (i - 1) : ℝ)) / (convDen i : ℝ) := by
        rw [hJ_val] at hcomb
        have hbR : (convDen i : ℝ) ≠ 0 := by exact_mod_cast (convDen_pos i).ne'
        field_simp at hcomb ⊢
        linarith
      have hdiff_pos : (0 : ℝ) < (convDen i : ℝ) - (convDen (i - 1) : ℝ) := by
        have : ((convDen (i - 1) : ℝ) < (convDen i : ℝ)) := by exact_mod_cast hb_lt
        linarith
      have hI_eq_J : Real.logb 2 (stepI i : ℝ) = Real.logb 2 (stepJ i : ℝ) := by
        have hmul_eq : ((convDen i : ℝ) - (convDen (i - 1) : ℝ)) * Real.logb 2 (stepI i : ℝ) =
            ((convDen i : ℝ) - (convDen (i - 1) : ℝ)) * (1 / (convDen i : ℝ)) := by
          rw [hI_val]; ring
        exact (mul_left_cancel₀ hdiff_pos.ne' hmul_eq).trans hJ_val.symm
      have hIJ_R : (stepI i : ℝ) = (stepJ i : ℝ) :=
        (Real.logb_injOn_pos (by norm_num))
          (Set.mem_Ioi.mpr (by exact_mod_cast stepI_pos i))
          (Set.mem_Ioi.mpr (by exact_mod_cast stepJ_pos i)) hI_eq_J
      exact hne (by exact_mod_cast hIJ_R)
    have hmemJ : stepJ i ∈ stepRatios (pythagoreanScale (convDen i)) := by
      by_contra hnotJ
      have hallI : ∀ r ∈ stepRatios (pythagoreanScale (convDen i)), r = stepI i := by
        intro r hr
        rcases by simpa [hodd] using hvals r hr with rfl | rfl
        · rfl
        · exact absurd hr hnotJ
      have hprodI : (stepRatios (pythagoreanScale (convDen i))).prod =
          (stepI i) ^ (convDen i) := by
        rw [List.prod_eq_pow_length _ (stepI i) hallI, length_stepRatios, hlen_scale,
          Nat.add_sub_cancel]
      have h2eq : (stepI i) ^ (convDen i) = 2 := hprodI.symm.trans hprod
      have hlog : Real.logb 2 (((stepI i) ^ (convDen i) : ℚ) : ℝ) = Real.logb 2 (2 : ℝ) := by
        exact_mod_cast congrArg (fun q : ℚ ↦ Real.logb 2 (q : ℝ)) h2eq
      rw [Rat.cast_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
      have hcomb := logb_step_combination hi1
      rw [Even.neg_one_pow (Odd.add_odd hodd (by decide : Odd 1))] at hcomb
      have hbR : (convDen i : ℝ) ≠ 0 := by exact_mod_cast (convDen_pos i).ne'
      have hI_val : Real.logb 2 (stepI i : ℝ) = 1 / (convDen i : ℝ) := by
        field_simp at hlog ⊢; linarith
      rw [hI_val] at hcomb
      have hb1_pos : (0 : ℝ) < (convDen (i - 1) : ℝ) := by exact_mod_cast convDen_pos (i - 1)
      have hJ_val : Real.logb 2 (stepJ i : ℝ) = 1 / (convDen i : ℝ) := by
        field_simp at hcomb ⊢
        have hfac : (convDen (i - 1) : ℝ) *
            ((convDen i : ℝ) * Real.logb 2 (stepJ i : ℝ) - 1) = 0 := by
          linear_combination hcomb
        rcases mul_eq_zero.mp hfac with hb0 | h0
        · exact absurd hb0 hb1_pos.ne'
        · linarith
      have hIJ_R : (stepI i : ℝ) = (stepJ i : ℝ) :=
        (Real.logb_injOn_pos (by norm_num))
          (Set.mem_Ioi.mpr (by exact_mod_cast stepI_pos i))
          (Set.mem_Ioi.mpr (by exact_mod_cast stepJ_pos i)) (hI_val.trans hJ_val.symm)
      exact hne (by exact_mod_cast hIJ_R)
    have hperm : (stepRatios (pythagoreanScale (convDen i))).dedup.Perm [stepI i, stepJ i] := by
      rw [List.perm_ext_iff_of_nodup (List.nodup_dedup _)
        (List.nodup_cons.mpr ⟨by simp [hne], List.nodup_singleton _⟩)]
      intro r
      simp only [List.mem_dedup, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun hr ↦ by simpa [hodd] using hvals r hr,
        fun hr ↦ hr.elim (fun h ↦ h ▸ hmemI) (fun h ↦ h ▸ hmemJ)⟩
    rw [hperm.length_eq]
    rfl
  · have heven : Even i := Nat.not_odd_iff_even.mp hodd
    have hne : (stepI i)⁻¹ ≠ (stepJ i)⁻¹ := by
      intro heq
      have heq' : stepI i = stepJ i := inv_inj.mp heq
      rw [stepI_def, stepJ_def] at heq'
      have hmul : pythagoreanNote (convDen (i - 1)) (convNum (i - 1)) *
          pythagoreanNote (convDen i) (convNum i) =
          pythagoreanNote (convDen (i - 1)) (convNum (i - 1)) := by
        conv_lhs => rw [heq']
        exact div_mul_cancel₀ _ (pythagoreanNote_pos (convDen i) (convNum i)).ne'
      rw [pythagoreanNote_mul] at hmul
      have h0 := (pythagoreanNote_inj hmul).1
      have hpos := convDen_pos i
      omega
    have hmemI : (stepI i)⁻¹ ∈ stepRatios (pythagoreanScale (convDen i)) := by
      by_contra hnotI
      have hallJ : ∀ r ∈ stepRatios (pythagoreanScale (convDen i)), r = (stepJ i)⁻¹ := by
        intro r hr
        rcases by simpa [hodd] using hvals r hr with rfl | rfl
        · exact absurd hr hnotI
        · rfl
      have hprodJ : (stepRatios (pythagoreanScale (convDen i))).prod =
          ((stepJ i)⁻¹) ^ (convDen i) := by
        rw [List.prod_eq_pow_length _ (stepJ i)⁻¹ hallJ, length_stepRatios, hlen_scale,
          Nat.add_sub_cancel]
      have h2eq : ((stepJ i)⁻¹) ^ (convDen i) = 2 := hprodJ.symm.trans hprod
      have hlog : Real.logb 2 ((((stepJ i)⁻¹) ^ (convDen i) : ℚ) : ℝ) = Real.logb 2 (2 : ℝ) := by
        exact_mod_cast congrArg (fun q : ℚ ↦ Real.logb 2 (q : ℝ)) h2eq
      rw [Rat.cast_pow, Rat.cast_inv, Real.logb_pow, Real.logb_inv,
        Real.logb_self_eq_one (by norm_num)] at hlog
      have hcomb := logb_step_combination hi1
      rw [Odd.neg_one_pow (Even.add_odd heven (by decide : Odd 1))] at hcomb
      have hbR : (convDen i : ℝ) ≠ 0 := by exact_mod_cast (convDen_pos i).ne'
      have hJ_val : Real.logb 2 (stepJ i : ℝ) = -(1 / (convDen i : ℝ)) := by
        field_simp at hlog ⊢; linarith
      rw [hJ_val] at hcomb
      have hdiff_pos : (0 : ℝ) < (convDen i : ℝ) - (convDen (i - 1) : ℝ) := by
        have : (convDen (i - 1) : ℝ) < (convDen i : ℝ) := by exact_mod_cast hb_lt
        linarith
      have hI_val : Real.logb 2 (stepI i : ℝ) = -(1 / (convDen i : ℝ)) := by
        field_simp at hcomb ⊢
        have hfac : ((convDen i : ℝ) - (convDen (i - 1) : ℝ)) *
            ((convDen i : ℝ) * Real.logb 2 (stepI i : ℝ) + 1) = 0 := by
          linear_combination hcomb
        rcases mul_eq_zero.mp hfac with hd0 | h0
        · exact absurd hd0 hdiff_pos.ne'
        · linarith
      have hIJ_R : (stepI i : ℝ) = (stepJ i : ℝ) :=
        (Real.logb_injOn_pos (by norm_num))
          (Set.mem_Ioi.mpr (by exact_mod_cast stepI_pos i))
          (Set.mem_Ioi.mpr (by exact_mod_cast stepJ_pos i)) (hI_val.trans hJ_val.symm)
      exact hne (congrArg Inv.inv (by exact_mod_cast hIJ_R))
    have hmemJ : (stepJ i)⁻¹ ∈ stepRatios (pythagoreanScale (convDen i)) := by
      by_contra hnotJ
      have hallI : ∀ r ∈ stepRatios (pythagoreanScale (convDen i)), r = (stepI i)⁻¹ := by
        intro r hr
        rcases by simpa [hodd] using hvals r hr with rfl | rfl
        · rfl
        · exact absurd hr hnotJ
      have hprodI : (stepRatios (pythagoreanScale (convDen i))).prod =
          ((stepI i)⁻¹) ^ (convDen i) := by
        rw [List.prod_eq_pow_length _ (stepI i)⁻¹ hallI, length_stepRatios, hlen_scale,
          Nat.add_sub_cancel]
      have h2eq : ((stepI i)⁻¹) ^ (convDen i) = 2 := hprodI.symm.trans hprod
      have hlog : Real.logb 2 ((((stepI i)⁻¹) ^ (convDen i) : ℚ) : ℝ) = Real.logb 2 (2 : ℝ) := by
        exact_mod_cast congrArg (fun q : ℚ ↦ Real.logb 2 (q : ℝ)) h2eq
      rw [Rat.cast_pow, Rat.cast_inv, Real.logb_pow, Real.logb_inv,
        Real.logb_self_eq_one (by norm_num)] at hlog
      have hcomb := logb_step_combination hi1
      rw [Odd.neg_one_pow (Even.add_odd heven (by decide : Odd 1))] at hcomb
      have hbR : (convDen i : ℝ) ≠ 0 := by exact_mod_cast (convDen_pos i).ne'
      have hI_val : Real.logb 2 (stepI i : ℝ) = -(1 / (convDen i : ℝ)) := by
        field_simp at hlog ⊢; linarith
      rw [hI_val] at hcomb
      have hb1_pos : (0 : ℝ) < (convDen (i - 1) : ℝ) := by exact_mod_cast convDen_pos (i - 1)
      have hJ_val : Real.logb 2 (stepJ i : ℝ) = -(1 / (convDen i : ℝ)) := by
        field_simp at hcomb ⊢
        have hfac : (convDen (i - 1) : ℝ) *
            ((convDen i : ℝ) * Real.logb 2 (stepJ i : ℝ) + 1) = 0 := by
          linear_combination hcomb
        rcases mul_eq_zero.mp hfac with hb0 | h0
        · exact absurd hb0 hb1_pos.ne'
        · linarith
      have hIJ_R : (stepI i : ℝ) = (stepJ i : ℝ) :=
        (Real.logb_injOn_pos (by norm_num))
          (Set.mem_Ioi.mpr (by exact_mod_cast stepI_pos i))
          (Set.mem_Ioi.mpr (by exact_mod_cast stepJ_pos i)) (hI_val.trans hJ_val.symm)
      exact hne (congrArg Inv.inv (by exact_mod_cast hIJ_R))
    have hperm :
        (stepRatios (pythagoreanScale (convDen i))).dedup.Perm [(stepI i)⁻¹, (stepJ i)⁻¹] := by
      rw [List.perm_ext_iff_of_nodup (List.nodup_dedup _)
        (List.nodup_cons.mpr ⟨by simp [hne], List.nodup_singleton _⟩)]
      intro r
      simp only [List.mem_dedup, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun hr ↦ by simpa [hodd] using hvals r hr,
        fun hr ↦ hr.elim (fun h ↦ h ▸ hmemI) (fun h ↦ h ▸ hmemJ)⟩
    rw [hperm.length_eq]
    rfl

/-- For `i ≥ 1` and `0 ≤ t < b_i`, the `t`-th note of $P_{b_i}$ is
`scaleNoteOfExp (orbitExp i t)`. -/
theorem pythagoreanScale_convDen_getElem_lt {i : ℕ} (hi : 1 ≤ i) {t : ℕ} (ht : t < convDen i) :
    ((pythagoreanScale (convDen i))[t]'(by
      rw [length_pythagoreanScale (convDen_pos i)]; omega)) =
      scaleNoteOfExp (orbitExp i t) := by
  have hsame : ∃ a' : ℤ,
      ((pythagoreanScale (convDen i))[t]'(by
        rw [length_pythagoreanScale (convDen_pos i)]; omega)) =
        pythagoreanNote (orbitExp i t) a' := by
    induction t with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [pythagoreanScale_convDen_eq hi]
      have hne_nil : convergentStepList i ≠ [] := by
        intro hnil
        have : (convergentStepList i).length = 0 := by rw [hnil]; rfl
        simp [convergentStepList] at this
        omega
      obtain ⟨r, rs, hrs_eq⟩ := List.exists_cons_of_ne_nil hne_nil
      simp only [hrs_eq, notesFromSteps, List.getElem_cons_zero, orbitExp_zero,
        pythagoreanNote_zero_zero]
    | succ t ih =>
      obtain ⟨a', ha'⟩ := ih (by omega)
      have hlen : (notesFromSteps 1 (convergentStepList i)).length = convDen i + 1 := by
        simp [convergentStepList]
      have htk : t < (convergentStepList i).length := by simp [convergentStepList]; omega
      simp only [pythagoreanScale_convDen_eq hi] at ha' ⊢
      rw [notesFromSteps_getElem_succ 1 (convergentStepList i) t htk, ha']
      simp only [convergentStepList, List.getElem_map, List.getElem_range]
      unfold orbitStep
      by_cases hodd : Odd i
      · simp only [hodd, ↓reduceIte]
        rw [orbitExp_succ_A hi hodd]
        split_ifs with hcond
        · exact ⟨a' + convNum (i - 1), pythagoreanNote_mul _ _ _ _⟩
        · have hge : convDen i ≤ orbitExp i t + convDen (i - 1) := by omega
          refine ⟨a' + convNum (i - 1) - convNum i, ?_⟩
          rw [stepJ_def, ← mul_div_assoc, pythagoreanNote_mul, pythagoreanNote_div hge]
      · have heven : Even i := Nat.not_odd_iff_even.mp hodd
        simp only [hodd, ↓reduceIte]
        rw [orbitExp_succ_B hi heven]
        split_ifs with hcond
        · have hb_le := convDen_pred_le hi
          have hge : convDen (i - 1) ≤ orbitExp i t + convDen i := by omega
          refine ⟨a' + convNum i - convNum (i - 1), ?_⟩
          rw [stepJ_def, inv_div, ← mul_div_assoc, pythagoreanNote_mul, pythagoreanNote_div hge]
          congr 1; omega
        · have hge : convDen (i - 1) ≤ orbitExp i t := by omega
          refine ⟨a' - convNum (i - 1), ?_⟩
          rw [stepI_def, ← div_eq_mul_inv, pythagoreanNote_div hge]
  obtain ⟨a', ha'⟩ := hsame
  have hmem : ((pythagoreanScale (convDen i))[t]'(by
      rw [length_pythagoreanScale (convDen_pos i)]; omega)) ∈
      pythagoreanScaleFinset (convDen i) := by
    rw [← mem_pythagoreanScale]
    exact List.getElem_mem _
  obtain ⟨b, a, hb, h1, h2, hnote⟩ := (mem_pythagoreanScaleFinset_iff _ _).mp hmem
  have hnote' : pythagoreanNote (orbitExp i t) a' = pythagoreanNote b a := ha'.symm.trans hnote
  have hb_eq : b = orbitExp i t := (pythagoreanNote_inj hnote').1.symm
  subst hb_eq
  rcases Nat.eq_zero_or_pos (orbitExp i t) with hb0 | hb_pos
  · have ht0 : t = 0 :=
      (orbitExp_injOn hi) (Finset.mem_coe.mpr (Finset.mem_range.mpr ht))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (convDen_pos i)))
        (hb0.trans (orbitExp_zero i).symm)
    subst ht0
    rw [orbitExp_zero] at h1 h2 hnote ⊢
    have ha0 : a = 0 := by
      have ha0' := (pythagoreanNote_zero_mem_Icc_iff a).mp ⟨h1, h2⟩
      rcases ha0' with rfl | rfl
      · rfl
      · exfalso
        have hlt_last : ((pythagoreanScale (convDen i))[0]'(by
            rw [length_pythagoreanScale (convDen_pos i)]; omega)) <
            ((pythagoreanScale (convDen i))[convDen i]'(by
              rw [length_pythagoreanScale (convDen_pos i)]; omega)) :=
          (pairwise_lt_pythagoreanScale (convDen i)).rel_get_of_lt (convDen_pos i)
        have hmem_last : ((pythagoreanScale (convDen i))[convDen i]'(by
            rw [length_pythagoreanScale (convDen_pos i)]; omega)) ∈
            pythagoreanScaleFinset (convDen i) := by
          rw [← mem_pythagoreanScale]; exact List.getElem_mem _
        obtain ⟨_, _, _, _, hle2, _⟩ := (mem_pythagoreanScaleFinset_iff _ _).mp hmem_last
        rw [hnote, pythagoreanNote_zero_neg_one] at hlt_last
        linarith
    simp [hnote, ha0, scaleNoteOfExp_zero]
  · have ha_eq : a = pythagoreanExponent (orbitExp i t) :=
      (pythagoreanNote_mem_Icc_iff hb_pos a).mp ⟨h1, h2⟩
    simp [hnote, ha_eq, scaleNoteOfExp_def]

/-- For `i ≥ 1`, the final (`b_i`-th) note of $P_{b_i}$ is `2`. -/
theorem pythagoreanScale_convDen_getElem_eq {i : ℕ} (hi : 1 ≤ i) :
    ((pythagoreanScale (convDen i))[convDen i]'(by
      rw [length_pythagoreanScale (convDen_pos i)]; omega)) = 2 := by
  have hlen : (notesFromSteps 1 (convergentStepList i)).length = convDen i + 1 := by
    simp [convergentStepList]
  have hne : notesFromSteps 1 (convergentStepList i) ≠ [] := by
    intro hnil; rw [hnil] at hlen; simp at hlen
  have hlast : (notesFromSteps 1 (convergentStepList i))[convDen i]'(by omega) =
      (notesFromSteps 1 (convergentStepList i)).getLast hne := by
    rw [List.getLast_eq_getElem]
    congr 1
    omega
  simp only [pythagoreanScale_convDen_eq hi]
  rw [hlast, getLast_notesFromSteps, convergentStepList_prod_eq_two hi, one_mul]

/-- For `1 ≤ n ≤ m`, the sorted scale $P_n$ is obtained from $P_m$ by filtering to notes in
`pythagoreanScaleFinset n` (i.e. deleting the notes `3^b / 2^a` with `n ≤ b < m`). -/
theorem pythagoreanScale_eq_filter {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    pythagoreanScale n =
      (pythagoreanScale m).filter (fun q ↦ decide (q ∈ pythagoreanScaleFinset n)) := by
  set L := (pythagoreanScale m).filter (fun q ↦ decide (q ∈ pythagoreanScaleFinset n))
  have hpair : L.Pairwise (· < ·) := (pairwise_lt_pythagoreanScale m).filter _
  have hnodup : L.Nodup := hpair.imp (fun h ↦ h.ne)
  have hsub : pythagoreanScaleFinset n ⊆ pythagoreanScaleFinset m := by
    intro q hq
    rw [mem_pythagoreanScaleFinset_iff] at hq ⊢
    obtain ⟨b, a, hb, h1, h2, rfl⟩ := hq
    exact ⟨b, a, lt_of_lt_of_le hb hnm, h1, h2, rfl⟩
  have htoFinset : L.toFinset = pythagoreanScaleFinset n := by
    ext q
    simp only [L, List.mem_toFinset, List.mem_filter, mem_pythagoreanScale, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  have hlen : L.length = n + 1 := by
    rw [← List.toFinset_card_of_nodup hnodup, htoFinset, card_pythagoreanScaleFinset hn]
  refine pythagoreanScale_eq_of_pairwise_lt hn hpair hlen fun q hq ↦ ?_
  have hq' := List.mem_filter.mp hq
  exact decide_eq_true_eq.mp hq'.2

end Papers.arxiv_2512_09956
