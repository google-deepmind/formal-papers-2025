module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Xiong, Junsheng Mu, Shuangyang Li,
   Marco Lops, Jianhua Zhang, "Masked Modulation: High-Throughput Half-Duplex ISAC Transmission
   Waveform Design", arXiv:2502.08996 (v2), https://arxiv.org/abs/2502.08996. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08996.Defs
public import Papers.arxiv_2502_08996.Expectation
public import Papers.arxiv_2502_08996.RangeGlint

/-!
# Slow-Time Masked Modulation (MASM) Analysis

This module formalizes the piecewise-constant slow-time MASM results of Xiong, Mu, Li, Lops,
and Zhang (`arXiv:2502.08996v2`, Section VI) under standard Lean axioms.

## Main declarations

- **Slow-time mask cross-correlation & blind zone (`prop:mask_ccs`, `\eqref{blind_zone}`)**:
  `slowTime_maskCrossCorr_eq`, `slowTime_maskCrossCorr_const_off_blindZone`,
  `slowTime_firstOrder_ideal_off_blindZone`,
  `slowTime_expected_partial_rgi_eq_zero_of_constModulus`.
- **Slow-time 2D sidelobes (`coro:sidelobe2d_st`, `\eqref{st_esl}`)**:
  `slowTime_sidelobeMatrix_eq`, `slowTime_sidelobeMatrix_eq_linear_of_zero_crossDiff`,
  `slowTime_expected_correlatorOutput_eq`.

## Source correspondence

- `main.tex` (`arXiv:2502.08996v2`):
  - Proposition 8 (`\label{prop:mask_ccs}`, `main.tex:648-661`, `1085-1107`):
    `slowTime_maskCrossCorr_eq`.
  - Blind zone `\eqref{blind_zone}` and first-order ideality (`main.tex:663-673`):
    `slowTime_maskCrossCorr_const_off_blindZone`, `slowTime_firstOrder_ideal_off_blindZone`,
    `slowTime_expected_partial_rgi_eq_zero_of_constModulus`.
  - Corollary 2 (`\label{coro:sidelobe2d_st}`, `main.tex:677-696`):
    `slowTime_sidelobeMatrix_eq`, `slowTime_sidelobeMatrix_eq_linear_of_zero_crossDiff`,
    `slowTime_expected_correlatorOutput_eq`.
  - Note on `prop:mask_ccs` (`main.tex:656`, `1087`) and `coro:sidelobe2d_st` (`main.tex:679-692`):
    in `prop:mask_ccs`, `d_k` writes `\bmod N` instead of `\bmod L` (and `main.tex:1087` writes
    `k = 0, \dots, N-1` instead of `L-1`), which is clarified as `ZMod L` in
    `slowTime_maskCrossCorr_eq`. In `coro:sidelobe2d_st`, `\eqref{st_esl}` omits the bilinear
    cross-difference term `\min(l_1, l_2)(\tilde{a}_{k_1+1, k_2+1} - \tilde{a}_{k_1+1, k_2} -
    \tilde{a}_{k_1, k_2+1} + \tilde{a}_{k_1, k_2})` when both `l_1 > 0` and `l_2 > 0`, and writes
    `\bmod N` instead of `\bmod L` in `d^{(1)}, d^{(2)}` and `n = 1..N` instead of `n = 1..L` in
    `\tilde{a}_{k,l}` (see `README.md#formalization-notes`). `slowTime_sidelobeMatrix_eq`
    establishes the exact piecewise-bilinear identity and
    `slowTime_sidelobeMatrix_eq_linear_of_zero_crossDiff` recovers `\eqref{st_esl}` when the
    cross-difference vanishes.
-/

public section

namespace Papers.arxiv_2502_08996

open scoped BigOperators
open MeasureTheory ProbabilityTheory

section SlowTimeMASM

private lemma range_eq_union_Ico {a b : ℕ} (hab : a ≤ b) :
    Finset.range b = Finset.range a ∪ Finset.Ico a b := by
  ext x
  simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
  omega

private lemma disjoint_range_Ico_of_le {a b : ℕ} :
    Disjoint (Finset.range a) (Finset.Ico a b) := by
  refine Finset.disjoint_iff_ne.mpr fun x hx y hy ↦ ?_
  rw [Finset.mem_range] at hx
  rw [Finset.mem_Ico] at hy
  omega

private lemma slowTimeMask_natCast {L T : ℕ} (mTilde : ZMod L → ℝ)
    (n : ℕ) (hn : n < L * T) :
    slowTimeMask L T mTilde (n : ZMod (L * T)) = mTilde ((n / T : ℕ) : ZMod L) := by
  rw [slowTimeMask_apply, ZMod.val_natCast_of_lt hn]

private lemma slowTimeMask_sub_natCast {L T : ℕ} [NeZero L] [NeZero T] (mTilde : ZMod L → ℝ)
    {p q k l : ℕ} (hp : p < L) (hq : q < T) (hk : k < L) (hl : l < T) :
    slowTimeMask L T mTilde (((p * T + q : ℕ) : ZMod (L * T)) - ((k * T + l : ℕ) : ZMod (L * T))) =
      if l ≤ q then mTilde (((p : ZMod L) - (k : ZMod L)))
      else mTilde (((p : ZMod L) - ((k + 1 : ℕ) : ZMod L))) := by
  have hT : 0 < T := NeZero.pos T
  have hL : 0 < L := NeZero.pos L
  have hLT : 0 < L * T := Nat.mul_pos hL hT
  have h1_lt : p * T + q < L * T := by nlinarith
  have h2_lt : k * T + l < L * T := by nlinarith
  split_ifs with hlq
  · by_cases hkp : k ≤ p
    · have hd_lt : (p - k) * T + (q - l) < L * T := by
        have : p - k < L := by omega
        have : q - l < T := by omega
        nlinarith
      have hsub_eq : (((p * T + q : ℕ) : ZMod (L * T)) - ((k * T + l : ℕ) : ZMod (L * T))) =
          (((p - k) * T + (q - l) : ℕ) : ZMod (L * T)) := by
        have hnat : p * T + q = ((p - k) * T + (q - l)) + (k * T + l) := by
          have : (p - k) * T + k * T = p * T := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hkp]
          omega
        have hc := congrArg (fun x : ℕ ↦ (x : ZMod (L * T))) hnat
        rw [Nat.cast_add ((p - k) * T + (q - l)) (k * T + l)] at hc
        exact sub_eq_of_eq_add hc
      rw [hsub_eq, slowTimeMask_natCast mTilde _ hd_lt]
      have hdiv : ((p - k) * T + (q - l)) / T = p - k := by
        rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt (by omega : q - l < T), add_zero]
      rw [hdiv, Nat.cast_sub hkp]
    · have hd_lt : (L + p - k) * T + (q - l) < L * T := by
        have : L + p - k < L := by omega
        have : q - l < T := by omega
        nlinarith
      have hsub_eq : (((p * T + q : ℕ) : ZMod (L * T)) - ((k * T + l : ℕ) : ZMod (L * T))) =
          (((L + p - k) * T + (q - l) : ℕ) : ZMod (L * T)) := by
        have hnat : L * T + (p * T + q) = ((L + p - k) * T + (q - l)) + (k * T + l) := by
          have : (L + p - k) * T + k * T = (L + p) * T := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have : (L + p) * T = L * T + p * T := Nat.add_mul L p T
          omega
        have hz : (((L * T + (p * T + q) : ℕ) : ZMod (L * T))) =
            (((p * T + q : ℕ) : ZMod (L * T))) := by
          rw [Nat.cast_add, ZMod.natCast_self, zero_add]
        rw [← hz]
        have hc := congrArg (fun x : ℕ ↦ (x : ZMod (L * T))) hnat
        rw [Nat.cast_add ((L + p - k) * T + (q - l)) (k * T + l)] at hc
        exact sub_eq_of_eq_add hc
      rw [hsub_eq, slowTimeMask_natCast mTilde _ hd_lt]
      have hdiv : ((L + p - k) * T + (q - l)) / T = L + p - k := by
        rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt (by omega : q - l < T), add_zero]
      rw [hdiv, Nat.cast_sub (by omega : k ≤ L + p), Nat.cast_add, ZMod.natCast_self, zero_add]
  · by_cases hkp : k + 1 ≤ p
    · have hd_lt : (p - (k + 1)) * T + (T + q - l) < L * T := by
        have : p - (k + 1) < L := by omega
        have : T + q - l < T := by omega
        nlinarith
      have hsub_eq : (((p * T + q : ℕ) : ZMod (L * T)) - ((k * T + l : ℕ) : ZMod (L * T))) =
          (((p - (k + 1)) * T + (T + q - l) : ℕ) : ZMod (L * T)) := by
        have hnat : p * T + q = ((p - (k + 1)) * T + (T + q - l)) + (k * T + l) := by
          have : (p - (k + 1)) * T + (k + 1) * T = p * T := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hkp]
          have : (k + 1) * T = k * T + T := by rw [Nat.add_mul, one_mul]
          omega
        have hc := congrArg (fun x : ℕ ↦ (x : ZMod (L * T))) hnat
        rw [Nat.cast_add ((p - (k + 1)) * T + (T + q - l)) (k * T + l)] at hc
        exact sub_eq_of_eq_add hc
      rw [hsub_eq, slowTimeMask_natCast mTilde _ hd_lt]
      have hdiv : ((p - (k + 1)) * T + (T + q - l)) / T = p - (k + 1) := by
        rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt (by omega : T + q - l < T), add_zero]
      rw [hdiv, Nat.cast_sub hkp]
    · have hd_lt : (L + p - (k + 1)) * T + (T + q - l) < L * T := by
        have : L + p - (k + 1) < L := by omega
        have : T + q - l < T := by omega
        nlinarith
      have hsub_eq : (((p * T + q : ℕ) : ZMod (L * T)) - ((k * T + l : ℕ) : ZMod (L * T))) =
          (((L + p - (k + 1)) * T + (T + q - l) : ℕ) : ZMod (L * T)) := by
        have hnat : L * T + (p * T + q) = ((L + p - (k + 1)) * T + (T + q - l)) + (k * T + l) := by
          have : (L + p - (k + 1)) * T + (k + 1) * T = (L + p) * T := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have : (L + p) * T = L * T + p * T := Nat.add_mul L p T
          have : (k + 1) * T = k * T + T := by rw [Nat.add_mul, one_mul]
          omega
        have hz : (((L * T + (p * T + q) : ℕ) : ZMod (L * T))) =
            (((p * T + q : ℕ) : ZMod (L * T))) := by
          rw [Nat.cast_add, ZMod.natCast_self, zero_add]
        rw [← hz]
        have hc := congrArg (fun x : ℕ ↦ (x : ZMod (L * T))) hnat
        rw [Nat.cast_add ((L + p - (k + 1)) * T + (T + q - l)) (k * T + l)] at hc
        exact sub_eq_of_eq_add hc
      rw [hsub_eq, slowTimeMask_natCast mTilde _ hd_lt]
      have hdiv : ((L + p - (k + 1)) * T + (T + q - l)) / T = L + p - (k + 1) := by
        rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt (by omega : T + q - l < T), add_zero]
      rw [hdiv, Nat.cast_sub (by omega : k + 1 ≤ L + p), Nat.cast_add, ZMod.natCast_self, zero_add]

private lemma sum_zmod_mul_split {L T : ℕ} [NeZero L] [NeZero T] (f : ZMod (L * T) → ℝ) :
    ∑ n : ZMod (L * T), f n =
      ∑ p ∈ Finset.range L, ∑ q ∈ Finset.range T, f ((p * T + q : ℕ) : ZMod (L * T)) := by
  have hT : 0 < T := NeZero.pos T
  have hrange : (∑ n : ZMod (L * T), f n) = ∑ n ∈ Finset.range (L * T), f (n : ZMod (L * T)) := by
    refine Finset.sum_nbij' (fun n ↦ ZMod.val n) (fun n ↦ (n : ZMod (L * T))) ?_ ?_ ?_ ?_ ?_
    · intro n _; exact Finset.mem_range.mpr (ZMod.val_lt n)
    · intro n _; exact Finset.mem_univ _
    · intro n _; exact ZMod.natCast_zmod_val n
    · intro n hn; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)
    · intro n _; rw [ZMod.natCast_zmod_val]
  rw [hrange, ← Finset.sum_product']
  refine Finset.sum_nbij' (t := Finset.range L ×ˢ Finset.range T)
    (fun n ↦ (n / T, n % T)) (fun pq ↦ pq.1 * T + pq.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_range] at hn
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith)),
      Finset.mem_range.mpr (Nat.mod_lt n hT)⟩
  · intro pq hpq
    rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
    rw [Finset.mem_range] at hp hq ⊢
    nlinarith
  · intro n _; exact Nat.div_add_mod' n T
  · intro pq hpq
    rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
    rw [Finset.mem_range] at hp hq
    ext
    · rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt hq, add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  · intro n _; exact congrArg (fun x : ℕ ↦ f (x : ZMod (L * T))) (Nat.div_add_mod' n T).symm

private lemma sum_range_eq_zmod {L : ℕ} [NeZero L] (g : ZMod L → ℝ) :
    ∑ p ∈ Finset.range L, g (p : ZMod L) = ∑ p : ZMod L, g p := by
  refine Finset.sum_nbij' (fun p ↦ (p : ZMod L)) (fun p ↦ ZMod.val p) ?_ ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_univ _
  · intro p _; exact Finset.mem_range.mpr (ZMod.val_lt p)
  · intro p hp; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hp)
  · intro p _; exact ZMod.natCast_zmod_val p
  · intro p _; rfl

/-- **Proposition 8 (`prop:mask_ccs`, `main.tex:648-661`)**: under the piecewise-constant slow-time
mask `m_t = \tilde{m}_t \otimes 1_T` of length `N = L T`, the mask cross-correlation sequence
interpolates linearly within each slow-time interval `k T + l` (`0 ≤ k < L`, `0 ≤ l < T`):
`a_{kT + l} = T \tilde{a}_k + l (\tilde{a}_{k+1} - \tilde{a}_k)`. -/
theorem slowTime_maskCrossCorr_eq {L T : ℕ} [NeZero L] [NeZero T] (mTilde : ZMod L → ℝ)
    {k l : ℕ} (hk : k < L) (hl : l < T) :
    maskCrossCorr (slowTimeMask L T mTilde) ((k * T + l : ℕ) : ZMod (L * T)) =
      (T : ℝ) * maskCrossCorr mTilde (k : ZMod L) +
        (l : ℝ) * (maskCrossCorr mTilde ((k + 1 : ℕ) : ZMod L) -
          maskCrossCorr mTilde (k : ZMod L)) := by
  have hT : 0 < T := NeZero.pos T
  rw [maskCrossCorr_apply, sum_zmod_mul_split]
  have hinner : ∀ p ∈ Finset.range L,
      (∑ q ∈ Finset.range T,
        (1 - slowTimeMask L T mTilde ((p * T + q : ℕ) : ZMod (L * T))) *
          slowTimeMask L T mTilde (((p * T + q : ℕ) : ZMod (L * T)) -
            ((k * T + l : ℕ) : ZMod (L * T)))) =
      (1 - mTilde (p : ZMod L)) *
        ((T : ℝ) * mTilde ((p : ZMod L) - (k : ZMod L)) +
          (l : ℝ) * (mTilde ((p : ZMod L) - ((k + 1 : ℕ) : ZMod L)) -
            mTilde ((p : ZMod L) - (k : ZMod L)))) := by
    intro p hp
    rw [Finset.mem_range] at hp
    have hq_congr :
        (∑ q ∈ Finset.range T,
          (1 - slowTimeMask L T mTilde ((p * T + q : ℕ) : ZMod (L * T))) *
            slowTimeMask L T mTilde (((p * T + q : ℕ) : ZMod (L * T)) -
              ((k * T + l : ℕ) : ZMod (L * T)))) =
        (1 - mTilde (p : ZMod L)) *
          ∑ q ∈ Finset.range T,
            if l ≤ q then mTilde ((p : ZMod L) - (k : ZMod L))
            else mTilde ((p : ZMod L) - ((k + 1 : ℕ) : ZMod L)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.mem_range] at hq
      have hpq_lt : p * T + q < L * T := by nlinarith
      rw [slowTimeMask_natCast mTilde _ hpq_lt,
        slowTimeMask_sub_natCast mTilde hp hq hk hl]
      have hdiv : (p * T + q) / T = p := by
        rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt hq, add_zero]
      rw [hdiv]
    rw [hq_congr]
    congr 1
    rw [range_eq_union_Ico (Nat.le_of_lt hl), Finset.sum_union disjoint_range_Ico_of_le]
    have hlow : (∑ q ∈ Finset.range l,
        if l ≤ q then mTilde ((p : ZMod L) - (k : ZMod L))
        else mTilde ((p : ZMod L) - ((k + 1 : ℕ) : ZMod L))) =
        (l : ℝ) * mTilde ((p : ZMod L) - ((k + 1 : ℕ) : ZMod L)) := by
      have hcongr : ∀ q ∈ Finset.range l,
          (if l ≤ q then mTilde ((p : ZMod L) - (k : ZMod L))
           else mTilde ((p : ZMod L) - ((k + 1 : ℕ) : ZMod L))) =
            mTilde ((p : ZMod L) - ((k + 1 : ℕ) : ZMod L)) := by
        intro q hq
        exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr (Finset.mem_range.mp hq))
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hhigh : (∑ q ∈ Finset.Ico l T,
        if l ≤ q then mTilde ((p : ZMod L) - (k : ZMod L))
        else mTilde ((p : ZMod L) - ((k + 1 : ℕ) : ZMod L))) =
        ((T : ℝ) - (l : ℝ)) * mTilde ((p : ZMod L) - (k : ZMod L)) := by
      have hcongr : ∀ q ∈ Finset.Ico l T,
          (if l ≤ q then mTilde ((p : ZMod L) - (k : ZMod L))
           else mTilde ((p : ZMod L) - ((k + 1 : ℕ) : ZMod L))) =
            mTilde ((p : ZMod L) - (k : ZMod L)) := by
        intro q hq; exact ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_Ico.mp hq).1 hnot
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, Nat.cast_sub (Nat.le_of_lt hl)]
    rw [hlow, hhigh]
    ring
  rw [Finset.sum_congr rfl hinner]
  have hsum_zmod :
      (∑ p ∈ Finset.range L, (1 - mTilde (p : ZMod L)) *
        ((T : ℝ) * mTilde ((p : ZMod L) - (k : ZMod L)) +
          (l : ℝ) * (mTilde ((p : ZMod L) - ((k + 1 : ℕ) : ZMod L)) -
            mTilde ((p : ZMod L) - (k : ZMod L))))) =
      ∑ p : ZMod L, (1 - mTilde p) *
        ((T : ℝ) * mTilde (p - (k : ZMod L)) +
          (l : ℝ) * (mTilde (p - ((k + 1 : ℕ) : ZMod L)) - mTilde (p - (k : ZMod L)))) :=
    sum_range_eq_zmod fun p : ZMod L ↦ (1 - mTilde p) *
      ((T : ℝ) * mTilde (p - (k : ZMod L)) +
        (l : ℝ) * (mTilde (p - ((k + 1 : ℕ) : ZMod L)) - mTilde (p - (k : ZMod L))))
  rw [hsum_zmod, maskCrossCorr_apply, maskCrossCorr_apply]
  have hlin : ∀ p : ZMod L,
      (1 - mTilde p) *
        ((T : ℝ) * mTilde (p - (k : ZMod L)) +
          (l : ℝ) * (mTilde (p - ((k + 1 : ℕ) : ZMod L)) - mTilde (p - (k : ZMod L)))) =
      (T : ℝ) * ((1 - mTilde p) * mTilde (p - (k : ZMod L))) +
        (l : ℝ) * ((1 - mTilde p) * mTilde (p - ((k + 1 : ℕ) : ZMod L)) -
          (1 - mTilde p) * mTilde (p - (k : ZMod L))) := by
    intro p; ring
  simp_rw [hlin]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- **Blind-zone ideality (`\eqref{blind_zone}`, `main.tex:663-673`)**: when `mTilde` is
mainlobe-fluctuation-ideal, the slow-time mask `slowTimeMask L T mTilde` has constant mask
cross-correlation `T c` across the entire non-blind range `Finset.Icc T ((L - 1) * T)`
(the complement of `slowTimeBlindZone L T` in `Finset.range (L * T)`). -/
theorem slowTime_maskCrossCorr_const_off_blindZone {L T : ℕ} [NeZero L] [NeZero T] (hL : 2 ≤ L)
    {mTilde : ZMod L → ℝ} (hideal : IsMainlobeFluctuationIdeal mTilde) :
    ∃ c : ℝ, ∀ i ∈ Finset.Icc T ((L - 1) * T),
      maskCrossCorr (slowTimeMask L T mTilde) (i : ZMod (L * T)) = (T : ℝ) * c := by
  have hT : 0 < T := NeZero.pos T
  rcases (isMainlobeFluctuationIdeal_def mTilde).mp hideal with ⟨c, hc⟩
  refine ⟨c, fun i hi ↦ ?_⟩
  rw [Finset.mem_Icc] at hi
  let k : ℕ := i / T
  let l : ℕ := i % T
  have hi_eq : i = k * T + l := by
    dsimp only [k, l]; rw [Nat.mul_comm]; exact (Nat.div_add_mod i T).symm
  have hk_ge : 1 ≤ k := Nat.div_pos hi.1 hT
  have hl_lt : l < T := Nat.mod_lt i hT
  have hk_le : k ≤ L - 1 := by
    have hmul : k * T ≤ i := by linarith
    have : k * T ≤ (L - 1) * T := le_trans hmul hi.2
    exact Nat.le_of_mul_le_mul_right this hT
  rw [hi_eq, slowTime_maskCrossCorr_eq mTilde (by omega : k < L) hl_lt]
  have hck : maskCrossCorr mTilde (k : ZMod L) = c :=
    hc k (Finset.mem_Ico.mpr ⟨hk_ge, by omega⟩)
  rw [hck]
  by_cases hl0 : l = 0
  · simp [hl0]
  · have hk_lt_sub : k < L - 1 := by
      by_contra hge
      have hkeq : k = L - 1 := by omega
      rw [hkeq] at hi_eq
      omega
    have hck1 : maskCrossCorr mTilde ((k + 1 : ℕ) : ZMod L) = c :=
      hc (k + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rw [hck1, sub_self, mul_zero, add_zero]

/-- **Remark (`\eqref{rgi_1st}`, `main.tex:639-645, 669-673`)**: if `mTilde` is
mainlobe-fluctuation-ideal, then `slowTimeMask L T mTilde` is first-order mainlobe-fluctuation-ideal
on the non-blind index set `Bbar = (Finset.Icc T ((L - 1) * T)).image Nat.cast`. -/
theorem slowTime_firstOrder_ideal_off_blindZone {L T : ℕ} [NeZero L] [NeZero T] (hL : 2 ≤ L)
    {mTilde : ZMod L → ℝ} (hideal : IsMainlobeFluctuationIdeal mTilde) :
    let Bbar : Finset (ZMod (L * T)) :=
      (Finset.Icc T ((L - 1) * T)).image fun i : ℕ ↦ (i : ZMod (L * T))
    ∀ j ∈ Bbar,
      maskCrossCorr (slowTimeMask L T mTilde) j =
        (∑ l ∈ Bbar, maskCrossCorr (slowTimeMask L T mTilde) l) / (Bbar.card : ℝ) := by
  intro Bbar j hj
  rcases slowTime_maskCrossCorr_const_off_blindZone (L := L) (T := T) hL hideal with ⟨c, hc⟩
  have hconst : ∀ z ∈ Bbar, maskCrossCorr (slowTimeMask L T mTilde) z = (T : ℝ) * c := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    exact hc i hi
  have hB_ne : Bbar.Nonempty := ⟨j, hj⟩
  have hcard_ne : (Bbar.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hB_ne)
  rw [hconst j hj, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hcard_ne]

/-- **Remark (`main.tex:644`)**: under constant-modulus constellations (`μ₄ = 1`) and a
mainlobe-fluctuation-ideal slow-time mask `mTilde`, the expected partial RGI vanishes identically
outside the blind zone. -/
theorem slowTime_expected_partial_rgi_eq_zero_of_constModulus {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L T : ℕ} [NeZero L] [NeZero T] (hL : 2 ≤ L)
    {mTilde : ZMod L → ℝ} (hm : IsBinaryMask mTilde)
    (hideal : IsMainlobeFluctuationIdeal mTilde)
    {x : ZMod (L * T) → Ω → ℂ} (hValid : IsValidConstellation P x 1) :
    let Bbar : Finset (ZMod (L * T)) :=
      (Finset.Icc T ((L - 1) * T)).image fun i : ℕ ↦ (i : ZMod (L * T))
    ∀ k ∈ Bbar,
      ∫ ω, (cyclicMainlobe (slowTimeMask L T mTilde) (fun z ↦ x z ω) k -
        (∑ l ∈ Bbar, cyclicMainlobe (slowTimeMask L T mTilde) (fun z ↦ x z ω) l) /
          (Bbar.card : ℝ)) ^ 2 ∂P = 0 := by
  intro Bbar k hk
  have hm_st : IsBinaryMask (slowTimeMask L T mTilde) :=
    isBinaryMask_iff.mpr fun n ↦ by rw [slowTimeMask_apply]; exact isBinaryMask_iff.mp hm _
  have hB_ne : Bbar.Nonempty := ⟨k, hk⟩
  rw [expected_partial_rgi_ideal hm_st hValid hB_ne
    (slowTime_firstOrder_ideal_off_blindZone hL hideal) hk]
  ring

/-- **Corollary 2 (`coro:sidelobe2d_st`, exact piecewise-bilinear form, `main.tex:677-696`)**:
for a slow-time transmission mask `m = \tilde{m}_t \otimes 1_T` of length `N = L T` and offsets
`0 ≤ l₁, l₂ < T`, the range sidelobe matrix entry `R_{k₁ T + l₁, k₂ T + l₂}` equals the
piecewise-bilinear interpolation of the slow-time sidelobe matrix `\tilde{a}_{k₁, k₂}`. -/
theorem slowTime_sidelobeMatrix_eq {L T : ℕ} [NeZero L] [NeZero T] (mTilde : ZMod L → ℝ)
    {k₁ k₂ l₁ l₂ : ℕ} (hk₁ : k₁ < L) (hk₂ : k₂ < L) (hl₁ : l₁ < T) (hl₂ : l₂ < T) :
    sidelobeMatrix (slowTimeMask L T mTilde)
      ((k₁ * T + l₁ : ℕ) : ZMod (L * T)) ((k₂ * T + l₂ : ℕ) : ZMod (L * T)) =
      (T : ℝ) * slowTimeSidelobe mTilde (k₁ : ZMod L) (k₂ : ZMod L) +
        (l₁ : ℝ) * (slowTimeSidelobe mTilde ((k₁ + 1 : ℕ) : ZMod L) (k₂ : ZMod L) -
          slowTimeSidelobe mTilde (k₁ : ZMod L) (k₂ : ZMod L)) +
        (l₂ : ℝ) * (slowTimeSidelobe mTilde (k₁ : ZMod L) ((k₂ + 1 : ℕ) : ZMod L) -
          slowTimeSidelobe mTilde (k₁ : ZMod L) (k₂ : ZMod L)) +
        ((min l₁ l₂ : ℕ) : ℝ) *
          (slowTimeSidelobe mTilde ((k₁ + 1 : ℕ) : ZMod L) ((k₂ + 1 : ℕ) : ZMod L) -
            slowTimeSidelobe mTilde ((k₁ + 1 : ℕ) : ZMod L) (k₂ : ZMod L) -
            slowTimeSidelobe mTilde (k₁ : ZMod L) ((k₂ + 1 : ℕ) : ZMod L) +
            slowTimeSidelobe mTilde (k₁ : ZMod L) (k₂ : ZMod L)) := by
  have hT : 0 < T := NeZero.pos T
  rw [sidelobeMatrix_apply, sum_zmod_mul_split]
  let a00 : ZMod L → ℝ := fun p ↦ mTilde (p - (k₁ : ZMod L)) * mTilde (p - (k₂ : ZMod L))
  let a10 : ZMod L → ℝ := fun p ↦
    mTilde (p - ((k₁ + 1 : ℕ) : ZMod L)) * mTilde (p - (k₂ : ZMod L))
  let a01 : ZMod L → ℝ := fun p ↦
    mTilde (p - (k₁ : ZMod L)) * mTilde (p - ((k₂ + 1 : ℕ) : ZMod L))
  let a11 : ZMod L → ℝ := fun p ↦
    mTilde (p - ((k₁ + 1 : ℕ) : ZMod L)) * mTilde (p - ((k₂ + 1 : ℕ) : ZMod L))
  have hinner : ∀ p ∈ Finset.range L,
      (∑ q ∈ Finset.range T,
        (1 - slowTimeMask L T mTilde ((p * T + q : ℕ) : ZMod (L * T))) *
          slowTimeMask L T mTilde (((p * T + q : ℕ) : ZMod (L * T)) -
            ((k₁ * T + l₁ : ℕ) : ZMod (L * T))) *
          slowTimeMask L T mTilde (((p * T + q : ℕ) : ZMod (L * T)) -
            ((k₂ * T + l₂ : ℕ) : ZMod (L * T)))) =
      (1 - mTilde (p : ZMod L)) *
        ((T : ℝ) * a00 (p : ZMod L) +
          (l₁ : ℝ) * (a10 (p : ZMod L) - a00 (p : ZMod L)) +
          (l₂ : ℝ) * (a01 (p : ZMod L) - a00 (p : ZMod L)) +
          ((min l₁ l₂ : ℕ) : ℝ) *
            (a11 (p : ZMod L) - a10 (p : ZMod L) - a01 (p : ZMod L) + a00 (p : ZMod L))) := by
    intro p hp
    rw [Finset.mem_range] at hp
    have hq_congr :
        (∑ q ∈ Finset.range T,
          (1 - slowTimeMask L T mTilde ((p * T + q : ℕ) : ZMod (L * T))) *
            slowTimeMask L T mTilde (((p * T + q : ℕ) : ZMod (L * T)) -
              ((k₁ * T + l₁ : ℕ) : ZMod (L * T))) *
            slowTimeMask L T mTilde (((p * T + q : ℕ) : ZMod (L * T)) -
              ((k₂ * T + l₂ : ℕ) : ZMod (L * T)))) =
        (1 - mTilde (p : ZMod L)) *
          ∑ q ∈ Finset.range T,
            (if l₁ ≤ q then mTilde ((p : ZMod L) - (k₁ : ZMod L))
             else mTilde ((p : ZMod L) - ((k₁ + 1 : ℕ) : ZMod L))) *
            (if l₂ ≤ q then mTilde ((p : ZMod L) - (k₂ : ZMod L))
             else mTilde ((p : ZMod L) - ((k₂ + 1 : ℕ) : ZMod L))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.mem_range] at hq
      have hpq_lt : p * T + q < L * T := by nlinarith
      rw [slowTimeMask_natCast mTilde _ hpq_lt,
        slowTimeMask_sub_natCast mTilde hp hq hk₁ hl₁,
        slowTimeMask_sub_natCast mTilde hp hq hk₂ hl₂]
      have hdiv : (p * T + q) / T = p := by
        rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt hq, add_zero]
      rw [hdiv, mul_assoc]
    rw [hq_congr]
    congr 1
    rcases le_total l₁ l₂ with h12 | h21
    · rw [Nat.min_eq_left h12, range_eq_union_Ico (Nat.le_of_lt hl₂),
        Finset.sum_union disjoint_range_Ico_of_le, range_eq_union_Ico h12,
        Finset.sum_union disjoint_range_Ico_of_le]
      have hs1 : (∑ q ∈ Finset.range l₁,
          (if l₁ ≤ q then mTilde ((p : ZMod L) - (k₁ : ZMod L))
           else mTilde ((p : ZMod L) - ((k₁ + 1 : ℕ) : ZMod L))) *
          (if l₂ ≤ q then mTilde ((p : ZMod L) - (k₂ : ZMod L))
           else mTilde ((p : ZMod L) - ((k₂ + 1 : ℕ) : ZMod L)))) =
          (l₁ : ℝ) * a11 (p : ZMod L) := by
        have hcongr : ∀ q ∈ Finset.range l₁,
            (if l₁ ≤ q then mTilde ((p : ZMod L) - (k₁ : ZMod L))
             else mTilde ((p : ZMod L) - ((k₁ + 1 : ℕ) : ZMod L))) *
            (if l₂ ≤ q then mTilde ((p : ZMod L) - (k₂ : ZMod L))
             else mTilde ((p : ZMod L) - ((k₂ + 1 : ℕ) : ZMod L))) = a11 (p : ZMod L) := by
          intro q hq
          have hq' := Finset.mem_range.mp hq
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hq'),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (lt_of_lt_of_le hq' h12))]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hs2 : (∑ q ∈ Finset.Ico l₁ l₂,
          (if l₁ ≤ q then mTilde ((p : ZMod L) - (k₁ : ZMod L))
           else mTilde ((p : ZMod L) - ((k₁ + 1 : ℕ) : ZMod L))) *
          (if l₂ ≤ q then mTilde ((p : ZMod L) - (k₂ : ZMod L))
           else mTilde ((p : ZMod L) - ((k₂ + 1 : ℕ) : ZMod L)))) =
          ((l₂ : ℝ) - (l₁ : ℝ)) * a01 (p : ZMod L) := by
        have hcongr : ∀ q ∈ Finset.Ico l₁ l₂,
            (if l₁ ≤ q then mTilde ((p : ZMod L) - (k₁ : ZMod L))
             else mTilde ((p : ZMod L) - ((k₁ + 1 : ℕ) : ZMod L))) *
            (if l₂ ≤ q then mTilde ((p : ZMod L) - (k₂ : ZMod L))
             else mTilde ((p : ZMod L) - ((k₂ + 1 : ℕ) : ZMod L))) = a01 (p : ZMod L) := by
          intro q hq
          rcases Finset.mem_Ico.mp hq with ⟨hq1, hq2⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hq1 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hq2)]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico,
          nsmul_eq_mul, Nat.cast_sub h12]
      have hs3 : (∑ q ∈ Finset.Ico l₂ T,
          (if l₁ ≤ q then mTilde ((p : ZMod L) - (k₁ : ZMod L))
           else mTilde ((p : ZMod L) - ((k₁ + 1 : ℕ) : ZMod L))) *
          (if l₂ ≤ q then mTilde ((p : ZMod L) - (k₂ : ZMod L))
           else mTilde ((p : ZMod L) - ((k₂ + 1 : ℕ) : ZMod L)))) =
          ((T : ℝ) - (l₂ : ℝ)) * a00 (p : ZMod L) := by
        have hcongr : ∀ q ∈ Finset.Ico l₂ T,
            (if l₁ ≤ q then mTilde ((p : ZMod L) - (k₁ : ZMod L))
             else mTilde ((p : ZMod L) - ((k₁ + 1 : ℕ) : ZMod L))) *
            (if l₂ ≤ q then mTilde ((p : ZMod L) - (k₂ : ZMod L))
             else mTilde ((p : ZMod L) - ((k₂ + 1 : ℕ) : ZMod L))) = a00 (p : ZMod L) := by
          intro q hq
          have hq2 := (Finset.mem_Ico.mp hq).1
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_trans h12 hq2) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hq2 h]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico,
          nsmul_eq_mul, Nat.cast_sub (Nat.le_of_lt hl₂)]
      rw [hs1, hs2, hs3]
      ring
    · rw [Nat.min_eq_right h21, range_eq_union_Ico (Nat.le_of_lt hl₁),
        Finset.sum_union disjoint_range_Ico_of_le, range_eq_union_Ico h21,
        Finset.sum_union disjoint_range_Ico_of_le]
      have hs1 : (∑ q ∈ Finset.range l₂,
          (if l₁ ≤ q then mTilde ((p : ZMod L) - (k₁ : ZMod L))
           else mTilde ((p : ZMod L) - ((k₁ + 1 : ℕ) : ZMod L))) *
          (if l₂ ≤ q then mTilde ((p : ZMod L) - (k₂ : ZMod L))
           else mTilde ((p : ZMod L) - ((k₂ + 1 : ℕ) : ZMod L)))) =
          (l₂ : ℝ) * a11 (p : ZMod L) := by
        have hcongr : ∀ q ∈ Finset.range l₂,
            (if l₁ ≤ q then mTilde ((p : ZMod L) - (k₁ : ZMod L))
             else mTilde ((p : ZMod L) - ((k₁ + 1 : ℕ) : ZMod L))) *
            (if l₂ ≤ q then mTilde ((p : ZMod L) - (k₂ : ZMod L))
             else mTilde ((p : ZMod L) - ((k₂ + 1 : ℕ) : ZMod L))) = a11 (p : ZMod L) := by
          intro q hq
          have hq' := Finset.mem_range.mp hq
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (lt_of_lt_of_le hq' h21)),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hq')]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hs2 : (∑ q ∈ Finset.Ico l₂ l₁,
          (if l₁ ≤ q then mTilde ((p : ZMod L) - (k₁ : ZMod L))
           else mTilde ((p : ZMod L) - ((k₁ + 1 : ℕ) : ZMod L))) *
          (if l₂ ≤ q then mTilde ((p : ZMod L) - (k₂ : ZMod L))
           else mTilde ((p : ZMod L) - ((k₂ + 1 : ℕ) : ZMod L)))) =
          ((l₁ : ℝ) - (l₂ : ℝ)) * a10 (p : ZMod L) := by
        have hcongr : ∀ q ∈ Finset.Ico l₂ l₁,
            (if l₁ ≤ q then mTilde ((p : ZMod L) - (k₁ : ZMod L))
             else mTilde ((p : ZMod L) - ((k₁ + 1 : ℕ) : ZMod L))) *
            (if l₂ ≤ q then mTilde ((p : ZMod L) - (k₂ : ZMod L))
             else mTilde ((p : ZMod L) - ((k₂ + 1 : ℕ) : ZMod L))) = a10 (p : ZMod L) := by
          intro q hq
          rcases Finset.mem_Ico.mp hq with ⟨hq2, hq1⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hq1),
            ite_eq_left_iff.mpr fun h ↦ absurd hq2 h]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico,
          nsmul_eq_mul, Nat.cast_sub h21]
      have hs3 : (∑ q ∈ Finset.Ico l₁ T,
          (if l₁ ≤ q then mTilde ((p : ZMod L) - (k₁ : ZMod L))
           else mTilde ((p : ZMod L) - ((k₁ + 1 : ℕ) : ZMod L))) *
          (if l₂ ≤ q then mTilde ((p : ZMod L) - (k₂ : ZMod L))
           else mTilde ((p : ZMod L) - ((k₂ + 1 : ℕ) : ZMod L)))) =
          ((T : ℝ) - (l₁ : ℝ)) * a00 (p : ZMod L) := by
        have hcongr : ∀ q ∈ Finset.Ico l₁ T,
            (if l₁ ≤ q then mTilde ((p : ZMod L) - (k₁ : ZMod L))
             else mTilde ((p : ZMod L) - ((k₁ + 1 : ℕ) : ZMod L))) *
            (if l₂ ≤ q then mTilde ((p : ZMod L) - (k₂ : ZMod L))
             else mTilde ((p : ZMod L) - ((k₂ + 1 : ℕ) : ZMod L))) = a00 (p : ZMod L) := by
          intro q hq
          have hq1 := (Finset.mem_Ico.mp hq).1
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hq1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd (le_trans h21 hq1) h]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico,
          nsmul_eq_mul, Nat.cast_sub (Nat.le_of_lt hl₁)]
      rw [hs1, hs2, hs3]
      ring
  rw [Finset.sum_congr rfl hinner]
  have hsum_zmod :
      (∑ p ∈ Finset.range L, (1 - mTilde (p : ZMod L)) *
        ((T : ℝ) * a00 (p : ZMod L) + (l₁ : ℝ) * (a10 (p : ZMod L) - a00 (p : ZMod L)) +
          (l₂ : ℝ) * (a01 (p : ZMod L) - a00 (p : ZMod L)) +
          ((min l₁ l₂ : ℕ) : ℝ) *
            (a11 (p : ZMod L) - a10 (p : ZMod L) - a01 (p : ZMod L) + a00 (p : ZMod L)))) =
      ∑ p : ZMod L, (1 - mTilde p) *
        ((T : ℝ) * a00 p + (l₁ : ℝ) * (a10 p - a00 p) +
          (l₂ : ℝ) * (a01 p - a00 p) +
          ((min l₁ l₂ : ℕ) : ℝ) * (a11 p - a10 p - a01 p + a00 p)) :=
    sum_range_eq_zmod fun p : ZMod L ↦ (1 - mTilde p) *
      ((T : ℝ) * a00 p + (l₁ : ℝ) * (a10 p - a00 p) +
        (l₂ : ℝ) * (a01 p - a00 p) +
        ((min l₁ l₂ : ℕ) : ℝ) * (a11 p - a10 p - a01 p + a00 p))
  rw [hsum_zmod]
  simp only [slowTimeSidelobe_apply]
  have hlin : ∀ p : ZMod L,
      (1 - mTilde p) *
        ((T : ℝ) * a00 p + (l₁ : ℝ) * (a10 p - a00 p) + (l₂ : ℝ) * (a01 p - a00 p) +
          ((min l₁ l₂ : ℕ) : ℝ) * (a11 p - a10 p - a01 p + a00 p)) =
      (T : ℝ) * ((1 - mTilde p) * a00 p) +
        (l₁ : ℝ) * ((1 - mTilde p) * a10 p - (1 - mTilde p) * a00 p) +
        (l₂ : ℝ) * ((1 - mTilde p) * a01 p - (1 - mTilde p) * a00 p) +
        ((min l₁ l₂ : ℕ) : ℝ) *
          ((1 - mTilde p) * a11 p - (1 - mTilde p) * a10 p -
            (1 - mTilde p) * a01 p + (1 - mTilde p) * a00 p) := by
    intro p; ring
  simp_rw [hlin]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [a00, a10, a01, a11, mul_assoc]

/-- **Corollary 2 (`coro:sidelobe2d_st`, linear specialization `\eqref{st_esl}`)**: when the
bilinear cross-difference vanishes (for instance when `l₁ = 0` or `l₂ = 0`), the slow-time
sidelobe matrix reduces to the linear interpolation
`T \tilde{a}_{k₁, k₂} + l₁ d^{(1)}_{k₁, k₂} + l₂ d^{(2)}_{k₁, k₂}`. -/
theorem slowTime_sidelobeMatrix_eq_linear_of_zero_crossDiff {L T : ℕ} [NeZero L] [NeZero T]
    (mTilde : ZMod L → ℝ) {k₁ k₂ l₁ l₂ : ℕ} (hk₁ : k₁ < L) (hk₂ : k₂ < L)
    (hl₁ : l₁ < T) (hl₂ : l₂ < T)
    (hcross :
      slowTimeSidelobe mTilde ((k₁ + 1 : ℕ) : ZMod L) ((k₂ + 1 : ℕ) : ZMod L) -
        slowTimeSidelobe mTilde ((k₁ + 1 : ℕ) : ZMod L) (k₂ : ZMod L) -
        slowTimeSidelobe mTilde (k₁ : ZMod L) ((k₂ + 1 : ℕ) : ZMod L) +
        slowTimeSidelobe mTilde (k₁ : ZMod L) (k₂ : ZMod L) = 0) :
    sidelobeMatrix (slowTimeMask L T mTilde)
      ((k₁ * T + l₁ : ℕ) : ZMod (L * T)) ((k₂ * T + l₂ : ℕ) : ZMod (L * T)) =
      (T : ℝ) * slowTimeSidelobe mTilde (k₁ : ZMod L) (k₂ : ZMod L) +
        (l₁ : ℝ) * (slowTimeSidelobe mTilde ((k₁ + 1 : ℕ) : ZMod L) (k₂ : ZMod L) -
          slowTimeSidelobe mTilde (k₁ : ZMod L) (k₂ : ZMod L)) +
        (l₂ : ℝ) * (slowTimeSidelobe mTilde (k₁ : ZMod L) ((k₂ + 1 : ℕ) : ZMod L) -
          slowTimeSidelobe mTilde (k₁ : ZMod L) (k₂ : ZMod L)) := by
  rw [slowTime_sidelobeMatrix_eq mTilde hk₁ hk₂ hl₁ hl₂, hcross, mul_zero, add_zero]

/-- **Corollary 2 (`coro:sidelobe2d_st`, `\eqref{st_esl}` for expected sidelobes)**: for valid
i.i.d.
constellation symbols and distinct range bins `k₁ T + l₁ ≠ k₂ T + l₂` in `{1, ..., LT - 1}`,
`𝔼[|r_{k₁ T + l₁, k₂ T + l₂}|^2]` equals the slow-time piecewise-bilinear sidelobe formula. -/
theorem slowTime_expected_correlatorOutput_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L T : ℕ} [NeZero L] [NeZero T] {mTilde : ZMod L → ℝ} (hm : IsBinaryMask mTilde)
    {x : ℤ → Ω → ℂ} {μ₄ : ℝ} (hValid : IsValidConstellation P x μ₄) {k₁ k₂ l₁ l₂ : ℕ}
    (hk₁ : k₁ < L) (hk₂ : k₂ < L) (hl₁ : l₁ < T) (hl₂ : l₂ < T)
    (hne : k₁ * T + l₁ ≠ k₂ * T + l₂) :
    ∫ ω, ‖correlatorOutput (slowTimeMask L T mTilde) (fun z ↦ x z ω)
      (k₁ * T + l₁) (k₂ * T + l₂)‖ ^ 2 ∂P =
      (T : ℝ) * slowTimeSidelobe mTilde (k₁ : ZMod L) (k₂ : ZMod L) +
        (l₁ : ℝ) * (slowTimeSidelobe mTilde ((k₁ + 1 : ℕ) : ZMod L) (k₂ : ZMod L) -
          slowTimeSidelobe mTilde (k₁ : ZMod L) (k₂ : ZMod L)) +
        (l₂ : ℝ) * (slowTimeSidelobe mTilde (k₁ : ZMod L) ((k₂ + 1 : ℕ) : ZMod L) -
          slowTimeSidelobe mTilde (k₁ : ZMod L) (k₂ : ZMod L)) +
        ((min l₁ l₂ : ℕ) : ℝ) *
          (slowTimeSidelobe mTilde ((k₁ + 1 : ℕ) : ZMod L) ((k₂ + 1 : ℕ) : ZMod L) -
            slowTimeSidelobe mTilde ((k₁ + 1 : ℕ) : ZMod L) (k₂ : ZMod L) -
            slowTimeSidelobe mTilde (k₁ : ZMod L) ((k₂ + 1 : ℕ) : ZMod L) +
            slowTimeSidelobe mTilde (k₁ : ZMod L) (k₂ : ZMod L)) := by
  have hm_st : IsBinaryMask (slowTimeMask L T mTilde) :=
    isBinaryMask_iff.mpr fun n ↦ by rw [slowTimeMask_apply]; exact isBinaryMask_iff.mp hm _
  rw [expected_correlatorOutput_norm_sq hm_st hValid hne,
    slowTime_sidelobeMatrix_eq mTilde hk₁ hk₂ hl₁ hl₂]

end SlowTimeMASM

end Papers.arxiv_2502_08996
