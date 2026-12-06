module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zipeng Wang and Kenan Zhang, "Weighted inequality of integral operators induced by Hardy
kernels", arXiv:2504.09992 (v1), https://arxiv.org/abs/2504.09992. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_09992.Defs

import PaperLib.Analysis.Complex.BekolleBonami.GridGeometry
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sufficiency of the One-Weight Condition for Hardy-Kernel Operators

Formalizes Section 2.2 (the sufficiency proof) and the reverse-doubling sufficiency half of the
main remark in Zipeng Wang and Kenan Zhang, *Weighted inequality of integral operators induced by
Hardy kernels* (`arXiv:2504.09992v1`):

1. Two-sided Carleson-box area comparison, Bergman-type kernel vs. Carleson-box comparability,
   Mei's adjacent dyadic two-grid covering (`β ∈ {0, 1 / 3}`), and pointwise domination of
   `hardyKernelOp` by `dyadicBoxOp` at `β = 0` and `β = 1 / 3`.
2. Strong-type $L^p(\omega)$ boundedness of `dyadicWeightedMaximalOp` with a constant
   depending only on `p`.
3. Proof that every Euclidean doubling disk weight (`IsDoublingDiskWeight`) satisfies the
   Carleson-box reverse doubling condition (`HasReverseDoubling`), together with the
   reverse-doubling Carleson embedding theorem.
4. Bilinear pairing estimate for `weightedDyadicBoxOp`, $L^p(\omega)$ boundedness of
   `dyadicBoxOp`, and $L^p(\omega)$ boundedness of `hardyKernelOp` under reverse
   doubling (and hence under doubling) of `ω` and `dualDiskWeight p' ω` whenever
   `hardyKernelWeightChar p p' α ω < ∞`.

## Main declarations

* `len_sq_le_toReal_diskArea_carlesonSquare_and_le`: sharp area comparison
  `len ^ 2 ≤ (diskArea (carlesonSquare a len)).toReal ≤ 2 * len ^ 2`.
* `exists_carlesonSquare_mem_and_norm_one_sub_mul_star_bounds`: two-sided comparison
  between `‖1 - z * star w‖` and `(diskArea (carlesonSquare a len)).toReal ^ (1 / 2)` on a common
  Carleson square containing `z` and `w`.
* `exists_dyadicArc_zero_or_third_subset`: Mei's two-grid covering by shifted dyadic grids
  with `β ∈ {0, 1 / 3}` and `(2 : ℝ)⁻¹ ^ n ≤ 6 * len`.
* `norm_hardyKernelOp_le_dyadicBoxOp_norm`, `norm_hardyKernelOp_le_dyadicBoxOp`:
  pointwise domination of `hardyKernelOp` by the sum of `dyadicBoxOp` over `β = 0` and `β = 1 / 3`.
* `exists_dyadicWeightedMaximalOp_eLpNorm_le`: uniform $L^p(\omega)$ boundedness of
  `dyadicWeightedMaximalOp`.
* `IsDoublingDiskWeight.hasReverseDoubling`: every doubling disk weight satisfies
  `HasReverseDoubling`.
* `exists_carlesonEmbedding_tsum_le`, `exists_carlesonEmbedding_tsum_le_real`:
  weighted Carleson embedding inequality for reverse-doubling disk weights.
* `integral_weightedDyadicBoxOp_mul_le`,
  `isBoundedDyadicBoxOp_of_hasReverseDoubling`,
  `isBoundedHardyKernelOp_of_hasReverseDoubling`,
  `isBoundedHardyKernelOp_of_isDoublingDiskWeight`: sufficiency of
  `hardyKernelWeightChar p p' α ω < ∞` for $L^p(\omega)$ boundedness of `dyadicBoxOp` and
  `hardyKernelOp`.

## Source correspondence

* Zipeng Wang and Kenan Zhang, *Weighted inequality of integral operators induced by Hardy
  kernels*, `arXiv:2504.09992v1`: Section 1 (Theorem 1.1, Remark 1.1) and Section 2.2
  (Lemmas 2.2–2.4).
-/

public section

namespace Papers.arxiv_2504_09992

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

private lemma ae_mem_ball_diskArea : ∀ᵐ z ∂diskArea, z ∈ ball (0 : ℂ) 1 := by
  simpa using ae_mem_ball_diskArea_restrict Set.univ

/-! ### 1. Carleson-box area bounds, kernel comparability, Mei's covering, and dyadic domination -/

/-- Two-sided area bounds `len ^ 2 ≤ (diskArea (carlesonSquare a len)).toReal ≤ 2 * len ^ 2` for
any Carleson square of normalized arc length `0 ≤ len ≤ 1`. -/
theorem len_sq_le_toReal_diskArea_carlesonSquare_and_le {a len : ℝ}
    (hlen0 : 0 ≤ len) (hlen1 : len ≤ 1) :
    len ^ 2 ≤ (diskArea (carlesonSquare a len)).toReal ∧
      (diskArea (carlesonSquare a len)).toReal ≤ 2 * len ^ 2 := by
  have hid : len * (1 - (1 - len) ^ 2) = len ^ 2 * (2 - len) := by ring
  have hnn : 0 ≤ len * (1 - (1 - len) ^ 2) := by rw [hid]; nlinarith [sq_nonneg len]
  rw [diskArea_carlesonSquare hlen0 hlen1, ENNReal.toReal_ofReal hnn, hid]
  exact ⟨by nlinarith [sq_nonneg len], by nlinarith [sq_nonneg len]⟩

private lemma le_rpow_half_toReal_diskArea_carlesonSquare_and_le {a len : ℝ}
    (hlen0 : 0 ≤ len) (hlen1 : len ≤ 1) :
    len ≤ (diskArea (carlesonSquare a len)).toReal ^ (1 / 2 : ℝ) ∧
      (diskArea (carlesonSquare a len)).toReal ^ (1 / 2 : ℝ) ≤ 2 * len := by
  obtain ⟨hlo, hhi⟩ := len_sq_le_toReal_diskArea_carlesonSquare_and_le (a := a) hlen0 hlen1
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ (1 / 2 : ℝ) = x := fun x hx ↦ by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; norm_num
  exact ⟨(hsq len hlen0).symm.trans_le (Real.rpow_le_rpow (sq_nonneg _) hlo (by positivity)),
    (Real.rpow_le_rpow ENNReal.toReal_nonneg (hhi.trans (by nlinarith [sq_nonneg len]))
      (by positivity)).trans_eq (hsq (2 * len) (by positivity))⟩

private lemma norm_mul_argProj_eq (z : ℂ) : (‖z‖ : ℂ) * argProj z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [argProj_of_ne_zero hz,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

private lemma four_mul_abs_le_norm_exp_two_pi_I_sub {t₁ t₂ : ℝ} (hd : |t₁ - t₂| ≤ 1 / 2) :
    4 * |t₁ - t₂| ≤ ‖Complex.exp (2 * Real.pi * I * t₁) - Complex.exp (2 * Real.pi * I * t₂)‖ := by
  rw [show Complex.exp (2 * Real.pi * I * t₁) - Complex.exp (2 * Real.pi * I * t₂) =
      Complex.exp (((2 * Real.pi * t₂ : ℝ) : ℂ) * I) *
        (Complex.exp (I * ((2 * Real.pi * (t₁ - t₂) : ℝ) : ℂ)) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2 <;> (push_cast; ring),
    norm_mul, norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * (t₁ - t₂) / 2 = Real.pi * (t₁ - t₂) by ring]
  have hsin : |Real.sin (Real.pi * (t₁ - t₂))| = Real.sin (Real.pi * |t₁ - t₂|) := by
    rcases le_total 0 (t₁ - t₂) with h0 | h0
    · rw [abs_of_nonneg h0] at hd ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le h0) (by nlinarith [Real.pi_pos]))
    · rw [abs_of_nonpos h0] at hd ⊢
      rw [show Real.pi * (t₁ - t₂) = -(Real.pi * -(t₁ - t₂)) by ring, Real.sin_neg, abs_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr h0)) (by nlinarith [Real.pi_pos]))
  rw [Real.norm_eq_abs, abs_mul, abs_two, hsin]
  have hpi : Real.pi * |t₁ - t₂| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg _)) hpi
  linarith [show 2 / Real.pi * (Real.pi * |t₁ - t₂|) = 2 * |t₁ - t₂| by
    field_simp [Real.pi_ne_zero]]

private lemma exists_shifted_turn_eq_turnDist (z w : ℂ) :
    ∃ s : ℝ, Complex.exp (2 * Real.pi * I * s) = argProj w ∧ |argTurn z - s| = turnDist z w := by
  obtain ⟨_, _⟩ := argTurn_mem_Ico z
  obtain ⟨_, _⟩ := argTurn_mem_Ico w
  let m : ℤ := if 1 / 2 < argTurn z - argTurn w then 1
    else if 1 / 2 < argTurn w - argTurn z then -1 else 0
  refine ⟨argTurn w + m,
    (by rw [← exp_two_pi_I_mul_argTurn w, exp_two_pi_I_eq_iff]; exact ⟨m, rfl⟩), ?_⟩
  dsimp [m]; rw [turnDist_def]; split_ifs <;> push_cast
  · rw [abs_of_neg (by linarith), abs_of_pos (by linarith), min_eq_right (by linarith)]; ring
  · rw [abs_of_pos (by linarith), abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
  · have hle : |argTurn z - argTurn w| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [add_zero, min_eq_left (by linarith)]

private lemma four_mul_turnDist_le_norm_argProj_sub' (z w : ℂ) :
    4 * turnDist z w ≤ ‖argProj z - argProj w‖ := by
  obtain ⟨s, hs_exp, hs_dist⟩ := exists_shifted_turn_eq_turnDist z w
  rw [← exp_two_pi_I_mul_argTurn z, ← hs_exp, ← hs_dist]
  exact four_mul_abs_le_norm_exp_two_pi_I_sub (hs_dist.trans_le (turnDist_le_half z w))

private lemma norm_argProj_sub_le_two_pi_mul_turnDist (z w : ℂ) :
    ‖argProj z - argProj w‖ ≤ 2 * Real.pi * turnDist z w := by
  obtain ⟨s, hs_exp, hs_dist⟩ := exists_shifted_turn_eq_turnDist z w
  rw [← exp_two_pi_I_mul_argTurn z, ← hs_exp, ← hs_dist]
  exact norm_exp_two_pi_I_sub_le (argTurn z) s

private lemma norm_one_sub_mul_star_sq_eq (z w : ℂ) :
    ‖1 - z * star w‖ ^ 2 =
      (1 - ‖z‖ * ‖w‖) ^ 2 + ‖z‖ * ‖w‖ * ‖argProj z - argProj w‖ ^ 2 := by
  set r : ℝ := ‖z‖ * ‖w‖; set u : ℂ := argProj z; set v : ℂ := argProj w
  have hzw : z * star w = (r : ℂ) * (u * conj v) := by
    change z * conj w = (r : ℂ) * (u * conj v); dsimp [r, u, v]
    nth_rw 1 [← norm_mul_argProj_eq z, ← norm_mul_argProj_eq w]
    rw [map_mul, Complex.conj_ofReal]; push_cast; ring
  have hu : Complex.normSq u = 1 := by simp [Complex.normSq_eq_norm_sq, u]
  have hv : Complex.normSq v = 1 := by simp [Complex.normSq_eq_norm_sq, v]
  have huv_sq : ‖u - v‖ ^ 2 = 2 - 2 * (u * conj v).re := by
    have hs := Complex.normSq_sub u v; rw [Complex.normSq_eq_norm_sq, hu, hv] at hs; linarith
  have hre_term : (1 * conj ((r : ℂ) * (u * conj v))).re = r * (u * conj v).re := by
    rw [one_mul, map_mul, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.conj_re]
  rw [← Complex.normSq_eq_norm_sq, hzw, Complex.normSq_sub, Complex.normSq_one,
    map_mul, Complex.normSq_ofReal, map_mul, Complex.normSq_conj, hu, hv, mul_one, mul_one,
    hre_term, huv_sq]
  ring

/-- Existence of a common Carleson square containing any two points `z, w ∈ ball (0 : ℂ) 1` whose
square-root normalized area is comparable within an absolute constant `C₄ > 0` to
`‖1 - z * star w‖`. -/
theorem exists_carlesonSquare_mem_and_norm_one_sub_mul_star_bounds :
    ∃ C₄ > (0 : ℝ), ∀ {z w : ℂ}, z ∈ ball (0 : ℂ) 1 → w ∈ ball (0 : ℂ) 1 →
      ∃ a len : ℝ, 0 < len ∧ len ≤ 1 ∧
        z ∈ carlesonSquare a len ∧ w ∈ carlesonSquare a len ∧
        (diskArea (carlesonSquare a len)).toReal ^ (1 / 2 : ℝ) / C₄ ≤ ‖1 - z * star w‖ ∧
        ‖1 - z * star w‖ ≤ C₄ * (diskArea (carlesonSquare a len)).toReal ^ (1 / 2 : ℝ) := by
  refine ⟨10, by norm_num, fun {z w} hz hw ↦ ?_⟩
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hwn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  set a := minSpanningArcStart z w
  set len := minSpanningArcLen z w
  have hlen0 : 0 < len := minSpanningArcLen_pos hz
  have hlen1 : len ≤ 1 := minSpanningArcLen_le_one z w
  have hz_mem : z ∈ carlesonSquare a len :=
    ⟨hz, pointArc_subset_minSpanningArc_left z w
      (pointArc_def z ▸ (mem_carlesonTopHalf_pointArc hz).2.1),
      (le_max_left _ _).trans max_one_sub_norm_le_minSpanningArcLen⟩
  have hw_mem : w ∈ carlesonSquare a len :=
    ⟨hw, pointArc_subset_minSpanningArc_right z w
      (pointArc_def w ▸ (mem_carlesonTopHalf_pointArc hw).2.1),
      (le_max_right _ _).trans max_one_sub_norm_le_minSpanningArcLen⟩
  obtain ⟨harea_lo, harea_hi⟩ :=
    le_rpow_half_toReal_diskArea_carlesonSquare_and_le (a := a) hlen0.le hlen1
  have h1mr_le : 1 - ‖z‖ * ‖w‖ ≤ ‖1 - z * star w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (z * star w)
    rw [norm_one, norm_mul, norm_star] at h; linarith
  have hz_le : 1 - ‖z‖ ≤ ‖1 - z * star w‖ := by nlinarith [norm_nonneg z, hwn, h1mr_le]
  have hw_le : 1 - ‖w‖ ≤ ‖1 - z * star w‖ := by nlinarith [norm_nonneg w, hzn, h1mr_le]
  have hd_le : turnDist z w ≤ ‖1 - z * star w‖ := by
    rcases lt_or_ge (‖z‖ * ‖w‖) (1 / 4) with hr_lt | hr_ge
    · linarith [turnDist_le_half z w, h1mr_le]
    · have hsq := norm_one_sub_mul_star_sq_eq z w
      have harg_sq : 16 * turnDist z w ^ 2 ≤ ‖argProj z - argProj w‖ ^ 2 := by
        nlinarith [four_mul_turnDist_le_norm_argProj_sub' z w, turnDist_nonneg z w]
      have htd_sq : (2 * turnDist z w) ^ 2 ≤ ‖1 - z * star w‖ ^ 2 := by
        nlinarith [sq_nonneg (1 - ‖z‖ * ‖w‖), sq_nonneg ‖argProj z - argProj w‖, hr_ge, harg_sq]
      nlinarith [norm_nonneg (1 - z * star w), turnDist_nonneg z w]
  have hlen_le_three : len ≤ 3 * ‖1 - z * star w‖ := by
    have hlen_sum : len ≤ (1 - ‖z‖) + (1 - ‖w‖) + turnDist z w := by
      rw [show len = minSpanningArcLen z w from rfl, minSpanningArcLen_def]
      exact (min_le_right _ _).trans (max_le (max_le (by linarith [turnDist_nonneg z w])
        (by linarith [turnDist_nonneg z w])) (by linarith))
    linarith
  have hnorm_le_ten : ‖1 - z * star w‖ ≤ 10 * len := by
    rcases eq_or_lt_of_le hlen1 with hlen_eq | hlen_lt
    · have htri : ‖1 - z * star w‖ ≤ 2 := (norm_sub_le (1 : ℂ) (z * star w)).trans
        (by rw [norm_one, norm_mul, norm_star]; nlinarith [norm_nonneg z])
      linarith
    · have hmax : max (max (1 - ‖z‖) (1 - ‖w‖))
          (turnDist z w + (1 - ‖z‖) / 2 + (1 - ‖w‖) / 2) = len :=
        (min_eq_right_of_lt (by simpa [len, minSpanningArcLen_def] using hlen_lt)).symm.trans rfl
      have hzl : 1 - ‖z‖ ≤ len := (le_max_left _ _).trans ((le_max_left _ _).trans hmax.le)
      have hwl : 1 - ‖w‖ ≤ len := (le_max_right _ _).trans ((le_max_left _ _).trans hmax.le)
      have hdl : turnDist z w ≤ len := by
        have := (le_max_right (max (1 - ‖z‖) (1 - ‖w‖)) _).trans hmax.le; linarith
      have hsq := norm_one_sub_mul_star_sq_eq z w
      have h1mr_hi : 1 - ‖z‖ * ‖w‖ ≤ 2 * len := by nlinarith [norm_nonneg z]
      have harg_hi : ‖argProj z - argProj w‖ ≤ 8 * len :=
        (norm_argProj_sub_le_two_pi_mul_turnDist z w).trans
          (by nlinarith [Real.pi_lt_four, turnDist_nonneg z w])
      have h1 : (1 - ‖z‖ * ‖w‖) ^ 2 ≤ 4 * len ^ 2 := by
        nlinarith [h1mr_hi, show 0 ≤ 1 - ‖z‖ * ‖w‖ by nlinarith [norm_nonneg z]]
      have h2 : ‖argProj z - argProj w‖ ^ 2 ≤ 64 * len ^ 2 := by
        nlinarith [harg_hi, norm_nonneg (argProj z - argProj w)]
      have h3 : ‖z‖ * ‖w‖ * ‖argProj z - argProj w‖ ^ 2 ≤ 64 * len ^ 2 :=
        (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg z])).trans h2
      nlinarith [norm_nonneg (1 - z * star w), hlen0, sq_nonneg len]
  refine ⟨a, len, hlen0, hlen1, hz_mem, hw_mem, ?_, ?_⟩
  · rw [div_le_iff₀ (by norm_num)]; linarith [norm_nonneg (1 - z * star w)]
  · linarith

private lemma two_pow_int_mod_three_ne_zero (n : ℕ) : ((2 : ℤ) ^ n) % 3 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

/-- **Mei's two-grid covering**: for every normalized circle arc `circleArc a len` with
`0 < len ≤ 1`, there exist a shift `β ∈ {0, 1 / 3}` and indices `n, k : ℕ` with `k < 2 ^ n` such
that `circleArc a len ⊆ dyadicArc β n k`, `(2 : ℝ)⁻¹ ^ n ≤ 6 * len`, and
`carlesonSquare a len ⊆ dyadicSquare β n k`. -/
theorem exists_dyadicArc_zero_or_third_subset {a len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1) :
    ∃ β ∈ ({0, 1 / 3} : Set ℝ), ∃ n k : ℕ, k < 2 ^ n ∧
      circleArc a len ⊆ dyadicArc β n k ∧
      (2 : ℝ)⁻¹ ^ n ≤ 6 * len ∧
      carlesonSquare a len ⊆ dyadicSquare β n k := by
  have hsq_of_arc : ∀ {β : ℝ} {n k : ℕ}, circleArc a len ⊆ dyadicArc β n k →
      len ≤ (2 : ℝ)⁻¹ ^ n → carlesonSquare a len ⊆ dyadicSquare β n k :=
    fun hsub hle _ hz ↦ ⟨hz.1, hsub hz.2.1, hz.2.2.trans hle⟩
  rcases le_or_gt (1 / 6) len with hge | hlt
  · have hsub : circleArc a len ⊆ dyadicArc 0 0 0 := by
      rw [dyadicArc_def]; simpa [circleArc_len_one] using circleArc_subset_sphere
    exact ⟨0, Set.mem_insert 0 _, 0, 0, one_pos, hsub, by norm_num; linarith,
      hsq_of_arc hsub (by simpa using hlen1)⟩
  · classical
    have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m ≤ 6 * len := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 6 * len)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      exact ⟨m, hm.le⟩
    set n := Nat.find hex
    have hn_le : (2 : ℝ)⁻¹ ^ n ≤ 6 * len := Nat.find_spec hex
    have hn_ne : n ≠ 0 := by
      intro h0; have := hn_le; rw [h0, pow_zero] at this; linarith
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    have hm_lt : m < Nat.find hex := by omega
    have hm_gt : 6 * len < (2 : ℝ)⁻¹ ^ m := not_le.mp (Nat.find_min hex hm_lt)
    have h3len_lt : 3 * len < (2 : ℝ)⁻¹ ^ n := by
      rw [hm_eq, pow_succ'] at hn_le ⊢; linarith
    have hlen_lt_pow : len ≤ (2 : ℝ)⁻¹ ^ n := by linarith
    have hpow_lt_one : (2 : ℝ)⁻¹ ^ n < 1 := by
      rw [hm_eq, pow_succ']
      nlinarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (n := m),
        show (0 : ℝ) < (2 : ℝ)⁻¹ ^ m by positivity]
    let k₀ := ⌊(a - 0 - ⌊a - 0⌋) * (2 : ℝ) ^ n⌋₊
    let k₁ := ⌊(a - 1 / 3 - ⌊a - 1 / 3⌋) * (2 : ℝ) ^ n⌋₊
    obtain ⟨hk₀_lt, hk₀_lo, hk₀_hi, _⟩ := floor_turn_idx_lt_and_mem 0 a n
    obtain ⟨hk₁_lt, hk₁_lo, hk₁_hi, _⟩ := floor_turn_idx_lt_and_mem (1 / 3) a n
    let x₀ : ℝ := 0 + ((k₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n + ⌊a - 0⌋
    let x₁ : ℝ := 1 / 3 + ((k₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n + ⌊a - 1 / 3⌋
    have hstep : ∀ (β : ℝ) (k : ℕ),
        β + (k : ℝ) / (2 : ℝ) ^ n + (2 : ℝ)⁻¹ ^ n + ⌊a - β⌋ =
          β + ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n + ⌊a - β⌋ := fun β k ↦ by
      push_cast; rw [inv_pow]; field_simp; ring
    by_cases hx₀ : a + len ≤ x₀
    · have hsub : circleArc a len ⊆ dyadicArc 0 n k₀ := by
        rw [dyadicArc_def, circleArc_subset_iff_of_lt_one hlen0 hpow_lt_one]
        exact ⟨⌊a - 0⌋, hk₀_lo, by rw [hstep]; exact hx₀⟩
      exact ⟨0, Set.mem_insert 0 _, n, k₀, hk₀_lt, hsub, hn_le, hsq_of_arc hsub hlen_lt_pow⟩
    · by_cases hx₁ : a + len ≤ x₁
      · have hsub : circleArc a len ⊆ dyadicArc (1 / 3) n k₁ := by
          rw [dyadicArc_def, circleArc_subset_iff_of_lt_one hlen0 hpow_lt_one]
          exact ⟨⌊a - 1 / 3⌋, hk₁_lo, by rw [hstep]; exact hx₁⟩
        exact ⟨1 / 3, Set.mem_insert_of_mem 0 (Set.mem_singleton _), n, k₁, hk₁_lt, hsub, hn_le,
          hsq_of_arc hsub hlen_lt_pow⟩
      · exfalso
        push Not at hx₀ hx₁
        have hdiff_lt : |x₀ - x₁| < (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
          have hx₀_gt : a < x₀ := hk₀_hi
          have hx₁_gt : a < x₁ := hk₁_hi
          have habs : |x₀ - x₁| < len := abs_lt.mpr ⟨by linarith, by linarith⟩
          linarith
        let M₀ : ℤ := (k₀ : ℤ) + 1 + ⌊a - 0⌋ * (2 : ℤ) ^ n
        let M₁ : ℤ := (k₁ : ℤ) + 1 + ⌊a - 1 / 3⌋ * (2 : ℤ) ^ n
        have hp2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hnum_eq : x₀ - x₁ =
            (((3 * (M₀ - M₁) - (2 : ℤ) ^ n : ℤ) : ℝ)) / (3 * (2 : ℝ) ^ n) := by
          dsimp [x₀, x₁, M₀, M₁]; push_cast; field_simp; ring
        rw [hnum_eq, show (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ n = 1 / (3 * (2 : ℝ) ^ n) by
          rw [inv_pow]; field_simp, abs_div,
          abs_of_pos (by positivity : 0 < 3 * (2 : ℝ) ^ n),
          div_lt_div_iff_of_pos_right (by positivity)] at hdiff_lt
        set Z : ℤ := 3 * (M₀ - M₁) - (2 : ℤ) ^ n
        have hZ_lo : (-1 : ℤ) < Z := by exact_mod_cast (abs_lt.mp hdiff_lt).1
        have hZ_hi : Z < 1 := by exact_mod_cast (abs_lt.mp hdiff_lt).2
        have hZ0 : Z = 0 := by omega
        exact two_pow_int_mod_three_ne_zero n
          (by rw [show (2 : ℤ) ^ n = 3 * (M₀ - M₁) by dsimp [Z] at hZ0; omega]; omega)

private noncomputable def dyadicBoxKernelCell (α β : ℝ) (n k : ℕ) (z w : ℂ) : ℝ :=
  (dyadicSquare β n k).indicator
    (fun _ ↦ (dyadicSquare β n k).indicator
      (fun _ ↦ ((diskArea (dyadicSquare β n k)).toReal ^ (α / 2))⁻¹) w) z

private lemma dyadicBoxKernelCell_nonneg (α β : ℝ) (n k : ℕ) (z w : ℂ) :
    0 ≤ dyadicBoxKernelCell α β n k z w :=
  Set.indicator_nonneg (fun _ _ ↦ Set.indicator_nonneg
    (fun _ _ ↦ inv_nonneg.mpr (Real.rpow_nonneg ENNReal.toReal_nonneg _)) w) z

private noncomputable def dyadicBoxKernel (α β : ℝ) (z w : ℂ) : ℝ :=
  ∑ n ∈ Finset.range (dyadicGen z + 1), ∑ k ∈ Finset.range (2 ^ n),
    dyadicBoxKernelCell α β n k z w

private lemma dyadicBoxKernel_nonneg (α β : ℝ) (z w : ℂ) : 0 ≤ dyadicBoxKernel α β z w :=
  Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun k _ ↦ dyadicBoxKernelCell_nonneg α β n k z w

private lemma dyadicBoxKernelCell_mul_eq (α β : ℝ) (n k : ℕ) (z : ℂ) (g : ℂ → ℝ)
    (hz : z ∈ dyadicSquare β n k) :
    (fun w ↦ dyadicBoxKernelCell α β n k z w * g w) = (dyadicSquare β n k).indicator
      (fun w ↦ ((diskArea (dyadicSquare β n k)).toReal ^ (α / 2))⁻¹ * g w) := by
  ext w; by_cases hw : w ∈ dyadicSquare β n k <;> simp [dyadicBoxKernelCell, hz, hw]

private lemma integrable_dyadicBoxKernelCell (α β : ℝ) {g : ℂ → ℝ} (hg : Integrable g diskArea)
    (z : ℂ) (n k : ℕ) :
    Integrable (fun w ↦ dyadicBoxKernelCell α β n k z w * g w) diskArea := by
  by_cases hz : z ∈ dyadicSquare β n k
  · rw [dyadicBoxKernelCell_mul_eq α β n k z g hz]
    exact (hg.const_mul _).indicator measurableSet_dyadicSquare
  · simp [dyadicBoxKernelCell, hz]

private lemma integral_dyadicBoxKernel_mul {α β : ℝ} {g : ℂ → ℝ} (hg : Integrable g diskArea)
    (z : ℂ) :
    ∫ w, dyadicBoxKernel α β z w * g w ∂diskArea =
      (dyadicBoxOp α β (fun w ↦ (g w : ℂ)) z).re := by
  rw [dyadicBoxOp_ofReal, Complex.ofReal_re]
  dsimp [dyadicBoxKernel]; simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun n _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_dyadicBoxKernelCell α β hg z n k]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ integrable_dyadicBoxKernelCell α β hg z n k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hz : z ∈ dyadicSquare β n k
  · rw [dyadicBoxKernelCell_mul_eq α β n k z g hz, integral_indicator measurableSet_dyadicSquare,
      integral_const_mul, Set.indicator_of_mem hz]
  · simp [dyadicBoxKernelCell, hz]

private lemma exists_norm_hardyKernel_le_dyadicBoxKernel {α : ℝ} (hα : 0 < α) :
    ∃ C₃ > (0 : ℝ), ∀ {z w : ℂ}, z ∈ ball (0 : ℂ) 1 → w ∈ ball (0 : ℂ) 1 →
      ‖hardyKernel α z w‖ ≤ C₃ * (dyadicBoxKernel α 0 z w + dyadicBoxKernel α (1 / 3) z w) := by
  obtain ⟨C₄, hC₄_pos, hbox⟩ := exists_carlesonSquare_mem_and_norm_one_sub_mul_star_bounds
  refine ⟨(12 * C₄) ^ α, by positivity, fun {z w} hz hw ↦ ?_⟩
  obtain ⟨a, len, hlen0, hlen1, hzq, hwq, hlo, _⟩ := hbox hz hw
  obtain ⟨β, hβ, n, k, hk_lt, _, hn_le, hsub_sq⟩ :=
    exists_dyadicArc_zero_or_third_subset (a := a) hlen0 hlen1
  have hz_dyad : z ∈ dyadicSquare β n k := hsub_sq hzq
  have hw_dyad : w ∈ dyadicSquare β n k := hsub_sq hwq
  have hn_gen : n < dyadicGen z + 1 := Nat.lt_succ_of_le (le_dyadicGen_of_mem_dyadicSquare hz_dyad)
  obtain ⟨harea_lo, _⟩ :=
    le_rpow_half_toReal_diskArea_carlesonSquare_and_le (a := a) hlen0.le hlen1
  have hlen_div_le : len / C₄ ≤ ‖1 - z * star w‖ :=
    (div_le_div_of_nonneg_right harea_lo hC₄_pos.le).trans hlo
  have hker_le_len : ‖hardyKernel α z w‖ ≤ C₄ ^ α * (len ^ α)⁻¹ := by
    rw [norm_hardyKernel_of_mem_ball hz hw]
    refine (Real.rpow_le_rpow_of_nonpos (div_pos hlen0 hC₄_pos) hlen_div_le
      (neg_nonpos.mpr hα.le)).trans_eq ?_
    rw [Real.rpow_neg (div_pos hlen0 hC₄_pos).le, Real.div_rpow hlen0.le hC₄_pos.le, inv_div,
      div_eq_mul_inv, mul_comm]
  obtain ⟨_, hdyad_hi⟩ := le_rpow_half_toReal_diskArea_carlesonSquare_and_le
    (a := β + (k : ℝ) / (2 : ℝ) ^ n) (len := (2 : ℝ)⁻¹ ^ n)
    (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
  rw [← dyadicSquare_def β n k] at hdyad_hi
  have hdyad_pos : 0 < (diskArea (dyadicSquare β n k)).toReal :=
    ENNReal.toReal_pos (diskArea_dyadicSquare_pos β n k).ne' (diskArea_dyadicSquare_ne_top β n k)
  have hdyad_rpow_le : (diskArea (dyadicSquare β n k)).toReal ^ (α / 2) ≤ 12 ^ α * len ^ α := by
    have hr := Real.rpow_le_rpow (by positivity) (by linarith :
      (diskArea (dyadicSquare β n k)).toReal ^ (1 / 2 : ℝ) ≤ 12 * len) hα.le
    rwa [← Real.rpow_mul hdyad_pos.le, show (1 / 2 : ℝ) * α = α / 2 by ring,
      Real.mul_rpow (by norm_num) hlen0.le] at hr
  have hinv_le : (len ^ α)⁻¹ ≤ 12 ^ α * ((diskArea (dyadicSquare β n k)).toReal ^ (α / 2))⁻¹ := by
    have h1 := inv_anti₀ (Real.rpow_pos_of_pos hdyad_pos _) hdyad_rpow_le
    rw [mul_inv] at h1
    exact (le_of_eq (by
      field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 12) α)])).trans
      (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hsingle_le : ((diskArea (dyadicSquare β n k)).toReal ^ (α / 2))⁻¹ ≤
      dyadicBoxKernel α β z w := by
    dsimp [dyadicBoxKernel]
    rw [show ((diskArea (dyadicSquare β n k)).toReal ^ (α / 2))⁻¹ =
        dyadicBoxKernelCell α β n k z w by simp [dyadicBoxKernelCell, hz_dyad, hw_dyad]]
    exact le_trans
      (Finset.single_le_sum (f := fun j ↦ dyadicBoxKernelCell α β n j z w)
        (fun j _ ↦ dyadicBoxKernelCell_nonneg α β n j z w) (Finset.mem_range.mpr hk_lt))
      (Finset.single_le_sum
        (f := fun m ↦ ∑ j ∈ Finset.range (2 ^ m), dyadicBoxKernelCell α β m j z w)
        (fun m _ ↦ Finset.sum_nonneg fun j _ ↦ dyadicBoxKernelCell_nonneg α β m j z w)
        (Finset.mem_range.mpr hn_gen))
  have hβ_le :
      dyadicBoxKernel α β z w ≤ dyadicBoxKernel α 0 z w + dyadicBoxKernel α (1 / 3) z w := by
    rcases Set.mem_insert_iff.mp hβ with rfl | hthird
    · linarith [dyadicBoxKernel_nonneg α (1 / 3) z w]
    · rw [Set.mem_singleton_iff.mp hthird]; linarith [dyadicBoxKernel_nonneg α 0 z w]
  calc ‖hardyKernel α z w‖ ≤ C₄ ^ α * (len ^ α)⁻¹ := hker_le_len
    _ ≤ C₄ ^ α * (12 ^ α * ((diskArea (dyadicSquare β n k)).toReal ^ (α / 2))⁻¹) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = (12 * C₄) ^ α * ((diskArea (dyadicSquare β n k)).toReal ^ (α / 2))⁻¹ := by
        rw [Real.mul_rpow (by norm_num) hC₄_pos.le]; ring
    _ ≤ (12 * C₄) ^ α * (dyadicBoxKernel α 0 z w + dyadicBoxKernel α (1 / 3) z w) :=
        mul_le_mul_of_nonneg_left (hsingle_le.trans hβ_le) (by positivity)

/-- Pointwise domination of `hardyKernelOp α f z` for any `diskArea`-integrable `f : ℂ → ℂ` and
`z ∈ ball (0 : ℂ) 1` by the sum of `dyadicBoxOp` applied to `w ↦ (‖f w‖ : ℂ)` at `β = 0` and
`β = 1 / 3`. -/
theorem norm_hardyKernelOp_le_dyadicBoxOp_norm {α : ℝ} (hα : 0 < α) :
    ∃ C₃ > (0 : ℝ), ∀ {f : ℂ → ℂ}, Integrable f diskArea →
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖hardyKernelOp α f z‖ ≤
          C₃ * ((dyadicBoxOp α 0 (fun w ↦ (‖f w‖ : ℂ)) z).re +
            (dyadicBoxOp α (1 / 3) (fun w ↦ (‖f w‖ : ℂ)) z).re) := by
  obtain ⟨C₃, hC₃_pos, hker⟩ := exists_norm_hardyKernel_le_dyadicBoxKernel hα
  refine ⟨C₃, hC₃_pos, fun {f} hf z hz ↦ ?_⟩
  have hfK : Integrable (fun w ↦ f w * hardyKernel α z w) diskArea :=
    (integrable_mul_hardyKernel_iff hz).mpr hf
  have hint_dyad : ∀ β : ℝ, Integrable (fun w ↦ dyadicBoxKernel α β z w * ‖f w‖) diskArea :=
    fun β ↦ by
      dsimp [dyadicBoxKernel]; simp_rw [Finset.sum_mul]
      exact integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun k _ ↦
        integrable_dyadicBoxKernelCell α β hf.norm z n k
  calc ‖hardyKernelOp α f z‖
      ≤ ∫ w, ‖f w * hardyKernel α z w‖ ∂diskArea := by
        rw [hardyKernelOp_def]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ w, C₃ * (dyadicBoxKernel α 0 z w * ‖f w‖ +
          dyadicBoxKernel α (1 / 3) z w * ‖f w‖) ∂diskArea := by
        refine integral_mono_ae hfK.norm (((hint_dyad 0).add (hint_dyad (1 / 3))).const_mul C₃)
          (ae_mem_ball_diskArea.mono fun w hw ↦ ?_)
        dsimp only; rw [norm_mul, mul_comm ‖f w‖]
        exact (mul_le_mul_of_nonneg_right (hker hz hw) (norm_nonneg _)).trans_eq (by ring)
    _ = C₃ * ((dyadicBoxOp α 0 (fun w ↦ (‖f w‖ : ℂ)) z).re +
          (dyadicBoxOp α (1 / 3) (fun w ↦ (‖f w‖ : ℂ)) z).re) := by
        rw [integral_const_mul, integral_add (hint_dyad 0) (hint_dyad (1 / 3)),
          integral_dyadicBoxKernel_mul hf.norm z, integral_dyadicBoxKernel_mul hf.norm z]

/-- Pointwise domination of `hardyKernelOp α` by the sum of `dyadicBoxOp α 0` and
`dyadicBoxOp α (1 / 3)` on `ball (0 : ℂ) 1` for every `diskArea`-integrable function `f : ℂ → ℝ`
that is non-negative on `ball (0 : ℂ) 1`. -/
theorem norm_hardyKernelOp_le_dyadicBoxOp {α : ℝ} (hα : 0 < α) :
    ∃ C₃ > (0 : ℝ), ∀ (f : ℂ → ℝ), Integrable f diskArea →
      (∀ w ∈ ball (0 : ℂ) 1, 0 ≤ f w) →
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖hardyKernelOp α (fun w ↦ (f w : ℂ)) z‖ ≤
          C₃ * ((dyadicBoxOp α 0 (fun w ↦ (f w : ℂ)) z).re +
            (dyadicBoxOp α (1 / 3) (fun w ↦ (f w : ℂ)) z).re) := by
  obtain ⟨C₃, hC₃_pos, hdom⟩ := norm_hardyKernelOp_le_dyadicBoxOp_norm hα
  refine ⟨C₃, hC₃_pos, fun f hf hf0 z hz ↦ ?_⟩
  have hf_int : Integrable (fun w ↦ (f w : ℂ)) diskArea :=
    Complex.ofRealCLM.integrable_comp hf
  have hae_eq : (fun w ↦ (‖(f w : ℂ)‖ : ℂ)) =ᵐ[diskArea] (fun w ↦ (f w : ℂ)) :=
    ae_mem_ball_diskArea.mono fun w hw ↦ by
      dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (hf0 w hw)]
  refine (hdom hf_int z hz).trans_eq ?_
  rw [dyadicBoxOp_congr_ae hae_eq, dyadicBoxOp_congr_ae hae_eq]

/-! ### 2. Weighted dyadic maximal operator $L^p(\omega)$ bound -/

private lemma dyadicWeightedMaximalOp_congr_ae {β : ℝ} (ω : ℂ → ℝ) {f g : ℂ → ℂ}
    (hfg : f =ᵐ[diskArea] g) (z : ℂ) :
    dyadicWeightedMaximalOp β ω f z = dyadicWeightedMaximalOp β ω g z := by
  rw [dyadicWeightedMaximalOp_def, dyadicWeightedMaximalOp_def]
  refine iSup_congr fun q ↦ ?_
  by_cases hz : z ∈ dyadicSquare β q.1.1 q.1.2
  · simp only [Set.indicator_of_mem hz]; congr 1
    exact integral_congr_ae (ae_mono Measure.restrict_le_self
      (hfg.mono fun w hw ↦ by dsimp only; rw [hw]))
  · simp [hz]

/-- Strong-type $L^p(\omega)$ boundedness of `dyadicWeightedMaximalOp β ω` for `1 < p`, with a
constant `C₅ > 0` depending only on `p` (independent of `ω`, `β`, and `f`). -/
theorem exists_dyadicWeightedMaximalOp_eLpNorm_le {p : ℝ} (hp : 1 < p) :
    ∃ C₅ > (0 : ℝ), ∀ {ω : ℂ → ℝ}, IsDiskWeight ω → ∀ (β : ℝ) {f : ℂ → ℂ},
      MemLp f (ENNReal.ofReal p) (weightedDiskMeasure ω) →
        MemLp (dyadicWeightedMaximalOp β ω f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
          eLpNorm (dyadicWeightedMaximalOp β ω f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
            ENNReal.ofReal C₅ * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure ω) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hqp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  set K : ℝ := (2 : ℝ) ^ p * (p / (p - 1))
  have hK_pos : 0 < K := by positivity
  refine ⟨K ^ (1 / p), by positivity, fun {ω} hω β {f} hf ↦ ?_⟩
  have hf_d : AEStronglyMeasurable f diskArea :=
    (aestronglyMeasurable_weightedDiskMeasure_iff hω.measurable hω.forall_pos).mp
      hf.aestronglyMeasurable
  let f₀ : ℂ → ℂ := hf_d.mk f
  have hf₀_meas : Measurable f₀ := hf_d.stronglyMeasurable_mk.measurable
  have hff₀_d : f =ᵐ[diskArea] f₀ := hf_d.ae_eq_mk
  have hff₀_ω : f =ᵐ[weightedDiskMeasure ω] f₀ := by
    rwa [EventuallyEq, ae_weightedDiskMeasure_eq hω.measurable hω.forall_pos]
  have hf₀_lp : MemLp f₀ (ENNReal.ofReal p) (weightedDiskMeasure ω) := hf.ae_eq hff₀_ω
  have hM_eq : dyadicWeightedMaximalOp β ω f = dyadicWeightedMaximalOp β ω f₀ :=
    funext (dyadicWeightedMaximalOp_congr_ae ω hff₀_d)
  let wE : ℂ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (ω u)
  let gE : ℂ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ‖f₀ u‖
  have hM₀_eq : dyadicWeightedMaximalOp β ω f₀ = fun z ↦ (weightedDyadicMaximal β wE gE z).toReal :=
    funext (dyadicWeightedMaximalOp_eq_toReal_weightedDyadicMaximal hp.le hω hf₀_lp)
  have hM_meas : Measurable (dyadicWeightedMaximalOp β ω f) := by
    rw [hM_eq, hM₀_eq]
    exact (measurable_weightedDyadicMaximal β wE gE).ennreal_toReal
  have hM₀_meas : Measurable (dyadicWeightedMaximalOp β ω f₀) := hM_eq ▸ hM_meas
  have hw_int : ∫⁻ z in ball (0 : ℂ) 1, wE z ∂diskArea < ∞ := by
    rw [← weightedDiskMeasure_apply ω isOpen_ball.measurableSet]
    exact weightedDiskMeasure_ball_lt_top hω
  have hlint_le : ∫⁻ z, ‖dyadicWeightedMaximalOp β ω f z‖ₑ ^ p ∂weightedDiskMeasure ω ≤
      ENNReal.ofReal K * ∫⁻ z, ‖f₀ z‖ₑ ^ p ∂weightedDiskMeasure ω := by
    rw [hM_eq, weightedDiskMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ hω.measurable.ennreal_ofReal.aemeasurable
        (hM₀_meas.eNorm.pow_const p).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul₀ hω.measurable.ennreal_ofReal.aemeasurable
        (hf₀_meas.eNorm.pow_const p).aemeasurable,
      ← diskArea_restrict_ball]
    have hlhs : ∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (ω z) * ‖dyadicWeightedMaximalOp β ω f₀ z‖ₑ ^ p ∂diskArea =
        ∫⁻ z in ball (0 : ℂ) 1, (weightedDyadicMaximal β wE gE z) ^ p * wE z ∂diskArea :=
      lintegral_congr fun z ↦ by
        dsimp only [wE]; rw [Real.eNorm_eq_ofReal (dyadicWeightedMaximalOp_nonneg β hω f₀ z),
          ofReal_dyadicWeightedMaximalOp hp.le hω hf₀_lp z, mul_comm]
    have hrhs : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (ω z) * ‖f₀ z‖ₑ ^ p ∂diskArea =
        ∫⁻ z in ball (0 : ℂ) 1, gE z ^ p * wE z ∂diskArea :=
      lintegral_congr fun z ↦ by dsimp only [wE, gE]; rw [← ofReal_norm, mul_comm]
    change ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (ω z) * ‖dyadicWeightedMaximalOp β ω f₀ z‖ₑ ^ p
        ∂diskArea ≤ ENNReal.ofReal K *
        ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (ω z) * ‖f₀ z‖ₑ ^ p ∂diskArea
    rw [hlhs, hrhs]
    exact lintegral_weightedDyadicMaximal_rpow_le (Measurable.ennreal_ofReal hω.measurable) hw_int
      hf₀_meas.norm.ennreal_ofReal hp
  have heLp_le : eLpNorm (dyadicWeightedMaximalOp β ω f) (ENNReal.ofReal p)
      (weightedDiskMeasure ω) ≤
      ENNReal.ofReal (K ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure ω) := by
    rw [eLpNorm_congr_ae hff₀_ω,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top
        hM_meas.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top hf₀_lp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    have hr := ENNReal.rpow_le_rpow hlint_le (one_div_nonneg.mpr hp0.le)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
      ENNReal.ofReal_rpow_of_pos hK_pos] at hr
  exact ⟨memLp_iff.mpr (heLp_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    hf.eLpNorm_lt_top)), heLp_le⟩

/-! ### 3. Doubling implies reverse doubling & reverse-doubling Carleson embedding -/

private lemma measure_ball_two_pow_mul_le {μ : Measure ℂ} {C : ℝ} (hC : 0 ≤ C)
    {z : ℂ} (hstep : ∀ r > 0, μ (ball z (2 * r)) ≤ ENNReal.ofReal C * μ (ball z r)) :
    ∀ (m : ℕ) {r : ℝ}, 0 < r →
      μ (ball z ((2 : ℝ) ^ m * r)) ≤ ENNReal.ofReal (C ^ m) * μ (ball z r) := by
  intro m
  induction m with
  | zero => intro r _; simp
  | succ m ih =>
    intro r hr
    rw [pow_succ', mul_assoc, pow_succ', ENNReal.ofReal_mul hC, mul_assoc]
    exact (hstep ((2 : ℝ) ^ m * r) (by positivity)).trans
      (mul_le_mul_right (ih hr) (ENNReal.ofReal C))

private lemma norm_argProj_sub_le_two_mul_norm_sub_div {u z : ℂ} (hz : z ≠ 0) :
    ‖argProj u - argProj z‖ ≤ 2 * ‖u - z‖ / ‖z‖ := by
  by_cases hu : u = 0
  · subst hu
    have hnorm : ‖argProj 0 - argProj z‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_argProj, norm_argProj]; norm_num)
    rw [zero_sub, norm_neg, mul_div_cancel_right₀ 2 (norm_ne_zero_iff.mpr hz)]
    exact hnorm
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [le_div_iff₀ hzn]
    have hid : (‖z‖ : ℂ) * (argProj u - argProj z) =
        (u - z) + ((‖z‖ - ‖u‖ : ℝ) : ℂ) * argProj u := by
      calc (‖z‖ : ℂ) * (argProj u - argProj z)
          = (‖z‖ : ℂ) * argProj u - (‖z‖ : ℂ) * argProj z := mul_sub _ _ _
        _ = (‖z‖ : ℂ) * argProj u - z := by rw [norm_mul_argProj_eq]
        _ = (‖u‖ : ℂ) * argProj u - z + ((‖z‖ - ‖u‖ : ℝ) : ℂ) * argProj u := by push_cast; ring
        _ = (u - z) + ((‖z‖ - ‖u‖ : ℝ) : ℂ) * argProj u := by rw [norm_mul_argProj_eq]
    have h1 := congrArg norm hid
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hzn.le, mul_comm ‖z‖] at h1
    have h2 : ‖(u - z) + ((‖z‖ - ‖u‖ : ℝ) : ℂ) * argProj u‖ ≤ 2 * ‖u - z‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_argProj, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      linarith [abs_norm_sub_norm_le u z]
    linarith

/-- Every doubling weight on the unit disk satisfies the reverse doubling property
(`IsDoublingDiskWeight ω → HasReverseDoubling ω`). -/
theorem IsDoublingDiskWeight.hasReverseDoubling {ω : ℂ → ℝ} (hω : IsDoublingDiskWeight ω) :
    HasReverseDoubling ω := by
  obtain ⟨hω_wt, hdoub_m⟩ := isDoublingDiskWeight_iff.mp hω
  obtain ⟨C, hC_pos, hdoub⟩ := isDoublingDiskMeasure_iff.mp hdoub_m
  rw [hasReverseDoubling_iff_exists_topHalf_ge]
  refine ⟨hω_wt, C ^ (-7 : ℝ), by positivity, fun a len hlen0 hlen1 ↦ ?_⟩
  let c : ℝ := a + len / 2
  let r₀ : ℝ := 1 - 5 / 8 * len
  let z_T : ℂ := (r₀ : ℂ) * Complex.exp (2 * Real.pi * I * (c : ℂ))
  have hr₀_lo : 3 / 8 ≤ r₀ := by dsimp [r₀]; linarith
  have hr₀_hi : r₀ < 1 := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hexp_c : 2 * (Real.pi : ℂ) * I * (c : ℂ) = ((2 * Real.pi * c : ℝ) : ℂ) * I := by
    push_cast; ring
  have hzT_norm : ‖z_T‖ = r₀ := by
    dsimp [z_T]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
      hexp_c, norm_exp_ofReal_mul_I, mul_one]
  have hzT_ne : z_T ≠ 0 := norm_ne_zero_iff.mp (hzT_norm ▸ hr₀_pos.ne')
  have hzT_ball : z_T ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzT_norm ▸ hr₀_hi)
  have hzT_arg : argProj z_T = Complex.exp (2 * Real.pi * I * (c : ℂ)) := by
    dsimp [z_T]; rw [argProj_mul_ofReal (Complex.exp_ne_zero _) hr₀_pos, hexp_c, argProj_exp_mul_I]
  have hball_sub_top : ball z_T (len / 16) ⊆ carlesonTopHalf (1 / 2) a len := fun u hu ↦ by
    have hud : ‖u - z_T‖ < len / 16 := mem_ball_iff_norm.mp hu
    have hun_hi : ‖u‖ < r₀ + len / 16 := by
      have h := norm_sub_norm_le u z_T; rw [hzT_norm] at h; linarith
    have hun_lo : r₀ - len / 16 < ‖u‖ := by
      have h := norm_sub_norm_le z_T u; rw [hzT_norm, norm_sub_rev] at h; linarith
    have hu_arc : argProj u ∈ circleArc a len := by
      rcases eq_or_lt_of_le hlen1 with rfl | hlen_lt
      · rw [circleArc_len_one, mem_sphere_zero_iff_norm]; exact norm_argProj u
      · have harg_diff : ‖argProj u - argProj z_T‖ < len / 3 := by
          have h1 := norm_argProj_sub_le_two_mul_norm_sub_div (u := u) hzT_ne
          rw [hzT_norm] at h1
          have h2 : 2 * ‖u - z_T‖ / r₀ < 2 * (len / 16) / (3 / 8) :=
            lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith) hr₀_pos)
              (div_le_div_of_nonneg_left (by positivity) (by norm_num) hr₀_lo)
          linarith
        obtain ⟨s, hs_exp, hs_dist⟩ := exists_shifted_turn_eq_turnDist u z_T
        have hturn_lt : turnDist u z_T < len / 2 := by
          have h4 := four_mul_turnDist_le_norm_argProj_sub' u z_T
          linarith [turnDist_nonneg u z_T]
        obtain ⟨m₁, hm₁⟩ := exp_two_pi_I_eq_iff.mp ((exp_two_pi_I_mul_argTurn z_T).trans hzT_arg)
        obtain ⟨m₂, hm₂⟩ :=
          exp_two_pi_I_eq_iff.mp (hs_exp.trans (exp_two_pi_I_mul_argTurn z_T).symm)
        let t : ℝ := argTurn u - s + c
        have ht_diff : |t - c| < len / 2 := by
          dsimp [t]; rw [add_sub_cancel_right, hs_dist]; exact hturn_lt
        refine mem_circleArc_iff.mpr ⟨t, ⟨?_, ?_⟩, ?_⟩
        · have := (abs_lt.mp ht_diff).1; dsimp [c] at this; linarith
        · have := (abs_lt.mp ht_diff).2; dsimp [c] at this; linarith
        · rw [← exp_two_pi_I_mul_argTurn u]
          exact exp_two_pi_I_eq_iff.mpr ⟨m₁ + m₂, by dsimp [t]; push_cast; linarith⟩
    exact ⟨mem_ball_zero_iff.mpr (hun_hi.trans (by dsimp [r₀]; linarith)),
      hu_arc, by dsimp [r₀] at hun_hi; linarith, by dsimp [r₀] at hun_lo; linarith⟩
  have hsq_sub_ball : carlesonSquare a len ⊆ ball z_T (8 * len) := fun w ⟨hwb, hwa, hwr⟩ ↦ by
    obtain ⟨t, ht, hw_exp⟩ := mem_circleArc_iff.mp hwa
    have hwn_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hwb
    have harg_le : ‖argProj w - argProj z_T‖ ≤ 4 * len := by
      rw [hw_exp, hzT_arg]
      refine (norm_exp_two_pi_I_sub_le t c).trans ?_
      have htc : |t - c| ≤ len / 2 := abs_le.mpr ⟨by dsimp [c]; linarith [ht.1],
        by dsimp [c]; linarith [ht.2]⟩
      nlinarith [Real.pi_lt_four, abs_nonneg (t - c)]
    have hw_sub : w - z_T =
        ((‖w‖ - r₀ : ℝ) : ℂ) * argProj w + (r₀ : ℂ) * (argProj w - argProj z_T) := by
      have hzT_eq : z_T = (r₀ : ℂ) * argProj z_T := by dsimp [z_T]; rw [hzT_arg]
      nth_rw 1 [← norm_mul_argProj_eq w, hzT_eq]
      push_cast; ring
    rw [mem_ball_iff_norm, hw_sub]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_argProj, mul_one, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
    have hrad_abs : |‖w‖ - r₀| ≤ len := abs_le.mpr ⟨by dsimp [r₀]; linarith,
      by dsimp [r₀]; linarith⟩
    nlinarith [norm_nonneg (argProj w - argProj z_T)]
  have hiter := measure_ball_two_pow_mul_le hC_pos.le (hdoub z_T hzT_ball) 7
    (r := len / 16) (by positivity)
  rw [show (2 : ℝ) ^ 7 * (len / 16) = 8 * len by ring] at hiter
  have hQ_le : weightedDiskMeasure ω (carlesonSquare a len) ≤
      ENNReal.ofReal (C ^ 7) * weightedDiskMeasure ω (carlesonTopHalf (1 / 2) a len) :=
    (measure_mono hsq_sub_ball).trans
      (hiter.trans (mul_le_mul_right (measure_mono hball_sub_top) _))
  calc ENNReal.ofReal (C ^ (-7 : ℝ)) * weightedDiskMeasure ω (carlesonSquare a len)
      ≤ ENNReal.ofReal (C ^ (-7 : ℝ)) *
          (ENNReal.ofReal (C ^ 7) * weightedDiskMeasure ω (carlesonTopHalf (1 / 2) a len)) :=
        mul_le_mul_right hQ_le _
    _ = weightedDiskMeasure ω (carlesonTopHalf (1 / 2) a len) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_natCast C 7, ← Real.rpow_add hC_pos]; norm_num

private lemma integrable_and_eLpNorm_rpow_toReal_eq {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) {ω : ℂ → ℝ} (hω : IsDiskWeight ω) {h : ℂ → E}
    (hh : MemLp h (ENNReal.ofReal p) (weightedDiskMeasure ω)) :
    Integrable (fun z ↦ ‖h z‖ ^ p * ω z) diskArea ∧
      (eLpNorm h (ENNReal.ofReal p) (weightedDiskMeasure ω)).toReal ^ p =
        ∫ z, ‖h z‖ ^ p * ω z ∂diskArea := by
  have hqp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hh_d : AEStronglyMeasurable h diskArea :=
    (aestronglyMeasurable_weightedDiskMeasure_iff hω.measurable hω.forall_pos).mp
      hh.aestronglyMeasurable
  have hl_lt : ∫⁻ z, ‖h z‖ₑ ^ p ∂weightedDiskMeasure ω < ∞ := by
    have hl0 := hh.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top
      hh.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at hl0
    by_contra htop
    rw [top_le_iff.mp (not_lt.mp htop), ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hl0
    exact lt_irrefl _ hl0
  have hl_rw : ∫⁻ z, ‖h z‖ₑ ^ p ∂weightedDiskMeasure ω =
      ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ p * ω z) ∂diskArea := by
    rw [weightedDiskMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      hω.measurable.ennreal_ofReal.aemeasurable (hh_d.eNorm.pow_const p)]
    refine lintegral_congr_ae (hω.nonneg_ae.mono fun z hz ↦ ?_)
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm, mul_comm]
  have hh_rpow_asm : AEStronglyMeasurable (fun z ↦ ‖h z‖ ^ p) diskArea :=
    (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable hh_d.norm
  have hh_int : Integrable (fun z ↦ ‖h z‖ ^ p * ω z) diskArea :=
    ⟨hh_rpow_asm.mul hω.measurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (hω.nonneg_ae.mono fun z hz ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hz)).mpr
      (hl_rw ▸ hl_lt)⟩
  refine ⟨hh_int, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top hh.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg,
    one_div_mul_cancel hp.ne', Real.rpow_one, hl_rw,
    ← ofReal_integral_eq_lintegral_ofReal hh_int
      (hω.nonneg_ae.mono fun z hz ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hz),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae
      (hω.nonneg_ae.mono fun z hz ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hz))]

/-- **Reverse-doubling Carleson embedding**: for `1 < p` and any `HasReverseDoubling ω`, there
exists `C₆ > 0` (independent of `β` and `g`) such that for every shift `β : ℝ` and every
`g ∈ L^p(ω)`, the weighted dyadic Carleson series over `dyadicSquare β` is summable and bounded by
`C₆ * ∫ z, ‖g z‖ ^ p * ω z ∂diskArea`. -/
theorem exists_carlesonEmbedding_tsum_le {p : ℝ} (hp : 1 < p) {ω : ℂ → ℝ}
    (hω : HasReverseDoubling ω) :
    ∃ C₆ > (0 : ℝ), ∀ (β : ℝ) {g : ℂ → ℂ},
      MemLp g (ENNReal.ofReal p) (weightedDiskMeasure ω) →
        Summable (fun q : {q : ℕ × ℕ // q.2 < 2 ^ q.1} ↦
          (weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal *
            ((weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal⁻¹ *
              ‖∫ w in dyadicSquare β q.1.1 q.1.2, g w * (ω w : ℂ) ∂diskArea‖) ^ p) ∧
        (∑' q : {q : ℕ × ℕ // q.2 < 2 ^ q.1},
          (weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal *
            ((weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal⁻¹ *
              ‖∫ w in dyadicSquare β q.1.1 q.1.2, g w * (ω w : ℂ) ∂diskArea‖) ^ p) ≤
          C₆ * ∫ z, ‖g z‖ ^ p * ω z ∂diskArea := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hω_wt, ⟨c, hc_pos, htop⟩⟩ := hasReverseDoubling_iff_exists_topHalf_ge.mp hω
  obtain ⟨C₅, hC₅_pos, hmax⟩ := exists_dyadicWeightedMaximalOp_eLpNorm_le hp
  have _ : IsFiniteMeasure (weightedDiskMeasure ω) := isFiniteMeasure_weightedDiskMeasure hω_wt
  refine ⟨c⁻¹ * C₅ ^ p, by positivity, fun β {g} hg ↦ ?_⟩
  obtain ⟨hM_lp, hM_norm⟩ := hmax hω_wt β hg
  let μ := weightedDiskMeasure ω
  let M : ℂ → ℝ := dyadicWeightedMaximalOp β ω g
  obtain ⟨hM_int_d, hM_eq_int⟩ := integrable_and_eLpNorm_rpow_toReal_eq hp0 hω_wt hM_lp
  obtain ⟨_, hg_eq_int⟩ := integrable_and_eLpNorm_rpow_toReal_eq hp0 hω_wt hg
  have hM_int_le : ∫ z, ‖M z‖ ^ p * ω z ∂diskArea ≤
      C₅ ^ p * ∫ z, ‖g z‖ ^ p * ω z ∂diskArea := by
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_lt_top.ne) hM_norm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₅_pos.le] at htr
    have hrpow := Real.rpow_le_rpow ENNReal.toReal_nonneg htr hp0.le
    rwa [Real.mul_rpow hC₅_pos.le ENNReal.toReal_nonneg, hM_eq_int, hg_eq_int] at hrpow
  let term : {q : ℕ × ℕ // q.2 < 2 ^ q.1} → ℝ := fun q ↦
    (μ (dyadicSquare β q.1.1 q.1.2)).toReal *
      ((μ (dyadicSquare β q.1.1 q.1.2)).toReal⁻¹ *
        ‖∫ w in dyadicSquare β q.1.1 q.1.2, g w * (ω w : ℂ) ∂diskArea‖) ^ p
  have hterm_nn : ∀ q, 0 ≤ term q := fun q ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (by positivity) _)
  let T : {q : ℕ × ℕ // q.2 < 2 ^ q.1} → Set ℂ := fun q ↦ dyadicTopHalf β (1 / 2) q.1.1 q.1.2
  have hT_meas : ∀ q, MeasurableSet (T q) := fun q ↦ by
    dsimp [T]; rw [dyadicTopHalf_def]; exact measurableSet_carlesonTopHalf
  have hT_disj : Pairwise (Function.onFun Disjoint T) := fun q₁ q₂ hne ↦
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne (Subtype.ext (Prod.ext
        ((eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf q₁.2 hz₁).1.trans
          (eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf q₂.2 hz₂).1.symm)
        ((eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf q₁.2 hz₁).2.trans
          (eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf q₂.2 hz₂).2.symm)))
  have hterm_le_T : ∀ q, term q ≤ c⁻¹ * ∫ z in T q, ‖M z‖ ^ p * ω z ∂diskArea := fun q ↦ by
    set S := dyadicSquare β q.1.1 q.1.2
    have htop_q := htop (β + (q.1.2 : ℝ) / (2 : ℝ) ^ q.1.1) ((2 : ℝ)⁻¹ ^ q.1.1)
      (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
    rw [← dyadicSquare_def β q.1.1 q.1.2, ← dyadicTopHalf_def β (1 / 2) q.1.1 q.1.2] at htop_q
    have htr_top := ENNReal.toReal_mono (measure_ne_top μ (T q)) htop_q
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le] at htr_top
    have hQ_le_T : (μ S).toReal ≤ c⁻¹ * (μ (T q)).toReal := (le_inv_mul_iff₀ hc_pos).mpr htr_top
    set avg : ℝ := (μ S).toReal⁻¹ * ‖∫ w in S, g w * (ω w : ℂ) ∂diskArea‖
    have havg_nn : 0 ≤ avg := by positivity
    have havg_le_M : ∀ z ∈ T q, avg ≤ ‖M z‖ := fun z hzT ↦ by
      have hzTop : z ∈ carlesonTopHalf (1 / 2) (β + (q.1.2 : ℝ) / (2 : ℝ) ^ q.1.1)
          ((2 : ℝ)⁻¹ ^ q.1.1) := by rw [← dyadicTopHalf_def]; exact hzT
      have hzS : z ∈ S := by
        rw [show S = dyadicSquare β q.1.1 q.1.2 from rfl, dyadicSquare_def]
        exact carlesonTopHalf_subset_carlesonSquare hzTop
      have hint_eq : ∫ w in S, ‖g w * (ω w : ℂ)‖ ∂diskArea = ∫ w in S, ‖g w‖ * ω w ∂diskArea :=
        integral_congr_ae (ae_mono Measure.restrict_le_self (hω_wt.nonneg_ae.mono fun w hw ↦ by
          dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]))
      have hle_sup : (μ S).toReal⁻¹ * ∫ w in S, ‖g w‖ * ω w ∂diskArea ≤
          dyadicWeightedMaximalOp β ω g z := by
        rw [dyadicWeightedMaximalOp_def]
        exact (by simp [S, μ, hzS] : (dyadicSquare β q.1.1 q.1.2).indicator _ z = _).symm.trans_le
          (le_ciSup (bddAbove_dyadicWeightedMaximalOp_range β ω g z) q)
      rw [show ‖M z‖ = dyadicWeightedMaximalOp β ω g z from
        Real.norm_of_nonneg (dyadicWeightedMaximalOp_nonneg β hω_wt g z)]
      exact (mul_le_mul_of_nonneg_left
        ((norm_integral_le_integral_norm _).trans_eq hint_eq) (by positivity)).trans hle_sup
    have hconst_le : (μ (T q)).toReal * avg ^ p ≤ ∫ z in T q, ‖M z‖ ^ p * ω z ∂diskArea := by
      rw [toReal_weightedDiskMeasure_apply hω_wt (hT_meas q), ← integral_mul_const]
      refine setIntegral_mono_ae_restrict (hω_wt.integrable.integrableOn.mul_const (avg ^ p))
        hM_int_d.integrableOn ?_
      filter_upwards [ae_mono Measure.restrict_le_self hω_wt.nonneg_ae,
        ae_restrict_mem (hT_meas q)] with z hz_nn hzT
      rw [mul_comm (ω z)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow havg_nn (havg_le_M z hzT) hp0.le) hz_nn
    calc term q = (μ S).toReal * avg ^ p := rfl
      _ ≤ (c⁻¹ * (μ (T q)).toReal) * avg ^ p :=
          mul_le_mul_of_nonneg_right hQ_le_T (Real.rpow_nonneg havg_nn _)
      _ = c⁻¹ * ((μ (T q)).toReal * avg ^ p) := by ring
      _ ≤ c⁻¹ * ∫ z in T q, ‖M z‖ ^ p * ω z ∂diskArea :=
          mul_le_mul_of_nonneg_left hconst_le (by positivity)
  have hfin_sum_le : ∀ F : Finset {q : ℕ × ℕ // q.2 < 2 ^ q.1},
      ∑ q ∈ F, term q ≤ (c⁻¹ * C₅ ^ p) * ∫ z, ‖g z‖ ^ p * ω z ∂diskArea := fun F ↦ by
    have hsum_int : ∑ q ∈ F, ∫ z in T q, ‖M z‖ ^ p * ω z ∂diskArea =
        ∫ z in ⋃ q ∈ F, T q, ‖M z‖ ^ p * ω z ∂diskArea :=
      (integral_biUnion_finset F (fun q _ ↦ hT_meas q)
        (fun _ _ _ _ hne ↦ hT_disj hne) (fun q _ ↦ hM_int_d.integrableOn)).symm
    have hunion_le : ∫ z in ⋃ q ∈ F, T q, ‖M z‖ ^ p * ω z ∂diskArea ≤
        ∫ z, ‖M z‖ ^ p * ω z ∂diskArea :=
      setIntegral_le_integral hM_int_d
        (hω_wt.nonneg_ae.mono fun z hz ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hz)
    calc ∑ q ∈ F, term q
        ≤ c⁻¹ * ∑ q ∈ F, ∫ z in T q, ‖M z‖ ^ p * ω z ∂diskArea :=
          (Finset.sum_le_sum fun q _ ↦ hterm_le_T q).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ c⁻¹ * ∫ z, ‖M z‖ ^ p * ω z ∂diskArea := by
          rw [hsum_int]; exact mul_le_mul_of_nonneg_left hunion_le (by positivity)
      _ ≤ (c⁻¹ * C₅ ^ p) * ∫ z, ‖g z‖ ^ p * ω z ∂diskArea :=
          (mul_le_mul_of_nonneg_left hM_int_le (by positivity)).trans_eq (by ring)
  have hsumm : Summable term := summable_of_sum_le hterm_nn hfin_sum_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_sum_le⟩

/-- Non-negative real specialization of `exists_carlesonEmbedding_tsum_le`: for `1 < p` and any
`HasReverseDoubling ω`, there exists `C₆ > 0` such that for every `β : ℝ` and every `g : ℂ → ℝ`
with `0 ≤ᵐ[diskArea] g` and `(g · : ℂ) ∈ L^p(ω)`, the real weighted Carleson series is summable and
bounded by `C₆ * ∫ z, g z ^ p * ω z ∂diskArea`. -/
theorem exists_carlesonEmbedding_tsum_le_real {p : ℝ} (hp : 1 < p) {ω : ℂ → ℝ}
    (hω : HasReverseDoubling ω) :
    ∃ C₆ > (0 : ℝ), ∀ (β : ℝ) {g : ℂ → ℝ}, 0 ≤ᵐ[diskArea] g →
      MemLp (fun z ↦ (g z : ℂ)) (ENNReal.ofReal p) (weightedDiskMeasure ω) →
        Summable (fun q : {q : ℕ × ℕ // q.2 < 2 ^ q.1} ↦
          (weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal *
            ((weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal⁻¹ *
              ∫ w in dyadicSquare β q.1.1 q.1.2, g w * ω w ∂diskArea) ^ p) ∧
        (∑' q : {q : ℕ × ℕ // q.2 < 2 ^ q.1},
          (weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal *
            ((weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal⁻¹ *
              ∫ w in dyadicSquare β q.1.1 q.1.2, g w * ω w ∂diskArea) ^ p) ≤
          C₆ * ∫ z, g z ^ p * ω z ∂diskArea := by
  obtain ⟨hω_wt, _⟩ := hasReverseDoubling_iff.mp hω
  obtain ⟨C₆, hC₆_pos, hcarl⟩ := exists_carlesonEmbedding_tsum_le hp hω
  refine ⟨C₆, hC₆_pos, fun β {g} hg0 hg_lp ↦ ?_⟩
  obtain ⟨hsumm, htsum⟩ := hcarl β hg_lp
  have hterm_eq : (fun q : {q : ℕ × ℕ // q.2 < 2 ^ q.1} ↦
      (weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal *
        ((weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal⁻¹ *
          ∫ w in dyadicSquare β q.1.1 q.1.2, g w * ω w ∂diskArea) ^ p) =
      fun q : {q : ℕ × ℕ // q.2 < 2 ^ q.1} ↦
        (weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal *
          ((weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal⁻¹ *
            ‖∫ w in dyadicSquare β q.1.1 q.1.2, (g w : ℂ) * (ω w : ℂ) ∂diskArea‖) ^ p := by
    ext q
    have hnn : 0 ≤ ∫ w in dyadicSquare β q.1.1 q.1.2, g w * ω w ∂diskArea :=
      integral_nonneg_of_ae (ae_mono Measure.restrict_le_self
        ((hg0.and hω_wt.nonneg_ae).mono fun _ ⟨h1, h2⟩ ↦ mul_nonneg h1 h2))
    simp_rw [← Complex.ofReal_mul]
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hrhs_eq : ∫ z, ‖(g z : ℂ)‖ ^ p * ω z ∂diskArea = ∫ z, g z ^ p * ω z ∂diskArea :=
    integral_congr_ae (hg0.mono fun z hz ↦ by
      dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg hz])
  rw [hterm_eq, ← hrhs_eq]
  exact ⟨hsumm, htsum⟩

/-! ### 4. Sufficiency under reverse doubling and doubling -/

private lemma dyadicSquare_measure_mul_dual_div_rpow_le {α β p p' : ℝ}
    (hp : p.HolderConjugate p') {ω : ℂ → ℝ} (hω : IsDiskWeight ω)
    (hσ : IsDiskWeight (dualDiskWeight p' ω))
    (hchar : hardyKernelWeightChar p p' α ω < ∞) (n k : ℕ) :
    let S := dyadicSquare β n k
    (weightedDiskMeasure ω S).toReal * (weightedDiskMeasure (dualDiskWeight p' ω) S).toReal *
        ((diskArea S).toReal ^ (α / 2))⁻¹ ≤
      (hardyKernelWeightChar p p' α ω).toReal ^ (1 / p) *
        (weightedDiskMeasure (dualDiskWeight p' ω) S).toReal ^ (1 / p) *
        (weightedDiskMeasure ω S).toReal ^ (1 / p') := by
  intro S
  have hp0 : 0 < p := hp.pos
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.lt
  have _ := isFiniteMeasure_weightedDiskMeasure hω
  have _ := isFiniteMeasure_weightedDiskMeasure hσ
  have hbd_E := weightedDiskMeasure_mul_dual_le_hardyKernelWeightChar p p' α ω
    (β + (k : ℝ) / (2 : ℝ) ^ n) (by positivity)
    (pow_le_one₀ (by positivity) (by norm_num) : (2 : ℝ)⁻¹ ^ n ≤ 1)
  rw [← dyadicSquare_def β n k] at hbd_E
  change weightedDiskMeasure ω S * (weightedDiskMeasure (dualDiskWeight p' ω) S) ^ (p - 1) ≤
    hardyKernelWeightChar p p' α ω * (diskArea S) ^ (p * α / 2) at hbd_E
  have hD_pos : 0 < diskArea S := diskArea_dyadicSquare_pos β n k
  have hD_top : diskArea S ≠ ∞ := diskArea_dyadicSquare_ne_top β n k
  have hW_pos : 0 < (weightedDiskMeasure ω S).toReal := ENNReal.toReal_pos
    (weightedDiskMeasure_pos_of_diskArea_pos hω.measurable hω.forall_pos hD_pos).ne'
    (measure_ne_top _ _)
  have hS_pos : 0 < (weightedDiskMeasure (dualDiskWeight p' ω) S).toReal := ENNReal.toReal_pos
    (weightedDiskMeasure_pos_of_diskArea_pos hσ.measurable hσ.forall_pos hD_pos).ne'
    (measure_ne_top _ _)
  have hA_pos : 0 < (diskArea S).toReal := ENNReal.toReal_pos hD_pos.ne' hD_top
  have hbd_R : (weightedDiskMeasure ω S).toReal *
      (weightedDiskMeasure (dualDiskWeight p' ω) S).toReal ^ (p - 1) ≤
      (hardyKernelWeightChar p p' α ω).toReal * (diskArea S).toReal ^ (p * α / 2) := by
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hchar.ne (ENNReal.rpow_ne_top_of_ne_zero hD_pos.ne' hD_top)) hbd_E
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ← ENNReal.toReal_rpow] at htr
  have hrpow := Real.rpow_le_rpow (by positivity) hbd_R (one_div_nonneg.mpr hp0.le)
  rw [Real.mul_rpow hW_pos.le (by positivity), Real.mul_rpow ENNReal.toReal_nonneg (by positivity),
    ← Real.rpow_mul hS_pos.le, ← Real.rpow_mul hA_pos.le,
    show (p * α / 2) * (1 / p) = α / 2 by field_simp] at hrpow
  have hdiv : ((weightedDiskMeasure ω S).toReal ^ (1 / p) *
      (weightedDiskMeasure (dualDiskWeight p' ω) S).toReal ^ ((p - 1) * (1 / p))) *
      ((diskArea S).toReal ^ (α / 2))⁻¹ ≤ (hardyKernelWeightChar p p' α ω).toReal ^ (1 / p) := by
    have hm := mul_le_mul_of_nonneg_right hrpow
      (inv_nonneg.mpr (Real.rpow_nonneg hA_pos.le (α / 2)))
    rwa [mul_assoc ((hardyKernelWeightChar p p' α ω).toReal ^ (1 / p)),
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hA_pos _).ne', mul_one] at hm
  have hmul := mul_le_mul_of_nonneg_right hdiv
    (mul_nonneg (Real.rpow_nonneg hS_pos.le (1 / p)) (Real.rpow_nonneg hW_pos.le (1 / p')))
  have hW_comb : (weightedDiskMeasure ω S).toReal ^ (1 / p) *
      (weightedDiskMeasure ω S).toReal ^ (1 / p') = (weightedDiskMeasure ω S).toReal := by
    rw [← Real.rpow_add hW_pos, one_div, one_div, hp.inv_add_inv_eq_one, Real.rpow_one]
  have hS_comb : (weightedDiskMeasure (dualDiskWeight p' ω) S).toReal ^ ((p - 1) * (1 / p)) *
      (weightedDiskMeasure (dualDiskWeight p' ω) S).toReal ^ (1 / p) =
      (weightedDiskMeasure (dualDiskWeight p' ω) S).toReal := by
    rw [← Real.rpow_add hS_pos, show (p - 1) * (1 / p) + 1 / p = 1 by field_simp; ring,
      Real.rpow_one]
  rw [show ((weightedDiskMeasure ω S).toReal ^ (1 / p) *
        (weightedDiskMeasure (dualDiskWeight p' ω) S).toReal ^ ((p - 1) * (1 / p))) *
        ((diskArea S).toReal ^ (α / 2))⁻¹ *
        ((weightedDiskMeasure (dualDiskWeight p' ω) S).toReal ^ (1 / p) *
          (weightedDiskMeasure ω S).toReal ^ (1 / p')) =
      ((weightedDiskMeasure ω S).toReal ^ (1 / p) *
          (weightedDiskMeasure ω S).toReal ^ (1 / p')) *
        ((weightedDiskMeasure (dualDiskWeight p' ω) S).toReal ^ ((p - 1) * (1 / p)) *
          (weightedDiskMeasure (dualDiskWeight p' ω) S).toReal ^ (1 / p)) *
        ((diskArea S).toReal ^ (α / 2))⁻¹ by ring, hW_comb, hS_comb] at hmul
  exact hmul.trans_eq (by ring)

/-- **Bilinear pairing estimate for `weightedDyadicBoxOp`**: if `p.HolderConjugate p'`, both `ω` and
`dualDiskWeight p' ω` satisfy `HasReverseDoubling`, and `hardyKernelWeightChar p p' α ω < ∞`, then
there exists `C > 0` (independent of `α`, `β`, `f`, `g`, and `hchar`) such that for all
`diskArea`-almost-everywhere non-negative `f ∈ L^p(σ)` and `g ∈ L^{p'}(ω)`, the pairing
`(weightedDyadicBoxOp α β σ f z).re * g z * ω z` is `diskArea`-integrable with integral bounded by
`C * [ω]_{p, α}^{1 / p} * ‖f‖_{L^p(σ)} * ‖g‖_{L^{p'}(ω)}`. -/
theorem integral_weightedDyadicBoxOp_mul_le {α p p' : ℝ} (hp : p.HolderConjugate p')
    {ω : ℂ → ℝ} (hω : HasReverseDoubling ω) (hσ : HasReverseDoubling (dualDiskWeight p' ω))
    (hchar : hardyKernelWeightChar p p' α ω < ∞) :
    ∃ C > (0 : ℝ), ∀ (β : ℝ) {f g : ℂ → ℝ},
      0 ≤ᵐ[diskArea] f → 0 ≤ᵐ[diskArea] g →
      MemLp (fun z ↦ (f z : ℂ)) (ENNReal.ofReal p)
        (weightedDiskMeasure (dualDiskWeight p' ω)) →
      MemLp (fun z ↦ (g z : ℂ)) (ENNReal.ofReal p') (weightedDiskMeasure ω) →
        Integrable
          (fun z ↦ (weightedDyadicBoxOp α β (dualDiskWeight p' ω) (fun w ↦ (f w : ℂ)) z).re *
            g z * ω z) diskArea ∧
        (∫ z, (weightedDyadicBoxOp α β (dualDiskWeight p' ω) (fun w ↦ (f w : ℂ)) z).re *
            g z * ω z ∂diskArea) ≤
          C * (hardyKernelWeightChar p p' α ω).toReal ^ (1 / p) *
            (eLpNorm (fun z ↦ (f z : ℂ)) (ENNReal.ofReal p)
              (weightedDiskMeasure (dualDiskWeight p' ω))).toReal *
            (eLpNorm (fun z ↦ (g z : ℂ)) (ENNReal.ofReal p') (weightedDiskMeasure ω)).toReal := by
  have hp1 : 1 < p := hp.lt
  have hp'1 : 1 < p' := hp.symm.lt
  have hp0 : 0 < p := hp.pos
  have hp'0 : 0 < p' := hp.symm.pos
  set σ := dualDiskWeight p' ω
  obtain ⟨hω_wt, _⟩ := hasReverseDoubling_iff.mp hω
  obtain ⟨hσ_wt, _⟩ := hasReverseDoubling_iff.mp hσ
  obtain ⟨C_σ, hCσ_pos, hcarl_σ⟩ := exists_carlesonEmbedding_tsum_le_real hp1 hσ
  obtain ⟨C_ω, hCω_pos, hcarl_ω⟩ := exists_carlesonEmbedding_tsum_le_real hp'1 hω
  set C : ℝ := C_σ ^ (1 / p) * C_ω ^ (1 / p')
  refine ⟨C, by positivity, fun β {f g} hf0 hg0 hf_lp hg_lp ↦ ?_⟩
  obtain ⟨hsumm_f, htsum_f⟩ := hcarl_σ β hf0 hf_lp
  obtain ⟨hsumm_g, htsum_g⟩ := hcarl_ω β hg0 hg_lp
  have hnorm_ofReal_int : ∀ {h : ℂ → ℝ} {ν : ℂ → ℝ}, 0 ≤ᵐ[diskArea] h → IsDiskWeight ν →
      ∀ {q : ℝ}, 0 < q → MemLp (fun z ↦ (h z : ℂ)) (ENNReal.ofReal q) (weightedDiskMeasure ν) →
      ∫ z, h z ^ q * ν z ∂diskArea =
        (eLpNorm (fun z ↦ (h z : ℂ)) (ENNReal.ofReal q) (weightedDiskMeasure ν)).toReal ^ q := by
    intro h ν hh0 hν q hq hlp
    rw [(integrable_and_eLpNorm_rpow_toReal_eq hq hν hlp).2]
    exact integral_congr_ae (hh0.mono fun z hz ↦ by
      dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg hz])
  have hf_norm_int := hnorm_ofReal_int hf0 hσ_wt hp0 hf_lp
  have hg_norm_int := hnorm_ofReal_int hg0 hω_wt hp'0 hg_lp
  have hgω_int : Integrable (fun z ↦ g z * ω z) diskArea :=
    (integrable_norm_mul_of_memLp_weightedDiskMeasure hp'1.le hω_wt hg_lp).congr
      (hg0.mono fun z hz ↦ by dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg hz])
  let avg_σ : {q : ℕ × ℕ // q.2 < 2 ^ q.1} → ℝ := fun q ↦
    (weightedDiskMeasure σ (dyadicSquare β q.1.1 q.1.2)).toReal⁻¹ *
      ∫ w in dyadicSquare β q.1.1 q.1.2, f w * σ w ∂diskArea
  let avg_ω : {q : ℕ × ℕ // q.2 < 2 ^ q.1} → ℝ := fun q ↦
    (weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal⁻¹ *
      ∫ w in dyadicSquare β q.1.1 q.1.2, g w * ω w ∂diskArea
  let A_q : {q : ℕ × ℕ // q.2 < 2 ^ q.1} → ℝ := fun q ↦
    (weightedDiskMeasure σ (dyadicSquare β q.1.1 q.1.2)).toReal ^ (1 / p) * avg_σ q
  let B_q : {q : ℕ × ℕ // q.2 < 2 ^ q.1} → ℝ := fun q ↦
    (weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal ^ (1 / p') * avg_ω q
  have havgσ_nn : ∀ q, 0 ≤ avg_σ q := fun q ↦ mul_nonneg (by positivity)
    (integral_nonneg_of_ae (ae_mono Measure.restrict_le_self
      ((hf0.and hσ_wt.nonneg_ae).mono fun _ ⟨h1, h2⟩ ↦ mul_nonneg h1 h2)))
  have havgω_nn : ∀ q, 0 ≤ avg_ω q := fun q ↦ mul_nonneg (by positivity)
    (integral_nonneg_of_ae (ae_mono Measure.restrict_le_self
      ((hg0.and hω_wt.nonneg_ae).mono fun _ ⟨h1, h2⟩ ↦ mul_nonneg h1 h2)))
  have hAq_pow : (fun q ↦ A_q q ^ p) = fun q ↦
      (weightedDiskMeasure σ (dyadicSquare β q.1.1 q.1.2)).toReal * avg_σ q ^ p := funext fun q ↦ by
    dsimp [A_q]
    rw [Real.mul_rpow (by positivity) (havgσ_nn q), ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hBq_pow : (fun q ↦ B_q q ^ p') = fun q ↦
      (weightedDiskMeasure ω (dyadicSquare β q.1.1 q.1.2)).toReal * avg_ω q ^ p' :=
    funext fun q ↦ by
      dsimp [B_q]
      rw [Real.mul_rpow (by positivity) (havgω_nn q), ← Real.rpow_mul ENNReal.toReal_nonneg,
        one_div_mul_cancel hp'0.ne', Real.rpow_one]
  obtain ⟨hsumm_AB, htsum_AB⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hp
    (fun q ↦ mul_nonneg (by positivity) (havgσ_nn q))
    (fun q ↦ mul_nonneg (by positivity) (havgω_nn q))
    (hAq_pow.symm ▸ hsumm_f) (hBq_pow.symm ▸ hsumm_g)
  let F_q : {q : ℕ × ℕ // q.2 < 2 ^ q.1} → ℂ → ℝ := fun q z ↦
    (dyadicSquare β q.1.1 q.1.2).indicator
      (fun u ↦ ((diskArea (dyadicSquare β q.1.1 q.1.2)).toReal ^ (α / 2))⁻¹ *
        (∫ w in dyadicSquare β q.1.1 q.1.2, f w * σ w ∂diskArea) * g u * ω u) z
  have hFq_int : ∀ q, Integrable (F_q q) diskArea := fun q ↦ by
    have heq : F_q q = (dyadicSquare β q.1.1 q.1.2).indicator (fun u ↦
        (((diskArea (dyadicSquare β q.1.1 q.1.2)).toReal ^ (α / 2))⁻¹ *
          ∫ w in dyadicSquare β q.1.1 q.1.2, f w * σ w ∂diskArea) * (g u * ω u)) := by
      ext u; by_cases hu : u ∈ dyadicSquare β q.1.1 q.1.2 <;> simp [F_q, hu, mul_assoc]
    rw [heq]; exact (hgω_int.const_mul _).indicator measurableSet_dyadicSquare
  have hFq_ae_nn : ∀ q, 0 ≤ᵐ[diskArea] F_q q := fun q ↦ by
    filter_upwards [hg0, hω_wt.nonneg_ae] with z hgz hωz
    have hgz' : 0 ≤ g z := hgz; have hωz' : 0 ≤ ω z := hωz
    dsimp [F_q]
    by_cases hz : z ∈ dyadicSquare β q.1.1 q.1.2
    · rw [Set.indicator_of_mem hz]
      have hint_nn : 0 ≤ ∫ w in dyadicSquare β q.1.1 q.1.2, f w * σ w ∂diskArea :=
        integral_nonneg_of_ae (ae_mono Measure.restrict_le_self
          ((hf0.and hσ_wt.nonneg_ae).mono fun _ ⟨h1, h2⟩ ↦ mul_nonneg h1 h2))
      exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)) hint_nn) hgz') hωz'
    · simp [hz]
  have hFq_int_val : ∀ q, ∫ z, F_q q z ∂diskArea =
      ((diskArea (dyadicSquare β q.1.1 q.1.2)).toReal ^ (α / 2))⁻¹ *
        (∫ w in dyadicSquare β q.1.1 q.1.2, f w * σ w ∂diskArea) *
        (∫ z in dyadicSquare β q.1.1 q.1.2, g z * ω z ∂diskArea) := fun q ↦ by
    dsimp [F_q]; rw [integral_indicator measurableSet_dyadicSquare]
    simp_rw [mul_assoc (((diskArea (dyadicSquare β q.1.1 q.1.2)).toReal ^ (α / 2))⁻¹ * _)]
    rw [integral_const_mul]
  have hFq_int_le : ∀ q, ∫ z, F_q q z ∂diskArea ≤
      (hardyKernelWeightChar p p' α ω).toReal ^ (1 / p) * (A_q q * B_q q) := fun q ↦ by
    set S := dyadicSquare β q.1.1 q.1.2
    have _ := isFiniteMeasure_weightedDiskMeasure hω_wt
    have _ := isFiniteMeasure_weightedDiskMeasure hσ_wt
    have hD_pos : 0 < diskArea S := diskArea_dyadicSquare_pos β q.1.1 q.1.2
    have hW_ne : (weightedDiskMeasure ω S).toReal ≠ 0 :=
      (ENNReal.toReal_pos (weightedDiskMeasure_pos_of_diskArea_pos hω_wt.measurable
        hω_wt.forall_pos hD_pos).ne' (measure_ne_top _ _)).ne'
    have hS_ne : (weightedDiskMeasure σ S).toReal ≠ 0 :=
      (ENNReal.toReal_pos (weightedDiskMeasure_pos_of_diskArea_pos hσ_wt.measurable
        hσ_wt.forall_pos hD_pos).ne' (measure_ne_top _ _)).ne'
    have hchar_q := dyadicSquare_measure_mul_dual_div_rpow_le (β := β) hp hω_wt hσ_wt hchar
      q.1.1 q.1.2
    change (weightedDiskMeasure ω S).toReal * (weightedDiskMeasure σ S).toReal *
        ((diskArea S).toReal ^ (α / 2))⁻¹ ≤
      (hardyKernelWeightChar p p' α ω).toReal ^ (1 / p) *
        (weightedDiskMeasure σ S).toReal ^ (1 / p) *
        (weightedDiskMeasure ω S).toReal ^ (1 / p') at hchar_q
    rw [hFq_int_val q]
    have hrw : ((diskArea S).toReal ^ (α / 2))⁻¹ * (∫ w in S, f w * σ w ∂diskArea) *
        (∫ z in S, g z * ω z ∂diskArea) =
        ((weightedDiskMeasure ω S).toReal * (weightedDiskMeasure σ S).toReal *
          ((diskArea S).toReal ^ (α / 2))⁻¹) * (avg_σ q * avg_ω q) := by
      change ((diskArea S).toReal ^ (α / 2))⁻¹ * (∫ w in S, f w * σ w ∂diskArea) *
          (∫ z in S, g z * ω z ∂diskArea) =
        ((weightedDiskMeasure ω S).toReal * (weightedDiskMeasure σ S).toReal *
          ((diskArea S).toReal ^ (α / 2))⁻¹) *
        (((weightedDiskMeasure σ S).toReal⁻¹ * ∫ w in S, f w * σ w ∂diskArea) *
          ((weightedDiskMeasure ω S).toReal⁻¹ * ∫ z in S, g z * ω z ∂diskArea))
      field_simp [hW_ne, hS_ne]
    rw [hrw]
    refine (mul_le_mul_of_nonneg_right hchar_q (mul_nonneg (havgσ_nn q) (havgω_nn q))).trans_eq ?_
    dsimp [A_q, B_q, avg_σ, avg_ω, S]; ring
  have hFq_norm_int : ∀ q, ∫ z, ‖F_q q z‖ ∂diskArea = ∫ z, F_q q z ∂diskArea := fun q ↦
    integral_congr_ae ((hFq_ae_nn q).mono fun z hz ↦ Real.norm_of_nonneg hz)
  have hsumm_norm : Summable (fun q ↦ ∫ z, ‖F_q q z‖ ∂diskArea) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun q ↦ (hFq_norm_int q).trans_le (hFq_int_le q))
      (hsumm_AB.mul_left ((hardyKernelWeightChar p p' α ω).toReal ^ (1 / p)))
  have hpt_tsum : ∀ z, (weightedDyadicBoxOp α β σ (fun w ↦ (f w : ℂ)) z).re * g z * ω z =
      ∑' q, F_q q z := fun z ↦ by
    rw [weightedDyadicBoxOp_def,
      show (fun w ↦ (σ w : ℂ) * (f w : ℂ)) = fun w ↦ ((f w * σ w : ℝ) : ℂ) by
        ext w; push_cast; ring]
    have hre_tsum : (dyadicBoxOp α β (fun w ↦ ((f w * σ w : ℝ) : ℂ)) z).re =
        ∑' q : {q : ℕ × ℕ // q.2 < 2 ^ q.1},
          (dyadicSquare β q.1.1 q.1.2).indicator
            (fun _ ↦ ((diskArea (dyadicSquare β q.1.1 q.1.2)).toReal ^ (α / 2))⁻¹ *
              ∫ w in dyadicSquare β q.1.1 q.1.2, f w * σ w ∂diskArea) z := by
      rw [dyadicBoxOp_def, ← Complex.reCLM_apply,
        Complex.reCLM.map_tsum (summable_dyadicBoxOp_term α β (fun w ↦ ((f w * σ w : ℝ) : ℂ)) z)]
      refine tsum_congr fun q ↦ ?_
      by_cases hz : z ∈ dyadicSquare β q.1.1 q.1.2
      · simp only [Set.indicator_of_mem hz, Complex.reCLM_apply, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [integral_complex_ofReal, Complex.ofReal_re]
      · simp [hz]
    rw [hre_tsum, ← tsum_mul_right, ← tsum_mul_right]
    congr 1 with q
    by_cases hz : z ∈ dyadicSquare β q.1.1 q.1.2 <;> simp [F_q, hz]
  have hint_total : Integrable (fun z ↦ ∑' q, F_q q z) diskArea := by
    refine ⟨aestronglyMeasurable_iff_aemeasurable.mpr
      (AEMeasurable.tsum fun q ↦ (hFq_int q).1.aemeasurable), ?_⟩
    have hfin : ∫⁻ z, ∑' q, ‖F_q q z‖ₑ ∂diskArea < ∞ := by
      rw [lintegral_tsum (fun q ↦ (hFq_int q).1.eNorm),
        show (fun q ↦ ∫⁻ z, ‖F_q q z‖ₑ ∂diskArea) =
          fun q ↦ ENNReal.ofReal (∫ z, ‖F_q q z‖ ∂diskArea) from
          funext fun q ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hFq_int q)).symm,
        ← ENNReal.ofReal_tsum_of_nonneg
          (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsumm_norm]
      exact ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt (lintegral_mono_ae ((ae_lt_top'
      (AEMeasurable.tsum fun q ↦ (hFq_int q).1.eNorm) hfin.ne).mono fun z hz ↦ ?_)) hfin
    have hsum_z : Summable (fun q ↦ ‖F_q q z‖) := NNReal.summable_coe.mpr
      (ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [eNorm_eq_nnNorm] using hz.ne))
    have hcoe := ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsum_z)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_z, ofReal_norm] at hcoe
    exact hcoe.trans_eq (tsum_congr fun q ↦ ofReal_norm _)
  refine ⟨hint_total.congr (Filter.Eventually.of_forall fun z ↦ (hpt_tsum z).symm), ?_⟩
  have htsum_Aq_le : (∑' q, A_q q ^ p) ^ (1 / p) ≤ C_σ ^ (1 / p) *
      (eLpNorm (fun z ↦ (f z : ℂ)) (ENNReal.ofReal p) (weightedDiskMeasure σ)).toReal := by
    have hr := Real.rpow_le_rpow (tsum_nonneg fun q ↦ Real.rpow_nonneg (mul_nonneg (by positivity)
      (havgσ_nn q)) p) (hAq_pow.symm ▸ htsum_f) (one_div_nonneg.mpr hp0.le)
    rwa [hf_norm_int, Real.mul_rpow hCσ_pos.le (by positivity),
      ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
  have htsum_Bq_le : (∑' q, B_q q ^ p') ^ (1 / p') ≤ C_ω ^ (1 / p') *
      (eLpNorm (fun z ↦ (g z : ℂ)) (ENNReal.ofReal p') (weightedDiskMeasure ω)).toReal := by
    have hr := Real.rpow_le_rpow (tsum_nonneg fun q ↦ Real.rpow_nonneg (mul_nonneg (by positivity)
      (havgω_nn q)) p') (hBq_pow.symm ▸ htsum_g) (one_div_nonneg.mpr hp'0.le)
    rwa [hg_norm_int, Real.mul_rpow hCω_pos.le (by positivity),
      ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp'0.ne', Real.rpow_one] at hr
  calc ∫ z, (weightedDyadicBoxOp α β σ (fun w ↦ (f w : ℂ)) z).re * g z * ω z ∂diskArea
      = ∫ z, ∑' q, F_q q z ∂diskArea := by simp_rw [hpt_tsum]
    _ = ∑' q, ∫ z, F_q q z ∂diskArea :=
        (integral_tsum_of_summable_integral_norm hFq_int hsumm_norm).symm
    _ ≤ ∑' q, (hardyKernelWeightChar p p' α ω).toReal ^ (1 / p) * (A_q q * B_q q) :=
        Summable.tsum_le_tsum hFq_int_le
          (Summable.of_nonneg_of_le (fun q ↦ integral_nonneg_of_ae (hFq_ae_nn q))
            hFq_int_le (hsumm_AB.mul_left _)) (hsumm_AB.mul_left _)
    _ = (hardyKernelWeightChar p p' α ω).toReal ^ (1 / p) * ∑' q, A_q q * B_q q := tsum_mul_left
    _ ≤ (hardyKernelWeightChar p p' α ω).toReal ^ (1 / p) *
          ((∑' q, A_q q ^ p) ^ (1 / p) * (∑' q, B_q q ^ p') ^ (1 / p')) :=
        mul_le_mul_of_nonneg_left htsum_AB (by positivity)
    _ ≤ (hardyKernelWeightChar p p' α ω).toReal ^ (1 / p) *
          ((C_σ ^ (1 / p) * (eLpNorm (fun z ↦ (f z : ℂ)) (ENNReal.ofReal p)
            (weightedDiskMeasure σ)).toReal) *
          (C_ω ^ (1 / p') * (eLpNorm (fun z ↦ (g z : ℂ)) (ENNReal.ofReal p')
            (weightedDiskMeasure ω)).toReal)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul htsum_Aq_le htsum_Bq_le
          (Real.rpow_nonneg (tsum_nonneg fun q ↦ Real.rpow_nonneg
            (mul_nonneg (by positivity) (havgω_nn q)) p') _) (by positivity)) (by positivity)
    _ = C * (hardyKernelWeightChar p p' α ω).toReal ^ (1 / p) *
          (eLpNorm (fun z ↦ (f z : ℂ)) (ENNReal.ofReal p) (weightedDiskMeasure σ)).toReal *
          (eLpNorm (fun z ↦ (g z : ℂ)) (ENNReal.ofReal p') (weightedDiskMeasure ω)).toReal := by
        dsimp [C]; ring

/-- **Boundedness of `dyadicBoxOp` under reverse doubling**: if `p.HolderConjugate p'`, both `ω`
and `dualDiskWeight p' ω` satisfy `HasReverseDoubling`, and `hardyKernelWeightChar p p' α ω < ∞`,
then `IsBoundedDyadicBoxOp α β p ω` holds for every shift `β : ℝ`. -/
theorem isBoundedDyadicBoxOp_of_hasReverseDoubling {α p p' : ℝ} (hp : p.HolderConjugate p')
    {ω : ℂ → ℝ} (hω : HasReverseDoubling ω) (hσ : HasReverseDoubling (dualDiskWeight p' ω))
    (hchar : hardyKernelWeightChar p p' α ω < ∞) (β : ℝ) :
    IsBoundedDyadicBoxOp α β p ω := by
  have hp0 : 0 < p := hp.pos
  have hp'0 : 0 < p' := hp.symm.pos
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.lt
  have hqp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  set σ := dualDiskWeight p' ω
  obtain ⟨hω_wt, _⟩ := hasReverseDoubling_iff.mp hω
  obtain ⟨hσ_wt, _⟩ := hasReverseDoubling_iff.mp hσ
  have _ : IsFiniteMeasure (weightedDiskMeasure ω) := isFiniteMeasure_weightedDiskMeasure hω_wt
  have _ : IsFiniteMeasure (weightedDiskMeasure σ) := isFiniteMeasure_weightedDiskMeasure hσ_wt
  rw [isBoundedDyadicBoxOp_iff_weighted hp hω_wt, isBoundedWeightedDyadicBoxOp_iff]
  obtain ⟨C, hC_pos, hpair⟩ := integral_weightedDyadicBoxOp_mul_le (α := α) hp hω hσ hchar
  set K : ℝ := C * (hardyKernelWeightChar p p' α ω).toReal ^ (1 / p)
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨K, hK_nn, fun f hf ↦ ?_⟩
  have hf_norm_asm : AEStronglyMeasurable (fun w ↦ (‖f w‖ : ℂ)) (weightedDiskMeasure σ) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable.norm
  have hf_norm_eq : eLpNorm (fun w ↦ (‖f w‖ : ℂ)) (ENNReal.ofReal p) (weightedDiskMeasure σ) =
      eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ) :=
    eLpNorm_congr_norm_ae hf_norm_asm hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by simp [Complex.norm_real])
  have hf_norm_lp : MemLp (fun w ↦ (‖f w‖ : ℂ)) (ENNReal.ofReal p) (weightedDiskMeasure σ) :=
    memLp_iff.mpr (hf_norm_eq ▸ hf.eLpNorm_lt_top)
  have hfσ_int : Integrable (fun w ↦ ‖f w‖ * σ w) diskArea :=
    integrable_norm_mul_of_memLp_weightedDiskMeasure hp.lt.le hσ_wt hf
  let U : ℂ → ℝ := fun z ↦ (weightedDyadicBoxOp α β σ (fun w ↦ (‖f w‖ : ℂ)) z).re
  have hU_meas : Measurable U :=
    Complex.continuous_re.measurable.comp (measurable_weightedDyadicBoxOp α β σ _)
  have hU_nn : ∀ z, 0 ≤ U z := fun z ↦ by
    dsimp [U]
    rw [weightedDyadicBoxOp_def, show (fun w ↦ (σ w : ℂ) * (‖f w‖ : ℂ)) =
      fun w ↦ ((‖f w‖ * σ w : ℝ) : ℂ) by ext w; push_cast; ring]
    exact (re_dyadicBoxOp_ofReal_nonneg α β
      (hσ_wt.nonneg_ae.mono fun w hw ↦ mul_nonneg (norm_nonneg _) hw) z).1
  have hT_le_U : ∀ z, ‖weightedDyadicBoxOp α β σ f z‖ ≤ U z := fun z ↦ by
    dsimp [U]
    rw [weightedDyadicBoxOp_def, weightedDyadicBoxOp_def,
      show (fun w ↦ (σ w : ℂ) * (‖f w‖ : ℂ)) = fun w ↦ ((‖f w‖ * σ w : ℝ) : ℂ) by
        ext w; push_cast; ring, dyadicBoxOp_eq_sum, dyadicBoxOp_ofReal, Complex.ofReal_re]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    by_cases hz : z ∈ dyadicSquare β n k
    · simp only [Set.indicator_of_mem hz, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_)
        (by positivity)
      exact integral_congr_ae (ae_mono Measure.restrict_le_self (hσ_wt.nonneg_ae.mono fun w hw ↦ by
        dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, mul_comm]))
    · simp [hz]
  have hU_bdd : ∀ N : ℕ, ∃ B_N : ℝ, ∀ z, dyadicGen z < N → U z ≤ B_N := fun N ↦ by
    refine ⟨∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n),
      ((diskArea (dyadicSquare β n k)).toReal ^ (α / 2))⁻¹ * ∫ w, ‖f w‖ * σ w ∂diskArea,
      fun z hzN ↦ ?_⟩
    dsimp [U]
    rw [weightedDyadicBoxOp_def, show (fun w ↦ (σ w : ℂ) * (‖f w‖ : ℂ)) =
      fun w ↦ ((‖f w‖ * σ w : ℝ) : ℂ) by ext w; push_cast; ring,
      dyadicBoxOp_ofReal, Complex.ofReal_re]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun m _ _ ↦
      Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (by positivity)
        (integral_nonneg_of_ae (ae_mono Measure.restrict_le_self
          (hσ_wt.nonneg_ae.mono fun w hw ↦ mul_nonneg (norm_nonneg _) hw)))) z).trans
      (Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun k _ ↦ ?_)
    have hint_le : ∫ w in dyadicSquare β n k, ‖f w‖ * σ w ∂diskArea ≤
        ∫ w, ‖f w‖ * σ w ∂diskArea :=
      setIntegral_le_integral hfσ_int
        (hσ_wt.nonneg_ae.mono fun w hw ↦ mul_nonneg (norm_nonneg _) hw)
    by_cases hzs : z ∈ dyadicSquare β n k
    · simp only [Set.indicator_of_mem hzs]; exact mul_le_mul_of_nonneg_left hint_le (by positivity)
    · simp only [Set.indicator_of_notMem hzs]
      exact mul_nonneg (by positivity) (integral_nonneg_of_ae
        (hσ_wt.nonneg_ae.mono fun w hw ↦ mul_nonneg (norm_nonneg _) hw))
  let E_m : ℕ → Set ℂ := fun m ↦ {z ∈ ball (0 : ℂ) 1 | ‖z‖ ≤ 1 - (2 : ℝ)⁻¹ ^ (m + 1)}
  have hEm_meas : ∀ m, MeasurableSet (E_m m) := fun m ↦
    isOpen_ball.measurableSet.inter (measurableSet_le measurable_norm measurable_const)
  have hUp_step : ∀ m : ℕ, ∫⁻ z in E_m m, ENNReal.ofReal (U z) ^ p *
        ENNReal.ofReal (ω z) ∂diskArea ≤
      ENNReal.ofReal (K ^ p) * (eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)) ^ p := by
    intro m
    obtain ⟨B, hB⟩ := hU_bdd (m + 2)
    set B_m : ℝ := max B 0
    have hBm : ∀ z ∈ E_m m, U z ≤ B_m := fun z hz ↦ (hB z (by
      have hrad2 := (dyadicGen_radial_spec hz.1).2
      by_contra! hge
      have hpow_lt : (2 : ℝ)⁻¹ ^ dyadicGen z < (2 : ℝ)⁻¹ ^ (m + 1) :=
        pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)
      linarith [hz.2, hrad2, hpow_lt])).trans (le_max_left _ _)
    let g_m : ℂ → ℝ := (E_m m).indicator (fun z ↦ U z ^ (p - 1))
    have hgm_nn : ∀ z, 0 ≤ g_m z := fun z ↦
      Set.indicator_nonneg (fun u _ ↦ Real.rpow_nonneg (hU_nn u) _) z
    have hgm_lp : MemLp (fun z ↦ (g_m z : ℂ)) (ENNReal.ofReal p') (weightedDiskMeasure ω) :=
      MemLp.of_bound (Complex.measurable_ofReal.comp
        ((hU_meas.pow_const (p - 1)).indicator (hEm_meas m))).aestronglyMeasurable
        (B_m ^ (p - 1)) (Filter.Eventually.of_forall fun z ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (hgm_nn z)]
          by_cases hz : z ∈ E_m m
          · simp only [g_m, Set.indicator_of_mem hz]
            exact Real.rpow_le_rpow (hU_nn z) (hBm z hz) hp1.le
          · simp only [g_m, Set.indicator_of_notMem hz]; positivity)
    obtain ⟨_, hpair_m⟩ := hpair β (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall hgm_nn) hf_norm_lp hgm_lp
    rw [hf_norm_eq] at hpair_m
    obtain ⟨hgm_int_d, hgm_eq_int⟩ := integrable_and_eLpNorm_rpow_toReal_eq hp'0 hω_wt hgm_lp
    have hIm_eq1 : ∫ z, U z * g_m z * ω z ∂diskArea = ∫ z in E_m m, U z ^ p * ω z ∂diskArea := by
      rw [← integral_indicator (hEm_meas m)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ E_m m
      · simp only [g_m, Set.indicator_of_mem hz]
        rcases eq_or_lt_of_le (hU_nn z) with h0 | hpos
        · rw [← h0, zero_mul, zero_mul, Real.zero_rpow hp0.ne', zero_mul]
        · rw [← Real.rpow_one_add' hpos.le (by linarith), show 1 + (p - 1) = p by ring]
      · simp [g_m, hz]
    have hIm_eq2 : ∫ z, ‖(g_m z : ℂ)‖ ^ p' * ω z ∂diskArea =
        ∫ z in E_m m, U z ^ p * ω z ∂diskArea := by
      rw [← integral_indicator (hEm_meas m)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (hgm_nn z)]
      by_cases hz : z ∈ E_m m
      · simp only [g_m, Set.indicator_of_mem hz, ← Real.rpow_mul (hU_nn z), hp.sub_one_mul_conj]
      · simp [g_m, hz, Real.zero_rpow hp'0.ne']
    set I_m : ℝ := ∫ z in E_m m, U z ^ p * ω z ∂diskArea
    have hIm_nn : 0 ≤ I_m := integral_nonneg_of_ae (ae_mono Measure.restrict_le_self
      (hω_wt.nonneg_ae.mono fun z hz ↦ mul_nonneg (Real.rpow_nonneg (hU_nn z) _) hz))
    have hnorm_gm_eq : (eLpNorm (fun z ↦ (g_m z : ℂ)) (ENNReal.ofReal p')
        (weightedDiskMeasure ω)).toReal = I_m ^ (1 / p') := by
      have hr := congrArg (fun x : ℝ ↦ x ^ (1 / p')) (hgm_eq_int.trans hIm_eq2)
      rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp'0.ne', Real.rpow_one] at hr
    have hIm_le_pow : I_m ≤ K ^ p *
        (eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)).toReal ^ p := by
      rcases eq_or_lt_of_le hIm_nn with hI0 | hI_pos
      · rw [← hI0]; positivity
      · have hsub_eq : 1 - 1 / p' = 1 / p := by
          have hinv := hp.inv_add_inv_eq_one; field_simp at hinv ⊢; linarith
        have hIm_le_self : I_m ≤ K *
            (eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)).toReal * I_m ^ (1 / p') := by
          have hm := hpair_m
          rw [show (fun z ↦ (weightedDyadicBoxOp α β (dualDiskWeight p' ω)
              (fun w ↦ (‖f w‖ : ℂ)) z).re * g_m z * ω z) =
              fun z ↦ U z * g_m z * ω z from rfl, hIm_eq1, hnorm_gm_eq] at hm
          exact hm
        have hdiv : I_m ^ (1 / p) ≤ K *
            (eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)).toReal := by
          have hm := mul_le_mul_of_nonneg_right hIm_le_self
            (Real.rpow_nonneg hI_pos.le (-(1 / p')))
          rw [mul_assoc, ← Real.rpow_add hI_pos, add_neg_cancel, Real.rpow_zero, mul_one,
            ← Real.rpow_one_add' hI_pos.le (by linarith [one_div_pos.mpr hp0]),
            show 1 + -(1 / p') = 1 / p by linarith] at hm
          exact hm
        have hr := Real.rpow_le_rpow (by positivity) hdiv hp0.le
        rwa [← Real.rpow_mul hI_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
          Real.mul_rpow hK_nn ENNReal.toReal_nonneg] at hr
    have hint_Up : IntegrableOn (fun z ↦ U z ^ p * ω z) (E_m m) diskArea :=
      hgm_int_d.integrableOn.congr_fun (fun z hz ↦ by
        dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (hgm_nn z)]
        simp only [g_m, Set.indicator_of_mem hz, ← Real.rpow_mul (hU_nn z),
          hp.sub_one_mul_conj]) (hEm_meas m)
    have hlint_Em : ∫⁻ z in E_m m, ENNReal.ofReal (U z) ^ p *
        ENNReal.ofReal (ω z) ∂diskArea = ENNReal.ofReal I_m := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_Up (ae_mono Measure.restrict_le_self
        (hω_wt.nonneg_ae.mono fun z hz ↦ mul_nonneg (Real.rpow_nonneg (hU_nn z) _) hz))]
      exact lintegral_congr fun z ↦ by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hU_nn z) _),
          ENNReal.ofReal_rpow_of_nonneg (hU_nn z) hp0.le]
    rw [hlint_Em]
    exact (ENNReal.ofReal_le_ofReal hIm_le_pow).trans_eq (by
      rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
        hp0.le, ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne])
  have hT_meas : Measurable (weightedDyadicBoxOp α β σ f) := measurable_weightedDyadicBoxOp α β σ f
  have hT_lint : ∫⁻ z, ‖weightedDyadicBoxOp α β σ f z‖ₑ ^ p ∂weightedDiskMeasure ω ≤
      ENNReal.ofReal (K ^ p) * (eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)) ^ p := by
    rw [weightedDiskMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      hω_wt.measurable.ennreal_ofReal.aemeasurable (hT_meas.eNorm.pow_const p).aemeasurable,
      ← diskArea_restrict_ball]
    refine (lintegral_mono (g := fun z ↦ ENNReal.ofReal (U z) ^ p * ENNReal.ofReal (ω z))
      fun z ↦ ?_).trans ?_
    · simp only [Pi.mul_apply]; rw [mul_comm, ← ofReal_norm]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hT_le_U z)) hp0.le) _
    · have hUnion_Em : (⋃ m : ℕ, E_m m) = ball (0 : ℂ) 1 := by
        refine Subset.antisymm (iUnion_subset fun _ _ hz ↦ hz.1) fun z hz ↦ ?_
        obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr (mem_ball_zero_iff.mp hz))
          (by norm_num : (2 : ℝ)⁻¹ < 1)
        have hpow_le : (2 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ m :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ m)
        exact mem_iUnion.mpr ⟨m, hz, by linarith⟩
      have hEm_mono : Monotone E_m := fun m₁ m₂ hm z hz ↦ ⟨hz.1, hz.2.trans (by
        linarith [pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
          (Nat.add_le_add_right hm 1)])⟩
      rw [← hUnion_Em, setLIntegral_iUnion_of_directed _ hEm_mono.directed_le]
      exact iSup_le hUp_step
  have heLp_le : eLpNorm (weightedDyadicBoxOp α β σ f) (ENNReal.ofReal p)
      (weightedDiskMeasure ω) ≤
      ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top
      hT_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    have hr := ENNReal.rpow_le_rpow hT_lint (one_div_nonneg.mpr hp0.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
      ← ENNReal.ofReal_rpow_of_nonneg hK_nn hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hr
    simpa [one_div, mul_inv_cancel₀ hp0.ne'] using hr
  exact ⟨memLp_iff.mpr (heLp_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    hf.eLpNorm_lt_top)), heLp_le⟩

/-- **Sufficiency under reverse doubling**: if `0 < α`, `p.HolderConjugate p'`, both `ω` and
`dualDiskWeight p' ω` satisfy `HasReverseDoubling`, and `hardyKernelWeightChar p p' α ω < ∞`, then
`hardyKernelOp α` is bounded on `L^p(ω)` (`IsBoundedHardyKernelOp α p ω`). -/
theorem isBoundedHardyKernelOp_of_hasReverseDoubling {α p p' : ℝ} (hα : 0 < α)
    (hp : p.HolderConjugate p') {ω : ℂ → ℝ} (hω : HasReverseDoubling ω)
    (hσ : HasReverseDoubling (dualDiskWeight p' ω))
    (hchar : hardyKernelWeightChar p p' α ω < ∞) :
    IsBoundedHardyKernelOp α p ω := by
  obtain ⟨hω_wt, _⟩ := hasReverseDoubling_iff.mp hω
  obtain ⟨hσ_wt, _⟩ := hasReverseDoubling_iff.mp hσ
  obtain ⟨C₃, hC₃_pos, hdom⟩ := norm_hardyKernelOp_le_dyadicBoxOp_norm hα
  obtain ⟨C₀, hC₀_nn, hbd₀⟩ :=
    isBoundedDyadicBoxOp_iff.mp (isBoundedDyadicBoxOp_of_hasReverseDoubling hp hω hσ hchar 0)
  obtain ⟨C₁, hC₁_nn, hbd₁⟩ :=
    isBoundedDyadicBoxOp_iff.mp (isBoundedDyadicBoxOp_of_hasReverseDoubling hp hω hσ hchar (1 / 3))
  rw [isBoundedHardyKernelOp_iff]
  refine ⟨C₃ * (C₀ + C₁), by positivity, fun f hf ↦ ?_⟩
  have hf_int : Integrable f diskArea :=
    integrable_diskArea_of_memLp_weightedDiskMeasure hp hω_wt hσ_wt.integrable hf
  have hf_norm_eq : eLpNorm (fun w ↦ (‖f w‖ : ℂ)) (ENNReal.ofReal p) (weightedDiskMeasure ω) =
      eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure ω) :=
    eLpNorm_congr_norm_ae
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable.norm)
      hf.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ by simp [Complex.norm_real])
  have hf_norm_lp : MemLp (fun w ↦ (‖f w‖ : ℂ)) (ENNReal.ofReal p) (weightedDiskMeasure ω) :=
    memLp_iff.mpr (hf_norm_eq ▸ hf.eLpNorm_lt_top)
  obtain ⟨hT₀_lp, hT₀_norm⟩ := hbd₀ (fun w ↦ (‖f w‖ : ℂ)) hf_norm_lp
  obtain ⟨hT₁_lp, hT₁_norm⟩ := hbd₁ (fun w ↦ (‖f w‖ : ℂ)) hf_norm_lp
  rw [hf_norm_eq] at hT₀_norm hT₁_norm
  let S : ℂ → ℂ := fun z ↦ (C₃ : ℂ) * (dyadicBoxOp α 0 (fun w ↦ (‖f w‖ : ℂ)) z +
    dyadicBoxOp α (1 / 3) (fun w ↦ (‖f w‖ : ℂ)) z)
  have hae_dom : ∀ᵐ z ∂weightedDiskMeasure ω, ‖hardyKernelOp α f z‖ ≤ ‖S z‖ := by
    refine (ae_mem_ball_weightedDiskMeasure ω).mono fun z hz ↦ ?_
    have h0 := re_dyadicBoxOp_ofReal_nonneg α 0
      (Filter.Eventually.of_forall fun w ↦ norm_nonneg (f w)) z
    have h1 := re_dyadicBoxOp_ofReal_nonneg α (1 / 3)
      (Filter.Eventually.of_forall fun w ↦ norm_nonneg (f w)) z
    have hS_norm : ‖S z‖ = C₃ * ((dyadicBoxOp α 0 (fun w ↦ (‖f w‖ : ℂ)) z).re +
        (dyadicBoxOp α (1 / 3) (fun w ↦ (‖f w‖ : ℂ)) z).re) := by
      dsimp [S]; rw [h0.2, h1.2, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hC₃_pos.le (add_nonneg h0.1 h1.1))]; simp
    exact hS_norm ▸ hdom hf_int z hz
  have hK_asm : AEStronglyMeasurable (hardyKernelOp α f) (weightedDiskMeasure ω) :=
    aestronglyMeasurable_hardyKernelOp hf_int _
  have htri : eLpNorm S (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤ ENNReal.ofReal C₃ *
      (eLpNorm (dyadicBoxOp α 0 (fun w ↦ (‖f w‖ : ℂ))) (ENNReal.ofReal p)
          (weightedDiskMeasure ω) +
        eLpNorm (dyadicBoxOp α (1 / 3) (fun w ↦ (‖f w‖ : ℂ))) (ENNReal.ofReal p)
          (weightedDiskMeasure ω)) := by
    rw [show S = (C₃ : ℂ) • (dyadicBoxOp α 0 (fun w ↦ (‖f w‖ : ℂ)) +
      dyadicBoxOp α (1 / 3) (fun w ↦ (‖f w‖ : ℂ))) from rfl, eLpNorm_const_smul,
      show ‖(C₃ : ℂ)‖ₑ = ENNReal.ofReal C₃ by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC₃_pos.le]]
    exact mul_le_mul_right (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp.lt.le)) _
  exact ⟨((hT₀_lp.add hT₁_lp).const_mul (C₃ : ℂ)).mono hK_asm hae_dom,
    (eLpNorm_mono_ae hK_asm hae_dom).trans (htri.trans (mul_le_mul_right
      (add_le_add hT₀_norm hT₁_norm) _ |>.trans_eq (by
        rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add hC₀_nn hC₁_nn,
          ← ENNReal.ofReal_mul hC₃_pos.le])))⟩

/-- **Sufficiency under doubling weights**: if `0 < α`, `p.HolderConjugate p'`, both `ω` and
`dualDiskWeight p' ω` satisfy `IsDoublingDiskWeight`, and `hardyKernelWeightChar p p' α ω < ∞`,
then `hardyKernelOp α` is bounded on `L^p(ω)` (`IsBoundedHardyKernelOp α p ω`). -/
theorem isBoundedHardyKernelOp_of_isDoublingDiskWeight {α p p' : ℝ} (hα : 0 < α)
    (hp : p.HolderConjugate p') {ω : ℂ → ℝ} (hω : IsDoublingDiskWeight ω)
    (hσ : IsDoublingDiskWeight (dualDiskWeight p' ω))
    (hchar : hardyKernelWeightChar p p' α ω < ∞) :
    IsBoundedHardyKernelOp α p ω :=
  isBoundedHardyKernelOp_of_hasReverseDoubling hα hp hω.hasReverseDoubling hσ.hasReverseDoubling
    hchar

end Papers.arxiv_2504_09992
