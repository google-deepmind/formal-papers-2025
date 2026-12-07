/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, Egor D. Shermatov,
   "Applying the Spectral Method for Modeling Linear Filters: Butterworth, Linkwitz-Riley, and
   Chebyshev filters", arXiv:2508.07206 (v2), https://arxiv.org/abs/2508.07206, DOI:
   https://doi.org/10.1016/j.fraope.2026.100508. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07206.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Complex.BigOperators

/-!
# Frequency Scaling, Butterworth, and Linkwitz--Riley Filters (`arXiv:2508.07206v2`)

Cutoff frequency scaling, ideal filter complementarity, Butterworth filters, and Linkwitz--Riley
cascade filters from Sections 4.1--4.2 of Konstantin A. Rybakov and Egor D. Shermatov,
*Applying the Spectral Method for Modeling Linear Filters: Butterworth, Linkwitz--Riley, and
Chebyshev Filters* (`arXiv:2508.07206v2`), proved under standard Lean axioms.

## Main declarations

* `lowPassScaleFun_at_cutoff`, `highPassScaleFun_at_cutoff`, `lowPassScaleFun_I_mul`,
  `highPassScaleFun_I_mul`, `idealLowPassMag_add_idealHighPassMag_of_ne`: cutoff frequency
  scaling and ideal low-pass/high-pass complementarity.
* `prod_Icc_even_pair`, `prod_Icc_odd_pair`, `prod_Icc_linear_eq_quad`, `aeval_range'_prod`,
  `monic_prod_Icc_eq_of_roots`: index-pairing and polynomial root-uniqueness helpers for filter
  factorizations.
* **Butterworth filters**: `bwAngle_pos`, `bwA_pos`, `re_bwPole_neg`, `normSq_bwPole`,
  `neg_I_mul_bwPole_pow_two_mul`, `exp_I_mul_bwAngle_iff_uhp_root`, `bwPole_iff_lhp_root`,
  `bwPole_mirror_conj`, `bwPole_odd_mid_eq_neg_one`, `bwPole_pair_quadratic`,
  `butterworthH_eq_quad`, `butterworthW_eq_quad`, `normSq_butterworthH_I_mul`,
  `normSq_lowPass_butterworthH_I_mul`, `normSq_highPass_butterworthH_I_mul`, and
  `butterworth_order_three_poles`.
* **Linkwitz--Riley filters**: `linkwitzRileyH_eq_sq`, `linkwitzRileyH_eq_prod_sq`,
  `linkwitzRileyW_eq_sq`, `normSq_linkwitzRileyH_I_mul`, `norm_linkwitzRileyH_I`,
  `normSq_lowPass_linkwitzRileyH_I_mul`, `normSq_highPass_linkwitzRileyH_I_mul`, and
  `linkwitzRiley_order_four_poles`.

## Source correspondence

* `Article_arXiv_v2.tex`, `\label{secFilterExamples}`
  (lines 266--386) and Figures `\label{picButterworthPoly}`, `\label{picLinkwitzRileyPoly}`.
-/

public section

namespace Papers.arxiv_2508_07206

open Complex Polynomial Set
open scoped Real


/-- Evaluating a low-pass scaled transfer function $\hat H(s) = H(s / \hat\Omega)$ at the
cutoff $s = \hat\Omega \ne 0$ recovers $H(1)$. -/
theorem lowPassScaleFun_at_cutoff {R : Type*} [GroupWithZero R] (H : R → R)
    {cutoff : R} (hΩ : cutoff ≠ 0) :
    lowPassScaleFun H cutoff cutoff = H 1 := by
  rw [lowPassScaleFun_def, div_self hΩ]

/-- Evaluating a high-pass scaled transfer function $\check H(s) = H(\hat\Omega / s)$ at the
cutoff $s = \hat\Omega \ne 0$ recovers $H(1)$. -/
theorem highPassScaleFun_at_cutoff {R : Type*} [GroupWithZero R] (H : R → R)
    {cutoff : R} (hΩ : cutoff ≠ 0) :
    highPassScaleFun H cutoff cutoff = H 1 := by
  rw [highPassScaleFun_def, div_self hΩ]

/-- Unit cutoff $\hat\Omega = 1$ leaves a low-pass transfer function unchanged. -/
theorem lowPassScaleFun_one {R : Type*} [DivInvOneMonoid R] (H : R → R) (s : R) :
    lowPassScaleFun H 1 s = H s := by
  rw [lowPassScaleFun_def, div_one]

/-- Unit cutoff $\hat\Omega = 1$ sends a high-pass transfer function to $s \mapsto H(s^{-1})$. -/
theorem highPassScaleFun_one {R : Type*} [GroupWithZero R] (H : R → R) (s : R) :
    highPassScaleFun H 1 s = H s⁻¹ := by
  rw [highPassScaleFun_def, one_div]

/-- High-pass cutoff scaling equals low-pass cutoff scaling at inverted frequency and cutoff:
$\check H(s) = \hat H_{\hat\Omega^{-1}}(s^{-1})$. -/
theorem highPassScaleFun_eq_lowPassScaleFun_inv {R : Type*} [Field R] (H : R → R)
    (cutoff s : R) :
    highPassScaleFun H cutoff s = lowPassScaleFun H cutoff⁻¹ s⁻¹ := by
  rw [highPassScaleFun_def, lowPassScaleFun_def, div_inv_eq_mul, div_eq_mul_inv, mul_comm]

/-- Low-pass frequency-axis evaluation:
$\hat H(\mathrm{i}\omega) = H(\mathrm{i}(\omega / \hat\Omega))$. -/
theorem lowPassScaleFun_I_mul (H : ℂ → ℂ) (cutoff ω : ℝ) :
    lowPassScaleFun H (cutoff : ℂ) (Complex.I * (ω : ℂ)) =
      H (Complex.I * ((ω / cutoff : ℝ) : ℂ)) := by
  rw [lowPassScaleFun_def]
  push_cast
  rw [mul_div_assoc]

/-- High-pass frequency-axis evaluation:
$\check H(\mathrm{i}\omega) = H(-\mathrm{i}(\hat\Omega / \omega))$. -/
theorem highPassScaleFun_I_mul (H : ℂ → ℂ) (cutoff ω : ℝ) :
    highPassScaleFun H (cutoff : ℂ) (Complex.I * (ω : ℂ)) =
      H (Complex.I * ((-(cutoff / ω) : ℝ) : ℂ)) := by
  rw [highPassScaleFun_def]
  congr 1
  rw [div_eq_mul_inv, mul_inv, Complex.inv_I]
  push_cast
  ring

/-- Unit cutoff $\hat\Omega = 1$ leaves the spectral low-pass operator unchanged. -/
@[simp]
theorem lowPassScaleOp_one {R A : Type*} [Field R] [MulAction R A] (W : A → A) (P : A) :
    lowPassScaleOp W (1 : R) P = W P := by
  rw [lowPassScaleOp_def, inv_one, one_smul]

/-- Unit cutoff $\hat\Omega = 1$ leaves the spectral high-pass operator unchanged. -/
@[simp]
theorem highPassScaleOp_one {R A : Type*} [Monoid R] [MulAction R A] (W : A → A) (Pinv : A) :
    highPassScaleOp W (1 : R) Pinv = W Pinv := by
  rw [highPassScaleOp_def, one_smul]

/-- Successive low-pass spectral scalings compose multiplicatively in the cutoff frequency. -/
theorem lowPassScaleOp_comp {R A : Type*} [Field R] [MulAction R A]
    (W : A → A) (Ω₁ Ω₂ : R) (P : A) :
    lowPassScaleOp (lowPassScaleOp W Ω₁) Ω₂ P = lowPassScaleOp W (Ω₁ * Ω₂) P := by
  rw [lowPassScaleOp_def, lowPassScaleOp_def, lowPassScaleOp_def, mul_inv, mul_smul]

/-- Away from the cutoff frequency $\omega \ne \hat\Omega$, the ideal low-pass and ideal
high-pass magnitude responses sum to $1$. -/
theorem idealLowPassMag_add_idealHighPassMag_of_ne {cutoff ω : ℝ} (hω : ω ≠ cutoff) :
    idealLowPassMag cutoff ω + idealHighPassMag cutoff ω = 1 := by
  rcases lt_or_gt_of_ne hω with hlt | hgt
  · rw [idealLowPassMag_of_le hlt.le, idealHighPassMag_of_lt hlt, add_zero]
  · rw [idealLowPassMag_of_lt hgt, idealHighPassMag_of_le hgt.le, zero_add]

/-- The ideal low-pass magnitude response is antitone in frequency $\omega$. -/
theorem idealLowPassMag_antitone (cutoff : ℝ) : Antitone (idealLowPassMag cutoff) := by
  intro ω₁ ω₂ hω
  by_cases h1 : ω₁ ≤ cutoff
  · rw [idealLowPassMag_of_le h1]
    by_cases h2 : ω₂ ≤ cutoff
    · rw [idealLowPassMag_of_le h2]
    · rw [idealLowPassMag_of_lt (not_le.mp h2)]
      exact zero_le_one
  · have h2 : cutoff < ω₂ := (not_le.mp h1).trans_le hω
    rw [idealLowPassMag_of_lt (not_le.mp h1), idealLowPassMag_of_lt h2]

/-- The ideal high-pass magnitude response is monotone in frequency $\omega$. -/
theorem idealHighPassMag_monotone (cutoff : ℝ) : Monotone (idealHighPassMag cutoff) := by
  intro ω₁ ω₂ hω
  by_cases h1 : cutoff ≤ ω₁
  · rw [idealHighPassMag_of_le h1, idealHighPassMag_of_le (h1.trans hω)]
  · rw [idealHighPassMag_of_lt (not_le.mp h1)]
    by_cases h2 : cutoff ≤ ω₂
    · rw [idealHighPassMag_of_le h2]
      exact zero_le_one
    · rw [idealHighPassMag_of_lt (not_le.mp h2)]

/-! ### Index-pairing and polynomial evaluation helpers -/

/-- Pair symmetric terms $f(k) \cdot f(2m + 1 - k)$ over the even interval $\{1, \dots, 2m\}$. -/
theorem prod_Icc_even_pair {M : Type*} [CommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∏ k ∈ Finset.Icc 1 (2 * m), f k =
      ∏ k ∈ Finset.Icc 1 m, (f k * f (2 * m + 1 - k)) := by
  have hunion : Finset.Icc 1 (2 * m) =
      Finset.Icc 1 m ∪ (Finset.Icc 1 m).image (fun k ↦ 2 * m + 1 - k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hx1, hx2⟩
      by_cases hxm : x ≤ m
      · exact Or.inl ⟨hx1, hxm⟩
      · refine Or.inr ⟨2 * m + 1 - x, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨hx1, hxm⟩ | ⟨k, ⟨hk1, hkm⟩, rfl⟩)
      · exact ⟨hx1, by omega⟩
      · exact ⟨by omega, by omega⟩
  have hdisj : Disjoint (Finset.Icc 1 m)
      ((Finset.Icc 1 m).image (fun k ↦ 2 * m + 1 - k)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_image] at hx1 hx2
    rcases hx2 with ⟨k, ⟨_, hkm⟩, rfl⟩
    omega
  have hinj : Set.InjOn (fun k ↦ 2 * m + 1 - k) (Finset.Icc 1 m : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    dsimp only at hab
    omega
  rw [hunion, Finset.prod_union hdisj, Finset.prod_image hinj, ← Finset.prod_mul_distrib]

/-- Extract the middle term $f(m + 1)$ and pair symmetric terms $f(k) \cdot f(2m + 2 - k)$ over
the odd interval $\{1, \dots, 2m + 1\}$. -/
theorem prod_Icc_odd_pair {M : Type*} [CommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∏ k ∈ Finset.Icc 1 (2 * m + 1), f k =
      f (m + 1) * ∏ k ∈ Finset.Icc 1 m, (f k * f (2 * m + 2 - k)) := by
  have herase : (Finset.Icc 1 (2 * m + 1)).erase (m + 1) =
      Finset.Icc 1 m ∪ (Finset.Icc 1 m).image (fun k ↦ 2 * m + 2 - k) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hxne, hx1, hx2⟩
      by_cases hxm : x ≤ m
      · exact Or.inl ⟨hx1, hxm⟩
      · refine Or.inr ⟨2 * m + 2 - x, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨hx1, hxm⟩ | ⟨k, ⟨hk1, hkm⟩, rfl⟩)
      · exact ⟨by omega, hx1, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
  have hdisj : Disjoint (Finset.Icc 1 m)
      ((Finset.Icc 1 m).image (fun k ↦ 2 * m + 2 - k)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_image] at hx1 hx2
    rcases hx2 with ⟨k, ⟨_, hkm⟩, rfl⟩
    omega
  have hinj : Set.InjOn (fun k ↦ 2 * m + 2 - k) (Finset.Icc 1 m : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    dsimp only at hab
    omega
  have hmem : m + 1 ∈ Finset.Icc 1 (2 * m + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.mul_prod_erase _ _ hmem, herase, Finset.prod_union hdisj,
    Finset.prod_image hinj, ← Finset.prod_mul_distrib]

/-- Factor a product of linear polynomials $\prod_{k=1}^n (X - p_k)$ into conjugate-pair
quadratics $q_k$ (plus a linear factor $X - \mathrm{mid}$ for odd $n$). -/
theorem prod_Icc_linear_eq_quad (n : ℕ) (p : ℕ → ℂ) (q : ℕ → ℂ[X]) (mid : ℂ)
    (hpair : ∀ k : ℕ, 1 ≤ k → k ≤ n / 2 →
      (Polynomial.X - Polynomial.C (p k)) * (Polynomial.X - Polynomial.C (p (n + 1 - k))) = q k)
    (hmid : ∀ m : ℕ, n = 2 * m + 1 → p (m + 1) = mid) :
    ∏ k ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (p k)) =
      if Even n then
        ∏ k ∈ Finset.Icc 1 (n / 2), q k
      else
        (Polynomial.X - Polynomial.C mid) * ∏ k ∈ Finset.Icc 1 ((n - 1) / 2), q k := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    have h2m : m + m = 2 * m := by ring
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, h2m, Nat.mul_div_right _ two_pos,
      prod_Icc_even_pair]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have h := hpair k hk.1 (by omega)
    simpa only [h2m] using h
  · have hodd : ¬ Even (2 * m + 1) := by simp
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd, Nat.add_sub_cancel,
      Nat.mul_div_right _ two_pos, prod_Icc_odd_pair, hmid m rfl]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have h := hpair k hk.1 (by omega)
    simpa only [Nat.add_sub_cancel, Nat.mul_div_right _ two_pos,
      show 2 * m + 1 + 1 - k = 2 * m + 2 - k by omega] using h

private lemma list_prod_range'_eq_finset_prod {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range' 1 n).map f).prod = ∏ k ∈ Finset.Icc 1 n, f k := by
  have htoFinset : (List.range' 1 n).toFinset = Finset.Icc 1 n := by
    ext k
    simp only [List.mem_toFinset, List.mem_range', Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · rintro ⟨hk1, hkn⟩
      exact ⟨k - 1, by omega, by omega⟩
  rw [← htoFinset, List.prod_toFinset f List.nodup_range']

/-- Noncommutative polynomial evaluation of a finite product over $\{1, \dots, n\}$ in any unital
$R$-algebra $A$. -/
theorem aeval_range'_prod {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (n : ℕ) (p : ℕ → R[X]) (P : A) :
    ((List.range' 1 n).map (fun k ↦ aeval P (p k))).prod =
      aeval P (∏ k ∈ Finset.Icc 1 n, p k) := by
  rw [← list_prod_range'_eq_finset_prod, map_list_prod, List.map_map]
  rfl

/-- Two monic polynomials over a field `K` of degree `d` that share `d` distinct roots are
equal. -/
theorem monic_prod_Icc_eq_of_roots {K : Type*} [Field K] (d : ℕ) (P Q : K[X])
    (hP_monic : P.Monic) (hQ_monic : Q.Monic)
    (hP_deg : P.natDegree = d) (hQ_deg : Q.natDegree = d)
    (S : Finset K) (hcardS : S.card = d)
    (hroots : ∀ w ∈ S, P.eval w = 0 ∧ Q.eval w = 0) :
    P = Q := by
  classical
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hcoeff : (P - Q).coeff d = 0 := by
    rw [Polynomial.coeff_sub, ← hP_deg, hP_monic.coeff_natDegree, hP_deg,
      ← hQ_deg, hQ_monic.coeff_natDegree, sub_self]
  have hle_deg : (P - Q).natDegree ≤ d :=
    (Polynomial.natDegree_sub_le P Q).trans (by omega)
  have hne_deg : (P - Q).natDegree ≠ d := by
    intro heq
    have hlc : (P - Q).leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, heq, hcoeff]
    exact hsub_ne (Polynomial.leadingCoeff_eq_zero.mp hlc)
  have hsub_roots : S ⊆ (P - Q).roots.toFinset := by
    intro w hw
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, (hroots w hw).1, (hroots w hw).2, sub_self]
  have hle : S.card ≤ (P - Q).natDegree :=
    (Finset.card_le_card hsub_roots).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  omega

/-! ### Butterworth filters (Section 4.1) -/

/-- For $1 \le k \le n$, the Butterworth angle $\theta_k = (-\pi + 2\pi k) / (2n)$ is strictly
positive. -/
theorem bwAngle_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : 0 < bwAngle n k := by
  rw [bwAngle_def]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  exact div_pos (by nlinarith [Real.pi_pos]) (by positivity)

/-- For $1 \le k \le n$, the Butterworth angle $\theta_k = (-\pi + 2\pi k) / (2n)$ is strictly
less than $\pi$. -/
theorem bwAngle_lt_pi {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : bwAngle n k < Real.pi := by
  rw [bwAngle_def]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- For $1 \le k \le n$, the real Butterworth parameter $A_k = \sin \theta_k$ is strictly
positive. -/
theorem bwA_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : 0 < bwA n k := by
  rw [bwA_def]
  exact Real.sin_pos_of_pos_of_lt_pi (bwAngle_pos hk1 hkn) (bwAngle_lt_pi hk1 hkn)

/-- Pythagorean unit-circle identity $A_k^2 + B_k^2 = 1$. -/
@[simp]
theorem bwA_sq_add_bwB_sq (n k : ℕ) : bwA n k ^ 2 + bwB n k ^ 2 = 1 := by
  rw [bwA_def, bwB_def]
  exact Real.sin_sq_add_cos_sq (bwAngle n k)

/-- Real part of the $k$-th Butterworth pole: $\mathrm{Re}(s_k^{\mathrm{BW}}) = -A_k$. -/
@[simp]
theorem re_bwPole_eq_neg_bwA (n k : ℕ) : (bwPole n k).re = -bwA n k := by
  rw [bwPole_def]
  simp

/-- Imaginary part of the $k$-th Butterworth pole: $\mathrm{Im}(s_k^{\mathrm{BW}}) = B_k$. -/
@[simp]
theorem im_bwPole_eq_bwB (n k : ℕ) : (bwPole n k).im = bwB n k := by
  rw [bwPole_def]
  simp

/-- Hurwitz stability of Butterworth poles: for all $1 \le k \le n$,
$\mathrm{Re}(s_k^{\mathrm{BW}}) < 0$. -/
theorem re_bwPole_neg {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : (bwPole n k).re < 0 := by
  rw [re_bwPole_eq_neg_bwA]
  exact neg_lt_zero.mpr (bwA_pos hk1 hkn)

/-- Every Butterworth pole for $1 \le k \le n$ is nonzero. -/
theorem bwPole_ne_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : bwPole n k ≠ 0 := by
  intro h0
  have hre := re_bwPole_neg hk1 hkn
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Squared modulus of every Butterworth pole equals $1$: $|s_k^{\mathrm{BW}}|^2 = 1$. -/
@[simp]
theorem normSq_bwPole (n k : ℕ) : Complex.normSq (bwPole n k) = 1 := by
  rw [bwPole_def, Complex.normSq_apply]
  simp only [add_re, neg_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_self, add_zero, add_im, neg_im, mul_im, one_mul, zero_add]
  nlinarith [bwA_sq_add_bwB_sq n k]

/-- Every Butterworth pole lies on the unit circle: $\|s_k^{\mathrm{BW}}\| = 1$. -/
@[simp]
theorem norm_bwPole_eq_one (n k : ℕ) : ‖bwPole n k‖ = 1 := by
  have hsq : ‖bwPole n k‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, normSq_bwPole]
  nlinarith [norm_nonneg (bwPole n k)]

/-- Exponential representation $s_k^{\mathrm{BW}} = \mathrm{i} \exp(\mathrm{i}\theta_k)$. -/
theorem bwPole_eq_I_mul_exp (n k : ℕ) :
    bwPole n k = Complex.I * Complex.exp (Complex.I * (bwAngle n k : ℂ)) := by
  rw [bwPole_def, bwA_def, bwB_def, mul_comm Complex.I (bwAngle n k : ℂ), Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  linear_combination -(Real.sin (bwAngle n k) : ℂ) * Complex.I_sq

/-- For $1 \le k \le n$, $z_k = \exp(\mathrm{i}\theta_k)$ lies in the open upper half-plane. -/
theorem exp_I_mul_bwAngle_im_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < (Complex.exp (Complex.I * (bwAngle n k : ℂ))).im := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, zero_add,
    add_zero, ← bwA_def]
  exact bwA_pos hk1 hkn

/-- For $n \ge 1$, $z_k = \exp(\mathrm{i}\theta_k)$ is a $2n$-th root of $-1$: $z_k^{2n} = -1$. -/
theorem exp_I_mul_bwAngle_pow_two_mul {n k : ℕ} (hn : 1 ≤ n) :
    Complex.exp (Complex.I * (bwAngle n k : ℂ)) ^ (2 * n) = -1 := by
  rw [← Complex.exp_nat_mul, bwAngle_def]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : ((2 * n : ℕ) : ℂ) * (Complex.I *
      (((-Real.pi + 2 * Real.pi * (k : ℝ)) / (2 * (n : ℝ)) : ℝ) : ℂ)) =
      -((Real.pi : ℂ) * Complex.I) + (k : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
    field_simp [hn0]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, Complex.exp_neg_pi_mul_I]

/-- Every Butterworth pole satisfies $(-\mathrm{i} s_k^{\mathrm{BW}})^{2n} = -1$ for $n \ge 1$. -/
theorem neg_I_mul_bwPole_pow_two_mul {n k : ℕ} (hn : 1 ≤ n) :
    (-Complex.I * bwPole n k) ^ (2 * n) = -1 := by
  have hrot : -Complex.I * bwPole n k = Complex.exp (Complex.I * (bwAngle n k : ℂ)) := by
    rw [bwPole_eq_I_mul_exp, ← mul_assoc, neg_mul, ← sq, Complex.I_sq, neg_neg, one_mul]
  rw [hrot, exp_I_mul_bwAngle_pow_two_mul hn]

/-- Mirror angle symmetry $\theta_{n + 1 - k} = \pi - \theta_k$ for $1 \le n$ and
$k \le n + 1$. -/
theorem bwAngle_mirror {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n + 1) :
    bwAngle n (n + 1 - k) = Real.pi - bwAngle n k := by
  rw [bwAngle_def, bwAngle_def, Nat.cast_sub hkn]
  push_cast
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]
  ring

/-- Mirror symmetry $A_{n + 1 - k} = A_k$ for $1 \le n$ and $k \le n + 1$. -/
theorem bwA_mirror {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n + 1) :
    bwA n (n + 1 - k) = bwA n k := by
  rw [bwA_def, bwA_def, bwAngle_mirror hn hkn, Real.sin_pi_sub]

/-- Mirror antisymmetry $B_{n + 1 - k} = -B_k$ for $1 \le n$ and $k \le n + 1$. -/
theorem bwB_mirror {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n + 1) :
    bwB n (n + 1 - k) = -bwB n k := by
  rw [bwB_def, bwB_def, bwAngle_mirror hn hkn, Real.cos_pi_sub]

/-- Complex-conjugate pairing $s_{n + 1 - k}^{\mathrm{BW}} = \overline{s_k^{\mathrm{BW}}}$ for
$1 \le n$ and $k \le n + 1$. -/
theorem bwPole_mirror_conj {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n + 1) :
    bwPole n (n + 1 - k) = starRingEnd ℂ (bwPole n k) := by
  rw [bwPole_def, bwPole_def, bwA_mirror hn hkn, bwB_mirror hn hkn]
  simp

/-- Middle angle for odd order $n = 2m + 1$ equals $\pi / 2$. -/
theorem bwAngle_odd_mid (m : ℕ) : bwAngle (2 * m + 1) (m + 1) = Real.pi / 2 := by
  rw [bwAngle_def]
  push_cast
  have hm : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hm]
  ring

/-- Middle cosine coefficient $B_{m+1} = 0$ for odd order $n = 2m + 1$. -/
theorem bwB_odd_mid (m : ℕ) : bwB (2 * m + 1) (m + 1) = 0 := by
  rw [bwB_def, bwAngle_odd_mid, Real.cos_pi_div_two]

/-- Middle sine coefficient $A_{m+1} = 1$ for odd order $n = 2m + 1$. -/
theorem bwA_odd_mid (m : ℕ) : bwA (2 * m + 1) (m + 1) = 1 := by
  rw [bwA_def, bwAngle_odd_mid, Real.sin_pi_div_two]

/-- Odd-order real pole $s_{m+1}^{\mathrm{BW}} = -1$ for order $n = 2m + 1$. -/
theorem bwPole_odd_mid_eq_neg_one (m : ℕ) : bwPole (2 * m + 1) (m + 1) = -1 := by
  rw [bwPole_def, bwA_odd_mid, bwB_odd_mid]
  simp

/-- Quadratic real-coefficient factor $(s - s_k^{\mathrm{BW}})(s - s_{n + 1 - k}^{\mathrm{BW}}) =
s^2 + 2 A_k s + 1$ for a conjugate pair of Butterworth poles. -/
theorem bwPole_pair_quadratic {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n + 1) (s : ℂ) :
    (s - bwPole n k) * (s - bwPole n (n + 1 - k)) =
      s ^ 2 + 2 * (bwA n k : ℂ) * s + 1 := by
  rw [bwPole_def, bwPole_def, bwA_mirror hn hkn, bwB_mirror hn hkn, Complex.ofReal_neg]
  have hsq : ((bwA n k : ℂ) ^ 2 + (bwB n k : ℂ) ^ 2) = 1 := by
    exact_mod_cast bwA_sq_add_bwB_sq n k
  linear_combination -(bwB n k : ℂ) ^ 2 * Complex.I_sq + hsq

private lemma bwPoly_pair_quadratic {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n + 1) :
    (Polynomial.X - Polynomial.C (bwPole n k)) *
      (Polynomial.X - Polynomial.C (bwPole n (n + 1 - k))) =
      Polynomial.X ^ 2 + Polynomial.C (2 * (bwA n k : ℂ)) * Polynomial.X + 1 := by
  have hsum : bwPole n k + bwPole n (n + 1 - k) = -(2 * (bwA n k : ℂ)) := by
    rw [bwPole_def, bwPole_def, bwA_mirror hn hkn, bwB_mirror hn hkn, Complex.ofReal_neg]
    ring
  have hprod : bwPole n k * bwPole n (n + 1 - k) = 1 := by
    have h0 := bwPole_pair_quadratic hn hkn 0
    simpa using h0
  calc
    (Polynomial.X - Polynomial.C (bwPole n k)) *
        (Polynomial.X - Polynomial.C (bwPole n (n + 1 - k)))
        = Polynomial.X ^ 2 -
            Polynomial.C (bwPole n k + bwPole n (n + 1 - k)) * Polynomial.X +
            Polynomial.C (bwPole n k * bwPole n (n + 1 - k)) := by
          simp only [map_add, map_mul]
          ring
    _ = Polynomial.X ^ 2 + Polynomial.C (2 * (bwA n k : ℂ)) * Polynomial.X + 1 := by
          rw [hsum, hprod, map_neg, map_one]
          ring

private lemma bwPoly_prod_eq_quad (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (bwPole n k)) =
      if Even n then
        ∏ k ∈ Finset.Icc 1 (n / 2),
          (Polynomial.X ^ 2 + Polynomial.C (2 * (bwA n k : ℂ)) * Polynomial.X + 1)
      else
        (Polynomial.X + 1) * ∏ k ∈ Finset.Icc 1 ((n - 1) / 2),
          (Polynomial.X ^ 2 + Polynomial.C (2 * (bwA n k : ℂ)) * Polynomial.X + 1) := by
  have h := prod_Icc_linear_eq_quad n (bwPole n)
    (fun k ↦ Polynomial.X ^ 2 + Polynomial.C (2 * (bwA n k : ℂ)) * Polynomial.X + 1) (-1)
    (fun k hk1 hkm ↦ bwPoly_pair_quadratic (by omega) (by omega))
    (fun m hm ↦ by subst hm; exact bwPole_odd_mid_eq_neg_one m)
  simpa only [map_neg, map_one, sub_neg_eq_add] using h

/-- Equivalence between the pole-product and quadratic-factor forms of the Butterworth transfer
function $H^{\mathrm{BW}}(s)$. -/
theorem butterworthH_eq_quad (n : ℕ) (s : ℂ) :
    butterworthH n s = butterworthHQuad n s := by
  rw [butterworthH_def, butterworthHQuad_def]
  have heval := congr_arg (Polynomial.eval s) (bwPoly_prod_eq_quad n)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    at heval
  rw [heval]
  split_ifs with hev <;>
    simp [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]

/-- Equivalence between the linear-factor and quadratic-factor spectral Butterworth operators
$W^{\mathrm{BW}}(P)$ in any unital $\mathbb{C}$-algebra `A`. -/
theorem butterworthW_eq_quad {A : Type*} [Ring A] [Algebra ℂ A]
    (n : ℕ) (P : A) (invOp : A → A) :
    let _ : Algebra ℝ A := Algebra.compHom A (algebraMap ℝ ℂ)
    butterworthW n P invOp = butterworthWQuad n P invOp := by
  dsimp only
  rw [butterworthW_def, butterworthWQuad_def]
  have hlin : ((List.range' 1 n).map (fun k ↦ P - bwPole n k • (1 : A))).prod =
      aeval P (∏ k ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (bwPole n k))) := by
    rw [← aeval_range'_prod]
    congr 1
    refine List.map_congr_left fun k _ ↦ ?_
    simp [Algebra.smul_def]
  rw [hlin, bwPoly_prod_eq_quad]
  split_ifs with hev
  · congr 1
    rw [← aeval_range'_prod]
    congr 1
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [aeval_X, aeval_C, map_add, map_pow, map_mul, map_ofNat, map_one,
      Algebra.smul_def, mul_assoc]
    rfl
  · congr 1
    rw [map_mul, ← aeval_range'_prod]
    congr 1
    · simp
    · congr 1
      refine List.map_congr_left fun k _ ↦ ?_
      simp only [aeval_X, aeval_C, map_add, map_pow, map_mul, map_ofNat, map_one,
        Algebra.smul_def, mul_assoc]
      rfl

private lemma bwAngle_strictMono {n : ℕ} (hn : 1 ≤ n) : StrictMono (bwAngle n) := by
  intro a b hab
  rw [bwAngle_def, bwAngle_def]
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) (by positivity)

private lemma bwRoot_inj {n : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (fun k ↦ Complex.exp (Complex.I * (bwAngle n k : ℂ))) (Finset.Icc 1 n : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  have hre : (Complex.exp (Complex.I * (bwAngle n a : ℂ))).re =
      (Complex.exp (Complex.I * (bwAngle n b : ℂ))).re := congr_arg Complex.re hab
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero] at hre
  have ha_mem : bwAngle n a ∈ Set.Icc 0 Real.pi :=
    ⟨(bwAngle_pos ha.1 ha.2).le, (bwAngle_lt_pi ha.1 ha.2).le⟩
  have hb_mem : bwAngle n b ∈ Set.Icc 0 Real.pi :=
    ⟨(bwAngle_pos hb.1 hb.2).le, (bwAngle_lt_pi hb.1 hb.2).le⟩
  have hang : bwAngle n a = bwAngle n b := Real.strictAntiOn_cos.injOn ha_mem hb_mem hre
  exact (bwAngle_strictMono hn).injective hang

private lemma bw_root_factorization {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ∏ k ∈ Finset.Icc 1 n, (z ^ 2 - Complex.exp (Complex.I * (bwAngle n k : ℂ)) ^ 2) =
      z ^ (2 * n) + 1 := by
  set P : ℂ[X] := ∏ k ∈ Finset.Icc 1 n,
      (Polynomial.X ^ 2 - Polynomial.C (Complex.exp (Complex.I * (bwAngle n k : ℂ)) ^ 2))
  set Q : ℂ[X] := Polynomial.X ^ (2 * n) + 1
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_pow_sub_C _ two_ne_zero
  have hP_deg : P.natDegree = 2 * n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦
      Polynomial.monic_X_pow_sub_C _ two_ne_zero]
    simp only [Polynomial.natDegree_X_pow_sub_C, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, smul_eq_mul, mul_comm]
  have hQ_monic : Q.Monic := Polynomial.monic_X_pow_add_C _ (by omega)
  have hQ_deg : Q.natDegree = 2 * n := by
    simp [Q]
  let fpos : ℕ → ℂ := fun k ↦ Complex.exp (Complex.I * (bwAngle n k : ℂ))
  let fneg : ℕ → ℂ := fun k ↦ -Complex.exp (Complex.I * (bwAngle n k : ℂ))
  let S : Finset ℂ := (Finset.Icc 1 n).image fpos ∪ (Finset.Icc 1 n).image fneg
  have hdisj : Disjoint ((Finset.Icc 1 n).image fpos) ((Finset.Icc 1 n).image fneg) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_image, Finset.mem_Icc] at hw1 hw2
    rcases hw1 with ⟨k1, hk1, rfl⟩
    rcases hw2 with ⟨k2, hk2, heq⟩
    have him : (fpos k1).im = (fneg k2).im := congr_arg Complex.im heq.symm
    simp only [fneg, neg_im] at him
    have h1 := exp_I_mul_bwAngle_im_pos hk1.1 hk1.2
    have h2 := exp_I_mul_bwAngle_im_pos hk2.1 hk2.2
    linarith
  have hneg_inj : Set.InjOn fneg (Finset.Icc 1 n : Set ℕ) :=
    fun a ha b hb hab ↦ bwRoot_inj hn ha hb (neg_inj.mp hab)
  have hcardS : S.card = 2 * n := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn (bwRoot_inj hn),
      Finset.card_image_of_injOn hneg_inj, Nat.card_Icc]
    omega
  have hPQ : P = Q := by
    refine monic_prod_Icc_eq_of_roots (2 * n) P Q hP_monic hQ_monic hP_deg hQ_deg S hcardS
      fun w hw ↦ ?_
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hw
    rcases hw with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · refine ⟨?_, ?_⟩
      · simp only [P, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_Icc.mpr hk) (by simp [fpos])
      · simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, fpos, exp_I_mul_bwAngle_pow_two_mul hn, neg_add_cancel]
    · refine ⟨?_, ?_⟩
      · simp only [P, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_Icc.mpr hk) (by simp [fneg])
      · simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, fneg, Even.neg_pow (even_two_mul n),
          exp_I_mul_bwAngle_pow_two_mul hn, neg_add_cancel]
  have hev := congr_arg (Polynomial.eval z) hPQ
  simpa [P, Q, Polynomial.eval_prod] using hev

/-- For $n \ge 1$, the points $\exp(\mathrm{i}\theta_k)$ ($1 \le k \le n$) are precisely the
upper half-plane roots of $z^{2n} = -1$ (Section 4.1, line 303). -/
theorem exp_I_mul_bwAngle_iff_uhp_root {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    z ^ (2 * n) = -1 ∧ 0 < z.im ↔
      ∃ k ∈ Finset.Icc 1 n, z = Complex.exp (Complex.I * (bwAngle n k : ℂ)) := by
  constructor
  · rintro ⟨hz_pow, hz_im⟩
    have hprod : ∏ k ∈ Finset.Icc 1 n,
        (z ^ 2 - Complex.exp (Complex.I * (bwAngle n k : ℂ)) ^ 2) = 0 := by
      rw [bw_root_factorization hn z, hz_pow, neg_add_cancel]
    rw [Finset.prod_eq_zero_iff] at hprod
    rcases hprod with ⟨k, hk, hzero⟩
    have hsq : (z - Complex.exp (Complex.I * (bwAngle n k : ℂ))) *
        (z + Complex.exp (Complex.I * (bwAngle n k : ℂ))) = 0 := by
      linear_combination hzero
    rcases mul_eq_zero.mp hsq with hpos | hneg
    · exact ⟨k, hk, sub_eq_zero.mp hpos⟩
    · have hz_neg : z = -Complex.exp (Complex.I * (bwAngle n k : ℂ)) :=
        eq_neg_of_add_eq_zero_left hneg
      have him_pos : 0 < (Complex.exp (Complex.I * (bwAngle n k : ℂ))).im := by
        simp only [Finset.mem_Icc] at hk
        exact exp_I_mul_bwAngle_im_pos hk.1 hk.2
      have him_neg : z.im = -(Complex.exp (Complex.I * (bwAngle n k : ℂ))).im := by
        rw [hz_neg, Complex.neg_im]
      linarith
  · rintro ⟨k, hk, rfl⟩
    simp only [Finset.mem_Icc] at hk
    exact ⟨exp_I_mul_bwAngle_pow_two_mul hn, exp_I_mul_bwAngle_im_pos hk.1 hk.2⟩

/-- For $n \ge 1$, the Butterworth poles $s_k^{\mathrm{BW}}$ ($1 \le k \le n$) are precisely the
left half-plane roots of $(-\mathrm{i} s)^{2n} = -1$ (Section 4.1, line 312). -/
theorem bwPole_iff_lhp_root {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (-Complex.I * s) ^ (2 * n) = -1 ∧ s.re < 0 ↔
      ∃ k ∈ Finset.Icc 1 n, s = bwPole n k := by
  have him : (-Complex.I * s).im = -s.re := by simp
  have hiff := exp_I_mul_bwAngle_iff_uhp_root hn (-Complex.I * s)
  rw [him, neg_pos] at hiff
  constructor
  · intro hs
    rcases hiff.mp hs with ⟨k, hk, hrot⟩
    refine ⟨k, hk, ?_⟩
    have hs_eq : s = Complex.I * (-Complex.I * s) := by
      rw [← mul_assoc, mul_neg, ← sq, Complex.I_sq, neg_neg, one_mul]
    rw [hs_eq, hrot, bwPole_eq_I_mul_exp]
  · rintro ⟨k, hk, rfl⟩
    refine hiff.mpr ⟨k, hk, ?_⟩
    rw [bwPole_eq_I_mul_exp, ← mul_assoc, neg_mul, ← sq, Complex.I_sq, neg_neg, one_mul]

/-- Exact squared magnitude response of the $n$-th order Butterworth filter on the imaginary
axis: $|H^{\mathrm{BW}}(\mathrm{i}\omega)|^2 = (1 + \omega^{2n})^{-1}$ for all $n \ge 1$ and
$\omega \in \mathbb{R}$. -/
theorem normSq_butterworthH_I_mul {n : ℕ} (hn : 1 ≤ n) (ω : ℝ) :
    Complex.normSq (butterworthH n (Complex.I * (ω : ℂ))) = (1 + ω ^ (2 * n))⁻¹ := by
  rw [butterworthH_def, map_inv₀]
  congr 1
  have hconj_prod :
      starRingEnd ℂ (∏ k ∈ Finset.Icc 1 n, (Complex.I * (ω : ℂ) - bwPole n k)) =
        ∏ k ∈ Finset.Icc 1 n, (-Complex.I * (ω : ℂ) - bwPole n k) := by
    rw [map_prod]
    have hperm : ∏ k ∈ Finset.Icc 1 n, starRingEnd ℂ (Complex.I * (ω : ℂ) - bwPole n k) =
        ∏ k ∈ Finset.Icc 1 n,
          starRingEnd ℂ (Complex.I * (ω : ℂ) - bwPole n (n + 1 - k)) := by
      refine Finset.prod_bij (fun k _ ↦ n + 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_Icc] at ha hb
        omega
      · intro b hb
        simp only [Finset.mem_Icc] at hb
        exact ⟨n + 1 - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hidx : n + 1 - (n + 1 - k) = k := by omega
        rw [hidx]
    rw [hperm]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    rw [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, bwPole_mirror_conj hn (by omega),
      starRingEnd_self_apply]
  have hmul :
      ((Complex.normSq (∏ k ∈ Finset.Icc 1 n, (Complex.I * (ω : ℂ) - bwPole n k)) : ℝ) : ℂ) =
        ((1 + ω ^ (2 * n) : ℝ) : ℂ) := by
    rw [← Complex.mul_conj, hconj_prod, ← Finset.prod_mul_distrib]
    have hterm : ∏ k ∈ Finset.Icc 1 n,
        ((Complex.I * (ω : ℂ) - bwPole n k) * (-Complex.I * (ω : ℂ) - bwPole n k)) =
        ∏ k ∈ Finset.Icc 1 n,
          ((ω : ℂ) ^ 2 - Complex.exp (Complex.I * (bwAngle n k : ℂ)) ^ 2) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [bwPole_eq_I_mul_exp]
      set z := Complex.exp (Complex.I * (bwAngle n k : ℂ))
      linear_combination -((ω : ℂ) ^ 2 - z ^ 2) * Complex.I_sq
    rw [hterm, bw_root_factorization hn]
    push_cast
    ring
  exact Complex.ofReal_inj.mp hmul

/-- Squared norm form of the Butterworth frequency response:
$\|H^{\mathrm{BW}}(\mathrm{i}\omega)\|^2 = (1 + \omega^{2n})^{-1}$ for $n \ge 1$. -/
theorem norm_butterworthH_I_mul_sq {n : ℕ} (hn : 1 ≤ n) (ω : ℝ) :
    ‖butterworthH n (Complex.I * (ω : ℂ))‖ ^ 2 = (1 + ω ^ (2 * n))⁻¹ := by
  rw [Complex.sq_norm, normSq_butterworthH_I_mul hn ω]

/-- Squared magnitude response of the low-pass cutoff-scaled Butterworth filter on the imaginary
axis: $|\hat H^{\mathrm{BW}}(\mathrm{i}\omega)|^2 = (1 + (\omega / \hat\Omega)^{2n})^{-1}$
($n \ge 1$, $\hat\Omega \ne 0$). -/
theorem normSq_lowPass_butterworthH_I_mul {n : ℕ} (hn : 1 ≤ n)
    {cutoff : ℝ} (hΩ : cutoff ≠ 0) (ω : ℝ) :
    Complex.normSq
        (lowPassScaleFun (butterworthH n) (cutoff : ℂ) (Complex.I * (ω : ℂ))) =
      (1 + (ω / cutoff) ^ (2 * n))⁻¹ := by
  have harg : Complex.I * (ω : ℂ) / (cutoff : ℂ) =
      Complex.I * ((ω / cutoff : ℝ) : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hΩ]
  rw [lowPassScaleFun_def, harg, normSq_butterworthH_I_mul hn]

/-- Squared magnitude response of the high-pass cutoff-scaled Butterworth filter on the imaginary
axis: $|\check H^{\mathrm{BW}}(\mathrm{i}\omega)|^2 = (1 + (\hat\Omega / \omega)^{2n})^{-1}$
($n \ge 1$, $\omega \ne 0$). -/
theorem normSq_highPass_butterworthH_I_mul {n : ℕ} (hn : 1 ≤ n)
    (cutoff : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Complex.normSq
        (highPassScaleFun (butterworthH n) (cutoff : ℂ) (Complex.I * (ω : ℂ))) =
      (1 + (cutoff / ω) ^ (2 * n))⁻¹ := by
  have harg : (cutoff : ℂ) / (Complex.I * (ω : ℂ)) =
      Complex.I * ((-(cutoff / ω) : ℝ) : ℂ) := by
    push_cast
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hω]
    linear_combination (cutoff : ℂ) * Complex.I_sq
  rw [highPassScaleFun_def, harg, normSq_butterworthH_I_mul hn, Even.neg_pow (even_two_mul n)]

/-- Third-order Butterworth poles witness: $s_1^{\mathrm{BW}} = (-1 + \mathrm{i}\sqrt{3})/2$,
$s_2^{\mathrm{BW}} = -1$, and $s_3^{\mathrm{BW}} = (-1 - \mathrm{i}\sqrt{3})/2$. -/
theorem butterworth_order_three_poles :
    bwPole 3 1 = (-1 + Complex.I * Real.sqrt 3) / 2 ∧
      bwPole 3 2 = -1 ∧
      bwPole 3 3 = (-1 - Complex.I * Real.sqrt 3) / 2 := by
  have ha1 : bwAngle 3 1 = Real.pi / 6 := by rw [bwAngle_def]; push_cast; ring
  have ha2 : bwAngle 3 2 = Real.pi / 2 := by rw [bwAngle_def]; push_cast; ring
  have ha3 : bwAngle 3 3 = Real.pi - Real.pi / 6 := by rw [bwAngle_def]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [bwPole_def, bwA_def, bwB_def, ha1, Real.sin_pi_div_six, Real.cos_pi_div_six]
    push_cast
    ring
  · rw [bwPole_def, bwA_def, bwB_def, ha2, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp
  · rw [bwPole_def, bwA_def, bwB_def, ha3, Real.sin_pi_sub, Real.cos_pi_sub,
      Real.sin_pi_div_six, Real.cos_pi_div_six]
    push_cast
    ring

/-! ### Linkwitz--Riley filters (Section 4.2) -/

/-- The $(2n)$-th order Linkwitz--Riley transfer function is the square of the $n$-th order
Butterworth transfer function: $H^{\mathrm{LR}}(s) = (H^{\mathrm{BW}}(s))^2$. -/
theorem linkwitzRileyH_eq_sq (n : ℕ) (s : ℂ) :
    linkwitzRileyH n s = (butterworthH n s) ^ 2 :=
  linkwitzRileyH_def n s

/-- Doubled-pole product form of the $(2n)$-th order Linkwitz--Riley transfer function
(Section 4.2, line 369). -/
theorem linkwitzRileyH_eq_prod_sq (n : ℕ) (s : ℂ) :
    linkwitzRileyH n s = (∏ k ∈ Finset.Icc 1 n, (s - bwPole n k) ^ 2)⁻¹ := by
  rw [linkwitzRileyH_def, butterworthH_def, inv_pow, Finset.prod_pow]

/-- The $(2n)$-th order Linkwitz--Riley transfer function in quadratic-factor form. -/
theorem linkwitzRileyH_eq_quad (n : ℕ) (s : ℂ) :
    linkwitzRileyH n s = (butterworthHQuad n s) ^ 2 := by
  rw [linkwitzRileyH_def, butterworthH_eq_quad]

/-- The Linkwitz--Riley spectral transfer operator is the square of the Butterworth spectral
operator: $W^{\mathrm{LR}}(P) = (W^{\mathrm{BW}}(P))^2$. -/
theorem linkwitzRileyW_eq_sq {A : Type*} [Ring A] (W_bw : A) :
    linkwitzRileyW W_bw = W_bw ^ 2 :=
  linkwitzRileyW_def W_bw

/-- Exact squared magnitude response of the $(2n)$-th order Linkwitz--Riley filter on the
imaginary axis: $|H^{\mathrm{LR}}(\mathrm{i}\omega)|^2 = (1 + \omega^{2n})^{-2}$. -/
theorem normSq_linkwitzRileyH_I_mul {n : ℕ} (hn : 1 ≤ n) (ω : ℝ) :
    Complex.normSq (linkwitzRileyH n (Complex.I * (ω : ℂ))) = ((1 + ω ^ (2 * n)) ^ 2)⁻¹ := by
  rw [linkwitzRileyH_def, map_pow, normSq_butterworthH_I_mul hn ω, inv_pow]

/-- Squared magnitude response of the low-pass cutoff-scaled Linkwitz--Riley filter on the
imaginary axis:
$|\hat H^{\mathrm{LR}}(\mathrm{i}\omega)|^2 = ((1 + (\omega / \hat\Omega)^{2n})^2)^{-1}$
($n \ge 1$, $\hat\Omega \ne 0$). -/
theorem normSq_lowPass_linkwitzRileyH_I_mul {n : ℕ} (hn : 1 ≤ n)
    {cutoff : ℝ} (hΩ : cutoff ≠ 0) (ω : ℝ) :
    Complex.normSq
        (lowPassScaleFun (linkwitzRileyH n) (cutoff : ℂ) (Complex.I * (ω : ℂ))) =
      ((1 + (ω / cutoff) ^ (2 * n)) ^ 2)⁻¹ := by
  rw [lowPassScaleFun_def, linkwitzRileyH_def, map_pow, ← lowPassScaleFun_apply (butterworthH n),
    normSq_lowPass_butterworthH_I_mul hn hΩ ω, inv_pow]

/-- Squared magnitude response of the high-pass cutoff-scaled Linkwitz--Riley filter on the
imaginary axis:
$|\check H^{\mathrm{LR}}(\mathrm{i}\omega)|^2 = ((1 + (\hat\Omega / \omega)^{2n})^2)^{-1}$
($n \ge 1$, $\omega \ne 0$). -/
theorem normSq_highPass_linkwitzRileyH_I_mul {n : ℕ} (hn : 1 ≤ n)
    (cutoff : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Complex.normSq
        (highPassScaleFun (linkwitzRileyH n) (cutoff : ℂ) (Complex.I * (ω : ℂ))) =
      ((1 + (cutoff / ω) ^ (2 * n)) ^ 2)⁻¹ := by
  rw [highPassScaleFun_def, linkwitzRileyH_def, map_pow, ← highPassScaleFun_apply (butterworthH n),
    normSq_highPass_butterworthH_I_mul hn cutoff hω, inv_pow]

/-- At the normalized crossover frequency $\omega = 1$, the Linkwitz--Riley filter has
$-6\,\mathrm{dB}$ gain $\|H^{\mathrm{LR}}(\mathrm{i})\| = 1 / 2$. -/
theorem norm_linkwitzRileyH_I {n : ℕ} (hn : 1 ≤ n) :
    ‖linkwitzRileyH n Complex.I‖ = 1 / 2 := by
  have hsq : ‖linkwitzRileyH n Complex.I‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    have h1 := normSq_linkwitzRileyH_I_mul hn 1
    simp only [Complex.ofReal_one, mul_one, one_pow] at h1
    rw [Complex.sq_norm, h1]
    norm_num
  nlinarith [norm_nonneg (linkwitzRileyH n Complex.I)]

/-- Fourth-order Linkwitz--Riley filter ($2n = 4$, cascade of two $n = 2$ Butterworth filters):
explicit double poles $(-1 \pm \mathrm{i}) / \sqrt{2}$. -/
theorem linkwitzRiley_order_four_poles :
    bwPole 2 1 = (-1 + Complex.I) / Real.sqrt 2 ∧
      bwPole 2 2 = (-1 - Complex.I) / Real.sqrt 2 := by
  have ha1 : bwAngle 2 1 = Real.pi / 4 := by rw [bwAngle_def]; push_cast; ring
  have ha2 : bwAngle 2 2 = Real.pi - Real.pi / 4 := by rw [bwAngle_def]; push_cast; ring
  have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt two_pos.le
  refine ⟨?_, ?_⟩
  · rw [bwPole_def, bwA_def, bwB_def, ha1, Real.sin_pi_div_four, Real.cos_pi_div_four]
    push_cast
    field_simp [hsq2]
    linear_combination (-1 + Complex.I) * h2
  · rw [bwPole_def, bwA_def, bwB_def, ha2, Real.sin_pi_sub, Real.cos_pi_sub,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    push_cast
    field_simp [hsq2]
    linear_combination (-1 - Complex.I) * h2

end Papers.arxiv_2508_07206
