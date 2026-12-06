module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Creech, Alia Hamieh, Simran Khunger,
   Kaneenika Sinha, Jakob Streipel, Kin Ming Tsang, "Explicit zero-free regions for automorphic
   $L$-functions", arXiv:2509.20873, https://arxiv.org/abs/2509.20873. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20873.StechkinLemmas

/-!
# Explicit Shifted Half-Digamma Stechkin Bounds

This module proves digamma recurrence/box helpers and explicit numerical Stechkin-difference bounds
on the shifted half-digamma expressions
$\frac{1}{2}\mathrm{Re}(\psi((s + 1)/2) - \psi((s_1 + 1)/2)/\sqrt{5})$
and $\frac{1}{2}\mathrm{Re}(\psi(s/2) - \psi(s_1/2)/\sqrt{5})$
for $1 < \sigma < \varphi$ at $m = 0$ and for $1 < \sigma < 1.15$ at $m \in \{0, 2, 4\}$
across $|t| < 1$ and $|t| \ge 1$, proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_20873

open Complex Real Filter Set

/-! ### Digamma Recurrence and Stechkin-Shift Helpers -/

/-- Digamma recurrence `ψ(z + 1) = ψ(z) + z⁻¹` in the right half-plane `0 < z.re`. -/
theorem digamma_add_one_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma (z + 1) = Complex.digamma z + z⁻¹ := by
  refine Complex.digamma_apply_add_one z (fun m hm ↦ ?_)
  have := congrArg Complex.re hm
  simp only [Complex.neg_re, Complex.natCast_re] at this
  linarith

/-- Real part of `(x + y * I)⁻¹` for real `x, y`. -/
theorem re_inv_add_im_eq (x y : ℝ) :
    (((x : ℂ) + (y : ℂ) * Complex.I)⁻¹).re = x / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_re]
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have hns : Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.I) = x ^ 2 + y ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [hre, hns]

private lemma norm_sq_add_im_eq (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

private lemma shift_term_nonpos {u₁ u₂ y : ℝ} (hu₁ : 0 < u₁) (h₁ : u₁ ≤ u₂)
    (h₂ : u₂ ≤ Real.sqrt 5 * u₁) :
    -u₁ / (u₁ ^ 2 + y ^ 2) + (1 / Real.sqrt 5) * (u₂ / (u₂ ^ 2 + y ^ 2)) ≤ 0 := by
  have hu₂ : 0 < u₂ := hu₁.trans_le h₁
  have hs5 : 0 < Real.sqrt 5 := by positivity
  have hs5_gt1 : 1 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hdiff : -u₁ / (u₁ ^ 2 + y ^ 2) + (1 / Real.sqrt 5) * (u₂ / (u₂ ^ 2 + y ^ 2)) =
      -(u₁ * u₂ * (Real.sqrt 5 * u₂ - u₁) + y ^ 2 * (Real.sqrt 5 * u₁ - u₂)) /
        (Real.sqrt 5 * (u₁ ^ 2 + y ^ 2) * (u₂ ^ 2 + y ^ 2)) := by
    field_simp; ring
  rw [hdiff]
  have hnum : 0 ≤ u₁ * u₂ * (Real.sqrt 5 * u₂ - u₁) + y ^ 2 * (Real.sqrt 5 * u₁ - u₂) :=
    add_nonneg (mul_nonneg (mul_nonneg hu₁.le hu₂.le) (by nlinarith))
      (mul_nonneg (sq_nonneg y) (by linarith))
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (by positivity)

private lemma shift_term_mono_y {u₁ u₂ y M : ℝ} (hu₁ : 0 < u₁) (h₁ : u₁ ≤ u₂)
    (h₂ : u₂ ≤ Real.sqrt 5 * u₁) (hy : y ^ 2 ≤ M ^ 2) :
    -u₁ / (u₁ ^ 2 + y ^ 2) + (1 / Real.sqrt 5) * (u₂ / (u₂ ^ 2 + y ^ 2)) ≤
      -u₁ / (u₁ ^ 2 + M ^ 2) + (1 / Real.sqrt 5) * (u₂ / (u₂ ^ 2 + M ^ 2)) := by
  have hu₂ : 0 < u₂ := hu₁.trans_le h₁
  have hdiff : (-u₁ / (u₁ ^ 2 + M ^ 2) + (1 / Real.sqrt 5) * (u₂ / (u₂ ^ 2 + M ^ 2))) -
      (-u₁ / (u₁ ^ 2 + y ^ 2) + (1 / Real.sqrt 5) * (u₂ / (u₂ ^ 2 + y ^ 2))) =
      (M ^ 2 - y ^ 2) * (u₁ / ((u₁ ^ 2 + y ^ 2) * (u₁ ^ 2 + M ^ 2)) -
        (u₂ / Real.sqrt 5) / ((u₂ ^ 2 + y ^ 2) * (u₂ ^ 2 + M ^ 2))) := by
    have hs5 : Real.sqrt 5 ≠ 0 := by positivity
    field_simp; ring
  have hnum : u₂ / Real.sqrt 5 ≤ u₁ := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hden : (u₁ ^ 2 + y ^ 2) * (u₁ ^ 2 + M ^ 2) ≤ (u₂ ^ 2 + y ^ 2) * (u₂ ^ 2 + M ^ 2) :=
    mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
  have hfrac : (u₂ / Real.sqrt 5) / ((u₂ ^ 2 + y ^ 2) * (u₂ ^ 2 + M ^ 2)) ≤
      u₁ / ((u₁ ^ 2 + y ^ 2) * (u₁ ^ 2 + M ^ 2)) :=
    le_trans (div_le_div_of_nonneg_right hnum (by positivity))
      (div_le_div_of_nonneg_left hu₁.le (by positivity) hden)
  linarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hfrac)]

private lemma shift_term_box_le {u₁ u₂ a₁ b₁ a₂ b₂ M y : ℝ} (ha₁ : 0 < a₁) (hu₁_lo : a₁ ≤ u₁)
    (hu₁_hi : u₁ ≤ b₁) (hb₁a₂ : b₁ ≤ a₂) (hu₂_lo : a₂ ≤ u₂) (hu₂_hi : u₂ ≤ b₂)
    (hb₂ : b₂ ≤ Real.sqrt 5 * a₁) (hy : y ^ 2 ≤ M ^ 2) :
    -u₁ / (u₁ ^ 2 + y ^ 2) + (1 / Real.sqrt 5) * (u₂ / (u₂ ^ 2 + y ^ 2)) ≤
      -a₁ / (b₁ ^ 2 + M ^ 2) + (1 / 2.2360679) * (b₂ / (a₂ ^ 2 + M ^ 2)) := by
  have hb₁_pos : 0 < b₁ := ha₁.trans_le (hu₁_lo.trans hu₁_hi)
  have ha₂_pos : 0 < a₂ := hb₁_pos.trans_le hb₁a₂
  have hb₂_pos : 0 < b₂ := ha₂_pos.trans_le (hu₂_lo.trans hu₂_hi)
  have hm := shift_term_mono_y (ha₁.trans_le hu₁_lo) (hu₁_hi.trans (hb₁a₂.trans hu₂_lo))
    (hu₂_hi.trans (hb₂.trans (mul_le_mul_of_nonneg_left hu₁_lo (by positivity)))) hy
  have h1 : a₁ / (b₁ ^ 2 + M ^ 2) ≤ u₁ / (u₁ ^ 2 + M ^ 2) := by
    have h1a : a₁ / (b₁ ^ 2 + M ^ 2) ≤ u₁ / (b₁ ^ 2 + M ^ 2) :=
      div_le_div_of_nonneg_right hu₁_lo (by positivity)
    have h1b : u₁ / (b₁ ^ 2 + M ^ 2) ≤ u₁ / (u₁ ^ 2 + M ^ 2) := by
      refine div_le_div_of_nonneg_left (ha₁.le.trans hu₁_lo) ?_ (by nlinarith)
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha₁.trans_le hu₁_lo)) (sq_nonneg M)
    exact h1a.trans h1b
  have h2 : u₂ / (u₂ ^ 2 + M ^ 2) ≤ b₂ / (a₂ ^ 2 + M ^ 2) := by
    have h2a : u₂ / (u₂ ^ 2 + M ^ 2) ≤ b₂ / (u₂ ^ 2 + M ^ 2) :=
      div_le_div_of_nonneg_right hu₂_hi (by positivity)
    have h2b : b₂ / (u₂ ^ 2 + M ^ 2) ≤ b₂ / (a₂ ^ 2 + M ^ 2) :=
      div_le_div_of_nonneg_left hb₂_pos.le (by positivity) (by nlinarith)
    exact h2a.trans h2b
  have hs5 : 1 / Real.sqrt 5 ≤ 1 / 2.2360679 :=
    (one_div_lt_one_div_of_lt (by norm_num) sqrt_five_bounds.1).le
  have h3 : (1 / Real.sqrt 5) * (u₂ / (u₂ ^ 2 + M ^ 2)) ≤
      (1 / 2.2360679) * (b₂ / (a₂ ^ 2 + M ^ 2)) :=
    mul_le_mul hs5 h2 (div_nonneg (ha₂_pos.le.trans hu₂_lo) (by positivity)) (by norm_num)
  have hn1 : -u₁ / (u₁ ^ 2 + M ^ 2) = -(u₁ / (u₁ ^ 2 + M ^ 2)) := by ring
  have hn2 : -a₁ / (b₁ ^ 2 + M ^ 2) = -(a₁ / (b₁ ^ 2 + M ^ 2)) := by ring
  linarith

private lemma half_digamma_small_core {u₁ b₁ u₂ a₁ a₂ M y L : ℝ} (ha₁ : 1 / 2 ≤ a₁)
    (hu₁_lo : a₁ ≤ u₁) (hu₁_hi : u₁ ≤ b₁) (hb₁a₂ : b₁ ≤ a₂) (hu₂_lo : a₂ ≤ u₂)
    (hy : y ^ 2 ≤ M ^ 2) (hL : Real.log (b₁ ^ 2 + M ^ 2) ≤ L)
    (hpos : 0 ≤ (1 / 2) * L - b₁ / (2 * (b₁ ^ 2 + M ^ 2))) :
    (1 / 2 : ℝ) * ((Complex.digamma ((u₁ : ℂ) + (y : ℂ) * Complex.I)).re -
        (1 / Real.sqrt 5) * (Complex.digamma ((u₂ : ℂ) + (y : ℂ) * Complex.I)).re) ≤
      (1 / 2 : ℝ) * (0.55278641 * ((1 / 2) * L - b₁ / (2 * (b₁ ^ 2 + M ^ 2))) +
        1 / (1.4142135 * a₁ ^ 2) + 1 / (2.2360679 * 1.4142135 * a₂ ^ 2)) := by
  have hb₁ : 0 < b₁ := (by linarith : (0 : ℝ) < a₁).trans_le (hu₁_lo.trans hu₁_hi)
  have ha₂ : 0 < a₂ := (by linarith : (0 : ℝ) < a₁).trans_le (hu₁_lo.trans (hu₁_hi.trans hb₁a₂))
  have hdig := Complex.re_digamma_sub_inv_sqrt_five_le_of_re_le (u₁ := u₁) (u := b₁)
    (u₂ := u₂) (y := y) (ha₁.trans hu₁_lo) hu₁_hi (hb₁a₂.trans hu₂_lo)
  rw [norm_sq_add_im_eq, norm_sq_add_im_eq] at hdig
  have hlog := (Real.log_le_log (by positivity)
    (by linarith : b₁ ^ 2 + y ^ 2 ≤ b₁ ^ 2 + M ^ 2)).trans hL
  have hrat : b₁ / (2 * (b₁ ^ 2 + M ^ 2)) ≤ b₁ / (2 * (b₁ ^ 2 + y ^ 2)) :=
    div_le_div_of_nonneg_left hb₁.le (by positivity) (by linarith)
  have hmain : Real.stechkinKappa * ((1 / 2) * Real.log (b₁ ^ 2 + y ^ 2) -
        b₁ / (2 * (b₁ ^ 2 + y ^ 2))) ≤
      0.55278641 * ((1 / 2) * L - b₁ / (2 * (b₁ ^ 2 + M ^ 2))) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) Real.stechkinKappa_pos.le)
      (mul_le_mul_of_nonneg_right stechkinKappa_bounds.2.le hpos)
  have he1 : 1 / (Real.sqrt 2 * (u₁ ^ 2 + y ^ 2)) ≤ 1 / (1.4142135 * a₁ ^ 2) := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    exact mul_le_mul sqrt_two_bounds.1.le (by nlinarith [sq_nonneg y])
      (by positivity) (by positivity)
  have he2 : 1 / (Real.sqrt 5 * Real.sqrt 2 * (u₂ ^ 2 + y ^ 2)) ≤
      1 / (2.2360679 * 1.4142135 * a₂ ^ 2) := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hs52 : 2.2360679 * 1.4142135 ≤ Real.sqrt 5 * Real.sqrt 2 :=
      mul_le_mul sqrt_five_bounds.1.le sqrt_two_bounds.1.le (by norm_num) (by positivity)
    exact mul_le_mul hs52 (by nlinarith [sq_nonneg y]) (by positivity) (by positivity)
  linarith

private lemma half_digamma_large_core {u₁ b₁ u₂ a₁ a₂ m t L : ℝ} (ha₁ : 1 / 2 ≤ a₁)
    (hu₁_lo : a₁ ≤ u₁) (hu₁_hi : u₁ ≤ b₁) (hb₁a₂ : b₁ ≤ a₂) (hu₂_lo : a₂ ≤ u₂)
    (hm : 0 < m) (ht : 1 ≤ |t|) (hL : Real.log (b₁ ^ 2 + (m / 2) ^ 2) ≤ L) (hL_nn : 0 ≤ L) :
    (1 / 2 : ℝ) * ((Complex.digamma ((u₁ : ℂ) + ((m * t / 2 : ℝ) : ℂ) * Complex.I)).re -
        (1 / Real.sqrt 5) *
          (Complex.digamma ((u₂ : ℂ) + ((m * t / 2 : ℝ) : ℂ) * Complex.I)).re) ≤
      Real.stechkinKappa / 2 * Real.log |t| +
        (1 / 2 : ℝ) * ((0.55278641 / 2) * L +
          1 / (1.4142135 * (a₁ ^ 2 + (m / 2) ^ 2)) +
          1 / (2.2360679 * 1.4142135 * (a₂ ^ 2 + (m / 2) ^ 2))) := by
  have ha₂ : 0 < a₂ := (by linarith : (0 : ℝ) < a₁).trans_le (hu₁_lo.trans (hu₁_hi.trans hb₁a₂))
  have hb₁ : 0 < b₁ := (by linarith : (0 : ℝ) < a₁).trans_le (hu₁_lo.trans hu₁_hi)
  have ht_pos : 0 < |t| := by linarith
  have ht_sq : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
  have hy_lo : (m / 2) ^ 2 ≤ (m * t / 2) ^ 2 := by
    have : (m * t / 2) ^ 2 - (m / 2) ^ 2 = (m / 2) ^ 2 * (t ^ 2 - 1) := by ring
    nlinarith [sq_nonneg (m / 2)]
  have hdig := Complex.re_digamma_sub_inv_sqrt_five_le_of_re_le (u₁ := u₁) (u := b₁)
    (u₂ := u₂) (y := m * t / 2) (ha₁.trans hu₁_lo) hu₁_hi (hb₁a₂.trans hu₂_lo)
  rw [norm_sq_add_im_eq, norm_sq_add_im_eq] at hdig
  have hdrop : b₁ / (2 * (b₁ ^ 2 + (m * t / 2) ^ 2)) ≥ 0 := by positivity
  have harg : b₁ ^ 2 + (m * t / 2) ^ 2 ≤ |t| ^ 2 * (b₁ ^ 2 + (m / 2) ^ 2) := by
    rw [sq_abs]
    have : |t| ^ 2 * (b₁ ^ 2 + (m / 2) ^ 2) = t ^ 2 * (b₁ ^ 2 + (m / 2) ^ 2) := by rw [sq_abs]
    nlinarith [sq_nonneg b₁]
  have hlog := Real.log_le_log (by positivity : 0 < b₁ ^ 2 + (m * t / 2) ^ 2) harg
  rw [Real.log_mul (pow_ne_zero 2 ht_pos.ne') (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  have hmain : Real.stechkinKappa * ((1 / 2) * Real.log (b₁ ^ 2 + (m * t / 2) ^ 2) -
        b₁ / (2 * (b₁ ^ 2 + (m * t / 2) ^ 2))) ≤
      Real.stechkinKappa * Real.log |t| + (0.55278641 / 2) * L := by
    have h1 : Real.stechkinKappa * ((1 / 2) * Real.log (b₁ ^ 2 + (m * t / 2) ^ 2) -
          b₁ / (2 * (b₁ ^ 2 + (m * t / 2) ^ 2))) ≤
        Real.stechkinKappa * (Real.log |t| + (1 / 2) * L) :=
      mul_le_mul_of_nonneg_left (by linarith) Real.stechkinKappa_pos.le
    have h2 : (Real.stechkinKappa / 2) * L ≤ (0.55278641 / 2) * L :=
      mul_le_mul_of_nonneg_right (by linarith [stechkinKappa_bounds.2]) hL_nn
    linarith
  have he1 : 1 / (Real.sqrt 2 * (u₁ ^ 2 + (m * t / 2) ^ 2)) ≤
      1 / (1.4142135 * (a₁ ^ 2 + (m / 2) ^ 2)) := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    exact mul_le_mul sqrt_two_bounds.1.le (by nlinarith) (by positivity) (by positivity)
  have he2 : 1 / (Real.sqrt 5 * Real.sqrt 2 * (u₂ ^ 2 + (m * t / 2) ^ 2)) ≤
      1 / (2.2360679 * 1.4142135 * (a₂ ^ 2 + (m / 2) ^ 2)) := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hs52 : 2.2360679 * 1.4142135 ≤ Real.sqrt 5 * Real.sqrt 2 :=
      mul_le_mul sqrt_five_bounds.1.le sqrt_two_bounds.1.le (by norm_num) (by positivity)
    exact mul_le_mul hs52 (by nlinarith) (by positivity) (by positivity)
  linarith

/-- Two-sided bound on `(Complex.digamma (x : ℂ)).re` for positive real `x`. -/
theorem re_digamma_ofReal_bounds {x : ℝ} (hx : 0 < x) :
    Real.log x - 1 / (2 * x) - 1 / (4 * x ^ 2) ≤ (Complex.digamma (x : ℂ)).re ∧
      (Complex.digamma (x : ℂ)).re ≤ Real.log x - 1 / (2 * x) := by
  have hup := Complex.re_digamma_le_log_sub_inv_two_mul_ofReal hx
  have hlo := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_pos hx
  have habs := abs_le.mp ((Complex.abs_re_le_norm _).trans hlo)
  have hre : (Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹).re =
      (Complex.digamma (x : ℂ)).re - Real.log x + 1 / (2 * x) := by
    rw [Complex.add_re, Complex.sub_re, ← Complex.ofReal_log hx.le, Complex.ofReal_re]
    have hinv : ((2 * (x : ℂ))⁻¹).re = 1 / (2 * x) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
      ring
    rw [hinv]
  rw [hre] at habs
  rw [inv_eq_one_div] at hup
  exact ⟨by linarith [habs.1], hup⟩

private lemma real_digamma_shift1_bounds {u₁ u₂ b₁ a₂ L₁ L₂ : ℝ} (hu₁ : 0 < u₁)
    (hb₁ : u₁ ≤ b₁) (ha₂ : a₂ ≤ u₂) (ha₂_pos : 0 < a₂)
    (hL₁ : Real.log (b₁ + 1) ≤ L₁) (hL₂ : L₂ ≤ Real.log (a₂ + 1))
    (hmx : 0 ≤ L₂ - 1 / (2 * (a₂ + 1)) - 1 / (4 * (a₂ + 1) ^ 2)) :
    (1 / 2 : ℝ) * ((Complex.digamma (u₁ : ℂ)).re -
        (1 / Real.sqrt 5) * (Complex.digamma (u₂ : ℂ)).re) ≤
      (1 / 2 : ℝ) * (L₁ - 1 / (2 * (b₁ + 1)) - 1 / b₁ +
        (1 / 2.2360679) * (1 / a₂) -
        (1 / 2.2360680) * (L₂ - 1 / (2 * (a₂ + 1)) - 1 / (4 * (a₂ + 1) ^ 2))) := by
  have hs : ∀ {v : ℝ}, 0 < v →
      (Complex.digamma (v : ℂ)).re = (Complex.digamma ((v + 1 : ℝ) : ℂ)).re - 1 / v := by
    intro v hv
    have d := digamma_add_one_of_re_pos (z := (v : ℂ)) (by simp [hv])
    have eq1 : (v : ℂ) + 1 = ((v + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [eq1] at d
    have r := congrArg Complex.re d
    rw [Complex.add_re, ← Complex.ofReal_inv, Complex.ofReal_re, inv_eq_one_div] at r
    linarith
  have hu₂ : 0 < u₂ := ha₂_pos.trans_le ha₂
  rw [hs hu₁, hs hu₂]
  have hb_u1 := (re_digamma_ofReal_bounds (x := u₁ + 1) (by linarith)).2
  have hb_u2 := (re_digamma_ofReal_bounds (x := u₂ + 1) (by linarith)).1
  have hl1 : Real.log (u₁ + 1) ≤ L₁ :=
    (Real.log_le_log (by linarith) (by linarith)).trans hL₁
  have hi1a : 1 / (2 * (b₁ + 1)) ≤ 1 / (2 * (u₁ + 1)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hi1b : 1 / b₁ ≤ 1 / u₁ := one_div_le_one_div_of_le hu₁ hb₁
  have hl2 : L₂ ≤ Real.log (u₂ + 1) :=
    hL₂.trans (Real.log_le_log (by linarith) (by linarith))
  have hi2a : 1 / (2 * (u₂ + 1)) ≤ 1 / (2 * (a₂ + 1)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hi2b : 1 / (4 * (u₂ + 1) ^ 2) ≤ 1 / (4 * (a₂ + 1) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hi2c : 1 / u₂ ≤ 1 / a₂ := one_div_le_one_div_of_le ha₂_pos ha₂
  have hs5_lo : 1 / 2.2360680 ≤ 1 / Real.sqrt 5 :=
    (one_div_lt_one_div_of_lt (by positivity) sqrt_five_bounds.2).le
  have hs5_hi : 1 / Real.sqrt 5 ≤ 1 / 2.2360679 :=
    (one_div_lt_one_div_of_lt (by norm_num) sqrt_five_bounds.1).le
  have hpos_pole : (1 / Real.sqrt 5) * (1 / u₂) ≤ (1 / 2.2360679) * (1 / a₂) :=
    mul_le_mul hs5_hi hi2c (by positivity) (by norm_num)
  have hdig2_lo : L₂ - 1 / (2 * (a₂ + 1)) - 1 / (4 * (a₂ + 1) ^ 2) ≤
      (Complex.digamma ((u₂ + 1 : ℝ) : ℂ)).re := by linarith
  have hmul : (1 / 2.2360680) * (L₂ - 1 / (2 * (a₂ + 1)) - 1 / (4 * (a₂ + 1) ^ 2)) ≤
      (1 / Real.sqrt 5) * (Complex.digamma ((u₂ + 1 : ℝ) : ℂ)).re :=
    mul_le_mul hs5_lo hdig2_lo hmx (by positivity)
  linarith

private lemma half_digamma_shift_once {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (y : ℝ) :
    (1 / 2 : ℝ) * ((Complex.digamma ((u₁ : ℂ) + (y : ℂ) * Complex.I)).re -
        (1 / Real.sqrt 5) * (Complex.digamma ((u₂ : ℂ) + (y : ℂ) * Complex.I)).re) =
      (1 / 2 : ℝ) * (-u₁ / (u₁ ^ 2 + y ^ 2) + (1 / Real.sqrt 5) * (u₂ / (u₂ ^ 2 + y ^ 2))) +
        (1 / 2 : ℝ) * ((Complex.digamma (((u₁ + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re -
          (1 / Real.sqrt 5) *
            (Complex.digamma (((u₂ + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re) := by
  have hd : ∀ v : ℝ, 0 < v →
      Complex.digamma ((v : ℂ) + (y : ℂ) * Complex.I) =
        Complex.digamma (((v + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
          ((v : ℂ) + (y : ℂ) * Complex.I)⁻¹ := fun v hv ↦ by
    have hre : 0 < ((v : ℂ) + (y : ℂ) * Complex.I).re := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero]
      exact hv
    have h := digamma_add_one_of_re_pos hre
    have heq : (v : ℂ) + (y : ℂ) * Complex.I + 1 =
        ((v + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by push_cast; ring
    rw [heq] at h
    exact eq_sub_of_add_eq h.symm
  rw [hd u₁ hu₁, hd u₂ hu₂, Complex.sub_re, Complex.sub_re, re_inv_add_im_eq, re_inv_add_im_eq]
  ring

/-- Two-step shifted half-digamma Stechkin bound on bounded boxes `y ^ 2 ≤ M ^ 2`. -/
theorem half_digamma_shift_twice_small {u₁ u₂ a₁ b₁ a₂ b₂ M y L : ℝ} (ha₁ : 0 < a₁)
    (hu₁_lo : a₁ ≤ u₁) (hu₁_hi : u₁ ≤ b₁) (hb₁a₂ : b₁ ≤ a₂) (hu₂_lo : a₂ ≤ u₂)
    (hu₂_hi : u₂ ≤ b₂) (hb₂ : b₂ + 1 ≤ Real.sqrt 5 * (a₁ + 1))
    (hb₂0 : b₂ ≤ Real.sqrt 5 * a₁) (hy : y ^ 2 ≤ M ^ 2)
    (hL : Real.log ((b₁ + 2) ^ 2 + M ^ 2) ≤ L)
    (hpos : 0 ≤ (1 / 2) * L - (b₁ + 2) / (2 * ((b₁ + 2) ^ 2 + M ^ 2))) :
    (1 / 2 : ℝ) * ((Complex.digamma ((u₁ : ℂ) + (y : ℂ) * Complex.I)).re -
        (1 / Real.sqrt 5) * (Complex.digamma ((u₂ : ℂ) + (y : ℂ) * Complex.I)).re) ≤
      (1 / 2 : ℝ) * (-a₁ / (b₁ ^ 2 + M ^ 2) + (1 / 2.2360679) * (b₂ / (a₂ ^ 2 + M ^ 2))) +
        (1 / 2 : ℝ) * (-(a₁ + 1) / ((b₁ + 1) ^ 2 + M ^ 2) +
          (1 / 2.2360679) * ((b₂ + 1) / ((a₂ + 1) ^ 2 + M ^ 2))) +
        (1 / 2 : ℝ) * (0.55278641 * ((1 / 2) * L - (b₁ + 2) / (2 * ((b₁ + 2) ^ 2 + M ^ 2))) +
          1 / (1.4142135 * (a₁ + 2) ^ 2) +
          1 / (2.2360679 * 1.4142135 * (a₂ + 2) ^ 2)) := by
  have hu₁ : 0 < u₁ := ha₁.trans_le hu₁_lo
  have hu₂ : 0 < u₂ := ha₁.trans_le (hu₁_lo.trans (hu₁_hi.trans (hb₁a₂.trans hu₂_lo)))
  rw [half_digamma_shift_once hu₁ hu₂,
    half_digamma_shift_once (by linarith : 0 < u₁ + 1) (by linarith : 0 < u₂ + 1)]
  have h1 := shift_term_box_le ha₁ hu₁_lo hu₁_hi hb₁a₂ hu₂_lo hu₂_hi hb₂0 hy
  have h2 := shift_term_box_le (u₁ := u₁ + 1) (u₂ := u₂ + 1) (a₁ := a₁ + 1) (b₁ := b₁ + 1)
    (a₂ := a₂ + 1) (b₂ := b₂ + 1) (M := M) (y := y)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hb₂ hy
  have h3 := half_digamma_small_core (u₁ := u₁ + 1 + 1) (b₁ := b₁ + 2) (u₂ := u₂ + 1 + 1)
    (a₁ := a₁ + 2) (a₂ := a₂ + 2) (M := M) (y := y) (L := L)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hy hL hpos
  linarith

/-- One-step shifted half-digamma Stechkin bound for `|t| ≥ 1` and `m > 0`. -/
theorem half_digamma_shift_once_large {u₁ u₂ a₁ b₁ a₂ m t L : ℝ} (ha₁ : 0 < a₁)
    (hu₁_lo : a₁ ≤ u₁) (hu₁_hi : u₁ ≤ b₁) (hb₁a₂ : b₁ ≤ a₂) (hu₂_lo : a₂ ≤ u₂)
    (hu₂_hi : u₂ ≤ Real.sqrt 5 * u₁) (hm : 0 < m) (ht : 1 ≤ |t|)
    (hL : Real.log ((b₁ + 1) ^ 2 + (m / 2) ^ 2) ≤ L) (hL_nn : 0 ≤ L) :
    (1 / 2 : ℝ) * ((Complex.digamma ((u₁ : ℂ) + ((m * t / 2 : ℝ) : ℂ) * Complex.I)).re -
        (1 / Real.sqrt 5) *
          (Complex.digamma ((u₂ : ℂ) + ((m * t / 2 : ℝ) : ℂ) * Complex.I)).re) ≤
      Real.stechkinKappa / 2 * Real.log |t| +
        (1 / 2 : ℝ) * ((0.55278641 / 2) * L +
          1 / (1.4142135 * ((a₁ + 1) ^ 2 + (m / 2) ^ 2)) +
          1 / (2.2360679 * 1.4142135 * ((a₂ + 1) ^ 2 + (m / 2) ^ 2))) := by
  have hu₁ : 0 < u₁ := ha₁.trans_le hu₁_lo
  have hu₂ : 0 < u₂ := ha₁.trans_le (hu₁_lo.trans (hu₁_hi.trans (hb₁a₂.trans hu₂_lo)))
  rw [half_digamma_shift_once hu₁ hu₂ (m * t / 2)]
  have h1 := shift_term_nonpos (y := m * t / 2) hu₁ (hu₁_hi.trans (hb₁a₂.trans hu₂_lo)) hu₂_hi
  have h2 := half_digamma_large_core (u₁ := u₁ + 1) (b₁ := b₁ + 1) (u₂ := u₂ + 1)
    (a₁ := a₁ + 1) (a₂ := a₂ + 1) (m := m) (t := t) (L := L)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hm ht hL hL_nn
  linarith

/-! ### Explicit Stechkin Bounds on Shifted Half-Digamma Terms -/

/-- Shifted half-digamma bound at `(s + 1) / 2` for `m = 0`, `1 < σ < φ`. -/
theorem half_digamma_s1_m0_phi {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < Real.goldenRatio) :
    (1 / 2 : ℝ) * ((Complex.digamma (((σ : ℂ) + 1) / 2)).re -
        (1 / Real.sqrt 5) * (Complex.digamma (((Real.stechkinSigma₁ σ : ℂ) + 1) / 2)).re) ≤
      -0.029 := by
  have hs1_lo : Real.goldenRatio < Real.stechkinSigma₁ σ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have hgr_hi : Real.goldenRatio < 1.6180340 := goldenRatio_bounds.2
  have hgr_lo : 1.6180339 < Real.goldenRatio := goldenRatio_bounds.1
  have hb := real_digamma_shift1_bounds (u₁ := (σ + 1) / 2)
    (u₂ := (Real.stechkinSigma₁ σ + 1) / 2) (b₁ := 1.309017) (a₂ := 1.3090169)
    (L₁ := 0.83684219) (L₂ := 0.83680218) (by linarith) (by linarith) (by linarith)
    (by norm_num)
    (by have hu := log_lt_of_lt_two_pow_mul_exp (x := (1.309017 + 1 : ℝ))
          (r := (0.143695 : ℝ)) (by norm_num) 1 (by norm_num) (by norm_num)
        linarith)
    (by have hl := lt_log_of_two_pow_mul_exp_lt (x := (1.3090169 + 1 : ℝ))
          (r := (0.143655 : ℝ)) 1 (by norm_num) (by norm_num) (by norm_num)
        linarith)
    (by norm_num)
  have heq1 : (((σ : ℂ) + 1) / 2) = (((σ + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  have heq2 : (((Real.stechkinSigma₁ σ : ℂ) + 1) / 2) =
      (((Real.stechkinSigma₁ σ + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [heq1, heq2]
  linarith [show (1 / 2 : ℝ) * (0.83684219 - 1 / (2 * (1.309017 + 1)) - 1 / 1.309017 +
    (1 / 2.2360679) * (1 / 1.3090169) -
    (1 / 2.2360680) * (0.83680218 - 1 / (2 * (1.3090169 + 1)) - 1 / (4 * (1.3090169 + 1) ^ 2))) ≤
    -0.029 by norm_num]

/-- Shifted half-digamma bound at `(s + 1) / 2` for `m = 0`, `1 < σ < 1.15`. -/
theorem half_digamma_s1_m0_115 {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) :
    (1 / 2 : ℝ) * ((Complex.digamma (((σ : ℂ) + 1) / 2)).re -
        (1 / Real.sqrt 5) * (Complex.digamma (((Real.stechkinSigma₁ σ : ℂ) + 1) / 2)).re) ≤
      -0.177 := by
  have hs1_lo : Real.goldenRatio < Real.stechkinSigma₁ σ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have hgr_lo : 1.6180339 < Real.goldenRatio := goldenRatio_bounds.1
  have hb := real_digamma_shift1_bounds (u₁ := (σ + 1) / 2)
    (u₂ := (Real.stechkinSigma₁ σ + 1) / 2) (b₁ := 1.075) (a₂ := 1.3090169)
    (L₁ := 0.72998119) (L₂ := 0.83680218) (by linarith) (by linarith) (by linarith)
    (by norm_num)
    (by have hu := log_lt_of_lt_two_pow_mul_exp (x := (1.075 + 1 : ℝ))
          (r := (0.036834 : ℝ)) (by norm_num) 1 (by norm_num) (by norm_num)
        linarith)
    (by have hl := lt_log_of_two_pow_mul_exp_lt (x := (1.3090169 + 1 : ℝ))
          (r := (0.143655 : ℝ)) 1 (by norm_num) (by norm_num) (by norm_num)
        linarith)
    (by norm_num)
  have heq1 : (((σ : ℂ) + 1) / 2) = (((σ + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  have heq2 : (((Real.stechkinSigma₁ σ : ℂ) + 1) / 2) =
      (((Real.stechkinSigma₁ σ + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [heq1, heq2]
  linarith [show (1 / 2 : ℝ) * (0.72998119 - 1 / (2 * (1.075 + 1)) - 1 / 1.075 +
    (1 / 2.2360679) * (1 / 1.3090169) -
    (1 / 2.2360680) * (0.83680218 - 1 / (2 * (1.3090169 + 1)) - 1 / (4 * (1.3090169 + 1) ^ 2))) ≤
    -0.177 by norm_num]

/-- Shifted half-digamma bound at `(s + 1) / 2` for `m = 2`, `1 < σ < 1.15`, `|t| < 1`. -/
theorem half_digamma_s1_m2_lt {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : |t| < 1) :
    (1 / 2 : ℝ) * ((Complex.digamma (((σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I + 1) / 2)).re -
        (1 / Real.sqrt 5) *
          (Complex.digamma
            (((Real.stechkinSigma₁ σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I + 1) / 2)).re) ≤
      0.115 := by
  have hs1_lo : Real.goldenRatio < Real.stechkinSigma₁ σ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have hs1_hi : Real.stechkinSigma₁ σ < 1.754 := stechkinSigma₁_lt_of_lt_115 (by linarith) hσ₂
  have ht_sq : t ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hlog : Real.log ((1.075 + 2 : ℝ) ^ 2 + 1 ^ 2) ≤ 2.34716057 := by
    have hu := log_lt_of_lt_two_pow_mul_exp (x := ((1.075 + 2 : ℝ) ^ 2 + 1 ^ 2))
      (r := (0.267719 : ℝ)) (by positivity) 3 (by norm_num) (by norm_num)
    linarith
  have hhd := half_digamma_shift_twice_small (u₁ := (σ + 1) / 2)
    (u₂ := (Real.stechkinSigma₁ σ + 1) / 2) (a₁ := 1.0) (b₁ := 1.075) (a₂ := 1.3090169)
    (b₂ := 1.377) (M := 1) (y := t) (L := 2.34716057)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by linarith [goldenRatio_bounds.1])
    (by linarith) (by linarith [sqrt_five_bounds.1]) (by linarith [sqrt_five_bounds.1])
    ht_sq hlog (by norm_num)
  have heq1 : ((σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I + 1) / 2 =
      (((σ + 1) / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
  have heq2 : ((Real.stechkinSigma₁ σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I + 1) / 2 =
      (((Real.stechkinSigma₁ σ + 1) / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
  rw [heq1, heq2]
  linarith [show (1 / 2 : ℝ) * (-1.0 / (1.075 ^ 2 + 1 ^ 2) +
      (1 / 2.2360679) * (1.377 / (1.3090169 ^ 2 + 1 ^ 2))) +
    (1 / 2 : ℝ) * (-(1.0 + 1) / ((1.075 + 1) ^ 2 + 1 ^ 2) +
      (1 / 2.2360679) * ((1.377 + 1) / ((1.3090169 + 1) ^ 2 + 1 ^ 2))) +
    (1 / 2 : ℝ) * (0.55278641 * ((1 / 2) * 2.34716057 -
        (1.075 + 2) / (2 * ((1.075 + 2) ^ 2 + 1 ^ 2))) +
      1 / (1.4142135 * (1.0 + 2) ^ 2) +
      1 / (2.2360679 * 1.4142135 * (1.3090169 + 2) ^ 2)) ≤ 0.115 by norm_num]

/-- Shifted half-digamma bound at `(s + 1) / 2` for `m = 2`, `1 < σ < 1.15`, `|t| ≥ 1`. -/
theorem half_digamma_s1_m2_ge {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : 1 ≤ |t|) :
    (1 / 2 : ℝ) * ((Complex.digamma (((σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I + 1) / 2)).re -
        (1 / Real.sqrt 5) *
          (Complex.digamma
            (((Real.stechkinSigma₁ σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I + 1) / 2)).re) ≤
      (Real.stechkinKappa / 2) * Real.log |t| + 0.327 := by
  have hs1_lo : Real.goldenRatio < Real.stechkinSigma₁ σ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have hlog : Real.log ((1.075 + 1 : ℝ) ^ 2 + ((2 : ℝ) / 2) ^ 2) ≤ 1.6688 := by
    have hu := log_lt_of_lt_two_pow_mul_exp (x := ((1.075 + 1 : ℝ) ^ 2 + ((2 : ℝ) / 2) ^ 2))
      (r := (0.28248 : ℝ)) (by positivity) 2 (by norm_num) (by norm_num)
    linarith
  have hhd := half_digamma_shift_once_large (u₁ := (σ + 1) / 2)
    (u₂ := (Real.stechkinSigma₁ σ + 1) / 2) (a₁ := 1.0) (b₁ := 1.075) (a₂ := 1.3090169)
    (m := 2) (t := t) (L := 1.6688) (by norm_num) (by linarith) (by linarith) (by norm_num)
    (by linarith [goldenRatio_bounds.1])
    (by have := sqrt_five_bounds.1; nlinarith [stechkinSigma₁_lt_of_lt_115 (by linarith) hσ₂])
    (by norm_num) ht hlog (by norm_num)
  have heq1 : ((σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I + 1) / 2 =
      (((σ + 1) / 2 : ℝ) : ℂ) + (((2 * t / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have heq2 : ((Real.stechkinSigma₁ σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I + 1) / 2 =
      (((Real.stechkinSigma₁ σ + 1) / 2 : ℝ) : ℂ) + (((2 * t / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq1, heq2]
  have hnum : (1 / 2 : ℝ) * ((0.55278641 / 2) * 1.6688 +
      1 / (1.4142135 * ((1.0 + 1) ^ 2 + ((2 : ℝ) / 2) ^ 2)) +
      1 / (2.2360679 * 1.4142135 * ((1.3090169 + 1) ^ 2 + ((2 : ℝ) / 2) ^ 2))) ≤ 0.327 := by
    norm_num
  linarith [hhd, hnum]

/-- Shifted half-digamma bound at `(s + 1) / 2` for `m = 4`, `1 < σ < 1.15`, `|t| < 1`. -/
theorem half_digamma_s1_m4_lt {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : |t| < 1) :
    (1 / 2 : ℝ) * ((Complex.digamma (((σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I + 1) / 2)).re -
        (1 / Real.sqrt 5) *
          (Complex.digamma
            (((Real.stechkinSigma₁ σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I + 1) / 2)).re) ≤
      0.275 := by
  have hs1_lo : Real.goldenRatio < Real.stechkinSigma₁ σ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have hs1_hi : Real.stechkinSigma₁ σ < 1.754 := stechkinSigma₁_lt_of_lt_115 (by linarith) hσ₂
  have ht_sq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hlog : Real.log ((1.075 + 2 : ℝ) ^ 2 + 2 ^ 2) ≤ 2.59941757 := by
    have hu := log_lt_of_lt_two_pow_mul_exp (x := ((1.075 + 2 : ℝ) ^ 2 + 2 ^ 2))
      (r := (0.519976 : ℝ)) (by positivity) 3 (by norm_num) (by norm_num)
    linarith
  have hhd := half_digamma_shift_twice_small (u₁ := (σ + 1) / 2)
    (u₂ := (Real.stechkinSigma₁ σ + 1) / 2) (a₁ := 1.0) (b₁ := 1.075) (a₂ := 1.3090169)
    (b₂ := 1.377) (M := 2) (y := 2 * t) (L := 2.59941757)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by linarith [goldenRatio_bounds.1])
    (by linarith) (by linarith [sqrt_five_bounds.1]) (by linarith [sqrt_five_bounds.1])
    (by have : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
        rw [this]; linarith) hlog (by norm_num)
  have heq1 : ((σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I + 1) / 2 =
      (((σ + 1) / 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have heq2 : ((Real.stechkinSigma₁ σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I + 1) / 2 =
      (((Real.stechkinSigma₁ σ + 1) / 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq1, heq2]
  linarith [show (1 / 2 : ℝ) * (-1.0 / (1.075 ^ 2 + 2 ^ 2) +
      (1 / 2.2360679) * (1.377 / (1.3090169 ^ 2 + 2 ^ 2))) +
    (1 / 2 : ℝ) * (-(1.0 + 1) / ((1.075 + 1) ^ 2 + 2 ^ 2) +
      (1 / 2.2360679) * ((1.377 + 1) / ((1.3090169 + 1) ^ 2 + 2 ^ 2))) +
    (1 / 2 : ℝ) * (0.55278641 * ((1 / 2) * 2.59941757 -
        (1.075 + 2) / (2 * ((1.075 + 2) ^ 2 + 2 ^ 2))) +
      1 / (1.4142135 * (1.0 + 2) ^ 2) +
      1 / (2.2360679 * 1.4142135 * (1.3090169 + 2) ^ 2)) ≤ 0.275 by norm_num]

/-- Shifted half-digamma bound at `(s + 1) / 2` for `m = 4`, `1 < σ < 1.15`, `|t| ≥ 1`. -/
theorem half_digamma_s1_m4_ge {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : 1 ≤ |t|) :
    (1 / 2 : ℝ) * ((Complex.digamma (((σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I + 1) / 2)).re -
        (1 / Real.sqrt 5) *
          (Complex.digamma
            (((Real.stechkinSigma₁ σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I + 1) / 2)).re) ≤
      (Real.stechkinKappa / 2) * Real.log |t| + 0.354 := by
  have hs1_lo : Real.goldenRatio < Real.stechkinSigma₁ σ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have hlog : Real.log ((1.075 + 1 : ℝ) ^ 2 + ((4 : ℝ) / 2) ^ 2) ≤ 2.11702 := by
    have hu := log_lt_of_lt_two_pow_mul_exp (x := ((1.075 + 1 : ℝ) ^ 2 + ((4 : ℝ) / 2) ^ 2))
      (r := (0.037578 : ℝ)) (by positivity) 3 (by norm_num) (by norm_num)
    linarith
  have hhd := half_digamma_shift_once_large (u₁ := (σ + 1) / 2)
    (u₂ := (Real.stechkinSigma₁ σ + 1) / 2) (a₁ := 1.0) (b₁ := 1.075) (a₂ := 1.3090169)
    (m := 4) (t := t) (L := 2.11702) (by norm_num) (by linarith) (by linarith) (by norm_num)
    (by linarith [goldenRatio_bounds.1])
    (by have := sqrt_five_bounds.1; nlinarith [stechkinSigma₁_lt_of_lt_115 (by linarith) hσ₂])
    (by norm_num) ht hlog (by norm_num)
  have heq1 : ((σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I + 1) / 2 =
      (((σ + 1) / 2 : ℝ) : ℂ) + (((4 * t / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have heq2 : ((Real.stechkinSigma₁ σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I + 1) / 2 =
      (((Real.stechkinSigma₁ σ + 1) / 2 : ℝ) : ℂ) + (((4 * t / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq1, heq2]
  linarith [show (1 / 2 : ℝ) * ((0.55278641 / 2) * 2.11702 +
    1 / (1.4142135 * ((1.0 + 1) ^ 2 + ((4 : ℝ) / 2) ^ 2)) +
    1 / (2.2360679 * 1.4142135 * ((1.3090169 + 1) ^ 2 + ((4 : ℝ) / 2) ^ 2))) ≤ 0.354 by norm_num]

/-- Shifted half-digamma bound at `s / 2` for `m = 0`, `1 < σ < 1.15`. -/
theorem half_digamma_s0_m0_115 {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) :
    (1 / 2 : ℝ) * ((Complex.digamma ((σ : ℂ) / 2)).re -
        (1 / Real.sqrt 5) * (Complex.digamma ((Real.stechkinSigma₁ σ : ℂ) / 2)).re) ≤
      -0.578 := by
  have hs1_lo : Real.goldenRatio < Real.stechkinSigma₁ σ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have hgr_lo : 1.6180339 < Real.goldenRatio := goldenRatio_bounds.1
  have hb := real_digamma_shift1_bounds (u₁ := σ / 2) (u₂ := Real.stechkinSigma₁ σ / 2)
    (b₁ := 0.575) (a₂ := 0.8090169) (L₁ := 0.454275) (L₂ := 0.592764)
    (by linarith) (by linarith) (by linarith) (by norm_num)
    (by have hu := log_lt_of_lt_two_pow_mul_exp (x := (0.575 + 1 : ℝ))
          (r := (0.454275 : ℝ)) (by norm_num) 0 (by norm_num) (by norm_num)
        linarith)
    (by have hl := lt_log_of_two_pow_mul_exp_lt (x := (0.8090169 + 1 : ℝ))
          (r := (0.592764 : ℝ)) 0 (by norm_num) (by norm_num) (by norm_num)
        linarith)
    (by norm_num)
  have heq1 : (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) := by push_cast; ring
  have heq2 : (Real.stechkinSigma₁ σ : ℂ) / 2 = ((Real.stechkinSigma₁ σ / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq1, heq2]
  linarith [show (1 / 2 : ℝ) * (0.454275 - 1 / (2 * (0.575 + 1)) - 1 / 0.575 +
    (1 / 2.2360679) * (1 / 0.8090169) -
    (1 / 2.2360680) * (0.592764 - 1 / (2 * (0.8090169 + 1)) - 1 / (4 * (0.8090169 + 1) ^ 2))) ≤
    -0.578 by norm_num]

/-- Shifted half-digamma bound at `s / 2` for `m = 2`, `1 < σ < 1.15`, `|t| < 1`. -/
theorem half_digamma_s0_m2_lt {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : |t| < 1) :
    (1 / 2 : ℝ) * ((Complex.digamma (((σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I) / 2)).re -
        (1 / Real.sqrt 5) *
          (Complex.digamma
            (((Real.stechkinSigma₁ σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I) / 2)).re) ≤
      0.125 := by
  have hs1_lo : Real.goldenRatio < Real.stechkinSigma₁ σ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have hs1_hi : Real.stechkinSigma₁ σ < 1.754 := stechkinSigma₁_lt_of_lt_115 (by linarith) hσ₂
  have ht_sq : t ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hlog : Real.log ((0.575 + 2 : ℝ) ^ 2 + 1 ^ 2) ≤ 2.03218938 := by
    have hu := log_lt_of_lt_two_pow_mul_exp (x := ((0.575 + 2 : ℝ) ^ 2 + 1 ^ 2))
      (r := (0.645895 : ℝ)) (by positivity) 2 (by norm_num) (by norm_num)
    linarith
  have hhd := half_digamma_shift_twice_small (u₁ := σ / 2)
    (u₂ := Real.stechkinSigma₁ σ / 2) (a₁ := 0.5) (b₁ := 0.575) (a₂ := 0.8090169)
    (b₂ := 0.877) (M := 1) (y := t) (L := 2.03218938)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by linarith [goldenRatio_bounds.1])
    (by linarith) (by linarith [sqrt_five_bounds.1]) (by linarith [sqrt_five_bounds.1])
    ht_sq hlog (by norm_num)
  have heq1 : ((σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I) / 2 =
      ((σ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
  have heq2 : ((Real.stechkinSigma₁ σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I) / 2 =
      ((Real.stechkinSigma₁ σ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
  rw [heq1, heq2]
  linarith [show (1 / 2 : ℝ) * (-0.5 / (0.575 ^ 2 + 1 ^ 2) +
      (1 / 2.2360679) * (0.877 / (0.8090169 ^ 2 + 1 ^ 2))) +
    (1 / 2 : ℝ) * (-(0.5 + 1) / ((0.575 + 1) ^ 2 + 1 ^ 2) +
      (1 / 2.2360679) * ((0.877 + 1) / ((0.8090169 + 1) ^ 2 + 1 ^ 2))) +
    (1 / 2 : ℝ) * (0.55278641 * ((1 / 2) * 2.03218938 -
        (0.575 + 2) / (2 * ((0.575 + 2) ^ 2 + 1 ^ 2))) +
      1 / (1.4142135 * (0.5 + 2) ^ 2) +
      1 / (2.2360679 * 1.4142135 * (0.8090169 + 2) ^ 2)) ≤ 0.125 by norm_num]

/-- Shifted half-digamma bound at `s / 2` for `m = 2`, `1 < σ < 1.15`, `|t| ≥ 1`. -/
theorem half_digamma_s0_m2_ge {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : 1 ≤ |t|) :
    (1 / 2 : ℝ) * ((Complex.digamma (((σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I) / 2)).re -
        (1 / Real.sqrt 5) *
          (Complex.digamma
            (((Real.stechkinSigma₁ σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I) / 2)).re) ≤
      (Real.stechkinKappa / 2) * Real.log |t| + 0.319 := by
  have hs1_lo : Real.goldenRatio < Real.stechkinSigma₁ σ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have hlog : Real.log ((0.575 + 1 : ℝ) ^ 2 + ((2 : ℝ) / 2) ^ 2) ≤ 1.24724 := by
    have hu := log_lt_of_lt_two_pow_mul_exp (x := ((0.575 + 1 : ℝ) ^ 2 + ((2 : ℝ) / 2) ^ 2))
      (r := (0.55409 : ℝ)) (by positivity) 1 (by norm_num) (by norm_num)
    linarith
  have hhd := half_digamma_shift_once_large (u₁ := σ / 2)
    (u₂ := Real.stechkinSigma₁ σ / 2) (a₁ := 0.5) (b₁ := 0.575) (a₂ := 0.8090169)
    (m := 2) (t := t) (L := 1.24724) (by norm_num) (by linarith) (by linarith) (by norm_num)
    (by linarith [goldenRatio_bounds.1])
    (by have := sqrt_five_bounds.1; nlinarith [stechkinSigma₁_lt_of_lt_115 (by linarith) hσ₂])
    (by norm_num) ht hlog (by norm_num)
  have heq1 : ((σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I) / 2 =
      ((σ / 2 : ℝ) : ℂ) + (((2 * t / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have heq2 : ((Real.stechkinSigma₁ σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I) / 2 =
      ((Real.stechkinSigma₁ σ / 2 : ℝ) : ℂ) + (((2 * t / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq1, heq2]
  linarith [show (1 / 2 : ℝ) * ((0.55278641 / 2) * 1.24724 +
    1 / (1.4142135 * ((0.5 + 1) ^ 2 + ((2 : ℝ) / 2) ^ 2)) +
    1 / (2.2360679 * 1.4142135 * ((0.8090169 + 1) ^ 2 + ((2 : ℝ) / 2) ^ 2))) ≤ 0.319 by norm_num]

/-- Shifted half-digamma bound at `s / 2` for `m = 4`, `1 < σ < 1.15`, `|t| < 1`. -/
theorem half_digamma_s0_m4_lt {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : |t| < 1) :
    (1 / 2 : ℝ) * ((Complex.digamma (((σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I) / 2)).re -
        (1 / Real.sqrt 5) *
          (Complex.digamma
            (((Real.stechkinSigma₁ σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I) / 2)).re) ≤
      0.297 := by
  have hs1_lo : Real.goldenRatio < Real.stechkinSigma₁ σ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have hs1_hi : Real.stechkinSigma₁ σ < 1.754 := stechkinSigma₁_lt_of_lt_115 (by linarith) hσ₂
  have ht_sq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hlog : Real.log ((0.575 + 2 : ℝ) ^ 2 + 2 ^ 2) ≤ 2.36375857 := by
    have hu := log_lt_of_lt_two_pow_mul_exp (x := ((0.575 + 2 : ℝ) ^ 2 + 2 ^ 2))
      (r := (0.284317 : ℝ)) (by positivity) 3 (by norm_num) (by norm_num)
    linarith
  have hhd := half_digamma_shift_twice_small (u₁ := σ / 2)
    (u₂ := Real.stechkinSigma₁ σ / 2) (a₁ := 0.5) (b₁ := 0.575) (a₂ := 0.8090169)
    (b₂ := 0.877) (M := 2) (y := 2 * t) (L := 2.36375857)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by linarith [goldenRatio_bounds.1])
    (by linarith) (by linarith [sqrt_five_bounds.1]) (by linarith [sqrt_five_bounds.1])
    (by have : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
        rw [this]; linarith) hlog (by norm_num)
  have heq1 : ((σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I) / 2 =
      ((σ / 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have heq2 : ((Real.stechkinSigma₁ σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I) / 2 =
      ((Real.stechkinSigma₁ σ / 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq1, heq2]
  linarith [show (1 / 2 : ℝ) * (-0.5 / (0.575 ^ 2 + 2 ^ 2) +
      (1 / 2.2360679) * (0.877 / (0.8090169 ^ 2 + 2 ^ 2))) +
    (1 / 2 : ℝ) * (-(0.5 + 1) / ((0.575 + 1) ^ 2 + 2 ^ 2) +
      (1 / 2.2360679) * ((0.877 + 1) / ((0.8090169 + 1) ^ 2 + 2 ^ 2))) +
    (1 / 2 : ℝ) * (0.55278641 * ((1 / 2) * 2.36375857 -
        (0.575 + 2) / (2 * ((0.575 + 2) ^ 2 + 2 ^ 2))) +
      1 / (1.4142135 * (0.5 + 2) ^ 2) +
      1 / (2.2360679 * 1.4142135 * (0.8090169 + 2) ^ 2)) ≤ 0.297 by norm_num]

/-- Shifted half-digamma bound at `s / 2` for `m = 4`, `1 < σ < 1.15`, `|t| ≥ 1`. -/
theorem half_digamma_s0_m4_ge {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : 1 ≤ |t|) :
    (1 / 2 : ℝ) * ((Complex.digamma (((σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I) / 2)).re -
        (1 / Real.sqrt 5) *
          (Complex.digamma
            (((Real.stechkinSigma₁ σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I) / 2)).re) ≤
      (Real.stechkinKappa / 2) * Real.log |t| + 0.337 := by
  have hs1_lo : Real.goldenRatio < Real.stechkinSigma₁ σ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have hlog : Real.log ((0.575 + 1 : ℝ) ^ 2 + ((4 : ℝ) / 2) ^ 2) ≤ 1.86885 := by
    have hu := log_lt_of_lt_two_pow_mul_exp (x := ((0.575 + 1 : ℝ) ^ 2 + ((4 : ℝ) / 2) ^ 2))
      (r := (0.48255 : ℝ)) (by positivity) 2 (by norm_num) (by norm_num)
    linarith
  have hhd := half_digamma_shift_once_large (u₁ := σ / 2)
    (u₂ := Real.stechkinSigma₁ σ / 2) (a₁ := 0.5) (b₁ := 0.575) (a₂ := 0.8090169)
    (m := 4) (t := t) (L := 1.86885) (by norm_num) (by linarith) (by linarith) (by norm_num)
    (by linarith [goldenRatio_bounds.1])
    (by have := sqrt_five_bounds.1; nlinarith [stechkinSigma₁_lt_of_lt_115 (by linarith) hσ₂])
    (by norm_num) ht hlog (by norm_num)
  have heq1 : ((σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I) / 2 =
      ((σ / 2 : ℝ) : ℂ) + (((4 * t / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have heq2 : ((Real.stechkinSigma₁ σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I) / 2 =
      ((Real.stechkinSigma₁ σ / 2 : ℝ) : ℂ) + (((4 * t / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq1, heq2]
  linarith [show (1 / 2 : ℝ) * ((0.55278641 / 2) * 1.86885 +
    1 / (1.4142135 * ((0.5 + 1) ^ 2 + ((4 : ℝ) / 2) ^ 2)) +
    1 / (2.2360679 * 1.4142135 * ((0.8090169 + 1) ^ 2 + ((4 : ℝ) / 2) ^ 2))) ≤ 0.337 by norm_num]

end Papers.arxiv_2509_20873
