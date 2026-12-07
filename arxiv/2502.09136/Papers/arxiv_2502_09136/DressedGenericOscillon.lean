module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls", arXiv:2502.09136 (v2),
   https://arxiv.org/abs/2502.09136v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09136.GenericQBallRG

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 3.1 (Dressing Map): Real Oscillons from Generic $Q$-Balls

Formalizes the universal dressing map and global PDE residual bound from Section 3.1 of
*Oscillons from $Q$-balls* (`arXiv:2502.09136v2`, Eqs. 474–485):
* Complex-to-real dressing transformation `genericDressedOscillon` mapping a `Q`-ball solution
  `\Psi` of `(\partial^2 + 1)\Psi = 2\Psi|\Psi|^2` into an approximate oscillon field
  `\phi_R` (Eq. 474).
* Explicit real trigonometric expansion on the stationary `Q`-ball `stationaryQBall` (Eqs. 474–476).
* Global uniform `O(|\lambda|)` amplitude bound over all of `ℝ^2`.
* Global uniform `O(|\lambda|^4)` PDE residual bound showing exact cancellation of every
  `O(\lambda)`, `O(\lambda^2)`, and `O(\lambda^3)` harmonic and spatial term on
  `(\partial^2 + 1)\phi_R - a_3\phi_R^2 - a_4\phi_R^3` uniformly over `ℝ^2`.

## Source correspondence

* `RG_oscillon_long_v9.tex` (`arXiv:2502.09136v2`), Section 3.1, Eqs. (474)–(485).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2502_09136

private lemma cexp_add_star_re (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ)) + star (Complex.exp (Complex.I * (θ : ℂ)))).re =
      2 * Real.cos θ := by
  have he : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos θ, ← Complex.ofReal_sin θ]
  have hs : star (Complex.exp (Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    change (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) = _
    rw [he, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hs, he]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  ring

private lemma real_mul_re_add_star (c r : ℝ) (w : ℂ) :
    ((c : ℂ) * ((r : ℂ) * w) + star ((c : ℂ) * ((r : ℂ) * w))).re =
      c * r * (w + star w).re := by
  have hc : (starRingEnd ℂ) (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  have hr : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  change ((c : ℂ) * ((r : ℂ) * w) + (starRingEnd ℂ) ((c : ℂ) * ((r : ℂ) * w))).re =
    c * r * (w + (starRingEnd ℂ) w).re
  rw [map_mul, map_mul, hc, hr]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

/-- Dressed real oscillon constructed from a complex `Q`-ball `\Psi` (Eq. 474):
`\phi_R = \kappa^{-1} \Psi - \frac{a_3}{3\kappa^2} \Psi^2 + \frac{a_3}{\kappa^2} |\Psi|^2 +
  (\frac{a_3^2}{12} - \frac{a_4}{8})\kappa^{-3} \Psi^3 + \text{c.c.}`
where `\kappa = \sqrt{\frac{5}{3}a_3^2 + \frac{3}{2}a_4}`. -/
def genericDressedOscillonC (a₃ a₄ : ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  let κ := genericQBallScale a₃ a₄
  (κ⁻¹ : ℂ) * Ψ p -
    ((a₃ : ℂ) / (3 * (κ : ℂ) ^ 2)) * (Ψ p) ^ 2 +
    ((a₃ : ℂ) / (κ : ℂ) ^ 2) * (Complex.normSq (Ψ p) : ℂ) +
    (((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) / (κ : ℂ) ^ 3) * (Ψ p) ^ 3

/-- Real part + complex conjugate form of the dressed oscillon `\phi_R` (Eq. 474). -/
def genericDressedOscillon (a₃ a₄ : ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (genericDressedOscillonC a₃ a₄ Ψ p + star (genericDressedOscillonC a₃ a₄ Ψ p)).re

theorem genericDressedOscillonC_apply (a₃ a₄ : ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    genericDressedOscillonC a₃ a₄ Ψ p =
      let κ := genericQBallScale a₃ a₄
      (κ⁻¹ : ℂ) * Ψ p -
        ((a₃ : ℂ) / (3 * (κ : ℂ) ^ 2)) * (Ψ p) ^ 2 +
        ((a₃ : ℂ) / (κ : ℂ) ^ 2) * (Complex.normSq (Ψ p) : ℂ) +
        (((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) / (κ : ℂ) ^ 3) * (Ψ p) ^ 3 := rfl

theorem genericDressedOscillon_apply (a₃ a₄ : ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    genericDressedOscillon a₃ a₄ Ψ p =
      (genericDressedOscillonC a₃ a₄ Ψ p + star (genericDressedOscillonC a₃ a₄ Ψ p)).re := rfl

/-- Explicit real trigonometric form of `genericDressedOscillon` evaluated on `stationaryQBall lam`
(Eqs. 474–476 specialized to `\Psi = \frac{\lambda}{\cosh(\lambda x)}e^{i\omega t}`). -/
theorem genericDressedOscillon_stationaryQBall (a₃ a₄ lam : ℝ) (p : ℝ × ℝ) :
    let κ := genericQBallScale a₃ a₄
    let w := Real.sqrt (1 - lam ^ 2)
    let r := lam * (Real.cosh (lam * p.1))⁻¹
    genericDressedOscillon a₃ a₄ (stationaryQBall lam) p =
      2 * κ⁻¹ * r * Real.cos (w * p.2) -
        (2 * a₃ / (3 * κ ^ 2)) * r ^ 2 * Real.cos (2 * w * p.2) +
        (2 * a₃ / κ ^ 2) * r ^ 2 +
        2 * ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * r ^ 3 * Real.cos (3 * w * p.2) := by
  intro κ w r
  let z := Complex.exp (Complex.I * (w * p.2 : ℂ))
  have hPsi : stationaryQBall lam p = (r : ℂ) * z := by
    simp [stationaryQBall_apply, r, w, z]
  have hnorm : Complex.normSq (stationaryQBall lam p) = r ^ 2 := by
    rw [stationaryQBall_normSq]
    simp [r]; ring
  have hre_pow (k : ℕ) : (z ^ k + star (z ^ k)).re = 2 * Real.cos ((k : ℝ) * (w * p.2)) := by
    have hz : z ^ k = Complex.exp (Complex.I * (((k : ℝ) * (w * p.2) : ℝ) : ℂ)) := by
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hz]
    exact cexp_add_star_re ((k : ℝ) * (w * p.2))
  have h1 : ((κ⁻¹ : ℂ) * ((r : ℂ) * z) + star ((κ⁻¹ : ℂ) * ((r : ℂ) * z))).re =
      κ⁻¹ * r * (z + star z).re := by
    rw [← Complex.ofReal_inv]
    exact real_mul_re_add_star κ⁻¹ r z
  have h2 : (((a₃ : ℂ) / (3 * (κ : ℂ) ^ 2)) * ((r : ℂ) * z) ^ 2 +
      star (((a₃ : ℂ) / (3 * (κ : ℂ) ^ 2)) * ((r : ℂ) * z) ^ 2)).re =
      (a₃ / (3 * κ ^ 2)) * r ^ 2 * (z ^ 2 + star (z ^ 2)).re := by
    have hc : ((a₃ : ℂ) / (3 * (κ : ℂ) ^ 2)) = ((a₃ / (3 * κ ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    have hr2 : ((r : ℂ) * z) ^ 2 = ((r ^ 2 : ℝ) : ℂ) * z ^ 2 := by push_cast; ring
    rw [hc, hr2]
    exact real_mul_re_add_star (a₃ / (3 * κ ^ 2)) (r ^ 2) (z ^ 2)
  have h0 : (((a₃ : ℂ) / (κ : ℂ) ^ 2) * ((r ^ 2 : ℝ) : ℂ) +
      star (((a₃ : ℂ) / (κ : ℂ) ^ 2) * ((r ^ 2 : ℝ) : ℂ))).re =
      (2 * a₃ / κ ^ 2) * r ^ 2 := by
    have hc : ((a₃ : ℂ) / (κ : ℂ) ^ 2) = ((a₃ / κ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hmul : ((a₃ / κ ^ 2 : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) =
        (((a₃ / κ ^ 2) * r ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, hmul]
    have hst : star (((a₃ / κ ^ 2) * r ^ 2 : ℝ) : ℂ) =
        (((a₃ / κ ^ 2) * r ^ 2 : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [hst, Complex.add_re, Complex.ofReal_re]
    ring
  have h3 : ((((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) / (κ : ℂ) ^ 3) * ((r : ℂ) * z) ^ 3 +
      star ((((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) / (κ : ℂ) ^ 3) * ((r : ℂ) * z) ^ 3)).re =
      ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * r ^ 3 * (z ^ 3 + star (z ^ 3)).re := by
    have hc : (((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) / (κ : ℂ) ^ 3) =
        (((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3 : ℝ) : ℂ) := by push_cast; ring
    have hr3 : ((r : ℂ) * z) ^ 3 = ((r ^ 3 : ℝ) : ℂ) * z ^ 3 := by push_cast; ring
    rw [hc, hr3]
    exact real_mul_re_add_star ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) (r ^ 3) (z ^ 3)
  have heq : (genericDressedOscillonC a₃ a₄ (stationaryQBall lam) p +
      star (genericDressedOscillonC a₃ a₄ (stationaryQBall lam) p)).re =
      κ⁻¹ * r * (z + star z).re -
        (a₃ / (3 * κ ^ 2)) * r ^ 2 * (z ^ 2 + star (z ^ 2)).re +
        (2 * a₃ / κ ^ 2) * r ^ 2 +
        ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * r ^ 3 * (z ^ 3 + star (z ^ 3)).re := by
    rw [genericDressedOscillonC]
    rw [hnorm, hPsi]
    simp only [star_add, star_sub, Complex.add_re, Complex.sub_re] at h1 h2 h0 h3 ⊢
    change ((κ⁻¹ : ℂ) * ((r : ℂ) * z)).re - ((a₃ : ℂ) / (3 * (κ : ℂ) ^ 2) * ((r : ℂ) * z) ^ 2).re +
        ((a₃ : ℂ) / (κ : ℂ) ^ 2 * ((r ^ 2 : ℝ) : ℂ)).re +
        (((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) / (κ : ℂ) ^ 3 * ((r : ℂ) * z) ^ 3).re +
        ((star ((κ⁻¹ : ℂ) * ((r : ℂ) * z))).re -
          (star ((a₃ : ℂ) / (3 * (κ : ℂ) ^ 2) * ((r : ℂ) * z) ^ 2)).re +
          (star ((a₃ : ℂ) / (κ : ℂ) ^ 2 * ((r ^ 2 : ℝ) : ℂ))).re +
          (star (((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) / (κ : ℂ) ^ 3 * ((r : ℂ) * z) ^ 3)).re) = _
    linear_combination h1 - h2 + h0 + h3
  rw [genericDressedOscillon, heq]
  have h1 := hre_pow 1
  have h2 := hre_pow 2
  have h3 := hre_pow 3
  simp only [pow_one, Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h2 h3
  rw [h1, h2, h3, show 2 * (w * p.2) = 2 * w * p.2 by ring,
    show 3 * (w * p.2) = 3 * w * p.2 by ring]
  ring

/-- Uniform `O(\lambda)` pointwise amplitude bound on
`genericDressedOscillon a₃ a₄ (stationaryQBall lam)` over all of `ℝ × ℝ` when `|\lambda| \le 1`. -/
theorem genericDressedOscillon_stationaryQBall_bound (a₃ a₄ : ℝ) {lam : ℝ} (hlam : |lam| ≤ 1)
    (p : ℝ × ℝ) :
    let κ := genericQBallScale a₃ a₄
    |genericDressedOscillon a₃ a₄ (stationaryQBall lam) p| ≤
      (2 * κ⁻¹ + 8 * |a₃| / (3 * κ ^ 2) + 2 * (|a₃ ^ 2 / 12 - a₄ / 8| / κ ^ 3)) * |lam| := by
  intro κ
  rw [genericDressedOscillon_stationaryQBall]
  set w := Real.sqrt (1 - lam ^ 2)
  set r := lam * (Real.cosh (lam * p.1))⁻¹
  have hr : |r| ≤ |lam| := by
    dsimp [r]
    rw [abs_mul, abs_inv, abs_of_pos (Real.cosh_pos _)]
    calc
      |lam| * (Real.cosh (lam * p.1))⁻¹ ≤ |lam| * 1 := by
        gcongr; exact inv_le_one_of_one_le₀ (Real.one_le_cosh _)
      _ = |lam| := mul_one _
  have hr2 : |r| ^ 2 ≤ |lam| := by
    have hr1 : |r| ≤ 1 := hr.trans hlam
    nlinarith [abs_nonneg r]
  have hr3 : |r| ^ 3 ≤ |lam| := by
    have hr1 : |r| ≤ 1 := hr.trans hlam
    nlinarith [abs_nonneg r, sq_nonneg (|r|)]
  have hκnn : 0 ≤ κ := Real.sqrt_nonneg _
  have h1 : |2 * κ⁻¹ * r * Real.cos (w * p.2)| ≤ 2 * κ⁻¹ * |lam| := by
    rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_inv, abs_of_nonneg hκnn]
    calc
      2 * κ⁻¹ * |r| * |Real.cos (w * p.2)| ≤ 2 * κ⁻¹ * |lam| * 1 := by
        gcongr; exact Real.abs_cos_le_one _
      _ = 2 * κ⁻¹ * |lam| := mul_one _
  have h2 : |(2 * a₃ / (3 * κ ^ 2)) * r ^ 2 * Real.cos (2 * w * p.2)| ≤
      (2 * |a₃| / (3 * κ ^ 2)) * |lam| := by
    rw [abs_mul, abs_mul, abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg (by positivity : 0 ≤ 3 * κ ^ 2), abs_pow]
    calc
      2 * |a₃| / (3 * κ ^ 2) * |r| ^ 2 * |Real.cos (2 * w * p.2)| ≤
          2 * |a₃| / (3 * κ ^ 2) * |lam| * 1 := by
        gcongr; exact Real.abs_cos_le_one _
      _ = (2 * |a₃| / (3 * κ ^ 2)) * |lam| := mul_one _
  have h3 : |(2 * a₃ / κ ^ 2) * r ^ 2| ≤ (2 * |a₃| / κ ^ 2) * |lam| := by
    rw [abs_mul, abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg (by positivity : 0 ≤ κ ^ 2), abs_pow]
    gcongr
  have h4 : |2 * ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * r ^ 3 * Real.cos (3 * w * p.2)| ≤
      2 * (|a₃ ^ 2 / 12 - a₄ / 8| / κ ^ 3) * |lam| := by
    rw [abs_mul, abs_mul, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg (by positivity : 0 ≤ κ ^ 3), abs_pow]
    calc
      2 * (|a₃ ^ 2 / 12 - a₄ / 8| / κ ^ 3) * |r| ^ 3 * |Real.cos (3 * w * p.2)| ≤
          2 * (|a₃ ^ 2 / 12 - a₄ / 8| / κ ^ 3) * |lam| * 1 := by
        gcongr; exact Real.abs_cos_le_one _
      _ = 2 * (|a₃ ^ 2 / 12 - a₄ / 8| / κ ^ 3) * |lam| := mul_one _
  have htr1 := abs_add_le
    (2 * κ⁻¹ * r * Real.cos (w * p.2) -
      (2 * a₃ / (3 * κ ^ 2)) * r ^ 2 * Real.cos (2 * w * p.2) + (2 * a₃ / κ ^ 2) * r ^ 2)
    (2 * ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * r ^ 3 * Real.cos (3 * w * p.2))
  have htr2 := abs_add_le
    (2 * κ⁻¹ * r * Real.cos (w * p.2) -
      (2 * a₃ / (3 * κ ^ 2)) * r ^ 2 * Real.cos (2 * w * p.2))
    ((2 * a₃ / κ ^ 2) * r ^ 2)
  have htr3 := abs_sub
    (2 * κ⁻¹ * r * Real.cos (w * p.2))
    ((2 * a₃ / (3 * κ ^ 2)) * r ^ 2 * Real.cos (2 * w * p.2))
  calc
    |2 * κ⁻¹ * r * Real.cos (w * p.2) -
        (2 * a₃ / (3 * κ ^ 2)) * r ^ 2 * Real.cos (2 * w * p.2) +
        (2 * a₃ / κ ^ 2) * r ^ 2 +
        2 * ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * r ^ 3 * Real.cos (3 * w * p.2)|
      ≤ (|2 * κ⁻¹ * r * Real.cos (w * p.2)| +
          |(2 * a₃ / (3 * κ ^ 2)) * r ^ 2 * Real.cos (2 * w * p.2)| +
          |(2 * a₃ / κ ^ 2) * r ^ 2|) +
          |2 * ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * r ^ 3 * Real.cos (3 * w * p.2)| := by
        exact htr1.trans (add_le_add (htr2.trans (add_le_add htr3 le_rfl)) le_rfl)
    _ ≤ (2 * κ⁻¹ * |lam| + (2 * |a₃| / (3 * κ ^ 2)) * |lam| + (2 * |a₃| / κ ^ 2) * |lam|) +
          2 * (|a₃ ^ 2 / 12 - a₄ / 8| / κ ^ 3) * |lam| := by
        exact add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = (2 * κ⁻¹ + 8 * |a₃| / (3 * κ ^ 2) + 2 * (|a₃ ^ 2 / 12 - a₄ / 8| / κ ^ 3)) * |lam| := by
        ring

private lemma dressed_residual_algebra (a₃ a₄ lam D2 D0 D3 F2 F0 F3 G1 G2 G3 S C C2 C3 Kinv : ℝ) :
    (4 * Kinv * lam ^ 3 * S ^ 3 * C +
      (-3 * F2 * C2 + 4 * lam ^ 2 * F2 * C2 - D2 * C2) +
      (F0 - D0) +
      (-8 * F3 * C3 + 9 * lam ^ 2 * F3 * C3 - D3 * C3) -
      a₃ * (G1 ^ 2 + 2 * G1 * G2 + (G2 ^ 2 + 2 * (G1 + G2) * G3 + G3 ^ 2)) -
      a₄ * (G1 ^ 3 + (3 * G1 ^ 2 * (G2 + G3) + 3 * G1 * (G2 + G3) ^ 2 + (G2 + G3) ^ 3))) -
      (4 * lam ^ 2 * F2 * C2 - D2 * C2 - D0 +
        9 * lam ^ 2 * F3 * C3 - D3 * C3 -
        a₃ * (G2 ^ 2 + 2 * (G1 + G2) * G3 + G3 ^ 2) -
        a₄ * (3 * G1 ^ 2 * (G2 + G3) + 3 * G1 * (G2 + G3) ^ 2 + (G2 + G3) ^ 3)) =
      4 * Kinv * lam ^ 3 * S ^ 3 * C - 3 * F2 * C2 + F0 - 8 * F3 * C3 -
        a₃ * (G1 ^ 2 + 2 * G1 * G2) - a₄ * G1 ^ 3 := by
  ring

private lemma secondDeriv_const_mul_inv_cosh_sq (lam c x : ℝ) :
    deriv (deriv (fun y ↦ c * (Real.cosh (lam * y))⁻¹ ^ 2)) x =
      c * lam ^ 2 * (4 * ((Real.cosh (lam * x))⁻¹) ^ 2 - 6 * ((Real.cosh (lam * x))⁻¹) ^ 4) := by
  have hinv_pt (y : ℝ) : (Real.cosh (lam * y))⁻¹ ^ 2 = (Real.cosh (lam * y)) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (Real.cosh_pos _).le]; norm_num
  have hd1 : deriv (fun y ↦ c * (Real.cosh (lam * y))⁻¹ ^ 2) =
      fun y ↦ c * deriv (fun z ↦ (Real.cosh (lam * z)) ^ (-2 : ℝ)) y := by
    ext y
    simp_rw [hinv_pt]
    have hc := ((contDiff_cosh_rpow lam (-2)).differentiable (by decide)) y
    exact (hc.hasDerivAt.const_mul c).deriv
  have hd2 : deriv (deriv (fun y ↦ c * (Real.cosh (lam * y))⁻¹ ^ 2)) x =
      c * deriv (deriv (fun z ↦ (Real.cosh (lam * z)) ^ (-2 : ℝ))) x := by
    rw [hd1]
    have hc := ((contDiff_cosh_rpow lam (-2)).of_le le_top :
      ContDiff ℝ 2 _).differentiable_deriv_two x
    exact (hc.hasDerivAt.const_mul c).deriv
  rw [hd2, secondDeriv_cosh_rpow lam (-2) x]
  have hm2 : (Real.cosh (lam * x)) ^ (-2 : ℝ) = ((Real.cosh (lam * x))⁻¹) ^ 2 := by
    rw [Real.rpow_neg (Real.cosh_pos _).le]; norm_num
  have hm4 : (Real.cosh (lam * x)) ^ (-2 - 2 : ℝ) = ((Real.cosh (lam * x))⁻¹) ^ 4 := by
    rw [show (-2 - 2 : ℝ) = -(4 : ℝ) by norm_num, Real.rpow_neg (Real.cosh_pos _).le]
    norm_cast; simp [inv_pow]
  rw [hm2, hm4]; ring

private lemma secondDeriv_const_mul_inv_cosh_cube (lam c x : ℝ) :
    deriv (deriv (fun y ↦ c * (Real.cosh (lam * y))⁻¹ ^ 3)) x =
      c * lam ^ 2 * (9 * ((Real.cosh (lam * x))⁻¹) ^ 3 - 12 * ((Real.cosh (lam * x))⁻¹) ^ 5) := by
  have hinv_pt (y : ℝ) : (Real.cosh (lam * y))⁻¹ ^ 3 = (Real.cosh (lam * y)) ^ (-3 : ℝ) := by
    rw [Real.rpow_neg (Real.cosh_pos _).le]; norm_num
  have hd1 : deriv (fun y ↦ c * (Real.cosh (lam * y))⁻¹ ^ 3) =
      fun y ↦ c * deriv (fun z ↦ (Real.cosh (lam * z)) ^ (-3 : ℝ)) y := by
    ext y
    simp_rw [hinv_pt]
    have hc := ((contDiff_cosh_rpow lam (-3)).differentiable (by decide)) y
    exact (hc.hasDerivAt.const_mul c).deriv
  have hd2 : deriv (deriv (fun y ↦ c * (Real.cosh (lam * y))⁻¹ ^ 3)) x =
      c * deriv (deriv (fun z ↦ (Real.cosh (lam * z)) ^ (-3 : ℝ))) x := by
    rw [hd1]
    have hc := ((contDiff_cosh_rpow lam (-3)).of_le le_top :
      ContDiff ℝ 2 _).differentiable_deriv_two x
    exact (hc.hasDerivAt.const_mul c).deriv
  rw [hd2, secondDeriv_cosh_rpow lam (-3) x]
  have hm3 : (Real.cosh (lam * x)) ^ (-3 : ℝ) = ((Real.cosh (lam * x))⁻¹) ^ 3 := by
    rw [Real.rpow_neg (Real.cosh_pos _).le]; norm_num
  have hm5 : (Real.cosh (lam * x)) ^ (-3 - 2 : ℝ) = ((Real.cosh (lam * x))⁻¹) ^ 5 := by
    rw [show (-3 - 2 : ℝ) = -(5 : ℝ) by norm_num, Real.rpow_neg (Real.cosh_pos _).le]
    norm_cast; simp [inv_pow]
  rw [hm3, hm5]; ring

/-- Exact algebraic cancellation of all `O(\lambda)`, `O(\lambda^2)`, and `O(\lambda^3)` terms
in the PDE residual of `genericDressedOscillon a₃ a₄ (stationaryQBall lam)`. -/
private theorem genericDressedOscillon_stationaryQBall_residual_eq {a₃ a₄ : ℝ}
    (hα : 0 < genericAlpha a₃ a₄) {lam : ℝ} (hlam : |lam| ≤ 1) (p : ℝ × ℝ)
    (φ : ℝ × ℝ → ℝ) (hφ : φ = genericDressedOscillon a₃ a₄ (stationaryQBall lam))
    (κ w s : ℝ) (hκ : κ = genericQBallScale a₃ a₄) (hw : w = Real.sqrt (1 - lam ^ 2))
    (hs : s = (Real.cosh (lam * p.1))⁻¹)
    (f2 f0 f3 : ℝ → ℝ)
    (hf2 : f2 = fun x ↦ -(2 * a₃ / (3 * κ ^ 2)) * lam ^ 2 * (Real.cosh (lam * x))⁻¹ ^ 2)
    (hf0 : f0 = fun x ↦ (2 * a₃ / κ ^ 2) * lam ^ 2 * (Real.cosh (lam * x))⁻¹ ^ 2)
    (hf3 : f3 = fun x ↦
      2 * ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * lam ^ 3 * (Real.cosh (lam * x))⁻¹ ^ 3)
    (c c2 c3 g1 g2 g3 : ℝ)
    (hc : c = Real.cos (w * p.2)) (hc2 : c2 = Real.cos (2 * w * p.2))
    (hc3 : c3 = Real.cos (3 * w * p.2))
    (hg1 : g1 = 2 * κ⁻¹ * lam * s * c)
    (hg2 : g2 = -(2 * a₃ / (3 * κ ^ 2)) * lam ^ 2 * s ^ 2 * c2 + (2 * a₃ / κ ^ 2) * lam ^ 2 * s ^ 2)
    (hg3 : g3 = 2 * ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * lam ^ 3 * s ^ 3 * c3) :
    kleinGordonOp φ p - a₃ * (φ p) ^ 2 - a₄ * (φ p) ^ 3 =
      4 * lam ^ 2 * f2 p.1 * c2 - deriv (deriv f2) p.1 * c2 - deriv (deriv f0) p.1 +
      9 * lam ^ 2 * f3 p.1 * c3 - deriv (deriv f3) p.1 * c3 -
      a₃ * (g2 ^ 2 + 2 * (g1 + g2) * g3 + g3 ^ 2) -
      a₄ * (3 * g1 ^ 2 * (g2 + g3) + 3 * g1 * (g2 + g3) ^ 2 + (g2 + g3) ^ 3) := by
  have hκpos : 0 < κ := by
    rw [hκ]
    have : 0 < 5 / 3 * a₃ ^ 2 + 3 / 2 * a₄ := by
      have : 5 / 3 * a₃ ^ 2 + 3 / 2 * a₄ = genericAlpha a₃ a₄ / 2 := by
        rw [genericAlpha_def]; ring
      linarith
    exact Real.sqrt_pos.mpr this
  have hκ2 : κ ^ 2 = genericAlpha a₃ a₄ / 2 := hκ ▸ genericQBallScale_sq hα.le
  let f1 : ℝ → ℝ := fun x ↦ 2 * κ⁻¹ * lam * (Real.cosh (lam * x))⁻¹
  have hf1_cont : ContDiff ℝ 2 f1 :=
    (contDiff_const.mul (contDiff_inv_cosh_mul lam)).of_le (by simp)
  have hf2_cont : ContDiff ℝ 2 f2 := by
    rw [hf2]; exact (contDiff_const.mul ((contDiff_inv_cosh_mul lam).pow 2)).of_le (by simp)
  have hf0_cont : ContDiff ℝ 2 f0 := by
    rw [hf0]; exact (contDiff_const.mul ((contDiff_inv_cosh_mul lam).pow 2)).of_le (by simp)
  have hf3_cont : ContDiff ℝ 2 f3 := by
    rw [hf3]; exact (contDiff_const.mul ((contDiff_inv_cosh_mul lam).pow 3)).of_le (by simp)
  have hφ_eq : φ = fun q : ℝ × ℝ ↦
      f1 q.1 * Real.cos (w * q.2) + f2 q.1 * Real.cos (2 * w * q.2) +
        f0 q.1 * Real.cos (0 * q.2) + f3 q.1 * Real.cos (3 * w * q.2) := by
    ext q
    simp only [hφ, genericDressedOscillon_stationaryQBall, f1, hf2, hf0, hf3, zero_mul,
      Real.cos_zero, mul_one]
    rw [← hκ, ← hw]
    ring
  have hkg1 : kleinGordonOp (fun q : ℝ × ℝ ↦ f1 q.1 * Real.cos (w * q.2)) p =
      ((1 - w ^ 2) * f1 p.1 - deriv (deriv f1) p.1) * Real.cos (w * p.2) :=
    kleinGordonOp_real_mul_cos_time hf1_cont w p
  have hkg2 : kleinGordonOp (fun q : ℝ × ℝ ↦ f2 q.1 * Real.cos (2 * w * q.2)) p =
      ((1 - (2 * w) ^ 2) * f2 p.1 - deriv (deriv f2) p.1) * Real.cos (2 * w * p.2) :=
    kleinGordonOp_real_mul_cos_time hf2_cont (2 * w) p
  have hkg0 : kleinGordonOp (fun q : ℝ × ℝ ↦ f0 q.1 * Real.cos (0 * q.2)) p =
      ((1 - 0 ^ 2) * f0 p.1 - deriv (deriv f0) p.1) * Real.cos (0 * p.2) :=
    kleinGordonOp_real_mul_cos_time hf0_cont 0 p
  have hkg3 : kleinGordonOp (fun q : ℝ × ℝ ↦ f3 q.1 * Real.cos (3 * w * q.2)) p =
      ((1 - (3 * w) ^ 2) * f3 p.1 - deriv (deriv f3) p.1) * Real.cos (3 * w * p.2) :=
    kleinGordonOp_real_mul_cos_time hf3_cont (3 * w) p
  have hω2 : 1 - w ^ 2 = lam ^ 2 := by
    have hnn : 0 ≤ 1 - lam ^ 2 := by
      have := (sq_le_one_iff_abs_le_one lam).mpr hlam
      linarith
    rw [hw, Real.sq_sqrt hnn]; ring
  have hdd1 : deriv (deriv f1) p.1 = 2 * κ⁻¹ * lam ^ 3 * s - 4 * κ⁻¹ * lam ^ 3 * s ^ 3 := by
    have h1 : deriv f1 = fun x ↦ (2 * κ⁻¹ * lam) * deriv (fun y ↦ (Real.cosh (lam * y))⁻¹) x := by
      ext x
      have hc := ((contDiff_inv_cosh_mul lam).differentiable (by decide)) x
      exact (hc.hasDerivAt.const_mul (2 * κ⁻¹ * lam)).deriv
    have h2 : deriv (deriv f1) p.1 =
        (2 * κ⁻¹ * lam) * deriv (deriv (fun y ↦ (Real.cosh (lam * y))⁻¹)) p.1 := by
      rw [h1]
      have hc := ((contDiff_inv_cosh_mul lam).of_le le_top :
        ContDiff ℝ 2 _).differentiable_deriv_two p.1
      exact (hc.hasDerivAt.const_mul (2 * κ⁻¹ * lam)).deriv
    rw [h2, secondDeriv_inv_cosh_mul, ← hs]; ring
  have hdd2 : deriv (deriv f2) p.1 =
      -(2 * a₃ / (3 * κ ^ 2)) * lam ^ 2 * lam ^ 2 * (4 * s ^ 2 - 6 * s ^ 4) := by
    rw [hf2, secondDeriv_const_mul_inv_cosh_sq, ← hs]
  have hdd0 : deriv (deriv f0) p.1 =
      (2 * a₃ / κ ^ 2) * lam ^ 2 * lam ^ 2 * (4 * s ^ 2 - 6 * s ^ 4) := by
    rw [hf0, secondDeriv_const_mul_inv_cosh_sq, ← hs]
  have hdd3 : deriv (deriv f3) p.1 =
      2 * ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * lam ^ 3 * lam ^ 2 * (9 * s ^ 3 - 12 * s ^ 5) := by
    rw [hf3, secondDeriv_const_mul_inv_cosh_cube, ← hs]
  have hc_cos : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Real.cos (0 * q.2)) :=
    (Real.contDiff_cos (n := 2)).comp (contDiff_const.mul contDiff_snd)
  have hcont1 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ f1 q.1 * Real.cos (w * q.2)) :=
    (hf1_cont.comp contDiff_fst).mul
      ((Real.contDiff_cos (n := 2)).comp (contDiff_const.mul contDiff_snd))
  have hcont2 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ f2 q.1 * Real.cos (2 * w * q.2)) :=
    (hf2_cont.comp contDiff_fst).mul
      ((Real.contDiff_cos (n := 2)).comp (contDiff_const.mul contDiff_snd))
  have hcont0 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ f0 q.1 * Real.cos (0 * q.2)) :=
    (hf0_cont.comp contDiff_fst).mul hc_cos
  have hcont3 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ f3 q.1 * Real.cos (3 * w * q.2)) :=
    (hf3_cont.comp contDiff_fst).mul
      ((Real.contDiff_cos (n := 2)).comp (contDiff_const.mul contDiff_snd))
  have hkg_sum : kleinGordonOp φ p =
      kleinGordonOp (fun q ↦ f1 q.1 * Real.cos (w * q.2)) p +
      kleinGordonOp (fun q ↦ f2 q.1 * Real.cos (2 * w * q.2)) p +
      kleinGordonOp (fun q ↦ f0 q.1 * Real.cos (0 * q.2)) p +
      kleinGordonOp (fun q ↦ f3 q.1 * Real.cos (3 * w * q.2)) p := by
    rw [hφ_eq, kleinGordonOp_add ((hcont1.add hcont2).add hcont0) hcont3 p,
      kleinGordonOp_add (hcont1.add hcont2) hcont0 p, kleinGordonOp_add hcont1 hcont2 p]
  have hcos2 : Real.cos (2 * (w * p.2)) = 2 * Real.cos (w * p.2) ^ 2 - 1 :=
    Real.cos_two_mul (w * p.2)
  have hcos3 : Real.cos (3 * (w * p.2)) = 4 * Real.cos (w * p.2) ^ 3 - 3 * Real.cos (w * p.2) :=
    Real.cos_three_mul (w * p.2)
  have hκ_id : 3 * a₄ / (2 * κ ^ 3) + 5 * a₃ ^ 2 / (3 * κ ^ 3) = κ⁻¹ := by
    have ha : (10 / 3 * a₃ ^ 2 + 3 * a₄) = 2 * κ ^ 2 := by
      have : genericAlpha a₃ a₄ = 2 * κ ^ 2 := by linarith [hκ2]
      rwa [genericAlpha_def] at this
    field_simp [hκpos.ne']
    nlinarith only [ha]
  have hc2_id : c2 = 2 * c ^ 2 - 1 := by
    rw [hc2, hc, show 2 * w * p.2 = 2 * (w * p.2) by ring]
    exact hcos2
  have hc3_id : c3 = 4 * c ^ 3 - 3 * c := by
    rw [hc3, hc, show 3 * w * p.2 = 3 * (w * p.2) by ring]
    exact hcos3
  have hφp : φ p = (2 * κ⁻¹ * lam * s) * c - (2 * a₃ / (3 * κ ^ 2) * lam ^ 2 * s ^ 2) * c2 +
      (2 * a₃ / κ ^ 2 * lam ^ 2 * s ^ 2) +
      (2 * ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * lam ^ 3 * s ^ 3) * c3 := by
    rw [hφ_eq, hf2, hf0, hf3, hc, hc2, hc3]
    dsimp only [f1]
    rw [← hs]
    simp only [zero_mul, Real.cos_zero, mul_one]
    ring
  have hlead3 : 4 * κ⁻¹ * lam ^ 3 * s ^ 3 * c -
      a₃ * (2 * (2 * κ⁻¹ * lam * s * c) *
        (-(2 * a₃ / (3 * κ ^ 2) * lam ^ 2 * s ^ 2 * (2 * c ^ 2 - 1)) +
          2 * a₃ / κ ^ 2 * lam ^ 2 * s ^ 2)) -
      a₄ * (2 * κ⁻¹ * lam * s * c) ^ 3 -
      8 * (2 * ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * lam ^ 3 * s ^ 3) * (4 * c ^ 3 - 3 * c) = 0 := by
    have ha : 10 * a₃ ^ 2 + 9 * a₄ = 6 * κ ^ 2 := by
      have := hκ2; rw [genericAlpha_def] at this; linarith
    calc
      4 * κ⁻¹ * lam ^ 3 * s ^ 3 * c -
          a₃ * (2 * (2 * κ⁻¹ * lam * s * c) *
            (-(2 * a₃ / (3 * κ ^ 2) * lam ^ 2 * s ^ 2 * (2 * c ^ 2 - 1)) +
              2 * a₃ / κ ^ 2 * lam ^ 2 * s ^ 2)) -
          a₄ * (2 * κ⁻¹ * lam * s * c) ^ 3 -
          8 * (2 * ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * lam ^ 3 * s ^ 3) * (4 * c ^ 3 - 3 * c)
        = (lam ^ 3 * s ^ 3 / κ ^ 3) *
            (c * (4 * κ ^ 2 - 32 / 3 * a₃ ^ 2 + 4 * a₃ ^ 2 - 6 * a₄) +
              c ^ 3 * (16 / 3 * a₃ ^ 2 - 8 * a₄ - 64 * (a₃ ^ 2 / 12 - a₄ / 8))) := by
          field_simp [hκpos.ne']; ring
      _ = (lam ^ 3 * s ^ 3 / κ ^ 3) * (c * 0 + c ^ 3 * 0) := by
          have hc1 : 4 * κ ^ 2 - 32 / 3 * a₃ ^ 2 + 4 * a₃ ^ 2 - 6 * a₄ = 0 := by linarith
          rw [hc1]
          ring_nf
      _ = 0 := by ring
  have hlead2 : (1 - (2 : ℝ) ^ 2) * (-(2 * a₃ / (3 * κ ^ 2)) * lam ^ 2 * s ^ 2) * c2 +
      (2 * a₃ / κ ^ 2) * lam ^ 2 * s ^ 2 -
      a₃ * (2 * κ⁻¹ * lam * s * c) ^ 2 = 0 := by
    rw [hc2_id]
    field_simp [hκpos.ne']
    ring
  have hdeg_split : kleinGordonOp φ p - a₃ * (φ p) ^ 2 - a₄ * (φ p) ^ 3 =
      ((1 - w ^ 2) * f1 p.1 - deriv (deriv f1) p.1) * c +
      ((1 - 4 * w ^ 2) * f2 p.1 - deriv (deriv f2) p.1) * c2 +
      (f0 p.1 - deriv (deriv f0) p.1) +
      ((1 - 9 * w ^ 2) * f3 p.1 - deriv (deriv f3) p.1) * c3 -
      a₃ * (φ p) ^ 2 - a₄ * (φ p) ^ 3 := by
    rw [hkg_sum, hkg1, hkg2, hkg0, hkg3, ← hc, ← hc2, ← hc3]
    simp only [zero_mul, Real.cos_zero, mul_one, zero_pow two_ne_zero, sub_zero, one_mul]
    ring
  have hφ_g : φ p = g1 + g2 + g3 := by rw [hφp, hg1, hg2, hg3]; ring
  have hφ_g_sq : (φ p) ^ 2 = g1 ^ 2 + 2 * g1 * g2 + (g2 ^ 2 + 2 * (g1 + g2) * g3 + g3 ^ 2) := by
    rw [hφ_g]; ring
  have hφ_g_cu : (φ p) ^ 3 = g1 ^ 3 + (3 * g1 ^ 2 * (g2 + g3) +
      3 * g1 * (g2 + g3) ^ 2 + (g2 + g3) ^ 3) := by
    rw [hφ_g]; ring
  have hw2 : w ^ 2 = 1 - lam ^ 2 := by
    have hnn : 0 ≤ 1 - lam ^ 2 := by
      have := (sq_le_one_iff_abs_le_one lam).mpr hlam
      linarith
    rw [hw, Real.sq_sqrt hnn]
  have hlam2 : 1 - 4 * w ^ 2 = -3 + 4 * lam ^ 2 := by
    rw [hw2]; ring
  have hlam3 : 1 - 9 * w ^ 2 = -8 + 9 * lam ^ 2 := by
    rw [hw2]; ring
  have hf1_part : ((1 - w ^ 2) * f1 p.1 - deriv (deriv f1) p.1) * c =
      4 * κ⁻¹ * lam ^ 3 * s ^ 3 * c := by
    rw [hω2, hdd1]
    dsimp [f1]; rw [← hs]; ring
  have hf2_part : ((1 - 4 * w ^ 2) * f2 p.1 - deriv (deriv f2) p.1) * c2 =
      -3 * f2 p.1 * c2 + 4 * lam ^ 2 * f2 p.1 * c2 - deriv (deriv f2) p.1 * c2 := by
    rw [hlam2]; ring
  have hf3_part : ((1 - 9 * w ^ 2) * f3 p.1 - deriv (deriv f3) p.1) * c3 =
      -8 * f3 p.1 * c3 + 9 * lam ^ 2 * f3 p.1 * c3 - deriv (deriv f3) p.1 * c3 := by
    rw [hlam3]; ring
  have hcanc_all :
      4 * κ⁻¹ * lam ^ 3 * s ^ 3 * c - 3 * f2 p.1 * c2 + f0 p.1 - 8 * f3 p.1 * c3 -
        a₃ * (g1 ^ 2 + 2 * g1 * g2) - a₄ * g1 ^ 3 = 0 := by
    have hf2p : f2 p.1 = -(2 * a₃ / (3 * κ ^ 2)) * lam ^ 2 * s ^ 2 := by
      rw [hf2]; dsimp only; rw [← hs]
    have hf0p : f0 p.1 = (2 * a₃ / κ ^ 2) * lam ^ 2 * s ^ 2 := by
      rw [hf0]; dsimp only; rw [← hs]
    have hf3p : f3 p.1 = 2 * ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * lam ^ 3 * s ^ 3 := by
      rw [hf3]; dsimp only; rw [← hs]
    have h2' : -3 * f2 p.1 * c2 + f0 p.1 - a₃ * g1 ^ 2 = 0 := by
      rw [hf2p, hf0p, hg1]
      linear_combination hlead2
    have h3' : 4 * κ⁻¹ * lam ^ 3 * s ^ 3 * c - 8 * f3 p.1 * c3 -
        a₃ * (2 * g1 * g2) - a₄ * g1 ^ 3 = 0 := by
      rw [hf3p, hg1, hg2, hc3_id, hc2_id]
      linear_combination hlead3
    linear_combination h2' + h3'
  have hsub : kleinGordonOp φ p - a₃ * (φ p) ^ 2 - a₄ * (φ p) ^ 3 -
      (4 * lam ^ 2 * f2 p.1 * c2 - deriv (deriv f2) p.1 * c2 - deriv (deriv f0) p.1 +
        9 * lam ^ 2 * f3 p.1 * c3 - deriv (deriv f3) p.1 * c3 -
        a₃ * (g2 ^ 2 + 2 * (g1 + g2) * g3 + g3 ^ 2) -
        a₄ * (3 * g1 ^ 2 * (g2 + g3) + 3 * g1 * (g2 + g3) ^ 2 + (g2 + g3) ^ 3)) =
      4 * κ⁻¹ * lam ^ 3 * s ^ 3 * c - 3 * f2 p.1 * c2 + f0 p.1 - 8 * f3 p.1 * c3 -
        a₃ * (g1 ^ 2 + 2 * g1 * g2) - a₄ * g1 ^ 3 := by
    rw [hdeg_split, hf1_part, hf2_part, hf3_part, hφ_g_sq, hφ_g_cu]
    exact dressed_residual_algebra a₃ a₄ lam
      (deriv (deriv f2) p.1) (deriv (deriv f0) p.1) (deriv (deriv f3) p.1)
      (f2 p.1) (f0 p.1) (f3 p.1) g1 g2 g3 s c c2 c3 (κ⁻¹)
  exact sub_eq_zero.mp (hsub.trans hcanc_all)

/-- Uniform `O(\lambda^4)` PDE residual of `genericDressedOscillon a₃ a₄ (stationaryQBall lam)`:
every `O(\lambda)`, `O(\lambda^2)`, and `O(\lambda^3)` harmonic and spatial term cancels
identically once `\kappa^2 = \frac{5}{3}a_3^2 + \frac{3}{2}a_4`, leaving only `O(\lambda^4)`
spatial derivatives of `r^2, r^3` and higher-order cross terms uniformly on `ℝ × ℝ`. -/
theorem genericDressedOscillon_stationaryQBall_residual {a₃ a₄ : ℝ}
    (hα : 0 < genericAlpha a₃ a₄) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {lam : ℝ}, |lam| ≤ 1 → ∀ (p : ℝ × ℝ),
      let φ := genericDressedOscillon a₃ a₄ (stationaryQBall lam)
      |kleinGordonOp φ p - a₃ * (φ p) ^ 2 - a₄ * (φ p) ^ 3| ≤ C * |lam| ^ 4 := by
  set κ := genericQBallScale a₃ a₄
  have hκpos : 0 < κ := by
    have : 0 < 5 / 3 * a₃ ^ 2 + 3 / 2 * a₄ := by
      have : 5 / 3 * a₃ ^ 2 + 3 / 2 * a₄ = genericAlpha a₃ a₄ / 2 := by
        rw [genericAlpha_def]; ring
      linarith
    exact Real.sqrt_pos.mpr this
  let K1 := 2 * κ⁻¹
  let K2 := 8 * |a₃| / (3 * κ ^ 2)
  let K3 := 2 * |a₃ ^ 2 / 12 - a₄ / 8| / κ ^ 3
  let C : ℝ := 8 * |a₃| / (3 * κ ^ 2) + 20 * |a₃| / (3 * κ ^ 2) + 20 * |a₃| / κ ^ 2 +
    30 * K3 + |a₃| * (K2 ^ 2 + 2 * (K1 + K2) * K3 + K3 ^ 2) +
    |a₄| * (3 * K1 ^ 2 * (K2 + K3) + 3 * K1 * (K2 + K3) ^ 2 + (K2 + K3) ^ 3)
  refine ⟨C, by positivity, ?_⟩
  intro lam hlam p φ
  set w := Real.sqrt (1 - lam ^ 2)
  set s := (Real.cosh (lam * p.1))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.cosh_pos _)
  have hs_le : s ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  let f2 : ℝ → ℝ := fun x ↦ -(2 * a₃ / (3 * κ ^ 2)) * lam ^ 2 * (Real.cosh (lam * x))⁻¹ ^ 2
  let f0 : ℝ → ℝ := fun x ↦ (2 * a₃ / κ ^ 2) * lam ^ 2 * (Real.cosh (lam * x))⁻¹ ^ 2
  let f3 : ℝ → ℝ :=
    fun x ↦ 2 * ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * lam ^ 3 * (Real.cosh (lam * x))⁻¹ ^ 3
  let c := Real.cos (w * p.2)
  let c2 := Real.cos (2 * w * p.2)
  let c3 := Real.cos (3 * w * p.2)
  let g1 := 2 * κ⁻¹ * lam * s * c
  let g2 := -(2 * a₃ / (3 * κ ^ 2)) * lam ^ 2 * s ^ 2 * c2 + (2 * a₃ / κ ^ 2) * lam ^ 2 * s ^ 2
  let g3 := 2 * ((a₃ ^ 2 / 12 - a₄ / 8) / κ ^ 3) * lam ^ 3 * s ^ 3 * c3
  have hres_eq := genericDressedOscillon_stationaryQBall_residual_eq hα hlam p
    φ rfl κ w s rfl rfl rfl f2 f0 f3 rfl rfl rfl c c2 c3 g1 g2 g3 rfl rfl rfl rfl rfl rfl
  have hs_abs : |s| ≤ 1 := by rw [abs_of_pos hs_pos]; exact hs_le
  have hc_abs : |c| ≤ 1 := Real.abs_cos_le_one _
  have hc2_abs : |c2| ≤ 1 := Real.abs_cos_le_one _
  have hc3_abs : |c3| ≤ 1 := Real.abs_cos_le_one _
  have hlam1 : |lam| ≤ 1 := hlam
  have hlam_pow : ∀ k : ℕ, 4 ≤ k → |lam| ^ k ≤ |lam| ^ 4 := fun k hk ↦
    pow_le_pow_of_le_one (abs_nonneg lam) hlam1 hk
  have hg1 : |g1| ≤ K1 * |lam| := by
    dsimp [g1, K1]
    simp only [abs_mul, abs_inv, Nat.abs_ofNat, abs_of_pos hκpos]
    have hs' : |(Real.cosh (lam * p.1))⁻¹| ≤ 1 := hs_abs
    calc
      2 * κ⁻¹ * |lam| * |(Real.cosh (lam * p.1))⁻¹| * |c| ≤
          2 * κ⁻¹ * |lam| * 1 * 1 := by gcongr
      _ = 2 * κ⁻¹ * |lam| := by ring
  have hg2 : |g2| ≤ K2 * |lam| ^ 2 := by
    dsimp [g2, K2]
    have ha : |-(2 * a₃ / (3 * κ ^ 2)) * lam ^ 2 * s ^ 2 * c2| ≤
        (2 * |a₃| / (3 * κ ^ 2)) * |lam| ^ 2 := by
      simp only [abs_mul, abs_neg, abs_div, abs_pow, Nat.abs_ofNat, abs_of_pos hκpos]
      calc
        2 * |a₃| / (3 * κ ^ 2) * |lam| ^ 2 * |s| ^ 2 * |c2| ≤
            2 * |a₃| / (3 * κ ^ 2) * |lam| ^ 2 * 1 ^ 2 * 1 := by gcongr
        _ = (2 * |a₃| / (3 * κ ^ 2)) * |lam| ^ 2 := by ring
    have hb : |2 * a₃ / κ ^ 2 * lam ^ 2 * s ^ 2| ≤ (2 * |a₃| / κ ^ 2) * |lam| ^ 2 := by
      simp only [abs_mul, abs_div, abs_pow, Nat.abs_ofNat, abs_of_pos hκpos]
      calc
        2 * |a₃| / κ ^ 2 * |lam| ^ 2 * |s| ^ 2 ≤ 2 * |a₃| / κ ^ 2 * |lam| ^ 2 * 1 ^ 2 := by
          gcongr
        _ = (2 * |a₃| / κ ^ 2) * |lam| ^ 2 := by ring
    have htr := abs_add_le
      (-(2 * a₃ / (3 * κ ^ 2)) * lam ^ 2 * s ^ 2 * c2)
      (2 * a₃ / κ ^ 2 * lam ^ 2 * s ^ 2)
    calc
      |-(2 * a₃ / (3 * κ ^ 2)) * lam ^ 2 * s ^ 2 * c2 + 2 * a₃ / κ ^ 2 * lam ^ 2 * s ^ 2|
        ≤ (2 * |a₃| / (3 * κ ^ 2)) * |lam| ^ 2 + (2 * |a₃| / κ ^ 2) * |lam| ^ 2 := by
          exact htr.trans (add_le_add ha hb)
      _ = 8 * |a₃| / (3 * κ ^ 2) * |lam| ^ 2 := by ring
  have hg3 : |g3| ≤ K3 * |lam| ^ 3 := by
    dsimp [g3, K3]
    simp only [abs_mul, abs_div, abs_pow, Nat.abs_ofNat, abs_of_pos hκpos]
    calc
      2 * (|a₃ ^ 2 / 12 - a₄ / 8| / κ ^ 3) * |lam| ^ 3 * |s| ^ 3 * |c3| ≤
          2 * (|a₃ ^ 2 / 12 - a₄ / 8| / κ ^ 3) * |lam| ^ 3 * 1 ^ 3 * 1 := by gcongr
      _ = 2 * |a₃ ^ 2 / 12 - a₄ / 8| / κ ^ 3 * |lam| ^ 3 := by ring
  have hg23 : |g2 + g3| ≤ (K2 + K3) * |lam| ^ 2 := by
    have h32 : |lam| ^ 3 ≤ |lam| ^ 2 :=
      pow_le_pow_of_le_one (abs_nonneg lam) hlam1 (by norm_num)
    have hK3 : 0 ≤ K3 := by positivity
    have := (abs_add_le g2 g3).trans (add_le_add hg2 hg3)
    calc
      |g2 + g3| ≤ K2 * |lam| ^ 2 + K3 * |lam| ^ 3 := this
      _ ≤ K2 * |lam| ^ 2 + K3 * |lam| ^ 2 := by gcongr
      _ = (K2 + K3) * |lam| ^ 2 := by ring
  have hp1 : |4 * lam ^ 2 * f2 p.1 * c2| ≤ (8 * |a₃| / (3 * κ ^ 2)) * |lam| ^ 4 := by
    dsimp [f2]
    simp only [abs_mul, abs_neg, abs_div, abs_pow, Nat.abs_ofNat, abs_of_pos hκpos]
    have hs' : |(Real.cosh (lam * p.1))⁻¹| ≤ 1 := hs_abs
    calc
      4 * |lam| ^ 2 * (2 * |a₃| / (3 * κ ^ 2) * |lam| ^ 2 * |(Real.cosh (lam * p.1))⁻¹| ^ 2) *
          |c2| ≤
          4 * |lam| ^ 2 * (2 * |a₃| / (3 * κ ^ 2) * |lam| ^ 2 * 1 ^ 2) * 1 := by gcongr
      _ = (8 * |a₃| / (3 * κ ^ 2)) * |lam| ^ 4 := by ring
  have hp2 : |deriv (deriv f2) p.1 * c2| ≤ (20 * |a₃| / (3 * κ ^ 2)) * |lam| ^ 4 := by
    rw [abs_mul]
    have hdf : |deriv (deriv f2) p.1| ≤ (20 * |a₃| / (3 * κ ^ 2)) * |lam| ^ 4 := by
      dsimp [f2]
      rw [secondDeriv_const_mul_inv_cosh_sq]
      simp only [abs_mul, abs_neg, abs_div, abs_pow, Nat.abs_ofNat, abs_of_pos hκpos]
      have h46 : |4 * (Real.cosh (lam * p.1))⁻¹ ^ 2 - 6 * (Real.cosh (lam * p.1))⁻¹ ^ 4| ≤ 10 := by
        have htri := abs_sub (4 * s ^ 2) (6 * s ^ 4)
        simp only [abs_mul, abs_pow, Nat.abs_ofNat] at htri
        have hs2 : |s| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg s) hs_abs
        have hs4 : |s| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg s) hs_abs
        change |4 * s ^ 2 - 6 * s ^ 4| ≤ 10
        linarith only [htri, hs2, hs4]
      calc
        2 * |a₃| / (3 * κ ^ 2) * |lam| ^ 2 * |lam| ^ 2 *
            |4 * (Real.cosh (lam * p.1))⁻¹ ^ 2 - 6 * (Real.cosh (lam * p.1))⁻¹ ^ 4| ≤
            2 * |a₃| / (3 * κ ^ 2) * |lam| ^ 2 * |lam| ^ 2 * 10 := by gcongr
        _ = (20 * |a₃| / (3 * κ ^ 2)) * |lam| ^ 4 := by ring
    calc
      |deriv (deriv f2) p.1| * |c2| ≤ (20 * |a₃| / (3 * κ ^ 2)) * |lam| ^ 4 * 1 := by gcongr
      _ = (20 * |a₃| / (3 * κ ^ 2)) * |lam| ^ 4 := mul_one _
  have hp0 : |deriv (deriv f0) p.1| ≤ (20 * |a₃| / κ ^ 2) * |lam| ^ 4 := by
    dsimp [f0]
    rw [secondDeriv_const_mul_inv_cosh_sq]
    simp only [abs_mul, abs_div, abs_pow, Nat.abs_ofNat, abs_of_pos hκpos]
    have h46 : |4 * (Real.cosh (lam * p.1))⁻¹ ^ 2 - 6 * (Real.cosh (lam * p.1))⁻¹ ^ 4| ≤ 10 := by
      have htri := abs_sub (4 * s ^ 2) (6 * s ^ 4)
      simp only [abs_mul, abs_pow, Nat.abs_ofNat] at htri
      have hs2 : |s| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg s) hs_abs
      have hs4 : |s| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg s) hs_abs
      change |4 * s ^ 2 - 6 * s ^ 4| ≤ 10
      linarith only [htri, hs2, hs4]
    calc
      2 * |a₃| / κ ^ 2 * |lam| ^ 2 * |lam| ^ 2 *
          |4 * (Real.cosh (lam * p.1))⁻¹ ^ 2 - 6 * (Real.cosh (lam * p.1))⁻¹ ^ 4| ≤
          2 * |a₃| / κ ^ 2 * |lam| ^ 2 * |lam| ^ 2 * 10 := by gcongr
      _ = (20 * |a₃| / κ ^ 2) * |lam| ^ 4 := by ring
  have hp3 : |9 * lam ^ 2 * f3 p.1 * c3| ≤ 9 * K3 * |lam| ^ 4 := by
    have h54 : |lam| ^ 5 ≤ |lam| ^ 4 := hlam_pow 5 (by norm_num)
    dsimp [f3]
    simp only [abs_mul, abs_div, abs_pow, Nat.abs_ofNat, abs_of_pos hκpos]
    have hs' : |(Real.cosh (lam * p.1))⁻¹| ≤ 1 := hs_abs
    calc
      9 * |lam| ^ 2 *
          (2 * (|a₃ ^ 2 / 12 - a₄ / 8| / κ ^ 3) * |lam| ^ 3 * |(Real.cosh (lam * p.1))⁻¹| ^ 3) *
          |c3| ≤
          9 * |lam| ^ 2 * (2 * (|a₃ ^ 2 / 12 - a₄ / 8| / κ ^ 3) * |lam| ^ 3 * 1 ^ 3) * 1 := by
        gcongr
      _ = 9 * K3 * |lam| ^ 5 := by dsimp [K3]; ring
      _ ≤ 9 * K3 * |lam| ^ 4 := by gcongr
  have hpd3 : |deriv (deriv f3) p.1 * c3| ≤ 21 * K3 * |lam| ^ 4 := by
    have h54 : |lam| ^ 5 ≤ |lam| ^ 4 := hlam_pow 5 (by norm_num)
    rw [abs_mul]
    have hdf : |deriv (deriv f3) p.1| ≤ 21 * K3 * |lam| ^ 4 := by
      dsimp [f3]
      rw [secondDeriv_const_mul_inv_cosh_cube]
      simp only [abs_mul, abs_div, abs_pow, Nat.abs_ofNat, abs_of_pos hκpos]
      have h912 :
          |9 * (Real.cosh (lam * p.1))⁻¹ ^ 3 - 12 * (Real.cosh (lam * p.1))⁻¹ ^ 5| ≤ 21 := by
        have htri := abs_sub (9 * s ^ 3) (12 * s ^ 5)
        simp only [abs_mul, abs_pow, Nat.abs_ofNat] at htri
        have hs3 : |s| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg s) hs_abs
        have hs5 : |s| ^ 5 ≤ 1 := pow_le_one₀ (abs_nonneg s) hs_abs
        change |9 * s ^ 3 - 12 * s ^ 5| ≤ 21
        linarith only [htri, hs3, hs5]
      calc
        2 * (|a₃ ^ 2 / 12 - a₄ / 8| / κ ^ 3) * |lam| ^ 3 * |lam| ^ 2 *
            |9 * (Real.cosh (lam * p.1))⁻¹ ^ 3 - 12 * (Real.cosh (lam * p.1))⁻¹ ^ 5| ≤
            2 * (|a₃ ^ 2 / 12 - a₄ / 8| / κ ^ 3) * |lam| ^ 3 * |lam| ^ 2 * 21 := by gcongr
        _ = 21 * K3 * |lam| ^ 5 := by dsimp [K3]; ring
        _ ≤ 21 * K3 * |lam| ^ 4 := by gcongr
    calc
      |deriv (deriv f3) p.1| * |c3| ≤ 21 * K3 * |lam| ^ 4 * 1 := by gcongr
      _ = 21 * K3 * |lam| ^ 4 := mul_one _
  have hq3 : |a₃ * (g2 ^ 2 + 2 * (g1 + g2) * g3 + g3 ^ 2)| ≤
      |a₃| * (K2 ^ 2 + 2 * (K1 + K2) * K3 + K3 ^ 2) * |lam| ^ 4 := by
    rw [abs_mul]
    have hK1 : 0 ≤ K1 := by positivity
    have hK2 : 0 ≤ K2 := by positivity
    have hK3 : 0 ≤ K3 := by positivity
    have hpow2 : |g2| ^ 2 ≤ K2 ^ 2 * |lam| ^ 4 := by
      calc |g2| ^ 2 ≤ (K2 * |lam| ^ 2) ^ 2 := by gcongr
      _ = K2 ^ 2 * |lam| ^ 4 := by ring
    have hpow3 : |g3| ^ 2 ≤ K3 ^ 2 * |lam| ^ 4 := by
      have h64 : |lam| ^ 6 ≤ |lam| ^ 4 := hlam_pow 6 (by norm_num)
      calc |g3| ^ 2 ≤ (K3 * |lam| ^ 3) ^ 2 := by gcongr
      _ = K3 ^ 2 * |lam| ^ 6 := by ring
      _ ≤ K3 ^ 2 * |lam| ^ 4 := by gcongr
    have hcross : |2 * (g1 + g2) * g3| ≤ 2 * (K1 + K2) * K3 * |lam| ^ 4 := by
      have hg12 : |g1 + g2| ≤ (K1 + K2) * |lam| := by
        have h21 : |lam| ^ 2 ≤ |lam| := by nlinarith only [hlam1, abs_nonneg lam]
        have := (abs_add_le g1 g2).trans (add_le_add hg1 hg2)
        calc
          |g1 + g2| ≤ K1 * |lam| + K2 * |lam| ^ 2 := this
          _ ≤ K1 * |lam| + K2 * |lam| := by gcongr
          _ = (K1 + K2) * |lam| := by ring
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      calc
        2 * |g1 + g2| * |g3| ≤ 2 * ((K1 + K2) * |lam|) * (K3 * |lam| ^ 3) := by gcongr
        _ = 2 * (K1 + K2) * K3 * |lam| ^ 4 := by ring
    have hsum := (abs_add_le (g2 ^ 2 + 2 * (g1 + g2) * g3) (g3 ^ 2)).trans
      (add_le_add ((abs_add_le (g2 ^ 2) (2 * (g1 + g2) * g3)).trans
        (add_le_add (by simpa [abs_pow] using hpow2) hcross)) (by simpa [abs_pow] using hpow3))
    calc
      |a₃| * |g2 ^ 2 + 2 * (g1 + g2) * g3 + g3 ^ 2| ≤
          |a₃| * (K2 ^ 2 * |lam| ^ 4 + 2 * (K1 + K2) * K3 * |lam| ^ 4 + K3 ^ 2 * |lam| ^ 4) := by
        gcongr
      _ = |a₃| * (K2 ^ 2 + 2 * (K1 + K2) * K3 + K3 ^ 2) * |lam| ^ 4 := by ring
  have hq4 : |a₄ * (3 * g1 ^ 2 * (g2 + g3) + 3 * g1 * (g2 + g3) ^ 2 + (g2 + g3) ^ 3)| ≤
      |a₄| * (3 * K1 ^ 2 * (K2 + K3) + 3 * K1 * (K2 + K3) ^ 2 + (K2 + K3) ^ 3) * |lam| ^ 4 := by
    rw [abs_mul]
    have hK1 : 0 ≤ K1 := by positivity
    have hK2 : 0 ≤ K2 := by positivity
    have hK3 : 0 ≤ K3 := by positivity
    have ht1 : |3 * g1 ^ 2 * (g2 + g3)| ≤ 3 * K1 ^ 2 * (K2 + K3) * |lam| ^ 4 := by
      rw [abs_mul, abs_mul, abs_pow, show |(3 : ℝ)| = 3 by norm_num]
      calc
        3 * |g1| ^ 2 * |g2 + g3| ≤ 3 * (K1 * |lam|) ^ 2 * ((K2 + K3) * |lam| ^ 2) := by
          gcongr
        _ = 3 * K1 ^ 2 * (K2 + K3) * |lam| ^ 4 := by ring
    have ht2 : |3 * g1 * (g2 + g3) ^ 2| ≤ 3 * K1 * (K2 + K3) ^ 2 * |lam| ^ 4 := by
      have h54 : |lam| ^ 5 ≤ |lam| ^ 4 := hlam_pow 5 (by norm_num)
      rw [abs_mul, abs_mul, abs_pow, show |(3 : ℝ)| = 3 by norm_num]
      calc
        3 * |g1| * |g2 + g3| ^ 2 ≤ 3 * (K1 * |lam|) * ((K2 + K3) * |lam| ^ 2) ^ 2 := by
          gcongr
        _ = 3 * K1 * (K2 + K3) ^ 2 * |lam| ^ 5 := by ring
        _ ≤ 3 * K1 * (K2 + K3) ^ 2 * |lam| ^ 4 := by gcongr
    have ht3 : |(g2 + g3) ^ 3| ≤ (K2 + K3) ^ 3 * |lam| ^ 4 := by
      have h64 : |lam| ^ 6 ≤ |lam| ^ 4 := hlam_pow 6 (by norm_num)
      rw [abs_pow]
      calc
        |g2 + g3| ^ 3 ≤ ((K2 + K3) * |lam| ^ 2) ^ 3 := by gcongr
        _ = (K2 + K3) ^ 3 * |lam| ^ 6 := by ring
        _ ≤ (K2 + K3) ^ 3 * |lam| ^ 4 := by gcongr
    have hsum :=
      (abs_add_le (3 * g1 ^ 2 * (g2 + g3) + 3 * g1 * (g2 + g3) ^ 2) ((g2 + g3) ^ 3)).trans
        (add_le_add ((abs_add_le (3 * g1 ^ 2 * (g2 + g3)) (3 * g1 * (g2 + g3) ^ 2)).trans
          (add_le_add ht1 ht2)) ht3)
    calc
      |a₄| * |3 * g1 ^ 2 * (g2 + g3) + 3 * g1 * (g2 + g3) ^ 2 + (g2 + g3) ^ 3| ≤
          |a₄| * (3 * K1 ^ 2 * (K2 + K3) * |lam| ^ 4 + 3 * K1 * (K2 + K3) ^ 2 * |lam| ^ 4 +
            (K2 + K3) ^ 3 * |lam| ^ 4) := by gcongr
      _ = |a₄| * (3 * K1 ^ 2 * (K2 + K3) + 3 * K1 * (K2 + K3) ^ 2 + (K2 + K3) ^ 3) * |lam| ^ 4 := by
          ring
  rw [hres_eq]
  have htri1 := abs_sub (4 * lam ^ 2 * f2 p.1 * c2 - deriv (deriv f2) p.1 * c2 -
      deriv (deriv f0) p.1 + 9 * lam ^ 2 * f3 p.1 * c3 - deriv (deriv f3) p.1 * c3 -
      a₃ * (g2 ^ 2 + 2 * (g1 + g2) * g3 + g3 ^ 2))
    (a₄ * (3 * g1 ^ 2 * (g2 + g3) + 3 * g1 * (g2 + g3) ^ 2 + (g2 + g3) ^ 3))
  have htri2 := abs_sub (4 * lam ^ 2 * f2 p.1 * c2 - deriv (deriv f2) p.1 * c2 -
      deriv (deriv f0) p.1 + 9 * lam ^ 2 * f3 p.1 * c3 - deriv (deriv f3) p.1 * c3)
    (a₃ * (g2 ^ 2 + 2 * (g1 + g2) * g3 + g3 ^ 2))
  have htri3 := abs_sub (4 * lam ^ 2 * f2 p.1 * c2 - deriv (deriv f2) p.1 * c2 -
      deriv (deriv f0) p.1 + 9 * lam ^ 2 * f3 p.1 * c3)
    (deriv (deriv f3) p.1 * c3)
  have htri4 := abs_add_le (4 * lam ^ 2 * f2 p.1 * c2 - deriv (deriv f2) p.1 * c2 -
      deriv (deriv f0) p.1)
    (9 * lam ^ 2 * f3 p.1 * c3)
  have htri5 := abs_sub (4 * lam ^ 2 * f2 p.1 * c2 - deriv (deriv f2) p.1 * c2)
    (deriv (deriv f0) p.1)
  have htri6 := abs_sub (4 * lam ^ 2 * f2 p.1 * c2) (deriv (deriv f2) p.1 * c2)
  have htot := htri1.trans (add_le_add (htri2.trans (add_le_add (htri3.trans (add_le_add
    (htri4.trans (add_le_add (htri5.trans (add_le_add htri6 le_rfl)) le_rfl)) le_rfl)) le_rfl))
    le_rfl)
  calc
    |4 * lam ^ 2 * f2 p.1 * c2 - deriv (deriv f2) p.1 * c2 - deriv (deriv f0) p.1 +
        9 * lam ^ 2 * f3 p.1 * c3 - deriv (deriv f3) p.1 * c3 -
        a₃ * (g2 ^ 2 + 2 * (g1 + g2) * g3 + g3 ^ 2) -
        a₄ * (3 * g1 ^ 2 * (g2 + g3) + 3 * g1 * (g2 + g3) ^ 2 + (g2 + g3) ^ 3)|
      ≤ ((((8 * |a₃| / (3 * κ ^ 2) * |lam| ^ 4 + (20 * |a₃| / (3 * κ ^ 2)) * |lam| ^ 4) +
            (20 * |a₃| / κ ^ 2) * |lam| ^ 4) + 9 * K3 * |lam| ^ 4) + 21 * K3 * |lam| ^ 4) +
          |a₃| * (K2 ^ 2 + 2 * (K1 + K2) * K3 + K3 ^ 2) * |lam| ^ 4 +
          |a₄| * (3 * K1 ^ 2 * (K2 + K3) + 3 * K1 * (K2 + K3) ^ 2 + (K2 + K3) ^ 3) * |lam| ^ 4 := by
        exact htot.trans (add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add (add_le_add hp1 hp2) hp0) hp3) hpd3) hq3) hq4)
    _ = C * |lam| ^ 4 := by dsimp [C]; ring

end Papers.arxiv_2502_09136
