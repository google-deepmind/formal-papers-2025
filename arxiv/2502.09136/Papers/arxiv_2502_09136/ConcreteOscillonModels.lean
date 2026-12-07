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

public import Papers.arxiv_2502_09136.DressedGenericOscillon
public import Papers.arxiv_2502_09136.NonGenericClasses

/-!
# Section 4: Concrete Unmodulated Oscillon Models

Formalizes Section 4 of *Oscillons from $Q$-balls* (`arXiv:2502.09136v2`, Eqs. 738–800):
* Pure `\phi^3` theory (`V(\phi) = \phi^2/2 - \phi^3/3`, `a_3 = 1, a_4 = 0`): explicit
  renormalized solution `\phi_R` (Eq. 744) obtained by dressing the single `Q`-ball, and exact
  comparison `\phi_{\mathrm{Fodor}} - \phi_R` with the FFHL asymptotic expansion (Eq. 750)
  together with its uniform `O(|\lambda|^3)` bound.
* Inverse `\phi^4` theory (`V(\phi) = \phi^2/2 - \phi^4/4`, `a_3 = 0, a_4 = 1`): explicit
  renormalized solution `\phi_R` (Eq. 771).
* Double-well `\phi^4` theory (`V = \frac{1}{8}(1 - \tilde{\phi}^2)^2` expanded around
  `\tilde{\phi} = 1 - \phi`, line 780): exact expansion `\frac{1}{2}\phi^2 - \frac{1}{2}\phi^3 +
  \frac{1}{8}\phi^4` (`a_3 = 3/2, a_4 = -1/2, \alpha = 6`), contrasted with line 780's
  `\phi^2/2 - \phi^3/2 + \phi^4/4` (`a_3 = 3/2, a_4 = -1, \alpha = 9/2`).
* Exotic `\phi^6` theory (`V(\phi) = \phi^2/2 - \phi^6/6`, `a_3 = a_4 = a_5 = 0, a_6 = 1`,
  Eqs. 793–799): dressed oscillon constructed from the sextic `Q`-ball `powerQBall 2 lam`, exact
  three-harmonic formula with corrected negative sign `-\frac{1}{12}` on `\cos(5\omega t)`
  (Eq. 796), and explicit counterexample to the paper's `+\frac{1}{12}` sign.

## Source correspondence

* `RG_oscillon_long_v9.tex` (`arXiv:2502.09136v2`), Section 4, Eqs. (738)–(800).

## Formalization Notes

* Line 780: shifting the double-well potential `\frac{1}{8}(1 - \tilde{\phi}^2)^2` around
  `\tilde{\phi} = 1 - \phi` produces `\frac{1}{2}\phi^2 - \frac{1}{2}\phi^3 + \frac{1}{8}\phi^4`
  (quartic coefficient `1/8`, not `1/4`).
* Eq. (796): coefficient of `\cos(5 \omega t)` in the exotic `\phi^6` renormalized solution
  `\phi_R` is `-\frac{1}{12} (3/10)^{5/4} (\lambda / \cosh(2\lambda x))^{5/2}`, not `+\frac{1}{12}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_09136

/-! ### 1. Pure $\phi^3$ Theory ($a_3 = 1, a_4 = 0$, Eqs. 744–750) -/

section Phi3Model

/-- Renormalized unmodulated oscillon in the pure `\phi^3` model (`a_3 = 1, a_4 = 0`, Eq. 744):
`\phi_R(x, t) = \sqrt{\frac{12}{5}} \frac{\lambda \cos(\omega t)}{\cosh(\lambda x)} +
  \frac{2\lambda^2}{5} \frac{3 - \cos(2\omega t)}{\cosh^2(\lambda x)} +
  \sqrt{\frac{3}{5}} \frac{\lambda^3 \cos(3\omega t)}{10 \cosh^3(\lambda x)}`. -/
def phi3RenormOscillon (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := Real.sqrt (1 - lam ^ 2)
  let r := lam * (Real.cosh (lam * p.1))⁻¹
  Real.sqrt (12 / 5) * r * Real.cos (w * p.2) +
    (2 / 5 : ℝ) * r ^ 2 * (3 - Real.cos (2 * w * p.2)) +
    Real.sqrt (3 / 5) * (1 / 10 : ℝ) * r ^ 3 * Real.cos (3 * w * p.2)

/-- Dressing the single `Q`-ball with `a_3 = 1, a_4 = 0` reproduces `phi3RenormOscillon`
pointwise on `ℝ × ℝ` (Eq. 744). -/
theorem genericDressedOscillon_phi3 (lam : ℝ) (p : ℝ × ℝ) :
    genericDressedOscillon 1 0 (stationaryQBall lam) p = phi3RenormOscillon lam p := by
  rw [genericDressedOscillon_stationaryQBall]
  simp only [genericQBallScale_def, phi3RenormOscillon]
  have hsq : 2 * (Real.sqrt (5 / 3))⁻¹ = Real.sqrt (12 / 5) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (Real.sqrt (5 / 3))⁻¹), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq3 : 2 * ((1 ^ 2 / 12 - 0 / 8) / (Real.sqrt (5 / 3)) ^ 3) =
      Real.sqrt (3 / 5) * (1 / 10 : ℝ) := by
    have h2 : (Real.sqrt (5 / 3)) ^ 2 = 5 / 3 := Real.sq_sqrt (by norm_num)
    have h3 : (Real.sqrt (5 / 3)) ^ 3 = (5 / 3) * Real.sqrt (5 / 3) := by
      calc (Real.sqrt (5 / 3)) ^ 3 = (Real.sqrt (5 / 3)) ^ 2 * Real.sqrt (5 / 3) := by ring
      _ = (5 / 3) * Real.sqrt (5 / 3) := by rw [h2]
    have hinv : (Real.sqrt (5 / 3))⁻¹ = Real.sqrt (3 / 5) := by
      rw [← Real.sqrt_inv]; norm_num
    rw [h3]
    calc
      2 * ((1 ^ 2 / 12 - 0 / 8) / ((5 / 3) * Real.sqrt (5 / 3)))
        = (1 / 10 : ℝ) * (Real.sqrt (5 / 3))⁻¹ := by ring
      _ = Real.sqrt (3 / 5) * (1 / 10 : ℝ) := by rw [hinv, mul_comm]
  have hk_sim : Real.sqrt (5 / 3 * (1 : ℝ) ^ 2 + 3 / 2 * 0) = Real.sqrt (5 / 3) := by
    congr 1; norm_num
  rw [hk_sim]
  have hpow2 : Real.sqrt (5 / 3) ^ 2 = 5 / 3 := Real.sq_sqrt (by norm_num)
  rw [hsq, hsq3, hpow2]
  ring

/-- Difference `\phi_{\mathrm{Fodor}} - \phi_R` between the FFHL asymptotic expansion and the
RG renormalized solution in the pure `\phi^3` model (Eq. 750):
`\phi_{\mathrm{Fodor}}(x, t) - \phi_R(x, t) =
  \sqrt{\frac{12}{5}} \frac{\lambda^3}{60} \frac{\cos(\omega t)}{\cosh(\lambda x)}
  \Bigl(94 - \frac{119}{\cosh^2(\lambda x)}\Bigr)`. -/
def phi3FodorDiff (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := Real.sqrt (1 - lam ^ 2)
  let s := (Real.cosh (lam * p.1))⁻¹
  Real.sqrt (12 / 5) * (lam ^ 3 / 60) * Real.cos (w * p.2) * s * (94 - 119 * s ^ 2)

/-- Uniform `O(|\lambda|^3)` pointwise bound on `\phi_{\mathrm{Fodor}} - \phi_R` across all of
`ℝ × ℝ` (Eq. 750). -/
theorem phi3FodorDiff_bound (lam : ℝ) (p : ℝ × ℝ) :
    |phi3FodorDiff lam p| ≤ Real.sqrt (12 / 5) * (213 / 60) * |lam| ^ 3 := by
  dsimp only [phi3FodorDiff]
  set s := (Real.cosh (lam * p.1))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.cosh_pos _)
  have hs_le : s ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have hs_abs : |s| ≤ 1 := by rw [abs_of_pos hs_pos]; exact hs_le
  have h94 : |94 - 119 * s ^ 2| ≤ 213 := by
    have htri := abs_sub (94 : ℝ) (119 * s ^ 2)
    rw [abs_mul, abs_pow, show |(94 : ℝ)| = 94 by norm_num,
      show |(119 : ℝ)| = 119 by norm_num] at htri
    have hs2 : |s| ^ 2 ≤ 1 := by nlinarith [hs_abs, abs_nonneg s]
    linarith
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (Real.sqrt_nonneg _), show |(60 : ℝ)| = 60 by norm_num]
  calc
    Real.sqrt (12 / 5) * (|lam| ^ 3 / 60) * |Real.cos (Real.sqrt (1 - lam ^ 2) * p.2)| *
        |s| * |94 - 119 * s ^ 2|
      ≤ Real.sqrt (12 / 5) * (|lam| ^ 3 / 60) * 1 * 1 * 213 := by
        gcongr
        exact Real.abs_cos_le_one _
    _ = Real.sqrt (12 / 5) * (213 / 60) * |lam| ^ 3 := by ring

end Phi3Model

/-! ### 2. Inverse $\phi^4$ and Double-Well $\phi^4$ Theories (Eq. 771, Line 780) -/

section Phi4Models

/-- Renormalized unmodulated oscillon in the inverse `\phi^4` model (`a_3 = 0, a_4 = 1`, Eq. 771):
`\phi_R(x, t) = 2\sqrt{\frac{2}{3}} \frac{\lambda}{\cosh(\lambda x)} \cos(\omega t) -
  \frac{1}{6}\sqrt{\frac{2}{3}} \frac{\lambda^3}{\cosh^3(\lambda x)} \cos(3\omega t)`. -/
def invPhi4RenormOscillon (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := Real.sqrt (1 - lam ^ 2)
  let r := lam * (Real.cosh (lam * p.1))⁻¹
  2 * Real.sqrt (2 / 3) * r * Real.cos (w * p.2) -
    (1 / 6 : ℝ) * Real.sqrt (2 / 3) * r ^ 3 * Real.cos (3 * w * p.2)

/-- Dressing the single `Q`-ball with `a_3 = 0, a_4 = 1` reproduces `invPhi4RenormOscillon`
pointwise on `ℝ × ℝ` (Eq. 771). -/
theorem genericDressedOscillon_invPhi4 (lam : ℝ) (p : ℝ × ℝ) :
    genericDressedOscillon 0 1 (stationaryQBall lam) p = invPhi4RenormOscillon lam p := by
  rw [genericDressedOscillon_stationaryQBall]
  simp only [genericQBallScale_def, invPhi4RenormOscillon]
  have hk_sim : Real.sqrt (5 / 3 * (0 : ℝ) ^ 2 + 3 / 2 * 1) = Real.sqrt (3 / 2) := by
    congr 1; norm_num
  rw [hk_sim]
  have hinv : (Real.sqrt (3 / 2))⁻¹ = Real.sqrt (2 / 3) := by
    rw [← Real.sqrt_inv]; norm_num
  have h2 : (Real.sqrt (3 / 2)) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt (3 / 2)) ^ 3 = (3 / 2) * Real.sqrt (3 / 2) := by
    calc (Real.sqrt (3 / 2)) ^ 3 = (Real.sqrt (3 / 2)) ^ 2 * Real.sqrt (3 / 2) := by ring
    _ = (3 / 2) * Real.sqrt (3 / 2) := by rw [h2]
  rw [h3, show 2 * ((0 ^ 2 / 12 - 1 / 8) / ((3 / 2) * Real.sqrt (3 / 2))) =
      -((1 / 6 : ℝ) * (Real.sqrt (3 / 2))⁻¹) by ring, hinv]
  ring

/-- Double-well potential shifted around `\tilde{\phi} = 1 - \phi` (line 780):
`\frac{1}{8}(1 - (1 - \phi)^2)^2 = \frac{1}{2}\phi^2 - \frac{1}{2}\phi^3 + \frac{1}{8}\phi^4`,
whose EoM is `(\partial^2 + 1)\phi = \frac{3}{2}\phi^2 - \frac{1}{2}\phi^3` (`\alpha = 6 > 0`),
whereas line 780 writes `V(\phi) = \phi^2/2 - \phi^3/2 + \phi^4/4` (`\alpha = 9/2 > 0`). -/
theorem doubleWell_shifted_potential (φ : ℝ) :
    (1 / 8 : ℝ) * (1 - (1 - φ) ^ 2) ^ 2 =
      φ ^ 2 / 2 - φ ^ 3 / 2 + φ ^ 4 / 8 ∧
    genericAlpha (3 / 2) (-1 / 2) = 6 ∧
    genericAlpha (3 / 2) (-1) = 9 / 2 := by
  refine ⟨by ring, ?_, ?_⟩
  · rw [genericAlpha_def]; norm_num
  · rw [genericAlpha_def]; norm_num

/-- Counterexample to line 780: evaluating the shifted double-well potential at `\phi = 1`
gives `\frac{1}{8}(1 - (1 - 1)^2)^2 = 1/8 \ne 1/4 = 1^2/2 - 1^3/2 + 1^4/4`. -/
theorem erratum_line780_doubleWell_counterexample :
    (1 / 8 : ℝ) * (1 - (1 - (1 : ℝ)) ^ 2) ^ 2 ≠ (1 : ℝ) ^ 2 / 2 - 1 ^ 3 / 2 + 1 ^ 4 / 4 := by
  norm_num

end Phi4Models

/-! ### 3. Exotic $\phi^6$ Theory ($a_3 = a_4 = a_5 = 0, a_6 = 1$, Eqs. 793–799) -/

section ExoticPhi6Model

/-- Dressed real oscillon constructed from a sextic-class `Q`-ball `\Psi` via Eq. (550). -/
def sexticDressedOscillonC (a₅ a₆ : ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  let γ := (3 / (10 * a₆)) ^ ((1 / 4 : ℝ))
  (γ : ℂ) * Ψ p - ((a₅ : ℂ) * (γ : ℂ) ^ 4 / 15) * (Ψ p) ^ 4 -
    (4 * (a₅ : ℂ) * (γ : ℂ) ^ 4 / 3) * (Ψ p) ^ 2 * (Complex.normSq (Ψ p) : ℂ) +
    3 * (a₅ : ℂ) * (γ : ℂ) ^ 4 * (Complex.normSq (Ψ p) : ℂ) ^ 2 -
    ((a₆ : ℂ) * (γ : ℂ) ^ 5 / 24) * (Ψ p) ^ 5 -
    (5 * (a₆ : ℂ) * (γ : ℂ) ^ 5 / 8) * (Ψ p) ^ 3 * (Complex.normSq (Ψ p) : ℂ)

/-- Real dressed oscillon field `\phi_R = 2\,\mathrm{Re}(\phi_{R,C})` constructed from a
sextic-class `Q`-ball `\Psi` (Eqs. 550, 793–797). -/
def sexticDressedOscillon (a₅ a₆ : ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (sexticDressedOscillonC a₅ a₆ Ψ p + star (sexticDressedOscillonC a₅ a₆ Ψ p)).re

private lemma cexp_add_star_re' (θ : ℝ) :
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

private lemma real_mul_re_add_star' (c r : ℝ) (w : ℂ) :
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

/-- Exact three-harmonic formula for `sexticDressedOscillon 0 1 (powerQBall 2 lam)`
(Eqs. 794–796, establishing the corrected negative sign `-\frac{1}{12}` on `\cos(5\omega t)`). -/
theorem exoticPhi6_dressed_formula {lam : ℝ} (h0 : 0 ≤ lam) (p : ℝ × ℝ) :
    let w := Real.sqrt (1 - lam ^ 2)
    let r := (lam * (Real.cosh (2 * lam * p.1))⁻¹) ^ ((1 / 2 : ℝ))
    sexticDressedOscillon 0 1 (powerQBall 2 lam) p =
      2 * (3 / 10 : ℝ) ^ ((1 / 4 : ℝ)) * r * Real.cos (w * p.2) -
        (5 / 4 : ℝ) * (3 / 10 : ℝ) ^ ((5 / 4 : ℝ)) * r ^ 5 * Real.cos (3 * w * p.2) -
        (1 / 12 : ℝ) * (3 / 10 : ℝ) ^ ((5 / 4 : ℝ)) * r ^ 5 * Real.cos (5 * w * p.2) := by
  intro w r
  set γ : ℝ := (3 / 10 : ℝ) ^ ((1 / 4 : ℝ))
  have hγ5 : γ ^ 5 = (3 / 10 : ℝ) ^ ((5 / 4 : ℝ)) := by
    dsimp [γ]
    rw [← Real.rpow_natCast ((3 / 10 : ℝ) ^ (1 / 4 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
    congr 1; norm_num
  have hr_eq :
      lam ^ ((2 : ℕ) : ℝ)⁻¹ * (Real.cosh (((2 : ℕ) : ℝ) * lam * p.1)) ^ (-((2 : ℕ) : ℝ)⁻¹) = r := by
    have hcpos : 0 < Real.cosh (2 * lam * p.1) := Real.cosh_pos _
    have hmul := Real.mul_rpow h0 (inv_pos.mpr hcpos).le (z := (1 / 2 : ℝ))
    have hneg : (Real.cosh (2 * lam * p.1)) ^ (-(2 : ℝ)⁻¹) =
        ((Real.cosh (2 * lam * p.1))⁻¹) ^ (1 / 2 : ℝ) := by
      rw [Real.inv_rpow hcpos.le, Real.rpow_neg hcpos.le]
      norm_num
    simpa [r, hneg, one_div] using hmul.symm
  let z := Complex.exp (Complex.I * (w * p.2 : ℂ))
  have hPsi : powerQBall 2 lam p = (r : ℂ) * z := by
    simp only [powerQBall_def, w, z]
    rw [hr_eq]
  have hnorm : Complex.normSq (powerQBall 2 lam p) = r ^ 2 := by
    rw [hPsi, Complex.normSq_mul, Complex.normSq_ofReal]
    have hce : Complex.normSq z = 1 := by
      have hnorm : ‖z‖ = 1 := by simp [z, Complex.norm_exp]
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    rw [hce, mul_one]; ring
  have hre_pow (k : ℕ) : (z ^ k + star (z ^ k)).re = 2 * Real.cos ((k : ℝ) * (w * p.2)) := by
    have hz : z ^ k = Complex.exp (Complex.I * (((k : ℝ) * (w * p.2) : ℝ) : ℂ)) := by
      dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hz]
    exact cexp_add_star_re' ((k : ℝ) * (w * p.2))
  have h1 : ((γ : ℂ) * ((r : ℂ) * z) + star ((γ : ℂ) * ((r : ℂ) * z))).re =
      γ * r * (z + star z).re :=
    real_mul_re_add_star' γ r z
  have h5 : (((1 : ℂ) * (γ : ℂ) ^ 5 / 24) * ((r : ℂ) * z) ^ 5 +
      star (((1 : ℂ) * (γ : ℂ) ^ 5 / 24) * ((r : ℂ) * z) ^ 5)).re =
      (γ ^ 5 / 24) * r ^ 5 * (z ^ 5 + star (z ^ 5)).re := by
    have hd : ((1 : ℂ) * (γ : ℂ) ^ 5 / 24) = ((γ ^ 5 / 24 : ℝ) : ℂ) := by push_cast; ring
    have hr5 : ((r : ℂ) * z) ^ 5 = ((r ^ 5 : ℝ) : ℂ) * z ^ 5 := by push_cast; ring
    rw [hd, hr5]
    exact real_mul_re_add_star' (γ ^ 5 / 24) (r ^ 5) (z ^ 5)
  have h3 : ((5 * (1 : ℂ) * (γ : ℂ) ^ 5 / 8) * ((r : ℂ) * z) ^ 3 * ((r ^ 2 : ℝ) : ℂ) +
      star ((5 * (1 : ℂ) * (γ : ℂ) ^ 5 / 8) * ((r : ℂ) * z) ^ 3 * ((r ^ 2 : ℝ) : ℂ))).re =
      (5 * γ ^ 5 / 8) * r ^ 5 * (z ^ 3 + star (z ^ 3)).re := by
    have hmul : (5 * (1 : ℂ) * (γ : ℂ) ^ 5 / 8) * ((r : ℂ) * z) ^ 3 * ((r ^ 2 : ℝ) : ℂ) =
        ((5 * γ ^ 5 / 8 : ℝ) : ℂ) * (((r ^ 5 : ℝ) : ℂ) * z ^ 3) := by
      push_cast; ring
    rw [hmul]
    exact real_mul_re_add_star' (5 * γ ^ 5 / 8) (r ^ 5) (z ^ 3)
  have hsplit : (sexticDressedOscillonC 0 1 (powerQBall 2 lam) p +
      star (sexticDressedOscillonC 0 1 (powerQBall 2 lam) p)).re =
      γ * r * (z + star z).re - (γ ^ 5 / 24) * r ^ 5 * (z ^ 5 + star (z ^ 5)).re -
        (5 * γ ^ 5 / 8) * r ^ 5 * (z ^ 3 + star (z ^ 3)).re := by
    have hC : sexticDressedOscillonC 0 1 (powerQBall 2 lam) p =
        (γ : ℂ) * ((r : ℂ) * z) -
          ((1 : ℂ) * (γ : ℂ) ^ 5 / 24) * ((r : ℂ) * z) ^ 5 -
          (5 * (1 : ℂ) * (γ : ℂ) ^ 5 / 8) * ((r : ℂ) * z) ^ 3 * ((r ^ 2 : ℝ) : ℂ) := by
      rw [sexticDressedOscillonC, hnorm, hPsi]
      have hγ_eq : (3 / (10 * (1 : ℝ))) ^ ((1 / 4 : ℝ)) = γ := by norm_num [γ]
      rw [hγ_eq]
      push_cast
      ring
    rw [hC]
    simp only [star_sub, Complex.add_re, Complex.sub_re] at h1 h5 h3 ⊢
    linear_combination h1 - h5 - h3
  rw [sexticDressedOscillon, hsplit, hγ5]
  have h1 := hre_pow 1
  have h3 := hre_pow 3
  have h5 := hre_pow 5
  simp only [pow_one, Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h3 h5
  rw [h1, h3, h5, show 3 * (w * p.2) = 3 * w * p.2 by ring,
    show 5 * (w * p.2) = 5 * w * p.2 by ring]
  ring

/-- Counterexample to Eq. (796): at `p = (0, 0)` and `\lambda = 1`, the paper's positive sign
`+ \frac{1}{12}` yields `2 (3/10)^{1/4} - \frac{7}{6} (3/10)^{5/4}`, whereas the exact dressed
oscillon formula `sexticDressedOscillon 0 1 (powerQBall 2 1) (0, 0)` evaluates to
`2 (3/10)^{1/4} - \frac{4}{3} (3/10)^{5/4}`, strictly smaller by `\frac{1}{6} (3/10)^{5/4}`. -/
theorem erratum_exoticPhi6_sign_counterexample :
    sexticDressedOscillon 0 1 (powerQBall 2 1) (0, 0) =
      2 * (3 / 10 : ℝ) ^ ((1 / 4 : ℝ)) - (4 / 3 : ℝ) * (3 / 10 : ℝ) ^ ((5 / 4 : ℝ)) ∧
    2 * (3 / 10 : ℝ) ^ ((1 / 4 : ℝ)) - (7 / 6 : ℝ) * (3 / 10 : ℝ) ^ ((5 / 4 : ℝ)) -
      sexticDressedOscillon 0 1 (powerQBall 2 1) (0, 0) =
        (1 / 6 : ℝ) * (3 / 10 : ℝ) ^ ((5 / 4 : ℝ)) := by
  have h := exoticPhi6_dressed_formula (lam := 1) zero_le_one (0, 0)
  simp only [mul_zero, Real.cosh_zero, inv_one, mul_one, Real.one_rpow, one_pow,
    Real.cos_zero] at h
  refine ⟨by linarith, by linarith⟩

end ExoticPhi6Model

end Papers.arxiv_2502_09136
