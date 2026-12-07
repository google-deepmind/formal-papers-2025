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

public import Papers.arxiv_2502_09136.LorentzAndProfiles

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Section 3.1: Generic Scalar Field RGPE and Universal $|\Psi|^4$ $Q$-balls

Formalizes Section 3.1 of *Oscillons from $Q$-balls* (`arXiv:2502.09136v2`, Eqs. 332–485):
* General polynomial-seed solution `S(θ, \bar{θ}) = -1/2 \bar{θ}^2 + g₀(θ) + \bar{θ} g₁(θ) + ...`
  solving the secular PDE `\partial_θ^2 S - \partial_{\bar{θ}}^2 S + 2 i \partial_θ S = 1`
  (Eqs. 379–390).
* 3rd-order perturbation hierarchy `(\phi₁, \phi₂, \phi₃)` solving `(\partial^2 + 1)\phi₁ = 0`,
  `(\partial^2 + 1)\phi₂ = a₃ \phi₁²`, and `(\partial^2 + 1)\phi₃ = 2 a₃ \phi₁ \phi₂ + a₄ \phi₁³`
  (Eqs. 348–367).
* Scale-independence renormalization group PDE (Eq. 441)
  `2 i \partial_{\theta₀} A + \partial_{\theta₀}^2 A - \partial_{\bar{θ}₀}^2 A =
  (\frac{10}{3}a₃² + 3 a₄)\varepsilon² A |A|²`
  and its exact equivalence (when `\frac{10}{3}a₃² + 3 a₄ > 0`) under
  `\Psi = \varepsilon \sqrt{\frac{5}{3}a₃² + \frac{3}{2}a₄} A \exp(i\theta)` with the
  universal `|\Psi|⁴` `Q`-ball equation `(\partial^2 + 1)\Psi = 2\Psi|\Psi|²` (Eqs. 452–457).
* Exact stationary `Q`-ball `\Psi(x, t) = \frac{\lambda}{\cosh(\lambda x)} \exp(i \omega t)`
  (`|\lambda| \le 1`, `\omega = \sqrt{1 - \lambda^2}`) solving
  `(\partial^2 + 1)\Psi = 2\Psi|\Psi|^2` (Eqs. 466–468).
* Bare-to-dressed amplitude redefinition `A_0 = A (1 - \varepsilon^2 \alpha S_0 |A|^2)`
  (Eqs. 402–411), minimal-subtraction derivation of the RG PDE `rgSecularOp A = \alpha`
  `\varepsilon^2 A |A|^2` (Eqs. 424–438), universal `Q`-ball Lagrangian (Eq. 460), and direct
  complex RGPE fixed-point verification on `(\partial^2 + 1)\Psi = 2\Psi|\Psi|^2` (Eq. 470).
  (The real dressed oscillon expansion `\phi_R` and global `O(|\lambda|^4)` residual bound
  live in `Papers.arxiv_2502_09136.DressedGenericOscillon`.)

## Source correspondence

* `RG_oscillon_long_v9.tex` (`arXiv:2502.09136v2`), Section 3.1, Eqs. (332)–(470).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2502_09136

/-! ### 1. General Secular PDE Solutions (Eqs. 379–390) -/

section SecularPDE

/-- Canonical quadratic secular seed `S_quad(θ, \bar{θ}) = -\frac{1}{2}\bar{θ}^2`
(corresponding to `g₀ = g₁ = 0` in Eq. 385). -/
def secularQuadSeed (p : ℝ × ℝ) : ℂ :=
  (-(1 / 2 : ℂ)) * ((p.2 : ℝ) : ℂ) ^ 2

/-- Polynomial-seed family for the secular PDE `rgSecularOp S = 1`:
`S(θ, \bar{θ}) = -\frac{1}{2}\bar{θ}^2 + c₀ + c₁ \bar{θ} +`
`d₀ (-\frac{i}{2} θ + \frac{1}{2}\bar{θ}^2)`
(obtained from Eq. 385 with `g₀(θ) = c₀ - \frac{i d₀}{2} θ`, `g₁(θ) = c₁`). -/
def secularLinearSeed (c₀ c₁ d₀ : ℂ) (p : ℝ × ℝ) : ℂ :=
  (-(1 / 2 : ℂ)) * ((p.2 : ℝ) : ℂ) ^ 2 + c₀ + c₁ * (p.2 : ℂ) +
    d₀ * (-(Complex.I / 2) * (p.1 : ℂ) + (1 / 2 : ℂ) * ((p.2 : ℝ) : ℂ) ^ 2)

private lemma hasDerivAt_ofReal_id (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((s : ℝ) : ℂ)) 1 y :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).congr_deriv (by simp)

private lemma hasDerivAt_ofReal_pow2_snd (_x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((s : ℝ) : ℂ) ^ 2) (2 * (y : ℂ)) y := by
  have hm := (hasDerivAt_ofReal_id y).mul (hasDerivAt_ofReal_id y)
  have heq : (fun s : ℝ ↦ ((s : ℝ) : ℂ) ^ 2) = fun s : ℝ ↦ ((s : ℝ) : ℂ) * ((s : ℝ) : ℂ) := by
    ext s; ring
  rw [heq]
  exact hm.congr_deriv (by ring)

theorem rgSecularOp_secularQuadSeed (p : ℝ × ℝ) :
    rgSecularOp secularQuadSeed p = 1 := by
  have hpx : partialX secularQuadSeed = fun _ ↦ 0 := by
    ext q
    simp only [partialX_apply, partialFst_def, secularQuadSeed]
    exact deriv_const _ _
  have hpt : partialT secularQuadSeed = fun q ↦ -(q.2 : ℂ) := by
    ext q
    simp only [partialT_apply, partialSnd_def, secularQuadSeed]
    have hd := (hasDerivAt_ofReal_pow2_snd q.1 q.2).const_mul (-(1 / 2 : ℂ))
    refine hd.deriv.trans ?_
    ring
  have hpxx : partialX (partialX secularQuadSeed) p = 0 := by
    rw [hpx]; exact partialX_const 0 p
  have hptt : partialT (partialT secularQuadSeed) p = -1 := by
    rw [hpt]
    simp only [partialT_apply, partialSnd_def]
    exact (hasDerivAt_ofReal_id p.2).neg.deriv
  rw [rgSecularOp_apply, hpxx, hptt, hpx]
  ring

/-- The three-parameter polynomial seed `secularLinearSeed c₀ c₁ d₀` satisfies the secular PDE
`rgSecularOp S p = 1` everywhere on `ℝ^2` (Eqs. 379, 385). -/
theorem rgSecularOp_secularLinearSeed (c₀ c₁ d₀ : ℂ) (p : ℝ × ℝ) :
    rgSecularOp (secularLinearSeed c₀ c₁ d₀) p = 1 := by
  have hpx : partialX (secularLinearSeed c₀ c₁ d₀) = fun _ ↦ -d₀ * (Complex.I / 2) := by
    ext q
    simp only [partialX_apply, partialFst_def, secularLinearSeed]
    have hcx := ((hasDerivAt_ofReal_id q.1).const_mul (-(Complex.I / 2))).add_const
      ((1 / 2 : ℂ) * (q.2 : ℂ) ^ 2) |>.const_mul d₀
    exact (hcx.const_add _).deriv.trans (by ring)
  have hpt : partialT (secularLinearSeed c₀ c₁ d₀) = fun q ↦ (d₀ - 1) * (q.2 : ℂ) + c₁ := by
    ext q
    simp only [partialT_apply, partialSnd_def, secularLinearSeed]
    have hy := hasDerivAt_ofReal_id q.2
    have h2 := (hasDerivAt_ofReal_pow2_snd q.1 q.2).const_mul (-(1 / 2 : ℂ))
    have hc1 := hy.const_mul c₁
    have hd := ((hasDerivAt_ofReal_pow2_snd q.1 q.2).const_mul (1 / 2 : ℂ)).const_add
      (-(Complex.I / 2) * (q.1 : ℂ)) |>.const_mul d₀
    have hsum := ((h2.add_const c₀).add hc1).add hd
    refine hsum.deriv.trans ?_
    ring
  have hpxx : partialX (partialX (secularLinearSeed c₀ c₁ d₀)) p = 0 := by
    rw [hpx]; exact partialX_const _ p
  have hptt : partialT (partialT (secularLinearSeed c₀ c₁ d₀)) p = d₀ - 1 := by
    rw [hpt]
    simp only [partialT_apply, partialSnd_def]
    have hd := ((hasDerivAt_ofReal_id p.2).const_mul (d₀ - 1)).add_const c₁
    refine hd.deriv.trans ?_; ring
  rw [rgSecularOp_apply, hpxx, hptt, hpx]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hi2]
  ring

/-- Reparameterized form of `rgSecularOp_secularLinearSeed`: adding `c (-\frac{i}{2}\theta +`
`\frac{1}{2}\bar{\theta}^2)` preserves `rgSecularOp S = 1` identically (Eqs. 379, 385). -/
theorem rgSecularOp_add_linear_theta (a b c : ℂ) (p : ℝ × ℝ) :
    rgSecularOp (fun q : ℝ × ℝ ↦ -(1 / 2 : ℂ) * (q.2 : ℂ) ^ 2 + a + b * (q.2 : ℂ) +
      c * (-(Complex.I / 2) * (q.1 : ℂ) + (1 / 2 : ℂ) * (q.2 : ℂ) ^ 2)) p = 1 :=
  rgSecularOp_secularLinearSeed a b c p

end SecularPDE

/-! ### 2. Generic 3rd-Order Perturbation Hierarchy (Eqs. 348–367) -/

section GenericHierarchy

/-- Holomorphic half `A₀ \exp(i\theta)` of the first-order bare field `\phi₁` (Eq. 357). -/
def genericPhi1C (q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) : ℂ :=
  A₀ * Complex.exp (Complex.I * (lorentzTheta q p : ℂ))

theorem genericPhi1C_apply (q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) :
    genericPhi1C q A₀ p = A₀ * Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := rfl

/-- Real first-order monochromatic bare field `\phi₁(x, t) = A₀ \exp(i\theta) + \text{c.c.}`
where `\theta = q x - \sqrt{q^2 + 1} t` (Eq. 357). -/
def genericPhi1 (q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) : ℝ :=
  (genericPhi1C q A₀ p + star (genericPhi1C q A₀ p)).re

theorem genericPhi1_apply (q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) :
    genericPhi1 q A₀ p = (genericPhi1C q A₀ p + star (genericPhi1C q A₀ p)).re := rfl

/-- Holomorphic half of the second-order bare field `\phi₂` (Eq. 364):
`-\frac{a₃}{3} A₀² \exp(2 i\theta) + a₃ |A₀|²`. -/
def genericPhi2C (a₃ q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) : ℂ :=
  -((a₃ : ℂ) / 3) * A₀ ^ 2 * Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) +
    (a₃ : ℂ) * (Complex.normSq A₀ : ℂ)

theorem genericPhi2C_apply (a₃ q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) :
    genericPhi2C a₃ q A₀ p =
      -((a₃ : ℂ) / 3) * A₀ ^ 2 * Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) +
        (a₃ : ℂ) * (Complex.normSq A₀ : ℂ) := rfl

/-- Real second-order bare field `\phi₂ = -\frac{a₃}{3} A₀² \exp(2 i\theta) +`
`a₃ |A₀|² + \text{c.c.}` (Eq. 364). -/
def genericPhi2 (a₃ q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) : ℝ :=
  (genericPhi2C a₃ q A₀ p + star (genericPhi2C a₃ q A₀ p)).re

theorem genericPhi2_apply (a₃ q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) :
    genericPhi2 a₃ q A₀ p =
      (genericPhi2C a₃ q A₀ p + star (genericPhi2C a₃ q A₀ p)).re := rfl

/-- Generic coupling combination `\alpha = \frac{10}{3}a₃² + 3 a₄` (Eq. 442, 483, 1064). -/
def genericAlpha (a₃ a₄ : ℝ) : ℝ :=
  10 / 3 * a₃ ^ 2 + 3 * a₄

theorem genericAlpha_def (a₃ a₄ : ℝ) :
    genericAlpha a₃ a₄ = 10 / 3 * a₃ ^ 2 + 3 * a₄ := rfl

/-- Holomorphic half of the third-order bare field `\phi₃` (Eq. 365) with secular function
`S(\theta, \bar{\theta})`. -/
def genericPhi3C (a₃ a₄ q : ℝ) (A₀ : ℂ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) * A₀ ^ 3 *
      Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) +
    (genericAlpha a₃ a₄ : ℂ) * A₀ * (Complex.normSq A₀ : ℂ) *
      S (lorentzTheta q p, lorentzThetaBar q p) *
      Complex.exp (Complex.I * (lorentzTheta q p : ℂ))

/-- Real third-order bare field `\phi₃` (Eq. 365) with secular function `S(\theta, \bar{\theta})`:
`\phi₃ = (\frac{a₃²}{12} - \frac{a₄}{8}) A₀³ \exp(3 i\theta) +`
`\alpha A₀ |A₀|² S(\theta, \bar{\theta}) \exp(i\theta) + \text{c.c.}` -/
def genericPhi3 (a₃ a₄ q : ℝ) (A₀ : ℂ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (genericPhi3C a₃ a₄ q A₀ S p + star (genericPhi3C a₃ a₄ q A₀ S p)).re

private lemma contDiff_cexp_lorentz (k : ℤ) (q : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ))) := by
  have hθ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ((lorentzTheta q p : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_lorentzTheta q)
  have hexp : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul hθ)
  exact hexp.of_le le_top

private lemma contDiff_cexp_lorentz_one (q : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) := by
  have h := contDiff_cexp_lorentz 1 q
  simpa using h

private lemma cexp_lorentz_star (k : ℤ) (q : ℝ) (p : ℝ × ℝ) :
    star (Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ))) =
      Complex.exp ((-(k : ℤ) : ℂ) * Complex.I * (lorentzTheta q p : ℂ)) := by
  have h : star ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ)) =
      (-(k : ℤ) : ℂ) * Complex.I * (lorentzTheta q p : ℂ) := by
    simp [mul_comm]
  change (starRingEnd ℂ) (Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ))) = _
  rw [← Complex.exp_conj]
  change Complex.exp (star ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ))) = _
  rw [h]

private lemma ofReal_re_add_star (z : ℂ) : ((z + star z).re : ℂ) = z + star z := by
  refine Complex.ext (by simp) ?_
  change 0 = (z + (starRingEnd ℂ) z).im
  simp

/-- First-order field satisfies `(\partial^2 + 1) \phi₁ = 0` pointwise on `ℝ^2` (Eq. 348). -/
theorem kleinGordonOp_genericPhi1 (q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) :
    kleinGordonOp (genericPhi1 q A₀) p = 0 := by
  have hc1 : ContDiff ℝ 2 (fun r : ℝ × ℝ ↦
      Complex.exp ((1 : ℤ) * Complex.I * (lorentzTheta q r : ℂ))) := contDiff_cexp_lorentz 1 q
  have hc0 : genericPhi1C q A₀ =
      fun r : ℝ × ℝ ↦ A₀ * Complex.exp ((1 : ℤ) * Complex.I * (lorentzTheta q r : ℂ)) := by
    ext r; simp [genericPhi1C]
  have hc : ContDiff ℝ 2 (genericPhi1C q A₀) := by
    rw [hc0]; exact contDiff_const.mul hc1
  have hC : kleinGordonOp (genericPhi1C q A₀) p = 0 := by
    rw [hc0, kleinGordonOp_const_mul, kleinGordonOp_cexp_harmonic 1 q p]
    simp
  have hre := kleinGordonOp_re_add_conj hc p
  change kleinGordonOp (genericPhi1 q A₀) p =
    (kleinGordonOp (genericPhi1C q A₀) p + star (kleinGordonOp (genericPhi1C q A₀) p)).re at hre
  rw [hre, hC]
  simp

/-- Second-order field satisfies `(\partial^2 + 1) \phi₂ = a₃ \phi₁²` pointwise on `ℝ^2`
(Eq. 349, 364). -/
theorem kleinGordonOp_genericPhi2 (a₃ q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) :
    kleinGordonOp (genericPhi2 a₃ q A₀) p = a₃ * (genericPhi1 q A₀ p) ^ 2 := by
  have hc2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      -((a₃ : ℂ) / 3) * A₀ ^ 2 * Complex.exp ((2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))) :=
    contDiff_const.mul (contDiff_cexp_lorentz 2 q)
  have hc : ContDiff ℝ 2 (genericPhi2C a₃ q A₀) := by
    have heq : genericPhi2C a₃ q A₀ = fun p ↦
        (-((a₃ : ℂ) / 3) * A₀ ^ 2 * Complex.exp ((2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))) +
        ((a₃ : ℂ) * (Complex.normSq A₀ : ℂ)) := by
      ext r; simp [genericPhi2C]
    rw [heq]
    exact hc2.add contDiff_const
  have hC : kleinGordonOp (genericPhi2C a₃ q A₀) p =
      (a₃ : ℂ) * A₀ ^ 2 * Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) +
        (a₃ : ℂ) * (Complex.normSq A₀ : ℂ) := by
    have heq : genericPhi2C a₃ q A₀ = fun p ↦
        (-((a₃ : ℂ) / 3) * A₀ ^ 2 * Complex.exp ((2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))) +
        ((a₃ : ℂ) * (Complex.normSq A₀ : ℂ)) := by
      ext r; simp [genericPhi2C]
    rw [heq, kleinGordonOp_add hc2 contDiff_const p, kleinGordonOp_const_mul,
      kleinGordonOp_cexp_harmonic 2 q p, kleinGordonOp_const]
    push_cast
    ring
  have hre := kleinGordonOp_re_add_conj hc p
  have hphi2 : ((kleinGordonOp (genericPhi2 a₃ q A₀) p : ℝ) : ℂ) =
      (a₃ : ℂ) * ((genericPhi1 q A₀ p : ℝ) : ℂ) ^ 2 := by
    have hlhs : kleinGordonOp (genericPhi2 a₃ q A₀) p =
        (kleinGordonOp (genericPhi2C a₃ q A₀) p +
          star (kleinGordonOp (genericPhi2C a₃ q A₀) p)).re := hre
    have hphi1C : ((genericPhi1 q A₀ p : ℝ) : ℂ) =
        A₀ * Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) +
          star A₀ * Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
      have h1 : ((genericPhi1 q A₀ p : ℝ) : ℂ) =
          genericPhi1C q A₀ p + star (genericPhi1C q A₀ p) :=
        Complex.ext (by simp [genericPhi1]) (by simp [genericPhi1])
      rw [h1]
      simp only [genericPhi1C, star_mul]
      rw [show star (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) =
          Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) by
        simpa using cexp_lorentz_star 1 q p]
      ring
    have h1m1 : Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) *
        Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      convert Complex.exp_zero using 2; push_cast; ring
    have h2 : Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) ^ 2 =
        Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    have hm2 : Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) ^ 2 =
        Complex.exp ((-2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
      rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    have hns : A₀ * star A₀ = (Complex.normSq A₀ : ℂ) := Complex.mul_conj A₀
    have hstarC : star (kleinGordonOp (genericPhi2C a₃ q A₀) p) =
        (a₃ : ℂ) * star A₀ ^ 2 * Complex.exp ((-2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) +
          (a₃ : ℂ) * (Complex.normSq A₀ : ℂ) := by
      rw [hC]
      have hstar2 : star (Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ))) =
          Complex.exp ((-2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
        simpa using cexp_lorentz_star 2 q p
      have hn : star (Complex.normSq A₀ : ℂ) = (Complex.normSq A₀ : ℂ) := by simp
      have ha3 : star (a₃ : ℂ) = (a₃ : ℂ) := by simp
      simp only [star_add, star_mul, star_pow, ha3, hn]
      rw [hstar2]
      ring
    have hfull : ((kleinGordonOp (genericPhi2 a₃ q A₀) p : ℝ) : ℂ) =
        kleinGordonOp (genericPhi2C a₃ q A₀) p +
          star (kleinGordonOp (genericPhi2C a₃ q A₀) p) := by
      rw [hlhs, ofReal_re_add_star]
    rw [hfull, hstarC, hC, hphi1C]
    calc
      (a₃ : ℂ) * A₀ ^ 2 * Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) +
          (a₃ : ℂ) * (Complex.normSq A₀ : ℂ) +
        ((a₃ : ℂ) * star A₀ ^ 2 * Complex.exp ((-2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) +
          (a₃ : ℂ) * (Complex.normSq A₀ : ℂ))
        = (a₃ : ℂ) * (A₀ ^ 2 * Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) ^ 2 +
            2 * (A₀ * star A₀) * (Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) *
              Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))) +
            star A₀ ^ 2 * Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) ^ 2) := by
          rw [h2, hm2, h1m1, hns]; ring
      _ = (a₃ : ℂ) * (A₀ * Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) +
            star A₀ * Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))) ^ 2 := by ring
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul, Complex.ofReal_pow] using hphi2)

/-- Third-order field satisfies `(\partial^2 + 1) \phi₃ = 2 a₃ \phi₁ \phi₂ + a₄ \phi₁³`
whenever `S` solves the secular PDE `rgSecularOp S = 1` (Eq. 350, 365). -/
theorem kleinGordonOp_genericPhi3 (a₃ a₄ q : ℝ) (A₀ : ℂ) {S : ℝ × ℝ → ℂ}
    (hSc : ContDiff ℝ 2 S) (hS : ∀ r, rgSecularOp S r = 1) (p : ℝ × ℝ) :
    kleinGordonOp (genericPhi3 a₃ a₄ q A₀ S) p =
      2 * a₃ * genericPhi1 q A₀ p * genericPhi2 a₃ q A₀ p + a₄ * (genericPhi1 q A₀ p) ^ 3 := by
  let c3 : ℂ := ((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) * A₀ ^ 3
  let c1 : ℂ := (genericAlpha a₃ a₄ : ℂ) * A₀ * (Complex.normSq A₀ : ℂ)
  let t1 (r : ℝ × ℝ) : ℂ := c3 * Complex.exp ((3 : ℤ) * Complex.I * (lorentzTheta q r : ℂ))
  let t2 (r : ℝ × ℝ) : ℂ := c1 * (S (lorentzTheta q r, lorentzThetaBar q r) *
      Complex.exp (Complex.I * (lorentzTheta q r : ℂ)))
  have ht1 : ContDiff ℝ 2 t1 := contDiff_const.mul (contDiff_cexp_lorentz 3 q)
  have ht2 : ContDiff ℝ 2 t2 := by
    have hc : ContDiff ℝ 2 (fun r ↦ (lorentzTheta q r, lorentzThetaBar q r)) :=
      ((contDiff_lorentzTheta q).prodMk (contDiff_lorentzThetaBar q)).of_le (by simp)
    exact contDiff_const.mul ((hSc.comp hc).mul (contDiff_cexp_lorentz_one q))
  have hPhi3C : genericPhi3C a₃ a₄ q A₀ S = fun r ↦ t1 r + t2 r := by
    ext r; simp only [genericPhi3C, t1, t2, c3, c1]; push_cast; ring
  have hC : kleinGordonOp (genericPhi3C a₃ a₄ q A₀ S) p =
      ((a₄ : ℂ) - 2 / 3 * (a₃ : ℂ) ^ 2) * A₀ ^ 3 *
          Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) +
        (genericAlpha a₃ a₄ : ℂ) * A₀ * (Complex.normSq A₀ : ℂ) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
    rw [hPhi3C, kleinGordonOp_add ht1 ht2 p]
    have hk1 : kleinGordonOp t1 p = c3 * (1 - (3 : ℂ) ^ 2) *
        Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t1, kleinGordonOp_const_mul, kleinGordonOp_cexp_harmonic 3 q p]
      push_cast; ring
    have hk2 : kleinGordonOp t2 p = c1 * Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t2, kleinGordonOp_const_mul]
      rw [kleinGordonOp_mul_cexp_lorentz q hSc p, hS _, one_mul]
    rw [hk1, hk2]
    simp only [c3, c1]
    ring
  have hre := kleinGordonOp_re_add_conj (by rw [hPhi3C]; exact ht1.add ht2 :
    ContDiff ℝ 2 (genericPhi3C a₃ a₄ q A₀ S)) p
  have hfull : ((kleinGordonOp (genericPhi3 a₃ a₄ q A₀ S) p : ℝ) : ℂ) =
      kleinGordonOp (genericPhi3C a₃ a₄ q A₀ S) p +
        star (kleinGordonOp (genericPhi3C a₃ a₄ q A₀ S) p) := by
    change ((kleinGordonOp (fun r ↦ (genericPhi3C a₃ a₄ q A₀ S r +
        star (genericPhi3C a₃ a₄ q A₀ S r)).re) p : ℝ) : ℂ) = _
    rw [hre, ofReal_re_add_star]
  let e1 := Complex.exp (Complex.I * (lorentzTheta q p : ℂ))
  let em1 := Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  let e2 := Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ))
  let em2 := Complex.exp ((-2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  let e3 := Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ))
  let em3 := Complex.exp ((-3 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  have he1m1 : e1 * em1 = 1 := by
    dsimp [e1, em1]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  have he12 : e1 * e2 = e3 := by
    dsimp [e1, e2, e3]; rw [← Complex.exp_add]; congr 1; ring
  have he1m2 : e1 * em2 = em1 := by
    dsimp [e1, em2, em1]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hem1e2 : em1 * e2 = e1 := by
    dsimp [em1, e2, e1]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hem1m2 : em1 * em2 = em3 := by
    dsimp [em1, em2, em3]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he1cube : e1 ^ 3 = e3 := by
    dsimp [e1, e3]; rw [pow_three, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hem1cube : em1 ^ 3 = em3 := by
    dsimp [em1, em3]; rw [pow_three, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hns : A₀ * star A₀ = (Complex.normSq A₀ : ℂ) := Complex.mul_conj A₀
  have hphi1 : ((genericPhi1 q A₀ p : ℝ) : ℂ) = A₀ * e1 + star A₀ * em1 := by
    have h1 : ((genericPhi1 q A₀ p : ℝ) : ℂ) = genericPhi1C q A₀ p + star (genericPhi1C q A₀ p) :=
      Complex.ext (by simp [genericPhi1]) (by simp [genericPhi1])
    rw [h1]
    simp only [genericPhi1C, star_mul, e1, em1]
    rw [show star (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) =
        Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) by
      simpa using cexp_lorentz_star 1 q p]
    ring
  have hphi2 : ((genericPhi2 a₃ q A₀ p : ℝ) : ℂ) =
      -((a₃ : ℂ) / 3) * (A₀ ^ 2 * e2 + star A₀ ^ 2 * em2) +
        2 * (a₃ : ℂ) * (Complex.normSq A₀ : ℂ) := by
    have h1 : ((genericPhi2 a₃ q A₀ p : ℝ) : ℂ) =
        genericPhi2C a₃ q A₀ p + star (genericPhi2C a₃ q A₀ p) :=
      Complex.ext (by simp [genericPhi2]) (by simp [genericPhi2])
    rw [h1]
    simp only [genericPhi2C, star_add, star_mul, star_neg, star_div₀, star_pow, star_ofNat]
    have hns2 : star (Complex.normSq A₀ : ℂ) = (Complex.normSq A₀ : ℂ) := by simp
    have ha3 : star (a₃ : ℂ) = (a₃ : ℂ) := by simp
    have hs2 : star (Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ))) = em2 := by
      simpa [em2] using cexp_lorentz_star 2 q p
    rw [hns2, ha3, hs2]
    dsimp [e2, em2]
    ring
  have hstarC : star (kleinGordonOp (genericPhi3C a₃ a₄ q A₀ S) p) =
      ((a₄ : ℂ) - 2 / 3 * (a₃ : ℂ) ^ 2) * star A₀ ^ 3 * em3 +
        (genericAlpha a₃ a₄ : ℂ) * star A₀ * (Complex.normSq A₀ : ℂ) * em1 := by
    rw [hC]
    have hs3 : star (Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ))) = em3 := by
      simpa [em3] using cexp_lorentz_star 3 q p
    have hs1 : star (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) = em1 := by
      simpa [em1] using cexp_lorentz_star 1 q p
    have hns_s : star (Complex.normSq A₀ : ℂ) = (Complex.normSq A₀ : ℂ) := by simp
    have ha3 : star (a₃ : ℂ) = (a₃ : ℂ) := by simp
    have ha4 : star (a₄ : ℂ) = (a₄ : ℂ) := by simp
    have hga : star (genericAlpha a₃ a₄ : ℂ) = (genericAlpha a₃ a₄ : ℂ) := by simp
    simp only [star_add, star_mul, star_sub, star_div₀, star_pow, star_ofNat, hns_s, ha3, ha4, hga]
    rw [hs3, hs1]
    ring
  have hEqC : ((kleinGordonOp (genericPhi3 a₃ a₄ q A₀ S) p : ℝ) : ℂ) =
      ((2 * a₃ * genericPhi1 q A₀ p * genericPhi2 a₃ q A₀ p +
        a₄ * (genericPhi1 q A₀ p) ^ 3 : ℝ) : ℂ) := by
    push_cast
    rw [hfull, hstarC, hC, hphi1, hphi2]
    simp only [genericAlpha]
    push_cast
    calc
      ((a₄ : ℂ) - 2 / 3 * (a₃ : ℂ) ^ 2) * A₀ ^ 3 * e3 +
          ((10 / 3 * (a₃ : ℂ) ^ 2 + 3 * (a₄ : ℂ)) * A₀ * (Complex.normSq A₀ : ℂ) * e1) +
          (((a₄ : ℂ) - 2 / 3 * (a₃ : ℂ) ^ 2) * star A₀ ^ 3 * em3 +
            (10 / 3 * (a₃ : ℂ) ^ 2 + 3 * (a₄ : ℂ)) * star A₀ * (Complex.normSq A₀ : ℂ) * em1)
        = 2 * (a₃ : ℂ) * (A₀ * e1 + star A₀ * em1) *
            (-((a₃ : ℂ) / 3) * (A₀ ^ 2 * (e2) + star A₀ ^ 2 * (em2)) +
              2 * (a₃ : ℂ) * (A₀ * star A₀)) +
          (a₄ : ℂ) * (A₀ * e1 + star A₀ * em1) ^ 3 := by
          have hcross : e1 * e2 = e3 ∧ e1 * em2 = em1 ∧ em1 * e2 = e1 ∧ em1 * em2 = em3 ∧
              e1 ^ 3 = e3 ∧ em1 ^ 3 = em3 ∧ e1 * em1 = 1 :=
            ⟨he12, he1m2, hem1e2, hem1m2, he1cube, hem1cube, he1m1⟩
          rw [← hns]
          calc
            ((a₄ : ℂ) - 2 / 3 * (a₃ : ℂ) ^ 2) * A₀ ^ 3 * e3 +
                ((10 / 3 * (a₃ : ℂ) ^ 2 + 3 * (a₄ : ℂ)) * A₀ * (A₀ * star A₀) * e1) +
                (((a₄ : ℂ) - 2 / 3 * (a₃ : ℂ) ^ 2) * star A₀ ^ 3 * em3 +
                  (10 / 3 * (a₃ : ℂ) ^ 2 + 3 * (a₄ : ℂ)) * star A₀ * (A₀ * star A₀) * em1)
              = 2 * (a₃ : ℂ) * (-((a₃ : ℂ) / 3) * (A₀ ^ 3 * (e1 * e2) +
                    A₀ * star A₀ ^ 2 * (e1 * em2) + star A₀ * A₀ ^ 2 * (em1 * e2) +
                    star A₀ ^ 3 * (em1 * em2)) +
                  2 * (a₃ : ℂ) * (A₀ * star A₀) * (A₀ * e1 + star A₀ * em1)) +
                (a₄ : ℂ) * (A₀ ^ 3 * (e1 ^ 3) + 3 * A₀ ^ 2 * star A₀ * ((e1 * em1) * e1) +
                  3 * A₀ * star A₀ ^ 2 * ((e1 * em1) * em1) + star A₀ ^ 3 * (em1 ^ 3)) := by
                rw [he12, he1m2, hem1e2, hem1m2, he1cube, hem1cube, he1m1]
                ring
            _ = 2 * (a₃ : ℂ) * (A₀ * e1 + star A₀ * em1) *
                  (-((a₃ : ℂ) / 3) * (A₀ ^ 2 * e2 + star A₀ ^ 2 * em2) +
                    2 * (a₃ : ℂ) * (A₀ * star A₀)) +
                (a₄ : ℂ) * (A₀ * e1 + star A₀ * em1) ^ 3 := by ring
      _ = 2 * (a₃ : ℂ) * (A₀ * e1 + star A₀ * em1) *
            (-((a₃ : ℂ) / 3) * (A₀ ^ 2 * e2 + star A₀ ^ 2 * em2) +
              2 * (a₃ : ℂ) * (Complex.normSq A₀ : ℂ)) +
          (a₄ : ℂ) * (A₀ * e1 + star A₀ * em1) ^ 3 := by rw [hns]
  exact Complex.ofReal_injective hEqC

end GenericHierarchy

/-! ### 3. Universal $|\Psi|^4$ RG Equation and Exact Stationary $Q$-Ball (Eqs. 441–476) -/

section UniversalQBall

/-- Exact rescaling factor `\kappa = \sqrt{\frac{5}{3}a₃² + \frac{3}{2}a₄} =
\sqrt{\alpha / 2}` relating the dressed amplitude `A` to the complex field `\Psi` (Eq. 452). -/
def genericQBallScale (a₃ a₄ : ℝ) : ℝ :=
  Real.sqrt (5 / 3 * a₃ ^ 2 + 3 / 2 * a₄)

theorem genericQBallScale_def (a₃ a₄ : ℝ) :
    genericQBallScale a₃ a₄ = Real.sqrt (5 / 3 * a₃ ^ 2 + 3 / 2 * a₄) := rfl

theorem genericQBallScale_sq {a₃ a₄ : ℝ} (hpos : 0 ≤ genericAlpha a₃ a₄) :
    (genericQBallScale a₃ a₄) ^ 2 = genericAlpha a₃ a₄ / 2 := by
  have h1 : 5 / 3 * a₃ ^ 2 + 3 / 2 * a₄ = genericAlpha a₃ a₄ / 2 := by
    simp [genericAlpha]; ring
  rw [genericQBallScale, h1, Real.sq_sqrt (by linarith)]

/-- Universal complex field `\Psi(p) = \varepsilon \kappa A(\theta, \bar{\theta}) \exp(i\theta)`
constructed from a dressed amplitude `A` in characteristic coordinates (Eq. 452). -/
def dressedPsi (ε a₃ a₄ q : ℝ) (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((ε * genericQBallScale a₃ a₄ : ℝ) : ℂ) *
    A (lorentzTheta q p, lorentzThetaBar q p) *
    Complex.exp (Complex.I * (lorentzTheta q p : ℂ))

/-- Exact equivalence theorem (Eqs. 441, 452–457): when `genericAlpha a₃ a₄ > 0` and
`\varepsilon \ne 0`, `A` satisfies the generic RG PDE
`rgSecularOp A = \alpha \varepsilon^2 A |A|^2` iff
`\Psi = \varepsilon \sqrt{\alpha/2} A e^{i\theta}`
satisfies the universal `|\Psi|^4` `Q`-ball equation `(\partial^2 + 1)\Psi = 2\Psi|\Psi|^2`. -/
theorem dressedPsi_iff_rgSecularOp {ε a₃ a₄ q : ℝ} (hε : ε ≠ 0)
    (hα : 0 < genericAlpha a₃ a₄) {A : ℝ × ℝ → ℂ} (hA : ContDiff ℝ 2 A) :
    (∀ p, kleinGordonOp (dressedPsi ε a₃ a₄ q A) p =
      2 * dressedPsi ε a₃ a₄ q A p * (Complex.normSq (dressedPsi ε a₃ a₄ q A p) : ℂ)) ↔
      (∀ r, rgSecularOp A r =
        ((genericAlpha a₃ a₄ * ε ^ 2 : ℝ) : ℂ) * A r * (Complex.normSq (A r) : ℂ)) := by
  let κ := genericQBallScale a₃ a₄
  have hκ2 : κ ^ 2 = genericAlpha a₃ a₄ / 2 := genericQBallScale_sq hα.le
  have hκne : κ ≠ 0 := by
    intro h0
    have : κ ^ 2 = 0 := by rw [h0]; norm_num
    linarith
  have hfac : ((ε * κ : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hε hκne)
  have heq : dressedPsi ε a₃ a₄ q A = fun p ↦ ((ε * κ : ℝ) : ℂ) *
      (A (lorentzTheta q p, lorentzThetaBar q p) *
        Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) := by
    ext p; simp only [dressedPsi, κ]; ring
  have hnorm (p : ℝ × ℝ) :
      (Complex.normSq (dressedPsi ε a₃ a₄ q A p) : ℂ) =
        ((ε ^ 2 * κ ^ 2 : ℝ) : ℂ) *
          (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ) := by
    simp only [dressedPsi, κ, Complex.normSq_mul, Complex.normSq_ofReal]
    have hre : (Complex.I * (lorentzTheta q p : ℂ)).re = 0 := by simp
    have hce : Complex.normSq (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, hre, Real.exp_zero, one_pow]
    rw [hce, mul_one]
    push_cast
    ring
  have hleft (p : ℝ × ℝ) :
      kleinGordonOp (dressedPsi ε a₃ a₄ q A) p =
        ((ε * κ : ℝ) : ℂ) * rgSecularOp A (lorentzTheta q p, lorentzThetaBar q p) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
    rw [heq, kleinGordonOp_const_mul, kleinGordonOp_mul_cexp_lorentz q hA p]
    ring
  have hright (p : ℝ × ℝ) :
      2 * dressedPsi ε a₃ a₄ q A p * (Complex.normSq (dressedPsi ε a₃ a₄ q A p) : ℂ) =
        ((ε * κ : ℝ) : ℂ) *
          (((genericAlpha a₃ a₄ * ε ^ 2 : ℝ) : ℂ) * A (lorentzTheta q p, lorentzThetaBar q p) *
            (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ)) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
    rw [hnorm]
    simp only [dressedPsi, κ]
    have h2k : (2 : ℂ) * ((κ : ℝ) : ℂ) ^ 2 = (genericAlpha a₃ a₄ : ℂ) := by
      have := congrArg (fun x : ℝ ↦ (x : ℂ)) hκ2
      push_cast at this
      linear_combination 2 * this
    push_cast
    calc
      2 * ((ε : ℂ) * (κ : ℂ) * A (lorentzTheta q p, lorentzThetaBar q p) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) *
          (((ε : ℂ) ^ 2 * (κ : ℂ) ^ 2) *
            (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ))
        = (ε : ℂ) * (κ : ℂ) * ((2 * (κ : ℂ) ^ 2 * (ε : ℂ) ^ 2) *
            A (lorentzTheta q p, lorentzThetaBar q p) *
            (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ)) *
            Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by ring
      _ = (ε : ℂ) * (κ : ℂ) * (((genericAlpha a₃ a₄ : ℂ) * (ε : ℂ) ^ 2) *
            A (lorentzTheta q p, lorentzThetaBar q p) *
            (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ)) *
            Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
          rw [h2k]
  have hsurj : Function.Surjective (fun p : ℝ × ℝ ↦ (lorentzTheta q p, lorentzThetaBar q p)) := by
    intro r
    refine ⟨(Real.sqrt (q ^ 2 + 1) * r.2 - q * r.1, q * r.2 - Real.sqrt (q ^ 2 + 1) * r.1), ?_⟩
    have hsq : Real.sqrt (q ^ 2 + 1) ^ 2 = q ^ 2 + 1 := sqrt_sq_add_one_sq q
    ext
    · simp only [lorentzTheta_apply]
      calc
        q * (Real.sqrt (q ^ 2 + 1) * r.2 - q * r.1) -
            Real.sqrt (q ^ 2 + 1) * (q * r.2 - Real.sqrt (q ^ 2 + 1) * r.1)
          = (Real.sqrt (q ^ 2 + 1) ^ 2 - q ^ 2) * r.1 := by ring
        _ = ((q ^ 2 + 1) - q ^ 2) * r.1 := by rw [hsq]
        _ = r.1 := by ring
    · simp only [lorentzThetaBar_apply]
      calc
        Real.sqrt (q ^ 2 + 1) * (Real.sqrt (q ^ 2 + 1) * r.2 - q * r.1) -
            q * (q * r.2 - Real.sqrt (q ^ 2 + 1) * r.1)
          = (Real.sqrt (q ^ 2 + 1) ^ 2 - q ^ 2) * r.2 := by ring
        _ = ((q ^ 2 + 1) - q ^ 2) * r.2 := by rw [hsq]
        _ = r.2 := by ring
  constructor
  · intro hPsi r
    obtain ⟨p, hp⟩ := hsurj r
    have h1 : lorentzTheta q p = r.1 := congrArg Prod.fst hp
    have h2 : lorentzThetaBar q p = r.2 := congrArg Prod.snd hp
    have hp0 := hPsi p
    rw [hleft p, hright p, show (lorentzTheta q p, lorentzThetaBar q p) = r from hp] at hp0
    have hexp : Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    exact mul_left_cancel₀ hfac (mul_right_cancel₀ hexp hp0)
  · intro hA_eq p
    rw [hleft p, hright p, hA_eq (lorentzTheta q p, lorentzThetaBar q p)]

/-- Universal stationary `Q`-ball solution of `(\partial^2 + 1)\Psi = 2\Psi|\Psi|^2` (Eq. 466):
`\Psi(x, t) = \frac{\lambda}{\cosh(\lambda x)} \exp(i\sqrt{1 - \lambda^2} t)`. -/
def stationaryQBall (lam : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((lam * (Real.cosh (lam * p.1))⁻¹ : ℝ) : ℂ) *
    Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ))

theorem stationaryQBall_def (lam : ℝ) (p : ℝ × ℝ) :
    stationaryQBall lam p =
      ((lam * (Real.cosh (lam * p.1))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ)) := rfl

@[simp]
theorem stationaryQBall_apply (lam : ℝ) (p : ℝ × ℝ) :
    stationaryQBall lam p =
      ((lam * (Real.cosh (lam * p.1))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ)) := rfl

theorem contDiff_stationaryQBall (lam : ℝ) : ContDiff ℝ ⊤ (stationaryQBall lam) := by
  have hf : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (lam * (Real.cosh (lam * p.1))⁻¹ : ℝ)) :=
    contDiff_const.mul ((contDiff_inv_cosh_mul lam).comp contDiff_fst)
  have hg1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ((p.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hg2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      (Complex.I * ((Real.sqrt (1 - lam ^ 2) : ℝ) : ℂ)) * (p.2 : ℂ)) :=
    contDiff_const.mul hg1
  have hg : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ))) := by
    have heq : (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ))) =
        fun p : ℝ × ℝ ↦
          Complex.exp ((Complex.I * ((Real.sqrt (1 - lam ^ 2) : ℝ) : ℂ)) * (p.2 : ℂ)) := by
      ext p; rw [mul_assoc]
    rw [heq]
    exact Complex.contDiff_exp.comp hg2
  have heq : stationaryQBall lam = fun p : ℝ × ℝ ↦
      ((lam * (Real.cosh (lam * p.1))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ)) := rfl
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp hf).mul hg

theorem stationaryQBall_normSq (lam : ℝ) (p : ℝ × ℝ) :
    Complex.normSq (stationaryQBall lam p) = lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2 := by
  simp only [stationaryQBall_apply, Complex.normSq_mul, Complex.normSq_ofReal]
  have hre : (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ)).re = 0 := by simp
  have hce : Complex.normSq
      (Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, hre, Real.exp_zero, one_pow]
  rw [hce, mul_one]
  ring

theorem stationaryQBall_abs_le {lam : ℝ} (p : ℝ × ℝ) :
    ‖stationaryQBall lam p‖ ≤ |lam| := by
  rw [stationaryQBall_apply, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hre : (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ)).re = 0 := by simp
  have hce : ‖Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [hce, mul_one, abs_mul, abs_inv, abs_of_pos (Real.cosh_pos _)]
  have hge : 1 ≤ Real.cosh (lam * p.1) := Real.one_le_cosh _
  calc
    |lam| * (Real.cosh (lam * p.1))⁻¹ ≤ |lam| * 1 := by
      gcongr; exact inv_le_one_of_one_le₀ hge
    _ = |lam| := mul_one _

/-- Exact PDE verification (Eq. 456, 466): for `|\lambda| \le 1`, `stationaryQBall lam` solves
the universal `Q`-ball equation `(\partial^2 + 1)\Psi = 2\Psi|\Psi|^2` everywhere on `ℝ^2`. -/
theorem stationaryQBall_solves_universal_eq {lam : ℝ} (hlam : |lam| ≤ 1) (p : ℝ × ℝ) :
    kleinGordonOp (stationaryQBall lam) p =
      2 * stationaryQBall lam p * (Complex.normSq (stationaryQBall lam p) : ℂ) := by
  let f : ℝ → ℝ := fun x ↦ lam * (Real.cosh (lam * x))⁻¹
  have hf : ContDiff ℝ 2 f :=
    (contDiff_const.mul (contDiff_inv_cosh_mul lam)).of_le (by simp)
  have hω : 1 - Real.sqrt (1 - lam ^ 2) ^ 2 = lam ^ 2 := by
    have hnn : 0 ≤ 1 - lam ^ 2 := by
      have := sq_le_one_iff_abs_le_one lam |>.mpr hlam
      linarith
    rw [Real.sq_sqrt hnn]
    ring
  have hdd : deriv (deriv f) p.1 =
      lam ^ 2 * f p.1 - 2 * f p.1 ^ 3 := by
    have hd1 : deriv f = fun x ↦ lam * deriv (fun y ↦ (Real.cosh (lam * y))⁻¹) x := by
      ext x
      have hc := ((contDiff_inv_cosh_mul lam).differentiable (by decide)) x
      exact (hc.hasDerivAt.const_mul lam).deriv
    have hd2 : deriv (deriv f) p.1 =
        lam * deriv (deriv (fun y ↦ (Real.cosh (lam * y))⁻¹)) p.1 := by
      rw [hd1]
      have hc := ((contDiff_inv_cosh_mul lam).of_le le_top :
        ContDiff ℝ 2 _).differentiable_deriv_two p.1
      exact (hc.hasDerivAt.const_mul lam).deriv
    rw [hd2, secondDeriv_inv_cosh_mul]
    simp only [f]
    ring
  have hkg := kleinGordonOp_real_mul_cexp_time hf (Real.sqrt (1 - lam ^ 2)) p
  have hsub : (1 - Real.sqrt (1 - lam ^ 2) ^ 2) * f p.1 - deriv (deriv f) p.1 =
      2 * f p.1 * (lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2) := by
    rw [hω, hdd]
    simp only [f]
    ring
  have hnorm : Complex.normSq (stationaryQBall lam p) = lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2 :=
    stationaryQBall_normSq lam p
  rw [show stationaryQBall lam = fun r ↦ (f r.1 : ℂ) *
      Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * r.2 : ℂ)) from rfl]
  rw [hkg, hsub]
  have hPsi_p : ((f p.1 : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ)) =
      stationaryQBall lam p := rfl
  have hn_p : Complex.normSq (((f p.1 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ))) =
      lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2 := hnorm
  rw [hn_p]
  push_cast
  ring

/-! ### 4. Minimal-Subtraction Derivation, Universal Lagrangian, and RG Fixed Point
(Eqs. 402–470) -/

private lemma partialX_mul_complex {f g : ℝ × ℝ → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    partialX (fun q ↦ f q * g q) p = partialX f p * g p + f p * partialX g p := by
  have h1 : HasDerivAt (fun x ↦ f (x, p.2)) (partialX f p) p.1 :=
    ((hf (p.1, p.2)).comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))).hasDerivAt
  have h2 : HasDerivAt (fun x ↦ g (x, p.2)) (partialX g p) p.1 :=
    ((hg (p.1, p.2)).comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))).hasDerivAt
  exact (h1.mul h2).deriv

private lemma partialT_mul_complex {f g : ℝ × ℝ → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    partialT (fun q ↦ f q * g q) p = partialT f p * g p + f p * partialT g p := by
  have h1 : HasDerivAt (fun t ↦ f (p.1, t)) (partialT f p) p.2 :=
    ((hf (p.1, p.2)).comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)).hasDerivAt
  have h2 : HasDerivAt (fun t ↦ g (p.1, t)) (partialT g p) p.2 :=
    ((hg (p.1, p.2)).comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)).hasDerivAt
  exact (h1.mul h2).deriv

/-- Holomorphic third-order bare expansion `\phi_{B,C} = \varepsilon \phi_{1,C} +`
`\varepsilon^2 \phi_{2,C} + \varepsilon^3 \phi_{3,C}` (Eq. 396). -/
def genericBareSolC (ε a₃ a₄ q : ℝ) (A₀ : ℂ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (ε : ℂ) * genericPhi1C q A₀ p +
    (ε : ℂ) ^ 2 * genericPhi2C a₃ q A₀ p +
    (ε : ℂ) ^ 3 * genericPhi3C a₃ a₄ q A₀ S p

/-- Holomorphic third-order renormalized expansion `\phi_{R,C}` (Eq. 446). -/
def genericRenormSolTruncC (ε a₃ a₄ q : ℝ) (A : ℂ) (p : ℝ × ℝ) : ℂ :=
  (ε : ℂ) * A * Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) +
    (ε : ℂ) ^ 2 * (-((a₃ : ℂ) / 3) * A ^ 2 *
        Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) +
      (a₃ : ℂ) * (Complex.normSq A : ℂ)) +
    (ε : ℂ) ^ 3 * (((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) * A ^ 3 *
      Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)))

/-- Bare-to-dressed substitution and minimal subtraction `S₀ = S` (Eqs. 402–411, 446):
redefining `A₀ = A (1 - \varepsilon^2 \alpha S₀ |A|^2)` in `genericBareSolC` turns the secular
term into `\varepsilon^3 \alpha A |A|^2 (S - S₀) e^{i\theta}` up to an explicit `O(\varepsilon^4)`
remainder; setting `S₀ = S` eliminates all `O(\varepsilon^3)` secular terms and recovers
`genericRenormSolTruncC` up to `O(\varepsilon^4)`. -/
theorem genericBareSolC_renorm_subst (ε a₃ a₄ q : ℝ) (A : ℂ) (S S₀ : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) :
    let α : ℂ := (genericAlpha a₃ a₄ : ℂ)
    let Sv := S (lorentzTheta q p, lorentzThetaBar q p)
    let S₀v := S₀ (lorentzTheta q p, lorentzThetaBar q p)
    let e1 := Complex.exp (Complex.I * (lorentzTheta q p : ℂ))
    let A₀ := A * (1 - (ε : ℂ) ^ 2 * α * S₀v * (Complex.normSq A : ℂ))
    ∃ R₄ R₅ R₆ R₇ R₉ : ℂ,
      genericBareSolC ε a₃ a₄ q A₀ S p -
        (genericRenormSolTruncC ε a₃ a₄ q A p +
          (ε : ℂ) ^ 3 * α * A * (Complex.normSq A : ℂ) * (Sv - S₀v) * e1) =
      (ε : ℂ) ^ 4 * R₄ + (ε : ℂ) ^ 5 * R₅ + (ε : ℂ) ^ 6 * R₆ +
        (ε : ℂ) ^ 7 * R₇ + (ε : ℂ) ^ 9 * R₉ := by
  intro α Sv S₀v e1 A₀
  have he2 : Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 2 := by
    dsimp [e1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have he3 : Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 3 := by
    dsimp [e1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  let nA : ℂ := (Complex.normSq A : ℂ)
  let δ : ℂ := α * S₀v * nA
  have hns : (Complex.normSq A₀ : ℂ) =
      nA * (1 - (ε : ℂ) ^ 2 * (δ + star δ) + (ε : ℂ) ^ 4 * (δ * star δ)) := by
    have hmul : A₀ * star A₀ = (Complex.normSq A₀ : ℂ) := Complex.mul_conj A₀
    have hA : A * star A = nA := Complex.mul_conj A
    have hstar : star (1 - (ε : ℂ) ^ 2 * δ) = 1 - (ε : ℂ) ^ 2 * star δ := by
      change (starRingEnd ℂ) (1 - (ε : ℂ) ^ 2 * δ) = 1 - (ε : ℂ) ^ 2 * starRingEnd ℂ δ
      rw [map_sub, map_one, map_mul, map_pow, Complex.conj_ofReal]
    have hA₀ : A₀ = A * (1 - (ε : ℂ) ^ 2 * δ) := by simp only [A₀, δ, nA]; ring
    rw [← hmul, hA₀]
    change (A * (1 - (ε : ℂ) ^ 2 * δ)) * starRingEnd ℂ (A * (1 - (ε : ℂ) ^ 2 * δ)) = _
    rw [map_mul]
    change (A * (1 - (ε : ℂ) ^ 2 * δ)) * (star A * star (1 - (ε : ℂ) ^ 2 * δ)) = _
    rw [hstar]
    calc (A * (1 - (ε : ℂ) ^ 2 * δ)) * (star A * (1 - (ε : ℂ) ^ 2 * star δ))
        = (A * star A) * (1 - (ε : ℂ) ^ 2 * (δ + star δ) + (ε : ℂ) ^ 4 * (δ * star δ)) := by
          ring
      _ = nA * (1 - (ε : ℂ) ^ 2 * (δ + star δ) + (ε : ℂ) ^ 4 * (δ * star δ)) := by rw [hA]
  refine ⟨
    (-((a₃ : ℂ) / 3) * (-2 * A ^ 2 * δ) * e1 ^ 2 + (a₃ : ℂ) * (-(nA * (δ + star δ)))),
    (((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) * (-3 * A ^ 3 * δ) * e1 ^ 3 +
      α * Sv * e1 * (-(A * δ * nA) - A * nA * (δ + star δ))),
    (-((a₃ : ℂ) / 3) * (A ^ 2 * δ ^ 2) * e1 ^ 2 + (a₃ : ℂ) * (nA * (δ * star δ))),
    (((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) * (3 * A ^ 3 * δ ^ 2) * e1 ^ 3 +
      α * Sv * e1 * (A * nA * (δ * star δ) + A * δ * nA * (δ + star δ))),
    (((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) * (-(A ^ 3 * δ ^ 3)) * e1 ^ 3 +
      α * Sv * e1 * (-(A * δ * nA * (δ * star δ)))),
    ?_⟩
  simp only [genericBareSolC, genericRenormSolTruncC, genericPhi1C, genericPhi2C, genericPhi3C]
  rw [hns]
  change (ε : ℂ) * (A₀ * e1) + (ε : ℂ) ^ 2 * (-((a₃ : ℂ) / 3) * A₀ ^ 2 *
        Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) +
      (a₃ : ℂ) * (nA * (1 - (ε : ℂ) ^ 2 * (δ + star δ) + (ε : ℂ) ^ 4 * (δ * star δ)))) +
      (ε : ℂ) ^ 3 * (((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) * A₀ ^ 3 *
          Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) +
        α * A₀ * (nA * (1 - (ε : ℂ) ^ 2 * (δ + star δ) + (ε : ℂ) ^ 4 * (δ * star δ))) *
          Sv * e1) -
      ((ε : ℂ) * A * e1 + (ε : ℂ) ^ 2 * (-((a₃ : ℂ) / 3) * A ^ 2 *
          Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) + (a₃ : ℂ) * nA) +
        (ε : ℂ) ^ 3 * (((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) * A ^ 3 *
          Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ))) +
        (ε : ℂ) ^ 3 * α * A * nA * (Sv - S₀v) * e1) = _
  rw [he2, he3]
  dsimp [A₀, δ]
  ring

/-- Minimal-subtraction derivation of the RG PDE (Eqs. 424–438): if the dressed amplitude
`A(\theta_0, \bar{\theta}_0)` satisfies the first-order scale-independence RG equations
`\partial_{\theta_0} A = f \partial_{\theta_0} S_0`,
`\partial_{\bar{\theta}_0} A = f \partial_{\bar{\theta}_0} S_0` where
`f = \alpha \varepsilon^2 A |A|^2`, then applying `rgSecularOp` produces
`f \cdot \mathrm{rgSecularOp}(S_0)` plus the `O(\varepsilon^4)` cross-gradient remainder
`\partial_1 f \partial_1 S_0 - \partial_2 f \partial_2 S_0`; when `rgSecularOp S_0 = 1`
(Eq. 379), the leading `O(\varepsilon^2)` term equals `\alpha \varepsilon^2 A |A|^2`
independently of `S_0` (Eq. 441). -/
theorem genericRGPE_min_sub {ε a₃ a₄ : ℝ} {A S₀ : ℝ × ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (hS₀ : ContDiff ℝ 2 S₀)
    (hx : partialX A = fun r ↦ ((genericAlpha a₃ a₄ * ε ^ 2 : ℝ) : ℂ) * A r *
      (Complex.normSq (A r) : ℂ) * partialX S₀ r)
    (ht : partialT A = fun r ↦ ((genericAlpha a₃ a₄ * ε ^ 2 : ℝ) : ℂ) * A r *
      (Complex.normSq (A r) : ℂ) * partialT S₀ r)
    (r : ℝ × ℝ) :
    let f : ℝ × ℝ → ℂ := fun q ↦
      ((genericAlpha a₃ a₄ * ε ^ 2 : ℝ) : ℂ) * A q * (Complex.normSq (A q) : ℂ)
    rgSecularOp A r = f r * rgSecularOp S₀ r +
      (partialX f r * partialX S₀ r - partialT f r * partialT S₀ r) := by
  intro f
  have hns : (fun q : ℝ × ℝ ↦ (Complex.normSq (A q) : ℂ)) = fun q ↦ A q * star (A q) := by
    ext q
    change (Complex.normSq (A q) : ℂ) = A q * starRingEnd ℂ (A q)
    exact (Complex.mul_conj (A q)).symm
  have hAstar : ContDiff ℝ 1 (fun q ↦ star (A q)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hA
  have hf : Differentiable ℝ f := by
    have heq : f = fun q ↦ ((genericAlpha a₃ a₄ * ε ^ 2 : ℝ) : ℂ) * A q * (A q * star (A q)) := by
      ext q; simp only [f]; rw [congrFun hns q]
    rw [heq]
    exact ((contDiff_const.mul hA).mul (hA.mul hAstar)).differentiable (by norm_num)
  have hS₀x : Differentiable ℝ (partialX S₀) :=
    (contDiff_partialX (n := 1) hS₀).differentiable (by norm_num)
  have hS₀t : Differentiable ℝ (partialT S₀) :=
    (contDiff_partialT (n := 1) hS₀).differentiable (by norm_num)
  have hxx : partialX (partialX A) r =
      partialX f r * partialX S₀ r + f r * partialX (partialX S₀) r := by
    rw [hx]
    exact partialX_mul_complex hf hS₀x r
  have htt : partialT (partialT A) r =
      partialT f r * partialT S₀ r + f r * partialT (partialT S₀) r := by
    rw [ht]
    exact partialT_mul_complex hf hS₀t r
  have hx1 : partialX A r = f r * partialX S₀ r := congrFun hx r
  rw [rgSecularOp_apply, hxx, htt, hx1, rgSecularOp_apply]
  ring

/-- Universal `|\Psi|^4` `Q`-ball Lagrangian density (Eq. 460):
`\mathcal{L}(\Psi) = |\partial_t \Psi|^2 - |\partial_x \Psi|^2 - |\Psi|^2 + |\Psi|^4`. -/
def universalQBallLagrangian (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  Complex.normSq (partialT Ψ p) - Complex.normSq (partialX Ψ p) -
    Complex.normSq (Ψ p) + (Complex.normSq (Ψ p)) ^ 2

theorem universalQBallLagrangian_apply (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    universalQBallLagrangian Ψ p =
      Complex.normSq (partialT Ψ p) - Complex.normSq (partialX Ψ p) -
        Complex.normSq (Ψ p) + (Complex.normSq (Ψ p)) ^ 2 := rfl

/-- First-order monochromatic complex wave `\Psi_1 = A_0 e^{i\theta}` in the RGPE expansion
of Eq. (456) itself (Eq. 470). -/
def universalQBallPhi1 (q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) : ℂ :=
  A₀ * Complex.exp (Complex.I * (lorentzTheta q p : ℂ))

/-- Third-order resonant correction `\Psi_3 = 2 A_0 |A_0|^2 S(\theta, \bar{\theta}) e^{i\theta}`
for the complex RGPE expansion of `(\partial^2 + 1)\Psi = 2\Psi|\Psi|^2` (Eq. 470). -/
def universalQBallPhi3 (q : ℝ) (A₀ : ℂ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  2 * A₀ * (Complex.normSq A₀ : ℂ) * S (lorentzTheta q p, lorentzThetaBar q p) *
    Complex.exp (Complex.I * (lorentzTheta q p : ℂ))

theorem kleinGordonOp_universalQBallPhi1 (q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) :
    kleinGordonOp (universalQBallPhi1 q A₀) p = 0 := by
  have heq : universalQBallPhi1 q A₀ = fun r ↦
      A₀ * Complex.exp ((1 : ℤ) * Complex.I * (lorentzTheta q r : ℂ)) := by
    ext r; simp [universalQBallPhi1]
  rw [heq, kleinGordonOp_const_mul, kleinGordonOp_cexp_harmonic 1 q p]
  simp

theorem kleinGordonOp_universalQBallPhi3 (q : ℝ) (A₀ : ℂ) {S : ℝ × ℝ → ℂ}
    (hSc : ContDiff ℝ 2 S) (hS : ∀ r, rgSecularOp S r = 1) (p : ℝ × ℝ) :
    kleinGordonOp (universalQBallPhi3 q A₀ S) p =
      2 * universalQBallPhi1 q A₀ p *
        (Complex.normSq (universalQBallPhi1 q A₀ p) : ℂ) := by
  have heq : universalQBallPhi3 q A₀ S = fun r ↦
      (2 * A₀ * (Complex.normSq A₀ : ℂ)) *
        (S (lorentzTheta q r, lorentzThetaBar q r) *
          Complex.exp (Complex.I * (lorentzTheta q r : ℂ))) := by
    ext r; simp only [universalQBallPhi3]; ring
  rw [heq, kleinGordonOp_const_mul, kleinGordonOp_mul_cexp_lorentz q hSc p, hS _, one_mul]
  have hns : Complex.normSq (universalQBallPhi1 q A₀ p) = Complex.normSq A₀ := by
    simp only [universalQBallPhi1, Complex.normSq_mul]
    have hre : (Complex.I * (lorentzTheta q p : ℂ)).re = 0 := by simp
    have hce : Complex.normSq (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, hre, Real.exp_zero, one_pow]
    rw [hce, mul_one]
  rw [hns]
  simp only [universalQBallPhi1]
  ring

/-- Unit-scale complex dressed envelope `\tilde{\Psi} = \varepsilon A(\theta, \bar{\theta})`
`\exp(i\theta)` generated by applying RGPE directly to `(\partial^2 + 1)\Psi = 2\Psi|\Psi|^2`
(Eq. 470). -/
def universalQBallDressedPsi (ε q : ℝ) (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (ε : ℂ) * A (lorentzTheta q p, lorentzThetaBar q p) *
    Complex.exp (Complex.I * (lorentzTheta q p : ℂ))

/-- Fixed-point theorem for Eq. (456) under direct complex RGPE (Eq. 470):
`\tilde{\Psi} = \varepsilon A e^{i\theta}` satisfies `(\partial^2 + 1)\tilde{\Psi} =`
`2\tilde{\Psi}|\tilde{\Psi}|^2` iff `A` satisfies the RG PDE
`rgSecularOp A = 2 \varepsilon^2 A |A|^2` emerging from `kleinGordonOp_universalQBallPhi3`. -/
theorem universalQBall_rg_fixed_point {A : ℝ × ℝ → ℂ} (hA : ContDiff ℝ 2 A)
    {ε q : ℝ} (hε : ε ≠ 0) :
    (∀ r, kleinGordonOp (universalQBallDressedPsi ε q A) r =
        2 * universalQBallDressedPsi ε q A r *
          (Complex.normSq (universalQBallDressedPsi ε q A r) : ℂ)) ↔
      (∀ r, rgSecularOp A r = ((2 * ε ^ 2 : ℝ) : ℂ) * A r * (Complex.normSq (A r) : ℂ)) := by
  have hfac : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have heq : universalQBallDressedPsi ε q A = fun p ↦ (ε : ℂ) *
      (A (lorentzTheta q p, lorentzThetaBar q p) *
        Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) := by
    ext p; simp only [universalQBallDressedPsi]; ring
  have hnorm (p : ℝ × ℝ) :
      (Complex.normSq (universalQBallDressedPsi ε q A p) : ℂ) =
        ((ε ^ 2 : ℝ) : ℂ) * (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ) := by
    simp only [universalQBallDressedPsi, Complex.normSq_mul, Complex.normSq_ofReal]
    have hre : (Complex.I * (lorentzTheta q p : ℂ)).re = 0 := by simp
    have hce : Complex.normSq (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, hre, Real.exp_zero, one_pow]
    rw [hce, mul_one]; push_cast; ring
  have hleft (p : ℝ × ℝ) :
      kleinGordonOp (universalQBallDressedPsi ε q A) p =
        (ε : ℂ) * rgSecularOp A (lorentzTheta q p, lorentzThetaBar q p) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
    rw [heq, kleinGordonOp_const_mul, kleinGordonOp_mul_cexp_lorentz q hA p]; ring
  have hright (p : ℝ × ℝ) :
      2 * universalQBallDressedPsi ε q A p *
          (Complex.normSq (universalQBallDressedPsi ε q A p) : ℂ) =
        (ε : ℂ) * (((2 * ε ^ 2 : ℝ) : ℂ) * A (lorentzTheta q p, lorentzThetaBar q p) *
            (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ)) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
    rw [hnorm]; simp only [universalQBallDressedPsi]; push_cast; ring
  have hsurj : Function.Surjective (fun p : ℝ × ℝ ↦ (lorentzTheta q p, lorentzThetaBar q p)) := by
    intro r
    refine ⟨(Real.sqrt (q ^ 2 + 1) * r.2 - q * r.1, q * r.2 - Real.sqrt (q ^ 2 + 1) * r.1), ?_⟩
    have hsq : Real.sqrt (q ^ 2 + 1) ^ 2 = q ^ 2 + 1 := sqrt_sq_add_one_sq q
    ext
    · simp only [lorentzTheta_apply]
      calc q * (Real.sqrt (q ^ 2 + 1) * r.2 - q * r.1) -
            Real.sqrt (q ^ 2 + 1) * (q * r.2 - Real.sqrt (q ^ 2 + 1) * r.1)
          = (Real.sqrt (q ^ 2 + 1) ^ 2 - q ^ 2) * r.1 := by ring
        _ = (q ^ 2 + 1 - q ^ 2) * r.1 := by rw [hsq]
        _ = r.1 := by ring
    · simp only [lorentzThetaBar_apply]
      calc Real.sqrt (q ^ 2 + 1) * (Real.sqrt (q ^ 2 + 1) * r.2 - q * r.1) -
            q * (q * r.2 - Real.sqrt (q ^ 2 + 1) * r.1)
          = (Real.sqrt (q ^ 2 + 1) ^ 2 - q ^ 2) * r.2 := by ring
        _ = (q ^ 2 + 1 - q ^ 2) * r.2 := by rw [hsq]
        _ = r.2 := by ring
  constructor
  · intro hPsi r
    obtain ⟨p, hp⟩ := hsurj r
    dsimp only at hp
    have hp0 := hPsi p
    rw [hleft p, hright p, hp] at hp0
    exact mul_left_cancel₀ hfac (mul_right_cancel₀ (Complex.exp_ne_zero _) hp0)
  · intro hA_eq p
    rw [hleft p, hright p, hA_eq (lorentzTheta q p, lorentzThetaBar q p)]

end UniversalQBall

end Papers.arxiv_2502_09136
