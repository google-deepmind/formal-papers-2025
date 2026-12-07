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

public import Papers.arxiv_2502_09136.HigherOrderRGPE

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Section 6 (Part 2): Fifth-Order RGPE Perturbation Hierarchy

Formalizes the fifth-order perturbation hierarchy and harmonic-balance PDE system from Section 6
of *Oscillons from $Q$-balls* (`arXiv:2502.09136v2`, Eqs. 987–1024):
* Harmonic coefficients `\alpha_2, \beta_2, \alpha_3, \alpha_4, \alpha_5` (Eqs. 1009–1011).
* Higher-harmonic secular operator `harmonicSecularOp` and Lorentz-coordinate identity
  `kleinGordonOp_mul_cexp_harmonic_lorentz`.
* Bare expansion fields `\phi_3, \phi_4, \phi_5` (`hoPhi3`, `hoPhi4`, `hoPhi5`, Eqs. 1001–1005)
  and exact algebraic harmonic-balance theorems `hoOrder4_harmonic_balance` and
  `hoOrder5_harmonic_balance`.
* Order-by-order PDE verifications `kleinGordonOp_hoPhi3`, `kleinGordonOp_hoPhi4`, and
  `kleinGordonOp_hoPhi5` solving `(\partial^2 + 1)\phi = a_3\phi^2 + a_4\phi^3 + a_5\phi^4 +`
  `a_6\phi^5` up to `\varepsilon^5` (Eqs. 1015–1024).

The minimal-subtraction RG flow and higher-order dressing live in `HigherOrderMinSub.lean`; the
sine-Gordon breather `O(\lambda^3)` match lives in `HigherOrderBreatherMatch.lean`; and the
cubic `O(\lambda^3)` expansion match lives in `HigherOrderCubicMatch.lean`.

## Source correspondence

* `RG_oscillon_long_v9.tex` (`arXiv:2502.09136v2`), Section 6, Eqs. (987)–(1024).

## Formalization Notes

* Eq. (1020): in the forcing for `\mathcal{S}_5`, the paper writes `2 a_3 (\mathcal{S}_3 +`
  `\mathcal{S}_2)` whereas `\phi_4` contains `\frac{1}{2}|A_0|^4 (\mathcal{S}_3 +`
  `\bar{\mathcal{S}}_3)`, so the `e^{i\theta}` projection of `2 a_3 \phi_1 \phi_4` gives
  `a_3 (\mathcal{S}_3 + \bar{\mathcal{S}}_3 + 2 \mathcal{S}_2)`, which equals
  `2 a_3 (\mathcal{S}_3 + \mathcal{S}_2)` whenever `\mathcal{S}_3` is real (consistent with
  Eq. 1017).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2502_09136

/-! ### 1. Fifth-Order Bare Expansion Coefficients and Secular System (Eqs. 987–1024) -/

section FifthOrderBareHierarchy

/-- Second-harmonic bare coefficient `\alpha_2 = -a_3 / 3` (Eq. 1009). -/
def hoAlpha2 (a₃ : ℝ) : ℝ := -(a₃ / 3)

theorem hoAlpha2_def (a₃ : ℝ) : hoAlpha2 a₃ = -(a₃ / 3) := rfl

/-- Zeroth-harmonic bare coefficient `\beta_2 = 2 a_3` (Eq. 1009). -/
def hoBeta2 (a₃ : ℝ) : ℝ := 2 * a₃

theorem hoBeta2_def (a₃ : ℝ) : hoBeta2 a₃ = 2 * a₃ := rfl

/-- Third-harmonic bare coefficient `\alpha_3 = (2 a_3^2 - 3 a_4) / 24` (Eq. 1009). -/
def hoAlpha3 (a₃ a₄ : ℝ) : ℝ := (2 * a₃ ^ 2 - 3 * a₄) / 24

theorem hoAlpha3_def (a₃ a₄ : ℝ) : hoAlpha3 a₃ a₄ = (2 * a₃ ^ 2 - 3 * a₄) / 24 := rfl

/-- Fourth-harmonic bare coefficient
`\alpha_4 = (-10 a_3^3 + 45 a_3 a_4 - 36 a_5) / 540` (Eq. 1010). -/
def hoAlpha4 (a₃ a₄ a₅ : ℝ) : ℝ := (-10 * a₃ ^ 3 + 45 * a₃ * a₄ - 36 * a₅) / 540

theorem hoAlpha4_def (a₃ a₄ a₅ : ℝ) :
    hoAlpha4 a₃ a₄ a₅ = (-10 * a₃ ^ 3 + 45 * a₃ * a₄ - 36 * a₅) / 540 := rfl

/-- Fifth-harmonic bare coefficient
`\alpha_5 = \frac{5 a_3^4}{1296} - \frac{5 a_3^2 a_4}{144} + \frac{a_4^2}{64} +`
`\frac{11 a_3 a_5}{180} - \frac{a_6}{24}` (Eq. 1011). -/
def hoAlpha5 (a₃ a₄ a₅ a₆ : ℝ) : ℝ :=
  5 * a₃ ^ 4 / 1296 - 5 * a₃ ^ 2 * a₄ / 144 + a₄ ^ 2 / 64 + 11 * a₃ * a₅ / 180 - a₆ / 24

theorem hoAlpha5_def (a₃ a₄ a₅ a₆ : ℝ) :
    hoAlpha5 a₃ a₄ a₅ a₆ =
      5 * a₃ ^ 4 / 1296 - 5 * a₃ ^ 2 * a₄ / 144 + a₄ ^ 2 / 64 +
        11 * a₃ * a₅ / 180 - a₆ / 24 := rfl

/-- Higher-harmonic secular operator `(\partial^2 + 1)(f e^{k i\theta}) =`
`(2 k i \partial_\theta f + \partial^2 f + (1 - k^2) f) e^{k i\theta}` expressed in Lorentz
characteristic coordinates `(\theta, \bar{\theta})` (Eqs. 1015–1020). -/
def harmonicSecularOp (k : ℤ) (f : ℝ × ℝ → ℂ) (r : ℝ × ℝ) : ℂ :=
  2 * (k : ℂ) * Complex.I * partialX f r +
    (partialX (partialX f) r - partialT (partialT f) r) +
    ((1 - (k : ℂ) ^ 2)) * f r

theorem harmonicSecularOp_apply (k : ℤ) (f : ℝ × ℝ → ℂ) (r : ℝ × ℝ) :
    harmonicSecularOp k f r =
      2 * (k : ℂ) * Complex.I * partialX f r +
        (partialX (partialX f) r - partialT (partialT f) r) +
        ((1 - (k : ℂ) ^ 2)) * f r := rfl

/-- Master differential identity for higher harmonics in characteristic coordinates:
`(\partial^2 + 1)(f(\theta, \bar{\theta}) e^{k i\theta}) =`
`(2 k i \partial_\theta f + (\partial_\theta^2 - \partial_{\bar{\theta}}^2) f + (1 - k^2) f)`
`e^{k i\theta}`. -/
theorem kleinGordonOp_mul_cexp_harmonic_lorentz (k : ℤ) (q : ℝ) {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) :
    kleinGordonOp (fun r ↦ f (lorentzTheta q r, lorentzThetaBar q r) *
        Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q r : ℂ))) p =
      harmonicSecularOp k f (lorentzTheta q p, lorentzThetaBar q p) *
        Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ)) := by
  have h1 := kleinGordonOp_mul_cexp_harmonic k q hf p
  rw [h1, harmonicSecularOp]
  ring

private lemma contDiff_cexp_lor' (k : ℤ) (q : ℝ) :
    ContDiff ℝ 2 (fun r : ℝ × ℝ ↦
      Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q r : ℂ))) := by
  have hθ : ContDiff ℝ ⊤ (fun r : ℝ × ℝ ↦ ((lorentzTheta q r : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_lorentzTheta q)
  exact (Complex.contDiff_exp.comp (contDiff_const.mul hθ)).of_le le_top

private lemma cexp_lor_star' (k : ℤ) (q : ℝ) (p : ℝ × ℝ) :
    star (Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ))) =
      Complex.exp ((-(k : ℤ) : ℂ) * Complex.I * (lorentzTheta q p : ℂ)) := by
  have h : star ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ)) =
      (-(k : ℤ) : ℂ) * Complex.I * (lorentzTheta q p : ℂ) := by
    change (starRingEnd ℂ) ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ)) = _
    rw [map_mul, map_mul, map_intCast, Complex.conj_I, Complex.conj_ofReal]
    ring
  change (starRingEnd ℂ) (Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ))) = _
  rw [← Complex.exp_conj]
  exact congrArg Complex.exp h

private lemma contDiff_conj' {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun r ↦ star (f r)) := by
  change ContDiff ℝ 2 (fun r ↦ Complex.conjCLE (f r))
  exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp hf

private lemma ofReal_re_add_star' (z : ℂ) : ((z + star z).re : ℂ) = z + star z := by
  refine Complex.ext (by simp) ?_
  change 0 = (z + starRingEnd ℂ z).im
  simp

private lemma mul_star_eq_normSq' (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  change z * starRingEnd ℂ z = _
  exact Complex.mul_conj z

/-- Complex holomorphic half of the 3rd-order bare field `\phi_3` in the 5th-order hierarchy
(Eq. 1001): `\phi_{3,C} = \alpha_3 A_0^3 e^{3i\theta} + A_0 |A_0|^2 e^{i\theta} S_1`. -/
def hoPhi3C (a₃ a₄ q : ℝ) (A₀ : ℂ) (S₁ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (hoAlpha3 a₃ a₄ : ℂ) * A₀ ^ 3 * Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) +
    A₀ * (Complex.normSq A₀ : ℂ) * S₁ (lorentzTheta q p, lorentzThetaBar q p) *
      Complex.exp (Complex.I * (lorentzTheta q p : ℂ))

theorem hoPhi3C_apply (a₃ a₄ q : ℝ) (A₀ : ℂ) (S₁ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    hoPhi3C a₃ a₄ q A₀ S₁ p =
      (hoAlpha3 a₃ a₄ : ℂ) * A₀ ^ 3 * Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) +
        A₀ * (Complex.normSq A₀ : ℂ) * S₁ (lorentzTheta q p, lorentzThetaBar q p) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := rfl

/-- Third-order real bare field `\phi_3 = 2\,\mathrm{Re}(\phi_{3,C})` (Eq. 1001). -/
def hoPhi3 (a₃ a₄ q : ℝ) (A₀ : ℂ) (S₁ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (hoPhi3C a₃ a₄ q A₀ S₁ p + star (hoPhi3C a₃ a₄ q A₀ S₁ p)).re

/-- Complex holomorphic half of the 4th-order bare field `\phi_4` (Eq. 1002):
`\phi_{4,C} = \alpha_4 A_0^4 e^{4i\theta} + A_0^2 |A_0|^2 e^{2i\theta} S_2 +`
`\frac{1}{2} |A_0|^4 S_3`. -/
def hoPhi4C (a₃ a₄ a₅ q : ℝ) (A₀ : ℂ) (S₂ S₃ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (hoAlpha4 a₃ a₄ a₅ : ℂ) * A₀ ^ 4 * Complex.exp (4 * Complex.I * (lorentzTheta q p : ℂ)) +
    A₀ ^ 2 * (Complex.normSq A₀ : ℂ) * S₂ (lorentzTheta q p, lorentzThetaBar q p) *
      Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) +
    (1 / 2 : ℂ) * (Complex.normSq A₀ : ℂ) ^ 2 * S₃ (lorentzTheta q p, lorentzThetaBar q p)

theorem hoPhi4C_apply (a₃ a₄ a₅ q : ℝ) (A₀ : ℂ) (S₂ S₃ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    hoPhi4C a₃ a₄ a₅ q A₀ S₂ S₃ p =
      (hoAlpha4 a₃ a₄ a₅ : ℂ) * A₀ ^ 4 * Complex.exp (4 * Complex.I * (lorentzTheta q p : ℂ)) +
        A₀ ^ 2 * (Complex.normSq A₀ : ℂ) * S₂ (lorentzTheta q p, lorentzThetaBar q p) *
          Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) +
        (1 / 2 : ℂ) * (Complex.normSq A₀ : ℂ) ^ 2 * S₃ (lorentzTheta q p, lorentzThetaBar q p) :=
  rfl

/-- Fourth-order real bare field `\phi_4 = 2\,\mathrm{Re}(\phi_{4,C})` (Eq. 1002). -/
def hoPhi4 (a₃ a₄ a₅ q : ℝ) (A₀ : ℂ) (S₂ S₃ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (hoPhi4C a₃ a₄ a₅ q A₀ S₂ S₃ p + star (hoPhi4C a₃ a₄ a₅ q A₀ S₂ S₃ p)).re

/-- Complex holomorphic half of the 5th-order bare field `\phi_5` (Eq. 1004):
`\phi_{5,C} = \alpha_5 A_0^5 e^{5i\theta} + A_0^3 |A_0|^2 e^{3i\theta} S_4 +`
`A_0 |A_0|^4 e^{i\theta} S_5`. -/
def hoPhi5C (a₃ a₄ a₅ a₆ q : ℝ) (A₀ : ℂ) (S₄ S₅ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (hoAlpha5 a₃ a₄ a₅ a₆ : ℂ) * A₀ ^ 5 * Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ)) +
    A₀ ^ 3 * (Complex.normSq A₀ : ℂ) * S₄ (lorentzTheta q p, lorentzThetaBar q p) *
      Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) +
    A₀ * (Complex.normSq A₀ : ℂ) ^ 2 * S₅ (lorentzTheta q p, lorentzThetaBar q p) *
      Complex.exp (Complex.I * (lorentzTheta q p : ℂ))

theorem hoPhi5C_apply (a₃ a₄ a₅ a₆ q : ℝ) (A₀ : ℂ) (S₄ S₅ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    hoPhi5C a₃ a₄ a₅ a₆ q A₀ S₄ S₅ p =
      (hoAlpha5 a₃ a₄ a₅ a₆ : ℂ) * A₀ ^ 5 * Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ)) +
        A₀ ^ 3 * (Complex.normSq A₀ : ℂ) * S₄ (lorentzTheta q p, lorentzThetaBar q p) *
          Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) +
        A₀ * (Complex.normSq A₀ : ℂ) ^ 2 * S₅ (lorentzTheta q p, lorentzThetaBar q p) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := rfl

/-- Fifth-order real bare field `\phi_5 = 2\,\mathrm{Re}(\phi_{5,C})` (Eq. 1004). -/
def hoPhi5 (a₃ a₄ a₅ a₆ q : ℝ) (A₀ : ℂ) (S₄ S₅ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (hoPhi5C a₃ a₄ a₅ a₆ q A₀ S₄ S₅ p + star (hoPhi5C a₃ a₄ a₅ a₆ q A₀ S₄ S₅ p)).re

/-- Exact algebraic harmonic-balance identity for the 4th-order perturbation equation
`(\partial^2 + 1)\phi_4 = a_3 (2\phi_1\phi_3 + \phi_2^2) + 3 a_4 \phi_1^2 \phi_2 + a_5 \phi_1^4`
(Eqs. 1002, 1010, 1016, 1017): for any complex amplitude `A`, unimodular phase `E` (`E E^* = 1`),
and secular value `S_1`, the `e^{4i\theta}`, `e^{2i\theta}`, and `e^0` projections reproduce
Eqs. (1010), (1016), and (1017) identically. -/
theorem hoOrder4_harmonic_balance {a₃ a₄ a₅ : ℝ} {A Ab E Eb S₁ S₁b : ℂ}
    (hE : E * Eb = 1) :
    let al2 : ℂ := (hoAlpha2 a₃ : ℂ)
    let be2 : ℂ := (hoBeta2 a₃ : ℂ)
    let al3 : ℂ := (hoAlpha3 a₃ a₄ : ℂ)
    let al4 : ℂ := (hoAlpha4 a₃ a₄ a₅ : ℂ)
    let phi1 : ℂ := A * E + Ab * Eb
    let phi2 : ℂ := al2 * A ^ 2 * E ^ 2 + (be2 / 2) * A * Ab +
      al2 * Ab ^ 2 * Eb ^ 2 + (be2 / 2) * A * Ab
    let phi3 : ℂ := al3 * A ^ 3 * E ^ 3 + A ^ 2 * Ab * E * S₁ +
      al3 * Ab ^ 3 * Eb ^ 3 + A * Ab ^ 2 * Eb * S₁b
    let L2 : ℂ := 2 * (a₃ : ℂ) * S₁ + 4 * (a₅ : ℂ) + (15 / 4 : ℂ) * (a₃ : ℂ) * (a₄ : ℂ) -
      (7 / 6 : ℂ) * (a₃ : ℂ) ^ 3
    let L2b : ℂ := 2 * (a₃ : ℂ) * S₁b + 4 * (a₅ : ℂ) + (15 / 4 : ℂ) * (a₃ : ℂ) * (a₄ : ℂ) -
      (7 / 6 : ℂ) * (a₃ : ℂ) ^ 3
    let L3 : ℂ := 2 * (a₃ : ℂ) * (S₁ + S₁b) + 6 * (a₅ : ℂ) + 10 * (a₃ : ℂ) * (a₄ : ℂ) +
      (38 / 9 : ℂ) * (a₃ : ℂ) ^ 3
    (a₃ : ℂ) * (2 * phi1 * phi3 + phi2 ^ 2) + 3 * (a₄ : ℂ) * phi1 ^ 2 * phi2 +
        (a₅ : ℂ) * phi1 ^ 4 =
      (-15 * al4 * A ^ 4) * E ^ 4 + (-15 * al4 * Ab ^ 4) * Eb ^ 4 +
        (A ^ 3 * Ab * L2) * E ^ 2 + (A * Ab ^ 3 * L2b) * Eb ^ 2 +
        (A ^ 2 * Ab ^ 2 * L3) := by
  intro al2 be2 al3 al4 phi1 phi2 phi3 L2 L2b L3
  have hEne : E ≠ 0 := left_ne_zero_of_mul_eq_one hE
  apply mul_left_cancel₀ (pow_ne_zero 4 hEne)
  have hp1 : E * phi1 = A * E ^ 2 + Ab := by
    dsimp only [phi1]
    calc E * (A * E + Ab * Eb) = A * E ^ 2 + Ab * (E * Eb) := by ring
      _ = A * E ^ 2 + Ab := by rw [hE]; ring
  have hp2 : E ^ 2 * phi2 = al2 * A ^ 2 * E ^ 4 + be2 * A * Ab * E ^ 2 + al2 * Ab ^ 2 := by
    dsimp only [phi2]
    calc _ = al2 * A ^ 2 * E ^ 4 + be2 * A * Ab * E ^ 2 + al2 * Ab ^ 2 * (E * Eb) ^ 2 := by ring
      _ = _ := by rw [hE]; ring
  have hp3 : E ^ 3 * phi3 = al3 * A ^ 3 * E ^ 6 + A ^ 2 * Ab * E ^ 4 * S₁ +
      A * Ab ^ 2 * E ^ 2 * S₁b + al3 * Ab ^ 3 := by
    dsimp only [phi3]
    calc _ = al3 * A ^ 3 * E ^ 6 + A ^ 2 * Ab * E ^ 4 * S₁ +
          A * Ab ^ 2 * E ^ 2 * (E * Eb) * S₁b + al3 * Ab ^ 3 * (E * Eb) ^ 3 := by ring
      _ = _ := by rw [hE]; ring
  have hlhs : E ^ 4 * ((a₃ : ℂ) * (2 * phi1 * phi3 + phi2 ^ 2) +
        3 * (a₄ : ℂ) * phi1 ^ 2 * phi2 + (a₅ : ℂ) * phi1 ^ 4) =
      (a₃ : ℂ) * (2 * (E * phi1) * (E ^ 3 * phi3) + (E ^ 2 * phi2) ^ 2) +
        3 * (a₄ : ℂ) * (E * phi1) ^ 2 * (E ^ 2 * phi2) + (a₅ : ℂ) * (E * phi1) ^ 4 := by ring
  have hrhs : E ^ 4 * ((-15 * al4 * A ^ 4) * E ^ 4 + (-15 * al4 * Ab ^ 4) * Eb ^ 4 +
        (A ^ 3 * Ab * L2) * E ^ 2 + (A * Ab ^ 3 * L2b) * Eb ^ 2 + A ^ 2 * Ab ^ 2 * L3) =
      (-15 * al4 * A ^ 4) * E ^ 8 + (A ^ 3 * Ab * L2) * E ^ 6 + (A ^ 2 * Ab ^ 2 * L3) * E ^ 4 +
        (A * Ab ^ 3 * L2b) * E ^ 2 + (-15 * al4 * Ab ^ 4) := by
    calc _ = (-15 * al4 * A ^ 4) * E ^ 8 + (A ^ 3 * Ab * L2) * E ^ 6 +
          (A ^ 2 * Ab ^ 2 * L3) * E ^ 4 + (A * Ab ^ 3 * L2b) * E ^ 2 * (E * Eb) ^ 2 +
          (-15 * al4 * Ab ^ 4) * (E * Eb) ^ 4 := by ring
      _ = _ := by rw [hE]; ring
  rw [hlhs, hrhs, hp1, hp2, hp3]
  dsimp only [al2, be2, al3, al4, L2, L2b, L3, hoAlpha2, hoBeta2, hoAlpha3, hoAlpha4]
  push_cast
  ring

/-- Exact algebraic harmonic-balance identity for the 5th-order perturbation equation
`(\partial^2 + 1)\phi_5 = 2 a_3 (\phi_1\phi_4 + \phi_2\phi_3) + 3 a_4 (\phi_1^2\phi_3 +`
`\phi_1\phi_2^2) + 4 a_5 \phi_1^3 \phi_2 + a_6 \phi_1^5` (Eqs. 1004, 1011, 1018–1024):
for general complex `S_3` and conjugate `S_{3b}`, the `e^{i\theta}` projection gives
`a_3 (S_3 + S_{3b} + 2 S_2)`, which specializes to `2 a_3 (S_3 + S_2)` when `S_{3b} = S_3`. -/
theorem hoOrder5_harmonic_balance {a₃ a₄ a₅ a₆ : ℝ}
    {A Ab E Eb S₁ S₁b S₂ S₂b S₃ S₃b : ℂ} (hE : E * Eb = 1) :
    let al2 : ℂ := (hoAlpha2 a₃ : ℂ)
    let be2 : ℂ := (hoBeta2 a₃ : ℂ)
    let al3 : ℂ := (hoAlpha3 a₃ a₄ : ℂ)
    let al4 : ℂ := (hoAlpha4 a₃ a₄ a₅ : ℂ)
    let al5 : ℂ := (hoAlpha5 a₃ a₄ a₅ a₆ : ℂ)
    let phi1 : ℂ := A * E + Ab * Eb
    let phi2 : ℂ := al2 * A ^ 2 * E ^ 2 + (be2 / 2) * A * Ab +
      al2 * Ab ^ 2 * Eb ^ 2 + (be2 / 2) * A * Ab
    let phi3 : ℂ := al3 * A ^ 3 * E ^ 3 + A ^ 2 * Ab * E * S₁ +
      al3 * Ab ^ 3 * Eb ^ 3 + A * Ab ^ 2 * Eb * S₁b
    let phi4 : ℂ := al4 * A ^ 4 * E ^ 4 + A ^ 3 * Ab * E ^ 2 * S₂ +
      (1 / 2 : ℂ) * A ^ 2 * Ab ^ 2 * S₃ +
      al4 * Ab ^ 4 * Eb ^ 4 + A * Ab ^ 3 * Eb ^ 2 * S₂b + (1 / 2 : ℂ) * A ^ 2 * Ab ^ 2 * S₃b
    let L4 : ℂ := 2 * (a₃ : ℂ) * S₂ + (3 * (a₄ : ℂ) - (2 / 3 : ℂ) * (a₃ : ℂ) ^ 2) * S₁ +
      5 * (a₆ : ℂ) + (58 / 15 : ℂ) * (a₃ : ℂ) * (a₅ : ℂ) - (3 / 4 : ℂ) * (a₄ : ℂ) ^ 2 -
      (7 / 2 : ℂ) * (a₃ : ℂ) ^ 2 * (a₄ : ℂ) + (8 / 27 : ℂ) * (a₃ : ℂ) ^ 4
    let L4b : ℂ := 2 * (a₃ : ℂ) * S₂b + (3 * (a₄ : ℂ) - (2 / 3 : ℂ) * (a₃ : ℂ) ^ 2) * S₁b +
      5 * (a₆ : ℂ) + (58 / 15 : ℂ) * (a₃ : ℂ) * (a₅ : ℂ) - (3 / 4 : ℂ) * (a₄ : ℂ) ^ 2 -
      (7 / 2 : ℂ) * (a₃ : ℂ) ^ 2 * (a₄ : ℂ) + (8 / 27 : ℂ) * (a₃ : ℂ) ^ 4
    let L5 : ℂ := (a₃ : ℂ) * (S₃ + S₃b + 2 * S₂) +
      (3 * (a₄ : ℂ) - (2 / 3 : ℂ) * (a₃ : ℂ) ^ 2) * S₁b +
      (4 * (a₃ : ℂ) ^ 2 + 6 * (a₄ : ℂ)) * S₁ + 10 * (a₆ : ℂ) + (56 / 3 : ℂ) * (a₃ : ℂ) * (a₅ : ℂ) -
      (3 / 8 : ℂ) * (a₄ : ℂ) ^ 2 + 9 * (a₃ : ℂ) ^ 2 * (a₄ : ℂ) - (1 / 18 : ℂ) * (a₃ : ℂ) ^ 4
    let L5b : ℂ := (a₃ : ℂ) * (S₃ + S₃b + 2 * S₂b) +
      (3 * (a₄ : ℂ) - (2 / 3 : ℂ) * (a₃ : ℂ) ^ 2) * S₁ +
      (4 * (a₃ : ℂ) ^ 2 + 6 * (a₄ : ℂ)) * S₁b + 10 * (a₆ : ℂ) + (56 / 3 : ℂ) * (a₃ : ℂ) * (a₅ : ℂ) -
      (3 / 8 : ℂ) * (a₄ : ℂ) ^ 2 + 9 * (a₃ : ℂ) ^ 2 * (a₄ : ℂ) - (1 / 18 : ℂ) * (a₃ : ℂ) ^ 4
    2 * (a₃ : ℂ) * (phi1 * phi4 + phi2 * phi3) +
        3 * (a₄ : ℂ) * (phi1 ^ 2 * phi3 + phi1 * phi2 ^ 2) +
        4 * (a₅ : ℂ) * phi1 ^ 3 * phi2 + (a₆ : ℂ) * phi1 ^ 5 =
      (-24 * al5 * A ^ 5) * E ^ 5 + (-24 * al5 * Ab ^ 5) * Eb ^ 5 +
        (A ^ 4 * Ab * L4) * E ^ 3 + (A * Ab ^ 4 * L4b) * Eb ^ 3 +
        (A ^ 3 * Ab ^ 2 * L5) * E + (A ^ 2 * Ab ^ 3 * L5b) * Eb := by
  intro al2 be2 al3 al4 al5 phi1 phi2 phi3 phi4 L4 L4b L5 L5b
  have hEne : E ≠ 0 := left_ne_zero_of_mul_eq_one hE
  apply mul_left_cancel₀ (pow_ne_zero 5 hEne)
  have hp1 : E * phi1 = A * E ^ 2 + Ab := by
    dsimp only [phi1]
    calc E * (A * E + Ab * Eb) = A * E ^ 2 + Ab * (E * Eb) := by ring
      _ = A * E ^ 2 + Ab := by rw [hE]; ring
  have hp2 : E ^ 2 * phi2 = al2 * A ^ 2 * E ^ 4 + be2 * A * Ab * E ^ 2 + al2 * Ab ^ 2 := by
    dsimp only [phi2]
    calc _ = al2 * A ^ 2 * E ^ 4 + be2 * A * Ab * E ^ 2 + al2 * Ab ^ 2 * (E * Eb) ^ 2 := by ring
      _ = _ := by rw [hE]; ring
  have hp3 : E ^ 3 * phi3 = al3 * A ^ 3 * E ^ 6 + A ^ 2 * Ab * E ^ 4 * S₁ +
      A * Ab ^ 2 * E ^ 2 * S₁b + al3 * Ab ^ 3 := by
    dsimp only [phi3]
    calc _ = al3 * A ^ 3 * E ^ 6 + A ^ 2 * Ab * E ^ 4 * S₁ +
          A * Ab ^ 2 * E ^ 2 * (E * Eb) * S₁b + al3 * Ab ^ 3 * (E * Eb) ^ 3 := by ring
      _ = _ := by rw [hE]; ring
  have hp4 : E ^ 4 * phi4 = al4 * A ^ 4 * E ^ 8 + A ^ 3 * Ab * E ^ 6 * S₂ +
      A ^ 2 * Ab ^ 2 * E ^ 4 * ((S₃ + S₃b) / 2) + A * Ab ^ 3 * E ^ 2 * S₂b + al4 * Ab ^ 4 := by
    dsimp only [phi4]
    calc _ = al4 * A ^ 4 * E ^ 8 + A ^ 3 * Ab * E ^ 6 * S₂ +
          A ^ 2 * Ab ^ 2 * E ^ 4 * ((S₃ + S₃b) / 2) +
          A * Ab ^ 3 * E ^ 2 * (E * Eb) ^ 2 * S₂b + al4 * Ab ^ 4 * (E * Eb) ^ 4 := by ring
      _ = _ := by rw [hE]; ring
  have hlhs : E ^ 5 * (2 * (a₃ : ℂ) * (phi1 * phi4 + phi2 * phi3) +
        3 * (a₄ : ℂ) * (phi1 ^ 2 * phi3 + phi1 * phi2 ^ 2) +
        4 * (a₅ : ℂ) * phi1 ^ 3 * phi2 + (a₆ : ℂ) * phi1 ^ 5) =
      2 * (a₃ : ℂ) * ((E * phi1) * (E ^ 4 * phi4) + (E ^ 2 * phi2) * (E ^ 3 * phi3)) +
        3 * (a₄ : ℂ) * ((E * phi1) ^ 2 * (E ^ 3 * phi3) + (E * phi1) * (E ^ 2 * phi2) ^ 2) +
        4 * (a₅ : ℂ) * (E * phi1) ^ 3 * (E ^ 2 * phi2) + (a₆ : ℂ) * (E * phi1) ^ 5 := by ring
  have hrhs : E ^ 5 * ((-24 * al5 * A ^ 5) * E ^ 5 + (-24 * al5 * Ab ^ 5) * Eb ^ 5 +
        (A ^ 4 * Ab * L4) * E ^ 3 + (A * Ab ^ 4 * L4b) * Eb ^ 3 +
        (A ^ 3 * Ab ^ 2 * L5) * E + (A ^ 2 * Ab ^ 3 * L5b) * Eb) =
      (-24 * al5 * A ^ 5) * E ^ 10 + (A ^ 4 * Ab * L4) * E ^ 8 + (A ^ 3 * Ab ^ 2 * L5) * E ^ 6 +
        (A ^ 2 * Ab ^ 3 * L5b) * E ^ 4 + (A * Ab ^ 4 * L4b) * E ^ 2 + (-24 * al5 * Ab ^ 5) := by
    calc _ = (-24 * al5 * A ^ 5) * E ^ 10 + (A ^ 4 * Ab * L4) * E ^ 8 +
          (A ^ 3 * Ab ^ 2 * L5) * E ^ 6 + (A ^ 2 * Ab ^ 3 * L5b) * E ^ 4 * (E * Eb) +
          (A * Ab ^ 4 * L4b) * E ^ 2 * (E * Eb) ^ 3 + (-24 * al5 * Ab ^ 5) * (E * Eb) ^ 5 := by
            ring
      _ = _ := by rw [hE]; ring
  rw [hlhs, hrhs, hp1, hp2, hp3, hp4]
  have hc10 : 2 * (a₃ : ℂ) * (al4 + al2 * al3) + 3 * (a₄ : ℂ) * (al3 + al2 ^ 2) +
      4 * (a₅ : ℂ) * al2 + (a₆ : ℂ) = -24 * al5 := by
    dsimp only [al2, al3, al4, al5, hoAlpha2, hoAlpha3, hoAlpha4, hoAlpha5]; push_cast; ring
  have hc8 : 2 * (a₃ : ℂ) * (S₂ + al4 + al2 * S₁ + be2 * al3) +
      3 * (a₄ : ℂ) * (S₁ + 2 * al3 + al2 ^ 2 + 2 * al2 * be2) +
      4 * (a₅ : ℂ) * (be2 + 3 * al2) + 5 * (a₆ : ℂ) = L4 := by
    dsimp only [al2, be2, al3, al4, L4, hoAlpha2, hoBeta2, hoAlpha3, hoAlpha4]; push_cast; ring
  have hc6 : 2 * (a₃ : ℂ) * ((S₃ + S₃b) / 2 + S₂ + al2 * S₁b + be2 * S₁ + al2 * al3) +
      3 * (a₄ : ℂ) * (S₁b + 2 * S₁ + al3 + 2 * al2 ^ 2 + be2 ^ 2 + 2 * al2 * be2) +
      4 * (a₅ : ℂ) * (3 * be2 + 4 * al2) + 10 * (a₆ : ℂ) = L5 := by
    dsimp only [al2, be2, al3, L5, hoAlpha2, hoBeta2, hoAlpha3]; push_cast; ring
  have hc4 : 2 * (a₃ : ℂ) * ((S₃ + S₃b) / 2 + S₂b + al2 * S₁ + be2 * S₁b + al2 * al3) +
      3 * (a₄ : ℂ) * (S₁ + 2 * S₁b + al3 + 2 * al2 ^ 2 + be2 ^ 2 + 2 * al2 * be2) +
      4 * (a₅ : ℂ) * (3 * be2 + 4 * al2) + 10 * (a₆ : ℂ) = L5b := by
    dsimp only [al2, be2, al3, L5b, hoAlpha2, hoBeta2, hoAlpha3]; push_cast; ring
  have hc2 : 2 * (a₃ : ℂ) * (S₂b + al4 + al2 * S₁b + be2 * al3) +
      3 * (a₄ : ℂ) * (S₁b + 2 * al3 + al2 ^ 2 + 2 * al2 * be2) +
      4 * (a₅ : ℂ) * (be2 + 3 * al2) + 5 * (a₆ : ℂ) = L4b := by
    dsimp only [al2, be2, al3, al4, L4b, hoAlpha2, hoBeta2, hoAlpha3, hoAlpha4]; push_cast; ring
  linear_combination A ^ 5 * E ^ 10 * hc10 + A ^ 4 * Ab * E ^ 8 * hc8 +
    A ^ 3 * Ab ^ 2 * E ^ 6 * hc6 + A ^ 2 * Ab ^ 3 * E ^ 4 * hc4 +
    A * Ab ^ 4 * E ^ 2 * hc2 + Ab ^ 5 * hc10

private lemma hoPhi1_ofReal (q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) :
    ((genericPhi1 q A₀ p : ℝ) : ℂ) =
      A₀ * Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) +
        star A₀ * Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
  have h1 : ((genericPhi1 q A₀ p : ℝ) : ℂ) = genericPhi1C q A₀ p + star (genericPhi1C q A₀ p) :=
    Complex.ext (by simp [genericPhi1_apply]) (by simp [genericPhi1_apply])
  rw [h1]
  simp only [genericPhi1C_apply, star_mul]
  rw [show star (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) =
      Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) by
    simpa using cexp_lor_star' 1 q p]
  ring

private lemma hoPhi2_ofReal (a₃ q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) :
    ((genericPhi2 a₃ q A₀ p : ℝ) : ℂ) =
      (hoAlpha2 a₃ : ℂ) * A₀ ^ 2 * Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) +
        ((hoBeta2 a₃ : ℂ) / 2) * (Complex.normSq A₀ : ℂ) +
        (hoAlpha2 a₃ : ℂ) * star A₀ ^ 2 *
          Complex.exp ((-2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) +
        ((hoBeta2 a₃ : ℂ) / 2) * (Complex.normSq A₀ : ℂ) := by
  have h1 : ((genericPhi2 a₃ q A₀ p : ℝ) : ℂ) =
      genericPhi2C a₃ q A₀ p + star (genericPhi2C a₃ q A₀ p) :=
    Complex.ext (by simp [genericPhi2_apply]) (by simp [genericPhi2_apply])
  rw [h1]
  have ha₃ : star (a₃ : ℂ) = (a₃ : ℂ) := Complex.conj_ofReal _
  have hns : star (Complex.normSq A₀ : ℂ) = (Complex.normSq A₀ : ℂ) := Complex.conj_ofReal _
  have hs2 : star (Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ))) =
      Complex.exp ((-2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
    simpa using cexp_lor_star' 2 q p
  simp only [genericPhi2C_apply, hoAlpha2, hoBeta2, star_add, star_mul, star_neg, star_div₀,
    star_pow, star_ofNat, ha₃, hns, hs2]
  push_cast
  ring

private lemma hoPhi3_ofReal (a₃ a₄ q : ℝ) (A₀ : ℂ) (S₁ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ((hoPhi3 a₃ a₄ q A₀ S₁ p : ℝ) : ℂ) =
      (hoAlpha3 a₃ a₄ : ℂ) * A₀ ^ 3 * Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) +
        A₀ * (Complex.normSq A₀ : ℂ) * S₁ (lorentzTheta q p, lorentzThetaBar q p) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) +
        (hoAlpha3 a₃ a₄ : ℂ) * star A₀ ^ 3 *
          Complex.exp ((-3 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) +
        star A₀ * (Complex.normSq A₀ : ℂ) * star (S₁ (lorentzTheta q p, lorentzThetaBar q p)) *
          Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
  have h1 : ((hoPhi3 a₃ a₄ q A₀ S₁ p : ℝ) : ℂ) =
      hoPhi3C a₃ a₄ q A₀ S₁ p + star (hoPhi3C a₃ a₄ q A₀ S₁ p) :=
    Complex.ext (by simp [hoPhi3]) (by simp [hoPhi3])
  rw [h1]
  have ha : star (hoAlpha3 a₃ a₄ : ℂ) = (hoAlpha3 a₃ a₄ : ℂ) := Complex.conj_ofReal _
  have hns : star (Complex.normSq A₀ : ℂ) = (Complex.normSq A₀ : ℂ) := Complex.conj_ofReal _
  have hs3 : star (Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ))) =
      Complex.exp ((-3 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
    simpa using cexp_lor_star' 3 q p
  have hs1 : star (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) =
      Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
    simpa using cexp_lor_star' 1 q p
  simp only [hoPhi3C, star_add, star_mul, star_pow, ha, hns, hs3, hs1]
  ring

private lemma hoPhi4_ofReal (a₃ a₄ a₅ q : ℝ) (A₀ : ℂ) (S₂ S₃ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ((hoPhi4 a₃ a₄ a₅ q A₀ S₂ S₃ p : ℝ) : ℂ) =
      (hoAlpha4 a₃ a₄ a₅ : ℂ) * A₀ ^ 4 * Complex.exp (4 * Complex.I * (lorentzTheta q p : ℂ)) +
        A₀ ^ 2 * (Complex.normSq A₀ : ℂ) * S₂ (lorentzTheta q p, lorentzThetaBar q p) *
          Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) +
        (1 / 2 : ℂ) * (Complex.normSq A₀ : ℂ) ^ 2 * S₃ (lorentzTheta q p, lorentzThetaBar q p) +
        (hoAlpha4 a₃ a₄ a₅ : ℂ) * star A₀ ^ 4 *
          Complex.exp ((-4 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) +
        star A₀ ^ 2 * (Complex.normSq A₀ : ℂ) * star (S₂ (lorentzTheta q p, lorentzThetaBar q p)) *
          Complex.exp ((-2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) +
        (1 / 2 : ℂ) * (Complex.normSq A₀ : ℂ) ^ 2 *
          star (S₃ (lorentzTheta q p, lorentzThetaBar q p)) := by
  have h1 : ((hoPhi4 a₃ a₄ a₅ q A₀ S₂ S₃ p : ℝ) : ℂ) =
      hoPhi4C a₃ a₄ a₅ q A₀ S₂ S₃ p + star (hoPhi4C a₃ a₄ a₅ q A₀ S₂ S₃ p) :=
    Complex.ext (by simp [hoPhi4]) (by simp [hoPhi4])
  rw [h1]
  have ha : star (hoAlpha4 a₃ a₄ a₅ : ℂ) = (hoAlpha4 a₃ a₄ a₅ : ℂ) := Complex.conj_ofReal _
  have hns : star (Complex.normSq A₀ : ℂ) = (Complex.normSq A₀ : ℂ) := Complex.conj_ofReal _
  have hs4 : star (Complex.exp (4 * Complex.I * (lorentzTheta q p : ℂ))) =
      Complex.exp ((-4 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
    simpa using cexp_lor_star' 4 q p
  have hs2 : star (Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ))) =
      Complex.exp ((-2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
    simpa using cexp_lor_star' 2 q p
  simp only [hoPhi4C, star_add, star_mul, star_div₀, star_pow, star_one, star_ofNat, ha, hns,
    hs4, hs2]
  ring

/-- Third-order PDE verification in the 5th-order hierarchy (Eqs. 1001, 1015): when `S_1` solves
`harmonicSecularOp 1 S_1 = \alpha`, `hoPhi3` satisfies
`(\partial^2 + 1)\phi_3 = 2 a_3 \phi_1 \phi_2 + a_4 \phi_1^3` identically on `ℝ^2`
(including when `\alpha = 0`). -/
theorem kleinGordonOp_hoPhi3 (a₃ a₄ q : ℝ) (A₀ : ℂ) {S₁ : ℝ × ℝ → ℂ}
    (hS₁c : ContDiff ℝ 2 S₁) (hS₁ : ∀ r, harmonicSecularOp 1 S₁ r = (higherOrderAlpha a₃ a₄ : ℂ))
    (p : ℝ × ℝ) :
    kleinGordonOp (hoPhi3 a₃ a₄ q A₀ S₁) p =
      2 * a₃ * genericPhi1 q A₀ p * genericPhi2 a₃ q A₀ p + a₄ * (genericPhi1 q A₀ p) ^ 3 := by
  let t3 (r : ℝ × ℝ) : ℂ :=
    (hoAlpha3 a₃ a₄ : ℂ) * A₀ ^ 3 * Complex.exp ((3 : ℤ) * Complex.I * (lorentzTheta q r : ℂ))
  let t1 (r : ℝ × ℝ) : ℂ :=
    A₀ * (Complex.normSq A₀ : ℂ) * (S₁ (lorentzTheta q r, lorentzThetaBar q r) *
      Complex.exp ((1 : ℤ) * Complex.I * (lorentzTheta q r : ℂ)))
  have ht3 : ContDiff ℝ 2 t3 := contDiff_const.mul (contDiff_cexp_lor' 3 q)
  have ht1 : ContDiff ℝ 2 t1 := by
    have hc : ContDiff ℝ 2 (fun r ↦ (lorentzTheta q r, lorentzThetaBar q r)) :=
      ((contDiff_lorentzTheta q).prodMk (contDiff_lorentzThetaBar q)).of_le le_top
    exact contDiff_const.mul ((hS₁c.comp hc).mul (contDiff_cexp_lor' 1 q))
  have hsplit : hoPhi3C a₃ a₄ q A₀ S₁ = fun r ↦ t3 r + t1 r := by
    ext r; simp only [hoPhi3C, t3, t1]; push_cast; simp; ring
  have hc2 : ContDiff ℝ 2 (hoPhi3C a₃ a₄ q A₀ S₁) := by rw [hsplit]; exact ht3.add ht1
  let e1 := Complex.exp (Complex.I * (lorentzTheta q p : ℂ))
  let em1 := Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  have he1m1 : e1 * em1 = 1 := by
    dsimp [e1, em1]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  have hC : kleinGordonOp (hoPhi3C a₃ a₄ q A₀ S₁) p =
      -8 * (hoAlpha3 a₃ a₄ : ℂ) * A₀ ^ 3 * e1 ^ 3 +
        A₀ * (Complex.normSq A₀ : ℂ) * (higherOrderAlpha a₃ a₄ : ℂ) * e1 := by
    rw [hsplit, kleinGordonOp_add ht3 ht1 p]
    have hk3 : kleinGordonOp t3 p =
        -8 * (hoAlpha3 a₃ a₄ : ℂ) * A₀ ^ 3 *
          Complex.exp ((3 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t3, kleinGordonOp_const_mul, kleinGordonOp_cexp_harmonic]; ring
    have hk1 : kleinGordonOp t1 p =
        A₀ * (Complex.normSq A₀ : ℂ) * (higherOrderAlpha a₃ a₄ : ℂ) *
          Complex.exp ((1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t1, kleinGordonOp_const_mul]
      rw [kleinGordonOp_mul_cexp_harmonic_lorentz 1 q hS₁c p, hS₁]; ring
    have he3 : Complex.exp ((3 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 3 := by
      dsimp [e1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have he1' : Complex.exp ((1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = e1 := by
      dsimp [e1]; congr 1; push_cast; ring
    rw [hk3, hk1, he3, he1']
  have hstarC : star (kleinGordonOp (hoPhi3C a₃ a₄ q A₀ S₁) p) =
      -8 * (hoAlpha3 a₃ a₄ : ℂ) * star A₀ ^ 3 * em1 ^ 3 +
        star A₀ * (Complex.normSq A₀ : ℂ) * (higherOrderAlpha a₃ a₄ : ℂ) * em1 := by
    rw [hC]
    have ha3 : star (hoAlpha3 a₃ a₄ : ℂ) = (hoAlpha3 a₃ a₄ : ℂ) := Complex.conj_ofReal _
    have hal : star (higherOrderAlpha a₃ a₄ : ℂ) = (higherOrderAlpha a₃ a₄ : ℂ) :=
      Complex.conj_ofReal _
    have hns : star (Complex.normSq A₀ : ℂ) = (Complex.normSq A₀ : ℂ) := Complex.conj_ofReal _
    have hs1 : star e1 = em1 := by simpa [e1, em1] using cexp_lor_star' 1 q p
    simp only [star_add, star_mul, star_neg, star_ofNat, star_pow, ha3, hal, hns, hs1]
    ring
  have hre := kleinGordonOp_re_add_conj hc2 p
  have hfull : ((kleinGordonOp (hoPhi3 a₃ a₄ q A₀ S₁) p : ℝ) : ℂ) =
      kleinGordonOp (hoPhi3C a₃ a₄ q A₀ S₁) p + star (kleinGordonOp (hoPhi3C a₃ a₄ q A₀ S₁) p) := by
    change ((kleinGordonOp (fun r ↦ (hoPhi3C a₃ a₄ q A₀ S₁ r +
        star (hoPhi3C a₃ a₄ q A₀ S₁ r)).re) p : ℝ) : ℂ) = _
    rw [hre, ofReal_re_add_star']
  have hns : A₀ * star A₀ = (Complex.normSq A₀ : ℂ) := mul_star_eq_normSq' A₀
  have hfin : ((kleinGordonOp (hoPhi3 a₃ a₄ q A₀ S₁) p : ℝ) : ℂ) =
      ((2 * a₃ * genericPhi1 q A₀ p * genericPhi2 a₃ q A₀ p +
        a₄ * (genericPhi1 q A₀ p) ^ 3 : ℝ) : ℂ) := by
    push_cast
    rw [hfull, hstarC, hC, hoPhi1_ofReal, hoPhi2_ofReal, ← hns]
    have he2 : Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 2 := by
      dsimp [e1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hem2 : Complex.exp ((-2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = em1 ^ 2 := by
      dsimp [em1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [he2, hem2, show Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) = e1 from rfl,
      show Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = em1 from rfl]
    simp only [hoAlpha2, hoBeta2, hoAlpha3, higherOrderAlpha_def]; push_cast
    clear_value e1 em1
    have h2m1 : e1 ^ 2 * em1 = e1 := by calc e1 ^ 2 * em1 = e1 * (e1 * em1) := by ring
      _ = e1 := by rw [he1m1, mul_one]
    have h1m2 : e1 * em1 ^ 2 = em1 := by calc e1 * em1 ^ 2 = (e1 * em1) * em1 := by ring
      _ = em1 := by rw [he1m1, one_mul]
    rw [show (A₀ * e1 + star A₀ * em1) ^ 3 = A₀ ^ 3 * e1 ^ 3 +
        3 * A₀ ^ 2 * star A₀ * (e1 ^ 2 * em1) + 3 * A₀ * star A₀ ^ 2 * (e1 * em1 ^ 2) +
        star A₀ ^ 3 * em1 ^ 3 by ring, h2m1, h1m2]
    linear_combination
      (2 / 3 : ℂ) * (a₃ : ℂ) ^ 2 * A₀ ^ 2 * star A₀ * h2m1 +
      (2 / 3 : ℂ) * (a₃ : ℂ) ^ 2 * A₀ * star A₀ ^ 2 * h1m2
  exact Complex.ofReal_injective hfin

/-- Fourth-order PDE verification in the 5th-order hierarchy (Eqs. 1002, 1016, 1017): when
`S_2, S_3` solve Eqs. (1016)–(1017), `hoPhi4` satisfies
`(\partial^2 + 1)\phi_4 = a_3 (2\phi_1\phi_3 + \phi_2^2) + 3 a_4 \phi_1^2 \phi_2 + a_5 \phi_1^4`
identically on `ℝ^2`. -/
theorem kleinGordonOp_hoPhi4 {a₃ a₄ a₅ q : ℝ} (A₀ : ℂ) {S₁ S₂ S₃ : ℝ × ℝ → ℂ}
    (hS₂c : ContDiff ℝ 2 S₂) (hS₃c : ContDiff ℝ 2 S₃)
    (hS₂ : ∀ r, harmonicSecularOp 2 S₂ r =
      2 * (a₃ : ℂ) * S₁ r + 4 * (a₅ : ℂ) + (15 / 4 : ℂ) * (a₃ : ℂ) * (a₄ : ℂ) -
        (7 / 6 : ℂ) * (a₃ : ℂ) ^ 3)
    (hS₃ : ∀ r, harmonicSecularOp 0 S₃ r =
      2 * (a₃ : ℂ) * (S₁ r + star (S₁ r)) + 6 * (a₅ : ℂ) + 10 * (a₃ : ℂ) * (a₄ : ℂ) +
        (38 / 9 : ℂ) * (a₃ : ℂ) ^ 3)
    (p : ℝ × ℝ) :
    kleinGordonOp (hoPhi4 a₃ a₄ a₅ q A₀ S₂ S₃) p =
      a₃ * (2 * genericPhi1 q A₀ p * hoPhi3 a₃ a₄ q A₀ S₁ p + (genericPhi2 a₃ q A₀ p) ^ 2) +
        3 * a₄ * (genericPhi1 q A₀ p) ^ 2 * genericPhi2 a₃ q A₀ p +
        a₅ * (genericPhi1 q A₀ p) ^ 4 := by
  let t4 (r : ℝ × ℝ) : ℂ :=
    (hoAlpha4 a₃ a₄ a₅ : ℂ) * A₀ ^ 4 * Complex.exp ((4 : ℤ) * Complex.I * (lorentzTheta q r : ℂ))
  let t2 (r : ℝ × ℝ) : ℂ :=
    A₀ ^ 2 * (Complex.normSq A₀ : ℂ) * (S₂ (lorentzTheta q r, lorentzThetaBar q r) *
      Complex.exp ((2 : ℤ) * Complex.I * (lorentzTheta q r : ℂ)))
  let t0 (r : ℝ × ℝ) : ℂ :=
    (1 / 2 : ℂ) * (Complex.normSq A₀ : ℂ) ^ 2 * (S₃ (lorentzTheta q r, lorentzThetaBar q r) *
      Complex.exp ((0 : ℤ) * Complex.I * (lorentzTheta q r : ℂ)))
  have ht4 : ContDiff ℝ 2 t4 := contDiff_const.mul (contDiff_cexp_lor' 4 q)
  have hcθ : ContDiff ℝ 2 (fun r ↦ (lorentzTheta q r, lorentzThetaBar q r)) :=
    ((contDiff_lorentzTheta q).prodMk (contDiff_lorentzThetaBar q)).of_le le_top
  have ht2 : ContDiff ℝ 2 t2 := contDiff_const.mul ((hS₂c.comp hcθ).mul (contDiff_cexp_lor' 2 q))
  have ht0 : ContDiff ℝ 2 t0 := contDiff_const.mul ((hS₃c.comp hcθ).mul (contDiff_cexp_lor' 0 q))
  have hsplit : hoPhi4C a₃ a₄ a₅ q A₀ S₂ S₃ = fun r ↦ t4 r + t2 r + t0 r := by
    ext r; simp only [hoPhi4C, t4, t2, t0]; push_cast; simp; ring
  have hc4 : ContDiff ℝ 2 (hoPhi4C a₃ a₄ a₅ q A₀ S₂ S₃) := by
    rw [hsplit]; exact (ht4.add ht2).add ht0
  let r₀ := (lorentzTheta q p, lorentzThetaBar q p)
  let e1 := Complex.exp (Complex.I * (lorentzTheta q p : ℂ))
  let em1 := Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  have he1m1 : e1 * em1 = 1 := by
    dsimp [e1, em1]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  let L2 := 2 * (a₃ : ℂ) * S₁ r₀ + 4 * (a₅ : ℂ) + (15 / 4 : ℂ) * (a₃ : ℂ) * (a₄ : ℂ) -
    (7 / 6 : ℂ) * (a₃ : ℂ) ^ 3
  let L2b := 2 * (a₃ : ℂ) * star (S₁ r₀) + 4 * (a₅ : ℂ) + (15 / 4 : ℂ) * (a₃ : ℂ) * (a₄ : ℂ) -
    (7 / 6 : ℂ) * (a₃ : ℂ) ^ 3
  let L3 := 2 * (a₃ : ℂ) * (S₁ r₀ + star (S₁ r₀)) + 6 * (a₅ : ℂ) + 10 * (a₃ : ℂ) * (a₄ : ℂ) +
    (38 / 9 : ℂ) * (a₃ : ℂ) ^ 3
  have hC : kleinGordonOp (hoPhi4C a₃ a₄ a₅ q A₀ S₂ S₃) p =
      -15 * (hoAlpha4 a₃ a₄ a₅ : ℂ) * A₀ ^ 4 * e1 ^ 4 +
        A₀ ^ 2 * (Complex.normSq A₀ : ℂ) * L2 * e1 ^ 2 +
        (1 / 2 : ℂ) * (Complex.normSq A₀ : ℂ) ^ 2 * L3 := by
    rw [hsplit, kleinGordonOp_add (ht4.add ht2) ht0 p, kleinGordonOp_add ht4 ht2 p]
    have hk4 : kleinGordonOp t4 p =
        -15 * (hoAlpha4 a₃ a₄ a₅ : ℂ) * A₀ ^ 4 *
          Complex.exp ((4 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t4, kleinGordonOp_const_mul, kleinGordonOp_cexp_harmonic]; ring
    have hk2 : kleinGordonOp t2 p =
        A₀ ^ 2 * (Complex.normSq A₀ : ℂ) * L2 *
          Complex.exp ((2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t2, kleinGordonOp_const_mul]
      rw [kleinGordonOp_mul_cexp_harmonic_lorentz 2 q hS₂c p, hS₂]
      dsimp [L2, r₀]; ring
    have hk0 : kleinGordonOp t0 p = (1 / 2 : ℂ) * (Complex.normSq A₀ : ℂ) ^ 2 * L3 := by
      simp only [t0, kleinGordonOp_const_mul]
      rw [kleinGordonOp_mul_cexp_harmonic_lorentz 0 q hS₃c p, hS₃]
      simp [L3, r₀]
    have he4 : Complex.exp ((4 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 4 := by
      dsimp [e1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have he2 : Complex.exp ((2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 2 := by
      dsimp [e1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hk4, hk2, hk0, he4, he2]
  have hstar_L2 : star L2 = L2b := by
    dsimp [L2, L2b]
    change starRingEnd ℂ _ = _
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat, Complex.conj_ofReal]
  have hstar_L3 : star L3 = L3 := by
    dsimp [L3]
    change starRingEnd ℂ _ = _
    simp only [map_add, map_mul, map_div₀, map_pow, map_ofNat, Complex.conj_ofReal,
      Complex.conj_conj]
    ring
  have hstarC : star (kleinGordonOp (hoPhi4C a₃ a₄ a₅ q A₀ S₂ S₃) p) =
      -15 * (hoAlpha4 a₃ a₄ a₅ : ℂ) * star A₀ ^ 4 * em1 ^ 4 +
        star A₀ ^ 2 * (Complex.normSq A₀ : ℂ) * L2b * em1 ^ 2 +
        (1 / 2 : ℂ) * (Complex.normSq A₀ : ℂ) ^ 2 * L3 := by
    rw [hC]
    have ha : star (hoAlpha4 a₃ a₄ a₅ : ℂ) = (hoAlpha4 a₃ a₄ a₅ : ℂ) := Complex.conj_ofReal _
    have hns : star (Complex.normSq A₀ : ℂ) = (Complex.normSq A₀ : ℂ) := Complex.conj_ofReal _
    have hs1 : star e1 = em1 := by simpa [e1, em1] using cexp_lor_star' 1 q p
    simp only [star_add, star_mul, star_neg, star_div₀, star_one, star_ofNat, star_pow,
      ha, hns, hs1, hstar_L2, hstar_L3]
    ring
  have hre := kleinGordonOp_re_add_conj hc4 p
  have hfull : ((kleinGordonOp (hoPhi4 a₃ a₄ a₅ q A₀ S₂ S₃) p : ℝ) : ℂ) =
      kleinGordonOp (hoPhi4C a₃ a₄ a₅ q A₀ S₂ S₃) p +
        star (kleinGordonOp (hoPhi4C a₃ a₄ a₅ q A₀ S₂ S₃) p) := by
    change ((kleinGordonOp (fun r ↦ (hoPhi4C a₃ a₄ a₅ q A₀ S₂ S₃ r +
        star (hoPhi4C a₃ a₄ a₅ q A₀ S₂ S₃ r)).re) p : ℝ) : ℂ) = _
    rw [hre, ofReal_re_add_star']
  have hns : A₀ * star A₀ = (Complex.normSq A₀ : ℂ) := mul_star_eq_normSq' A₀
  have hfin : ((kleinGordonOp (hoPhi4 a₃ a₄ a₅ q A₀ S₂ S₃) p : ℝ) : ℂ) =
      ((a₃ * (2 * genericPhi1 q A₀ p * hoPhi3 a₃ a₄ q A₀ S₁ p + (genericPhi2 a₃ q A₀ p) ^ 2) +
        3 * a₄ * (genericPhi1 q A₀ p) ^ 2 * genericPhi2 a₃ q A₀ p +
        a₅ * (genericPhi1 q A₀ p) ^ 4 : ℝ) : ℂ) := by
    push_cast
    rw [hfull, hstarC, hC, hoPhi1_ofReal, hoPhi2_ofReal, hoPhi3_ofReal]
    have he2 : Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 2 := by
      dsimp [e1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hem2 : Complex.exp ((-2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = em1 ^ 2 := by
      dsimp [em1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have he3 : Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 3 := by
      dsimp [e1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hem3 : Complex.exp ((-3 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = em1 ^ 3 := by
      dsimp [em1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [he2, hem2, he3, hem3, show Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) = e1 from rfl,
      show Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = em1 from rfl, ← hns]
    have hbal := hoOrder4_harmonic_balance (a₃ := a₃) (a₄ := a₄) (a₅ := a₅)
      (A := A₀) (Ab := star A₀) (S₁ := S₁ r₀) (S₁b := star (S₁ r₀)) he1m1
    dsimp only [r₀, L2, L2b, L3] at hbal ⊢
    linear_combination -hbal
  exact Complex.ofReal_injective hfin

/-- Fifth-order PDE verification in the 5th-order hierarchy (Eqs. 1004, 1018, 1020): when
`S_4, S_5` solve Eqs. (1018), (1020) (with `a_3 (S_3 + \bar{S}_3 + 2 S_2)` on the `e^{i\theta}`
forcing), `hoPhi5` satisfies
`(\partial^2 + 1)\phi_5 = 2 a_3 (\phi_1\phi_4 + \phi_2\phi_3) +`
`3 a_4 (\phi_1^2\phi_3 + \phi_1\phi_2^2) + 4 a_5 \phi_1^3 \phi_2 + a_6 \phi_1^5` identically on
`ℝ^2`. -/
theorem kleinGordonOp_hoPhi5 {a₃ a₄ a₅ a₆ q : ℝ} (A₀ : ℂ) {S₁ S₂ S₃ S₄ S₅ : ℝ × ℝ → ℂ}
    (hS₄c : ContDiff ℝ 2 S₄) (hS₅c : ContDiff ℝ 2 S₅)
    (hS₄ : ∀ r, harmonicSecularOp 3 S₄ r =
      2 * (a₃ : ℂ) * S₂ r + (3 * (a₄ : ℂ) - (2 / 3 : ℂ) * (a₃ : ℂ) ^ 2) * S₁ r +
        5 * (a₆ : ℂ) + (58 / 15 : ℂ) * (a₃ : ℂ) * (a₅ : ℂ) - (3 / 4 : ℂ) * (a₄ : ℂ) ^ 2 -
        (7 / 2 : ℂ) * (a₃ : ℂ) ^ 2 * (a₄ : ℂ) + (8 / 27 : ℂ) * (a₃ : ℂ) ^ 4)
    (hS₅ : ∀ r, harmonicSecularOp 1 S₅ r =
      (a₃ : ℂ) * (S₃ r + star (S₃ r) + 2 * S₂ r) +
        (3 * (a₄ : ℂ) - (2 / 3 : ℂ) * (a₃ : ℂ) ^ 2) * star (S₁ r) +
        (4 * (a₃ : ℂ) ^ 2 + 6 * (a₄ : ℂ)) * S₁ r + 10 * (a₆ : ℂ) +
        (56 / 3 : ℂ) * (a₃ : ℂ) * (a₅ : ℂ) - (3 / 8 : ℂ) * (a₄ : ℂ) ^ 2 +
        9 * (a₃ : ℂ) ^ 2 * (a₄ : ℂ) - (1 / 18 : ℂ) * (a₃ : ℂ) ^ 4)
    (p : ℝ × ℝ) :
    kleinGordonOp (hoPhi5 a₃ a₄ a₅ a₆ q A₀ S₄ S₅) p =
      2 * a₃ * (genericPhi1 q A₀ p * hoPhi4 a₃ a₄ a₅ q A₀ S₂ S₃ p +
          genericPhi2 a₃ q A₀ p * hoPhi3 a₃ a₄ q A₀ S₁ p) +
        3 * a₄ * ((genericPhi1 q A₀ p) ^ 2 * hoPhi3 a₃ a₄ q A₀ S₁ p +
          genericPhi1 q A₀ p * (genericPhi2 a₃ q A₀ p) ^ 2) +
        4 * a₅ * (genericPhi1 q A₀ p) ^ 3 * genericPhi2 a₃ q A₀ p +
        a₆ * (genericPhi1 q A₀ p) ^ 5 := by
  let t5 (r : ℝ × ℝ) : ℂ :=
    (hoAlpha5 a₃ a₄ a₅ a₆ : ℂ) * A₀ ^ 5 *
      Complex.exp ((5 : ℤ) * Complex.I * (lorentzTheta q r : ℂ))
  let t3 (r : ℝ × ℝ) : ℂ :=
    A₀ ^ 3 * (Complex.normSq A₀ : ℂ) * (S₄ (lorentzTheta q r, lorentzThetaBar q r) *
      Complex.exp ((3 : ℤ) * Complex.I * (lorentzTheta q r : ℂ)))
  let t1 (r : ℝ × ℝ) : ℂ :=
    A₀ * (Complex.normSq A₀ : ℂ) ^ 2 * (S₅ (lorentzTheta q r, lorentzThetaBar q r) *
      Complex.exp ((1 : ℤ) * Complex.I * (lorentzTheta q r : ℂ)))
  have ht5 : ContDiff ℝ 2 t5 := contDiff_const.mul (contDiff_cexp_lor' 5 q)
  have hcθ : ContDiff ℝ 2 (fun r ↦ (lorentzTheta q r, lorentzThetaBar q r)) :=
    ((contDiff_lorentzTheta q).prodMk (contDiff_lorentzThetaBar q)).of_le le_top
  have ht3 : ContDiff ℝ 2 t3 := contDiff_const.mul ((hS₄c.comp hcθ).mul (contDiff_cexp_lor' 3 q))
  have ht1 : ContDiff ℝ 2 t1 := contDiff_const.mul ((hS₅c.comp hcθ).mul (contDiff_cexp_lor' 1 q))
  have hsplit : hoPhi5C a₃ a₄ a₅ a₆ q A₀ S₄ S₅ = fun r ↦ t5 r + t3 r + t1 r := by
    ext r; simp only [hoPhi5C, t5, t3, t1]; push_cast; simp; ring
  have hc5 : ContDiff ℝ 2 (hoPhi5C a₃ a₄ a₅ a₆ q A₀ S₄ S₅) := by
    rw [hsplit]; exact (ht5.add ht3).add ht1
  let r₀ := (lorentzTheta q p, lorentzThetaBar q p)
  let e1 := Complex.exp (Complex.I * (lorentzTheta q p : ℂ))
  let em1 := Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  have he1m1 : e1 * em1 = 1 := by
    dsimp [e1, em1]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  let L4 := 2 * (a₃ : ℂ) * S₂ r₀ + (3 * (a₄ : ℂ) - (2 / 3 : ℂ) * (a₃ : ℂ) ^ 2) * S₁ r₀ +
    5 * (a₆ : ℂ) + (58 / 15 : ℂ) * (a₃ : ℂ) * (a₅ : ℂ) - (3 / 4 : ℂ) * (a₄ : ℂ) ^ 2 -
    (7 / 2 : ℂ) * (a₃ : ℂ) ^ 2 * (a₄ : ℂ) + (8 / 27 : ℂ) * (a₃ : ℂ) ^ 4
  let L4b := 2 * (a₃ : ℂ) * star (S₂ r₀) +
    (3 * (a₄ : ℂ) - (2 / 3 : ℂ) * (a₃ : ℂ) ^ 2) * star (S₁ r₀) +
    5 * (a₆ : ℂ) + (58 / 15 : ℂ) * (a₃ : ℂ) * (a₅ : ℂ) - (3 / 4 : ℂ) * (a₄ : ℂ) ^ 2 -
    (7 / 2 : ℂ) * (a₃ : ℂ) ^ 2 * (a₄ : ℂ) + (8 / 27 : ℂ) * (a₃ : ℂ) ^ 4
  let L5 := (a₃ : ℂ) * (S₃ r₀ + star (S₃ r₀) + 2 * S₂ r₀) +
    (3 * (a₄ : ℂ) - (2 / 3 : ℂ) * (a₃ : ℂ) ^ 2) * star (S₁ r₀) +
    (4 * (a₃ : ℂ) ^ 2 + 6 * (a₄ : ℂ)) * S₁ r₀ + 10 * (a₆ : ℂ) +
    (56 / 3 : ℂ) * (a₃ : ℂ) * (a₅ : ℂ) - (3 / 8 : ℂ) * (a₄ : ℂ) ^ 2 +
    9 * (a₃ : ℂ) ^ 2 * (a₄ : ℂ) - (1 / 18 : ℂ) * (a₃ : ℂ) ^ 4
  let L5b := (a₃ : ℂ) * (S₃ r₀ + star (S₃ r₀) + 2 * star (S₂ r₀)) +
    (3 * (a₄ : ℂ) - (2 / 3 : ℂ) * (a₃ : ℂ) ^ 2) * S₁ r₀ +
    (4 * (a₃ : ℂ) ^ 2 + 6 * (a₄ : ℂ)) * star (S₁ r₀) + 10 * (a₆ : ℂ) +
    (56 / 3 : ℂ) * (a₃ : ℂ) * (a₅ : ℂ) - (3 / 8 : ℂ) * (a₄ : ℂ) ^ 2 +
    9 * (a₃ : ℂ) ^ 2 * (a₄ : ℂ) - (1 / 18 : ℂ) * (a₃ : ℂ) ^ 4
  have hC : kleinGordonOp (hoPhi5C a₃ a₄ a₅ a₆ q A₀ S₄ S₅) p =
      -24 * (hoAlpha5 a₃ a₄ a₅ a₆ : ℂ) * A₀ ^ 5 * e1 ^ 5 +
        A₀ ^ 3 * (Complex.normSq A₀ : ℂ) * L4 * e1 ^ 3 +
        A₀ * (Complex.normSq A₀ : ℂ) ^ 2 * L5 * e1 := by
    rw [hsplit, kleinGordonOp_add (ht5.add ht3) ht1 p, kleinGordonOp_add ht5 ht3 p]
    have hk5 : kleinGordonOp t5 p =
        -24 * (hoAlpha5 a₃ a₄ a₅ a₆ : ℂ) * A₀ ^ 5 *
          Complex.exp ((5 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t5, kleinGordonOp_const_mul, kleinGordonOp_cexp_harmonic]; ring
    have hk3 : kleinGordonOp t3 p =
        A₀ ^ 3 * (Complex.normSq A₀ : ℂ) * L4 *
          Complex.exp ((3 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t3, kleinGordonOp_const_mul]
      rw [kleinGordonOp_mul_cexp_harmonic_lorentz 3 q hS₄c p, hS₄]; dsimp [L4, r₀]; ring
    have hk1 : kleinGordonOp t1 p =
        A₀ * (Complex.normSq A₀ : ℂ) ^ 2 * L5 *
          Complex.exp ((1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t1, kleinGordonOp_const_mul]
      rw [kleinGordonOp_mul_cexp_harmonic_lorentz 1 q hS₅c p, hS₅]; dsimp [L5, r₀]; ring
    have he5 : Complex.exp ((5 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 5 := by
      dsimp [e1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have he3 : Complex.exp ((3 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 3 := by
      dsimp [e1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have he1' : Complex.exp ((1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = e1 := by
      dsimp [e1]; congr 1; push_cast; ring
    rw [hk5, hk3, hk1, he5, he3, he1']
  have hstar_L4 : star L4 = L4b := by
    dsimp [L4, L4b]
    change starRingEnd ℂ _ = _
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat, Complex.conj_ofReal]
  have hstar_L5 : star L5 = L5b := by
    dsimp [L5, L5b]
    change starRingEnd ℂ _ = _
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_one, map_ofNat,
      Complex.conj_ofReal, Complex.conj_conj]
    ring
  have hstarC : star (kleinGordonOp (hoPhi5C a₃ a₄ a₅ a₆ q A₀ S₄ S₅) p) =
      -24 * (hoAlpha5 a₃ a₄ a₅ a₆ : ℂ) * star A₀ ^ 5 * em1 ^ 5 +
        star A₀ ^ 3 * (Complex.normSq A₀ : ℂ) * L4b * em1 ^ 3 +
        star A₀ * (Complex.normSq A₀ : ℂ) ^ 2 * L5b * em1 := by
    rw [hC]
    have ha : star (hoAlpha5 a₃ a₄ a₅ a₆ : ℂ) = (hoAlpha5 a₃ a₄ a₅ a₆ : ℂ) :=
      Complex.conj_ofReal _
    have hns : star (Complex.normSq A₀ : ℂ) = (Complex.normSq A₀ : ℂ) := Complex.conj_ofReal _
    have hs1 : star e1 = em1 := by simpa [e1, em1] using cexp_lor_star' 1 q p
    simp only [star_add, star_mul, star_neg, star_ofNat, star_pow, ha, hns, hs1,
      hstar_L4, hstar_L5]
    ring
  have hre := kleinGordonOp_re_add_conj hc5 p
  have hfull : ((kleinGordonOp (hoPhi5 a₃ a₄ a₅ a₆ q A₀ S₄ S₅) p : ℝ) : ℂ) =
      kleinGordonOp (hoPhi5C a₃ a₄ a₅ a₆ q A₀ S₄ S₅) p +
        star (kleinGordonOp (hoPhi5C a₃ a₄ a₅ a₆ q A₀ S₄ S₅) p) := by
    change ((kleinGordonOp (fun r ↦ (hoPhi5C a₃ a₄ a₅ a₆ q A₀ S₄ S₅ r +
        star (hoPhi5C a₃ a₄ a₅ a₆ q A₀ S₄ S₅ r)).re) p : ℝ) : ℂ) = _
    rw [hre, ofReal_re_add_star']
  have hns : A₀ * star A₀ = (Complex.normSq A₀ : ℂ) := mul_star_eq_normSq' A₀
  have hfin : ((kleinGordonOp (hoPhi5 a₃ a₄ a₅ a₆ q A₀ S₄ S₅) p : ℝ) : ℂ) =
      ((2 * a₃ * (genericPhi1 q A₀ p * hoPhi4 a₃ a₄ a₅ q A₀ S₂ S₃ p +
          genericPhi2 a₃ q A₀ p * hoPhi3 a₃ a₄ q A₀ S₁ p) +
        3 * a₄ * ((genericPhi1 q A₀ p) ^ 2 * hoPhi3 a₃ a₄ q A₀ S₁ p +
          genericPhi1 q A₀ p * (genericPhi2 a₃ q A₀ p) ^ 2) +
        4 * a₅ * (genericPhi1 q A₀ p) ^ 3 * genericPhi2 a₃ q A₀ p +
        a₆ * (genericPhi1 q A₀ p) ^ 5 : ℝ) : ℂ) := by
    push_cast
    rw [hfull, hstarC, hC, hoPhi1_ofReal, hoPhi2_ofReal, hoPhi3_ofReal, hoPhi4_ofReal]
    have he2 : Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 2 := by
      dsimp [e1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hem2 : Complex.exp ((-2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = em1 ^ 2 := by
      dsimp [em1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have he3 : Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 3 := by
      dsimp [e1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hem3 : Complex.exp ((-3 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = em1 ^ 3 := by
      dsimp [em1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have he4 : Complex.exp (4 * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 4 := by
      dsimp [e1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hem4 : Complex.exp ((-4 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = em1 ^ 4 := by
      dsimp [em1]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [he2, hem2, he3, hem3, he4, hem4,
      show Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) = e1 from rfl,
      show Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) = em1 from rfl, ← hns]
    have hbal := hoOrder5_harmonic_balance (a₃ := a₃) (a₄ := a₄) (a₅ := a₅) (a₆ := a₆)
      (A := A₀) (Ab := star A₀) (S₁ := S₁ r₀) (S₁b := star (S₁ r₀)) (S₂ := S₂ r₀)
      (S₂b := star (S₂ r₀)) (S₃ := S₃ r₀) (S₃b := star (S₃ r₀)) he1m1
    dsimp only [r₀, L4, L4b, L5, L5b] at hbal ⊢
    linear_combination -hbal
  exact Complex.ofReal_injective hfin

end FifthOrderBareHierarchy


end Papers.arxiv_2502_09136
