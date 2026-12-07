module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Critical
   ageing correlators from Schrödinger-invariance", arXiv:2505.22301 (v2),
   https://arxiv.org/abs/2505.22301, DOI: https://doi.org/10.1088/1751-8121/ae2075. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_22301.SchrodingerSymmetry
public import Papers.arxiv_2505_22301.FreeHeatInvariance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Equilibrium and Non-Equilibrium Schrödinger Response Kernels and Ward Identities

Formalizes the two-point and three-point response kernels (`2points`, `3points`), their
non-equilibrium adaptation via time-power conjugation (`reponseHE`), the two-time response scaling
form (`2reponse`), and the 1D Ward identities from Sections 2.2, 2.3, and the opening of Section 3
of Malte Henkel and Stoimen Stoimenov, *Critical ageing correlators from Schrödinger-invariance*
(`arXiv:2505.22301v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_22301.heaviside`, `euclid1D`: causal step function $\Theta$ and
  1D Euclidean vector embedding.
* `Papers.arxiv_2505_22301.equilibriumTwoPointResponse`, `equilibriumThreePointResponse`,
  `threePointSchrodingerInv`: equilibrium two-point (`2points`) and three-point (`3points`)
  response kernels and Galilean/scale/translation-invariant cross ratio.
* `Papers.arxiv_2505_22301.nonEquilTwoPointResponse`, `nonEquilThreePointResponse`:
  non-equilibrium two-point and three-point response kernels (`reponseHE`).
* `Papers.arxiv_2505_22301.twoTimeResponseScalingForm`,
  `nonEquilTwoPointResponse_eq_scalingForm`: two-time response ageing scaling form (`2reponse`).
* `equilibriumTwoPointResponse_ward_*`, `nonEquilTwoPointResponse_ward_*`: 1D Ward identities.
* `Papers.arxiv_2505_22301.threePointSchrodingerInvLiteral`,
  `Papers.arxiv_2505_22301.erratum_threePoint_invariant_counterexample`: Case-1 counterexample
  for the literal three-point invariant at line 426.

## Source correspondence

* `stoimenov15-correlateur-arxiv.tex`:
  - Section 2.2, Equations `2points` and `3points` (lines 414–428): equilibrium response kernels.
  - Section 2.3, Equation `reponseHE` (lines 473–474): non-equilibrium response kernels.
  - Section 3, Equations `2reponse`, `2reponseR`, `2reponse-exp` (lines 500–511): two-time
    response ageing scaling form and exponent relations.

## Formalization Notes

* Line 426 prints the argument of $\Phi_{ab,c}$ with squared norm differences
  $[\vec{r}_{ac}^{\,2} t_{bc} - \vec{r}_{bc}^{\,2} t_{ac}]^2 / (t_{ab} t_{ac} t_{bc})$ instead of
  the vector difference norm squared $\Vert t_{bc}\vec{r}_{ac} - t_{ac}\vec{r}_{bc}\Vert^2 /
  (t_{ab} t_{ac} t_{bc})$ used in Eq. `corr-gen` (line 526); the literal formula fails $z = 2$
  scale invariance (`erratum_threePoint_invariant_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22301

/-- Causal Heaviside step function `Θ(x) = 1` for `x > 0` and `0` for `x ≤ 0`. -/
def heaviside (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

theorem heaviside_def : heaviside = fun x : ℝ ↦ if 0 < x then 1 else 0 := by
  funext x; rfl

theorem heaviside_apply (x : ℝ) : heaviside x = if 0 < x then 1 else 0 := by
  rfl

@[simp]
theorem heaviside_pos {x : ℝ} (hx : 0 < x) : heaviside x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem heaviside_nonpos {x : ℝ} (hx : x ≤ 0) : heaviside x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- Positively scaling the argument of `heaviside` leaves it invariant. -/
theorem heaviside_mul_pos {c : ℝ} (hc : 0 < c) (x : ℝ) :
    heaviside (c * x) = heaviside x := by
  by_cases hx : 0 < x
  · rw [heaviside_pos (mul_pos hc hx), heaviside_pos hx]
  · have hx' : x ≤ 0 := not_lt.mp hx
    rw [heaviside_nonpos (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hx'), heaviside_nonpos hx']

/-- Canonical embedding of a 1D coordinate into `EuclideanSpace ℝ (Fin 1)`. -/
def euclid1D (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 x

theorem euclid1D_def : euclid1D = fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x := by
  funext x; rfl

theorem euclid1D_apply (x : ℝ) : euclid1D x = EuclideanSpace.single 0 x := by
  rfl

@[simp]
theorem norm_sq_euclid1D (x : ℝ) : ‖euclid1D x‖ ^ 2 = x ^ 2 := by
  rw [euclid1D_apply, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, sq_abs]

@[simp]
theorem euclid1D_sub (x y : ℝ) : euclid1D x - euclid1D y = euclid1D (x - y) := by
  ext j; fin_cases j; simp [euclid1D_apply, EuclideanSpace.single]

@[simp]
theorem euclid1D_add (x y : ℝ) : euclid1D x + euclid1D y = euclid1D (x + y) := by
  ext j; fin_cases j; simp [euclid1D_apply, EuclideanSpace.single]

@[simp]
theorem euclid1D_smul (c x : ℝ) : c • euclid1D x = euclid1D (c * x) := by
  ext j; fin_cases j; simp [euclid1D_apply, EuclideanSpace.single]

@[simp]
theorem euclid1D_zero : euclid1D 0 = 0 := by
  ext j; fin_cases j; simp [euclid1D_apply, EuclideanSpace.single]

/-- Equilibrium two-point response function (`2points`, lines 414–417) for `δ_a = δ_b = δ`
and `M_a = -M_b = M`. -/
def equilibriumTwoPointResponse {d : ℕ} (M R₀ δ : ℝ) (ta tb : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  R₀ * heaviside (ta - tb) * (ta - tb) ^ (-2 * δ) *
    Real.exp (-(M / 2) * (‖r‖ ^ 2 / (ta - tb)))

theorem equilibriumTwoPointResponse_def {d : ℕ} (M R₀ δ : ℝ) :
    equilibriumTwoPointResponse (d := d) M R₀ δ = fun ta tb r ↦
      R₀ * heaviside (ta - tb) * (ta - tb) ^ (-2 * δ) *
        Real.exp (-(M / 2) * (‖r‖ ^ 2 / (ta - tb))) := by
  funext ta tb r; rfl

@[simp]
theorem equilibriumTwoPointResponse_apply {d : ℕ} (M R₀ δ ta tb : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    equilibriumTwoPointResponse M R₀ δ ta tb r =
      R₀ * heaviside (ta - tb) * (ta - tb) ^ (-2 * δ) *
        Real.exp (-(M / 2) * (‖r‖ ^ 2 / (ta - tb))) := by
  rfl

/-- Causality vanishing of `equilibriumTwoPointResponse` when `ta ≤ tb`. -/
theorem equilibriumTwoPointResponse_causal {d : ℕ} (M R₀ δ ta tb : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) (h : ta ≤ tb) :
    equilibriumTwoPointResponse M R₀ δ ta tb r = 0 := by
  simp [equilibriumTwoPointResponse_apply, sub_nonpos.mpr h]

/-- Repaired three-point Schrödinger invariant
`‖(tb - tc) • (ra - rc) - (ta - tc) • (rb - rc)‖^2 / ((ta - tb) * (ta - tc) * (tb - tc))`
matching Eq. `corr-gen` (line 526). -/
def threePointSchrodingerInv {d : ℕ} (ta tb tc : ℝ)
    (ra rb rc : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖(tb - tc) • (ra - rc) - (ta - tc) • (rb - rc)‖ ^ 2 /
    ((ta - tb) * (ta - tc) * (tb - tc))

theorem threePointSchrodingerInv_def {d : ℕ} :
    @threePointSchrodingerInv d = fun ta tb tc ra rb rc ↦
      ‖(tb - tc) • (ra - rc) - (ta - tc) • (rb - rc)‖ ^ 2 /
        ((ta - tb) * (ta - tc) * (tb - tc)) := by
  funext ta tb tc ra rb rc; rfl

@[simp]
theorem threePointSchrodingerInv_apply {d : ℕ} (ta tb tc : ℝ)
    (ra rb rc : EuclideanSpace ℝ (Fin d)) :
    threePointSchrodingerInv ta tb tc ra rb rc =
      ‖(tb - tc) • (ra - rc) - (ta - tc) • (rb - rc)‖ ^ 2 /
        ((ta - tb) * (ta - tc) * (tb - tc)) := by
  rfl

/-- Literal source TeX expression for the argument of `Φ_{ab,c}` at line 426,
`(‖ra - rc‖^2 * (tb - tc) - ‖rb - rc‖^2 * (ta - tc))^2 / ((ta - tb) * (ta - tc) * (tb - tc))`.
-/
def threePointSchrodingerInvLiteral {d : ℕ} (ta tb tc : ℝ)
    (ra rb rc : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖ra - rc‖ ^ 2 * (tb - tc) - ‖rb - rc‖ ^ 2 * (ta - tc)) ^ 2 /
    ((ta - tb) * (ta - tc) * (tb - tc))

theorem threePointSchrodingerInvLiteral_def {d : ℕ} :
    @threePointSchrodingerInvLiteral d = fun ta tb tc ra rb rc ↦
      (‖ra - rc‖ ^ 2 * (tb - tc) - ‖rb - rc‖ ^ 2 * (ta - tc)) ^ 2 /
        ((ta - tb) * (ta - tc) * (tb - tc)) := by
  funext ta tb tc ra rb rc; rfl

@[simp]
theorem threePointSchrodingerInvLiteral_apply {d : ℕ} (ta tb tc : ℝ)
    (ra rb rc : EuclideanSpace ℝ (Fin d)) :
    threePointSchrodingerInvLiteral ta tb tc ra rb rc =
      (‖ra - rc‖ ^ 2 * (tb - tc) - ‖rb - rc‖ ^ 2 * (ta - tc)) ^ 2 /
        ((ta - tb) * (ta - tc) * (tb - tc)) := by
  rfl

/-- Equilibrium three-point response kernel (`3points`, lines 421–428) using the repaired
Galilean- and scale-invariant argument `threePointSchrodingerInv`. -/
def equilibriumThreePointResponse {d : ℕ} (Ma Mb δa δb δc : ℝ) (Φ : ℝ → ℝ)
    (ta tb tc : ℝ) (ra rb rc : EuclideanSpace ℝ (Fin d)) : ℝ :=
  heaviside (ta - tc) * heaviside (tb - tc) *
    (ta - tc) ^ (-(δa + δc - δb)) * (tb - tc) ^ (-(δb + δc - δa)) *
    (ta - tb) ^ (-(δa + δb - δc)) *
    Real.exp (-(Ma / 2) * (‖ra - rc‖ ^ 2 / (ta - tc)) -
      (Mb / 2) * (‖rb - rc‖ ^ 2 / (tb - tc))) *
    Φ (threePointSchrodingerInv ta tb tc ra rb rc)

theorem equilibriumThreePointResponse_def {d : ℕ} (Ma Mb δa δb δc : ℝ) (Φ : ℝ → ℝ) :
    equilibriumThreePointResponse (d := d) Ma Mb δa δb δc Φ = fun ta tb tc ra rb rc ↦
      heaviside (ta - tc) * heaviside (tb - tc) *
        (ta - tc) ^ (-(δa + δc - δb)) * (tb - tc) ^ (-(δb + δc - δa)) *
        (ta - tb) ^ (-(δa + δb - δc)) *
        Real.exp (-(Ma / 2) * (‖ra - rc‖ ^ 2 / (ta - tc)) -
          (Mb / 2) * (‖rb - rc‖ ^ 2 / (tb - tc))) *
        Φ (threePointSchrodingerInv ta tb tc ra rb rc) := by
  funext ta tb tc ra rb rc; rfl

@[simp]
theorem equilibriumThreePointResponse_apply {d : ℕ} (Ma Mb δa δb δc : ℝ) (Φ : ℝ → ℝ)
    (ta tb tc : ℝ) (ra rb rc : EuclideanSpace ℝ (Fin d)) :
    equilibriumThreePointResponse Ma Mb δa δb δc Φ ta tb tc ra rb rc =
      heaviside (ta - tc) * heaviside (tb - tc) *
        (ta - tc) ^ (-(δa + δc - δb)) * (tb - tc) ^ (-(δb + δc - δa)) *
        (ta - tb) ^ (-(δa + δb - δc)) *
        Real.exp (-(Ma / 2) * (‖ra - rc‖ ^ 2 / (ta - tc)) -
          (Mb / 2) * (‖rb - rc‖ ^ 2 / (tb - tc))) *
        Φ (threePointSchrodingerInv ta tb tc ra rb rc) := by
  rfl

/-- Non-equilibrium two-point response function obtained from (`reponseHE`, line 473)
and (`2points`, lines 414–417). -/
def nonEquilTwoPointResponse {d : ℕ} (ξ ξTilde M R₀ δ : ℝ) (t s : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  t ^ ξ * s ^ ξTilde * equilibriumTwoPointResponse M R₀ δ t s r

theorem nonEquilTwoPointResponse_def {d : ℕ} (ξ ξTilde M R₀ δ : ℝ) :
    nonEquilTwoPointResponse (d := d) ξ ξTilde M R₀ δ = fun t s r ↦
      t ^ ξ * s ^ ξTilde * equilibriumTwoPointResponse M R₀ δ t s r := by
  funext t s r; rfl

@[simp]
theorem nonEquilTwoPointResponse_apply {d : ℕ} (ξ ξTilde M R₀ δ t s : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    nonEquilTwoPointResponse ξ ξTilde M R₀ δ t s r =
      t ^ ξ * s ^ ξTilde * equilibriumTwoPointResponse M R₀ δ t s r := by
  rfl

/-- Non-equilibrium three-point response function obtained from (`reponseHE`, line 474)
and (`3points`, lines 421–428):
`t_a^{ξ_a} t_b^{ξ_b} t_c^{ξ̃_c} ⟨φ_a φ_b φ̃_c⟩_0`. -/
def nonEquilThreePointResponse {d : ℕ} (ξa ξb ξcTilde Ma Mb δa δb δc : ℝ) (Φ : ℝ → ℝ)
    (ta tb tc : ℝ) (ra rb rc : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ta ^ ξa * tb ^ ξb * tc ^ ξcTilde *
    equilibriumThreePointResponse Ma Mb δa δb δc Φ ta tb tc ra rb rc

theorem nonEquilThreePointResponse_def {d : ℕ} (ξa ξb ξcTilde Ma Mb δa δb δc : ℝ)
    (Φ : ℝ → ℝ) :
    nonEquilThreePointResponse (d := d) ξa ξb ξcTilde Ma Mb δa δb δc Φ =
      fun ta tb tc ra rb rc ↦
        ta ^ ξa * tb ^ ξb * tc ^ ξcTilde *
          equilibriumThreePointResponse Ma Mb δa δb δc Φ ta tb tc ra rb rc := by
  funext ta tb tc ra rb rc; rfl

@[simp]
theorem nonEquilThreePointResponse_apply {d : ℕ} (ξa ξb ξcTilde Ma Mb δa δb δc : ℝ)
    (Φ : ℝ → ℝ) (ta tb tc : ℝ) (ra rb rc : EuclideanSpace ℝ (Fin d)) :
    nonEquilThreePointResponse ξa ξb ξcTilde Ma Mb δa δb δc Φ ta tb tc ra rb rc =
      ta ^ ξa * tb ^ ξb * tc ^ ξcTilde *
        equilibriumThreePointResponse Ma Mb δa δb δc Φ ta tb tc ra rb rc := by
  rfl

/-- Two-time response ageing scaling form (`2reponseR`, lines 504–505). -/
def twoTimeResponseScalingForm {d : ℕ} (R₀ M a a' lambdaR : ℝ) (t s : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  R₀ * s ^ (-1 - a) * (t / s) ^ (1 + a' - lambdaR / 2) * (t / s - 1) ^ (-1 - a') *
    Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t - s)))

theorem twoTimeResponseScalingForm_def {d : ℕ} (R₀ M a a' lambdaR : ℝ) :
    twoTimeResponseScalingForm (d := d) R₀ M a a' lambdaR = fun t s r ↦
      R₀ * s ^ (-1 - a) * (t / s) ^ (1 + a' - lambdaR / 2) * (t / s - 1) ^ (-1 - a') *
        Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t - s))) := by
  funext t s r; rfl

@[simp]
theorem twoTimeResponseScalingForm_apply {d : ℕ} (R₀ M a a' lambdaR t s : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    twoTimeResponseScalingForm R₀ M a a' lambdaR t s r =
      R₀ * s ^ (-1 - a) * (t / s) ^ (1 + a' - lambdaR / 2) * (t / s - 1) ^ (-1 - a') *
        Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t - s))) := by
  rfl

/-- Dynamical `z = 2` scale invariance `(t, r) ↦ (λ^2 t, λ r)` of `threePointSchrodingerInv`. -/
theorem threePointSchrodingerInv_scale {d : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (ta tb tc : ℝ) (ra rb rc : EuclideanSpace ℝ (Fin d)) :
    threePointSchrodingerInv (lam ^ 2 * ta) (lam ^ 2 * tb) (lam ^ 2 * tc)
        (lam • ra) (lam • rb) (lam • rc) =
      threePointSchrodingerInv ta tb tc ra rb rc := by
  have hvec : (lam ^ 2 * tb - lam ^ 2 * tc) • (lam • ra - lam • rc) -
        (lam ^ 2 * ta - lam ^ 2 * tc) • (lam • rb - lam • rc) =
      lam ^ 3 • ((tb - tc) • (ra - rc) - (ta - tc) • (rb - rc)) := by module
  have hnum : ‖(lam ^ 2 * tb - lam ^ 2 * tc) • (lam • ra - lam • rc) -
        (lam ^ 2 * ta - lam ^ 2 * tc) • (lam • rb - lam • rc)‖ ^ 2 =
      lam ^ 6 * ‖(tb - tc) • (ra - rc) - (ta - tc) • (rb - rc)‖ ^ 2 := by
    rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hden : (lam ^ 2 * ta - lam ^ 2 * tb) * (lam ^ 2 * ta - lam ^ 2 * tc) *
        (lam ^ 2 * tb - lam ^ 2 * tc) =
      lam ^ 6 * ((ta - tb) * (ta - tc) * (tb - tc)) := by ring
  rw [threePointSchrodingerInv_apply, threePointSchrodingerInv_apply, hnum, hden]
  exact mul_div_mul_left _ _ (pow_ne_zero 6 hlam)

/-- Galilean boost invariance `r_i ↦ r_i + t_i v` of `threePointSchrodingerInv`. -/
theorem threePointSchrodingerInv_galileanBoost {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (ta tb tc : ℝ) (ra rb rc : EuclideanSpace ℝ (Fin d)) :
    threePointSchrodingerInv ta tb tc (ra + ta • v) (rb + tb • v) (rc + tc • v) =
      threePointSchrodingerInv ta tb tc ra rb rc := by
  have hvec : (tb - tc) • ((ra + ta • v) - (rc + tc • v)) -
        (ta - tc) • ((rb + tb • v) - (rc + tc • v)) =
      (tb - tc) • (ra - rc) - (ta - tc) • (rb - rc) := by module
  rw [threePointSchrodingerInv_apply, threePointSchrodingerInv_apply, hvec]

/-- Spatial translation invariance of `threePointSchrodingerInv`. -/
theorem threePointSchrodingerInv_spaceTrans {d : ℕ} (r0 : EuclideanSpace ℝ (Fin d))
    (ta tb tc : ℝ) (ra rb rc : EuclideanSpace ℝ (Fin d)) :
    threePointSchrodingerInv ta tb tc (ra + r0) (rb + r0) (rc + r0) =
      threePointSchrodingerInv ta tb tc ra rb rc := by
  simp [threePointSchrodingerInv_apply]

/-- Time translation invariance of `threePointSchrodingerInv`. -/
theorem threePointSchrodingerInv_timeTrans {d : ℕ} (t0 ta tb tc : ℝ)
    (ra rb rc : EuclideanSpace ℝ (Fin d)) :
    threePointSchrodingerInv (ta + t0) (tb + t0) (tc + t0) ra rb rc =
      threePointSchrodingerInv ta tb tc ra rb rc := by
  simp only [threePointSchrodingerInv_apply, add_sub_add_right_eq_sub]

/-- Dynamical `z = 2` dilatation covariance of `equilibriumThreePointResponse`. -/
theorem equilibriumThreePointResponse_scale {d : ℕ} (Ma Mb δa δb δc : ℝ) (Φ : ℝ → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {ta tb tc : ℝ} (htb : tb < ta)
    (ra rb rc : EuclideanSpace ℝ (Fin d)) :
    equilibriumThreePointResponse Ma Mb δa δb δc Φ
        (lam ^ 2 * ta) (lam ^ 2 * tb) (lam ^ 2 * tc) (lam • ra) (lam • rb) (lam • rc) =
      lam ^ (-2 * (δa + δb + δc)) *
        equilibriumThreePointResponse Ma Mb δa δb δc Φ ta tb tc ra rb rc := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  by_cases htc : tc < tb
  · have hta : tc < ta := lt_trans htc htb
    have hr1 : ‖lam • ra - lam • rc‖ ^ 2 / (lam ^ 2 * ta - lam ^ 2 * tc) =
        ‖ra - rc‖ ^ 2 / (ta - tc) := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_sub]
      exact mul_div_mul_left _ _ (ne_of_gt hlam2)
    have hr2 : ‖lam • rb - lam • rc‖ ^ 2 / (lam ^ 2 * tb - lam ^ 2 * tc) =
        ‖rb - rc‖ ^ 2 / (tb - tc) := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_sub]
      exact mul_div_mul_left _ _ (ne_of_gt hlam2)
    have hpow : ∀ p : ℝ, (lam ^ 2) ^ p = lam ^ (2 * p) := fun p ↦ by
      rw [← Real.rpow_natCast lam 2, ← Real.rpow_mul (le_of_lt hlam)]; norm_num
    have hcomb : lam ^ (2 * -(δa + δc - δb)) * lam ^ (2 * -(δb + δc - δa)) *
          lam ^ (2 * -(δa + δb - δc)) = lam ^ (-2 * (δa + δb + δc)) := by
      rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]; congr 1; ring
    rw [equilibriumThreePointResponse_apply, equilibriumThreePointResponse_apply,
      heaviside_pos (mul_pos hlam2 (sub_pos.mpr hta) |>.trans_eq (by ring)),
      heaviside_pos (mul_pos hlam2 (sub_pos.mpr htc) |>.trans_eq (by ring)),
      heaviside_pos (sub_pos.mpr hta), heaviside_pos (sub_pos.mpr htc),
      threePointSchrodingerInv_scale (ne_of_gt hlam), hr1, hr2,
      show lam ^ 2 * ta - lam ^ 2 * tc = lam ^ 2 * (ta - tc) from by ring,
      show lam ^ 2 * tb - lam ^ 2 * tc = lam ^ 2 * (tb - tc) from by ring,
      show lam ^ 2 * ta - lam ^ 2 * tb = lam ^ 2 * (ta - tb) from by ring,
      Real.mul_rpow (le_of_lt hlam2) (le_of_lt (sub_pos.mpr hta)),
      Real.mul_rpow (le_of_lt hlam2) (le_of_lt (sub_pos.mpr htc)),
      Real.mul_rpow (le_of_lt hlam2) (le_of_lt (sub_pos.mpr htb)),
      hpow, hpow, hpow]
    linear_combination (1 * 1 * (ta - tc) ^ (-(δa + δc - δb)) * (tb - tc) ^ (-(δb + δc - δa)) *
      (ta - tb) ^ (-(δa + δb - δc)) * Real.exp (-(Ma / 2) * (‖ra - rc‖ ^ 2 / (ta - tc)) -
        Mb / 2 * (‖rb - rc‖ ^ 2 / (tb - tc))) *
      Φ (threePointSchrodingerInv ta tb tc ra rb rc)) * hcomb
  · have htc' : tb ≤ tc := not_lt.mp htc
    have htc'' : lam ^ 2 * tb ≤ lam ^ 2 * tc := mul_le_mul_of_nonneg_left htc' (le_of_lt hlam2)
    simp [equilibriumThreePointResponse_apply, sub_nonpos.mpr htc', sub_nonpos.mpr htc'']

/-- Dynamical `z = 2` dilatation covariance of `nonEquilThreePointResponse` with effective
scaling dimensions `δ_i - ξ_i` when `0 < ta`, `0 < tb`, `0 < tc`, and `tb < ta`. -/
theorem nonEquilThreePointResponse_scale {d : ℕ}
    (ξa ξb ξcTilde Ma Mb δa δb δc : ℝ) (Φ : ℝ → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {ta tb tc : ℝ} (hta : 0 < ta) (htb : 0 < tb) (htc : 0 < tc)
    (htba : tb < ta) (ra rb rc : EuclideanSpace ℝ (Fin d)) :
    nonEquilThreePointResponse ξa ξb ξcTilde Ma Mb δa δb δc Φ
        (lam ^ 2 * ta) (lam ^ 2 * tb) (lam ^ 2 * tc) (lam • ra) (lam • rb) (lam • rc) =
      lam ^ (-2 * ((δa - ξa) + (δb - ξb) + (δc - ξcTilde))) *
        nonEquilThreePointResponse ξa ξb ξcTilde Ma Mb δa δb δc Φ ta tb tc ra rb rc := by
  have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hpow : ∀ p : ℝ, (lam ^ 2) ^ p = lam ^ (2 * p) := fun p ↦ by
    rw [← Real.rpow_natCast lam 2, ← Real.rpow_mul (le_of_lt hlam)]; norm_num
  have hcomb : lam ^ (2 * ξa) * lam ^ (2 * ξb) * lam ^ (2 * ξcTilde) *
        lam ^ (-2 * (δa + δb + δc)) =
      lam ^ (-2 * ((δa - ξa) + (δb - ξb) + (δc - ξcTilde))) := by
    rw [← Real.rpow_add hlam, ← Real.rpow_add hlam, ← Real.rpow_add hlam]
    congr 1; ring
  rw [nonEquilThreePointResponse_apply, nonEquilThreePointResponse_apply,
    Real.mul_rpow hlam2 (le_of_lt hta), Real.mul_rpow hlam2 (le_of_lt htb),
    Real.mul_rpow hlam2 (le_of_lt htc), hpow, hpow, hpow,
    equilibriumThreePointResponse_scale Ma Mb δa δb δc Φ hlam htba]
  linear_combination (ta ^ ξa * tb ^ ξb * tc ^ ξcTilde *
    equilibriumThreePointResponse Ma Mb δa δb δc Φ ta tb tc ra rb rc) * hcomb

/-! ### 1D Ward identities and the non-equilibrium scaling form (`2reponse`) -/

private lemma hasDerivAt_eqTwoPt_time (M R₀ δ rr : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v ↦ R₀ * v ^ (-2 * δ) * Real.exp (-(M / 2) * (rr ^ 2 / v)))
      (((-2 * δ) / u + (M / 2) * rr ^ 2 / u ^ 2) *
        (R₀ * u ^ (-2 * δ) * Real.exp (-(M / 2) * (rr ^ 2 / u)))) u := by
  have hne : u ≠ 0 := ne_of_gt hu
  have hpow := (Real.hasDerivAt_rpow_const (Or.inl hne) (p := -2 * δ)).const_mul R₀
  have harg : HasDerivAt (fun v ↦ -(M / 2) * (rr ^ 2 / v)) ((M / 2) * rr ^ 2 / u ^ 2) u := by
    convert (((hasDerivAt_id u).inv hne).const_mul (-(M / 2) * rr ^ 2)) using 1
    · funext v; simp [id_eq, div_eq_mul_inv, mul_assoc]
    · simp [id_eq]; ring
  have hrpow : u ^ (-2 * δ - 1) = u ^ (-2 * δ) / u := by rw [Real.rpow_sub hu, Real.rpow_one]
  convert hpow.mul harg.exp using 1
  rw [hrpow]; field_simp

private lemma deriv_ta_eqTwoPt (M R₀ δ ra rb : ℝ) {ta tb : ℝ} (htb : tb < ta) :
    deriv (fun τ ↦ equilibriumTwoPointResponse M R₀ δ τ tb (euclid1D (ra - rb))) ta =
      ((-2 * δ) / (ta - tb) + (M / 2) * (ra - rb) ^ 2 / (ta - tb) ^ 2) *
        equilibriumTwoPointResponse M R₀ δ ta tb (euclid1D (ra - rb)) := by
  have hdt : 0 < ta - tb := sub_pos.mpr htb
  have hcomp := (hasDerivAt_eqTwoPt_time M R₀ δ (ra - rb) hdt).comp_sub_const ta tb
  have hev : (fun τ ↦ equilibriumTwoPointResponse M R₀ δ τ tb (euclid1D (ra - rb))) =ᶠ[nhds ta]
      fun τ ↦ R₀ * (τ - tb) ^ (-2 * δ) * Real.exp (-(M / 2) * ((ra - rb) ^ 2 / (τ - tb))) := by
    filter_upwards [isOpen_Ioi.mem_nhds htb] with τ hτ
    simp only [equilibriumTwoPointResponse_apply, heaviside_pos (sub_pos.mpr hτ),
      norm_sq_euclid1D, mul_one]
  rw [(hcomp.congr_of_eventuallyEq hev).deriv]
  simp only [equilibriumTwoPointResponse_apply, heaviside_pos hdt, norm_sq_euclid1D, mul_one]

private lemma deriv_tb_eqTwoPt (M R₀ δ ra rb : ℝ) {ta tb : ℝ} (htb : tb < ta) :
    deriv (fun σ ↦ equilibriumTwoPointResponse M R₀ δ ta σ (euclid1D (ra - rb))) tb =
      -(((-2 * δ) / (ta - tb) + (M / 2) * (ra - rb) ^ 2 / (ta - tb) ^ 2) *
        equilibriumTwoPointResponse M R₀ δ ta tb (euclid1D (ra - rb))) := by
  have hdt : 0 < ta - tb := sub_pos.mpr htb
  have hcomp := (hasDerivAt_eqTwoPt_time M R₀ δ (ra - rb) hdt).comp_const_sub ta tb
  have hev : (fun σ ↦ equilibriumTwoPointResponse M R₀ δ ta σ (euclid1D (ra - rb))) =ᶠ[nhds tb]
      fun σ ↦ R₀ * (ta - σ) ^ (-2 * δ) * Real.exp (-(M / 2) * ((ra - rb) ^ 2 / (ta - σ))) := by
    filter_upwards [isOpen_Iio.mem_nhds htb] with σ hσ
    simp only [equilibriumTwoPointResponse_apply, heaviside_pos (sub_pos.mpr hσ),
      norm_sq_euclid1D, mul_one]
  rw [(hcomp.congr_of_eventuallyEq hev).deriv]
  simp only [equilibriumTwoPointResponse_apply, heaviside_pos hdt, norm_sq_euclid1D, mul_one]

private lemma deriv_ra_eqTwoPt (M R₀ δ ra rb : ℝ) {ta tb : ℝ} (_htb : tb < ta) :
    deriv (fun x ↦ equilibriumTwoPointResponse M R₀ δ ta tb (euclid1D (x - rb))) ra =
      (-M * (ra - rb) / (ta - tb)) *
        equilibriumTwoPointResponse M R₀ δ ta tb (euclid1D (ra - rb)) := by
  have harg := ((((hasDerivAt_id ra).sub_const rb).fun_pow 2).div_const (ta - tb)).const_mul
    (-(M / 2))
  have hall : HasDerivAt (fun x ↦ equilibriumTwoPointResponse M R₀ δ ta tb (euclid1D (x - rb)))
      ((-M * (ra - rb) / (ta - tb)) *
        equilibriumTwoPointResponse M R₀ δ ta tb (euclid1D (ra - rb))) ra := by
    convert harg.exp.const_mul (R₀ * heaviside (ta - tb) * (ta - tb) ^ (-2 * δ)) using 1
    · funext x; simp [equilibriumTwoPointResponse_apply]
    · simp [equilibriumTwoPointResponse_apply]; ring
  exact hall.deriv

private lemma deriv_rb_eqTwoPt (M R₀ δ ra rb : ℝ) {ta tb : ℝ} (_htb : tb < ta) :
    deriv (fun y ↦ equilibriumTwoPointResponse M R₀ δ ta tb (euclid1D (ra - y))) rb =
      (M * (ra - rb) / (ta - tb)) *
        equilibriumTwoPointResponse M R₀ δ ta tb (euclid1D (ra - rb)) := by
  have harg := ((((hasDerivAt_id rb).const_sub ra).fun_pow 2).div_const (ta - tb)).const_mul
    (-(M / 2))
  have hall : HasDerivAt (fun y ↦ equilibriumTwoPointResponse M R₀ δ ta tb (euclid1D (ra - y)))
      ((M * (ra - rb) / (ta - tb)) *
        equilibriumTwoPointResponse M R₀ δ ta tb (euclid1D (ra - rb))) rb := by
    convert harg.exp.const_mul (R₀ * heaviside (ta - tb) * (ta - tb) ^ (-2 * δ)) using 1
    · funext y; simp [equilibriumTwoPointResponse_apply]
    · simp [equilibriumTwoPointResponse_apply]; ring
  exact hall.deriv

/-- Mass-conservation Ward identity (`M_a + M̃_b = 0`) for the equilibrium two-point kernel. -/
theorem equilibriumTwoPointResponse_ward_M0 (M R₀ δ ta tb ra rb : ℝ) :
    schrodingerM0 M (fun t r ↦ equilibriumTwoPointResponse M R₀ δ t tb (euclid1D (r - rb))) ta ra +
      schrodingerM0 (-M)
        (fun s y ↦ equilibriumTwoPointResponse M R₀ δ ta s (euclid1D (ra - y))) tb rb = 0 := by
  simp only [schrodingerM0_apply]; ring

/-- Spatial translation Ward identity (`Y_{-1/2}`) for the equilibrium two-point kernel. -/
theorem equilibriumTwoPointResponse_ward_Y_false (M R₀ δ ta tb ra rb : ℝ) (htb : tb < ta) :
    schrodingerY false M
        (fun t r ↦ equilibriumTwoPointResponse M R₀ δ t tb (euclid1D (r - rb))) ta ra +
      schrodingerY false (-M)
        (fun s y ↦ equilibriumTwoPointResponse M R₀ δ ta s (euclid1D (ra - y))) tb rb = 0 := by
  simp only [schrodingerY_false]
  rw [deriv_ra_eqTwoPt M R₀ δ ra rb htb, deriv_rb_eqTwoPt M R₀ δ ra rb htb]; ring

/-- Galilean boost Ward identity (`Y_{1/2}`) for the equilibrium two-point kernel. -/
theorem equilibriumTwoPointResponse_ward_Y_true (M R₀ δ ta tb ra rb : ℝ) (htb : tb < ta) :
    schrodingerY true M
        (fun t r ↦ equilibriumTwoPointResponse M R₀ δ t tb (euclid1D (r - rb))) ta ra +
      schrodingerY true (-M)
        (fun s y ↦ equilibriumTwoPointResponse M R₀ δ ta s (euclid1D (ra - y))) tb rb = 0 := by
  have hne : ta - tb ≠ 0 := sub_ne_zero.mpr (ne_of_gt htb)
  simp only [schrodingerY_true]
  rw [deriv_ra_eqTwoPt M R₀ δ ra rb htb, deriv_rb_eqTwoPt M R₀ δ ra rb htb]; field_simp; ring

/-- Time-translation Ward identity (`X_{-1}`) for the equilibrium two-point kernel. -/
theorem equilibriumTwoPointResponse_ward_XNegOne (M R₀ δ ta tb ra rb : ℝ) (htb : tb < ta) :
    schrodingerX (-1) M δ
        (fun t r ↦ equilibriumTwoPointResponse M R₀ δ t tb (euclid1D (r - rb))) ta ra +
      schrodingerX (-1) (-M) δ
        (fun s y ↦ equilibriumTwoPointResponse M R₀ δ ta s (euclid1D (ra - y))) tb rb = 0 := by
  simp only [schrodingerX_neg_one]
  rw [deriv_ta_eqTwoPt M R₀ δ ra rb htb, deriv_tb_eqTwoPt M R₀ δ ra rb htb]; ring

/-- Dilatation Ward identity (`X_0`) for the equilibrium two-point kernel. -/
theorem equilibriumTwoPointResponse_ward_XZero (M R₀ δ ta tb ra rb : ℝ) (htb : tb < ta) :
    schrodingerX 0 M δ
        (fun t r ↦ equilibriumTwoPointResponse M R₀ δ t tb (euclid1D (r - rb))) ta ra +
      schrodingerX 0 (-M) δ
        (fun s y ↦ equilibriumTwoPointResponse M R₀ δ ta s (euclid1D (ra - y))) tb rb = 0 := by
  have hne : ta - tb ≠ 0 := sub_ne_zero.mpr (ne_of_gt htb)
  simp only [schrodingerX_zero]
  rw [deriv_ta_eqTwoPt M R₀ δ ra rb htb, deriv_tb_eqTwoPt M R₀ δ ra rb htb,
    deriv_ra_eqTwoPt M R₀ δ ra rb htb, deriv_rb_eqTwoPt M R₀ δ ra rb htb]
  field_simp; ring

/-- Special conformal Ward identity (`X_1`) for the equilibrium two-point kernel. -/
theorem equilibriumTwoPointResponse_ward_XOne (M R₀ δ ta tb ra rb : ℝ) (htb : tb < ta) :
    schrodingerX 1 M δ
        (fun t r ↦ equilibriumTwoPointResponse M R₀ δ t tb (euclid1D (r - rb))) ta ra +
      schrodingerX 1 (-M) δ
        (fun s y ↦ equilibriumTwoPointResponse M R₀ δ ta s (euclid1D (ra - y))) tb rb = 0 := by
  have hne : ta - tb ≠ 0 := sub_ne_zero.mpr (ne_of_gt htb)
  simp only [schrodingerX_one]
  rw [deriv_ta_eqTwoPt M R₀ δ ra rb htb, deriv_tb_eqTwoPt M R₀ δ ra rb htb,
    deriv_ra_eqTwoPt M R₀ δ ra rb htb, deriv_rb_eqTwoPt M R₀ δ ra rb htb]
  field_simp; ring

private lemma conjByTimeRpow_schrodingerX_constMul (ξ : ℝ) (n : ℤ) (M δ c : ℝ)
    (F : ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    conjByTimeRpow ξ (schrodingerX n M δ) (fun τ x ↦ τ ^ ξ * (c * F τ x)) t r =
      t ^ ξ * c * schrodingerX n M δ F t r := by
  have hpow : ∀ {τ : ℝ}, 0 < τ → τ ^ (-ξ) * τ ^ ξ = 1 := fun hτ ↦ by
    rw [← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero]
  have hev : (fun τ ↦ τ ^ (-ξ) * (τ ^ ξ * (c * F τ r))) =ᶠ[nhds t] fun τ ↦ c * F τ r := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ
    rw [← mul_assoc, hpow hτ, one_mul]
  have hdt : deriv (fun τ ↦ τ ^ (-ξ) * (τ ^ ξ * (c * F τ r))) t =
      c * deriv (fun τ ↦ F τ r) t := by
    rw [hev.deriv_eq, deriv_const_mul_field]
  have hdr : deriv (fun x ↦ t ^ (-ξ) * (t ^ ξ * (c * F t x))) r = c * deriv (fun x ↦ F t x) r := by
    have hfn : (fun x ↦ t ^ (-ξ) * (t ^ ξ * (c * F t x))) = fun x ↦ c * F t x := funext fun x ↦ by
      rw [← mul_assoc, hpow ht, one_mul]
    rw [hfn, deriv_const_mul_field]
  have hpt : t ^ (-ξ) * (t ^ ξ * (c * F t r)) = c * F t r := by rw [← mul_assoc, hpow ht, one_mul]
  rw [conjByTimeRpow_apply, schrodingerX_def, schrodingerX_def]
  dsimp only
  rw [hdt, hdr, hpt]; ring

private lemma nonEquilTwoPointResponse_ward_schrodingerX (n : ℤ)
    (hward : ∀ (M R₀ δ ta tb ra rb : ℝ), tb < ta →
      schrodingerX n M δ
          (fun t r ↦ equilibriumTwoPointResponse M R₀ δ t tb (euclid1D (r - rb))) ta ra +
        schrodingerX n (-M) δ
          (fun s y ↦ equilibriumTwoPointResponse M R₀ δ ta s (euclid1D (ra - y))) tb rb = 0)
    (ξ ξTilde M R₀ δ t s ra rb : ℝ) (hs : 0 < s) (hst : s < t) :
    conjByTimeRpow ξ (schrodingerX n M δ)
        (fun τ x ↦ nonEquilTwoPointResponse ξ ξTilde M R₀ δ τ s (euclid1D (x - rb))) t ra +
      conjByTimeRpow ξTilde (schrodingerX n (-M) δ)
        (fun σ y ↦ nonEquilTwoPointResponse ξ ξTilde M R₀ δ t σ (euclid1D (ra - y))) s rb = 0 := by
  have ha : (fun τ x ↦ nonEquilTwoPointResponse ξ ξTilde M R₀ δ τ s (euclid1D (x - rb))) =
      fun τ x ↦ τ ^ ξ * (s ^ ξTilde *
        equilibriumTwoPointResponse M R₀ δ τ s (euclid1D (x - rb))) := by
    funext τ x; simp only [nonEquilTwoPointResponse_apply, mul_assoc]
  have hb : (fun σ y ↦ nonEquilTwoPointResponse ξ ξTilde M R₀ δ t σ (euclid1D (ra - y))) =
      fun σ y ↦ σ ^ ξTilde * (t ^ ξ *
        equilibriumTwoPointResponse M R₀ δ t σ (euclid1D (ra - y))) := by
    funext σ y; simp only [nonEquilTwoPointResponse_apply]; ring
  rw [ha, hb, conjByTimeRpow_schrodingerX_constMul ξ n M δ (s ^ ξTilde) _ (lt_trans hs hst) ra,
    conjByTimeRpow_schrodingerX_constMul ξTilde n (-M) δ (t ^ ξ) _ hs rb]
  have hw := hward M R₀ δ t s ra rb hst
  linear_combination (t ^ ξ * s ^ ξTilde) * hw

/-- Conjugated `X_{-1}` Ward identity for `nonEquilTwoPointResponse`. -/
theorem nonEquilTwoPointResponse_ward_XNegOne
    (ξ ξTilde M R₀ δ t s ra rb : ℝ) (hs : 0 < s) (hst : s < t) :
    conjByTimeRpow ξ (schrodingerX (-1) M δ)
        (fun τ x ↦ nonEquilTwoPointResponse ξ ξTilde M R₀ δ τ s (euclid1D (x - rb))) t ra +
      conjByTimeRpow ξTilde (schrodingerX (-1) (-M) δ)
        (fun σ y ↦ nonEquilTwoPointResponse ξ ξTilde M R₀ δ t σ (euclid1D (ra - y))) s rb = 0 :=
  nonEquilTwoPointResponse_ward_schrodingerX (-1)
    equilibriumTwoPointResponse_ward_XNegOne ξ ξTilde M R₀ δ t s ra rb hs hst

/-- Conjugated `X_0` Ward identity for `nonEquilTwoPointResponse`. -/
theorem nonEquilTwoPointResponse_ward_XZero
    (ξ ξTilde M R₀ δ t s ra rb : ℝ) (hs : 0 < s) (hst : s < t) :
    conjByTimeRpow ξ (schrodingerX 0 M δ)
        (fun τ x ↦ nonEquilTwoPointResponse ξ ξTilde M R₀ δ τ s (euclid1D (x - rb))) t ra +
      conjByTimeRpow ξTilde (schrodingerX 0 (-M) δ)
        (fun σ y ↦ nonEquilTwoPointResponse ξ ξTilde M R₀ δ t σ (euclid1D (ra - y))) s rb = 0 :=
  nonEquilTwoPointResponse_ward_schrodingerX 0
    equilibriumTwoPointResponse_ward_XZero ξ ξTilde M R₀ δ t s ra rb hs hst

/-- Conjugated `X_1` Ward identity for `nonEquilTwoPointResponse`. -/
theorem nonEquilTwoPointResponse_ward_XOne
    (ξ ξTilde M R₀ δ t s ra rb : ℝ) (hs : 0 < s) (hst : s < t) :
    conjByTimeRpow ξ (schrodingerX 1 M δ)
        (fun τ x ↦ nonEquilTwoPointResponse ξ ξTilde M R₀ δ τ s (euclid1D (x - rb))) t ra +
      conjByTimeRpow ξTilde (schrodingerX 1 (-M) δ)
        (fun σ y ↦ nonEquilTwoPointResponse ξ ξTilde M R₀ δ t σ (euclid1D (ra - y))) s rb = 0 :=
  nonEquilTwoPointResponse_ward_schrodingerX 1
    equilibriumTwoPointResponse_ward_XOne ξ ξTilde M R₀ δ t s ra rb hs hst

/-- Equivalence of `nonEquilTwoPointResponse` (`reponseHE`, `2points`) with the ageing scaling
form `twoTimeResponseScalingForm` (`2reponse`, lines 500–511) under `2reponse-exp`. -/
theorem nonEquilTwoPointResponse_eq_scalingForm {d : ℕ}
    (ξ ξTilde M R₀ δ a a' lambdaR t s : ℝ) (r : EuclideanSpace ℝ (Fin d))
    (hs : 0 < s) (hst : s < t) (hlam : lambdaR / 2 = 2 * δ - ξ)
    (ha : 1 + a = 2 * δ - ξ - ξTilde) (ha' : a' - a = ξ + ξTilde) :
    nonEquilTwoPointResponse ξ ξTilde M R₀ δ t s r =
      twoTimeResponseScalingForm R₀ M a a' lambdaR t s r := by
  have ht : 0 < t := lt_trans hs hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hne_s : s ≠ 0 := ne_of_gt hs
  have hrat : t / s - 1 = (t - s) / s := by field_simp
  have hp1 : (t / s) ^ ξ = t ^ ξ * s ^ (-ξ) := by
    rw [Real.div_rpow (le_of_lt ht) (le_of_lt hs), div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hs)]
  have hp2 : ((t - s) / s) ^ (-2 * δ) = (t - s) ^ (-2 * δ) * s ^ (2 * δ) := by
    rw [Real.div_rpow (le_of_lt hts) (le_of_lt hs), div_eq_mul_inv,
      ← Real.rpow_neg (le_of_lt hs)]; congr 2; ring
  have hs_pow : s ^ (-2 * δ + ξ + ξTilde) * s ^ (-ξ) * s ^ (2 * δ) = s ^ ξTilde := by
    rw [← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring
  rw [nonEquilTwoPointResponse_apply, equilibriumTwoPointResponse_apply,
    twoTimeResponseScalingForm_apply, heaviside_pos hts,
    show -1 - a = -2 * δ + ξ + ξTilde from by linarith,
    show 1 + a' - lambdaR / 2 = ξ from by linarith,
    show -1 - a' = -2 * δ from by linarith, hrat, hp1, hp2]
  linear_combination (R₀ * t ^ ξ * (t - s) ^ (-2 * δ) *
    Real.exp (-(M / 2) * (‖r‖ ^ 2 / (t - s)))) * hs_pow.symm

/-! ### Case-1 counterexample for the literal three-point invariant at line 426
(`README.md#formalization-notes`) -/

/-- Under `z = 2` rescaling `(t, r) ↦ (λ^2 t, λ r)`, `threePointSchrodingerInvLiteral`
rescales by `λ^2` instead of remaining invariant. -/
theorem threePointSchrodingerInvLiteral_scale {d : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (ta tb tc : ℝ) (ra rb rc : EuclideanSpace ℝ (Fin d)) :
    threePointSchrodingerInvLiteral (lam ^ 2 * ta) (lam ^ 2 * tb) (lam ^ 2 * tc)
        (lam • ra) (lam • rb) (lam • rc) =
      lam ^ 2 * threePointSchrodingerInvLiteral ta tb tc ra rb rc := by
  have hs : ∀ u v : EuclideanSpace ℝ (Fin d), ‖lam • u - lam • v‖ ^ 2 = lam ^ 2 * ‖u - v‖ ^ 2 :=
    fun u v ↦ by rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnum : (‖lam • ra - lam • rc‖ ^ 2 * (lam ^ 2 * tb - lam ^ 2 * tc) -
        ‖lam • rb - lam • rc‖ ^ 2 * (lam ^ 2 * ta - lam ^ 2 * tc)) ^ 2 =
      lam ^ 8 * (‖ra - rc‖ ^ 2 * (tb - tc) - ‖rb - rc‖ ^ 2 * (ta - tc)) ^ 2 := by
    rw [hs ra rc, hs rb rc]; ring
  have hden : (lam ^ 2 * ta - lam ^ 2 * tb) * (lam ^ 2 * ta - lam ^ 2 * tc) *
        (lam ^ 2 * tb - lam ^ 2 * tc) =
      lam ^ 6 * ((ta - tb) * (ta - tc) * (tb - tc)) := by ring
  rw [threePointSchrodingerInvLiteral_apply, threePointSchrodingerInvLiteral_apply, hnum, hden,
    show lam ^ 8 = lam ^ 6 * lam ^ 2 from by ring, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero 6 hlam)]
  ring

/-- Counterexample showing literal line 426 fails `z = 2` scale invariance
`(t, r) ↦ (λ^2 t, λ r)` (scaling by `λ^2 = 4 ≠ 1` at `λ = 2`, `ta = 3, tb = 2, tc = 1`,
`ra = euclid1D 1, rb = rc = 0`). -/
theorem erratum_threePoint_invariant_counterexample :
    let lam : ℝ := 2
    let ta : ℝ := 3
    let tb : ℝ := 2
    let tc : ℝ := 1
    let ra : EuclideanSpace ℝ (Fin 1) := euclid1D 1
    let rb : EuclideanSpace ℝ (Fin 1) := 0
    let rc : EuclideanSpace ℝ (Fin 1) := 0
    threePointSchrodingerInvLiteral (lam ^ 2 * ta) (lam ^ 2 * tb) (lam ^ 2 * tc)
        (lam • ra) (lam • rb) (lam • rc) ≠
      threePointSchrodingerInvLiteral ta tb tc ra rb rc := by
  dsimp only
  rw [threePointSchrodingerInvLiteral_scale (by norm_num)]
  simp only [threePointSchrodingerInvLiteral_apply, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, norm_sq_euclid1D]
  norm_num

end Papers.arxiv_2505_22301
