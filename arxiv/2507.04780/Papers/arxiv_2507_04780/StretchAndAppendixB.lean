module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamal Dingle, Boumediene Hamzi, Marcus
   Hutter, Houman Owhadi, "Retrodicting Chaotic Systems: An Algorithmic Information Theory
   Approach", arXiv:2507.04780v2, https://arxiv.org/abs/2507.04780. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.MandelbrotSet
public import PaperLib.Dynamics.Interval.LogisticErgodic
public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2507_04780.EquidistributionAndExamples
public import Papers.arxiv_2507_04780.OrbitsAndRank

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Complex.Determinant
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Stretch-Based Reconstruction and Appendix B Map Analyses

Formalization of the local stretch-based reconstruction method from Section VI.D and the
map-by-map analysis in Appendix B
(`Local density=stretch-based reconstruction`) of Kamal Dingle, Boumediene Hamzi, Marcus Hutter,
and Houman Owhadi, *Retrodicting Chaotic Systems: An Algorithmic Information Theory Approach*,
`arXiv:2507.04780v2` (`main_PhysD_revision.tex`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Chain-rule stretch factor and local stretch density:
  `Papers.arxiv_2507_04780.stretchFactor`,
  `Papers.arxiv_2507_04780.stretchFactor_nonneg`,
  `Papers.arxiv_2507_04780.stretchFactor_zero`,
  `Papers.arxiv_2507_04780.stretchFactor_one`,
  `Papers.arxiv_2507_04780.deriv_iterate_succ`,
  `Papers.arxiv_2507_04780.stretchFactor_succ`,
  `Papers.arxiv_2507_04780.stretchFactor_eq_prod_of_orbit`,
  `Papers.arxiv_2507_04780.stretchDensity`,
  `Papers.arxiv_2507_04780.stretchDensity_nonneg`,
  `Papers.arxiv_2507_04780.stretchDensity_pos_iff`.
* Forward Gaussian variance propagation and rank equivalence:
  `Papers.arxiv_2507_04780.linearizedMap`,
  `Papers.arxiv_2507_04780.map_linearizedMap_gaussianReal`,
  `Papers.arxiv_2507_04780.map_linearizedMap_iterate_gaussianReal`,
  `Papers.arxiv_2507_04780.pushforward_variance_le_iff`,
  `Papers.arxiv_2507_04780.strictRank_stretchFactor_eq_strictRank_neg_stretchDensity`,
  `Papers.arxiv_2507_04780.tieBrokenRank_stretchFactor_eq_tieBrokenRank_neg_stretchDensity`.
* Tent and Bernoulli doubling maps (Appendix B):
  `Papers.arxiv_2507_04780.abs_deriv_tentMap_of_ne_half`,
  `Papers.arxiv_2507_04780.stretchFactor_tentMap`,
  `Papers.arxiv_2507_04780.strictRank_stretchFactor_tentMap_eq_one`,
  `Papers.arxiv_2507_04780.deriv_betaMap_two_of_forall_ne_int`,
  `Papers.arxiv_2507_04780.stretchFactor_betaMap_two`,
  `Papers.arxiv_2507_04780.strictRank_stretchFactor_betaMap_two_eq_one`.
* Full logistic map $\mu = 4$ (Appendix B):
  `Papers.arxiv_2507_04780.stretchFactor_logisticMap_four_mul_sqrt`,
  `Papers.arxiv_2507_04780.stretchFactor_logisticMap_four_of_iterate_eq`,
  `Papers.arxiv_2507_04780.stretchDensity_logisticMap_four_of_iterate_eq`,
  `Papers.arxiv_2507_04780.stretchDensity_fullLogisticMap_of_iterate_eq`,
  `Papers.arxiv_2507_04780.stretchDensity_logisticMap_four_mul_arcsineDensity`.
* Complex Julia map and Cauchy--Riemann real Jacobian determinant (Appendix B):
  `Papers.arxiv_2507_04780.deriv_iterate_quadraticMap`,
  `Papers.arxiv_2507_04780.norm_deriv_iterate_quadraticMap_sq`,
  `Papers.arxiv_2507_04780.abs_det_fderiv_real_of_differentiableAt_complex`,
  `Papers.arxiv_2507_04780.abs_det_fderiv_real_iterate_quadraticMap`,
  `Papers.arxiv_2507_04780.juliaStretchDensity`,
  `Papers.arxiv_2507_04780.juliaStretchDensity_eq_inv_abs_det_fderiv`,
  `Papers.arxiv_2507_04780.juliaStretchDensity_eq_inv_norm_deriv_sq`,
  `Papers.arxiv_2507_04780.juliaStretchDensity_one_half_ne_inv_norm_four_mul`.

## Source correspondence

Corresponds to `main_PhysD_revision.tex` (`arXiv:2507.04780v2`):
* Section VI.D (lines 1186–1200) & Appendix B (lines 1394–1420): stretch factor
  $|g'(x)|$ via the chain rule, inverse stretch density $\rho(x) = 1 / |g'(x)|$, forward Gaussian
  pushforward $\mathcal{N}(x, \varepsilon^2) \mapsto \mathcal{N}(g(x), [g'(x)\varepsilon]^2)$, and
  equivalence of minimal variance, smallest stretch factor, and largest stretch density.
* Appendix B, Tent and Bernoulli maps (lines 1432–1434): constant stretch factor $|g'(x)| = 2^n$ on
  regular orbits, rendering the stretch ranking vacuous (`strictRank = 1`).
* Appendix B, Logistic map $\mu = 4$ (lines 1425–1429): exact identity
  $|(L_4^n)'(x)| \sqrt{x(1-x)} = 2^n \sqrt{y(1-y)}$, so $\rho(x) \propto \sqrt{x(1-x)}$ cancels
  the $\mathrm{Beta}(1/2, 1/2)$ arcsine equilibrium density $(\pi\sqrt{x(1-x)})^{-1}$.
* Appendix B, Julia map (lines 1436–1439): Cauchy--Riemann Jacobian determinant
  $|\det(\nabla g(z))| = |g'(z)|^2 = 4^n \prod_{k=0}^{n-1} |f^k(z)|^2$ for $f(z) = z^2 + c$.

## Formalization Notes

* In `main_PhysD_revision.tex` (`arXiv:2507.04780v2`), Appendix B,
  line 1438, the Julia map stretch density is stated as
  $\rho(x) = 1 / |g'(z)|_2^2 = |4z|^{-1}$. While the general real Jacobian identity
  $\rho(z) = |\det(\nabla g(z))|^{-1} = |g'(z)|^{-2}$ is exact by the Cauchy--Riemann equations,
  for $f(z) = z^2 + c$ and $g = f^n$ the chain rule gives
  $g'(z) = 2^n \prod_{k=0}^{n-1} f^k(z)$, so
  $|\det(\nabla g(z))| = 4^n \prod_{k=0}^{n-1} |f^k(z)|^2$ (for $n = 1$, $|2z|^2 = 4|z|^2$, not
  $|4z|$). At $n = 1$ and $z = 1/2$, the true stretch density is
  `juliaStretchDensity c 1 (1 / 2) = 1`, whereas `‖(4 : ℂ) * (1 / 2 : ℂ)‖⁻¹ = 1 / 2`
  (`juliaStretchDensity_one_half_ne_inv_norm_four_mul`).
-/

public section

namespace Papers.arxiv_2507_04780

open Complex Dynamics Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

/-! ### Section 1: Chain-Rule Stretch Factor and Local Stretch Density -/

section StretchFactorAndDensity

/-- Magnitude of the $n$-step derivative $|(f^n)'(x)|$ ("stretch factor") of a map
`f : ℝ → ℝ` at `x : ℝ`. -/
@[nolint defsWithUnderscore] noncomputable def stretchFactor (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  |deriv (f^[n]) x|

/-- Definitional unfolding of `stretchFactor`. -/
theorem stretchFactor_def (f : ℝ → ℝ) (n : ℕ) :
    stretchFactor f n = fun x ↦ |deriv (f^[n]) x| := by rfl

/-- Pointwise evaluation formula for `stretchFactor`. -/
@[simp, grind =]
theorem stretchFactor_apply (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    stretchFactor f n x = |deriv (f^[n]) x| := by rfl

/-- The stretch factor is always nonnegative. -/
theorem stretchFactor_nonneg (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ stretchFactor f n x :=
  abs_nonneg _

/-- After `0` steps, the stretch factor is `1`. -/
theorem stretchFactor_zero (f : ℝ → ℝ) (x : ℝ) :
    stretchFactor f 0 x = 1 := by
  simp [stretchFactor_apply]

/-- After `1` step, the stretch factor equals `|deriv f x|`. -/
theorem stretchFactor_one (f : ℝ → ℝ) (x : ℝ) :
    stretchFactor f 1 x = |deriv f x| := by
  simp [stretchFactor_apply]

/-- Chain rule for the derivative of `f^[n + 1] = f ∘ f^[n]` at `x`. -/
theorem deriv_iterate_succ {f : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hf : DifferentiableAt ℝ f ((f^[n]) x)) (hfn : DifferentiableAt ℝ (f^[n]) x) :
    deriv (f^[n + 1]) x = deriv f ((f^[n]) x) * deriv (f^[n]) x := by
  rw [Function.iterate_succ']
  exact deriv_comp x hf hfn

/-- If `f` is differentiable at every point `(f^[k]) x` for `k < n`, then `f^[n]` is
differentiable at `x`. -/
theorem differentiableAt_iterate_of_orbit {f : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (h : ∀ k < n, DifferentiableAt ℝ f ((f^[k]) x)) :
    DifferentiableAt ℝ (f^[n]) x := by
  induction n with
  | zero =>
    rw [Function.iterate_zero]
    exact differentiableAt_id
  | succ k ih =>
    rw [Function.iterate_succ']
    refine DifferentiableAt.comp x (h k (Nat.lt_succ_self k)) ?_
    exact ih fun j hj ↦ h j (hj.trans (Nat.lt_succ_self k))

/-- Chain-rule recurrence for `stretchFactor`:
`|(f^(n+1))'(x)| = |f'(f^n(x))| * |(f^n)'(x)|`. -/
theorem stretchFactor_succ {f : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hf : DifferentiableAt ℝ f ((f^[n]) x)) (hfn : DifferentiableAt ℝ (f^[n]) x) :
    stretchFactor f (n + 1) x = |deriv f ((f^[n]) x)| * stretchFactor f n x := by
  rw [stretchFactor_apply, stretchFactor_apply, deriv_iterate_succ hf hfn, abs_mul]

/-- Product expansion of `stretchFactor` along a differentiable orbit segment. -/
theorem stretchFactor_eq_prod_of_orbit {f : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (h : ∀ k < n, DifferentiableAt ℝ f ((f^[k]) x)) :
    stretchFactor f n x = ∏ k ∈ Finset.range n, |deriv f ((f^[k]) x)| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : ∀ j < k, DifferentiableAt ℝ f ((f^[j]) x) :=
      fun j hj ↦ h j (hj.trans (Nat.lt_succ_self k))
    rw [stretchFactor_succ (h k (Nat.lt_succ_self k)) (differentiableAt_iterate_of_orbit hk),
      ih hk, Finset.prod_range_succ, mul_comm]

/-- Local stretch-based reconstruction density $\rho(x) := 1 / |(f^n)'(x)|$. -/
@[nolint defsWithUnderscore] noncomputable def stretchDensity (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (stretchFactor f n x)⁻¹

/-- Definitional unfolding of `stretchDensity`. -/
theorem stretchDensity_def (f : ℝ → ℝ) (n : ℕ) :
    stretchDensity f n = fun x ↦ (stretchFactor f n x)⁻¹ := by rfl

/-- Pointwise evaluation formula for `stretchDensity`. -/
@[simp, grind =]
theorem stretchDensity_apply (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    stretchDensity f n x = (stretchFactor f n x)⁻¹ := by rfl

/-- The local stretch density is always nonnegative. -/
theorem stretchDensity_nonneg (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ stretchDensity f n x :=
  inv_nonneg.mpr (stretchFactor_nonneg f n x)

/-- Positivity characterization for `stretchDensity`. -/
theorem stretchDensity_pos_iff {f : ℝ → ℝ} {n : ℕ} {x : ℝ} :
    0 < stretchDensity f n x ↔ 0 < stretchFactor f n x :=
  inv_pos

/-- Order-reversing duality between `stretchFactor` and `stretchDensity` at regular points. -/
theorem stretchDensity_le_iff_stretchFactor_ge {f : ℝ → ℝ} {n : ℕ} {x₁ x₂ : ℝ}
    (h₁ : 0 < stretchFactor f n x₁) (h₂ : 0 < stretchFactor f n x₂) :
    stretchDensity f n x₂ ≤ stretchDensity f n x₁ ↔
      stretchFactor f n x₁ ≤ stretchFactor f n x₂ :=
  inv_le_inv₀ h₂ h₁

end StretchFactorAndDensity

/-! ### Section 2: Forward Gaussian Variance Propagation and Rank Equivalence -/

section ForwardGaussianPropagation

/-- First-order affine linearization $u \mapsto g(x) + g'(x)(u - x)$ of `g : ℝ → ℝ` at `x`. -/
@[nolint defsWithUnderscore] noncomputable def linearizedMap (g : ℝ → ℝ) (x u : ℝ) : ℝ :=
  g x + deriv g x * (u - x)

/-- Definitional unfolding of `linearizedMap`. -/
theorem linearizedMap_def (g : ℝ → ℝ) (x : ℝ) :
    linearizedMap g x = fun u ↦ g x + deriv g x * (u - x) := by rfl

/-- Pointwise evaluation formula for `linearizedMap`. -/
@[simp, grind =]
theorem linearizedMap_apply (g : ℝ → ℝ) (x u : ℝ) :
    linearizedMap g x u = g x + deriv g x * (u - x) := by rfl

/-- **Forward Gaussian variance propagation**: pushing $\mathcal{N}(x, \varepsilon^2)$ forward
through the first-order linearization $u \mapsto g(x) + g'(x)(u - x)$ yields
$\mathcal{N}(g(x), [g'(x)\varepsilon]^2)$. -/
theorem map_linearizedMap_gaussianReal (g : ℝ → ℝ) (x ε : ℝ) :
    (gaussianReal x (NNReal.mk (ε ^ 2) (sq_nonneg ε))).map (linearizedMap g x) =
      gaussianReal (g x) (NNReal.mk ((deriv g x * ε) ^ 2) (sq_nonneg _)) := by
  have hfn : linearizedMap g x = fun u ↦ (g x - deriv g x * x) + deriv g x * u := by
    ext u
    rw [linearizedMap_apply]
    ring
  rw [hfn, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  congr 1
  · ring
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    ring

/-- Iterated forward Gaussian variance propagation for `g = f^[n]`: pushing
$\mathcal{N}(x, \varepsilon^2)$ through the linearization of $f^n$ at $x$ yields variance
$(\mathrm{stretchFactor}\;f\;n\;x \cdot \varepsilon)^2$. -/
theorem map_linearizedMap_iterate_gaussianReal (f : ℝ → ℝ) (n : ℕ) (x ε : ℝ) :
    (gaussianReal x (NNReal.mk (ε ^ 2) (sq_nonneg ε))).map (linearizedMap (f^[n]) x) =
      gaussianReal ((f^[n]) x) (NNReal.mk ((stretchFactor f n x * ε) ^ 2) (sq_nonneg _)) := by
  rw [map_linearizedMap_gaussianReal]
  congr 1
  ext
  simp only [NNReal.coe_mk, stretchFactor_apply, mul_pow, sq_abs]

/-- For $\varepsilon > 0$, smaller pushed-forward Gaussian variance $[g'(x_1)\varepsilon]^2 \le
[g'(x_2)\varepsilon]^2$ is equivalent to smaller stretch factor $|g'(x_1)| \le |g'(x_2)|$. -/
theorem pushforward_variance_le_iff {g : ℝ → ℝ} {x₁ x₂ ε : ℝ} (hε : 0 < ε) :
    (deriv g x₁ * ε) ^ 2 ≤ (deriv g x₂ * ε) ^ 2 ↔ |deriv g x₁| ≤ |deriv g x₂| := by
  have h1 : |(deriv g x₁) * ε| = |deriv g x₁| * ε := by
    rw [abs_mul, abs_of_pos hε]
  have h2 : |(deriv g x₂) * ε| = |deriv g x₂| * ε := by
    rw [abs_mul, abs_of_pos hε]
  rw [sq_le_sq, h1, h2, mul_le_mul_iff_left₀ hε]

/-- On regular points with positive stretch factors, minimizing `stretchFactor f n` is equivalent
to minimizing `-stretchDensity f n` (i.e., maximizing `stretchDensity f n`). -/
theorem stretchFactor_le_iff_neg_stretchDensity_le {f : ℝ → ℝ} {n : ℕ} {x₁ x₂ : ℝ}
    (h₁ : 0 < stretchFactor f n x₁) (h₂ : 0 < stretchFactor f n x₂) :
    stretchFactor f n x₁ ≤ stretchFactor f n x₂ ↔
      -(stretchDensity f n x₁) ≤ -(stretchDensity f n x₂) := by
  rw [neg_le_neg_iff]
  exact (stretchDensity_le_iff_stretchFactor_ge h₁ h₂).symm

/-- Strict equivalence of candidate ranks at a regular point `x` when sorting a regular candidate
set `C` by increasing `stretchFactor f n` versus decreasing `stretchDensity f n`. -/
theorem strictRank_stretchFactor_eq_strictRank_neg_stretchDensity
    (f : ℝ → ℝ) (n : ℕ) (C : Finset ℝ) (hpos : ∀ z ∈ C, 0 < stretchFactor f n z)
    {x : ℝ} (hx : 0 < stretchFactor f n x) :
    strictRank C (stretchFactor f n) x = strictRank C (fun z ↦ -(stretchDensity f n z)) x := by
  rw [strictRank_def, strictRank_def]
  congr 2
  ext z
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hz
  rw [← not_le, ← not_le, not_iff_not]
  exact stretchFactor_le_iff_neg_stretchDensity_le hx (hpos z hz)

/-- Equivalence of tie-broken candidate ranks at a regular point `x` when sorting a regular
candidate set `C` by increasing `stretchFactor f n` versus decreasing `stretchDensity f n`. -/
theorem tieBrokenRank_stretchFactor_eq_tieBrokenRank_neg_stretchDensity
    (f : ℝ → ℝ) (n : ℕ) (C : Finset ℝ) (hpos : ∀ z ∈ C, 0 < stretchFactor f n z)
    {x : ℝ} (hx : 0 < stretchFactor f n x) :
    tieBrokenRank C (stretchFactor f n) x =
      tieBrokenRank C (fun z ↦ -(stretchDensity f n z)) x := by
  rw [tieBrokenRank_def, tieBrokenRank_def]
  congr 2
  ext z
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hz
  have hlt_iff : stretchFactor f n z < stretchFactor f n x ↔
      -(stretchDensity f n z) < -(stretchDensity f n x) := by
    rw [← not_le, ← not_le, not_iff_not]
    exact stretchFactor_le_iff_neg_stretchDensity_le hx (hpos z hz)
  have heq_iff : stretchFactor f n z = stretchFactor f n x ↔
      -(stretchDensity f n z) = -(stretchDensity f n x) := by
    simp only [stretchDensity_apply, neg_inj, inv_inj]
  rw [hlt_iff, heq_iff]

end ForwardGaussianPropagation

/-! ### Section 3: Tent and Bernoulli Maps (Appendix B) -/

section TentAndBernoulliMaps

/-- On `(-∞, 1 / 2)`, `Dynamics.tentMap` has derivative `2`. -/
theorem hasDerivAt_tentMap_of_lt_half {x : ℝ} (hx : x < 1 / 2) :
    HasDerivAt tentMap 2 x := by
  have hd : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds hx] with y hy
  rw [tentMap_of_le_half hy.le]

/-- On `(1 / 2, ∞)`, `Dynamics.tentMap` has derivative `-2`. -/
theorem hasDerivAt_tentMap_of_half_lt {x : ℝ} (hx : 1 / 2 < x) :
    HasDerivAt tentMap (-2) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ 2 - 2 * y) (-2) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (2 : ℝ)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [tentMap_of_half_le hy.le]
  ring

/-- At every point `x ≠ 1 / 2`, `Dynamics.tentMap` is differentiable. -/
theorem differentiableAt_tentMap_of_ne_half {x : ℝ} (hx : x ≠ 1 / 2) :
    DifferentiableAt ℝ tentMap x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact (hasDerivAt_tentMap_of_lt_half hlt).differentiableAt
  · exact (hasDerivAt_tentMap_of_half_lt hgt).differentiableAt

/-- At every point `x ≠ 1 / 2`, `|deriv tentMap x| = 2`. -/
theorem abs_deriv_tentMap_of_ne_half {x : ℝ} (hx : x ≠ 1 / 2) :
    |deriv tentMap x| = 2 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [(hasDerivAt_tentMap_of_lt_half hlt).deriv]
    norm_num
  · rw [(hasDerivAt_tentMap_of_half_lt hgt).deriv]
    norm_num

/-- **Appendix B (Tent map)**: along any orbit segment avoiding the critical breakpoint `1 / 2`,
the `n`-step stretch factor of `Dynamics.tentMap` is constant and equal to `2 ^ n`. -/
theorem stretchFactor_tentMap (n : ℕ) (x : ℝ) (hx : ∀ k < n, (tentMap^[k]) x ≠ 1 / 2) :
    stretchFactor tentMap n x = (2 : ℝ) ^ n := by
  rw [stretchFactor_eq_prod_of_orbit fun k hk ↦ differentiableAt_tentMap_of_ne_half (hx k hk)]
  have hterm : ∀ k ∈ Finset.range n, |deriv tentMap ((tentMap^[k]) x)| = 2 :=
    fun k hk ↦ abs_deriv_tentMap_of_ne_half (hx k (Finset.mem_range.mp hk))
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

/-- **Appendix B (Tent map)**: along any orbit segment avoiding `1 / 2`, the `n`-step stretch
density of `Dynamics.tentMap` is constant and equal to `(2 ^ n)⁻¹`. -/
theorem stretchDensity_tentMap (n : ℕ) (x : ℝ) (hx : ∀ k < n, (tentMap^[k]) x ≠ 1 / 2) :
    stretchDensity tentMap n x = ((2 : ℝ) ^ n)⁻¹ := by
  rw [stretchDensity_apply, stretchFactor_tentMap n x hx]

/-- Global upper bound `stretchFactor tentMap n x ≤ 2 ^ n` from the $2$-Lipschitz property of
`Dynamics.tentMap`. -/
theorem stretchFactor_tentMap_le (n : ℕ) (x : ℝ) :
    stretchFactor tentMap n x ≤ (2 : ℝ) ^ n := by
  simpa [stretchFactor_apply, Real.norm_eq_abs] using
    norm_deriv_le_of_lipschitz (x₀ := x) (lipschitzWith_tentMap.iterate n)

/-- **Appendix B (Tent map vacuity)**: when all candidates in `C` avoid `1 / 2` up to step `n`,
every candidate in `C` has stretch factor `2 ^ n`, so every point `x : ℝ` has `strictRank = 1`. -/
theorem strictRank_stretchFactor_tentMap_eq_one (n : ℕ) (C : Finset ℝ)
    (hC : ∀ z ∈ C, ∀ k < n, (tentMap^[k]) z ≠ 1 / 2) (x : ℝ) :
    strictRank C (stretchFactor tentMap n) x = 1 := by
  rw [strictRank_def]
  have hempty : C.filter (fun z ↦ stretchFactor tentMap n z < stretchFactor tentMap n x) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun z hz ↦ ?_
    rw [stretchFactor_tentMap n z (hC z hz)]
    exact not_lt.mpr (stretchFactor_tentMap_le n x)
  rw [hempty, Finset.card_empty]

/-- Away from integer breakpoints `2 * x ∈ ℤ`, `Dynamics.betaMap 2` has derivative `2`. -/
theorem hasDerivAt_betaMap_two_of_forall_ne_int {x : ℝ} (hx : ∀ m : ℤ, 2 * x ≠ (m : ℝ)) :
    HasDerivAt (betaMap 2) 2 x := by
  let m : ℤ := ⌊2 * x⌋
  have hlo : (m : ℝ) < 2 * x :=
    lt_of_le_of_ne (Int.floor_le (2 * x)) (hx m).symm
  have hhi : 2 * x < (m : ℝ) + 1 := Int.lt_floor_add_one (2 * x)
  have hd : HasDerivAt (fun y : ℝ ↦ 2 * y - (m : ℝ)) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (m : ℝ)
  refine hd.congr_of_eventuallyEq ?_
  have hnhds : ∀ᶠ y in 𝓝 x, (m : ℝ) < 2 * y ∧ 2 * y < (m : ℝ) + 1 := by
    have hc : Continuous (fun y : ℝ ↦ 2 * y) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hlo hhi)
  filter_upwards [hnhds] with y hy
  rw [betaMap_apply, Int.fract_eq_iff]
  exact ⟨by linarith [hy.1], by linarith [hy.2], m, by ring⟩

/-- Away from integer breakpoints `2 * x ∈ ℤ`, `Dynamics.betaMap 2` is differentiable. -/
theorem differentiableAt_betaMap_two_of_forall_ne_int {x : ℝ} (hx : ∀ m : ℤ, 2 * x ≠ (m : ℝ)) :
    DifferentiableAt ℝ (betaMap 2) x :=
  (hasDerivAt_betaMap_two_of_forall_ne_int hx).differentiableAt

/-- Away from integer breakpoints `2 * x ∈ ℤ`, `deriv (betaMap 2) x = 2`. -/
theorem deriv_betaMap_two_of_forall_ne_int {x : ℝ} (hx : ∀ m : ℤ, 2 * x ≠ (m : ℝ)) :
    deriv (betaMap 2) x = 2 :=
  (hasDerivAt_betaMap_two_of_forall_ne_int hx).deriv

/-- **Appendix B (Bernoulli doubling map)**: along any orbit segment avoiding dyadic breakpoints,
the `n`-step stretch factor of `Dynamics.betaMap 2` is constant and equal to `2 ^ n`. -/
theorem stretchFactor_betaMap_two (n : ℕ) (x : ℝ)
    (hx : ∀ k < n, ∀ m : ℤ, 2 * ((betaMap 2)^[k]) x ≠ (m : ℝ)) :
    stretchFactor (betaMap 2) n x = (2 : ℝ) ^ n := by
  rw [stretchFactor_eq_prod_of_orbit fun k hk ↦
    differentiableAt_betaMap_two_of_forall_ne_int (hx k hk)]
  have hterm : ∀ k ∈ Finset.range n, |deriv (betaMap 2) (((betaMap 2)^[k]) x)| = 2 := fun k hk ↦ by
    rw [deriv_betaMap_two_of_forall_ne_int (hx k (Finset.mem_range.mp hk))]
    norm_num
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

/-- **Appendix B (Bernoulli doubling map)**: along any orbit segment avoiding dyadic breakpoints,
the `n`-step stretch density of `Dynamics.betaMap 2` is constant and equal to `(2 ^ n)⁻¹`. -/
theorem stretchDensity_betaMap_two (n : ℕ) (x : ℝ)
    (hx : ∀ k < n, ∀ m : ℤ, 2 * ((betaMap 2)^[k]) x ≠ (m : ℝ)) :
    stretchDensity (betaMap 2) n x = ((2 : ℝ) ^ n)⁻¹ := by
  rw [stretchDensity_apply, stretchFactor_betaMap_two n x hx]

/-- **Appendix B (Bernoulli doubling map vacuity)**: for any candidate `x ∈ C` when all candidates
in `C` avoid dyadic breakpoints up to step `n`, `strictRank = 1`. -/
theorem strictRank_stretchFactor_betaMap_two_eq_one (n : ℕ) (C : Finset ℝ)
    (hC : ∀ z ∈ C, ∀ k < n, ∀ m : ℤ, 2 * ((betaMap 2)^[k]) z ≠ (m : ℝ))
    {x : ℝ} (hx : x ∈ C) :
    strictRank C (stretchFactor (betaMap 2) n) x = 1 := by
  rw [strictRank_def, stretchFactor_betaMap_two n x (hC x hx)]
  have hempty : C.filter (fun z ↦ stretchFactor (betaMap 2) n z < (2 : ℝ) ^ n) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun z hz ↦ ?_
    rw [stretchFactor_betaMap_two n z (hC z hz)]
    exact lt_irrefl _
  rw [hempty, Finset.card_empty]

end TentAndBernoulliMaps

/-! ### Section 4: Full Logistic Map ($\mu = 4$, Appendix B) -/

section FullLogisticMapStretch

/-- The logistic map `Dynamics.logisticMap r` is everywhere differentiable on `ℝ`. -/
theorem differentiable_logisticMap (r : ℝ) : Differentiable ℝ (logisticMap r) := by
  rw [logisticMap_def]
  fun_prop

/-- Exact algebraic identity for the full logistic map $L_4(u) = 4u(1-u)$:
$L_4(u)(1 - L_4(u)) = 4 u (1 - u) (1 - 2u)^2$. -/
theorem logisticMap_four_mul_one_sub (u : ℝ) :
    logisticMap 4 u * (1 - logisticMap 4 u) = 4 * u * (1 - u) * (1 - 2 * u) ^ 2 := by
  rw [logisticMap_apply]
  ring

/-- **Exact stretch-factor identity for the full logistic map ($\mu = 4$)**: for all `n : ℕ` and
`x : ℝ`,
`stretchFactor (logisticMap 4) n x * Real.sqrt (x * (1 - x)) = 2 ^ n * Real.sqrt (y * (1 - y))`
where `y = ((logisticMap 4)^[n]) x`. -/
theorem stretchFactor_logisticMap_four_mul_sqrt (n : ℕ) (x : ℝ) :
    stretchFactor (logisticMap 4) n x * Real.sqrt (x * (1 - x)) =
      (2 : ℝ) ^ n * Real.sqrt (((logisticMap 4)^[n]) x * (1 - ((logisticMap 4)^[n]) x)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    set u : ℝ := ((logisticMap 4)^[k]) x
    have hdiff_f : DifferentiableAt ℝ (logisticMap 4) u :=
      (differentiable_logisticMap 4) u
    have hdiff_fk : DifferentiableAt ℝ ((logisticMap 4)^[k]) x :=
      ((differentiable_logisticMap 4).iterate k) x
    have hstep : Real.sqrt (logisticMap 4 u * (1 - logisticMap 4 u)) =
        2 * |1 - 2 * u| * Real.sqrt (u * (1 - u)) := by
      rw [logisticMap_four_mul_one_sub,
        show 4 * u * (1 - u) * (1 - 2 * u) ^ 2 = (2 * |1 - 2 * u|) ^ 2 * (u * (1 - u)) by
          rw [mul_pow, sq_abs]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hderiv4 : |deriv (logisticMap 4) u| = 4 * |1 - 2 * u| := by
      rw [deriv_logisticMap, abs_mul]
      norm_num
    calc
      stretchFactor (logisticMap 4) (k + 1) x * Real.sqrt (x * (1 - x))
          = |deriv (logisticMap 4) u| *
              (stretchFactor (logisticMap 4) k x * Real.sqrt (x * (1 - x))) := by
            rw [stretchFactor_succ hdiff_f hdiff_fk, mul_assoc]
      _ = (4 * |1 - 2 * u|) * ((2 : ℝ) ^ k * Real.sqrt (u * (1 - u))) := by
            rw [hderiv4, ih]
      _ = (2 : ℝ) ^ (k + 1) * (2 * |1 - 2 * u| * Real.sqrt (u * (1 - u))) := by
            rw [pow_succ']
            ring
      _ = (2 : ℝ) ^ (k + 1) *
            Real.sqrt (((logisticMap 4)^[k + 1]) x * (1 - ((logisticMap 4)^[k + 1]) x)) := by
            rw [Function.iterate_succ_apply', ← hstep]

/-- Exact closed-form stretch factor for interior preimages $x \in (0, 1)$ of $y \in (0, 1)$ under
$(L_4)^n$: $|(L_4^n)'(x)| = 2^n \sqrt{y(1 - y)} / \sqrt{x(1 - x)}$. -/
theorem stretchFactor_logisticMap_four_of_iterate_eq (n : ℕ) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxy : ((logisticMap 4)^[n]) x = y) :
    stretchFactor (logisticMap 4) n x =
      (2 : ℝ) ^ n * Real.sqrt (y * (1 - y)) / Real.sqrt (x * (1 - x)) := by
  have hx_pos : 0 < Real.sqrt (x * (1 - x)) :=
    Real.sqrt_pos.mpr (mul_pos hx.1 (sub_pos.mpr hx.2))
  have hid := stretchFactor_logisticMap_four_mul_sqrt n x
  rw [hxy] at hid
  exact eq_div_of_mul_eq hx_pos.ne' hid

/-- **Appendix B (Full logistic map)**: for interior preimages $x \in (0, 1)$ of $y \in (0, 1)$
under $(L_4)^n$, the local stretch density is
$\rho(x) = \sqrt{x(1 - x)} / (2^n \sqrt{y(1 - y)}) \propto \sqrt{x(1 - x)}$. -/
theorem stretchDensity_logisticMap_four_of_iterate_eq (n : ℕ) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxy : ((logisticMap 4)^[n]) x = y) :
    stretchDensity (logisticMap 4) n x =
      Real.sqrt (x * (1 - x)) / ((2 : ℝ) ^ n * Real.sqrt (y * (1 - y))) := by
  rw [stretchDensity_apply, stretchFactor_logisticMap_four_of_iterate_eq n hx hxy, inv_div]

/-- Equivalent statement for `Dynamics.fullLogisticMap`:
$\rho(x) = \sqrt{x(1 - x)} / (2^n \sqrt{y(1 - y)})$. -/
theorem stretchDensity_fullLogisticMap_of_iterate_eq (n : ℕ) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxy : (fullLogisticMap^[n]) x = y) :
    stretchDensity fullLogisticMap n x =
      Real.sqrt (x * (1 - x)) / ((2 : ℝ) ^ n * Real.sqrt (y * (1 - y))) := by
  rw [fullLogisticMap_def] at hxy ⊢
  exact stretchDensity_logisticMap_four_of_iterate_eq n hx hxy

/-- **Cancellation against the $\mathrm{Beta}(1/2, 1/2)$ arcsine invariant density**:
multiplying `stretchDensity (logisticMap 4) n x` by the arcsine invariant density
$(\pi \sqrt{x(1 - x)})^{-1}$ yields $(\pi \cdot 2^n \sqrt{y(1 - y)})^{-1}$, independent of the
preimage branch `x`. -/
theorem stretchDensity_logisticMap_four_mul_arcsineDensity (n : ℕ) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxy : ((logisticMap 4)^[n]) x = y) :
    stretchDensity (logisticMap 4) n x * (Real.pi * Real.sqrt (x * (1 - x)))⁻¹ =
      (Real.pi * ((2 : ℝ) ^ n * Real.sqrt (y * (1 - y))))⁻¹ := by
  have hx_ne : Real.sqrt (x * (1 - x)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hx.1 (sub_pos.mpr hx.2))).ne'
  rw [stretchDensity_logisticMap_four_of_iterate_eq n hx hxy]
  field_simp [hx_ne]

end FullLogisticMapStretch

/-! ### Section 5: Complex Julia Map and Cauchy--Riemann Jacobian (Appendix B) -/

section ComplexJuliaStretch

/-- Every iterate `(Complex.quadraticMap c)^[n]` is entire on `ℂ`. -/
theorem differentiable_iterate_quadraticMap (c : ℂ) (n : ℕ) :
    Differentiable ℂ ((Complex.quadraticMap c)^[n]) :=
  (differentiable_quadraticMap c).iterate n

/-- **Exact complex chain-rule derivative for the Julia map $f_c(z) = z^2 + c$**:
$(f_c^n)'(z) = 2^n \prod_{k=0}^{n-1} f_c^k(z)$. -/
theorem deriv_iterate_quadraticMap (c : ℂ) (n : ℕ) (z : ℂ) :
    deriv ((Complex.quadraticMap c)^[n]) z =
      (2 : ℂ) ^ n * ∏ k ∈ Finset.range n, ((Complex.quadraticMap c)^[k]) z := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ',
      deriv_comp z (differentiableAt_quadraticMap c (((Complex.quadraticMap c)^[k]) z))
        (differentiable_iterate_quadraticMap c k z),
      deriv_quadraticMap, ih, Finset.prod_range_succ, pow_succ']
    ring

/-- Squared complex modulus of the $n$-step Julia derivative:
$\|(f_c^n)'(z)\|^2 = 4^n \prod_{k=0}^{n-1} \|f_c^k(z)\|^2$. -/
theorem norm_deriv_iterate_quadraticMap_sq (c : ℂ) (n : ℕ) (z : ℂ) :
    ‖deriv ((Complex.quadraticMap c)^[n]) z‖ ^ 2 =
      (4 : ℝ) ^ n * ∏ k ∈ Finset.range n, ‖((Complex.quadraticMap c)^[k]) z‖ ^ 2 := by
  rw [deriv_iterate_quadraticMap, norm_mul, norm_pow, Complex.norm_ofNat, mul_pow, ← pow_mul,
    show (2 : ℝ) ^ (n * 2) = (4 : ℝ) ^ n by rw [mul_comm, pow_mul]; norm_num,
    norm_prod, Finset.prod_pow]

/-- Viewing `ℂ` as a $2$-dimensional real vector space with basis `{1, i}`, the real linear map
$u \mapsto w u$ has determinant $\|w\|^2 = \mathrm{Re}(w)^2 + \mathrm{Im}(w)^2$. -/
theorem det_smul_one_complex (w : ℂ) :
    LinearMap.det ((w • (1 : ℂ →L[ℝ] ℂ)).toLinearMap) = ‖w‖ ^ 2 := by
  let M := LinearMap.toMatrix basisOneI basisOneI (w • (1 : ℂ →L[ℝ] ℂ)).toLinearMap
  rw [← LinearMap.det_toMatrix basisOneI]
  change Matrix.det M = ‖w‖ ^ 2
  rw [Matrix.det_fin_two]
  have h00 : M 0 0 = w.re := by simp [M, LinearMap.toMatrix_apply, basisOneI]
  have h11 : M 1 1 = w.re := by simp [M, LinearMap.toMatrix_apply, basisOneI]
  have h01 : M 0 1 = -w.im := by simp [M, LinearMap.toMatrix_apply, basisOneI]
  have h10 : M 1 0 = w.im := by simp [M, LinearMap.toMatrix_apply, basisOneI]
  rw [h00, h11, h01, h10, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- **Cauchy--Riemann real Jacobian determinant identity**: for any complex-differentiable map
`g : ℂ → ℂ` at `z`, viewing `ℂ` as $\mathbb{R}^2$,
$|\det(\nabla_{\mathbb{R}} g(z))| = \|g'(z)\|^2$. -/
theorem abs_det_fderiv_real_of_differentiableAt_complex {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) :
    |LinearMap.det (fderiv ℝ g z).toLinearMap| = ‖deriv g z‖ ^ 2 := by
  rw [(HasDerivAt.complexToReal_fderiv hg.hasDerivAt).fderiv, det_smul_one_complex,
    abs_of_nonneg (sq_nonneg _)]

/-- **Appendix B (Julia map real Jacobian determinant)**: for `g = (Complex.quadraticMap c)^[n]`,
$|\det(\nabla_{\mathbb{R}} g(z))| = 4^n \prod_{k=0}^{n-1} \|f_c^k(z)\|^2$. -/
theorem abs_det_fderiv_real_iterate_quadraticMap (c : ℂ) (n : ℕ) (z : ℂ) :
    |LinearMap.det (fderiv ℝ ((Complex.quadraticMap c)^[n]) z).toLinearMap| =
      (4 : ℝ) ^ n * ∏ k ∈ Finset.range n, ‖((Complex.quadraticMap c)^[k]) z‖ ^ 2 := by
  rw [abs_det_fderiv_real_of_differentiableAt_complex (differentiable_iterate_quadraticMap c n z),
    norm_deriv_iterate_quadraticMap_sq]

/-- Repaired local stretch density $\rho(z) = |\det(\nabla_{\mathbb{R}} f_c^n(z))|^{-1} =
\bigl(4^n \prod_{k=0}^{n-1} \|f_c^k(z)\|^2\bigr)^{-1}$ for the complex Julia map. -/
@[nolint defsWithUnderscore] noncomputable def juliaStretchDensity (c : ℂ) (n : ℕ) (z : ℂ) : ℝ :=
  ((4 : ℝ) ^ n * ∏ k ∈ Finset.range n, ‖((Complex.quadraticMap c)^[k]) z‖ ^ 2)⁻¹

/-- Definitional unfolding of `juliaStretchDensity`. -/
theorem juliaStretchDensity_def (c : ℂ) (n : ℕ) :
    juliaStretchDensity c n = fun z ↦
      ((4 : ℝ) ^ n * ∏ k ∈ Finset.range n, ‖((Complex.quadraticMap c)^[k]) z‖ ^ 2)⁻¹ := by rfl

/-- Pointwise evaluation formula for `juliaStretchDensity`. -/
@[simp, grind =]
theorem juliaStretchDensity_apply (c : ℂ) (n : ℕ) (z : ℂ) :
    juliaStretchDensity c n z =
      ((4 : ℝ) ^ n * ∏ k ∈ Finset.range n, ‖((Complex.quadraticMap c)^[k]) z‖ ^ 2)⁻¹ := by rfl

/-- Exact agreement between `juliaStretchDensity c n z` and the inverse real Jacobian determinant
$|\det(\nabla_{\mathbb{R}} f_c^n(z))|^{-1}$. -/
theorem juliaStretchDensity_eq_inv_abs_det_fderiv (c : ℂ) (n : ℕ) (z : ℂ) :
    juliaStretchDensity c n z =
      |LinearMap.det (fderiv ℝ ((Complex.quadraticMap c)^[n]) z).toLinearMap|⁻¹ := by
  rw [juliaStretchDensity_apply, abs_det_fderiv_real_iterate_quadraticMap]

/-- Exact agreement between `juliaStretchDensity c n z` and `‖(f_c^n)'(z)‖ ^ (-2)`. -/
theorem juliaStretchDensity_eq_inv_norm_deriv_sq (c : ℂ) (n : ℕ) (z : ℂ) :
    juliaStretchDensity c n z = (‖deriv ((Complex.quadraticMap c)^[n]) z‖ ^ 2)⁻¹ := by
  rw [juliaStretchDensity_apply, norm_deriv_iterate_quadraticMap_sq]

/-- One-step specialization `juliaStretchDensity c 1 z = (4 * ‖z‖ ^ 2)⁻¹`. -/
theorem juliaStretchDensity_one (c z : ℂ) :
    juliaStretchDensity c 1 z = (4 * ‖z‖ ^ 2)⁻¹ := by
  simp

/-- **Counterexample witness for Appendix B (`main_PhysD_revision.tex:1438`)**: at `n = 1` and
`z = 1 / 2`, the true $2$D stretch density is `juliaStretchDensity c 1 (1 / 2) = 1`, whereas the
printed expression `‖(4 : ℂ) * (1 / 2 : ℂ)‖⁻¹` evaluates to `1 / 2`. -/
theorem juliaStretchDensity_one_half_ne_inv_norm_four_mul (c : ℂ) :
    juliaStretchDensity c 1 (1 / 2 : ℂ) = 1 ∧
      ‖(4 : ℂ) * (1 / 2 : ℂ)‖⁻¹ = (1 / 2 : ℝ) ∧
      juliaStretchDensity c 1 (1 / 2 : ℂ) ≠ ‖(4 : ℂ) * (1 / 2 : ℂ)‖⁻¹ := by
  have hnorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have h1 : juliaStretchDensity c 1 (1 / 2 : ℂ) = 1 := by
    rw [juliaStretchDensity_one, hnorm]
    norm_num
  have h2 : ‖(4 : ℂ) * (1 / 2 : ℂ)‖⁻¹ = (1 / 2 : ℝ) := by norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end ComplexJuliaStretch

end Papers.arxiv_2507_04780
