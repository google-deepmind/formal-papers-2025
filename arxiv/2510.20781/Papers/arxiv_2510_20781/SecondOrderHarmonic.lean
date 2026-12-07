module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley J. M. Ridgway, Mohit P. Dalwadi,
   Philip Pearce, S. Jonathan Chapman, "A Weakly Nonlinear Theory for Pattern Formation in
   Structured Models with Localized Solutions", arXiv:2510.20781,
   https://arxiv.org/abs/2510.20781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20781.FirstOrderWKBJ

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Second-Harmonic WKBJ Amplitude Hierarchy and Inner Jet Uniqueness

This module formalizes under standard Lean axioms the second-harmonic $\cos(2 k x)$ WKBJ amplitude
analysis at second order in perturbation amplitude, the outer asymptotic ODE hierarchy for $s_j$,
the recursive inner power-series coefficients around $u = u^*$, their leading-order algebraic
cancellation identity, and smooth Taylor jet uniqueness from Ridgway, Dalwadi, Pearce, and Chapman
(`arXiv:2510.20781v1`).

## Main declarations

- `Papers.arxiv_2510_20781.wkbjEta22`, `Papers.arxiv_2510_20781.wkbjEta22_stateFlux`,
  `Papers.arxiv_2510_20781.wkbjEta22_ode_lhs`, `Papers.arxiv_2510_20781.wkbjEta22_ode_iff`:
  second-harmonic WKBJ ansatz $\eta_{22}(u) = \varepsilon^{-5/2} s(u) K_\varepsilon(u)$, state-flux
  and second-order conjugation identities, and equivalence with the amplitude ODE for $s$.
- `Papers.arxiv_2510_20781.tendsto_wkbjEta22_stateFlux_atTop`,
  `Papers.arxiv_2510_20781.isExpSmall_wkbjEta22_stateFlux_zero_family`,
  `Papers.arxiv_2510_20781.isExpSmall_wkbjEta22_stateFlux_zero`:
  far-field state-flux decay as $u \to \infty$ and exponential smallness at $u = 0$.
- `Papers.arxiv_2510_20781.sCoeff`,
  `Papers.arxiv_2510_20781.sCoeff_zero_two_div_lam_add_one_zero`,
  `Papers.arxiv_2510_20781.lam_mul_sCoeff_one_zero_add_zero_two`:
  recursive power-series coefficients $\updown{s}{j}{\ell}$ around $u = u^*$, closed-form leading
  entries, and the exact cancellation $\updown{s}{0}{2} / \lambda + \updown{s}{1}{0} = 0$.
- `Papers.arxiv_2510_20781.iteratedDeriv_eq_sCoeff`,
  `Papers.arxiv_2510_20781.iteratedDeriv_eq_sCoeff_of_qODE`,
  `Papers.arxiv_2510_20781.exists_smooth_sSeq_const_diffusivity`:
  Taylor jet uniqueness $s_j^{(\ell)}(u^*) = \ell! \, \updown{s}{j}{\ell}$ for smooth solutions of
  the $s_j$ hierarchy and exact global polynomial realization at constant diffusivity.

## Source correspondence

- Section 4.2 (`main.tex`, lines 502–543, building on
  Eq. (4.31) / Eq. (4.31a) at lines 471–477):
  Eq. (4.34), and Eq. (4.39).

## Formalization Notes

- In Eq. (4.35) (`main.tex`, line 509,
  `arXiv:2510.20781v1`), the last inhomogeneous term omits $(u - u^*)$ from
  $\mathrm{d}n^*/\mathrm{d}u$; this factor is restored in Eq. (4.37) (line 522) and
  retained in `wkbjEta22_ode_iff` (`wkbjEta22_ode_unrepaired_ne`).
- In Eq. (4.39) (`main.tex`, lines 535–538,
  `arXiv:2510.20781v1`), the displayed recurrence omits $\lambda$ multiplying
  $\frac{1}{2} g_c' \updown{q}{0}{\ell - 1}$ in $\updown{s}{0}{\ell}$ (line 535), omits
  $-\frac{1}{2} g_c' \updown{q}{j - 1}{1}$ in $\updown{s}{j}{0}$ (line 536), and writes
  $\updown{s}{j - 1}{\ell}$ for $\updown{s}{j - 1}{\ell + 2}$ and $\mathcal{D}_{0*}$ for
  $\mathcal{D}_{0*}^{(m)}$ in $\updown{s}{j}{\ell}$ (line 537). All repaired entries follow from
  Eq. (4.37) via `iteratedDeriv_eq_sCoeff` and satisfy
  $\updown{s}{0}{2} / \lambda + \updown{s}{1}{0} = 0$ (`sCoeff_zero_two_div_lam_add_one_zero`).
-/

public section
noncomputable section

open Real Set MeasureTheory Filter Asymptotics
open scoped Topology Nat

namespace Papers.arxiv_2510_20781

/-! ### Part 1: Second-Harmonic WKBJ Ansatz, Repaired `s`-ODE, and Boundary Decay -/

/-- Second-harmonic WKBJ ansatz $\eta_{22}(u) = \varepsilon^{-5/2} s(u) K_\varepsilon(u)$
concentrated around the steady intracellular state $u = u^*$. -/
def wkbjEta22 (lam uStar ε : ℝ) (s : ℝ → ℝ) (u : ℝ) : ℝ :=
  ε ^ (-(5 / 2 : ℝ)) * s u * gaussKernel lam uStar ε u

/-- Defining formula for `wkbjEta22`. -/
theorem wkbjEta22_def (lam uStar ε : ℝ) (s : ℝ → ℝ) (u : ℝ) :
    wkbjEta22 lam uStar ε s u = ε ^ (-(5 / 2 : ℝ)) * s u * gaussKernel lam uStar ε u := by rfl

/-- Simp evaluation lemma for `wkbjEta22`. -/
@[simp, grind =]
theorem wkbjEta22_apply (lam uStar ε : ℝ) (s : ℝ → ℝ) (u : ℝ) :
    wkbjEta22 lam uStar ε s u = ε ^ (-(5 / 2 : ℝ)) * s u * gaussKernel lam uStar ε u := by rfl

/-- Scaling relation between `wkbjEta22` and `wkbjEta` for $\varepsilon > 0$. -/
theorem wkbjEta22_eq_inv_mul_wkbjEta {lam uStar ε : ℝ} (hε : 0 < ε) (s : ℝ → ℝ) (u : ℝ) :
    wkbjEta22 lam uStar ε s u = ε⁻¹ * wkbjEta lam uStar ε s u := by
  have hp : ε ^ (-(5 / 2 : ℝ)) = ε⁻¹ * ε ^ (-(3 / 2 : ℝ)) := by
    rw [← rpow_neg_one ε, ← rpow_add hε]; congr 1; norm_num
  rw [wkbjEta22_def, wkbjEta_def, hp]; ring

/-- Explicit state-space derivative formula for `wkbjEta` when $\varepsilon > 0$ and $q$ is
differentiable at $u$, factored at the $\varepsilon^{-5/2}$ scaling of the second-harmonic
problem. -/
theorem deriv_wkbjEta_eq_rpow_five_halves {lam uStar ε u : ℝ} {q : ℝ → ℝ} (hε : 0 < ε)
    (hq : DifferentiableAt ℝ q u) :
    deriv (wkbjEta lam uStar ε q) u =
      ε ^ (-(5 / 2 : ℝ)) * (ε * deriv q u - lam * (u - uStar) * q u) *
        gaussKernel lam uStar ε u := by
  have hflux := wkbjEta_stateFlux (lam := lam) (uStar := uStar) hε hq
  have hp1 : ε ^ (-(1 / 2 : ℝ)) = ε * (ε * ε ^ (-(5 / 2 : ℝ))) := by
    rw [show (-(1 / 2 : ℝ)) = (1 : ℝ) + ((1 : ℝ) + -(5 / 2 : ℝ)) by norm_num,
      rpow_add hε, rpow_add hε, rpow_one]
  have hp2 : ε ^ (-(3 / 2 : ℝ)) = ε * ε ^ (-(5 / 2 : ℝ)) := by
    rw [show (-(3 / 2 : ℝ)) = (1 : ℝ) + -(5 / 2 : ℝ) by norm_num, rpow_add hε, rpow_one]
  rw [wkbjEta_def, hp1, hp2] at hflux
  exact mul_left_cancel₀ hε.ne' (by linarith)

/-- Fundamental state-flux conjugation identity for `wkbjEta22`: for $\varepsilon > 0$ and
differentiable $s$ at $u$,
$\varepsilon \eta_{22}'(u) + \lambda (u - u^*) \eta_{22}(u)
= \varepsilon^{-3/2} s'(u) K_\varepsilon(u)$. -/
theorem wkbjEta22_stateFlux {lam uStar ε u : ℝ} {s : ℝ → ℝ} (hε : 0 < ε)
    (hs : DifferentiableAt ℝ s u) :
    ε * deriv (wkbjEta22 lam uStar ε s) u + lam * (u - uStar) * wkbjEta22 lam uStar ε s u =
      ε ^ (-(3 / 2 : ℝ)) * deriv s u * gaussKernel lam uStar ε u := by
  have hfn : wkbjEta22 lam uStar ε s = fun u' ↦ ε⁻¹ * wkbjEta lam uStar ε s u' :=
    funext (wkbjEta22_eq_inv_mul_wkbjEta hε s)
  have hp : ε⁻¹ * ε ^ (-(1 / 2 : ℝ)) = ε ^ (-(3 / 2 : ℝ)) := by
    rw [← rpow_neg_one ε, ← rpow_add hε]; congr 1; norm_num
  rw [hfn, deriv_const_mul_field, ← hp]
  linear_combination ε⁻¹ * wkbjEta_stateFlux (lam := lam) (uStar := uStar) hε hs

/-- Exact second-order WKBJ conjugation identity for `wkbjEta22` at wavenumber $2 k$: for
$\varepsilon > 0$ and $s \in C^2$ at $u$, the linear state-space operator acting on `wkbjEta22`
conjugates to $(\varepsilon s'' - \lambda(u - u^*) s' - 4 \mathcal{D}_0 k^2 s)$ multiplied by
$\varepsilon^{-5/2} K_\varepsilon(u)$. -/
theorem wkbjEta22_ode_lhs {D0 : ℝ → ℝ} {lam uStar ε k u : ℝ} {s : ℝ → ℝ} (hε : 0 < ε)
    (hs : ContDiffAt ℝ 2 s u) :
    ε * iteratedDeriv 2 (wkbjEta22 lam uStar ε s) u +
        deriv (fun u' ↦ lam * (u' - uStar) * wkbjEta22 lam uStar ε s u') u -
        4 * D0 u * k ^ 2 * wkbjEta22 lam uStar ε s u =
      ε ^ (-(5 / 2 : ℝ)) *
        (ε * iteratedDeriv 2 s u - lam * (u - uStar) * deriv s u - 4 * D0 u * k ^ 2 * s u) *
        gaussKernel lam uStar ε u := by
  have hfn : wkbjEta22 lam uStar ε s = fun u' ↦ ε⁻¹ * wkbjEta lam uStar ε s u' :=
    funext (wkbjEta22_eq_inv_mul_wkbjEta hε s)
  have hdr : (fun u' ↦ lam * (u' - uStar) * (ε⁻¹ * wkbjEta lam uStar ε s u')) =
      fun u' ↦ ε⁻¹ * (lam * (u' - uStar) * wkbjEta lam uStar ε s u') := by ext u'; ring
  have hp : ε⁻¹ * ε ^ (-(3 / 2 : ℝ)) = ε ^ (-(5 / 2 : ℝ)) := by
    rw [← rpow_neg_one ε, ← rpow_add hε]; congr 1; norm_num
  have hbase := wkbjEta_ode_lhs (D0 := D0) (lam := lam) (uStar := uStar) (k := 2 * k) hε hs
  rw [hfn, iteratedDeriv_const_mul_field, hdr, deriv_const_mul_field, ← hp]
  linear_combination ε⁻¹ * hbase

/-- Equivalence between the second-harmonic ODE for `wkbjEta22` forced by `steadyDensityLead` and
`wkbjEta` and the singularly perturbed amplitude equation for $s$, retaining the linear factor
$(u - u^*)$ in the inhomogeneous steady-density derivative term. -/
theorem wkbjEta22_ode_iff {D0 : ℝ → ℝ} {rhoStar gp gpp c22 lam uStar ε k u : ℝ}
    {s q : ℝ → ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hs : ContDiffAt ℝ 2 s u)
    (hq : DifferentiableAt ℝ q u) :
    ε * iteratedDeriv 2 (wkbjEta22 lam uStar ε s) u +
        deriv (fun u' ↦ lam * (u' - uStar) * wkbjEta22 lam uStar ε s u') u -
        c22 * gp * deriv (steadyDensityLead rhoStar lam uStar ε) u -
        4 * D0 u * k ^ 2 * wkbjEta22 lam uStar ε s u =
      (1 / 2) * ((gpp / 2) * deriv (steadyDensityLead rhoStar lam uStar ε) u +
        gp * deriv (wkbjEta lam uStar ε q) u) ↔
      ε * iteratedDeriv 2 s u - lam * (u - uStar) * deriv s u - 4 * D0 u * k ^ 2 * s u =
        (gp / 2) * (ε * deriv q u - lam * (u - uStar) * q u) -
          ε * rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) *
            (u - uStar) := by
  have hp : ε ^ (-(3 / 2 : ℝ)) = ε * ε ^ (-(5 / 2 : ℝ)) := by
    rw [show (-(3 / 2 : ℝ)) = (1 : ℝ) + -(5 / 2 : ℝ) by norm_num, rpow_add hε, rpow_one]
  rw [sub_right_comm _ (c22 * gp * _) (4 * D0 u * k ^ 2 * _), sub_eq_iff_eq_add,
    wkbjEta22_ode_lhs hε hs, deriv_steadyDensityLead rhoStar hlam hε uStar u,
    deriv_wkbjEta_eq_rpow_five_halves hε hq, hp]
  have hfac_ne : ε ^ (-(5 / 2 : ℝ)) * gaussKernel lam uStar ε u ≠ 0 :=
    mul_ne_zero (rpow_pos_of_pos hε _).ne' (gaussKernel_pos lam uStar ε u).ne'
  let R : ℝ := (gp / 2) * (ε * deriv q u - lam * (u - uStar) * q u) -
    ε * rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) * (u - uStar)
  have hrhs_eq :
      (1 / 2) * ((gpp / 2) * (-(ε * ε ^ (-(5 / 2 : ℝ))) * rhoStar *
            Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (u - uStar) * gaussKernel lam uStar ε u) +
          gp * (ε ^ (-(5 / 2 : ℝ)) * (ε * deriv q u - lam * (u - uStar) * q u) *
            gaussKernel lam uStar ε u)) +
        c22 * gp * (-(ε * ε ^ (-(5 / 2 : ℝ))) * rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) *
          (u - uStar) * gaussKernel lam uStar ε u) =
      ε ^ (-(5 / 2 : ℝ)) * R * gaussKernel lam uStar ε u := by dsimp only [R]; ring
  rw [hrhs_eq]
  exact ⟨fun h ↦ mul_right_cancel₀ hfac_ne (by linarith), fun h ↦ by rw [h]⟩

/-- Pointwise discrepancy showing that any solution of the second-harmonic ODE for `wkbjEta22`
cannot satisfy an amplitude equation omitting the $(u - u^*)$ factor whenever $u - u^* \neq 1$ and
the steady-density forcing coefficient is nonzero. -/
theorem wkbjEta22_ode_unrepaired_ne {D0 : ℝ → ℝ} {rhoStar gp gpp c22 lam uStar ε k u : ℝ}
    {s q : ℝ → ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hs : ContDiffAt ℝ 2 s u)
    (hq : DifferentiableAt ℝ q u) (hrho : rhoStar ≠ 0) (hc : gp * c22 + gpp / 4 ≠ 0)
    (hu : u - uStar ≠ 1)
    (hode : ε * iteratedDeriv 2 (wkbjEta22 lam uStar ε s) u +
        deriv (fun u' ↦ lam * (u' - uStar) * wkbjEta22 lam uStar ε s u') u -
        c22 * gp * deriv (steadyDensityLead rhoStar lam uStar ε) u -
        4 * D0 u * k ^ 2 * wkbjEta22 lam uStar ε s u =
      (1 / 2) * ((gpp / 2) * deriv (steadyDensityLead rhoStar lam uStar ε) u +
        gp * deriv (wkbjEta lam uStar ε q) u)) :
    ε * iteratedDeriv 2 s u - lam * (u - uStar) * deriv s u - 4 * D0 u * k ^ 2 * s u ≠
      (gp / 2) * (ε * deriv q u - lam * (u - uStar) * q u) -
        ε * rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) := by
  have hs_eq := (wkbjEta22_ode_iff hlam hε hs hq).mp hode
  intro hunrep
  have hdiff : ε * rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) *
      ((u - uStar) - 1) = 0 := by linarith
  have hprod_ne : ε * rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hε.ne' hrho)
      (Real.sqrt_pos.mpr (by positivity)).ne') hc
  exact sub_ne_zero.mpr hu ((mul_eq_zero.mp hdiff).resolve_left hprod_ne)

/-- Asymptotic far-field state-flux decay as $u \to \infty$ for `wkbjEta22` when $s'$ is
polynomially bounded on $(0, \infty)$. -/
theorem tendsto_wkbjEta22_stateFlux_atTop {lam uStar ε : ℝ} {s : ℝ → ℝ} (hlam : 0 < lam)
    (hε : 0 < ε) (hs_diff : ∀ u > 0, DifferentiableAt ℝ s u)
    (hs_poly : IsPolyBoundedOnIoi (deriv s) uStar) :
    Tendsto (fun u ↦ ε * deriv (wkbjEta22 lam uStar ε s) u +
        lam * (u - uStar) * wkbjEta22 lam uStar ε s u) atTop (𝓝 0) := by
  have hp : ε ^ (-(3 / 2 : ℝ)) = ε⁻¹ * ε ^ (-(1 / 2 : ℝ)) := by
    rw [← rpow_neg_one ε, ← rpow_add hε]; congr 1; norm_num
  have h1 := (tendsto_wkbjEta_stateFlux_atTop hlam hε hs_diff hs_poly).const_mul ε⁻¹
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
  rw [wkbjEta22_stateFlux hε (hs_diff u hu), wkbjEta_stateFlux hε (hs_diff u hu), hp]; ring

/-- Exponential smallness of the state-space flux of `wkbjEta22` at $u = 0$ as $\varepsilon \to 0^+$
for any $u^* > 0$ and $\lambda > 0$, allowing an $\varepsilon$-dependent amplitude family
$s_\varepsilon$ whose derivative at $0$ grows at most algebraically. -/
theorem isExpSmall_wkbjEta22_stateFlux_zero_family {lam uStar p : ℝ} {s : ℝ → ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar)
    (hs_diff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (s ε) 0)
    (hs_bigO : (fun ε ↦ deriv (s ε) 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p)) :
    IsExpSmall (fun ε ↦ ε * deriv (wkbjEta22 lam uStar ε (s ε)) 0 +
      lam * (0 - uStar) * wkbjEta22 lam uStar ε (s ε) 0) := by
  refine ((isExpSmall_wkbjEta_stateFlux_zero_family hlam huStar hs_diff hs_bigO).mul_rpow (-1)
    ).congr ?_
  filter_upwards [self_mem_nhdsWithin, hs_diff] with ε (hε : 0 < ε) hdiff
  have hp : ε ^ (-(3 / 2 : ℝ)) = ε ^ (-1 : ℝ) * ε ^ (-(1 / 2 : ℝ)) := by
    rw [← rpow_add hε]; congr 1; norm_num
  rw [wkbjEta22_stateFlux hε hdiff, wkbjEta_stateFlux hε hdiff, hp]; ring

/-- Exponential smallness of the state-space flux of `wkbjEta22` at $u = 0$ as $\varepsilon \to 0^+$
for an $\varepsilon$-independent amplitude $s$ differentiable at $0$ when $\lambda > 0$ and
$u^* > 0$. -/
theorem isExpSmall_wkbjEta22_stateFlux_zero {lam uStar : ℝ} {s : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hs_diff : DifferentiableAt ℝ s 0) :
    IsExpSmall (fun ε ↦ ε * deriv (wkbjEta22 lam uStar ε s) 0 +
      lam * (0 - uStar) * wkbjEta22 lam uStar ε s 0) := by
  refine isExpSmall_wkbjEta22_stateFlux_zero_family (p := 0) (s := fun _ ↦ s) hlam huStar
    (Filter.Eventually.of_forall fun _ ↦ hs_diff) (IsBigO.of_bound |deriv s 0| ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (_hε : 0 < ε)
  simp [Real.norm_eq_abs]

/-! ### Part 2: Repaired Power-Series Recurrence `sCoeff` and Leading Cancellation -/

/-- Recursive power-series coefficients $\updown{s}{j}{\ell}$ of the smooth second-harmonic WKBJ
amplitude expansion $s(u) \sim \sum_j s_j(u) \varepsilon^j$ around $u = u^*$, where `D0Jet m`
represents $\mathcal{D}_0^{(m)}(u^*)$. -/
def sCoeff (D0Jet : ℕ → ℝ) (k lam rhoStar gp gpp c22 : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 0
  | 0, 1 => 0
  | 0, ℓ + 2 =>
    ((1 / 2 : ℝ) * gp * lam * qCoeff D0Jet k lam rhoStar gp 0 (ℓ + 1) -
      4 * k ^ 2 * ∑ m ∈ Finset.Icc 1 (ℓ + 2),
        if 1 ≤ m then
          (D0Jet m / (m.factorial : ℝ)) *
            sCoeff D0Jet k lam rhoStar gp gpp c22 0 (ℓ + 2 - m)
        else 0) /
      (4 * D0Jet 0 * k ^ 2 + ((ℓ + 2 : ℕ) : ℝ) * lam)
  | j + 1, 0 =>
    (2 * sCoeff D0Jet k lam rhoStar gp gpp c22 j 2 -
      (gp / 2) * qCoeff D0Jet k lam rhoStar gp j 1) / (4 * D0Jet 0 * k ^ 2)
  | j + 1, ℓ + 1 =>
    ((((ℓ + 2 : ℕ) : ℝ) * ((ℓ + 3 : ℕ) : ℝ) *
        sCoeff D0Jet k lam rhoStar gp gpp c22 j (ℓ + 3)) -
      4 * k ^ 2 * (∑ m ∈ Finset.Icc 1 (ℓ + 1),
        if 1 ≤ m ∧ m ≤ ℓ + 1 then
          (D0Jet m / (m.factorial : ℝ)) *
            sCoeff D0Jet k lam rhoStar gp gpp c22 (j + 1) (ℓ + 1 - m)
        else 0) -
      (gp / 2) * (((ℓ + 2 : ℕ) : ℝ) * qCoeff D0Jet k lam rhoStar gp j (ℓ + 2) -
        lam * qCoeff D0Jet k lam rhoStar gp (j + 1) ℓ) +
      (if j + 1 = 1 ∧ ℓ + 1 = 1 then
        rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4)
      else 0)) /
      (4 * D0Jet 0 * k ^ 2 + ((ℓ + 1 : ℕ) : ℝ) * lam)
termination_by j ℓ => (j, ℓ)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self j)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self j)
  · exact Prod.Lex.right _ (by omega)

/-- Defining recurrence evaluation for `sCoeff` at `(0, 0)`. -/
@[simp, grind =]
theorem sCoeff_zero_zero (D0Jet : ℕ → ℝ) (k lam rhoStar gp gpp c22 : ℝ) :
    sCoeff D0Jet k lam rhoStar gp gpp c22 0 0 = 0 := by rw [sCoeff.eq_1]

/-- Defining recurrence evaluation for `sCoeff` at `(0, 1)`. -/
@[simp, grind =]
theorem sCoeff_zero_one (D0Jet : ℕ → ℝ) (k lam rhoStar gp gpp c22 : ℝ) :
    sCoeff D0Jet k lam rhoStar gp gpp c22 0 1 = 0 := by rw [sCoeff.eq_2]

/-- Defining recurrence evaluation for `sCoeff` at `(0, ℓ + 2)`. -/
theorem sCoeff_zero_add_two (D0Jet : ℕ → ℝ) (k lam rhoStar gp gpp c22 : ℝ) (ℓ : ℕ) :
    sCoeff D0Jet k lam rhoStar gp gpp c22 0 (ℓ + 2) =
      ((1 / 2 : ℝ) * gp * lam * qCoeff D0Jet k lam rhoStar gp 0 (ℓ + 1) -
        4 * k ^ 2 * ∑ m ∈ Finset.Icc 1 (ℓ + 2),
          (D0Jet m / (m.factorial : ℝ)) *
            sCoeff D0Jet k lam rhoStar gp gpp c22 0 (ℓ + 2 - m)) /
        (4 * D0Jet 0 * k ^ 2 + ((ℓ + 2 : ℕ) : ℝ) * lam) := by
  have hsum : (∑ m ∈ Finset.Icc 1 (ℓ + 2), if 1 ≤ m then
        (D0Jet m / (m.factorial : ℝ)) *
          sCoeff D0Jet k lam rhoStar gp gpp c22 0 (ℓ + 2 - m) else 0) =
      ∑ m ∈ Finset.Icc 1 (ℓ + 2),
        (D0Jet m / (m.factorial : ℝ)) *
          sCoeff D0Jet k lam rhoStar gp gpp c22 0 (ℓ + 2 - m) :=
    Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_Icc.mp hm).1]
  rw [sCoeff.eq_3, hsum]

/-- Closed-form expression for $\updown{s}{0}{2}$. -/
theorem sCoeff_zero_two (D0Jet : ℕ → ℝ) (k lam rhoStar gp gpp c22 : ℝ) :
    sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 =
      (1 / 2 : ℝ) * gp * lam * qCoeff D0Jet k lam rhoStar gp 0 1 /
        (4 * D0Jet 0 * k ^ 2 + 2 * lam) := by
  rw [sCoeff_zero_add_two D0Jet k lam rhoStar gp gpp c22 0,
    show Finset.Icc 1 2 = {1, 2} by decide]; simp

/-- Defining recurrence evaluation for `sCoeff` at `(j + 1, 0)`. -/
theorem sCoeff_succ_zero (D0Jet : ℕ → ℝ) (k lam rhoStar gp gpp c22 : ℝ) (j : ℕ) :
    sCoeff D0Jet k lam rhoStar gp gpp c22 (j + 1) 0 =
      (2 * sCoeff D0Jet k lam rhoStar gp gpp c22 j 2 -
        (gp / 2) * qCoeff D0Jet k lam rhoStar gp j 1) / (4 * D0Jet 0 * k ^ 2) := by
  rw [sCoeff.eq_4]

/-- Defining recurrence evaluation for `sCoeff` at `(j + 1, ℓ + 1)`. -/
theorem sCoeff_succ_succ (D0Jet : ℕ → ℝ) (k lam rhoStar gp gpp c22 : ℝ) (j ℓ : ℕ) :
    sCoeff D0Jet k lam rhoStar gp gpp c22 (j + 1) (ℓ + 1) =
      ((((ℓ + 2 : ℕ) : ℝ) * ((ℓ + 3 : ℕ) : ℝ) *
          sCoeff D0Jet k lam rhoStar gp gpp c22 j (ℓ + 3)) -
        4 * k ^ 2 * (∑ m ∈ Finset.Icc 1 (ℓ + 1),
          (D0Jet m / (m.factorial : ℝ)) *
            sCoeff D0Jet k lam rhoStar gp gpp c22 (j + 1) (ℓ + 1 - m)) -
        (gp / 2) * (((ℓ + 2 : ℕ) : ℝ) * qCoeff D0Jet k lam rhoStar gp j (ℓ + 2) -
          lam * qCoeff D0Jet k lam rhoStar gp (j + 1) ℓ) +
        (if j + 1 = 1 ∧ ℓ + 1 = 1 then
          rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4)
        else 0)) /
        (4 * D0Jet 0 * k ^ 2 + ((ℓ + 1 : ℕ) : ℝ) * lam) := by
  have hsum : (∑ m ∈ Finset.Icc 1 (ℓ + 1), if 1 ≤ m ∧ m ≤ ℓ + 1 then
        (D0Jet m / (m.factorial : ℝ)) *
          sCoeff D0Jet k lam rhoStar gp gpp c22 (j + 1) (ℓ + 1 - m) else 0) =
      ∑ m ∈ Finset.Icc 1 (ℓ + 1),
        (D0Jet m / (m.factorial : ℝ)) *
          sCoeff D0Jet k lam rhoStar gp gpp c22 (j + 1) (ℓ + 1 - m) :=
    Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_Icc.mp hm]
  rw [sCoeff.eq_5, hsum]

/-- Unified recurrence evaluation for `sCoeff` at `(j + 1, ℓ)` valid for every `ℓ : ℕ`. -/
theorem sCoeff_succ_eq (D0Jet : ℕ → ℝ) (k lam rhoStar gp gpp c22 : ℝ) (j ℓ : ℕ) :
    sCoeff D0Jet k lam rhoStar gp gpp c22 (j + 1) ℓ =
      ((((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 2 : ℕ) : ℝ) *
          sCoeff D0Jet k lam rhoStar gp gpp c22 j (ℓ + 2)) -
        4 * k ^ 2 * (∑ m ∈ Finset.Icc 1 ℓ,
          (D0Jet m / (m.factorial : ℝ)) *
            sCoeff D0Jet k lam rhoStar gp gpp c22 (j + 1) (ℓ - m)) -
        (gp / 2) * (((ℓ + 1 : ℕ) : ℝ) * qCoeff D0Jet k lam rhoStar gp j (ℓ + 1) -
          if ℓ = 0 then 0 else lam * qCoeff D0Jet k lam rhoStar gp (j + 1) (ℓ - 1)) +
        (if j + 1 = 1 ∧ ℓ = 1 then
          rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4)
        else 0)) /
        (4 * D0Jet 0 * k ^ 2 + (ℓ : ℝ) * lam) := by
  cases ℓ with
  | zero => rw [sCoeff_succ_zero]; simp
  | succ n => rw [sCoeff_succ_succ]; simp [Nat.add_assoc]

/-- Specialization of `sCoeff_succ_zero` to $\updown{s}{1}{0}$. -/
theorem sCoeff_one_zero (D0Jet : ℕ → ℝ) (k lam rhoStar gp gpp c22 : ℝ) :
    sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 =
      (2 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 -
        (gp / 2) * qCoeff D0Jet k lam rhoStar gp 0 1) / (4 * D0Jet 0 * k ^ 2) :=
  sCoeff_succ_zero D0Jet k lam rhoStar gp gpp c22 0

/-- Simplified closed-form formula for $\updown{s}{1}{0}$ in terms of $\updown{q}{0}{1}$. -/
theorem sCoeff_one_zero_eq {D0Jet : ℕ → ℝ} {k lam rhoStar gp gpp c22 : ℝ}
    (hD0 : D0Jet 0 ≠ 0) (hk : k ≠ 0) (hden : 4 * D0Jet 0 * k ^ 2 + 2 * lam ≠ 0) :
    sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 =
      -(1 / 2 : ℝ) * gp * qCoeff D0Jet k lam rhoStar gp 0 1 /
        (4 * D0Jet 0 * k ^ 2 + 2 * lam) := by
  rw [sCoeff_one_zero, sCoeff_zero_two]
  have h4D0k : 4 * D0Jet 0 * k ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hD0) (pow_ne_zero 2 hk)
  field_simp [hD0, hk, hden, h4D0k]; ring

/-- Explicit evaluation of $\updown{s}{1}{1}$ displaying how $c_{22}$ and $g_{cc}''$ enter. -/
theorem sCoeff_one_one (D0Jet : ℕ → ℝ) (k lam rhoStar gp gpp c22 : ℝ) :
    sCoeff D0Jet k lam rhoStar gp gpp c22 1 1 =
      (6 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 3 -
        4 * k ^ 2 * D0Jet 1 * sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 -
        (gp / 2) * (2 * qCoeff D0Jet k lam rhoStar gp 0 2 -
          lam * qCoeff D0Jet k lam rhoStar gp 1 0) +
        rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4)) /
        (4 * D0Jet 0 * k ^ 2 + lam) := by
  rw [sCoeff_succ_succ D0Jet k lam rhoStar gp gpp c22 0 0]; simp; ring

/-- Polynomial form of the leading second-harmonic WKBJ cancellation identity:
$\lambda \updown{s}{1}{0} + \updown{s}{0}{2} = 0$. -/
theorem lam_mul_sCoeff_one_zero_add_zero_two {D0Jet : ℕ → ℝ} {k lam rhoStar gp gpp c22 : ℝ}
    (hD0 : D0Jet 0 ≠ 0) (hk : k ≠ 0) (hden : 4 * D0Jet 0 * k ^ 2 + 2 * lam ≠ 0) :
    lam * sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 +
      sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 = 0 := by
  rw [sCoeff_one_zero_eq hD0 hk hden, sCoeff_zero_two]; field_simp [hden]; ring

/-- Key cancellation identity for the leading second-harmonic WKBJ inner coefficients:
$\updown{s}{0}{2} / \lambda + \updown{s}{1}{0} = 0$. -/
theorem sCoeff_zero_two_div_lam_add_one_zero {D0Jet : ℕ → ℝ} {k lam rhoStar gp gpp c22 : ℝ}
    (hD0 : D0Jet 0 ≠ 0) (hk : k ≠ 0) (hlam : lam ≠ 0)
    (hden : 4 * D0Jet 0 * k ^ 2 + 2 * lam ≠ 0) :
    sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 / lam +
      sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 = 0 := by
  have h := lam_mul_sCoeff_one_zero_add_zero_two (rhoStar := rhoStar) (gp := gp) (gpp := gpp)
    (c22 := c22) hD0 hk hden
  field_simp [hlam]; linarith

/-! ### Part 3: Smooth Taylor Jet Uniqueness for the `s_j` Hierarchy -/

private lemma iteratedDeriv_sub_const_eq_ite (uStar : ℝ) (i : ℕ) :
    iteratedDeriv i (fun u : ℝ ↦ u - uStar) uStar = if i = 1 then 1 else 0 := by
  have hsub := congrFun (iteratedDeriv_comp_sub_const i (fun x : ℝ ↦ x) uStar) uStar
  rw [sub_self] at hsub
  exact hsub.trans iteratedDeriv_fun_id_zero

private lemma iteratedDeriv_sub_const_mul {f : ℝ → ℝ} {uStar : ℝ} {ℓ : ℕ}
    (hf : ContDiffAt ℝ ℓ f uStar) :
    iteratedDeriv ℓ (fun u ↦ (u - uStar) * f u) uStar =
      if ℓ = 0 then 0 else (ℓ : ℝ) * iteratedDeriv (ℓ - 1) f uStar := by
  have ha : ContDiffAt ℝ ℓ (fun u ↦ u - uStar) uStar := contDiffAt_id.sub contDiffAt_const
  rw [iteratedDeriv_fun_mul ha hf]
  cases ℓ with
  | zero => simp [iteratedDeriv_sub_const_eq_ite]
  | succ n =>
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), Nat.add_sub_cancel,
      Finset.sum_eq_single 1]
    · simp [iteratedDeriv_sub_const_eq_ite]
    · intro i _ hi; simp [iteratedDeriv_sub_const_eq_ite, hi]
    · intro hmem; simp [Finset.mem_range] at hmem

private lemma iteratedDeriv_sODE_lhs {D0 s : ℝ → ℝ} {uStar k lam : ℝ} {ℓ : ℕ}
    (hD0 : ContDiffAt ℝ ⊤ D0 uStar) (hs : ContDiffAt ℝ ⊤ s uStar) :
    iteratedDeriv ℓ (fun u ↦ lam * (u - uStar) * deriv s u + 4 * D0 u * k ^ 2 * s u) uStar =
      (4 * D0 uStar * k ^ 2 + (ℓ : ℝ) * lam) * iteratedDeriv ℓ s uStar +
        4 * k ^ 2 * (ℓ.factorial : ℝ) * ∑ m ∈ Finset.Icc 1 ℓ,
          (iteratedDeriv m D0 uStar / (m.factorial : ℝ)) *
            (iteratedDeriv (ℓ - m) s uStar / ((ℓ - m).factorial : ℝ)) := by
  have hD0_l : ContDiffAt ℝ (ℓ : ℕ) D0 uStar := hD0.of_le le_top
  have hs_l1 : ContDiffAt ℝ (ℓ + 1 : ℕ) s uStar := hs.of_le le_top
  have hs_l : ContDiffAt ℝ (ℓ : ℕ) s uStar := hs_l1.of_le (by norm_cast; omega)
  have hb : ContDiffAt ℝ (ℓ : ℕ) (deriv s) uStar := by
    simpa only [iteratedDeriv_one] using hs_l1.derivWithin (m := (ℓ : ℕ)) le_rfl
  have hsub_d : iteratedDeriv ℓ (fun u ↦ (u - uStar) * deriv s u) uStar =
      (ℓ : ℝ) * iteratedDeriv ℓ s uStar := by
    rw [iteratedDeriv_sub_const_mul hb]
    cases ℓ with
    | zero => simp
    | succ _ => simp [iteratedDeriv_succ']
  have hmul : iteratedDeriv ℓ (fun u ↦ D0 u * s u) uStar =
      D0 uStar * iteratedDeriv ℓ s uStar +
        (ℓ.factorial : ℝ) * ∑ m ∈ Finset.Icc 1 ℓ,
          (iteratedDeriv m D0 uStar / (m.factorial : ℝ)) *
            (iteratedDeriv (ℓ - m) s uStar / ((ℓ - m).factorial : ℝ)) := by
    have hIco : Finset.Ico 1 (ℓ + 1) = Finset.Icc 1 ℓ := by ext m; simp
    rw [iteratedDeriv_fun_mul hD0_l hs_l, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ ℓ)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero, hIco]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hreal : (ℓ.choose m : ℝ) * ((m.factorial : ℝ) * ((ℓ - m).factorial : ℝ)) =
        (ℓ.factorial : ℝ) := by
      exact_mod_cast (by simpa [mul_assoc] using
        Nat.choose_mul_factorial_mul_factorial (Finset.mem_Icc.mp hm).2 :
          ℓ.choose m * (m ! * (ℓ - m)!) = ℓ !)
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
    have hnm_ne : ((ℓ - m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_pos (ℓ - m)).ne'
    have hch : (ℓ.choose m : ℝ) =
        (ℓ.factorial : ℝ) / ((m.factorial : ℝ) * ((ℓ - m).factorial : ℝ)) := by
      field_simp [hm_ne, hnm_ne]; linarith
    rw [hch]; ring
  have hcd1 : ContDiffAt ℝ (ℓ : ℕ) (fun u ↦ (u - uStar) * deriv s u) uStar :=
    (contDiffAt_id.sub contDiffAt_const).mul hb
  have hfn_l : (fun u ↦ lam * (u - uStar) * deriv s u + 4 * D0 u * k ^ 2 * s u) =
      fun u ↦ lam * ((u - uStar) * deriv s u) + (4 * k ^ 2) * (D0 u * s u) := by ext u; ring
  rw [hfn_l, iteratedDeriv_fun_add (contDiffAt_const.mul hcd1)
      (contDiffAt_const.mul (hD0_l.mul hs_l)),
    iteratedDeriv_const_mul_field lam, iteratedDeriv_const_mul_field (4 * k ^ 2), hsub_d, hmul]
  ring

private lemma sum_Icc_iteratedDeriv_sCoeff {D0 s : ℝ → ℝ}
    {uStar k lam rhoStar gp gpp c22 : ℝ} {j ℓ : ℕ}
    (hih : ∀ m ∈ Finset.Icc 1 ℓ, iteratedDeriv (ℓ - m) s uStar =
      ((ℓ - m).factorial : ℝ) *
        sCoeff (fun r ↦ iteratedDeriv r D0 uStar) k lam rhoStar gp gpp c22 j (ℓ - m)) :
    (∑ m ∈ Finset.Icc 1 ℓ, (iteratedDeriv m D0 uStar / (m.factorial : ℝ)) *
        (iteratedDeriv (ℓ - m) s uStar / ((ℓ - m).factorial : ℝ))) =
      ∑ m ∈ Finset.Icc 1 ℓ, (iteratedDeriv m D0 uStar / (m.factorial : ℝ)) *
        sCoeff (fun r ↦ iteratedDeriv r D0 uStar) k lam rhoStar gp gpp c22 j (ℓ - m) :=
  Finset.sum_congr rfl fun m hm ↦ by
    rw [hih m hm, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')]

/-- Taylor jet uniqueness for the smooth second-harmonic WKBJ amplitude hierarchy around $u = u^*$:
if $\mathcal{D}_0$, all $q_j$, and all $s_j$ are smooth at $u^*$ with $\mathcal{D}_0(u^*) > 0$,
$k \neq 0$, $\lambda > 0$, the Taylor jets of $q_j$ are given by `qCoeff`, and $s_j$ solves the
recursive outer ODEs locally near $u^*$, then every derivative satisfies
$s_j^{(\ell)}(u^*) = \ell! \, \updown{s}{j}{\ell}$. -/
theorem iteratedDeriv_eq_sCoeff {D0 : ℝ → ℝ} {qSeq sSeq : ℕ → ℝ → ℝ}
    {uStar k lam rhoStar gp gpp c22 : ℝ}
    (hD0_cd : ContDiffAt ℝ ⊤ D0 uStar) (hD0_pos : 0 < D0 uStar) (hk : k ≠ 0) (hlam : 0 < lam)
    (hq_cd : ∀ j : ℕ, ContDiffAt ℝ ⊤ (qSeq j) uStar)
    (hs_cd : ∀ j : ℕ, ContDiffAt ℝ ⊤ (sSeq j) uStar)
    (hq_jet : ∀ j ℓ : ℕ, iteratedDeriv ℓ (qSeq j) uStar =
      (ℓ.factorial : ℝ) * qCoeff (fun m ↦ iteratedDeriv m D0 uStar) k lam rhoStar gp j ℓ)
    (hs0 : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv (sSeq 0) u + 4 * D0 u * k ^ 2 * sSeq 0 u =
        (gp / 2) * lam * (u - uStar) * qSeq 0 u)
    (hs_step : ∀ j ≥ 1, ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv (sSeq j) u + 4 * D0 u * k ^ 2 * sSeq j u =
        iteratedDeriv 2 (sSeq (j - 1)) u -
          (gp / 2) * (deriv (qSeq (j - 1)) u - lam * (u - uStar) * qSeq j u) +
          (if j = 1 then
            rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) * (u - uStar)
          else 0)) :
    ∀ j ℓ : ℕ, iteratedDeriv ℓ (sSeq j) uStar =
      (ℓ.factorial : ℝ) *
        sCoeff (fun m ↦ iteratedDeriv m D0 uStar) k lam rhoStar gp gpp c22 j ℓ := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  intro j; induction j with
  | zero =>
    have hs0_0 : sSeq 0 uStar = 0 := by
      have hpt := Filter.EventuallyEq.eq_of_nhds hs0
      simp only [sub_self, mul_zero, zero_mul, zero_add] at hpt
      exact (mul_eq_zero.mp hpt).resolve_left (by positivity : 4 * D0 uStar * k ^ 2 ≠ 0)
    intro ℓ; induction ℓ using Nat.strong_induction_on with
    | _ ℓ ih =>
      cases ℓ with
      | zero => simp [hs0_0]
      | succ n =>
        cases n with
        | zero =>
          have hderiv := Filter.EventuallyEq.iteratedDeriv_eq 1 hs0
          rw [iteratedDeriv_sODE_lhs hD0_cd (hs_cd 0)] at hderiv
          have hrhs : iteratedDeriv 1
              (fun u ↦ (gp / 2) * lam * (u - uStar) * qSeq 0 u) uStar = 0 := by
            rw [show (fun u ↦ (gp / 2) * lam * (u - uStar) * qSeq 0 u) =
                fun u ↦ ((gp / 2) * lam) * ((u - uStar) * qSeq 0 u) by ext u; ring,
              iteratedDeriv_const_mul_field ((gp / 2) * lam),
              iteratedDeriv_sub_const_mul ((hq_cd 0).of_le (m := (1 : ℕ)) le_top)]
            simp [hq_jet 0 0, qCoeff_zero_zero]
          change _ = iteratedDeriv 1 _ uStar at hderiv
          rw [hrhs] at hderiv
          simp only [Nat.cast_one, one_mul, Nat.factorial_one, Finset.Icc_self,
            Finset.sum_singleton, div_one, Nat.sub_self, iteratedDeriv_zero, hs0_0, zero_div,
            mul_zero, add_zero] at hderiv
          simp [(mul_eq_zero.mp hderiv).resolve_left
            (by positivity : 4 * D0 uStar * k ^ 2 + lam ≠ 0)]
        | succ m =>
          have hderiv := Filter.EventuallyEq.iteratedDeriv_eq (m + 2) hs0
          rw [iteratedDeriv_sODE_lhs hD0_cd (hs_cd 0)] at hderiv
          have hsum := sum_Icc_iteratedDeriv_sCoeff (gpp := gpp) (c22 := c22)
            (rhoStar := rhoStar) (gp := gp) (k := k) (lam := lam) fun r hr ↦
            ih (m + 2 - r) (by have := (Finset.mem_Icc.mp hr).1; omega)
          have hrhs : iteratedDeriv (m + 2)
              (fun u ↦ (gp / 2) * lam * (u - uStar) * qSeq 0 u) uStar =
              ((m + 2).factorial : ℝ) * ((1 / 2 : ℝ) * gp * lam *
                qCoeff (fun r ↦ iteratedDeriv r D0 uStar) k lam rhoStar gp 0 (m + 1)) := by
            rw [show (fun u ↦ (gp / 2) * lam * (u - uStar) * qSeq 0 u) =
                fun u ↦ ((gp / 2) * lam) * ((u - uStar) * qSeq 0 u) by ext u; ring,
              iteratedDeriv_const_mul_field ((gp / 2) * lam),
              iteratedDeriv_sub_const_mul ((hq_cd 0).of_le (m := ((m + 2 : ℕ))) le_top),
              ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
            have hsub : m + 2 - 1 = m + 1 := by omega
            rw [hsub, hq_jet 0 (m + 1), Nat.factorial_succ (m + 1)]; push_cast; ring
          change _ = iteratedDeriv (m + 2) _ uStar at hderiv
          rw [hsum, hrhs] at hderiv
          have hden_pos : 0 < 4 * D0 uStar * k ^ 2 + ((m + 2 : ℕ) : ℝ) * lam := by positivity
          rw [sCoeff_zero_add_two, show iteratedDeriv 0 D0 uStar = D0 uStar by simp,
            mul_div_assoc', eq_div_iff hden_pos.ne', mul_comm (iteratedDeriv (m + 2) _ _),
            mul_sub, mul_left_comm ((m + 2).factorial : ℝ) (4 * k ^ 2), ← mul_assoc (4 * k ^ 2)]
          push_cast at hderiv ⊢; linarith
  | succ j ihj =>
    intro ℓ; induction ℓ using Nat.strong_induction_on with
    | _ ℓ ih =>
      have hderiv := Filter.EventuallyEq.iteratedDeriv_eq ℓ (hs_step (j + 1) (Nat.succ_pos j))
      simp only [Nat.add_sub_cancel] at hderiv
      rw [iteratedDeriv_sODE_lhs hD0_cd (hs_cd (j + 1))] at hderiv
      have hsum := sum_Icc_iteratedDeriv_sCoeff (gpp := gpp) (c22 := c22)
        (rhoStar := rhoStar) (gp := gp) (k := k) (lam := lam) fun m hm ↦
        ih (ℓ - m) (by have := Finset.mem_Icc.mp hm; omega)
      let C : ℝ := if j + 1 = 1 then
        rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) else 0
      have hs_cd2 : ContDiffAt ℝ (ℓ : ℕ) (iteratedDeriv 2 (sSeq j)) uStar := by
        have h2 : ContDiffAt ℝ ((ℓ + 2 : ℕ)) (sSeq j) uStar := (hs_cd j).of_le le_top
        have h1 : ContDiffAt ℝ ((ℓ + 1 : ℕ)) (deriv (sSeq j)) uStar := by
          simpa only [iteratedDeriv_one] using h2.derivWithin (m := (ℓ + 1 : ℕ)) (by norm_cast)
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        simpa only [iteratedDeriv_one] using h1.derivWithin (m := (ℓ : ℕ)) le_rfl
      have hqj_d : ContDiffAt ℝ (ℓ : ℕ) (deriv (qSeq j)) uStar := by
        have h1 : ContDiffAt ℝ ((ℓ + 1 : ℕ)) (qSeq j) uStar := (hq_cd j).of_le le_top
        simpa only [iteratedDeriv_one] using h1.derivWithin (m := (ℓ : ℕ)) le_rfl
      have hqj1 : ContDiffAt ℝ (ℓ : ℕ) (qSeq (j + 1)) uStar := (hq_cd (j + 1)).of_le le_top
      have hcd_qmul : ContDiffAt ℝ (ℓ : ℕ)
          (fun u ↦ lam * ((u - uStar) * qSeq (j + 1) u)) uStar :=
        contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).mul hqj1)
      have hcd_qterm : ContDiffAt ℝ (ℓ : ℕ)
          (fun u ↦ (gp / 2) * (deriv (qSeq j) u - lam * ((u - uStar) * qSeq (j + 1) u))) uStar :=
        contDiffAt_const.mul (hqj_d.sub hcd_qmul)
      have hcd_lin : ContDiffAt ℝ (ℓ : ℕ) (fun u ↦ C * (u - uStar)) uStar :=
        contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)
      have hrhs : iteratedDeriv ℓ
          (fun u ↦ iteratedDeriv 2 (sSeq j) u -
            (gp / 2) * (deriv (qSeq j) u - lam * (u - uStar) * qSeq (j + 1) u) +
            (if j + 1 = 1 then
              rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) * (u - uStar)
            else 0)) uStar =
          (ℓ.factorial : ℝ) *
            ((((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 2 : ℕ) : ℝ) *
                sCoeff (fun r ↦ iteratedDeriv r D0 uStar) k lam rhoStar gp gpp c22 j (ℓ + 2)) -
              (gp / 2) * (((ℓ + 1 : ℕ) : ℝ) *
                  qCoeff (fun r ↦ iteratedDeriv r D0 uStar) k lam rhoStar gp j (ℓ + 1) -
                if ℓ = 0 then 0 else lam *
                  qCoeff (fun r ↦ iteratedDeriv r D0 uStar) k lam rhoStar gp (j + 1) (ℓ - 1)) +
              (if j + 1 = 1 ∧ ℓ = 1 then
                rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4)
              else 0)) := by
        have hfn :
            (fun u ↦ iteratedDeriv 2 (sSeq j) u -
              (gp / 2) * (deriv (qSeq j) u - lam * (u - uStar) * qSeq (j + 1) u) +
              (if j + 1 = 1 then
                rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) * (u - uStar)
              else 0)) =
            fun u ↦ (iteratedDeriv 2 (sSeq j) u -
              (gp / 2) * (deriv (qSeq j) u - lam * ((u - uStar) * qSeq (j + 1) u))) +
              C * (u - uStar) := by ext u; dsimp only [C]; split_ifs <;> ring
        rw [hfn, iteratedDeriv_fun_add (hs_cd2.sub hcd_qterm) hcd_lin,
          iteratedDeriv_fun_sub hs_cd2 hcd_qterm, iteratedDeriv_const_mul_field (gp / 2),
          iteratedDeriv_fun_sub hqj_d hcd_qmul, iteratedDeriv_const_mul_field lam,
          iteratedDeriv_sub_const_mul hqj1, iteratedDeriv_const_mul_field C,
          iteratedDeriv_sub_const_eq_ite]
        have hs2 : iteratedDeriv ℓ (iteratedDeriv 2 (sSeq j)) uStar =
            (ℓ.factorial : ℝ) * (((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 2 : ℕ) : ℝ) *
              sCoeff (fun r ↦ iteratedDeriv r D0 uStar) k lam rhoStar gp gpp c22 j (ℓ + 2)) := by
          rw [show iteratedDeriv ℓ (iteratedDeriv 2 (sSeq j)) uStar =
              iteratedDeriv (ℓ + 2) (sSeq j) uStar by
            simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply], ihj (ℓ + 2),
            Nat.factorial_succ (ℓ + 1), Nat.factorial_succ ℓ]; push_cast; ring
        have hqd : iteratedDeriv ℓ (deriv (qSeq j)) uStar =
            (ℓ.factorial : ℝ) * (((ℓ + 1 : ℕ) : ℝ) *
              qCoeff (fun r ↦ iteratedDeriv r D0 uStar) k lam rhoStar gp j (ℓ + 1)) := by
          rw [← iteratedDeriv_succ', hq_jet j (ℓ + 1), Nat.factorial_succ ℓ]; push_cast; ring
        have hqmul : lam * (if ℓ = 0 then 0
              else (ℓ : ℝ) * iteratedDeriv (ℓ - 1) (qSeq (j + 1)) uStar) =
            (ℓ.factorial : ℝ) * (if ℓ = 0 then 0 else lam *
              qCoeff (fun r ↦ iteratedDeriv r D0 uStar) k lam rhoStar gp (j + 1) (ℓ - 1)) := by
          cases ℓ with
          | zero => simp
          | succ n =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hq_jet (j + 1) n,
              Nat.factorial_succ n]; push_cast; ring
        have hClin : C * (if ℓ = 1 then 1 else 0) =
            (ℓ.factorial : ℝ) * (if j + 1 = 1 ∧ ℓ = 1 then
              rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) else 0) := by
          dsimp only [C]
          by_cases hℓ : ℓ = 1
          · subst hℓ; by_cases hj1 : j + 1 = 1 <;> simp [hj1]
          · simp [hℓ]
        rw [hs2, hqd, hqmul, hClin]; ring
      change _ = iteratedDeriv ℓ _ uStar at hderiv
      rw [hsum, hrhs] at hderiv
      have hden_pos : 0 < 4 * D0 uStar * k ^ 2 + (ℓ : ℝ) * lam := by positivity
      rw [sCoeff_succ_eq, show iteratedDeriv 0 D0 uStar = D0 uStar by simp,
        mul_div_assoc', eq_div_iff hden_pos.ne', mul_comm (iteratedDeriv ℓ _ _),
        mul_add, mul_sub, mul_sub, mul_left_comm (ℓ.factorial : ℝ) (4 * k ^ 2),
        ← mul_assoc (4 * k ^ 2)]
      push_cast at hderiv ⊢; linarith

/-- Combined Taylor jet uniqueness deducing $s_j^{(\ell)}(u^*) = \ell! \, \updown{s}{j}{\ell}$
directly from the local outer ODE hierarchies for both `qSeq` and `sSeq`. -/
theorem iteratedDeriv_eq_sCoeff_of_qODE {D0 : ℝ → ℝ} {qSeq sSeq : ℕ → ℝ → ℝ}
    {uStar k lam rhoStar gp gpp c22 : ℝ}
    (hD0_cd : ContDiffAt ℝ ⊤ D0 uStar) (hD0_pos : 0 < D0 uStar) (hk : k ≠ 0) (hlam : 0 < lam)
    (hq_cd : ∀ j : ℕ, ContDiffAt ℝ ⊤ (qSeq j) uStar)
    (hs_cd : ∀ j : ℕ, ContDiffAt ℝ ⊤ (sSeq j) uStar)
    (hq0 : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv (qSeq 0) u + D0 u * k ^ 2 * qSeq 0 u =
        rhoStar * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (u - uStar))
    (hq_step : ∀ j ≥ 1, ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv (qSeq j) u + D0 u * k ^ 2 * qSeq j u =
        iteratedDeriv 2 (qSeq (j - 1)) u)
    (hs0 : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv (sSeq 0) u + 4 * D0 u * k ^ 2 * sSeq 0 u =
        (gp / 2) * lam * (u - uStar) * qSeq 0 u)
    (hs_step : ∀ j ≥ 1, ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv (sSeq j) u + 4 * D0 u * k ^ 2 * sSeq j u =
        iteratedDeriv 2 (sSeq (j - 1)) u -
          (gp / 2) * (deriv (qSeq (j - 1)) u - lam * (u - uStar) * qSeq j u) +
          (if j = 1 then
            rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) * (u - uStar)
          else 0)) :
    ∀ j ℓ : ℕ, iteratedDeriv ℓ (sSeq j) uStar =
      (ℓ.factorial : ℝ) *
        sCoeff (fun m ↦ iteratedDeriv m D0 uStar) k lam rhoStar gp gpp c22 j ℓ :=
  iteratedDeriv_eq_sCoeff hD0_cd hD0_pos hk hlam hq_cd hs_cd
    (iteratedDeriv_eq_qCoeff hD0_cd hD0_pos hk hlam hq_cd hq0 hq_step) hs0 hs_step

/-- Joint-satisfiability and exact smooth realization of the coupled `(qSeq, sSeq)` ODE hierarchy
for constant positive motility $\mathcal{D}_0(u) \equiv D_{0*} > 0$: explicit polynomial profiles
solve the full infinite hierarchy globally on $\mathbb{R}$, with nontrivial quadratic $s_0$ and
constant-plus-linear $s_1$ whenever $\rho^* \neq 0$ and $g_c' \neq 0$. -/
theorem exists_smooth_sSeq_const_diffusivity {D0Star uStar k lam rhoStar gp gpp c22 : ℝ}
    (hD0 : 0 < D0Star) (hk : k ≠ 0) (hlam : 0 < lam) (hrho : rhoStar ≠ 0) (hgp : gp ≠ 0) :
    ∃ qSeq sSeq : ℕ → ℝ → ℝ,
      (∀ j : ℕ, ContDiff ℝ ⊤ (qSeq j)) ∧ (∀ j : ℕ, ContDiff ℝ ⊤ (sSeq j)) ∧
      (∀ u : ℝ, lam * (u - uStar) * deriv (qSeq 0) u + D0Star * k ^ 2 * qSeq 0 u =
        rhoStar * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (u - uStar)) ∧
      (∀ j ≥ 1, ∀ u : ℝ,
        lam * (u - uStar) * deriv (qSeq j) u + D0Star * k ^ 2 * qSeq j u =
          iteratedDeriv 2 (qSeq (j - 1)) u) ∧
      (∀ u : ℝ, lam * (u - uStar) * deriv (sSeq 0) u + 4 * D0Star * k ^ 2 * sSeq 0 u =
        (gp / 2) * lam * (u - uStar) * qSeq 0 u) ∧
      (∀ j ≥ 1, ∀ u : ℝ,
        lam * (u - uStar) * deriv (sSeq j) u + 4 * D0Star * k ^ 2 * sSeq j u =
          iteratedDeriv 2 (sSeq (j - 1)) u -
            (gp / 2) * (deriv (qSeq (j - 1)) u - lam * (u - uStar) * qSeq j u) +
            (if j = 1 then
              rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) * (u - uStar)
            else 0)) ∧
      iteratedDeriv 2 (sSeq 0) uStar ≠ 0 ∧ sSeq 1 uStar ≠ 0 := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hden_q : 0 < D0Star * k ^ 2 + lam := by positivity
  have hden_s0 : 0 < 4 * D0Star * k ^ 2 + 2 * lam := by positivity
  have hden_s10 : 0 < 4 * D0Star * k ^ 2 := by positivity
  have hden_s11 : 0 < 4 * D0Star * k ^ 2 + lam := by positivity
  let a1 : ℝ := rhoStar * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi)) / (D0Star * k ^ 2 + lam)
  let b2 : ℝ := (1 / 2 : ℝ) * gp * lam * a1 / (4 * D0Star * k ^ 2 + 2 * lam)
  let c0 : ℝ := (2 * b2 - (gp / 2) * a1) / (4 * D0Star * k ^ 2)
  let c1 : ℝ := rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) /
      (4 * D0Star * k ^ 2 + lam)
  let qSeq : ℕ → ℝ → ℝ := fun j ↦ if j = 0 then fun u ↦ a1 * (u - uStar) else fun _ ↦ 0
  let sSeq : ℕ → ℝ → ℝ := fun j ↦
    if j = 0 then fun u ↦ b2 * (u - uStar) ^ 2
    else if j = 1 then fun u ↦ c0 + c1 * (u - uStar) else fun _ ↦ 0
  have hq0_d1 : deriv (qSeq 0) = fun _ ↦ a1 := by
    ext u; change deriv (fun v ↦ a1 * (v - uStar)) u = a1
    exact (((hasDerivAt_id' u).sub_const uStar).const_mul a1).deriv.trans (mul_one a1)
  have hq0_d2 : iteratedDeriv 2 (qSeq 0) = fun _ ↦ 0 := by
    ext u; rw [iteratedDeriv_succ, iteratedDeriv_one, hq0_d1, deriv_const]
  have hs0_d1 : deriv (sSeq 0) = fun u ↦ 2 * b2 * (u - uStar) := by
    ext u; change deriv (fun v ↦ b2 * (v - uStar) ^ 2) u = 2 * b2 * (u - uStar)
    rw [((((hasDerivAt_id' u).sub_const uStar).fun_pow 2).const_mul b2).deriv]; ring
  have hs0_d2 : iteratedDeriv 2 (sSeq 0) = fun _ ↦ 2 * b2 := by
    ext u; rw [iteratedDeriv_succ, iteratedDeriv_one, hs0_d1]
    exact (((hasDerivAt_id' u).sub_const uStar).const_mul (2 * b2)).deriv.trans (mul_one _)
  have hs1_d1 : deriv (sSeq 1) = fun _ ↦ c1 := by
    ext u; change deriv (fun v ↦ c0 + c1 * (v - uStar)) u = c1
    rw [((hasDerivAt_const u c0).fun_add
      (((hasDerivAt_id' u).sub_const uStar).const_mul c1)).deriv]; ring
  have hs1_d2 : iteratedDeriv 2 (sSeq 1) = fun _ ↦ 0 := by
    ext u; rw [iteratedDeriv_succ, iteratedDeriv_one, hs1_d1, deriv_const]
  have ha1_ne : a1 ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hrho hgp)
    (Real.sqrt_pos.mpr (by positivity)).ne') hden_q.ne'
  refine ⟨qSeq, sSeq, fun j ↦ by dsimp only [qSeq]; split_ifs <;> fun_prop,
    fun j ↦ by dsimp only [sSeq]; split_ifs <;> fun_prop, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; rw [hq0_d1]; dsimp only [qSeq]; simp only [↓reduceIte]
    dsimp only [a1]; field_simp [hden_q.ne']; ring
  · intro j hj u
    rw [show qSeq j = fun _ ↦ 0 by simp [qSeq, show j ≠ 0 by omega], deriv_const]
    rcases eq_or_lt_of_le hj with rfl | hgt
    · simp [hq0_d2]
    · simp [show qSeq (j - 1) = fun _ ↦ 0 by simp [qSeq, show j - 1 ≠ 0 by omega]]
  · intro u; rw [hs0_d1]; dsimp only [sSeq, qSeq]; simp only [↓reduceIte]
    dsimp only [b2]; field_simp [hden_s0.ne']; ring
  · intro j hj u
    rcases eq_or_lt_of_le hj with rfl | hgt
    · rw [hs1_d1]; simp only [Nat.sub_self, ↓reduceIte, hs0_d2, hq0_d1]
      dsimp only [sSeq, qSeq]; simp only [Nat.one_ne_zero, ↓reduceIte]
      dsimp only [c0, c1]; field_simp [hden_s10.ne', hden_s11.ne']; ring
    · rw [show sSeq j = fun _ ↦ 0 by simp [sSeq, show j ≠ 0 by omega, show j ≠ 1 by omega],
        show qSeq j = fun _ ↦ 0 by simp [qSeq, show j ≠ 0 by omega],
        show qSeq (j - 1) = fun _ ↦ 0 by simp [qSeq, show j - 1 ≠ 0 by omega],
        deriv_const, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
      · simp [hs1_d2]
      · simp [show sSeq (j - 1) = fun _ ↦ 0 by
          simp [sSeq, show j - 1 ≠ 0 by omega, show j - 1 ≠ 1 by omega]]
  · rw [hs0_d2]
    exact mul_ne_zero two_ne_zero
      (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hgp) hlam.ne') ha1_ne)
        hden_s0.ne')
  · dsimp only [sSeq]; simp only [Nat.one_ne_zero, ↓reduceIte, sub_self, mul_zero, add_zero]
    have hc0_eq : c0 = -(1 / 2 : ℝ) * gp * a1 / (4 * D0Star * k ^ 2 + 2 * lam) := by
      dsimp only [c0, b2]; field_simp [hden_s10.ne', hden_s0.ne']; ring
    rw [hc0_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hgp) ha1_ne) hden_s0.ne'

end Papers.arxiv_2510_20781
end
