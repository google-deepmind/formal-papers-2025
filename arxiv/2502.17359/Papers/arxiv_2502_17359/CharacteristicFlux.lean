module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri, Thomas
   Kjær Rasmussen, Otto Anker Nielsen, "Travel Time Reliability in Stochastic Kinematic Flow
   Models", arXiv:2502.17359 (v2), https://arxiv.org/abs/2502.17359v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17359.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Characteristic Cumulative Flux Change (Lemma 3.3) and Formal Refutation

This module formalizes the analysis of the characteristic cumulative flux change
`dN/dx(q) = q k'(q) - k(q)` (`charFluxChangeInv`) from Lemma 3.3
of Alexander Hammerl, Ravi Seshadri, Thomas Kjær Rasmussen, and Otto Anker Nielsen,
*Travel Time Reliability in Stochastic Kinematic Wave Models* (`arXiv:2502.17359v2`),
under standard Lean axioms:

1. **Positive sound results (Part 1)**:
   - First-derivative identity `d/dq [q k'(q) - k(q)] = q k''(q)` and inverse second derivative
     `k''(q) = -Q''(k(q)) / (Q'(k(q)))^3`, yielding monotonicity of `charFluxChangeInv` whenever
     `Q' > 0` and `Q'' ≤ 0`.
   - Exact second-derivative identity
     `d²/dq² [q k'(q) - k(q)] = -(Q'(k)^2 Q''(k) + q Q'(k) Q'''(k) - 3 q (Q''(k))^2) / Q'(k)^5`
     and convexity of `charFluxChangeInv` whenever `Q' > 0`, `Q'' ≤ 0`, and `Q''' ≤ 0`.
   - Non-vacuity witness on the normalized Greenshields diagram `Q(k) = k (1 - k)`.
2. **Direct formal refutation (Part 2)**:
   - Explicit smooth (`C^∞`) concave fundamental diagram satisfying all Section 2 and Section 3
     standing hypotheses including aggressive driving (`v''(k) ≤ 0` on `(0, k_crit)`), yet having
     `Q'''(k₀) > 0` and strictly negative second derivative of `charFluxChangeInv` at `q₀ = Q(k₀)`
     (hence failing convexity on `(0, q_max)`).
-/

namespace Papers.arxiv_2502_17359

noncomputable section

public section

open Filter Set Topology

/-! ### Part 1: Positive Sound Parts of Lemma 3.3 -/

/-- First derivative of the characteristic cumulative flux change `q ↦ q k'(q) - k(q)`:
`d/dq [q k'(q) - k(q)] = q k''(q)`. -/
theorem lemma_3_3_charFluxChange_hasDerivAt {k k' : ℝ → ℝ} {q k''q : ℝ}
    (hk : HasDerivAt k (k' q) q) (hk' : HasDerivAt k' k''q q) :
    HasDerivAt (charFluxChangeInv k k') (q * k''q) q := by
  have hmul : HasDerivAt (fun y ↦ y * k' y) (1 * k' q + q * k''q) q :=
    (hasDerivAt_id q).fun_mul hk'
  have hsub : HasDerivAt (fun y ↦ y * k' y - k y) (1 * k' q + q * k''q - k' q) q :=
    hmul.fun_sub hk
  have hval : 1 * k' q + q * k''q - k' q = q * k''q := by ring
  rw [hval] at hsub
  exact hsub

/-- Inverse-function second derivative identity: differentiating `Q'(k(y)) * k'(y) = 1`
around `q` yields `k''(q) = -Q''(k(q)) / (Q'(k(q)))^3`. -/
theorem lemma_3_3_inv_secondDeriv {Q' Q'' k k' : ℝ → ℝ} {q k''q : ℝ}
    (hk : HasDerivAt k (k' q) q) (hk' : HasDerivAt k' k''q q)
    (hQ' : HasDerivAt Q' (Q'' (k q)) (k q))
    (hinv : ∀ᶠ y in 𝓝 q, Q' (k y) * k' y = 1) (hQ'_ne : Q' (k q) ≠ 0) :
    k''q = -Q'' (k q) / Q' (k q) ^ 3 := by
  have hcomp : HasDerivAt (fun y ↦ Q' (k y)) (Q'' (k q) * k' q) q := hQ'.comp q hk
  have hprod : HasDerivAt (fun y ↦ Q' (k y) * k' y)
      ((Q'' (k q) * k' q) * k' q + Q' (k q) * k''q) q := hcomp.fun_mul hk'
  have hconst : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 q := hasDerivAt_const q 1
  have hzero : (Q'' (k q) * k' q) * k' q + Q' (k q) * k''q = 0 :=
    (hprod.congr_of_eventuallyEq (hinv.mono fun _ hy ↦ hy.symm)).unique hconst
  have hk'_eq : k' q = 1 / Q' (k q) := by
    have hq1 : Q' (k q) * k' q = 1 := hinv.self_of_nhds
    field_simp [hQ'_ne]
    linarith
  rw [hk'_eq] at hzero
  field_simp [hQ'_ne] at hzero ⊢
  linarith

/-- Explicit derivative of `y ↦ 1 / Q'(k(y))` at `q`. -/
private theorem hasDerivAt_inv_comp_deriv {Q' Q'' k k' : ℝ → ℝ} {q : ℝ}
    (hk : HasDerivAt k (k' q) q) (hk'_eq : k' q = 1 / Q' (k q))
    (hQ' : HasDerivAt Q' (Q'' (k q)) (k q)) (hQ'_ne : Q' (k q) ≠ 0) :
    HasDerivAt (fun y ↦ 1 / Q' (k y)) (-Q'' (k q) / Q' (k q) ^ 3) q := by
  have hcomp : HasDerivAt (fun y ↦ Q' (k y)) (Q'' (k q) * k' q) q := hQ'.comp q hk
  have hinv : HasDerivAt (fun y ↦ (Q' (k y))⁻¹) (-(Q'' (k q) * k' q) / Q' (k q) ^ 2) q :=
    hcomp.fun_inv hQ'_ne
  have hval : -(Q'' (k q) * k' q) / Q' (k q) ^ 2 = -Q'' (k q) / Q' (k q) ^ 3 := by
    rw [hk'_eq]
    field_simp [hQ'_ne]
  rw [hval] at hinv
  simpa only [one_div] using hinv

private theorem continuousOn_charFluxChangeInv {Q' Q'' k k' : ℝ → ℝ} {J : Set ℝ}
    (hk : ∀ q ∈ J, HasDerivAt k (k' q) q)
    (hk'_eq : ∀ q ∈ J, k' q = 1 / Q' (k q))
    (hQ' : ∀ q ∈ J, HasDerivAt Q' (Q'' (k q)) (k q))
    (hQ'_pos : ∀ q ∈ J, 0 < Q' (k q)) :
    ContinuousOn (charFluxChangeInv k k') J := by
  have hcont_k : ContinuousOn k J := fun q hq ↦ (hk q hq).continuousAt.continuousWithinAt
  have hcont_k' : ContinuousOn k' J := by
    refine ContinuousOn.congr ?_ hk'_eq
    intro q hq
    have hcomp : ContinuousAt (fun y ↦ Q' (k y)) q :=
      (hQ' q hq).continuousAt.comp (hk q hq).continuousAt
    exact (continuousAt_const.div hcomp (ne_of_gt (hQ'_pos q hq))).continuousWithinAt
  change ContinuousOn (fun q ↦ q * k' q - k q) J
  exact (continuousOn_id.mul hcont_k').sub hcont_k

private theorem hasDerivAt_charFluxChangeInv_on_interior {Q' Q'' k k' : ℝ → ℝ} {J : Set ℝ}
    (hk : ∀ q ∈ J, HasDerivAt k (k' q) q)
    (hk'_eq : ∀ q ∈ J, k' q = 1 / Q' (k q))
    (hQ' : ∀ q ∈ J, HasDerivAt Q' (Q'' (k q)) (k q))
    (hQ'_pos : ∀ q ∈ J, 0 < Q' (k q)) {q : ℝ} (hq : q ∈ interior J) :
    HasDerivAt (charFluxChangeInv k k') (-q * Q'' (k q) / Q' (k q) ^ 3) q := by
  have hqJ : q ∈ J := interior_subset hq
  have hev : ∀ᶠ y in 𝓝 q, k' y = 1 / Q' (k y) :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hq) fun y hy ↦
      hk'_eq y (interior_subset hy)
  have hk'd : HasDerivAt k' (-Q'' (k q) / Q' (k q) ^ 3) q :=
    (hasDerivAt_inv_comp_deriv (hk q hqJ) (hk'_eq q hqJ) (hQ' q hqJ)
      (ne_of_gt (hQ'_pos q hqJ))).congr_of_eventuallyEq hev
  have hcd := lemma_3_3_charFluxChange_hasDerivAt (hk q hqJ) hk'd
  have hmul : q * (-Q'' (k q) / Q' (k q) ^ 3) = -q * Q'' (k q) / Q' (k q) ^ 3 := by ring
  rwa [hmul] at hcd

/-- Monotonicity of the characteristic cumulative flux change: on any convex flow interval
`J ⊆ [0, ∞)` where `k'(q) = 1 / Q'(k(q))`, `Q'(k(q)) > 0`, and `Q''(k(q)) ≤ 0`, the function
`q ↦ q k'(q) - k(q)` is monotonically increasing. -/
theorem lemma_3_3_charFluxChange_mono {Q' Q'' k k' : ℝ → ℝ} {J : Set ℝ}
    (hJ : Convex ℝ J)
    (hnonneg : ∀ q ∈ J, 0 ≤ q)
    (hk : ∀ q ∈ J, HasDerivAt k (k' q) q)
    (hk'_eq : ∀ q ∈ J, k' q = 1 / Q' (k q))
    (hQ' : ∀ q ∈ J, HasDerivAt Q' (Q'' (k q)) (k q))
    (hQ'_pos : ∀ q ∈ J, 0 < Q' (k q))
    (hQ''_nonpos : ∀ q ∈ J, Q'' (k q) ≤ 0) :
    MonotoneOn (charFluxChangeInv k k') J := by
  have hcont := continuousOn_charFluxChangeInv hk hk'_eq hQ' hQ'_pos
  have hderiv : ∀ q ∈ interior J,
      HasDerivAt (charFluxChangeInv k k') (-q * Q'' (k q) / Q' (k q) ^ 3) q :=
    fun _ hq ↦ hasDerivAt_charFluxChangeInv_on_interior hk hk'_eq hQ' hQ'_pos hq
  refine monotoneOn_of_deriv_nonneg hJ hcont ?_ ?_
  · exact fun q hq ↦ (hderiv q hq).differentiableAt.differentiableWithinAt
  · intro q hq
    rw [(hderiv q hq).deriv]
    have hqJ : q ∈ J := interior_subset hq
    have hnum : 0 ≤ -q * Q'' (k q) := by nlinarith [hnonneg q hqJ, hQ''_nonpos q hqJ]
    have hden : 0 < Q' (k q) ^ 3 := pow_pos (hQ'_pos q hqJ) 3
    exact div_nonneg hnum hden.le

/-- Derivative of the closed-form first derivative `y ↦ -y * Q''(k(y)) / (Q'(k(y)))^3`
at `q`. -/
private theorem hasDerivAt_charFluxChange_firstDeriv_expr {Q' Q'' Q''' k k' : ℝ → ℝ} {q : ℝ}
    (hk : HasDerivAt k (k' q) q) (hk'_eq : k' q = 1 / Q' (k q))
    (hQ' : HasDerivAt Q' (Q'' (k q)) (k q))
    (hQ'' : HasDerivAt Q'' (Q''' (k q)) (k q))
    (hQ'_ne : Q' (k q) ≠ 0) :
    HasDerivAt (fun y ↦ -y * Q'' (k y) / Q' (k y) ^ 3)
      (-(Q' (k q) ^ 2 * Q'' (k q) + q * Q' (k q) * Q''' (k q) - 3 * q * Q'' (k q) ^ 2) /
        Q' (k q) ^ 5) q := by
  have h1 : HasDerivAt (fun y ↦ Q'' (k y)) (Q''' (k q) * k' q) q := hQ''.comp q hk
  have hnum : HasDerivAt (fun y ↦ -y * Q'' (k y))
      (-1 * Q'' (k q) + -q * (Q''' (k q) * k' q)) q :=
    (hasDerivAt_id q).fun_neg.fun_mul h1
  have h2 : HasDerivAt (fun y ↦ Q' (k y)) (Q'' (k q) * k' q) q := hQ'.comp q hk
  have hden : HasDerivAt (fun y ↦ Q' (k y) ^ 3)
      (3 * Q' (k q) ^ 2 * (Q'' (k q) * k' q)) q := by
    simpa [Nat.cast_ofNat] using h2.fun_pow 3
  have hden_ne : Q' (k q) ^ 3 ≠ 0 := pow_ne_zero 3 hQ'_ne
  have hquot := hnum.fun_div hden hden_ne
  have hval :
      ((-1 * Q'' (k q) + -q * (Q''' (k q) * k' q)) * Q' (k q) ^ 3 -
          -q * Q'' (k q) * (3 * Q' (k q) ^ 2 * (Q'' (k q) * k' q))) /
        (Q' (k q) ^ 3) ^ 2 =
      -(Q' (k q) ^ 2 * Q'' (k q) + q * Q' (k q) * Q''' (k q) - 3 * q * Q'' (k q) ^ 2) /
        Q' (k q) ^ 5 := by
    rw [hk'_eq]
    field_simp [hQ'_ne]
    ring
  rwa [hval] at hquot

/-- Exact second derivative of the characteristic cumulative flux change `q ↦ q k'(q) - k(q)`
in terms of the fundamental diagram derivatives `Q'`, `Q''`, `Q'''` at `k(q)`. -/
theorem lemma_3_3_charFluxChange_secondDeriv {Q' Q'' Q''' k k' : ℝ → ℝ} {q : ℝ}
    (hk : ∀ᶠ y in 𝓝 q, HasDerivAt k (k' y) y)
    (hk'_eq : ∀ᶠ y in 𝓝 q, k' y = 1 / Q' (k y))
    (hQ' : ∀ᶠ y in 𝓝 q, HasDerivAt Q' (Q'' (k y)) (k y))
    (hQ'' : HasDerivAt Q'' (Q''' (k q)) (k q))
    (hQ'_ne : Q' (k q) ≠ 0) :
    HasDerivAt (deriv (charFluxChangeInv k k'))
      (-(Q' (k q) ^ 2 * Q'' (k q) + q * Q' (k q) * Q''' (k q) - 3 * q * Q'' (k q) ^ 2) /
        Q' (k q) ^ 5) q := by
  have hQ'_cont : ContinuousAt (fun y ↦ Q' (k y)) q :=
    hQ'.self_of_nhds.continuousAt.comp hk.self_of_nhds.continuousAt
  have hQ'_ne_ev : ∀ᶠ y in 𝓝 q, Q' (k y) ≠ 0 :=
    hQ'_cont.eventually_ne hQ'_ne
  have hderiv_ev : ∀ᶠ y in 𝓝 q,
      deriv (charFluxChangeInv k k') y = -y * Q'' (k y) / Q' (k y) ^ 3 := by
    filter_upwards [hk, hk'_eq, hk'_eq.eventually_nhds, hQ', hQ'_ne_ev] with y hky hk'y hk'ev hQ'y
      hQ'ney
    have hk'd : HasDerivAt k' (-Q'' (k y) / Q' (k y) ^ 3) y :=
      (hasDerivAt_inv_comp_deriv hky hk'y hQ'y hQ'ney).congr_of_eventuallyEq hk'ev
    have hcd := lemma_3_3_charFluxChange_hasDerivAt hky hk'd
    rw [hcd.deriv]
    ring
  have hexpr := hasDerivAt_charFluxChange_firstDeriv_expr hk.self_of_nhds hk'_eq.self_of_nhds
    hQ'.self_of_nhds hQ'' hQ'_ne
  exact hexpr.congr_of_eventuallyEq hderiv_ev

/-- Convexity of the characteristic cumulative flux change under the explicit third-derivative
condition `Q''' ≤ 0`: on any convex flow interval `J ⊆ [0, ∞)` where `k'(q) = 1 / Q'(k(q))`,
`Q'(k(q)) > 0`, `Q''(k(q)) ≤ 0`, and `Q'''(k(q)) ≤ 0`, the function `q ↦ q k'(q) - k(q)` is
convex. -/
theorem lemma_3_3_charFluxChange_convex_of_thirdDeriv_nonpos {Q' Q'' Q''' k k' : ℝ → ℝ}
    {J : Set ℝ}
    (hJ : Convex ℝ J)
    (hnonneg : ∀ q ∈ J, 0 ≤ q)
    (hk : ∀ q ∈ J, HasDerivAt k (k' q) q)
    (hk'_eq : ∀ q ∈ J, k' q = 1 / Q' (k q))
    (hQ' : ∀ q ∈ J, HasDerivAt Q' (Q'' (k q)) (k q))
    (hQ'' : ∀ q ∈ J, HasDerivAt Q'' (Q''' (k q)) (k q))
    (hQ'_pos : ∀ q ∈ J, 0 < Q' (k q))
    (hQ''_nonpos : ∀ q ∈ J, Q'' (k q) ≤ 0)
    (hQ'''_nonpos : ∀ q ∈ J, Q''' (k q) ≤ 0) :
    ConvexOn ℝ J (charFluxChangeInv k k') := by
  have hcont := continuousOn_charFluxChangeInv hk hk'_eq hQ' hQ'_pos
  have hderiv1 : ∀ q ∈ interior J,
      HasDerivAt (charFluxChangeInv k k') (-q * Q'' (k q) / Q' (k q) ^ 3) q :=
    fun _ hq ↦ hasDerivAt_charFluxChangeInv_on_interior hk hk'_eq hQ' hQ'_pos hq
  have hderiv2 : ∀ q ∈ interior J,
      HasDerivAt (deriv (charFluxChangeInv k k'))
        (-(Q' (k q) ^ 2 * Q'' (k q) + q * Q' (k q) * Q''' (k q) - 3 * q * Q'' (k q) ^ 2) /
          Q' (k q) ^ 5) q := by
    intro q hq
    have hmem : interior J ∈ 𝓝 q := isOpen_interior.mem_nhds hq
    exact lemma_3_3_charFluxChange_secondDeriv
      (Filter.eventually_of_mem hmem fun y hy ↦ hk y (interior_subset hy))
      (Filter.eventually_of_mem hmem fun y hy ↦ hk'_eq y (interior_subset hy))
      (Filter.eventually_of_mem hmem fun y hy ↦ hQ' y (interior_subset hy))
      (hQ'' q (interior_subset hq))
      (ne_of_gt (hQ'_pos q (interior_subset hq)))
  refine convexOn_of_deriv2_nonneg hJ hcont ?_ ?_ ?_
  · exact fun q hq ↦ (hderiv1 q hq).differentiableAt.differentiableWithinAt
  · exact fun q hq ↦ (hderiv2 q hq).differentiableAt.differentiableWithinAt
  · intro q hq
    have hqJ : q ∈ J := interior_subset hq
    change 0 ≤ deriv (deriv (charFluxChangeInv k k')) q
    rw [(hderiv2 q hq).deriv]
    have hden : 0 < Q' (k q) ^ 5 := pow_pos (hQ'_pos q hqJ) 5
    have h1 : 0 ≤ -(Q' (k q) ^ 2 * Q'' (k q)) := by
      nlinarith [sq_nonneg (Q' (k q)), hQ''_nonpos q hqJ]
    have h2 : 0 ≤ -(q * Q' (k q) * Q''' (k q)) := by
      have hqp : 0 ≤ q * Q' (k q) := mul_nonneg (hnonneg q hqJ) (hQ'_pos q hqJ).le
      nlinarith [hQ'''_nonpos q hqJ]
    have h3 : 0 ≤ 3 * q * Q'' (k q) ^ 2 := by
      nlinarith [hnonneg q hqJ, sq_nonneg (Q'' (k q))]
    have hnum : 0 ≤ -(Q' (k q) ^ 2 * Q'' (k q) + q * Q' (k q) * Q''' (k q) -
        3 * q * Q'' (k q) ^ 2) := by linarith
    exact div_nonneg hnum hden.le

/-- Non-vacuity witness for monotonicity and convexity of the characteristic cumulative flux
change on the normalized Greenshields diagram `Q(k) = k (1 - k)` with uncongested inverse
`k(q) = (1 - √(1 - 4q)) / 2` on `(0, 1/4)`. -/
theorem lemma_3_3_positive_witness :
    let k : ℝ → ℝ := fun q ↦ (1 - √(1 - 4 * q)) / 2
    let k' : ℝ → ℝ := fun q ↦ 1 / √(1 - 4 * q)
    MonotoneOn (charFluxChangeInv k k') (Set.Ioo 0 (1 / 4)) ∧
      ConvexOn ℝ (Set.Ioo 0 (1 / 4)) (charFluxChangeInv k k') := by
  intro k k'
  let Q' : ℝ → ℝ := fun x ↦ 1 - 2 * x
  let Q'' : ℝ → ℝ := fun _ ↦ -2
  let Q''' : ℝ → ℝ := fun _ ↦ 0
  have hpos : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 4), 0 < 1 - 4 * q := fun q hq ↦ by linarith [hq.2]
  have hk : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 4), HasDerivAt k (k' q) q := by
    intro q hq
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - 4 * y) (-4) q := by
      simpa using (hasDerivAt_const q (1 : ℝ)).fun_sub ((hasDerivAt_id q).const_mul 4)
    have hsq : HasDerivAt (fun y ↦ √(1 - 4 * y)) (1 / (2 * √(1 - 4 * q)) * (-4)) q :=
      (Real.hasDerivAt_sqrt (ne_of_gt (hpos q hq))).comp q h1
    have hsub : HasDerivAt (fun y ↦ (1 - √(1 - 4 * y)) / 2)
        ((0 - 1 / (2 * √(1 - 4 * q)) * (-4)) / 2) q :=
      ((hasDerivAt_const q (1 : ℝ)).fun_sub hsq).div_const 2
    have hval : (0 - 1 / (2 * √(1 - 4 * q)) * (-4)) / 2 = k' q := by
      dsimp only [k']
      have hne : √(1 - 4 * q) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos q hq))
      field_simp [hne]
      ring
    rw [hval] at hsub
    exact hsub
  have hk'_eq : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 4), k' q = 1 / Q' (k q) := by
    intro q _
    dsimp only [k, k', Q']
    ring_nf
  have hQ' : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 4), HasDerivAt Q' (Q'' (k q)) (k q) := by
    intro q _
    simpa [Q', Q''] using
      (hasDerivAt_const (k q) (1 : ℝ)).fun_sub ((hasDerivAt_id (k q)).const_mul 2)
  have hQ'' : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 4), HasDerivAt Q'' (Q''' (k q)) (k q) := by
    intro q _
    exact hasDerivAt_const (k q) (-2 : ℝ)
  have hQ'_pos : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 4), 0 < Q' (k q) := by
    intro q hq
    have : Q' (k q) = √(1 - 4 * q) := by dsimp only [k, Q']; ring
    rw [this]
    exact Real.sqrt_pos.mpr (hpos q hq)
  exact ⟨lemma_3_3_charFluxChange_mono (convex_Ioo 0 (1 / 4))
      (fun q hq ↦ hq.1.le) hk hk'_eq hQ' hQ'_pos (fun _ _ ↦ by norm_num [Q'']),
    lemma_3_3_charFluxChange_convex_of_thirdDeriv_nonpos (convex_Ioo 0 (1 / 4))
      (fun q hq ↦ hq.1.le) hk hk'_eq hQ' hQ'' hQ'_pos
      (fun _ _ ↦ by norm_num [Q'']) (fun _ _ ↦ by norm_num [Q'''])⟩

/-! ### Part 2: Direct Formal Refutation of L204 and Lemma 3.3 Convexity -/

/-- Auxiliary smooth positive radical `r(k) = √((k - 1/5)^2 + (3/200)^2)` for the
counterexample speed-density relation. -/
private def ceRad (k : ℝ) : ℝ :=
  √((k - 1 / 5) ^ 2 + (3 / 200) ^ 2)

/-- Smooth strictly concave speed-density function `v(k)` vanishing at `k = 1`, with
`v''(k) < 0` everywhere on `ℝ`. -/
private def ceSpeed (k : ℝ) : ℝ :=
  (1 - k) - (1 / 2 : ℝ) * (ceRad k - ceRad 1)

/-- Smooth concave fundamental diagram `Q(k) = k v(k)` on `[0, 1]`. -/
private def ceFlux (k : ℝ) : ℝ :=
  k * ceSpeed k

private def ceSpeed' (k : ℝ) : ℝ :=
  -1 - (1 / 2 : ℝ) * (k - 1 / 5) / ceRad k

private def ceSpeed'' (k : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (3 / 200 : ℝ) ^ 2 / ceRad k ^ 3

private def ceSpeed''' (k : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (3 / 200 : ℝ) ^ 2 * (k - 1 / 5) / ceRad k ^ 5

private def ceFlux' (k : ℝ) : ℝ :=
  ceSpeed k + k * ceSpeed' k

private def ceFlux'' (k : ℝ) : ℝ :=
  2 * ceSpeed' k + k * ceSpeed'' k

private def ceFlux''' (k : ℝ) : ℝ :=
  3 * ceSpeed'' k + k * ceSpeed''' k

private theorem ceRad_sq (k : ℝ) : ceRad k ^ 2 = (k - 1 / 5) ^ 2 + (3 / 200) ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem ceRad_pos (k : ℝ) : 0 < ceRad k :=
  Real.sqrt_pos.mpr (by positivity)

private theorem ceRad_ne_zero (k : ℝ) : ceRad k ≠ 0 :=
  ne_of_gt (ceRad_pos k)

private theorem ceRad_hasDerivAt (k : ℝ) :
    HasDerivAt ceRad ((k - 1 / 5) / ceRad k) k := by
  have harg : HasDerivAt (fun x : ℝ ↦ (x - 1 / 5) ^ 2 + (3 / 200) ^ 2) (2 * (k - 1 / 5)) k := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - 1 / 5) 1 k :=
      (hasDerivAt_id k).sub_const (1 / 5 : ℝ)
    simpa [Nat.cast_ofNat] using (h1.fun_pow 2).add_const ((3 / 200 : ℝ) ^ 2)
  have hsq : HasDerivAt (fun x ↦ √((x - 1 / 5) ^ 2 + (3 / 200) ^ 2))
      (1 / (2 * √((k - 1 / 5) ^ 2 + (3 / 200) ^ 2)) * (2 * (k - 1 / 5))) k :=
    (Real.hasDerivAt_sqrt (by positivity)).comp k harg
  have hval :
      1 / (2 * √((k - 1 / 5) ^ 2 + (3 / 200) ^ 2)) * (2 * (k - 1 / 5)) =
        (k - 1 / 5) / ceRad k := by
    change 1 / (2 * ceRad k) * (2 * (k - 1 / 5)) = (k - 1 / 5) / ceRad k
    have hne := ceRad_ne_zero k
    field_simp [hne]
  rw [hval] at hsq
  exact hsq

private theorem ceSpeed_hasDerivAt (k : ℝ) : HasDerivAt ceSpeed (ceSpeed' k) k := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) k := by
    simpa using (hasDerivAt_const k (1 : ℝ)).fun_sub (hasDerivAt_id k)
  have h2 : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * (ceRad x - ceRad 1))
      ((1 / 2 : ℝ) * ((k - 1 / 5) / ceRad k)) k := by
    simpa using ((ceRad_hasDerivAt k).sub_const (ceRad 1)).const_mul (1 / 2 : ℝ)
  have hsub := h1.fun_sub h2
  have hval : -1 - 1 / 2 * ((k - 1 / 5) / ceRad k) = ceSpeed' k := by
    dsimp only [ceSpeed']
    ring
  rw [hval] at hsub
  exact hsub

private theorem ceSpeed'_hasDerivAt (k : ℝ) : HasDerivAt ceSpeed' (ceSpeed'' k) k := by
  have hnum : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 1 / 5)) (1 / 2 : ℝ) k := by
    simpa using ((hasDerivAt_id k).sub_const (1 / 5 : ℝ)).const_mul (1 / 2 : ℝ)
  have hdiv := hnum.fun_div (ceRad_hasDerivAt k) (ceRad_ne_zero k)
  have hsub := (hasDerivAt_const k (-1 : ℝ)).fun_sub hdiv
  have hval :
      0 - (1 / 2 * ceRad k - 1 / 2 * (k - 1 / 5) * ((k - 1 / 5) / ceRad k)) / ceRad k ^ 2 =
        ceSpeed'' k := by
    dsimp only [ceSpeed'']
    have hne := ceRad_ne_zero k
    have hsq := ceRad_sq k
    field_simp [hne]
    nlinarith [hsq]
  rw [hval] at hsub
  exact hsub

private theorem ceSpeed''_hasDerivAt (k : ℝ) : HasDerivAt ceSpeed'' (ceSpeed''' k) k := by
  have hden : HasDerivAt (fun x ↦ ceRad x ^ 3)
      (3 * ceRad k ^ 2 * ((k - 1 / 5) / ceRad k)) k := by
    simpa [Nat.cast_ofNat] using (ceRad_hasDerivAt k).fun_pow 3
  have hdiv := (hasDerivAt_const k (-(1 / 2 : ℝ) * (3 / 200 : ℝ) ^ 2)).fun_div hden
    (pow_ne_zero 3 (ceRad_ne_zero k))
  have hval :
      (0 * ceRad k ^ 3 -
          -(1 / 2 : ℝ) * (3 / 200 : ℝ) ^ 2 * (3 * ceRad k ^ 2 * ((k - 1 / 5) / ceRad k))) /
        (ceRad k ^ 3) ^ 2 = ceSpeed''' k := by
    dsimp only [ceSpeed''']
    have hne := ceRad_ne_zero k
    field_simp [hne]
    ring
  rw [hval] at hdiv
  exact hdiv

private theorem ceFlux_hasDerivAt (k : ℝ) : HasDerivAt ceFlux (ceFlux' k) k := by
  have h := (hasDerivAt_id' k).fun_mul (ceSpeed_hasDerivAt k)
  have hval : 1 * ceSpeed k + k * ceSpeed' k = ceFlux' k := by dsimp only [ceFlux']; ring
  rw [hval] at h
  exact h

private theorem ceFlux'_hasDerivAt (k : ℝ) : HasDerivAt ceFlux' (ceFlux'' k) k := by
  have h := (ceSpeed_hasDerivAt k).fun_add ((hasDerivAt_id' k).fun_mul (ceSpeed'_hasDerivAt k))
  have hval : ceSpeed' k + (1 * ceSpeed' k + k * ceSpeed'' k) = ceFlux'' k := by
    dsimp only [ceFlux'']; ring
  rw [hval] at h
  exact h

private theorem ceFlux''_hasDerivAt (k : ℝ) : HasDerivAt ceFlux'' (ceFlux''' k) k := by
  have h := ((ceSpeed'_hasDerivAt k).const_mul 2).fun_add
    ((hasDerivAt_id' k).fun_mul (ceSpeed''_hasDerivAt k))
  have hval : 2 * ceSpeed'' k + (1 * ceSpeed'' k + k * ceSpeed''' k) = ceFlux''' k := by
    dsimp only [ceFlux''']; ring
  rw [hval] at h
  exact h

private theorem ceRad_contDiff : ContDiff ℝ (⊤ : ℕ∞) ceRad := by
  refine contDiff_iff_contDiffAt.mpr fun k ↦ ?_
  have hpoly : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (x - 1 / 5) ^ 2 + (3 / 200) ^ 2) k :=
    (((contDiffAt_id.sub contDiffAt_const).pow 2).add contDiffAt_const)
  exact (Real.contDiffAt_sqrt (by positivity)).comp k hpoly

private theorem ceSpeed_contDiff : ContDiff ℝ (⊤ : ℕ∞) ceSpeed := by
  unfold ceSpeed
  exact (contDiff_const.sub contDiff_id).sub
    (contDiff_const.mul (ceRad_contDiff.sub contDiff_const))

private theorem ceFlux_contDiff : ContDiff ℝ (⊤ : ℕ∞) ceFlux :=
  contDiff_id.mul ceSpeed_contDiff

private theorem ceSpeed'_le_neg_half (k : ℝ) : ceSpeed' k ≤ -(1 / 2 : ℝ) := by
  dsimp only [ceSpeed']
  have hr : 0 < ceRad k := ceRad_pos k
  have hsq : (k - 1 / 5) ^ 2 ≤ ceRad k ^ 2 := by
    rw [ceRad_sq]
    linarith [sq_nonneg (3 / 200 : ℝ)]
  have habs : -(ceRad k) ≤ k - 1 / 5 := by nlinarith [hr]
  have hdiv : -(1 : ℝ) ≤ (k - 1 / 5) / ceRad k := by
    rw [le_div_iff₀ hr]
    linarith
  rw [mul_div_assoc]
  linarith

private theorem ceSpeed''_neg (k : ℝ) : ceSpeed'' k < 0 := by
  dsimp only [ceSpeed'']
  have hnum : -(1 / 2 : ℝ) * (3 / 200 : ℝ) ^ 2 < 0 := by norm_num
  have hden : 0 < ceRad k ^ 3 := pow_pos (ceRad_pos k) 3
  exact div_neg_of_neg_of_pos hnum hden

private theorem ceFlux''_neg {k : ℝ} (hk : 0 ≤ k) : ceFlux'' k < 0 := by
  dsimp only [ceFlux'']
  nlinarith [ceSpeed'_le_neg_half k, ceSpeed''_neg k]

private theorem ceFlux_isConcaveTrafficFlux : TrafficNetwork.IsConcaveTrafficFlux 1 ceFlux := by
  rw [TrafficNetwork.isConcaveTrafficFlux_iff]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · have hcont' : Continuous ceFlux' :=
      continuous_iff_continuousAt.mpr fun x ↦ (ceFlux'_hasDerivAt x).continuousAt
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont'.continuousOn
    refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ (ceFlux_hasDerivAt x).differentiableAt) ?_ (convex_Icc 0 1)
    intro x hx
    rw [(ceFlux_hasDerivAt x).deriv]
    have hnorm : ‖ceFlux' x‖ ≤ max C 0 := le_trans (hC x hx) (le_max_left _ _)
    exact_mod_cast hnorm
  · refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun x ↦ (ceFlux_hasDerivAt x).continuousAt).continuousOn ?_
    intro x hx
    have hx0 : 0 ≤ x := (interior_subset hx).1
    change deriv (deriv ceFlux) x < 0
    have hd : deriv ceFlux = ceFlux' := funext fun y ↦ (ceFlux_hasDerivAt y).deriv
    rw [hd, (ceFlux'_hasDerivAt x).deriv]
    exact ceFlux''_neg hx0
  · simp [ceFlux]
  · simp [ceFlux, ceSpeed]

/-- Explicit smooth (`C^∞`) concave fundamental diagram on `[0, 1]` satisfying the aggressive
driving condition `v''(k) ≤ 0` on `(0, k_crit)` whose third derivative is positive and whose
characteristic cumulative flux change is non-convex on the uncongested branch. -/
def counterexampleDiagram : FundamentalDiagramData where
  kj := 1
  q := ceFlux
  hk := isConcaveDiagramFlux_of_isConcaveTrafficFlux ceFlux_isConcaveTrafficFlux
  l := 1
  hl := by norm_num
  qbn := 1 / 8
  hqbn := by norm_num

/-- `counterexampleDiagram` satisfies `IsAggressiveDriving` (`v''(k) ≤ 0` on `(0, k_crit)`). -/
theorem counterexampleDiagram_isAggressiveDriving :
    IsAggressiveDriving counterexampleDiagram := by
  have heq : ∀ k ∈ Set.Ioo (0 : ℝ) counterexampleDiagram.kCrit,
      counterexampleDiagram.avgSpeed k = ceSpeed k := by
    intro k hk
    have hne : k ≠ 0 := ne_of_gt hk.1
    change ceFlux k / k = ceSpeed k
    dsimp only [ceFlux]
    field_simp [hne]
  refine ⟨?_, ?_⟩
  · exact (ceSpeed_contDiff.of_le (by norm_num)).contDiffOn.congr heq
  · intro k hk
    have hev : counterexampleDiagram.avgSpeed =ᶠ[𝓝 k] ceSpeed :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hk) heq
    rw [hev.iteratedDeriv_eq 2]
    have h1 : deriv ceSpeed = ceSpeed' := funext fun y ↦ (ceSpeed_hasDerivAt y).deriv
    have h2 : deriv ceSpeed' = ceSpeed'' := funext fun y ↦ (ceSpeed'_hasDerivAt y).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]
    exact (ceSpeed''_neg k).le

private theorem ceRad_one_bounds : (4 / 5 : ℝ) ≤ ceRad 1 ∧ ceRad 1 ≤ 81 / 100 := by
  dsimp only [ceRad]
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by norm_num⟩

private theorem ceRad_k0 : ceRad (11 / 50 : ℝ) = 1 / 40 := by
  dsimp only [ceRad]
  have h : ((11 / 50 : ℝ) - 1 / 5) ^ 2 + (3 / 200) ^ 2 = (1 / 40) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

private theorem ceFlux'_k0_pos : 0 < ceFlux' (11 / 50 : ℝ) := by
  have hr1 := ceRad_one_bounds.1
  have hr0 := ceRad_k0
  dsimp only [ceFlux', ceSpeed, ceSpeed']
  rw [hr0]
  linarith

private theorem ceFlux'_strictAntiOn : StrictAntiOn ceFlux' (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun x ↦ (ceFlux'_hasDerivAt x).continuousAt).continuousOn ?_
  intro x hx
  rw [(ceFlux'_hasDerivAt x).deriv]
  exact ceFlux''_neg (interior_subset hx).1

private theorem ceFlux'_kCrit_eq_zero : ceFlux' counterexampleDiagram.kCrit = 0 := by
  have hkc_mem : counterexampleDiagram.kCrit ∈ Set.Ioo (0 : ℝ) 1 :=
    counterexampleDiagram.kCrit_mem_Ioo
  have hkc_max : IsLocalMax ceFlux counterexampleDiagram.kCrit :=
    (counterexampleDiagram.isMaxOn_kCrit).isLocalMax
      (Icc_mem_nhds hkc_mem.1 hkc_mem.2)
  rw [← (ceFlux_hasDerivAt counterexampleDiagram.kCrit).deriv]
  exact hkc_max.deriv_eq_zero

private theorem ceFlux_k0_mem_Ioo_kCrit :
    (11 / 50 : ℝ) ∈ Set.Ioo 0 counterexampleDiagram.kCrit := by
  refine ⟨by norm_num, ?_⟩
  have hkc_mem : counterexampleDiagram.kCrit ∈ Set.Ioo (0 : ℝ) 1 :=
    counterexampleDiagram.kCrit_mem_Ioo
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with heq | hlt
  · linarith [heq ▸ ceFlux'_kCrit_eq_zero, ceFlux'_k0_pos]
  · have hlt' := ceFlux'_strictAntiOn ⟨hkc_mem.1.le, hkc_mem.2.le⟩ ⟨by norm_num, by norm_num⟩ hlt
    linarith [ceFlux'_k0_pos, ceFlux'_kCrit_eq_zero]

private theorem ceFlux'_pos_on_freeFlow {k : ℝ}
    (hk : k ∈ Set.Ioo 0 counterexampleDiagram.kCrit) : 0 < ceFlux' k := by
  have hkc_mem : counterexampleDiagram.kCrit ∈ Set.Ioo (0 : ℝ) 1 :=
    counterexampleDiagram.kCrit_mem_Ioo
  have hlt := ceFlux'_strictAntiOn ⟨hk.1.le, le_trans hk.2.le hkc_mem.2.le⟩
    ⟨hkc_mem.1.le, hkc_mem.2.le⟩ hk.2
  linarith [ceFlux'_kCrit_eq_zero]

private theorem counterexample_freeFlowDensity_mem_Ioo {q : ℝ}
    (hq : q ∈ Set.Ioo 0 counterexampleDiagram.qMax) :
    counterexampleDiagram.freeFlowDensity q ∈ Set.Ioo 0 counterexampleDiagram.kCrit := by
  have hq_icc : q ∈ Set.Icc 0 counterexampleDiagram.qMax := ⟨hq.1.le, hq.2.le⟩
  have hk_icc : counterexampleDiagram.freeFlowDensity q ∈
      Set.Icc 0 counterexampleDiagram.kCrit :=
    counterexampleDiagram.freeFlowDensity_mem_Icc hq_icc
  have hqk : ceFlux (counterexampleDiagram.freeFlowDensity q) = q :=
    counterexampleDiagram.apply_freeFlowDensity hq_icc
  refine ⟨lt_of_le_of_ne hk_icc.1 ?_, lt_of_le_of_ne hk_icc.2 ?_⟩
  · intro h0
    have : q = 0 := by rw [← hqk, ← h0]; exact counterexampleDiagram.hk.map_zero
    linarith [hq.1]
  · intro hmax
    have : q = counterexampleDiagram.qMax := by rw [← hqk, hmax]; rfl
    linarith [hq.2]

private theorem counterexample_freeFlowDensity_hasDerivAt {q : ℝ}
    (hq : q ∈ Set.Ioo 0 counterexampleDiagram.qMax) :
    HasDerivAt counterexampleDiagram.freeFlowDensity
      (1 / ceFlux' (counterexampleDiagram.freeFlowDensity q)) q := by
  have hk_ioo := counterexample_freeFlowDensity_mem_Ioo hq
  have hqk : ceFlux (counterexampleDiagram.freeFlowDensity q) = q :=
    counterexampleDiagram.apply_freeFlowDensity ⟨hq.1.le, hq.2.le⟩
  have hstrict : HasStrictDerivAt ceFlux (ceFlux' (counterexampleDiagram.freeFlowDensity q))
      (counterexampleDiagram.freeFlowDensity q) :=
    (ceFlux_contDiff.contDiffAt (x := counterexampleDiagram.freeFlowDensity q)).hasStrictDerivAt
      (ceFlux_hasDerivAt _) (by simp)
  have hne : ceFlux' (counterexampleDiagram.freeFlowDensity q) ≠ 0 :=
    ne_of_gt (ceFlux'_pos_on_freeFlow hk_ioo)
  have hloc := hstrict.to_localInverse hne
  have hev : ∀ᶠ y in 𝓝 (ceFlux (counterexampleDiagram.freeFlowDensity q)),
      counterexampleDiagram.freeFlowDensity y =
        hstrict.localInverse ceFlux (ceFlux' (counterexampleDiagram.freeFlowDensity q))
          (counterexampleDiagram.freeFlowDensity q) hne y := by
    refine HasStrictFDerivAt.localInverse_unique
      (hf := hstrict.hasStrictFDerivAt_equiv hne) ?_
    exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hk_ioo) fun x hx ↦
      counterexampleDiagram.freeFlowDensity_apply ⟨hx.1.le, hx.2.le⟩
  rw [hqk] at hloc hev
  simpa only [one_div] using (hloc.hasDerivAt.congr_of_eventuallyEq hev)

private theorem ceFlux_k0_thirdDeriv_pos : 0 < iteratedDeriv 3 ceFlux (11 / 50 : ℝ) := by
  have h1 : deriv ceFlux = ceFlux' := funext fun y ↦ (ceFlux_hasDerivAt y).deriv
  have h2 : deriv ceFlux' = ceFlux'' := funext fun y ↦ (ceFlux'_hasDerivAt y).deriv
  have h3 : deriv ceFlux'' = ceFlux''' := funext fun y ↦ (ceFlux''_hasDerivAt y).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h2, h3]
  dsimp only [ceFlux''', ceSpeed'', ceSpeed''']
  rw [ceRad_k0]
  norm_num

private theorem ceFlux_k0_secondDeriv_num_pos :
    0 < ceFlux' (11 / 50 : ℝ) ^ 2 * ceFlux'' (11 / 50 : ℝ) +
      ceFlux (11 / 50 : ℝ) * ceFlux' (11 / 50 : ℝ) * ceFlux''' (11 / 50 : ℝ) -
      3 * ceFlux (11 / 50 : ℝ) * ceFlux'' (11 / 50 : ℝ) ^ 2 := by
  have hr1_lo := ceRad_one_bounds.1
  have hr1_hi := ceRad_one_bounds.2
  have hr0 := ceRad_k0
  dsimp only [ceFlux, ceFlux', ceFlux'', ceFlux''', ceSpeed, ceSpeed', ceSpeed'', ceSpeed''']
  rw [hr0]
  set r1 := ceRad 1
  nlinarith

private theorem ceFlux_k0_q0_mem_Ioo :
    counterexampleDiagram.q (11 / 50 : ℝ) ∈ Set.Ioo 0 counterexampleDiagram.qMax := by
  have hk0_mem := ceFlux_k0_mem_Ioo_kCrit
  refine ⟨?_, ?_⟩
  · have h0 := counterexampleDiagram.strictMonoOn_freeFlow
      ⟨le_refl 0, counterexampleDiagram.kCrit_mem_Ioo.1.le⟩
      ⟨hk0_mem.1.le, hk0_mem.2.le⟩ hk0_mem.1
    simpa [counterexampleDiagram.hk.map_zero] using h0
  · exact counterexampleDiagram.strictMonoOn_freeFlow ⟨hk0_mem.1.le, hk0_mem.2.le⟩
      ⟨counterexampleDiagram.kCrit_mem_Ioo.1.le, le_refl _⟩ hk0_mem.2

private theorem counterexample_charFluxChange_hasSecondDerivAt_k0 :
    HasDerivAt
      (deriv (charFluxChangeInv counterexampleDiagram.freeFlowDensity
        (deriv counterexampleDiagram.freeFlowDensity)))
      (-(ceFlux' (11 / 50 : ℝ) ^ 2 * ceFlux'' (11 / 50 : ℝ) +
            ceFlux (11 / 50 : ℝ) * ceFlux' (11 / 50 : ℝ) * ceFlux''' (11 / 50 : ℝ) -
          3 * ceFlux (11 / 50 : ℝ) * ceFlux'' (11 / 50 : ℝ) ^ 2) /
        ceFlux' (11 / 50 : ℝ) ^ 5)
      (counterexampleDiagram.q (11 / 50 : ℝ)) := by
  have hk0_mem := ceFlux_k0_mem_Ioo_kCrit
  have hq0_mem := ceFlux_k0_q0_mem_Ioo
  have hinv_k0 : counterexampleDiagram.freeFlowDensity (counterexampleDiagram.q (11 / 50 : ℝ)) =
      11 / 50 :=
    counterexampleDiagram.freeFlowDensity_apply ⟨hk0_mem.1.le, hk0_mem.2.le⟩
  have hmem : Set.Ioo 0 counterexampleDiagram.qMax ∈ 𝓝 (counterexampleDiagram.q (11 / 50 : ℝ)) :=
    isOpen_Ioo.mem_nhds hq0_mem
  have hsec := lemma_3_3_charFluxChange_secondDeriv
    (Q' := ceFlux') (Q'' := ceFlux'') (Q''' := ceFlux''')
    (k := counterexampleDiagram.freeFlowDensity)
    (k' := deriv counterexampleDiagram.freeFlowDensity)
    (q := counterexampleDiagram.q (11 / 50 : ℝ))
    (Filter.eventually_of_mem hmem fun y hy ↦ by
      have hd := counterexample_freeFlowDensity_hasDerivAt hy
      exact hd.congr_deriv hd.deriv.symm)
    (Filter.eventually_of_mem hmem fun y hy ↦
      (counterexample_freeFlowDensity_hasDerivAt hy).deriv)
    (Filter.eventually_of_mem hmem fun y _ ↦
      ceFlux'_hasDerivAt (counterexampleDiagram.freeFlowDensity y))
    (ceFlux''_hasDerivAt (counterexampleDiagram.freeFlowDensity
      (counterexampleDiagram.q (11 / 50 : ℝ))))
    (by rw [hinv_k0]; exact ne_of_gt ceFlux'_k0_pos)
  rw [hinv_k0] at hsec
  exact hsec

/-- Formal refutation showing that aggressive driving (`v''(k) ≤ 0` on `(0, k_crit)`) on a smooth
(`C^∞`) concave fundamental diagram implies neither `Q'''(k) ≤ 0` nor convexity of the
characteristic cumulative flux change `q ↦ q k'(q) - k(q)` on `(0, q_max)`. There exists a smooth
concave fundamental diagram `D` with `IsAggressiveDriving D` and an interior density
`k₀ ∈ (0, D.kCrit)` such that:
1. `0 < iteratedDeriv 3 D.q k₀`,
2. `iteratedDeriv 2 (charFluxChangeInv D.freeFlowDensity (deriv D.freeFlowDensity)) (D.q k₀) < 0`,
3. `charFluxChangeInv D.freeFlowDensity (deriv D.freeFlowDensity)` is not convex on `(0,
  D.qMax)`. -/
theorem refutation_l204_and_lemma_3_3_convexity :
    ∃ (D : FundamentalDiagramData) (k₀ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) D.q ∧
      IsAggressiveDriving D ∧
      k₀ ∈ Set.Ioo 0 D.kCrit ∧
      0 < iteratedDeriv 3 D.q k₀ ∧
      iteratedDeriv 2
        (charFluxChangeInv D.freeFlowDensity (deriv D.freeFlowDensity)) (D.q k₀) < 0 ∧
      ¬ ConvexOn ℝ (Set.Ioo 0 D.qMax)
        (charFluxChangeInv D.freeFlowDensity (deriv D.freeFlowDensity)) := by
  have hneg :
      -(ceFlux' (11 / 50 : ℝ) ^ 2 * ceFlux'' (11 / 50 : ℝ) +
            ceFlux (11 / 50 : ℝ) * ceFlux' (11 / 50 : ℝ) * ceFlux''' (11 / 50 : ℝ) -
          3 * ceFlux (11 / 50 : ℝ) * ceFlux'' (11 / 50 : ℝ) ^ 2) /
        ceFlux' (11 / 50 : ℝ) ^ 5 < 0 := by
    have hden : 0 < ceFlux' (11 / 50 : ℝ) ^ 5 := pow_pos ceFlux'_k0_pos 5
    have hnum : -(ceFlux' (11 / 50 : ℝ) ^ 2 * ceFlux'' (11 / 50 : ℝ) +
        ceFlux (11 / 50 : ℝ) * ceFlux' (11 / 50 : ℝ) * ceFlux''' (11 / 50 : ℝ) -
        3 * ceFlux (11 / 50 : ℝ) * ceFlux'' (11 / 50 : ℝ) ^ 2) < 0 := by
      linarith [ceFlux_k0_secondDeriv_num_pos]
    exact div_neg_of_neg_of_pos hnum hden
  refine ⟨counterexampleDiagram, 11 / 50, ceFlux_contDiff,
    counterexampleDiagram_isAggressiveDriving, ceFlux_k0_mem_Ioo_kCrit,
    ceFlux_k0_thirdDeriv_pos, ?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one,
      counterexample_charFluxChange_hasSecondDerivAt_k0.deriv]
    exact hneg
  · intro hconv
    let F := charFluxChangeInv counterexampleDiagram.freeFlowDensity
      (deriv counterexampleDiagram.freeFlowDensity)
    have hdiff : ∀ q ∈ Set.Ioo 0 counterexampleDiagram.qMax, DifferentiableAt ℝ F q := by
      intro q hq
      have hmem : Set.Ioo 0 counterexampleDiagram.qMax ∈ 𝓝 q := isOpen_Ioo.mem_nhds hq
      have hkd := counterexample_freeFlowDensity_hasDerivAt hq
      have hk_ioo := counterexample_freeFlowDensity_mem_Ioo hq
      have hk'd : HasDerivAt (deriv counterexampleDiagram.freeFlowDensity)
          (-ceFlux'' (counterexampleDiagram.freeFlowDensity q) /
            ceFlux' (counterexampleDiagram.freeFlowDensity q) ^ 3) q :=
        (hasDerivAt_inv_comp_deriv (hkd.congr_deriv hkd.deriv.symm) hkd.deriv
          (ceFlux'_hasDerivAt (counterexampleDiagram.freeFlowDensity q))
          (ne_of_gt (ceFlux'_pos_on_freeFlow hk_ioo))).congr_of_eventuallyEq
          (Filter.eventually_of_mem hmem fun y hy ↦
            (counterexample_freeFlowDensity_hasDerivAt hy).deriv)
      exact (lemma_3_3_charFluxChange_hasDerivAt (hkd.congr_deriv hkd.deriv.symm)
        hk'd).differentiableAt
    have hmono : MonotoneOn (deriv F) (Set.Ioo 0 counterexampleDiagram.qMax) :=
      hconv.monotoneOn_deriv hdiff
    have hq0_mem := ceFlux_k0_q0_mem_Ioo
    have hmem : Set.Ioo 0 counterexampleDiagram.qMax ∈
        𝓝 (counterexampleDiagram.q (11 / 50 : ℝ)) := isOpen_Ioo.mem_nhds hq0_mem
    have hsec := counterexample_charFluxChange_hasSecondDerivAt_k0
    have hnonneg : 0 ≤ deriv (deriv F) (counterexampleDiagram.q (11 / 50 : ℝ)) := by
      have hge : ∀ᶠ y in 𝓝[>] (counterexampleDiagram.q (11 / 50 : ℝ)),
          0 ≤ slope (deriv F) (counterexampleDiagram.q (11 / 50 : ℝ)) y := by
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with y hy hygt
        rw [slope_def_field]
        have hsub_pos : 0 < y - counterexampleDiagram.q (11 / 50 : ℝ) := sub_pos.mpr hygt
        have hnum_nonneg : 0 ≤ deriv F y - deriv F (counterexampleDiagram.q (11 / 50 : ℝ)) :=
          sub_nonneg.mpr (hmono hq0_mem hy hygt.le)
        exact div_nonneg hnum_nonneg hsub_pos.le
      have htend : Tendsto (slope (deriv F) (counterexampleDiagram.q (11 / 50 : ℝ)))
          (𝓝[>] (counterexampleDiagram.q (11 / 50 : ℝ)))
          (𝓝 (deriv (deriv F) (counterexampleDiagram.q (11 / 50 : ℝ)))) := by
        have hwd := hsec.hasDerivWithinAt (s := Set.Ioi (counterexampleDiagram.q (11 / 50 : ℝ)))
        rw [hasDerivWithinAt_iff_tendsto_slope, ← hsec.deriv,
          Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl)] at hwd
        exact hwd
      exact ge_of_tendsto htend hge
    have hval : deriv (deriv F) (counterexampleDiagram.q (11 / 50 : ℝ)) < 0 := by
      rw [hsec.deriv]
      exact hneg
    linarith

end

end

end Papers.arxiv_2502_17359
