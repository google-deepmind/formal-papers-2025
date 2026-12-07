module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campos Venuti, Jovan Odavić,
   Alioscia Hamma, "Integrability and Chaos via fractal analysis of Spectral Form Factors:
   Gaussian approximations and exact results", arXiv:2505.05199 (v3),
   https://arxiv.org/abs/2505.05199v3, DOI: https://doi.org/10.1103/5xw1-x4kh. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05199.Defs
public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Probability.Density

import Papers.arxiv_2505_05199.KroneckerWeyl
import Papers.arxiv_2505_05199.GaussianCLT
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Appendix B: Exact Finite-`n` Bessel CDF and PDF Formulas

Formalizes the Appendix B exact finite-`n` Kluyver–Bessel cumulative distribution and density
formulas (`SFF_v5.tex`, lines 1020–1032) for the squared modulus `|Z_n|²` of the unrescaled
planar walk `Z_n(t) = ∑_{j=1}^n d_j e^{-i t E_j}` under standard Lean axioms:

- **Bessel `O(x^{-1/2})` decay**: Liouville Lyapunov energy `besselEnergy` for `√x J_0(x)`,
  monotonicity on `[1, ∞)`, and explicit `O(|x|^{-1/2})` bounds for both `J_0` and `J_1`.
- **Lebesgue integrability and zero-sphere measure**: `IntegrableOn` on `(0, ∞)` for the
  Kluyver CDF integrand (`≥ 2` nonzero weights) and locally uniform `IntegrableOn` for the PDF
  integrand (`≥ 4` nonzero weights), plus zero measure on every circle `Metric.sphere 0 r`
  (`≥ 2` nonzero weights).
- **Exact finite-`n` CDF and PDF**: Gaussian-mollified Hankel formula establishing
  `P(|Z_n|² < r²) = kluyverBesselCDF d r`, time-window convergence along `ℚ`-linearly independent
  spectra, and `map (‖·‖ ^ 2) = volume.withDensity (ofReal ∘ kluyverBesselPDF d)`.
- **Source erratum and regime sharpness**: counterexample witnessing the `SFF_v5.tex:1029` printed
  variable discrepancy (`P_{|Z_n|^2}(r)` vs RHS `√s` when `s = r²`) and proof that `n = 1`
  (`d = ![1]`) pushes forward to `Measure.dirac 1` and has no Lebesgue density.

## Source correspondence

- `SFF_v5.tex` Appendix B (lines 1020–1032).

## Formalization Notes

- `SFF_v5.tex:1029` writes `P_{|Z_n|^2}(r)` on the LHS while evaluating the RHS Hankel integral at
  `√s` after substituting `s = r²` (`SFF_v5.tex:1026`). Witnessed by
  `counterexample_appendix_B_pdf_variable`.
-/

public section

namespace Papers.arxiv_2505_05199

open scoped BigOperators NNReal ContDiff RealInnerProductSpace
open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Bessel `O(|x|^{-1/2})` decay via Liouville Lyapunov energy -/

/-- Liouville Lyapunov energy `besselEnergy x = (u'(x))² + (1 + 1 / (4x²)) u(x)²` for
`u(x) = √x J_0(x)` on `(0, ∞)`. -/
@[expose] noncomputable def besselEnergy (x : ℝ) : ℝ :=
  (deriv (fun y : ℝ ↦ Real.sqrt y * Real.besselJ 0 y) x) ^ 2 +
    (1 + 1 / (4 * x ^ 2)) * (Real.sqrt x * Real.besselJ 0 x) ^ 2

/-- Definitional unfolding lemma for `besselEnergy`. -/
lemma besselEnergy_def (x : ℝ) :
    besselEnergy x = (deriv (fun y : ℝ ↦ Real.sqrt y * Real.besselJ 0 y) x) ^ 2 +
      (1 + 1 / (4 * x ^ 2)) * (Real.sqrt x * Real.besselJ 0 x) ^ 2 := rfl

private lemma hasDerivAt_besselEnergy {x : ℝ} (hx : 0 < x) :
    HasDerivAt besselEnergy
      (-(1 / (2 * x ^ 3)) * (Real.sqrt x * Real.besselJ 0 x) ^ 2) x := by
  let u : ℝ → ℝ := fun y ↦ Real.sqrt y * Real.besselJ 0 y
  have hu_diff : DifferentiableAt ℝ u x :=
    (Real.contDiffOn_sqrt_mul_besselJ_zero.contDiffAt
      (Ioi_mem_nhds hx)).differentiableAt (by simp)
  have hdu_cd : ContDiffOn ℝ ∞ (deriv u) (Set.Ioi 0) :=
    Real.contDiffOn_sqrt_mul_besselJ_zero.deriv_of_isOpen isOpen_Ioi (by simp)
  have hdu_diff : DifferentiableAt ℝ (deriv u) x :=
    (hdu_cd.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)
  have hd1 : HasDerivAt (fun y : ℝ ↦ (deriv u y) ^ 2)
      (2 * deriv u x * deriv (deriv u) x) x := by
    convert hdu_diff.hasDerivAt.pow 2 using 1; ring
  have hd2 : HasDerivAt (fun y : ℝ ↦ 1 + 1 / (4 * y ^ 2)) (-(1 / (2 * x ^ 3))) x := by
    have hpow : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 2) (8 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (4 : ℝ) using 1; ring
    refine ((hpow.inv (by positivity)).const_add 1).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [one_div]) |>.congr_deriv ?_
    field_simp [hx.ne']; ring
  have hd3 : HasDerivAt (fun y : ℝ ↦ (u y) ^ 2) (2 * u x * deriv u x) x := by
    convert hu_diff.hasDerivAt.pow 2 using 1; ring
  refine (hd1.add (hd2.mul hd3)).congr_deriv ?_
  have hode := Real.sqrt_mul_besselJ_zero_liouville_ode hx
  have hd2_eq : deriv (deriv u) x = iteratedDeriv 2 u x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  change 2 * deriv u x * deriv (deriv u) x +
      (-(1 / (2 * x ^ 3)) * (u x) ^ 2 + (1 + 1 / (4 * x ^ 2)) * (2 * u x * deriv u x)) =
      -(1 / (2 * x ^ 3)) * (u x) ^ 2
  dsimp only [u]; rw [hd2_eq]; linear_combination 2 * deriv u x * hode

/-- On `(0, ∞)`, the Liouville Lyapunov energy has derivative `-(1 / (2x³)) (√x J_0(x))²`. -/
theorem deriv_besselEnergy {x : ℝ} (hx : 0 < x) :
    deriv besselEnergy x = -(1 / (2 * x ^ 3)) * (Real.sqrt x * Real.besselJ 0 x) ^ 2 :=
  (hasDerivAt_besselEnergy hx).deriv

private lemma deriv_besselEnergy_nonpos {x : ℝ} (hx : 0 < x) : deriv besselEnergy x ≤ 0 :=
  (deriv_besselEnergy hx).symm ▸
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

/-- `besselEnergy` is antitone on `(0, ∞)`. -/
theorem antitoneOn_besselEnergy_Ioi : AntitoneOn besselEnergy (Set.Ioi 0) :=
  antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_besselEnergy hx).continuousAt.continuousWithinAt)
    (fun _ hx ↦
      (hasDerivAt_besselEnergy (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun _ hx ↦ deriv_besselEnergy_nonpos (interior_subset hx))

/-- `besselEnergy` is antitone on `[1, ∞)`. -/
theorem antitoneOn_besselEnergy : AntitoneOn besselEnergy (Set.Ici 1) :=
  antitoneOn_besselEnergy_Ioi.mono (fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx)

/-- `O(|x|^{-1/2})` decay of `J_0(x)` on `{x : ℝ | 1 ≤ |x|}`. -/
theorem abs_besselJ_zero_le_div_sqrt {x : ℝ} (hx : 1 ≤ |x|) :
    |Real.besselJ 0 x| ≤ Real.sqrt (besselEnergy 1) / Real.sqrt |x| := by
  suffices hpos : ∀ y : ℝ,
      1 ≤ y → |Real.besselJ 0 y| ≤ Real.sqrt (besselEnergy 1) / Real.sqrt y by
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx ⊢; exact hpos x hx
    · rw [abs_of_nonpos hx0] at hx ⊢; rw [← Real.even_besselJ_zero x]; exact hpos (-x) hx
  intro y hy
  have hle := antitoneOn_besselEnergy (Set.mem_Ici.mpr le_rfl) hy hy
  have h1 : (Real.sqrt y * Real.besselJ 0 y) ^ 2 ≤
      (1 + 1 / (4 * y ^ 2)) * (Real.sqrt y * Real.besselJ 0 y) ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity))
  have hsq := Real.sqrt_le_sqrt (h1.trans ((le_add_of_nonneg_left (sq_nonneg _)).trans hle))
  rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg y)] at hsq
  exact (le_div_iff₀' (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hy))).mpr hsq

/-- `O(|x|^{-1/2})` decay of `J_1(x)` on `{x : ℝ | 1 ≤ |x|}`. -/
theorem abs_besselJ_one_le_div_sqrt {x : ℝ} (hx : 1 ≤ |x|) :
    |Real.besselJ 1 x| ≤ (Real.sqrt (besselEnergy 1) + 1 / 2) / Real.sqrt |x| := by
  suffices hpos : ∀ y : ℝ, 1 ≤ y →
      |Real.besselJ 1 y| ≤ (Real.sqrt (besselEnergy 1) + 1 / 2) / Real.sqrt y by
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx ⊢; exact hpos x hx
    · rw [abs_of_nonpos hx0] at hx ⊢
      rw [← abs_neg (Real.besselJ 1 x), ← Real.odd_besselJ_one x]; exact hpos (-x) hx
  intro y hy
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hle := antitoneOn_besselEnergy (Set.mem_Ici.mpr le_rfl) hy hy
  let u : ℝ → ℝ := fun z ↦ Real.sqrt z * Real.besselJ 0 z
  have hd_abs : |deriv u y| ≤ Real.sqrt (besselEnergy 1) := by
    have hnn : 0 ≤ (1 + 1 / (4 * y ^ 2)) * (u y) ^ 2 := by positivity
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt ((le_add_of_nonneg_right hnn).trans hle)
  have hderiv := ((Real.hasDerivAt_sqrt hy0.ne').mul (Real.hasDerivAt_besselJ_zero y)).deriv
  have hrel : Real.sqrt y * Real.besselJ 1 y =
      1 / (2 * Real.sqrt y) * Real.besselJ 0 y - deriv u y := by
    change deriv u y = _ at hderiv; linarith
  have habs_j0 : |Real.besselJ 0 y| ≤ 1 := by simpa using Real.abs_besselJ_natCast_le_one 0 y
  have hhalf : 1 / (2 * Real.sqrt y) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.one_le_sqrt.mpr hy]
  have habs : Real.sqrt y * |Real.besselJ 1 y| ≤ Real.sqrt (besselEnergy 1) + 1 / 2 := by
    rw [← abs_of_nonneg hsqrt_pos.le, ← abs_mul, hrel]
    calc
      |1 / (2 * Real.sqrt y) * Real.besselJ 0 y - deriv u y|
          ≤ 1 / (2 * Real.sqrt y) * |Real.besselJ 0 y| + |deriv u y| :=
            (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (by positivity)])
      _ ≤ (1 / 2) * 1 + Real.sqrt (besselEnergy 1) := by gcongr
      _ = Real.sqrt (besselEnergy 1) + 1 / 2 := by ring
  exact (le_div_iff₀' hsqrt_pos).mpr habs

private lemma abs_le_rpow_of_div_sqrt {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ x : ℝ, |f x| ≤ 1) (hdec : ∀ x : ℝ, 1 ≤ |x| → |f x| ≤ C / Real.sqrt |x|) (x : ℝ) :
    |f x| ≤ (Real.sqrt 2 * max 1 C) * (1 + |x|) ^ (-(1 / 2 : ℝ)) := by
  have h1x : 0 < 1 + |x| := by positivity
  rw [Real.rpow_neg h1x.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀ (Real.sqrt_pos.mpr h1x)]
  rcases le_or_gt 1 |x| with hx | hx
  · have hsqrt : Real.sqrt (1 + |x|) ≤ Real.sqrt 2 * Real.sqrt |x| := by
      rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt (by linarith)
    have hxpos : 0 < Real.sqrt |x| := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hx)
    calc
      |f x| * Real.sqrt (1 + |x|)
          ≤ (C / Real.sqrt |x|) * (Real.sqrt 2 * Real.sqrt |x|) :=
            mul_le_mul (hdec x hx) hsqrt (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt 2 * C := by field_simp [hxpos.ne']
      _ ≤ Real.sqrt 2 * max 1 C := by gcongr; exact le_max_right _ _
  · have hsqrt : Real.sqrt (1 + |x|) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
    exact (mul_le_mul (h1 x) hsqrt (Real.sqrt_nonneg _) zero_le_one).trans
      (by rw [one_mul]; exact le_mul_of_one_le_right (Real.sqrt_nonneg 2) (le_max_left 1 C))

private noncomputable def besselDecayConst₀ : ℝ :=
  Real.sqrt 2 * max 1 (Real.sqrt (besselEnergy 1))

private noncomputable def besselDecayConst₁ : ℝ :=
  Real.sqrt 2 * max 1 (Real.sqrt (besselEnergy 1) + 1 / 2)

private lemma besselDecayConst₀_nonneg : 0 ≤ besselDecayConst₀ :=
  mul_nonneg (Real.sqrt_nonneg _) (le_max_of_le_left zero_le_one)

private lemma besselDecayConst₁_nonneg : 0 ≤ besselDecayConst₁ :=
  mul_nonneg (Real.sqrt_nonneg _) (le_max_of_le_left zero_le_one)

private lemma abs_besselJ_zero_le_rpow (x : ℝ) :
    |Real.besselJ 0 x| ≤ besselDecayConst₀ * (1 + |x|) ^ (-(1 / 2 : ℝ)) :=
  abs_le_rpow_of_div_sqrt (Real.sqrt_nonneg _)
    (fun y ↦ by simpa using Real.abs_besselJ_natCast_le_one 0 y)
    (fun _ hy ↦ abs_besselJ_zero_le_div_sqrt hy) x

private lemma abs_besselJ_one_le_rpow (x : ℝ) :
    |Real.besselJ 1 x| ≤ besselDecayConst₁ * (1 + |x|) ^ (-(1 / 2 : ℝ)) :=
  abs_le_rpow_of_div_sqrt (by positivity)
    (fun y ↦ by simpa using Real.abs_besselJ_natCast_le_one 1 y)
    (fun _ hy ↦ abs_besselJ_one_le_div_sqrt hy) x

private lemma rpow_neg_half_mul_le {a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) :
    (1 + a * ρ) ^ (-(1 / 2 : ℝ)) ≤
      (min 1 a) ^ (-(1 / 2 : ℝ)) * (ρ + 1) ^ (-(1 / 2 : ℝ)) := by
  have hm : 0 < min 1 a := lt_min zero_lt_one ha
  have hlow : min 1 a * (ρ + 1) ≤ 1 + a * ρ := by
    nlinarith [min_le_left (1 : ℝ) a, min_le_right (1 : ℝ) a]
  rw [← Real.mul_rpow hm.le (by linarith)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num)

/-! ### Kluyver–Bessel CDF/PDF definitions, Lebesgue integrability, and zero-sphere measure -/

/-- Exact finite-`n` Kluyver–Bessel cumulative distribution integral for `|Z_n|² < r²`. -/
@[expose] noncomputable def kluyverBesselCDF {n : ℕ} (d : Fin n → ℝ) (r : ℝ) : ℝ :=
  ∫ ρ in Set.Ioi (0 : ℝ),
    r * Real.besselJ 1 (r * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ)

/-- Definitional unfolding lemma for `kluyverBesselCDF`. -/
lemma kluyverBesselCDF_def {n : ℕ} (d : Fin n → ℝ) (r : ℝ) :
    kluyverBesselCDF d r = ∫ ρ in Set.Ioi (0 : ℝ),
      r * Real.besselJ 1 (r * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ) := rfl

/-- Exact finite-`n` Kluyver–Bessel density integral for `|Z_n|²` at `s > 0`. -/
@[expose] noncomputable def kluyverBesselPDF {n : ℕ} (d : Fin n → ℝ) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ρ in Set.Ioi (0 : ℝ),
    ρ * Real.besselJ 0 (Real.sqrt s * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ)

/-- Definitional unfolding lemma for `kluyverBesselPDF`. -/
lemma kluyverBesselPDF_def {n : ℕ} (d : Fin n → ℝ) (s : ℝ) :
    kluyverBesselPDF d s = (1 / 2 : ℝ) * ∫ ρ in Set.Ioi (0 : ℝ),
      ρ * Real.besselJ 0 (Real.sqrt s * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ) := rfl

private lemma abs_prod_besselJ_zero_le {n : ℕ} (d : Fin n → ℝ)
    {S : Finset (Fin n)} (hS : ∀ j ∈ S, d j ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    |∏ j : Fin n, Real.besselJ 0 (d j * ρ)| ≤
      (∏ j ∈ S, besselDecayConst₀ * (min 1 |d j|) ^ (-(1 / 2 : ℝ))) *
        (ρ + 1) ^ (-((S.card : ℝ) / 2)) := by
  classical
  have hS_bd : ∀ j ∈ S, |Real.besselJ 0 (d j * ρ)| ≤
      besselDecayConst₀ * (min 1 |d j|) ^ (-(1 / 2 : ℝ)) * (ρ + 1) ^ (-(1 / 2 : ℝ)) := by
    intro j hj
    have h0 := abs_besselJ_zero_le_rpow (d j * ρ)
    rw [abs_mul, abs_of_nonneg hρ] at h0; rw [mul_assoc]
    exact h0.trans (mul_le_mul_of_nonneg_left
      (rpow_neg_half_mul_le (abs_pos.mpr (hS j hj)) hρ) besselDecayConst₀_nonneg)
  calc
    |∏ j : Fin n, Real.besselJ 0 (d j * ρ)|
        = (∏ j ∈ S, |Real.besselJ 0 (d j * ρ)|) *
            (∏ j ∈ Finset.univ \ S, |Real.besselJ 0 (d j * ρ)|) := by
          rw [Finset.abs_prod, ← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
    _ ≤ (∏ j ∈ S, besselDecayConst₀ * (min 1 |d j|) ^ (-(1 / 2 : ℝ)) *
            (ρ + 1) ^ (-(1 / 2 : ℝ))) * 1 :=
          mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hS_bd)
            (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
              simpa using Real.abs_besselJ_natCast_le_one 0 (d j * ρ))
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg besselDecayConst₀_nonneg
              (by positivity)) (by positivity))
    _ = (∏ j ∈ S, besselDecayConst₀ * (min 1 |d j|) ^ (-(1 / 2 : ℝ))) *
          (ρ + 1) ^ (-((S.card : ℝ) / 2)) := by
          rw [mul_one, Finset.prod_mul_distrib, Finset.prod_const,
            ← Real.rpow_natCast ((ρ + 1) ^ (-(1 / 2 : ℝ))) S.card, ← Real.rpow_mul (by linarith)]
          congr 2; ring

private lemma integrableOn_one_add_rpow_neg_three_halves :
    IntegrableOn (fun ρ : ℝ ↦ (ρ + 1) ^ (-3 / 2 : ℝ)) (Set.Ioi 0) :=
  integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)

private lemma continuous_besselJ_zero : Continuous (Real.besselJ 0) := by
  simpa using Real.continuous_besselJ_natCast 0

private lemma continuous_besselJ_one : Continuous (Real.besselJ 1) := by
  simpa using Real.continuous_besselJ_natCast 1

private lemma continuous_prod_besselJ_zero {n : ℕ} (d : Fin n → ℝ) :
    Continuous (fun ρ : ℝ ↦ ∏ j : Fin n, Real.besselJ 0 (d j * ρ)) := by
  have hfac : ∀ j : Fin n, Continuous (fun ρ : ℝ ↦ Real.besselJ 0 (d j * ρ)) := fun j ↦
    continuous_besselJ_zero.comp (continuous_const.mul continuous_id)
  fun_prop

/-- Lebesgue integrability of the Kluyver CDF integrand on `(0, ∞)` whenever at least two weights
`d_j` are nonzero. -/
theorem integrableOn_kluyverBesselCDF {n : ℕ} (d : Fin n → ℝ)
    (hd : 2 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0).card) (r : ℝ) :
    IntegrableOn (fun ρ : ℝ ↦
      r * Real.besselJ 1 (r * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ)) (Set.Ioi 0) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hd
  have hS : ∀ j ∈ S, d j ≠ 0 := fun j hj ↦ (Finset.mem_filter.mp (hS_sub hj)).2
  let C_S : ℝ := ∏ j ∈ S, besselDecayConst₀ * (min 1 |d j|) ^ (-(1 / 2 : ℝ))
  let C : ℝ := |r| * besselDecayConst₁ * (min 1 |r|) ^ (-(1 / 2 : ℝ)) * C_S
  have hcont : Continuous (fun ρ : ℝ ↦
      r * Real.besselJ 1 (r * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ)) :=
    (continuous_const.mul (continuous_besselJ_one.comp (continuous_const.mul continuous_id))).mul
      (continuous_prod_besselJ_zero d)
  refine (integrableOn_one_add_rpow_neg_three_halves.const_mul C).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
  have hρ0 : 0 ≤ ρ := (Set.mem_Ioi.mp hρ).le
  have hJ1 : |r * Real.besselJ 1 (r * ρ)| ≤
      |r| * besselDecayConst₁ * (min 1 |r|) ^ (-(1 / 2 : ℝ)) * (ρ + 1) ^ (-(1 / 2 : ℝ)) := by
    have h0 := abs_besselJ_one_le_rpow (r * ρ)
    rw [abs_mul, abs_of_nonneg hρ0] at h0
    have h1 := h0.trans (mul_le_mul_of_nonneg_left
      (rpow_neg_half_mul_le (abs_pos.mpr hr) hρ0) besselDecayConst₁_nonneg)
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg r)).trans_eq (by ring)
  have hprod_le := abs_prod_besselJ_zero_le d hS hρ0
  rw [hS_card] at hprod_le
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |r * Real.besselJ 1 (r * ρ)| * |∏ j : Fin n, Real.besselJ 0 (d j * ρ)|
        ≤ (|r| * besselDecayConst₁ * (min 1 |r|) ^ (-(1 / 2 : ℝ)) * (ρ + 1) ^ (-(1 / 2 : ℝ))) *
            (C_S * (ρ + 1) ^ (-((2 : ℝ) / 2))) :=
          mul_le_mul hJ1 hprod_le (abs_nonneg _) (mul_nonneg (mul_nonneg
            (mul_nonneg (abs_nonneg r) besselDecayConst₁_nonneg) (by positivity)) (by positivity))
    _ = C * ((ρ + 1) ^ (-(1 / 2 : ℝ)) * (ρ + 1) ^ (-((2 : ℝ) / 2))) := by
          dsimp only [C, C_S]; ring
    _ = C * (ρ + 1) ^ (-3 / 2 : ℝ) := by rw [← Real.rpow_add (by linarith)]; congr 2; norm_num

/-- Locally uniform `(ρ + 1)^{-3/2}` majorant for the Kluyver–Bessel PDF integrand on `[a, ∞)`
whenever `0 < a` and at least four weights `d_j` are nonzero. -/
theorem exists_bound_kluyverBesselPDF_Ici {n : ℕ} (d : Fin n → ℝ)
    (hd : 4 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0).card) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃s : ℝ⦄, a ≤ s → ∀ ⦃ρ : ℝ⦄, 0 < ρ →
      ‖ρ * Real.besselJ 0 (Real.sqrt s * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ)‖ ≤
        C * (ρ + 1) ^ (-3 / 2 : ℝ) := by
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hd
  have hS : ∀ j ∈ S, d j ≠ 0 := fun j hj ↦ (Finset.mem_filter.mp (hS_sub hj)).2
  let C_S : ℝ := ∏ j ∈ S, besselDecayConst₀ * (min 1 |d j|) ^ (-(1 / 2 : ℝ))
  let C : ℝ := besselDecayConst₀ * (min 1 (Real.sqrt a)) ^ (-(1 / 2 : ℝ)) * C_S
  have hC_S_nn : 0 ≤ C_S := Finset.prod_nonneg fun _ _ ↦
    mul_nonneg besselDecayConst₀_nonneg (by positivity)
  refine ⟨C, mul_nonneg (mul_nonneg besselDecayConst₀_nonneg (by positivity)) hC_S_nn,
    fun s hs ρ hρ ↦ ?_⟩
  have hρ0 : 0 ≤ ρ := hρ.le
  have hsa_sqrt : Real.sqrt a ≤ Real.sqrt s := Real.sqrt_le_sqrt hs
  have hJ0 : |Real.besselJ 0 (Real.sqrt s * ρ)| ≤
      besselDecayConst₀ * (min 1 (Real.sqrt a)) ^ (-(1 / 2 : ℝ)) * (ρ + 1) ^ (-(1 / 2 : ℝ)) := by
    have h0 := abs_besselJ_zero_le_rpow (Real.sqrt s * ρ)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg s), abs_of_nonneg hρ0] at h0
    have hmono : (1 + Real.sqrt s * ρ) ^ (-(1 / 2 : ℝ)) ≤
        (1 + Real.sqrt a * ρ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
    exact h0.trans ((mul_le_mul_of_nonneg_left
      (hmono.trans (rpow_neg_half_mul_le (Real.sqrt_pos.mpr ha) hρ0))
      besselDecayConst₀_nonneg).trans_eq (by ring))
  have hprod_le := abs_prod_besselJ_zero_le d hS hρ0
  rw [hS_card] at hprod_le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hρ0]
  calc
    ρ * |Real.besselJ 0 (Real.sqrt s * ρ)| * |∏ j : Fin n, Real.besselJ 0 (d j * ρ)|
        ≤ (ρ + 1) * (besselDecayConst₀ * (min 1 (Real.sqrt a)) ^ (-(1 / 2 : ℝ)) *
            (ρ + 1) ^ (-(1 / 2 : ℝ))) * (C_S * (ρ + 1) ^ (-((4 : ℝ) / 2))) :=
          mul_le_mul (mul_le_mul (by linarith) hJ0 (abs_nonneg _) (by positivity))
            hprod_le (abs_nonneg _) (mul_nonneg (by positivity) (mul_nonneg
              (mul_nonneg besselDecayConst₀_nonneg (by positivity)) (by positivity)))
    _ = C * ((ρ + 1) ^ (1 : ℝ) * (ρ + 1) ^ (-(1 / 2 : ℝ)) * (ρ + 1) ^ (-((4 : ℝ) / 2))) := by
          rw [Real.rpow_one]; dsimp only [C, C_S]; ring
    _ = C * (ρ + 1) ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 2; norm_num

/-- Lebesgue integrability of the Kluyver–Bessel PDF integrand on `(0, ∞)` for `0 < s` whenever
at least four weights `d_j` are nonzero. -/
theorem integrableOn_kluyverBesselPDF {n : ℕ} (d : Fin n → ℝ)
    (hd : 4 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0).card) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun ρ : ℝ ↦
      ρ * Real.besselJ 0 (Real.sqrt s * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ))
      (Set.Ioi 0) := by
  obtain ⟨C, _, hC⟩ := exists_bound_kluyverBesselPDF_Ici d hd hs
  have hcont : Continuous (fun ρ : ℝ ↦
      ρ * Real.besselJ 0 (Real.sqrt s * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ)) :=
    (continuous_id.mul (continuous_besselJ_zero.comp (continuous_const.mul continuous_id))).mul
      (continuous_prod_besselJ_zero d)
  refine (integrableOn_one_add_rpow_neg_three_halves.const_mul C).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
  exact hC le_rfl (Set.mem_Ioi.mp hρ)

/-- Continuity of `kluyverBesselPDF d` on `(0, ∞)` whenever at least four weights `d_j` are
nonzero. -/
theorem continuousOn_kluyverBesselPDF {n : ℕ} (d : Fin n → ℝ)
    (hd : 4 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0).card) :
    ContinuousOn (kluyverBesselPDF d) (Set.Ioi 0) := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀ := Set.mem_Ioi.mp hs₀
  obtain ⟨C, _, hC⟩ := exists_bound_kluyverBesselPDF_Ici d hd (half_pos hs₀')
  let F : ℝ → ℝ → ℝ := fun s ρ ↦
    ρ * Real.besselJ 0 (Real.sqrt s * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ)
  have hF_meas : ∀ᶠ s in 𝓝[Set.Ioi 0] s₀,
      AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi 0)) :=
    Eventually.of_forall fun s ↦ ((continuous_id.mul
      (continuous_besselJ_zero.comp (continuous_const.mul continuous_id))).mul
      (continuous_prod_besselJ_zero d) : Continuous (F s)).aestronglyMeasurable
  have hF_bound : ∀ᶠ s in 𝓝[Set.Ioi 0] s₀, ∀ᵐ ρ ∂(volume.restrict (Set.Ioi 0)),
      ‖F s ρ‖ ≤ C * (ρ + 1) ^ (-3 / 2 : ℝ) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self hs₀'))] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    exact hC (Set.mem_Ioi.mp hs).le (Set.mem_Ioi.mp hρ)
  have hF_lim : ∀ᵐ ρ ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun s ↦ F s ρ) (𝓝[Set.Ioi 0] s₀) (𝓝 (F s₀ ρ)) :=
    ae_of_all _ fun ρ ↦ ((continuous_const.mul
      (continuous_besselJ_zero.comp (Real.continuous_sqrt.mul continuous_const))).mul
      continuous_const : Continuous (fun s : ℝ ↦ F s ρ)).continuousWithinAt
  have htend := tendsto_integral_filter_of_dominated_convergence
    (fun ρ : ℝ ↦ C * (ρ + 1) ^ (-3 / 2 : ℝ)) hF_meas hF_bound
    (integrableOn_one_add_rpow_neg_three_halves.const_mul C) hF_lim
  change ContinuousWithinAt (fun s ↦ kluyverBesselPDF d s) (Set.Ioi 0) s₀
  simp_rw [kluyverBesselPDF_def]; exact htend.const_mul (1 / 2 : ℝ)

private lemma injective_fourier_neg_one :
    Function.Injective (fun u : UnitAddCircle ↦ fourier (-1 : ℤ) u) := by
  intro u v huv
  have huv' : (starRingEnd ℂ) (fourier 1 u) = (starRingEnd ℂ) (fourier 1 v) := by
    simpa only [fourier_neg] using huv
  have h1 : (AddCircle.toCircle u : ℂ) = (AddCircle.toCircle v : ℂ) := by
    simpa only [fourier_one] using (starRingEnd ℂ).injective huv'
  exact AddCircle.injective_toCircle one_ne_zero (Circle.coe_inj.mp h1)

private lemma haarAddCircle_finite_eq_zero {A : Set UnitAddCircle} (hA : A.Finite) :
    AddCircle.haarAddCircle A = 0 := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [← hvol, ← AddCircle.volume_preimage_coe_eq_zero_iff,
    show ((↑) : ℝ → UnitAddCircle) ⁻¹' A = ⋃ u ∈ A, ((↑) : ℝ → UnitAddCircle) ⁻¹' {u} by
      ext x; simp]
  refine (measure_biUnion_null_iff hA.countable).mpr fun u _ ↦ ?_
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective u
  refine measure_mono_null (t := Set.range (fun k : ℤ ↦ x₀ + k)) (fun y hy ↦ ?_)
    ((Set.countable_range _).measure_zero volume)
  simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientAddGroup.eq, neg_add_eq_sub,
    AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one] at hy
  rcases hy with ⟨k, hk⟩; exact ⟨-k, by push_cast; linarith⟩

private lemma haarAddCircle_circle_inter_eq_zero {w : ℂ} (hw : w ≠ 0) {a : ℝ} (ha : a ≠ 0)
    (r : ℝ) :
    AddCircle.haarAddCircle
      {u : UnitAddCircle | ‖w + (a : ℂ) * fourier (-1 : ℤ) u‖ = r} = 0 := by
  refine haarAddCircle_finite_eq_zero ?_
  let c : ℝ := (r ^ 2 - ‖w‖ ^ 2 - a ^ 2) / (2 * a)
  let s : ℝ := Real.sqrt (‖w‖ ^ 2 - c ^ 2)
  let T : Set ℂ := {(star w)⁻¹ * ((c : ℂ) + (s : ℂ) * Complex.I),
    (star w)⁻¹ * ((c : ℂ) - (s : ℂ) * Complex.I)}
  have hfin : (T.preimage (fourier (-1 : ℤ))).Finite :=
    (Set.Finite.insert _ (Set.finite_singleton _)).preimage injective_fourier_neg_one.injOn
  refine hfin.subset fun u hu ↦ ?_
  set ζ : ℂ := fourier (-1 : ℤ) u
  have hζ : ‖ζ‖ = 1 := by simp [ζ, fourier_apply]
  have hsq : ‖w + (a : ℂ) * ζ‖ ^ 2 = r ^ 2 := by rw [hu]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  have hre_eq : (star w * ζ).re = c := by
    have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hζ_sq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      have h1 : ‖ζ‖ ^ 2 = 1 := by rw [hζ, one_pow]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1; linarith
    have hmul_re : (star w * ζ).re = w.re * ζ.re + w.im * ζ.im := by simp [Complex.mul_re]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hsq
    have halg : (w.re + a * ζ.re) * (w.re + a * ζ.re) + (w.im + a * ζ.im) * (w.im + a * ζ.im) =
        (w.re ^ 2 + w.im ^ 2) + a ^ 2 * (ζ.re ^ 2 + ζ.im ^ 2) +
          2 * a * (w.re * ζ.re + w.im * ζ.im) := by ring
    rw [hsq, hw_sq, hζ_sq, ← hmul_re] at halg
    dsimp only [c]; field_simp [ha]; linarith
  have him_sq : (star w * ζ).im ^ 2 = s ^ 2 := by
    have hnorm_mul : ‖star w * ζ‖ ^ 2 = ‖w‖ ^ 2 := by rw [norm_mul, norm_star, hζ, mul_one]
    have h0 : (star w * ζ).re ^ 2 + (star w * ζ).im ^ 2 = ‖w‖ ^ 2 := by
      rw [← hnorm_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnn : 0 ≤ ‖w‖ ^ 2 - c ^ 2 := by rw [← hre_eq]; nlinarith [sq_nonneg (star w * ζ).im]
    dsimp only [s]; rw [Real.sq_sqrt hnn, ← hre_eq]; linarith
  have hzeta_eq : ζ = (star w)⁻¹ * (star w * ζ) := by
    rw [← mul_assoc, inv_mul_cancel₀ (star_ne_zero.mpr hw), one_mul]
  change ζ ∈ T
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him <;> [left; right] <;>
    · rw [hzeta_eq]; congr 1; apply Complex.ext <;> [rw [hre_eq]; rw [him]] <;> simp

/-- Zero-sphere measure theorem: whenever at least two weights `d_j` are nonzero, the pushforward
law of `torusWalk d` assigns measure zero to every circle `Metric.sphere 0 r` (`r : ℝ`). -/
theorem torusLaw_torusWalk_sphere_eq_zero {n : ℕ} (d : Fin n → ℝ)
    (hd : 2 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0).card) (r : ℝ) :
    (torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ)
      (Metric.sphere 0 r) = 0 := by
  classical
  obtain ⟨j₁, hj₁_mem, j₂, hj₂_mem, hj₁₂⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le one_lt_two hd)
  have hd₁ : d j₁ ≠ 0 := (Finset.mem_filter.mp hj₁_mem).2
  have hd₂ : d j₂ ≠ 0 := (Finset.mem_filter.mp hj₂_mem).2
  have hSph_m : MeasurableSet (Metric.sphere (0 : ℂ) r) := Metric.isClosed_sphere.measurableSet
  rw [coe_torusLaw, Measure.map_apply (continuous_torusWalk d).measurable hSph_m]
  let S : Set (UnitAddTorus (Fin n)) := torusWalk d ⁻¹' Metric.sphere 0 r
  have hSm : MeasurableSet S := hSph_m.preimage (continuous_torusWalk d).measurable
  let p : Fin n → Prop := fun j ↦ j = j₁ ∨ j = j₂
  let e_sub : {j : Fin n // p j} ≃ Fin 2 :=
    { toFun := fun ⟨j, _⟩ ↦ if j = j₁ then 0 else 1
      invFun := ![⟨j₁, Or.inl rfl⟩, ⟨j₂, Or.inr rfl⟩]
      left_inv := fun ⟨j, hj⟩ ↦ by rcases hj with rfl | rfl <;> simp [hj₁₂.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [hj₁₂.symm] }
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ UnitAddCircle) p
  let e₂ := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ UnitAddCircle) e_sub
  let e₃ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ UnitAddCircle)
  let e : UnitAddTorus (Fin n) ≃ᵐ
      (UnitAddCircle × UnitAddCircle) × ({j : Fin n // ¬ p j} → UnitAddCircle) :=
    e₁.trans (MeasurableEquiv.prodCongr e₂ (MeasurableEquiv.refl _)) |>.trans
      (MeasurableEquiv.prodCongr e₃ (MeasurableEquiv.refl _))
  let μ_h : Measure UnitAddCircle := AddCircle.haarAddCircle
  let μ_rest : Measure ({j : Fin n // ¬ p j} → UnitAddCircle) := Measure.pi fun _ ↦ μ_h
  have hmp : MeasurePreserving e (torusHaarMeasure n) ((μ_h.prod μ_h).prod μ_rest) :=
    (((measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ_h)).prod (MeasurePreserving.id μ_rest)).comp
      ((measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ μ_h) e_sub).prod
        (MeasurePreserving.id μ_rest))).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ μ_h) p)
  have hmeas_eq : torusHaarMeasure n S = ((μ_h.prod μ_h).prod μ_rest) (e.symm ⁻¹' S) := by
    rw [← hmp.map_eq, Measure.map_apply e.measurable (e.symm.measurable hSm)]
    congr 1; ext θ; simp
  rw [hmeas_eq, Measure.prod_apply_symm (e.symm.measurable hSm),
    lintegral_congr_ae (ae_of_all _ fun z ↦ ?_), lintegral_zero]
  rw [Measure.prod_apply_symm
    ((e.symm.measurable hSm).preimage (by fun_prop : Measurable fun x ↦ (x, z)))]
  let θ₀ : UnitAddTorus (Fin n) := fun j ↦ if h : ¬ p j then z ⟨j, h⟩ else 0
  let z₀ : ℂ := ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ p j),
    (d j : ℂ) * fourier (-1 : ℤ) (θ₀ j)
  have hcoord : ∀ u₁ u₂ : UnitAddCircle,
      e.symm ((u₁, u₂), z) = Function.update (Function.update θ₀ j₂ u₂) j₁ u₁ := by
    intro u₁ u₂
    refine e.symm_apply_eq.mpr (Prod.ext (Prod.ext ?_ ?_) (funext fun ⟨j, hj⟩ ↦ ?_))
    · change u₁ = e₂ (fun x ↦ Function.update (Function.update θ₀ j₂ u₂) j₁ u₁ x.1) 0
      rw [show (0 : Fin 2) = e_sub ⟨j₁, Or.inl rfl⟩ by simp [e_sub],
        MeasurableEquiv.piCongrLeft_apply_apply]; simp
    · change u₂ = e₂ (fun x ↦ Function.update (Function.update θ₀ j₂ u₂) j₁ u₁ x.1) 1
      rw [show (1 : Fin 2) = e_sub ⟨j₂, Or.inr rfl⟩ by simp [e_sub, hj₁₂.symm],
        MeasurableEquiv.piCongrLeft_apply_apply]; simp [hj₁₂.symm]
    · change z ⟨j, hj⟩ = Function.update (Function.update θ₀ j₂ u₂) j₁ u₁ j
      rw [Function.update_of_ne (fun h ↦ hj (Or.inl h)),
        Function.update_of_ne (fun h ↦ hj (Or.inr h))]
      simp [θ₀, hj]
  have hwalk : ∀ u₁ u₂ : UnitAddCircle,
      torusWalk d (e.symm ((u₁, u₂), z)) =
        (z₀ + (d j₂ : ℂ) * fourier (-1 : ℤ) u₂) + (d j₁ : ℂ) * fourier (-1 : ℤ) u₁ := by
    intro u₁ u₂
    rw [hcoord u₁ u₂, torusWalk_def, show (Finset.univ : Finset (Fin n)) =
        insert j₁ (insert j₂ (Finset.univ.filter (fun j ↦ ¬ p j))) from Finset.ext fun j ↦ by
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, p]; tauto,
      Finset.sum_insert (by simp [hj₁₂, p]), Finset.sum_insert (by simp [p]),
      Function.update_self, Function.update_of_ne hj₁₂.symm, Function.update_self,
      Finset.sum_congr rfl fun j hj ↦ by
        have hnp : ¬ p j := (Finset.mem_filter.mp hj).2
        rw [Function.update_of_ne (fun h ↦ hnp (Or.inl h)),
          Function.update_of_ne (fun h ↦ hnp (Or.inr h))]]
    dsimp only [z₀]; ring
  have hae_w : ∀ᵐ u₂ ∂μ_h, z₀ + (d j₂ : ℂ) * fourier (-1 : ℤ) u₂ ≠ 0 := by
    let bad : Set UnitAddCircle := {u₂ | z₀ + (d j₂ : ℂ) * fourier (-1 : ℤ) u₂ = 0}
    have hbad_fin : bad.Finite := Set.Subsingleton.finite fun u₂ hu₂ v₂ hv₂ ↦ by
      have hu₂' : z₀ + (d j₂ : ℂ) * fourier (-1 : ℤ) u₂ = 0 := hu₂
      have hv₂' : z₀ + (d j₂ : ℂ) * fourier (-1 : ℤ) v₂ = 0 := hv₂
      exact injective_fourier_neg_one (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd₂)
        (by linear_combination hu₂' - hv₂'))
    rw [ae_iff]; simpa [bad] using haarAddCircle_finite_eq_zero hbad_fin
  have hinner : (fun u₂ : UnitAddCircle ↦
      μ_h ((fun x ↦ (x, u₂)) ⁻¹' (fun x ↦ (x, z)) ⁻¹' e.symm ⁻¹' S)) =ᵐ[μ_h] fun _ ↦ 0 := by
    filter_upwards [hae_w] with u₂ hu₂
    rw [show (fun x : UnitAddCircle ↦ (x, u₂)) ⁻¹' (fun x ↦ (x, z)) ⁻¹' e.symm ⁻¹' S =
        {u₁ : UnitAddCircle |
          ‖(z₀ + (d j₂ : ℂ) * fourier (-1 : ℤ) u₂) + (d j₁ : ℂ) * fourier (-1 : ℤ) u₁‖ = r} from
      Set.ext fun u₁ ↦ by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Metric.mem_sphere, dist_zero_right,
          hwalk u₁ u₂]]
    exact haarAddCircle_circle_inter_eq_zero hu₂ hd₁ r
  rw [lintegral_congr_ae hinner, lintegral_zero]

/-! ### Gaussian-mollified Hankel formula and exact finite-`n` CDF and PDF -/

private lemma real_inner_complex (a b : ℂ) : inner ℝ a b = a.re * b.re + a.im * b.im := by
  rw [Complex.inner]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private noncomputable def diskGaussianMollifier (r ε : ℝ) (z : ℂ) : ℝ :=
  ∫ y in {y : ℂ | ‖y‖ ≤ r}, (4 * Real.pi * ε)⁻¹ * Real.exp (-(‖z - y‖ ^ 2 / (4 * ε)))

private lemma diskGaussianMollifier_nonneg (r : ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    0 ≤ diskGaussianMollifier r ε z :=
  setIntegral_nonneg (isClosed_le continuous_norm continuous_const).measurableSet fun _ _ ↦
    by positivity

private lemma integrable_cexp_neg_mul_sq_complex {b : ℝ} (hb : 0 < b) :
    Integrable (fun w : ℂ ↦ Real.exp (-b * ‖w‖ ^ 2)) (volume : Measure ℂ) := by
  have hC := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ)
    (show 0 < (b : ℂ).re by simpa using hb) 0 (0 : ℂ)
  exact hC.norm.congr (ae_of_all _ fun w ↦ by simp [Complex.norm_exp, ← Complex.ofReal_pow])

private lemma diskGaussianMollifier_le_one (r : ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    diskGaussianMollifier r ε z ≤ 1 := by
  have hgb : Integrable (fun w : ℂ ↦ Real.exp (-(1 / (4 * ε)) * ‖w‖ ^ 2)) volume :=
    integrable_cexp_neg_mul_sq_complex (by positivity)
  have hg : Integrable
      (fun y : ℂ ↦ (4 * Real.pi * ε)⁻¹ * Real.exp (-(‖z - y‖ ^ 2 / (4 * ε)))) volume :=
    ((hgb.comp_sub_left z).const_mul (4 * Real.pi * ε)⁻¹).congr (ae_of_all _ fun y ↦ by
      dsimp only; exact congrArg (fun t ↦ (4 * Real.pi * ε)⁻¹ * Real.exp t) (by ring))
  refine (setIntegral_le_integral hg (ae_of_all _ fun _ ↦ by positivity)).trans_eq ?_
  rw [integral_const_mul, integral_sub_left_eq_self (fun y : ℂ ↦ Real.exp (-(‖y‖ ^ 2 / (4 * ε)))),
    show (fun y : ℂ ↦ Real.exp (-(‖y‖ ^ 2 / (4 * ε)))) =
        fun y : ℂ ↦ Real.exp (-(1 / (4 * ε)) * ‖y‖ ^ 2) from
      funext fun y ↦ congrArg Real.exp (by ring),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity) (V := ℂ),
    Complex.finrank_real_complex, show ((2 : ℕ) / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  field_simp [Real.pi_ne_zero, hε.ne']

private lemma continuous_diskGaussianMollifier (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (diskGaussianMollifier r ε) := by
  let S : Set ℂ := {y : ℂ | ‖y‖ ≤ r}
  have hS_fin : volume S < ⊤ := (show S = Metric.closedBall (0 : ℂ) r by ext y; simp [S]) ▸
    (isCompact_closedBall (0 : ℂ) r).measure_lt_top
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS_fin⟩
  rw [continuous_iff_continuousAt]; intro z₀
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℂ ↦ (4 * Real.pi * ε)⁻¹)
    (Eventually.of_forall fun z ↦ (by fun_prop : Continuous fun y : ℂ ↦
      (4 * Real.pi * ε)⁻¹ * Real.exp (-(‖z - y‖ ^ 2 / (4 * ε)))).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ae_of_all _ fun y ↦ ?_) (integrable_const _)
    (ae_of_all _ fun y ↦ (by fun_prop : Continuous fun z : ℂ ↦
      (4 * Real.pi * ε)⁻¹ * Real.exp (-(‖z - y‖ ^ 2 / (4 * ε)))).continuousAt)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))))

private lemma tendsto_diskGaussianMollifier {r : ℝ} {z : ℂ} (hz : ‖z‖ ≠ r) :
    Tendsto (fun m : ℕ ↦ diskGaussianMollifier r (1 / (m + 1 : ℝ)) z)
      atTop (𝓝 (if ‖z‖ < r then 1 else 0)) := by
  let ε : ℕ → ℝ := fun m ↦ 1 / (m + 1 : ℝ)
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
  let S : Set ℂ := {y : ℂ | ‖y‖ ≤ r}
  have hSm : MeasurableSet S := (isClosed_le continuous_norm continuous_const).measurableSet
  have hrewrite : ∀ m : ℕ, diskGaussianMollifier r (ε m) z =
      ∫ w : ℂ, if ‖z + (2 * Real.sqrt (ε m)) • w‖ ≤ r then
        Real.pi⁻¹ * Real.exp (-‖w‖ ^ 2) else 0 := fun m ↦ by
    have hεm := hε_pos m
    rw [diskGaussianMollifier, ← integral_indicator hSm, ← integral_add_left_eq_self _ z]
    simp_rw [show (fun y : ℂ ↦ S.indicator
        (fun y ↦ (4 * Real.pi * ε m)⁻¹ * Real.exp (-(‖z - y‖ ^ 2 / (4 * ε m)))) (z + y)) =
        fun y : ℂ ↦ if ‖z + y‖ ≤ r then
          (4 * Real.pi * ε m)⁻¹ * Real.exp (-(‖y‖ ^ 2 / (4 * ε m))) else 0 from funext fun y ↦ by
        simp only [S, Set.indicator_apply, Set.mem_ofPred_eq, sub_add_cancel_left, norm_neg]]
    let f : ℂ → ℝ := fun y ↦ if ‖z + y‖ ≤ r then
      (4 * Real.pi * ε m)⁻¹ * Real.exp (-(‖y‖ ^ 2 / (4 * ε m))) else 0
    have hscale := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ) f
      (2 * Real.sqrt (ε m)) (hR := by positivity)
    have hsq : (2 * Real.sqrt (ε m)) ^ 2 = 4 * ε m := by
      rw [mul_pow, Real.sq_sqrt hεm.le]; norm_num
    rw [Complex.finrank_real_complex, hsq] at hscale
    have h4 : 4 * ε m ≠ 0 := by positivity
    have hmul := congrArg ((4 * ε m) * ·) hscale
    simp_rw [smul_eq_mul] at hmul
    rw [← mul_assoc, mul_inv_cancel₀ h4, one_mul, ← integral_const_mul] at hmul
    rw [← hmul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only [f]; split_ifs with h
    · have hnw : ‖(2 * Real.sqrt (ε m)) • w‖ ^ 2 = (4 * ε m) * ‖w‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hsq]
      rw [hnw, mul_div_cancel_left₀ _ h4]; field_simp [h4, Real.pi_ne_zero]
    · exact mul_zero _
  have hlim_val : ∫ w : ℂ, Real.pi⁻¹ * Real.exp (-‖w‖ ^ 2) = 1 := by
    rw [integral_const_mul, show (fun w : ℂ ↦ Real.exp (-‖w‖ ^ 2)) =
          fun w : ℂ ↦ Real.exp (-(1 : ℝ) * ‖w‖ ^ 2) from funext fun w ↦ by ring_nf,
      GaussianFourier.integral_rexp_neg_mul_sq_norm one_pos (V := ℂ),
      Complex.finrank_real_complex, show ((2 : ℕ) / 2 : ℝ) = 1 by norm_num, div_one,
      Real.rpow_one, inv_mul_cancel₀ Real.pi_ne_zero]
  have hlim : ∀ᵐ w ∂(volume : Measure ℂ),
      Tendsto (fun m : ℕ ↦ if ‖z + (2 * Real.sqrt (ε m)) • w‖ ≤ r then
          Real.pi⁻¹ * Real.exp (-‖w‖ ^ 2) else 0)
        atTop (𝓝 (if ‖z‖ < r then Real.pi⁻¹ * Real.exp (-‖w‖ ^ 2) else 0)) := by
    filter_upwards with w
    have hnorm_lim : Tendsto (fun m : ℕ ↦ ‖z + (2 * Real.sqrt (ε m)) • w‖) atTop (𝓝 ‖z‖) := by
      have hs : Tendsto (fun m : ℕ ↦ 2 * Real.sqrt (ε m)) atTop (𝓝 0) := by
        dsimp only [ε]
        simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp
          tendsto_one_div_add_atTop_nhds_zero_nat).const_mul 2
      have hvec := tendsto_const_nhds (x := z).add (hs.smul (tendsto_const_nhds (x := w)))
      rw [zero_smul, add_zero] at hvec; exact hvec.norm
    by_cases hlt : ‖z‖ < r
    · simp only [hlt, ↓reduceIte]
      exact tendsto_const_nhds.congr' (by
        filter_upwards [hnorm_lim.eventually (gt_mem_nhds hlt)] with m hm
        exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hm.le hnot).symm)
    · have hgt : r < ‖z‖ := lt_of_le_of_ne (not_lt.mp hlt) hz.symm
      simp only [hlt, ↓reduceIte]
      exact tendsto_const_nhds.congr' (by
        filter_upwards [hnorm_lim.eventually (lt_mem_nhds hgt)] with m hm
        exact (ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hm)).symm)
  have htend := (tendsto_integral_of_dominated_convergence
    (fun w : ℂ ↦ Real.pi⁻¹ * Real.exp (-‖w‖ ^ 2))
    (fun m ↦ (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (by fun_prop) measurable_const).aestronglyMeasurable)
    (by simpa only [neg_one_mul] using
      (integrable_cexp_neg_mul_sq_complex one_pos).const_mul Real.pi⁻¹)
    (fun _ ↦ ae_of_all _ fun w ↦ by
      split_ifs <;> [rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)];
        exact (norm_zero.trans_le (by positivity))]) hlim).congr'
    (Eventually.of_forall fun m ↦ (hrewrite m).symm)
  refine htend.trans_eq ?_
  by_cases hlt : ‖z‖ < r <;> simp [hlt, hlim_val]

private lemma integral_closedBall_cexp_neg_inner {r : ℝ} (hr : 0 ≤ r) {k : ℂ} (hk : k ≠ 0) :
    ∫ y in {y : ℂ | ‖y‖ ≤ r}, Complex.exp (-(Complex.I * ((inner ℝ y k : ℝ) : ℂ))) =
      (2 * Real.pi : ℂ) * ((r / ‖k‖ * Real.besselJ 1 (r * ‖k‖) : ℝ) : ℂ) := by
  rw [show {y : ℂ | ‖y‖ ≤ r} = {y : ℂ | 0 ≤ ‖y - 0‖ ∧ ‖y - 0‖ ≤ r} from
      Set.ext fun y ↦ by simp [norm_nonneg],
    TauCeti.integral_annulus_eq_integral_circleMap le_rfl hr
      (by fun_prop : Continuous _).continuousOn]
  have hinner : ∀ u θ : ℝ,
      inner ℝ (circleMap 0 u θ) k = u * ‖k‖ * Real.cos (θ - k.arg) := fun u θ ↦ by
    rw [real_inner_complex, circleMap_zero, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_mul]
    rw [← Complex.norm_mul_cos_arg k, ← Complex.norm_mul_sin_arg k, Real.cos_sub]; ring
  have hθ : ∀ u : ℝ,
      ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-(Complex.I * ((inner ℝ (circleMap 0 u θ) k : ℝ) : ℂ))) =
        (2 * Real.pi : ℂ) * (Real.besselJ 0 (u * ‖k‖) : ℂ) := fun u ↦ by
    let g : ℝ → ℂ := fun θ ↦
      Complex.exp (Complex.I * ((-u * ‖k‖ : ℝ) : ℂ) * Real.cos (θ - k.arg))
    have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
      dsimp only [g]
      rw [show θ + 2 * Real.pi - k.arg = (θ - k.arg) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
    rw [show (fun θ : ℝ ↦
        Complex.exp (-(Complex.I * ((inner ℝ (circleMap 0 u θ) k : ℝ) : ℂ)))) = g from
        funext fun θ ↦ by rw [hinner u θ]; dsimp only [g]; congr 1; push_cast; ring,
      hshift, show ∫ x in (0 : ℝ)..(2 * Real.pi), g x =
        2 * Real.pi * (Real.besselJ 0 (-u * ‖k‖) : ℂ) by
        simpa [g] using Real.integral_exp_I_mul_cos_sub (-u * ‖k‖) k.arg,
      show -u * ‖k‖ = -(u * ‖k‖) by ring, Real.even_besselJ_zero (u * ‖k‖)]
  simp_rw [hθ]
  have hint : IntervalIntegrable (fun u : ℝ ↦ u * Real.besselJ 0 (u * ‖k‖)) volume 0 r :=
    (continuous_id.mul (continuous_besselJ_zero.comp
      (continuous_id.mul continuous_const))).intervalIntegrable 0 r
  have hrad : (∫ u in (0 : ℝ)..r,
      u • ((2 * Real.pi : ℂ) * (Real.besselJ 0 (u * ‖k‖) : ℂ))) =
      (2 * Real.pi : ℂ) * ((∫ u in (0 : ℝ)..r, u * Real.besselJ 0 (u * ‖k‖) : ℝ) : ℂ) := by
    rw [show (fun u : ℝ ↦ u • ((2 * Real.pi : ℂ) * (Real.besselJ 0 (u * ‖k‖) : ℂ))) =
        fun u : ℝ ↦ (2 * Real.pi : ℂ) * ((u * Real.besselJ 0 (u * ‖k‖) : ℝ) : ℂ) from
        funext fun u ↦ by rw [Complex.real_smul]; push_cast; ring,
      intervalIntegral.integral_const_mul]
    exact congrArg _ (by simpa [Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.intervalIntegral_comp_comm hint)
  rw [hrad]; congr 2
  have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  let F : ℝ → ℝ := fun u ↦ (‖k‖ ^ 2)⁻¹ * ((u * ‖k‖) * Real.besselJ 1 (u * ‖k‖))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt F (u * Real.besselJ 0 (u * ‖k‖)) u := fun u _ ↦ by
    refine (((Real.hasDerivAt_mul_besselJ_one (u * ‖k‖)).comp u (by
      simpa using (hasDerivAt_id u).mul_const ‖k‖)).const_mul (‖k‖ ^ 2)⁻¹).congr_deriv ?_
    field_simp [hk_pos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]; simp only [zero_mul, mul_zero, sub_zero]; field_simp [hk_pos.ne']

private lemma norm_cexp_neg_mul_sq_add_I_inner (ε : ℝ) (w k : ℂ) :
    ‖Complex.exp (-(ε : ℂ) * (‖k‖ : ℂ) ^ 2 + Complex.I * ((inner ℝ w k : ℝ) : ℂ))‖ =
      Real.exp (-ε * ‖k‖ ^ 2) := by
  rw [Complex.norm_exp]; congr 1; simp [← Complex.ofReal_pow]

private lemma integral_diskGaussianMollifier_eq {n : ℕ} (d : Fin n → ℝ)
    {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∫ z : ℂ, diskGaussianMollifier r ε z
        ∂(torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ) =
      ∫ ρ in Set.Ioi (0 : ℝ), Real.exp (-ε * ρ ^ 2) *
        (r * Real.besselJ 1 (r * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ)) := by
  let μ : Measure ℂ := (torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ)
  have : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let S : Set ℂ := {y : ℂ | ‖y‖ ≤ r}
  have hS_ball : S = Metric.closedBall (0 : ℂ) r := by ext y; simp [S]
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ, hS_ball]
        exact (isCompact_closedBall (0 : ℂ) r).measure_lt_top⟩
  have hG_int_prod : ∀ z : ℂ, Integrable
      (fun p : ℂ × ℂ ↦ Complex.exp (-(ε : ℂ) * (‖p.2‖ : ℂ) ^ 2 +
        Complex.I * ((inner ℝ (z - p.1) p.2 : ℝ) : ℂ)))
      ((volume.restrict S).prod volume) := fun z ↦
    ((integrable_const (1 : ℝ)).mul_prod (integrable_cexp_neg_mul_sq_complex hε)).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun ⟨y, k⟩ ↦ by
        simp only [norm_cexp_neg_mul_sq_add_I_inner, one_mul, le_rfl])
  let J : ℂ → ℂ → ℂ := fun z k ↦ ∫ y in S,
    Complex.exp (-(ε : ℂ) * (‖k‖ : ℂ) ^ 2 + Complex.I * ((inner ℝ (z - y) k : ℝ) : ℂ))
  have hJ_cont : Continuous (Function.uncurry J) := by
    rw [continuous_iff_continuousAt]; intro p₀
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℂ ↦ (1 : ℝ))
      (Eventually.of_forall fun p ↦ (by fun_prop : Continuous fun y : ℂ ↦
        Complex.exp (-(ε : ℂ) * (‖p.2‖ : ℂ) ^ 2 +
          Complex.I * ((inner ℝ (p.1 - y) p.2 : ℝ) : ℂ))).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ae_of_all _ fun y ↦ by
        rw [norm_cexp_neg_mul_sq_add_I_inner]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (sq_nonneg _)))
      (integrable_const _) (ae_of_all _ fun y ↦ (by fun_prop : Continuous fun p : ℂ × ℂ ↦
        Complex.exp (-(ε : ℂ) * (‖p.2‖ : ℂ) ^ 2 +
          Complex.I * ((inner ℝ (p.1 - y) p.2 : ℝ) : ℂ))).continuousAt)
  have hJ_int : Integrable (Function.uncurry J) (μ.prod volume) := by
    refine ((integrable_const (volume.real S)).mul_prod
        (integrable_cexp_neg_mul_sq_complex hε)).mono'
      hJ_cont.aestronglyMeasurable (ae_of_all _ fun ⟨z, k⟩ ↦ ?_)
    dsimp only [Function.uncurry]
    exact (norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun _ ↦ by
      rw [norm_cexp_neg_mul_sq_add_I_inner])).trans_eq (by rw [setIntegral_const, smul_eq_mul])
  have hker : ∀ z y : ℂ,
      ((4 * Real.pi * ε : ℝ)⁻¹ * Real.exp (-(‖z - y‖ ^ 2 / (4 * ε))) : ℂ) =
        ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ k : ℂ,
          Complex.exp (-(ε : ℂ) * (‖k‖ : ℂ) ^ 2 +
            Complex.I * ((inner ℝ (z - y) k : ℝ) : ℂ)) := fun z y ↦ by
    have hgf := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ)
      (show 0 < (ε : ℂ).re by simpa using hε) Complex.I (z - y)
    rw [Complex.finrank_real_complex, show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num,
      Complex.cpow_one, Complex.I_sq] at hgf
    rw [hgf, show (-1 : ℂ) * (‖z - y‖ : ℂ) ^ 2 / (4 * (ε : ℂ)) =
        ((-(‖z - y‖ ^ 2 / (4 * ε)) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      Complex.ofReal_ne_zero.mpr hε.ne']
  have hC_int :
      ((∫ z : ℂ, diskGaussianMollifier r ε z ∂μ : ℝ) : ℂ) =
        ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ k : ℂ, ∫ z : ℂ, J z k ∂μ := by
    have hm : Integrable (diskGaussianMollifier r ε) μ :=
      Integrable.of_bound (continuous_diskGaussianMollifier r hε).aestronglyMeasurable 1
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (diskGaussianMollifier_nonneg r hε z)]
          exact diskGaussianMollifier_le_one r hε z)
    rw [show ((∫ z : ℂ, diskGaussianMollifier r ε z ∂μ : ℝ) : ℂ) =
        ∫ z : ℂ, (diskGaussianMollifier r ε z : ℂ) ∂μ by
        simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hm).symm,
      show (fun z : ℂ ↦ (diskGaussianMollifier r ε z : ℂ)) =
        fun z : ℂ ↦ ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * ∫ k : ℂ, J z k from funext fun z ↦ by
        have hy_int : IntegrableOn
            (fun y : ℂ ↦ (4 * Real.pi * ε)⁻¹ * Real.exp (-(‖z - y‖ ^ 2 / (4 * ε)))) S :=
          hS_ball ▸ (Continuous.continuousOn (by fun_prop)).integrableOn_compact
            (isCompact_closedBall (0 : ℂ) r)
        rw [show (diskGaussianMollifier r ε z : ℂ) =
            ∫ y in S, ((4 * Real.pi * ε : ℝ)⁻¹ * Real.exp (-(‖z - y‖ ^ 2 / (4 * ε))) : ℂ) by
            simpa [Complex.ofRealCLM_apply, diskGaussianMollifier] using
              (Complex.ofRealCLM.integral_comp_comm hy_int).symm]
        simp_rw [hker z, integral_const_mul]; congr 1
        exact integral_integral_swap (hG_int_prod z),
      integral_const_mul, integral_integral_swap hJ_int]
  have hinner_k : ∀ k : ℂ, k ≠ 0 →
      ∫ z : ℂ, J z k ∂μ =
        Complex.exp (-(ε : ℂ) * (‖k‖ : ℂ) ^ 2) *
          (∏ j : Fin n, (Real.besselJ 0 (d j * ‖k‖) : ℂ)) *
          ((2 * Real.pi : ℂ) * ((r / ‖k‖ * Real.besselJ 1 (r * ‖k‖) : ℝ) : ℂ)) := fun k hk ↦ by
    have hJz : ∀ z : ℂ, J z k =
        Complex.exp (-(ε : ℂ) * (‖k‖ : ℂ) ^ 2) *
          Complex.exp ((inner ℝ z k : ℝ) * Complex.I) *
          ∫ y in S, Complex.exp (-(Complex.I * ((inner ℝ y k : ℝ) : ℂ))) := fun z ↦ by
      dsimp only [J]
      simp_rw [show ∀ y : ℂ, Complex.exp (-(ε : ℂ) * (‖k‖ : ℂ) ^ 2 +
            Complex.I * ((inner ℝ (z - y) k : ℝ) : ℂ)) =
          (Complex.exp (-(ε : ℂ) * (‖k‖ : ℂ) ^ 2) *
            Complex.exp ((inner ℝ z k : ℝ) * Complex.I)) *
            Complex.exp (-(Complex.I * ((inner ℝ y k : ℝ) : ℂ))) from fun y ↦ by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
          rw [inner_sub_left]; push_cast; ring, integral_const_mul]
    simp_rw [hJz, integral_mul_const, integral_const_mul]
    rw [show ∫ z : ℂ, Complex.exp ((inner ℝ z k : ℝ) * Complex.I) ∂μ = charFun μ k from
        (charFun_apply (μ := μ) k).symm,
      charFun_torusLaw_torusWalk d k, integral_closedBall_cexp_neg_inner hr hk]
  have hK_int : Integrable (fun k : ℂ ↦ ∫ z : ℂ, J z k ∂μ) volume := hJ_int.integral_prod_right
  rw [hK_int.integral_eq_integral_circleMap 0] at hC_int
  have hrad_c : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      ρ • (∫ θ in (-Real.pi)..Real.pi, ∫ z : ℂ, J z (circleMap 0 ρ θ) ∂μ) =
        ((4 * Real.pi ^ 2 : ℝ) : ℂ) *
          ((Real.exp (-ε * ρ ^ 2) *
            (r * Real.besselJ 1 (r * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ)) : ℝ) : ℂ) := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := Set.mem_Ioi.mp hρ
    have hθ_eq : ∀ θ : ℝ,
        ∫ z : ℂ, J z (circleMap 0 ρ θ) ∂μ =
          Complex.exp (-(ε : ℂ) * (ρ : ℂ) ^ 2) *
            (∏ j : Fin n, (Real.besselJ 0 (d j * ρ) : ℂ)) *
            ((2 * Real.pi : ℂ) * ((r / ρ * Real.besselJ 1 (r * ρ) : ℝ) : ℂ)) := fun θ ↦ by
      have hne : circleMap 0 ρ θ ≠ 0 := fun h0 ↦ by
        have hn := congrArg norm h0; simp [abs_of_pos hρ_pos] at hn; linarith
      simpa only [show ‖circleMap 0 ρ θ‖ = ρ by simp [abs_of_pos hρ_pos]] using
        hinner_k (circleMap 0 ρ θ) hne
    simp_rw [hθ_eq, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul,
      Complex.real_smul]
    rw [show -(ε : ℂ) * (ρ : ℂ) ^ 2 = ((-ε * ρ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_prod,
      show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    simp only [← Complex.ofReal_mul]
    refine congrArg Complex.ofReal ?_
    calc
      ρ * ((2 * Real.pi) * (Real.exp (-ε * ρ ^ 2) * (∏ j : Fin n, Real.besselJ 0 (d j * ρ)) *
          ((2 * Real.pi) * (r / ρ * Real.besselJ 1 (r * ρ)))))
          = (4 * Real.pi ^ 2) * (Real.exp (-ε * ρ ^ 2) * ((ρ * (r / ρ)) *
              Real.besselJ 1 (r * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ))) := by ring
      _ = _ := by rw [mul_div_cancel₀ r hρ_pos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hrad_c, integral_const_mul, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), one_mul] at hC_int
  have hint_exp : IntegrableOn (fun ρ : ℝ ↦ Real.exp (-ε * ρ ^ 2)) (Set.Ioi 0) :=
    ((GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℝ)
      (show 0 < (ε : ℂ).re by simpa using hε) 0 (0 : ℝ)).norm.congr (ae_of_all _ fun ρ ↦ by
      simp [Complex.norm_exp, Real.norm_eq_abs, sq_abs, ← Complex.ofReal_pow])).integrableOn
  have hint_r : IntegrableOn (fun ρ : ℝ ↦ Real.exp (-ε * ρ ^ 2) *
      (r * Real.besselJ 1 (r * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ))) (Set.Ioi 0) := by
    refine (hint_exp.const_mul (|r| * 1 * 1)).mono'
      ((by fun_prop : Continuous fun ρ : ℝ ↦ Real.exp (-ε * ρ ^ 2)).mul
        ((continuous_const.mul (continuous_besselJ_one.comp
          (continuous_const.mul continuous_id))).mul
          (continuous_prod_besselJ_zero d))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ _
    have hJ1 : |Real.besselJ 1 (r * ρ)| ≤ 1 := by
      simpa using Real.abs_besselJ_natCast_le_one 1 (r * ρ)
    have hprod : |∏ j : Fin n, Real.besselJ 0 (d j * ρ)| ≤ 1 :=
      (Finset.abs_prod _ _).trans_le (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
        simpa using Real.abs_besselJ_natCast_le_one 0 (d j * ρ))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (by gcongr : Real.exp (-ε * ρ ^ 2) * (|r| * |Real.besselJ 1 (r * ρ)| *
      |∏ j : Fin n, Real.besselJ 0 (d j * ρ)|) ≤ Real.exp (-ε * ρ ^ 2) * (|r| * 1 * 1)).trans_eq
      (by ring)
  rw [show ∫ ρ in Set.Ioi (0 : ℝ), ((Real.exp (-ε * ρ ^ 2) *
        (r * Real.besselJ 1 (r * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ)) : ℝ) : ℂ) =
      ((∫ ρ in Set.Ioi (0 : ℝ), Real.exp (-ε * ρ ^ 2) *
        (r * Real.besselJ 1 (r * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ)) : ℝ) : ℂ) by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_r] at hC_int
  exact Complex.ofReal_injective hC_int

private lemma tendsto_mollified_kluyverBesselCDF {n : ℕ} (d : Fin n → ℝ)
    (hd : 2 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0).card) (r : ℝ) :
    Tendsto (fun m : ℕ ↦ ∫ ρ in Set.Ioi (0 : ℝ), Real.exp (-(1 / (m + 1 : ℝ)) * ρ ^ 2) *
        (r * Real.besselJ 1 (r * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ)))
      atTop (𝓝 (kluyverBesselCDF d r)) := by
  let f : ℝ → ℝ := fun ρ ↦ r * Real.besselJ 1 (r * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ)
  rw [kluyverBesselCDF_def]
  refine tendsto_integral_of_dominated_convergence (fun ρ ↦ ‖f ρ‖)
    (fun m ↦ ((by fun_prop : Continuous fun ρ : ℝ ↦ Real.exp (-(1 / (m + 1 : ℝ)) * ρ ^ 2)).mul
      ((continuous_const.mul (continuous_besselJ_one.comp
        (continuous_const.mul continuous_id))).mul
        (continuous_prod_besselJ_zero d))).aestronglyMeasurable)
    (integrableOn_kluyverBesselCDF d hd r).norm
    (fun m ↦ ae_of_all _ fun ρ ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))))
    (ae_of_all _ fun ρ ↦ by
      have h0 : Tendsto (fun m : ℕ ↦ -(1 / (m + 1 : ℝ)) * ρ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.neg).mul_const (ρ ^ 2)
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp h0).mul_const (f ρ))

/-- Exact finite-`n` Kluyver–Bessel cumulative distribution formula: whenever at least two weights
`d_j` are nonzero and `0 ≤ r`, the pushforward of `torusWalk d` gives
`P(|Z_n|² < r²) = ENNReal.ofReal (kluyverBesselCDF d r)`. -/
theorem torusLaw_torusWalk_norm_sq_lt_eq_kluyverBesselCDF {n : ℕ} (d : Fin n → ℝ)
    (hd : 2 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0).card) {r : ℝ} (hr : 0 ≤ r) :
    (torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ)
      {z : ℂ | ‖z‖ ^ 2 < r ^ 2} = ENNReal.ofReal (kluyverBesselCDF d r) := by
  let μ : Measure ℂ := (torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ)
  have : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let ε : ℕ → ℝ := fun m ↦ 1 / (m + 1 : ℝ)
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
  have hlhs_lim :
      Tendsto (fun m : ℕ ↦ ∫ z : ℂ, diskGaussianMollifier r (ε m) z ∂μ)
        atTop (𝓝 ((μ {z : ℂ | ‖z‖ < r}).toReal)) := by
    have hae : ∀ᵐ z ∂μ, ‖z‖ ≠ r := by
      rw [ae_iff]; simpa only [Metric.sphere, dist_zero_right, not_ne_iff] using
        torusLaw_torusWalk_sphere_eq_zero d hd r
    have hlim_pt : ∀ᵐ z ∂μ, Tendsto (fun m : ℕ ↦ diskGaussianMollifier r (ε m) z) atTop
        (𝓝 ({z : ℂ | ‖z‖ < r}.indicator (1 : ℂ → ℝ) z)) := by
      filter_upwards [hae] with z hz; dsimp only [ε]
      simpa [Set.indicator_apply, Set.mem_ofPred_eq] using tendsto_diskGaussianMollifier hz
    have hdom := tendsto_integral_of_dominated_convergence (fun _ : ℂ ↦ (1 : ℝ))
      (fun m ↦ (continuous_diskGaussianMollifier r (hε_pos m)).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun m ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (diskGaussianMollifier_nonneg r (hε_pos m) z)]
        exact diskGaussianMollifier_le_one r (hε_pos m) z) hlim_pt
    rwa [integral_indicator_one (isOpen_lt continuous_norm continuous_const).measurableSet,
      Measure.real_def] at hdom
  have heq : ∀ m : ℕ, ∫ z : ℂ, diskGaussianMollifier r (ε m) z ∂μ =
      ∫ ρ in Set.Ioi (0 : ℝ), Real.exp (-(ε m) * ρ ^ 2) *
        (r * Real.besselJ 1 (r * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ)) :=
    fun m ↦ integral_diskGaussianMollifier_eq d hr (hε_pos m)
  simp_rw [heq] at hlhs_lim
  have hreal_eq : (μ {z : ℂ | ‖z‖ < r}).toReal = kluyverBesselCDF d r :=
    tendsto_nhds_unique hlhs_lim (tendsto_mollified_kluyverBesselCDF d hd r)
  rw [show {z : ℂ | ‖z‖ ^ 2 < r ^ 2} = {z : ℂ | ‖z‖ < r} from
      Set.ext fun z ↦ sq_lt_sq₀ (norm_nonneg z) hr,
    ← hreal_eq, ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- Nonnegativity of `kluyverBesselCDF d r` for `0 ≤ r` whenever at least two weights `d_j` are
nonzero. -/
theorem kluyverBesselCDF_nonneg {n : ℕ} (d : Fin n → ℝ)
    (hd : 2 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0).card) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ kluyverBesselCDF d r := by
  refine ge_of_tendsto' (tendsto_mollified_kluyverBesselCDF d hd r) fun m ↦ ?_
  have hεm : 0 < (1 / (m + 1 : ℝ)) := by positivity
  exact (integral_diskGaussianMollifier_eq d hr hεm).symm ▸
    integral_nonneg fun z ↦ diskGaussianMollifier_nonneg r hεm z

/-- Time-window convergence of the finite-`n` spectral form factor CDF
(`‖sffAmplitude d E t‖ ^ 2`) to `kluyverBesselCDF d r` under `ℚ`-linearly independent energies. -/
theorem tendsto_timeWindowLaw_sff_lt_kluyverBesselCDF {n : ℕ} (d E : Fin n → ℝ)
    (hE : LinearIndependent ℚ E) (hd : 2 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0).card)
    {r : ℝ} (hr : 0 ≤ r) {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_top : Tendsto τ atTop atTop) :
    Tendsto
      (fun k ↦ (timeWindowLaw (fun t ↦ ‖sffAmplitude d E t‖ ^ 2)
        ((continuous_sffAmplitude d E).norm.pow 2).measurable (hτ_pos k) : Measure ℝ)
          (Set.Iio (r ^ 2)))
      atTop (𝓝 (ENNReal.ofReal (kluyverBesselCDF d r))) := by
  let Φ : UnitAddTorus (Fin n) → ℝ := fun θ ↦ ‖torusWalk d θ‖ ^ 2
  have hΦ : Continuous Φ := (continuous_torusWalk d).norm.pow 2
  have hfront : (torusLaw Φ hΦ.measurable : Measure ℝ) (frontier (Set.Iio (r ^ 2))) = 0 := by
    refine measure_mono_null (fun x hx ↦ by
      rw [frontier, closure_Iio, interior_Iio] at hx
      exact le_antisymm hx.1 (not_lt.mp hx.2) : frontier (Set.Iio (r ^ 2)) ⊆ {r ^ 2}) ?_
    rw [coe_torusLaw, Measure.map_apply hΦ.measurable (measurableSet_singleton _),
      show Φ ⁻¹' {r ^ 2} = torusWalk d ⁻¹' Metric.sphere 0 r from Set.ext fun θ ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_sphere,
          dist_zero_right, Φ]; exact sq_eq_sq₀ (norm_nonneg _) hr,
      ← Measure.map_apply (continuous_torusWalk d).measurable
        Metric.isClosed_sphere.measurableSet, ← coe_torusLaw]
    exact torusLaw_torusWalk_sphere_eq_zero d hd r
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (tendsto_timeWindowLaw_torusLaw hE Φ hΦ hτ_pos hτ_top) hfront
  have hlim_eq : (torusLaw Φ hΦ.measurable : Measure ℝ) (Set.Iio (r ^ 2)) =
      ENNReal.ofReal (kluyverBesselCDF d r) := by
    have hsq_m : MeasurableSet {z : ℂ | ‖z‖ ^ 2 < r ^ 2} :=
      (isOpen_lt (continuous_norm.pow 2) continuous_const).measurableSet
    rw [coe_torusLaw, Measure.map_apply hΦ.measurable measurableSet_Iio,
      show Φ ⁻¹' Set.Iio (r ^ 2) = torusWalk d ⁻¹' {z : ℂ | ‖z‖ ^ 2 < r ^ 2} by ext θ; simp [Φ],
      ← Measure.map_apply (continuous_torusWalk d).measurable hsq_m, ← coe_torusLaw]
    exact torusLaw_torusWalk_norm_sq_lt_eq_kluyverBesselCDF d hd hr
  rw [hlim_eq] at hport
  refine hport.congr fun k ↦ ?_
  simp only [coe_timeWindowLaw, show Φ ∘ torusFlow E = fun t ↦ ‖sffAmplitude d E t‖ ^ 2 from
    funext fun t ↦ by simp only [Function.comp_apply, Φ, torusWalk_torusFlow]]

/-- Time-window convergence of the finite-`n` walk squared modulus `‖walkPos d E n t‖ ^ 2` to
`kluyverBesselCDF (fun j : Fin n ↦ d j) r` under `ℚ`-linearly independent energies. -/
theorem tendsto_timeWindowLaw_walkPos_norm_sq_lt_kluyverBesselCDF {n : ℕ} (d E : ℕ → ℝ)
    (hE : LinearIndependent ℚ (fun j : Fin n ↦ E j))
    (hd : 2 ≤ (Finset.univ.filter fun j : Fin n ↦ d j ≠ 0).card)
    {r : ℝ} (hr : 0 ≤ r) {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_top : Tendsto τ atTop atTop) :
    Tendsto
      (fun k ↦ (timeWindowLaw (fun t ↦ ‖walkPos d E n t‖ ^ 2)
        (((continuous_sffAmplitude (fun j : Fin n ↦ d j) (fun j : Fin n ↦ E j)).congr
          fun t ↦ (walkPos_eq_sffAmplitude d E n t).symm).norm.pow 2).measurable
        (hτ_pos k) : Measure ℝ) (Set.Iio (r ^ 2)))
      atTop (𝓝 (ENNReal.ofReal (kluyverBesselCDF (fun j : Fin n ↦ d j) r))) := by
  refine (tendsto_timeWindowLaw_sff_lt_kluyverBesselCDF
    (fun j : Fin n ↦ d j) (fun j : Fin n ↦ E j) hE hd hr hτ_pos hτ_top).congr fun k ↦ ?_
  simp only [coe_timeWindowLaw, show (fun t ↦ ‖walkPos d E n t‖ ^ 2) =
    fun t ↦ ‖sffAmplitude (fun j : Fin n ↦ d j) (fun j : Fin n ↦ E j) t‖ ^ 2 from
    funext fun t ↦ by rw [walkPos_eq_sffAmplitude]]

/-- Fundamental theorem relating `kluyverBesselPDF` and `kluyverBesselCDF`: for `0 < a ≤ b` and at
least four nonzero weights `d_j`,
`∫ s in a..b, kluyverBesselPDF d s = kluyverBesselCDF d (√b) - kluyverBesselCDF d (√a)`. -/
theorem intervalIntegral_kluyverBesselPDF {n : ℕ} (d : Fin n → ℝ)
    (hd : 4 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0).card)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, kluyverBesselPDF d s =
      kluyverBesselCDF d (Real.sqrt b) - kluyverBesselCDF d (Real.sqrt a) := by
  obtain ⟨C, _, hC⟩ := exists_bound_kluyverBesselPDF_Ici d hd ha
  let F : ℝ → ℝ → ℝ := fun s ρ ↦
    (1 / 2 : ℝ) * (ρ * Real.besselJ 0 (Real.sqrt s * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ))
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.uIoc a b) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hint_swap : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.Ioi 0))) := by
    refine (hint_const.mul_prod (integrableOn_one_add_rpow_neg_three_halves.const_mul C)).mono'
      (continuous_const.mul ((continuous_snd.mul (continuous_besselJ_zero.comp
        ((Real.continuous_sqrt.comp continuous_fst).mul continuous_snd))).mul
        ((continuous_prod_besselJ_zero d).comp continuous_snd)) :
        Continuous fun p : ℝ × ℝ ↦ F p.1 p.2).aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_Ioi)] with p hp
    simp only [Set.mem_prod, Set.uIoc_of_le hab, Set.mem_Ioc, Set.mem_Ioi] at hp
    change ‖(1 / 2 : ℝ) * (p.2 * Real.besselJ 0 (Real.sqrt p.1 * p.2) *
        ∏ j : Fin n, Real.besselJ 0 (d j * p.2))‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hC hp.1.1.le hp.2) (by positivity)
  simp_rw [fun s ↦ show kluyverBesselPDF d s = ∫ ρ in Set.Ioi (0 : ℝ), F s ρ by
    rw [kluyverBesselPDF_def, ← integral_const_mul]]
  rw [intervalIntegral_integral_swap hint_swap]
  have hinner : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      ∫ s in a..b, F s ρ =
        (Real.sqrt b * Real.besselJ 1 (Real.sqrt b * ρ) * ∏ j : Fin n, Real.besselJ 0 (d j * ρ)) -
        (Real.sqrt a * Real.besselJ 1 (Real.sqrt a * ρ) *
          ∏ j : Fin n, Real.besselJ 0 (d j * ρ)) := fun ρ hρ ↦ by
    have hρ0 : 0 < ρ := Set.mem_Ioi.mp hρ
    rw [show (fun s : ℝ ↦ F s ρ) = fun s : ℝ ↦
        ((1 / 2 : ℝ) * ρ * Real.besselJ 0 (Real.sqrt s * ρ)) *
          (∏ j : Fin n, Real.besselJ 0 (d j * ρ)) from funext fun s ↦ by dsimp only [F]; ring,
      intervalIntegral.integral_mul_const]
    have hs_deriv : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ ↦ Real.sqrt x * Real.besselJ 1 (Real.sqrt x * ρ))
          ((1 / 2 : ℝ) * ρ * Real.besselJ 0 (Real.sqrt s * ρ)) s := fun s hs ↦ by
      rw [Set.uIcc_of_le hab] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
      have hd1 : HasDerivAt (fun x : ℝ ↦ Real.sqrt x * ρ) (ρ / (2 * Real.sqrt s)) s := by
        convert (Real.hasDerivAt_sqrt hs_pos.ne').mul_const ρ using 1; ring
      refine (((Real.hasDerivAt_mul_besselJ_one (Real.sqrt s * ρ)).comp s hd1).const_mul
        ρ⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
      · dsimp only [Function.comp_apply]; field_simp [hρ0.ne']
      · field_simp [hρ0.ne', (Real.sqrt_pos.mpr hs_pos).ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hs_deriv
      ((continuous_const.mul (continuous_besselJ_zero.comp
        (Real.continuous_sqrt.mul continuous_const))).continuousOn.intervalIntegrable)]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner,
    integral_sub (integrableOn_kluyverBesselCDF d (by omega) (Real.sqrt b))
      (integrableOn_kluyverBesselCDF d (by omega) (Real.sqrt a)),
    kluyverBesselCDF_def, kluyverBesselCDF_def]

/-- Nonnegativity of `kluyverBesselPDF d s` for `0 < s` whenever at least four weights `d_j` are
nonzero. -/
theorem kluyverBesselPDF_nonneg {n : ℕ} (d : Fin n → ℝ)
    (hd : 4 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0).card) {s : ℝ} (hs : 0 < s) :
    0 ≤ kluyverBesselPDF d s := by
  by_contra! hneg
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp
    (((continuousOn_kluyverBesselPDF d hd).continuousAt (Ioi_mem_nhds hs)).eventually
      (Iio_mem_nhds hneg))
  let η : ℝ := min (s / 2) (δ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hs) (half_pos hδ_pos)
  have ha_pos : 0 < s - η := by linarith [min_le_left (s / 2) (δ / 2)]
  have hint_neg : ∫ x in (s - η)..(s + η), kluyverBesselPDF d x < 0 := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith : s - η < s + η)
      ((continuousOn_kluyverBesselPDF d hd).mono
        (fun x hx ↦ lt_of_lt_of_le ha_pos hx.1 : Set.Icc (s - η) (s + η) ⊆ Set.Ioi 0))
      continuousOn_const (fun x hx ↦ (hδ x (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hηδ : η ≤ δ / 2 := min_le_right _ _
        constructor <;> linarith [hx.1, hx.2])).le) ⟨s, ⟨by linarith, by linarith⟩, hneg⟩
  have hint_nonneg : 0 ≤ ∫ x in (s - η)..(s + η), kluyverBesselPDF d x := by
    rw [intervalIntegral_kluyverBesselPDF d hd ha_pos (by linarith)]
    let μ : Measure ℂ := (torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ)
    have hA := torusLaw_torusWalk_norm_sq_lt_eq_kluyverBesselCDF d (by omega)
      (Real.sqrt_nonneg (s - η))
    have hB := torusLaw_torusWalk_norm_sq_lt_eq_kluyverBesselCDF d (by omega)
      (Real.sqrt_nonneg (s + η))
    rw [Real.sq_sqrt ha_pos.le] at hA; rw [Real.sq_sqrt (by linarith)] at hB
    have hsub : μ {z : ℂ | ‖z‖ ^ 2 < s - η} ≤ μ {z : ℂ | ‖z‖ ^ 2 < s + η} :=
      measure_mono fun z hz ↦ show ‖z‖ ^ 2 < s + η from lt_of_lt_of_le hz (by linarith)
    rw [hA, hB] at hsub
    linarith [(ENNReal.ofReal_le_ofReal_iff
      (kluyverBesselCDF_nonneg d (by omega) (Real.sqrt_nonneg (s + η)))).mp hsub]
  linarith

private lemma measurable_kluyverBesselPDF_pos {n : ℕ} (d : Fin n → ℝ)
    (hd : 4 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0).card) :
    Measurable (fun s : ℝ ↦ if 0 < s then kluyverBesselPDF d s else 0) :=
  (continuousOn_kluyverBesselPDF d hd).measurable_piecewise continuousOn_const measurableSet_Ioi

private lemma withDensity_kluyverBesselPDF_Ioc_eq {n : ℕ} (d : Fin n → ℝ)
    (hd : 4 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0).card) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (volume.withDensity (fun s : ℝ ↦
      ENNReal.ofReal (if 0 < s then kluyverBesselPDF d s else 0))) (Set.Ioc a b) =
      ENNReal.ofReal (∫ s in a..b, kluyverBesselPDF d s) := by
  rw [withDensity_apply _ measurableSet_Ioc]
  have hint : IntegrableOn (kluyverBesselPDF d) (Set.Ioc a b) :=
    ((continuousOn_kluyverBesselPDF d hd).mono
      (fun _ hx ↦ lt_of_lt_of_le ha hx.1 : Set.Icc a b ⊆ Set.Ioi 0)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [setLIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ by
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (lt_of_lt_of_le ha hs.1.le) hnot]),
    ← ofReal_integral_eq_lintegral_ofReal hint (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact kluyverBesselPDF_nonneg d hd (lt_of_lt_of_le ha hs.1.le)),
    intervalIntegral.integral_of_le hab]

/-- Exact finite-`n` Kluyver–Bessel probability density theorem (with the density variable `s`
matching `√s` in the Hankel integral): whenever at least four weights `d_j` are nonzero, the law
of `|Z_n|²` has Lebesgue density `s ↦ if 0 < s then kluyverBesselPDF d s else 0`. -/
theorem map_norm_sq_torusLaw_torusWalk_eq_withDensity {n : ℕ} (d : Fin n → ℝ)
    (hd : 4 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0).card) :
    ((torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ).map
        (fun z : ℂ ↦ ‖z‖ ^ 2)) =
      volume.withDensity
        (fun s : ℝ ↦ ENNReal.ofReal (if 0 < s then kluyverBesselPDF d s else 0)) := by
  let μ : Measure ℂ := (torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ)
  let μ_sq : Measure ℝ := μ.map (fun z : ℂ ↦ ‖z‖ ^ 2)
  let ρ : ℝ → ℝ := fun s ↦ if 0 < s then kluyverBesselPDF d s else 0
  let ν : Measure ℝ := volume.withDensity (fun s : ℝ ↦ ENNReal.ofReal (ρ s))
  have : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hmap_m : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := (continuous_norm.pow 2).measurable
  have h2 : 2 ≤ (Finset.univ.filter fun j ↦ d j ≠ 0).card := by omega
  have hμ_Iic0 : μ_sq (Set.Iic 0) = 0 := by
    rw [Measure.map_apply hmap_m measurableSet_Iic,
      show (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' Set.Iic 0 = Metric.sphere 0 0 from Set.ext fun z ↦ by
        simp only [Set.mem_preimage, Set.mem_Iic, Metric.mem_sphere, dist_zero_right]
        exact ⟨fun hz ↦ sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)), fun hz ↦ by simp [hz]⟩]
    exact torusLaw_torusWalk_sphere_eq_zero d h2 0
  have hν_Iic0 : ν (Set.Iic 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic, setLIntegral_eq_zero_iff measurableSet_Iic
      (measurable_kluyverBesselPDF_pos d hd).ennreal_ofReal]
    filter_upwards with s hs
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Set.mem_Iic.mp hs)),
      ENNReal.ofReal_zero]
  have hIco_eq : ∀ a b : ℝ, 0 < a → a ≤ b → μ_sq (Set.Ico a b) = ν (Set.Ico a b) := by
    intro a b ha hab
    have hμ_lt : ∀ {c : ℝ}, 0 ≤ c →
        μ_sq (Set.Iio c) = ENNReal.ofReal (kluyverBesselCDF d (Real.sqrt c)) := fun {c} hc ↦ by
      rw [Measure.map_apply hmap_m measurableSet_Iio,
        show (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' Set.Iio c = {z : ℂ | ‖z‖ ^ 2 < (Real.sqrt c) ^ 2} by
          ext z; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq, Real.sq_sqrt hc]]
      exact torusLaw_torusWalk_norm_sq_lt_eq_kluyverBesselCDF d h2 (Real.sqrt_nonneg c)
    have hμ_Ico : μ_sq (Set.Ico a b) =
        ENNReal.ofReal (kluyverBesselCDF d (Real.sqrt b) - kluyverBesselCDF d (Real.sqrt a)) := by
      have : IsProbabilityMeasure μ_sq :=
        (Measure.isProbabilityMeasure_map_iff hmap_m.aemeasurable).mpr inferInstance
      rw [← show Set.Iio b \ Set.Iio a = Set.Ico a b from Set.ext fun x ↦ by
          simp only [Set.mem_sdiff, Set.mem_Iio, not_lt, Set.mem_Ico]; tauto,
        MeasureTheory.measure_sdiff (Set.Iio_subset_Iio hab) nullMeasurableSet_Iio
          (measure_ne_top μ_sq _), hμ_lt (ha.trans_le hab).le, hμ_lt ha.le,
        ← ENNReal.ofReal_sub _ (kluyverBesselCDF_nonneg d h2 (Real.sqrt_nonneg a))]
    have hν_Ico : ν (Set.Ico a b) = ENNReal.ofReal (∫ s in a..b, kluyverBesselPDF d s) := by
      rw [withDensity_apply _ measurableSet_Ico, Measure.restrict_congr_set Ico_ae_eq_Ioc,
        ← withDensity_apply _ measurableSet_Ioc]
      exact withDensity_kluyverBesselPDF_Ioc_eq d hd ha hab
    rw [hμ_Ico, hν_Ico, intervalIntegral_kluyverBesselPDF d hd ha hab]
  refine Measure.ext_of_Iic μ_sq ν fun b ↦ ?_
  rcases le_or_gt b 0 with hb | hb
  · rw [measure_mono_null (Set.Iic_subset_Iic.mpr hb) hμ_Iic0,
      measure_mono_null (Set.Iic_subset_Iic.mpr hb) hν_Iic0]
  · let a_seq : ℕ → ℝ := fun k ↦ b / (k + 2 : ℝ)
    have ha_pos : ∀ k : ℕ, 0 < a_seq k := fun k ↦ by dsimp only [a_seq]; positivity
    have hIoo_eq : Set.Ioo (0 : ℝ) b = ⋃ k : ℕ, Set.Ico (a_seq k) b := by
      ext x; simp only [Set.mem_Ioo, Set.mem_iUnion, Set.mem_Ico]; constructor
      · rintro ⟨hx0, hxb⟩; obtain ⟨k, hk⟩ := exists_nat_gt (b / x)
        refine ⟨k, ?_, hxb⟩; dsimp only [a_seq]; rw [div_le_iff₀ (by positivity)]
        nlinarith [(div_lt_iff₀ hx0).mp hk]
      · rintro ⟨k, hkx, hxb⟩; exact ⟨lt_of_lt_of_le (ha_pos k) hkx, hxb⟩
    have hmono_sets : Monotone (fun k : ℕ ↦ Set.Ico (a_seq k) b) := fun _ _ hmn ↦
      Set.Ico_subset_Ico (div_le_div_of_nonneg_left hb.le (by positivity) (by gcongr)) le_rfl
    have hIoo_eq_meas : μ_sq (Set.Ioo 0 b) = ν (Set.Ioo 0 b) := by
      rw [hIoo_eq, hmono_sets.measure_iUnion, hmono_sets.measure_iUnion]; congr 1; ext k
      exact hIco_eq (a_seq k) b (ha_pos k)
        (div_le_self hb.le (by exact_mod_cast (by omega : 1 ≤ k + 2)))
    have hsplit : Set.Iic b = (Set.Iic 0 ∪ Set.Ioo 0 b) ∪ {b} := Set.ext fun x ↦ by
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      exact ⟨fun hxb ↦ (lt_or_eq_of_le hxb).elim (fun hlt ↦ (le_or_gt x 0).elim
        (fun h ↦ Or.inl (Or.inl h)) (fun h ↦ Or.inl (Or.inr ⟨h, hlt⟩))) (fun rfl ↦ Or.inr rfl),
        fun h ↦ by rcases h with (hx0 | ⟨_, hxb⟩) | rfl <;> linarith⟩
    have hd1 : Disjoint (Set.Iic 0) (Set.Ioo 0 b) := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
      linarith [Set.mem_Iic.mp hx1, (Set.mem_Ioo.mp hx2).1]
    have hd2 : Disjoint (Set.Iic 0 ∪ Set.Ioo 0 b) {b} :=
      Set.disjoint_singleton_right.mpr fun h ↦ by
        rcases h with h1 | h2 <;> [linarith [Set.mem_Iic.mp h1]; linarith [(Set.mem_Ioo.mp h2).2]]
    have hμ_sing : μ_sq {b} = 0 := by
      rw [Measure.map_apply hmap_m (measurableSet_singleton b),
        show (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' {b} = Metric.sphere 0 (Real.sqrt b) from Set.ext fun z ↦ by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_sphere, dist_zero_right]
          exact ⟨fun h ↦ (sq_eq_sq₀ (norm_nonneg z) (Real.sqrt_nonneg b)).mp
              (h.trans (Real.sq_sqrt hb.le).symm), fun h ↦ by rw [h, Real.sq_sqrt hb.le]⟩]
      exact torusLaw_torusWalk_sphere_eq_zero d h2 (Real.sqrt b)
    have hν_sing : ν {b} = 0 := withDensity_absolutelyContinuous volume _ (by simp)
    rw [hsplit, measure_union hd2 (measurableSet_singleton b),
      measure_union hd1 measurableSet_Ioo, measure_union hd2 (measurableSet_singleton b),
      measure_union hd1 measurableSet_Ioo, hμ_Iic0, hν_Iic0, zero_add, zero_add, hμ_sing,
      hν_sing, add_zero, add_zero, hIoo_eq_meas]

/-! ### Source erratum and regime-sharpness statements -/

private lemma torusHaarMeasure_pos_of_open_nonempty {n : ℕ} {U : Set (UnitAddTorus (Fin n))}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < torusHaarMeasure n U := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := hne
  have hmem := hU.mem_nhds hθ₀
  rw [nhds_pi, Filter.mem_pi] at hmem
  rcases hmem with ⟨I, _, V, hV_mem, hV_sub⟩
  let W : Fin n → Set UnitAddCircle := fun j ↦ if _ : j ∈ I then interior (V j) else Set.univ
  have hW_pos : ∀ j : Fin n, 0 < (AddCircle.haarAddCircle : Measure UnitAddCircle) (W j) := by
    intro j; dsimp only [W]; split_ifs with hj
    · exact isOpen_interior.measure_pos AddCircle.haarAddCircle
        ⟨θ₀ j, mem_of_mem_nhds (interior_mem_nhds.mpr (hV_mem j))⟩
    · simp
  have hpi : torusHaarMeasure n (Set.univ.pi W) =
      ∏ j : Fin n, (AddCircle.haarAddCircle : Measure UnitAddCircle) (W j) := by
    rw [torusHaarMeasure_def]
    exact Measure.pi_pi (fun _ : Fin n ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) W
  refine lt_of_lt_of_le (hpi ▸ pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦
    (hW_pos j).ne')) (measure_mono fun θ hθ ↦ hV_sub fun j hj ↦ ?_)
  have hmemW := hθ j (Set.mem_univ j); dsimp only [W] at hmemW; split_ifs at hmemW
  exact interior_subset hmemW

private lemma fourier_neg_one_one_fourth :
    fourier (-1 : ℤ) ((1 / 4 : ℝ) : UnitAddCircle) = -Complex.I := by
  rw [fourier_coe_apply, Complex.ofReal_one, div_one,
    show 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ) =
      ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp

private lemma fourier_neg_one_five_twelfths :
    fourier (-1 : ℤ) ((5 / 12 : ℝ) : UnitAddCircle) =
      (-(Real.sqrt 3 / 2) : ℂ) - (1 / 2 : ℂ) * Complex.I := by
  rw [fourier_coe_apply, Complex.ofReal_one, div_one,
    show 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * ((5 / 12 : ℝ) : ℂ) =
      ((-(5 * Real.pi / 6) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show Real.cos (-(5 * Real.pi / 6)) = -Real.sqrt 3 / 2 by
      rw [Real.cos_neg, show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_six]; ring,
    show Real.sin (-(5 * Real.pi / 6)) = -(1 / 2) by
      rw [Real.sin_neg, show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_six]]
  push_cast; ring

/-- Counterexample witnessing the printed LHS variable discrepancy (`P_{|Z_n|^2}(r)` vs RHS `√s`
where `s = r²`) for `d = ![1, 1, 1, 1] : Fin 4 → ℝ`:
- `kluyverBesselPDF d` vanishes everywhere and a.e. on `(16, 25)` because `|Z_4|² ≤ 16`;
- the pushforward law of `|Z_4|²` gives positive mass to `(4, 9)` (with
  `∫ s in 4..9, kluyverBesselPDF d s > 0`) and to `(4, 5)`, whereas replacing `s` by `r²` in the
  RHS density vanishes on `(4, 5)`. -/
theorem counterexample_appendix_B_pdf_variable :
    let d : Fin 4 → ℝ := ![1, 1, 1, 1]
    (∀ s ∈ Set.Ioo (16 : ℝ) 25, kluyverBesselPDF d s = 0) ∧
    (kluyverBesselPDF d =ᵐ[volume.restrict (Set.Ioo (16 : ℝ) 25)] 0) ∧
    0 < ((torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ).map
        (fun z : ℂ ↦ ‖z‖ ^ 2)) (Set.Ioo (4 : ℝ) 9) ∧
    0 < ∫ s in (4 : ℝ)..9, kluyverBesselPDF d s ∧
    ((torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ).map
        (fun z : ℂ ↦ ‖z‖ ^ 2)) ≠
      volume.withDensity (fun r : ℝ ↦
        ENNReal.ofReal (if 0 < r then kluyverBesselPDF d (r ^ 2) else 0)) := by
  intro d
  have hd : 4 ≤ (Finset.univ.filter fun j : Fin 4 ↦ d j ≠ 0).card := by
    rw [Finset.filter_true_of_mem fun j _ ↦ by fin_cases j <;> simp [d], Finset.card_fin]
  have hdens := map_norm_sq_torusLaw_torusWalk_eq_withDensity d hd
  have hsq_m : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := (continuous_norm.pow 2).measurable
  have hnorm_le : ∀ θ : UnitAddTorus (Fin 4), ‖torusWalk d θ‖ ^ 2 ≤ 16 := fun θ ↦ by
    have h1 : ‖torusWalk d θ‖ ≤ 4 := by
      rw [torusWalk_def]; refine (norm_sum_le _ _).trans_eq ?_
      have hsum : (∑ j : Fin 4, ‖(d j : ℂ) * fourier (-1 : ℤ) (θ j)‖) = ∑ j : Fin 4, |d j| :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, fourier_apply,
            Circle.norm_coe, mul_one]
      rw [hsum]; simp [Fin.sum_univ_four, d]; norm_num
    nlinarith [norm_nonneg (torusWalk d θ)]
  have hnull_16_25 :
      ((torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ).map
        (fun z : ℂ ↦ ‖z‖ ^ 2)) (Set.Ioo (16 : ℝ) 25) = 0 := by
    rw [Measure.map_apply hsq_m measurableSet_Ioo, coe_torusLaw,
      Measure.map_apply (continuous_torusWalk d).measurable (measurableSet_Ioo.preimage hsq_m),
      show (torusWalk d ⁻¹' ((fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' Set.Ioo (16 : ℝ) 25)) = ∅ from
        Set.eq_empty_of_forall_notMem fun θ hgt ↦ by linarith [hgt.1, hnorm_le θ], measure_empty]
  have hae_zero : kluyverBesselPDF d =ᵐ[volume.restrict (Set.Ioo (16 : ℝ) 25)] 0 := by
    rw [hdens, withDensity_apply _ measurableSet_Ioo, setLIntegral_eq_zero_iff measurableSet_Ioo
      (measurable_kluyverBesselPDF_pos d hd).ennreal_ofReal,
      Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at *
    filter_upwards [hnull_16_25] with s hs_eq hs_mem
    have hs_pos : 0 < s := by linarith [hs_mem.1]
    have h0 := hs_eq hs_mem
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_pos h, ENNReal.ofReal_eq_zero] at h0
    exact le_antisymm h0 (kluyverBesselPDF_nonneg d hd hs_pos)
  have hvanish : ∀ s ∈ Set.Ioo (16 : ℝ) 25, kluyverBesselPDF d s = 0 := by
    intro s hs; by_contra hne
    have hpos : 0 < kluyverBesselPDF d s :=
      lt_of_le_of_ne (kluyverBesselPDF_nonneg d hd (by linarith [hs.1])) (Ne.symm hne)
    have hopen : IsOpen {x : ℝ | x ∈ Set.Ioo (16 : ℝ) 25 ∧ 0 < kluyverBesselPDF d x} := by
      rw [show {x : ℝ | x ∈ Set.Ioo (16 : ℝ) 25 ∧ 0 < kluyverBesselPDF d x} =
          Set.Ioo (16 : ℝ) 25 ∩ (Set.Ioi 0 ∩ (kluyverBesselPDF d ⁻¹' Set.Ioi 0)) from
        Set.ext fun x ↦ by
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
          exact ⟨fun h ↦ ⟨h.1, by linarith [h.1.1], h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩]
      exact isOpen_Ioo.inter ((continuousOn_kluyverBesselPDF d hd).isOpen_inter_preimage
        isOpen_Ioi isOpen_Ioi)
    have hvol_pos : 0 < (volume.restrict (Set.Ioo (16 : ℝ) 25))
        {x : ℝ | x ∈ Set.Ioo (16 : ℝ) 25 ∧ 0 < kluyverBesselPDF d x} := by
      rw [Measure.restrict_apply hopen.measurableSet, Set.inter_eq_left.mpr
        fun x (hx : x ∈ {y : ℝ | y ∈ Set.Ioo (16 : ℝ) 25 ∧ 0 < kluyverBesselPDF d y}) ↦ hx.1]
      exact hopen.measure_pos volume ⟨s, hs, hpos⟩
    have hzero_set : (volume.restrict (Set.Ioo (16 : ℝ) 25))
        {x : ℝ | kluyverBesselPDF d x ≠ 0} = 0 := by
      rw [Filter.EventuallyEq] at hae_zero; simpa only [Pi.zero_apply, ae_iff] using hae_zero
    exact hvol_pos.not_ge (hzero_set ▸ measure_mono fun (_ : ℝ) hx ↦ hx.2.ne')
  have hpos_open : ∀ {a b : ℝ},
      (∃ θ : UnitAddTorus (Fin 4), ‖torusWalk d θ‖ ^ 2 ∈ Set.Ioo a b) →
      0 < ((torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ).map
        (fun z : ℂ ↦ ‖z‖ ^ 2)) (Set.Ioo a b) := fun ⟨θ, hθ⟩ ↦ by
    rw [Measure.map_apply hsq_m measurableSet_Ioo, coe_torusLaw,
      Measure.map_apply (continuous_torusWalk d).measurable (measurableSet_Ioo.preimage hsq_m)]
    exact torusHaarMeasure_pos_of_open_nonempty
      ((isOpen_Ioo.preimage (continuous_norm.pow 2)).preimage (continuous_torusWalk d)) ⟨θ, hθ⟩
  let θ₁ : UnitAddTorus (Fin 4) :=
    ![0, 0, ((1 / 4 : ℝ) : UnitAddCircle), ((1 / 4 : ℝ) : UnitAddCircle)]
  have hθ₁ : ‖torusWalk d θ₁‖ ^ 2 ∈ Set.Ioo (4 : ℝ) 9 := by
    have hw : torusWalk d θ₁ = 2 - 2 * Complex.I := by
      rw [torusWalk_def, Fin.sum_univ_four]
      change ((1 : ℝ) : ℂ) * fourier (-1 : ℤ) (0 : UnitAddCircle) +
        ((1 : ℝ) : ℂ) * fourier (-1 : ℤ) 0 + ((1 : ℝ) : ℂ) * fourier (-1 : ℤ)
          ((1 / 4 : ℝ) : UnitAddCircle) + ((1 : ℝ) : ℂ) * fourier (-1 : ℤ)
          ((1 / 4 : ℝ) : UnitAddCircle) = 2 - 2 * Complex.I
      rw [fourier_eval_zero (-1), fourier_neg_one_one_fourth]; push_cast; ring
    rw [hw, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
  have hpos_4_9 := hpos_open ⟨θ₁, hθ₁⟩
  have hint_4_9 : 0 < ∫ s in (4 : ℝ)..9, kluyverBesselPDF d s := by
    have h49_meas :
        ((torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ).map
          (fun z : ℂ ↦ ‖z‖ ^ 2)) (Set.Ioo (4 : ℝ) 9) =
          ENNReal.ofReal (∫ s in (4 : ℝ)..9, kluyverBesselPDF d s) := by
      rw [hdens, withDensity_apply _ measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← withDensity_apply _ measurableSet_Ioc]
      exact withDensity_kluyverBesselPDF_Ioc_eq d hd (by norm_num) (by norm_num)
    rwa [h49_meas, ENNReal.ofReal_pos] at hpos_4_9
  let θ₂ : UnitAddTorus (Fin 4) := ![0, 0, 0, ((5 / 12 : ℝ) : UnitAddCircle)]
  have hθ₂ : ‖torusWalk d θ₂‖ ^ 2 ∈ Set.Ioo (4 : ℝ) 5 := by
    have hw : torusWalk d θ₂ = (3 - Real.sqrt 3 / 2 : ℝ) - (1 / 2 : ℂ) * Complex.I := by
      rw [torusWalk_def, Fin.sum_univ_four]
      change ((1 : ℝ) : ℂ) * fourier (-1 : ℤ) (0 : UnitAddCircle) +
        ((1 : ℝ) : ℂ) * fourier (-1 : ℤ) 0 + ((1 : ℝ) : ℂ) * fourier (-1 : ℤ) 0 +
        ((1 : ℝ) : ℂ) * fourier (-1 : ℤ) ((5 / 12 : ℝ) : UnitAddCircle) = _
      rw [fourier_eval_zero (-1), fourier_neg_one_five_twelfths]; push_cast; ring
    have hnorm : ‖torusWalk d θ₂‖ ^ 2 = 10 - 3 * Real.sqrt 3 := by
      rw [hw, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hnorm]
    exact ⟨by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3],
      by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]⟩
  have hbad_neq :
      ((torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ).map
          (fun z : ℂ ↦ ‖z‖ ^ 2)) ≠
        volume.withDensity (fun r : ℝ ↦
          ENNReal.ofReal (if 0 < r then kluyverBesselPDF d (r ^ 2) else 0)) := by
    intro heq
    have hval := congrArg (fun ν : Measure ℝ ↦ ν (Set.Ioo (4 : ℝ) 5)) heq
    rw [withDensity_apply _ measurableSet_Ioo,
      setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ 0) (fun r hr ↦ by
        have hr0 : 0 < r := by linarith [hr.1]
        dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr0 h,
          hvanish (r ^ 2) ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩, ENNReal.ofReal_zero]),
      lintegral_zero] at hval
    exact (hpos_open ⟨θ₂, hθ₂⟩).ne' hval
  exact ⟨hvanish, hae_zero, hpos_open ⟨θ₁, hθ₁⟩, hint_4_9, hbad_neq⟩

/-- Regime sharpness at `n = 1`: for `d = ![1] : Fin 1 → ℝ`, the squared modulus `|Z_1|²` pushes
forward to the Dirac mass `Measure.dirac 1` and therefore has no Lebesgue density. -/
theorem not_hasPDF_torusWalk_norm_sq_one :
    ((torusLaw (torusWalk (![1] : Fin 1 → ℝ))
        (continuous_torusWalk (![1] : Fin 1 → ℝ)).measurable : Measure ℂ).map
        (fun z : ℂ ↦ ‖z‖ ^ 2) = Measure.dirac (1 : ℝ)) ∧
      ¬ HasPDF (fun θ : UnitAddTorus (Fin 1) ↦ ‖torusWalk (![1] : Fin 1 → ℝ) θ‖ ^ 2)
        (torusHaarMeasure 1) volume := by
  let d : Fin 1 → ℝ := ![1]
  have : IsProbabilityMeasure (torusHaarMeasure 1) := isProbabilityMeasure_torusHaarMeasure 1
  have hsq_m : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := (continuous_norm.pow 2).measurable
  have hmap_dirac :
      ((torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ).map
        (fun z : ℂ ↦ ‖z‖ ^ 2)) = Measure.dirac (1 : ℝ) := by
    rw [coe_torusLaw, Measure.map_map hsq_m (continuous_torusWalk d).measurable,
      show ((fun z : ℂ ↦ ‖z‖ ^ 2) ∘ torusWalk d) = fun _ ↦ (1 : ℝ) from funext fun θ ↦ by
        dsimp only [Function.comp_apply]; rw [torusWalk_def, Fin.sum_univ_one]
        simp [d, fourier_apply],
      Measure.map_const, measure_univ, one_smul]
  refine ⟨hmap_dirac, fun hpdf ↦ ?_⟩
  have hac := hpdf.absolutelyContinuous
  rw [show (torusHaarMeasure 1).map (fun θ ↦ ‖torusWalk d θ‖ ^ 2) = Measure.dirac (1 : ℝ) by
    simpa [coe_torusLaw, Measure.map_map hsq_m (continuous_torusWalk d).measurable,
      Function.comp_def] using hmap_dirac] at hac
  simpa using hac (@Real.volume_singleton 1)

end Papers.arxiv_2505_05199
