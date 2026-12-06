module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Güler, Magdalena Toda,
   "Henneberg-Type Minimal Immersions in $\mathbb{R}^4$", arXiv:2512.07852 (v2),
   https://arxiv.org/abs/2512.07852. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07852.OrderOneOne

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Explicit Example $\mathcal{H}_{(1,1)}$, Conformal Factor at $\lambda = 1 + \mathrm{i}$,
and Integral-Free Algebraic Seeds

Formalization of the Section 3.3 Example and Section 4 of
`Henneberg_arXiv_corrected.tex` (`arXiv:2512.07852v2`), together
with the branch-locus polynomial factorization for the $\lambda = 1 + \mathrm{i}$ conformal factor:

1. **Section 3.3 Example ($\mathcal{H}_{(1,1)}$ at $\lambda = 1 + \mathrm{i}$,
   `example32Cartesian`, `example32Polar`)**: Cartesian and polar parametrizations in `ℝ⁴`, exact
   agreement with `henneberg11Surface (1 + Complex.I)`, and Cartesian-to-polar equivalence
   (`Henneberg_arXiv_corrected.tex`, lines 569–614).
2. **Conformal metric factor at $\lambda = 1 + \mathrm{i}$ (`branchPolySumSq`,
   `henneberg11_one_add_I_metric_factor`)**:
   polynomial identity
   `u⁸ + 4u⁶v² + 6u⁴v⁴ + 4u²v⁶ + v⁸ - 2u⁴ - 2v⁴ + 12u²v² + 1 = ((u² + v²)² - 1)² + (4uv)²`,
   characterization of its zero locus as the fourth roots of unity `ω⁴ = 1`, and exact conformal
   factor `(|f(ω)|² / 4) (1 + 6 r² + 5 r⁴)` for `λ = 1 + i`
   (`Henneberg_arXiv_corrected.tex`, lines 482–486, Proposition 3.4).
3. **Section 4 (Integral-free Toda--Güler algebraic seed `hennebergAlgebraicSeed`)**:
   explicit algebraic seed `Φ_{(m,n)}(ω) = 2 / ((m+n-1)(m+n)(m+n+1)) (ω^(m+n+1) + ω^(-m-n+1))`,
   specialization `Φ(ω) = (1/3)(ω³ + ω⁻¹)` for `m = n = 1`, third derivative recovery of
   `f(ω) = 2 (ω^(m+n-2) - ω^(-(m+n+2)))`, identification of `todaGulerSeedCurve` with
   `hennebergAddendumBCurve`, seed recovery `todaGulerSeed_recovery_hennebergAlgebraicSeed`,
   vanishing fourth coordinate at `λ = 0` (`hennebergAlgebraicSeed_zero_three`), and
   minimality `TauCeti.IsMinimalAt` (`Henneberg_arXiv_corrected.tex`, lines 778–851).

## Main declarations

- `Papers.arxiv_2512_07852.example32Cartesian`, `Papers.arxiv_2512_07852.example32Polar`,
  `Papers.arxiv_2512_07852.henneberg11Surface_one_add_I_eq_example32Cartesian`,
  `Papers.arxiv_2512_07852.example32Cartesian_polar`.
- `Papers.arxiv_2512_07852.branchPolyExpanded`, `Papers.arxiv_2512_07852.branchPolySumSq`,
  `Papers.arxiv_2512_07852.branchPolyExpanded_eq_sumSq`,
  `Papers.arxiv_2512_07852.branchPolySumSq_eq_zero_iff`,
  `Papers.arxiv_2512_07852.henneberg11_one_add_I_metric_factor`.
- `Papers.arxiv_2512_07852.hennebergAlgebraicSeed`,
  `Papers.arxiv_2512_07852.hennebergSeedDeriv1`,
  `Papers.arxiv_2512_07852.hennebergSeedDeriv2`,
  `Papers.arxiv_2512_07852.hennebergAlgebraicSeed_one_one`,
  `Papers.arxiv_2512_07852.todaGulerSeedCurve_hennebergAlgebraicSeed_eq_addendumB`,
  `Papers.arxiv_2512_07852.isMinimalAt_hennebergAlgebraicSeed`,
  `Papers.arxiv_2512_07852.hennebergAlgebraicSeed_zero_three`,
  `Papers.arxiv_2512_07852.todaGulerSeed_recovery_hennebergAlgebraicSeed`.

## Source correspondence

- `Henneberg_arXiv_corrected.tex` (`arXiv:2512.07852v2`):
  - Section 3.3, Example (lines 569–614): `example32Cartesian`, `example32Polar`,
    `henneberg11Surface_one_add_I_eq_example32Cartesian`, `example32Cartesian_polar`.
  - Section 3.3, conformal factor at `λ = 1 + i` (lines 482–486, Proposition 3.4):
    `branchPolyExpanded`, `branchPolySumSq`, `branchPolyExpanded_eq_sumSq`,
    `branchPolySumSq_eq_zero_iff`, `henneberg11_one_add_I_metric_factor`.
  - Section 4 (Integral-Free Toda--Güler Representation, lines 778–851): `hennebergAlgebraicSeed`,
    `hennebergSeedDeriv1`, `hennebergSeedDeriv2`, `hennebergAlgebraicSeed_one_one`,
    `todaGulerSeedCurve_hennebergAlgebraicSeed_eq_addendumB`,
    `isMinimalAt_hennebergAlgebraicSeed`, `hennebergAlgebraicSeed_zero_three`, and
    `todaGulerSeed_recovery_hennebergAlgebraicSeed`, alongside
    `MinimalSurface.todaGulerSeedCurve`, `MinimalSurface.hasDerivAt_todaGulerSeedCurve`,
    `MinimalSurface.todaGulerSeed_recovery`, and `MinimalSurface.todaGulerSeedCurve_zero_three`.
-/

public section

open MinimalSurface WithLp
open scoped RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2512_07852

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-! ### Multiple-angle trigonometric helpers via De Moivre's formula -/

section TrigHelpers

private lemma de_moivre (th : ℝ) (n : ℕ) :
    ((Real.cos th : ℂ) + (Real.sin th : ℂ) * Complex.I) ^ n =
      (Real.cos ((n : ℝ) * th) : ℂ) + (Real.sin ((n : ℝ) * th) : ℂ) * Complex.I := by
  rw [← Complex.exp_ofReal_mul_I, ← Complex.exp_nat_mul]
  have h : (n : ℂ) * ((th : ℂ) * Complex.I) = (((n : ℝ) * th : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I]

private lemma de_moivre_re (th : ℝ) (n : ℕ) :
    (((Real.cos th : ℂ) + (Real.sin th : ℂ) * Complex.I) ^ n).re = Real.cos ((n : ℝ) * th) := by
  have h := congrArg Complex.re (de_moivre th n)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at h
  exact h

private lemma de_moivre_im (th : ℝ) (n : ℕ) :
    (((Real.cos th : ℂ) + (Real.sin th : ℂ) * Complex.I) ^ n).im = Real.sin ((n : ℝ) * th) := by
  have h := congrArg Complex.im (de_moivre th n)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add] at h
  simpa only [add_zero] using h

private lemma cos_two_mul_eq (th : ℝ) :
    Real.cos (2 * th) = Real.cos th ^ 2 - Real.sin th ^ 2 := by
  have h := de_moivre_re th 2
  rw [Nat.cast_ofNat] at h
  rw [← h]
  simp only [pow_succ, pow_zero, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im]
  ring

private lemma sin_two_mul_eq (th : ℝ) :
    Real.sin (2 * th) = 2 * Real.sin th * Real.cos th := by
  have h := de_moivre_im th 2
  rw [Nat.cast_ofNat] at h
  rw [← h]
  simp only [pow_succ, pow_zero, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im]
  ring

private lemma cos_three_mul_eq (th : ℝ) :
    Real.cos (3 * th) = Real.cos th ^ 3 - 3 * Real.cos th * Real.sin th ^ 2 := by
  have h := de_moivre_re th 3
  rw [Nat.cast_ofNat] at h
  rw [← h]
  simp only [pow_succ, pow_zero, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im]
  ring

private lemma sin_three_mul_eq (th : ℝ) :
    Real.sin (3 * th) = 3 * Real.cos th ^ 2 * Real.sin th - Real.sin th ^ 3 := by
  have h := de_moivre_im th 3
  rw [Nat.cast_ofNat] at h
  rw [← h]
  simp only [pow_succ, pow_zero, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im]
  ring

end TrigHelpers

/-! ### Section 3.3 Example: $\mathcal{H}_{(1,1)}$ at $\lambda = 1 + \mathrm{i}$
(Cartesian and Polar) -/

section Example32

/-- Cartesian parametrization of $\mathcal{H}_{(1,1)}$ at `λ = 1 + i`
(`Henneberg_arXiv_corrected.tex`, lines 569–590). -/
@[expose, nolint defsWithUnderscore] def example32Cartesian (u v : ℝ) : ℝ⁴ :=
  let r2 := u ^ 2 + v ^ 2
  WithLp.toLp 2
    ![u - 1 / 3 * (u ^ 3 - 3 * u * v ^ 2) - u / r2 + (u ^ 3 - 3 * u * v ^ 2) / (3 * r2 ^ 3) +
        2 / 3 * (3 * u ^ 2 * v - v ^ 3) - 2 * v / r2,
      -v - 1 / 3 * (3 * u ^ 2 * v - v ^ 3) + v / r2 + (3 * u ^ 2 * v - v ^ 3) / (3 * r2 ^ 3) -
        2 / 3 * (u ^ 3 - 3 * u * v ^ 2) - 2 * u / r2,
      (u ^ 2 - v ^ 2) * (1 + 1 / r2 ^ 2),
      (u ^ 2 - v ^ 2) * (1 + 1 / r2 ^ 2) - 2 * u * v * (1 - 1 / r2 ^ 2)]

/-- Unfolding identity for `example32Cartesian`. -/
theorem example32Cartesian_def (u v : ℝ) :
    example32Cartesian u v =
      let r2 := u ^ 2 + v ^ 2
      WithLp.toLp 2
        ![u - 1 / 3 * (u ^ 3 - 3 * u * v ^ 2) - u / r2 + (u ^ 3 - 3 * u * v ^ 2) / (3 * r2 ^ 3) +
            2 / 3 * (3 * u ^ 2 * v - v ^ 3) - 2 * v / r2,
          -v - 1 / 3 * (3 * u ^ 2 * v - v ^ 3) + v / r2 + (3 * u ^ 2 * v - v ^ 3) / (3 * r2 ^ 3) -
            2 / 3 * (u ^ 3 - 3 * u * v ^ 2) - 2 * u / r2,
          (u ^ 2 - v ^ 2) * (1 + 1 / r2 ^ 2),
          (u ^ 2 - v ^ 2) * (1 + 1 / r2 ^ 2) - 2 * u * v * (1 - 1 / r2 ^ 2)] := rfl

/-- `henneberg11Surface (1 + Complex.I) !₂[u, v]` coincides with `example32Cartesian u v`. -/
theorem henneberg11Surface_one_add_I_eq_example32Cartesian (u v : ℝ) :
    henneberg11Surface (1 + Complex.I) !₂[u, v] = example32Cartesian u v := by
  have h1i : (1 + Complex.I : ℂ) = ⟨1, 1⟩ := by apply Complex.ext <;> simp
  rw [h1i, henneberg11Surface_eq_realParam]
  ext k
  fin_cases k
  · rw [henneberg11RealParam_def]; simp [example32Cartesian]; ring
  · rw [henneberg11RealParam_def]; simp [example32Cartesian]; ring
  · rw [henneberg11RealParam_def]; simp [example32Cartesian]
  · rw [henneberg11RealParam_def]; simp [example32Cartesian]

/-- Polar parametrization of $\mathcal{H}_{(1,1)}$ at `λ = 1 + i`
(`Henneberg_arXiv_corrected.tex`, lines 591–613). -/
@[expose, nolint defsWithUnderscore] def example32Polar (r th : ℝ) : ℝ⁴ :=
  WithLp.toLp 2
    ![(r - 1 / r) * Real.cos th - 2 / r * Real.sin th -
        1 / 3 * (r ^ 3 - 1 / r ^ 3) * Real.cos (3 * th) + 2 / 3 * r ^ 3 * Real.sin (3 * th),
      -(r - 1 / r) * Real.sin th - 2 / r * Real.cos th -
        1 / 3 * (r ^ 3 - 1 / r ^ 3) * Real.sin (3 * th) - 2 / 3 * r ^ 3 * Real.cos (3 * th),
      (r ^ 2 + 1 / r ^ 2) * Real.cos (2 * th),
      (r ^ 2 + 1 / r ^ 2) * Real.cos (2 * th) - (r ^ 2 - 1 / r ^ 2) * Real.sin (2 * th)]

/-- Unfolding identity for `example32Polar`. -/
theorem example32Polar_def (r th : ℝ) :
    example32Polar r th =
      WithLp.toLp 2
        ![(r - 1 / r) * Real.cos th - 2 / r * Real.sin th -
            1 / 3 * (r ^ 3 - 1 / r ^ 3) * Real.cos (3 * th) + 2 / 3 * r ^ 3 * Real.sin (3 * th),
          -(r - 1 / r) * Real.sin th - 2 / r * Real.cos th -
            1 / 3 * (r ^ 3 - 1 / r ^ 3) * Real.sin (3 * th) - 2 / 3 * r ^ 3 * Real.cos (3 * th),
          (r ^ 2 + 1 / r ^ 2) * Real.cos (2 * th),
          (r ^ 2 + 1 / r ^ 2) * Real.cos (2 * th) - (r ^ 2 - 1 / r ^ 2) * Real.sin (2 * th)] := rfl

/-- Polar coordinate conversion `(u, v) = (r cos θ, r sin θ)` (`r ≠ 0`) equates
`example32Cartesian` with `example32Polar`. -/
theorem example32Cartesian_polar {r : ℝ} (hr : r ≠ 0) (th : ℝ) :
    example32Cartesian (r * Real.cos th) (r * Real.sin th) = example32Polar r th := by
  have hcs : Real.cos th ^ 2 + Real.sin th ^ 2 = 1 := Real.cos_sq_add_sin_sq th
  have hr2 : (r * Real.cos th) ^ 2 + (r * Real.sin th) ^ 2 = r ^ 2 := by
    calc
      (r * Real.cos th) ^ 2 + (r * Real.sin th) ^ 2 =
          r ^ 2 * (Real.cos th ^ 2 + Real.sin th ^ 2) := by ring
      _ = r ^ 2 := by rw [hcs, mul_one]
  ext k
  dsimp only [example32Cartesian, example32Polar]
  rw [hr2]
  fin_cases k <;>
    · simp only [cos_two_mul_eq, sin_two_mul_eq, cos_three_mul_eq, sin_three_mul_eq]
      field_simp [hr]
      ring_nf

end Example32

/-! ### Negative-power real and imaginary part helpers -/

section NegZpowHelpers

private lemma zpow_neg_one_re_im' (u v : ℝ) :
    ((⟨u, v⟩ : ℂ) ^ (-1 : ℤ)).re = u / (u ^ 2 + v ^ 2) ∧
      ((⟨u, v⟩ : ℂ) ^ (-1 : ℤ)).im = -v / (u ^ 2 + v ^ 2) := by
  rw [zpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  constructor <;> ring

private lemma zpow_neg_two_re_im' (u v : ℝ) :
    ((⟨u, v⟩ : ℂ) ^ (-2 : ℤ)).re = (u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2) ^ 2 ∧
      ((⟨u, v⟩ : ℂ) ^ (-2 : ℤ)).im = -(2 * u * v) / (u ^ 2 + v ^ 2) ^ 2 := by
  have h : (⟨u, v⟩ : ℂ) ^ (-2 : ℤ) = ((⟨u, v⟩ : ℂ) ^ (-1 : ℤ)) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul]; rfl
  rw [h, sq, Complex.mul_re, Complex.mul_im, (zpow_neg_one_re_im' u v).1,
    (zpow_neg_one_re_im' u v).2]
  constructor <;> · simp only [div_eq_mul_inv, ← inv_pow]; ring

private lemma zpow_neg_four_re_im' (u v : ℝ) :
    ((⟨u, v⟩ : ℂ) ^ (-4 : ℤ)).re = (u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4) / (u ^ 2 + v ^ 2) ^ 4 ∧
      ((⟨u, v⟩ : ℂ) ^ (-4 : ℤ)).im =
        -(4 * u ^ 3 * v - 4 * u * v ^ 3) / (u ^ 2 + v ^ 2) ^ 4 := by
  have h : (⟨u, v⟩ : ℂ) ^ (-4 : ℤ) = ((⟨u, v⟩ : ℂ) ^ (-2 : ℤ)) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul]; rfl
  rw [h, sq, Complex.mul_re, Complex.mul_im, (zpow_neg_two_re_im' u v).1,
    (zpow_neg_two_re_im' u v).2]
  have hprod (a b : ℝ) :
      (a / (u ^ 2 + v ^ 2) ^ 2) * (b / (u ^ 2 + v ^ 2) ^ 2) =
        (a * b) / (u ^ 2 + v ^ 2) ^ 4 := by
    rw [div_mul_div_comm, ← pow_add]
  constructor <;> · simp only [hprod]; ring

end NegZpowHelpers

/-! ### Branch-locus factorization and conformal metric factor at $\lambda = 1 + \mathrm{i}$ -/

section OneAddIMetricFactor

/-- Expanded degree-8 numerator polynomial for `‖1 - ω⁻⁴‖² * (u² + v²)⁴`. -/
@[nolint defsWithUnderscore] def branchPolyExpanded (u v : ℝ) : ℝ :=
  u ^ 8 + 4 * u ^ 6 * v ^ 2 + 6 * u ^ 4 * v ^ 4 + 4 * u ^ 2 * v ^ 6 + v ^ 8 -
    2 * u ^ 4 - 2 * v ^ 4 + 12 * u ^ 2 * v ^ 2 + 1

/-- Compact sum-of-squares form `((u² + v²)² - 1)² + (4 u v)²`. -/
@[nolint defsWithUnderscore] def branchPolySumSq (u v : ℝ) : ℝ :=
  ((u ^ 2 + v ^ 2) ^ 2 - 1) ^ 2 + (4 * u * v) ^ 2

/-- Exact algebraic reduction between `branchPolyExpanded` and `branchPolySumSq`. -/
theorem branchPolyExpanded_eq_sumSq (u v : ℝ) :
    branchPolyExpanded u v = branchPolySumSq u v := by
  simp only [branchPolyExpanded, branchPolySumSq]; ring

/-- `branchPolySumSq u v` vanishes if and only if `ω = u + i v` is a fourth root of unity
(`w⁴ = 1`). -/
theorem branchPolySumSq_eq_zero_iff (u v : ℝ) :
    branchPolySumSq u v = 0 ↔ (⟨u, v⟩ : ℂ) ^ 4 = 1 := by
  have hre : ((⟨u, v⟩ : ℂ) ^ 4).re = (u ^ 2 + v ^ 2) ^ 2 - 1 + 1 - 8 * u ^ 2 * v ^ 2 := by
    simp [pow_succ]; ring
  have him : ((⟨u, v⟩ : ℂ) ^ 4).im = 4 * u * v * (u ^ 2 - v ^ 2) := by
    simp [pow_succ]; ring
  refine ⟨fun h0 ↦ ?_, fun h4 ↦ ?_⟩
  · have h1 : (u ^ 2 + v ^ 2) ^ 2 - 1 = 0 := by
      nlinarith [sq_nonneg ((u ^ 2 + v ^ 2) ^ 2 - 1), sq_nonneg (4 * u * v),
        show branchPolySumSq u v = ((u ^ 2 + v ^ 2) ^ 2 - 1) ^ 2 + (4 * u * v) ^ 2 from rfl]
    have h2 : 4 * u * v = 0 := by
      nlinarith [sq_nonneg ((u ^ 2 + v ^ 2) ^ 2 - 1), sq_nonneg (4 * u * v),
        show branchPolySumSq u v = ((u ^ 2 + v ^ 2) ^ 2 - 1) ^ 2 + (4 * u * v) ^ 2 from rfl]
    apply Complex.ext
    · rw [hre, h1, Complex.one_re]; nlinarith
    · rw [him, h2, zero_mul, Complex.one_im]
  · have hre1 := congrArg Complex.re h4
    have him0 := congrArg Complex.im h4
    rw [hre, Complex.one_re] at hre1
    rw [him, Complex.one_im] at him0
    have huv0 : u * v = 0 ∨ u ^ 2 - v ^ 2 = 0 := by
      have : (4 * u * v) * (u ^ 2 - v ^ 2) = 0 := him0
      rcases mul_eq_zero.mp this with h4uv | hdiff
      · left; linarith
      · right; exact hdiff
    rcases huv0 with huv | hdiff
    · have hu2v2 : u ^ 2 * v ^ 2 = 0 := by linear_combination (u * v) * huv
      have hsq1 : (u ^ 2 + v ^ 2) ^ 2 = 1 := by linarith
      rcases mul_eq_zero.mp huv with hu | hv
      · rw [hu] at hsq1; simp only [branchPolySumSq, hu]; ring_nf at hsq1 ⊢; nlinarith
      · rw [hv] at hsq1; simp only [branchPolySumSq, hv]; ring_nf at hsq1 ⊢; nlinarith
    · have hv2 : v ^ 2 = u ^ 2 := by linarith
      have hu4 : (u ^ 2 + u ^ 2) ^ 2 - 8 * u ^ 2 * u ^ 2 = 1 := by
        calc
          (u ^ 2 + u ^ 2) ^ 2 - 8 * u ^ 2 * u ^ 2 =
              (u ^ 2 + v ^ 2) ^ 2 - 8 * u ^ 2 * v ^ 2 := by rw [hv2]
          _ = 1 := by linarith
      nlinarith [sq_nonneg (u ^ 2)]

/-- Exact conformal factor `⟪∂₀X(p), ∂₀X(p)⟫` of $\mathcal{H}_{(1,1)}$ at `λ = 1 + i` in terms of
`branchPolySumSq u v`. -/
theorem henneberg11_one_add_I_metric_factor {u v : ℝ} (huv : u ^ 2 + v ^ 2 ≠ 0) :
    ⟪paramTangent2D (henneberg11Surface (1 + Complex.I)) !₂[u, v] 0,
      paramTangent2D (henneberg11Surface (1 + Complex.I)) !₂[u, v] 0⟫ =
      (branchPolySumSq u v / (u ^ 2 + v ^ 2) ^ 4) *
        (u ^ 2 + v ^ 2 + 1) * (5 * (u ^ 2 + v ^ 2) + 1) := by
  have hp0 : r2ToComplex (!₂[u, v] : ℝ²) ≠ 0 := by
    intro h0
    apply huv
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    rw [r2ToComplex_def] at hre him
    simp at hre him
    simp [hre, him]
  have hsurf_eq : henneberg11Surface (1 + Complex.I) =
      hennebergGeneralSurface 1 1 (1 + Complex.I) 0 :=
    funext fun q ↦ henneberg11Surface_eq_generalSurface (1 + Complex.I) q
  rw [hsurf_eq]
  obtain ⟨_, hnorm⟩ := isConformalAt2D_complexCurveRealPart_of_null
    (hasDerivAt_hennebergGeneralCurve odd_one odd_one (1 + Complex.I) 0 hp0)
    (weierstrassFourForm_null _ _ _)
  change ⟪paramTangent2D (complexCurveRealPart (hennebergGeneralCurve 1 1 (1 + Complex.I) 0))
      !₂[u, v] 0,
    paramTangent2D (complexCurveRealPart (hennebergGeneralCurve 1 1 (1 + Complex.I) 0))
      !₂[u, v] 0⟫ = _
  rw [hnorm, weierstrassFourForm_norm_sq, ← henneberg11Data_eq_generalData (1 + Complex.I) hp0]
  have hw : r2ToComplex (!₂[u, v] : ℝ²) = ⟨u, v⟩ := rfl
  rw [hw, henneberg11Data_def]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_mul]
  have hm4 : Complex.normSq (1 - (⟨u, v⟩ : ℂ) ^ (-4 : ℤ)) =
      branchPolySumSq u v / (u ^ 2 + v ^ 2) ^ 4 := by
    have hm4_ri := zpow_neg_four_re_im' u v
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      hm4_ri.1, hm4_ri.2]
    have hr8 : (u ^ 2 + v ^ 2) ^ 4 ≠ 0 := pow_ne_zero 4 huv
    simp only [branchPolySumSq]
    field_simp [hr8]; ring
  have h2_sq : Complex.normSq (2 : ℂ) = 4 := by simp; norm_num
  have h1i_sq : Complex.normSq (1 + Complex.I) = 2 := by simp [Complex.normSq_apply]; norm_num
  have hg_sq : Complex.normSq (⟨u, v⟩ : ℂ) = u ^ 2 + v ^ 2 := by simp [Complex.normSq_apply, sq]
  have hgh_sq : Complex.normSq ((⟨u, v⟩ : ℂ) ^ 2 + ((1 + Complex.I) * (⟨u, v⟩ : ℂ)) ^ 2) =
      5 * (u ^ 2 + v ^ 2) ^ 2 := by
    have hfac : (⟨u, v⟩ : ℂ) ^ 2 + ((1 + Complex.I) * (⟨u, v⟩ : ℂ)) ^ 2 =
        (1 + 2 * Complex.I) * (⟨u, v⟩ : ℂ) ^ 2 := by
      apply Complex.ext <;> simp [sq] <;> ring
    rw [hfac, Complex.normSq_mul, sq, Complex.normSq_mul, hg_sq]
    have h12 : Complex.normSq (1 + 2 * Complex.I) = 5 := by simp [Complex.normSq_apply]; norm_num
    rw [h12]
    ring
  rw [hm4, h2_sq, h1i_sq, hg_sq, hgh_sq]
  ring

end OneAddIMetricFactor

/-! ### Section 4: Integral-free algebraic seed for $\mathcal{H}_{(m,n)}$ and
$\mathcal{H}_{(1,1)}$ -/

section AlgebraicSeed

/-- Algebraic seed function `Φ_{(m,n)}(ω) = 2 / ((m+n-1)(m+n)(m+n+1)) (ω^(m+n+1) + ω^(-m-n+1))`
determining the higher-order Henneberg-type family $\mathcal{H}_{(m,n)}$ in the integral-free
Toda--Güler representation (`Henneberg_arXiv_corrected.tex`, lines 841–843). -/
@[expose, nolint defsWithUnderscore] def hennebergAlgebraicSeed (m n : ℕ) (w : ℂ) : ℂ :=
  2 / (((m : ℂ) + n - 1) * ((m : ℂ) + n) * ((m : ℂ) + n + 1)) *
    (w ^ ((m : ℤ) + n + 1) + w ^ (-((m : ℤ) + n) + 1))

/-- Unfolding identity for `hennebergAlgebraicSeed`. -/
theorem hennebergAlgebraicSeed_def (m n : ℕ) (w : ℂ) :
    hennebergAlgebraicSeed m n w =
      2 / (((m : ℂ) + n - 1) * ((m : ℂ) + n) * ((m : ℂ) + n + 1)) *
        (w ^ ((m : ℤ) + n + 1) + w ^ (-((m : ℤ) + n) + 1)) := rfl

/-- For `m = n = 1`, `hennebergAlgebraicSeed 1 1 ω` simplifies to `(1/3) (ω³ + ω⁻¹)`
(`Henneberg_arXiv_corrected.tex`, line 849). -/
theorem hennebergAlgebraicSeed_one_one (w : ℂ) :
    hennebergAlgebraicSeed 1 1 w = 1 / 3 * (w ^ 3 + w ^ (-1 : ℤ)) := by
  simp only [hennebergAlgebraicSeed, Nat.cast_one]
  norm_num

/-- First complex derivative `Φ'_{(m,n)}(ω)` of `hennebergAlgebraicSeed m n`. -/
@[expose, nolint defsWithUnderscore] def hennebergSeedDeriv1 (m n : ℕ) (w : ℂ) : ℂ :=
  2 / (((m : ℂ) + n - 1) * ((m : ℂ) + n)) * w ^ ((m : ℤ) + n) -
    2 / (((m : ℂ) + n) * ((m : ℂ) + n + 1)) * w ^ (-((m : ℤ) + n))

/-- Unfolding identity for `hennebergSeedDeriv1`. -/
theorem hennebergSeedDeriv1_def (m n : ℕ) (w : ℂ) :
    hennebergSeedDeriv1 m n w =
      2 / (((m : ℂ) + n - 1) * ((m : ℂ) + n)) * w ^ ((m : ℤ) + n) -
        2 / (((m : ℂ) + n) * ((m : ℂ) + n + 1)) * w ^ (-((m : ℤ) + n)) := rfl

/-- Second complex derivative `Φ''_{(m,n)}(ω)` of `hennebergAlgebraicSeed m n`. -/
@[expose, nolint defsWithUnderscore] def hennebergSeedDeriv2 (m n : ℕ) (w : ℂ) : ℂ :=
  2 / ((m : ℂ) + n - 1) * w ^ ((m : ℤ) + n - 1) +
    2 / ((m : ℂ) + n + 1) * w ^ (-((m : ℤ) + n + 1))

/-- Unfolding identity for `hennebergSeedDeriv2`. -/
theorem hennebergSeedDeriv2_def (m n : ℕ) (w : ℂ) :
    hennebergSeedDeriv2 m n w =
      2 / ((m : ℂ) + n - 1) * w ^ ((m : ℤ) + n - 1) +
        2 / ((m : ℂ) + n + 1) * w ^ (-((m : ℤ) + n + 1)) := rfl

private lemma hasDerivAt_hennebergAlgebraicSeed_chain {m n : ℕ} (hmn : 1 < m + n)
    {w : ℂ} (hω : w ≠ 0) :
    HasDerivAt (hennebergAlgebraicSeed m n) (hennebergSeedDeriv1 m n w) w ∧
      HasDerivAt (hennebergSeedDeriv1 m n) (hennebergSeedDeriv2 m n w) w ∧
      HasDerivAt (hennebergSeedDeriv2 m n)
        (2 * (w ^ ((m : ℤ) + n - 2) - w ^ (-((m : ℤ) + n + 2)))) w := by
  have hs1 : (((m : ℤ) + n - 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hs0 : (((m : ℤ) + n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hs2 : (((m : ℤ) + n + 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hs1' : (m : ℂ) + n - 1 ≠ 0 := by simpa using hs1
  have hs0' : (m : ℂ) + n ≠ 0 := by simpa using hs0
  have hs2' : (m : ℂ) + n + 1 ≠ 0 := by simpa using hs2
  have h10 : ((m : ℂ) + n - 1) * ((m : ℂ) + n) ≠ 0 := mul_ne_zero hs1' hs0'
  have h02 : ((m : ℂ) + n) * ((m : ℂ) + n + 1) ≠ 0 := mul_ne_zero hs0' hs2'
  have h102 : ((m : ℂ) + n - 1) * ((m : ℂ) + n) * ((m : ℂ) + n + 1) ≠ 0 :=
    mul_ne_zero h10 hs2'
  refine ⟨?_, ?_, ?_⟩
  · have hd1 := hasDerivAt_zpow ((m : ℤ) + n + 1) w (Or.inl hω)
    have hd2 := hasDerivAt_zpow (-((m : ℤ) + n) + 1) w (Or.inl hω)
    have he1 : (m : ℤ) + n + 1 - 1 = (m : ℤ) + n := by ring
    have he2 : -((m : ℤ) + n) + 1 - 1 = -((m : ℤ) + n) := by ring
    rw [he1] at hd1
    rw [he2] at hd2
    convert (hd1.add hd2).const_mul
      (2 / (((m : ℂ) + n - 1) * ((m : ℂ) + n) * ((m : ℂ) + n + 1))) using 1
    · ext x; dsimp only [hennebergAlgebraicSeed, Pi.add_apply]
    · dsimp only [hennebergSeedDeriv1]
      push_cast
      field_simp [hs1', hs0', hs2', h10, h02, h102]
      ring
  · have hd1 := (hasDerivAt_zpow ((m : ℤ) + n) w (Or.inl hω)).const_mul
      (2 / (((m : ℂ) + n - 1) * ((m : ℂ) + n)))
    have hd2 := (hasDerivAt_zpow (-((m : ℤ) + n)) w (Or.inl hω)).const_mul
      (2 / (((m : ℂ) + n) * ((m : ℂ) + n + 1)))
    have he2 : -((m : ℤ) + n) - 1 = -((m : ℤ) + n + 1) := by ring
    rw [he2] at hd2
    convert hd1.sub hd2 using 1
    · ext x; dsimp only [hennebergSeedDeriv1, Pi.sub_apply]
    · dsimp only [hennebergSeedDeriv2]
      push_cast
      field_simp [hs1', hs0', hs2', h10, h02]
      ring
  · have hd1 := (hasDerivAt_zpow ((m : ℤ) + n - 1) w (Or.inl hω)).const_mul
      (2 / ((m : ℂ) + n - 1))
    have hd2 := (hasDerivAt_zpow (-((m : ℤ) + n + 1)) w (Or.inl hω)).const_mul
      (2 / ((m : ℂ) + n + 1))
    have he1 : (m : ℤ) + n - 1 - 1 = (m : ℤ) + n - 2 := by ring
    have he2 : -((m : ℤ) + n + 1) - 1 = -((m : ℤ) + n + 2) := by ring
    rw [he1] at hd1
    rw [he2] at hd2
    convert hd1.add hd2 using 1
    · ext x; dsimp only [hennebergSeedDeriv2, Pi.add_apply]
    · push_cast
      field_simp [hs1', hs2']
      ring

/-- Evaluating `todaGulerSeedCurve` on `hennebergAlgebraicSeed m n` reproduces
`hennebergAddendumBCurve m n lam` on `ℂ \ {0}` for all `1 < m + n`. -/
theorem todaGulerSeedCurve_hennebergAlgebraicSeed_eq_addendumB {m n : ℕ} (hmn : 1 < m + n)
    (lam : ℂ) {w : ℂ} (hω : w ≠ 0) :
    todaGulerSeedCurve (hennebergAlgebraicSeed m n) (hennebergSeedDeriv1 m n)
      (hennebergSeedDeriv2 m n) lam w = hennebergAddendumBCurve m n lam w := by
  rw [todaGulerSeedCurve_def, hennebergAddendumBCurve_def]
  have hs1 : (((m : ℤ) + n - 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hs0 : (((m : ℤ) + n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hs2 : (((m : ℤ) + n + 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hs1' : (m : ℂ) + n - 1 ≠ 0 := by simpa using hs1
  have hs0' : (m : ℂ) + n ≠ 0 := by simpa using hs0
  have hs2' : (m : ℂ) + n + 1 ≠ 0 := by simpa using hs2
  have hs4' : -((m : ℂ) + n) + 1 ≠ 0 := by
    intro h
    apply hs1'
    linear_combination -h
  have h10 : ((m : ℂ) + n - 1) * ((m : ℂ) + n) ≠ 0 := mul_ne_zero hs1' hs0'
  have h02 : ((m : ℂ) + n) * ((m : ℂ) + n + 1) ≠ 0 := mul_ne_zero hs0' hs2'
  have h102 : ((m : ℂ) + n - 1) * ((m : ℂ) + n) * ((m : ℂ) + n + 1) ≠ 0 :=
    mul_ne_zero h10 hs2'
  have hw_mul : ∀ e : ℤ, w * w ^ e = w ^ (e + 1) := fun e ↦ by
    rw [mul_comm, ← zpow_add_one₀ hω]
  have hw2_mul : ∀ e : ℤ, w ^ 2 * w ^ e = w ^ (e + 2) := fun e ↦ by
    have h2e : ((2 : ℕ) : ℤ) + e = e + 2 := by push_cast; ring
    rw [← zpow_natCast, ← zpow_add₀ hω, h2e]
  have he1 : ((m : ℤ) + n - 1) + 2 = (m : ℤ) + n + 1 := by ring
  have he2 : -((m : ℤ) + n + 1) + 2 = -((m : ℤ) + n) + 1 := by ring
  have hs4_eq : -((m : ℤ) + n - 1) = -((m : ℤ) + n) + 1 := by ring
  have he5 : ((m : ℤ) + n - 1) + 1 = (m : ℤ) + n := by ring
  have he6 : -((m : ℤ) + n + 1) + 1 = -((m : ℤ) + n) := by ring
  ext k; fin_cases k
  · dsimp only [hennebergAlgebraicSeed, hennebergSeedDeriv1, hennebergSeedDeriv2,
      Matrix.cons_val_zero]
    simp only [sub_mul, add_mul, mul_add, mul_sub, mul_assoc, mul_left_comm (w ^ 2),
      mul_left_comm w, hw2_mul, hw_mul, he1, he2, hs4_eq]
    push_cast
    field_simp [hs1', hs4', hs0', hs2', h10, h02, h102]
    ring
  · dsimp only [hennebergAlgebraicSeed, hennebergSeedDeriv1, hennebergSeedDeriv2,
      Matrix.cons_val_one]
    simp only [add_mul, mul_add, mul_sub, mul_assoc, mul_left_comm (w ^ 2),
      mul_left_comm w, hw2_mul, hw_mul, he1, he2, hs4_eq]
    push_cast
    field_simp [hs1', hs4', hs0', hs2', h10, h02, h102]
    ring
  · dsimp only [hennebergSeedDeriv1, hennebergSeedDeriv2, Matrix.cons_val]
    simp only [mul_add, mul_assoc, mul_left_comm w, hw_mul, he5, he6]
    push_cast
    field_simp [hs1', hs0', hs2', h10, h02]
    ring
  · dsimp only [hennebergSeedDeriv1, hennebergSeedDeriv2, Matrix.cons_val]
    simp only [mul_add, mul_sub, mul_assoc, mul_left_comm w, hw_mul, he5, he6]
    push_cast
    field_simp [hs1', hs0', hs2', h10, h02]
    ring

/-- **Minimality of the integral-free Toda--Güler surface for `hennebergAlgebraicSeed m n`.**
For `1 < m + n` and `λ ∈ ℂ`, the real part of the integral-free curve generated by
`hennebergAlgebraicSeed m n` is minimal (`TauCeti.IsMinimalAt`) at every point `p` with
`w = r2ToComplex p ≠ 0` and `w ^ (2 * (m + n)) ≠ 1`. -/
theorem isMinimalAt_hennebergAlgebraicSeed {m n : ℕ} (hmn : 1 < m + n) (lam : ℂ) {p : ℝ²}
    (hp0 : r2ToComplex p ≠ 0) (hpbranch : r2ToComplex p ^ (2 * (m + n)) ≠ 1) :
    TauCeti.IsMinimalAt (complexCurveRealPart (todaGulerSeedCurve (hennebergAlgebraicSeed m n)
      (hennebergSeedDeriv1 m n) (hennebergSeedDeriv2 m n) lam)) p := by
  refine isMinimalAt_weierstrassFour
    (f := fun w ↦ (hennebergAddendumBData m n lam w).1)
    (g := fun w ↦ (hennebergAddendumBData m n lam w).2.1)
    (h := fun w ↦ (hennebergAddendumBData m n lam w).2.2)
    isOpen_compl_singleton hp0 (fun w hω k ↦ ?_) ?_
  · obtain ⟨h1, h2, h3⟩ := hasDerivAt_hennebergAlgebraicSeed_chain hmn hω
    exact hasDerivAt_todaGulerSeedCurve h1 h2 h3 k
  · rw [hennebergAddendumBData_def]
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero]
    intro heq
    apply hpbranch
    have hmul : r2ToComplex p ^ ((m : ℤ) + (n : ℤ) + 2) *
        r2ToComplex p ^ ((m : ℤ) + (n : ℤ) - 2) =
        r2ToComplex p ^ ((m : ℤ) + (n : ℤ) + 2) *
        r2ToComplex p ^ (-((m : ℤ) + (n : ℤ) + 2)) := by
      rw [heq]
    rw [← zpow_add₀ hp0, ← zpow_add₀ hp0] at hmul
    have hexp1 : ((m : ℤ) + (n : ℤ) + 2) + ((m : ℤ) + (n : ℤ) - 2) = (2 * (m + n) : ℕ) := by
      push_cast; ring
    have hexp2 : ((m : ℤ) + (n : ℤ) + 2) + -((m : ℤ) + (n : ℤ) + 2) = 0 := by ring
    rw [hexp1, hexp2, zpow_natCast, zpow_zero] at hmul
    exact hmul

/-- At `λ = 0`, the fourth coordinate of the integral-free Toda--Güler surface generated by
`hennebergAlgebraicSeed m n` vanishes identically (`Henneberg_arXiv_corrected.tex`, line 832). -/
theorem hennebergAlgebraicSeed_zero_three (m n : ℕ) (p : ℝ²) :
    complexCurveRealPart (todaGulerSeedCurve (hennebergAlgebraicSeed m n)
      (hennebergSeedDeriv1 m n) (hennebergSeedDeriv2 m n) 0) p 3 = 0 := by
  rw [complexCurveRealPart_apply,
    todaGulerSeedCurve_zero_three (hennebergAlgebraicSeed m n) (hennebergSeedDeriv1 m n)
      (hennebergSeedDeriv2 m n) (r2ToComplex p),
    Complex.zero_re]

/-- Seed recovery identity (`Henneberg_arXiv_corrected.tex`, lines 824–828) instantiated on the
higher-order algebraic seed `hennebergAlgebraicSeed m n` for `1 + λ² ≠ 0`
(equivalently, `λ ≠ ± i`). -/
theorem todaGulerSeed_recovery_hennebergAlgebraicSeed (m n : ℕ) {lam : ℂ}
    (hlam : 1 + lam ^ 2 ≠ 0) (w : ℂ) :
    let k := todaGulerSeedCurve (hennebergAlgebraicSeed m n)
      (hennebergSeedDeriv1 m n) (hennebergSeedDeriv2 m n) lam w
    ((1 + lam ^ 2) * w ^ 2 - 1) / (2 * (1 + lam ^ 2)) * k 0 -
      Complex.I * (((1 + lam ^ 2) * w ^ 2 + 1) / (2 * (1 + lam ^ 2))) * k 1 -
      w / (1 + lam ^ 2) * (k 2 + lam * k 3) =
      hennebergAlgebraicSeed m n w :=
  todaGulerSeed_recovery (hennebergAlgebraicSeed m n)
    (hennebergSeedDeriv1 m n) (hennebergSeedDeriv2 m n) hlam w

end AlgebraicSeed

end Papers.arxiv_2512_07852
