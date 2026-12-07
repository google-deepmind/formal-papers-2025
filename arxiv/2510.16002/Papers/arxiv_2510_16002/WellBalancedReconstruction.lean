module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González del Pino, Manuel Jesús
   Castro Díaz, Jorge Macías Sánchez, "Asymptotically well-balanced geostrophic reconstruction
   finite volumes numerical schemes for the 2D rotating NLSWE in spherical coordinates",
   arXiv:2510.16002 (v1), https://arxiv.org/abs/2510.16002. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16002.SphericalNLSWE
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.FiniteVolume.WENO
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Well-Balanced Reconstruction Strategy, Water-at-Rest, and 2D MUSCL / CWENO Operators

Formalization of Section 4.2 (Definition 1) and Section 4.2.1 (five-step well-balanced strategy,
water-at-rest Remark 1, and concrete 2D MUSCL and CWENO reconstruction operators) of
A. González, M. J. Castro, and J. Macías, *"Asymptotically well-balanced geostrophic reconstruction
finite volumes numerical schemes for the 2D rotating NLSWE in spherical coordinates"*
(`arXiv:2510.16002v1`), under standard Lean axioms.

## Main declarations

- **Exact well-balancing & Lebesgue cell averages (Section 4.2)**: `IsExactlyWellBalanced`,
  `exactCellAvg`, `rectCellSet`, `exactCellAvg_rectCellSet_eq`, `exactCellAvg_rect_affine`,
  `exactCellAvg_rect_quadratic`, `isExactlyWellBalanced_const_witness`,
  `not_isExactlyWellBalanced_zero_witness`.
- **Five-step well-balanced strategy & water-at-rest (Section 4.2.1)**: `wbFluctuations`,
  `wbReconstruct`, `wbReconstruct_eq_star_of_zero_fluct`, `wbReconstruct_isExactlyWellBalanced`,
  `waterAtRest_steady_and_geostrophic`, `wbReconstruct_waterAtRest`.
- **Concrete 2D MUSCL & CWENO operators**: `stencil5Cell`, `musclRecon2D`, `musclRecon2D_zero`,
  `musclRecon2D_cellAvg`, `musclRecon2D_affine_exact`, `stencil9Cell`, `cwenoWeights2D`,
  `cwenoOptCoeffs2D`, `evalQuadBasis2D`, `cwenoOptPoly2D`, `cwenoDirCoeffs2D`, `cwenoDirPolys2D`,
  `quadMvPoly`, `cwenoSmoothness2D`, `cwenoRecon2D`, `cwenoRecon2D_zero`,
  `cwenoOptPoly2D_quadratic_exact`, `cwenoRecon2D_quadratic_exact`,
  `cwenoRecon2D_wenoZ_affine_exact`, `cwenoRecon2D_wenoZ_cellAvg`.

## Source correspondence

- `review1_ex_article.tex`:
  - Section 4.2: Definition 1 (`IsExactlyWellBalanced`).
  - Section 4.2.1: eqs. `(4.3)`–`(4.5)`, and Remark 1.
  - Figure 1: 5-cell and 9-cell stencils (`stencil5Cell`, `stencil9Cell`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_16002

open MeasureTheory NumericalAnalysis.FiniteVolume

/-! ### Section 4.2: Exact Well-Balancing and Rectangular Lebesgue Cell Averages -/

section ExactWellBalancing

/-- A reconstruction operator `P` is *exactly well-balanced* for a stationary solution `U` with
respect to a cell-average operator `cellAvg` on cells `V : ι → Set (ℝ × ℝ)` if for every cell `i`
and every point `x ∈ V i`, `P i x (fun j ↦ cellAvg j U) = U x`. -/
def IsExactlyWellBalanced {E ι : Type*}
    (P : ι → (ℝ × ℝ) → (ι → E) → E)
    (U : ℝ × ℝ → E)
    (cellAvg : ι → (ℝ × ℝ → E) → E)
    (V : ι → Set (ℝ × ℝ)) : Prop :=
  ∀ i : ι, ∀ x ∈ V i, P i x (fun j ↦ cellAvg j U) = U x

theorem isExactlyWellBalanced_def {E ι : Type*}
    (P : ι → (ℝ × ℝ) → (ι → E) → E) (U : ℝ × ℝ → E)
    (cellAvg : ι → (ℝ × ℝ → E) → E) (V : ι → Set (ℝ × ℝ)) :
    IsExactlyWellBalanced P U cellAvg V ↔
      ∀ i : ι, ∀ x ∈ V i, P i x (fun j ↦ cellAvg j U) = U x := Iff.rfl

/-- Exact 2D Lebesgue cell average
$\frac{1}{|V_i|} \int_{V_i} U(\mathbf{x})\,\mathrm{d}\mathbf{x}$
over a measurable cell $V_i \subseteq \mathbb{R} \times \mathbb{R}$. -/
@[expose] noncomputable def exactCellAvg {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : ι → Set (ℝ × ℝ)) (i : ι) (U : ℝ × ℝ → E) : E :=
  (volume (V i)).toReal⁻¹ • ∫ x in V i, U x

theorem exactCellAvg_def {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : ι → Set (ℝ × ℝ)) (i : ι) (U : ℝ × ℝ → E) :
    exactCellAvg V i U = (volume (V i)).toReal⁻¹ • ∫ x in V i, U x := rfl

theorem exactCellAvg_const {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : ι → Set (ℝ × ℝ)} {i : ι}
    (hV0 : volume (V i) ≠ 0) (hVtop : volume (V i) ≠ ⊤) (c : E) :
    exactCellAvg V i (fun _ ↦ c) = c := by
  have hpos : 0 < (volume (V i)).toReal := ENNReal.toReal_pos hV0 hVtop
  rw [exactCellAvg_def, setIntegral_const, smul_smul, Measure.real, inv_mul_cancel₀ hpos.ne',
    one_smul]

/-- Closed rectangular longitude-latitude cell
$[\theta_c - \Delta\theta / 2,\, \theta_c + \Delta\theta / 2] \times
 [\varphi_c - \Delta\varphi / 2,\, \varphi_c + \Delta\varphi / 2]$. -/
@[expose] noncomputable def rectCellSet (θc φc dθ dφ : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (θc - dθ / 2) (θc + dθ / 2) ×ˢ Set.Icc (φc - dφ / 2) (φc + dφ / 2)

theorem rectCellSet_def (θc φc dθ dφ : ℝ) :
    rectCellSet θc φc dθ dφ =
      Set.Icc (θc - dθ / 2) (θc + dθ / 2) ×ˢ Set.Icc (φc - dφ / 2) (φc + dφ / 2) := rfl

@[grind =] theorem mem_rectCellSet_iff (θc φc dθ dφ : ℝ) (x : ℝ × ℝ) :
    x ∈ rectCellSet θc φc dθ dφ ↔
      θc - dθ / 2 ≤ x.1 ∧ x.1 ≤ θc + dθ / 2 ∧
      φc - dφ / 2 ≤ x.2 ∧ x.2 ≤ φc + dφ / 2 := by
  simp only [rectCellSet_def, Set.mem_prod, Set.mem_Icc, and_assoc]

private theorem rect_volume_eq {θa θb φa φb : ℝ} (hθ : θa ≤ θb) :
    volume (Set.Icc θa θb ×ˢ Set.Icc φa φb) =
      ENNReal.ofReal ((θb - θa) * (φb - φa)) := by
  change (volume.prod volume) (Set.Icc θa θb ×ˢ Set.Icc φa φb) = _
  rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ)]

private theorem rect_volume_toReal {θa θb φa φb : ℝ} (hθ : θa ≤ θb) (hφ : φa ≤ φb) :
    (volume (Set.Icc θa θb ×ˢ Set.Icc φa φb)).toReal = (θb - θa) * (φb - φa) := by
  rw [rect_volume_eq hθ,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr hφ))]

theorem rectCellSet_volume_ne_zero {θc φc dθ dφ : ℝ} (hdθ : 0 < dθ) (hdφ : 0 < dφ) :
    volume (rectCellSet θc φc dθ dφ) ≠ 0 := by
  rw [rectCellSet_def, rect_volume_eq (by linarith)]
  exact (ENNReal.ofReal_pos.mpr (mul_pos (by linarith) (by linarith))).ne'

theorem rectCellSet_volume_ne_top (θc φc dθ dφ : ℝ) :
    volume (rectCellSet θc φc dθ dφ) ≠ ⊤ := by
  rw [rectCellSet_def]
  change (volume.prod volume) (Set.Icc (θc - dθ / 2) (θc + dθ / 2) ×ˢ
    Set.Icc (φc - dφ / 2) (φc + dφ / 2)) ≠ ⊤
  rw [Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne

private theorem rect_setIntegral_eq_iterated {θa θb φa φb : ℝ} (hθ : θa ≤ θb) (hφ : φa ≤ φb)
    (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    (∫ x in Set.Icc θa θb ×ˢ Set.Icc φa φb, f x) =
      ∫ θ in θa..θb, ∫ φ in φa..φb, f (θ, φ) := by
  have hint : IntegrableOn f (Set.Icc θa θb ×ˢ Set.Icc φa φb) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change ∫ x, f x ∂((volume.prod volume).restrict (Set.Icc θa θb ×ˢ Set.Icc φa φb)) = _
  change Integrable f ((volume.prod volume).restrict (Set.Icc θa θb ×ˢ Set.Icc φa φb)) at hint
  rw [← Measure.prod_restrict] at hint ⊢
  rw [integral_prod f hint]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hφ]
  rw [← intervalIntegral.integral_of_le hθ]

/-- Exact 2D Lebesgue cell average over a rectangular cell `rectCellSet θc φc dθ dφ` expressed as
an iterated interval integral. -/
theorem exactCellAvg_rectCellSet_eq {ι : Type*} (V : ι → Set (ℝ × ℝ)) (i : ι)
    {θc φc dθ dφ : ℝ} (hdθ : 0 < dθ) (hdφ : 0 < dφ)
    (hV : V i = rectCellSet θc φc dθ dφ) (U : ℝ × ℝ → ℝ) (hU : Continuous U) :
    exactCellAvg V i U =
      (dθ * dφ)⁻¹ * ∫ θ in (θc - dθ / 2)..(θc + dθ / 2),
        ∫ φ in (φc - dφ / 2)..(φc + dφ / 2), U (θ, φ) := by
  rw [exactCellAvg_def, hV, rectCellSet_def,
    rect_volume_toReal (by linarith) (by linarith),
    rect_setIntegral_eq_iterated (by linarith) (by linarith) U hU, smul_eq_mul]
  congr 2; ring

private theorem intervalIntegral_pow_sub_center (c d : ℝ) (k : ℕ) :
    ∫ x in (c - d / 2)..(c + d / 2), (x - c) ^ k =
      ((d / 2) ^ (k + 1) - (-d / 2) ^ (k + 1)) / ((k : ℝ) + 1) := by
  have hd : ∀ x ∈ Set.uIcc (c - d / 2) (c + d / 2),
      HasDerivAt (fun t : ℝ ↦ (t - c) ^ (k + 1) / ((k : ℝ) + 1)) ((x - c) ^ k) x := by
    intro x _
    have h1 := ((hasDerivAt_id x).sub_const c).pow (k + 1) |>.div_const ((k : ℝ) + 1)
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    refine h1.congr_deriv ?_
    simp only [id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

private theorem intervalIntegral_sub_center_one (c d : ℝ) :
    ∫ x in (c - d / 2)..(c + d / 2), (x - c) = 0 := by
  have h := intervalIntegral_pow_sub_center c d 1
  simp only [pow_one, Nat.reduceAdd, Nat.cast_one] at h
  rw [h]; ring

private theorem intervalIntegral_sub_center_sq_sub (c d : ℝ) :
    ∫ x in (c - d / 2)..(c + d / 2), ((x - c) ^ 2 - d ^ 2 / 12) = 0 := by
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    intervalIntegrable_const, intervalIntegral_pow_sub_center,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Iterated interval integral of a bivariate quadratic polynomial in the cell-centered zero-mean
basis over $[\theta_c - \Delta\theta/2, \theta_c + \Delta\theta/2] \times
[\varphi_c - \Delta\varphi/2, \varphi_c + \Delta\varphi/2]$. -/
theorem rect_integral_shifted_quad (θc φc dθ dφ c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) :
    (∫ θ in (θc - dθ / 2)..(θc + dθ / 2), ∫ φ in (φc - dφ / 2)..(φc + dφ / 2),
      c₀ + c₁ * (θ - θc) + c₂ * (φ - φc) +
        c₃ * ((θ - θc) ^ 2 - dθ ^ 2 / 12) + c₄ * ((φ - φc) ^ 2 - dφ ^ 2 / 12) +
        c₅ * ((θ - θc) * (φ - φc))) =
      c₀ * (dθ * dφ) := by
  have hinner : ∀ θ : ℝ,
      (∫ φ in (φc - dφ / 2)..(φc + dφ / 2),
        c₀ + c₁ * (θ - θc) + c₂ * (φ - φc) +
          c₃ * ((θ - θc) ^ 2 - dθ ^ 2 / 12) + c₄ * ((φ - φc) ^ 2 - dφ ^ 2 / 12) +
          c₅ * ((θ - θc) * (φ - φc))) =
        dφ * (c₀ + c₁ * (θ - θc) + c₃ * ((θ - θc) ^ 2 - dθ ^ 2 / 12)) := fun θ ↦ by
    set Cθ := c₀ + c₁ * (θ - θc) + c₃ * ((θ - θc) ^ 2 - dθ ^ 2 / 12)
    have heq : (fun φ : ℝ ↦ c₀ + c₁ * (θ - θc) + c₂ * (φ - φc) +
        c₃ * ((θ - θc) ^ 2 - dθ ^ 2 / 12) + c₄ * ((φ - φc) ^ 2 - dφ ^ 2 / 12) +
        c₅ * ((θ - θc) * (φ - φc))) =
        fun φ : ℝ ↦ Cθ + ((c₂ + c₅ * (θ - θc)) * (φ - φc) + c₄ * ((φ - φc) ^ 2 - dφ ^ 2 / 12)) := by
      ext φ; dsimp [Cθ]; ring
    rw [heq, intervalIntegral.integral_add (intervalIntegrable_const (c := Cθ))
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral_sub_center_one, intervalIntegral_sub_center_sq_sub]
    dsimp [Cθ]; ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul]
  have heqθ : (fun θ : ℝ ↦ c₀ + c₁ * (θ - θc) + c₃ * ((θ - θc) ^ 2 - dθ ^ 2 / 12)) =
      fun θ : ℝ ↦ c₀ + (c₁ * (θ - θc) + c₃ * ((θ - θc) ^ 2 - dθ ^ 2 / 12)) := by
    ext θ; ring
  rw [heqθ]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_sub_center_one, intervalIntegral_sub_center_sq_sub,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Exact 2D Lebesgue cell average of a bivariate quadratic function over `rectCellSet θc φc dθ dφ`
for positive widths `0 < dθ`, `0 < dφ`. -/
theorem exactCellAvg_rect_quadratic {ι : Type*} (V : ι → Set (ℝ × ℝ)) (i : ι)
    {θc φc dθ dφ : ℝ} (hdθ : 0 < dθ) (hdφ : 0 < dφ)
    (hV : V i = rectCellSet θc φc dθ dφ) (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) :
    exactCellAvg V i
        (fun x ↦ a₀ + a₁ * x.1 + a₂ * x.2 + a₃ * x.1 ^ 2 + a₄ * x.2 ^ 2 + a₅ * x.1 * x.2) =
      a₀ + a₁ * θc + a₂ * φc + a₃ * (θc ^ 2 + dθ ^ 2 / 12) + a₄ * (φc ^ 2 + dφ ^ 2 / 12) +
        a₅ * θc * φc := by
  have hd : dθ * dφ ≠ 0 := (mul_pos hdθ hdφ).ne'
  rw [exactCellAvg_rectCellSet_eq V i hdθ hdφ hV _ (by fun_prop)]
  have hexp : ∀ θ φ : ℝ,
      a₀ + a₁ * θ + a₂ * φ + a₃ * θ ^ 2 + a₄ * φ ^ 2 + a₅ * θ * φ =
        (a₀ + a₁ * θc + a₂ * φc + a₃ * (θc ^ 2 + dθ ^ 2 / 12) +
          a₄ * (φc ^ 2 + dφ ^ 2 / 12) + a₅ * θc * φc) +
        (a₁ + 2 * a₃ * θc + a₅ * φc) * (θ - θc) +
        (a₂ + 2 * a₄ * φc + a₅ * θc) * (φ - φc) +
        a₃ * ((θ - θc) ^ 2 - dθ ^ 2 / 12) +
        a₄ * ((φ - φc) ^ 2 - dφ ^ 2 / 12) +
        a₅ * ((θ - θc) * (φ - φc)) := fun θ φ ↦ by ring
  simp_rw [hexp, rect_integral_shifted_quad]
  field_simp

/-- Exact 2D Lebesgue cell average of a bivariate affine function over `rectCellSet θc φc dθ dφ`
for positive widths `0 < dθ`, `0 < dφ`. -/
theorem exactCellAvg_rect_affine {ι : Type*} (V : ι → Set (ℝ × ℝ)) (i : ι)
    {θc φc dθ dφ : ℝ} (hdθ : 0 < dθ) (hdφ : 0 < dφ)
    (hV : V i = rectCellSet θc φc dθ dφ) (a₀ a₁ a₂ : ℝ) :
    exactCellAvg V i (fun x ↦ a₀ + a₁ * x.1 + a₂ * x.2) = a₀ + a₁ * θc + a₂ * φc := by
  simpa using exactCellAvg_rect_quadratic V i hdθ hdφ hV a₀ a₁ a₂ 0 0 0

/-- Positive non-vacuity witness for `IsExactlyWellBalanced`: piecewise-constant reconstruction on
rectangular cells is exactly well-balanced for any constant state under `exactCellAvg`. -/
theorem isExactlyWellBalanced_const_witness (dθ dφ : ℝ) (hdθ : 0 < dθ) (hdφ : 0 < dφ) (c : ℝ) :
    let V : ℤ → Set (ℝ × ℝ) := fun i ↦ rectCellSet (i * dθ) 0 dθ dφ
    let P : ℤ → (ℝ × ℝ) → (ℤ → ℝ) → ℝ := fun i _ uBar ↦ uBar i
    IsExactlyWellBalanced P (fun _ ↦ c) (exactCellAvg V) V := by
  intro V P i x _
  exact exactCellAvg_const (rectCellSet_volume_ne_zero hdθ hdφ)
    (rectCellSet_volume_ne_top _ _ _ _) c

/-- Negative witness for `IsExactlyWellBalanced`: the identically zero reconstruction operator is
not exactly well-balanced for any nonzero constant state on a rectangular grid. -/
theorem not_isExactlyWellBalanced_zero_witness (dθ dφ : ℝ) (hdθ : 0 < dθ) (hdφ : 0 < dφ)
    {c : ℝ} (hc : c ≠ 0) :
    let V : ℤ → Set (ℝ × ℝ) := fun i ↦ rectCellSet (i * dθ) 0 dθ dφ
    let P : ℤ → (ℝ × ℝ) → (ℤ → ℝ) → ℝ := fun _ _ _ ↦ 0
    ¬ IsExactlyWellBalanced P (fun _ ↦ c) (exactCellAvg V) V := by
  intro V P hwb
  have hmem : ((0 : ℝ), (0 : ℝ)) ∈ V 0 := by
    simp only [V, Int.cast_zero, zero_mul, mem_rectCellSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  exact hc ((hwb 0 (0, 0) hmem).symm)

end ExactWellBalancing

/-! ### Section 4.2.1: Five-Step Well-Balanced Strategy, Water-at-Rest, MUSCL & CWENO -/

section WellBalancedStrategy

/-- Stencil fluctuations
$(f_j^{\eta_\sigma}, f_j^{Q_\theta}, f_j^{Q_\varphi}) =
(\eta_{\sigma, j} - \overline{\eta_\sigma^*}_j,\,
 Q_{\theta, j} - \overline{Q_\theta^*}_j,\,
 Q_{\varphi, j} - \overline{Q_\varphi^*}_j)$
between cell averages and local substitute cell averages on an `m`-cell stencil. -/
@[expose] def wbFluctuations {m : ℕ}
    (ησBar QθBar QφBar ησStarBar QθStarBar QφStarBar : Fin m → ℝ) :
    (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) :=
  (fun j ↦ ησBar j - ησStarBar j,
   fun j ↦ QθBar j - QθStarBar j,
   fun j ↦ QφBar j - QφStarBar j)

theorem wbFluctuations_def {m : ℕ}
    (ησBar QθBar QφBar ησStarBar QθStarBar QφStarBar : Fin m → ℝ) :
    wbFluctuations ησBar QθBar QφBar ησStarBar QθStarBar QφStarBar =
      (fun j ↦ ησBar j - ησStarBar j,
       fun j ↦ QθBar j - QθStarBar j,
       fun j ↦ QφBar j - QφStarBar j) := rfl

@[simp, grind =] theorem wbFluctuations_self {m : ℕ} (ησStarBar QθStarBar QφStarBar : Fin m → ℝ) :
    wbFluctuations ησStarBar QθStarBar QφStarBar ησStarBar QθStarBar QφStarBar = (0, 0, 0) := by
  ext j <;> simp [wbFluctuations_def]

/-- Five-step well-balanced reconstruction operator producing
$(p_{h_\sigma, i}, p_{\eta_\sigma, i}, p_{Q_\theta, i}, p_{Q_\varphi, i},
  p_{\widetilde{\eta_\sigma}, i}, p_{\widetilde{H_\sigma}, i})$
from a standard scalar stencil reconstruction operator `recon`, local substitute state
$(\eta_\sigma^*, Q_\theta^*, Q_\varphi^*)$, stencil cell averages
$(h_{\sigma, j}, \eta_{\sigma, j}, Q_{\theta, j}, Q_{\varphi, j}, p_{\sigma, j}^a)$, and
substitute cell averages
$(\overline{\eta_\sigma^*}_j, \overline{Q_\theta^*}_j, \overline{Q_\varphi^*}_j)$. -/
@[expose] def wbReconstruct {m : ℕ}
    (recon : (ℝ × ℝ) → (Fin m → ℝ) → ℝ)
    (ησStar QθStar QφStar : ℝ × ℝ → ℝ)
    (hσBar ησBar QθBar QφBar pσaBar : Fin m → ℝ)
    (ησStarBar QθStarBar QφStarBar : Fin m → ℝ) :
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) ×
      (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  let fl := wbFluctuations ησBar QθBar QφBar ησStarBar QθStarBar QφStarBar
  let phσ : ℝ × ℝ → ℝ := fun x ↦ recon x hσBar
  let ppσa : ℝ × ℝ → ℝ := fun x ↦ recon x pσaBar
  let pησ : ℝ × ℝ → ℝ := fun x ↦ recon x fl.1 + ησStar x
  let pQθ : ℝ × ℝ → ℝ := fun x ↦ recon x fl.2.1 + QθStar x
  let pQφ : ℝ × ℝ → ℝ := fun x ↦ recon x fl.2.2 + QφStar x
  let pTildeEtaσ : ℝ × ℝ → ℝ := fun x ↦ pησ x + ppσa x
  let pTildeHσ : ℝ × ℝ → ℝ := fun x ↦ phσ x - pTildeEtaσ x
  (phσ, pησ, pQθ, pQφ, pTildeEtaσ, pTildeHσ)

theorem wbReconstruct_def {m : ℕ}
    (recon : (ℝ × ℝ) → (Fin m → ℝ) → ℝ)
    (ησStar QθStar QφStar : ℝ × ℝ → ℝ)
    (hσBar ησBar QθBar QφBar pσaBar : Fin m → ℝ)
    (ησStarBar QθStarBar QφStarBar : Fin m → ℝ) :
    wbReconstruct recon ησStar QθStar QφStar
        hσBar ησBar QθBar QφBar pσaBar ησStarBar QθStarBar QφStarBar =
      let fl := wbFluctuations ησBar QθBar QφBar ησStarBar QθStarBar QφStarBar
      let phσ : ℝ × ℝ → ℝ := fun x ↦ recon x hσBar
      let ppσa : ℝ × ℝ → ℝ := fun x ↦ recon x pσaBar
      let pησ : ℝ × ℝ → ℝ := fun x ↦ recon x fl.1 + ησStar x
      let pQθ : ℝ × ℝ → ℝ := fun x ↦ recon x fl.2.1 + QθStar x
      let pQφ : ℝ × ℝ → ℝ := fun x ↦ recon x fl.2.2 + QφStar x
      let pTildeEtaσ : ℝ × ℝ → ℝ := fun x ↦ pησ x + ppσa x
      let pTildeHσ : ℝ × ℝ → ℝ := fun x ↦ phσ x - pTildeEtaσ x
      (phσ, pησ, pQθ, pQφ, pTildeEtaσ, pTildeHσ) := rfl

/-- When `recon` maps zero stencil averages to `0` (`∀ x, recon x 0 = 0`) and stencil cell
averages match $(\overline{\eta_\sigma^*}, \overline{Q_\theta^*}, \overline{Q_\varphi^*})$,
`wbReconstruct` reproduces $(\eta_\sigma^*(\mathbf{x}), Q_\theta^*(\mathbf{x}),
Q_\varphi^*(\mathbf{x}))$ identically at every point $\mathbf{x}$. -/
theorem wbReconstruct_eq_star_of_zero_fluct {m : ℕ}
    (recon : (ℝ × ℝ) → (Fin m → ℝ) → ℝ) (hzero : ∀ x, recon x 0 = 0)
    (ησStar QθStar QφStar : ℝ × ℝ → ℝ)
    (hσBar pσaBar ησStarBar QθStarBar QφStarBar : Fin m → ℝ) (x : ℝ × ℝ) :
    let res := wbReconstruct recon ησStar QθStar QφStar
      hσBar ησStarBar QθStarBar QφStarBar pσaBar ησStarBar QθStarBar QφStarBar
    res.2.1 x = ησStar x ∧ res.2.2.1 x = QθStar x ∧ res.2.2.2.1 x = QφStar x := by
  dsimp only [wbReconstruct_def]
  rw [wbFluctuations_self]
  simp [hzero x]

/-- Connecting the 5-step well-balanced reconstruction to Definition 1 (`IsExactlyWellBalanced`):
if on every cell `i` the local substitute state `(ησStar i, QθStar i, QφStar i)` agrees with
`(ησ, Qθ, Qφ)` on `V i` and shares the stencil cell averages on `S i`, then the induced
reconstruction operator is `IsExactlyWellBalanced` for `(ησ, Qθ, Qφ)`. -/
theorem wbReconstruct_isExactlyWellBalanced {ι : Type*} {m : ℕ}
    (V : ι → Set (ℝ × ℝ)) (S : ι → Fin m → ι)
    (recon : ι → (ℝ × ℝ) → (Fin m → ℝ) → ℝ) (hzero : ∀ i x, recon i x 0 = 0)
    (cellAvg : ι → (ℝ × ℝ → ℝ) → ℝ)
    (hσ pσa ησ Qθ Qφ : ℝ × ℝ → ℝ)
    (ησStar QθStar QφStar : ι → ℝ × ℝ → ℝ)
    (hlocal : ∀ i, ∀ x ∈ V i,
      ησStar i x = ησ x ∧ QθStar i x = Qθ x ∧ QφStar i x = Qφ x)
    (havg : ∀ i (k : Fin m),
      cellAvg (S i k) (ησStar i) = cellAvg (S i k) ησ ∧
      cellAvg (S i k) (QθStar i) = cellAvg (S i k) Qθ ∧
      cellAvg (S i k) (QφStar i) = cellAvg (S i k) Qφ) :
    let P : ι → (ℝ × ℝ) → (ι → ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun i x Ubar ↦
      let res := wbReconstruct (recon i) (ησStar i) (QθStar i) (QφStar i)
        (fun k ↦ cellAvg (S i k) hσ)
        (fun k ↦ (Ubar (S i k)).1)
        (fun k ↦ (Ubar (S i k)).2.1)
        (fun k ↦ (Ubar (S i k)).2.2)
        (fun k ↦ cellAvg (S i k) pσa)
        (fun k ↦ cellAvg (S i k) (ησStar i))
        (fun k ↦ cellAvg (S i k) (QθStar i))
        (fun k ↦ cellAvg (S i k) (QφStar i))
      (res.2.1 x, res.2.2.1 x, res.2.2.2.1 x)
    IsExactlyWellBalanced P (fun x ↦ (ησ x, Qθ x, Qφ x))
      (fun j U ↦ (cellAvg j (fun x ↦ (U x).1),
        cellAvg j (fun x ↦ (U x).2.1), cellAvg j (fun x ↦ (U x).2.2))) V := by
  intro P i x hx
  have h1 : (fun k ↦ cellAvg (S i k) ησ) = (fun k ↦ cellAvg (S i k) (ησStar i)) :=
    funext fun k ↦ (havg i k).1.symm
  have h2 : (fun k ↦ cellAvg (S i k) Qθ) = (fun k ↦ cellAvg (S i k) (QθStar i)) :=
    funext fun k ↦ (havg i k).2.1.symm
  have h3 : (fun k ↦ cellAvg (S i k) Qφ) = (fun k ↦ cellAvg (S i k) (QφStar i)) :=
    funext fun k ↦ (havg i k).2.2.symm
  dsimp only [P]
  rw [h1, h2, h3]
  have hstar := wbReconstruct_eq_star_of_zero_fluct (recon i) (hzero i)
    (ησStar i) (QθStar i) (QφStar i)
    (fun k ↦ cellAvg (S i k) hσ) (fun k ↦ cellAvg (S i k) pσa)
    (fun k ↦ cellAvg (S i k) (ησStar i)) (fun k ↦ cellAvg (S i k) (QθStar i))
    (fun k ↦ cellAvg (S i k) (QφStar i)) x
  obtain ⟨hloc1, hloc2, hloc3⟩ := hlocal i x hx
  ext <;> simp [hstar.1, hstar.2.1, hstar.2.2, hloc1, hloc2, hloc3]

/-- In the non-rotating, constant-pressure regime ($\Omega = 0$, $p^a = p_0^a$ constant), any
water-at-rest state $u_\theta = 0$, $u_\varphi = 0$, $\eta_\sigma(\theta, \varphi) =
\eta_0 \cos\varphi$ with bathymetry $H(\theta, \varphi)$ and nonzero depth
$h_\sigma = (\eta_0 + H)\cos\varphi \neq 0$ satisfies both spherical geostrophic equilibrium
and the full nonlinear dimensional spherical shallow-water PDE system. -/
theorem waterAtRest_steady_and_geostrophic (P : SphericalParams) (hΩ : P.Ω = 0)
    (η₀ p0a : ℝ) (H : ℝ → ℝ → ℝ) :
    let hσ : ℝ → ℝ → ℝ → ℝ := fun _ θ φ ↦ (η₀ + H θ φ) * sigmaCoord φ
    let Qθ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let Qφ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let ησ : ℝ → ℝ → ℝ → ℝ := fun _ _ φ ↦ η₀ * sigmaCoord φ
    let pa : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ p0a
    IsSphericalGeostrophicBalance P (fun _ _ ↦ η₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      IsDimScalarSphericalSWESolution P hσ Qθ Qφ ησ pa := by
  intro hσ Qθ Qφ ησ pa
  rw [isSphericalGeostrophicBalance_def, isDimScalarSphericalSWESolution_def]
  refine ⟨fun θ φ ↦ ?_, fun t θ φ hcos _ ↦ ?_⟩
  · rw [isSphericalGeostrophicBalanceAt_def, hΩ]; simp
  · have hd_ηφ : deriv (fun φ' ↦ ησ t θ φ') φ = -(η₀ * Real.sin φ) := by
      have hd := ((Real.hasDerivAt_cos φ).const_mul η₀).deriv
      simp [ησ, sigmaCoord_def]
    rw [funext_iff]
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Fin.isValue, Pi.zero_apply]
    refine ⟨by simp [hσ, Qθ, Qφ], by simp [Qθ, Qφ, ησ, pa, hΩ], ?_⟩
    change dimScalarResidual P hσ Qθ Qφ ησ pa t θ φ 2 = 0
    simp only [dimScalarResidual_two, Qθ, Qφ, pa, hΩ, coriolisParam_zero_omega, hd_ηφ,
      deriv_sigmaCoord, deriv_const, mul_zero, zero_div, zero_pow two_ne_zero]
    dsimp only [hσ, ησ]
    have hR : P.R ≠ 0 := P.R_ne_zero
    rw [sigmaCoord_def] at hcos ⊢
    field_simp; ring

/-- Water-at-rest well-balancing (Remark 1 in Section 4.2.1): in the non-rotating,
constant-pressure regime ($\Omega = 0$, $p^a = p_0^a$ constant), for any water-at-rest state
$u_\theta = 0$, $u_\varphi = 0$, $\eta_\sigma(\theta, \varphi) = \eta_0 \cos\varphi$, taking
$(\eta_\sigma^*, Q_\theta^*, Q_\varphi^*) = (\eta_0 \cos\varphi, 0, 0)$ yields zero fluctuations
on every stencil and exact recovery of $(\eta_\sigma(\mathbf{x}), Q_\theta(\mathbf{x}),
Q_\varphi(\mathbf{x})) = (\eta_0 \cos\varphi, 0, 0)$ everywhere. -/
theorem wbReconstruct_waterAtRest {m : ℕ}
    (recon : (ℝ × ℝ) → (Fin m → ℝ) → ℝ) (hzero : ∀ x, recon x 0 = 0)
    (cellAvg : Fin m → (ℝ × ℝ → ℝ) → ℝ) (η₀ : ℝ) (hσBar pσaBar : Fin m → ℝ) :
    let ησStar : ℝ × ℝ → ℝ := fun x ↦ η₀ * sigmaCoord x.2
    let QθStar : ℝ × ℝ → ℝ := fun _ ↦ 0
    let QφStar : ℝ × ℝ → ℝ := fun _ ↦ 0
    let ησBar : Fin m → ℝ := fun j ↦ cellAvg j ησStar
    let QθBar : Fin m → ℝ := fun j ↦ cellAvg j QθStar
    let QφBar : Fin m → ℝ := fun j ↦ cellAvg j QφStar
    let res := wbReconstruct recon ησStar QθStar QφStar
      hσBar ησBar QθBar QφBar pσaBar ησBar QθBar QφBar
    wbFluctuations ησBar QθBar QφBar ησBar QθBar QφBar = (0, 0, 0) ∧
      (∀ x, res.2.1 x = η₀ * sigmaCoord x.2 ∧ res.2.2.1 x = 0 ∧ res.2.2.2.1 x = 0) := by
  intro ησStar QθStar QφStar ησBar QθBar QφBar _
  refine ⟨wbFluctuations_self ησBar QθBar QφBar, fun x ↦ ?_⟩
  exact wbReconstruct_eq_star_of_zero_fluct recon hzero ησStar QθStar QφStar
    hσBar pσaBar ησBar QθBar QφBar x

/-- Five-cell stencil $(\Omega_0, \Omega_1, \Omega_2, \Omega_3, \Omega_4)$ as rectangular subsets
of $\mathbb{R} \times \mathbb{R}$ centered at $(\theta_i, \varphi_i)$ with north ($\Omega_1$),
west ($\Omega_2$), east ($\Omega_3$), and south ($\Omega_4$) neighbors. -/
@[expose] noncomputable def stencil5Cell (θi φi dθ dφ : ℝ) : Fin 5 → Set (ℝ × ℝ)
  | ⟨0, _⟩ => rectCellSet θi φi dθ dφ
  | ⟨1, _⟩ => rectCellSet θi (φi + dφ) dθ dφ
  | ⟨2, _⟩ => rectCellSet (θi - dθ) φi dθ dφ
  | ⟨3, _⟩ => rectCellSet (θi + dθ) φi dθ dφ
  | ⟨4, _⟩ => rectCellSet θi (φi - dφ) dθ dφ

@[simp] theorem stencil5Cell_zero (θi φi dθ dφ : ℝ) :
    stencil5Cell θi φi dθ dφ 0 = rectCellSet θi φi dθ dφ := rfl
@[simp] theorem stencil5Cell_one (θi φi dθ dφ : ℝ) :
    stencil5Cell θi φi dθ dφ 1 = rectCellSet θi (φi + dφ) dθ dφ := rfl
@[simp] theorem stencil5Cell_two (θi φi dθ dφ : ℝ) :
    stencil5Cell θi φi dθ dφ 2 = rectCellSet (θi - dθ) φi dθ dφ := rfl
@[simp] theorem stencil5Cell_three (θi φi dθ dφ : ℝ) :
    stencil5Cell θi φi dθ dφ 3 = rectCellSet (θi + dθ) φi dθ dφ := rfl
@[simp] theorem stencil5Cell_four (θi φi dθ dφ : ℝ) :
    stencil5Cell θi φi dθ dφ 4 = rectCellSet θi (φi - dφ) dθ dφ := rfl

/-- Concrete second-order 2D MUSCL piecewise-linear reconstruction operator on cell
$V_i = [\theta_i - \Delta\theta/2, \theta_i + \Delta\theta/2] \times
       [\varphi_i - \Delta\varphi/2, \varphi_i + \Delta\varphi/2]$
built from the 1D `minmodSlope` limiter on the 5-cell stencil $(\Omega_0, \dots, \Omega_4)$. -/
@[expose] noncomputable def musclRecon2D (θi φi dθ dφ : ℝ) (x : ℝ × ℝ) (u : Fin 5 → ℝ) : ℝ :=
  u 0 +
    minmodSlope dθ (u 2) (u 0) (u 3) * (x.1 - θi) +
    minmodSlope dφ (u 4) (u 0) (u 1) * (x.2 - φi)

theorem musclRecon2D_def (θi φi dθ dφ : ℝ) (x : ℝ × ℝ) (u : Fin 5 → ℝ) :
    musclRecon2D θi φi dθ dφ x u =
      u 0 +
        minmodSlope dθ (u 2) (u 0) (u 3) * (x.1 - θi) +
        minmodSlope dφ (u 4) (u 0) (u 1) * (x.2 - φi) := rfl

/-- `musclRecon2D` maps zero stencil cell averages to `0` identically. -/
@[simp, grind =] theorem musclRecon2D_zero (θi φi dθ dφ : ℝ) (x : ℝ × ℝ) :
    musclRecon2D θi φi dθ dφ x 0 = 0 := by
  simp [musclRecon2D_def]

/-- `musclRecon2D` preserves the central cell average `u 0` over $V_i$ for positive cell widths. -/
theorem musclRecon2D_cellAvg (θi φi dθ dφ : ℝ) (hdθ : 0 < dθ) (hdφ : 0 < dφ) (u : Fin 5 → ℝ) :
    exactCellAvg (fun _ : Unit ↦ rectCellSet θi φi dθ dφ) ()
        (fun x ↦ musclRecon2D θi φi dθ dφ x u) = u 0 := by
  set sθ := minmodSlope dθ (u 2) (u 0) (u 3)
  set sφ := minmodSlope dφ (u 4) (u 0) (u 1)
  have heq : (fun x : ℝ × ℝ ↦ musclRecon2D θi φi dθ dφ x u) =
      fun x : ℝ × ℝ ↦ (u 0 - sθ * θi - sφ * φi) + sθ * x.1 + sφ * x.2 := by
    ext x; rw [musclRecon2D_def]; ring
  rw [heq, exactCellAvg_rect_affine (fun _ : Unit ↦ rectCellSet θi φi dθ dφ) () hdθ hdφ rfl]
  ring

/-- `musclRecon2D` reproduces any bivariate affine function $f(\theta, \varphi) =
a_0 + a_1 \theta + a_2 \varphi$ identically from its exact 5-cell stencil averages. -/
theorem musclRecon2D_affine_exact (θi φi dθ dφ : ℝ) (hdθ : 0 < dθ) (hdφ : 0 < dφ)
    (a₀ a₁ a₂ : ℝ) (x : ℝ × ℝ) :
    let f : ℝ × ℝ → ℝ := fun y ↦ a₀ + a₁ * y.1 + a₂ * y.2
    musclRecon2D θi φi dθ dφ x (fun j ↦ exactCellAvg (stencil5Cell θi φi dθ dφ) j f) = f x := by
  intro f
  set S := stencil5Cell θi φi dθ dφ
  have h0 : exactCellAvg S 0 f = f (θi, φi) :=
    exactCellAvg_rect_affine S 0 hdθ hdφ (stencil5Cell_zero θi φi dθ dφ) a₀ a₁ a₂
  have h1 : exactCellAvg S 1 f = f (θi, φi) + a₂ * dφ := by
    rw [exactCellAvg_rect_affine S 1 hdθ hdφ (stencil5Cell_one θi φi dθ dφ) a₀ a₁ a₂]
    dsimp [f]; ring
  have h2 : exactCellAvg S 2 f = f (θi, φi) - a₁ * dθ := by
    rw [exactCellAvg_rect_affine S 2 hdθ hdφ (stencil5Cell_two θi φi dθ dφ) a₀ a₁ a₂]
    dsimp [f]; ring
  have h3 : exactCellAvg S 3 f = f (θi, φi) + a₁ * dθ := by
    rw [exactCellAvg_rect_affine S 3 hdθ hdφ (stencil5Cell_three θi φi dθ dφ) a₀ a₁ a₂]
    dsimp [f]; ring
  have h4 : exactCellAvg S 4 f = f (θi, φi) - a₂ * dφ := by
    rw [exactCellAvg_rect_affine S 4 hdθ hdφ (stencil5Cell_four θi φi dθ dφ) a₀ a₁ a₂]
    dsimp [f]; ring
  rw [musclRecon2D_def, h0, h1, h2, h3, h4, minmodSlope_affine hdθ, minmodSlope_affine hdφ]
  dsimp [f]; ring

/-- Nine-cell $3 \times 3$ stencil $(\Omega_0, \Omega_1, \dots, \Omega_8)$ as rectangular subsets
of $\mathbb{R} \times \mathbb{R}$ centered at $(\theta_i, \varphi_i)$. -/
@[expose] noncomputable def stencil9Cell (θi φi dθ dφ : ℝ) : Fin 9 → Set (ℝ × ℝ)
  | ⟨0, _⟩ => rectCellSet θi φi dθ dφ
  | ⟨1, _⟩ => rectCellSet (θi - dθ) (φi + dφ) dθ dφ
  | ⟨2, _⟩ => rectCellSet θi (φi + dφ) dθ dφ
  | ⟨3, _⟩ => rectCellSet (θi + dθ) (φi + dφ) dθ dφ
  | ⟨4, _⟩ => rectCellSet (θi - dθ) φi dθ dφ
  | ⟨5, _⟩ => rectCellSet (θi + dθ) φi dθ dφ
  | ⟨6, _⟩ => rectCellSet (θi - dθ) (φi - dφ) dθ dφ
  | ⟨7, _⟩ => rectCellSet θi (φi - dφ) dθ dφ
  | ⟨8, _⟩ => rectCellSet (θi + dθ) (φi - dφ) dθ dφ

@[simp] theorem stencil9Cell_zero (θi φi dθ dφ : ℝ) :
    stencil9Cell θi φi dθ dφ 0 = rectCellSet θi φi dθ dφ := rfl
@[simp] theorem stencil9Cell_one (θi φi dθ dφ : ℝ) :
    stencil9Cell θi φi dθ dφ 1 = rectCellSet (θi - dθ) (φi + dφ) dθ dφ := rfl
@[simp] theorem stencil9Cell_two (θi φi dθ dφ : ℝ) :
    stencil9Cell θi φi dθ dφ 2 = rectCellSet θi (φi + dφ) dθ dφ := rfl
@[simp] theorem stencil9Cell_three (θi φi dθ dφ : ℝ) :
    stencil9Cell θi φi dθ dφ 3 = rectCellSet (θi + dθ) (φi + dφ) dθ dφ := rfl
@[simp] theorem stencil9Cell_four (θi φi dθ dφ : ℝ) :
    stencil9Cell θi φi dθ dφ 4 = rectCellSet (θi - dθ) φi dθ dφ := rfl
@[simp] theorem stencil9Cell_five (θi φi dθ dφ : ℝ) :
    stencil9Cell θi φi dθ dφ 5 = rectCellSet (θi + dθ) φi dθ dφ := rfl
@[simp] theorem stencil9Cell_six (θi φi dθ dφ : ℝ) :
    stencil9Cell θi φi dθ dφ 6 = rectCellSet (θi - dθ) (φi - dφ) dθ dφ := rfl
@[simp] theorem stencil9Cell_seven (θi φi dθ dφ : ℝ) :
    stencil9Cell θi φi dθ dφ 7 = rectCellSet θi (φi - dφ) dθ dφ := rfl
@[simp] theorem stencil9Cell_eight (θi φi dθ dφ : ℝ) :
    stencil9Cell θi φi dθ dφ 8 = rectCellSet (θi + dθ) (φi - dφ) dθ dφ := rfl

/-- Standard optimal linear weights $\lambda = (1/2, 1/8, 1/8, 1/8, 1/8)$ for third-order 2D
CWENO reconstruction on the central quadratic stencil and four quadrant linear sub-stencils. -/
@[expose] noncomputable def cwenoWeights2D : Fin 5 → ℝ := ![1 / 2, 1 / 8, 1 / 8, 1 / 8, 1 / 8]

theorem cwenoWeights2D_def :
    cwenoWeights2D = ![1 / 2, 1 / 8, 1 / 8, 1 / 8, 1 / 8] := rfl

theorem cwenoWeights2D_nonneg (k : Fin 5) : 0 ≤ cwenoWeights2D k := by
  fin_cases k <;> norm_num [cwenoWeights2D_def]

theorem sum_cwenoWeights2D : ∑ k : Fin 5, cwenoWeights2D k = 1 := by
  simp [cwenoWeights2D_def, Fin.sum_univ_five]; norm_num

theorem cwenoWeights2D_zero_ne : cwenoWeights2D 0 ≠ 0 := by
  norm_num [cwenoWeights2D_def]

/-- Optimal quadratic coefficients $(c_0, c_1, c_2, c_3, c_4, c_5)$ in the zero-mean
$\mathbb{P}_2(\theta, \varphi)$ basis fitted to 9-cell stencil averages `u : Fin 9 → ℝ`. -/
@[expose] noncomputable def cwenoOptCoeffs2D (dθ dφ : ℝ) (u : Fin 9 → ℝ) : Fin 6 → ℝ :=
  ![u 0,
    (u 5 - u 4) / (2 * dθ),
    (u 2 - u 7) / (2 * dφ),
    (u 5 - 2 * u 0 + u 4) / (2 * dθ ^ 2),
    (u 2 - 2 * u 0 + u 7) / (2 * dφ ^ 2),
    (u 3 - u 1 - u 8 + u 6) / (4 * dθ * dφ)]

theorem cwenoOptCoeffs2D_def (dθ dφ : ℝ) (u : Fin 9 → ℝ) :
    cwenoOptCoeffs2D dθ dφ u =
      ![u 0,
        (u 5 - u 4) / (2 * dθ),
        (u 2 - u 7) / (2 * dφ),
        (u 5 - 2 * u 0 + u 4) / (2 * dθ ^ 2),
        (u 2 - 2 * u 0 + u 7) / (2 * dφ ^ 2),
        (u 3 - u 1 - u 8 + u 6) / (4 * dθ * dφ)] := rfl

@[simp] theorem cwenoOptCoeffs2D_zero (dθ dφ : ℝ) : cwenoOptCoeffs2D dθ dφ 0 = 0 := by
  ext i; fin_cases i <;> simp [cwenoOptCoeffs2D_def]

/-- Evaluate zero-mean $\mathbb{P}_2(\theta, \varphi)$ basis coefficients `c : Fin 6 → ℝ` at
`x = (θ, φ)`. -/
@[expose] noncomputable def evalQuadBasis2D (θi φi dθ dφ : ℝ) (c : Fin 6 → ℝ) (x : ℝ × ℝ) : ℝ :=
  c 0 + c 1 * (x.1 - θi) + c 2 * (x.2 - φi) +
    c 3 * ((x.1 - θi) ^ 2 - dθ ^ 2 / 12) +
    c 4 * ((x.2 - φi) ^ 2 - dφ ^ 2 / 12) +
    c 5 * (x.1 - θi) * (x.2 - φi)

theorem evalQuadBasis2D_def (θi φi dθ dφ : ℝ) (c : Fin 6 → ℝ) (x : ℝ × ℝ) :
    evalQuadBasis2D θi φi dθ dφ c x =
      c 0 + c 1 * (x.1 - θi) + c 2 * (x.2 - φi) +
        c 3 * ((x.1 - θi) ^ 2 - dθ ^ 2 / 12) +
        c 4 * ((x.2 - φi) ^ 2 - dφ ^ 2 / 12) +
        c 5 * (x.1 - θi) * (x.2 - φi) := rfl

/-- Optimal $\mathbb{P}_2$ polynomial $p_{\mathrm{opt}}(\theta, \varphi)$ on the 9-cell stencil. -/
@[expose] noncomputable def cwenoOptPoly2D (θi φi dθ dφ : ℝ) (u : Fin 9 → ℝ) (x : ℝ × ℝ) : ℝ :=
  evalQuadBasis2D θi φi dθ dφ (cwenoOptCoeffs2D dθ dφ u) x

theorem cwenoOptPoly2D_def (θi φi dθ dφ : ℝ) (u : Fin 9 → ℝ) (x : ℝ × ℝ) :
    cwenoOptPoly2D θi φi dθ dφ u x =
      evalQuadBasis2D θi φi dθ dφ (cwenoOptCoeffs2D dθ dφ u) x := rfl

/-- Linear basis coefficients of the four quadrant sub-stencil linear polynomials on the 9-cell
stencil. -/
@[expose] noncomputable def cwenoDirCoeffs2D (dθ dφ : ℝ) (u : Fin 9 → ℝ) : Fin 4 → Fin 6 → ℝ
  | ⟨0, _⟩ => ![u 0, (u 5 - u 0) / dθ, (u 2 - u 0) / dφ, 0, 0, 0]
  | ⟨1, _⟩ => ![u 0, (u 0 - u 4) / dθ, (u 2 - u 0) / dφ, 0, 0, 0]
  | ⟨2, _⟩ => ![u 0, (u 0 - u 4) / dθ, (u 0 - u 7) / dφ, 0, 0, 0]
  | ⟨3, _⟩ => ![u 0, (u 5 - u 0) / dθ, (u 0 - u 7) / dφ, 0, 0, 0]

theorem cwenoDirCoeffs2D_def (dθ dφ : ℝ) (u : Fin 9 → ℝ) (m : Fin 4) :
    cwenoDirCoeffs2D dθ dφ u m = match m with
      | ⟨0, _⟩ => ![u 0, (u 5 - u 0) / dθ, (u 2 - u 0) / dφ, 0, 0, 0]
      | ⟨1, _⟩ => ![u 0, (u 0 - u 4) / dθ, (u 2 - u 0) / dφ, 0, 0, 0]
      | ⟨2, _⟩ => ![u 0, (u 0 - u 4) / dθ, (u 0 - u 7) / dφ, 0, 0, 0]
      | ⟨3, _⟩ => ![u 0, (u 5 - u 0) / dθ, (u 0 - u 7) / dφ, 0, 0, 0] := by
  fin_cases m <;> rfl

@[simp] theorem cwenoDirCoeffs2D_zero (dθ dφ : ℝ) : cwenoDirCoeffs2D dθ dφ 0 = 0 := by
  ext k i; fin_cases k <;> fin_cases i <;> simp [cwenoDirCoeffs2D]

/-- Four quadrant linear directional sub-stencil polynomials $(p_1, p_2, p_3, p_4)$ on the 9-cell
stencil. -/
@[expose]
noncomputable def cwenoDirPolys2D (θi φi dθ dφ : ℝ) (u : Fin 9 → ℝ) : Fin 4 → (ℝ × ℝ → ℝ) :=
  fun k x ↦ evalQuadBasis2D θi φi dθ dφ (cwenoDirCoeffs2D dθ dφ u k) x

theorem cwenoDirPolys2D_def (θi φi dθ dφ : ℝ) (u : Fin 9 → ℝ) (k : Fin 4) (x : ℝ × ℝ) :
    cwenoDirPolys2D θi φi dθ dφ u k x =
      evalQuadBasis2D θi φi dθ dφ (cwenoDirCoeffs2D dθ dφ u k) x := rfl

/-- Multivariate polynomial representation of zero-mean $\mathbb{P}_2$ basis coefficients on
`Fin 2 → ℝ`. -/
@[expose] noncomputable def quadMvPoly (θi φi dθ dφ : ℝ) (c : Fin 6 → ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  let d0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - MvPolynomial.C θi
  let d1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 - MvPolynomial.C φi
  MvPolynomial.C (c 0) + MvPolynomial.C (c 1) * d0 + MvPolynomial.C (c 2) * d1 +
    MvPolynomial.C (c 3) * (d0 ^ 2 - MvPolynomial.C (dθ ^ 2 / 12)) +
    MvPolynomial.C (c 4) * (d1 ^ 2 - MvPolynomial.C (dφ ^ 2 / 12)) +
    MvPolynomial.C (c 5) * (d0 * d1)

theorem quadMvPoly_def (θi φi dθ dφ : ℝ) (c : Fin 6 → ℝ) :
    quadMvPoly θi φi dθ dφ c =
      MvPolynomial.C (c 0) + MvPolynomial.C (c 1) * (MvPolynomial.X 0 - MvPolynomial.C θi) +
        MvPolynomial.C (c 2) * (MvPolynomial.X 1 - MvPolynomial.C φi) +
        MvPolynomial.C (c 3) * ((MvPolynomial.X 0 - MvPolynomial.C θi) ^ 2 -
          MvPolynomial.C (dθ ^ 2 / 12)) +
        MvPolynomial.C (c 4) * ((MvPolynomial.X 1 - MvPolynomial.C φi) ^ 2 -
          MvPolynomial.C (dφ ^ 2 / 12)) +
        MvPolynomial.C (c 5) * ((MvPolynomial.X 0 - MvPolynomial.C θi) *
          (MvPolynomial.X 1 - MvPolynomial.C φi)) := rfl

@[simp] theorem quadMvPoly_zero (θi φi dθ dφ : ℝ) : quadMvPoly θi φi dθ dφ 0 = 0 := by
  simp [quadMvPoly]

/-- Bivariate Jiang-Shu smoothness indicators $(SI_0, SI_1, SI_2, SI_3, SI_4)$ of the 5 CWENO
stencil polynomials over cell $V_i$. -/
@[expose] noncomputable def cwenoSmoothness2D (θi φi dθ dφ : ℝ) (u : Fin 9 → ℝ) : Fin 5 → ℝ :=
  let V : Set (Fin 2 → ℝ) :=
    Set.univ.pi ![Set.Icc (θi - dθ / 2) (θi + dθ / 2), Set.Icc (φi - dφ / 2) (φi + dφ / 2)]
  let cStencils : Fin 5 → Fin 6 → ℝ :=
    cwenoStencils cwenoWeights2D (cwenoOptCoeffs2D dθ dφ u) (cwenoDirCoeffs2D dθ dφ u)
  fun k ↦ bivSmoothnessIndicator 2 V (quadMvPoly θi φi dθ dφ (cStencils k))

theorem cwenoSmoothness2D_def (θi φi dθ dφ : ℝ) (u : Fin 9 → ℝ) (k : Fin 5) :
    cwenoSmoothness2D θi φi dθ dφ u k =
      bivSmoothnessIndicator 2
        (Set.univ.pi ![Set.Icc (θi - dθ / 2) (θi + dθ / 2),
          Set.Icc (φi - dφ / 2) (φi + dφ / 2)])
        (quadMvPoly θi φi dθ dφ
          (cwenoStencils cwenoWeights2D (cwenoOptCoeffs2D dθ dφ u)
            (cwenoDirCoeffs2D dθ dφ u) k)) := rfl

theorem cwenoSmoothness2D_nonneg (θi φi dθ dφ : ℝ) (u : Fin 9 → ℝ) (k : Fin 5) :
    0 ≤ cwenoSmoothness2D θi φi dθ dφ u k :=
  bivSmoothnessIndicator_nonneg 2 _ _

@[simp] theorem cwenoSmoothness2D_zero (θi φi dθ dφ : ℝ) :
    cwenoSmoothness2D θi φi dθ dφ 0 = 0 := by
  ext k
  dsimp only [cwenoSmoothness2D]
  have hst : cwenoStencils cwenoWeights2D (cwenoOptCoeffs2D dθ dφ 0)
      (cwenoDirCoeffs2D dθ dφ 0) k = 0 := by
    rw [cwenoOptCoeffs2D_zero, cwenoDirCoeffs2D_zero]
    refine Fin.cases ?_ (fun _ ↦ rfl) k
    exact cwenoCentral_const sum_cwenoWeights2D cwenoWeights2D_zero_ne 0
  rw [hst, quadMvPoly_zero, bivSmoothnessIndicator_zero, Pi.zero_apply]

/-- Concrete third-order 2D CWENO reconstruction operator on cell
$V_i = [\theta_i - \Delta\theta/2, \theta_i + \Delta\theta/2] \times
       [\varphi_i - \Delta\varphi/2, \varphi_i + \Delta\varphi/2]$
built using `cwenoRecon` and `bivSmoothnessIndicator` on the 9-cell stencil
$(\Omega_0, \dots, \Omega_8)$. -/
@[expose]
noncomputable def cwenoRecon2D (ε τ : ℝ) (θi φi dθ dφ : ℝ) (x : ℝ × ℝ) (u : Fin 9 → ℝ) : ℝ :=
  cwenoRecon ε τ cwenoWeights2D (cwenoSmoothness2D θi φi dθ dφ u)
    (cwenoOptPoly2D θi φi dθ dφ u) (cwenoDirPolys2D θi φi dθ dφ u) x

theorem cwenoRecon2D_def (ε τ : ℝ) (θi φi dθ dφ : ℝ) (x : ℝ × ℝ) (u : Fin 9 → ℝ) :
    cwenoRecon2D ε τ θi φi dθ dφ x u =
      cwenoRecon ε τ cwenoWeights2D (cwenoSmoothness2D θi φi dθ dφ u)
        (cwenoOptPoly2D θi φi dθ dφ u) (cwenoDirPolys2D θi φi dθ dφ u) x := rfl

/-- `cwenoRecon2D` maps zero stencil cell averages to `0` identically. -/
@[simp, grind =] theorem cwenoRecon2D_zero (ε τ θi φi dθ dφ : ℝ) (x : ℝ × ℝ) :
    cwenoRecon2D ε τ θi φi dθ dφ x 0 = 0 := by
  rw [cwenoRecon2D_def, cwenoRecon_def, wenoZBlend_def]
  have hopt : cwenoOptPoly2D θi φi dθ dφ 0 = 0 := by
    ext y; simp [cwenoOptPoly2D_def, evalQuadBasis2D_def]
  have hdir : cwenoDirPolys2D θi φi dθ dφ 0 = 0 := by
    ext k y; fin_cases k <;> simp [cwenoDirPolys2D_def, cwenoDirCoeffs2D, evalQuadBasis2D_def]
  have hcent : cwenoCentral cwenoWeights2D (cwenoOptPoly2D θi φi dθ dφ 0)
      (cwenoDirPolys2D θi φi dθ dφ 0) = 0 := by
    rw [hopt, hdir]
    exact cwenoCentral_const sum_cwenoWeights2D cwenoWeights2D_zero_ne 0
  have hst : cwenoStencils cwenoWeights2D (cwenoOptPoly2D θi φi dθ dφ 0)
      (cwenoDirPolys2D θi φi dθ dφ 0) = 0 := by
    ext k y
    refine Fin.cases ?_ (fun _ ↦ ?_) k
    · simp [hcent]
    · simp [hdir]
  rw [hst]
  simp

/-- Exactness of `cwenoOptPoly2D` on every bivariate quadratic polynomial
$q(\theta, \varphi) = a_0 + a_1 \theta + a_2 \varphi + a_3 \theta^2 + a_4 \varphi^2 +
a_5 \theta \varphi$ from its exact 9-cell stencil averages. -/
theorem cwenoOptPoly2D_quadratic_exact (θi φi dθ dφ : ℝ) (hdθ : 0 < dθ) (hdφ : 0 < dφ)
    (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) (x : ℝ × ℝ) :
    let q : ℝ × ℝ → ℝ :=
      fun y ↦ a₀ + a₁ * y.1 + a₂ * y.2 + a₃ * y.1 ^ 2 + a₄ * y.2 ^ 2 + a₅ * y.1 * y.2
    cwenoOptPoly2D θi φi dθ dφ (fun j ↦ exactCellAvg (stencil9Cell θi φi dθ dφ) j q) x =
      q x := by
  intro q
  set S := stencil9Cell θi φi dθ dφ
  have h0 := exactCellAvg_rect_quadratic S 0 hdθ hdφ (stencil9Cell_zero θi φi dθ dφ)
    a₀ a₁ a₂ a₃ a₄ a₅
  have h1 := exactCellAvg_rect_quadratic S 1 hdθ hdφ (stencil9Cell_one θi φi dθ dφ)
    a₀ a₁ a₂ a₃ a₄ a₅
  have h2 := exactCellAvg_rect_quadratic S 2 hdθ hdφ (stencil9Cell_two θi φi dθ dφ)
    a₀ a₁ a₂ a₃ a₄ a₅
  have h3 := exactCellAvg_rect_quadratic S 3 hdθ hdφ (stencil9Cell_three θi φi dθ dφ)
    a₀ a₁ a₂ a₃ a₄ a₅
  have h4 := exactCellAvg_rect_quadratic S 4 hdθ hdφ (stencil9Cell_four θi φi dθ dφ)
    a₀ a₁ a₂ a₃ a₄ a₅
  have h5 := exactCellAvg_rect_quadratic S 5 hdθ hdφ (stencil9Cell_five θi φi dθ dφ)
    a₀ a₁ a₂ a₃ a₄ a₅
  have h6 := exactCellAvg_rect_quadratic S 6 hdθ hdφ (stencil9Cell_six θi φi dθ dφ)
    a₀ a₁ a₂ a₃ a₄ a₅
  have h7 := exactCellAvg_rect_quadratic S 7 hdθ hdφ (stencil9Cell_seven θi φi dθ dφ)
    a₀ a₁ a₂ a₃ a₄ a₅
  have h8 := exactCellAvg_rect_quadratic S 8 hdθ hdφ (stencil9Cell_eight θi φi dθ dφ)
    a₀ a₁ a₂ a₃ a₄ a₅
  have hdθ0 : dθ ≠ 0 := hdθ.ne'
  have hdφ0 : dφ ≠ 0 := hdφ.ne'
  rw [cwenoOptPoly2D_def, evalQuadBasis2D_def, cwenoOptCoeffs2D_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change _ = q x
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  dsimp [q]
  field_simp
  ring

/-- Quadratic exactness of `cwenoRecon2D` in the optimal linear-weight regime ($\tau = 0$):
for every bivariate quadratic function $q(\theta, \varphi) = a_0 + a_1 \theta + a_2 \varphi +
a_3 \theta^2 + a_4 \varphi^2 + a_5 \theta \varphi$, `cwenoRecon2D` reproduces $q$ identically
from its exact 9-cell stencil averages. -/
theorem cwenoRecon2D_quadratic_exact (ε θi φi dθ dφ : ℝ) (hdθ : 0 < dθ) (hdφ : 0 < dφ)
    (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) (x : ℝ × ℝ) :
    let q : ℝ × ℝ → ℝ :=
      fun y ↦ a₀ + a₁ * y.1 + a₂ * y.2 + a₃ * y.1 ^ 2 + a₄ * y.2 ^ 2 + a₅ * y.1 * y.2
    cwenoRecon2D ε 0 θi φi dθ dφ x (fun j ↦ exactCellAvg (stencil9Cell θi φi dθ dφ) j q) =
      q x := by
  intro q
  rw [cwenoRecon2D_def, cwenoRecon_eq_pOpt_of_tau_zero sum_cwenoWeights2D cwenoWeights2D_zero_ne]
  exact cwenoOptPoly2D_quadratic_exact θi φi dθ dφ hdθ hdφ a₀ a₁ a₂ a₃ a₄ a₅ x

/-- Exactness of nonlinear WENO-Z `cwenoRecon2D` ($\tau = \mathrm{wenoZTau}(SI)$) on arbitrary
bivariate affine functions $f(\theta, \varphi) = a_0 + a_1 \theta + a_2 \varphi$. -/
theorem cwenoRecon2D_wenoZ_affine_exact (ε θi φi dθ dφ : ℝ) (hdθ : 0 < dθ) (hdφ : 0 < dφ)
    (a₀ a₁ a₂ : ℝ) (x : ℝ × ℝ) :
    let f : ℝ × ℝ → ℝ := fun y ↦ a₀ + a₁ * y.1 + a₂ * y.2
    let u : Fin 9 → ℝ := fun j ↦ exactCellAvg (stencil9Cell θi φi dθ dφ) j f
    let τ : ℝ := wenoZTau (cwenoSmoothness2D θi φi dθ dφ u)
    cwenoRecon2D ε τ θi φi dθ dφ x u = f x := by
  intro f u τ
  have hdθ0 : dθ ≠ 0 := hdθ.ne'
  have hdφ0 : dφ ≠ 0 := hdφ.ne'
  set S := stencil9Cell θi φi dθ dφ
  have h0 : u 0 = a₀ + a₁ * θi + a₂ * φi :=
    exactCellAvg_rect_affine S 0 hdθ hdφ (stencil9Cell_zero θi φi dθ dφ) a₀ a₁ a₂
  have h1 : u 1 = a₀ + a₁ * (θi - dθ) + a₂ * (φi + dφ) :=
    exactCellAvg_rect_affine S 1 hdθ hdφ (stencil9Cell_one θi φi dθ dφ) a₀ a₁ a₂
  have h2 : u 2 = a₀ + a₁ * θi + a₂ * (φi + dφ) :=
    exactCellAvg_rect_affine S 2 hdθ hdφ (stencil9Cell_two θi φi dθ dφ) a₀ a₁ a₂
  have h3 : u 3 = a₀ + a₁ * (θi + dθ) + a₂ * (φi + dφ) :=
    exactCellAvg_rect_affine S 3 hdθ hdφ (stencil9Cell_three θi φi dθ dφ) a₀ a₁ a₂
  have h4 : u 4 = a₀ + a₁ * (θi - dθ) + a₂ * φi :=
    exactCellAvg_rect_affine S 4 hdθ hdφ (stencil9Cell_four θi φi dθ dφ) a₀ a₁ a₂
  have h5 : u 5 = a₀ + a₁ * (θi + dθ) + a₂ * φi :=
    exactCellAvg_rect_affine S 5 hdθ hdφ (stencil9Cell_five θi φi dθ dφ) a₀ a₁ a₂
  have h6 : u 6 = a₀ + a₁ * (θi - dθ) + a₂ * (φi - dφ) :=
    exactCellAvg_rect_affine S 6 hdθ hdφ (stencil9Cell_six θi φi dθ dφ) a₀ a₁ a₂
  have h7 : u 7 = a₀ + a₁ * θi + a₂ * (φi - dφ) :=
    exactCellAvg_rect_affine S 7 hdθ hdφ (stencil9Cell_seven θi φi dθ dφ) a₀ a₁ a₂
  have h8 : u 8 = a₀ + a₁ * (θi + dθ) + a₂ * (φi - dφ) :=
    exactCellAvg_rect_affine S 8 hdθ hdφ (stencil9Cell_eight θi φi dθ dφ) a₀ a₁ a₂
  set cAff : Fin 6 → ℝ := ![a₀ + a₁ * θi + a₂ * φi, a₁, a₂, 0, 0, 0]
  have hoptC : cwenoOptCoeffs2D dθ dφ u = cAff := by
    rw [funext_iff]
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, cwenoOptCoeffs2D_def, cAff,
      Matrix.cons_val_zero, Matrix.cons_val_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8]
    refine ⟨trivial, ?_⟩
    and_intros <;> field_simp [hdθ0, hdφ0] <;> ring
  have hdirC : ∀ k : Fin 4, cwenoDirCoeffs2D dθ dφ u k = cAff := by
    intro k
    fin_cases k <;>
      (dsimp only [cwenoDirCoeffs2D];
       rw [funext_iff];
       simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, cAff,
         Matrix.cons_val_zero, Matrix.cons_val_succ, h0, h2, h4, h5, h7];
       refine ⟨trivial, ?_⟩;
       and_intros <;> field_simp [hdθ0, hdφ0] <;> ring)
  have hcentC : cwenoCentral cwenoWeights2D (cwenoOptCoeffs2D dθ dφ u)
      (cwenoDirCoeffs2D dθ dφ u) = cAff := by
    rw [hoptC, show cwenoDirCoeffs2D dθ dφ u = fun _ ↦ cAff from funext hdirC]
    exact cwenoCentral_const sum_cwenoWeights2D cwenoWeights2D_zero_ne cAff
  have hstC : ∀ k : Fin 5, cwenoStencils cwenoWeights2D (cwenoOptCoeffs2D dθ dφ u)
      (cwenoDirCoeffs2D dθ dφ u) k = cAff :=
    fun k ↦ Fin.cases hcentC (fun j ↦ hdirC j) k
  have hsi : ∀ k : Fin 5, cwenoSmoothness2D θi φi dθ dφ u k =
      cwenoSmoothness2D θi φi dθ dφ u 0 := fun k ↦ by
    dsimp only [cwenoSmoothness2D]
    rw [hstC k, hstC 0]
  rw [cwenoRecon2D_def]
  dsimp only [τ]
  rw [cwenoRecon_eq_pOpt_of_const_si sum_cwenoWeights2D cwenoWeights2D_zero_ne hsi]
  have hq := cwenoOptPoly2D_quadratic_exact θi φi dθ dφ hdθ hdφ a₀ a₁ a₂ 0 0 0 x
  simpa [u, f] using hq

/-- Cell-average conservation of `cwenoRecon2D`: for any stencil data `u : Fin 9 → ℝ`, `0 < ε`,
`0 ≤ τ`, `0 < dθ`, and `0 < dφ`, the exact cell average of `cwenoRecon2D` over $V_i$ equals
`u 0`. -/
theorem cwenoRecon2D_wenoZ_cellAvg (ε τ θi φi dθ dφ : ℝ)
    (hε : 0 < ε) (hτ : 0 ≤ τ) (hdθ : 0 < dθ) (hdφ : 0 < dφ) (u : Fin 9 → ℝ) :
    exactCellAvg (fun _ : Unit ↦ rectCellSet θi φi dθ dφ) ()
        (fun x ↦ cwenoRecon2D ε τ θi φi dθ dφ x u) = u 0 := by
  have hd : dθ * dφ ≠ 0 := (mul_pos hdθ hdφ).ne'
  set V1 : Unit → Set (ℝ × ℝ) := fun _ ↦ rectCellSet θi φi dθ dφ
  let basisLin : (Fin 6 → ℝ) →ₗ[ℝ] (ℝ × ℝ → ℝ) :=
    { toFun := evalQuadBasis2D θi φi dθ dφ
      map_add' := fun c d ↦ by ext x; simp only [evalQuadBasis2D_def, Pi.add_apply]; ring
      map_smul' := fun r c ↦ by
        ext x; simp only [evalQuadBasis2D_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have heval : ∀ c : Fin 6 → ℝ, exactCellAvg V1 () (basisLin c) = c 0 := fun c ↦ by
    have hcont : Continuous (basisLin c) := by
      change Continuous (fun x : ℝ × ℝ ↦ evalQuadBasis2D θi φi dθ dφ c x)
      simp only [evalQuadBasis2D_def]
      fun_prop
    rw [exactCellAvg_rectCellSet_eq V1 () hdθ hdφ rfl _ hcont]
    change (dθ * dφ)⁻¹ * ∫ θ in (θi - dθ / 2)..(θi + dθ / 2),
        ∫ φ in (φi - dφ / 2)..(φi + dφ / 2),
          evalQuadBasis2D θi φi dθ dφ c (θ, φ) = c 0
    have hexp : ∀ θ φ : ℝ,
        evalQuadBasis2D θi φi dθ dφ c (θ, φ) =
          c 0 + c 1 * (θ - θi) + c 2 * (φ - φi) +
            c 3 * ((θ - θi) ^ 2 - dθ ^ 2 / 12) +
            c 4 * ((φ - φi) ^ 2 - dφ ^ 2 / 12) +
            c 5 * ((θ - θi) * (φ - φi)) := fun θ φ ↦ by
      simp only [evalQuadBasis2D_def]; ring
    simp_rw [hexp, rect_integral_shifted_quad]
    field_simp
  have hcomm : ∀ (cOpt : Fin 6 → ℝ) (cDir : Fin 4 → Fin 6 → ℝ),
      cwenoRecon ε τ cwenoWeights2D (cwenoSmoothness2D θi φi dθ dφ u)
          (basisLin cOpt) (fun k ↦ basisLin (cDir k)) =
        basisLin (cwenoRecon ε τ cwenoWeights2D (cwenoSmoothness2D θi φi dθ dφ u) cOpt cDir) := by
    intro cOpt cDir
    rw [cwenoRecon_def, cwenoRecon_def, wenoZBlend_def, wenoZBlend_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
    congr 1
    refine Fin.cases ?_ (fun j ↦ rfl) k
    simp only [cwenoStencils_zero, cwenoCentral_def, map_smul, map_sub, map_sum]
  have hfun : (fun x ↦ cwenoRecon2D ε τ θi φi dθ dφ x u) =
      cwenoRecon ε τ cwenoWeights2D (cwenoSmoothness2D θi φi dθ dφ u)
        (basisLin (cwenoOptCoeffs2D dθ dφ u))
        (fun k ↦ basisLin (cwenoDirCoeffs2D dθ dφ u k)) := by
    ext x; rfl
  rw [hfun, hcomm, heval]
  have hdir0 : ∀ k : Fin 4,
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 0) (cwenoDirCoeffs2D dθ dφ u k) = u 0 :=
    fun k ↦ by fin_cases k <;> rfl
  exact cwenoRecon_map_linear (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 0)
    cwenoWeights2D_nonneg sum_cwenoWeights2D
    cwenoWeights2D_zero_ne hτ hε (cwenoSmoothness2D_nonneg θi φi dθ dφ u) rfl hdir0

end WellBalancedStrategy

end Papers.arxiv_2510_16002
