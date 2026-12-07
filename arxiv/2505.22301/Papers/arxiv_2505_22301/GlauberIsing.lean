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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1Boundary
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ClassicalValues
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2505_22301.CorrelatorDefs
public import Papers.arxiv_2505_22301.SingleTimeCorrelator
public import Papers.arxiv_2505_22301.TwoTimeCorrelator
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Physical Ageing, Appendix `(A3)`, and 1D Glauber–Ising Model (`T = 0, d = 1`)

Formalizes the phenomenological definition of physical ageing (Section 1, lines 246–254), the
remaining Appendix `F₁` reduction `(A3)` (`F₁(a, b, 0; c; w, z) = ₂F₁(a, b; c; w)`), and Section
3.3.1 (lines 613–662 and Figure 3) comparing the Schrödinger-invariant correlator predictions
with exact results for the 1D Glauber–Ising model at `T = 0` from Malte Henkel and Stoimen
Stoimenov, *Critical ageing correlators from Schrödinger-invariance* (`arXiv:2505.22301v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_22301.UndergoesPhysicalAgeing`: phenomenological physical-ageing
  specification (slow power-law relaxation, non-TTI, and dynamical scaling `gl:2`).
* `Papers.arxiv_2505_22301.appellF1_zero_param_right`, `appellF1_zero_param_left`: Appendix
  identity `(A3)` (`F₁(a, b, 0; c; w, z) = ₂F₁(a, b; c; w)`).
* `Papers.arxiv_2505_22301.glauberIsingTwoTimeResponse`,
  `glauberIsingTwoTimeResponse_eq_scalingForm`: matching `R_GI` to `2reponse` with
  `δ = 1/4, ξ = 0, ξ̃ = -1/2`.
* `Papers.arxiv_2505_22301.glauberIsingAutoCorrelator`,
  `glauberIsingAutoCorrelator_eq_arcsin`, `glauberIsing_no_tti_and_slow_relaxation`: exact
  auto-correlator `1DGIC`, `arctan`–`arcsin` equivalence, and slow relaxation / non-TTI.
* `Papers.arxiv_2505_22301.glauberIsingAutoCorrelatorAnsatz`,
  `glauberIsingAutoCorrelatorAnsatz_tendsto_one`, `glauberIsing_nu_unique`,
  `glauberIsing_appellF1_at_zero`, `glauberIsingAutoCorrelatorAnsatz_neg_half_tendsto_atTop`:
  `ν`-family `gl:autoC-GI1D`, `y → 1⁺` limit and uniqueness of `ν = 0` for `ν > -1/2`, `ν = -1/2`
  singularity, and exact recovery of `1DGIC` at `ν = 0` (`C_∞ = 2√2/π`, Figure 3).
* `Papers.arxiv_2505_22301.glauberIsingSingleTimeCorrelator`,
  `glauberIsing_singleTime_eq_erfc`: single-time correlator `erfc(r / (2√t))` and `gl:Ising1D`.

## Source correspondence

* `stoimenov15-correlateur-arxiv.tex`:
  - Section 1 (lines 246–254, 318–326): definition of physical ageing.
  - Section 3.3.1 (lines 613–662), Figure 3 (`stoimenov15-autoC-IEL.eps`), and `1DGIC`,
    `gl:autoC-GI1D`, `gl:Ising1D`.
  - Appendix `(A3)` (lines 834–836).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22301

open Filter MeasureTheory Set Topology

/-! ### Physical ageing definition (Section 1, lines 246–254) -/

/-- Phenomenological definition of physical ageing (Section 1, lines 246–254, and `gl:2`–`gl:3a`,
lines 318–326):
1. Slow algebraic (non-exponential) relaxation with dynamical exponent `z > 0` (`gl:3a`).
2. Absence of time-translation invariance (`C(s₁ + τ, s₁; r) ≠ C(s₂ + τ, s₂; r)`).
3. Dynamical scaling `C(t, s; r) = s^{-b} F_C(t / s; ‖r‖ / s^{1/z})` (`gl:2`). -/
def UndergoesPhysicalAgeing {d : ℕ} (z b : ℝ) (F_C : ℝ → ℝ → ℝ)
    (C : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < z ∧
    (∃ lambdaC C₀ : ℝ, C₀ ≠ 0 ∧
      Tendsto (fun y : ℝ ↦ y ^ (lambdaC / z) * F_C y 0) atTop (𝓝 C₀)) ∧
    (∃ s₁ s₂ τ : ℝ, 0 < s₁ ∧ 0 < s₂ ∧ 0 < τ ∧
      ∃ r : EuclideanSpace ℝ (Fin d), C (s₁ + τ) s₁ r ≠ C (s₂ + τ) s₂ r) ∧
    (∀ ⦃s t : ℝ⦄, 0 < s → s < t → ∀ r : EuclideanSpace ℝ (Fin d),
      C t s r = ageingCorrelatorScalingForm z b F_C t s r)

theorem undergoesPhysicalAgeing_def {d : ℕ} (z b : ℝ) (F_C : ℝ → ℝ → ℝ)
    (C : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    UndergoesPhysicalAgeing z b F_C C ↔
      0 < z ∧
      (∃ lambdaC C₀ : ℝ, C₀ ≠ 0 ∧
        Tendsto (fun y : ℝ ↦ y ^ (lambdaC / z) * F_C y 0) atTop (𝓝 C₀)) ∧
      (∃ s₁ s₂ τ : ℝ, 0 < s₁ ∧ 0 < s₂ ∧ 0 < τ ∧
        ∃ r : EuclideanSpace ℝ (Fin d), C (s₁ + τ) s₁ r ≠ C (s₂ + τ) s₂ r) ∧
      (∀ ⦃s t : ℝ⦄, 0 < s → s < t → ∀ r : EuclideanSpace ℝ (Fin d),
        C t s r = ageingCorrelatorScalingForm z b F_C t s r) :=
  Iff.rfl

/-! ### Appendix `(A3)`: vanishing second numerator parameter in `F₁` -/

/-- Appendix `(A3)` (line 835): `F₁(α; β, 0; γ; x, y) = ₂F₁(α, β; γ; x)`. -/
theorem appellF1_zero_param_right {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] (α β γ x y : K) :
    Hypergeometric.appellF1 α β (0 : K) γ x y = ordinaryHypergeometric α β γ x := by
  rw [Hypergeometric.appellF1_eq_tsum_prod, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  have hinj : Function.Injective (fun m : ℕ ↦ (m, (0 : ℕ))) := fun _ _ h ↦ (Prod.mk.inj h).1
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun m ↦ ?_
    simp [ordinaryHypergeometricCoefficient, smul_eq_mul]
  · rintro ⟨m, n⟩ hmem
    refine ⟨m, ?_⟩
    by_contra hne
    have hn : n ≠ 0 := fun hn0 ↦ hne (Prod.ext rfl hn0.symm)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hpoch : (ascPochhammer K (k + 1)).eval (0 : K) = 0 := by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
    exact hmem (by simp [Hypergeometric.appellF1Coeff_apply, hpoch])

/-- Symmetric form of Appendix `(A3)`: `F₁(α; 0, β'; γ; x, y) = ₂F₁(α, β'; γ; y)`. -/
theorem appellF1_zero_param_left {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] (α β' γ x y : K) :
    Hypergeometric.appellF1 α (0 : K) β' γ x y = ordinaryHypergeometric α β' γ y := by
  rw [Hypergeometric.appellF1_symm, appellF1_zero_param_right]

/-! ### 1D Glauber–Ising two-time response (line 628) -/

/-- Exact two-time response function of the 1D Glauber–Ising model at `T = 0` (line 628):
`R_GI(t, s; r) = s^{-1} (t/s - 1)^{-1/2} exp(-r^2 / (2 (t - s)))`. -/
def glauberIsingTwoTimeResponse (t s r : ℝ) : ℝ :=
  s ^ (-1 : ℝ) * (t / s - 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * (r ^ 2 / (t - s)))

theorem glauberIsingTwoTimeResponse_def :
    glauberIsingTwoTimeResponse = fun t s r : ℝ ↦
      s ^ (-1 : ℝ) * (t / s - 1) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * (r ^ 2 / (t - s))) := by
  funext t s r; rfl

@[simp]
theorem glauberIsingTwoTimeResponse_apply (t s r : ℝ) :
    glauberIsingTwoTimeResponse t s r =
      s ^ (-1 : ℝ) * (t / s - 1) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * (r ^ 2 / (t - s))) := by
  rfl

/-- Matching `glauberIsingTwoTimeResponse` to `twoTimeResponseScalingForm` (`2reponse`) with
`R₀ = 1`, `M = 1`, `δ = 1/4`, `ξ = 0`, `ξ̃ = -1/2` (`a = 0`, `a' = -1/2`, `λ_R = 1`, line 630).
Also covers arbitrary non-universal `M ≥ 0` via the spatial rescaling `r ↦ √M r`. -/
theorem glauberIsingTwoTimeResponse_eq_scalingForm (t s r : ℝ) :
    glauberIsingTwoTimeResponse t s r =
      twoTimeResponseScalingForm (d := 1) 1 1 0 (-(1 / 2 : ℝ)) 1 t s (euclid1D r) := by
  rw [glauberIsingTwoTimeResponse_apply, twoTimeResponseScalingForm_apply, norm_sq_euclid1D]
  have h1 : (-1 - (0 : ℝ)) = (-1 : ℝ) := by ring
  have h2 : (1 + -(1 / 2 : ℝ) - 1 / 2) = (0 : ℝ) := by ring
  have h3 : (-1 - -(1 / 2 : ℝ)) = -(1 / 2 : ℝ) := by ring
  rw [h1, h2, h3, Real.rpow_zero]
  ring

theorem glauberIsingTwoTimeResponse_rescaled_eq_scalingForm {M : ℝ} (hM : 0 ≤ M) (t s r : ℝ) :
    glauberIsingTwoTimeResponse t s (Real.sqrt M * r) =
      twoTimeResponseScalingForm (d := 1) 1 M 0 (-(1 / 2 : ℝ)) 1 t s (euclid1D r) := by
  rw [glauberIsingTwoTimeResponse_eq_scalingForm, twoTimeResponseScalingForm_apply,
    twoTimeResponseScalingForm_apply, norm_sq_euclid1D, norm_sq_euclid1D, mul_pow,
    Real.sq_sqrt hM]
  ring_nf

theorem glauberIsingTwoTimeResponse_eq_nonEquil {t s r : ℝ} (hs : 0 < s) (hst : s < t) :
    glauberIsingTwoTimeResponse t s r =
      nonEquilTwoPointResponse (d := 1) 0 (-(1 / 2 : ℝ)) 1 1 (1 / 4 : ℝ) t s (euclid1D r) := by
  rw [glauberIsingTwoTimeResponse_eq_scalingForm]
  exact (nonEquilTwoPointResponse_eq_scalingForm 0 (-(1 / 2 : ℝ)) 1 1 (1 / 4) 0 (-(1 / 2)) 1 t s
    (euclid1D r) hs hst (by norm_num) (by norm_num) (by norm_num)).symm

/-! ### Exact 1D Glauber–Ising auto-correlator (`1DGIC`, line 633) -/

/-- Exact two-time auto-correlator of the 1D Glauber–Ising model at `T = 0` (`1DGIC`, line 633):
`C_GI(y s, s) = (2 / π) arctan √(2 / (y - 1))`. -/
def glauberIsingAutoCorrelator (y : ℝ) : ℝ :=
  (2 / Real.pi) * Real.arctan (Real.sqrt (2 / (y - 1)))

theorem glauberIsingAutoCorrelator_def :
    glauberIsingAutoCorrelator = fun y : ℝ ↦
      (2 / Real.pi) * Real.arctan (Real.sqrt (2 / (y - 1))) := by
  funext y; rfl

@[simp]
theorem glauberIsingAutoCorrelator_apply (y : ℝ) :
    glauberIsingAutoCorrelator y = (2 / Real.pi) * Real.arctan (Real.sqrt (2 / (y - 1))) := by
  rfl

/-- Equivalent `arcsin` representation `(2 / π) arcsin √(2 / (y + 1))` for `1 < y` (`1DGIC`,
line 633). -/
theorem glauberIsingAutoCorrelator_eq_arcsin {y : ℝ} (hy : 1 < y) :
    glauberIsingAutoCorrelator y = (2 / Real.pi) * Real.arcsin (Real.sqrt (2 / (y + 1))) := by
  have hy_sub : 0 < y - 1 := sub_pos.mpr hy
  have hy_add : 0 < y + 1 := by linarith
  let u : ℝ := Real.sqrt (2 / (y + 1))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos two_pos hy_add)
  have hu_sq : u ^ 2 = 2 / (y + 1) := Real.sq_sqrt (div_pos two_pos hy_add).le
  have hu_lt_one : u < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_pos two_pos hy_add).le ((div_lt_one hy_add).mpr (by linarith))
  have hsub_sq : 1 - u ^ 2 = (y - 1) / (y + 1) := by
    rw [hu_sq]; field_simp [hy_add.ne']; ring
  have hcos_pos : 0 < Real.sqrt (1 - u ^ 2) :=
    Real.sqrt_pos.mpr (by rw [hsub_sq]; exact div_pos hy_sub hy_add)
  have htan : Real.tan (Real.arcsin u) = Real.sqrt (2 / (y - 1)) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_arcsin (by linarith) hu_lt_one.le, Real.cos_arcsin,
      hsub_sq]
    have hdiv : u / Real.sqrt ((y - 1) / (y + 1)) =
        Real.sqrt ((2 / (y + 1)) / ((y - 1) / (y + 1))) := by
      dsimp only [u]
      rw [Real.sqrt_div (div_pos two_pos hy_add).le]
    rw [hdiv, div_div_div_cancel_right₀ hy_add.ne']
  have harcsin_pos : 0 < Real.arcsin u := Real.arcsin_pos.mpr hu_pos
  have harcsin_lt : Real.arcsin u < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hu_lt_one
  have harctan : Real.arctan (Real.sqrt (2 / (y - 1))) = Real.arcsin u := by
    rw [← htan]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) harcsin_lt
  rw [glauberIsingAutoCorrelator_apply, harctan]

/-- Equal-time normalization `C_GI(y s, s) → 1` as `y → 1⁺` (`C(s, s) = 1`, line 643). -/
theorem glauberIsingAutoCorrelator_tendsto_one :
    Tendsto glauberIsingAutoCorrelator (𝓝[>] 1) (𝓝 1) := by
  have harg : Tendsto (fun y : ℝ ↦ Real.sqrt (2 / (y + 1))) (𝓝[>] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun y : ℝ ↦ Real.sqrt (2 / (y + 1))) 1 := by
      refine ContinuousAt.sqrt ?_
      exact ContinuousAt.div continuousAt_const (continuousAt_id.add continuousAt_const)
        (by norm_num)
    simpa only [show (2 : ℝ) / ((1 : ℝ) + 1) = 1 by norm_num, Real.sqrt_one] using
      hc.continuousWithinAt.tendsto
  have hlim : Tendsto (fun y : ℝ ↦ (2 / Real.pi) * Real.arcsin (Real.sqrt (2 / (y + 1))))
      (𝓝[>] 1) (𝓝 1) := by
    have h1 := (Real.continuous_arcsin.continuousAt.tendsto.comp harg).const_mul (2 / Real.pi)
    simpa only [Function.comp_apply, Real.arcsin_one,
      show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero]] using h1
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (glauberIsingAutoCorrelator_eq_arcsin hy).symm

/-- Large-`y` power-law asymptotics `y^{1/2} C_GI(y) → 2 √2 / π` (`C_∞ = 2 √2 / π`, line 641). -/
theorem glauberIsingAutoCorrelator_tendsto_asymptotic :
    Tendsto (fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * glauberIsingAutoCorrelator y)
      atTop (𝓝 (2 * Real.sqrt 2 / Real.pi)) := by
  have hadd_top : Tendsto (fun y : ℝ ↦ y + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hdiv0 : Tendsto (fun y : ℝ ↦ (2 : ℝ) / (y + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hadd_top
  have hsqrt0 : Tendsto (fun y : ℝ ↦ Real.sqrt (2 / (y + 1))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ Real.sqrt (2 / (y + 1))) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hdiv0
    simpa only [Real.sqrt_zero] using h0
  have hslope : Tendsto (fun x : ℝ ↦ Real.arcsin x / x) (𝓝[≠] 0) (𝓝 1) := by
    have hd : HasDerivAt Real.arcsin (1 : ℝ) 0 := by
      simpa using Real.hasDerivAt_arcsin (x := (0 : ℝ)) (by norm_num) (by norm_num)
    refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [slope_def_field, div_eq_inv_mul]
  have hsqrt_ne : ∀ᶠ y in atTop, Real.sqrt (2 / (y + 1)) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    exact (Real.sqrt_pos.mpr (div_pos two_pos (by linarith))).ne'
  have hasin_ratio : Tendsto (fun y : ℝ ↦ Real.arcsin (Real.sqrt (2 / (y + 1))) /
      Real.sqrt (2 / (y + 1))) atTop (𝓝 1) :=
    hslope.comp (tendsto_nhdsWithin_iff.mpr ⟨hsqrt0, hsqrt_ne⟩)
  have hysqrt : Tendsto (fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.sqrt (2 / (y + 1)))
      atTop (𝓝 (Real.sqrt 2)) := by
    have hrat : Tendsto (fun y : ℝ ↦ 2 / (1 + y⁻¹)) atTop (𝓝 2) := by
      have h1 : Tendsto (fun y : ℝ ↦ 1 + y⁻¹) atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
      have hdiv : Tendsto (fun y : ℝ ↦ (2 : ℝ) / (1 + y⁻¹)) atTop (𝓝 ((2 : ℝ) / 1)) :=
        tendsto_const_nhds.div h1 one_ne_zero
      simpa only [div_one] using hdiv
    have hlim : Tendsto (fun y : ℝ ↦ Real.sqrt (2 / (1 + y⁻¹))) atTop (𝓝 (Real.sqrt 2)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hrat
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy0
    have hy1 : 0 < y + 1 := by linarith
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hy0.le]
    congr 1
    field_simp [hy0.ne', hy1.ne']
  have hprod := (tendsto_const_nhds (x := 2 / Real.pi)).mul (hysqrt.mul hasin_ratio)
  have hlim_val : (2 / Real.pi) * (Real.sqrt 2 * 1) = 2 * Real.sqrt 2 / Real.pi := by ring
  rw [hlim_val] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
  have hne : Real.sqrt (2 / (y + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos two_pos (by linarith))).ne'
  rw [glauberIsingAutoCorrelator_eq_arcsin hy]
  calc
    (2 / Real.pi) *
        (y ^ (1 / 2 : ℝ) * Real.sqrt (2 / (y + 1)) *
          (Real.arcsin (Real.sqrt (2 / (y + 1))) / Real.sqrt (2 / (y + 1))))
      = y ^ (1 / 2 : ℝ) * ((2 / Real.pi) * Real.arcsin (Real.sqrt (2 / (y + 1)))) := by
        field_simp [hne]

/-- For any fixed time lag `τ > 0`, `s ↦ C_GI(s + τ, s)` is strictly increasing on `(0, ∞)`
(relaxation slows down with increasing waiting time `s`, violating time-translation invariance),
and `C_GI` obeys `UndergoesPhysicalAgeing` (`b = 0, z = 2`). -/
theorem glauberIsing_no_tti_and_slow_relaxation :
    (∀ τ : ℝ, 0 < τ →
      StrictMonoOn (fun s : ℝ ↦ glauberIsingAutoCorrelator ((s + τ) / s)) (Set.Ioi 0)) ∧
    UndergoesPhysicalAgeing (d := 1) 2 0 (fun y _ ↦ glauberIsingAutoCorrelator y)
      (fun t s _ ↦ glauberIsingAutoCorrelator (t / s)) := by
  have hmono : ∀ τ : ℝ, 0 < τ →
      StrictMonoOn (fun s : ℝ ↦ glauberIsingAutoCorrelator ((s + τ) / s)) (Set.Ioi 0) := by
    intro τ hτ s₁ (hs₁ : 0 < s₁) s₂ (hs₂ : 0 < s₂) hs12
    have hrewrite : ∀ s : ℝ, 0 < s → 2 / ((s + τ) / s - 1) = 2 * s / τ := fun s hs ↦ by
      field_simp [hs.ne', hτ.ne']; ring
    simp only [glauberIsingAutoCorrelator_apply, hrewrite s₁ hs₁, hrewrite s₂ hs₂]
    refine mul_lt_mul_of_pos_left (Real.arctan_strictMono (Real.sqrt_lt_sqrt ?_ ?_))
      (div_pos two_pos Real.pi_pos)
    · exact (div_pos (mul_pos two_pos hs₁) hτ).le
    · exact div_lt_div_of_pos_right (by linarith) hτ
  refine ⟨hmono, by norm_num, ⟨1, 2 * Real.sqrt 2 / Real.pi, ?_, ?_⟩, ?_, ?_⟩
  · positivity
  · simpa only [show (1 : ℝ) / 2 = 1 / 2 by rfl] using glauberIsingAutoCorrelator_tendsto_asymptotic
  · refine ⟨1, 2, 1, zero_lt_one, two_pos, zero_lt_one, 0, ?_⟩
    exact (hmono 1 zero_lt_one (by norm_num) (by norm_num) (by norm_num)).ne
  · intro s t hs _ _
    simp [ageingCorrelatorScalingForm_apply, Real.rpow_zero]

/-! ### Power-law `F₁` family `gl:autoC-GI1D`, `y → 1⁺` uniqueness, and `ν = 0` recovery -/

/-- Exponent matching from `b = 0` (`exposants`) and regularity of the `(y - 1)` power in
`gl:autoC` (`-2 (δ - δ̃₂) + ν = 0`, lines 635–637). -/
theorem glauberIsing_exponents_of_constraints {ν ξTilde₂ δTilde₂ : ℝ}
    (hb : twoTimeAutoExponentB 1 0 (1 / 4) δTilde₂ ξTilde₂ = 0)
    (hreg : -2 * (1 / 4 - δTilde₂) + ν = 0) :
    δTilde₂ = 1 / 4 - ν / 2 ∧ ξTilde₂ = -1 / 4 - ν / 2 := by
  simp only [twoTimeAutoExponentB_apply, Nat.cast_one] at hb
  constructor <;> linarith

theorem twoTimeAutoExponentB_glauberIsing (ν : ℝ) :
    twoTimeAutoExponentB 1 0 (1 / 4) (1 / 4 - ν / 2) (-1 / 4 - ν / 2) = 0 := by
  simp only [twoTimeAutoExponentB_apply, Nat.cast_one]; ring

/-- Parametric 1D Glauber–Ising auto-correlator ansatz (`gl:autoC-GI1D`, line 638). -/
def glauberIsingAutoCorrelatorAnsatz (C_inf ν y : ℝ) : ℝ :=
  C_inf * y ^ ν * (y + 1) ^ (-(1 / 2 : ℝ) - ν) *
    Hypergeometric.appellF1 (1 / 2 - ν) (-ν) (1 / 2 + ν) (3 / 2) (1 / y) (2 / (y + 1))

theorem glauberIsingAutoCorrelatorAnsatz_def (C_inf ν : ℝ) :
    glauberIsingAutoCorrelatorAnsatz C_inf ν = fun y : ℝ ↦
      C_inf * y ^ ν * (y + 1) ^ (-(1 / 2 : ℝ) - ν) *
        Hypergeometric.appellF1 (1 / 2 - ν) (-ν) (1 / 2 + ν) (3 / 2) (1 / y) (2 / (y + 1)) := by
  funext y; rfl

@[simp]
theorem glauberIsingAutoCorrelatorAnsatz_apply (C_inf ν y : ℝ) :
    glauberIsingAutoCorrelatorAnsatz C_inf ν y =
      C_inf * y ^ ν * (y + 1) ^ (-(1 / 2 : ℝ) - ν) *
        Hypergeometric.appellF1 (1 / 2 - ν) (-ν) (1 / 2 + ν) (3 / 2) (1 / y) (2 / (y + 1)) := by
  rfl

/-- Agreement of `glauberIsingAutoCorrelatorAnsatz` with `corrGen` (`gl:autoC`) when `Ψ(Y) =
Ψ_∞ Y^ν` on `(0, 1)` for `-1 < ν < 1/2`. -/
theorem glauberIsingAutoCorrelatorAnsatz_eq_corrGen (T Ψ_inf ν : ℝ) (Φ : ℝ → ℝ)
    {s y : ℝ} (hs : 0 < s) (hy : 1 < y) (hν_lo : -1 < ν) (hν_hi : ν < 1 / 2)
    (hpsi : ∀ Y ∈ Set.Ioo (0 : ℝ) 1, psiKernel (d := 1) 1 Φ Y = Ψ_inf * Y ^ ν)
    (r₀ : EuclideanSpace ℝ (Fin 1)) :
    corrGen T 0 (-1 / 4 - ν / 2) 1 (1 / 4) (1 / 4 - ν / 2) Φ (y * s) s 0 r₀ =
      glauberIsingAutoCorrelatorAnsatz
        (twoTimePowerLawCInf T Ψ_inf (-1 / 4 - ν / 2) (1 / 4 - ν / 2) 1) ν y := by
  have hF1 := twoTimeAutoCorrelator_eq_appellF1 (d := 1) T 0 (-1 / 4 - ν / 2) 1 (1 / 4)
    (1 / 4 - ν / 2) Ψ_inf ν Φ hs hy (by linarith) (by norm_num; linarith) hpsi r₀
  have hb : -twoTimeAutoExponentB 1 0 (1 / 4) (1 / 4 - ν / 2) (-1 / 4 - ν / 2) = 0 := by
    rw [twoTimeAutoExponentB_glauberIsing, neg_zero]
  rw [hF1, glauberIsingAutoCorrelatorAnsatz_apply, hb, Real.rpow_zero, mul_one]
  have hy_exp : (0 : ℝ) + (1 : ℕ) / 2 - 2 * (1 / 4 - ν / 2) = ν := by norm_num; ring
  have hadd_exp : -(1 : ℕ) / 2 - ν = -(1 / 2 : ℝ) - ν := by norm_num
  have hsub_exp : -2 * (1 / 4 - (1 / 4 - ν / 2)) + ν = 0 := by ring
  have ha1 : 2 * (-1 / 4 - ν / 2) + 1 = 1 / 2 - ν := by ring
  have hb1 : 2 * (1 / 4 - ν / 2) - ((1 : ℕ) : ℝ) / 2 = -ν := by norm_num; ring
  have hb2 : ((1 : ℕ) : ℝ) / 2 + ν = 1 / 2 + ν := by norm_num
  have hc1 : 2 + ((1 : ℕ) : ℝ) / 2 + 2 * (-1 / 4 - ν / 2) - 2 * (1 / 4 - ν / 2) = 3 / 2 := by
    norm_num; ring
  rw [hy_exp, hadd_exp, hsub_exp, Real.rpow_zero, mul_one, ha1, hb1, hb2, hc1]

/-- Universal large-`y` asymptotics `y^{1/2} C(ys, s) → C_∞` of `gl:autoC-GI1D` for every `ν : ℝ`
(explaining the `ν`-independent large-`y` collapse in Figure 3, line 642). -/
theorem glauberIsingAutoCorrelatorAnsatz_tendsto_asymptotic (C_inf ν : ℝ) :
    Tendsto (fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * glauberIsingAutoCorrelatorAnsatz C_inf ν y)
      atTop (𝓝 C_inf) := by
  let a : ℝ := 1 / 2 - ν
  let b₁ : ℝ := -ν
  let b₂ : ℝ := 1 / 2 + ν
  let c : ℝ := 3 / 2
  let bound : ℕ × ℕ → ℝ := fun p ↦
    ‖Hypergeometric.appellF1Coeff a b₁ b₂ c p.1 p.2 * (1 / 2 : ℝ) ^ p.1 * (2 / 3 : ℝ) ^ p.2‖
  have hsum_bound : Summable bound :=
    Hypergeometric.summable_norm_appellF1Term a b₁ b₂ c (by norm_num) (by norm_num)
  have hF1_lim : Tendsto (fun y : ℝ ↦
      Hypergeometric.appellF1 a b₁ b₂ c (1 / y) (2 / (y + 1))) atTop (𝓝 1) := by
    have htsum : Tendsto (fun y : ℝ ↦ ∑' p : ℕ × ℕ,
        Hypergeometric.appellF1Coeff a b₁ b₂ c p.1 p.2 * (1 / y) ^ p.1 * (2 / (y + 1)) ^ p.2)
        atTop (𝓝 (∑' p : ℕ × ℕ, if p = (0, 0) then (1 : ℝ) else 0)) := by
      refine tendsto_tsum_of_dominated_convergence hsum_bound ?_ ?_
      · intro p
        rcases eq_or_ne p (0, 0) with rfl | hp
        · simp only [↓reduceIte, Hypergeometric.appellF1Coeff_zero_zero, pow_zero, mul_one]
          exact tendsto_const_nhds
        · simp only [hp, ↓reduceIte]
          have hpow1 : Tendsto (fun y : ℝ ↦ (1 / y) ^ p.1) atTop
              (𝓝 ((0 : ℝ) ^ p.1)) :=
            (tendsto_const_nhds.div_atTop tendsto_id).pow p.1
          have hpow2 : Tendsto (fun y : ℝ ↦ (2 / (y + 1)) ^ p.2) atTop
              (𝓝 ((0 : ℝ) ^ p.2)) :=
            (tendsto_const_nhds.div_atTop
              (tendsto_atTop_add_const_right atTop 1 tendsto_id)).pow p.2
          have hprod := (tendsto_const_nhds
            (x := Hypergeometric.appellF1Coeff a b₁ b₂ c p.1 p.2)).mul hpow1 |>.mul hpow2
          have hzero : (0 : ℝ) ^ p.1 * (0 : ℝ) ^ p.2 = 0 := by
            rcases Nat.eq_zero_or_pos p.1 with h1 | h1
            · have h2 : 0 < p.2 := Nat.pos_of_ne_zero fun h2 ↦ hp (Prod.ext h1 h2)
              simp [zero_pow h2.ne']
            · simp [zero_pow h1.ne']
          simpa only [mul_assoc, hzero, mul_zero] using hprod
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy p
        have hy0 : 0 < y := by linarith
        have hw_abs : |1 / y| ≤ 1 / 2 := by
          rw [abs_of_pos (div_pos one_pos hy0)]
          exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hy
        have hz_abs : |2 / (y + 1)| ≤ 2 / 3 := by
          rw [abs_of_pos (div_pos two_pos (by linarith))]
          exact div_le_div_of_nonneg_left zero_le_two (by norm_num) (by linarith)
        dsimp only [bound]
        simp only [Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
        gcongr
    have hsum_one : (∑' p : ℕ × ℕ, if p = (0, 0) then (1 : ℝ) else 0) = 1 :=
      tsum_ite_eq (0, 0) 1
    rw [hsum_one] at htsum
    simpa only [Hypergeometric.appellF1_eq_tsum_prod] using htsum
  have hpow_lim : Tendsto (fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * y ^ ν * (y + 1) ^ (-(1 / 2 : ℝ) - ν))
      atTop (𝓝 1) := by
    have hbase : Tendsto (fun y : ℝ ↦ (1 + y⁻¹) ^ (-(1 / 2 : ℝ) - ν)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun y : ℝ ↦ 1 + y⁻¹) atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
      have hlim : Tendsto (fun y : ℝ ↦ (1 + y⁻¹) ^ (-(1 / 2 : ℝ) - ν)) atTop
          (𝓝 ((1 : ℝ) ^ (-(1 / 2 : ℝ) - ν))) :=
        (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto.comp h1
      simpa only [Real.one_rpow] using hlim
    refine hbase.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy0
    have hy1 : 0 < 1 + y⁻¹ := by positivity
    rw [show y + 1 = y * (1 + y⁻¹) by field_simp [hy0.ne'], Real.mul_rpow hy0.le hy1.le]
    have hy_cancel : y ^ (1 / 2 : ℝ) * y ^ ν * y ^ (-(1 / 2 : ℝ) - ν) = 1 := by
      rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]
      simp only [show (1 / 2 : ℝ) + ν + (-(1 / 2 : ℝ) - ν) = 0 from by ring, Real.rpow_zero]
    calc
      (1 + y⁻¹) ^ (-(1 / 2 : ℝ) - ν)
        = (y ^ (1 / 2 : ℝ) * y ^ ν * y ^ (-(1 / 2 : ℝ) - ν)) *
            (1 + y⁻¹) ^ (-(1 / 2 : ℝ) - ν) := by rw [hy_cancel, one_mul]
      _ = y ^ (1 / 2 : ℝ) * y ^ ν *
            (y ^ (-(1 / 2 : ℝ) - ν) * (1 + y⁻¹) ^ (-(1 / 2 : ℝ) - ν)) := by ring
  have hfull := ((tendsto_const_nhds (x := C_inf)).mul hpow_lim).mul hF1_lim
  dsimp only [a, b₁, b₂, c] at hfull
  simpa only [glauberIsingAutoCorrelatorAnsatz_apply, mul_one, mul_left_comm, mul_assoc] using
    hfull

/-- Exact `y → 1⁺` limit of `gl:autoC-GI1D` (`C_∞ = 2√2/π`) for every `ν > -1/2` (line 644):
`C(ys, s) → Γ(1/2 + ν) / (√π 2^ν Γ(1 + ν))`. -/
theorem glauberIsingAutoCorrelatorAnsatz_tendsto_one {ν : ℝ} (hν : -1 / 2 < ν) :
    Tendsto (glauberIsingAutoCorrelatorAnsatz (2 * Real.sqrt 2 / Real.pi) ν) (𝓝[>] 1)
      (𝓝 (Real.Gamma (1 / 2 + ν) / (Real.sqrt Real.pi * (2 : ℝ) ^ ν * Real.Gamma (1 + ν)))) := by
  have hc_pos : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hcab : 0 < (3 / 2 : ℝ) - (1 / 2 - ν) - max (-ν) 0 - max (1 / 2 + ν) 0 := by
    simp only [max_def]; split_ifs <;> linarith
  have hw_le : ∀ᶠ y in 𝓝[>] (1 : ℝ), |1 / y| ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y)
    rw [abs_of_pos (div_pos one_pos (by linarith))]
    exact (div_le_one (by linarith)).mpr hy.le
  have hz_le : ∀ᶠ y in 𝓝[>] (1 : ℝ), |2 / (y + 1)| ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y)
    rw [abs_of_pos (div_pos two_pos (by linarith))]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hw_lim : Tendsto (fun y : ℝ ↦ 1 / y) (𝓝[>] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun y : ℝ ↦ 1 / y) 1 :=
      continuousAt_const.div continuousAt_id one_ne_zero
    simpa only [div_one] using hc.continuousWithinAt.tendsto
  have hz_lim : Tendsto (fun y : ℝ ↦ 2 / (y + 1)) (𝓝[>] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun y : ℝ ↦ 2 / (y + 1)) 1 :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num)
    simpa only [show (2 : ℝ) / ((1 : ℝ) + 1) = 1 by norm_num] using hc.continuousWithinAt.tendsto
  have hF1 := Real.tendsto_appellF1_one_one (1 / 2 - ν) (-ν) (1 / 2 + ν) (3 / 2)
    hc_pos hcab hw_le hz_le hw_lim hz_lim
  have hgam_eq : Real.Gamma (3 / 2 : ℝ) * Real.Gamma (3 / 2 - (1 / 2 - ν) - (-ν) - (1 / 2 + ν)) /
        (Real.Gamma (3 / 2 - (1 / 2 - ν)) * Real.Gamma (3 / 2 - (-ν) - (1 / 2 + ν))) =
      (Real.sqrt Real.pi / 2) * Real.Gamma (1 / 2 + ν) / Real.Gamma (1 + ν) := by
    have hg32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    rw [show (3 / 2 : ℝ) - (1 / 2 - ν) - (-ν) - (1 / 2 + ν) = 1 / 2 + ν by ring,
      show (3 / 2 : ℝ) - (1 / 2 - ν) = 1 + ν by ring,
      show (3 / 2 : ℝ) - (-ν) - (1 / 2 + ν) = 1 by ring, Real.Gamma_one, mul_one, hg32]
  rw [hgam_eq] at hF1
  have hpre : Tendsto
      (fun y : ℝ ↦ (2 * Real.sqrt 2 / Real.pi) * y ^ ν * (y + 1) ^ (-(1 / 2 : ℝ) - ν))
      (𝓝[>] 1) (𝓝 ((2 * Real.sqrt 2 / Real.pi) * (2 : ℝ) ^ (-(1 / 2 : ℝ) - ν))) := by
    have hc : ContinuousAt
        (fun y : ℝ ↦ (2 * Real.sqrt 2 / Real.pi) * y ^ ν * (y + 1) ^ (-(1 / 2 : ℝ) - ν)) 1 :=
      (continuousAt_const.mul (Real.continuousAt_rpow_const 1 ν (Or.inl one_ne_zero))).mul
        ((continuousAt_id.add continuousAt_const).rpow continuousAt_const (Or.inl (by norm_num)))
    simpa only [Real.one_rpow, mul_one, one_add_one_eq_two] using hc.continuousWithinAt.tendsto
  have hprod := hpre.mul hF1
  have h2pow : (2 : ℝ) ^ (-(1 / 2 : ℝ) - ν) = (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ ν)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_neg zero_le_two,
      Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
  have hlim_eq : (2 * Real.sqrt 2 / Real.pi) * (2 : ℝ) ^ (-(1 / 2 : ℝ) - ν) *
        (Real.sqrt Real.pi / 2 * Real.Gamma (1 / 2 + ν) / Real.Gamma (1 + ν)) =
      Real.Gamma (1 / 2 + ν) / (Real.sqrt Real.pi * (2 : ℝ) ^ ν * Real.Gamma (1 + ν)) := by
    rw [h2pow]
    have hsq_pi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have hpi_inv : Real.sqrt Real.pi / Real.pi = (Real.sqrt Real.pi)⁻¹ := by
      calc
        Real.sqrt Real.pi / Real.pi =
            Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
          rw [hsq_pi]
        _ = (Real.sqrt Real.pi)⁻¹ := by field_simp [Real.sqrt_pos.mpr Real.pi_pos]
    calc
      2 * Real.sqrt 2 / Real.pi * ((Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ ν)⁻¹) *
          (Real.sqrt Real.pi / 2 * Real.Gamma (1 / 2 + ν) / Real.Gamma (1 + ν))
        = (Real.sqrt 2 * (Real.sqrt 2)⁻¹) * (Real.sqrt Real.pi / Real.pi) *
            ((2 : ℝ) ^ ν)⁻¹ * Real.Gamma (1 / 2 + ν) / Real.Gamma (1 + ν) := by ring
      _ = 1 * (Real.sqrt Real.pi)⁻¹ * ((2 : ℝ) ^ ν)⁻¹ * Real.Gamma (1 / 2 + ν) /
            Real.Gamma (1 + ν) := by
          rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', hpi_inv]
      _ = Real.Gamma (1 / 2 + ν) / (Real.sqrt Real.pi * (2 : ℝ) ^ ν * Real.Gamma (1 + ν)) := by
          ring
  rwa [hlim_eq] at hprod

/-- Strict monotonicity and uniqueness of `ν = 0` in the equal-time condition
`Γ(1/2 + ν) / (√π 2^ν Γ(1 + ν)) = 1` for `ν > -1/2` (lines 644–645). -/
theorem glauberIsing_nu_strictAnti :
    StrictAntiOn
      (fun ν : ℝ ↦ Real.Gamma (1 / 2 + ν) / (Real.sqrt Real.pi * (2 : ℝ) ^ ν * Real.Gamma (1 + ν)))
      (Set.Ioi (-1 / 2 : ℝ)) := by
  let g : ℝ → ℝ := fun ν ↦
    Real.Gamma (1 / 2 + ν) / (Real.sqrt Real.pi * (2 : ℝ) ^ ν * Real.Gamma (1 + ν))
  have hg_eq : ∀ ν : ℝ, -1 / 2 < ν →
      g ν = Real.pi⁻¹ * ∫ t in Ioo (0 : ℝ) 1,
        (t / 2) ^ ν * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))) := by
    intro ν hν
    have ha : 0 < 1 / 2 + ν := by linarith
    have hb : 0 < (1 / 2 : ℝ) := by norm_num
    have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow ha hb
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hbeta
    have hbeta_gam : ProbabilityTheory.beta (1 / 2 + ν) (1 / 2) =
        Real.Gamma (1 / 2 + ν) * Real.sqrt Real.pi / Real.Gamma (1 + ν) := by
      simp only [ProbabilityTheory.beta, Real.Gamma_one_half_eq]
      congr 2; ring
    have hcongr : ∫ t in Ioo (0 : ℝ) 1,
          (t / 2) ^ ν * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))) =
        (2 : ℝ) ^ (-ν) * ∫ t in Ioo (0 : ℝ) 1,
          t ^ (1 / 2 + ν - 1) * (1 - t) ^ (1 / 2 - 1 : ℝ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ⟨ht0, ht1⟩ ↦ ?_
      rw [div_eq_mul_inv, Real.mul_rpow ht0.le (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two]
      have ht_pow : t ^ ν * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 + ν - 1) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      calc
        t ^ ν * (2 : ℝ) ^ (-ν) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)))
          = (2 : ℝ) ^ (-ν) * ((t ^ ν * t ^ (-(1 / 2 : ℝ))) * (1 - t) ^ (1 / 2 - 1 : ℝ)) := by
            ring_nf
        _ = _ := by rw [ht_pow]
    rw [hcongr, hbeta, hbeta_gam, Real.rpow_neg zero_le_two]
    dsimp only [g]
    have hsq_pi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    calc
      Real.Gamma (1 / 2 + ν) / (Real.sqrt Real.pi * (2 : ℝ) ^ ν * Real.Gamma (1 + ν))
        = (Real.sqrt Real.pi * Real.sqrt Real.pi)⁻¹ * ((2 : ℝ) ^ ν)⁻¹ *
            (Real.Gamma (1 / 2 + ν) * Real.sqrt Real.pi / Real.Gamma (1 + ν)) := by
          field_simp [Real.sqrt_pos.mpr Real.pi_pos, (Real.rpow_pos_of_pos zero_lt_two ν).ne',
            (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + ν)).ne']
      _ = Real.pi⁻¹ * (((2 : ℝ) ^ ν)⁻¹ *
            (Real.Gamma (1 / 2 + ν) * Real.sqrt Real.pi / Real.Gamma (1 + ν))) := by
          rw [hsq_pi]; ring
  intro ν₁ hν₁ ν₂ hν₂ hlt
  have hint1 : IntegrableOn
      (fun t : ℝ ↦ (t / 2) ^ ν₁ * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))))
      (Ioo (0 : ℝ) 1) := by
    have hb1 : IntegrableOn (fun t : ℝ ↦ (2 : ℝ) ^ (-ν₁) *
          (t ^ (1 / 2 + ν₁ - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1))) (Ioo (0 : ℝ) 1) :=
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
        ⟨by linarith [hν₁.out], by norm_num⟩).const_mul ((2 : ℝ) ^ (-ν₁))
    refine hb1.congr_fun (fun t ⟨ht0, _⟩ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [Real.div_rpow ht0.le zero_le_two, div_eq_mul_inv (t ^ ν₁), ← Real.rpow_neg zero_le_two]
    have ht_pow : t ^ ν₁ * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 + ν₁ - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    calc
      (2 : ℝ) ^ (-ν₁) * (t ^ (1 / 2 + ν₁ - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1))
        = (2 : ℝ) ^ (-ν₁) * ((t ^ ν₁ * t ^ (-(1 / 2 : ℝ))) * (1 - t) ^ (-(1 / 2 : ℝ))) := by
          rw [ht_pow]; ring_nf
      _ = _ := by ring
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ (t / 2) ^ ν₂ * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))))
      (Ioo (0 : ℝ) 1) := by
    have hb2 : IntegrableOn (fun t : ℝ ↦ (2 : ℝ) ^ (-ν₂) *
          (t ^ (1 / 2 + ν₂ - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1))) (Ioo (0 : ℝ) 1) :=
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
        ⟨by linarith [hν₂.out], by norm_num⟩).const_mul ((2 : ℝ) ^ (-ν₂))
    refine hb2.congr_fun (fun t ⟨ht0, _⟩ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [Real.div_rpow ht0.le zero_le_two, div_eq_mul_inv (t ^ ν₂), ← Real.rpow_neg zero_le_two]
    have ht_pow : t ^ ν₂ * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 + ν₂ - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    calc
      (2 : ℝ) ^ (-ν₂) * (t ^ (1 / 2 + ν₂ - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1))
        = (2 : ℝ) ^ (-ν₂) * ((t ^ ν₂ * t ^ (-(1 / 2 : ℝ))) * (1 - t) ^ (-(1 / 2 : ℝ))) := by
          rw [ht_pow]; ring_nf
      _ = _ := by ring
  have hdiff_pos : 0 < ∫ t in Ioo (0 : ℝ) 1,
      ((t / 2) ^ ν₁ * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))) -
        (t / 2) ^ ν₂ * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)))) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun t : ℝ ↦
          (t / 2) ^ ν₁ * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))) -
            (t / 2) ^ ν₂ * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)))) := by
        intro t ⟨ht0, ht1⟩
        have hw_pos : 0 < t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) :=
          mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht1) _)
        exact sub_ne_zero.mpr (mul_lt_mul_of_pos_right
          (Real.rpow_lt_rpow_of_exponent_gt (by positivity) (by linarith) hlt) hw_pos).ne'
      have hinter : Ioo (0 : ℝ) 1 ⊆ Function.support (fun t : ℝ ↦
          (t / 2) ^ ν₁ * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))) -
            (t / 2) ^ ν₂ * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)))) ∩ Ioo 0 1 :=
        fun t ht ↦ ⟨hsub ht, ht⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hinter)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ⟨ht0, ht1⟩
      have hw_pos : 0 < t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) :=
        mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht1) _)
      exact sub_nonneg.mpr (mul_lt_mul_of_pos_right
        (Real.rpow_lt_rpow_of_exponent_gt (by positivity) (by linarith) hlt) hw_pos).le
    · exact hint1.sub hint2
  have hlt_int : ∫ t in Ioo (0 : ℝ) 1,
        (t / 2) ^ ν₂ * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))) <
      ∫ t in Ioo (0 : ℝ) 1,
        (t / 2) ^ ν₁ * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))) := by
    rw [integral_sub hint1 hint2] at hdiff_pos
    linarith
  change g ν₂ < g ν₁
  rw [hg_eq ν₁ hν₁, hg_eq ν₂ hν₂]
  exact mul_lt_mul_of_pos_left hlt_int (inv_pos.mpr Real.pi_pos)

theorem glauberIsing_nu_unique {ν : ℝ} (hν : -1 / 2 < ν) :
    Real.Gamma (1 / 2 + ν) / (Real.sqrt Real.pi * (2 : ℝ) ^ ν * Real.Gamma (1 + ν)) = 1 ↔
      ν = 0 := by
  have hat0 : Real.Gamma (1 / 2 + (0 : ℝ)) /
      (Real.sqrt Real.pi * (2 : ℝ) ^ (0 : ℝ) * Real.Gamma (1 + (0 : ℝ))) = 1 := by
    simp only [add_zero, Real.Gamma_one_half_eq, Real.rpow_zero, Real.Gamma_one, mul_one]
    exact div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'
  constructor
  · intro heq
    rcases lt_trichotomy ν 0 with hlt | rfl | hgt
    · have h := glauberIsing_nu_strictAnti hν (by norm_num : (-1 / 2 : ℝ) < 0) hlt
      linarith
    · rfl
    · have h := glauberIsing_nu_strictAnti (by norm_num : (-1 / 2 : ℝ) < 0) hν hgt
      linarith
  · rintro rfl; exact hat0

/-- Exact `ν = 0` identity `(y + 1)^{-1/2} F₁(1/2, 0, 1/2; 3/2; 1/y, 2/(y+1)) = (1/√2) arcsin
√(2/(y+1))` (line 647) and recovery of `1DGIC` at `C_∞ = 2√2/π`. -/
theorem glauberIsing_appellF1_at_zero {y : ℝ} (hy : 1 < y) :
    (y + 1) ^ (-(1 / 2 : ℝ)) *
        Hypergeometric.appellF1 (1 / 2 : ℝ) 0 (1 / 2) (3 / 2) (1 / y) (2 / (y + 1)) =
      (1 / Real.sqrt 2) * Real.arcsin (Real.sqrt (2 / (y + 1))) := by
  have hy_add : 0 < y + 1 := by linarith
  have hz : 2 / (y + 1) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos two_pos hy_add, (div_lt_one hy_add).mpr (by linarith)⟩
  rw [appellF1_zero_param_left, Real.ordinaryHypergeometric_half_half_three_halves hz,
    Real.rpow_neg hy_add.le, ← Real.sqrt_eq_rpow,
    Real.sqrt_div zero_le_two (y + 1)]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hy_add).ne']

theorem glauberIsingAutoCorrelatorAnsatz_zero_eq_exact {y : ℝ} (hy : 1 < y) :
    glauberIsingAutoCorrelatorAnsatz (2 * Real.sqrt 2 / Real.pi) 0 y =
      glauberIsingAutoCorrelator y := by
  rw [glauberIsingAutoCorrelatorAnsatz_apply, Real.rpow_zero, mul_one,
    show -(1 / 2 : ℝ) - 0 = -(1 / 2 : ℝ) by ring,
    show (1 / 2 : ℝ) - 0 = 1 / 2 by ring, show -(0 : ℝ) = 0 by ring,
    show (1 / 2 : ℝ) + 0 = 1 / 2 by ring, mul_assoc, glauberIsing_appellF1_at_zero hy,
    glauberIsingAutoCorrelator_eq_arcsin hy]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hsq2]

/-- Divergence at `ν = -1/2` (`glauberIsingAutoCorrelatorAnsatz C_inf (-1/2) y → +∞` as `y → 1⁺`
when `0 < C_inf`, matching the singularity at `ν = -1/2` in line 645 and Figure 3). -/
theorem glauberIsingAutoCorrelatorAnsatz_neg_half_tendsto_atTop {C_inf : ℝ} (hC : 0 < C_inf) :
    Tendsto (glauberIsingAutoCorrelatorAnsatz C_inf (-1 / 2)) (𝓝[>] 1) atTop := by
  have hrewrite : ∀ y : ℝ, 1 < y →
      glauberIsingAutoCorrelatorAnsatz C_inf (-1 / 2) y =
        C_inf * y ^ (-(1 / 2 : ℝ)) * ∑' n : ℕ, (2 * (n : ℝ) + 1)⁻¹ * (1 / y) ^ n := by
    intro y hy
    have hcoeff : ∀ n : ℕ,
        (Nat.factorial n : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 : ℝ) *
          (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
          ((ascPochhammer ℝ n).eval (3 / 2 : ℝ))⁻¹ = (2 * (n : ℝ) + 1)⁻¹ := by
      intro n
      have hpoch_ratio :
          (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * ((ascPochhammer ℝ n).eval (3 / 2 : ℝ))⁻¹ =
            (2 * (n : ℝ) + 1)⁻¹ := by
        induction n with
        | zero => simp
        | succ k ih =>
          have hk1 : (1 / 2 : ℝ) + (k : ℝ) ≠ 0 := by positivity
          have hk2 : (3 / 2 : ℝ) + (k : ℝ) ≠ 0 := by positivity
          simp only [ascPochhammer_succ_eval]
          calc
            (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * ((1 / 2 : ℝ) + (k : ℝ)) *
                ((ascPochhammer ℝ k).eval (3 / 2 : ℝ) * ((3 / 2 : ℝ) + (k : ℝ)))⁻¹
              = ((1 / 2 : ℝ) + (k : ℝ)) * ((ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
                  ((ascPochhammer ℝ k).eval (3 / 2 : ℝ))⁻¹) * ((3 / 2 : ℝ) + (k : ℝ))⁻¹ := by
                rw [mul_inv]; ring
            _ = ((1 / 2 : ℝ) + (k : ℝ)) * (2 * (k : ℝ) + 1)⁻¹ *
                  ((3 / 2 : ℝ) + (k : ℝ))⁻¹ := by rw [ih]
            _ = (2 * ((k + 1 : ℕ) : ℝ) + 1)⁻¹ := by
                push_cast
                have hk_sum : 2 * (k : ℝ) + 1 = 2 * ((1 / 2 : ℝ) + (k : ℝ)) := by ring
                have hk_succ : 2 * ((k : ℝ) + 1) + 1 = 2 * ((3 / 2 : ℝ) + (k : ℝ)) := by ring
                rw [hk_sum, hk_succ]
                field_simp [hk1, hk2]
      have hpoch1 : (ascPochhammer ℝ n).eval (1 : ℝ) = (Nat.factorial n : ℝ) :=
        ascPochhammer_eval_one ℝ n
      have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [hpoch1, inv_mul_cancel₀ hfac, one_mul, hpoch_ratio]
    rw [glauberIsingAutoCorrelatorAnsatz_apply,
      show -(1 / 2 : ℝ) - (-1 / 2 : ℝ) = 0 by ring, Real.rpow_zero, mul_one,
      show (1 / 2 : ℝ) - (-1 / 2 : ℝ) = 1 by ring,
      show -(-1 / 2 : ℝ) = 1 / 2 by ring,
      show (1 / 2 : ℝ) + (-1 / 2 : ℝ) = 0 by ring,
      appellF1_zero_param_right, ordinaryHypergeometric_eq_tsum]
    congr 2
    · norm_num
    · refine tsum_congr fun n ↦ ?_
      rw [smul_eq_mul, hcoeff]
  have hsum_atTop : Tendsto (fun y : ℝ ↦ ∑' n : ℕ, (2 * (n : ℝ) + 1)⁻¹ * (1 / y) ^ n)
      (𝓝[>] 1) atTop := by
    rw [tendsto_atTop]
    intro B
    have hdiv : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (2 * (n : ℝ) + 1)⁻¹) atTop atTop := by
      have hge : ∀ n : ℕ, (2 : ℝ)⁻¹ * (1 / ((n : ℝ) + 1)) ≤ (2 * (n : ℝ) + 1)⁻¹ := fun n ↦ by
        rw [one_div, ← mul_inv]
        exact inv_anti₀ (by positivity) (by linarith)
      have hharm : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1))
          atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2⁻¹)
          Real.tendsto_sum_range_one_div_nat_succ_atTop
      refine tendsto_atTop_mono (fun N ↦ ?_) hharm
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ ↦ hge n
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hdiv (B + 1))
    have hN' : B + 1 ≤ ∑ n ∈ Finset.range N, (2 * (n : ℝ) + 1)⁻¹ := hN N le_rfl
    have hlim_part : Tendsto (fun y : ℝ ↦ ∑ n ∈ Finset.range N, (2 * (n : ℝ) + 1)⁻¹ * (1 / y) ^ n)
        (𝓝[>] 1) (𝓝 (∑ n ∈ Finset.range N, (2 * (n : ℝ) + 1)⁻¹)) := by
      have hc : ContinuousAt
          (fun y : ℝ ↦ ∑ n ∈ Finset.range N, (2 * (n : ℝ) + 1)⁻¹ * (1 / y) ^ n) 1 := by
        fun_prop (disch := norm_num)
      simpa only [div_one, one_pow, mul_one] using hc.continuousWithinAt.tendsto
    have hmem : ∀ᶠ y in 𝓝[>] (1 : ℝ),
        B ≤ ∑ n ∈ Finset.range N, (2 * (n : ℝ) + 1)⁻¹ * (1 / y) ^ n :=
      hlim_part.eventually (Ici_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, hmem] with y (hy : 1 < y) hyB
    have hs : Summable (fun n : ℕ ↦ (2 * (n : ℝ) + 1)⁻¹ * (1 / y) ^ n) := by
      have hgeo : Summable (fun n : ℕ ↦ (1 / y) ^ n) :=
        summable_geometric_of_lt_one (div_pos one_pos (by linarith)).le
          ((div_lt_one (by linarith)).mpr hy)
      exact hgeo.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (by positivity)) fun n ↦
        mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    exact hyB.trans (hs.sum_le_tsum (Finset.range N) fun n _ ↦ by positivity)
  have hpre : Tendsto (fun y : ℝ ↦ C_inf * y ^ (-(1 / 2 : ℝ))) (𝓝[>] 1) (𝓝 C_inf) := by
    have hc : ContinuousAt (fun y : ℝ ↦ C_inf * y ^ (-(1 / 2 : ℝ))) 1 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero))
    simpa only [Real.one_rpow, mul_one] using hc.continuousWithinAt.tendsto
  refine (hpre.pos_mul_atTop hC hsum_atTop).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hrewrite y hy).symm

/-! ### Single-time Glauber–Ising correlator `gl:Ising1D` (lines 650–662) -/

/-- Exact single-time correlator of the 1D Glauber–Ising model at `T = 0` (line 652):
`C_GI(t; r) = erfc(r / (2 √t))`. -/
def glauberIsingSingleTimeCorrelator (t r : ℝ) : ℝ :=
  TauCeti.Real.erfc (r / (2 * Real.sqrt t))

theorem glauberIsingSingleTimeCorrelator_def :
    glauberIsingSingleTimeCorrelator = fun t r : ℝ ↦
      TauCeti.Real.erfc (r / (2 * Real.sqrt t)) := by
  funext t r; rfl

@[simp]
theorem glauberIsingSingleTimeCorrelator_apply (t r : ℝ) :
    glauberIsingSingleTimeCorrelator t r = TauCeti.Real.erfc (r / (2 * Real.sqrt t)) := by
  rfl

/-- Verification of `𝔟 = 0` (`gl:expo-spat`) and closed-form reduction of `singleTimeCorrStep37`
(`3.10`) to `C_∞ π erfc(√M ‖r‖ / (2 √t))` (`gl:Ising1D`, lines 654–660), matching
`glauberIsingSingleTimeCorrelator` when `M = 1`, `r ≥ 0`, and `singleTimeCInf 1 T Φ_inf 1 = 1 / π`.
-/
theorem glauberIsing_singleTime_eq_erfc (T Φ_inf M t : ℝ) (r : EuclideanSpace ℝ (Fin 1))
    (ht : 0 < t) (hM : 0 < M) (hr : r ≠ 0) :
    singleTimeExponentB 1 0 (-(1 / 4 : ℝ)) (1 / 4 : ℝ) = 0 ∧
      singleTimeCorrStep37 T Φ_inf M 0 (-(1 / 4 : ℝ)) (1 / 4 : ℝ) t r =
        singleTimeCInf 1 T Φ_inf M * Real.pi *
          TauCeti.Real.erfc (Real.sqrt M * ‖r‖ / (2 * Real.sqrt t)) := by
  have hb : singleTimeExponentB 1 0 (-(1 / 4 : ℝ)) (1 / 4 : ℝ) = 0 := by
    simp only [singleTimeExponentB_apply, Nat.cast_one]; ring
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hz_pos : 0 < M * ‖r‖ ^ 2 / (4 * t) := by positivity
  have hsqrt_z : Real.sqrt (M * ‖r‖ ^ 2 / (4 * t)) = Real.sqrt M * ‖r‖ / (2 * Real.sqrt t) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hM.le, Real.sqrt_sq hr_pos.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hU := singleTimeCorr_eq_tricomiU T Φ_inf M 0 (-(1 / 4 : ℝ)) (1 / 4 : ℝ) t r
    ht hM hr (by norm_num)
  have har1 : 2 * (-(1 / 4 : ℝ)) + 1 = 1 / 2 := by ring
  have har2 : 4 * (1 / 4 : ℝ) - ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
  rw [hb, neg_zero, Real.rpow_zero, har1, har2] at hU
  have hU_erfc : (Complex.tricomiU ((1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
        ((M * ‖r‖ ^ 2 / (4 * t) : ℝ) : ℂ)).re =
      Real.sqrt Real.pi * Real.exp (M * ‖r‖ ^ 2 / (4 * t)) *
        TauCeti.Real.erfc (Real.sqrt (M * ‖r‖ ^ 2 / (4 * t))) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one] using
      Real.tricomiU_half_half_eq_erfc hz_pos
  rw [hU_erfc, hsqrt_z, Real.Gamma_one_half_eq] at hU
  have hexp_cancel :
      Real.exp (-(M * ‖r‖ ^ 2 / (4 * t))) * Real.exp (M * ‖r‖ ^ 2 / (4 * t)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsq_pi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  refine ⟨hb, ?_⟩
  rw [hU]
  calc
    singleTimeCInf 1 T Φ_inf M * Real.sqrt Real.pi * 1 *
        Real.exp (-(M * ‖r‖ ^ 2 / (4 * t))) *
        (Real.sqrt Real.pi * Real.exp (M * ‖r‖ ^ 2 / (4 * t)) *
          TauCeti.Real.erfc (Real.sqrt M * ‖r‖ / (2 * Real.sqrt t)))
      = singleTimeCInf 1 T Φ_inf M * (Real.sqrt Real.pi * Real.sqrt Real.pi) *
          (Real.exp (-(M * ‖r‖ ^ 2 / (4 * t))) * Real.exp (M * ‖r‖ ^ 2 / (4 * t))) *
          TauCeti.Real.erfc (Real.sqrt M * ‖r‖ / (2 * Real.sqrt t)) := by ring
    _ = singleTimeCInf 1 T Φ_inf M * Real.pi *
          TauCeti.Real.erfc (Real.sqrt M * ‖r‖ / (2 * Real.sqrt t)) := by
        rw [hsq_pi, hexp_cancel, mul_one]

theorem glauberIsing_singleTime_match_exact (T Φ_inf t r₀ : ℝ)
    (ht : 0 < t) (hr₀ : 0 < r₀) (hnorm : singleTimeCInf 1 T Φ_inf 1 = 1 / Real.pi) :
    singleTimeCorrStep37 T Φ_inf 1 0 (-(1 / 4 : ℝ)) (1 / 4 : ℝ) t (euclid1D r₀) =
      glauberIsingSingleTimeCorrelator t r₀ := by
  have hr_ne : euclid1D r₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [euclid1D_apply] at h0
    linarith
  have hnorm_val : ‖euclid1D r₀‖ = r₀ := by
    rw [euclid1D_apply, EuclideanSpace.single, PiLp.norm_single, Real.norm_of_nonneg hr₀.le]
  have h1 := (glauberIsing_singleTime_eq_erfc T Φ_inf 1 t (euclid1D r₀) ht zero_lt_one hr_ne).2
  rw [h1, hnorm, hnorm_val, Real.sqrt_one, one_mul, glauberIsingSingleTimeCorrelator_apply]
  field_simp [Real.pi_ne_zero]

end Papers.arxiv_2505_22301

end
