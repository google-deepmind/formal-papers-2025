module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parul Tiwari, Malavika Smitha, Hammed
   Olawale Fatoyinbo, "Stochastic Modelling and Analysis of Within-Farm Highly Pathogenic Avian
   Influenza Dynamics in Dairy Cattle", arXiv:2512.15118, https://arxiv.org/abs/2512.15118v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15118.StochasticWellPosedness

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.ItoFormula.FilteredMultiItoProcess.Formula
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.BrownianMotion.Integral.Integrable

/-!
# Stochastic Positivity Preservation and Log-Itô Analysis

Formalizes Section 3.1.1 (Eq. (4)–Eq. (5)) of `arXiv:2512.15118v1`
on an arbitrary filtered probability space `(\Omega, m\Omega, \mathcal{F}, P)` driven by
continuous `IsFilteredIndepPreBrownian ℱ B P`: coordinatewise multiplicative noise decomposition,
local boundedness of the $SEI_sI_aR$–$B$ drift on bounded subsets of $\mathbb{R}_+^6$, the exact
logarithmic Itô SDE for positive coordinates (`IsFilteredMultiItoProcess`), almost-sure global
strict positivity preservation for every compartment starting strictly positive via
$\varepsilon$-regularized log-Itô estimates and Doob's $L^2$ maximal inequality, and the
variation-of-constants representation and nonnegativity of the removed/recovered class $R_t$, all
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_15118.coordNoise`, `coordBrownianChan`, `sdeDiff_apply_eq_mul`,
  `sum_sdeDiff_sq_eq`: coordinatewise multiplicative noise representation matching
  Eq. (4).
* `Papers.arxiv_2512_15118.odeDrift_abs_le_on_bounded`: uniform bound $|f_X(x)| \le C_P$ on any
  bounded subset $P \subset \mathbb{R}_+^6$.
* `Papers.arxiv_2512_15118.isMultiLocalItoProcess_log_coord`: the logarithmic Itô differential
  Eq. (5) for positive coordinates.
* `Papers.arxiv_2512_15118.coord_pos_of_isStrongSDESolution`: almost-sure preservation of strict
  positivity for every compartment with positive initial data.
* `Papers.arxiv_2512_15118.recovered_eq_of_isStrongSDESolution`,
  `Papers.arxiv_2512_15118.recovered_nonneg_of_isStrongSDESolution`: variation-of-constants
  formula for $R_t$ and nonnegativity from $R_0 \ge 0$.
* `Papers.arxiv_2512_15118.existsUnique_pos_isStrongSDESolution`,
  `existsUnique_pos_isStrongSDESolution_baselineRates`,
  `existsUnique_pos_isStrongSDESolution_endemicRates`: joint strictly positive well-posedness and
  concrete witnesses on `baselineRates` and `endemicRates`.

## Source correspondence

* `main.tex` (`arXiv:2512.15118v1`, Section 3.1.1,
  `main.tex:296-338`):
  * Compact multiplicative SDE Eq. (4) (`main.tex:299-303`): `coordNoise`,
    `sdeDiff_apply_eq_mul`.
  * Logarithmic Itô formula Eq. (5) (`main.tex:304-308`):
    `isMultiLocalItoProcess_log_coord`.
  * Boundedness on bounded subsets $P \subset \mathbb{R}_+^6$ (`main.tex:309-324`):
    `odeDrift_abs_le_on_bounded`.
  * Strict positivity preservation (`main.tex:325-334, 337`): `coord_pos_of_isStrongSDESolution`,
    `existsUnique_pos_isStrongSDESolution`.
  * Variation-of-constants nonnegativity of $R_t$ (`main.tex:335-336`):
    `recovered_eq_of_isStrongSDESolution`, `recovered_nonneg_of_isStrongSDESolution`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_15118

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ## Coordinate Multiplicative Noise Structure and Local Drift Boundedness -/

/-- Coordinatewise multiplicative noise intensities $\sigma_X$ for $(S, E, I_s, I_a, R, B)$,
with $\sigma_R = 0$ reflecting the absence of diffusion in the removed class. -/
def coordNoise (p : EpidemiologicalRates) : Fin 6 → ℝ :=
  ![p.sigmaS, p.sigmaE, p.sigmaIs, p.sigmaIa, 0, p.sigmaB]

theorem coordNoise_def (p : EpidemiologicalRates) :
    coordNoise p = ![p.sigmaS, p.sigmaE, p.sigmaIs, p.sigmaIa, 0, p.sigmaB] := by rfl

@[simp, grind =] theorem coordNoise_zero (p : EpidemiologicalRates) :
    coordNoise p 0 = p.sigmaS := by rfl
@[simp, grind =] theorem coordNoise_one (p : EpidemiologicalRates) :
    coordNoise p 1 = p.sigmaE := by rfl
@[simp, grind =] theorem coordNoise_two (p : EpidemiologicalRates) :
    coordNoise p 2 = p.sigmaIs := by rfl
@[simp, grind =] theorem coordNoise_three (p : EpidemiologicalRates) :
    coordNoise p 3 = p.sigmaIa := by rfl
@[simp, grind =] theorem coordNoise_four (p : EpidemiologicalRates) :
    coordNoise p 4 = 0 := by rfl
@[simp, grind =] theorem coordNoise_five (p : EpidemiologicalRates) :
    coordNoise p 5 = p.sigmaB := by rfl

theorem coordNoise_nonneg {p : EpidemiologicalRates} (hp : NonnegRates p) (i : Fin 6) :
    0 ≤ coordNoise p i := by
  fin_cases i
  · exact hp.sigmaS_nonneg
  · exact hp.sigmaE_nonneg
  · exact hp.sigmaIs_nonneg
  · exact hp.sigmaIa_nonneg
  · exact le_rfl
  · exact hp.sigmaB_nonneg

/-- Driving Wiener channel `Fin 6 → Fin 5` associated with each compartment (index `4` is nominal
since `coordNoise p 4 = 0`). -/
def coordBrownianChan : Fin 6 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 0
  | 5 => 4

@[simp] theorem coordBrownianChan_zero : coordBrownianChan 0 = 0 := by rfl
@[simp] theorem coordBrownianChan_one : coordBrownianChan 1 = 1 := by rfl
@[simp] theorem coordBrownianChan_two : coordBrownianChan 2 = 2 := by rfl
@[simp] theorem coordBrownianChan_three : coordBrownianChan 3 = 3 := by rfl
@[simp] theorem coordBrownianChan_four : coordBrownianChan 4 = 0 := by rfl
@[simp] theorem coordBrownianChan_five : coordBrownianChan 5 = 4 := by rfl

/-- Exact coordinatewise factorization `sdeDiff p k x i = σ_i x_i` on `k = coordBrownianChan i`,
matching Eq. (4). -/
theorem sdeDiff_apply_eq_mul (p : EpidemiologicalRates) (k : Fin 5)
    (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    sdeDiff p k x i = if k = coordBrownianChan i then coordNoise p i * x i else 0 := by
  fin_cases i <;> fin_cases k <;> simp [sdeDiff_apply]

/-- Quadratic diffusion sum $\sum_{k=0}^4 (\sigma_k(x)_i)^2 = (\sigma_i x_i)^2$. -/
theorem sum_sdeDiff_sq_eq (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    ∑ k : Fin 5, (sdeDiff p k x i) ^ 2 = (coordNoise p i * x i) ^ 2 := by
  fin_cases i <;> simp [Fin.sum_univ_five, sdeDiff_apply]

/-- Local boundedness on bounded subsets of $\mathbb{R}_+^6$ (`main.tex:311-315`): for any bounded
subset `B_set ⊆ ODE.nonnegOrthant (Fin 6)`, there exists `C > 0` with `|odeDrift p x i| ≤ C` on
`B_set`. -/
theorem odeDrift_abs_le_on_bounded {p : EpidemiologicalRates} (hp : NonnegRates p) (hK : 0 < p.K)
    {B_set : Set (EuclideanSpace ℝ (Fin 6))} (hB_sub : B_set ⊆ ODE.nonnegOrthant (Fin 6))
    (hB_bdd : Bornology.IsBounded B_set) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ B_set, ∀ i : Fin 6, |odeDrift p x i| ≤ C := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 6))).mp
    hB_bdd
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  obtain ⟨C₀, _, hC₀⟩ := truncatedOdeDrift_abs_le hp hK hR
  refine ⟨C₀ + 1, by linarith, fun x hx i ↦ ?_⟩
  have hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R :=
    Metric.closedBall_subset_closedBall (le_max_left R₀ 0) (hR₀ hx)
  have hx_box := mem_boxCube_of_nonnegOrthant_closedBall hR (hB_sub hx) hx_ball
  rw [← truncatedOdeDrift_eq_odeDrift hR hx_box]
  exact (hC₀ x i).trans (by linarith)

/-! ## Logarithmic Itô Formula for Positive Coordinates -/

private lemma deriv_log_eq_of_pos {x : ℝ} (hx : 0 < x) : deriv Real.log x = x⁻¹ :=
  (Real.hasDerivAt_log hx.ne').deriv

private lemma deriv_deriv_log_eq_of_pos {x : ℝ} (hx : 0 < x) :
    deriv (deriv Real.log) x = -(x ^ 2)⁻¹ := by
  have hd : HasDerivAt (deriv Real.log) (-(x ^ 2)⁻¹) x :=
    (hasDerivAt_inv hx.ne').congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hx) fun _ hy ↦ deriv_log_eq_of_pos hy)
  exact hd.deriv

/-- **Logarithmic Itô formula Eq. (5)**: whenever coordinate `i` of a strong SDE
solution `X` remains strictly positive almost surely, `log (X t ω i)` is an
`IsFilteredMultiItoProcess` with drift `f_i(X_t) / X_{t,i} - (1/2) σ_i^2` and constant diffusion
`σ_i` on channel `coordBrownianChan i`. -/
theorem isMultiLocalItoProcess_log_coord
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates}
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX : IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X)
    {i : Fin 6} (hpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < X t ω i) :
    IsFilteredMultiItoProcess ℱ B P (fun t ω ↦ Real.log (X t ω i)) (fun ω ↦ Real.log (X₀ ω i))
      (fun s ω ↦ odeDrift p (X s ω) i / X s ω i - (1 / 2 : ℝ) * (coordNoise p i) ^ 2)
      (fun k _ _ ↦ if k = coordBrownianChan i then coordNoise p i else 0) := by
  have hcomp := (isFilteredMultiItoProcess_coord hcB hX (measurable_odeDrift p) i).comp_contDiffOn
    isOpen_Ioi (Real.contDiffOn_log.mono fun _ hx ↦ hx.ne') Real.measurable_log hpos
  have ha_pred : IsStronglyPredictable ℱ (fun s ω ↦
      odeDrift p (X s ω) i / X s ω i - (1 / 2 : ℝ) * (coordNoise p i) ^ 2) :=
    ((isStronglyPredictable_comp_coord' hX.isStronglyPredictable_X (measurable_odeDrift p) i).div
      (isStronglyPredictable_comp_coord' hX.isStronglyPredictable_X measurable_id i)).sub
      stronglyMeasurable_const
  refine hcomp.congr_ae hcomp.isStronglyPredictable_X ha_pred (fun _ ↦ stronglyMeasurable_const)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl) (fun T ↦ ?_) (fun k T ↦ ?_)
  · filter_upwards [hpos] with ω hω
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hs := hω s
    rw [deriv_log_eq_of_pos hs, deriv_deriv_log_eq_of_pos hs, sum_sdeDiff_sq_eq]
    have hne : X s ω i ≠ 0 := hs.ne'
    field_simp; ring
  · filter_upwards [hpos] with ω hω
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hs := hω s
    rw [deriv_log_eq_of_pos hs, sdeDiff_apply_eq_mul]
    by_cases hk : k = coordBrownianChan i
    · rw [ite_eq_left hk, ite_eq_left hk, inv_mul_eq_div, mul_div_assoc, div_self hs.ne', mul_one]
    · simp only [hk, ↓reduceIte, mul_zero]

/-! ## Positivity Preservation via Regularized Log-Itô and Doob `L²` Maximal Bound -/

private def driftLowerRate (p : EpidemiologicalRates) : Fin 6 → ℝ :=
  ![p.betaS + p.betaA + p.betaB + p.mu, p.sigma + p.mu, p.mu + p.d + p.gamma,
    p.mu + p.d + p.delta, p.mu, p.epsilon]

private lemma driftLowerRate_nonneg {p : EpidemiologicalRates} (hp : NonnegRates p) (i : Fin 6) :
    0 ≤ driftLowerRate p i := by
  have hbS := hp.betaS_nonneg; have hbA := hp.betaA_nonneg; have hbB := hp.betaB_nonneg
  have hmu := hp.mu_nonneg; have hsig := hp.sigma_nonneg; have hd := hp.d_nonneg
  have hgam := hp.gamma_nonneg; have hdel := hp.delta_nonneg; have heps := hp.epsilon_nonneg
  fin_cases i <;> dsimp [driftLowerRate] <;> positivity

private lemma drift_add_lowerRate_mul_nonneg {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hK : 0 < p.K) {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ ODE.nonnegOrthant (Fin 6))
    (i : Fin 6) : 0 ≤ odeDrift p x i + driftLowerRate p i * x i := by
  have hfoi_nn := forceOfInfection_nonneg hp hK hx
  have hfoi_le := forceOfInfection_le hp hK hx
  rw [ODE.mem_nonnegOrthant_iff] at hx
  have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3
  have hL := hp.Lambda_nonneg; have hsig := hp.sigma_nonneg
  have hnu0 := hp.nu_nonneg; have hnu1 := hp.one_sub_nu_nonneg
  have hgam := hp.gamma_nonneg; have hdel := hp.delta_nonneg
  have hows := hp.omegaS_nonneg; have howa := hp.omegaA_nonneg
  fin_cases i <;> dsimp [driftLowerRate]
  · rw [odeDrift_apply_S]; linarith [mul_nonneg (sub_nonneg.mpr hfoi_le) hx0]
  · rw [odeDrift_apply_E]; linarith [mul_nonneg hfoi_nn hx0]
  · rw [odeDrift_apply_Is]; linarith [mul_nonneg (mul_nonneg hnu0 hsig) hx1]
  · rw [odeDrift_apply_Ia]; linarith [mul_nonneg (mul_nonneg hnu1 hsig) hx1]
  · rw [odeDrift_apply_R]; linarith [add_nonneg (mul_nonneg hgam hx2) (mul_nonneg hdel hx3)]
  · rw [odeDrift_apply_B]; linarith [add_nonneg (mul_nonneg hows hx2) (mul_nonneg howa hx3)]

private lemma neg_log_drift_lower_bound {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hK : 0 < p.K) {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ ODE.nonnegOrthant (Fin 6))
    (i : Fin 6) {ε : ℝ} (hε : 0 < ε) :
    -(driftLowerRate p i + (1 / 2 : ℝ) * (coordNoise p i) ^ 2) ≤
      deriv Real.log (x i + ε) * odeDrift p x i +
        (1 / 2 : ℝ) * deriv (deriv Real.log) (x i + ε) * ∑ k : Fin 5, (sdeDiff p k x i) ^ 2 := by
  have hxi : 0 ≤ x i := ODE.mem_nonnegOrthant_iff.mp hx i
  have hxe : 0 < x i + ε := by linarith
  rw [deriv_log_eq_of_pos hxe, deriv_deriv_log_eq_of_pos hxe, sum_sdeDiff_sq_eq]
  have hq1 : x i / (x i + ε) ≤ 1 := (div_le_one hxe).mpr (by linarith)
  have hqsq : (x i / (x i + ε)) ^ 2 ≤ 1 := by
    have hq0 : 0 ≤ x i / (x i + ε) := div_nonneg hxi hxe.le
    nlinarith
  have h1 : -(driftLowerRate p i) ≤ (x i + ε)⁻¹ * odeDrift p x i := by
    have hin := drift_add_lowerRate_mul_nonneg hp hK hx i
    have hmul : -(driftLowerRate p i) * (x i / (x i + ε)) ≤ (x i + ε)⁻¹ * odeDrift p x i := by
      have hdiv := mul_le_mul_of_nonneg_left (show -(driftLowerRate p i * x i) ≤ odeDrift p x i
        from by linarith) (inv_nonneg.mpr hxe.le)
      have hrew : (x i + ε)⁻¹ * -(driftLowerRate p i * x i) =
          -(driftLowerRate p i) * (x i / (x i + ε)) := by ring
      rwa [hrew] at hdiv
    have hbase : -(driftLowerRate p i) ≤ -(driftLowerRate p i) * (x i / (x i + ε)) := by
      nlinarith [driftLowerRate_nonneg hp i]
    exact hbase.trans hmul
  have h2 : -((1 / 2 : ℝ) * (coordNoise p i) ^ 2) ≤
      (1 / 2 : ℝ) * -((x i + ε) ^ 2)⁻¹ * (coordNoise p i * x i) ^ 2 := by
    have hrew : (1 / 2 : ℝ) * -((x i + ε) ^ 2)⁻¹ * (coordNoise p i * x i) ^ 2 =
        -((1 / 2 : ℝ) * (coordNoise p i) ^ 2 * (x i / (x i + ε)) ^ 2) := by
      field_simp
    rw [hrew, neg_le_neg_iff]
    exact mul_le_of_le_one_right (by positivity) hqsq
  linarith

private lemma zero_measure_of_eps_log_ito
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates} (hp : NonnegRates p) (hK : 0 < p.K)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX : IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X)
    (hX_orth : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6))
    (i : Fin 6) (T m₀ : ℕ) :
    P {ω | 1 / ((m₀ : ℝ) + 1) ≤ X₀ ω i ∧ ∃ t ∈ Icc (0 : ℝ≥0) T, X t ω i ≤ 0} = 0 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let k₀ : Fin 5 := coordBrownianChan i
  let hW := hB.coord_isFilteredPreBrownianReal k₀
  let δ : ℝ := 1 / ((m₀ : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let C_i : ℝ := driftLowerRate p i + (1 / 2 : ℝ) * (coordNoise p i) ^ 2
  have hC_nn : 0 ≤ C_i := add_nonneg (driftLowerRate_nonneg hp i) (by positivity)
  let ε : ℕ → ℝ := fun n ↦ Real.exp (-(n : ℝ))
  have hε (n : ℕ) : 0 < ε n := Real.exp_pos _
  let b_clamp (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    max 0 (min 1 (X s ω i / (X s ω i + ε n))) * coordNoise p i
  have hb_bi (n : ℕ) : BrownianIntegrable ℱ P (b_clamp n) := by
    let φ : ℝ → ℝ := fun u ↦ max 0 (min 1 (u / (u + ε n))) * coordNoise p i
    have hφ_m : Measurable φ :=
      ((measurable_const.max (measurable_const.min
        (measurable_id.div (measurable_id.add measurable_const)))).mul measurable_const)
    have hpred : IsStronglyPredictable ℱ (b_clamp n) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (hφ_m.comp (isStronglyPredictable_comp_coord' hX.isStronglyPredictable_X
        measurable_id i).measurable).stronglyMeasurable
    refine brownianIntegrable_of_bound hpred (K := coordNoise p i) fun s ω ↦ ?_
    have hm0 : 0 ≤ max 0 (min 1 (X s ω i / (X s ω i + ε n))) := le_max_left 0 _
    have hm1 : max 0 (min 1 (X s ω i / (X s ω i + ε n))) ≤ 1 :=
      max_le zero_le_one (min_le_left 1 _)
    rw [abs_mul, abs_of_nonneg hm0, abs_of_nonneg (coordNoise_nonneg hp i)]
    exact mul_le_of_le_one_left (coordNoise_nonneg hp i) hm1
  let I_mart (n : ℕ) := hW.itoIntegral (b_clamp n)
  let S_sup (n : ℕ) (ω : Ω) : ℝ :=
    sSup ((fun t ↦ |I_mart n t ω|) '' Icc (0 : ℝ≥0) T)
  let a_log (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    deriv Real.log (X s ω i + ε n) * odeDrift p (X s ω) i +
      (1 / 2 : ℝ) * deriv (deriv Real.log) (X s ω i + ε n) *
        ∑ k : Fin 5, (sdeDiff p k (X s ω) i) ^ 2
  have hlog_eq (n : ℕ) : ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, Real.log (X t ω i + ε n) = Real.log (X₀ ω i + ε n) +
        (∫ s in Ioc 0 t, a_log n s ω ∂nnvolume) + I_mart n t ω) ∧
      (∀ t : ℝ≥0, IntegrableOn (fun s ↦ a_log n s ω) (Ioc 0 t) nnvolume) := by
    let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω i + ε n
    have hX_coord := isFilteredMultiItoProcess_coord hcB hX (measurable_odeDrift p) i
    have hZ_base := hX_coord.add
      (IsFilteredMultiItoProcess.const hB hcB (ξ := fun _ ↦ ε n) stronglyMeasurable_const)
    have hZ : IsFilteredMultiItoProcess ℱ B P Z (fun ω ↦ X₀ ω i + ε n)
        (fun s ω ↦ odeDrift p (X s ω) i) (fun k s ω ↦ sdeDiff p k (X s ω) i) := by
      refine hZ_base.congr_ae (hX_coord.isStronglyPredictable_X.add stronglyMeasurable_const)
        hX_coord.isStronglyPredictable_drift (fun k ↦
          (hX_coord.locallyBrownianIntegrable_diff k).isStronglyPredictable)
        (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
        (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
        (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
    have hZ_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Z t ω ∈ Ioi 0 :=
      hX_orth.mono fun _ hω t ↦ add_pos_of_nonneg_of_pos (ODE.mem_nonnegOrthant_iff.mp (hω t) i)
        (hε n)
    have hcomp := hZ.comp_contDiffOn isOpen_Ioi (Real.contDiffOn_log.mono fun _ hx ↦ hx.ne')
      Real.measurable_log hZ_pos
    have hother (k : Fin 5) (hk : k ≠ k₀) :
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω ↦ deriv Real.log (Z s ω) * sdeDiff p k (X s ω) i) ≡ᵐ[P] 0 := by
      refine (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hcB k)
        (hcomp.locallyBrownianIntegrable_diff k)
        (show IsStronglyPredictable ℱ 0 from stronglyMeasurable_const) (fun _ ↦ ?_) |>.trans
        ((hB.coord_isFilteredPreBrownianReal k).localItoIntegral_zero_indist (hcB k))
      refine .of_forall fun _ ↦ .of_forall fun s ↦ ?_
      rw [sdeDiff_apply_eq_mul, ite_eq_right hk, mul_zero]; rfl
    have hsame : hW.localItoIntegral
        (fun s ω ↦ deriv Real.log (Z s ω) * sdeDiff p k₀ (X s ω) i) ≡ᵐ[P] I_mart n := by
      have hcon := hW.localItoIntegral_congr_indist (hcB k₀)
        (hcomp.locallyBrownianIntegrable_diff k₀) (hb_bi n).isStronglyPredictable (fun _ ↦ by
        filter_upwards [hX_orth] with ω hω
        refine .of_forall fun s ↦ ?_
        have hxi := ODE.mem_nonnegOrthant_iff.mp (hω s) i
        have hxe : 0 < X s ω i + ε n := by linarith [hε n]
        dsimp only [Z, b_clamp]
        rw [deriv_log_eq_of_pos hxe, sdeDiff_apply_eq_mul, ite_eq_left rfl,
          min_eq_right ((div_le_one hxe).mpr (by linarith [hε n])),
          max_eq_right (div_nonneg hxi hxe.le)]
        ring)
      exact hcon.trans (hW.localItoIntegral_eq_itoIntegral_indist (hcB k₀) (hb_bi n))
    have hloc_other (k : Fin 5) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun s ω' ↦ deriv Real.log (Z s ω') * sdeDiff p k (X s ω') i) t ω =
        if k = k₀ then I_mart n t ω else 0 := by
      by_cases hk : k = k₀
      · subst hk; exact hsame.mono fun _ h t ↦ by rw [ite_eq_left rfl]; exact h t
      · exact (hother k hk).mono fun _ h t ↦ by rw [ite_eq_right hk]; exact h t
    filter_upwards [hcomp.eq_indist, hcomp.ae_integrableOn_drift,
      ae_all_iff.mpr hloc_other] with ω heq hint hloc
    refine ⟨fun t ↦ ?_, hint⟩
    have ht := heq t
    rw [multiLocalItoIntegral_apply] at ht
    change Real.log (Z t ω) =
        Real.log (X₀ ω i + ε n) + (∫ s in Ioc 0 t, a_log n s ω ∂nnvolume) +
          ∑ k : Fin 5, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
            (fun s ω' ↦ deriv Real.log (Z s ω') * sdeDiff p k (X s ω') i) t ω at ht
    rw [Finset.sum_congr rfl fun k _ ↦ hloc k t,
      Finset.sum_eq_single k₀ (fun k _ hk ↦ ite_eq_right hk)
        (fun h ↦ absurd (Finset.mem_univ k₀) h),
      ite_eq_left rfl] at ht
    exact ht
  have hdoob (n : ℕ) : ∫ ω, (S_sup n ω) ^ 2 ∂P ≤ 4 * (T : ℝ) * (coordNoise p i) ^ 2 := by
    have hiso := hW.integral_sq_sSup_abs_itoIntegral_le (hcB k₀) (hb_bi n) T
    have hprod_le : ∫ q : ℝ≥0 × Ω, (b_clamp n q.1 q.2) ^ 2 ∂((timeMeasure T).prod P) ≤
        (T : ℝ) * (coordNoise p i) ^ 2 := by
      have : IsFiniteMeasure (timeMeasure T) :=
        ⟨by rw [timeMeasure_def, ← nnvolume_def, Measure.restrict_apply_univ, nnvolume_Ioc]
            exact ENNReal.coe_lt_top⟩
      have : IsFiniteMeasure ((timeMeasure T).prod P) := inferInstance
      have hmem := (hb_bi n).memLp T
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at hmem
      have hint_sq : Integrable (fun q : ℝ≥0 × Ω ↦ (b_clamp n q.1 q.2) ^ 2)
          ((timeMeasure T).prod P) := by
        simpa only [Function.uncurry] using hmem.integrable_sq
      refine (integral_mono hint_sq (integrable_const ((coordNoise p i) ^ 2))
        fun ⟨s, ω⟩ ↦ ?_).trans_eq ?_
      · have hm0 : 0 ≤ max 0 (min 1 (X s ω i / (X s ω i + ε n))) := le_max_left 0 _
        have hm1 : max 0 (min 1 (X s ω i / (X s ω i + ε n))) ≤ 1 :=
          max_le zero_le_one (min_le_left 1 _)
        have hbn : |b_clamp n s ω| ≤ coordNoise p i := by
          dsimp only [b_clamp]
          rw [abs_mul, abs_of_nonneg hm0, abs_of_nonneg (coordNoise_nonneg hp i)]
          exact mul_le_of_le_one_left (coordNoise_nonneg hp i) hm1
        have hsq : |b_clamp n s ω| ^ 2 ≤ (coordNoise p i) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hbn 2
        simpa only [sq_abs] using hsq
      · rw [integral_const, smul_eq_mul, Measure.real_def, ← univ_prod_univ, Measure.prod_prod,
          timeMeasure_def, ← nnvolume_def, Measure.restrict_apply_univ, nnvolume_Ioc, tsub_zero,
          hB.isProbabilityMeasure.measure_univ, mul_one, ENNReal.coe_toReal,
          NNReal.coe_natCast, mul_comm]
    exact hiso.trans (by linarith)
  let M : ℕ → ℝ := fun n ↦ (n : ℝ) + Real.log δ - C_i * (T : ℝ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C_i * (T : ℝ) - Real.log δ + 1)
  have hM_pos : ∀ n : ℕ, N₀ ≤ n → 1 ≤ M n := fun n hn ↦ by
    dsimp [M]; have hnat : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hP_tail : ∀ n : ℕ, N₀ ≤ n →
      P.real {ω | M n ≤ S_sup n ω} ≤ (4 * (T : ℝ) * (coordNoise p i) ^ 2) / (M n) ^ 2 := by
    intro n hn
    have hMn1 : 1 ≤ M n := hM_pos n hn
    have hMn2 : 0 < (M n) ^ 2 := sq_pos_of_pos (by linarith)
    have hmem : MemLp (S_sup n) 2 P := hW.memLp_sSup_abs_itoIntegral (hcB k₀) (hb_bi n) T
    have hint2 : Integrable (fun ω ↦ (S_sup n ω) ^ 2) P := hmem.integrable_sq
    have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun _ ↦ sq_nonneg _) hint2 ((M n) ^ 2)
    have hsub : {ω | M n ≤ S_sup n ω} ⊆ {ω | (M n) ^ 2 ≤ (S_sup n ω) ^ 2} := fun ω hω ↦
      pow_le_pow_left₀ (zero_le_one.trans hMn1) hω 2
    have hle_int := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hMn2.le).trans
      (hmark.trans (hdoob n))
    exact (le_div_iff₀' hMn2).mpr hle_int
  let A : Set Ω := {ω | δ ≤ X₀ ω i ∧ ∃ t ∈ Icc (0 : ℝ≥0) T, X t ω i ≤ 0}
  let Null : Set Ω :=
    {ω | ¬ ((∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6)) ∧
      (∀ n : ℕ, ((∀ t : ℝ≥0, Real.log (X t ω i + ε n) = Real.log (X₀ ω i + ε n) +
        (∫ s in Ioc 0 t, a_log n s ω ∂nnvolume) + I_mart n t ω) ∧
        (∀ t : ℝ≥0, IntegrableOn (fun s ↦ a_log n s ω) (Ioc 0 t) nnvolume)) ∧
        Continuous fun t ↦ I_mart n t ω))}
  have hNull : P Null = 0 := by
    refine compl_mem_ae_iff.mp ?_
    filter_upwards [hX_orth, ae_all_iff.mpr hlog_eq,
      ae_all_iff.mpr fun n ↦ hW.ae_continuous_itoIntegral (hcB k₀) (hb_bi n)]
      with ω h1 h2 h3
    change ω ∉ Null
    exact fun hN ↦ hN ⟨h1, fun n ↦ ⟨h2 n, h3 n⟩⟩
  have hANull_sub : ∀ n : ℕ, A \ Null ⊆ {ω | M n ≤ S_sup n ω} := by
    intro n ω ⟨⟨h0δ, t, ht_mem, hxt0⟩, hω_good⟩
    rw [mem_ofPred_eq, not_not] at hω_good
    obtain ⟨horth, hgood_n⟩ := hω_good
    obtain ⟨⟨heq_t, ha_int⟩, hcI⟩ := hgood_n n
    have hxt_eq : X t ω i = 0 := le_antisymm hxt0 (ODE.mem_nonnegOrthant_iff.mp (horth t) i)
    have hlog_lhs : Real.log (X t ω i + ε n) = -(n : ℝ) := by
      rw [hxt_eq, zero_add]; exact Real.log_exp (-(n : ℝ))
    have hlog_0 : Real.log δ ≤ Real.log (X₀ ω i + ε n) :=
      Real.log_le_log hδ (by linarith [hε n])
    have hdr_lower : -C_i * (T : ℝ) ≤ ∫ s in Ioc 0 t, a_log n s ω ∂nnvolume := by
      have hmono := setIntegral_mono_on (integrableOn_const (C := -C_i) (by simp)) (ha_int t)
        measurableSet_Ioc fun s _ ↦ neg_log_drift_lower_bound hp hK (horth s) i (hε n)
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal] at hmono
      have ht_le : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht_mem.2
      nlinarith [mul_le_mul_of_nonneg_left ht_le hC_nn]
    have hI_lower : -S_sup n ω ≤ I_mart n t ω := by
      have hbdd : BddAbove ((fun s ↦ |I_mart n s ω|) '' Icc (0 : ℝ≥0) T) :=
        (isCompact_Icc.image (continuous_abs.comp hcI)).bddAbove
      have hle_sup : |I_mart n t ω| ≤ S_sup n ω := le_csSup hbdd ⟨t, ht_mem, rfl⟩
      linarith [neg_abs_le (I_mart n t ω)]
    have heq := heq_t t
    rw [hlog_lhs] at heq
    dsimp [M]; linarith
  have hPreal : P.real (A \ Null) = 0 := by
    have hM_tend : Tendsto M atTop atTop := by
      have heq : M = fun n : ℕ ↦ (n : ℝ) + (Real.log δ - C_i * (T : ℝ)) := by
        ext n; dsimp [M]; ring
      rw [heq]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hle_zero : P.real (A \ Null) ≤ 0 := by
      have htend : Tendsto (fun n : ℕ ↦ (4 * (T : ℝ) * (coordNoise p i) ^ 2) / (M n) ^ 2)
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hM_tend)
      exact ge_of_tendsto htend (eventually_atTop.mpr ⟨N₀, fun n hn ↦
        (measureReal_mono (hANull_sub n)).trans (hP_tail n hn)⟩)
    exact le_antisymm hle_zero measureReal_nonneg
  have hANull_null : P (A \ Null) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P _)).mp hPreal
  exact measure_mono_null (fun ω hω ↦ by
    by_cases hN : ω ∈ Null
    · exact Or.inr hN
    · exact Or.inl ⟨hω, hN⟩) (measure_union_null hANull_null hNull)

/-- **Stochastic strict positivity preservation**: for any nonnegative strong SDE solution `X` of
Eq. (3) on an arbitrary filtered probability space with continuous
`IsFilteredIndepPreBrownian ℱ B P`, if `0 < X₀ ω i` a.s., then `0 < X t ω i` for all `t ≥ 0`
simultaneously almost surely. -/
theorem coord_pos_of_isStrongSDESolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates} (hp : NonnegRates p) (hK : 0 < p.K)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX : IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X)
    (hX_orth : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6))
    (i : Fin 6) (hpos : ∀ᵐ ω ∂P, 0 < X₀ ω i) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < X t ω i := by
  let Bad : Set Ω := {ω | 0 < X₀ ω i ∧ ∃ t : ℝ≥0, X t ω i ≤ 0}
  have hBad_sub : Bad ⊆ ⋃ (T : ℕ) (m₀ : ℕ),
      {ω | 1 / ((m₀ : ℝ) + 1) ≤ X₀ ω i ∧ ∃ t ∈ Icc (0 : ℝ≥0) T, X t ω i ≤ 0} := by
    intro ω ⟨h0_pos, t, ht0⟩
    obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt h0_pos
    let T : ℕ := ⌈(t : ℝ)⌉₊
    refine mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨m₀, hm₀.le, t, ⟨zero_le, ?_⟩, ht0⟩⟩
    exact NNReal.coe_le_coe.mp (Nat.le_ceil (t : ℝ))
  have hBad_null : P Bad = 0 :=
    measure_mono_null hBad_sub
      (measure_iUnion_null fun T ↦ measure_iUnion_null fun m₀ ↦
        zero_measure_of_eps_log_ito hcB hp hK hX hX_orth i T m₀)
  filter_upwards [compl_mem_ae_iff.mpr hBad_null, hpos, hX_orth] with ω hnot h0 horth t
  by_contra hle; push Not at hle
  exact hnot ⟨h0, t, hle⟩

/-! ## Variation-of-Constants Formula and Nonnegativity of Removed Class $R_t$ -/

private lemma integral_Ioc_coe_eq_intervalIntegral {u : ℝ → ℝ} (hu : Continuous u) (t : ℝ≥0) :
    (∫ s in Ioc 0 t, u (s : ℝ) ∂nnvolume) = ∫ r in (0 : ℝ)..(t : ℝ), u r := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_timeMeasure t,
    integral_map measurable_coe_nnreal_real.aemeasurable hu.aestronglyMeasurable,
    timeMeasure_def, ← nnvolume_def]

/-- **Pathwise variation-of-constants representation for $R_t$** (`main.tex:335-336`): along every
strong solution `X`, for almost every sample path `ω` and all `t : ℝ≥0` simultaneously,
$R_t = e^{-\mu t}\bigl(R_0 + \int_0^t e^{\mu s}(\gamma I_{s,s} + \delta I_{a,s})\,ds\bigr)$. -/
theorem recovered_eq_of_isStrongSDESolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates}
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX : IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω idxR = Real.exp (-p.mu * (t : ℝ)) *
        (X₀ ω idxR + ∫ s in Ioc 0 t,
          Real.exp (p.mu * (s : ℝ)) *
            (p.gamma * X s ω idxIs + p.delta * X s ω idxIa) ∂nnvolume) := by
  have hzero_k (k : Fin 5) : (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
      (fun s ω ↦ sdeDiff p k (X s ω) idxR) ≡ᵐ[P] 0 := by
    have heq0 : (fun s ω ↦ sdeDiff p k (X s ω) idxR) = 0 := by
      ext s ω; change sdeDiff p k (X s ω) 4 = 0; fin_cases k <;> simp [sdeDiff_apply]
    simpa only [heq0] using
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_zero_indist (hcB k)
  filter_upwards [hX.ae_continuous_X, hX.eq_indist idxR, ae_all_iff.mpr hzero_k] with ω hc hR hzk t
  have hy_cont : Continuous fun r : ℝ ↦ X r.toNNReal ω idxR :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) idxR).comp hc).comp continuous_real_toNNReal
  have hg_cont : Continuous fun r : ℝ ↦ odeDrift p (X r.toNNReal ω) idxR := by
    have hc2 : Continuous fun r : ℝ ↦ X r.toNNReal ω 2 :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) 2).comp hc).comp continuous_real_toNNReal
    have hc3 : Continuous fun r : ℝ ↦ X r.toNNReal ω 3 :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) 3).comp hc).comp continuous_real_toNNReal
    have hc4 : Continuous fun r : ℝ ↦ X r.toNNReal ω 4 :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) 4).comp hc).comp continuous_real_toNNReal
    simp only [odeDrift_apply_R]
    fun_prop
  let y : ℝ → ℝ := fun r ↦ X r.toNNReal ω idxR
  let g : ℝ → ℝ := fun r ↦ odeDrift p (X r.toNNReal ω) idxR
  have hy_eq : ∀ u : ℝ, 0 ≤ u → y u = X₀ ω idxR + ∫ v in (0 : ℝ)..u, g v := by
    intro u hu
    have hu_coe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu
    have hRu := hR u.toNNReal
    rw [multiLocalItoIntegral_apply, Finset.sum_congr rfl fun k _ ↦ hzk k u.toNNReal] at hRu
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero] at hRu
    have hint := integral_Ioc_coe_eq_intervalIntegral hg_cont u.toNNReal
    simp only [Real.toNNReal_coe] at hint
    dsimp only [y]
    rw [← hu_coe, Real.toNNReal_coe, hRu, hint]
  let F : ℝ → ℝ := fun r ↦ Real.exp (p.mu * r) * y r
  let f : ℝ → ℝ := fun r ↦
    Real.exp (p.mu * r) * (p.gamma * X r.toNNReal ω idxIs + p.delta * X r.toNNReal ω idxIa)
  have hf_cont : Continuous f := by
    have he : Continuous fun r : ℝ ↦ Real.exp (p.mu * r) := by fun_prop
    have h2 : Continuous fun r : ℝ ↦ X r.toNNReal ω idxIs :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) idxIs).comp hc).comp continuous_real_toNNReal
    have h3 : Continuous fun r : ℝ ↦ X r.toNNReal ω idxIa :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) idxIa).comp hc).comp continuous_real_toNNReal
    dsimp [f]; fun_prop
  have hF_cont : ContinuousOn F (Icc 0 (t : ℝ)) :=
    (Continuous.mul (by fun_prop) hy_cont).continuousOn
  have hF_deriv : ∀ r ∈ Ioo 0 (t : ℝ), HasDerivAt F (f r) r := by
    intro r hr
    have hd_y : HasDerivAt y (g r) r := by
      have hd_int := (intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 r) (hg_cont.stronglyMeasurableAtFilter _ _)
        hg_cont.continuousAt).const_add (X₀ ω idxR)
      refine hd_int.congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds hr.1) fun u hu ↦ ?_)
      exact hy_eq u hu.le
    have hd_exp : HasDerivAt (fun u ↦ Real.exp (p.mu * u)) (Real.exp (p.mu * r) * p.mu) r :=
      (Real.hasDerivAt_exp (p.mu * r)).comp r (by simpa using (hasDerivAt_id r).const_mul p.mu)
    convert hd_exp.mul hd_y using 1
    dsimp [f, g, y]; rw [odeDrift_apply_R]; ring
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg hF_cont
    hF_deriv (hf_cont.intervalIntegrable 0 (t : ℝ))
  have hF0 : F 0 = X₀ ω idxR := by
    have h0 := hy_eq 0 le_rfl
    simp only [intervalIntegral.integral_same, add_zero] at h0
    dsimp [F]; rw [mul_zero, Real.exp_zero, one_mul, h0]
  have hFt : F (t : ℝ) = X₀ ω idxR + ∫ r in (0 : ℝ)..(t : ℝ), f r := by linarith
  have hcoe_F : y (t : ℝ) = X t ω idxR := by dsimp [y]; rw [Real.toNNReal_coe]
  have hcoe_int : (∫ s in Ioc 0 t,
      Real.exp (p.mu * (s : ℝ)) * (p.gamma * X s ω idxIs + p.delta * X s ω idxIa) ∂nnvolume) =
      ∫ r in (0 : ℝ)..(t : ℝ), f r := by
    simpa only [f, Real.toNNReal_coe] using integral_Ioc_coe_eq_intervalIntegral hf_cont t
  rw [hcoe_int, ← hFt, show F (t : ℝ) = Real.exp (p.mu * (t : ℝ)) * X t ω idxR by
    dsimp [F]; rw [hcoe_F], ← mul_assoc, ← Real.exp_add]
  ring_nf; simp

/-- Nonnegativity of $R_t$ via variation of constants whenever $R_0 \ge 0$ a.s. and
$I_{s,t}, I_{a,t} \ge 0$ a.s. (`main.tex:335-336`). -/
theorem recovered_nonneg_of_isStrongSDESolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates} (hp : NonnegRates p)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX : IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X)
    (hR₀ : ∀ᵐ ω ∂P, 0 ≤ X₀ ω idxR)
    (hIsIa : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω idxIs ∧ 0 ≤ X t ω idxIa) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω idxR := by
  filter_upwards [recovered_eq_of_isStrongSDESolution hcB hX, hR₀, hIsIa] with ω heq h0 hI t
  rw [heq t]
  refine mul_nonneg (Real.exp_nonneg _) (add_nonneg h0 (setIntegral_nonneg measurableSet_Ioc
    fun s _ ↦ ?_))
  exact mul_nonneg (Real.exp_nonneg _)
    (add_nonneg (mul_nonneg hp.gamma_nonneg (hI s).1) (mul_nonneg hp.delta_nonneg (hI s).2))

/-! ## Global Strictly Positive Well-Posedness and Concrete Witnesses -/

/-- **Global existence, pathwise uniqueness, and strict coordinate positivity** of strong solutions
to the $SEI_sI_aR$–$B$ Itô SDE system Eq. (3) whenever all compartments start
strictly positive almost surely on an arbitrary filtered probability space with continuous
`IsFilteredIndepPreBrownian ℱ B P` and $\mathcal{F}_0$-measurable positive initial data `X₀`. -/
theorem existsUnique_pos_isStrongSDESolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates} (hp : NonnegRates p) (hK : 0 < p.K)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_pos : ∀ᵐ ω ∂P, ∀ i : Fin 6, 0 < X₀ ω i) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6),
      IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ i : Fin 6, 0 < X t ω i) ∧
      ∀ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6),
        IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ Y →
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω ∈ ODE.nonnegOrthant (Fin 6)) →
        Y ≡ᵐ[P] X := by
  have hX₀_orth : ∀ᵐ ω ∂P, X₀ ω ∈ ODE.nonnegOrthant (Fin 6) :=
    hX₀_pos.mono fun _ h ↦ ODE.mem_nonnegOrthant_iff.mpr fun i ↦ (h i).le
  obtain ⟨X, hX, hX_orth, huniq⟩ :=
    existsUnique_nonneg_isStrongSDESolution hB hcB hp hK hX₀_meas hX₀_orth
  have hcoord (i : Fin 6) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < X t ω i :=
    coord_pos_of_isStrongSDESolution hcB hp hK hX hX_orth i (hX₀_pos.mono fun _ h ↦ h i)
  exact ⟨X, hX, (ae_all_iff.mpr hcoord).mono fun _ h t i ↦ h i t, huniq⟩

/-- Concrete strictly positive stochastic strong solution witness on `baselineRates`. -/
theorem existsUnique_pos_isStrongSDESolution_baselineRates :
    let X₀ : MultiWienerSpace (Fin 5) → EuclideanSpace ℝ (Fin 6) :=
      fun _ ↦ WithLp.toLp 2 ![2900, 10, 5, 5, 1, 100]
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin 5) → EuclideanSpace ℝ (Fin 6),
      IsStrongSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
        (odeDrift baselineRates) (sdeDiff baselineRates) X₀ X ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin 5)), ∀ t : ℝ≥0, ∀ i : Fin 6, 0 < X t ω i) := by
  intro X₀
  have hX₀_pos : ∀ᵐ _ω ∂(multiWienerMeasure (Fin 5)), ∀ i : Fin 6, 0 < X₀ _ω i :=
    .of_forall fun _ i ↦ by fin_cases i <;> norm_num [X₀]
  obtain ⟨X, hX, hXp, _⟩ := existsUnique_pos_isStrongSDESolution
    (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
    (fun k ↦ .of_forall (continuous_multiWienerCoord k))
    nonnegRates_baselineRates baselineRates_K_pos stronglyMeasurable_const hX₀_pos
  exact ⟨X, hX, hXp⟩

/-- Concrete strictly positive stochastic strong solution witness on `endemicRates`. -/
theorem existsUnique_pos_isStrongSDESolution_endemicRates :
    let X₀ : MultiWienerSpace (Fin 5) → EuclideanSpace ℝ (Fin 6) :=
      fun _ ↦ WithLp.toLp 2 ![2900, 10, 5, 5, 1, 100]
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin 5) → EuclideanSpace ℝ (Fin 6),
      IsStrongSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
        (odeDrift endemicRates) (sdeDiff endemicRates) X₀ X ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin 5)), ∀ t : ℝ≥0, ∀ i : Fin 6, 0 < X t ω i) := by
  intro X₀
  have hX₀_pos : ∀ᵐ _ω ∂(multiWienerMeasure (Fin 5)), ∀ i : Fin 6, 0 < X₀ _ω i :=
    .of_forall fun _ i ↦ by fin_cases i <;> norm_num [X₀]
  obtain ⟨X, hX, hXp, _⟩ := existsUnique_pos_isStrongSDESolution
    (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
    (fun k ↦ .of_forall (continuous_multiWienerCoord k))
    nonnegRates_endemicRates endemicRates_K_pos stronglyMeasurable_const hX₀_pos
  exact ⟨X, hX, hXp⟩

end Papers.arxiv_2512_15118

end
end
