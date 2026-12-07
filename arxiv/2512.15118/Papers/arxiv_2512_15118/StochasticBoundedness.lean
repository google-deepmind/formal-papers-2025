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

public import Papers.arxiv_2512_15118.StochasticPositivity

import PaperLib.Probability.StochasticCalculus.ItoFormula.FilteredMultiItoProcess.Formula
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Stochastic First-Moment Boundedness and Uniform Moment Estimates

Formalizes Section 3.1.2 (`main.tex:339-376`) of `arXiv:2512.15118v1` for the five-Brownian
$SEI_sI_aR$–$B$ dairy cattle HPAI Itô SDE system Eq. (3) on an arbitrary
filtered probability space `(\Omega, m\Omega, \mathcal{F}, P)` driven by continuous
`IsFilteredIndepPreBrownian ℱ B P` (together with concrete witnesses on
`MultiWienerSpace (Fin 5)`) under standard Lean axioms:

1. **Host total SDE balance (`dN_t`)**: proves that $N_t = S_t + E_t + I_{s,t} + I_{a,t} + R_t$
   is a filtered multi-Brownian Itô process (`IsFilteredMultiItoProcess`) with exact drift
   $\Lambda - \mu N_t - d(I_{s,t} + I_{a,t})$ and four multiplicative Wiener terms, together with
   a sample-path witness on `baselineRates` documenting the asymptomatic mortality term omitted in
   `main.tex:346, 351`.
2. **Uniform-in-time cattle population expectation bound**: via exponential integrating-factor Itô
   calculus (`e^{\mu t} N_t`), exit stopping times, stopped-semimartingale expectation identities,
   and Fatou's lemma, establishes $L^1(P)$-integrability of $N_t$ and
   $$\mathbb{E}[N_t] \le \mathbb{E}[N_0] e^{-\mu t} + \frac{\Lambda}{\mu}(1 - e^{-\mu t})
   \le \max\{\mathbb{E}[N_0], \Lambda/\mu\}.$$
3. **Uniform-in-time environmental pathogen expectation bound**: via `e^{\varepsilon t} B_t`,
   Tonelli's theorem, stopping-time localization, and Fatou's lemma, establishes
   $L^1(P)$-integrability of $B_t$ and the sharp variation-of-constants estimate
   $$\mathbb{E}[B_t] \le \mathbb{E}[B_0] e^{-\varepsilon t} +
   \frac{\omega_{\max}\sup_{s\ge 0}\mathbb{E}[N_s]}{\varepsilon}(1 - e^{-\varepsilon t}),$$
   yielding $\sup_{t \ge 0}\mathbb{E}[B_t] < \infty$.
4. **Componentwise $L^1$, Euclidean norm, and probability tail bounds**: deduces uniform-in-time
   $L^1$ bounds on every compartment and $\|X_t\|$, Markov tail control
   $P(\{\omega \mid r \le \|X_t(\omega)\|\}) \le C/r$, combined well-posedness and boundedness
   (`existsUnique_bounded_isStrongSDESolution`), and concrete `baselineRates` and `endemicRates`
   witnesses.

## Main declarations

* `Papers.arxiv_2512_15118.hostTotalDiff`, `sum_host_sdeDiff`, `isMultiLocalItoProcess_totalPop`.
* `Papers.arxiv_2512_15118.exists_baselineRates_sde_host_drift_ne_symptomatic_only`: stochastic
  Erratum 2 witness on `baselineRates`.
* `Papers.arxiv_2512_15118.integral_totalPop_le_of_isStrongSDESolution`,
  `sup_integral_totalPop_le`.
* `Papers.arxiv_2512_15118.integral_envLoad_le_of_isStrongSDESolution`,
  `sup_integral_envLoad_le`.
* `Papers.arxiv_2512_15118.integral_norm_le_of_isStrongSDESolution`,
  `measureReal_norm_ge_le_of_isStrongSDESolution`,
  `existsUnique_bounded_isStrongSDESolution`,
  `existsUnique_bounded_isStrongSDESolution_baselineRates`,
  `existsUnique_bounded_isStrongSDESolution_endemicRates`.

## Source correspondence

* `main.tex` (`arXiv:2512.15118v1`, Section 3.1.2,
  `main.tex:339-376`):
  * Total host SDE (`main.tex:341-348`): `hostTotalDiff`, `sum_host_sdeDiff`,
    `isMultiLocalItoProcess_totalPop`.
  * Host first-moment differential inequality and uniform bound (`main.tex:349-359`):
    `integral_totalPop_le_of_isStrongSDESolution`, `sup_integral_totalPop_le`.
  * Environmental first-moment inequality and uniform bound (`main.tex:361-374`):
    `integral_envLoad_le_of_isStrongSDESolution`, `sup_integral_envLoad_le`.
  * Componentwise finite first moments and global boundedness (`main.tex:295, 375`):
    `integral_norm_le_of_isStrongSDESolution`,
    `measureReal_norm_ge_le_of_isStrongSDESolution`, `existsUnique_bounded_isStrongSDESolution`.

## Formalization Notes

* `main.tex` (`arXiv:2512.15118v1`, lines 346 and 351): when
  summing the five host Itô SDEs `S, E, I_s, I_a, R`, the displayed drift writes
  $\Lambda - \mu N_t - d I_{s,t}$, omitting $-d I_{a,t}$ present in Eq. (3)
  (`main.tex:279`). Theorem `exists_baselineRates_sde_host_drift_ne_symptomatic_only` exhibits
  this discrepancy almost surely along the strictly positive `baselineRates` strong solution while
  confirming the comparison bound $\le \Lambda - \mu N_t$ (`main.tex:352`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_15118

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ## Host Total SDE Representation and Erratum 2 Stochastic Witness -/

/-- Summed host multiplicative diffusion coefficient along Brownian channel `k : Fin 5`, with
zero host diffusion along the fifth channel `k = 4` (which drives only `B_t`). -/
def hostTotalDiff (p : EpidemiologicalRates) (k : Fin 5)
    (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  match k with
  | 0 => p.sigmaS * x 0
  | 1 => p.sigmaE * x 1
  | 2 => p.sigmaIs * x 2
  | 3 => p.sigmaIa * x 3
  | 4 => 0

theorem hostTotalDiff_def (p : EpidemiologicalRates) (k : Fin 5)
    (x : EuclideanSpace ℝ (Fin 6)) :
    hostTotalDiff p k x = match k with
      | 0 => p.sigmaS * x 0
      | 1 => p.sigmaE * x 1
      | 2 => p.sigmaIs * x 2
      | 3 => p.sigmaIa * x 3
      | 4 => 0 := by rfl

@[simp, grind =] theorem hostTotalDiff_zero (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) : hostTotalDiff p 0 x = p.sigmaS * x 0 := by rfl
@[simp, grind =] theorem hostTotalDiff_one (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) : hostTotalDiff p 1 x = p.sigmaE * x 1 := by rfl
@[simp, grind =] theorem hostTotalDiff_two (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) : hostTotalDiff p 2 x = p.sigmaIs * x 2 := by rfl
@[simp, grind =] theorem hostTotalDiff_three (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) : hostTotalDiff p 3 x = p.sigmaIa * x 3 := by rfl
@[simp, grind =] theorem hostTotalDiff_four (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) : hostTotalDiff p 4 x = 0 := by rfl

private lemma measurable_hostTotalDiff (p : EpidemiologicalRates) (k : Fin 5) :
    Measurable (hostTotalDiff p k) := by
  have hm (j : Fin 6) : Measurable fun x : EuclideanSpace ℝ (Fin 6) ↦ x j :=
    (EuclideanSpace.proj j).continuous.measurable
  fin_cases k <;> dsimp only [hostTotalDiff]
  · exact measurable_const.mul (hm 0)
  · exact measurable_const.mul (hm 1)
  · exact measurable_const.mul (hm 2)
  · exact measurable_const.mul (hm 3)
  · exact measurable_const

private lemma abs_hostTotalDiff_le {p : EpidemiologicalRates} (hp : NonnegRates p) (k : Fin 5)
    (x : EuclideanSpace ℝ (Fin 6)) {M : ℝ} (hM : ∀ j : Fin 6, |x j| ≤ M) :
    |hostTotalDiff p k x| ≤
      max (max p.sigmaS p.sigmaE) (max p.sigmaIs p.sigmaIa) * M := by
  have hS := hp.sigmaS_nonneg; have hE := hp.sigmaE_nonneg
  have hIs := hp.sigmaIs_nonneg; have hIa := hp.sigmaIa_nonneg
  have hσ : 0 ≤ max (max p.sigmaS p.sigmaE) (max p.sigmaIs p.sigmaIa) :=
    (hS.trans (le_max_left _ _)).trans (le_max_left _ _)
  fin_cases k <;> dsimp only [hostTotalDiff]
  · rw [abs_mul, abs_of_nonneg hS]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) (hM 0) (abs_nonneg _) hσ
  · rw [abs_mul, abs_of_nonneg hE]
    exact mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) (hM 1) (abs_nonneg _) hσ
  · rw [abs_mul, abs_of_nonneg hIs]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (hM 2) (abs_nonneg _) hσ
  · rw [abs_mul, abs_of_nonneg hIa]
    exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) (hM 3) (abs_nonneg _) hσ
  · rw [abs_zero]
    exact mul_nonneg hσ ((abs_nonneg (x 0)).trans (hM 0))

/-- Exact algebraic sum of the five host diffusion entries along Wiener channel `k : Fin 5`. -/
theorem sum_host_sdeDiff (p : EpidemiologicalRates) (k : Fin 5)
    (x : EuclideanSpace ℝ (Fin 6)) :
    sdeDiff p k x 0 + sdeDiff p k x 1 + sdeDiff p k x 2 + sdeDiff p k x 3 + sdeDiff p k x 4 =
      hostTotalDiff p k x := by
  fin_cases k <;> simp [sdeDiff_apply]

/-- **Total live cattle Itô SDE**: along any strong solution `X`, `N_t = totalPop (X t)` is an
`IsFilteredMultiItoProcess` with exact drift
$\Lambda - \mu N_t - d(I_{s,t} + I_{a,t})$ and diffusions `hostTotalDiff p k (X s ω)`. -/
theorem isMultiLocalItoProcess_totalPop
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates}
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX : IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X) :
    IsFilteredMultiItoProcess ℱ B P (fun t ω ↦ totalPop (X t ω)) (fun ω ↦ totalPop (X₀ ω))
      (fun s ω ↦ p.Lambda - p.mu * totalPop (X s ω) - p.d * (X s ω idxIs + X s ω idxIa))
      (fun k s ω ↦ hostTotalDiff p k (X s ω)) := by
  have hc (i : Fin 6) := isFilteredMultiItoProcess_coord hcB hX (measurable_odeDrift p) i
  have hsum := (((((hc 0).add (hc 1)).add (hc 2)).add (hc 3)).add (hc 4))
  have hX_pred : IsStronglyPredictable ℱ fun t ω ↦ totalPop (X t ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hc_fn (j : Fin 6) := isStronglyPredictable_comp_coord' hX.isStronglyPredictable_X
      measurable_id j
    have hrew : (fun t ω ↦ totalPop (X t ω)) =
        fun t ω ↦ X t ω 0 + X t ω 1 + X t ω 2 + X t ω 3 + X t ω 4 := by
      ext t ω; exact totalPop_apply (X t ω)
    rw [hrew]; exact ((((hc_fn 0).add (hc_fn 1)).add (hc_fn 2)).add (hc_fn 3)).add (hc_fn 4)
  have ha_pred : IsStronglyPredictable ℱ fun s ω ↦
      p.Lambda - p.mu * totalPop (X s ω) - p.d * (X s ω idxIs + X s ω idxIa) := by
    have hc2 := isStronglyPredictable_comp_coord' hX.isStronglyPredictable_X measurable_id idxIs
    have hc3 := isStronglyPredictable_comp_coord' hX.isStronglyPredictable_X measurable_id idxIa
    exact (stronglyMeasurable_const.sub (hX_pred.const_mul p.mu)).sub
      ((hc2.add hc3).const_mul p.d)
  have hb_pred (k : Fin 5) : IsStronglyPredictable ℱ fun s ω ↦ hostTotalDiff p k (X s ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((measurable_hostTotalDiff p k).comp
      hX.isStronglyPredictable_X.measurable).stronglyMeasurable
  refine hsum.congr_ae hX_pred ha_pred hb_pred
    (.of_forall fun _ t ↦ by simp [totalPop_apply])
    (.of_forall fun _ ↦ by simp [totalPop_apply])
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun s ↦ by
      simp only [Pi.add_apply]; exact sum_host_odeDrift p (X s _))
    (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun s ↦ sum_host_sdeDiff p k (X s _))

/-- Stochastic Erratum 2 witness on `baselineRates`: along the strictly positive strong SDE
solution `X`, the exact host-sum drift in `dN_t` is strictly smaller than the printed expression
$\Lambda - \mu N_t - d I_{s,t}$ (`main.tex:346, 351`) for all $t \ge 0$ almost surely, whereas
the upper bound $\le \Lambda - \mu N_t$ (`main.tex:352`) holds everywhere along the solution. -/
theorem exists_baselineRates_sde_host_drift_ne_symptomatic_only :
    let X₀ : MultiWienerSpace (Fin 5) → EuclideanSpace ℝ (Fin 6) :=
      fun _ ↦ WithLp.toLp 2 ![2900, 10, 5, 5, 1, 100]
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin 5) → EuclideanSpace ℝ (Fin 6),
      IsStrongSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
        (odeDrift baselineRates) (sdeDiff baselineRates) X₀ X ∧
      IsFilteredMultiItoProcess (multiWienerFiltration (Fin 5)) multiWienerCoord
        (multiWienerMeasure (Fin 5)) (fun t ω ↦ totalPop (X t ω)) (fun ω ↦ totalPop (X₀ ω))
        (fun s ω ↦ baselineRates.Lambda - baselineRates.mu * totalPop (X s ω) -
          baselineRates.d * (X s ω idxIs + X s ω idxIa))
        (fun k s ω ↦ hostTotalDiff baselineRates k (X s ω)) ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin 5)), ∀ t : ℝ≥0,
        (baselineRates.Lambda - baselineRates.mu * totalPop (X t ω) -
          baselineRates.d * (X t ω idxIs + X t ω idxIa) <
          baselineRates.Lambda - baselineRates.mu * totalPop (X t ω) -
            baselineRates.d * X t ω idxIs) ∧
        (baselineRates.Lambda - baselineRates.mu * totalPop (X t ω) -
          baselineRates.d * (X t ω idxIs + X t ω idxIa) ≤
          baselineRates.Lambda - baselineRates.mu * totalPop (X t ω))) := by
  intro X₀
  obtain ⟨X, hX, hX_pos⟩ := existsUnique_pos_isStrongSDESolution_baselineRates
  refine ⟨X, hX, isMultiLocalItoProcess_totalPop
    (fun k ↦ .of_forall (continuous_multiWienerCoord k)) hX, hX_pos.mono fun ω hω t ↦ ?_⟩
  have h2 := hω t idxIs
  have h3 := hω t idxIa
  have hd : (0 : ℝ) < baselineRates.d := by rw [baselineRates_d]; norm_num
  constructor <;> nlinarith

/-! ## Ambient Null-Augmentation Transport, Stopped Bounds, and Fatou Helpers -/

private lemma isMultiLocalItoProcess_to_ambientNull
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {Z Z' : ℝ≥0 → Ω → ℝ} {Z₀ Z'₀ : Ω → ℝ} {a a' : ℝ≥0 → Ω → ℝ} {b b' : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hZ : IsFilteredMultiItoProcess ℱ B P Z Z₀ a b)
    (hb'_pred : ∀ k : Fin 5, IsStronglyPredictable (ℱ.ambientNullAugmentation P) (b' k))
    (hZZ' : Z' ≡ᵐ[P] Z) (hZ₀ : Z'₀ =ᵐ[P] Z₀)
    (haa' : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, a s ω = a' s ω)
    (hbb' : ∀ k : Fin 5, ∀ᵐ ω ∂P, ∀ s : ℝ≥0, b k s ω = b' k s ω) :
    (∀ k : Fin 5, LocallyBrownianIntegrable (ℱ.ambientNullAugmentation P) P (b' k)) ∧
    Z' ≡ᵐ[P] fun t ω ↦ Z'₀ ω + (∫ s in Ioc 0 t, a' s ω ∂nnvolume) +
      multiLocalItoIntegral hB.ambientNullAugmentation b' t ω := by
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' := hB.ambientNullAugmentation
  have hb_mono (k : Fin 5) : LocallyBrownianIntegrable 𝒢 P (b k) :=
    locallyBrownianIntegrable_mono (ℱ.le_ambientNullAugmentation P)
      (hZ.locallyBrownianIntegrable_diff k)
  have hb'_loc (k : Fin 5) : LocallyBrownianIntegrable 𝒢 P (b' k) :=
    (hb_mono k).congr (hb'_pred k) ((hbb' k).mono fun _ h _ ↦ .of_forall h)
  refine ⟨hb'_loc, ?_⟩
  have hk_ind (k : Fin 5) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (b k) ≡ᵐ[P]
      (hB'.coord_isFilteredPreBrownianReal k).localItoIntegral (b' k) := by
    have h1 :=
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_ambientNullAugmentation_indist
        (hcB k) (hZ.locallyBrownianIntegrable_diff k)
    have h2 := (hB'.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hcB k)
      (hb_mono k) (hb'_pred k) fun _ ↦ (hbb' k).mono fun _ h ↦ .of_forall h
    filter_upwards [h1, h2] with ω h1ω h2ω t
    exact (h1ω t).symm.trans (h2ω t)
  filter_upwards [hZZ', hZ.eq_indist, hZ₀, haa', ae_all_iff.mpr hk_ind]
    with ω hzz heq hz0 ha hk t
  rw [hzz t, heq t, ← hz0, setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ha s]
  congr 1
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun k _ ↦ hk k t

private lemma stopped_exp_mul_abs_le {Ω : Type*} {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    {F : EuclideanSpace ℝ (Fin 6) → ℝ} {C_F : ℝ} {n : ℕ} {c : ℝ} (hc_nn : 0 ≤ c) {t : ℝ≥0}
    {ω : Ω} (hX'_cont : Continuous fun s : ℝ≥0 ↦ X' s ω) (h0 : ‖X' 0 ω‖ ≤ n)
    (hF_le : ∀ x : EuclideanSpace ℝ (Fin 6), (∀ j : Fin 6, |x j| ≤ (n : ℝ) + 1) → |F x| ≤ C_F) :
    |stoppedProcess (fun (s : ℝ≥0) ω' ↦ Real.exp (c * (s : ℝ)) * F (X' s ω'))
      (hittingAfter X' (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ (0 : ℝ≥0))
      t ω| ≤ Real.exp (c * (t : ℝ)) * C_F := by
  let τ := hittingAfter X'
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ (0 : ℝ≥0)
  have h0' : ‖X' 0 ω‖ ≤ (n : ℝ) + 1 := h0.trans (by linarith)
  have hle_t : ∀ u : ℝ≥0, u ≤ t → (u : WithTop ℝ≥0) ≤ τ ω →
      |Real.exp (c * (u : ℝ)) * F (X' u ω)| ≤ Real.exp (c * (t : ℝ)) * C_F := by
    intro u hut huτ
    have hball := mem_closedBall_of_le_hittingAfter hX'_cont h0' huτ
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hcoord (j : Fin 6) : |X' u ω j| ≤ (n : ℝ) + 1 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X' u ω) j :
        |X' u ω j| ≤ ‖X' u ω‖).trans hball
    have hexp : Real.exp (c * (u : ℝ)) ≤ Real.exp (c * (t : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hut) hc_nn)
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul hexp (hF_le (X' u ω) hcoord) (abs_nonneg _) (Real.exp_nonneg _)
  by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le hle]; exact hle_t t le_rfl hle
  · have hlt := lt_of_not_ge hle
    cases hτw : τ ω with
    | top => exact absurd (hτw ▸ le_top) hle
    | coe u =>
      have hut : u ≤ t := WithTop.coe_le_coe.mp (hτw ▸ hlt.le)
      rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u by rw [hτw]; rfl]
      exact hle_t u hut (hτw ▸ le_rfl)

private lemma integrable_indicator_stopped_exp_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝒢 : Filtration ℝ≥0 mΩ}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX'_pred : IsStronglyPredictable 𝒢 X')
    (hX'_cont : ∀ ω, Continuous fun s ↦ X' s ω)
    {F : EuclideanSpace ℝ (Fin 6) → ℝ} (hF_meas : Measurable F) {C_F : ℝ} {n : ℕ}
    (hF_le : ∀ x, (∀ j : Fin 6, |x j| ≤ (n : ℝ) + 1) → |F x| ≤ C_F)
    (hC_nn : 0 ≤ C_F) {c : ℝ} (hc_nn : 0 ≤ c) (τ : Ω → WithTop ℝ≥0)
    (hτ_eq : τ = hittingAfter X'
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ (0 : ℝ≥0))
    (hτ_stop : IsStoppingTime 𝒢 τ) {A : Set Ω}
    (hA_eq : A = {ω | ‖X' 0 ω‖ ≤ (n : ℝ)}) (hAm : MeasurableSet A) (t : ℝ≥0) :
    Integrable (A.indicator
      (stoppedProcess (fun (s : ℝ≥0) ω ↦ Real.exp (c * (s : ℝ)) * F (X' s ω)) τ t)) P := by
  let Z' : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.exp (c * (s : ℝ)) * F (X' s ω)
  have hZ'_pred : IsStronglyPredictable 𝒢 Z' := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
    have htime : Measurable fun q : ℝ≥0 × Ω ↦ Real.exp (c * (q.1 : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
        𝒢.measurable_fst_predictable
    exact (htime.mul (hF_meas.comp hX'_pred.measurable)).stronglyMeasurable
  have hsp_sm : StronglyMeasurable (stoppedProcess Z' τ t) :=
    ((hZ'_pred.isStronglyProgressive.stoppedProcess hτ_stop).stronglyAdapted t).mono (𝒢.le t)
  refine (integrable_const (Real.exp (c * (t : ℝ)) * C_F)).mono'
    (hsp_sm.indicator hAm).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; by_cases hωA : ω ∈ A
  · rw [indicator_of_mem hωA, hτ_eq]
    have h0 : ‖X' 0 ω‖ ≤ (n : ℝ) := by rwa [hA_eq, mem_ofPred_eq] at hωA
    exact stopped_exp_mul_abs_le hc_nn (hX'_cont ω) h0 hF_le
  · rw [indicator_of_notMem hωA, abs_zero]
    exact mul_nonneg (Real.exp_nonneg _) hC_nn

private lemma integrable_indicator_ite_bounded
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝒢 : Filtration ℝ≥0 mΩ}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX'_pred : IsStronglyPredictable 𝒢 X')
    (hX'_cont : ∀ ω, Continuous fun s ↦ X' s ω)
    {a : ℝ≥0 → EuclideanSpace ℝ (Fin 6) → ℝ} (ha_meas : Measurable (Function.uncurry a))
    {C_a : ℝ} (hC_nn : 0 ≤ C_a) (n : ℕ) (t : ℝ≥0)
    (ha_le : ∀ s ≤ t, ∀ x, (∀ j : Fin 6, |x j| ≤ (n : ℝ) + 1) → |a s x| ≤ C_a)
    (τ : Ω → WithTop ℝ≥0)
    (hτ_eq : τ = hittingAfter X'
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ (0 : ℝ≥0))
    (hτ_stop : IsStoppingTime 𝒢 τ) {A : Set Ω}
    (hA_eq : A = {ω | ‖X' 0 ω‖ ≤ (n : ℝ)}) (hAm : MeasurableSet A) :
    Integrable (A.indicator fun ω ↦ ∫ s in Ioc 0 t,
      (if (s : WithTop ℝ≥0) ≤ τ ω then a s (X' s ω) else 0) ∂nnvolume) P := by
  have ha_pred : IsStronglyPredictable 𝒢 fun s ω ↦ a s (X' s ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
    exact (ha_meas.comp (𝒢.measurable_fst_predictable.prodMk
      hX'_pred.measurable)).stronglyMeasurable
  have hsm : StronglyMeasurable (A.indicator fun ω ↦ ∫ s in Ioc 0 t,
      (if (s : WithTop ℝ≥0) ≤ τ ω then a s (X' s ω) else 0) ∂nnvolume) :=
    ((isStronglyPredictable_integral_Ioc (ha_pred.ite_le hτ_stop)).stronglyAdapted t |>.mono
      (𝒢.le t)).indicator hAm
  refine (integrable_const (C_a * (t : ℝ))).mono' hsm.aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; by_cases hωA : ω ∈ A
  · rw [indicator_of_mem hωA]
    have h0 : ‖X' 0 ω‖ ≤ (n : ℝ) := by rwa [hA_eq, mem_ofPred_eq] at hωA
    have h0' : ‖X' 0 ω‖ ≤ (n : ℝ) + 1 := h0.trans (by linarith)
    have hω_int : IntegrableOn (fun (s : ℝ≥0) ↦
        if (s : WithTop ℝ≥0) ≤ τ ω then a s (X' s ω) else 0) (Ioc 0 t) nnvolume := by
      have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
        ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
      refine Integrable.of_bound ?_ C_a ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      · exact (((ha_pred.ite_le hτ_stop).mono 𝒢.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      · rw [Real.norm_eq_abs]; split_ifs with hle
        · rw [hτ_eq] at hle
          have hball := mem_closedBall_of_le_hittingAfter (hX'_cont ω) h0' hle
          rw [Metric.mem_closedBall, dist_zero_right] at hball
          exact ha_le s hs.2 (X' s ω) fun j ↦
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X' s ω) j :
              |X' s ω j| ≤ ‖X' s ω‖).trans hball
        · rw [abs_zero]; exact hC_nn
    refine (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on hω_int.norm (integrableOn_const (C := C_a) (by simp))
        measurableSet_Ioc fun s hs ↦ ?_).trans_eq ?_)
    · rw [Real.norm_eq_abs]; split_ifs with hle
      · rw [hτ_eq] at hle
        have hball := mem_closedBall_of_le_hittingAfter (hX'_cont ω) h0' hle
        rw [Metric.mem_closedBall, dist_zero_right] at hball
        exact ha_le s hs.2 (X' s ω) fun j ↦
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X' s ω) j :
            |X' s ω j| ≤ ‖X' s ω‖).trans hball
      · rw [abs_zero]; exact hC_nn
    · rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal, mul_comm]
  · rw [indicator_of_notMem hωA, abs_zero]; positivity

private lemma brownianIntegrable_indicator_ite_bounded
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝒢 : Filtration ℝ≥0 mΩ}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX'_pred : IsStronglyPredictable 𝒢 X')
    (hX'_cont : ∀ ω, Continuous fun s ↦ X' s ω)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin 6) → ℝ} (hb_meas : Measurable (Function.uncurry b))
    {n : ℕ} (K_b : ℝ≥0 → ℝ) (hK_nn : ∀ T₀ : ℝ≥0, 0 ≤ K_b T₀)
    (hb_le : ∀ T₀ : ℝ≥0, ∀ s ≤ T₀, ∀ x, (∀ j : Fin 6, |x j| ≤ (n : ℝ) + 1) → |b s x| ≤ K_b T₀)
    (τ : Ω → WithTop ℝ≥0)
    (hτ_eq : τ = hittingAfter X'
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ (0 : ℝ≥0))
    (hτ_stop : IsStoppingTime 𝒢 τ) {A : Set Ω}
    (hA_eq : A = {ω | ‖X' 0 ω‖ ≤ (n : ℝ)}) (hAm : MeasurableSet[𝒢 0] A) :
    BrownianIntegrable 𝒢 P fun (s : ℝ≥0) ω ↦
      A.indicator (fun ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then b s (X' s ω') else 0) ω := by
  have hb_pred : IsStronglyPredictable 𝒢 fun s ω ↦ b s (X' s ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
    exact (hb_meas.comp (𝒢.measurable_fst_predictable.prodMk
      hX'_pred.measurable)).stronglyMeasurable
  have hind_pred : IsStronglyPredictable 𝒢
      (fun (_ : ℝ≥0) ω ↦ A.indicator (1 : Ω → ℝ) ω) :=
    ((locallyBrownianIntegrable_const_iff (P := P)).mpr
      (stronglyMeasurable_const.indicator hAm)).isStronglyPredictable
  have hfn_eq : (fun (s : ℝ≥0) ω ↦
        A.indicator (fun ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then b s (X' s ω') else 0) ω) =
      fun (s : ℝ≥0) ω ↦ A.indicator (1 : Ω → ℝ) ω *
        (if (s : WithTop ℝ≥0) ≤ τ ω then b s (X' s ω) else 0) := by
    ext s ω; by_cases hωA : ω ∈ A <;> simp [hωA]
  rw [hfn_eq]
  have hpred := hind_pred.mul (hb_pred.ite_le hτ_stop)
  refine ⟨hpred, fun T₀ ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T₀)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have : IsFiniteMeasure ((nnvolume.restrict (Ioc 0 T₀)).prod P) := inferInstance
  refine MemLp.of_bound (hpred.mono 𝒢.predictable_le_prod).aestronglyMeasurable (K_b T₀) ?_
  filter_upwards [QuasiMeasurePreserving.ae (p := fun s : ℝ≥0 ↦ s ≤ T₀)
    Measure.quasiMeasurePreserving_fst ((ae_restrict_iff' measurableSet_Ioc).mpr
      (.of_forall fun _ hs ↦ hs.2))] with ⟨s, ω⟩ hsT
  rw [Real.norm_eq_abs, ← hfn_eq]; dsimp only [Function.uncurry]
  by_cases hωA : ω ∈ A
  · rw [indicator_of_mem hωA]; split_ifs with hle
    · have h0 : ‖X' 0 ω‖ ≤ (n : ℝ) := by rwa [hA_eq, mem_ofPred_eq] at hωA
      have h0' : ‖X' 0 ω‖ ≤ (n : ℝ) + 1 := h0.trans (by linarith)
      rw [hτ_eq] at hle
      have hball := mem_closedBall_of_le_hittingAfter (hX'_cont ω) h0' hle
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      exact hb_le T₀ s hsT (X' s ω) fun j ↦
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X' s ω) j :
          |X' s ω j| ≤ ‖X' s ω‖).trans hball
    · rw [abs_zero]; exact hK_nn T₀
  · rw [indicator_of_notMem hωA, abs_zero]; exact hK_nn T₀

private lemma fatou_of_stopped_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX'_cont : ∀ ω, Continuous fun s ↦ X' s ω)
    {Z' : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hZ'_nn : ∀ᵐ ω ∂P, 0 ≤ Z' t ω)
    (hZ'_sm : StronglyMeasurable (Z' t))
    (hZ'_sp_nn : ∀ n : ℕ, ∀ᵐ ω ∂P,
      0 ≤ stoppedProcess Z' (hittingAfter X'
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0) t ω)
    (hZ'_sp_int : ∀ n : ℕ, Integrable ({ω | ‖X' 0 ω‖ ≤ (n : ℝ)}.indicator
      (stoppedProcess Z' (hittingAfter X'
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0) t)) P)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hbound : ∀ n : ℕ, ∫ ω in {ω | ‖X' 0 ω‖ ≤ (n : ℝ)},
      stoppedProcess Z' (hittingAfter X'
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0) t ω ∂P ≤ M)
    (hAm : ∀ n : ℕ, MeasurableSet {ω | ‖X' 0 ω‖ ≤ (n : ℝ)}) :
    Integrable (Z' t) P ∧ ∫ ω, Z' t ω ∂P ≤ M := by
  let A (n : ℕ) : Set Ω := {ω | ‖X' 0 ω‖ ≤ (n : ℝ)}
  let τ (n : ℕ) := hittingAfter X' (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0
  let g (n : ℕ) (ω : Ω) : ℝ := (A n).indicator (stoppedProcess Z' (τ n) t) ω
  have hgn_nn (n : ℕ) : 0 ≤ᵐ[P] g n := (hZ'_sp_nn n).mono fun ω hω ↦ by
    dsimp only [g, Pi.zero_apply]; by_cases hωA : ω ∈ A n
    · rw [indicator_of_mem hωA]; exact hω
    · rw [indicator_of_notMem hωA]
  have hliminf : ∀ᵐ ω ∂P, ENNReal.ofReal (Z' t ω) ≤
      liminf (fun n ↦ ENNReal.ofReal (g n ω)) atTop := by
    refine hZ'_nn.mono fun ω _ ↦ ?_
    obtain ⟨Mω, hMω⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_norm.comp (hX'_cont ω)).continuousOn (s := Icc 0 t)
    obtain ⟨N, hN⟩ := exists_nat_gt (max Mω ‖X' 0 ω‖)
    have htend : Tendsto (fun n ↦ g n ω) atTop (𝓝 (Z' t ω)) := by
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hN' : max Mω ‖X' 0 ω‖ < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
      have hωA : ω ∈ A n := by
        dsimp only [A]; rw [mem_ofPred_eq]; exact ((le_max_right _ _).trans_lt hN').le
      have hmem : ∀ s ∈ Icc 0 t,
          X' s ω ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1) := fun s hs ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        exact ((by simpa [norm_norm] using hMω s hs : ‖X' s ω‖ ≤ Mω).trans
          (le_max_left _ _)).trans_lt (hN'.trans (by linarith))
      have htτ : (t : WithTop ℝ≥0) < τ n ω := by
        by_contra hle; push Not at hle
        obtain ⟨u, hu, hum⟩ :=
          (Metric.isOpen_ball.isClosed_compl.hittingAfter_le_iff (hX'_cont ω)).mp hle
        exact hum (hmem u hu)
      dsimp only [g]; rw [indicator_of_mem hωA, stoppedProcess_eq_of_le htτ.le]
    exact le_of_eq ((ENNReal.tendsto_ofReal htend).liminf_eq.symm)
  have hfatou : ∫⁻ ω, ENNReal.ofReal (Z' t ω) ∂P ≤ ENNReal.ofReal M := by
    calc ∫⁻ ω, ENNReal.ofReal (Z' t ω) ∂P
        ≤ ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (g n ω)) atTop ∂P := lintegral_mono_ae hliminf
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (g n ω) ∂P) atTop :=
          lintegral_liminf_le' fun n ↦
            (hZ'_sp_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal M := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
          · obtain ⟨n, hn⟩ := hb.exists
            refine hn.trans ?_
            rw [← ofReal_integral_eq_lintegral_ofReal (hZ'_sp_int n) (hgn_nn n),
              integral_indicator (hAm n)]
            exact ENNReal.ofReal_le_ofReal (hbound n)
  have hint : Integrable (Z' t) P := by
    refine ⟨hZ'_sm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm (Z' t)).mpr ?_⟩
    have hnorm : (fun ω ↦ ENNReal.ofReal ‖Z' t ω‖) =ᵐ[P] fun ω ↦ ENNReal.ofReal (Z' t ω) :=
      hZ'_nn.mono fun ω hω ↦ by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg hω]
    rw [lintegral_congr_ae hnorm]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hM_nn,
    ofReal_integral_eq_lintegral_ofReal hint hZ'_nn]
  exact hfatou

/-! ## Host Total Population Expectation Bounds (`main.tex:349-359`) -/

/-- **Host population integrability and variation-of-constants bound** (`main.tex:349-359`):
for any nonnegative strong solution `X` with integrable initial host count $N_0$, $N_t$ is
$P$-integrable for all $t \ge 0$ and satisfies
$\mathbb{E}[N_t] \le \mathbb{E}[N_0] e^{-\mu t} + \frac{\Lambda}{\mu}(1 - e^{-\mu t})
\le \max\{\mathbb{E}[N_0], \Lambda/\mu\}$. -/
theorem integral_totalPop_le_of_isStrongSDESolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates} (hp : NonnegRates p) (hmu : 0 < p.mu)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX : IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X)
    (hX_orth : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6))
    (hN₀_int : Integrable (fun ω ↦ totalPop (X₀ ω)) P)
    (t : ℝ≥0) :
    Integrable (fun ω ↦ totalPop (X t ω)) P ∧
      ∫ ω, totalPop (X t ω) ∂P ≤
        (∫ ω, totalPop (X₀ ω) ∂P) * Real.exp (-p.mu * (t : ℝ)) +
          (p.Lambda / p.mu) * (1 - Real.exp (-p.mu * (t : ℝ))) ∧
      ∫ ω, totalPop (X t ω) ∂P ≤
        max (∫ ω, totalPop (X₀ ω) ∂P) (p.Lambda / p.mu) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  obtain ⟨X', hX'_ad, hX'_cont, hX'X, hX'_sol⟩ :=
    hX.exists_continuous_ambientNullAugmentation hcB fun k ↦ (continuous_sdeDiff p k).measurable
  have hX'_orth : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, X' s ω ∈ ODE.nonnegOrthant (Fin 6) :=
    hX_orth.mono (fun ω ho s ↦ ho s) |>.mp (hX'X.mono fun ω he ho s ↦ (he s).symm ▸ ho s)
  have hX'_0 : X' 0 =ᵐ[P] X₀ := hX'_sol.zero_ae_eq hcB
  have hExpN := (isMultiLocalItoProcess_totalPop hcB hX).exp_mul p.mu
  let Z' : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.exp (p.mu * (s : ℝ)) * totalPop (X' s ω)
  let Z'₀ : Ω → ℝ := fun ω ↦ totalPop (X' 0 ω)
  let a'_N : ℝ≥0 → EuclideanSpace ℝ (Fin 6) → ℝ := fun s x ↦
    Real.exp (p.mu * (s : ℝ)) * (p.Lambda - p.d * (x idxIs + x idxIa))
  let b'_N : Fin 5 → ℝ≥0 → EuclideanSpace ℝ (Fin 6) → ℝ := fun k s x ↦
    Real.exp (p.mu * (s : ℝ)) * hostTotalDiff p k x
  have hExp_simp : ∀ (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin 6)),
      Real.exp (p.mu * (s : ℝ)) *
        (p.mu * totalPop x + (p.Lambda - p.mu * totalPop x - p.d * (x idxIs + x idxIa))) =
      a'_N s x := fun s x ↦ by dsimp [a'_N]; ring
  have hb'_pred (k : Fin 5) :
      IsStronglyPredictable 𝒢 fun s ω ↦ b'_N k s (X' s ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
    have htime : Measurable fun q : ℝ≥0 × Ω ↦ Real.exp (p.mu * (q.1 : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
        𝒢.measurable_fst_predictable
    exact (htime.mul ((measurable_hostTotalDiff p k).comp
      hX'_sol.isStronglyPredictable_X.measurable)).stronglyMeasurable
  obtain ⟨hb'_loc, hZ'_eq⟩ := isMultiLocalItoProcess_to_ambientNull hB hcB hExpN hb'_pred
    (Z' := Z') (Z'₀ := Z'₀) (a' := fun s ω ↦ a'_N s (X' s ω))
    (b' := fun k s ω ↦ b'_N k s (X' s ω))
    (hX'X.mono fun ω he s ↦ by dsimp [Z']; rw [he s])
    (hX'_0.mono fun ω he ↦ by dsimp [Z'₀]; rw [he])
    (hX'X.mono fun ω he s ↦ by rw [hExp_simp, ← he s])
    (fun k ↦ hX'X.mono fun ω he s ↦ by dsimp [b'_N]; rw [← he s])
  have htot_meas : Measurable totalPop := by
    have heq : totalPop = fun x : EuclideanSpace ℝ (Fin 6) ↦ x 0 + x 1 + x 2 + x 3 + x 4 := by
      ext x; exact totalPop_apply x
    have hm (j : Fin 6) : Measurable fun x : EuclideanSpace ℝ (Fin 6) ↦ x j :=
      (EuclideanSpace.proj j).continuous.measurable
    rw [heq]; exact ((((hm 0).add (hm 1)).add (hm 2)).add (hm 3)).add (hm 4)
  have ha_meas : Measurable (Function.uncurry a'_N) := by
    have hm (j : Fin 6) : Measurable fun q : ℝ≥0 × EuclideanSpace ℝ (Fin 6) ↦ q.2 j :=
      (EuclideanSpace.proj j).continuous.measurable.comp measurable_snd
    have htime : Measurable fun q : ℝ≥0 × EuclideanSpace ℝ (Fin 6) ↦
        Real.exp (p.mu * (q.1 : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
        measurable_fst
    exact htime.mul (measurable_const.sub (measurable_const.mul ((hm idxIs).add (hm idxIa))))
  have hb_meas (k : Fin 5) : Measurable (Function.uncurry (b'_N k)) :=
    ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
      measurable_fst).mul ((measurable_hostTotalDiff p k).comp measurable_snd)
  let σ_H : ℝ := max (max p.sigmaS p.sigmaE) (max p.sigmaIs p.sigmaIa)
  let M_exp : ℝ := (∫ ω, totalPop (X₀ ω) ∂P) +
    p.Lambda * (Real.exp (p.mu * (t : ℝ)) - 1) / p.mu
  have hN₀_ae : ∀ᵐ ω ∂P, 0 ≤ totalPop (X₀ ω) := by
    filter_upwards [hX_orth, hX.zero_ae_eq hcB] with ω ho h0
    rw [← h0]; exact totalPop_nonneg (ho 0)
  have hM_nn : 0 ≤ M_exp := by
    have h1 : 0 ≤ ∫ ω, totalPop (X₀ ω) ∂P := integral_nonneg_of_ae hN₀_ae
    have h2 : 1 ≤ Real.exp (p.mu * (t : ℝ)) :=
      Real.one_le_exp (mul_nonneg hp.mu_nonneg t.coe_nonneg)
    have h3 : 0 ≤ p.Lambda * (Real.exp (p.mu * (t : ℝ)) - 1) / p.mu :=
      div_nonneg (mul_nonneg hp.Lambda_nonneg (sub_nonneg.mpr h2)) hmu.le
    exact add_nonneg h1 h3
  have htot_le (n : ℕ) : ∀ x : EuclideanSpace ℝ (Fin 6),
      (∀ j : Fin 6, |x j| ≤ (n : ℝ) + 1) → |totalPop x| ≤ 5 * ((n : ℝ) + 1) := fun x hx ↦ by
    rw [totalPop_apply]
    have h0 := abs_le.mp (hx 0); have h1 := abs_le.mp (hx 1)
    have h2 := abs_le.mp (hx 2); have h3 := abs_le.mp (hx 3); have h4 := abs_le.mp (hx 4)
    rw [abs_le]; constructor <;> linarith
  have ha_le (n : ℕ) : ∀ s ≤ t, ∀ x : EuclideanSpace ℝ (Fin 6),
      (∀ j : Fin 6, |x j| ≤ (n : ℝ) + 1) →
      |a'_N s x| ≤ Real.exp (p.mu * (t : ℝ)) * (p.Lambda + p.d * (2 * ((n : ℝ) + 1))) :=
    fun s hs x hx ↦ by
      dsimp only [a'_N]
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      have hexp : Real.exp (p.mu * (s : ℝ)) ≤ Real.exp (p.mu * (t : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) hp.mu_nonneg)
      have hsub := abs_sub p.Lambda (p.d * (x idxIs + x idxIa))
      rw [abs_of_nonneg hp.Lambda_nonneg, abs_mul, abs_of_nonneg hp.d_nonneg] at hsub
      have hi := (abs_add_le (x idxIs) (x idxIa)).trans (add_le_add (hx idxIs) (hx idxIa))
      refine mul_le_mul hexp ?_ (abs_nonneg _) (Real.exp_nonneg _)
      nlinarith [hp.d_nonneg]
  have hstop_bnd (n : ℕ) :
      ∫ ω in {ω | ‖X' 0 ω‖ ≤ (n : ℝ)},
        stoppedProcess Z' (hittingAfter X'
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0) t ω ∂P ≤ M_exp := by
    let A : Set Ω := {ω | ‖X' 0 ω‖ ≤ (n : ℝ)}
    let τ := hittingAfter X' (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0
    have hτ_stop : IsStoppingTime 𝒢 τ :=
      hX'_ad.isStoppingTime_hittingAfter_compl_of_isOpen hX'_cont Metric.isOpen_ball 0
    have hA_meas : MeasurableSet[𝒢 0] A := by
      let _ : MeasurableSpace Ω := 𝒢 0
      exact measurableSet_Iic.preimage (continuous_norm.measurable.comp (hX'_ad 0))
    have hAm : MeasurableSet A := 𝒢.le 0 A hA_meas
    have hZ'0_int : Integrable (A.indicator Z'₀) P := by
      refine hN₀_int.indicator hAm |>.congr ?_
      filter_upwards [hX'_0] with ω h0
      by_cases hωA : ω ∈ A
      · rw [indicator_of_mem hωA, indicator_of_mem hωA]; dsimp [Z'₀]; rw [h0]
      · rw [indicator_of_notMem hωA, indicator_of_notMem hωA]
    have ha_stop_int := integrable_indicator_ite_bounded (P := P) hX'_sol.isStronglyPredictable_X
      hX'_cont ha_meas (mul_nonneg (Real.exp_nonneg _) (add_nonneg hp.Lambda_nonneg
        (mul_nonneg hp.d_nonneg (by positivity)))) n t (ha_le n) τ rfl hτ_stop rfl hAm
    have hb_stop_bi (k : Fin 5) := brownianIntegrable_indicator_ite_bounded (P := P)
      hX'_sol.isStronglyPredictable_X hX'_cont (hb_meas k)
      (fun T₀ ↦ Real.exp (p.mu * (T₀ : ℝ)) * (σ_H * ((n : ℝ) + 1)))
      (fun T₀ ↦ mul_nonneg (Real.exp_nonneg _) (mul_nonneg (by
        have := hp.sigmaS_nonneg; positivity) (by positivity)))
      (fun T₀ s hs x hx ↦ by
        dsimp only [b'_N]
        rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (NNReal.coe_le_coe.mpr hs) hp.mu_nonneg))
          (abs_hostTotalDiff_le hp k x hx) (abs_nonneg _) (Real.exp_nonneg _))
      τ rfl hτ_stop rfl hA_meas
    have hid := integral_stoppedProcess_eq_of_ambientNullAugmentation hB hcB hb'_loc hZ'_eq
      hτ_stop t hA_meas hZ'0_int ha_stop_int hb_stop_bi
    have h0_le : ∫ ω in A, Z'₀ ω ∂P ≤ ∫ ω, totalPop (X₀ ω) ∂P := by
      have hcon : ∫ ω in A, Z'₀ ω ∂P = ∫ ω in A, totalPop (X₀ ω) ∂P :=
        integral_congr_ae (ae_restrict_of_ae (hX'_0.mono fun ω h0 ↦ by dsimp [Z'₀]; rw [h0]))
      rw [hcon]
      exact setIntegral_le_integral hN₀_int hN₀_ae
    have hint_exp : (∫ s in Ioc 0 t, Real.exp (p.mu * (s : ℝ)) * p.Lambda ∂nnvolume) =
        p.Lambda * (Real.exp (p.mu * (t : ℝ)) - 1) / p.mu := by
      have heq_int : (∫ s in Ioc 0 t, Real.exp (p.mu * (s : ℝ)) * p.Lambda ∂nnvolume) =
          (∫ r in (0 : ℝ)..(t : ℝ), Real.exp (p.mu * r)) * p.Lambda := by
        rw [intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_timeMeasure t,
          integral_map measurable_coe_nnreal_real.aemeasurable
            (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (p.mu * r)).aestronglyMeasurable,
          timeMeasure_def, ← nnvolume_def, integral_mul_const]
      rw [heq_int, TauCeti.integral_exp_mul hmu.ne', mul_zero, Real.exp_zero]
      ring
    have hdr_le : ∫ ω in A, (∫ s in Ioc 0 t,
          (if (s : WithTop ℝ≥0) ≤ τ ω then a'_N s (X' s ω) else 0) ∂nnvolume) ∂P ≤
        p.Lambda * (Real.exp (p.mu * (t : ℝ)) - 1) / p.mu := by
      have hint_lhs : IntegrableOn (fun ω ↦ ∫ s in Ioc 0 t,
          (if (s : WithTop ℝ≥0) ≤ τ ω then a'_N s (X' s ω) else 0) ∂nnvolume) A P :=
        (integrable_indicator_iff hAm).mp ha_stop_int
      have hpt : ∀ᵐ ω ∂P, (∫ s in Ioc 0 t,
            (if (s : WithTop ℝ≥0) ≤ τ ω then a'_N s (X' s ω) else 0) ∂nnvolume) ≤
          p.Lambda * (Real.exp (p.mu * (t : ℝ)) - 1) / p.mu := by
        filter_upwards [hX'_orth] with ω hon
        rw [← hint_exp]
        have ha_int_ω : IntegrableOn (fun (s : ℝ≥0) ↦
            if (s : WithTop ℝ≥0) ≤ τ ω then a'_N s (X' s ω) else 0) (Ioc 0 t) nnvolume := by
          have hc_sp : Continuous fun s ↦ a'_N s (X' s ω) := by
            have h2 := (PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) idxIs).comp (hX'_cont ω)
            have h3 := (PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) idxIa).comp (hX'_cont ω)
            dsimp [a'_N]; fun_prop
          have hint_a : IntegrableOn (fun s ↦ a'_N s (X' s ω)) (Ioc 0 t) nnvolume :=
            (hc_sp.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
          have ha_pred : IsStronglyPredictable 𝒢 fun s ω' ↦ a'_N s (X' s ω') := by
            let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
            exact (ha_meas.comp (𝒢.measurable_fst_predictable.prodMk
              hX'_sol.isStronglyPredictable_X.measurable)).stronglyMeasurable
          refine hint_a.norm.mono'
            (((ha_pred.ite_le hτ_stop).mono 𝒢.predictable_le_prod).measurable.comp
              (measurable_id.prodMk measurable_const)).aestronglyMeasurable
            (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; split_ifs <;> simp [abs_nonneg])
        have hc_exp : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (p.mu * (s : ℝ)) * p.Lambda)
            (Ioc 0 t) nnvolume :=
          ((by fun_prop : Continuous fun s : ℝ≥0 ↦ Real.exp (p.mu * (s : ℝ)) *
            p.Lambda).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self
        refine setIntegral_mono_on ha_int_ω hc_exp measurableSet_Ioc fun s _ ↦ ?_
        split_ifs
        · dsimp only [a'_N]
          have hd_nn : 0 ≤ p.d * (X' s ω idxIs + X' s ω idxIa) :=
            mul_nonneg hp.d_nonneg (add_nonneg (ODE.mem_nonnegOrthant_iff.mp (hon s) idxIs)
              (ODE.mem_nonnegOrthant_iff.mp (hon s) idxIa))
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
        · exact mul_nonneg (Real.exp_nonneg _) hp.Lambda_nonneg
      refine (setIntegral_mono_on_ae hint_lhs
        (integrableOn_const (C := p.Lambda * (Real.exp (p.mu * (t : ℝ)) - 1) / p.mu) (by simp))
        hAm (hpt.mono fun ω h _ ↦ h)).trans ?_
      rw [setIntegral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (div_nonneg (mul_nonneg hp.Lambda_nonneg
          (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hp.mu_nonneg t.coe_nonneg)))) hmu.le)
        ((measureReal_mono (subset_univ _)).trans_eq (by simp [Measure.real_def]))
    linarith
  have hZ'_nn : ∀ᵐ ω ∂P, 0 ≤ Z' t ω := hX'_orth.mono fun ω ho ↦
    mul_nonneg (Real.exp_nonneg _) (totalPop_nonneg (ho t))
  have hZ'_sm : StronglyMeasurable (Z' t) :=
    stronglyMeasurable_const.mul
      (htot_meas.comp ((hX'_sol.isStronglyPredictable_X.stronglyAdapted t).mono
        (𝒢.le t)).measurable).stronglyMeasurable
  have hZ'_sp_nn (n : ℕ) : ∀ᵐ ω ∂P,
      0 ≤ stoppedProcess Z' (hittingAfter X'
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0) t ω :=
    hX'_orth.mono fun ω ho ↦ by
      by_cases hle : (t : WithTop ℝ≥0) ≤ hittingAfter X'
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0 ω
      · rw [stoppedProcess_eq_of_le hle]
        exact mul_nonneg (Real.exp_nonneg _) (totalPop_nonneg (ho t))
      · rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
        exact mul_nonneg (Real.exp_nonneg _) (totalPop_nonneg (ho _))
  have hZ'_sp_int (n : ℕ) : Integrable ({ω | ‖X' 0 ω‖ ≤ (n : ℝ)}.indicator
      (stoppedProcess Z' (hittingAfter X'
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0) t)) P := by
    let τ := hittingAfter X' (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0
    have hτ_stop : IsStoppingTime 𝒢 τ :=
      hX'_ad.isStoppingTime_hittingAfter_compl_of_isOpen hX'_cont Metric.isOpen_ball 0
    have hAm : MeasurableSet {ω | ‖X' 0 ω‖ ≤ (n : ℝ)} := by
      let _ : MeasurableSpace Ω := 𝒢 0
      exact 𝒢.le 0 _ (measurableSet_Iic.preimage (continuous_norm.measurable.comp (hX'_ad 0)))
    exact integrable_indicator_stopped_exp_mul (P := P) hX'_sol.isStronglyPredictable_X hX'_cont
      htot_meas (htot_le n) (by positivity) hp.mu_nonneg τ rfl hτ_stop rfl hAm t
  have hAm_all (n : ℕ) : MeasurableSet {ω | ‖X' 0 ω‖ ≤ (n : ℝ)} := by
    let _ : MeasurableSpace Ω := 𝒢 0
    exact 𝒢.le 0 _ (measurableSet_Iic.preimage (continuous_norm.measurable.comp (hX'_ad 0)))
  obtain ⟨hZ'_int, hZ'_le⟩ := fatou_of_stopped_bound hX'_cont hZ'_nn hZ'_sm hZ'_sp_nn hZ'_sp_int
    hM_nn hstop_bnd hAm_all
  have hN_int' : Integrable (fun ω ↦ totalPop (X' t ω)) P := by
    have heq : (fun ω ↦ totalPop (X' t ω)) = fun ω ↦ Real.exp (-p.mu * (t : ℝ)) * Z' t ω := by
      ext ω; dsimp [Z']; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [heq]; exact hZ'_int.const_mul _
  have hN_int : Integrable (fun ω ↦ totalPop (X t ω)) P :=
    hN_int'.congr (hX'X.mono fun ω he ↦ by dsimp only; rw [he t])
  have hN_exp_eq : ∫ ω, totalPop (X t ω) ∂P = Real.exp (-p.mu * (t : ℝ)) * ∫ ω, Z' t ω ∂P := by
    rw [integral_congr_ae (hX'X.mono fun ω he ↦ by rw [← he t]), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp [Z']; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  have hbound1 : ∫ ω, totalPop (X t ω) ∂P ≤
      (∫ ω, totalPop (X₀ ω) ∂P) * Real.exp (-p.mu * (t : ℝ)) +
        (p.Lambda / p.mu) * (1 - Real.exp (-p.mu * (t : ℝ))) := by
    rw [hN_exp_eq]
    have hmul := mul_le_mul_of_nonneg_left hZ'_le (Real.exp_nonneg (-p.mu * (t : ℝ)))
    have hrew : Real.exp (-p.mu * (t : ℝ)) * M_exp =
        (∫ ω, totalPop (X₀ ω) ∂P) * Real.exp (-p.mu * (t : ℝ)) +
          (p.Lambda / p.mu) * (1 - Real.exp (-p.mu * (t : ℝ))) := by
      dsimp only [M_exp]
      have hcan : Real.exp (-p.mu * (t : ℝ)) * Real.exp (p.mu * (t : ℝ)) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      calc Real.exp (-p.mu * (t : ℝ)) * ((∫ ω, totalPop (X₀ ω) ∂P) +
              p.Lambda * (Real.exp (p.mu * (t : ℝ)) - 1) / p.mu)
          = (∫ ω, totalPop (X₀ ω) ∂P) * Real.exp (-p.mu * (t : ℝ)) +
              (p.Lambda / p.mu) *
                (Real.exp (-p.mu * (t : ℝ)) * Real.exp (p.mu * (t : ℝ)) -
                  Real.exp (-p.mu * (t : ℝ))) := by ring
        _ = (∫ ω, totalPop (X₀ ω) ∂P) * Real.exp (-p.mu * (t : ℝ)) +
              (p.Lambda / p.mu) * (1 - Real.exp (-p.mu * (t : ℝ))) := by
            rw [hcan]
    exact hmul.trans_eq hrew
  have h1e_nn : 0 ≤ 1 - Real.exp (-p.mu * (t : ℝ)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hp.mu_nonneg, t.coe_nonneg]))
  have hbound2 : ∫ ω, totalPop (X t ω) ∂P ≤
      max (∫ ω, totalPop (X₀ ω) ∂P) (p.Lambda / p.mu) := by
    calc ∫ ω, totalPop (X t ω) ∂P
        ≤ (∫ ω, totalPop (X₀ ω) ∂P) * Real.exp (-p.mu * (t : ℝ)) +
            (p.Lambda / p.mu) * (1 - Real.exp (-p.mu * (t : ℝ))) := hbound1
      _ ≤ max (∫ ω, totalPop (X₀ ω) ∂P) (p.Lambda / p.mu) * Real.exp (-p.mu * (t : ℝ)) +
            max (∫ ω, totalPop (X₀ ω) ∂P) (p.Lambda / p.mu) * (1 - Real.exp (-p.mu * (t : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) h1e_nn)
      _ = max (∫ ω, totalPop (X₀ ω) ∂P) (p.Lambda / p.mu) := by ring
  exact ⟨hN_int, hbound1, hbound2⟩

/-- Uniform upper bound $\sup_{t \ge 0} \mathbb{E}[N_t] \le \max\{\mathbb{E}[N_0], \Lambda/\mu\}$
(`main.tex:357-359`). -/
theorem sup_integral_totalPop_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates} (hp : NonnegRates p) (hmu : 0 < p.mu)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX : IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X)
    (hX_orth : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6))
    (hN₀_int : Integrable (fun ω ↦ totalPop (X₀ ω)) P) :
    BddAbove (range fun t : ℝ≥0 ↦ ∫ ω, totalPop (X t ω) ∂P) ∧
      (⨆ t : ℝ≥0, ∫ ω, totalPop (X t ω) ∂P) ≤
        max (∫ ω, totalPop (X₀ ω) ∂P) (p.Lambda / p.mu) := by
  have hle : ∀ t : ℝ≥0, ∫ ω, totalPop (X t ω) ∂P ≤
      max (∫ ω, totalPop (X₀ ω) ∂P) (p.Lambda / p.mu) :=
    fun t ↦ (integral_totalPop_le_of_isStrongSDESolution hcB hp hmu hX hX_orth hN₀_int t).2.2
  exact ⟨⟨_, by rintro _ ⟨t, rfl⟩; exact hle t⟩, ciSup_le hle⟩

/-! ## Environmental Pathogen Expectation Bounds (`main.tex:361-374`) -/

/-- **Environmental load integrability and variation-of-constants bound** (`main.tex:361-374`):
for any nonnegative strong solution `X` with integrable initial $N_0$ and $B_0$, $B_t$ is
$P$-integrable for all $t \ge 0$ and satisfies
$$\mathbb{E}[B_t] \le \mathbb{E}[B_0] e^{-\varepsilon t} +
\frac{\omega_{\max}\sup_{s\ge 0}\mathbb{E}[N_s]}{\varepsilon}(1 - e^{-\varepsilon t})
\le \max\Bigl\{\mathbb{E}[B_0],\,
\frac{\omega_{\max}\sup_{s\ge 0}\mathbb{E}[N_s]}{\varepsilon}\Bigr\}.$$ -/
theorem integral_envLoad_le_of_isStrongSDESolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates} (hp : NonnegRates p) (hmu : 0 < p.mu) (heps : 0 < p.epsilon)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX : IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X)
    (hX_orth : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6))
    (hN₀_int : Integrable (fun ω ↦ totalPop (X₀ ω)) P)
    (hB₀_int : Integrable (fun ω ↦ X₀ ω idxB) P)
    (t : ℝ≥0) :
    Integrable (fun ω ↦ X t ω idxB) P ∧
      ∫ ω, X t ω idxB ∂P ≤
        (∫ ω, X₀ ω idxB ∂P) * Real.exp (-p.epsilon * (t : ℝ)) +
          (max p.omegaS p.omegaA *
            (⨆ s : ℝ≥0, ∫ ω, totalPop (X s ω) ∂P) / p.epsilon) *
            (1 - Real.exp (-p.epsilon * (t : ℝ))) ∧
      ∫ ω, X t ω idxB ∂P ≤
        max (∫ ω, X₀ ω idxB ∂P)
          (max p.omegaS p.omegaA * (⨆ s : ℝ≥0, ∫ ω, totalPop (X s ω) ∂P) / p.epsilon) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  obtain ⟨X', hX'_ad, hX'_cont, hX'X, hX'_sol⟩ :=
    hX.exists_continuous_ambientNullAugmentation hcB fun k ↦ (continuous_sdeDiff p k).measurable
  have hX'_orth : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, X' s ω ∈ ODE.nonnegOrthant (Fin 6) :=
    hX_orth.mono (fun ω ho s ↦ ho s) |>.mp (hX'X.mono fun ω he ho s ↦ (he s).symm ▸ ho s)
  have hX'_0 : X' 0 =ᵐ[P] X₀ := hX'_sol.zero_ae_eq hcB
  have hExpB :=
    (isFilteredMultiItoProcess_coord hcB hX (measurable_odeDrift p) idxB).exp_mul p.epsilon
  let Z' : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.exp (p.epsilon * (s : ℝ)) * X' s ω idxB
  let Z'₀ : Ω → ℝ := fun ω ↦ X' 0 ω idxB
  let a'_B : ℝ≥0 → EuclideanSpace ℝ (Fin 6) → ℝ := fun s x ↦
    Real.exp (p.epsilon * (s : ℝ)) * (p.omegaS * x idxIs + p.omegaA * x idxIa)
  let b'_B : Fin 5 → ℝ≥0 → EuclideanSpace ℝ (Fin 6) → ℝ := fun k s x ↦
    Real.exp (p.epsilon * (s : ℝ)) * sdeDiff p k x idxB
  have hExp_simp : ∀ (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin 6)),
      Real.exp (p.epsilon * (s : ℝ)) * (p.epsilon * x idxB + odeDrift p x idxB) = a'_B s x :=
    fun s x ↦ by dsimp [a'_B]; rw [show idxB = (5 : Fin 6) by rfl, odeDrift_apply_B]; ring
  have hb'_pred (k : Fin 5) :
      IsStronglyPredictable 𝒢 fun s ω ↦ b'_B k s (X' s ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
    have htime : Measurable fun q : ℝ≥0 × Ω ↦ Real.exp (p.epsilon * (q.1 : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
        𝒢.measurable_fst_predictable
    exact (htime.mul (((PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) idxB).measurable.comp
      (continuous_sdeDiff p k).measurable).comp
      hX'_sol.isStronglyPredictable_X.measurable)).stronglyMeasurable
  obtain ⟨hb'_loc, hZ'_eq⟩ := isMultiLocalItoProcess_to_ambientNull hB hcB hExpB hb'_pred
    (Z' := Z') (Z'₀ := Z'₀) (a' := fun s ω ↦ a'_B s (X' s ω))
    (b' := fun k s ω ↦ b'_B k s (X' s ω))
    (hX'X.mono fun ω he s ↦ by dsimp [Z']; rw [he s])
    (hX'_0.mono fun ω he ↦ by dsimp [Z'₀]; rw [he])
    (hX'X.mono fun ω he s ↦ by rw [hExp_simp, ← he s])
    (fun k ↦ hX'X.mono fun ω he s ↦ by dsimp [b'_B]; rw [← he s])
  have hcoordB_meas : Measurable fun x : EuclideanSpace ℝ (Fin 6) ↦ x idxB :=
    (EuclideanSpace.proj idxB).continuous.measurable
  have ha_meas : Measurable (Function.uncurry a'_B) := by
    have hm (j : Fin 6) : Measurable fun q : ℝ≥0 × EuclideanSpace ℝ (Fin 6) ↦ q.2 j :=
      (EuclideanSpace.proj j).continuous.measurable.comp measurable_snd
    have htime : Measurable fun q : ℝ≥0 × EuclideanSpace ℝ (Fin 6) ↦
        Real.exp (p.epsilon * (q.1 : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
        measurable_fst
    exact htime.mul ((measurable_const.mul (hm idxIs)).add (measurable_const.mul (hm idxIa)))
  have hb_meas (k : Fin 5) : Measurable (Function.uncurry (b'_B k)) :=
    ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
      measurable_fst).mul
      ((hcoordB_meas.comp (continuous_sdeDiff p k).measurable).comp measurable_snd)
  let ω_max : ℝ := max p.omegaS p.omegaA
  have hω_nn : 0 ≤ ω_max := hp.omegaS_nonneg.trans (le_max_left _ _)
  let S_N : ℝ := ⨆ s : ℝ≥0, ∫ ω, totalPop (X s ω) ∂P
  have hbdd_N := (sup_integral_totalPop_le hcB hp hmu hX hX_orth hN₀_int).1
  have hSN_nn : 0 ≤ S_N := by
    refine le_trans ?_ (le_ciSup hbdd_N (0 : ℝ≥0))
    exact integral_nonneg_of_ae (hX_orth.mono fun ω ho ↦ totalPop_nonneg (ho 0))
  let M_exp : ℝ := (∫ ω, X₀ ω idxB ∂P) +
    ω_max * S_N * (Real.exp (p.epsilon * (t : ℝ)) - 1) / p.epsilon
  have hB₀_ae : ∀ᵐ ω ∂P, 0 ≤ X₀ ω idxB := by
    filter_upwards [hX_orth, hX.zero_ae_eq hcB] with ω ho h0
    rw [← h0]; exact ODE.mem_nonnegOrthant_iff.mp (ho 0) idxB
  have hM_nn : 0 ≤ M_exp := by
    have h1 : 0 ≤ ∫ ω, X₀ ω idxB ∂P := integral_nonneg_of_ae hB₀_ae
    have h2 : 1 ≤ Real.exp (p.epsilon * (t : ℝ)) :=
      Real.one_le_exp (mul_nonneg hp.epsilon_nonneg t.coe_nonneg)
    exact add_nonneg h1 (div_nonneg (mul_nonneg (mul_nonneg hω_nn hSN_nn)
      (sub_nonneg.mpr h2)) heps.le)
  have hB_le (n : ℕ) : ∀ x : EuclideanSpace ℝ (Fin 6),
      (∀ j : Fin 6, |x j| ≤ (n : ℝ) + 1) → |x idxB| ≤ (n : ℝ) + 1 := fun x hx ↦ hx idxB
  have ha_le (n : ℕ) : ∀ s ≤ t, ∀ x : EuclideanSpace ℝ (Fin 6),
      (∀ j : Fin 6, |x j| ≤ (n : ℝ) + 1) →
      |a'_B s x| ≤ Real.exp (p.epsilon * (t : ℝ)) * ((p.omegaS + p.omegaA) * ((n : ℝ) + 1)) :=
    fun s hs x hx ↦ by
      dsimp only [a'_B]
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      have hexp : Real.exp (p.epsilon * (s : ℝ)) ≤ Real.exp (p.epsilon * (t : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) hp.epsilon_nonneg)
      have hadd : |p.omegaS * x idxIs + p.omegaA * x idxIa| ≤
          (p.omegaS + p.omegaA) * ((n : ℝ) + 1) := by
        calc |p.omegaS * x idxIs + p.omegaA * x idxIa|
            ≤ |p.omegaS * x idxIs| + |p.omegaA * x idxIa| := abs_add_le _ _
          _ = p.omegaS * |x idxIs| + p.omegaA * |x idxIa| := by
              rw [abs_mul, abs_of_nonneg hp.omegaS_nonneg, abs_mul,
                abs_of_nonneg hp.omegaA_nonneg]
          _ ≤ p.omegaS * ((n : ℝ) + 1) + p.omegaA * ((n : ℝ) + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left (hx idxIs) hp.omegaS_nonneg)
                (mul_le_mul_of_nonneg_left (hx idxIa) hp.omegaA_nonneg)
          _ = (p.omegaS + p.omegaA) * ((n : ℝ) + 1) := by ring
      exact mul_le_mul hexp hadd (abs_nonneg _) (Real.exp_nonneg _)
  have hstop_bnd (n : ℕ) :
      ∫ ω in {ω | ‖X' 0 ω‖ ≤ (n : ℝ)},
        stoppedProcess Z' (hittingAfter X'
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0) t ω ∂P ≤ M_exp := by
    let A : Set Ω := {ω | ‖X' 0 ω‖ ≤ (n : ℝ)}
    let τ := hittingAfter X' (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0
    have hτ_stop : IsStoppingTime 𝒢 τ :=
      hX'_ad.isStoppingTime_hittingAfter_compl_of_isOpen hX'_cont Metric.isOpen_ball 0
    have hA_meas : MeasurableSet[𝒢 0] A := by
      let _ : MeasurableSpace Ω := 𝒢 0
      exact measurableSet_Iic.preimage (continuous_norm.measurable.comp (hX'_ad 0))
    have hAm : MeasurableSet A := 𝒢.le 0 A hA_meas
    have hZ'0_int : Integrable (A.indicator Z'₀) P := by
      refine hB₀_int.indicator hAm |>.congr ?_
      filter_upwards [hX'_0] with ω h0
      by_cases hωA : ω ∈ A
      · rw [indicator_of_mem hωA, indicator_of_mem hωA]; dsimp [Z'₀]; rw [h0]
      · rw [indicator_of_notMem hωA, indicator_of_notMem hωA]
    have ha_stop_int := integrable_indicator_ite_bounded (P := P) hX'_sol.isStronglyPredictable_X
      hX'_cont ha_meas (mul_nonneg (Real.exp_nonneg _) (mul_nonneg
        (add_nonneg hp.omegaS_nonneg hp.omegaA_nonneg) (by positivity)))
      n t (ha_le n) τ rfl hτ_stop rfl hAm
    have hb_stop_bi (k : Fin 5) := brownianIntegrable_indicator_ite_bounded (P := P)
      hX'_sol.isStronglyPredictable_X hX'_cont (hb_meas k)
      (fun T₀ ↦ Real.exp (p.epsilon * (T₀ : ℝ)) * (p.sigmaB * ((n : ℝ) + 1)))
      (fun T₀ ↦ mul_nonneg (Real.exp_nonneg _) (mul_nonneg hp.sigmaB_nonneg (by positivity)))
      (fun T₀ s hs x hx ↦ by
        dsimp only [b'_B]
        rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        have hsB : |sdeDiff p k x idxB| ≤ p.sigmaB * ((n : ℝ) + 1) := by
          change |sdeDiff p k x 5| ≤ p.sigmaB * ((n : ℝ) + 1)
          fin_cases k <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sdeDiff_apply, abs_zero]
          · exact mul_nonneg hp.sigmaB_nonneg (by positivity)
          · exact mul_nonneg hp.sigmaB_nonneg (by positivity)
          · exact mul_nonneg hp.sigmaB_nonneg (by positivity)
          · exact mul_nonneg hp.sigmaB_nonneg (by positivity)
          · rw [abs_mul, abs_of_nonneg hp.sigmaB_nonneg]
            exact mul_le_mul_of_nonneg_left (hx 5) hp.sigmaB_nonneg
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (NNReal.coe_le_coe.mpr hs) hp.epsilon_nonneg))
          hsB (abs_nonneg _) (Real.exp_nonneg _))
      τ rfl hτ_stop rfl hA_meas
    have hid := integral_stoppedProcess_eq_of_ambientNullAugmentation hB hcB hb'_loc hZ'_eq
      hτ_stop t hA_meas hZ'0_int ha_stop_int hb_stop_bi
    have h0_le : ∫ ω in A, Z'₀ ω ∂P ≤ ∫ ω, X₀ ω idxB ∂P := by
      have hcon : ∫ ω in A, Z'₀ ω ∂P = ∫ ω in A, X₀ ω idxB ∂P :=
        integral_congr_ae (ae_restrict_of_ae (hX'_0.mono fun ω h0 ↦ by dsimp [Z'₀]; rw [h0]))
      rw [hcon]
      exact setIntegral_le_integral hB₀_int hB₀_ae
    have hint_rhs_nn : 0 ≤ ω_max * S_N * (Real.exp (p.epsilon * (t : ℝ)) - 1) / p.epsilon :=
      div_nonneg (mul_nonneg (mul_nonneg hω_nn hSN_nn)
        (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hp.epsilon_nonneg t.coe_nonneg)))) heps.le
    have hLHS_nn : 0 ≤ ∫ ω in A, (∫ s in Ioc 0 t,
        (if (s : WithTop ℝ≥0) ≤ τ ω then a'_B s (X' s ω) else 0) ∂nnvolume) ∂P := by
      refine integral_nonneg_of_ae (ae_restrict_of_ae (hX'_orth.mono fun ω ho ↦
        integral_nonneg fun s ↦ ?_))
      split_ifs
      · exact mul_nonneg (Real.exp_nonneg _) (add_nonneg
          (mul_nonneg hp.omegaS_nonneg (ODE.mem_nonnegOrthant_iff.mp (ho s) idxIs))
          (mul_nonneg hp.omegaA_nonneg (ODE.mem_nonnegOrthant_iff.mp (ho s) idxIa)))
      · exact le_rfl
    have hdr_le : ∫ ω in A, (∫ s in Ioc 0 t,
          (if (s : WithTop ℝ≥0) ≤ τ ω then a'_B s (X' s ω) else 0) ∂nnvolume) ∂P ≤
        ω_max * S_N * (Real.exp (p.epsilon * (t : ℝ)) - 1) / p.epsilon := by
      rw [← ENNReal.ofReal_le_ofReal_iff hint_rhs_nn]
      have hLHS_int : Integrable (fun ω ↦ ∫ s in Ioc 0 t,
          (if (s : WithTop ℝ≥0) ≤ τ ω then a'_B s (X' s ω) else 0) ∂nnvolume) (P.restrict A) :=
        (integrable_indicator_iff hAm).mp ha_stop_int
      have hLHS_ae_nn : ∀ᵐ ω ∂(P.restrict A), 0 ≤ ∫ s in Ioc 0 t,
          (if (s : WithTop ℝ≥0) ≤ τ ω then a'_B s (X' s ω) else 0) ∂nnvolume :=
        ae_restrict_of_ae (hX'_orth.mono fun ω ho ↦ integral_nonneg fun s ↦ by
          split_ifs
          · exact mul_nonneg (Real.exp_nonneg _) (add_nonneg
              (mul_nonneg hp.omegaS_nonneg (ODE.mem_nonnegOrthant_iff.mp (ho s) idxIs))
              (mul_nonneg hp.omegaA_nonneg (ODE.mem_nonnegOrthant_iff.mp (ho s) idxIa)))
          · exact le_rfl)
      rw [ofReal_integral_eq_lintegral_ofReal hLHS_int hLHS_ae_nn]
      let F_ton : ℝ≥0 × Ω → ℝ≥0∞ := fun q ↦
        ENNReal.ofReal (Real.exp (p.epsilon * (q.1 : ℝ)) * ω_max * totalPop (X' q.1 q.2))
      have hF_meas : Measurable F_ton := by
        have hX'_prod : Measurable (Function.uncurry X') :=
          (hX'_sol.isStronglyPredictable_X.mono 𝒢.predictable_le_prod).measurable
        have htot_prod : Measurable fun q : ℝ≥0 × Ω ↦ totalPop (X' q.1 q.2) := by
          have heq : (fun q : ℝ≥0 × Ω ↦ totalPop (X' q.1 q.2)) =
              fun q ↦ (Function.uncurry X' q) 0 + (Function.uncurry X' q) 1 +
                (Function.uncurry X' q) 2 + (Function.uncurry X' q) 3 +
                (Function.uncurry X' q) 4 := by
            ext q; exact totalPop_apply (X' q.1 q.2)
          have hm (j : Fin 6) : Measurable fun q : ℝ≥0 × Ω ↦ (Function.uncurry X' q) j :=
            (EuclideanSpace.proj j).continuous.measurable.comp hX'_prod
          rw [heq]; exact ((((hm 0).add (hm 1)).add (hm 2)).add (hm 3)).add (hm 4)
        have htime : Measurable fun q : ℝ≥0 × Ω ↦ Real.exp (p.epsilon * (q.1 : ℝ)) :=
          (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
            measurable_fst
        exact ((htime.mul measurable_const).mul htot_prod).ennreal_ofReal
      have hω_le : ∫⁻ ω in A, ENNReal.ofReal (∫ s in Ioc 0 t,
            (if (s : WithTop ℝ≥0) ≤ τ ω then a'_B s (X' s ω) else 0) ∂nnvolume) ∂P ≤
          ∫⁻ ω, ∫⁻ s in Ioc 0 t, F_ton (s, ω) ∂nnvolume ∂P := by
        refine ((lintegral_mono_set (subset_univ A)).trans_eq (by rw [Measure.restrict_univ])).trans
          (lintegral_mono_ae ?_)
        filter_upwards [hX'_orth] with ω ho
        have hω_int : IntegrableOn (fun (s : ℝ≥0) ↦
            if (s : WithTop ℝ≥0) ≤ τ ω then a'_B s (X' s ω) else 0) (Ioc 0 t) nnvolume := by
          have hc_sp : Continuous fun s : ℝ≥0 ↦ a'_B s (X' s ω) := by
            have h2 := (PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) idxIs).comp (hX'_cont ω)
            have h3 := (PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) idxIa).comp (hX'_cont ω)
            dsimp [a'_B]; fun_prop
          have hint_a : IntegrableOn (fun s ↦ a'_B s (X' s ω)) (Ioc 0 t) nnvolume :=
            (hc_sp.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
          have ha_pred : IsStronglyPredictable 𝒢 fun s ω' ↦ a'_B s (X' s ω') := by
            let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
            exact (ha_meas.comp (𝒢.measurable_fst_predictable.prodMk
              hX'_sol.isStronglyPredictable_X.measurable)).stronglyMeasurable
          refine hint_a.norm.mono'
            (((ha_pred.ite_le hτ_stop).mono 𝒢.predictable_le_prod).measurable.comp
              (measurable_id.prodMk measurable_const)).aestronglyMeasurable
            (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; split_ifs <;> simp [abs_nonneg])
        have hω_ae_nn : ∀ᵐ (s : ℝ≥0) ∂(nnvolume.restrict (Ioc 0 t)),
            0 ≤ if (s : WithTop ℝ≥0) ≤ τ ω then a'_B s (X' s ω) else 0 :=
          .of_forall fun s ↦ by
            split_ifs
            · exact mul_nonneg (Real.exp_nonneg _) (add_nonneg
                (mul_nonneg hp.omegaS_nonneg (ODE.mem_nonnegOrthant_iff.mp (ho s) idxIs))
                (mul_nonneg hp.omegaA_nonneg (ODE.mem_nonnegOrthant_iff.mp (ho s) idxIa)))
            · exact le_rfl
        rw [ofReal_integral_eq_lintegral_ofReal hω_int hω_ae_nn]
        refine lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal ?_
        have htot_nn := totalPop_nonneg (ho s)
        split_ifs
        · dsimp only [a'_B]
          have hx0 := ODE.mem_nonnegOrthant_iff.mp (ho s) 0
          have hx1 := ODE.mem_nonnegOrthant_iff.mp (ho s) 1
          have hx2 := ODE.mem_nonnegOrthant_iff.mp (ho s) 2
          have hx3 := ODE.mem_nonnegOrthant_iff.mp (ho s) 3
          have hx4 := ODE.mem_nonnegOrthant_iff.mp (ho s) 4
          have hIsIa : p.omegaS * X' s ω idxIs + p.omegaA * X' s ω idxIa ≤
              ω_max * totalPop (X' s ω) := by
            calc p.omegaS * X' s ω idxIs + p.omegaA * X' s ω idxIa
                ≤ ω_max * X' s ω idxIs + ω_max * X' s ω idxIa :=
                  add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hx2)
                    (mul_le_mul_of_nonneg_right (le_max_right _ _) hx3)
              _ = ω_max * (X' s ω idxIs + X' s ω idxIa) := by ring
              _ ≤ ω_max * totalPop (X' s ω) := mul_le_mul_of_nonneg_left
                  (by rw [totalPop_apply]; linarith) hω_nn
          exact mul_le_mul_of_nonneg_left hIsIa (Real.exp_nonneg _) |>.trans_eq (by ring)
        · exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) hω_nn) htot_nn
      have hton : (∫⁻ ω, ∫⁻ s in Ioc 0 t, F_ton (s, ω) ∂nnvolume ∂P) =
          ∫⁻ s in Ioc 0 t, ∫⁻ ω, F_ton (s, ω) ∂P ∂nnvolume := by
        have : SFinite (nnvolume.restrict (Ioc 0 t)) := by
          have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
            ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
          exact inferInstance
        rw [← lintegral_prod_symm F_ton hF_meas.aemeasurable,
          lintegral_prod F_ton hF_meas.aemeasurable]
      have hs_bound : (∫⁻ s in Ioc 0 t, ∫⁻ ω, F_ton (s, ω) ∂P ∂nnvolume) ≤
          ENNReal.ofReal (ω_max * S_N * (Real.exp (p.epsilon * (t : ℝ)) - 1) / p.epsilon) := by
        have hslice (s : ℝ≥0) : ∫⁻ ω, F_ton (s, ω) ∂P ≤
            ENNReal.ofReal (Real.exp (p.epsilon * (s : ℝ)) * ω_max * S_N) := by
          have hN_s :=
            (integral_totalPop_le_of_isStrongSDESolution hcB hp hmu hX hX_orth hN₀_int s).1
          have hN_s' : Integrable (fun ω ↦
              Real.exp (p.epsilon * (s : ℝ)) * ω_max * totalPop (X' s ω)) P :=
            (hN_s.congr (hX'X.mono fun ω he ↦ by dsimp only; rw [he s])).const_mul _
          have h_nn : ∀ᵐ ω ∂P, 0 ≤ Real.exp (p.epsilon * (s : ℝ)) * ω_max * totalPop (X' s ω) :=
            hX'_orth.mono fun ω ho ↦ mul_nonneg (mul_nonneg (Real.exp_nonneg _) hω_nn)
              (totalPop_nonneg (ho s))
          rw [← ofReal_integral_eq_lintegral_ofReal hN_s' h_nn]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, integral_congr_ae (hX'X.mono fun ω he ↦ by rw [he s])]
          exact mul_le_mul_of_nonneg_left (le_ciSup hbdd_N s)
            (mul_nonneg (Real.exp_nonneg _) hω_nn)
        refine (setLIntegral_mono ((by fun_prop : Continuous fun s : ℝ≥0 ↦
            Real.exp (p.epsilon * (s : ℝ)) * ω_max * S_N).measurable.ennreal_ofReal)
          fun s _ ↦ hslice s).trans_eq ?_
        have hc_nn : IntegrableOn (fun s : ℝ≥0 ↦
            Real.exp (p.epsilon * (s : ℝ)) * ω_max * S_N) (Ioc 0 t) nnvolume :=
          ((by fun_prop : Continuous fun s : ℝ≥0 ↦
            Real.exp (p.epsilon * (s : ℝ)) * ω_max * S_N).continuousOn.integrableOn_compact
              isCompact_Icc).mono_set Ioc_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hc_nn (.of_forall fun s ↦
          mul_nonneg (mul_nonneg (Real.exp_nonneg _) hω_nn) hSN_nn)]
        congr 1
        have heq_int : (∫ s in Ioc 0 t, Real.exp (p.epsilon * (s : ℝ)) * ω_max * S_N ∂nnvolume) =
            (∫ r in (0 : ℝ)..(t : ℝ), Real.exp (p.epsilon * r)) * (ω_max * S_N) := by
          rw [intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_timeMeasure t,
            integral_map measurable_coe_nnreal_real.aemeasurable
              (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (p.epsilon * r)).aestronglyMeasurable,
            timeMeasure_def, ← nnvolume_def, ← integral_mul_const]
          congr 1; ext s; ring
        rw [heq_int, TauCeti.integral_exp_mul heps.ne', mul_zero, Real.exp_zero]
        ring
      exact hω_le.trans (hton.symm ▸ hs_bound)
    linarith
  have hZ'_nn : ∀ᵐ ω ∂P, 0 ≤ Z' t ω := hX'_orth.mono fun ω ho ↦
    mul_nonneg (Real.exp_nonneg _) (ODE.mem_nonnegOrthant_iff.mp (ho t) idxB)
  have hZ'_sm : StronglyMeasurable (Z' t) :=
    stronglyMeasurable_const.mul
      (hcoordB_meas.comp ((hX'_sol.isStronglyPredictable_X.stronglyAdapted t).mono
        (𝒢.le t)).measurable).stronglyMeasurable
  have hZ'_sp_nn (n : ℕ) : ∀ᵐ ω ∂P,
      0 ≤ stoppedProcess Z' (hittingAfter X'
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0) t ω :=
    hX'_orth.mono fun ω ho ↦ by
      by_cases hle : (t : WithTop ℝ≥0) ≤ hittingAfter X'
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0 ω
      · rw [stoppedProcess_eq_of_le hle]
        exact mul_nonneg (Real.exp_nonneg _) (ODE.mem_nonnegOrthant_iff.mp (ho t) idxB)
      · rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
        exact mul_nonneg (Real.exp_nonneg _) (ODE.mem_nonnegOrthant_iff.mp (ho _) idxB)
  have hZ'_sp_int (n : ℕ) : Integrable ({ω | ‖X' 0 ω‖ ≤ (n : ℝ)}.indicator
      (stoppedProcess Z' (hittingAfter X'
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0) t)) P := by
    let τ := hittingAfter X' (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) ((n : ℝ) + 1))ᶜ 0
    have hτ_stop : IsStoppingTime 𝒢 τ :=
      hX'_ad.isStoppingTime_hittingAfter_compl_of_isOpen hX'_cont Metric.isOpen_ball 0
    have hAm : MeasurableSet {ω | ‖X' 0 ω‖ ≤ (n : ℝ)} := by
      let _ : MeasurableSpace Ω := 𝒢 0
      exact 𝒢.le 0 _ (measurableSet_Iic.preimage (continuous_norm.measurable.comp (hX'_ad 0)))
    exact integrable_indicator_stopped_exp_mul (P := P) hX'_sol.isStronglyPredictable_X hX'_cont
      hcoordB_meas (hB_le n) (by positivity) hp.epsilon_nonneg τ rfl hτ_stop rfl hAm t
  have hAm_all (n : ℕ) : MeasurableSet {ω | ‖X' 0 ω‖ ≤ (n : ℝ)} := by
    let _ : MeasurableSpace Ω := 𝒢 0
    exact 𝒢.le 0 _ (measurableSet_Iic.preimage (continuous_norm.measurable.comp (hX'_ad 0)))
  obtain ⟨hZ'_int, hZ'_le⟩ := fatou_of_stopped_bound hX'_cont hZ'_nn hZ'_sm hZ'_sp_nn hZ'_sp_int
    hM_nn hstop_bnd hAm_all
  have hB_int' : Integrable (fun ω ↦ X' t ω idxB) P := by
    have heq : (fun ω ↦ X' t ω idxB) = fun ω ↦ Real.exp (-p.epsilon * (t : ℝ)) * Z' t ω := by
      ext ω; dsimp [Z']; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [heq]; exact hZ'_int.const_mul _
  have hB_int : Integrable (fun ω ↦ X t ω idxB) P :=
    hB_int'.congr (hX'X.mono fun ω he ↦ by dsimp only; rw [he t])
  have hB_exp_eq : ∫ ω, X t ω idxB ∂P = Real.exp (-p.epsilon * (t : ℝ)) * ∫ ω, Z' t ω ∂P := by
    rw [integral_congr_ae (hX'X.mono fun ω he ↦ by rw [← he t]), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp [Z']; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  have hbound1 : ∫ ω, X t ω idxB ∂P ≤
      (∫ ω, X₀ ω idxB ∂P) * Real.exp (-p.epsilon * (t : ℝ)) +
        (ω_max * S_N / p.epsilon) * (1 - Real.exp (-p.epsilon * (t : ℝ))) := by
    rw [hB_exp_eq]
    have hmul := mul_le_mul_of_nonneg_left hZ'_le (Real.exp_nonneg (-p.epsilon * (t : ℝ)))
    have hrew : Real.exp (-p.epsilon * (t : ℝ)) * M_exp =
        (∫ ω, X₀ ω idxB ∂P) * Real.exp (-p.epsilon * (t : ℝ)) +
          (ω_max * S_N / p.epsilon) * (1 - Real.exp (-p.epsilon * (t : ℝ))) := by
      dsimp only [M_exp]
      have hcan : Real.exp (-p.epsilon * (t : ℝ)) * Real.exp (p.epsilon * (t : ℝ)) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      calc Real.exp (-p.epsilon * (t : ℝ)) * ((∫ ω, X₀ ω idxB ∂P) +
              ω_max * S_N * (Real.exp (p.epsilon * (t : ℝ)) - 1) / p.epsilon)
          = (∫ ω, X₀ ω idxB ∂P) * Real.exp (-p.epsilon * (t : ℝ)) +
              (ω_max * S_N / p.epsilon) *
                (Real.exp (-p.epsilon * (t : ℝ)) * Real.exp (p.epsilon * (t : ℝ)) -
                  Real.exp (-p.epsilon * (t : ℝ))) := by ring
        _ = (∫ ω, X₀ ω idxB ∂P) * Real.exp (-p.epsilon * (t : ℝ)) +
              (ω_max * S_N / p.epsilon) * (1 - Real.exp (-p.epsilon * (t : ℝ))) := by
            rw [hcan]
    exact hmul.trans_eq hrew
  have h1e_nn : 0 ≤ 1 - Real.exp (-p.epsilon * (t : ℝ)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hp.epsilon_nonneg, t.coe_nonneg]))
  have hbound2 : ∫ ω, X t ω idxB ∂P ≤ max (∫ ω, X₀ ω idxB ∂P) (ω_max * S_N / p.epsilon) := by
    calc ∫ ω, X t ω idxB ∂P
        ≤ (∫ ω, X₀ ω idxB ∂P) * Real.exp (-p.epsilon * (t : ℝ)) +
            (ω_max * S_N / p.epsilon) * (1 - Real.exp (-p.epsilon * (t : ℝ))) := hbound1
      _ ≤ max (∫ ω, X₀ ω idxB ∂P) (ω_max * S_N / p.epsilon) * Real.exp (-p.epsilon * (t : ℝ)) +
            max (∫ ω, X₀ ω idxB ∂P) (ω_max * S_N / p.epsilon) *
              (1 - Real.exp (-p.epsilon * (t : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) h1e_nn)
      _ = max (∫ ω, X₀ ω idxB ∂P) (ω_max * S_N / p.epsilon) := by ring
  exact ⟨hB_int, hbound1, hbound2⟩

/-- Uniform upper bound $\sup_{t \ge 0} \mathbb{E}[B_t] < \infty$ (`main.tex:373`). -/
theorem sup_integral_envLoad_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates} (hp : NonnegRates p) (hmu : 0 < p.mu) (heps : 0 < p.epsilon)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX : IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X)
    (hX_orth : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6))
    (hN₀_int : Integrable (fun ω ↦ totalPop (X₀ ω)) P)
    (hB₀_int : Integrable (fun ω ↦ X₀ ω idxB) P) :
    BddAbove (range fun t : ℝ≥0 ↦ ∫ ω, X t ω idxB ∂P) ∧
      (⨆ t : ℝ≥0, ∫ ω, X t ω idxB ∂P) ≤
        max (∫ ω, X₀ ω idxB ∂P)
          (max p.omegaS p.omegaA * (⨆ s : ℝ≥0, ∫ ω, totalPop (X s ω) ∂P) / p.epsilon) := by
  have hle : ∀ t : ℝ≥0, ∫ ω, X t ω idxB ∂P ≤
      max (∫ ω, X₀ ω idxB ∂P)
        (max p.omegaS p.omegaA * (⨆ s : ℝ≥0, ∫ ω, totalPop (X s ω) ∂P) / p.epsilon) :=
    fun t ↦ (integral_envLoad_le_of_isStrongSDESolution hcB hp hmu heps hX hX_orth hN₀_int
      hB₀_int t).2.2
  exact ⟨⟨_, by rintro _ ⟨t, rfl⟩; exact hle t⟩, ciSup_le hle⟩

/-! ## Componentwise $L^1$, Norm, Tail Bounds, and Joint Well-Posedness Witnesses -/

/-- **Uniform Euclidean norm and compartmentwise first-moment boundedness** (`main.tex:295, 375`):
every compartment `X t · i` and the full state vector `X t` are $P$-integrable for all $t \ge 0$
with a uniform-in-time upper bound `M ≥ 0` on $\mathbb{E}[\|X_t\|]$. -/
theorem integral_norm_le_of_isStrongSDESolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates} (hp : NonnegRates p) (hmu : 0 < p.mu) (heps : 0 < p.epsilon)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX : IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X)
    (hX_orth : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6))
    (hN₀_int : Integrable (fun ω ↦ totalPop (X₀ ω)) P)
    (hB₀_int : Integrable (fun ω ↦ X₀ ω idxB) P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ≥0,
      Integrable (X t) P ∧ (∀ i : Fin 6, Integrable (fun ω ↦ X t ω i) P) ∧
      ∫ ω, ‖X t ω‖ ∂P ≤ M := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let M_N : ℝ := max (∫ ω, totalPop (X₀ ω) ∂P) (p.Lambda / p.mu)
  let M_B : ℝ := max (∫ ω, X₀ ω idxB ∂P)
    (max p.omegaS p.omegaA * (⨆ s : ℝ≥0, ∫ ω, totalPop (X s ω) ∂P) / p.epsilon)
  have hMN_nn : 0 ≤ M_N := (div_nonneg hp.Lambda_nonneg hmu.le).trans (le_max_right _ _)
  have hB₀_nn : 0 ≤ ∫ ω, X₀ ω idxB ∂P := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hX_orth, hX.zero_ae_eq hcB] with ω ho h0
    rw [← h0]; exact ODE.mem_nonnegOrthant_iff.mp (ho 0) idxB
  have hMB_nn : 0 ≤ M_B := hB₀_nn.trans (le_max_left _ _)
  refine ⟨M_N + M_B, add_nonneg hMN_nn hMB_nn, fun t ↦ ?_⟩
  obtain ⟨hNt, -, hNt_le⟩ :=
    integral_totalPop_le_of_isStrongSDESolution hcB hp hmu hX hX_orth hN₀_int t
  obtain ⟨hBt, -, hBt_le⟩ :=
    integral_envLoad_le_of_isStrongSDESolution hcB hp hmu heps hX hX_orth hN₀_int hB₀_int t
  have hXt_aestr : AEStronglyMeasurable (X t) P :=
    (((hX.isStronglyPredictable_X).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
  have hXt_int : Integrable (X t) P :=
    (hNt.add hBt).mono' hXt_aestr (hX_orth.mono fun ω ho ↦ by
      dsimp only [Pi.add_apply]; rw [show idxB = (5 : Fin 6) by rfl]
      exact norm_le_totalPop_add_env (ho t))
  have hcoord (i : Fin 6) : Integrable (fun ω ↦ X t ω i) P :=
    hXt_int.norm.mono'
      ((PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) i).comp_aestronglyMeasurable hXt_aestr)
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X t ω) i)
  have hnorm_le : ∫ ω, ‖X t ω‖ ∂P ≤ M_N + M_B := by
    have hsum : ∫ ω, ((fun ω ↦ totalPop (X t ω)) + fun ω ↦ X t ω idxB) ω ∂P =
        (∫ ω, totalPop (X t ω) ∂P) + ∫ ω, X t ω idxB ∂P := integral_add hNt hBt
    refine (integral_mono_ae hXt_int.norm (hNt.add hBt) (hX_orth.mono fun ω ho ↦
      norm_le_totalPop_add_env (ho t))).trans ?_
    linarith
  exact ⟨hXt_int, hcoord, hnorm_le⟩

/-- **Uniform-in-time Markov tail bound (stochastic boundedness in probability)**: there exists
`M ≥ 0` such that for all `t : ℝ≥0` and all radii `r > 0`,
`P.real {ω | r ≤ ‖X t ω‖} ≤ M / r`. -/
theorem measureReal_norm_ge_le_of_isStrongSDESolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates} (hp : NonnegRates p) (hmu : 0 < p.mu) (heps : 0 < p.epsilon)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX : IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X)
    (hX_orth : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6))
    (hN₀_int : Integrable (fun ω ↦ totalPop (X₀ ω)) P)
    (hB₀_int : Integrable (fun ω ↦ X₀ ω idxB) P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ≥0) {r : ℝ}, 0 < r → P.real {ω | r ≤ ‖X t ω‖} ≤ M / r := by
  obtain ⟨M, hM_nn, hM⟩ :=
    integral_norm_le_of_isStrongSDESolution hcB hp hmu heps hX hX_orth hN₀_int hB₀_int
  refine ⟨M, hM_nn, fun t {r} hr ↦ ?_⟩
  obtain ⟨hXt_int, -, hnorm_le⟩ := hM t
  have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ ↦ norm_nonneg _) hXt_int.norm r
  exact (le_div_iff₀' hr).mpr (hmark.trans hnorm_le)

/-- **Combined global well-posedness, strict positivity, and uniform first-moment boundedness**
for Eq. (3) (`main.tex:287-295, 339-375`) on an arbitrary filtered
probability space with continuous `IsFilteredIndepPreBrownian ℱ B P` and
$\mathcal{F}_0$-measurable positive integrable initial data `X₀`. -/
theorem existsUnique_bounded_isStrongSDESolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hK : 0 < p.K) (hmu : 0 < p.mu) (heps : 0 < p.epsilon)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_pos : ∀ᵐ ω ∂P, ∀ i : Fin 6, 0 < X₀ ω i)
    (hN₀_int : Integrable (fun ω ↦ totalPop (X₀ ω)) P)
    (hB₀_int : Integrable (fun ω ↦ X₀ ω idxB) P) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6),
      IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ i : Fin 6, 0 < X t ω i) ∧
      (∀ t : ℝ≥0, Integrable (X t) P ∧
        ∫ ω, totalPop (X t ω) ∂P ≤ max (∫ ω, totalPop (X₀ ω) ∂P) (p.Lambda / p.mu)) ∧
      (⨆ t : ℝ≥0, ∫ ω, X t ω idxB ∂P) ≤
        max (∫ ω, X₀ ω idxB ∂P)
          (max p.omegaS p.omegaA * (⨆ s : ℝ≥0, ∫ ω, totalPop (X s ω) ∂P) / p.epsilon) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ≥0, ∫ ω, ‖X t ω‖ ∂P ≤ M) ∧
      ∀ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6),
        IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ Y →
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω ∈ ODE.nonnegOrthant (Fin 6)) →
        Y ≡ᵐ[P] X := by
  obtain ⟨X, hX, hX_pos, huniq⟩ :=
    existsUnique_pos_isStrongSDESolution hB hcB hp hK hX₀_meas hX₀_pos
  have hX_orth : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6) :=
    hX_pos.mono fun _ h t ↦ ODE.mem_nonnegOrthant_iff.mpr fun i ↦ (h t i).le
  obtain ⟨-, hsup_B⟩ := sup_integral_envLoad_le hcB hp hmu heps hX hX_orth hN₀_int hB₀_int
  obtain ⟨M, hM_nn, hM⟩ :=
    integral_norm_le_of_isStrongSDESolution hcB hp hmu heps hX hX_orth hN₀_int hB₀_int
  refine ⟨X, hX, hX_pos, fun t ↦ ?_, hsup_B, ⟨M, hM_nn, fun t ↦ (hM t).2.2⟩, huniq⟩
  exact ⟨(hM t).1,
    (integral_totalPop_le_of_isStrongSDESolution hcB hp hmu hX hX_orth hN₀_int t).2.2⟩

/-- Concrete positive bounded strong solution witness on `baselineRates`. -/
theorem existsUnique_bounded_isStrongSDESolution_baselineRates :
    let X₀ : MultiWienerSpace (Fin 5) → EuclideanSpace ℝ (Fin 6) :=
      fun _ ↦ WithLp.toLp 2 ![2900, 10, 5, 5, 1, 100]
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin 5) → EuclideanSpace ℝ (Fin 6),
      IsStrongSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
        (odeDrift baselineRates) (sdeDiff baselineRates) X₀ X ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin 5)), ∀ t : ℝ≥0, ∀ i : Fin 6, 0 < X t ω i) ∧
      ∀ t : ℝ≥0, Integrable (X t) (multiWienerMeasure (Fin 5)) ∧
        ∫ ω, totalPop (X t ω) ∂(multiWienerMeasure (Fin 5)) ≤ 3000 := by
  intro X₀
  have hX₀_pos : ∀ᵐ _ω ∂(multiWienerMeasure (Fin 5)), ∀ i : Fin 6, 0 < X₀ _ω i :=
    .of_forall fun _ i ↦ by fin_cases i <;> norm_num [X₀]
  obtain ⟨X, hX, hXp, htb, -, -, -⟩ := existsUnique_bounded_isStrongSDESolution
    (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
    (fun k ↦ .of_forall (continuous_multiWienerCoord k))
    nonnegRates_baselineRates baselineRates_K_pos baselineRates_mu_pos
    baselineRates_epsilon_pos stronglyMeasurable_const hX₀_pos
    (integrable_const _) (integrable_const _)
  refine ⟨X, hX, hXp, fun t ↦ ⟨(htb t).1, ?_⟩⟩
  have h0 : ∫ _ω, totalPop (X₀ _ω) ∂(multiWienerMeasure (Fin 5)) = 2921 := by
    simp only [X₀, totalPop_apply]; norm_num
  refine (htb t).2.trans (max_le ?_ ?_)
  · rw [h0]; norm_num
  · rw [baselineRates_Lambda, baselineRates_mu]; norm_num

/-- Concrete positive bounded strong solution witness on `endemicRates`. -/
theorem existsUnique_bounded_isStrongSDESolution_endemicRates :
    let X₀ : MultiWienerSpace (Fin 5) → EuclideanSpace ℝ (Fin 6) :=
      fun _ ↦ WithLp.toLp 2 ![2900, 10, 5, 5, 1, 100]
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin 5) → EuclideanSpace ℝ (Fin 6),
      IsStrongSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
        (odeDrift endemicRates) (sdeDiff endemicRates) X₀ X ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin 5)), ∀ t : ℝ≥0, ∀ i : Fin 6, 0 < X t ω i) ∧
      ∀ t : ℝ≥0, Integrable (X t) (multiWienerMeasure (Fin 5)) ∧
        ∫ ω, totalPop (X t ω) ∂(multiWienerMeasure (Fin 5)) ≤ 3000 := by
  intro X₀
  have hX₀_pos : ∀ᵐ _ω ∂(multiWienerMeasure (Fin 5)), ∀ i : Fin 6, 0 < X₀ _ω i :=
    .of_forall fun _ i ↦ by fin_cases i <;> norm_num [X₀]
  obtain ⟨X, hX, hXp, htb, -, -, -⟩ := existsUnique_bounded_isStrongSDESolution
    (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
    (fun k ↦ .of_forall (continuous_multiWienerCoord k))
    nonnegRates_endemicRates endemicRates_K_pos endemicRates_mu_pos
    endemicRates_epsilon_pos stronglyMeasurable_const hX₀_pos
    (integrable_const _) (integrable_const _)
  refine ⟨X, hX, hXp, fun t ↦ ⟨(htb t).1, ?_⟩⟩
  have h0 : ∫ _ω, totalPop (X₀ _ω) ∂(multiWienerMeasure (Fin 5)) = 2921 := by
    simp only [X₀, totalPop_apply]; norm_num
  refine (htb t).2.trans (max_le ?_ ?_)
  · rw [h0]; norm_num
  · rw [endemicRates_Lambda, endemicRates_mu]; norm_num

end Papers.arxiv_2512_15118

end
end
