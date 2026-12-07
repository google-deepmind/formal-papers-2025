module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Li, Chen Fei, Weiyin Fei, "Research on
   Optimal Control Problem Based on Reinforcement Learning under Knightian Uncertainty",
   arXiv:2506.13207v2, https://arxiv.org/abs/2506.13207v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13207.DiscountedGIto
public import Papers.arxiv_2506_13207.LQAlgebra

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Admissible LQ Controls, Value Functionals, and Asymptotic Transversality

This module defines the infinite-horizon admissible control classes $\mathcal{A}^{\mathrm{ne}}(x)$
and $\mathcal{A}(x)$, discounted lower-expectation objectives, and value functionals for the
non-exploratory and entropy-regularized exploratory linear-quadratic (LQ) control problems under
Knightian uncertainty in `arXiv:2506.13207v2`, proved under standard Lean axioms:

1. **Exponential time integration and asymptotic transversality**:
   `integrable_exp_neg_mul_nnvolume`, `integral_exp_neg_mul_nnvolume`,
   `integrable_exp_neg_mul_prod_nnvolume`, `abs_integral_le_sqrt_integral_sq`, and
   `TransversalityCondition` (formulated via `ENNReal.ofReal` to guard against totalized-real
   `liminf` artifacts) together with subsequence extraction and indistinguishability transfer.
2. **Open-loop admissible control sets and value functionals**:
   `nonExploratoryDriftCoeff`, `nonExploratoryVolCoeff`, `nonExploratoryState`,
   `exploratoryDriftCoeff`, `exploratoryVolCoeff`, `exploratoryState`,
   `IsAdmissibleNonExploratoryLQControl`, `nonExploratoryLQObjective`, `nonExploratoryLQValue`,
   `IsAdmissibleExploratoryLQControl`, `exploratoryLQObjective`, `exploratoryLQValue`, strong
   well-posedness, and signed scenario-integrability.

## Source correspondence

Formalizes Section II-B and Section IV (`\label{eq:14}`–`\label{eq:15}`,
admissibility conditions `(i)`–`(v)`) of `document.tex`
(`arXiv:2506.13207v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2506_13207

/-! ### 1. Exponential time-measure helpers, Cauchy-Schwarz, and `TransversalityCondition` -/

section HelpersAndTransversality

private lemma sigmaFinite_nnvolume_lqa : SigmaFinite nnvolume :=
  ⟨⟨⟨fun n : ℕ ↦ Set.Iic (n : ℝ≥0), fun _ ↦ trivial, fun n ↦ by
    have heq : Set.Iic (n : ℝ≥0) = Set.Icc 0 (n : ℝ≥0) := by ext s; simp
    rw [heq]; exact isCompact_Icc.measure_lt_top,
    by ext s; simp [exists_nat_ge]⟩⟩⟩

private lemma volume_Ici_eq_Ioi_zero :
    (volume : Measure ℝ).restrict (Set.Ici 0) = (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  refine Measure.restrict_congr_set (MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩)
  · have hsub : Set.Ici (0 : ℝ) \ Set.Ioi (0 : ℝ) ⊆ {0} := fun x ⟨hx1, hx2⟩ ↦
      le_antisymm (not_lt.mp hx2) hx1
    exact measure_mono_null hsub Real.volume_singleton
  · have hem : Set.Ioi (0 : ℝ) \ Set.Ici (0 : ℝ) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨hx, hnot⟩ ↦ hnot hx.le
    rw [hem, measure_empty]

/-- Integrability of `s ↦ Real.exp (-ρ * (s : ℝ))` on `ℝ≥0` under `nnvolume` when `0 < ρ`. -/
theorem integrable_exp_neg_mul_nnvolume {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ))) nnvolume := by
  have hexp : Integrable (fun t : ℝ ↦ Real.exp (-ρ * t)) (volume.restrict (Set.Ici 0)) := by
    rw [volume_Ici_eq_Ioi_zero]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hρ) 0
  rw [← TauCeti.map_coe_nnvolume] at hexp
  exact NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mp hexp

/-- Exact discounted time integral `∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) ∂nnvolume = 1 / ρ`
when `0 < ρ`. -/
theorem integral_exp_neg_mul_nnvolume {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) ∂nnvolume = 1 / ρ := by
  have hint : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-ρ * t) = -Real.exp (-ρ * 0) / (-ρ) :=
    integral_exp_mul_Ioi (neg_lt_zero.mpr hρ) 0
  have heval : -Real.exp (-ρ * 0) / (-ρ) = 1 / ρ := by
    rw [mul_zero, Real.exp_zero]; field_simp [hρ.ne']
  have hmap : ∫ t, Real.exp (-ρ * t) ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) =
      ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) ∂nnvolume :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
      (g := fun t : ℝ ↦ Real.exp (-ρ * t))
  rw [TauCeti.map_coe_nnvolume, volume_Ici_eq_Ioi_zero, hint, heval] at hmap
  exact hmap.symm

/-- Joint `(t, ω)` integrability of `(t, ω) ↦ Real.exp (-ρ * (t : ℝ))` on
`nnvolume.prod stdWienerInfinitePi` when `0 < ρ`. -/
theorem integrable_exp_neg_mul_prod_nnvolume {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)))
      (nnvolume.prod stdWienerInfinitePi) := by
  have h1 := (integrable_exp_neg_mul_nnvolume hρ).mul_prod
    (integrable_const (μ := stdWienerInfinitePi) (1 : ℝ))
  simpa only [mul_one] using h1

/-- Cauchy-Schwarz first-moment bound `|∫ ω, f ω ∂P| ≤ √(∫ ω, (f ω) ^ 2 ∂P)` for
`f ∈ L²(stdWienerInfinitePi)`. -/
theorem abs_integral_le_sqrt_integral_sq {f : SingleWienerSpace → ℝ}
    (hf : MemLp f 2 stdWienerInfinitePi) :
    |∫ ω, f ω ∂stdWienerInfinitePi| ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂stdWienerInfinitePi) := by
  let P := stdWienerInfinitePi
  have hf1 : Integrable f P := hf.integrable one_le_two
  have hsq : Integrable (fun ω ↦ (f ω) ^ 2) P := hf.integrable_sq
  have hnn : 0 ≤ ∫ ω, (f ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · have hae0 : (fun ω ↦ (f ω) ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hsq).mp h0.symm
    have hae : f =ᵐ[P] 0 := hae0.mono fun ω hω ↦ sq_eq_zero_iff.mp hω
    have hzero : ∫ ω, f ω ∂P = 0 := by simpa using integral_congr_ae hae
    rw [hzero, abs_zero, ← h0, Real.sqrt_zero]
  · set t := Real.sqrt (∫ ω, (f ω) ^ 2 ∂P)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hpos
    have hpt : ∀ ω, |f ω| ≤ (f ω) ^ 2 / (2 * t) + t / 2 := fun ω ↦ by
      have h0 : 0 ≤ (|f ω| - t) ^ 2 := sq_nonneg _
      have hexp : (|f ω| - t) ^ 2 = (f ω) ^ 2 - 2 * t * |f ω| + t ^ 2 := by
        calc (|f ω| - t) ^ 2 = |f ω| ^ 2 - 2 * t * |f ω| + t ^ 2 := by ring
          _ = (f ω) ^ 2 - 2 * t * |f ω| + t ^ 2 := by rw [sq_abs]
      have hineq : 2 * t * |f ω| ≤ (f ω) ^ 2 + t ^ 2 := by linarith
      have hdiv : |f ω| ≤ ((f ω) ^ 2 + t ^ 2) / (2 * t) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hsplit : ((f ω) ^ 2 + t ^ 2) / (2 * t) = (f ω) ^ 2 / (2 * t) + t / 2 := by
        field_simp [ht_pos.ne']
      linarith
    have hint_le : ∫ ω, |f ω| ∂P ≤ ∫ ω, ((f ω) ^ 2 / (2 * t) + t / 2) ∂P :=
      integral_mono hf1.abs ((hsq.div_const (2 * t)).add (integrable_const (t / 2))) hpt
    have heval : ∫ ω, ((f ω) ^ 2 / (2 * t) + t / 2) ∂P =
        (∫ ω, (f ω) ^ 2 ∂P) / (2 * t) + t / 2 := by
      rw [integral_add (hsq.div_const (2 * t)) (integrable_const (t / 2)), integral_div]
      simp [P]
    have ht2 : ∫ ω, (f ω) ^ 2 ∂P = t ^ 2 := (Real.sq_sqrt hpos.le).symm
    have heq : (∫ ω, (f ω) ^ 2 ∂P) / (2 * t) + t / 2 = t := by
      rw [ht2]; field_simp [ht_pos.ne']; ring
    exact abs_integral_le_integral_abs.trans (hint_le.trans (heval.trans heq).le)

/-- Discounted asymptotic transversality condition
`\liminf_{T \to \infty} e^{-\rho T} \hat{\mathbb{E}}[X_T^2] = 0` stated in `ℝ≥0∞` via
`ENNReal.ofReal` together with scenario-integrability of `X_T^2` at every horizon `T : ℝ≥0`. -/
def TransversalityCondition (σLow σHigh ρ : ℝ)
    (X : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ) : Prop :=
  (∀ T : ℝ≥0, IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2)) ∧
    Filter.liminf (fun T : ℝ≥0 ↦
      ENNReal.ofReal (Real.exp (-ρ * (T : ℝ)) *
        gUpperExp σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2))) Filter.atTop = 0

/-- Definitional unfolding of `TransversalityCondition`. -/
theorem transversalityCondition_def (σLow σHigh ρ : ℝ)
    (X : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ) :
    TransversalityCondition σLow σHigh ρ X =
      ((∀ T : ℝ≥0, IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2)) ∧
        Filter.liminf (fun T : ℝ≥0 ↦
          ENNReal.ofReal (Real.exp (-ρ * (T : ℝ)) *
            gUpperExp σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2))) Filter.atTop = 0) := by rfl

@[simp, grind =]
theorem transversalityCondition_iff {σLow σHigh ρ : ℝ}
    {X : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ} :
    TransversalityCondition σLow σHigh ρ X ↔
      (∀ T : ℝ≥0, IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2)) ∧
        Filter.liminf (fun T : ℝ≥0 ↦
          ENNReal.ofReal (Real.exp (-ρ * (T : ℝ)) *
            gUpperExp σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2))) Filter.atTop = 0 := by rfl

/-- Frequent-smallness characterization of `TransversalityCondition`. -/
theorem transversalityCondition_iff_frequently_lt {σLow σHigh ρ : ℝ}
    {X : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ} :
    TransversalityCondition σLow σHigh ρ X ↔
      (∀ T : ℝ≥0, IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ᶠ T : ℝ≥0 in Filter.atTop,
          Real.exp (-ρ * (T : ℝ)) * gUpperExp σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2) < ε := by
  let u : ℝ≥0 → ℝ := fun T ↦
    Real.exp (-ρ * (T : ℝ)) * gUpperExp σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2)
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hlim ε hε
    rw [Filter.frequently_atTop]
    intro T₀
    by_contra hnone
    push Not at hnone
    have hev : ∀ᶠ T in Filter.atTop, ENNReal.ofReal ε ≤ ENNReal.ofReal (u T) :=
      Filter.eventually_atTop.mpr ⟨T₀, fun T hT ↦ ENNReal.ofReal_le_ofReal (hnone T hT)⟩
    have hle : ENNReal.ofReal ε ≤ Filter.liminf (fun T ↦ ENNReal.ofReal (u T)) Filter.atTop :=
      Filter.le_liminf_of_le (by isBoundedDefault) hev
    rw [hlim] at hle
    exact (ENNReal.ofReal_pos.mpr hε).not_ge hle
  · intro hfreq
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hfreq' : ∃ᶠ T in Filter.atTop, ENNReal.ofReal (u T) ≤ (ε : ℝ≥0∞) :=
      (hfreq (ε : ℝ) (NNReal.coe_pos.mpr hε)).mono fun T hT ↦ by
        exact (ENNReal.ofReal_le_ofReal hT.le).trans_eq ENNReal.ofReal_coe_nnreal
    exact Filter.liminf_le_of_frequently_le' hfreq'

/-- Full convergence `e^{-ρ T} gUpperExp ... [(X_T)^2] → 0` implies `TransversalityCondition`. -/
theorem TransversalityCondition.of_tendsto_zero {σLow σHigh ρ : ℝ}
    {X : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ}
    (hsi : ∀ T : ℝ≥0, IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2))
    (htend : Tendsto (fun T : ℝ≥0 ↦ Real.exp (-ρ * (T : ℝ)) *
      gUpperExp σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2)) Filter.atTop (𝓝 0)) :
    TransversalityCondition σLow σHigh ρ X := by
  refine transversalityCondition_iff_frequently_lt.mpr ⟨hsi, fun ε hε ↦ ?_⟩
  exact ((htend.eventually (Iio_mem_nhds hε)).frequently)

/-- Extraction of a diverging horizon sequence `T_n → ∞` along which a single admissible
scenario's discounted second moment converges to `0` from `TransversalityCondition`. -/
theorem TransversalityCondition.exists_seq_tendsto_zero {σLow σHigh ρ : ℝ}
    {X : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ}
    (htrans : TransversalityCondition σLow σHigh ρ X)
    {ϑ₀ : VolatilityProcess} (hϑ₀ : IsAdmissibleVolatility σLow σHigh ϑ₀) :
    ∃ T : ℕ → ℝ≥0, Tendsto T atTop atTop ∧
      Tendsto (fun n : ℕ ↦ Real.exp (-ρ * (T n : ℝ)) *
        ∫ ω, (X ϑ₀ (T n) ω) ^ 2 ∂stdWienerInfinitePi) atTop (𝓝 0) := by
  obtain ⟨hsi, hfreq⟩ := transversalityCondition_iff_frequently_lt.mp htrans
  have hex (n : ℕ) : ∃ T : ℝ≥0, (n : ℝ≥0) ≤ T ∧
      Real.exp (-ρ * (T : ℝ)) * gUpperExp σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2) <
        1 / ((n : ℝ) + 1) :=
    Filter.frequently_atTop.mp (hfreq (1 / ((n : ℝ) + 1)) (by positivity)) (n : ℝ≥0)
  choose T hTn hTu using hex
  refine ⟨T, tendsto_atTop_atTop.mpr fun b ↦ ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge b
    exact ⟨N, fun n hn ↦ hN.trans ((Nat.cast_le.mpr hn).trans (hTn n))⟩
  · refine squeeze_zero (fun n ↦ mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun _ ↦ sq_nonneg _)) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat)
    have hle : ∫ ω, (X ϑ₀ (T n) ω) ^ 2 ∂stdWienerInfinitePi ≤
        gUpperExp σLow σHigh (fun ϑ ω ↦ (X ϑ (T n) ω) ^ 2) :=
      le_gUpperExp_of_isAdmissibleVolatility hϑ₀ (isScenarioIntegrable_iff.mp (hsi (T n))).2.2
    exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans (hTu n).le

/-- Transfer of `TransversalityCondition` across `stdWienerInfinitePi`-indistinguishable
scenario-indexed processes. -/
theorem transversalityCondition_congr_indist {σLow σHigh ρ : ℝ}
    {X Y : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ}
    (hind : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ → Y ϑ ≡ᵐ[stdWienerInfinitePi] X ϑ)
    (hX : TransversalityCondition σLow σHigh ρ X) :
    TransversalityCondition σLow σHigh ρ Y := by
  obtain ⟨hsi, hlim⟩ := transversalityCondition_iff.mp hX
  have hae (T : ℝ≥0) (ϑ : VolatilityProcess) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      (fun ω ↦ (Y ϑ T ω) ^ 2) =ᵐ[stdWienerInfinitePi] fun ω ↦ (X ϑ T ω) ^ 2 :=
    (hind ϑ hϑ).mono fun ω hω ↦ by dsimp only; rw [hω T]
  have hsiY (T : ℝ≥0) : IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ (Y ϑ T ω) ^ 2) := by
    obtain ⟨hint, ⟨a, ha⟩, ⟨b, hb⟩⟩ := isScenarioIntegrable_iff.mp (hsi T)
    refine isScenarioIntegrable_iff.mpr ⟨fun ϑ hϑ ↦ (hint ϑ hϑ).congr (hae T ϑ hϑ).symm,
      ⟨a, ?_⟩, ⟨b, ?_⟩⟩
    · rintro _ ⟨ϑ, hϑ, rfl⟩
      simpa only [integral_congr_ae (hae T ϑ hϑ)] using ha ⟨ϑ, hϑ, rfl⟩
    · rintro _ ⟨ϑ, hϑ, rfl⟩
      simpa only [integral_congr_ae (hae T ϑ hϑ)] using hb ⟨ϑ, hϑ, rfl⟩
  have hg_eq (T : ℝ≥0) : gUpperExp σLow σHigh (fun ϑ ω ↦ (Y ϑ T ω) ^ 2) =
      gUpperExp σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2) := by
    rw [gUpperExp_def, gUpperExp_def]
    congr 1; ext y; constructor <;> rintro ⟨ϑ, hϑ, rfl⟩ <;> refine ⟨ϑ, hϑ, ?_⟩
    · exact integral_congr_ae (hae T ϑ hϑ).symm
    · exact integral_congr_ae (hae T ϑ hϑ)
  refine transversalityCondition_iff.mpr ⟨hsiY, ?_⟩
  simpa only [hg_eq] using hlim

end HelpersAndTransversality

/-! ### 2. Open-loop admissible control classes and LQ value functionals -/

section AdmissibleLQControlsAndValues

/-- Non-exploratory open-loop LQ drift coefficient `(s, y, ω) ↦ lqDrift A F y (u s ω)`. -/
def nonExploratoryDriftCoeff (A F : ℝ) (u : ℝ≥0 → SingleWienerSpace → ℝ) :
    ℝ≥0 → ℝ → SingleWienerSpace → ℝ := fun s y ω ↦ lqDrift A F y (u s ω)

/-- Definitional unfolding of `nonExploratoryDriftCoeff`. -/
theorem nonExploratoryDriftCoeff_def (A F : ℝ) (u : ℝ≥0 → SingleWienerSpace → ℝ) :
    nonExploratoryDriftCoeff A F u = fun s y ω ↦ lqDrift A F y (u s ω) := by rfl

@[simp, grind =]
theorem nonExploratoryDriftCoeff_apply (A F : ℝ) (u : ℝ≥0 → SingleWienerSpace → ℝ)
    (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace) :
    nonExploratoryDriftCoeff A F u s y ω = A * y + F * u s ω := by
  rw [nonExploratoryDriftCoeff_def]; dsimp only; rw [lqDrift_def]

/-- Non-exploratory open-loop LQ volatility coefficient `(s, y, ω) ↦ lqVol C D y (u s ω)`. -/
def nonExploratoryVolCoeff (C D : ℝ) (u : ℝ≥0 → SingleWienerSpace → ℝ) :
    ℝ≥0 → ℝ → SingleWienerSpace → ℝ := fun s y ω ↦ lqVol C D y (u s ω)

/-- Definitional unfolding of `nonExploratoryVolCoeff`. -/
theorem nonExploratoryVolCoeff_def (C D : ℝ) (u : ℝ≥0 → SingleWienerSpace → ℝ) :
    nonExploratoryVolCoeff C D u = fun s y ω ↦ lqVol C D y (u s ω) := by rfl

@[simp, grind =]
theorem nonExploratoryVolCoeff_apply (C D : ℝ) (u : ℝ≥0 → SingleWienerSpace → ℝ)
    (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace) :
    nonExploratoryVolCoeff C D u s y ω = C * y + D * u s ω := by
  rw [nonExploratoryVolCoeff_def]; dsimp only; rw [lqVol_def]

/-- Canonical strong solution `x^u` of the non-exploratory LQ $G$-SDE under scenario `ϑ` and
open-loop control `u`. -/
def nonExploratoryState (A F C D : ℝ) (x : ℝ) (u : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ)
    (ϑ : VolatilityProcess) : ℝ≥0 → SingleWienerSpace → ℝ :=
  strongGSDESolution ϑ x (nonExploratoryDriftCoeff A F (u ϑ)) (nonExploratoryVolCoeff C D (u ϑ))

/-- Definitional unfolding of `nonExploratoryState`. -/
theorem nonExploratoryState_def (A F C D : ℝ) (x : ℝ)
    (u : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ) (ϑ : VolatilityProcess) :
    nonExploratoryState A F C D x u ϑ =
      strongGSDESolution ϑ x (nonExploratoryDriftCoeff A F (u ϑ))
        (nonExploratoryVolCoeff C D (u ϑ)) := by rfl

/-- Exploratory open-loop LQ drift coefficient `(s, y, ω) ↦ A * y + F * policyMean (θ s ω)`. -/
def exploratoryDriftCoeff (A F : ℝ) (θ : ℝ≥0 → SingleWienerSpace → ℝ → ℝ) :
    ℝ≥0 → ℝ → SingleWienerSpace → ℝ := fun s y ω ↦ A * y + F * policyMean (θ s ω)

/-- Definitional unfolding of `exploratoryDriftCoeff`. -/
theorem exploratoryDriftCoeff_def (A F : ℝ) (θ : ℝ≥0 → SingleWienerSpace → ℝ → ℝ) :
    exploratoryDriftCoeff A F θ = fun s y ω ↦ A * y + F * policyMean (θ s ω) := by rfl

@[simp, grind =]
theorem exploratoryDriftCoeff_apply (A F : ℝ) (θ : ℝ≥0 → SingleWienerSpace → ℝ → ℝ)
    (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace) :
    exploratoryDriftCoeff A F θ s y ω = A * y + F * policyMean (θ s ω) := by rfl

/-- Exploratory open-loop LQ volatility coefficient
`√((C * y + D * policyMean (θ s ω)) ^ 2 + D ^ 2 * max 0 (policyVar (θ s ω)))`. -/
def exploratoryVolCoeff (C D : ℝ) (θ : ℝ≥0 → SingleWienerSpace → ℝ → ℝ) :
    ℝ≥0 → ℝ → SingleWienerSpace → ℝ :=
  fun s y ω ↦ Real.sqrt ((C * y + D * policyMean (θ s ω)) ^ 2 + D ^ 2 * max 0 (policyVar (θ s ω)))

/-- Definitional unfolding of `exploratoryVolCoeff`. -/
theorem exploratoryVolCoeff_def (C D : ℝ) (θ : ℝ≥0 → SingleWienerSpace → ℝ → ℝ) :
    exploratoryVolCoeff C D θ = fun s y ω ↦
      Real.sqrt ((C * y + D * policyMean (θ s ω)) ^ 2 + D ^ 2 * max 0 (policyVar (θ s ω))) := by
  rfl

@[simp, grind =]
theorem exploratoryVolCoeff_apply (C D : ℝ) (θ : ℝ≥0 → SingleWienerSpace → ℝ → ℝ)
    (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace) :
    exploratoryVolCoeff C D θ s y ω =
      Real.sqrt ((C * y + D * policyMean (θ s ω)) ^ 2 + D ^ 2 * max 0 (policyVar (θ s ω))) := by
  rfl

/-- Canonical strong solution `X^θ` of the exploratory LQ $G$-SDE under scenario `ϑ` and
randomized control `θ`. -/
def exploratoryState (A F C D : ℝ) (x : ℝ)
    (θ : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ → ℝ) (ϑ : VolatilityProcess) :
    ℝ≥0 → SingleWienerSpace → ℝ :=
  strongGSDESolution ϑ x (exploratoryDriftCoeff A F (θ ϑ)) (exploratoryVolCoeff C D (θ ϑ))

/-- Definitional unfolding of `exploratoryState`. -/
theorem exploratoryState_def (A F C D : ℝ) (x : ℝ)
    (θ : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ → ℝ) (ϑ : VolatilityProcess) :
    exploratoryState A F C D x θ ϑ =
      strongGSDESolution ϑ x (exploratoryDriftCoeff A F (θ ϑ))
        (exploratoryVolCoeff C D (θ ϑ)) := by rfl

/-- Carathéodory Lipschitz verification for non-exploratory affine LQ controls. -/
theorem isLipschitzGSDECoeff_of_affine_control (A F C D : ℝ)
    {u : ℝ≥0 → SingleWienerSpace → ℝ}
    (hu : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi u) :
    IsLipschitzGSDECoeff (nonExploratoryDriftCoeff A F u) (nonExploratoryVolCoeff C D u) := by
  rw [nonExploratoryDriftCoeff_def, nonExploratoryVolCoeff_def]
  have hb_pred (y : ℝ) : IsStronglyPredictable singleWienerFiltration
      (fun t ω ↦ lqDrift A F y (u t ω)) := by
    simp only [lqDrift_apply]
    exact stronglyMeasurable_const.add (hu.isStronglyPredictable.const_mul F)
  have hσ_pred (y : ℝ) : IsStronglyPredictable singleWienerFiltration
      (fun t ω ↦ lqVol C D y (u t ω)) := by
    simp only [lqVol_apply]
    exact stronglyMeasurable_const.add (hu.isStronglyPredictable.const_mul D)
  refine isLipschitzGSDECoeff_iff.mpr ⟨hb_pred, hσ_pred,
    ⟨max |A| |C|, (abs_nonneg A).trans (le_max_left _ _), fun t y₁ y₂ ω ↦ ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · have hsub : lqDrift A F y₁ (u t ω) - lqDrift A F y₂ (u t ω) = A * (y₁ - y₂) := by
      rw [lqDrift_def, lqDrift_def]; ring
    rw [hsub, abs_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · have hsub : lqVol C D y₁ (u t ω) - lqVol C D y₂ (u t ω) = C * (y₁ - y₂) := by
      rw [lqVol_def, lqVol_def]; ring
    rw [hsub, abs_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  · have h0 : (fun t ω ↦ lqDrift A F 0 (u t ω)) = fun t ω ↦ F * u t ω := by
      ext t ω; simp
    rw [h0]; exact hu.const_mul F
  · have h0 : (fun t ω ↦ lqVol C D 0 (u t ω)) = fun t ω ↦ D * u t ω := by
      ext t ω; simp
    rw [h0]; exact hu.const_mul D

/-- Admissible open-loop non-exploratory LQ control set `𝒜^{ne}(x)`:
predictable square-integrable control processes satisfying discounted state transversality and
uniform discounted absolute reward integrability. -/
def IsAdmissibleNonExploratoryLQControl (A F C D M I K P Q σLow σHigh ρ x : ℝ)
    (u : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ) : Prop :=
  (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
    IsStronglyPredictable singleWienerFiltration (u ϑ) ∧
    BrownianIntegrable singleWienerFiltration stdWienerInfinitePi (u ϑ)) ∧
  TransversalityCondition σLow σHigh ρ (nonExploratoryState A F C D x u) ∧
  (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
    Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
      |lqReward M I K P Q (nonExploratoryState A F C D x u ϑ p.1 p.2) (u ϑ p.1 p.2)|)
      (nnvolume.prod stdWienerInfinitePi)) ∧
  IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦
    ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
      |lqReward M I K P Q (nonExploratoryState A F C D x u ϑ s ω) (u ϑ s ω)| ∂nnvolume)

/-- Definitional unfolding of `IsAdmissibleNonExploratoryLQControl`. -/
theorem isAdmissibleNonExploratoryLQControl_def (A F C D M I K P Q σLow σHigh ρ x : ℝ)
    (u : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ) :
    IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x u =
      ((∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        IsStronglyPredictable singleWienerFiltration (u ϑ) ∧
        BrownianIntegrable singleWienerFiltration stdWienerInfinitePi (u ϑ)) ∧
      TransversalityCondition σLow σHigh ρ (nonExploratoryState A F C D x u) ∧
      (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
          |lqReward M I K P Q (nonExploratoryState A F C D x u ϑ p.1 p.2) (u ϑ p.1 p.2)|)
          (nnvolume.prod stdWienerInfinitePi)) ∧
      IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦
        ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          |lqReward M I K P Q (nonExploratoryState A F C D x u ϑ s ω) (u ϑ s ω)| ∂nnvolume)) := by
  rfl

@[simp, grind =]
theorem isAdmissibleNonExploratoryLQControl_iff {A F C D M I K P Q σLow σHigh ρ x : ℝ}
    {u : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ} :
    IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x u ↔
      (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        IsStronglyPredictable singleWienerFiltration (u ϑ) ∧
        BrownianIntegrable singleWienerFiltration stdWienerInfinitePi (u ϑ)) ∧
      TransversalityCondition σLow σHigh ρ (nonExploratoryState A F C D x u) ∧
      (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
          |lqReward M I K P Q (nonExploratoryState A F C D x u ϑ p.1 p.2) (u ϑ p.1 p.2)|)
          (nnvolume.prod stdWienerInfinitePi)) ∧
      IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦
        ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          |lqReward M I K P Q (nonExploratoryState A F C D x u ϑ s ω) (u ϑ s ω)| ∂nnvolume) := by
  rfl

/-- Discounted lower-expectation objective of a non-exploratory open-loop LQ control `u`. -/
def nonExploratoryLQObjective (A F C D M I K P Q σLow σHigh ρ x : ℝ)
    (u : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ) : ℝ :=
  gLowerExp σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
    lqReward M I K P Q (nonExploratoryState A F C D x u ϑ s ω) (u ϑ s ω) ∂nnvolume)

/-- Definitional unfolding of `nonExploratoryLQObjective`. -/
theorem nonExploratoryLQObjective_def (A F C D M I K P Q σLow σHigh ρ x : ℝ)
    (u : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ) :
    nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ x u =
      gLowerExp σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
        lqReward M I K P Q (nonExploratoryState A F C D x u ϑ s ω) (u ϑ s ω) ∂nnvolume) := by
  rfl

/-- Non-exploratory LQ value function `V^{ne}(x)` maximizing `nonExploratoryLQObjective` over
admissible controls `𝒜^{ne}(x)`. -/
def nonExploratoryLQValue (A F C D M I K P Q σLow σHigh ρ x : ℝ) : ℝ :=
  sSup (nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ x ''
    {u | IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x u})

/-- Definitional unfolding of `nonExploratoryLQValue`. -/
theorem nonExploratoryLQValue_def (A F C D M I K P Q σLow σHigh ρ x : ℝ) :
    nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x =
      sSup (nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ x ''
        {u | IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x u}) := by rfl

/-- Admissible open-loop exploratory LQ control set `𝒜(x)` satisfying `(i)`–`(v)`:
quasi-sure density and moment/entropy integrability, progressive measurability of set probabilities
and moment/entropy functionals, locally finite upper expectation of second moments, transversality
of `exploratoryState`, and uniform discounted absolute running-return integrability. -/
def IsAdmissibleExploratoryLQControl (A F C D M I K P Q σLow σHigh ρ lam x : ℝ)
    (θ : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ → ℝ) : Prop :=
  (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
    (∀ t : ℝ≥0, ∀ᵐ ω ∂stdWienerInfinitePi,
      IsActionDensity Set.univ (θ ϑ t ω) ∧
      Integrable (fun u ↦ u * θ ϑ t ω u) volume ∧
      Integrable (fun u ↦ u ^ 2 * θ ϑ t ω u) volume ∧
      Integrable (fun u ↦ θ ϑ t ω u * Real.log (θ ϑ t ω u)) volume) ∧
    ∀ᵐ p ∂(nnvolume.prod stdWienerInfinitePi),
      IsActionDensity Set.univ (θ ϑ p.1 p.2) ∧
      Integrable (fun u ↦ u * θ ϑ p.1 p.2 u) volume ∧
      Integrable (fun u ↦ u ^ 2 * θ ϑ p.1 p.2 u) volume ∧
      Integrable (fun u ↦ θ ϑ p.1 p.2 u * Real.log (θ ϑ p.1 p.2 u)) volume) ∧
  (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
    (∀ S : Set ℝ, MeasurableSet S →
      IsStronglyPredictable singleWienerFiltration (fun t ω ↦ ∫ u in S, θ ϑ t ω u)) ∧
    IsStronglyPredictable singleWienerFiltration (fun t ω ↦ policyMean (θ ϑ t ω)) ∧
    IsStronglyPredictable singleWienerFiltration
      (fun t ω ↦ Real.sqrt (max 0 (policyVar (θ ϑ t ω)))) ∧
    IsStronglyPredictable singleWienerFiltration (fun t ω ↦ actionEntropy Set.univ (θ ϑ t ω))) ∧
  ((∀ T : ℝ≥0, IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦
      ∫ s in Set.Ioc 0 T, (policyMean (θ ϑ s ω)) ^ 2 + max 0 (policyVar (θ ϑ s ω)) ∂nnvolume)) ∧
    ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
        (fun t ω ↦ policyMean (θ ϑ t ω)) ∧
      BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
        (fun t ω ↦ Real.sqrt (max 0 (policyVar (θ ϑ t ω))))) ∧
  TransversalityCondition σLow σHigh ρ (exploratoryState A F C D x θ) ∧
  ((∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
    Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
      |lqRunningReturn M I K P Q lam (exploratoryState A F C D x θ ϑ p.1 p.2) (θ ϑ p.1 p.2)|)
      (nnvolume.prod stdWienerInfinitePi)) ∧
    IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦
      ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
        |lqRunningReturn M I K P Q lam (exploratoryState A F C D x θ ϑ s ω)
          (θ ϑ s ω)| ∂nnvolume))

/-- Definitional unfolding of `IsAdmissibleExploratoryLQControl`. -/
theorem isAdmissibleExploratoryLQControl_def (A F C D M I K P Q σLow σHigh ρ lam x : ℝ)
    (θ : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ → ℝ) :
    IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x θ =
      ((∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        (∀ t : ℝ≥0, ∀ᵐ ω ∂stdWienerInfinitePi,
          IsActionDensity Set.univ (θ ϑ t ω) ∧
          Integrable (fun u ↦ u * θ ϑ t ω u) volume ∧
          Integrable (fun u ↦ u ^ 2 * θ ϑ t ω u) volume ∧
          Integrable (fun u ↦ θ ϑ t ω u * Real.log (θ ϑ t ω u)) volume) ∧
        ∀ᵐ p ∂(nnvolume.prod stdWienerInfinitePi),
          IsActionDensity Set.univ (θ ϑ p.1 p.2) ∧
          Integrable (fun u ↦ u * θ ϑ p.1 p.2 u) volume ∧
          Integrable (fun u ↦ u ^ 2 * θ ϑ p.1 p.2 u) volume ∧
          Integrable (fun u ↦ θ ϑ p.1 p.2 u * Real.log (θ ϑ p.1 p.2 u)) volume) ∧
      (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        (∀ S : Set ℝ, MeasurableSet S →
          IsStronglyPredictable singleWienerFiltration (fun t ω ↦ ∫ u in S, θ ϑ t ω u)) ∧
        IsStronglyPredictable singleWienerFiltration (fun t ω ↦ policyMean (θ ϑ t ω)) ∧
        IsStronglyPredictable singleWienerFiltration
          (fun t ω ↦ Real.sqrt (max 0 (policyVar (θ ϑ t ω)))) ∧
        IsStronglyPredictable singleWienerFiltration
          (fun t ω ↦ actionEntropy Set.univ (θ ϑ t ω))) ∧
      ((∀ T : ℝ≥0, IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦
          ∫ s in Set.Ioc 0 T,
            (policyMean (θ ϑ s ω)) ^ 2 + max 0 (policyVar (θ ϑ s ω)) ∂nnvolume)) ∧
        ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
          BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
            (fun t ω ↦ policyMean (θ ϑ t ω)) ∧
          BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
            (fun t ω ↦ Real.sqrt (max 0 (policyVar (θ ϑ t ω))))) ∧
      TransversalityCondition σLow σHigh ρ (exploratoryState A F C D x θ) ∧
      ((∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
          |lqRunningReturn M I K P Q lam (exploratoryState A F C D x θ ϑ p.1 p.2) (θ ϑ p.1 p.2)|)
          (nnvolume.prod stdWienerInfinitePi)) ∧
        IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦
          ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
            |lqRunningReturn M I K P Q lam (exploratoryState A F C D x θ ϑ s ω)
              (θ ϑ s ω)| ∂nnvolume))) := by rfl

@[simp, grind =]
theorem isAdmissibleExploratoryLQControl_iff {A F C D M I K P Q σLow σHigh ρ lam x : ℝ}
    {θ : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ → ℝ} :
    IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x θ ↔
      (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        (∀ t : ℝ≥0, ∀ᵐ ω ∂stdWienerInfinitePi,
          IsActionDensity Set.univ (θ ϑ t ω) ∧
          Integrable (fun u ↦ u * θ ϑ t ω u) volume ∧
          Integrable (fun u ↦ u ^ 2 * θ ϑ t ω u) volume ∧
          Integrable (fun u ↦ θ ϑ t ω u * Real.log (θ ϑ t ω u)) volume) ∧
        ∀ᵐ p ∂(nnvolume.prod stdWienerInfinitePi),
          IsActionDensity Set.univ (θ ϑ p.1 p.2) ∧
          Integrable (fun u ↦ u * θ ϑ p.1 p.2 u) volume ∧
          Integrable (fun u ↦ u ^ 2 * θ ϑ p.1 p.2 u) volume ∧
          Integrable (fun u ↦ θ ϑ p.1 p.2 u * Real.log (θ ϑ p.1 p.2 u)) volume) ∧
      (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        (∀ S : Set ℝ, MeasurableSet S →
          IsStronglyPredictable singleWienerFiltration (fun t ω ↦ ∫ u in S, θ ϑ t ω u)) ∧
        IsStronglyPredictable singleWienerFiltration (fun t ω ↦ policyMean (θ ϑ t ω)) ∧
        IsStronglyPredictable singleWienerFiltration
          (fun t ω ↦ Real.sqrt (max 0 (policyVar (θ ϑ t ω)))) ∧
        IsStronglyPredictable singleWienerFiltration
          (fun t ω ↦ actionEntropy Set.univ (θ ϑ t ω))) ∧
      ((∀ T : ℝ≥0, IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦
          ∫ s in Set.Ioc 0 T,
            (policyMean (θ ϑ s ω)) ^ 2 + max 0 (policyVar (θ ϑ s ω)) ∂nnvolume)) ∧
        ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
          BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
            (fun t ω ↦ policyMean (θ ϑ t ω)) ∧
          BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
            (fun t ω ↦ Real.sqrt (max 0 (policyVar (θ ϑ t ω))))) ∧
      TransversalityCondition σLow σHigh ρ (exploratoryState A F C D x θ) ∧
      ((∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
          |lqRunningReturn M I K P Q lam (exploratoryState A F C D x θ ϑ p.1 p.2) (θ ϑ p.1 p.2)|)
          (nnvolume.prod stdWienerInfinitePi)) ∧
        IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦
          ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
            |lqRunningReturn M I K P Q lam (exploratoryState A F C D x θ ϑ s ω)
              (θ ϑ s ω)| ∂nnvolume)) := by rfl

/-- Discounted lower-expectation objective of an exploratory open-loop LQ control `θ`. -/
def exploratoryLQObjective (A F C D M I K P Q σLow σHigh ρ lam x : ℝ)
    (θ : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ → ℝ) : ℝ :=
  gLowerExp σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
    lqRunningReturn M I K P Q lam (exploratoryState A F C D x θ ϑ s ω) (θ ϑ s ω) ∂nnvolume)

/-- Definitional unfolding of `exploratoryLQObjective`. -/
theorem exploratoryLQObjective_def (A F C D M I K P Q σLow σHigh ρ lam x : ℝ)
    (θ : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ → ℝ) :
    exploratoryLQObjective A F C D M I K P Q σLow σHigh ρ lam x θ =
      gLowerExp σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
        lqRunningReturn M I K P Q lam (exploratoryState A F C D x θ ϑ s ω) (θ ϑ s ω)
          ∂nnvolume) := by rfl

/-- Exploratory entropy-regularized LQ value function `V(x)` maximizing `exploratoryLQObjective`
over admissible controls `𝒜(x)`. -/
def exploratoryLQValue (A F C D M I K P Q σLow σHigh ρ lam x : ℝ) : ℝ :=
  sSup (exploratoryLQObjective A F C D M I K P Q σLow σHigh ρ lam x ''
    {θ | IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x θ})

/-- Definitional unfolding of `exploratoryLQValue`. -/
theorem exploratoryLQValue_def (A F C D M I K P Q σLow σHigh ρ lam x : ℝ) :
    exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x =
      sSup (exploratoryLQObjective A F C D M I K P Q σLow σHigh ρ lam x ''
        {θ | IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x θ}) := by rfl

/-- Strong $G$-SDE solution property for `nonExploratoryState` of any admissible non-exploratory
control. -/
theorem IsAdmissibleNonExploratoryLQControl.isStrongGSDESolution
    {A F C D M I K P Q σLow σHigh ρ x : ℝ}
    {u : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ}
    (hu : IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x u)
    {ϑ : VolatilityProcess} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
    IsStrongGSDESolution ϑ x (nonExploratoryDriftCoeff A F (u ϑ))
      (nonExploratoryVolCoeff C D (u ϑ)) (nonExploratoryState A F C D x u ϑ) :=
  isStrongGSDESolution_strongGSDESolution hϑ x
    (isLipschitzGSDECoeff_of_affine_control A F C D
      ((isAdmissibleNonExploratoryLQControl_iff.mp hu).1 ϑ hϑ).2)

/-- Strong $G$-SDE solution property for `exploratoryState` of any admissible exploratory control.
-/
theorem IsAdmissibleExploratoryLQControl.isStrongGSDESolution
    {A F C D M I K P Q σLow σHigh ρ lam x : ℝ}
    {θ : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ → ℝ}
    (hθ : IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x θ)
    {ϑ : VolatilityProcess} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
    IsStrongGSDESolution ϑ x (exploratoryDriftCoeff A F (θ ϑ)) (exploratoryVolCoeff C D (θ ϑ))
      (exploratoryState A F C D x θ ϑ) := by
  have hbi := (isAdmissibleExploratoryLQControl_iff.mp hθ).2.2.1.2 ϑ hϑ
  rw [exploratoryDriftCoeff_def, exploratoryVolCoeff_def]
  exact isStrongGSDESolution_strongGSDESolution hϑ x
    (isLipschitzGSDECoeff_of_affine_exploratory A F C D hbi.1 (fun _ _ ↦ le_max_left 0 _)
      hbi.2)

private lemma signed_isScenarioIntegrable_of_abs {σLow σHigh : ℝ}
    {f : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ}
    (hint : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ f ϑ p.1 p.2)
        (nnvolume.prod stdWienerInfinitePi))
    (habs_si : IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, |f ϑ s ω| ∂nnvolume)) :
    (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      Integrable (fun ω ↦ ∫ s : ℝ≥0, f ϑ s ω ∂nnvolume) stdWienerInfinitePi) ∧
    IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, f ϑ s ω ∂nnvolume) := by
  have := sigmaFinite_nnvolume_lqa
  obtain ⟨-, -, ⟨M, hM⟩⟩ := isScenarioIntegrable_iff.mp habs_si
  have hi (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      Integrable (fun ω ↦ ∫ s : ℝ≥0, f ϑ s ω ∂nnvolume) stdWienerInfinitePi :=
    (hint ϑ hϑ).integral_prod_right
  have hle (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      |∫ ω, (∫ s : ℝ≥0, f ϑ s ω ∂nnvolume) ∂stdWienerInfinitePi| ≤ M := by
    calc |∫ ω, (∫ s : ℝ≥0, f ϑ s ω ∂nnvolume) ∂stdWienerInfinitePi|
        ≤ ∫ ω, |∫ s : ℝ≥0, f ϑ s ω ∂nnvolume| ∂stdWienerInfinitePi :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (∫ s : ℝ≥0, |f ϑ s ω| ∂nnvolume) ∂stdWienerInfinitePi := by
          refine integral_mono (hi ϑ hϑ).abs
            ((isScenarioIntegrable_iff.mp habs_si).1 ϑ hϑ) fun ω ↦
              abs_integral_le_integral_abs
      _ ≤ M := hM ⟨ϑ, hϑ, rfl⟩
  refine ⟨hi, isScenarioIntegrable_iff.mpr ⟨hi, ⟨-M, ?_⟩, ⟨M, ?_⟩⟩⟩
  · rintro _ ⟨ϑ, hϑ, rfl⟩; linarith [(abs_le.mp (hle ϑ hϑ)).1]
  · rintro _ ⟨ϑ, hϑ, rfl⟩; exact (abs_le.mp (hle ϑ hϑ)).2

/-- Signed integrability and scenario-integrability of the discounted non-exploratory reward for
any `u ∈ 𝒜^{ne}(x)`. -/
theorem IsAdmissibleNonExploratoryLQControl.isScenarioIntegrable_reward
    {A F C D M I K P Q σLow σHigh ρ x : ℝ}
    {u : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ}
    (hu : IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x u) :
    (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
        lqReward M I K P Q (nonExploratoryState A F C D x u ϑ p.1 p.2) (u ϑ p.1 p.2))
        (nnvolume.prod stdWienerInfinitePi)) ∧
    IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
      lqReward M I K P Q (nonExploratoryState A F C D x u ϑ s ω) (u ϑ s ω) ∂nnvolume) := by
  have := sigmaFinite_nnvolume_lqa
  obtain ⟨h1, -, h3, h4⟩ := isAdmissibleNonExploratoryLQControl_iff.mp hu
  have hX_st (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :=
    hu.isStrongGSDESolution hϑ
  have hint_prod (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
        lqReward M I K P Q (nonExploratoryState A F C D x u ϑ p.1 p.2) (u ϑ p.1 p.2))
        (nnvolume.prod stdWienerInfinitePi) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ≥0 × SingleWienerSpace ↦
        Real.exp (-ρ * (p.1 : ℝ)) *
          lqReward M I K P Q (nonExploratoryState A F C D x u ϑ p.1 p.2) (u ϑ p.1 p.2))
        (nnvolume.prod stdWienerInfinitePi) := by
      let hm := (hX_st ϑ hϑ).isMultiItoProcess
      have hXm : Measurable (Function.uncurry (nonExploratoryState A F C D x u ϑ)) :=
        (hm.isStronglyPredictable_X.mono singleWienerFiltration.predictable_le_prod).measurable
      have hum : Measurable (Function.uncurry (u ϑ)) :=
        ((h1 ϑ hϑ).1.mono singleWienerFiltration.predictable_le_prod).measurable
      have hrew : (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
          lqReward M I K P Q (nonExploratoryState A F C D x u ϑ p.1 p.2) (u ϑ p.1 p.2)) =
          fun p ↦ Real.exp (-ρ * (p.1 : ℝ)) * -((M / 2) * (Function.uncurry
            (nonExploratoryState A F C D x u ϑ) p) ^ 2 +
            I * Function.uncurry (nonExploratoryState A F C D x u ϑ) p *
              Function.uncurry (u ϑ) p +
            (K / 2) * (Function.uncurry (u ϑ) p) ^ 2 +
            P * Function.uncurry (nonExploratoryState A F C D x u ϑ) p +
            Q * Function.uncurry (u ϑ) p) := by
        ext p; rw [lqReward_def]; rfl
      rw [hrew]
      refine (((Real.continuous_exp.measurable.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp measurable_fst)))).mul ?_).aestronglyMeasurable
      exact (((((measurable_const.mul (hXm.pow_const 2)).add
        ((measurable_const.mul hXm).mul hum)).add
        (measurable_const.mul (hum.pow_const 2))).add (measurable_const.mul hXm)).add
        (measurable_const.mul hum)).neg
    refine (h3 ϑ hϑ).mono' hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  have habs_rew : (fun ϑ ω ↦ ∫ s : ℝ≥0, |Real.exp (-ρ * (s : ℝ)) *
      lqReward M I K P Q (nonExploratoryState A F C D x u ϑ s ω) (u ϑ s ω)| ∂nnvolume) =
      fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
        |lqReward M I K P Q (nonExploratoryState A F C D x u ϑ s ω) (u ϑ s ω)| ∂nnvolume := by
    ext ϑ ω; congr 1 with s; rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  have habs_si : IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, |Real.exp (-ρ * (s : ℝ)) *
      lqReward M I K P Q (nonExploratoryState A F C D x u ϑ s ω) (u ϑ s ω)| ∂nnvolume) := by
    rwa [habs_rew]
  exact ⟨hint_prod, (signed_isScenarioIntegrable_of_abs hint_prod habs_si).2⟩

/-- Signed integrability and scenario-integrability of the discounted exploratory running return
for any `θ ∈ 𝒜(x)`. -/
theorem IsAdmissibleExploratoryLQControl.isScenarioIntegrable_runningReturn
    {A F C D M I K P Q σLow σHigh ρ lam x : ℝ}
    {θ : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ → ℝ}
    (hθ : IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x θ) :
    (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
        lqRunningReturn M I K P Q lam (exploratoryState A F C D x θ ϑ p.1 p.2) (θ ϑ p.1 p.2))
        (nnvolume.prod stdWienerInfinitePi)) ∧
    IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
      lqRunningReturn M I K P Q lam (exploratoryState A F C D x θ ϑ s ω) (θ ϑ s ω) ∂nnvolume) := by
  have := sigmaFinite_nnvolume_lqa
  obtain ⟨h1, h2, -, -, h5a, h5b⟩ := isAdmissibleExploratoryLQControl_iff.mp hθ
  have hX_st (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) := hθ.isStrongGSDESolution hϑ
  have hint_prod (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
        lqRunningReturn M I K P Q lam (exploratoryState A F C D x θ ϑ p.1 p.2) (θ ϑ p.1 p.2))
        (nnvolume.prod stdWienerInfinitePi) := by
    let hm := (hX_st ϑ hϑ).isMultiItoProcess
    have hXm : Measurable (Function.uncurry (exploratoryState A F C D x θ ϑ)) :=
      (hm.isStronglyPredictable_X.mono singleWienerFiltration.predictable_le_prod).measurable
    have hμm : Measurable (Function.uncurry (fun t ω ↦ policyMean (θ ϑ t ω))) :=
      ((h2 ϑ hϑ).2.1.mono singleWienerFiltration.predictable_le_prod).measurable
    have hvm : Measurable (Function.uncurry (fun t ω ↦
        (Real.sqrt (max 0 (policyVar (θ ϑ t ω)))) ^ 2)) :=
      (((h2 ϑ hϑ).2.2.1.mono singleWienerFiltration.predictable_le_prod).measurable).pow_const 2
    have hHm : Measurable (Function.uncurry (fun t ω ↦ actionEntropy Set.univ (θ ϑ t ω))) :=
      ((h2 ϑ hϑ).2.2.2.mono singleWienerFiltration.predictable_le_prod).measurable
    let g_meas : ℝ≥0 × SingleWienerSpace → ℝ := fun p ↦
      Real.exp (-ρ * (p.1 : ℝ)) *
        (lqReward M I K P Q (Function.uncurry (exploratoryState A F C D x θ ϑ) p)
            (Function.uncurry (fun t ω ↦ policyMean (θ ϑ t ω)) p) -
          (K / 2) * (Real.sqrt (max 0 (policyVar (θ ϑ p.1 p.2)))) ^ 2 +
          lam * Function.uncurry (fun t ω ↦ actionEntropy Set.univ (θ ϑ t ω)) p)
    have hgm : AEStronglyMeasurable g_meas (nnvolume.prod stdWienerInfinitePi) := by
      have hr : Measurable (fun p : ℝ≥0 × SingleWienerSpace ↦
          lqReward M I K P Q (Function.uncurry (exploratoryState A F C D x θ ϑ) p)
            (Function.uncurry (fun t ω ↦ policyMean (θ ϑ t ω)) p)) := by
        simp only [lqReward_def]
        exact (((((measurable_const.mul (hXm.pow_const 2)).add
          ((measurable_const.mul hXm).mul hμm)).add
          (measurable_const.mul (hμm.pow_const 2))).add (measurable_const.mul hXm)).add
          (measurable_const.mul hμm)).neg
      exact (((Real.continuous_exp.measurable.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp measurable_fst)))).mul
        ((hr.sub (measurable_const.mul hvm)).add (measurable_const.mul hHm))).aestronglyMeasurable
    have hae : g_meas =ᵐ[nnvolume.prod stdWienerInfinitePi]
        fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
          lqRunningReturn M I K P Q lam (exploratoryState A F C D x θ ϑ p.1 p.2)
            (θ ϑ p.1 p.2) := by
      filter_upwards [(h1 ϑ hϑ).2] with p ⟨hd, hm1, hm2, _⟩
      dsimp only [g_meas, Function.uncurry_apply_pair]
      rw [lqRunningReturn_def, exploratoryReward_lqReward M I K P Q _ hd hm1 hm2,
        max_eq_right (policyVar_nonneg hd hm1 hm2), Real.sq_sqrt (policyVar_nonneg hd hm1 hm2)]
      rfl
    refine (h5a ϑ hϑ).mono' (hgm.congr hae) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  have habs_rew : (fun ϑ ω ↦ ∫ s : ℝ≥0, |Real.exp (-ρ * (s : ℝ)) *
      lqRunningReturn M I K P Q lam (exploratoryState A F C D x θ ϑ s ω) (θ ϑ s ω)| ∂nnvolume) =
      fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
        |lqRunningReturn M I K P Q lam (exploratoryState A F C D x θ ϑ s ω)
          (θ ϑ s ω)| ∂nnvolume := by
    ext ϑ ω; congr 1 with s; rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  have habs_si : IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, |Real.exp (-ρ * (s : ℝ)) *
      lqRunningReturn M I K P Q lam (exploratoryState A F C D x θ ϑ s ω)
        (θ ϑ s ω)| ∂nnvolume) := by
    rwa [habs_rew]
  exact ⟨hint_prod, (signed_isScenarioIntegrable_of_abs hint_prod habs_si).2⟩

end AdmissibleLQControlsAndValues

end Papers.arxiv_2506_13207

end
end
