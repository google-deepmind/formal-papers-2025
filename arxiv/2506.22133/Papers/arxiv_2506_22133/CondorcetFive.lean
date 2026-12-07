module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen, Haoyu Song, Young-San Lin, "A
   few good choices", arXiv:2506.22133 (v2), https://arxiv.org/abs/2506.22133. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22133.Defs
public import Papers.arxiv_2506_22133.LindahlExistence
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Five-Candidate Condorcet Winning Sets via Threshold Lindahl Equilibria

This module formalizes all results of Section 3 (`condorcet.tex`, `intro.tex:70-72`) of Song,
Nguyen, and Lin, *A few good choices* (`arXiv:2506.22133v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.22133».IsThresholdDist`, `isThresholdDist_def`,
  `IsThresholdDist.prob_ge_one_sub_eq`: repaired threshold income distribution predicate and tail
  probability $\mu([1 - \varepsilon, \infty)) = \beta$.
- `Papers.«arxiv-2506.22133».thresholdMeasure`, `isThresholdDist_thresholdMeasure`,
  `exists_thresholdDist`: explicit mixture-of-uniforms construction proving existence of a
  threshold distribution for all $\beta, \varepsilon \in (0, 1)$.
- `Papers.«arxiv-2506.22133».leo_lottery_eq`: for $B = 1$, a LEO allocation $\mathbf{y}$ is a
  lottery coinciding with every voter's random demand (`cl:lottery`).
- `Papers.«arxiv-2506.22133».high_price_of_gt_boundary`: candidates strictly preferred to the
  boundary candidate $a_v$ have personalized price strictly exceeding $1 - \varepsilon$
  (`cl:high-price`).
- `Papers.«arxiv-2506.22133».card_prefersAll_le`: upper bound on the number of voters strictly
  preferring an outside candidate to a committee (`lemma:02`).
- `Papers.«arxiv-2506.22133».exists_alpha_undominated`, `exists_alpha_undominated_card_eq`:
  existence of a $(\beta + (1 - \beta)^k)$-undominated committee of size at most $k$ (and exact
  size $k$ when $k \le |A|$, `thm:undominate`).
- `Papers.«arxiv-2506.22133».exists_five_condorcet_winning_set`,
  `exists_five_condorcet_winning_set_card_eq`: existence of a 5-candidate Condorcet winning set
  via $\beta = 1/3$ (Corollary 3.1).

## Source correspondence

- `condorcet.tex:25, 55-90, 117-189` (`thm:undominate`, Corollary 3.1, Definition 3.2,
  `cl:lottery`, `cl:high-price`, `lemma:02`)
- `intro.tex:70-72` (`thm:undominate`)

## Formalization notes

In `condorcet.tex:66-67` (Definition 3.2), the source writes $F(1 - \beta) = 1 - \varepsilon$
alongside $\Pr[X \ge 1 - \varepsilon] = \beta$ (swapping $\beta$ and $\varepsilon$ in the CDF
equation), and writes $\int_0^1 F(x)\,dx \le \beta$ for $\mathbb{E}[X] \le \beta$ (whereas
$\mathbb{E}[X] = \int_0^1 (1 - F(x))\,dx$). `IsThresholdDist` formalizes the intended conditions
$F_\mu(1 - \varepsilon) = 1 - \beta$ and $\int b \, d\mu(b) \le \beta$.
-/

@[expose] public section

namespace Papers.arxiv_2506_22133

open MeasureTheory ProbabilityTheory

/-! ### Repaired threshold distribution (`condorcet.tex:62-69`) -/

section ThresholdDistribution

/-- A probability measure $\mu$ on $\mathbb{R}$ is a $(\beta, \varepsilon)$-threshold
distribution if it is supported on $[0, 1]$, has a continuous cumulative distribution function
$F_\mu$, satisfies $F_\mu(1 - \varepsilon) = 1 - \beta$, and has expectation
$\int b \, d\mu(b) \le \beta$. -/
def IsThresholdDist (β ε : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1) ∧
    Continuous (ProbabilityTheory.cdf μ) ∧
    ProbabilityTheory.cdf μ (1 - ε) = 1 - β ∧
    ∫ b, b ∂μ ≤ β

/-- Defining equation for `IsThresholdDist`. -/
lemma isThresholdDist_def (β ε : ℝ) (μ : Measure ℝ) :
    IsThresholdDist β ε μ =
      (IsProbabilityMeasure μ ∧
        (∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1) ∧
        Continuous (ProbabilityTheory.cdf μ) ∧
        ProbabilityTheory.cdf μ (1 - ε) = 1 - β ∧
        ∫ b, b ∂μ ≤ β) :=
  rfl

/-- A $(\beta, \varepsilon)$-threshold distribution is a probability measure. -/
lemma IsThresholdDist.isProbabilityMeasure {β ε : ℝ} {μ : Measure ℝ}
    (hμ : IsThresholdDist β ε μ) : IsProbabilityMeasure μ :=
  hμ.1

/-- A $(\beta, \varepsilon)$-threshold distribution is supported almost everywhere on $[0, 1]$. -/
lemma IsThresholdDist.ae_mem_Icc {β ε : ℝ} {μ : Measure ℝ}
    (hμ : IsThresholdDist β ε μ) : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1 :=
  hμ.2.1

/-- A $(\beta, \varepsilon)$-threshold distribution has a continuous CDF. -/
lemma IsThresholdDist.continuous_cdf {β ε : ℝ} {μ : Measure ℝ}
    (hμ : IsThresholdDist β ε μ) : Continuous (ProbabilityTheory.cdf μ) :=
  hμ.2.2.1

/-- A $(\beta, \varepsilon)$-threshold distribution satisfies
$F_\mu(1 - \varepsilon) = 1 - \beta$. -/
lemma IsThresholdDist.cdf_one_sub {β ε : ℝ} {μ : Measure ℝ}
    (hμ : IsThresholdDist β ε μ) : ProbabilityTheory.cdf μ (1 - ε) = 1 - β :=
  hμ.2.2.2.1

/-- A $(\beta, \varepsilon)$-threshold distribution has expectation at most $\beta$. -/
lemma IsThresholdDist.integral_le {β ε : ℝ} {μ : Measure ℝ}
    (hμ : IsThresholdDist β ε μ) : ∫ b, b ∂μ ≤ β :=
  hμ.2.2.2.2

/-- A $(\beta, \varepsilon)$-threshold distribution assigns probability $\beta$ to the upper tail
$[1 - \varepsilon, \infty)$. -/
theorem IsThresholdDist.prob_ge_one_sub_eq {β ε : ℝ} {μ : Measure ℝ}
    (hμ : IsThresholdDist β ε μ) :
    μ.real (Set.Ici (1 - ε)) = β := by
  have := hμ.isProbabilityMeasure
  rw [measureReal_Ici_eq_one_sub_cdf hμ.continuous_cdf, hμ.cdf_one_sub]
  ring

private lemma continuous_cdf_uniformMeasure {a b : ℝ} (hab : a < b) :
    Continuous (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure a b)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have heq : ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure a b) =
      fun x ↦ max (0 : ℝ) (min 1 ((x - a) / (b - a))) := by
    ext x
    rw [TauCeti.Probability.cdf_uniformMeasure hab x]
    split_ifs with h1 h2
    · have hq0 : (x - a) / (b - a) ≤ 0 := (div_le_iff₀ hba).mpr (by linarith)
      rw [min_eq_right (hq0.trans zero_le_one), max_eq_left hq0]
    · have hq1 : 1 ≤ (x - a) / (b - a) := (one_le_div hba).mpr (by linarith)
      rw [min_eq_left hq1, max_eq_right zero_le_one]
    · have hax : a < x := lt_of_not_ge h1
      have hxb : x < b := lt_of_not_ge h2
      have hq0 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hax.le) hba.le
      have hq1 : (x - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
      rw [min_eq_right hq1, max_eq_right hq0]
  rw [heq]
  fun_prop

/-- Explicit $(\beta, \varepsilon)$-threshold distribution constructed as a convex combination of
two uniform measures on $(0, \delta]$ and $(1 - \varepsilon, 1 - \varepsilon + \eta]$, where
$\delta = \min\bigl(\frac{1 - \varepsilon}{2}, \frac{\beta \varepsilon}{1 - \beta}\bigr)$ and
$\eta = \frac{\varepsilon}{2}$. -/
noncomputable def thresholdMeasure (β ε : ℝ) : Measure ℝ :=
  let δ := min ((1 - ε) / 2) (β * ε / (1 - β))
  let η := ε / 2
  ENNReal.ofReal (1 - β) • TauCeti.Probability.uniformMeasure 0 δ +
    ENNReal.ofReal β • TauCeti.Probability.uniformMeasure (1 - ε) (1 - ε + η)

/-- Defining equation for `thresholdMeasure`. -/
lemma thresholdMeasure_def (β ε : ℝ) :
    thresholdMeasure β ε =
      let δ := min ((1 - ε) / 2) (β * ε / (1 - β))
      let η := ε / 2
      ENNReal.ofReal (1 - β) • TauCeti.Probability.uniformMeasure 0 δ +
        ENNReal.ofReal β • TauCeti.Probability.uniformMeasure (1 - ε) (1 - ε + η) :=
  rfl

/-- For every $\beta, \varepsilon \in (0, 1)$, `thresholdMeasure β ε` is a valid
$(\beta, \varepsilon)$-threshold distribution. -/
theorem isThresholdDist_thresholdMeasure {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsThresholdDist β ε (thresholdMeasure β ε) := by
  let δ := min ((1 - ε) / 2) (β * ε / (1 - β))
  let η := ε / 2
  let μ₁ := TauCeti.Probability.uniformMeasure 0 δ
  let μ₂ := TauCeti.Probability.uniformMeasure (1 - ε) (1 - ε + η)
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt : δ < 1 - ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_bound : δ ≤ β * ε / (1 - β) := min_le_right _ _
  have h1ε_lt : 1 - ε < 1 - ε + η := by dsimp [η]; linarith
  have h1εη_lt : 1 - ε + η < 1 := by dsimp [η]; linarith
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hδ0
  have hprob₂ : IsProbabilityMeasure μ₂ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure h1ε_lt
  have hprob : IsProbabilityMeasure (thresholdMeasure β ε) := by
    constructor
    rw [thresholdMeasure_def]
    dsimp only
    change (ENNReal.ofReal (1 - β) • μ₁ + ENNReal.ofReal β • μ₂) Set.univ = 1
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hprob₁.measure_univ, hprob₂.measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add h1β.le hβ0.le, show (1 - β) + β = 1 by ring, ENNReal.ofReal_one]
  have hsupp₁ : ∀ᵐ b ∂μ₁, b ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with b hb
    exact ⟨hb.1.le, by linarith [hb.2, hδ_lt, hε0]⟩
  have hsupp₂ : ∀ᵐ b ∂μ₂, b ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with b hb
    exact ⟨by linarith [hb.1, h1ε], hb.2.trans h1εη_lt.le⟩
  have hsupp : ∀ᵐ b ∂thresholdMeasure β ε, b ∈ Set.Icc (0 : ℝ) 1 := by
    rw [thresholdMeasure_def]
    dsimp only
    change ∀ᵐ b ∂(ENNReal.ofReal (1 - β) • μ₁ + ENNReal.ofReal β • μ₂), b ∈ Set.Icc (0 : ℝ) 1
    rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure hsupp₁ _, Measure.ae_smul_measure hsupp₂ _⟩
  have hcdf_eq : ∀ x : ℝ, ProbabilityTheory.cdf (thresholdMeasure β ε) x =
      (1 - β) * ProbabilityTheory.cdf μ₁ x + β * ProbabilityTheory.cdf μ₂ x := by
    intro x
    have : IsProbabilityMeasure μ₁ := hprob₁
    have : IsProbabilityMeasure μ₂ := hprob₂
    have : IsProbabilityMeasure (thresholdMeasure β ε) := hprob
    have hμ₁_ne : ENNReal.ofReal (1 - β) * μ₁ (Set.Iic x) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₁ _)
    have hμ₂_ne : ENNReal.ofReal β * μ₂ (Set.Iic x) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₂ _)
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, thresholdMeasure_def]
    dsimp only
    change (ENNReal.ofReal (1 - β) • μ₁ + ENNReal.ofReal β • μ₂).real (Set.Iic x) = _
    rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, ENNReal.toReal_add hμ₁_ne hμ₂_ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal h1β.le, ENNReal.toReal_ofReal hβ0.le,
      ← measureReal_def, ← measureReal_def,
      ← ProbabilityTheory.cdf_eq_real, ← ProbabilityTheory.cdf_eq_real]
  have hcont : Continuous (ProbabilityTheory.cdf (thresholdMeasure β ε)) := by
    have heq : ProbabilityTheory.cdf (thresholdMeasure β ε) =
        fun x ↦ (1 - β) * ProbabilityTheory.cdf μ₁ x + β * ProbabilityTheory.cdf μ₂ x :=
      funext hcdf_eq
    rw [heq]
    exact (continuous_const.mul (continuous_cdf_uniformMeasure hδ0)).add
      (continuous_const.mul (continuous_cdf_uniformMeasure h1ε_lt))
  have hcdf_pt : ProbabilityTheory.cdf (thresholdMeasure β ε) (1 - ε) = 1 - β := by
    rw [hcdf_eq (1 - ε)]
    dsimp only [μ₁, μ₂]
    rw [TauCeti.Probability.cdf_uniformMeasure hδ0 (1 - ε),
      TauCeti.Probability.cdf_uniformMeasure h1ε_lt (1 - ε)]
    split_ifs <;> linarith
  have hint : ∫ b, b ∂thresholdMeasure β ε ≤ β := by
    have hint₁ : Integrable (fun b : ℝ ↦ b) μ₁ := by
      have : IsProbabilityMeasure μ₁ := hprob₁
      exact integrable_id_of_ae_mem_Icc hsupp₁
    have hint₂ : Integrable (fun b : ℝ ↦ b) μ₂ := by
      have : IsProbabilityMeasure μ₂ := hprob₂
      exact integrable_id_of_ae_mem_Icc hsupp₂
    have hs₁ : Integrable (fun b : ℝ ↦ b) (ENNReal.ofReal (1 - β) • μ₁) :=
      hint₁.smul_measure ENNReal.ofReal_ne_top
    have hs₂ : Integrable (fun b : ℝ ↦ b) (ENNReal.ofReal β • μ₂) :=
      hint₂.smul_measure ENNReal.ofReal_ne_top
    calc
      ∫ b, b ∂thresholdMeasure β ε
          = ∫ b, b ∂(ENNReal.ofReal (1 - β) • μ₁ + ENNReal.ofReal β • μ₂) := by
            rw [thresholdMeasure_def]
      _ = ∫ b, b ∂(ENNReal.ofReal (1 - β) • μ₁) + ∫ b, b ∂(ENNReal.ofReal β • μ₂) :=
            integral_add_measure hs₁ hs₂
      _ = (1 - β) * ∫ b, b ∂μ₁ + β * ∫ b, b ∂μ₂ := by
            rw [integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
              ENNReal.toReal_ofReal h1β.le, ENNReal.toReal_ofReal hβ0.le]
      _ = (1 - β) * ((0 + δ) / 2) + β * (((1 - ε) + (1 - ε + η)) / 2) := by
            rw [TauCeti.Probability.integral_id_uniformMeasure hδ0,
              TauCeti.Probability.integral_id_uniformMeasure h1ε_lt]
      _ ≤ (1 - β) * ((β * ε / (1 - β)) / 2) + β * (1 - 3 * ε / 4) := by
            have h1 : (1 - β) * ((0 + δ) / 2) ≤ (1 - β) * ((β * ε / (1 - β)) / 2) := by
              gcongr
              linarith [hδ_bound]
            have h2 : β * (((1 - ε) + (1 - ε + η)) / 2) = β * (1 - 3 * ε / 4) := by
              dsimp only [η]
              ring
            linarith
      _ = β - β * ε / 4 := by
            field_simp [h1β.ne']
            ring
      _ ≤ β := by
            linarith [show 0 < β * ε / 4 by positivity]
  rw [isThresholdDist_def]
  exact ⟨hprob, hsupp, hcont, hcdf_pt, hint⟩

/-- Existence of a $(\beta, \varepsilon)$-threshold distribution for every
$\beta, \varepsilon \in (0, 1)$. -/
theorem exists_thresholdDist {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ μ, IsThresholdDist β ε μ :=
  ⟨thresholdMeasure β ε, isThresholdDist_thresholdMeasure hβ0 hβ1 hε0 hε1⟩

end ThresholdDistribution

/-! ### Lottery, high-price, and deviation-count lemmas (`cl:lottery`, `cl:high-price`) -/

section SectionThreeLemmas

/-- In any LEO with budget $B = 1$ and income supported on $[0, 1]$, the common allocation
$\mathbf{y}$ is a lottery ($\sum_{a \in A} y_a = 1$) and coincides with every voter's random
demand on $A$ ($x_{v, a} = y_a$). -/
theorem leo_lottery_eq {V A : Type*} [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1)
    {x : V → WithBot A → ℝ} {y : A → ℝ} {p : V → WithBot A → ℝ}
    (hleo : IsLEO pref μ 1 x y p) :
    (∑ a : A, y a = 1) ∧ ∀ v : V, ∀ a : A, x v (a : WithBot A) = y a := by
  classical
  obtain ⟨_, hp_bot, _, _, hx_eq, hmc, hy_opt⟩ := (isLEO_def pref μ 1 x y p).mp hleo
  have hy_sum : ∑ a : A, y a = 1 :=
    (mem_producerFeasible_iff.mp (mem_producerOptimal_iff.mp hy_opt).1).2
  refine ⟨hy_sum, fun v a₀ ↦ ?_⟩
  refine le_antisymm (hmc v a₀).1 ?_
  by_contra hnot
  have hlt : x v (a₀ : WithBot A) < y a₀ := lt_of_not_ge hnot
  have hp0 : p v (a₀ : WithBot A) = 0 := (hmc v a₀).2 hlt
  have hsum_lt : ∑ a : A, x v (a : WithBot A) < ∑ a : A, y a :=
    Finset.sum_lt_sum (fun a _ ↦ (hmc v a).1) ⟨a₀, Finset.mem_univ a₀, hlt⟩
  have hsum_tot : ∑ z : WithBot A, x v z = 1 := by
    calc
      ∑ z : WithBot A, x v z
          = ∑ z : WithBot A, randomDemandProb pref μ v (p v) z :=
            Finset.sum_congr rfl fun z _ ↦ hx_eq v z
      _ = 1 := sum_randomDemandProb_eq_one pref hμ_supp (hp_bot v)
  have hsplit : ∑ z : WithBot A, x v z = x v ⊥ + ∑ a : A, x v (a : WithBot A) := by
    have huniv : (Finset.univ : Finset (WithBot A)) =
        insert ⊥ (Finset.univ.image ((↑) : A → WithBot A)) := by
      ext z
      cases z with
      | bot => simp
      | coe a => simp
    rw [huniv, Finset.sum_insert (by simp),
      Finset.sum_image (fun a₁ _ a₂ _ h ↦ WithBot.coe_injective h)]
  have hbot_pos : 0 < x v ⊥ := by linarith
  have hnull : μ {b : ℝ | voterDemand pref v (p v) b = ⊥} = 0 := by
    refine measure_mono_null (fun b hb ↦ ?_) (ae_iff.mp hμ_supp)
    intro hmem
    have hle : p v (a₀ : WithBot A) ≤ b := hp0.symm ▸ hmem.1
    have hpref := prefersExtLe_voterDemand (pref := pref) (v := v) hle
    rw [hb] at hpref
    exact (not_prefersExtLe_iff.mpr (prefersExt_coe_bot a₀)) hpref
  have hx_bot_zero : x v ⊥ = 0 := by
    rw [hx_eq v ⊥, randomDemandProb_def, measureReal_def, hnull, ENNReal.toReal_zero]
  linarith

/-- In any LEO $(\mathbf{x}, \mathbf{y}, \mathbf{p})$ and for $\varepsilon \le 1$, every
candidate strictly preferred by voter $v$ to the boundary candidate $a_v$ has price strictly
greater than $1 - \varepsilon$. -/
theorem high_price_of_gt_boundary {V A : Type*} [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {μ : Measure ℝ} {B ε : ℝ}
    {x : V → WithBot A → ℝ} {y : A → ℝ} {p : V → WithBot A → ℝ}
    (hleo : IsLEO pref μ B x y p) (hε : ε ≤ 1) {v : V} {a : A}
    (ha : prefersExt pref v (a : WithBot A) (boundaryCandidate pref v (p v) ε)) :
    1 - ε < p v (a : WithBot A) :=
  high_price_of_prefersExt_boundary (((isLEO_def pref μ B x y p).mp hleo).2.1 v) hε ha

/-- In a LEO with budget $B = 1$ and $(\beta, \varepsilon)$-threshold distribution $\mu$
($\varepsilon < 1$), for every committee $C \subseteq A$ and every candidate $a \in A$, the
number of voters preferring $a$ to every member of $C$ is at most
$\frac{\beta |V|}{1 - \varepsilon} + |\{v \in V \mid v \text{ uncovered by } C\}|$. -/
theorem card_prefersAll_le {V A : Type*} [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {β ε : ℝ} {μ : Measure ℝ}
    (hε1 : ε < 1) (hμ : IsThresholdDist β ε μ)
    {x : V → WithBot A → ℝ} {y : A → ℝ} {p : V → WithBot A → ℝ}
    (hleo : IsLEO pref μ 1 x y p) (C : Finset A) (a : A) :
    (Set.ncard {v : V | prefersAll pref v a C} : ℝ) ≤
      β * (Fintype.card V : ℝ) / (1 - ε) +
        (Set.ncard {v : V | ¬ IsCovered pref p ε C v} : ℝ) := by
  classical
  have := hμ.isProbabilityMeasure
  have hμ_supp := hμ.ae_mem_Icc
  have hμ_int := hμ.integral_le
  obtain ⟨hp_Icc, hp_bot, _, _, hx_eq, _, hy_opt⟩ := (isLEO_def pref μ 1 x y p).mp hleo
  have hxy := (leo_lottery_eq hμ_supp hleo).2
  have hrev_le : producerRevenue p y ≤ β * (Fintype.card V : ℝ) := by
    calc
      producerRevenue p y
          = ∑ a' : A, (∑ v : V, p v (a' : WithBot A)) * y a' := producerRevenue_def p y
      _ = ∑ a' : A, ∑ v : V, p v (a' : WithBot A) * x v (a' : WithBot A) := by
            refine Finset.sum_congr rfl fun a' _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun v _ ↦ by rw [hxy v a']
      _ = ∑ v : V, ∑ a' : A,
            p v (a' : WithBot A) * randomDemandProb pref μ v (p v) (a' : WithBot A) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
            rw [hx_eq v (a' : WithBot A)]
      _ ≤ ∑ _v : V, ∫ b, b ∂μ :=
            Finset.sum_le_sum fun v _ ↦ expected_spending_le_integral pref hμ_supp (hp_bot v)
      _ ≤ ∑ _v : V, β := Finset.sum_le_sum fun _ _ ↦ hμ_int
      _ = β * (Fintype.card V : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hprice_sum_le : ∑ v : V, p v (a : WithBot A) ≤ β * (Fintype.card V : ℝ) := by
    let z : A → ℝ := fun c ↦ if c = a then 1 else 0
    have hz_feas : z ∈ producerFeasible 1 := by
      rw [mem_producerFeasible_iff]
      refine ⟨fun c ↦ ?_, ?_⟩
      · dsimp [z]
        split_ifs <;> norm_num
      · simp [z]
    have hz_le := (mem_producerOptimal_iff.mp hy_opt).2 z hz_feas
    have hz_rev : producerRevenue p z = ∑ v : V, p v (a : WithBot A) := by
      rw [producerRevenue_def]
      simp [z]
    linarith
  let Scov : Finset V := Finset.univ.filter fun v ↦ prefersAll pref v a C ∧ IsCovered pref p ε C v
  let Suncov : Finset V := Finset.univ.filter fun v ↦ ¬ IsCovered pref p ε C v
  have hsub_union : {v : V | prefersAll pref v a C} ⊆ (Scov : Set V) ∪ (Suncov : Set V) := by
    intro v hv
    by_cases hcov : IsCovered pref p ε C v
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hcov⟩))
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov⟩))
  have hncard_split :
      (Set.ncard {v : V | prefersAll pref v a C} : ℝ) ≤ (Scov.card : ℝ) + (Suncov.card : ℝ) := by
    have h1 : Set.ncard {v : V | prefersAll pref v a C} ≤
        Set.ncard ((Scov : Set V) ∪ (Suncov : Set V)) :=
      Set.ncard_le_ncard hsub_union (Scov.finite_toSet.union Suncov.finite_toSet)
    have h2 : Set.ncard ((Scov : Set V) ∪ (Suncov : Set V)) ≤
        Set.ncard (Scov : Set V) + Set.ncard (Suncov : Set V) :=
      Set.ncard_union_le _ _
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at h2
    exact_mod_cast h1.trans h2
  have huncov_eq : (Suncov.card : ℝ) = (Set.ncard {v : V | ¬ IsCovered pref p ε C v} : ℝ) := by
    have hcoe : (Suncov : Set V) = {v : V | ¬ IsCovered pref p ε C v} := by
      ext v
      simp [Suncov]
    rw [← hcoe, Set.ncard_coe_finset]
  have hcov_price : ∀ v ∈ Scov, 1 - ε < p v (a : WithBot A) := by
    intro v hv
    obtain ⟨hpref, hcov⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨c, hcC, hc_ge⟩ := isCovered_iff.mp hcov
    have hac : prefersExt pref v (a : WithBot A) (c : WithBot A) :=
      prefersExt_coe_coe.mpr ((prefersAll_iff.mp hpref) c hcC)
    exact high_price_of_gt_boundary hleo hε1.le
      (prefersExt_of_prefersExt_of_prefersExtLe hac hc_ge)
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hcov_bound : (Scov.card : ℝ) * (1 - ε) ≤ β * (Fintype.card V : ℝ) := by
    calc
      (Scov.card : ℝ) * (1 - ε) = ∑ _v ∈ Scov, (1 - ε) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Scov, p v (a : WithBot A) :=
            Finset.sum_le_sum fun v hv ↦ (hcov_price v hv).le
      _ ≤ ∑ v : V, p v (a : WithBot A) :=
            Finset.sum_le_univ_sum_of_nonneg fun v ↦ (hp_Icc v (a : WithBot A)).1
      _ ≤ β * (Fintype.card V : ℝ) := hprice_sum_le
  have hcov_div : (Scov.card : ℝ) ≤ β * (Fintype.card V : ℝ) / (1 - ε) :=
    (le_div_iff₀ h1ε_pos).mpr hcov_bound
  linarith

end SectionThreeLemmas

/-! ### Main existence theorems (`thm:undominate` and Corollary 3.1) -/

section MainTheorems

private lemma sum_worse_than_boundary_le_one_sub {V A : Type*} [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {β ε : ℝ} {μ : Measure ℝ}
    (hε1 : ε ≤ 1) (hμ : IsThresholdDist β ε μ)
    {x : V → WithBot A → ℝ} {y : A → ℝ} {p : V → WithBot A → ℝ}
    (hleo : IsLEO pref μ 1 x y p) (v : V) {S : Finset A}
    (hS : ∀ a ∈ S, prefersExt pref v (boundaryCandidate pref v (p v) ε) (a : WithBot A)) :
    ∑ a ∈ S, y a ≤ 1 - β := by
  have := hμ.isProbabilityMeasure
  have hμ_supp := hμ.ae_mem_Icc
  have hμ_cont := hμ.continuous_cdf
  have hμ_cdf := hμ.cdf_one_sub
  obtain ⟨_, hp_bot, _, _, hx_eq, _, _⟩ := (isLEO_def pref μ 1 x y p).mp hleo
  have hxy := (leo_lottery_eq hμ_supp hleo).2
  let D : A → Set ℝ := fun a ↦
    {b : ℝ | 0 ≤ b ∧ p v (a : WithBot A) ≤ b ∧
      ∀ z : WithBot A, prefersExt pref v z (a : WithBot A) → b < p v z}
  have hD_meas : ∀ a : A, MeasurableSet (D a) := fun a ↦ by
    have heq : D a = Set.Ici 0 ∩ Set.Ici (p v (a : WithBot A)) ∩
        ⋂ (z : WithBot A), ⋂ (_ : prefersExt pref v z (a : WithBot A)), Set.Iio (p v z) := by
      ext b
      simp [D, and_assoc]
    rw [heq]
    exact (measurableSet_Ici.inter measurableSet_Ici).inter
      (MeasurableSet.iInter fun z ↦ MeasurableSet.iInter fun _ ↦ measurableSet_Iio)
  have hD_prob : ∀ a : A, y a = μ.real (D a) := fun a ↦ by
    rw [← hxy v a, hx_eq v (a : WithBot A), randomDemandProb_def]
    refine measureReal_congr ?_
    filter_upwards [hμ_supp] with b hb
    have hle : p v ⊥ ≤ b := (hp_bot v).symm ▸ hb.1
    simp [D, hb.1, voterDemand_eq_iff hle]
  have hD_disj : Set.PairwiseDisjoint (S : Set A) D := by
    intro a₁ _ a₂ _ hne
    refine Set.disjoint_left.mpr fun b hb₁ hb₂ ↦ hne ?_
    have hle₁ : p v ⊥ ≤ b := (hp_bot v).symm ▸ hb₁.1
    have h1 : voterDemand pref v (p v) b = (a₁ : WithBot A) :=
      (voterDemand_eq_iff hle₁).mpr hb₁.2
    have h2 : voterDemand pref v (p v) b = (a₂ : WithBot A) :=
      (voterDemand_eq_iff hle₁).mpr hb₂.2
    exact WithBot.coe_injective (h1.symm.trans h2)
  have hD_sub : (⋃ a ∈ S, D a) ⊆ Set.Iio (1 - ε) := by
    intro b hb
    simp only [Set.mem_iUnion, exists_prop] at hb
    obtain ⟨a, haS, hbD⟩ := hb
    by_contra hnot
    have hb_ge : 1 - ε ≤ b := not_lt.mp hnot
    have hbd_le : p v (boundaryCandidate pref v (p v) ε) ≤ b :=
      (boundaryCandidate_price_le (hp_bot v) hε1).trans hb_ge
    have hpref_le := prefersExtLe_voterDemand (pref := pref) (v := v) hbd_le
    have hdem : voterDemand pref v (p v) b = (a : WithBot A) :=
      (voterDemand_eq_iff ((hp_bot v).symm ▸ hbD.1)).mpr hbD.2
    rw [hdem] at hpref_le
    exact prefersExt_irrefl pref v _ (prefersExt_of_prefersExt_of_prefersExtLe (hS a haS) hpref_le)
  calc
    ∑ a ∈ S, y a = ∑ a ∈ S, μ.real (D a) := Finset.sum_congr rfl fun a _ ↦ hD_prob a
    _ = μ.real (⋃ a ∈ S, D a) := (measureReal_biUnion_finset hD_disj fun a _ ↦ hD_meas a).symm
    _ ≤ μ.real (Set.Iio (1 - ε)) := measureReal_mono hD_sub
    _ = ProbabilityTheory.cdf μ (1 - ε) := measureReal_Iio_eq_cdf hμ_cont (1 - ε)
    _ = 1 - β := hμ_cdf

/-- **Theorem `thm:undominate` (`intro.tex:70-72`, `condorcet.tex:25, 176-189`)**: for every
$k \in \mathbb{N}$ and $\beta \in [0, 1]$, there exists a $(\beta + (1 - \beta)^k)$-undominated
committee of size at most $k$. -/
theorem exists_alpha_undominated {V A : Type*} [Fintype V] [Finite A]
    (pref : V → LinearOrder A) (k : ℕ) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ C : Finset A, C.card ≤ k ∧ IsAlphaUndominated pref (β + (1 - β) ^ k) C := by
  classical
  have := Fintype.ofFinite A
  by_cases hA : IsEmpty A
  · refine ⟨∅, Nat.zero_le k, fun a _ ↦ (IsEmpty.false a).elim⟩
  have hAne : Nonempty A := not_isEmpty_iff.mp hA
  by_cases htriv : k = 0 ∨ β = 0 ∨ β = 1
  · have hα_ge : 1 ≤ β + (1 - β) ^ k := by
      rcases htriv with rfl | rfl | rfl
      · linarith
      · norm_num
      · by_cases hk0 : k = 0
        · subst hk0; norm_num
        · rw [sub_self, zero_pow hk0]; linarith
    refine ⟨∅, Nat.zero_le k, ?_⟩
    rw [isAlphaUndominated_iff_real]
    intro a _
    have hcard : (Set.ncard {v : V | prefersAll pref v a ∅} : ℝ) ≤ (Fintype.card V : ℝ) := by
      have hle : Set.ncard {v : V | prefersAll pref v a ∅} ≤
          Set.ncard ((Finset.univ : Finset V) : Set V) :=
        Set.ncard_le_ncard (fun v _ ↦ Finset.mem_coe.mpr (Finset.mem_univ v)) (Set.toFinite _)
      rw [Set.ncard_coe_finset, Finset.card_univ] at hle
      exact Nat.cast_le.mpr hle
    exact hcard.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hα_ge)
  push Not at htriv
  obtain ⟨hk0, hβ_ne0, hβ_ne1⟩ := htriv
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ_ne0)
  have hβ_lt1 : β < 1 := lt_of_le_of_ne hβ1 hβ_ne1
  let α₀ : ℝ := β + (1 - β) ^ k
  let N : ℝ := (Fintype.card V : ℝ)
  let Δ : ℝ := (⌊α₀ * N⌋ : ℝ) + 1 - α₀ * N
  have hΔ_pos : 0 < Δ := sub_pos.mpr (Int.lt_floor_add_one (α₀ * N))
  let ε : ℝ := min (1 / 2 : ℝ) (Δ / (4 * (N + 1)))
  have hN_nonneg : 0 ≤ N := Nat.cast_nonneg _
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε1 : ε < 1 := lt_of_le_of_lt hε_le_half (by norm_num)
  have h1ε_half : 1 / 2 ≤ 1 - ε := by linarith
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hε_floor : (β / (1 - ε) + (1 - β) ^ k) * N < (⌊α₀ * N⌋ : ℝ) + 1 := by
    have hdiff : (β / (1 - ε) + (1 - β) ^ k) * N - α₀ * N = (β * ε / (1 - ε)) * N := by
      dsimp only [α₀]
      field_simp [h1ε_pos.ne']
      ring
    have hbound1 : β * ε / (1 - ε) ≤ 2 * ε := by
      have hnum : β * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hβ1 hε0.le
      have hdiv : β * ε / (1 - ε) ≤ ε / (1 / 2) :=
        div_le_div₀ hε0.le (by linarith) (by norm_num) h1ε_half
      linarith
    have hbound2 : (β * ε / (1 - ε)) * N ≤ 2 * ε * N :=
      mul_le_mul_of_nonneg_right hbound1 hN_nonneg
    have hε_le_Δ : ε ≤ Δ / (4 * (N + 1)) := min_le_right _ _
    have h2εN : 2 * ε * N < Δ := by
      have hN_lt : N < N + 1 := lt_add_one N
      calc
        2 * ε * N ≤ 2 * (Δ / (4 * (N + 1))) * N := by gcongr
        _ = (Δ / 2) * (N / (N + 1)) := by
              field_simp
              ring
        _ ≤ (Δ / 2) * 1 := by
              gcongr
              exact (div_le_one (by positivity)).mpr hN_lt.le
        _ = Δ / 2 := mul_one _
        _ < Δ := by linarith
    dsimp only [Δ] at h2εN
    linarith
  let μ := thresholdMeasure β ε
  have hμ : IsThresholdDist β ε μ := isThresholdDist_thresholdMeasure hβ_pos hβ_lt1 hε0 hε1
  have := hμ.isProbabilityMeasure
  obtain ⟨x, y, p, hleo⟩ :=
    exists_leo pref hμ.ae_mem_Icc hμ.continuous_cdf zero_lt_one
  have hy_nonneg : ∀ a : A, 0 ≤ y a := fun a ↦
    (((isLEO_def pref μ 1 x y p).mp hleo).2.2.2.1 a).1
  have hy_sum : ∑ a : A, y a = 1 := (leo_lottery_eq hμ.ae_mem_Icc hleo).1
  let badA : V → Finset A := fun v ↦
    Finset.univ.filter fun a : A ↦
      ¬ prefersExtLe pref v (a : WithBot A) (boundaryCandidate pref v (p v) ε)
  have hbad_sum : ∀ v : V, ∑ a ∈ badA v, y a ≤ 1 - β := fun v ↦ by
    refine sum_worse_than_boundary_le_one_sub hε1.le hμ hleo v fun a ha ↦ ?_
    exact not_prefersExtLe_iff.mp (Finset.mem_filter.mp ha).2
  have hbad_nonneg : ∀ v : V, 0 ≤ ∑ a ∈ badA v, y a := fun v ↦
    Finset.sum_nonneg fun a _ ↦ hy_nonneg a
  let W : (Fin k → A) → ℝ := fun w ↦ ∏ i : Fin k, y (w i)
  have hW_nonneg : ∀ w, 0 ≤ W w := fun w ↦ Finset.prod_nonneg fun i _ ↦ hy_nonneg (w i)
  have hW_sum : ∑ w : Fin k → A, W w = 1 := by
    calc
      ∑ w : Fin k → A, W w
          = ∏ _i : Fin k, ∑ a : A, y a := (Fintype.prod_sum fun (_ : Fin k) a ↦ y a).symm
      _ = 1 := by simp [hy_sum]
  let uncov : (Fin k → A) → ℝ := fun w ↦
    (Set.ncard {v : V | ¬ IsCovered pref p ε (Finset.univ.image w) v} : ℝ)
  have huncov_eq : ∀ w : Fin k → A,
      uncov w = ∑ v : V, if ∀ i : Fin k, w i ∈ badA v then (1 : ℝ) else 0 := by
    intro w
    have hset : {v : V | ¬ IsCovered pref p ε (Finset.univ.image w) v} =
        ((Finset.univ.filter fun v : V ↦ ∀ i : Fin k, w i ∈ badA v) : Set V) := by
      ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, isCovered_iff, Finset.mem_image, badA]
      constructor
      · intro h i hc
        exact h ⟨w i, ⟨i, rfl⟩, hc⟩
      · rintro h ⟨c, ⟨i, rfl⟩, hc⟩
        exact h i hc
    dsimp only [uncov]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
    push_cast
    rfl
  have hexp_bound :
      ∑ w : Fin k → A, W w * uncov w ≤ ∑ w : Fin k → A, W w * ((1 - β) ^ k * N) := by
    calc
      ∑ w : Fin k → A, W w * uncov w
          = ∑ w : Fin k → A, ∑ v : V,
              if ∀ i : Fin k, w i ∈ badA v then W w else 0 := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [huncov_eq w, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
      _ = ∑ v : V, ∑ w : Fin k → A,
            if ∀ i : Fin k, w i ∈ badA v then W w else 0 := Finset.sum_comm
      _ = ∑ v : V, ∑ w : Fin k → A,
            ∏ i : Fin k, (if w i ∈ badA v then y (w i) else 0) := by
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
            split_ifs with h
            · refine Finset.prod_congr rfl fun i _ ↦ ?_
              exact (ite_eq_left_iff.mpr fun hn ↦ (hn (h i)).elim).symm
            · push Not at h
              obtain ⟨i₀, hi₀⟩ := h
              exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
                (ite_eq_right_iff.mpr fun hc ↦ (hi₀ hc).elim)).symm
      _ = ∑ v : V, (∑ a ∈ badA v, y a) ^ k := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Fintype.prod_sum fun (_ : Fin k) a ↦ if a ∈ badA v then y a else 0]
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_ite_mem,
              Finset.univ_inter]
      _ ≤ ∑ _v : V, (1 - β) ^ k :=
            Finset.sum_le_sum fun v _ ↦ pow_le_pow_left₀ (hbad_nonneg v) (hbad_sum v) k
      _ = (1 - β) ^ k * N := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ = (∑ w : Fin k → A, W w) * ((1 - β) ^ k * N) := by rw [hW_sum, one_mul]
      _ = ∑ w : Fin k → A, W w * ((1 - β) ^ k * N) := Finset.sum_mul _ _ _
  have hw_ex : ∃ w : Fin k → A, uncov w ≤ (1 - β) ^ k * N := by
    by_contra hnot
    push Not at hnot
    have hpos_ex : ∃ w₀ : Fin k → A, 0 < W w₀ := by
      by_contra hnone
      push Not at hnone
      have hzero : ∀ w : Fin k → A, W w = 0 := fun w ↦ le_antisymm (hnone w) (hW_nonneg w)
      have hsum0 : ∑ w : Fin k → A, W w = 0 := Finset.sum_eq_zero fun w _ ↦ hzero w
      linarith
    obtain ⟨w₀, hw₀⟩ := hpos_ex
    have hlt_sum :
        ∑ w : Fin k → A, W w * ((1 - β) ^ k * N) < ∑ w : Fin k → A, W w * uncov w :=
      Finset.sum_lt_sum
        (fun w _ ↦ mul_le_mul_of_nonneg_left (hnot w).le (hW_nonneg w))
        ⟨w₀, Finset.mem_univ w₀, mul_lt_mul_of_pos_left (hnot w₀) hw₀⟩
    linarith
  obtain ⟨w, hw_bound⟩ := hw_ex
  refine ⟨Finset.univ.image w, Finset.card_image_le.trans (by simp), fun a _ ↦ ?_⟩
  have hlemma02 := card_prefersAll_le hε1 hμ hleo (Finset.univ.image w) a
  have hlt_real : (Set.ncard {v : V | prefersAll pref v a (Finset.univ.image w)} : ℝ) <
      (⌊α₀ * N⌋ : ℝ) + 1 := by
    calc
      (Set.ncard {v : V | prefersAll pref v a (Finset.univ.image w)} : ℝ)
          ≤ β * N / (1 - ε) + uncov w := hlemma02
      _ ≤ β * N / (1 - ε) + (1 - β) ^ k * N := add_le_add_right hw_bound _
      _ = (β / (1 - ε) + (1 - β) ^ k) * N := by ring
      _ < (⌊α₀ * N⌋ : ℝ) + 1 := hε_floor
  have hlt_int : ((Set.ncard {v : V | prefersAll pref v a (Finset.univ.image w)} : ℤ) : ℝ) <
      ((⌊α₀ * N⌋ + 1 : ℤ) : ℝ) := by
    push_cast
    exact hlt_real
  exact Int.lt_add_one_iff.mp (Int.cast_lt.mp hlt_int)

/-- Exact-size version of `exists_alpha_undominated`: when $k \le |A|$, there exists a
$(\beta + (1 - \beta)^k)$-undominated committee of exact cardinality $k$. -/
theorem exists_alpha_undominated_card_eq {V A : Type*} [Fintype V] [Fintype A]
    (pref : V → LinearOrder A) {k : ℕ} (hkA : k ≤ Fintype.card A)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ C : Finset A, C.card = k ∧ IsAlphaUndominated pref (β + (1 - β) ^ k) C := by
  obtain ⟨C₀, hC₀_card, hC₀_undom⟩ := exists_alpha_undominated pref k β hβ0 hβ1
  obtain ⟨C, hsub, hC_card⟩ := exists_superset_card_eq hC₀_card hkA
  exact ⟨C, hC_card, hC₀_undom.mono hsub⟩

/-- Every finite election admits a Condorcet winning set of at most 5 candidates (taking $k = 5$
and $\beta = 1/3$ in `exists_alpha_undominated`, since $1/3 + (2/3)^5 = 113/243 \le 1/2$). -/
theorem exists_five_condorcet_winning_set {V A : Type*} [Fintype V] [Finite A]
    (pref : V → LinearOrder A) :
    ∃ C : Finset A, C.card ≤ 5 ∧ IsCondorcetWinningSet pref C := by
  obtain ⟨C, hcard, hundom⟩ :=
    exists_alpha_undominated pref 5 (1 / 3) (by norm_num) (by norm_num)
  refine ⟨C, hcard, isCondorcetWinningSet_iff.mpr ?_⟩
  exact hundom.mono_alpha (by norm_num)

/-- Exact-size five-candidate Condorcet winning set existence: whenever $|A| \ge 5$, every finite
election admits a Condorcet winning set of exact cardinality 5. -/
theorem exists_five_condorcet_winning_set_card_eq {V A : Type*} [Fintype V] [Fintype A]
    (pref : V → LinearOrder A) (hA : 5 ≤ Fintype.card A) :
    ∃ C : Finset A, C.card = 5 ∧ IsCondorcetWinningSet pref C := by
  obtain ⟨C, hcard, hundom⟩ :=
    exists_alpha_undominated_card_eq pref hA (1 / 3) (by norm_num) (by norm_num)
  refine ⟨C, hcard, isCondorcetWinningSet_iff.mpr ?_⟩
  exact hundom.mono_alpha (by norm_num)

end MainTheorems

end Papers.arxiv_2506_22133
