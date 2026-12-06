module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donovan Snyder, "A Markov Chain Arising
   from the Hopf Square Map on a Non-cocommutative Quantum Group", arXiv:2510.05298,
   https://arxiv.org/abs/2510.05298. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.Azuma
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Martingale.Convergence
public import Papers.arxiv_2510_05298.GrowthChainBasics

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Martingale Asymptotics and Regime Bounds for Growth and Hopf-Square Chains

Formalizes the martingale construction and almost-sure asymptotic theorems of Snyder
(`arXiv:2510.05298v1`) for the generalized pure-growth Markov chain $X_n^\alpha$ and the
Hopf-square Markov chain $X_n$ with $\alpha(i) = q^i / (q^i + 1)$:

1. **Compensator & Martingales (Theorem 8, Eq. (10))**: defines the compensator
   sum $\tilde{h}(x) = \sum_{i=0}^{x-1} \alpha(i)/(1 - \alpha(i))$ and proves that
   $Y_n^\alpha = X_n^\alpha - n + \tilde{h}(X_n^\alpha)$ and
   $Y_n = X_n - n + (1 - q^{X_n})/(1 - q)$ are martingales with respect to the natural
   filtration of the chain.
2. **Supercritical Upper Bound (Theorem 10)**: for $q > 1$, uses optional-stopping mean
   conservation $\mathbb{E}[Y_n] = 0$, Markov's inequality, and Borel–Cantelli to prove
   $X_n \le C \ln n$ eventually almost surely.
3. **Subcritical Convergence & Lower Bound (Theorem 11)**: for $0 < q < 1$, uses
   Azuma–Hoeffding concentration (Eq. (12)) and Borel–Cantelli to prove
   $X_n \ge n - n^{1/2 + \delta} - (1 - q)^{-1}$ eventually a.s. for any $\delta > 0$,
   establishes uniform $L^2$ and $L^1$ boundedness of $Y_n$ via the increment variance identity
   $\mathbb{E}[(Y_{n+1} - Y_n)^2] = \mathbb{E}[q^{X_n}]$, applies Doob's martingale convergence
   theorem to obtain a measurable limit $Y$ with $X_n - n \to Y$ a.s. and $X_n \ge n - C$
   eventually a.s., and records the pathwise vs. deterministic quantifier distinction.
4. **Generalized Chain Asymptotics (Theorem 12)**: establishes the left inverse
   $\tilde{h}^{-1}$ on $\mathbb{N}$, the upper bound $X_n^\alpha \le \tilde{h}^{-1}(n^{2+\delta})$
   eventually a.s., and the almost-sure convergence $X_n^\alpha - n \to Y^\alpha$ under bounded
   expected compensator increments and a.s. convergence of $\tilde{h}(X_n^\alpha)$.

## Main declarations

* Compensator & martingales: `compensatorSum`, `compensatorSum_hopfAlpha`,
  `one_step_compensator_drift`, `growthMartingale`, `hopfMartingale`,
  `hopfMartingale_eq_growthMartingale`, `martingale_growthMartingale`,
  `martingale_hopfMartingale`.
* Supercritical & subcritical regimes: `hopfChain_supercritical_upper_bound`,
  `hopfChain_subcritical_azuma_lower_bound`, `hopfChain_subcritical_tendsto_atTop`,
  `hopfMartingale_sq_integral_succ`, `hopfMartingale_sq_integral_eq`,
  `hopfChain_subcritical_convergence`, `hopfChain_subcritical_lower_bound`,
  `hopfChain_not_ae_deterministic_C_lower_bound`, `hopfChain_not_ae_uniform_lower_bound`,
  `hopfChain_intro_asymptotics`.
* Generalized chain asymptotics: `compensatorInv`, `compensatorInv_compensatorSum`,
  `growthChain_compensatorSum_upper_bound`, `growthChain_general_upper_bound`,
  `growthMartingale_sq_integral_succ`, `growthMartingale_sq_integral_eq`,
  `growthChain_general_lower_asymptotics`.

## Source correspondence (`Hopf-Square.tex`)

* Introduction Theorem (Theorem 2, lines 177–183): `hopfChain_intro_asymptotics`.
* Theorem 8 & Eq. (9) / Corollary 9 & Eq. (10) (lines 380–413, 642–652): `compensatorSum`,
  `growthMartingale`, `martingale_growthMartingale`, `hopfMartingale`,
  `martingale_hopfMartingale`.
* Theorem 10 (lines 418–422, 654–684): `hopfChain_supercritical_upper_bound`.
* Theorem 11 & Eq. (12) (lines 424–434, 686–771):
  `hopfChain_subcritical_azuma_lower_bound`, `hopfChain_subcritical_convergence`,
  `hopfChain_subcritical_lower_bound`, `hopfChain_not_ae_uniform_lower_bound`.
* Theorem 12 (lines 438–451, 773–798): `compensatorInv`,
  `growthChain_compensatorSum_upper_bound`, `growthChain_general_upper_bound`,
  `growthChain_general_lower_asymptotics`.
-/

public section
namespace Papers.arxiv_2510_05298

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators Topology

namespace HopfSquare

/-! ### 1. Compensator sum and martingale theorems (Theorem 8, Corollary 9 / Eq. (10)) -/

section Martingales

/-- Compensator sum `\tilde{h}(x) = ∑_{i=0}^{x-1} α(i) / (1 - α(i))` for `X_n^α`. -/
@[expose] noncomputable def compensatorSum (α : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ i ∈ Finset.range x, α i / (1 - α i)

theorem compensatorSum_def (α : ℕ → ℝ) (x : ℕ) :
    compensatorSum α x = ∑ i ∈ Finset.range x, α i / (1 - α i) := rfl

@[simp, grind =] theorem compensatorSum_zero (α : ℕ → ℝ) :
    compensatorSum α 0 = 0 := by
  simp [compensatorSum_def]

@[simp, grind =] theorem compensatorSum_succ (α : ℕ → ℝ) (x : ℕ) :
    compensatorSum α (x + 1) = compensatorSum α x + α x / (1 - α x) := by
  simp [compensatorSum_def, Finset.sum_range_succ]

/-- For `0 ≤ α i < 1`, `compensatorSum α x` is nonnegative. -/
theorem compensatorSum_nonneg {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Ico 0 1) (x : ℕ) :
    0 ≤ compensatorSum α x :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (hα i).1 (sub_nonneg.mpr (hα i).2.le)

/-- For `0 < α i < 1` for all `i`, `compensatorSum α` is strictly increasing on `ℕ`. -/
theorem strictMono_compensatorSum {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Ioo 0 1) :
    StrictMono (compensatorSum α) :=
  strictMono_nat_of_lt_succ fun x ↦ by
    rw [compensatorSum_succ]
    linarith [div_pos (hα x).1 (sub_pos.mpr (hα x).2)]

/-- For `0 < α i < 1` for all `i`, `compensatorSum α` is injective on `ℕ`. -/
theorem injective_compensatorSum {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Ioo 0 1) :
    Function.Injective (compensatorSum α) :=
  (strictMono_compensatorSum hα).injective

/-- For `α(i) = q^i / (q^i + 1)` with `0 ≤ q` and `q ≠ 1`,
`compensatorSum (hopfAlpha q) x = (1 - q ^ x) / (1 - q)`. -/
theorem compensatorSum_hopfAlpha {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≠ 1) (x : ℕ) :
    compensatorSum (hopfAlpha q) x = (1 - q ^ x) / (1 - q) := by
  rw [compensatorSum_def]
  have hterm : ∀ i ∈ Finset.range x, hopfAlpha q i / (1 - hopfAlpha q i) = q ^ i := fun i _ ↦ by
    have hden : q ^ i + 1 ≠ 0 := by linarith [pow_nonneg hq0 i]
    rw [one_sub_hopfAlpha hq0 i, hopfAlpha_def]
    field_simp [hden]
  rw [Finset.sum_congr rfl hterm, geom_sum_eq hq1 x]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  field_simp [h1q, hq1']
  ring

/-- Algebraic one-step drift identity for `x + compensatorSum α x`. -/
theorem one_step_compensator_drift {α : ℕ → ℝ} {x : ℕ} (hx : α x ≠ 1) :
    α x * ((x : ℝ) + compensatorSum α x) +
      (1 - α x) * (((x + 1 : ℕ) : ℝ) + compensatorSum α (x + 1)) =
      (x : ℝ) + compensatorSum α x + 1 := by
  have h1 : 1 - α x ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [compensatorSum_succ]
  push_cast
  field_simp [h1]
  ring

/-- Martingale process `Y_n^α = X_n^α - n + compensatorSum α (X_n^α)` (Eq. (9)). -/
@[expose] noncomputable def growthMartingale (α : ℕ → ℝ) {Ω : Type*} (X : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (X n ω : ℝ) - (n : ℝ) + compensatorSum α (X n ω)

theorem growthMartingale_def (α : ℕ → ℝ) {Ω : Type*} (X : ℕ → Ω → ℕ) :
    growthMartingale α X = fun n ω ↦ (X n ω : ℝ) - (n : ℝ) + compensatorSum α (X n ω) := rfl

@[simp, grind =] theorem growthMartingale_apply (α : ℕ → ℝ) {Ω : Type*} (X : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    growthMartingale α X n ω = (X n ω : ℝ) - (n : ℝ) + compensatorSum α (X n ω) := rfl

/-- Martingale process `Y_n = X_n - n + (1 - q^{X_n}) / (1 - q)` (Eq. (10)). -/
@[expose] noncomputable def hopfMartingale (q : ℝ) {Ω : Type*} (X : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (X n ω : ℝ) - (n : ℝ) + (1 - q ^ (X n ω)) / (1 - q)

theorem hopfMartingale_def (q : ℝ) {Ω : Type*} (X : ℕ → Ω → ℕ) :
    hopfMartingale q X = fun n ω ↦ (X n ω : ℝ) - (n : ℝ) + (1 - q ^ (X n ω)) / (1 - q) := rfl

@[simp, grind =] theorem hopfMartingale_apply (q : ℝ) {Ω : Type*} (X : ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    hopfMartingale q X n ω = (X n ω : ℝ) - (n : ℝ) + (1 - q ^ (X n ω)) / (1 - q) := rfl

/-- For `0 ≤ q` and `q ≠ 1`, `hopfMartingale q X` equals `growthMartingale (hopfAlpha q) X`. -/
theorem hopfMartingale_eq_growthMartingale {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≠ 1)
    {Ω : Type*} (X : ℕ → Ω → ℕ) :
    hopfMartingale q X = growthMartingale (hopfAlpha q) X := by
  ext n ω
  simp only [hopfMartingale_apply, growthMartingale_apply, compensatorSum_hopfAlpha hq0 hq1]

/-- At `n = 0`, `growthMartingale α X 0 = 0` almost surely. -/
theorem growthMartingale_zero_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1} {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    growthMartingale α X 0 =ᵐ[μ] 0 := by
  filter_upwards [growthChain_ae_zero hX] with ω h0
  simp [growthMartingale_apply, h0]

section MartingaleProof

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma stronglyAdapted_growthMartingale (α : ℕ → ℝ) {X : ℕ → Ω → ℕ}
    (hX_m : ∀ n, StronglyMeasurable (X n)) :
    StronglyAdapted (Filtration.natural X hX_m) (growthMartingale α X) := fun n ↦ by
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) - (n : ℝ) + compensatorSum α k
  exact (continuous_of_discreteTopology (f := f)).comp_stronglyMeasurable
    (Filtration.stronglyAdapted_natural hX_m n)

private lemma integrable_growthMartingale {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1}
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) (n : ℕ) :
    Integrable (growthMartingale α X n) μ := by
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) - (n : ℝ) + compensatorSum α k
  exact integrable_comp_growthChain hX f n

private lemma condExp_growthMartingale_step {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1}
    (hα_lt : ∀ i, α i < 1) {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) (n : ℕ) :
    μ[growthMartingale α X (n + 1) - growthMartingale α X n | Filtration.natural X hX_m n]
      =ᵐ[μ] 0 := by
  let g : ℕ → ℝ := fun k ↦ (k : ℝ) + compensatorSum α k
  have hstep1 : growthMartingale α X (n + 1) = fun ω ↦ g (X (n + 1) ω) - ((n + 1 : ℕ) : ℝ) := by
    ext ω; simp only [growthMartingale_apply, g]; ring
  have hstep0 : growthMartingale α X n = fun ω ↦ g (X n ω) - (n : ℝ) := by
    ext ω; simp only [growthMartingale_apply, g]; ring
  have hce_sub := condExp_sub (integrable_growthMartingale hX (n + 1))
    (integrable_growthMartingale hX n) (Filtration.natural X hX_m n)
  have hce_next :
      μ[fun ω ↦ g (X (n + 1) ω) - ((n + 1 : ℕ) : ℝ) | Filtration.natural X hX_m n] =ᵐ[μ]
        μ[fun ω ↦ g (X (n + 1) ω) | Filtration.natural X hX_m n] -
          fun _ ↦ ((n + 1 : ℕ) : ℝ) := by
    have h := condExp_sub (integrable_comp_growthChain hX g (n + 1))
      (integrable_const (((n + 1 : ℕ) : ℝ))) (Filtration.natural X hX_m n)
    rw [condExp_const (Filtration.natural X hX_m |>.le n)] at h
    exact h
  rw [hstep1] at hce_sub ⊢
  have hce_cur : μ[growthMartingale α X n | Filtration.natural X hX_m n] =ᵐ[μ]
      growthMartingale α X n :=
    Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (Filtration.natural X hX_m |>.le n)
        (stronglyAdapted_growthMartingale α hX_m n) (integrable_growthMartingale hX n))
  filter_upwards [hce_sub, hce_next, hce_cur, condExp_growthChain hX_m hX g n] with
    ω h1 h2 h3 h4
  simp only [Pi.zero_apply, Pi.sub_apply] at h1 h2 h4 ⊢
  rw [h1, h2, h3, h4, hstep0]
  have hdrift := one_step_compensator_drift (x := X n ω) (hα_lt (X n ω)).ne
  dsimp only [g] at hdrift ⊢
  push_cast at hdrift ⊢
  linarith

/-- **Theorem 8**: for any pure-growth Markov chain `X` with `α i ∈ [0, 1)` for all
`i`, `growthMartingale α X` is a martingale with respect to the natural filtration of `X`. -/
theorem martingale_growthMartingale {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1}
    (hα_lt : ∀ i, α i < 1) {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    Martingale (growthMartingale α X) (Filtration.natural X hX_m) μ := by
  have hadp := stronglyAdapted_growthMartingale α hX_m
  have hint := integrable_growthMartingale hX
  have hstep := condExp_growthMartingale_step hα_lt hX_m hX
  refine martingale_iff.mpr ⟨?_, ?_⟩
  · refine supermartingale_of_condExp_sub_nonneg_nat hadp hint fun n ↦ ?_
    have hneg : growthMartingale α X n - growthMartingale α X (n + 1) =
        -(growthMartingale α X (n + 1) - growthMartingale α X n) := by
      ext ω; simp only [Pi.neg_apply, Pi.sub_apply, neg_sub]
    rw [hneg]
    filter_upwards [condExp_neg (growthMartingale α X (n + 1) - growthMartingale α X n)
      (Filtration.natural X hX_m n), hstep n] with ω h1 h2
    simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢
    linarith
  · refine submartingale_of_condExp_sub_nonneg_nat hadp hint fun n ↦ ?_
    filter_upwards [hstep n] with ω hω
    exact hω.ge

/-- **Corollary 9 / Eq. (10)**: for `0 ≤ q` with `q ≠ 1`, `hopfMartingale q X` is a martingale
with respect to the natural filtration of `X`. -/
theorem martingale_hopfMartingale {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≠ 1) {X : ℕ → Ω → ℕ}
    (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0) μ) :
    Martingale (hopfMartingale q X) (Filtration.natural X hX_m) μ := by
  rw [hopfMartingale_eq_growthMartingale hq0 hq1]
  exact martingale_growthMartingale (hopfAlpha_lt_one hq0) hX_m hX

end MartingaleProof

end Martingales

/-! ### 2. Supercritical upper bound (Theorem 10) -/

section Supercritical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma hopfMartingale_integral_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≠ 1)
    {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0) μ) (n : ℕ) :
    ∫ ω, hopfMartingale q X n ω ∂μ = 0 := by
  have hY := martingale_hopfMartingale hq0 hq1 hX_m hX
  have hint0 : ∫ ω, hopfMartingale q X n ω ∂μ = ∫ ω, hopfMartingale q X 0 ω ∂μ := by
    rw [← integral_condExp (Filtration.natural X hX_m |>.le 0)]
    exact integral_congr_ae (hY.2 0 n (Nat.zero_le n))
  rw [hint0, hopfMartingale_eq_growthMartingale hq0 hq1,
    integral_congr_ae (growthMartingale_zero_ae hX)]
  simp

private lemma integral_hopfGeom_le_nat {q : ℝ} (hq : 1 < q) {X : ℕ → Ω → ℕ}
    (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q (by linarith)) μ) (n : ℕ) :
    ∫ ω, (q ^ (X n ω) - 1) / (q - 1) ∂μ ≤ (n : ℝ) := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≠ 1 := hq.ne'
  have hid : ∀ ω, (q ^ (X n ω) - 1) / (q - 1) =
      hopfMartingale q X n ω - ((X n ω : ℝ) - (n : ℝ)) := fun ω ↦ by
    simp only [hopfMartingale_apply]
    have hneg : (q ^ (X n ω) - 1) / (q - 1) = (1 - q ^ (X n ω)) / (1 - q) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    linarith
  have hY := martingale_hopfMartingale hq0 hq1 hX_m hX
  have hintX : Integrable (fun ω ↦ (X n ω : ℝ)) μ :=
    integrable_comp_growthChain hX (fun k : ℕ ↦ (k : ℝ)) n
  have hsub1 : ∫ ω, (hopfMartingale q X n ω - ((X n ω : ℝ) - (n : ℝ))) ∂μ =
      (∫ ω, hopfMartingale q X n ω ∂μ) - ∫ ω, ((X n ω : ℝ) - (n : ℝ)) ∂μ :=
    integral_sub (hY.integrable n) (hintX.sub (integrable_const _))
  rw [integral_congr_ae (ae_of_all _ hid), hsub1,
    integral_sub hintX (integrable_const _), integral_const, probReal_univ, one_smul,
    hopfMartingale_integral_zero hq0 hq1 hX_m hX n]
  have hX_nonneg : 0 ≤ ∫ ω, (X n ω : ℝ) ∂μ := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  linarith

omit [IsProbabilityMeasure μ] in
private lemma borel_cantelli_eventually_lt {E : ℕ → Set Ω}
    (hsum : ∑' n, μ (E n) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, ω ∉ E n := by
  have hlim : μ (limsup E atTop) = 0 := MeasureTheory.measure_limsup_atTop_eq_zero hsum
  have hae : ∀ᵐ ω ∂μ, ω ∉ limsup E atTop := ae_iff.mpr (by simpa using hlim)
  filter_upwards [hae] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter] at hω
  simp only [Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, not_forall,
    not_exists] at hω
  exact hω

private lemma rpow_sub_five_halves_eq_inv (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) / (n : ℝ) ^ ((5 : ℝ) / 2) = ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3 : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hnpos _
  have h5 : (0 : ℝ) < (n : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hnpos _
  rw [div_eq_iff h5.ne', inv_mul_eq_div, eq_div_iff h3.ne']
  conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hnpos]
  norm_num

/-- **Theorem 10**: when `q > 1`, there exists a deterministic constant `C > 0`
such that almost surely `X_n ≤ C * Real.log n` for all sufficiently large `n`. -/
theorem hopfChain_supercritical_upper_bound {q : ℝ} (hq : 1 < q) {X : ℕ → Ω → ℕ}
    (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q (by linarith)) μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (X n ω : ℝ) ≤ C * Real.log n := by
  have hq0 : 0 ≤ q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq
  refine ⟨5 / Real.log q, div_pos (by norm_num) hlogq, ?_⟩
  let Z : ℕ → Ω → ℝ := fun n ω ↦ (q ^ (X n ω) - 1) / (q - 1)
  let E : ℕ → Set Ω := fun n ↦ {ω | (n : ℝ) ^ ((5 : ℝ) / 2) ≤ Z n ω}
  have hZ_nonneg : ∀ n ω, 0 ≤ Z n ω := fun n ω ↦
    div_nonneg (sub_nonneg.mpr (one_le_pow₀ hq.le)) (sub_nonneg.mpr hq.le)
  have hZ_int : ∀ n, Integrable (Z n) μ := fun n ↦
    integrable_comp_growthChain hX (fun k : ℕ ↦ (q ^ k - 1) / (q - 1)) n
  have hE_le : ∀ n : ℕ, 1 ≤ n → μ (E n) ≤ ENNReal.ofReal (((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlam : (0 : ℝ) < (n : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hnpos _
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hZ_nonneg n)) (hZ_int n)
      ((n : ℝ) ^ ((5 : ℝ) / 2))
    have hreal : μ.real (E n) ≤ ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
      have h1 : (n : ℝ) ^ ((5 : ℝ) / 2) * μ.real (E n) ≤ (n : ℝ) :=
        hmarkov.trans (integral_hopfGeom_le_nat hq hX_m hX n)
      have hdiv : μ.real (E n) ≤ (n : ℝ) / (n : ℝ) ^ ((5 : ℝ) / 2) := (le_div_iff₀' hlam).mpr h1
      exact hdiv.trans_eq (rpow_sub_five_halves_eq_inv n hn)
    calc μ (E n) = ENNReal.ofReal (μ.real (E n)) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := ENNReal.ofReal_le_ofReal hreal
  have hsum_rpow : Summable (fun n : ℕ ↦ ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hsum_E : ∑' n, μ (E n) ≠ ∞ := by
    let g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹)
    have hle : ∑' n, μ (E n) ≤ μ (E 0) + ∑' n, g n := by
      rw [tsum_eq_add_tsum_ite (0 : ℕ)]
      refine add_le_add le_rfl (tsum_le_tsum fun n : ℕ ↦ ?_)
      split_ifs with hn0
      · simp
      · exact hE_le n (Nat.one_le_iff_ne_zero.mpr hn0)
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ?_⟩) hle
    dsimp only [g]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_rpow]
    exact ENNReal.ofReal_ne_top
  filter_upwards [borel_cantelli_eventually_lt hsum_E] with ω ⟨N₀, hN₀⟩
  refine ⟨max N₀ (max 2 (Nat.ceil q + 1)), fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnq : Nat.ceil q + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hq_le_n : q ≤ (n : ℝ) := by
    have hceil : q ≤ (Nat.ceil q : ℝ) := Nat.le_ceil q
    have hcast : (Nat.ceil q + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnq
    linarith
  have hZ_lt : Z n ω < (n : ℝ) ^ ((5 : ℝ) / 2) := not_le.mp (hN₀ n hn0)
  have hq_pow_le : q ^ (X n ω) ≤ (n : ℝ) ^ (5 : ℕ) := by
    have h1 : q ^ (X n ω) = 1 + (q - 1) * Z n ω := by
      dsimp only [Z]
      have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
      field_simp [hq1']
      ring
    have hrpow : (n : ℝ) ^ ((5 : ℝ) / 2) ≤ (n : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast (n : ℝ) 3]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : 1 + (q - 1) * Z n ω ≤ (n : ℝ) ^ (3 : ℕ) + (n : ℝ) * (n : ℝ) ^ (3 : ℕ) := by
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := one_le_pow₀ (by linarith)
      have hq_sub : 0 ≤ q - 1 := sub_nonneg.mpr hq.le
      nlinarith [hZ_nonneg n ω]
    have h3 : (n : ℝ) ^ (3 : ℕ) + (n : ℝ) * (n : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) ^ (5 : ℕ) := by
      have hsq : 1 + (n : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
      calc (n : ℝ) ^ (3 : ℕ) + (n : ℝ) * (n : ℝ) ^ (3 : ℕ)
          = (n : ℝ) ^ (3 : ℕ) * (1 + (n : ℝ)) := by ring
        _ ≤ (n : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_left hsq (pow_nonneg hn_pos.le 3)
        _ = (n : ℝ) ^ (5 : ℕ) := by ring
    linarith
  have hlog_le : (X n ω : ℝ) * Real.log q ≤ 5 * Real.log n := by
    have h := Real.log_le_log (pow_pos (by linarith) _) hq_pow_le
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    exact h
  rw [div_mul_eq_mul_div, le_div_iff₀ hlogq]
  linarith

end Supercritical

/-! ### 3. Subcritical convergence and lower bound (Theorem 11, Eq. (12)) -/

section Subcritical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma hopfMartingale_step_cases {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≠ 1)
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0) μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ,
      (X (n + 1) ω = X n ω ∧ hopfMartingale q X (n + 1) ω - hopfMartingale q X n ω = -1) ∨
      (X (n + 1) ω = X n ω + 1 ∧
        hopfMartingale q X (n + 1) ω - hopfMartingale q X n ω = q ^ (X n ω)) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  filter_upwards [growthChain_ae_step hX] with ω hstep n
  rcases hstep n with h0 | h1
  · left
    refine ⟨h0, ?_⟩
    simp only [hopfMartingale_apply, h0, Nat.cast_add, Nat.cast_one]
    ring
  · right
    refine ⟨h1, ?_⟩
    simp only [hopfMartingale_apply, h1, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [h1q]
    ring

private lemma hopfMartingale_ae_abs_step_le_two {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0.le) μ) (n : ℕ) :
    ∀ᵐ ω ∂μ, |hopfMartingale q X (n + 1) ω - hopfMartingale q X n ω| ≤ 2 := by
  filter_upwards [hopfMartingale_step_cases hq0.le hq1.ne hX] with ω hω
  rcases hω n with ⟨_, h0⟩ | ⟨_, h1⟩
  · rw [h0]; norm_num
  · rw [h1, abs_of_nonneg (pow_nonneg hq0.le _)]
    exact (pow_le_one₀ hq0.le hq1.le).trans (by norm_num)

private lemma exp_neg_rpow_div_eight_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (-((n : ℝ) ^ (2 * δ) / 8)) ≤
      ((Nat.ceil (1 / δ)).factorial : ℝ) * 8 ^ (Nat.ceil (1 / δ)) * ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
  let m : ℕ := Nat.ceil (1 / δ)
  have hm_ge : 1 / δ ≤ (m : ℝ) := Nat.le_ceil _
  have h2dm : (2 : ℝ) ≤ 2 * δ * (m : ℝ) := by
    calc (2 : ℝ) = 2 * δ * (1 / δ) := by field_simp [hδ.ne']
      _ ≤ 2 * δ * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge (by positivity)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  set y : ℝ := (n : ℝ) ^ (2 * δ) / 8
  have hy : 0 ≤ y := div_nonneg (Real.rpow_nonneg hnpos.le _) (by norm_num)
  have hpow_exp : y ^ m / (m.factorial : ℝ) ≤ Real.exp y :=
    Real.pow_div_factorial_le_exp y hy m
  have hym_eq : y ^ m = ((n : ℝ) ^ (2 * δ)) ^ m / 8 ^ m := by
    dsimp only [y]; rw [div_pow]
  have hrpow_m : ((n : ℝ) ^ (2 * δ)) ^ m = (n : ℝ) ^ (2 * δ * (m : ℝ)) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (2 * δ)) m, ← Real.rpow_mul hnpos.le]
  have hn2_le : (n : ℝ) ^ (2 : ℕ) ≤ ((n : ℝ) ^ (2 * δ)) ^ m := by
    rw [hrpow_m, ← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn1 h2dm
  have hexp_ge : (n : ℝ) ^ (2 : ℕ) / ((m.factorial : ℝ) * 8 ^ m) ≤ Real.exp y := by
    calc (n : ℝ) ^ (2 : ℕ) / ((m.factorial : ℝ) * 8 ^ m)
        ≤ ((n : ℝ) ^ (2 * δ)) ^ m / ((m.factorial : ℝ) * 8 ^ m) :=
          div_le_div_of_nonneg_right hn2_le (by positivity)
      _ = y ^ m / (m.factorial : ℝ) := by rw [hym_eq]; ring
      _ ≤ Real.exp y := hpow_exp
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos y) (by positivity)]
  calc (((m.factorial : ℝ) * 8 ^ m) * ((n : ℝ) ^ (2 : ℕ))⁻¹)⁻¹
      = (n : ℝ) ^ (2 : ℕ) / ((m.factorial : ℝ) * 8 ^ m) := by
          rw [mul_inv, inv_inv, div_eq_inv_mul]
    _ ≤ Real.exp y := hexp_ge

private lemma summable_exp_neg_rpow_div_eight {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ (2 * δ) / 8))) := by
  let m : ℕ := Nat.ceil (1 / δ)
  have hsum2 :
      Summable (fun n : ℕ ↦
        (4 * ((m.factorial : ℝ) * 8 ^ m)) * (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
    ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective
      (add_left_injective 1)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_) hsum2
  by_cases hn0 : n = 0
  · subst hn0
    have hpow0 : (0 : ℝ) ^ (2 * δ) = 0 := Real.zero_rpow (by positivity)
    simp only [Nat.cast_zero, hpow0, zero_div, neg_zero, Real.exp_zero, zero_add, Nat.cast_one,
      one_pow, inv_one, mul_one]
    have hfac1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have h8_1 : (1 : ℝ) ≤ (8 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have h := exp_neg_rpow_div_eight_le hδ n hn
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      linarith
    have hsq_le : ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 4 * (n : ℝ) ^ (2 : ℕ) := by nlinarith
    have hinv : (4 * (n : ℝ) ^ (2 : ℕ))⁻¹ ≤ (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ :=
      inv_anti₀ (by positivity) hsq_le
    rw [mul_inv] at hinv
    have hC : 0 ≤ (m.factorial : ℝ) * 8 ^ m := by positivity
    nlinarith

private lemma eLpNorm_one_le_of_sq_integral_le [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) {B : ℝ} (hB0 : 0 ≤ B) (hsq_int : Integrable (fun ω ↦ (f ω) ^ 2) μ)
    (hB : ∫ ω, (f ω) ^ 2 ∂μ ≤ B) :
    eLpNorm f 1 μ ≤ (Real.toNNReal (B + 1) : ℝ≥0∞) := by
  have hnorm_eq := ofReal_integral_norm_eq_lintegral_eNorm hf
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, ← hnorm_eq,
    ENNReal.coe_nnreal_eq, Real.coe_toNNReal (B + 1) (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  set c : ℝ := ∫ ω, ‖f ω‖ ∂μ
  have hquad_int : Integrable (fun ω ↦ (‖f ω‖ - c) ^ 2) μ := by
    have heq : (fun ω ↦ (‖f ω‖ - c) ^ 2) =
        fun ω ↦ ((f ω) ^ 2 - (2 * c) * ‖f ω‖) + c ^ 2 := by
      ext ω; simp only [Real.norm_eq_abs]; rw [sub_sq, _root_.sq_abs]; ring
    rw [heq]
    exact (hsq_int.sub (hf.norm.const_mul (2 * c))).add (integrable_const (c ^ 2))
  have hnonneg : 0 ≤ ∫ ω, (‖f ω‖ - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ ω, (‖f ω‖ - c) ^ 2 ∂μ = ∫ ω, (f ω) ^ 2 ∂μ - c ^ 2 := by
    have heq : (fun ω ↦ (‖f ω‖ - c) ^ 2) =
        fun ω ↦ ((f ω) ^ 2 - (2 * c) * ‖f ω‖) + c ^ 2 := by
      ext ω; simp only [Real.norm_eq_abs]; rw [sub_sq, _root_.sq_abs]; ring
    have hint_12 : Integrable (fun ω ↦ (f ω) ^ 2 - (2 * c) * ‖f ω‖) μ :=
      hsq_int.sub (hf.norm.const_mul (2 * c))
    rw [heq, integral_add hint_12 (integrable_const (c ^ 2)),
      integral_sub hsq_int (hf.norm.const_mul (2 * c)), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    dsimp only [c]
    ring
  nlinarith

private noncomputable def liminfReal (u : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (Filter.liminf (fun n ↦ ((u n ω : ℝ) : EReal)) atTop).toReal

private lemma measurable_liminfReal {u : ℕ → Ω → ℝ} (hu : ∀ n, Measurable (u n)) :
    Measurable (liminfReal u) :=
  measurable_ereal_toReal.comp
    (Measurable.liminf fun n ↦ measurable_coe_real_ereal.comp (hu n))

omit [MeasurableSpace Ω] in
private lemma tendsto_liminfReal_of_tendsto {u : ℕ → Ω → ℝ} {ω : Ω} {c : ℝ}
    (hc : Tendsto (fun n ↦ u n ω) atTop (𝓝 c)) :
    Tendsto (fun n ↦ u n ω) atTop (𝓝 (liminfReal u ω)) := by
  have he : Tendsto (fun n ↦ ((u n ω : ℝ) : EReal)) atTop (𝓝 (c : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hc
  have hlim : liminfReal u ω = c := by
    dsimp only [liminfReal]
    rw [he.liminf_eq, EReal.toReal_coe]
  rwa [hlim]

section SubcriticalProb

variable [IsProbabilityMeasure μ]

private lemma hopfChain_azuma_tail_prob {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0.le) μ)
    (δ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    μ.real {ω | hopfMartingale q X n ω - hopfMartingale q X 0 ω ≤
        -((n : ℝ) ^ ((1 : ℝ) / 2 + δ))} ≤
      Real.exp (-((n : ℝ) ^ (2 * δ) / 8)) := by
  have hY := martingale_hopfMartingale hq0.le hq1.ne hX_m hX
  have hbound : ∀ k < n, ∀ᵐ ω ∂μ, |hopfMartingale q X (k + 1) ω - hopfMartingale q X k ω| ≤ 2 :=
    fun k _ ↦ hopfMartingale_ae_abs_step_le_two hq0 hq1 hX k
  have hazuma := hY.submartingale.measureReal_sub_le_neg_le_exp_const (p := 2) (by norm_num)
    n hbound (ε := (n : ℝ) ^ ((1 : ℝ) / 2 + δ)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine hazuma.trans_eq ?_
  congr 1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : ((n : ℝ) ^ ((1 : ℝ) / 2 + δ)) ^ 2 = (n : ℝ) ^ (1 + 2 * δ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2 + δ)) 2, ← Real.rpow_mul hnpos.le]
    congr 1
    ring
  have hsplit : (n : ℝ) ^ (1 + 2 * δ) = (n : ℝ) ^ (2 * δ) * (n : ℝ) := by
    conv_rhs => rhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hnpos, add_comm]
  rw [hsq, hsplit]
  field_simp [hnpos.ne']
  ring

/-- **Eq. (12)**: for `0 < q < 1` and any `δ > 0`, almost surely
`X_n ≥ n - n^{1/2 + δ} - (1 - q)^{-1}` for all sufficiently large `n`. -/
theorem hopfChain_subcritical_azuma_lower_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0.le) μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
      (n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / 2 + δ) - 1 / (1 - q) ≤ (X n ω : ℝ) := by
  let E : ℕ → Set Ω := fun n ↦
    {ω | hopfMartingale q X n ω - hopfMartingale q X 0 ω ≤ -((n : ℝ) ^ ((1 : ℝ) / 2 + δ))}
  have hsum : ∑' n, μ (E n) ≠ ∞ := by
    let g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.exp (-((n : ℝ) ^ (2 * δ) / 8)))
    have hle : ∑' n, μ (E n) ≤ μ (E 0) + ∑' n, g n := by
      rw [tsum_eq_add_tsum_ite (0 : ℕ)]
      refine add_le_add le_rfl (tsum_le_tsum fun n : ℕ ↦ ?_)
      split_ifs with hn0
      · simp
      · calc μ (E n) = ENNReal.ofReal (μ.real (E n)) :=
              (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          _ ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) ^ (2 * δ) / 8))) :=
              ENNReal.ofReal_le_ofReal (hopfChain_azuma_tail_prob hq0 hq1 hX_m hX δ n
                (Nat.one_le_iff_ne_zero.mpr hn0))
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ?_⟩) hle
    dsimp only [g]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
      (summable_exp_neg_rpow_div_eight hδ)]
    exact ENNReal.ofReal_ne_top
  have hY0 : hopfMartingale q X 0 =ᵐ[μ] 0 := by
    rw [hopfMartingale_eq_growthMartingale hq0.le hq1.ne]
    exact growthMartingale_zero_ae hX
  filter_upwards [borel_cantelli_eventually_lt hsum, hY0] with ω ⟨N, hN⟩ h0
  refine ⟨N, fun n hn ↦ ?_⟩
  have hgt : -((n : ℝ) ^ ((1 : ℝ) / 2 + δ)) < hopfMartingale q X n ω - hopfMartingale q X 0 ω :=
    not_le.mp (hN n hn)
  simp only [Pi.zero_apply] at h0
  rw [h0, sub_zero, hopfMartingale_apply] at hgt
  have hgeom_le : (1 - q ^ (X n ω)) / (1 - q) ≤ 1 / (1 - q) :=
    div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0.le _)) (sub_pos.mpr hq1).le
  linarith

/-- For `0 < q < 1`, `X_n → ∞` almost surely as `n → ∞`. -/
theorem hopfChain_subcritical_tendsto_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0.le) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop atTop := by
  have ht_sub : Tendsto (fun n : ℕ ↦ (n : ℝ) - (n : ℝ) ^ ((3 : ℝ) / 4) - 1 / (1 - q))
      atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (n : ℝ) ^ (-(1 / 4 : ℝ))) - 1 / (1 - q))
        atTop atTop := by
      have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
      have hfactor : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
      exact (Filter.Tendsto.atTop_mul_pos zero_lt_one tendsto_natCast_atTop_atTop
        hfactor).atTop_add tendsto_const_nhds
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow : (n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnpos]
      norm_num
    linarith [mul_sub (n : ℝ) 1 ((n : ℝ) ^ (-(1 / 4 : ℝ)))]
  have hsub := hopfChain_subcritical_azuma_lower_bound hq0 hq1 hX_m hX (δ := 1 / 4) (by norm_num)
  filter_upwards [hsub] with ω ⟨N, hN⟩
  refine tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' atTop ?_ ht_sub)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hexp : ((1 : ℝ) / 2 + 1 / 4 : ℝ) = (3 : ℝ) / 4 := by norm_num
  simpa only [hexp] using hN n hn

private lemma integrable_hopfMartingale_sq {q : ℝ} (hq0 : 0 ≤ q)
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0) μ) (n : ℕ) :
    Integrable (fun ω ↦ (hopfMartingale q X n ω) ^ 2) μ := by
  let f : ℕ → ℝ := fun k ↦ ((k : ℝ) - (n : ℝ) + (1 - q ^ k) / (1 - q)) ^ 2
  exact integrable_comp_growthChain hX f n

private lemma hopfMartingale_cross_integral_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≠ 1)
    {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0) μ) (n : ℕ) :
    ∫ ω, hopfMartingale q X n ω * (hopfMartingale q X (n + 1) ω - hopfMartingale q X n ω) ∂μ =
      0 := by
  let ℱ := Filtration.natural X hX_m
  let Y := hopfMartingale q X
  have hY := martingale_hopfMartingale hq0 hq1 hX_m hX
  have hD_int : Integrable (Y (n + 1) - Y n) μ := (hY.integrable (n + 1)).sub (hY.integrable n)
  have hYD_int : Integrable (Y n * (Y (n + 1) - Y n)) μ := by
    let f : ℕ → ℝ := fun k ↦ (k : ℝ) - (n : ℝ) + (1 - q ^ k) / (1 - q)
    let B : ℝ := ∑ k ∈ Finset.range (n + 1), |f k|
    have hB : ∀ᵐ ω ∂μ, ‖Y n ω‖ ≤ B := by
      filter_upwards [growthChain_ae_le hX] with ω hω
      simpa only [Real.norm_eq_abs, Y, hopfMartingale_apply, f] using
        Finset.single_le_sum (f := fun k ↦ |f k|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hω n)))
    exact hD_int.bdd_mul (hY.stronglyAdapted n |>.mono (ℱ.le n) |>.aestronglyMeasurable) hB
  have hce := condExp_mul_of_stronglyMeasurable_left (hY.stronglyAdapted n) hYD_int hD_int
  have hD_ce : μ[Y (n + 1) - Y n | ℱ n] =ᵐ[μ] 0 := by
    dsimp only [Y]
    rw [hopfMartingale_eq_growthMartingale hq0 hq1]
    exact condExp_growthMartingale_step (hopfAlpha_lt_one hq0) hX_m hX n
  change ∫ ω, (Y n * (Y (n + 1) - Y n)) ω ∂μ = 0
  rw [← integral_condExp (ℱ.le n) (f := Y n * (Y (n + 1) - Y n))]
  have hae0 : μ[Y n * (Y (n + 1) - Y n) | ℱ n] =ᵐ[μ] 0 := by
    filter_upwards [hce, hD_ce] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, mul_zero]
  rw [integral_congr_ae hae0]
  simp

/-- **One-step `L²` increment identity**:
`𝔼[Y_{n+1}^2] = 𝔼[Y_n^2] + 𝔼[q^{X_n}]`. -/
theorem hopfMartingale_sq_integral_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≠ 1)
    {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0) μ) (n : ℕ) :
    ∫ ω, (hopfMartingale q X (n + 1) ω) ^ 2 ∂μ =
      ∫ ω, (hopfMartingale q X n ω) ^ 2 ∂μ + ∫ ω, q ^ (X n ω) ∂μ := by
  let ℱ := Filtration.natural X hX_m
  let Y := hopfMartingale q X
  have hexp : ∀ ω, (Y (n + 1) ω) ^ 2 =
      (Y n ω) ^ 2 + 2 * (Y n ω * (Y (n + 1) ω - Y n ω)) + (Y (n + 1) ω - Y n ω) ^ 2 :=
    fun ω ↦ by ring
  have hint_sq_n : Integrable (fun ω ↦ (Y n ω) ^ 2) μ := integrable_hopfMartingale_sq hq0 hX n
  have hint_sq_n1 : Integrable (fun ω ↦ (Y (n + 1) ω) ^ 2) μ :=
    integrable_hopfMartingale_sq hq0 hX (n + 1)
  have hint_inc_sq : Integrable (fun ω ↦ (Y (n + 1) ω - Y n ω) ^ 2) μ := by
    have hae_le : ∀ᵐ ω ∂μ, ‖(Y (n + 1) ω - Y n ω) ^ 2‖ ≤ 1 + q ^ (2 * X n ω) := by
      filter_upwards [hopfMartingale_step_cases hq0 hq1 hX] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      rcases hω n with ⟨_, h0⟩ | ⟨_, h1⟩
      · rw [h0]; norm_num; exact pow_nonneg hq0 _
      · rw [h1, ← pow_mul, mul_comm (X n ω) 2]
        linarith
    have hae_meas : AEStronglyMeasurable (fun ω ↦ (Y (n + 1) ω - Y n ω) ^ 2) μ := by
      have hY := martingale_hopfMartingale hq0 hq1 hX_m hX
      exact (((hY.stronglyAdapted (n + 1)).sub
        ((hY.stronglyAdapted n).mono (ℱ.mono (Nat.le_succ n)))).mono (ℱ.le (n + 1)) |>.pow 2)
        |>.aestronglyMeasurable
    exact (integrable_comp_growthChain hX (fun k : ℕ ↦ 1 + q ^ (2 * k)) n).mono' hae_meas hae_le
  have hint_cross : Integrable (fun ω ↦ 2 * (Y n ω * (Y (n + 1) ω - Y n ω))) μ := by
    have hdiff : (fun ω ↦ 2 * (Y n ω * (Y (n + 1) ω - Y n ω))) =
        (fun ω ↦ (Y (n + 1) ω) ^ 2) - (fun ω ↦ (Y n ω) ^ 2) -
          (fun ω ↦ (Y (n + 1) ω - Y n ω) ^ 2) := by
      ext ω; simp only [Pi.sub_apply]; ring
    rw [hdiff]
    exact (hint_sq_n1.sub hint_sq_n).sub hint_inc_sq
  have hinc_exp : ∫ ω, (Y (n + 1) ω - Y n ω) ^ 2 ∂μ = ∫ ω, q ^ (X n ω) ∂μ := by
    have hae_lin : (fun ω ↦ (Y (n + 1) ω - Y n ω) ^ 2) =ᵐ[μ]
        fun ω ↦ 1 + (q ^ (2 * X n ω) - 1) * ((X (n + 1) ω : ℝ) - (X n ω : ℝ)) := by
      filter_upwards [hopfMartingale_step_cases hq0 hq1 hX] with ω hω
      rcases hω n with ⟨hx0, hy0⟩ | ⟨hx1, hy1⟩
      · rw [hx0, hy0]; simp
      · rw [hx1, hy1, ← pow_mul, mul_comm (X n ω) 2]
        push_cast
        ring
    let D : Ω → ℝ := fun ω ↦ (X (n + 1) ω : ℝ) - (X n ω : ℝ)
    let C : Ω → ℝ := fun ω ↦ q ^ (2 * X n ω) - 1
    have hD_int : Integrable D μ :=
      (integrable_comp_growthChain hX (fun k : ℕ ↦ (k : ℝ)) (n + 1)).sub
        (integrable_comp_growthChain hX (fun k : ℕ ↦ (k : ℝ)) n)
    have hCD_int : Integrable (C * D) μ := by
      have hae_eq : C * D =ᵐ[μ] fun ω ↦ (Y (n + 1) ω - Y n ω) ^ 2 - 1 := by
        filter_upwards [hae_lin] with ω hω
        simp only [Pi.mul_apply]
        linarith
      exact (hint_inc_sq.sub (integrable_const 1)).congr hae_eq.symm
    have hC_meas : StronglyMeasurable[ℱ n] C :=
      (continuous_of_discreteTopology (f := fun k : ℕ ↦ q ^ (2 * k) - 1)).comp_stronglyMeasurable
        (Filtration.stronglyAdapted_natural hX_m n)
    have hD_ce : μ[D | ℱ n] =ᵐ[μ] fun ω ↦ (q ^ (X n ω) + 1)⁻¹ := by
      have hsub := condExp_sub
        (integrable_comp_growthChain hX (fun k : ℕ ↦ (k : ℝ)) (n + 1))
        (integrable_comp_growthChain hX (fun k : ℕ ↦ (k : ℝ)) n) (ℱ n)
      have hcur : μ[fun ω ↦ (X n ω : ℝ) | ℱ n] =ᵐ[μ] fun ω ↦ (X n ω : ℝ) :=
        Filter.EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable (ℱ.le n)
            (continuous_of_discreteTopology.comp_stronglyMeasurable
              (Filtration.stronglyAdapted_natural hX_m n))
            (integrable_comp_growthChain hX (fun k : ℕ ↦ (k : ℝ)) n))
      filter_upwards [hsub, hcur,
        condExp_growthChain hX_m hX (fun k : ℕ ↦ (k : ℝ)) n] with ω h1 h2 h3
      have hD_eq : μ[D | ℱ n] ω =
          (μ[fun ω ↦ (X (n + 1) ω : ℝ) | ℱ n] - μ[fun ω ↦ (X n ω : ℝ) | ℱ n]) ω := h1
      simp only [Pi.sub_apply] at hD_eq
      rw [hD_eq, h2, h3, one_sub_hopfAlpha hq0 (X n ω), hopfAlpha_def]
      have hden : q ^ (X n ω) + 1 ≠ 0 := by linarith [pow_nonneg hq0 (X n ω)]
      push_cast
      field_simp [hden]
      ring
    have hae_lin' : (fun ω ↦ (Y (n + 1) ω - Y n ω) ^ 2) =ᵐ[μ] fun ω ↦ 1 + (C * D) ω := hae_lin
    rw [integral_congr_ae hae_lin', integral_add (integrable_const 1) hCD_int,
      integral_const, probReal_univ, one_smul, ← integral_condExp (ℱ.le n) (f := C * D)]
    have hce_prod : μ[C * D | ℱ n] =ᵐ[μ] fun ω ↦ q ^ (X n ω) - 1 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hC_meas hCD_int hD_int, hD_ce] with
        ω h1 h2
      simp only [Pi.mul_apply, C] at h1 ⊢
      rw [h1, h2]
      have hden : q ^ (X n ω) + 1 ≠ 0 := by linarith [pow_nonneg hq0 (X n ω)]
      have hpow2 : q ^ (2 * X n ω) = (q ^ (X n ω)) ^ 2 := by rw [mul_comm, pow_mul]
      rw [hpow2]
      field_simp [hden]
      ring
    have hsub1 : ∫ ω, (q ^ (X n ω) - 1) ∂μ = (∫ ω, q ^ (X n ω) ∂μ) - 1 := by
      rw [integral_sub (integrable_comp_growthChain hX (fun k : ℕ ↦ q ^ k) n)
          (integrable_const 1),
        integral_const, probReal_univ, one_smul]
    rw [integral_congr_ae hce_prod, hsub1]
    ring
  have hint_eq : ∫ ω, (Y (n + 1) ω) ^ 2 ∂μ =
      ∫ ω, ((Y n ω) ^ 2 + 2 * (Y n ω * (Y (n + 1) ω - Y n ω)) +
        (Y (n + 1) ω - Y n ω) ^ 2) ∂μ :=
    integral_congr_ae (ae_of_all _ hexp)
  have hint_12 : Integrable (fun ω ↦ (Y n ω) ^ 2 + 2 * (Y n ω * (Y (n + 1) ω - Y n ω))) μ :=
    hint_sq_n.add hint_cross
  rw [hint_eq, integral_add hint_12 hint_inc_sq,
    integral_add hint_sq_n hint_cross, integral_const_mul,
    hopfMartingale_cross_integral_zero hq0 hq1 hX_m hX n, hinc_exp]
  ring

/-- **Variance formula**: `𝔼[Y_n^2] = ∑_{i=0}^{n-1} 𝔼[q^{X_i}]`. -/
theorem hopfMartingale_sq_integral_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≠ 1)
    {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0) μ) (n : ℕ) :
    ∫ ω, (hopfMartingale q X n ω) ^ 2 ∂μ = ∑ i ∈ Finset.range n, ∫ ω, q ^ (X i ω) ∂μ := by
  induction n with
  | zero =>
    have h0 : hopfMartingale q X 0 =ᵐ[μ] 0 := by
      rw [hopfMartingale_eq_growthMartingale hq0 hq1]
      exact growthMartingale_zero_ae hX
    have h0sq : (fun ω ↦ (hopfMartingale q X 0 ω) ^ 2) =ᵐ[μ] 0 :=
      h0.mono fun ω hω ↦ by simp only [Pi.zero_apply] at hω ⊢; rw [hω]; norm_num
    rw [integral_congr_ae h0sq]
    simp
  | succ n ih =>
    rw [hopfMartingale_sq_integral_succ hq0 hq1 hX_m hX n, ih, Finset.sum_range_succ]

private lemma integral_q_pow_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0.le) μ) (i : ℕ) (hi : 1 ≤ i) :
    ∫ ω, q ^ (X i ω) ∂μ ≤
      Real.exp (-((i : ℝ) ^ ((1 : ℝ) / 2) / 8)) +
        Real.rpow q ((i : ℝ) - (i : ℝ) ^ ((3 : ℝ) / 4) - 1 / (1 - q)) := by
  let t : ℝ := (i : ℝ) - (i : ℝ) ^ ((3 : ℝ) / 4) - 1 / (1 - q)
  let A : Set Ω := {ω | (X i ω : ℝ) ≤ t}
  have hA_meas : MeasurableSet A :=
    measurableSet_le (measurable_from_top.comp (hX_m i).measurable) measurable_const
  have hint_q : Integrable (fun ω ↦ q ^ (X i ω)) μ :=
    integrable_comp_growthChain hX (fun k : ℕ ↦ q ^ k) i
  rw [← integral_add_compl hA_meas hint_q]
  have hY0 : hopfMartingale q X 0 =ᵐ[μ] 0 := by
    rw [hopfMartingale_eq_growthMartingale hq0.le hq1.ne]
    exact growthMartingale_zero_ae hX
  have hA_prob : μ.real A ≤ Real.exp (-((i : ℝ) ^ ((1 : ℝ) / 2) / 8)) := by
    let B : Set Ω :=
      {ω | hopfMartingale q X i ω - hopfMartingale q X 0 ω ≤ -((i : ℝ) ^ ((3 : ℝ) / 4))}
    have hA_sub : A ∩ {ω | hopfMartingale q X 0 ω = 0} ⊆ B := by
      intro ω hmem
      obtain ⟨hω, h0⟩ := hmem
      simp only [Set.mem_ofPred_eq, A, t, B] at hω h0 ⊢
      rw [h0, sub_zero, hopfMartingale_apply]
      have hgeom_le : (1 - q ^ (X i ω)) / (1 - q) ≤ 1 / (1 - q) :=
        div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0.le _)) (sub_pos.mpr hq1).le
      linarith
    have hA_ae : A =ᵐ[μ] (A ∩ {ω | hopfMartingale q X 0 ω = 0} : Set Ω) := by
      filter_upwards [hY0] with ω h0
      simp only [Pi.zero_apply] at h0
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun hω ↦ ⟨hω, h0⟩, fun hmem ↦ hmem.1⟩
    rw [measureReal_congr hA_ae]
    have htail := hopfChain_azuma_tail_prob hq0 hq1 hX_m hX (1 / 4) i hi
    have h12 : (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    have h34 : ((1 : ℝ) / 2 + 1 / 4 : ℝ) = 3 / 4 := by norm_num
    rw [h12, h34] at htail
    exact (measureReal_mono hA_sub).trans htail
  have h_on_A : ∫ ω in A, q ^ (X i ω) ∂μ ≤ Real.exp (-((i : ℝ) ^ ((1 : ℝ) / 2) / 8)) := by
    calc ∫ ω in A, q ^ (X i ω) ∂μ
        ≤ ∫ _ in A, (1 : ℝ) ∂μ :=
          setIntegral_mono_on hint_q.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
            hA_meas fun ω _ ↦ pow_le_one₀ hq0.le hq1.le
      _ = μ.real A := by simp [Measure.real]
      _ ≤ Real.exp (-((i : ℝ) ^ ((1 : ℝ) / 2) / 8)) := hA_prob
  have h_on_Ac : ∫ ω in Aᶜ, q ^ (X i ω) ∂μ ≤ Real.rpow q t := by
    have hbound : ∀ ω ∈ Aᶜ, q ^ (X i ω) ≤ Real.rpow q t := fun ω hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, A] at hω
      rw [← Real.rpow_natCast q (X i ω)]
      exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hω.le
    calc ∫ ω in Aᶜ, q ^ (X i ω) ∂μ
        ≤ ∫ _ in Aᶜ, Real.rpow q t ∂μ :=
          setIntegral_mono_on hint_q.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
            hA_meas.compl hbound
      _ = Real.rpow q t * μ.real Aᶜ := by simp [Measure.real, mul_comm]
      _ ≤ Real.rpow q t * 1 :=
          mul_le_mul_of_nonneg_left measureReal_le_one (Real.rpow_nonneg hq0.le _)
      _ = Real.rpow q t := mul_one _
  exact add_le_add h_on_A h_on_Ac

private lemma summable_rpow_drift {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun i : ℕ ↦ Real.rpow q ((i : ℝ) - (i : ℝ) ^ ((3 : ℝ) / 4) - 1 / (1 - q))) := by
  let I₀ : ℕ := max 16 (Nat.ceil (6 / (1 - q)) + 1)
  rw [← summable_nat_add_iff I₀]
  have hgeom : Summable (fun k : ℕ ↦ (Real.rpow q ((1 : ℝ) / 3)) ^ (k + I₀)) :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg hq0.le _)
      (Real.rpow_lt_one hq0.le hq1 (by norm_num))).comp_injective (add_left_injective I₀)
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg hq0.le _) (fun k ↦ ?_) hgeom
  set i : ℕ := k + I₀
  have hi16 : 16 ≤ i := le_trans (le_max_left _ _) (Nat.le_add_left I₀ k)
  have hiceil : Nat.ceil (6 / (1 - q)) + 1 ≤ i :=
    le_trans (le_max_right _ _) (Nat.le_add_left I₀ k)
  have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi_ge16 : (16 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi16
  have h34 : (i : ℝ) ^ ((3 : ℝ) / 4) ≤ (i : ℝ) / 2 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
    have hrpow : ((i : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = (i : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((i : ℝ) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hipos.le]
      norm_num
    rw [hrpow]
    nlinarith [pow_nonneg hipos.le 3]
  have hconst : 1 / (1 - q) ≤ (i : ℝ) / 6 := by
    have h1 : 6 / (1 - q) ≤ (Nat.ceil (6 / (1 - q)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (6 / (1 - q)) + 1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hiceil
    have h6 : 6 / (1 - q) ≤ (i : ℝ) := by linarith
    have hdiv6 : 1 / (1 - q) = (6 / (1 - q)) / 6 := by ring
    linarith
  have hexp_ge : (1 / 3 : ℝ) * (i : ℝ) ≤ (i : ℝ) - (i : ℝ) ^ ((3 : ℝ) / 4) - 1 / (1 - q) := by
    linarith
  have hpow_eq : (Real.rpow q ((1 : ℝ) / 3)) ^ i = Real.rpow q ((1 / 3 : ℝ) * (i : ℝ)) := by
    change (q ^ ((1 : ℝ) / 3)) ^ i = q ^ ((1 / 3 : ℝ) * (i : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, mul_comm]
  rw [hpow_eq]
  exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hexp_ge

private lemma hopfMartingale_sq_integral_bdd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0.le) μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∫ ω, (hopfMartingale q X n ω) ^ 2 ∂μ ≤ B := by
  let a : ℕ → ℝ := fun i ↦
    Real.exp (-((i : ℝ) ^ ((1 : ℝ) / 2) / 8)) +
      Real.rpow q ((i : ℝ) - (i : ℝ) ^ ((3 : ℝ) / 4) - 1 / (1 - q))
  have hexp_sum : Summable (fun i : ℕ ↦ Real.exp (-((i : ℝ) ^ ((1 : ℝ) / 2) / 8))) := by
    have h := summable_exp_neg_rpow_div_eight (by norm_num : (0 : ℝ) < 1 / 4)
    have h12 : (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    simpa only [h12] using h
  have ha_sum : Summable a := hexp_sum.add (summable_rpow_drift hq0 hq1)
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦
    add_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hq0.le _)
  refine ⟨1 + ∑' i, a i, by linarith [(tsum_nonneg ha_nonneg : 0 ≤ ∑' i, a i)], fun n ↦ ?_⟩
  rw [hopfMartingale_sq_integral_eq hq0.le hq1.ne hX_m hX n]
  cases n with
  | zero => simp; linarith [(tsum_nonneg ha_nonneg : 0 ≤ ∑' i, a i)]
  | succ m =>
    rw [Finset.sum_range_succ']
    have h0_le : ∫ ω, q ^ (X 0 ω) ∂μ ≤ 1 := by
      calc ∫ ω, q ^ (X 0 ω) ∂μ
          ≤ ∫ _, (1 : ℝ) ∂μ :=
            integral_mono (integrable_comp_growthChain hX (fun k : ℕ ↦ q ^ k) 0)
              (integrable_const 1) fun _ ↦ pow_le_one₀ hq0.le hq1.le
        _ = 1 := by simp [probReal_univ]
    have hrest : ∑ k ∈ Finset.range m, ∫ ω, q ^ (X (k + 1) ω) ∂μ ≤ ∑' i, a i := by
      calc ∑ k ∈ Finset.range m, ∫ ω, q ^ (X (k + 1) ω) ∂μ
          ≤ ∑ k ∈ Finset.range m, a (k + 1) :=
            Finset.sum_le_sum fun k _ ↦
              integral_q_pow_le hq0 hq1 hX_m hX (k + 1) (Nat.succ_pos k)
        _ ≤ ∑ i ∈ Finset.range (m + 1), a i := by
            rw [Finset.sum_range_succ']
            linarith [ha_nonneg 0]
        _ ≤ ∑' i, a i := ha_sum.sum_le_tsum (Finset.range (m + 1)) fun i _ ↦ ha_nonneg i
    linarith

/-- **Theorem 11 (almost-sure convergence)**: when `0 < q < 1`, there exists a
measurable random variable `Y : Ω → ℝ` such that `X_n - n → Y` almost surely as `n → ∞`. -/
theorem hopfChain_subcritical_convergence {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0.le) μ) :
    ∃ Y : Ω → ℝ, Measurable Y ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (X n ω : ℝ) - (n : ℝ)) atTop (𝓝 (Y ω)) := by
  let M := hopfMartingale q X
  have hM := martingale_hopfMartingale hq0.le hq1.ne hX_m hX
  obtain ⟨B, hB0, hB⟩ := hopfMartingale_sq_integral_bdd hq0 hq1 hX_m hX
  have hL1 : ∀ n, eLpNorm (M n) 1 μ ≤ (Real.toNNReal (B + 1) : ℝ≥0∞) := fun n ↦
    eLpNorm_one_le_of_sq_integral_le (hM.integrable n) hB0
      (integrable_hopfMartingale_sq hq0.le hX n) (hB n)
  have hM_conv := hM.submartingale.exists_ae_tendsto_of_bdd
    ((iSup_le hL1).trans_lt ENNReal.coe_lt_top)
  let D : ℕ → Ω → ℝ := fun n ω ↦ (X n ω : ℝ) - (n : ℝ)
  have hD_meas : ∀ n, Measurable (D n) := fun n ↦
    (measurable_from_top.comp (hX_m n).measurable).sub measurable_const
  refine ⟨liminfReal D, measurable_liminfReal hD_meas, ?_⟩
  filter_upwards [hM_conv, hopfChain_subcritical_tendsto_atTop hq0 hq1 hX_m hX] with
    ω ⟨c, hc⟩ hX_inf
  have hq_zero : Tendsto (fun n ↦ q ^ (X n ω)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp hX_inf
  have hgeom_conv : Tendsto (fun n ↦ (1 - q ^ (X n ω)) / (1 - q)) atTop (𝓝 (1 / (1 - q))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_zero).div_const (1 - q)
  have hD_conv : Tendsto (fun n ↦ D n ω) atTop (𝓝 (c - 1 / (1 - q))) := by
    have heq : (fun n ↦ D n ω) = fun n ↦ M n ω - (1 - q ^ (X n ω)) / (1 - q) := by
      ext n; simp only [D, M, hopfMartingale_apply]; ring
    rw [heq]
    exact hc.sub hgeom_conv
  exact tendsto_liminfReal_of_tendsto hD_conv

/-- **Theorem 11 (pathwise linear lower bound)**: when `0 < q < 1`, almost surely
there exist `C : ℝ` and `N : ℕ` (independent of `n`) such that `X_n ≥ n - C` for all `n ≥ N`. -/
theorem hopfChain_subcritical_lower_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0.le) μ) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) - C ≤ (X n ω : ℝ) := by
  obtain ⟨Y, _, hconv⟩ := hopfChain_subcritical_convergence hq0 hq1 hX_m hX
  filter_upwards [hconv] with ω hω
  rw [Metric.tendsto_atTop] at hω
  obtain ⟨N, hN⟩ := hω 1 zero_lt_one
  refine ⟨|Y ω| + 1, N, fun n hn ↦ ?_⟩
  have hdist := hN n hn
  rw [Real.dist_eq, abs_lt] at hdist
  have hneg : -|Y ω| ≤ Y ω := neg_abs_le (Y ω)
  linarith

omit [IsProbabilityMeasure μ] in
/-- **Quantifier-order remark on Theorem 11 (deterministic `C`, pathwise `N`)**: for `0 < q < 1`,
no *deterministic* constant `C : ℝ` satisfies `∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, n - C ≤ X n ω`,
because `ℙ(X_M = 0) = 2^{-M} > 0` and `X_n ≤ n - M` for all `n ≥ M` on `{X_M = 0}`. -/
theorem hopfChain_not_ae_deterministic_C_lower_bound {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1)
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0.le) μ) :
    ¬ ∃ C : ℝ, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) - C ≤ (X n ω : ℝ) := by
  rintro ⟨C, hae⟩
  obtain ⟨M, hMC⟩ := exists_nat_gt C
  have hprob : μ.real {ω | X M ω = 0} = (1 / 2 : ℝ) ^ M := by
    rw [hopfChain_dist hq0.le hX M 0]
    have hfilt : failureConfigs M 0 = {fun _ ↦ M} := by
      ext y
      simp only [mem_failureConfigs_iff, Finset.mem_singleton, add_zero]
      refine ⟨fun hy ↦ funext fun i ↦ ?_, fun hy ↦ by
        rw [hy]; change ∑ _ : Fin 1, M = M; rw [Fin.sum_univ_one]⟩
      rw [Fin.fin_one_eq_zero i]
      change ∑ j : Fin 1, y j = M at hy
      rw [Fin.sum_univ_one] at hy
      exact hy
    rw [hfilt, Finset.sum_singleton, TauCeti.qPochhammer_zero]
    simp
    norm_num
  have hpos : 0 < μ {ω | X M ω = 0} := by
    by_contra h0
    have hzero : μ {ω | X M ω = 0} = 0 := le_antisymm (not_lt.mp h0) bot_le
    have hr : μ.real {ω | X M ω = 0} = 0 := by simp [Measure.real, hzero]
    rw [hprob] at hr
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) M]
  have hgood : ∀ᵐ ω ∂μ, (∃ N : ℕ, ∀ n ≥ N, (n : ℝ) - C ≤ (X n ω : ℝ)) ∧
      (∀ n : ℕ, X (n + 1) ω = X n ω ∨ X (n + 1) ω = X n ω + 1) :=
    hae.and (growthChain_ae_step hX)
  have hnot_sub : ¬ ({ω | X M ω = 0} ⊆
      {ω | ¬ ((∃ N : ℕ, ∀ n ≥ N, (n : ℝ) - C ≤ (X n ω : ℝ)) ∧
        (∀ n : ℕ, X (n + 1) ω = X n ω ∨ X (n + 1) ω = X n ω + 1))}) := by
    intro hsub
    have hle0 : μ {ω | X M ω = 0} ≤ 0 := (measure_mono hsub).trans (ae_iff.mp hgood).le
    exact not_lt.mpr hle0 hpos
  rw [Set.not_subset] at hnot_sub
  obtain ⟨ω, hXM, hmem⟩ := hnot_sub
  simp only [Set.mem_ofPred_eq, not_not] at hmem
  simp only [Set.mem_ofPred_eq] at hXM
  rcases hmem with ⟨⟨N, hN⟩, hstep⟩
  have hle_step : ∀ k : ℕ, X (M + k) ω ≤ k := by
    intro k
    induction k with
    | zero => simpa using hXM.le
    | succ k ih =>
      rcases hstep (M + k) with h0 | h1
      · rw [← Nat.add_assoc, h0]; omega
      · rw [← Nat.add_assoc, h1]; omega
  let n : ℕ := max N M
  have h1 : (n : ℝ) - C ≤ (X n ω : ℝ) := hN n (le_max_left N M)
  have h2 : X n ω ≤ n - M := by
    have hnm : M + (n - M) = n := Nat.add_sub_of_le (le_max_right N M)
    simpa [hnm] using hle_step (n - M)
  have h2r : (X n ω : ℝ) ≤ (n : ℝ) - (M : ℝ) := by
    have : (X n ω : ℝ) ≤ ((n - M : ℕ) : ℝ) := Nat.cast_le.mpr h2
    rwa [Nat.cast_sub (le_max_right N M)] at this
  linarith

omit [IsProbabilityMeasure μ] in
/-- **Quantifier-order remark on Theorem 11**: for `0 < q < 1`, no *deterministic* pair
`(C, N)` satisfies `X_n ≥ n - C` almost surely for all `n ≥ N`, because `ℙ(X_M = 0) = 2^{-M} > 0`
for arbitrarily large `M`. -/
theorem hopfChain_not_ae_uniform_lower_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0.le) μ) :
    ¬ ∃ (C : ℝ) (N : ℕ), ∀ᵐ ω ∂μ, ∀ n ≥ N, (n : ℝ) - C ≤ (X n ω : ℝ) :=
  fun ⟨C, N, hae⟩ ↦
    hopfChain_not_ae_deterministic_C_lower_bound hq0 hq1 hX ⟨C, hae.mono fun _ h ↦ ⟨N, h⟩⟩

/-- **Second Introduction Theorem (lines 177–183)**: summarizes the logarithmic upper bound for
`q > 1` and pathwise linear lower bound for `0 < q < 1`. -/
theorem hopfChain_intro_asymptotics {q : ℝ} (hq0 : 0 < q)
    {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq0.le) μ) :
    (1 < q → ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (X n ω : ℝ) ≤ C * Real.log n) ∧
    (q < 1 → ∀ᵐ ω ∂μ, ∃ D : ℝ, ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) - D ≤ (X n ω : ℝ)) :=
  ⟨fun hgt ↦ hopfChain_supercritical_upper_bound hgt hX_m hX,
   fun hlt ↦ hopfChain_subcritical_lower_bound hq0 hlt hX_m hX⟩

end SubcriticalProb

end Subcritical

/-! ### 4. Generalized upper and lower asymptotics (Theorem 12) -/

section Generalized

/-- Left inverse `\tilde{h}^{-1}(y)` of `compensatorSum α` on `ℕ`, returning the unique `x : ℕ`
with `compensatorSum α x ≤ y < compensatorSum α (x + 1)` whenever `y` is dominated by the range
of `compensatorSum α` and `0 ≤ y`. -/
@[expose] noncomputable def compensatorInv (α : ℕ → ℝ) (y : ℝ) : ℕ := by
  classical
  exact if h : ∃ x : ℕ, y < compensatorSum α (x + 1) then Nat.find h else 0

theorem compensatorInv_def (α : ℕ → ℝ) (y : ℝ) :
    compensatorInv α y = by
      classical
      exact if h : ∃ x : ℕ, y < compensatorSum α (x + 1) then Nat.find h else 0 := rfl

/-- When `α i ∈ (0, 1)` for all `i`, `compensatorInv α` is a two-sided left inverse to
`compensatorSum α` on `ℕ`. -/
theorem compensatorInv_compensatorSum {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Ioo 0 1) (x : ℕ) :
    compensatorInv α (compensatorSum α x) = x := by
  classical
  have hmono := strictMono_compensatorSum hα
  have hex : ∃ m : ℕ, compensatorSum α x < compensatorSum α (m + 1) :=
    ⟨x, hmono (Nat.lt_succ_self x)⟩
  rw [compensatorInv_def, dite_eq_left_of_eq_true (eq_true hex)]
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    exact Nat.find_min hex hgt (hmono (Nat.lt_succ_self x))
  · have hspec : compensatorSum α x < compensatorSum α (Nat.find hex + 1) := Nat.find_spec hex
    exact Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp hspec)

/-- When `α i ∈ (0, 1)` for all `i` and `y` is dominated by `compensatorSum α (m + 1)` for some
`m`, `compensatorSum α x ≤ y` implies `x ≤ compensatorInv α y`. -/
theorem le_compensatorInv_of_le {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Ioo 0 1) {x : ℕ} {y : ℝ}
    (hxy : compensatorSum α x ≤ y) (hub : ∃ m : ℕ, y < compensatorSum α (m + 1)) :
    x ≤ compensatorInv α y := by
  classical
  have hmono := strictMono_compensatorSum hα
  rw [compensatorInv_def, dite_eq_left_of_eq_true (eq_true hub)]
  have hlt : compensatorSum α x < compensatorSum α (Nat.find hub + 1) :=
    hxy.trans_lt (Nat.find_spec hub)
  exact Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp hlt)

/-- **Unboundedness witness for Theorem 12**: there exists `α : ℕ → (0, 1)` whose
compensator sum stays strictly below `1`, so `n^{2 + δ}` (`n ≥ 1`) never lies below the range of
`compensatorSum α` without an unboundedness hypothesis. -/
theorem compensatorSum_bounded_counterexample :
    ∃ α : ℕ → ℝ, (∀ i, α i ∈ Set.Ioo 0 1) ∧ ∀ x, compensatorSum α x < 1 := by
  refine ⟨fun i ↦ (1 : ℝ) / ((2 : ℝ) ^ (i + 1) + 1), fun i ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · positivity
  · have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := one_le_pow₀ (by norm_num)
    exact (div_lt_one (by positivity)).mpr (by linarith)
  · have hsum : compensatorSum (fun i ↦ (1 : ℝ) / ((2 : ℝ) ^ (i + 1) + 1)) x =
        1 - 1 / (2 : ℝ) ^ x := by
      induction x with
      | zero => simp
      | succ k ih =>
        rw [compensatorSum_succ, ih]
        have hk : (2 : ℝ) ^ k ≠ 0 := by positivity
        have hk1 : (2 : ℝ) ^ (k + 1) + 1 ≠ 0 := by positivity
        have hstep : ((1 : ℝ) / ((2 : ℝ) ^ (k + 1) + 1)) /
            (1 - (1 : ℝ) / ((2 : ℝ) ^ (k + 1) + 1)) = 1 / (2 : ℝ) ^ (k + 1) := by
          field_simp [hk1]
          ring
        rw [hstep, pow_succ]
        field_simp [hk]
        ring
    rw [hsum]
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ x := by positivity
    linarith

section GeneralizedProb

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma growthMartingale_step_cases {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1}
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ,
      (X (n + 1) ω = X n ω ∧ growthMartingale α X (n + 1) ω - growthMartingale α X n ω = -1) ∨
      (X (n + 1) ω = X n ω + 1 ∧
        growthMartingale α X (n + 1) ω - growthMartingale α X n ω =
          α (X n ω) / (1 - α (X n ω))) := by
  filter_upwards [growthChain_ae_step hX] with ω hstep n
  rcases hstep n with h0 | h1
  · left
    refine ⟨h0, ?_⟩
    simp only [growthMartingale_apply, h0, Nat.cast_add, Nat.cast_one]
    ring
  · right
    refine ⟨h1, ?_⟩
    simp only [growthMartingale_apply, h1, Nat.cast_add, Nat.cast_one, compensatorSum_succ]
    ring

private lemma growthMartingale_cross_integral_zero {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1}
    (hα_lt : ∀ i, α i < 1) {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) (n : ℕ) :
    ∫ ω, growthMartingale α X n ω *
        (growthMartingale α X (n + 1) ω - growthMartingale α X n ω) ∂μ = 0 := by
  let ℱ := Filtration.natural X hX_m
  let Y := growthMartingale α X
  have hY := martingale_growthMartingale hα_lt hX_m hX
  have hD_int : Integrable (Y (n + 1) - Y n) μ := (hY.integrable (n + 1)).sub (hY.integrable n)
  have hYD_int : Integrable (Y n * (Y (n + 1) - Y n)) μ := by
    let f : ℕ → ℝ := fun k ↦ (k : ℝ) - (n : ℝ) + compensatorSum α k
    let B : ℝ := ∑ k ∈ Finset.range (n + 1), |f k|
    have hB : ∀ᵐ ω ∂μ, ‖Y n ω‖ ≤ B := by
      filter_upwards [growthChain_ae_le hX] with ω hω
      simpa only [Real.norm_eq_abs, Y, growthMartingale_apply, f] using
        Finset.single_le_sum (f := fun k ↦ |f k|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hω n)))
    exact hD_int.bdd_mul (hY.stronglyAdapted n |>.mono (ℱ.le n) |>.aestronglyMeasurable) hB
  have hce := condExp_mul_of_stronglyMeasurable_left (hY.stronglyAdapted n) hYD_int hD_int
  have hD_ce := condExp_growthMartingale_step hα_lt hX_m hX n
  change ∫ ω, (Y n * (Y (n + 1) - Y n)) ω ∂μ = 0
  rw [← integral_condExp (ℱ.le n) (f := Y n * (Y (n + 1) - Y n))]
  have hae0 : μ[Y n * (Y (n + 1) - Y n) | ℱ n] =ᵐ[μ] 0 := by
    filter_upwards [hce, hD_ce] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, mul_zero]
  rw [integral_congr_ae hae0]
  simp

/-- **One-step `L²` increment identity for `growthMartingale`**:
`𝔼[(Y_{n+1}^α)^2] = 𝔼[(Y_n^α)^2] + 𝔼[α(X_n^α) / (1 - α(X_n^α))]`. -/
theorem growthMartingale_sq_integral_succ {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1}
    (hα_lt : ∀ i, α i < 1) {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) (n : ℕ) :
    ∫ ω, (growthMartingale α X (n + 1) ω) ^ 2 ∂μ =
      ∫ ω, (growthMartingale α X n ω) ^ 2 ∂μ + ∫ ω, α (X n ω) / (1 - α (X n ω)) ∂μ := by
  let ℱ := Filtration.natural X hX_m
  let Y := growthMartingale α X
  let r : ℕ → ℝ := fun k ↦ α k / (1 - α k)
  have hexp : ∀ ω, (Y (n + 1) ω) ^ 2 =
      (Y n ω) ^ 2 + 2 * (Y n ω * (Y (n + 1) ω - Y n ω)) + (Y (n + 1) ω - Y n ω) ^ 2 :=
    fun ω ↦ by ring
  have hint_sq_n : Integrable (fun ω ↦ (Y n ω) ^ 2) μ :=
    integrable_comp_growthChain hX (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) + compensatorSum α k) ^ 2) n
  have hint_sq_n1 : Integrable (fun ω ↦ (Y (n + 1) ω) ^ 2) μ :=
    integrable_comp_growthChain hX
      (fun k : ℕ ↦ ((k : ℝ) - ((n + 1 : ℕ) : ℝ) + compensatorSum α k) ^ 2) (n + 1)
  have hint_inc_sq : Integrable (fun ω ↦ (Y (n + 1) ω - Y n ω) ^ 2) μ := by
    have hae_le : ∀ᵐ ω ∂μ, ‖(Y (n + 1) ω - Y n ω) ^ 2‖ ≤ 1 + (r (X n ω)) ^ 2 := by
      filter_upwards [growthMartingale_step_cases hX] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      rcases hω n with ⟨_, h0⟩ | ⟨_, h1⟩
      · rw [h0]; norm_num; exact sq_nonneg _
      · rw [h1]; dsimp only [r]; linarith
    have hae_meas : AEStronglyMeasurable (fun ω ↦ (Y (n + 1) ω - Y n ω) ^ 2) μ := by
      have hY := martingale_growthMartingale hα_lt hX_m hX
      exact (((hY.stronglyAdapted (n + 1)).sub
        ((hY.stronglyAdapted n).mono (ℱ.mono (Nat.le_succ n)))).mono (ℱ.le (n + 1)) |>.pow 2)
        |>.aestronglyMeasurable
    exact (integrable_comp_growthChain hX (fun k : ℕ ↦ 1 + (r k) ^ 2) n).mono' hae_meas hae_le
  have hint_cross : Integrable (fun ω ↦ 2 * (Y n ω * (Y (n + 1) ω - Y n ω))) μ := by
    have hdiff : (fun ω ↦ 2 * (Y n ω * (Y (n + 1) ω - Y n ω))) =
        (fun ω ↦ (Y (n + 1) ω) ^ 2) - (fun ω ↦ (Y n ω) ^ 2) -
          (fun ω ↦ (Y (n + 1) ω - Y n ω) ^ 2) := by
      ext ω; simp only [Pi.sub_apply]; ring
    rw [hdiff]
    exact (hint_sq_n1.sub hint_sq_n).sub hint_inc_sq
  have hinc_exp : ∫ ω, (Y (n + 1) ω - Y n ω) ^ 2 ∂μ = ∫ ω, r (X n ω) ∂μ := by
    have hae_lin : (fun ω ↦ (Y (n + 1) ω - Y n ω) ^ 2) =ᵐ[μ]
        fun ω ↦ 1 + ((r (X n ω)) ^ 2 - 1) * ((X (n + 1) ω : ℝ) - (X n ω : ℝ)) := by
      filter_upwards [growthMartingale_step_cases hX] with ω hω
      rcases hω n with ⟨hx0, hy0⟩ | ⟨hx1, hy1⟩
      · rw [hx0, hy0]; simp
      · rw [hx1, hy1]; dsimp only [r]; push_cast; ring
    let D : Ω → ℝ := fun ω ↦ (X (n + 1) ω : ℝ) - (X n ω : ℝ)
    let C : Ω → ℝ := fun ω ↦ (r (X n ω)) ^ 2 - 1
    have hD_int : Integrable D μ :=
      (integrable_comp_growthChain hX (fun k : ℕ ↦ (k : ℝ)) (n + 1)).sub
        (integrable_comp_growthChain hX (fun k : ℕ ↦ (k : ℝ)) n)
    have hCD_int : Integrable (C * D) μ := by
      have hae_eq : C * D =ᵐ[μ] fun ω ↦ (Y (n + 1) ω - Y n ω) ^ 2 - 1 := by
        filter_upwards [hae_lin] with ω hω
        simp only [Pi.mul_apply]
        linarith
      exact (hint_inc_sq.sub (integrable_const 1)).congr hae_eq.symm
    have hC_meas : StronglyMeasurable[ℱ n] C :=
      (continuous_of_discreteTopology (f := fun k : ℕ ↦ (r k) ^ 2 - 1)).comp_stronglyMeasurable
        (Filtration.stronglyAdapted_natural hX_m n)
    have hD_ce : μ[D | ℱ n] =ᵐ[μ] fun ω ↦ 1 - α (X n ω) := by
      have hsub := condExp_sub
        (integrable_comp_growthChain hX (fun k : ℕ ↦ (k : ℝ)) (n + 1))
        (integrable_comp_growthChain hX (fun k : ℕ ↦ (k : ℝ)) n) (ℱ n)
      have hcur : μ[fun ω ↦ (X n ω : ℝ) | ℱ n] =ᵐ[μ] fun ω ↦ (X n ω : ℝ) :=
        Filter.EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable (ℱ.le n)
            (continuous_of_discreteTopology.comp_stronglyMeasurable
              (Filtration.stronglyAdapted_natural hX_m n))
            (integrable_comp_growthChain hX (fun k : ℕ ↦ (k : ℝ)) n))
      filter_upwards [hsub, hcur,
        condExp_growthChain hX_m hX (fun k : ℕ ↦ (k : ℝ)) n] with ω h1 h2 h3
      have hD_eq : μ[D | ℱ n] ω =
          (μ[fun ω ↦ (X (n + 1) ω : ℝ) | ℱ n] - μ[fun ω ↦ (X n ω : ℝ) | ℱ n]) ω := h1
      simp only [Pi.sub_apply] at hD_eq
      rw [hD_eq, h2, h3]
      push_cast
      ring
    have hae_lin' : (fun ω ↦ (Y (n + 1) ω - Y n ω) ^ 2) =ᵐ[μ] fun ω ↦ 1 + (C * D) ω := hae_lin
    rw [integral_congr_ae hae_lin', integral_add (integrable_const 1) hCD_int,
      integral_const, probReal_univ, one_smul, ← integral_condExp (ℱ.le n) (f := C * D)]
    have hce_prod : μ[C * D | ℱ n] =ᵐ[μ] fun ω ↦ r (X n ω) - 1 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hC_meas hCD_int hD_int, hD_ce] with
        ω h1 h2
      simp only [Pi.mul_apply, C, r] at h1 ⊢
      rw [h1, h2]
      have hden : 1 - α (X n ω) ≠ 0 := sub_ne_zero.mpr (hα_lt (X n ω)).ne'
      field_simp [hden]
      ring
    have hsub1 : ∫ ω, (r (X n ω) - 1) ∂μ = (∫ ω, r (X n ω) ∂μ) - 1 := by
      rw [integral_sub (integrable_comp_growthChain hX r n) (integrable_const 1),
        integral_const, probReal_univ, one_smul]
    rw [integral_congr_ae hce_prod, hsub1]
    ring
  have hint_eq : ∫ ω, (Y (n + 1) ω) ^ 2 ∂μ =
      ∫ ω, ((Y n ω) ^ 2 + 2 * (Y n ω * (Y (n + 1) ω - Y n ω)) +
        (Y (n + 1) ω - Y n ω) ^ 2) ∂μ :=
    integral_congr_ae (ae_of_all _ hexp)
  have hint_12 : Integrable (fun ω ↦ (Y n ω) ^ 2 + 2 * (Y n ω * (Y (n + 1) ω - Y n ω))) μ :=
    hint_sq_n.add hint_cross
  rw [hint_eq, integral_add hint_12 hint_inc_sq,
    integral_add hint_sq_n hint_cross, integral_const_mul,
    growthMartingale_cross_integral_zero hα_lt hX_m hX n, hinc_exp]
  ring

/-- **Variance formula for `growthMartingale`**:
`𝔼[(Y_n^α)^2] = ∑_{i=0}^{n-1} 𝔼[α(X_i^α) / (1 - α(X_i^α))]`. -/
theorem growthMartingale_sq_integral_eq {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1}
    (hα_lt : ∀ i, α i < 1) {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) (n : ℕ) :
    ∫ ω, (growthMartingale α X n ω) ^ 2 ∂μ =
      ∑ i ∈ Finset.range n, ∫ ω, α (X i ω) / (1 - α (X i ω)) ∂μ := by
  induction n with
  | zero =>
    have h0sq : (fun ω ↦ (growthMartingale α X 0 ω) ^ 2) =ᵐ[μ] 0 :=
      (growthMartingale_zero_ae hX).mono fun ω hω ↦ by
        simp only [Pi.zero_apply] at hω ⊢; rw [hω]; norm_num
    rw [integral_congr_ae h0sq]
    simp
  | succ n ih =>
    rw [growthMartingale_sq_integral_succ hα_lt hX_m hX n, ih, Finset.sum_range_succ]

/-- **Theorem 12 (compensator Markov/Borel–Cantelli bound)**: for any `α` with
`α i ∈ [0, 1)` for all `i` and any `δ > 0`, almost surely
`compensatorSum α (X_n^α) ≤ n^{2 + δ}` for all sufficiently large `n`. -/
theorem growthChain_compensatorSum_upper_bound {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1}
    (hα_lt : ∀ i, α i < 1) {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, compensatorSum α (X n ω) ≤ (n : ℝ) ^ (2 + δ) := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦ compensatorSum α (X n ω)
  let E : ℕ → Set Ω := fun n ↦ {ω | (n : ℝ) ^ (2 + δ) ≤ Z n ω}
  have hZ_nonneg : ∀ n ω, 0 ≤ Z n ω := fun n ω ↦
    compensatorSum_nonneg (fun i ↦ ⟨(hα i).1, hα_lt i⟩) (X n ω)
  have hZ_int : ∀ n, Integrable (Z n) μ := fun n ↦
    integrable_comp_growthChain hX (compensatorSum α) n
  have hZ_exp_le : ∀ n, ∫ ω, Z n ω ∂μ ≤ (n : ℝ) := fun n ↦ by
    have hY : Martingale (growthMartingale α X) (Filtration.natural X hX_m) μ :=
      martingale_growthMartingale hα_lt hX_m hX
    have hid : ∀ ω, Z n ω = growthMartingale α X n ω - ((X n ω : ℝ) - (n : ℝ)) := fun ω ↦ by
      simp only [Z, growthMartingale_apply]; ring
    have hintX : Integrable (fun ω ↦ (X n ω : ℝ)) μ :=
      integrable_comp_growthChain hX (fun k : ℕ ↦ (k : ℝ)) n
    have hintX_sub : Integrable (fun ω ↦ (X n ω : ℝ) - (n : ℝ)) μ :=
      hintX.sub (integrable_const _)
    have hY0 : ∫ ω, growthMartingale α X n ω ∂μ = 0 := by
      have hint0 : ∫ ω, growthMartingale α X n ω ∂μ = ∫ ω, growthMartingale α X 0 ω ∂μ := by
        rw [← integral_condExp (Filtration.natural X hX_m |>.le 0)]
        exact integral_congr_ae (hY.2 0 n (Nat.zero_le n))
      rw [hint0, integral_congr_ae (growthMartingale_zero_ae hX)]
      simp
    rw [integral_congr_ae (ae_of_all _ hid), integral_sub (hY.integrable n) hintX_sub,
      integral_sub hintX (integrable_const _), integral_const, probReal_univ, one_smul, hY0]
    have hX_nonneg : 0 ≤ ∫ ω, (X n ω : ℝ) ∂μ := integral_nonneg fun _ ↦ Nat.cast_nonneg _
    linarith
  have hE_le : ∀ n : ℕ, 1 ≤ n → μ (E n) ≤ ENNReal.ofReal (((n : ℝ) ^ (1 + δ))⁻¹) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlam : (0 : ℝ) < (n : ℝ) ^ (2 + δ) := Real.rpow_pos_of_pos hnpos _
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hZ_nonneg n)) (hZ_int n)
      ((n : ℝ) ^ (2 + δ))
    have hreal : μ.real (E n) ≤ ((n : ℝ) ^ (1 + δ))⁻¹ := by
      have h1 : (n : ℝ) ^ (2 + δ) * μ.real (E n) ≤ (n : ℝ) := hmarkov.trans (hZ_exp_le n)
      have hdiv : μ.real (E n) ≤ (n : ℝ) / (n : ℝ) ^ (2 + δ) := (le_div_iff₀' hlam).mpr h1
      have h1d : (0 : ℝ) < (n : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hnpos _
      rw [← one_div]
      refine (le_div_iff₀ h1d).mpr ?_
      rw [le_div_iff₀ hlam] at hdiv
      have hpow : (n : ℝ) * (n : ℝ) ^ (1 + δ) = (n : ℝ) ^ (2 + δ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnpos]
        congr 1
        ring
      have hmul : μ.real (E n) * (n : ℝ) ^ (1 + δ) * (n : ℝ) ≤ 1 * (n : ℝ) := by
        calc μ.real (E n) * (n : ℝ) ^ (1 + δ) * (n : ℝ)
            = μ.real (E n) * ((n : ℝ) * (n : ℝ) ^ (1 + δ)) := by ring
          _ = μ.real (E n) * (n : ℝ) ^ (2 + δ) := by rw [hpow]
          _ ≤ (n : ℝ) := hdiv
          _ = 1 * (n : ℝ) := (one_mul _).symm
      exact le_of_mul_le_mul_right hmul hnpos
    calc μ (E n) = ENNReal.ofReal (μ.real (E n)) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (((n : ℝ) ^ (1 + δ))⁻¹) := ENNReal.ofReal_le_ofReal hreal
  have hsum_rpow : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (1 + δ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsum_E : ∑' n, μ (E n) ≠ ∞ := by
    let g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (((n : ℝ) ^ (1 + δ))⁻¹)
    have hle : ∑' n, μ (E n) ≤ μ (E 0) + ∑' n, g n := by
      rw [tsum_eq_add_tsum_ite (0 : ℕ)]
      refine add_le_add le_rfl (tsum_le_tsum fun n : ℕ ↦ ?_)
      split_ifs with hn0
      · simp
      · exact hE_le n (Nat.one_le_iff_ne_zero.mpr hn0)
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ?_⟩) hle
    dsimp only [g]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_rpow]
    exact ENNReal.ofReal_ne_top
  filter_upwards [borel_cantelli_eventually_lt hsum_E] with ω ⟨N, hN⟩
  exact ⟨N, fun n hn ↦ (not_le.mp (hN n hn)).le⟩

/-- **Theorem 12 (generalized upper bound)**: when `α i ∈ (0, 1)` for all `i` and
`compensatorSum α` tends to `∞` (so `n^{2 + δ}` lies in the domain of `compensatorInv α`), for
any `δ > 0`, almost surely `X_n^α ≤ compensatorInv α (n^{2 + δ})` for all sufficiently large `n`.
-/
theorem growthChain_general_upper_bound {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Ioo 0 1)
    (hunbdd : Tendsto (compensatorSum α) atTop atTop)
    {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α fun i ↦ Set.Ioo_subset_Icc_self (hα i)) μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, X n ω ≤ compensatorInv α ((n : ℝ) ^ (2 + δ)) := by
  have hub : ∀ y : ℝ, ∃ m : ℕ, y < compensatorSum α (m + 1) := fun y ↦ by
    obtain ⟨m, hm⟩ := (tendsto_atTop.mp hunbdd (y + 1)).exists
    exact ⟨m, by linarith [(strictMono_compensatorSum hα) (Nat.lt_succ_self m)]⟩
  filter_upwards [growthChain_compensatorSum_upper_bound (fun i ↦ (hα i).2) hX_m hX hδ] with
    ω ⟨N, hN⟩
  exact ⟨N, fun n hn ↦ le_compensatorInv_of_le hα (hN n hn) (hub _)⟩

/-- **Theorem 12 (generalized convergence)**: when `α i ∈ (0, 1)` for all `i`,
the cumulative expected compensator increments `∑_{i=0}^{n-1} 𝔼[α(X_i^α)/(1 - α(X_i^α))]` are
uniformly bounded in `n`, and `compensatorSum α (X_n^α)` converges almost surely as `n → ∞`,
there exists a measurable random variable `Y^α : Ω → ℝ` such that `X_n^α - n → Y^α` almost
surely. -/
theorem growthChain_general_lower_asymptotics {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Ioo 0 1)
    {X : ℕ → Ω → ℕ} (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α fun i ↦ Set.Ioo_subset_Icc_self (hα i)) μ)
    (hvar_bdd : ∃ B : ℝ, ∀ n : ℕ,
      ∑ i ∈ Finset.range n, ∫ ω, α (X i ω) / (1 - α (X i ω)) ∂μ ≤ B)
    (hcomp_conv : ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n ↦ compensatorSum α (X n ω)) atTop (𝓝 L)) :
    ∃ Y : Ω → ℝ, Measurable Y ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (X n ω : ℝ) - (n : ℝ)) atTop (𝓝 (Y ω)) := by
  let M := growthMartingale α X
  have hα_lt : ∀ i, α i < 1 := fun i ↦ (hα i).2
  have hM := martingale_growthMartingale hα_lt hX_m hX
  obtain ⟨B, hB⟩ := hvar_bdd
  have hB0 : 0 ≤ B := by
    have h0 := hB 0
    simp only [Finset.range_zero, Finset.sum_empty] at h0
    exact h0
  have hL1 : ∀ n, eLpNorm (M n) 1 μ ≤ (Real.toNNReal (B + 1) : ℝ≥0∞) := fun n ↦ by
    refine eLpNorm_one_le_of_sq_integral_le (hM.integrable n) hB0
      (integrable_comp_growthChain hX
        (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) + compensatorSum α k) ^ 2) n) ?_
    rw [growthMartingale_sq_integral_eq hα_lt hX_m hX n]
    exact hB n
  have hM_conv := hM.submartingale.exists_ae_tendsto_of_bdd
    ((iSup_le hL1).trans_lt ENNReal.coe_lt_top)
  let D : ℕ → Ω → ℝ := fun n ω ↦ (X n ω : ℝ) - (n : ℝ)
  have hD_meas : ∀ n, Measurable (D n) := fun n ↦
    (measurable_from_top.comp (hX_m n).measurable).sub measurable_const
  refine ⟨liminfReal D, measurable_liminfReal hD_meas, ?_⟩
  filter_upwards [hM_conv, hcomp_conv] with ω ⟨c, hc⟩ ⟨L, hL⟩
  have hD_conv : Tendsto (fun n ↦ D n ω) atTop (𝓝 (c - L)) := by
    have heq : (fun n ↦ D n ω) = fun n ↦ M n ω - compensatorSum α (X n ω) := by
      ext n; simp only [D, M, growthMartingale_apply]; ring
    rw [heq]
    exact hc.sub hL
  exact tendsto_liminfReal_of_tendsto hD_conv

end GeneralizedProb

end Generalized

end HopfSquare
end Papers.arxiv_2510_05298
