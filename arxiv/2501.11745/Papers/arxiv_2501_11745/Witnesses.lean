module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu S. Tharakan, Hayssam Dahrouj,
   Nour Kouzayha, Hesham ElSawy, Tareq Y. Al-Naffouri, "Personalized Federated Learning for
   Cellular VR: Online Learning and Dynamic Caching", arXiv:2501.11745 (v2),
   https://arxiv.org/abs/2501.11745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Probability.Martingale.Transform.Isometry
public import Papers.arxiv_2501_11745.OptimizationConvergence
public import Papers.arxiv_2501_11745.PacBound

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Monoid

/-!
# Feasibility Domains and Joint Intended-Domain Non-Vacuity Witnesses

Establishes convexity and closedness of the delay-aware caching feasibility set (`delayAwareSet`),
reuses `Optimization.stdSimplex`, `MeasureTheory.fairCoinFiltration`, and
`ProbabilityTheory.bernoulliMeasure`, and provides self-certifying non-degenerate intended-domain
joint-satisfiability witnesses for the wireless delay system model and Theorems 1–3 of
`arXiv:2501.11745v2`.

## Main declarations

* `Papers.«arxiv-2501.11745».delayAwareSet`, `Papers.«arxiv-2501.11745».convex_delayAwareSet`,
  `Papers.«arxiv-2501.11745».isClosed_delayAwareSet`:
  convexity and closedness of the DP-FL delay-aware caching feasibility domain.
* `Papers.«arxiv-2501.11745».quadObjective`:
  smooth 2D quadratic test objective used by the Theorem 2 and Theorem 3 witness theorems.
* `Papers.«arxiv-2501.11745».systemModel_delayAware_witness`,
  `Papers.«arxiv-2501.11745».pac_lower_bound_caching_witness`,
  `Papers.«arxiv-2501.11745».thm_guarant_witness`,
  `Papers.«arxiv-2501.11745».thm_guarant_delay_witness`:
  non-degenerate joint-satisfiability witnesses for the system model, Theorem 1, Theorem 2
  (`B = 2` with asymmetric weights on `Optimization.stdSimplex (Fin 2)`), and Theorem 3.

## Source correspondence

* `single_main.tex` (`arXiv:2501.11745v2`): feasibility sets in
  Eqs. (177), (233), (470)–(475), and Theorems `\label{thm:mainresult_cachingvr}`,
  `\label{thm:guarant}`, and `\label{thm:guarant_delay}`.

## Formalization notes

None in this module (see `README.md#formalization-notes` and `ErrataCounterexamples.lean`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2501_11745

/-! ### Convexity and Closedness of Delay-Aware Feasibility Domain -/

section FeasibilityDomains

/-- Delay-aware feasible cache allocation set
`{φ : ι → κ → ℝ | SatisfiesDelayAwareConstraints φ Tw Tfl Tth C}`. -/
def delayAwareSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Tw Tfl Tth : ι → κ → ℝ) (C : ℝ) : Set (ι → κ → ℝ) :=
  {φ | SatisfiesDelayAwareConstraints φ Tw Tfl Tth C}

/-- Defining formula for `delayAwareSet`. -/
theorem delayAwareSet_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Tw Tfl Tth : ι → κ → ℝ) (C : ℝ) :
    delayAwareSet Tw Tfl Tth C = {φ | SatisfiesDelayAwareConstraints φ Tw Tfl Tth C} := rfl

/-- `delayAwareSet` is convex. -/
theorem convex_delayAwareSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Tw Tfl Tth : ι → κ → ℝ) (C : ℝ) :
    Convex ℝ (delayAwareSet Tw Tfl Tth C) := by
  intro φ₁ h₁ φ₂ h₂ a b ha hb hab
  simp only [delayAwareSet_def, Set.mem_ofPred_eq, satisfiesDelayAwareConstraints_iff,
    satisfiesCacheBudget_iff, expectedSlotDelay_eq] at h₁ h₂ ⊢
  refine ⟨⟨fun i f ↦ ?_, ?_⟩, ?_⟩
  · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      add_nonneg (mul_nonneg ha (h₁.1.1 i f)) (mul_nonneg hb (h₂.1.1 i f))
  · have hsum : ∑ i : ι, ∑ f : κ, (a • φ₁ + b • φ₂) i f =
        a * (∑ i : ι, ∑ f : κ, φ₁ i f) + b * (∑ i : ι, ∑ f : κ, φ₂ i f) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsum]
    calc a * (∑ i : ι, ∑ f : κ, φ₁ i f) + b * (∑ i : ι, ∑ f : κ, φ₂ i f)
        ≤ a * C + b * C := add_le_add (mul_le_mul_of_nonneg_left h₁.1.2 ha)
            (mul_le_mul_of_nonneg_left h₂.1.2 hb)
      _ = C := by linear_combination C * hab
  · have hsum_d : ∑ i : ι, ∑ f : κ, (Tw i f + (1 - (a • φ₁ + b • φ₂) i f) * Tfl i f) =
        a * (∑ i : ι, ∑ f : κ, (Tw i f + (1 - φ₁ i f) * Tfl i f)) +
        b * (∑ i : ι, ∑ f : κ, (Tw i f + (1 - φ₂ i f) * Tfl i f)) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (Tw i f + Tfl i f) * hab.symm
    rw [hsum_d]
    calc a * (∑ i : ι, ∑ f : κ, (Tw i f + (1 - φ₁ i f) * Tfl i f)) +
          b * (∑ i : ι, ∑ f : κ, (Tw i f + (1 - φ₂ i f) * Tfl i f))
        ≤ a * (∑ i : ι, ∑ f : κ, Tth i f) + b * (∑ i : ι, ∑ f : κ, Tth i f) :=
          add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha) (mul_le_mul_of_nonneg_left h₂.2 hb)
      _ = ∑ i : ι, ∑ f : κ, Tth i f := by linear_combination (∑ i : ι, ∑ f : κ, Tth i f) * hab

/-- `delayAwareSet` is closed in the product topology on `ι → κ → ℝ`. -/
theorem isClosed_delayAwareSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Tw Tfl Tth : ι → κ → ℝ) (C : ℝ) :
    IsClosed (delayAwareSet Tw Tfl Tth C) := by
  have heval : ∀ i f, Continuous (fun φ : ι → κ → ℝ ↦ φ i f) := fun i f ↦
    (continuous_apply f).comp (continuous_apply i)
  have h1 : IsClosed {φ : ι → κ → ℝ | ∀ i f, 0 ≤ φ i f} := by
    have heq : {φ : ι → κ → ℝ | ∀ i f, 0 ≤ φ i f} =
        ⋂ i : ι, ⋂ f : κ, {φ : ι → κ → ℝ | 0 ≤ φ i f} := by
      ext φ; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun f ↦
      isClosed_le continuous_const (heval i f)
  have h2 : IsClosed {φ : ι → κ → ℝ | ∑ i : ι, ∑ f : κ, φ i f ≤ C} :=
    isClosed_le
      (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun f _ ↦ heval i f)
      continuous_const
  have h3 : IsClosed {φ : ι → κ → ℝ | expectedSlotDelay φ Tw Tfl ≤ ∑ i : ι, ∑ f : κ, Tth i f} := by
    simp_rw [expectedSlotDelay_def]
    refine isClosed_le
      (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun f _ ↦ ?_)
      continuous_const
    exact ((heval i f).mul continuous_const).add
      ((continuous_const.sub (heval i f)).mul continuous_const)
  have hset : delayAwareSet Tw Tfl Tth C =
      ({φ : ι → κ → ℝ | ∀ i f, 0 ≤ φ i f} ∩
        {φ : ι → κ → ℝ | ∑ i : ι, ∑ f : κ, φ i f ≤ C}) ∩
      {φ : ι → κ → ℝ | expectedSlotDelay φ Tw Tfl ≤ ∑ i : ι, ∑ f : κ, Tth i f} := by
    ext φ
    simp [delayAwareSet_def, satisfiesDelayAwareConstraints_iff, satisfiesCacheBudget_iff,
      and_assoc]
  rw [hset]
  exact (h1.inter h2).inter h3

end FeasibilityDomains

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

/-- Non-degenerate 2-BS / 2-user / 2-tile wireless and delay-aware `SystemModel` witness with
strictly positive interference power, SINR rates, log-MSE cache hit, and feasible delay budget. -/
theorem systemModel_delayAware_witness :
    ∃ (G : Finset (Fin 2)) (h v hInter vInter : Fin 2 → Fin 2 → ℂ) (σSq : ℝ)
      (φ c d Tw Tfl Tth : Fin 2 → Fin 2 → ℝ) (C : ℝ),
      0 < groupInterferencePower G hInter vInter ∧
      0 < multicastRate (h 0) (v 0) (groupInterferencePower G hInter vInter) σSq ∧
      0 < unicastRate (h 1) (v 1) (groupInterferencePower G hInter vInter) σSq ∧
      0 < logCacheHit φ c d ∧
      SatisfiesDelayAwareConstraints φ Tw Tfl Tth C := by
  refine ⟨Finset.univ, fun _ _ ↦ 2, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, 1,
    fun _ _ ↦ 1 / 2, fun _ _ ↦ 11 / 10, fun _ _ ↦ 1,
    fun _ _ ↦ 1 / 4, fun _ _ ↦ 1 / 2, fun _ _ ↦ 1, 2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [groupInterferencePower_def]
  · simp only [multicastRate_def, sinrRate_def, groupInterferencePower_def]
    refine Real.logb_pos one_lt_two ?_
    norm_num
  · simp only [unicastRate_def, sinrRate_def, groupInterferencePower_def]
    refine Real.logb_pos one_lt_two ?_
    norm_num
  · have hlog : (0 : ℝ) < Real.logb 10 (1 / (11 / 10 - 1 : ℝ) ^ 2) := by
      have h100 : (1 / (11 / 10 - 1 : ℝ) ^ 2) = 100 := by norm_num
      rw [h100]
      exact Real.logb_pos (by norm_num) (by norm_num)
    simp only [logCacheHit_def, tileUtility_def, mse_def]
    positivity
  · simp only [satisfiesDelayAwareConstraints_iff, satisfiesCacheBudget_iff, expectedSlotDelay_eq]
    refine ⟨⟨fun _ _ ↦ by norm_num, ?_⟩, ?_⟩
    · simp
    · simp; norm_num

/-- Non-degenerate self-certifying joint witness realizing every hypothesis of
`pac_lower_bound_caching` on `ProbabilityTheory.bernoulliMeasure` and
`MeasureTheory.fairCoinFiltration` with 2 base stations, 2 users, 2 tiles, `τ = T = 2`,
non-constant `qSeq`, and strictly positive comparator regret `0 < regret`. -/
theorem pac_lower_bound_caching_witness :
    let P : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    let ℱ := MeasureTheory.fairCoinFiltration
    ∃ (N : Finset (Fin 2)) (ρ : Fin 2 → ℝ) (U : Finset (Fin 2)) (υ : Fin 2 → ℝ)
      (σ : ℕ → ℝ) (c d : Bool → Fin 2 → Fin 2 → ℝ)
      (φBar : Fin 2 → Bool → Fin 2 → Fin 2 → ℝ)
      (φTilde : Fin 2 → Bool → Fin 2 → Fin 2 → ℝ)
      (φSeq : ℕ → Bool → Fin 2 → Fin 2 → ℝ)
      (Φ : Set (Fin 2)) (φStarFamily : Fin 2 → ℕ → Bool → Fin 2 → Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      IsSimplexWeights N ρ ∧
      IsSimplexWeights U υ ∧
      (1 : Fin 2) ∈ Φ ∧
      (∀ ω, φBar 0 ω = userStrategy U υ (fun i' ↦ φTilde i' ω)) ∧
      (∀ ω, φTilde 0 ω = temporalStrategy 2 σ (fun t ↦ φSeq t ω) 2) ∧
      (∀ b' ∈ N, Integrable (fun ω ↦ logCacheHit (φBar b' ω) (c ω) (d ω)) P) ∧
      (∀ i' ∈ U, Integrable (fun ω ↦ logCacheHit (φTilde i' ω) (c ω) (d ω)) P) ∧
      (∀ k < 2, StronglyMeasurable[ℱ (2 + 1 - 2 + k)]
        (fun ω ↦ logCacheHit (φSeq (2 + 1 - 2 + k) ω) (c ω) (d ω))) ∧
      (∀ k < 2, Integrable (fun ω ↦ logCacheHit (φSeq (2 + 1 - 2 + k) ω) (c ω) (d ω)) P) ∧
      (∀ k < 2, ∀ᵐ ω ∂P,
        logCacheHit (φSeq (2 + 1 - 2 + k) ω) (c ω) (d ω) ∈ Set.Icc (0 : ℝ) 16) ∧
      (∀ k < 2, ∀ᵐ ω ∂P,
        logCacheHit (φStarFamily 1 (2 + 1 - 2 + k) ω) (c ω) (d ω) ∈ Set.Icc (0 : ℝ) 16) ∧
      (∀ᵐ ω ∂P, BddAbove ((fun ψ ↦
        windowCacheHit 2 2 (fun t ω' ↦ logCacheHit (φStarFamily ψ t ω') (c ω') (d ω')) ω) ''
          Φ)) ∧
      (∀ᵐ ω ∂P, 0 ≤ regret 2 2 Φ
        (fun ψ t ω' ↦ logCacheHit (φStarFamily ψ t ω') (c ω') (d ω'))
        (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) ω) ∧
      MeasurableSet {ω |
        (∑ k ∈ Finset.range 2,
          σ (2 + 1 - 2 + k) *
            logCacheHit (φStarFamily 1 (2 + 1 - 2 + k) ω) (c ω) (d ω)) -
          pacErrorSharp 16 2 2 σ (1 / 2)
            (bsDisparity P ℱ 2 N ρ 0
              (fun b' ω' ↦ logCacheHit (φBar b' ω') (c ω') (d ω')) ω)
            (userDivergence P ℱ 2 U υ 0
              (fun i' ω' ↦ logCacheHit (φTilde i' ω') (c ω') (d ω')) ω)
            (historyShiftVariance P ℱ 2 2 σ
              (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) ω)
            (regret 2 2 Φ
              (fun ψ t ω' ↦ logCacheHit (φStarFamily ψ t ω') (c ω') (d ω'))
              (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) ω) ≤
        (P[fun ω' ↦
          logCacheHit (bsStrategy N ρ (fun b' ↦ φBar b' ω')) (c ω') (d ω') | ℱ 2] ω)} ∧
      logCacheHit (φSeq 2 true) (c true) (d true) ≠
        logCacheHit (φSeq 2 false) (c false) (d false) ∧
      (0 < regret 2 2 Φ
        (fun ψ t ω' ↦ logCacheHit (φStarFamily ψ t ω') (c ω') (d ω'))
        (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) true) ∧
      1 - (1 / 2 : ℝ) ≤ P.real {ω |
        (∑ k ∈ Finset.range 2,
          σ (2 + 1 - 2 + k) *
            logCacheHit (φStarFamily 1 (2 + 1 - 2 + k) ω) (c ω) (d ω)) -
          pacErrorSharp 16 2 2 σ (1 / 2)
            (bsDisparity P ℱ 2 N ρ 0
              (fun b' ω' ↦ logCacheHit (φBar b' ω') (c ω') (d ω')) ω)
            (userDivergence P ℱ 2 U υ 0
              (fun i' ω' ↦ logCacheHit (φTilde i' ω') (c ω') (d ω')) ω)
            (historyShiftVariance P ℱ 2 2 σ
              (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) ω)
            (regret 2 2 Φ
              (fun ψ t ω' ↦ logCacheHit (φStarFamily ψ t ω') (c ω') (d ω'))
              (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) ω) ≤
        (P[fun ω' ↦
          logCacheHit (bsStrategy N ρ (fun b' ↦ φBar b' ω')) (c ω') (d ω') | ℱ 2] ω)} := by
  let P : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ := MeasureTheory.fairCoinFiltration
  let N : Finset (Fin 2) := Finset.univ
  let U : Finset (Fin 2) := Finset.univ
  let ρ : Fin 2 → ℝ := fun b ↦ if b = 0 then 3 / 4 else 1 / 4
  let υ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 / 3 else 1 / 3
  let σ : ℕ → ℝ := fun _ ↦ 1 / 2
  let c : Bool → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 11 / 10
  let d : Bool → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1
  let φSeq : ℕ → Bool → Fin 2 → Fin 2 → ℝ := fun t ω _ _ ↦
    if t = 2 then (if ω then 1 / 2 else 1 / 4) else 1 / 4
  let φTilde : Fin 2 → Bool → Fin 2 → Fin 2 → ℝ := fun i ω ↦
    if i = 0 then temporalStrategy 2 σ (fun t ↦ φSeq t ω) 2 else fun _ _ ↦ 1 / 2
  let φBar : Fin 2 → Bool → Fin 2 → Fin 2 → ℝ := fun b ω ↦
    if b = 0 then userStrategy U υ (fun i' ↦ φTilde i' ω) else fun _ _ ↦ 1 / 4
  let φStarFamily : Fin 2 → ℕ → Bool → Fin 2 → Fin 2 → ℝ := fun ψ t ω ↦
    if ψ = 0 then φSeq t ω else fun _ _ ↦ 1 / 2
  let Φ : Set (Fin 2) := Set.univ
  have hρ : IsSimplexWeights N ρ := by
    refine ⟨fun b _ ↦ ?_, ?_⟩
    · dsimp [ρ]; split_ifs <;> norm_num
    · simp [N, ρ, Fin.sum_univ_two]; norm_num
  have hυ : IsSimplexWeights U υ := by
    refine ⟨fun i _ ↦ ?_, ?_⟩
    · dsimp [υ]; split_ifs <;> norm_num
    · simp [U, υ, Fin.sum_univ_two]; norm_num
  have htile : tileUtility (11 / 10) 1 = 2 := by
    rw [tileUtility_def, mse_def]
    have h100 : (1 / (11 / 10 - 1 : ℝ) ^ 2) = 10 ^ 2 := by norm_num
    rw [h100, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  have hhit_const : ∀ (a : ℝ) (ω : Bool),
      logCacheHit (fun _ _ ↦ a) (c ω) (d ω) = 8 * a := fun a ω ↦ by
    simp [logCacheHit_def, c, d, htile]
    ring
  have hhit_seq : ∀ t ω, logCacheHit (φSeq t ω) (c ω) (d ω) =
      if t = 2 then (if ω then 4 else 2) else 2 := fun t ω ↦ by
    by_cases ht : t = 2
    · by_cases hω : ω
      · simp [φSeq, ht, hω, hhit_const]; norm_num
      · simp [φSeq, ht, hω, hhit_const]; norm_num
    · simp [φSeq, ht, hhit_const]; norm_num
  have hhit_range : ∀ k < 2, ∀ᵐ ω ∂P,
      logCacheHit (φSeq (2 + 1 - 2 + k) ω) (c ω) (d ω) ∈ Set.Icc (0 : ℝ) 16 :=
    fun k _ ↦ ae_of_all _ fun ω ↦ by
      rw [hhit_seq]
      split_ifs <;> norm_num
  have hhit_star_range : ∀ k < 2, ∀ᵐ ω ∂P,
      logCacheHit (φStarFamily 1 (2 + 1 - 2 + k) ω) (c ω) (d ω) ∈ Set.Icc (0 : ℝ) 16 :=
    fun k _ ↦ ae_of_all _ fun ω ↦ by
      have heq : φStarFamily 1 (2 + 1 - 2 + k) ω = fun _ _ ↦ (1 / 2 : ℝ) := by
        simp [φStarFamily]
      rw [heq, hhit_const (1 / 2) ω]
      norm_num
  have hreg_pos : 0 < regret 2 2 Φ
      (fun ψ t ω' ↦ logCacheHit (φStarFamily ψ t ω') (c ω') (d ω'))
      (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) true := by
    have hbdd_true : BddAbove ((fun ψ ↦ windowCacheHit 2 2
        (fun t ω' ↦ logCacheHit (φStarFamily ψ t ω') (c ω') (d ω')) true) '' Φ) :=
      ((Set.toFinite Φ).image _).bddAbove
    have hcomp := regretAgainstComparator_le_regret 2 2 Φ
      (fun ψ t ω' ↦ logCacheHit (φStarFamily ψ t ω') (c ω') (d ω'))
      (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) true hbdd_true
      (Set.mem_univ (1 : Fin 2))
    have hgt0 : 0 < regretAgainstComparator 2 2
        (fun t ω' ↦ logCacheHit (φStarFamily 1 t ω') (c ω') (d ω'))
        (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) true := by
      simp only [regretAgainstComparator_def, windowCacheHit_def, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      have hs1 : φStarFamily 1 1 true = fun _ _ ↦ (1 / 2 : ℝ) := by simp [φStarFamily]
      have hs2 : φStarFamily 1 2 true = fun _ _ ↦ (1 / 2 : ℝ) := by simp [φStarFamily]
      change 0 < (logCacheHit (φStarFamily 1 1 true) (c true) (d true) +
          logCacheHit (φStarFamily 1 2 true) (c true) (d true)) -
        (logCacheHit (φSeq 1 true) (c true) (d true) +
          logCacheHit (φSeq 2 true) (c true) (d true))
      rw [hs1, hs2, hhit_const (1 / 2) true, hhit_seq 1 true, hhit_seq 2 true]
      norm_num
    exact hgt0.trans_le hcomp
  have hqBar_int : ∀ b' ∈ N, Integrable (fun ω ↦ logCacheHit (φBar b' ω) (c ω) (d ω)) P :=
    fun _ _ ↦ Integrable.of_finite
  have hqTilde_int : ∀ i' ∈ U,
      Integrable (fun ω ↦ logCacheHit (φTilde i' ω) (c ω) (d ω)) P :=
    fun _ _ ↦ Integrable.of_finite
  have hq_meas : ∀ k < 2, StronglyMeasurable[ℱ (2 + 1 - 2 + k)]
      (fun ω ↦ logCacheHit (φSeq (2 + 1 - 2 + k) ω) (c ω) (d ω)) := fun k _ ↦ by
    have hsucc : 2 + 1 - 2 + k = k + 1 := by omega
    have htop : ℱ (k + 1) = (⊤ : MeasurableSpace Bool) := MeasureTheory.fairCoinFiltration_succ k
    rw [hsucc, htop]
    have hm : Measurable[⊤] (fun ω ↦ logCacheHit (φSeq (k + 1) ω) (c ω) (d ω)) :=
      fun _ _ ↦ trivial
    exact hm.stronglyMeasurable
  have hq_int : ∀ k < 2,
      Integrable (fun ω ↦ logCacheHit (φSeq (2 + 1 - 2 + k) ω) (c ω) (d ω)) P :=
    fun _ _ ↦ Integrable.of_finite
  have hbdd : ∀ᵐ ω ∂P, BddAbove ((fun ψ ↦ windowCacheHit 2 2
      (fun t ω' ↦ logCacheHit (φStarFamily ψ t ω') (c ω') (d ω')) ω) '' Φ) :=
    ae_of_all _ fun ω ↦ ((Set.toFinite Φ).image _).bddAbove
  have hreg_nonneg : ∀ᵐ ω ∂P, 0 ≤ regret 2 2 Φ
      (fun ψ t ω' ↦ logCacheHit (φStarFamily ψ t ω') (c ω') (d ω'))
      (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) ω := ae_of_all _ fun ω ↦ by
    have hbdd_ω : BddAbove ((fun ψ ↦ windowCacheHit 2 2
        (fun t ω' ↦ logCacheHit (φStarFamily ψ t ω') (c ω') (d ω')) ω) '' Φ) :=
      ((Set.toFinite Φ).image _).bddAbove
    have heq : (fun t ω' ↦ logCacheHit (φSeq t ω') (c ω') (d ω')) =
        (fun t ω' ↦ logCacheHit (φStarFamily 0 t ω') (c ω') (d ω')) := by
      ext t ω'; simp [φStarFamily]
    rw [heq]
    exact regret_nonneg_of_mem 2 2 Φ _ ω hbdd_ω (Set.mem_univ (0 : Fin 2))
  have hpac := pac_lower_bound_caching P ℱ 2 2 (by norm_num) le_rfl N ρ hρ 0 U υ hυ 0 σ c d
    φBar φTilde φSeq Φ φStarFamily (Set.mem_univ (1 : Fin 2))
    (fun _ ↦ by simp [φBar]) (fun _ ↦ by simp [φTilde])
    (Cmax := 16) (δ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    hqBar_int hqTilde_int hq_meas hq_int hhit_range hhit_star_range hbdd hreg_nonneg
    MeasurableSet.of_discrete
  refine ⟨N, ρ, U, υ, σ, c, d, φBar, φTilde, φSeq, Φ, φStarFamily,
    inferInstance, hρ, hυ, Set.mem_univ _, fun _ ↦ by simp [φBar], fun _ ↦ by simp [φTilde],
    hqBar_int, hqTilde_int, hq_meas, hq_int, hhit_range, hhit_star_range, hbdd, hreg_nonneg,
    MeasurableSet.of_discrete, ?_, hreg_pos, hpac⟩
  rw [hhit_seq, hhit_seq]
  norm_num

/-- Smooth 2D quadratic test objective for the Theorem 2 and Theorem 3 convergence witnesses:
`((φ 0 - 1)^2 + (φ 1 + 1)^2) / 2 + (‖σ‖^2 + ‖ρ‖^2 + ‖υ‖^2) / 2`. -/
noncomputable def quadObjective (φ : Fin 2 → ℝ)
    (σ ρ υ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((φ 0 - 1) ^ 2 + (φ 1 + 1) ^ 2) / 2 + ‖σ‖ ^ 2 / 2 + ‖ρ‖ ^ 2 / 2 + ‖υ‖ ^ 2 / 2

/-- Defining formula for `quadObjective`. -/
theorem quadObjective_def (φ : Fin 2 → ℝ) (σ ρ υ : EuclideanSpace ℝ (Fin 2)) :
    quadObjective φ σ ρ υ =
      ((φ 0 - 1) ^ 2 + (φ 1 + 1) ^ 2) / 2 + ‖σ‖ ^ 2 / 2 + ‖ρ‖ ^ 2 / 2 + ‖υ‖ ^ 2 / 2 := rfl

private lemma quadObjective_nonneg (φ : Fin 2 → ℝ)
    (σ ρ υ : EuclideanSpace ℝ (Fin 2)) : 0 ≤ quadObjective φ σ ρ υ := by
  dsimp [quadObjective]
  positivity

private lemma quadObjective_hasLipschitzGrad_sigma (φ : Fin 2 → ℝ)
    (ρ υ : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasLipschitzGrad 1 (fun s ↦ quadObjective φ s ρ υ) id := by
  refine ⟨zero_le_one, fun s ↦ ?_, fun x y ↦ by simp⟩
  have h1 := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (E := EuclideanSpace ℝ (Fin 2)) s
  exact ((h1.const_add (((φ 0 - 1) ^ 2 + (φ 1 + 1) ^ 2) / 2)).add_const
    (‖ρ‖ ^ 2 / 2)).add_const (‖υ‖ ^ 2 / 2)

private lemma quadObjective_hasLipschitzGrad_rho (φ : Fin 2 → ℝ)
    (σ υ : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasLipschitzGrad 1 (fun r ↦ quadObjective φ σ r υ) id := by
  refine ⟨zero_le_one, fun r ↦ ?_, fun x y ↦ by simp⟩
  have h1 := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (E := EuclideanSpace ℝ (Fin 2)) r
  exact (h1.const_add (((φ 0 - 1) ^ 2 + (φ 1 + 1) ^ 2) / 2 + ‖σ‖ ^ 2 / 2)).add_const
    (‖υ‖ ^ 2 / 2)

private lemma quadObjective_hasLipschitzGrad_upsilon (φ : Fin 2 → ℝ)
    (σ ρ : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasLipschitzGrad 1 (fun u ↦ quadObjective φ σ ρ u) id := by
  refine ⟨zero_le_one, fun u ↦ ?_, fun x y ↦ by simp⟩
  have h1 := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (E := EuclideanSpace ℝ (Fin 2)) u
  exact h1.const_add (((φ 0 - 1) ^ 2 + (φ 1 + 1) ^ 2) / 2 + ‖σ‖ ^ 2 / 2 + ‖ρ‖ ^ 2 / 2)

private lemma quadObjective_smooth_phi (φ₁ φ₂ : Fin 2 → ℝ)
    (σ ρ υ : EuclideanSpace ℝ (Fin 2)) :
    |quadObjective φ₂ σ ρ υ - (quadObjective φ₁ σ ρ υ +
        ∑ i : Fin 2, (if i = 0 then φ₁ 0 - 1 else φ₁ 1 + 1) * (φ₂ i - φ₁ i))| ≤
      ∑ i : Fin 2, ((1 : ℝ) / 2) * (φ₂ i - φ₁ i) ^ 2 := by
  have hid : quadObjective φ₂ σ ρ υ - (quadObjective φ₁ σ ρ υ +
      ∑ i : Fin 2, (if i = 0 then φ₁ 0 - 1 else φ₁ 1 + 1) * (φ₂ i - φ₁ i)) =
      ∑ i : Fin 2, ((1 : ℝ) / 2) * (φ₂ i - φ₁ i) ^ 2 := by
    simp only [quadObjective, Fin.sum_univ_two]
    norm_num
    ring
  rw [hid, abs_of_nonneg]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)

private lemma quadTrajectory_phi_bound {K : Set (EuclideanSpace ℝ (Fin 2))}
    {w : Fin 2 → ℝ} (hw : ∀ m, 0 ≤ w m) (hw_sum : ∑ m : Fin 2, w m ≤ 1)
    (gt : ℕ → Bool → Fin 2 → Fin 2 → ℝ) (φ₀ : Fin 2 → ℝ) (hφ0 : ∀ j, φ₀ j = 0)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (ω : Bool) :
    ∀ k ≤ 4, ∀ j : Fin 2,
      |(dpflTrajectory K K K w (fun _ s _ _ ↦ s) (fun _ _ r _ ↦ r) (fun _ _ _ u ↦ u)
        (1 / Real.sqrt 4) (1 / Real.sqrt 4) (1 / Real.sqrt 4) (1 / Real.sqrt 4)
        (fun t ↦ gt t ω) φ₀ x₀ x₀ x₀ k).1 j| ≤ (k : ℝ) / 2 := by
  intro k
  induction k with
  | zero =>
    intro _ j
    simp [hφ0 j]
  | succ m ih =>
    intro hm j
    have hprev := ih (by omega) j
    let traj : ℕ → (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) :=
      dpflTrajectory K K K w (fun _ s _ _ ↦ s) (fun _ _ r _ ↦ r) (fun _ _ _ u ↦ u)
        (1 / Real.sqrt 4) (1 / Real.sqrt 4) (1 / Real.sqrt 4) (1 / Real.sqrt 4)
        (fun t ↦ gt t ω) φ₀ x₀ x₀ x₀
    have hstep := dpflSignStep_sub_apply w (1 / Real.sqrt 4) (gt m ω) (traj m).1 j
    have hsqrt4 : (1 / Real.sqrt 4 : ℝ) = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsum_abs : |∑ b : Fin 2, w b * Real.sign (gt m ω b j)| ≤ 1 := by
      calc |∑ b : Fin 2, w b * Real.sign (gt m ω b j)|
          ≤ ∑ b : Fin 2, |w b * Real.sign (gt m ω b j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ b : Fin 2, w b * |Real.sign (gt m ω b j)| := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hw b)]
        _ ≤ ∑ b : Fin 2, w b * 1 :=
            Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (abs_sign_le_one _) (hw b)
        _ = ∑ b : Fin 2, w b := by simp
        _ ≤ 1 := hw_sum
    have hdisp : |(traj (m + 1)).1 j - (traj m).1 j| ≤ 1 / 2 := by
      change |dpflSignStep w (1 / Real.sqrt 4) (gt m ω) (traj m).1 j - (traj m).1 j| ≤ 1 / 2
      rw [hstep, abs_neg, abs_mul, abs_of_nonneg (by positivity), hsqrt4]
      linarith
    have htri : |(traj (m + 1)).1 j| ≤ |(traj m).1 j| + |(traj (m + 1)).1 j - (traj m).1 j| := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        norm_add_le ((traj m).1 j) ((traj (m + 1)).1 j - (traj m).1 j)
    change |(traj (m + 1)).1 j| ≤ ((m + 1 : ℕ) : ℝ) / 2
    push_cast
    linarith

/-- Non-degenerate self-certifying joint witness realizing every hypothesis of `thm_guarant`
(Theorem 2) on a smooth 2D quadratic objective over `Fin 2 → ℝ` and `EuclideanSpace ℝ (Fin 2)`
with `Kσ = Kρ = Kυ = Optimization.stdSimplex (Fin 2)`, `B = 2` asymmetric weights `w = ![3/4, 1/4]`,
`T = 4`, and asymmetric stochastic gradients `gt` on `ProbabilityTheory.bernoulliMeasure`. -/
theorem thm_guarant_witness :
    let P : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    let K := Optimization.stdSimplex (Fin 2)
    let w : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let φ₀ : Fin 2 → ℝ := fun _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let gφ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) :=
      fun φ _ _ _ i ↦ if i = 0 then φ 0 - 1 else φ 1 + 1
    let gσ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ s _ _ ↦ s
    let gρ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ r _ ↦ r
    let gυ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ _ u ↦ u
    let gt : ℕ → Bool → Fin 2 → Fin 2 → ℝ := fun _ ω m _ ↦
      if ω then (if m = 0 then 1 / 2 else 1 / 3) else (if m = 0 then -(1 / 2) else -(1 / 3))
    let traj : Bool → ℕ → (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun ω ↦
      dpflTrajectory K K K w gσ gρ gυ (1 / Real.sqrt 4) (1 / Real.sqrt 4)
        (1 / Real.sqrt 4) (1 / Real.sqrt 4) (fun k ↦ gt k ω) φ₀ x₀ x₀ x₀
    IsProbabilityMeasure P ∧
    (K.Nonempty ∧ IsClosed K ∧ Convex ℝ K) ∧
    ((∀ m : Fin 2, 0 ≤ w m) ∧ (∑ m : Fin 2, w m = 1)) ∧
    (x₀ ∈ K) ∧
    (∀ φ σ ρ υ, (0 : ℝ) ≤ quadObjective φ σ ρ υ) ∧
    (∀ φ₁ φ₂ σ ρ υ,
      |quadObjective φ₂ σ ρ υ -
          (quadObjective φ₁ σ ρ υ + ∑ i : Fin 2, gφ φ₁ σ ρ υ i * (φ₂ i - φ₁ i))| ≤
        ∑ i : Fin 2, ((1 : ℝ) / 2) * (φ₂ i - φ₁ i) ^ 2) ∧
    (∀ φ ρ υ, TauCeti.HasLipschitzGrad 1 (fun s ↦ quadObjective φ s ρ υ) (fun s ↦ gσ φ s ρ υ)) ∧
    (∀ φ σ υ, TauCeti.HasLipschitzGrad 1 (fun r ↦ quadObjective φ σ r υ) (fun r ↦ gρ φ σ r υ)) ∧
    (∀ φ σ ρ, TauCeti.HasLipschitzGrad 1 (fun u ↦ quadObjective φ σ ρ u) (fun u ↦ gυ φ σ ρ u)) ∧
    (∀ t ≤ 4, Integrable (fun ω ↦ quadObjective (traj ω t).1 (traj ω t).2.1
      (traj ω t).2.2.1 (traj ω t).2.2.2) P) ∧
    (∀ t < 4, Integrable (fun ω ↦ ∑ m : Fin 2, w m *
      vecL1Norm (gφ (traj ω t).1 (traj ω (t + 1)).2.1
        (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2)) P) ∧
    (∀ t < 4, ∀ m i : Fin 2,
      ∫ ω, (gt t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
        (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i) ^ 2 ∂P ≤
        (6 : ℝ) ^ 2 / (4 : ℝ)) ∧
    (0 < dpflIterStationarity K K K w gφ gσ gρ gυ 4 1 1 1 (traj true) 0) ∧
    (∫ ω, ((1 / (4 : ℝ)) * ∑ t ∈ Finset.range 4,
      dpflIterStationarity K K K w gφ gσ gρ gυ 4 1 1 1 (traj ω) t) ∂P ≤
    (1 / Real.sqrt 4) *
      (2 * (∑ m : Fin 2, w m * ∑ _i : Fin 2, (6 : ℝ)) + (∑ _i : Fin 2, (1 : ℝ)) / 2 +
        (quadObjective φ₀ x₀ x₀ x₀ - 0))) := by
  let P : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let K := Optimization.stdSimplex (Fin 2)
  let w : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let φ₀ : Fin 2 → ℝ := fun _ ↦ 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let gφ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) :=
    fun φ _ _ _ i ↦ if i = 0 then φ 0 - 1 else φ 1 + 1
  let gσ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ s _ _ ↦ s
  let gρ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ r _ ↦ r
  let gυ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ _ u ↦ u
  let gt : ℕ → Bool → Fin 2 → Fin 2 → ℝ := fun _ ω m _ ↦
    if ω then (if m = 0 then 1 / 2 else 1 / 3) else (if m = 0 then -(1 / 2) else -(1 / 3))
  let traj : Bool → ℕ → (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun ω ↦
    dpflTrajectory K K K w gσ gρ gυ (1 / Real.sqrt 4) (1 / Real.sqrt 4)
      (1 / Real.sqrt 4) (1 / Real.sqrt 4) (fun k ↦ gt k ω) φ₀ x₀ x₀ x₀
  have hw : ∀ m : Fin 2, 0 ≤ w m := fun m ↦ by fin_cases m <;> norm_num [w]
  have hw_sum : ∑ m : Fin 2, w m = 1 := by simp [w, Fin.sum_univ_two]; norm_num
  have hsqrt4 : Real.sqrt (4 : ℕ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsm : (1 : ℝ) ≤ 2 * Real.sqrt (4 : ℕ) := by rw [hsqrt4]; norm_num
  have hx0 : x₀ ∈ K := by
    rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [x₀]
    · simp [x₀, Fin.sum_univ_two]
  have hKcl : IsClosed K := Optimization.isClosed_stdSimplex
  have hKcv : Convex ℝ K := Optimization.convex_stdSimplex
  have hKne : K.Nonempty := Optimization.stdSimplex_nonempty
  have hstat0 : 0 < dpflIterStationarity K K K w gφ gσ gρ gυ 4 1 1 1 (traj true) 0 := by
    rw [dpflIterStationarity_def, dpflStationarityTerm_def]
    have hg0 : 0 < ∑ m : Fin 2, w m * vecL1Norm (gφ φ₀
        (traj true 1).2.1 (traj true 1).2.2.1 (traj true 1).2.2.2) := by
      simp [vecL1Norm_def, gφ, φ₀, w, Fin.sum_univ_two]
      norm_num
    have hc : 0 ≤ 1 - 1 / (2 * Real.sqrt (4 : ℕ)) := by rw [hsqrt4]; norm_num
    have h1 : 0 ≤ (1 - 1 / (2 * Real.sqrt (4 : ℕ))) *
        ‖projectedGradient K (1 / Real.sqrt (4 : ℕ)) (fun s ↦ s) x₀‖ ^ 2 :=
      mul_nonneg hc (sq_nonneg _)
    have h2 : 0 ≤ (1 - 1 / (2 * Real.sqrt (4 : ℕ))) *
        ‖projectedGradient K (1 / Real.sqrt (4 : ℕ)) (fun r ↦ r) x₀‖ ^ 2 :=
      mul_nonneg hc (sq_nonneg _)
    have h3 : 0 ≤ (1 - 1 / (2 * Real.sqrt (4 : ℕ))) *
        ‖projectedGradient K (1 / Real.sqrt (4 : ℕ)) (fun u ↦ u) x₀‖ ^ 2 :=
      mul_nonneg hc (sq_nonneg _)
    simpa only [traj, dpflTrajectory_zero] using add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hg0 h1) h2) h3
  have hvar : ∀ t < 4, ∀ m i : Fin 2,
      ∫ ω, (gt t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
        (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i) ^ 2 ∂P ≤
        (6 : ℝ) ^ 2 / (4 : ℝ) := by
    intro t ht m i
    have hpt_le : ∀ ω : Bool,
        (gt t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i) ^ 2 ≤ (6 : ℝ) ^ 2 / 4 := by
      intro ω
      have hg_le : |gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i| ≤ 5 / 2 := by
        have ht3 : (t : ℝ) ≤ 3 := by exact_mod_cast (by omega : t ≤ 3)
        have h0 := quadTrajectory_phi_bound (K := K) hw hw_sum.le gt φ₀ (fun _ ↦ rfl) x₀ ω t
          (by omega) 0
        have h1 := quadTrajectory_phi_bound (K := K) hw hw_sum.le gt φ₀ (fun _ ↦ rfl) x₀ ω t
          (by omega) 1
        dsimp [gφ]
        split_ifs
        · calc |(traj ω t).1 0 - 1| ≤ |(traj ω t).1 0| + |(1 : ℝ)| := abs_sub _ _
            _ ≤ 3 / 2 + 1 := by norm_num; linarith
            _ = 5 / 2 := by norm_num
        · calc |(traj ω t).1 1 + 1| ≤ |(traj ω t).1 1| + |(1 : ℝ)| := abs_add_le _ _
            _ ≤ 3 / 2 + 1 := by norm_num; linarith
            _ = 5 / 2 := by norm_num
      have hgt_le : |gt t ω m i| ≤ 1 / 2 := by
        dsimp [gt]; split_ifs <;> norm_num
      have hdiff : |gt t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i| ≤ 3 := by
        calc |gt t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
              (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i|
            ≤ |gt t ω m i| + |gφ (traj ω t).1 (traj ω (t + 1)).2.1
                (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i| := abs_sub _ _
          _ ≤ 1 / 2 + 5 / 2 := by linarith
          _ = 3 := by norm_num
      have hsq := sq_le_sq' (by linarith [abs_nonneg (gt t ω m i - gφ (traj ω t).1
        (traj ω (t + 1)).2.1 (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i)]) hdiff
      rw [sq_abs] at hsq
      linarith
    have hconst : ∫ _ : Bool, ((6 : ℝ) ^ 2 / 4) ∂P = (6 : ℝ) ^ 2 / 4 := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    calc ∫ ω, (gt t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i) ^ 2 ∂P
        ≤ ∫ _ : Bool, ((6 : ℝ) ^ 2 / 4) ∂P :=
          integral_mono_ae Integrable.of_finite (integrable_const _) (ae_of_all _ hpt_le)
      _ = (6 : ℝ) ^ 2 / 4 := hconst
  have hthm := thm_guarant P (T := 4) (by norm_num) hKne hKcl hKcv hKne hKcl hKcv
    hKne hKcl hKcv w hw hw_sum quadObjective 0 gφ gσ gρ gυ
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) 1 1 1 hsm hsm hsm (fun _ _ ↦ 6) (fun _ _ ↦ by norm_num)
    gt φ₀ hx0 hx0 hx0 (fun φ σ ρ υ ↦ quadObjective_nonneg φ σ ρ υ)
    quadObjective_smooth_phi quadObjective_hasLipschitzGrad_sigma
    quadObjective_hasLipschitzGrad_rho quadObjective_hasLipschitzGrad_upsilon
    (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ _ _ ↦ Integrable.of_finite)
    (fun _ _ _ _ ↦ Integrable.of_finite)
    (fun _ _ _ _ ↦ Integrable.of_finite)
    hvar
  exact ⟨inferInstance, ⟨hKne, hKcl, hKcv⟩, ⟨hw, hw_sum⟩, hx0,
    fun φ σ ρ υ ↦ quadObjective_nonneg φ σ ρ υ, quadObjective_smooth_phi,
    quadObjective_hasLipschitzGrad_sigma, quadObjective_hasLipschitzGrad_rho,
    quadObjective_hasLipschitzGrad_upsilon, (fun _ _ ↦ Integrable.of_finite),
    (fun _ _ ↦ Integrable.of_finite), hvar, hstat0, hthm⟩

/-- Non-degenerate self-certifying joint witness realizing every hypothesis of `thm_guarant_delay`
(Theorem 3) with nonempty outage event `{ω | 1 ≤ MeasureTheory.fairCoinWalk 4 ω}` of probability
`1 / 2` on `ProbabilityTheory.bernoulliMeasure`, `B = 2` asymmetric base-station weights, and
smooth 2D quadratic objective over `Optimization.stdSimplex (Fin 2)`. -/
theorem thm_guarant_delay_witness :
    let P : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    let ℱ := MeasureTheory.fairCoinFiltration
    let Y := MeasureTheory.fairCoinWalk
    let K := Optimization.stdSimplex (Fin 2)
    let w : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let φ₀ : Fin 2 → ℝ := fun _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let gφ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) :=
      fun φ _ _ _ i ↦ if i = 0 then φ 0 - 1 else φ 1 + 1
    let gσ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ s _ _ ↦ s
    let gρ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ r _ ↦ r
    let gυ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ _ u ↦ u
    let gt : ℕ → Bool → Fin 2 → Fin 2 → ℝ := fun _ ω m _ ↦
      if ω then (if m = 0 then 1 / 2 else 1 / 3) else (if m = 0 then -(1 / 2) else -(1 / 3))
    let traj : Bool → ℕ → (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun ω ↦
      dpflTrajectory K K K w gσ gρ gυ (1 / Real.sqrt 4) (1 / Real.sqrt 4)
        (1 / Real.sqrt 4) (1 / Real.sqrt 4) (fun k ↦ gt k ω) φ₀ x₀ x₀ x₀
    IsProbabilityMeasure P ∧
    Supermartingale Y ℱ P ∧
    (Y 0 =ᵐ[P] 0) ∧
    (∀ k < 4, ∀ᵐ ω ∂P, |Y (k + 1) ω - Y k ω| ≤ (1 : ℝ)) ∧
    MeasurableSet {ω | (1 : ℝ) ≤ Y 4 ω} ∧
    0 < P.real {ω | 1 ≤ Y 4 ω} ∧
    (K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧ x₀ ∈ K) ∧
    ((∀ m : Fin 2, 0 ≤ w m) ∧ (∑ m : Fin 2, w m = 1)) ∧
    (∀ t < 4, ∀ m i : Fin 2,
      ∫ ω in {ω | 1 ≤ Y 4 ω}ᶜ,
        (gt t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i) ^ 2 ∂P ≤
        P.real {ω | 1 ≤ Y 4 ω}ᶜ * ((6 : ℝ) ^ 2 / (4 : ℝ))) ∧
    ∃ Dmax : ℝ, 0 ≤ Dmax ∧
      (∀ᵐ ω ∂P, 1 ≤ Y 4 ω →
        ∑ t ∈ Finset.range 4,
          dpflIterStationarity K K K w gφ gσ gρ gυ 4 1 1 1 (traj ω) t ≤ Dmax) ∧
      ∫ ω, ((1 / (4 : ℝ)) * ∑ t ∈ Finset.range 4,
        dpflIterStationarity K K K w gφ gσ gρ gυ 4 1 1 1 (traj ω) t) ∂P ≤
      (Dmax / (4 : ℝ)) * Real.exp (-(1 : ℝ) ^ 2 / (2 * (4 : ℝ) * (1 : ℝ) ^ 2)) +
        (1 / Real.sqrt 4) *
          (2 * (∑ m : Fin 2, w m * ∑ _i : Fin 2, (6 : ℝ)) + (∑ _i : Fin 2, (1 : ℝ)) / 2 +
            (quadObjective φ₀ x₀ x₀ x₀ - 0)) := by
  let P : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ := MeasureTheory.fairCoinFiltration
  let Y := MeasureTheory.fairCoinWalk
  let K := Optimization.stdSimplex (Fin 2)
  let w : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let φ₀ : Fin 2 → ℝ := fun _ ↦ 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let gφ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) :=
    fun φ _ _ _ i ↦ if i = 0 then φ 0 - 1 else φ 1 + 1
  let gσ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ s _ _ ↦ s
  let gρ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ r _ ↦ r
  let gυ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ _ u ↦ u
  let gt : ℕ → Bool → Fin 2 → Fin 2 → ℝ := fun _ ω m _ ↦
    if ω then (if m = 0 then 1 / 2 else 1 / 3) else (if m = 0 then -(1 / 2) else -(1 / 3))
  let traj : Bool → ℕ → (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun ω ↦
    dpflTrajectory K K K w gσ gρ gυ (1 / Real.sqrt 4) (1 / Real.sqrt 4)
      (1 / Real.sqrt 4) (1 / Real.sqrt 4) (fun k ↦ gt k ω) φ₀ x₀ x₀ x₀
  have hw : ∀ m : Fin 2, 0 ≤ w m := fun m ↦ by fin_cases m <;> norm_num [w]
  have hw_sum : ∑ m : Fin 2, w m = 1 := by simp [w, Fin.sum_univ_two]; norm_num
  have hsqrt4 : Real.sqrt (4 : ℕ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsm : (1 : ℝ) ≤ 2 * Real.sqrt (4 : ℕ) := by rw [hsqrt4]; norm_num
  have hsup : Supermartingale Y ℱ P := MeasureTheory.martingale_fairCoinWalk.supermartingale
  have hY0 : Y 0 =ᵐ[P] 0 := ae_of_all _ fun b ↦ MeasureTheory.fairCoinWalk_zero b
  have hbound : ∀ k < 4, ∀ᵐ ω ∂P, |Y (k + 1) ω - Y k ω| ≤ (1 : ℝ) := by
    intro k _
    refine ae_of_all _ fun b ↦ ?_
    cases k <;> cases b <;> simp [Y, MeasureTheory.fairCoinWalk_apply]
  have hset : {ω : Bool | (1 : ℝ) ≤ Y 4 ω} = {true} := by
    ext b; cases b <;> simp [Y]
  have hpos : 0 < P.real {ω | 1 ≤ Y 4 ω} := by
    rw [hset, ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton true) (Set.mem_singleton true) (by decide)]
    norm_num
  let S : Bool → ℝ := fun ω ↦ ∑ t ∈ Finset.range 4,
    dpflIterStationarity K K K w gφ gσ gρ gυ 4 1 1 1 (traj ω) t
  let Dmax : ℝ := max 0 (S true)
  have hDmax : 0 ≤ Dmax := le_max_left _ _
  have hS_bound : ∀ᵐ ω ∂P, 1 ≤ Y 4 ω → S ω ≤ Dmax :=
    ae_of_all _ fun ω hω ↦ by
      have htrue : ω = true := by
        cases ω
        · simp [Y] at hω; norm_num at hω
        · rfl
      subst htrue
      exact le_max_right _ _
  have hx0 : x₀ ∈ K := by
    rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [x₀]
    · simp [x₀, Fin.sum_univ_two]
  have hKcl : IsClosed K := Optimization.isClosed_stdSimplex
  have hKcv : Convex ℝ K := Optimization.convex_stdSimplex
  have hKne : K.Nonempty := Optimization.stdSimplex_nonempty
  have hvar_compl : ∀ t < 4, ∀ m i : Fin 2,
      ∫ ω in {ω | 1 ≤ Y 4 ω}ᶜ,
        (gt t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i) ^ 2 ∂P ≤
        P.real {ω | 1 ≤ Y 4 ω}ᶜ * ((6 : ℝ) ^ 2 / (4 : ℝ)) := by
    intro t ht m i
    have hpt_le : ∀ ω : Bool,
        (gt t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i) ^ 2 ≤ (6 : ℝ) ^ 2 / 4 := by
      intro ω
      have hg_le : |gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i| ≤ 5 / 2 := by
        have ht3 : (t : ℝ) ≤ 3 := by exact_mod_cast (by omega : t ≤ 3)
        have h0 := quadTrajectory_phi_bound (K := K) hw hw_sum.le gt φ₀ (fun _ ↦ rfl) x₀ ω t
          (by omega) 0
        have h1 := quadTrajectory_phi_bound (K := K) hw hw_sum.le gt φ₀ (fun _ ↦ rfl) x₀ ω t
          (by omega) 1
        dsimp [gφ]
        split_ifs
        · calc |(traj ω t).1 0 - 1| ≤ |(traj ω t).1 0| + |(1 : ℝ)| := abs_sub _ _
            _ ≤ 3 / 2 + 1 := by norm_num; linarith
            _ = 5 / 2 := by norm_num
        · calc |(traj ω t).1 1 + 1| ≤ |(traj ω t).1 1| + |(1 : ℝ)| := abs_add_le _ _
            _ ≤ 3 / 2 + 1 := by norm_num; linarith
            _ = 5 / 2 := by norm_num
      have hgt_le : |gt t ω m i| ≤ 1 / 2 := by dsimp [gt]; split_ifs <;> norm_num
      have hdiff : |gt t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
          (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i| ≤ 3 := by
        calc |gt t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
              (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i|
            ≤ |gt t ω m i| + |gφ (traj ω t).1 (traj ω (t + 1)).2.1
                (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i| := abs_sub _ _
          _ ≤ 1 / 2 + 5 / 2 := by linarith
          _ = 3 := by norm_num
      have hsq := sq_le_sq' (by linarith [abs_nonneg (gt t ω m i - gφ (traj ω t).1
        (traj ω (t + 1)).2.1 (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i)]) hdiff
      rw [sq_abs] at hsq
      linarith
    have hc : ∫ _ in {ω | (1 : ℝ) ≤ Y 4 ω}ᶜ, ((6 : ℝ) ^ 2 / 4) ∂P =
        P.real {ω | (1 : ℝ) ≤ Y 4 ω}ᶜ * ((6 : ℝ) ^ 2 / 4) := by
      rw [setIntegral_const, smul_eq_mul]
    calc ∫ ω in {ω | (1 : ℝ) ≤ Y 4 ω}ᶜ,
          (gt t ω m i - gφ (traj ω t).1 (traj ω (t + 1)).2.1
            (traj ω (t + 1)).2.2.1 (traj ω (t + 1)).2.2.2 i) ^ 2 ∂P
        ≤ ∫ _ in {ω | (1 : ℝ) ≤ Y 4 ω}ᶜ, ((6 : ℝ) ^ 2 / 4) ∂P :=
          integral_mono_ae
            (Integrable.of_finite.integrableOn)
            (integrableOn_const (hs := measure_ne_top _ _)) (ae_of_all _ hpt_le)
      _ = P.real {ω | (1 : ℝ) ≤ Y 4 ω}ᶜ * ((6 : ℝ) ^ 2 / 4) := hc
  have hthm3 := thm_guarant_delay P hsup hY0 zero_le_one 4 (by norm_num) hbound zero_le_one
    MeasurableSet.of_discrete hDmax hKne hKcl hKcv hKne hKcl hKcv hKne hKcl hKcv
    w hw hw_sum quadObjective 0 gφ gσ gρ gυ
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) 1 1 1 hsm hsm hsm (fun _ _ ↦ 6) (fun _ _ ↦ by norm_num)
    gt φ₀ hx0 hx0 hx0 (fun φ σ ρ υ ↦ quadObjective_nonneg φ σ ρ υ)
    quadObjective_smooth_phi quadObjective_hasLipschitzGrad_sigma
    quadObjective_hasLipschitzGrad_rho quadObjective_hasLipschitzGrad_upsilon
    (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite)
    (fun _ _ _ _ ↦ Integrable.of_finite)
    (fun _ _ _ _ ↦ Integrable.of_finite)
    (fun _ _ _ _ ↦ Integrable.of_finite)
    hvar_compl hS_bound
  exact ⟨inferInstance, hsup, hY0, hbound, MeasurableSet.of_discrete, hpos,
    ⟨hKne, hKcl, hKcv, hx0⟩, ⟨hw, hw_sum⟩, hvar_compl, Dmax, hDmax, hS_bound, hthm3⟩

end NonVacuityWitnesses

end Papers.arxiv_2501_11745
