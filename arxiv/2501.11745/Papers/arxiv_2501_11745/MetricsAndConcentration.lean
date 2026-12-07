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

public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Probability.Martingale.Azuma
public import Papers.arxiv_2501_11745.SystemModel

/-!
# Online Learning Metrics, Projected Gradients, and Azuma Concentration Lemmas

Formalizes Definitions 1–4 (Disparity, Divergence, Variance, and Regret), Definition 5
(Projected Gradient), Lemma 1 (Supermartingale Azuma tail bound), and Lemma 2 (Projected
gradient inner-product descent inequality) of `arXiv:2501.11745v2`.

## Main declarations

* `Papers.«arxiv-2501.11745».bsCondDiff`, `Papers.«arxiv-2501.11745».disparity`,
  `Papers.«arxiv-2501.11745».bsDisparity`,
  `Papers.«arxiv-2501.11745».condExp_bsStrategy_sub_bsDisparity`:
  inter-BS conditional performance disparity and conditional expectation decomposition.
* `Papers.«arxiv-2501.11745».userCondDiff`, `Papers.«arxiv-2501.11745».divergence`,
  `Papers.«arxiv-2501.11745».userDivergence`,
  `Papers.«arxiv-2501.11745».condExp_userStrategy_sub_userDivergence`:
  intra-BS inter-user conditional performance divergence and conditional expectation decomposition.
* `Papers.«arxiv-2501.11745».condHitDrift`, `Papers.«arxiv-2501.11745».temporalVariance`,
  `Papers.«arxiv-2501.11745».historyShiftVariance`, `Papers.«arxiv-2501.11745».regret`,
  `Papers.«arxiv-2501.11745».regretAgainstComparator`:
  temporal non-stationarity variance and online caching regret over a `τ`-slot horizon.
* `Papers.«arxiv-2501.11745».projectedGradient`,
  `Papers.«arxiv-2501.11745».scaledProjectedGradient`,
  `Papers.«arxiv-2501.11745».inner_projectedGradient_ge_norm_sq`,
  `Papers.«arxiv-2501.11745».inner_scaledProjectedGradient_ge_norm_sq`:
  projected gradient operators via `Optimization.convexProj` and Euclidean variational descent
  inequalities (Lemma `\label{lm:gradient}`).
* `Papers.«arxiv-2501.11745».supermartingale_azuma_tail`:
  one-sided Azuma concentration bound for bounded-difference supermartingales via
  `MeasureTheory.Supermartingale.measureReal_sub_ge_le_exp_const` (Lemma `\label{lm:martingale}`).

## Source correspondence

* `single_main.tex` (`arXiv:2501.11745v2`), Section
  `\label{sec:online_algo}` (Definitions 1–4, Eqs. (239)–(276)) and Section
  `\label{sec:theo_guarant}` (Definition 5 Eq. (406), Lemma `\label{lm:martingale}`, and
  Lemma `\label{lm:gradient}`).

## Formalization notes

See `README.md#formalization-notes` for statement discrepancies regarding Definition 1–3
orientations and conditioning indices in Appendix A, one-sided vs. two-sided increment bounds in
Lemma 1, and the `π` vs. `1/π` scaling factor and domain `x ∈ K` in Definition 5 and Lemma 2.
-/

@[expose] public section

open Filter Finset MeasureTheory PaperLib Set
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2501_11745

/-! ### Conditional expectation pull-out and linear combination helpers -/

section CondExpHelpers

private lemma condExp_finset_sum_const_mul {Ω α : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (S : Finset α)
    (w : α → ℝ) (X : α → Ω → ℝ) (hX : ∀ a ∈ S, Integrable (X a) P) :
    P[fun ω ↦ ∑ a ∈ S, w a * X a ω | m] =ᵐ[P] fun ω ↦ ∑ a ∈ S, w a * (P[X a | m] ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : P[(0 : Ω → ℝ) | m] =ᵐ[P] (0 : Ω → ℝ) := EventuallyEq.of_eq condExp_zero
    have hcon := (condExp_congr_ae (ae_of_all P fun ω ↦ by simp :
      (fun ω ↦ ∑ a ∈ (∅ : Finset α), w a * X a ω) =ᵐ[P] (0 : Ω → ℝ))).trans h0
    refine hcon.mono fun ω hω ↦ ?_
    simpa only [Finset.sum_empty, Pi.zero_apply] using hω
  | @insert a S ha ih =>
    have ha_int : Integrable (X a) P := hX a (Finset.mem_insert_self a S)
    have hS_int : ∀ x ∈ S, Integrable (X x) P := fun x hx ↦
      hX x (Finset.mem_insert_of_mem hx)
    have hsum_int : Integrable (fun ω ↦ ∑ x ∈ S, w x * X x ω) P := by
      have h := integrable_finsetSum' S fun x hx ↦ (hS_int x hx).const_mul (w x)
      convert h using 1
      ext ω
      simp only [Finset.sum_apply]
    have hadd := condExp_add (ha_int.const_mul (w a)) hsum_int m
    have hmul : P[fun ω ↦ w a * X a ω | m] =ᵐ[P] fun ω ↦ w a * (P[X a | m] ω) := by
      have hsm : P[w a • X a | m] =ᵐ[P] w a • P[X a | m] := condExp_smul (w a) (X a) m
      have heq : (fun ω ↦ w a * X a ω) = w a • X a := by
        ext ω; simp only [Pi.smul_apply, smul_eq_mul]
      rw [heq]
      refine hsm.mono fun ω hω ↦ ?_
      simpa only [Pi.smul_apply, smul_eq_mul] using hω
    have hinsert : (fun ω ↦ ∑ x ∈ insert a S, w x * X x ω) =
        (fun ω ↦ w a * X a ω) + fun ω ↦ ∑ x ∈ S, w x * X x ω := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [hinsert]
    filter_upwards [hadd, hmul, ih hS_int] with ω h1 h2 h3
    simp only [Finset.sum_insert ha, Pi.add_apply] at h1 ⊢
    rw [h1, h2, h3]

end CondExpHelpers

/-! ### Definitions 1–4: Disparity, Divergence, Variance, and Regret -/

section OnlineMetrics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)

/-- Conditional expectation difference
`Δ_b^{T+1}(υ_b, υ_{b'}) = E[Q(φ̄_{b'}^{T+1}) | D_b^T] - E[Q(φ̄_b^{T+1}) | D_b^T]`
between neighboring BS `b'` and reference BS `b` (Eq. (246)). -/
noncomputable def bsCondDiff {β : Type*} (ℱ : Filtration ℕ mΩ) (T : ℕ)
    (qBar : β → Ω → ℝ) (b b' : β) (ω : Ω) : ℝ :=
  (P[qBar b' | ℱ T] ω) - (P[qBar b | ℱ T] ω)

/-- Defining formula for `bsCondDiff`. -/
theorem bsCondDiff_def {β : Type*} (ℱ : Filtration ℕ mΩ) (T : ℕ)
    (qBar : β → Ω → ℝ) (b b' : β) (ω : Ω) :
    bsCondDiff P ℱ T qBar b b' ω = (P[qBar b' | ℱ T] ω) - (P[qBar b | ℱ T] ω) := rfl

/-- **Definition 1 (Disparity)**: `S_b^{T+1}(ρ_{≠ b}^T) = ∑ b' ∈ N, ρ b' * Δ_b^{T+1}(b, b')`
(Eq. (242)). -/
noncomputable def disparity {β : Type*} (ℱ : Filtration ℕ mΩ) (T : ℕ)
    (N : Finset β) (ρ : β → ℝ) (b : β) (qBar : β → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ b' ∈ N, ρ b' * bsCondDiff P ℱ T qBar b b' ω

/-- Defining formula for `disparity`. -/
theorem disparity_def {β : Type*} (ℱ : Filtration ℕ mΩ) (T : ℕ)
    (N : Finset β) (ρ : β → ℝ) (b : β) (qBar : β → Ω → ℝ) (ω : Ω) :
    disparity P ℱ T N ρ b qBar ω = ∑ b' ∈ N, ρ b' * bsCondDiff P ℱ T qBar b b' ω := rfl

/-- Oriented inter-BS disparity `∑ b' ∈ N, ρ b' * (E[qBar b | ℱ T] - E[qBar b' | ℱ T])`
measuring own-BS performance excess over neighboring BSs (used as the subtracted penalty in
Appendix A, Eq. (710)). -/
noncomputable def bsDisparity {β : Type*} (ℱ : Filtration ℕ mΩ) (T : ℕ)
    (N : Finset β) (ρ : β → ℝ) (b : β) (qBar : β → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ b' ∈ N, ρ b' * ((P[qBar b | ℱ T] ω) - (P[qBar b' | ℱ T] ω))

/-- Defining formula for `bsDisparity`. -/
theorem bsDisparity_def {β : Type*} (ℱ : Filtration ℕ mΩ) (T : ℕ)
    (N : Finset β) (ρ : β → ℝ) (b : β) (qBar : β → Ω → ℝ) (ω : Ω) :
    bsDisparity P ℱ T N ρ b qBar ω =
      ∑ b' ∈ N, ρ b' * ((P[qBar b | ℱ T] ω) - (P[qBar b' | ℱ T] ω)) := rfl

/-- Relationship `bsDisparity = -disparity`. -/
theorem bsDisparity_eq_neg_disparity {β : Type*} (ℱ : Filtration ℕ mΩ) (T : ℕ)
    (N : Finset β) (ρ : β → ℝ) (b : β) (qBar : β → Ω → ℝ) (ω : Ω) :
    bsDisparity P ℱ T N ρ b qBar ω = -disparity P ℱ T N ρ b qBar ω := by
  simp only [bsDisparity_def, disparity_def, bsCondDiff_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  ring

/-- Conditional expectation decomposition for the inter-BS aggregated strategy (Appendix A,
Steps (a)–(b), Eq. (710)): for simplex weights `ρ` over `N`,
`E[∑ b' ∈ N, ρ b' * qBar b' | ℱ T] =ᵐ[P] E[qBar b | ℱ T] - bsDisparity`. -/
theorem condExp_bsStrategy_sub_bsDisparity {β : Type*}
    (ℱ : Filtration ℕ mΩ) (T : ℕ) (N : Finset β) (ρ : β → ℝ)
    (hρ : IsSimplexWeights N ρ) (b : β) (qBar : β → Ω → ℝ)
    (hq : ∀ b' ∈ N, Integrable (qBar b') P) :
    P[fun ω ↦ ∑ b' ∈ N, ρ b' * qBar b' ω | ℱ T] =ᵐ[P]
      fun ω ↦ (P[qBar b | ℱ T] ω) - bsDisparity P ℱ T N ρ b qBar ω := by
  filter_upwards [condExp_finset_sum_const_mul (P := P) N ρ qBar hq] with ω hω
  rw [hω, hρ.sum_mul_eq_self_add b (fun b' ↦ P[qBar b' | ℱ T] ω), bsDisparity_def]
  simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  ring

/-- Conditional expectation difference
`Δ_i^{T+1}(σ_{b,i,f}, σ_{b,i',f}) = E[Q(φ̄_{b,i',f}^{T+1}) | D_b^T] -
  E[Q(φ̃_{b,i,f}^{T+1}) | D_b^T]` between neighbor user `i'` and user `i` (Eq. (258)). -/
noncomputable def userCondDiff {ι : Type*} (ℱ : Filtration ℕ mΩ) (T : ℕ)
    (qTilde qBar : ι → Ω → ℝ) (i i' : ι) (ω : Ω) : ℝ :=
  (P[qBar i' | ℱ T] ω) - (P[qTilde i | ℱ T] ω)

/-- Defining formula for `userCondDiff`. -/
theorem userCondDiff_def {ι : Type*} (ℱ : Filtration ℕ mΩ) (T : ℕ)
    (qTilde qBar : ι → Ω → ℝ) (i i' : ι) (ω : Ω) :
    userCondDiff P ℱ T qTilde qBar i i' ω = (P[qBar i' | ℱ T] ω) - (P[qTilde i | ℱ T] ω) := rfl

/-- **Definition 2 (Divergence)**: `H_b^{T+1}(υ_{≠ i}^T) = ∑ i' ∈ U, υ i' * Δ_i^{T+1}(i, i')`
(Eq. (254)). -/
noncomputable def divergence {ι : Type*} (ℱ : Filtration ℕ mΩ) (T : ℕ)
    (U : Finset ι) (υ : ι → ℝ) (i : ι) (qTilde qBar : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i' ∈ U, υ i' * userCondDiff P ℱ T qTilde qBar i i' ω

/-- Defining formula for `divergence`. -/
theorem divergence_def {ι : Type*} (ℱ : Filtration ℕ mΩ) (T : ℕ)
    (U : Finset ι) (υ : ι → ℝ) (i : ι) (qTilde qBar : ι → Ω → ℝ) (ω : Ω) :
    divergence P ℱ T U υ i qTilde qBar ω =
      ∑ i' ∈ U, υ i' * userCondDiff P ℱ T qTilde qBar i i' ω := rfl

/-- Oriented intra-BS user divergence
`∑ i' ∈ U, υ i' * (E[qTilde i | ℱ T] - E[qTilde i' | ℱ T])` measuring user `i`'s performance
excess over associated users `i' ∈ U` (Appendix A, Steps (c)–(d), Eq. (712)). -/
noncomputable def userDivergence {ι : Type*} (ℱ : Filtration ℕ mΩ) (T : ℕ)
    (U : Finset ι) (υ : ι → ℝ) (i : ι) (qTilde : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i' ∈ U, υ i' * ((P[qTilde i | ℱ T] ω) - (P[qTilde i' | ℱ T] ω))

/-- Defining formula for `userDivergence`. -/
theorem userDivergence_def {ι : Type*} (ℱ : Filtration ℕ mΩ) (T : ℕ)
    (U : Finset ι) (υ : ι → ℝ) (i : ι) (qTilde : ι → Ω → ℝ) (ω : Ω) :
    userDivergence P ℱ T U υ i qTilde ω =
      ∑ i' ∈ U, υ i' * ((P[qTilde i | ℱ T] ω) - (P[qTilde i' | ℱ T] ω)) := rfl

/-- Relationship `userDivergence = -divergence` when the user utility family coincides with
`qTilde`. -/
theorem userDivergence_eq_neg_divergence {ι : Type*} (ℱ : Filtration ℕ mΩ) (T : ℕ)
    (U : Finset ι) (υ : ι → ℝ) (i : ι) (qTilde : ι → Ω → ℝ) (ω : Ω) :
    userDivergence P ℱ T U υ i qTilde ω =
      -divergence P ℱ T U υ i qTilde qTilde ω := by
  simp only [userDivergence_def, divergence_def, userCondDiff_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  ring

/-- Conditional expectation decomposition for the intra-BS user-aggregated strategy (Appendix A,
Steps (c)–(d), Eq. (712)): for simplex weights `υ` over `U`,
`E[∑ i' ∈ U, υ i' * qTilde i' | ℱ T] =ᵐ[P] E[qTilde i | ℱ T] - userDivergence`. -/
theorem condExp_userStrategy_sub_userDivergence {ι : Type*}
    (ℱ : Filtration ℕ mΩ) (T : ℕ) (U : Finset ι) (υ : ι → ℝ)
    (hυ : IsSimplexWeights U υ) (i : ι) (qTilde : ι → Ω → ℝ)
    (hq : ∀ i' ∈ U, Integrable (qTilde i') P) :
    P[fun ω ↦ ∑ i' ∈ U, υ i' * qTilde i' ω | ℱ T] =ᵐ[P]
      fun ω ↦ (P[qTilde i | ℱ T] ω) - userDivergence P ℱ T U υ i qTilde ω := by
  filter_upwards [condExp_finset_sum_const_mul (P := P) U υ qTilde hq] with ω hω
  rw [hω, hυ.sum_mul_eq_self_add i (fun i' ↦ P[qTilde i' | ℱ T] ω), userDivergence_def]
  simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  ring

/-- Conditional cache-hit drift `Δ Q̄(φ̃_b^t) = E[Q(φ̃_b^T) | D_b^T] - E[Q(φ̃_b^t) | D_b^t]`
across time slots `t` and `T` (Eq. (267)). -/
noncomputable def condHitDrift (ℱ : Filtration ℕ mΩ) (T t : ℕ)
    (qTilde : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (P[qTilde T | ℱ T] ω) - (P[qTilde t | ℱ t] ω)

/-- Defining formula for `condHitDrift`. -/
theorem condHitDrift_def (ℱ : Filtration ℕ mΩ) (T t : ℕ)
    (qTilde : ℕ → Ω → ℝ) (ω : Ω) :
    condHitDrift P ℱ T t qTilde ω = (P[qTilde T | ℱ T] ω) - (P[qTilde t | ℱ t] ω) := rfl

/-- **Definition 3 (Variance)**: supremum over admissible strategy trajectories `φ ∈ Φ` of
`|∑ k ∈ range τ, σ (T + 1 - τ + k) * Δ Q̄(φ̃_b^{T + 1 - τ + k})|` (Eq. (265)). -/
noncomputable def temporalVariance {α : Type*} (ℱ : Filtration ℕ mΩ) (τ T : ℕ)
    (σ : ℕ → ℝ) (Φ : Set α) (qTilde : α → ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ⨆ φ ∈ Φ, |∑ k ∈ Finset.range τ,
    σ (T + 1 - τ + k) * condHitDrift P ℱ T (T + 1 - τ + k) (qTilde φ) ω|

/-- Defining formula for `temporalVariance`. -/
theorem temporalVariance_def {α : Type*} (ℱ : Filtration ℕ mΩ) (τ T : ℕ)
    (σ : ℕ → ℝ) (Φ : Set α) (qTilde : α → ℕ → Ω → ℝ) (ω : Ω) :
    temporalVariance P ℱ τ T σ Φ qTilde ω =
      ⨆ φ ∈ Φ, |∑ k ∈ Finset.range τ,
        σ (T + 1 - τ + k) * condHitDrift P ℱ T (T + 1 - τ + k) (qTilde φ) ω| := rfl

/-- Temporal conditioning-horizon variance
`V_b^T(σ) = |∑ k ∈ range τ, σ t_k * (E[q_{t_k} | ℱ T] - E[q_{t_k} | ℱ (t_k - 1)])|`
measuring the conditional expectation shift between time `t_k - 1` and time `T`
(Appendix A, Step (e), Eq. (713)). -/
noncomputable def historyShiftVariance (ℱ : Filtration ℕ mΩ) (τ T : ℕ)
    (σ : ℕ → ℝ) (qSeq : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  |∑ k ∈ Finset.range τ,
    σ (T + 1 - τ + k) *
      ((P[qSeq (T + 1 - τ + k) | ℱ T] ω) - (P[qSeq (T + 1 - τ + k) | ℱ (T - τ + k)] ω))|

/-- Defining formula for `historyShiftVariance`. -/
theorem historyShiftVariance_def (ℱ : Filtration ℕ mΩ) (τ T : ℕ)
    (σ : ℕ → ℝ) (qSeq : ℕ → Ω → ℝ) (ω : Ω) :
    historyShiftVariance P ℱ τ T σ qSeq ω =
      |∑ k ∈ Finset.range τ,
        σ (T + 1 - τ + k) *
          ((P[qSeq (T + 1 - τ + k) | ℱ T] ω) -
            (P[qSeq (T + 1 - τ + k) | ℱ (T - τ + k)] ω))| := rfl

/-- Temporal conditioning shift inequality (Appendix A, Step (e), Eq. (713)):
`∑ k ∈ range τ, σ t_k * E[q_{t_k} | ℱ T] ≥
  ∑ k ∈ range τ, σ t_k * E[q_{t_k} | ℱ (t_k - 1)] - historyShiftVariance P ℱ τ T σ qSeq`. -/
theorem sum_condExp_sub_ge_sub_historyShiftVariance (ℱ : Filtration ℕ mΩ) (τ T : ℕ)
    (σ : ℕ → ℝ) (qSeq : ℕ → Ω → ℝ) (ω : Ω) :
    ∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * (P[qSeq (T + 1 - τ + k) | ℱ T] ω) ≥
      (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * (P[qSeq (T + 1 - τ + k) | ℱ (T - τ + k)] ω)) -
        historyShiftVariance P ℱ τ T σ qSeq ω := by
  have habs := neg_abs_le (∑ k ∈ Finset.range τ,
    σ (T + 1 - τ + k) *
      ((P[qSeq (T + 1 - τ + k) | ℱ T] ω) - (P[qSeq (T + 1 - τ + k) | ℱ (T - τ + k)] ω)))
  have hsplit : (∑ k ∈ Finset.range τ,
      σ (T + 1 - τ + k) *
        ((P[qSeq (T + 1 - τ + k) | ℱ T] ω) - (P[qSeq (T + 1 - τ + k) | ℱ (T - τ + k)] ω))) =
      (∑ k ∈ Finset.range τ, σ (T + 1 - τ + k) * (P[qSeq (T + 1 - τ + k) | ℱ T] ω)) -
      (∑ k ∈ Finset.range τ,
        σ (T + 1 - τ + k) * (P[qSeq (T + 1 - τ + k) | ℱ (T - τ + k)] ω)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [← historyShiftVariance_def] at habs
  linarith

/-- Cumulative cache hit over the `τ`-slot window `T + 1 - τ, ..., T`. -/
def windowCacheHit (τ T : ℕ) (qSeq : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range τ, qSeq (T + 1 - τ + k) ω

/-- Defining formula for `windowCacheHit`. -/
theorem windowCacheHit_def (τ T : ℕ) (qSeq : ℕ → Ω → ℝ) (ω : Ω) :
    windowCacheHit τ T qSeq ω = ∑ k ∈ Finset.range τ, qSeq (T + 1 - τ + k) ω := rfl

/-- **Definition 4 (Regret)**: supremum over comparator trajectories `φStar ∈ Φ` of cumulative
cache-hit difference `(⨆ φStar ∈ Φ, ∑ t, Q(φStar^t)) - ∑ t, Q(φ^t)` (Eq. (274)). -/
noncomputable def regret {α : Type*} (τ T : ℕ) (Φ : Set α)
    (qStar : α → ℕ → Ω → ℝ) (qOnline : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (⨆ φStar ∈ Φ, windowCacheHit τ T (qStar φStar) ω) - windowCacheHit τ T qOnline ω

/-- Defining formula for `regret`. -/
theorem regret_def {α : Type*} (τ T : ℕ) (Φ : Set α)
    (qStar : α → ℕ → Ω → ℝ) (qOnline : ℕ → Ω → ℝ) (ω : Ω) :
    regret τ T Φ qStar qOnline ω =
      (⨆ φStar ∈ Φ, windowCacheHit τ T (qStar φStar) ω) - windowCacheHit τ T qOnline ω := rfl

/-- Comparator regret against a fixed comparator sequence `qStarSeq`:
`∑ k ∈ range τ, qStarSeq t_k - ∑ k ∈ range τ, qOnline t_k`. -/
def regretAgainstComparator (τ T : ℕ) (qStarSeq qOnline : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  windowCacheHit τ T qStarSeq ω - windowCacheHit τ T qOnline ω

/-- Defining formula for `regretAgainstComparator`. -/
theorem regretAgainstComparator_def (τ T : ℕ) (qStarSeq qOnline : ℕ → Ω → ℝ) (ω : Ω) :
    regretAgainstComparator τ T qStarSeq qOnline ω =
      windowCacheHit τ T qStarSeq ω - windowCacheHit τ T qOnline ω := rfl

/-- Any comparator `φStar ∈ Φ` with bounded comparator family has `regretAgainstComparator`
bounded above by `regret`. -/
theorem regretAgainstComparator_le_regret {α : Type*} (τ T : ℕ) (Φ : Set α)
    (qStar : α → ℕ → Ω → ℝ) (qOnline : ℕ → Ω → ℝ) (ω : Ω)
    (hbdd : BddAbove ((fun φStar ↦ windowCacheHit τ T (qStar φStar) ω) '' Φ))
    {φStar : α} (hmem : φStar ∈ Φ) :
    regretAgainstComparator τ T (qStar φStar) qOnline ω ≤
      regret τ T Φ qStar qOnline ω := by
  rw [regretAgainstComparator_def, regret_def]
  have hle : windowCacheHit τ T (qStar φStar) ω ≤
      ⨆ ψ ∈ Φ, windowCacheHit τ T (qStar ψ) ω := by
    refine le_ciSup_of_le ?_ φStar ?_
    · obtain ⟨M, hM⟩ := hbdd
      refine ⟨max M 0, ?_⟩
      rintro _ ⟨ψ, rfl⟩
      by_cases hψ : ψ ∈ Φ
      · change (⨆ (_ : ψ ∈ Φ), windowCacheHit τ T (qStar ψ) ω) ≤ max M 0
        rw [ciSup_pos hψ]
        exact (hM ⟨ψ, hψ, rfl⟩).trans (le_max_left M 0)
      · change (⨆ (_ : ψ ∈ Φ), windowCacheHit τ T (qStar ψ) ω) ≤ max M 0
        simp [hψ]
    · change windowCacheHit τ T (qStar φStar) ω ≤
          ⨆ (_ : φStar ∈ Φ), windowCacheHit τ T (qStar φStar) ω
      rw [ciSup_pos hmem]
  linarith

/-- Regret is nonnegative whenever the online trajectory itself belongs to the bounded
comparator family `Φ`. -/
theorem regret_nonneg_of_mem {α : Type*} (τ T : ℕ) (Φ : Set α)
    (qStar : α → ℕ → Ω → ℝ) (ω : Ω)
    (hbdd : BddAbove ((fun φStar ↦ windowCacheHit τ T (qStar φStar) ω) '' Φ))
    {φOnline : α} (hmem : φOnline ∈ Φ) :
    0 ≤ regret τ T Φ qStar (qStar φOnline) ω := by
  have h := regretAgainstComparator_le_regret τ T Φ qStar (qStar φOnline) ω hbdd hmem
  simpa [regretAgainstComparator_def] using h

end OnlineMetrics

/-! ### Definition 5 & Lemma 2 (`lm:gradient`): Projected Gradient Descent Inequality -/

section ProjectedGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Canonical projected gradient operator (gradient mapping) on a subset `K ⊆ H`:
`∇_{K, η} f(x) = (1 / η) • (x - Π_K[x - η • g x])` where `Π_K = Optimization.convexProj K`
is the Euclidean/Hilbert metric projection onto `K`. -/
noncomputable def projectedGradient (K : Set H) (η : ℝ) (g : H → H) (x : H) : H :=
  (1 / η) • (x - Optimization.convexProj K (x - η • g x))

/-- Defining formula for `projectedGradient`. -/
theorem projectedGradient_def (K : Set H) (η : ℝ) (g : H → H) (x : H) :
    projectedGradient K η g x =
      (1 / η) • (x - Optimization.convexProj K (x - η • g x)) := rfl

/-- Step displacement identity
`Optimization.convexProj K (x - η • g x) = x - η • projectedGradient K η g x` for `η ≠ 0`. -/
theorem convexProj_sub_smul_eq {K : Set H} {η : ℝ} (hη : η ≠ 0) (g : H → H) (x : H) :
    Optimization.convexProj K (x - η • g x) = x - η • projectedGradient K η g x := by
  rw [projectedGradient_def, one_div, smul_inv_smul₀ hη, sub_sub_cancel]

/-- Paper's scaled projected gradient operator (Eq. (406)):
`∇_{K, π}^{scaled} f(x) = π • (x - Π_K[x - π • g x]) = π ^ 2 • projectedGradient K π g x`. -/
noncomputable def scaledProjectedGradient (K : Set H) (π : ℝ) (g : H → H) (x : H) : H :=
  π • (x - Optimization.convexProj K (x - π • g x))

/-- Defining formula for `scaledProjectedGradient`. -/
theorem scaledProjectedGradient_def (K : Set H) (π : ℝ) (g : H → H) (x : H) :
    scaledProjectedGradient K π g x =
      π • (x - Optimization.convexProj K (x - π • g x)) := rfl

/-- Relationship `scaledProjectedGradient K π g x = (π ^ 2) • projectedGradient K π g x`
for `π ≠ 0`. -/
theorem scaledProjectedGradient_eq_sq_smul {K : Set H} {π : ℝ} (hπ : π ≠ 0) (g : H → H) (x : H) :
    scaledProjectedGradient K π g x = (π ^ 2) • projectedGradient K π g x := by
  rw [scaledProjectedGradient_def, projectedGradient_def, smul_smul]
  congr 1
  field_simp

variable [CompleteSpace H]

/-- **Lemma 2 (`\label{lm:gradient}`, canonical gradient mapping)**:
For a nonempty closed convex set `K ⊆ H`, step size `η > 0`, gradient `g x`, and `x ∈ K`,
`‖projectedGradient K η g x‖ ^ 2 ≤ ⟪g x, projectedGradient K η g x⟫_ℝ`. -/
theorem inner_projectedGradient_ge_norm_sq {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hK : Convex ℝ K) {η : ℝ} (hη : 0 < η) (g : H → H) {x : H} (hx : x ∈ K) :
    ‖projectedGradient K η g x‖ ^ 2 ≤ inner ℝ (g x) (projectedGradient K η g x) := by
  set p := Optimization.convexProj K (x - η • g x)
  have hproj : inner ℝ ((x - η • g x) - p) (x - p) ≤ 0 :=
    Optimization.inner_sub_convexProj_le_zero hKne hKcl hK (x - η • g x) hx
  have hdecomp : (x - η • g x) - p = (x - p) - η • g x := by abel
  rw [hdecomp, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left] at hproj
  have hdisp : ‖x - p‖ ^ 2 ≤ η * inner ℝ (g x) (x - p) := by linarith
  rw [projectedGradient_def, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    real_inner_smul_right, one_div]
  have hinv_nonneg : 0 ≤ (η⁻¹) ^ 2 := sq_nonneg η⁻¹
  calc (η⁻¹) ^ 2 * ‖x - p‖ ^ 2
      ≤ (η⁻¹) ^ 2 * (η * inner ℝ (g x) (x - p)) :=
        mul_le_mul_of_nonneg_left hdisp hinv_nonneg
    _ = η⁻¹ * inner ℝ (g x) (x - p) := by field_simp [hη.ne']

/-- Weighted variational inequality for the paper's literal `scaledProjectedGradient`
(Eq. (406)): for `π > 0` and `x ∈ K`,
`‖scaledProjectedGradient K π g x‖ ^ 2 ≤
  π ^ 2 * inner ℝ (g x) (scaledProjectedGradient K π g x)`. -/
theorem norm_sq_scaledProjectedGradient_le {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hK : Convex ℝ K) {π : ℝ} (hπ : 0 < π) (g : H → H) {x : H} (hx : x ∈ K) :
    ‖scaledProjectedGradient K π g x‖ ^ 2 ≤
      π ^ 2 * inner ℝ (g x) (scaledProjectedGradient K π g x) := by
  have hcan := inner_projectedGradient_ge_norm_sq hKne hKcl hK hπ g hx
  rw [scaledProjectedGradient_eq_sq_smul hπ.ne' g x, norm_smul,
    Real.norm_of_nonneg (sq_nonneg π), mul_pow, real_inner_smul_right]
  calc (π ^ 2) ^ 2 * ‖projectedGradient K π g x‖ ^ 2
      ≤ (π ^ 2) ^ 2 * inner ℝ (g x) (projectedGradient K π g x) :=
        mul_le_mul_of_nonneg_left hcan (sq_nonneg _)
    _ = π ^ 2 * (π ^ 2 * inner ℝ (g x) (projectedGradient K π g x)) := by ring

/-- **Lemma 2 (`\label{lm:gradient}`, literal Eq. (406) on `0 < π ≤ 1`)**:
When `0 < π ≤ 1` (in particular for `π = 1 / √T` with `T ≥ 1`) and `x ∈ K`, the literal scaled
projected gradient satisfies
`‖scaledProjectedGradient K π g x‖ ^ 2 ≤ inner ℝ (g x) (scaledProjectedGradient K π g x)`. -/
theorem inner_scaledProjectedGradient_ge_norm_sq {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hK : Convex ℝ K) {π : ℝ} (hπ_pos : 0 < π) (hπ_le : π ≤ 1) (g : H → H) {x : H} (hx : x ∈ K) :
    ‖scaledProjectedGradient K π g x‖ ^ 2 ≤ inner ℝ (g x) (scaledProjectedGradient K π g x) := by
  have hcan := inner_projectedGradient_ge_norm_sq hKne hKcl hK hπ_pos g hx
  have hinner_nonneg : 0 ≤ inner ℝ (g x) (projectedGradient K π g x) :=
    (sq_nonneg _).trans hcan
  have hpi4 : π ^ 4 ≤ π ^ 2 := by
    have hpi_sq : π ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg π]
  rw [scaledProjectedGradient_eq_sq_smul hπ_pos.ne' g x, norm_smul,
    Real.norm_of_nonneg (sq_nonneg π), mul_pow, real_inner_smul_right]
  calc (π ^ 2) ^ 2 * ‖projectedGradient K π g x‖ ^ 2
      ≤ (π ^ 2) ^ 2 * inner ℝ (g x) (projectedGradient K π g x) :=
        mul_le_mul_of_nonneg_left hcan (sq_nonneg _)
    _ = π ^ 4 * inner ℝ (g x) (projectedGradient K π g x) := by ring
    _ ≤ π ^ 2 * inner ℝ (g x) (projectedGradient K π g x) :=
        mul_le_mul_of_nonneg_right hpi4 hinner_nonneg

end ProjectedGradient

/-! ### Lemma 1 (`lm:martingale`): Supermartingale Azuma Tail Bound -/

section SupermartingaleAzuma

/-- **Lemma 1 (`\label{lm:martingale}`)**: If `Y` is a discrete-time real-valued supermartingale
with respect to `(ℱ, P)` on a probability space starting at `Y 0 =ᵐ[P] 0` with bounded increments
`|Y (k + 1) - Y k| ≤ C` `P`-a.e. (`0 ≤ C`) for all `k < T`, then for every `lam ≥ 0`,
`P.real {ω | lam ≤ Y T ω} ≤ Real.exp (-lam ^ 2 / (2 * T * C ^ 2))`. -/
theorem supermartingale_azuma_tail {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ}
    (hY : Supermartingale Y ℱ P) (hY0 : Y 0 =ᵐ[P] 0) {C : ℝ} (hC : 0 ≤ C) (T : ℕ)
    (hbound : ∀ k < T, ∀ᵐ ω ∂P, |Y (k + 1) ω - Y k ω| ≤ C)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    P.real {ω | lam ≤ Y T ω} ≤ Real.exp (-lam ^ 2 / (2 * (T : ℝ) * C ^ 2)) := by
  have haz := hY.measureReal_sub_ge_le_exp_const hC T hbound hlam
  have hmeas : P.real {ω | lam ≤ Y T ω} = P.real {ω | lam ≤ Y T ω - Y 0 ω} := by
    refine measureReal_congr ?_
    filter_upwards [hY0] with ω hω
    simp only [Pi.zero_apply] at hω
    rw [hω, sub_zero]
  rwa [hmeas]

end SupermartingaleAzuma

end Papers.arxiv_2501_11745
