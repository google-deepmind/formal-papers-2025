module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqian Qin, Yuchao Tang, Jigen Peng,
   "Nonlinear forward-backward-half forward splitting with momentum for monotone inclusions",
   arXiv:2510.24489 (arXiv:2510.24489v2), https://arxiv.org/abs/2510.24489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2510_24489.StochasticPreliminaries

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Adaptedness, Integrability, Lyapunov Function, and Conditional Laws for Algorithm 4.1

Formalizes the measurability, integrability, conditional-expectation, and Lyapunov constructions
for Section 4 of Qin, Tang, and Peng (`arXiv:2510.24489v2`, L654–740 & L893–903):

- Jensen Lipschitzness `StochAssumption4_1.lipschitz_B` and per-step resolvent inclusion
  `stochY_inclusion` (eq. `\label{20}`, L740).
- Lipschitz continuity of `M_k`, `B + C`, and automatic strong adaptedness + `L²(P)` regularity
  of the iterates `(x_k, ω_k, u_k, x̄_k, y_k)`.
- Conditional expectation identities under `ℱ_k` and `ℱ_{k+1/2}`, including the anchor Bernoulli
  formula (eqs. `\label{32}`–`\label{33}`, L839–845) and variance bound (`\label{30}`, L820).
- Stochastic Lyapunov function `\Gamma_k(x)` (`stochLyapunov`, eq. `\label{Gammak}`, L713) and its
  nonnegativity / lower bound (`stochLyapunov_lower_bound`, eq. `\label{37}`, L897–901).

## Main declarations

* `stochY_inclusion`: pathwise warped-resolvent inclusion for `stochY`.
* `stronglyAdapted_and_memLp_stochState`: strong adaptedness and `L²(P)` integrability for
  `stochX`, `stochW`, `stochU`, `stochXBar`, and `stochY`.
* `condExp_stochW_succ_sub_sq`: Bernoulli anchor conditional expectation identity (eqs.
  `\label{32}`–`\label{33}`).
* `stochLyapunov`, `stochLyapunov_lower_bound`: `\Gamma_k(x)` and its coercivity lower bound.

## Source correspondence

* `\label{Gammak}` & `\label{20}` (`nonlinearFBHF20251028_1_.tex` L713, L740):
  `stochLyapunov`, `stochY_inclusion`.
* `\label{32}`–`\label{33}` & `\label{37}` (`nonlinearFBHF20251028_1_.tex` L839–845, L897–901):
  `condExp_stochW_succ_sub_sq`, `stochLyapunov_lower_bound`.

## Formalization Notes

In the proof opening of Lemma 4.1 (`nonlinearFBHF20251028_1_.tex` L737), `(B + C) x_k` is a
typographical slip for `(B + C) \omega_k`; both Algorithm 4.1 (L666) and eq. `\label{20}` (L740)
use `(B + C) \omega_k`, which `stochY` and `stochY_inclusion` formalize faithfully.
-/

public section

namespace Papers.arxiv_2510_24489

open Bornology Filter Finset MeasureTheory ProbabilityTheory Set Topology
open MonotoneOperator VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal

section StochasticRegularity

variable {Ω Ξ_idx H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ ℱ_half : Filtration ℕ mΩ} {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H}
  {B_ξ : Ξ_idx → H → H} {M : ℕ → H → H} {LSeq : ℕ → ℝ} {θ β γ p : ℝ}
  {ξ : ℕ → Ω → Ξ_idx} {δ : ℕ → Ω → Bool}

private lemma integrable_metricNorm_sq (T : H →L[ℝ] H) {Y : Ω → H} (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ metricNorm T (Y ω) ^ 2) P := by
  have hnorm_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mp hY
  have hsm : AEStronglyMeasurable (fun ω ↦ metricNorm T (Y ω) ^ 2) P :=
    ((continuous_pow 2).comp (continuous_metricNorm T)).comp_aestronglyMeasurable
      hY.aestronglyMeasurable
  refine (hnorm_sq.const_mul ‖T‖).mono' hsm (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), metricNorm_def]
  have hle_max : ⟪Y ω, T (Y ω)⟫_ℝ ≤ ‖T‖ * ‖Y ω‖ ^ 2 := by
    calc
      ⟪Y ω, T (Y ω)⟫_ℝ ≤ ‖Y ω‖ * ‖T (Y ω)‖ := real_inner_le_norm _ _
      _ ≤ ‖Y ω‖ * (‖T‖ * ‖Y ω‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = ‖T‖ * ‖Y ω‖ ^ 2 := by ring
  calc
    Real.sqrt ⟪Y ω, T (Y ω)⟫_ℝ ^ 2 ≤ max 0 ⟪Y ω, T (Y ω)⟫_ℝ := by
      rcases le_total 0 ⟪Y ω, T (Y ω)⟫_ℝ with h0 | h0
      · rw [Real.sq_sqrt h0, max_eq_right h0]
      · rw [Real.sqrt_eq_zero_of_nonpos h0, sq, mul_zero, max_eq_left h0]
    _ ≤ ‖T‖ * ‖Y ω‖ ^ 2 := max_le (mul_nonneg (norm_nonneg T) (sq_nonneg _)) hle_max

private lemma memLp_two_of_lipschitzWith_comp {α E F : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {K : ℝ≥0} {g : E → F} (hg : LipschitzWith K g) {f : α → E} (hf : MemLp f 2 μ) :
    MemLp (fun a ↦ g (f a)) 2 μ := by
  have h0 : MemLp (fun _ : α ↦ g 0) 2 μ := memLp_const (g 0)
  have hg0 : LipschitzWith K (fun x ↦ g x - g 0) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hg.norm_sub_le x y
  have hcomp : MemLp (fun a ↦ g (f a) - g 0) 2 μ := hg0.comp_memLp (sub_self _) hf
  have heq : (fun a ↦ g (f a) - g 0) + (fun _ : α ↦ g 0) = fun a ↦ g (f a) := by
    ext a; exact sub_add_cancel (g (f a)) (g 0)
  exact heq ▸ hcomp.add h0

private lemma stronglyMeasurable_B_ξ_comp
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ ℱ_half : Filtration ℕ mΩ}
    {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H} {B_ξ : Ξ_idx → H → H}
    {M : ℕ → H → H} {LSeq : ℕ → ℝ} {θ β γ p : ℝ} {ξ : ℕ → Ω → Ξ_idx} {δ : ℕ → Ω → Bool}
    [CompleteSpace H]
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (k : ℕ) {Y : Ω → H} (hY : StronglyMeasurable[ℱ k] Y) :
    StronglyMeasurable[ℱ_half k] (fun ω ↦ B_ξ (ξ k ω) (Y ω)) := by
  classical
  refine @StronglyMeasurable.induction' Ω H (ℱ k) _ _
    (fun f _ ↦ StronglyMeasurable[ℱ_half k] (fun ω ↦ B_ξ (ξ k ω) (f ω)))
    (fun c ↦ hAssump.stronglyMeasurable_B_ξ k c)
    (fun f₁ f₂ s _ _ hs h₁ h₂ ↦ ?_)
    (fun fn g _ _ hih hlim ↦ ?_) Y hY
  · have hs' : MeasurableSet[ℱ_half k] s := hAssump.filtration_le_half k s hs
    have hpc : (fun ω ↦ B_ξ (ξ k ω) (s.piecewise f₁ f₂ ω)) =
        s.piecewise (fun ω ↦ B_ξ (ξ k ω) (f₁ ω)) (fun ω ↦ B_ξ (ξ k ω) (f₂ ω)) := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [Set.piecewise, hω]
    rw [hpc]
    exact StronglyMeasurable.piecewise (m := ℱ_half k) hs' h₁ h₂
  · have hlim' : Tendsto (fun n ω ↦ B_ξ (ξ k ω) (fn n ω)) atTop
        (𝓝 fun ω ↦ B_ξ (ξ k ω) (g ω)) := by
      rw [tendsto_pi_nhds]
      intro ω
      exact (hAssump.continuous_B_ξ (ξ k ω)).continuousAt.tendsto.comp (hlim ω)
    exact @stronglyMeasurable_of_tendsto Ω H ℕ (ℱ_half k) _ _ (atTop : Filter ℕ) _ _ _ _
      hih hlim'

variable [CompleteSpace H]

/-- Resolvent inclusion eq. `\label{20}` (`nonlinearFBHF20251028_1_.tex` L740) for Algorithm 4.1:
`M_k x̄_k - M_k y_k - (B + C) ω_k + γ⁻¹ u_k ∈ A y_k`. -/
theorem stochY_inclusion
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) :
    M k (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
        M k (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
        (B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) +
          C (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) +
        γ⁻¹ • stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω ∈
      A (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) := by
  have hmem := warpedResolvent_mem hAssump.mem_P hAssump.maximalMonotone_A hAssump.γ_pos
    (hAssump.L_lt_one k) (hAssump.lipschitz_kernel k)
    (M k (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
      (B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) +
        C (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) +
      γ⁻¹ • stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)
  rw [← stochY_def] at hmem
  convert hmem using 1
  abel

/-- Continuity of `M_k` under `StochAssumption4_1`. -/
theorem StochAssumption4_1.continuous_M
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ) (k : ℕ) :
    Continuous (M k) := by
  have hLipM := warpedKernel_isMetricLipschitz hAssump.mem_P hAssump.γ_pos le_rfl
    (hAssump.L_lt_one k) (hAssump.lipschitz_kernel k)
  obtain ⟨K, hK⟩ := hLipM.exists_lipschitzWith hAssump.mem_P
  exact hK.continuous

/-- Standard-norm `LipschitzWith` continuity of `M_k` under `StochAssumption4_1`. -/
theorem StochAssumption4_1.exists_lipschitzWith_M
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ) (k : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (M k) :=
  (warpedKernel_isMetricLipschitz hAssump.mem_P hAssump.γ_pos le_rfl
    (hAssump.L_lt_one k) (hAssump.lipschitz_kernel k)).exists_lipschitzWith hAssump.mem_P

/-- Standard-norm `LipschitzWith` continuity of `γ M_k - S` under `StochAssumption4_1`. -/
theorem StochAssumption4_1.exists_lipschitzWith_kernel
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ) (k : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ γ • M k x - S x) :=
  (hAssump.lipschitz_kernel k).exists_lipschitzWith hAssump.mem_P

/-- Standard-norm `LipschitzWith` continuity of `warpedResolvent (M k) A` under
`StochAssumption4_1`. -/
theorem StochAssumption4_1.exists_lipschitzWith_warpedResolvent
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ) (k : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (warpedResolvent (M k) A) :=
  Papers.arxiv_2510_24489.exists_lipschitzWith_warpedResolvent hAssump.mem_P
    hAssump.maximalMonotone_A hAssump.γ_pos (hAssump.L_lt_one k) (hAssump.lipschitz_kernel k)

variable [IsProbabilityMeasure P]

/-- Jensen Lipschitzness of the expected operator `B`: under `StochAssumption4_1`,
`B` is `θ`-Lipschitz continuous w.r.t. `S` (`‖B u - B v‖_{S⁻¹} ≤ θ ‖u - v‖_S`). -/
theorem StochAssumption4_1.lipschitz_B
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ) :
    IsMetricLipschitz S θ B := by
  refine isMetricLipschitz_iff.mpr ⟨hAssump.θ_pos.le, fun u v ↦ ?_⟩
  set w : H := metricInv S (B u - B v)
  have hconst_u : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ u) := stronglyMeasurable_const
  have hconst_v : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ v) := stronglyMeasurable_const
  have hconst_w : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ w) := stronglyMeasurable_const
  have hmu : MemLp (fun _ : Ω ↦ u) 2 P := memLp_const u
  have hmv : MemLp (fun _ : Ω ↦ v) 2 P := memLp_const v
  have hmw : MemLp (fun _ : Ω ↦ w) 2 P := memLp_const w
  have hu_in := hAssump.oracle_condExp_inner 0 hconst_u hconst_w hmu hmw
  have hv_in := hAssump.oracle_condExp_inner 0 hconst_v hconst_w hmv hmw
  have hsq_bd := hAssump.oracle_condExp_sq_le 0 hconst_u hconst_v hmu hmv
  have hBu := hAssump.oracle_memLp 0 hconst_u hmu
  have hBv := hAssump.oracle_memLp 0 hconst_v hmv
  have hint_u : Integrable (fun ω ↦ ⟪B_ξ (ξ 0 ω) u, w⟫_ℝ) P := hBu.integrable_inner hmw
  have hint_v : Integrable (fun ω ↦ ⟪B_ξ (ξ 0 ω) v, w⟫_ℝ) P := hBv.integrable_inner hmw
  have hdiff_in : Integrable (fun ω ↦ ⟪B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v, w⟫_ℝ) P :=
    (hBu.sub hBv).integrable_inner hmw
  have hsub_ae : P[fun ω ↦ ⟪B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v, w⟫_ℝ | ℱ 0] =ᵐ[P]
      fun _ ↦ ⟪B u - B v, w⟫_ℝ := by
    have hfun : (fun ω ↦ ⟪B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v, w⟫_ℝ) =
        (fun ω ↦ ⟪B_ξ (ξ 0 ω) u, w⟫_ℝ) - (fun ω ↦ ⟪B_ξ (ξ 0 ω) v, w⟫_ℝ) := by
      ext ω; exact inner_sub_left _ _ _
    rw [hfun]
    filter_upwards [condExp_sub hint_u hint_v (ℱ 0), hu_in, hv_in] with ω hsub hu' hv'
    rw [hsub]
    dsimp only [Pi.sub_apply]
    rw [hu', hv', inner_sub_left]
  have hcs_ae : (fun ω ↦ ⟪B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v, w⟫_ℝ) ≤ᵐ[P]
      fun ω ↦ metricNorm (metricInv S) (B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v) *
        metricNorm S w := ae_of_all P fun ω ↦
    (le_abs_self _).trans
      (abs_inner_le_metricNorm_metricInv_mul_metricNorm hAssump.mem_P _ _)
  have hint_sq : Integrable (fun ω ↦ metricNorm (metricInv S)
      (B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v) ^ 2) P :=
    integrable_metricNorm_sq (metricInv S) (hBu.sub hBv)
  have hE_eq : ⟪B u - B v, w⟫_ℝ =
      ∫ ω, ⟪B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v, w⟫_ℝ ∂P := by
    have h1 := integral_condExp (ℱ.le 0) (f := fun ω ↦ ⟪B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v, w⟫_ℝ)
      (μ := P)
    rw [integral_congr_ae hsub_ae, integral_const, probReal_univ, one_smul] at h1
    exact h1
  have hnw : metricNorm S w = metricNorm (metricInv S) (B u - B v) := by
    simp only [w, metricNorm_apply_metricInv hAssump.mem_P]
  have hw_sq_in : ⟪B u - B v, w⟫_ℝ = metricNorm (metricInv S) (B u - B v) ^ 2 := by
    simp only [w]
    rw [hAssump.mem_P.metricInv.metricNorm_sq]
  have hE_sq : ∫ ω, metricNorm (metricInv S) (B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v) ^ 2 ∂P ≤
      θ ^ 2 * metricNorm S (u - v) ^ 2 := by
    have hint_rhs : Integrable (fun _ : Ω ↦ θ ^ 2 * metricNorm S (u - v) ^ 2) P :=
      integrable_const _
    have hmon := integral_mono_ae integrable_condExp hint_rhs hsq_bd
    rw [integral_condExp (ℱ.le 0), integral_const, probReal_univ, one_smul] at hmon
    exact hmon
  have hf_sm : AEStronglyMeasurable
      (fun ω ↦ metricNorm (metricInv S) (B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v)) P :=
    (continuous_metricNorm (metricInv S)).comp_aestronglyMeasurable
      (hBu.sub hBv).aestronglyMeasurable
  have hf_mem : MemLp (fun ω ↦ metricNorm (metricInv S) (B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v)) 2 P :=
    (memLp_two_iff_integrable_sq_norm hf_sm).mpr
      (by simpa [Real.norm_eq_abs, sq_abs] using hint_sq)
  have hf_int : Integrable (fun ω ↦ metricNorm (metricInv S) (B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v)) P :=
    hf_mem.integrable one_le_two
  have hnorm_le : ∫ ω, metricNorm (metricInv S) (B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v) *
      metricNorm S w ∂P ≤
      Real.sqrt (∫ ω, metricNorm (metricInv S) (B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v) ^ 2 ∂P) *
        metricNorm S w := by
    set g : Ω → ℝ := fun ω ↦ metricNorm (metricInv S) (B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v)
    set m₁ := ∫ ω', g ω' ∂P
    have hvar : 0 ≤ ∫ ω, (g ω - m₁) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have hint_2m : Integrable (fun ω ↦ 2 * m₁ * g ω) P := hf_int.const_mul (2 * m₁)
    have hsub_int : ∫ ω, (g ω - m₁) ^ 2 ∂P =
        (∫ ω, g ω ^ 2 ∂P) - 2 * m₁ * m₁ + m₁ ^ 2 := by
      have h1 : ∫ ω, (g ω - m₁) ^ 2 ∂P =
          ∫ ω, (g ω ^ 2 - 2 * m₁ * g ω) + m₁ ^ 2 ∂P := by
        refine integral_congr_ae (ae_of_all P fun ω ↦ ?_); ring
      have h2 := integral_add (hint_sq.sub hint_2m) (integrable_const (m₁ ^ 2))
      have h3 := integral_sub hint_sq hint_2m
      change ∫ ω, (g ω ^ 2 - 2 * m₁ * g ω) + m₁ ^ 2 ∂P =
          (∫ ω, g ω ^ 2 - 2 * m₁ * g ω ∂P) + ∫ ω, m₁ ^ 2 ∂P at h2
      change ∫ ω, g ω ^ 2 - 2 * m₁ * g ω ∂P =
          (∫ ω, g ω ^ 2 ∂P) - ∫ ω, 2 * m₁ * g ω ∂P at h3
      rw [h1, h2, h3, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hsub_int] at hvar
    have hm₁_le : m₁ ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂P) :=
      Real.le_sqrt_of_sq_le (by linarith)
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hm₁_le (metricNorm_nonneg S w)
  have hf_int_prod : Integrable (fun ω ↦
      metricNorm (metricInv S) (B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v) * metricNorm S w) P :=
    hf_int.mul_const _
  have h1 := integral_mono_ae hdiff_in hf_int_prod hcs_ae
  have hsqrt_le : Real.sqrt (∫ ω, metricNorm (metricInv S) (B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v) ^ 2 ∂P) ≤
      θ * metricNorm S (u - v) := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hAssump.θ_pos.le (metricNorm_nonneg S (u - v)), ?_⟩
    simpa [mul_pow] using hE_sq
  have hcomb : metricNorm (metricInv S) (B u - B v) ^ 2 ≤
      θ * metricNorm S (u - v) * metricNorm (metricInv S) (B u - B v) := by
    have h2 : ⟪B u - B v, w⟫_ℝ ≤
        Real.sqrt (∫ ω, metricNorm (metricInv S) (B_ξ (ξ 0 ω) u - B_ξ (ξ 0 ω) v) ^ 2 ∂P) *
          metricNorm S w := by linarith [hE_eq, h1, hnorm_le]
    rw [hw_sq_in, hnw] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hsqrt_le (metricNorm_nonneg _ _))
  by_cases h0 : metricNorm (metricInv S) (B u - B v) = 0
  · rw [h0]; exact mul_nonneg hAssump.θ_pos.le (metricNorm_nonneg S (u - v))
  · have hpos : 0 < metricNorm (metricInv S) (B u - B v) :=
      lt_of_le_of_ne (metricNorm_nonneg _ _) (Ne.symm h0)
    have hmul : metricNorm (metricInv S) (B u - B v) * metricNorm (metricInv S) (B u - B v) ≤
        metricNorm (metricInv S) (B u - B v) * (θ * metricNorm S (u - v)) := by linarith
    exact le_of_mul_le_mul_left hmul hpos

/-- Standard-norm `LipschitzWith` continuity of `B + C` under `StochAssumption4_1`. -/
theorem StochAssumption4_1.exists_lipschitzWith_B_add_C
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ B x + C x) := by
  have hLipBC := hAssump.lipschitz_B.add hAssump.mem_P
    (hAssump.cocoercive_C.isMetricLipschitz hAssump.mem_P)
  exact hLipBC.exists_lipschitzWith hAssump.mem_P

/-- Continuity of `B + C` under `StochAssumption4_1`. -/
theorem StochAssumption4_1.continuous_B_add_C
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ) :
    Continuous (fun x ↦ B x + C x) :=
  let ⟨_, hK⟩ := hAssump.exists_lipschitzWith_B_add_C
  hK.continuous

/-- Joint strong adaptedness and `L²(P)` integrability of the state triple `(x_k, ω_k, u_k)`
for Algorithm 4.1. -/
theorem stronglyAdapted_and_memLp_stochState
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ : H) :
    StronglyAdapted ℱ (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀) ∧
      StronglyAdapted ℱ (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀) ∧
      StronglyAdapted ℱ (stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀) ∧
      (∀ k : ℕ, MemLp (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k) 2 P) ∧
      (∀ k : ℕ, MemLp (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k) 2 P) ∧
      (∀ k : ℕ, MemLp (stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k) 2 P) := by
  have hstep : ∀ k : ℕ,
      StronglyMeasurable[ℱ k] (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k) ∧
      StronglyMeasurable[ℱ k] (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k) ∧
      StronglyMeasurable[ℱ k] (stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k) ∧
      MemLp (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k) 2 P ∧
      MemLp (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k) 2 P ∧
      MemLp (stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k) 2 P := by
    intro k
    induction k with
    | zero =>
      have hx0 : stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ 0 = fun _ ↦ x₀ :=
        funext (stochX_zero S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀)
      have hw0 : stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ 0 = fun _ ↦ w₀ :=
        funext (stochW_zero S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀)
      have hu0 : stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ 0 = fun _ ↦ u₀ :=
        funext (stochU_zero S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀)
      rw [hx0, hw0, hu0]
      exact ⟨stronglyMeasurable_const, stronglyMeasurable_const, stronglyMeasurable_const,
        memLp_const x₀, memLp_const w₀, memLp_const u₀⟩
    | succ k ih =>
      rcases ih with ⟨hx_m, hw_m, hu_m, hx_L2, hw_L2, hu_L2⟩
      set xk := stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k
      set wk := stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k
      set uk := stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k
      set xBark := stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k
      set yk := stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k
      have hxBar_eq : xBark = fun ω ↦ lam • xk ω + (1 - lam) • wk ω :=
        funext (stochXBar_def S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k)
      have hxBar_m : StronglyMeasurable[ℱ k] xBark := by
        rw [hxBar_eq]
        exact (hx_m.const_smul lam).add (hw_m.const_smul (1 - lam))
      have hxBar_L2 : MemLp xBark 2 P := by
        rw [hxBar_eq]
        exact (hx_L2.const_smul lam).add (hw_L2.const_smul (1 - lam))
      obtain ⟨KM, hKM⟩ := hAssump.exists_lipschitzWith_M k
      obtain ⟨KBC, hKBC⟩ := hAssump.exists_lipschitzWith_B_add_C
      obtain ⟨Kker, hKker⟩ := hAssump.exists_lipschitzWith_kernel k
      obtain ⟨Kres, hKres⟩ := hAssump.exists_lipschitzWith_warpedResolvent k
      have harg_m : StronglyMeasurable[ℱ k]
          (fun ω ↦ M k (xBark ω) - (B (wk ω) + C (wk ω)) + γ⁻¹ • uk ω) :=
        ((hKM.continuous.comp_stronglyMeasurable hxBar_m).sub
          (hKBC.continuous.comp_stronglyMeasurable hw_m)).add (hu_m.const_smul γ⁻¹)
      have harg_L2 : MemLp (fun ω ↦ M k (xBark ω) - (B (wk ω) + C (wk ω)) + γ⁻¹ • uk ω) 2 P :=
        ((memLp_two_of_lipschitzWith_comp hKM hxBar_L2).sub
          (memLp_two_of_lipschitzWith_comp hKBC hw_L2)).add (hu_L2.const_smul γ⁻¹)
      have hy_eq : yk = fun ω ↦ warpedResolvent (M k) A
          (M k (xBark ω) - (B (wk ω) + C (wk ω)) + γ⁻¹ • uk ω) :=
        funext (stochY_def S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k)
      have hy_m : StronglyMeasurable[ℱ k] yk := by
        rw [hy_eq]
        exact hKres.continuous.comp_stronglyMeasurable harg_m
      have hy_L2 : MemLp yk 2 P := by
        rw [hy_eq]
        exact memLp_two_of_lipschitzWith_comp hKres harg_L2
      have hBy_m : StronglyMeasurable[ℱ_half k] (fun ω ↦ B_ξ (ξ k ω) (yk ω)) :=
        stronglyMeasurable_B_ξ_comp hAssump k hy_m
      have hBw_m : StronglyMeasurable[ℱ_half k] (fun ω ↦ B_ξ (ξ k ω) (wk ω)) :=
        stronglyMeasurable_B_ξ_comp hAssump k hw_m
      have hBy_L2 : MemLp (fun ω ↦ B_ξ (ξ k ω) (yk ω)) 2 P := hAssump.oracle_memLp k hy_m hy_L2
      have hBw_L2 : MemLp (fun ω ↦ B_ξ (ξ k ω) (wk ω)) 2 P := hAssump.oracle_memLp k hw_m hw_L2
      have hxk1_eq : stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) =
          fun ω ↦ yk ω - γ • metricInv S (B_ξ (ξ k ω) (yk ω)) +
            γ • metricInv S (B_ξ (ξ k ω) (wk ω)) :=
        funext (stochX_succ S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k)
      have hxk1_m_half : StronglyMeasurable[ℱ_half k]
          (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)) := by
        rw [hxk1_eq]
        exact ((hy_m.mono (hAssump.filtration_le_half k)).sub
          (((metricInv S).continuous.comp_stronglyMeasurable hBy_m).const_smul γ)).add
          (((metricInv S).continuous.comp_stronglyMeasurable hBw_m).const_smul γ)
      have hxk1_m : StronglyMeasurable[ℱ (k + 1)]
          (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)) :=
        hxk1_m_half.mono (hAssump.half_le_filtration_succ k)
      have hxk1_L2 : MemLp (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)) 2 P := by
        rw [hxk1_eq]
        exact (hy_L2.sub ((hBy_L2.continuousLinearMap_comp (metricInv S)).const_smul γ)).add
          ((hBw_L2.continuousLinearMap_comp (metricInv S)).const_smul γ)
      have hwk1_eq : stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) =
          fun ω ↦ if δ k ω = true then stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω
            else wk ω :=
        funext (stochW_succ S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k)
      have hδ_set : MeasurableSet[ℱ (k + 1)] {ω : Ω | δ k ω = true} :=
        (hAssump.measurable_δ k) (measurableSet_singleton true)
      have hwk1_sm_if : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ if δ k ω = true then stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω
            else wk ω) := by
        have hpc : (fun ω ↦ if δ k ω = true then stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω
            else wk ω) =
            {ω : Ω | δ k ω = true}.piecewise
              (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)) wk := by
          ext ω; simp [Set.piecewise]
        rw [hpc]
        exact StronglyMeasurable.piecewise (m := ℱ (k + 1)) hδ_set hxk1_m
          (hw_m.mono (ℱ.mono (Nat.le_succ k)))
      have hwk1_m : StronglyMeasurable[ℱ (k + 1)]
          (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)) := by
        rw [hwk1_eq]
        exact hwk1_sm_if
      have hwk1_L2 : MemLp (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)) 2 P := by
        rw [hwk1_eq]
        have hsm_if : AEStronglyMeasurable
            (fun ω ↦ if δ k ω = true then stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω
              else wk ω) P :=
          (hwk1_sm_if.mono (ℱ.le (k + 1))).aestronglyMeasurable
        have hsum_L2 : MemLp (fun ω ↦ ‖stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω‖ +
            ‖wk ω‖) 2 P := hxk1_L2.norm.add hw_L2.norm
        refine hsum_L2.mono' hsm_if (ae_of_all P fun ω ↦ ?_)
        split_ifs
        · exact le_add_of_nonneg_right (norm_nonneg _)
        · exact le_add_of_nonneg_left (norm_nonneg _)
      have huk1_eq : stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) =
          fun ω ↦ (γ • M k (yk ω) - S (yk ω)) - (γ • M k (xBark ω) - S (xBark ω)) :=
        funext (stochU_succ S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k)
      have huk1_m_k : StronglyMeasurable[ℱ k]
          (stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)) := by
        rw [huk1_eq]
        exact (hKker.continuous.comp_stronglyMeasurable hy_m).sub
          (hKker.continuous.comp_stronglyMeasurable hxBar_m)
      have huk1_m : StronglyMeasurable[ℱ (k + 1)]
          (stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)) :=
        huk1_m_k.mono (ℱ.mono (Nat.le_succ k))
      have huk1_L2 : MemLp (stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)) 2 P := by
        rw [huk1_eq]
        exact (memLp_two_of_lipschitzWith_comp hKker hy_L2).sub
          (memLp_two_of_lipschitzWith_comp hKker hxBar_L2)
      exact ⟨hxk1_m, hwk1_m, huk1_m, hxk1_L2, hwk1_L2, huk1_L2⟩
  exact ⟨fun k ↦ (hstep k).1, fun k ↦ (hstep k).2.1, fun k ↦ (hstep k).2.2.1,
    fun k ↦ (hstep k).2.2.2.1, fun k ↦ (hstep k).2.2.2.2.1, fun k ↦ (hstep k).2.2.2.2.2⟩

/-- Strong adaptedness of `{x_k}` generated by Algorithm 4.1. -/
theorem stronglyAdapted_stochX
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ : H) :
    StronglyAdapted ℱ (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀) :=
  (stronglyAdapted_and_memLp_stochState hAssump lam x₀ w₀ u₀).1

/-- Strong adaptedness of `{ω_k}` generated by Algorithm 4.1. -/
theorem stronglyAdapted_stochW
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ : H) :
    StronglyAdapted ℱ (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀) :=
  (stronglyAdapted_and_memLp_stochState hAssump lam x₀ w₀ u₀).2.1

/-- Strong adaptedness of `{u_k}` generated by Algorithm 4.1. -/
theorem stronglyAdapted_stochU
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ : H) :
    StronglyAdapted ℱ (stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀) :=
  (stronglyAdapted_and_memLp_stochState hAssump lam x₀ w₀ u₀).2.2.1

/-- Strong adaptedness of `{x̄_k}` generated by Algorithm 4.1. -/
theorem stronglyAdapted_stochXBar
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ : H) :
    StronglyAdapted ℱ (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀) := fun k ↦ by
  have hst := stronglyAdapted_and_memLp_stochState hAssump lam x₀ w₀ u₀
  have hrew : stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k =
      fun ω ↦ lam • stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω +
        (1 - lam) • stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω :=
    funext (stochXBar_def S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k)
  rw [hrew]
  exact ((hst.1 k).const_smul lam).add ((hst.2.1 k).const_smul (1 - lam))

/-- Strong adaptedness of `{y_k}` generated by Algorithm 4.1. -/
theorem stronglyAdapted_stochY
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ : H) :
    StronglyAdapted ℱ (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀) := fun k ↦ by
  have hst := stronglyAdapted_and_memLp_stochState hAssump lam x₀ w₀ u₀
  have hxBar_m := stronglyAdapted_stochXBar hAssump lam x₀ w₀ u₀ k
  obtain ⟨KM, hKM⟩ := hAssump.exists_lipschitzWith_M k
  obtain ⟨KBC, hKBC⟩ := hAssump.exists_lipschitzWith_B_add_C
  obtain ⟨Kres, hKres⟩ := hAssump.exists_lipschitzWith_warpedResolvent k
  have harg_m : StronglyMeasurable[ℱ k]
      (fun ω ↦ M k (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
        (B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) +
          C (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) +
        γ⁻¹ • stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) :=
    ((hKM.continuous.comp_stronglyMeasurable hxBar_m).sub
      (hKBC.continuous.comp_stronglyMeasurable (hst.2.1 k))).add ((hst.2.2.1 k).const_smul γ⁻¹)
  have hy_eq : stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k =
      fun ω ↦ warpedResolvent (M k) A
        (M k (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
          (B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) +
            C (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) +
          γ⁻¹ • stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) :=
    funext (stochY_def S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k)
  rw [hy_eq]
  exact hKres.continuous.comp_stronglyMeasurable harg_m

/-- `L²(P)` integrability of `x_k` generated by Algorithm 4.1. -/
theorem memLp_stochX
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ : H) (k : ℕ) :
    MemLp (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k) 2 P :=
  (stronglyAdapted_and_memLp_stochState hAssump lam x₀ w₀ u₀).2.2.2.1 k

/-- `L²(P)` integrability of `ω_k` generated by Algorithm 4.1. -/
theorem memLp_stochW
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ : H) (k : ℕ) :
    MemLp (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k) 2 P :=
  (stronglyAdapted_and_memLp_stochState hAssump lam x₀ w₀ u₀).2.2.2.2.1 k

/-- `L²(P)` integrability of `u_k` generated by Algorithm 4.1. -/
theorem memLp_stochU
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ : H) (k : ℕ) :
    MemLp (stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k) 2 P :=
  (stronglyAdapted_and_memLp_stochState hAssump lam x₀ w₀ u₀).2.2.2.2.2 k

/-- `L²(P)` integrability of `x̄_k` generated by Algorithm 4.1. -/
theorem memLp_stochXBar
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ : H) (k : ℕ) :
    MemLp (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k) 2 P := by
  have hrew : stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k =
      fun ω ↦ lam • stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω +
        (1 - lam) • stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω :=
    funext (stochXBar_def S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k)
  rw [hrew]
  exact ((memLp_stochX hAssump lam x₀ w₀ u₀ k).const_smul lam).add
    ((memLp_stochW hAssump lam x₀ w₀ u₀ k).const_smul (1 - lam))

/-- `L²(P)` integrability of `y_k` generated by Algorithm 4.1. -/
theorem memLp_stochY
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ : H) (k : ℕ) :
    MemLp (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k) 2 P := by
  obtain ⟨KM, hKM⟩ := hAssump.exists_lipschitzWith_M k
  obtain ⟨KBC, hKBC⟩ := hAssump.exists_lipschitzWith_B_add_C
  obtain ⟨Kres, hKres⟩ := hAssump.exists_lipschitzWith_warpedResolvent k
  have harg_L2 : MemLp (fun ω ↦ M k (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
      (B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) +
        C (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) +
      γ⁻¹ • stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) 2 P :=
    ((memLp_two_of_lipschitzWith_comp hKM (memLp_stochXBar hAssump lam x₀ w₀ u₀ k)).sub
      (memLp_two_of_lipschitzWith_comp hKBC (memLp_stochW hAssump lam x₀ w₀ u₀ k))).add
      ((memLp_stochU hAssump lam x₀ w₀ u₀ k).const_smul γ⁻¹)
  have hy_eq : stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k =
      fun ω ↦ warpedResolvent (M k) A
        (M k (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
          (B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) +
            C (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) +
          γ⁻¹ • stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) :=
    funext (stochY_def S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k)
  rw [hy_eq]
  exact memLp_two_of_lipschitzWith_comp hKres harg_L2

/-! ### Stochastic Lyapunov Function `\Gamma_k` and Lower Bound -/

/-- Stochastic Lyapunov function `\Gamma_k(x)` for Algorithm 4.1 (eq. `\label{Gammak}`, L713):
`\Gamma_k(x) := \lambda ‖x_k - x‖_S^2 + ((1 - \lambda) / p) ‖\omega_k - x‖_S^2`
`+ 2 \langle u_k, x_k - x \rangle + L_{k-1} ‖y_{k-1} - \bar x_{k-1}‖_S^2`. -/
noncomputable def stochLyapunov (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (B_ξ : Ξ_idx → H → H) (M : ℕ → H → H) (LSeq : ℕ → ℝ) (γ lam p : ℝ)
    (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool) (x₀ w₀ u₀ : H) (k : ℕ) (x : H) (ω : Ω) : ℝ :=
  lam * metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2 +
    ((1 - lam) / p) * metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2 +
    2 * ⟪stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω,
      stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x⟫_ℝ +
    LSeq (k - 1) * metricNorm S
      (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
        stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2

/-- Definitional unfolding of `stochLyapunov`. -/
theorem stochLyapunov_def (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (B_ξ : Ξ_idx → H → H) (M : ℕ → H → H) (LSeq : ℕ → ℝ) (γ lam p : ℝ)
    (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool) (x₀ w₀ u₀ : H) (k : ℕ) (x : H) (ω : Ω) :
    stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ k x ω =
      lam * metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2 +
        ((1 - lam) / p) *
          metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2 +
        2 * ⟪stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω,
          stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x⟫_ℝ +
        LSeq (k - 1) * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
            stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2 := by
  rfl

/-- Evaluation of `stochLyapunov` at index `k + 1`. -/
@[simp] theorem stochLyapunov_succ (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (B_ξ : Ξ_idx → H → H) (M : ℕ → H → H) (LSeq : ℕ → ℝ) (γ lam p : ℝ)
    (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool) (x₀ w₀ u₀ : H) (k : ℕ) (x : H) (ω : Ω) :
    stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (k + 1) x ω =
      lam * metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2 +
        ((1 - lam) / p) *
          metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2 +
        2 * ⟪stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω,
          stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x⟫_ℝ +
        LSeq k * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 := by
  rfl

/-- Lower bound and nonnegativity of `stochLyapunov` (eq. `\label{37}`, L897–901):
for every `k ≥ 1`, `x : H`, and `ω : Ω`,
`(\lambda - L_{k-1}) ‖x_k - x‖_S^2 + ((1 - \lambda) / p) ‖ω_k - x‖_S^2 ≤ \Gamma_k(x)`,
and if `L_{k-1} ≤ \lambda` and `\lambda ≤ 1`, then `0 ≤ \Gamma_k(x)`. -/
theorem stochLyapunov_lower_bound {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S)
    {A : H → Set H} {B C : H → H} {B_ξ : Ξ_idx → H → H} {M : ℕ → H → H}
    {LSeq : ℕ → ℝ} {γ lam p : ℝ}
    (hLipK : ∀ j : ℕ, IsMetricLipschitz S (LSeq j) (fun x ↦ γ • M j x - S x))
    (hL_nonneg : ∀ j : ℕ, 0 ≤ LSeq j)
    (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool) (x₀ w₀ u₀ : H) {k : ℕ} (hk : 1 ≤ k)
    (x : H) (ω : Ω) :
    (lam - LSeq (k - 1)) * metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2 +
        ((1 - lam) / p) *
          metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2 ≤
      stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ k x ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, stochLyapunov_succ]
  set dx := metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (m + 1) ω - x)
  set dy := metricNorm S
    (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ m ω -
      stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ m ω)
  have hu_le : metricNorm (metricInv S) (stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (m + 1) ω) ≤
      LSeq m * dy := by
    rw [stochU_succ]
    exact (hLipK m).bound _ _
  have habs := abs_inner_le_metricNorm_metricInv_mul_metricNorm hS
    (stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (m + 1) ω)
    (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (m + 1) ω - x)
  have hmul := mul_le_mul_of_nonneg_right hu_le
    (metricNorm_nonneg S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (m + 1) ω - x))
  have hyoung : 0 ≤ LSeq m * (dy - dx) ^ 2 := mul_nonneg (hL_nonneg m) (sq_nonneg _)
  linarith [abs_le.mp habs]

/-- Nonnegativity of `stochLyapunov` when `L_{k-1} ≤ lam ≤ 1` and `p > 0` (`k ≥ 1`). -/
theorem stochLyapunov_nonneg {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S)
    {A : H → Set H} {B C : H → H} {B_ξ : Ξ_idx → H → H} {M : ℕ → H → H}
    {LSeq : ℕ → ℝ} {γ lam p : ℝ} (hp : 0 < p) (hlam1 : lam ≤ 1)
    (hLipK : ∀ j : ℕ, IsMetricLipschitz S (LSeq j) (fun x ↦ γ • M j x - S x))
    (hL_nonneg : ∀ j : ℕ, 0 ≤ LSeq j)
    (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool) (x₀ w₀ u₀ : H) {k : ℕ} (hk : 1 ≤ k)
    (hL_le : LSeq (k - 1) ≤ lam) (x : H) (ω : Ω) :
    0 ≤ stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ k x ω := by
  have hlow := stochLyapunov_lower_bound (A := A) (B := B) (C := C) (B_ξ := B_ξ)
    (p := p) (lam := lam) hS hLipK hL_nonneg ξ δ x₀ w₀ u₀ hk x ω
  have h1 : 0 ≤ (lam - LSeq (k - 1)) *
      metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hL_le) (sq_nonneg _)
  have h2 : 0 ≤ ((1 - lam) / p) *
      metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hlam1) hp.le) (sq_nonneg _)
  linarith

/-- Strong adaptedness of `stochLyapunov · x` (`k ≥ 1`) with respect to `ℱ`. -/
theorem stronglyAdapted_stochLyapunov_succ
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ x : H) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)]
      (stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (k + 1) x) := by
  have hx_m := stronglyAdapted_stochX hAssump lam x₀ w₀ u₀ (k + 1)
  have hw_m := stronglyAdapted_stochW hAssump lam x₀ w₀ u₀ (k + 1)
  have hu_m := stronglyAdapted_stochU hAssump lam x₀ w₀ u₀ (k + 1)
  have hy_m := (stronglyAdapted_stochY hAssump lam x₀ w₀ u₀ k).mono (ℱ.mono (Nat.le_succ k))
  have hxBar_m := (stronglyAdapted_stochXBar hAssump lam x₀ w₀ u₀ k).mono (ℱ.mono (Nat.le_succ k))
  have hrew : stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (k + 1) x =
      fun ω ↦ lam * metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2 +
        ((1 - lam) / p) *
          metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2 +
        2 * ⟪stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω,
          stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x⟫_ℝ +
        LSeq k * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 :=
    funext (stochLyapunov_succ S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ k x)
  rw [hrew]
  have h1 : StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2) :=
    ((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
      (hx_m.sub stronglyMeasurable_const)
  have h2 : StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2) :=
    ((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
      (hw_m.sub stronglyMeasurable_const)
  have h3 : StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ ⟪stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω,
        stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x⟫_ℝ) :=
    @StronglyMeasurable.inner Ω ℝ H _ _ _ (ℱ (k + 1)) _ _
      hu_m (hx_m.sub stronglyMeasurable_const)
  have h4 : StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ metricNorm S
        (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
          stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2) :=
    ((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
      (hy_m.sub hxBar_m)
  exact (((h1.const_mul lam).add (h2.const_mul ((1 - lam) / p))).add (h3.const_mul 2)).add
    (h4.const_mul (LSeq k))

/-- `P`-integrability of `stochLyapunov S ... k x` for every `k : ℕ` and `x : H`. -/
theorem integrable_stochLyapunov
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ x : H) (k : ℕ) :
    Integrable (stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ k x) P := by
  have hx_L2 := (memLp_stochX hAssump lam x₀ w₀ u₀ k).sub (memLp_const x)
  have hw_L2 := (memLp_stochW hAssump lam x₀ w₀ u₀ k).sub (memLp_const x)
  have hu_L2 := memLp_stochU hAssump lam x₀ w₀ u₀ k
  have hy_L2 := (memLp_stochY hAssump lam x₀ w₀ u₀ (k - 1)).sub
    (memLp_stochXBar hAssump lam x₀ w₀ u₀ (k - 1))
  have hrew : stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ k x =
      fun ω ↦ lam * metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2 +
        ((1 - lam) / p) *
          metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2 +
        2 * ⟪stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω,
          stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x⟫_ℝ +
        LSeq (k - 1) * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
            stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2 :=
    funext (stochLyapunov_def S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ k x)
  rw [hrew]
  exact ((((integrable_metricNorm_sq S hx_L2).const_mul lam).add
    ((integrable_metricNorm_sq S hw_L2).const_mul ((1 - lam) / p))).add
    ((hu_L2.integrable_inner hx_L2).const_mul 2)).add
    ((integrable_metricNorm_sq S hy_L2).const_mul (LSeq (k - 1)))

/-! ### Conditional Expectation Identities (`\label{30}`, `\label{32}`–`\label{33}`) -/

/-- Anchor conditional expectation under `ℱ_{k+1/2}` and `ℱ_k` (eqs. `\label{32}`–`\label{33}`,
L839–845):
1. `E_{k+1/2}[‖ω_{k+1} - x‖_S^2] = p ‖x_{k+1} - x‖_S^2 + (1 - p) ‖ω_k - x‖_S^2`,
2. `E_k[‖ω_{k+1} - x‖_S^2] = p E_k[‖x_{k+1} - x‖_S^2] + (1 - p) ‖ω_k - x‖_S^2`. -/
theorem condExp_stochW_succ_sub_sq
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ x : H) (k : ℕ) :
    (P[fun ω ↦ metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2 |
        ℱ_half k] =ᵐ[P]
      fun ω ↦ p * metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2 +
        (1 - p) * metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2) ∧
    (P[fun ω ↦ metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2 |
        ℱ k] =ᵐ[P]
      fun ω ↦ p * P[fun ω' ↦ metricNorm S
          (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω' - x) ^ 2 | ℱ k] ω +
        (1 - p) * metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2) := by
  have hw_m := stronglyAdapted_stochW hAssump lam x₀ w₀ u₀ k
  have hy_m := stronglyAdapted_stochY hAssump lam x₀ w₀ u₀ k
  have hBy_m := stronglyMeasurable_B_ξ_comp hAssump k hy_m
  have hBw_m := stronglyMeasurable_B_ξ_comp hAssump k hw_m
  have hxk1_m_half : StronglyMeasurable[ℱ_half k]
      (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)) := by
    have hstep : stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) =
        fun ω ↦ stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
          γ • metricInv S (B_ξ (ξ k ω) (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) +
          γ • metricInv S (B_ξ (ξ k ω) (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) :=
      funext (stochX_succ S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k)
    rw [hstep]
    exact ((hy_m.mono (hAssump.filtration_le_half k)).sub
      (((metricInv S).continuous.comp_stronglyMeasurable hBy_m).const_smul γ)).add
      (((metricInv S).continuous.comp_stronglyMeasurable hBw_m).const_smul γ)
  have hf_m : StronglyMeasurable[ℱ_half k]
      (fun ω ↦ metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2) :=
    ((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
      (hxk1_m_half.sub stronglyMeasurable_const)
  have hg_m : StronglyMeasurable[ℱ_half k]
      (fun ω ↦ metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2) :=
    ((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
      ((hw_m.mono (hAssump.filtration_le_half k)).sub stronglyMeasurable_const)
  have hf_int : Integrable
      (fun ω ↦ metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2) P :=
    integrable_metricNorm_sq S ((memLp_stochX hAssump lam x₀ w₀ u₀ (k + 1)).sub (memLp_const x))
  have hg_int : Integrable
      (fun ω ↦ metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2) P :=
    integrable_metricNorm_sq S ((memLp_stochW hAssump lam x₀ w₀ u₀ k).sub (memLp_const x))
  have hite : (fun ω ↦ metricNorm S
        (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2) =
      fun ω ↦ if δ k ω then
        metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2
      else metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2 := by
    ext ω
    rw [stochW_succ]
    split_ifs <;> rfl
  have hhalf : P[fun ω ↦ metricNorm S
        (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2 | ℱ_half k] =ᵐ[P]
      fun ω ↦ p * metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2 +
        (1 - p) * metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2 := by
    rw [hite]
    exact hAssump.bernoulli_condExp k hf_m hg_m hf_int hg_int
  refine ⟨hhalf, ?_⟩
  have hle_half : ℱ k ≤ ℱ_half k := hAssump.filtration_le_half k
  have hle_tot : ℱ_half k ≤ mΩ :=
    (hAssump.half_le_filtration_succ k).trans (ℱ.le (k + 1))
  have htower : P[P[fun ω ↦ metricNorm S
        (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2 | ℱ_half k] | ℱ k] =ᵐ[P]
      P[fun ω ↦ metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2 |
        ℱ k] :=
    condExp_condExp_of_le hle_half hle_tot
  have hcong := condExp_congr_ae (μ := P) (m := ℱ k) hhalf
  have hlin := condExp_add (hf_int.const_mul p) (hg_int.const_mul (1 - p)) (ℱ k)
  have hsmul1 := condExp_smul p
    (fun ω ↦ metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω - x) ^ 2)
    (ℱ k) (μ := P)
  have hg_mk : StronglyMeasurable[ℱ k]
      (fun ω ↦ (1 - p) * metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2) :=
    (((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
      (hw_m.sub stronglyMeasurable_const)).const_mul (1 - p)
  have hself2 : P[fun ω ↦ (1 - p) *
      metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2 | ℱ k] =
      fun ω ↦ (1 - p) *
        metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - x) ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le k) hg_mk (hg_int.const_mul (1 - p))
  filter_upwards [htower, hcong, hlin, hsmul1] with ω ht hc hl hs1
  rw [← ht, hc]
  dsimp only [Pi.add_apply] at hl ⊢
  change P[(fun x_1 ↦ p * metricNorm S
        (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) x_1 - x) ^ 2) +
      fun x_1 ↦ (1 - p) * metricNorm S
        (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k x_1 - x) ^ 2 | ℱ k] ω = _
  rw [hl]
  change P[p • fun ω' ↦ metricNorm S
        (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω' - x) ^ 2 | ℱ k] ω +
      P[fun ω' ↦ (1 - p) * metricNorm S
        (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω' - x) ^ 2 | ℱ k] ω = _
  rw [hself2, hs1]
  rfl

/-- Anchor distance conditional expectation identity in the form used by Theorem 4.2 (eq.
`\label{42}`, L1063):
`E_{k+1/2}[‖x_{k+1} - ω_{k+1}‖_S^2] = (1 - p) ‖x_{k+1} - ω_k‖_S^2` and
`E_k[‖x_{k+1} - ω_{k+1}‖_S^2] = (1 - p) E_k[‖x_{k+1} - ω_k‖_S^2]`. -/
theorem condExp_stochX_succ_sub_stochW_succ_sq
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ : H) (k : ℕ) :
    (P[fun ω ↦ metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
          stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω) ^ 2 | ℱ_half k] =ᵐ[P]
      fun ω ↦ (1 - p) * metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
          stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2) ∧
    (P[fun ω ↦ metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
          stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω) ^ 2 | ℱ k] =ᵐ[P]
      fun ω ↦ (1 - p) * P[fun ω' ↦ metricNorm S
          (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω' -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω') ^ 2 | ℱ k] ω) := by
  have hw_m := stronglyAdapted_stochW hAssump lam x₀ w₀ u₀ k
  have hy_m := stronglyAdapted_stochY hAssump lam x₀ w₀ u₀ k
  have hBy_m := stronglyMeasurable_B_ξ_comp hAssump k hy_m
  have hBw_m := stronglyMeasurable_B_ξ_comp hAssump k hw_m
  have hxk1_m_half : StronglyMeasurable[ℱ_half k]
      (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)) := by
    have hstep : stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) =
        fun ω ↦ stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
          γ • metricInv S (B_ξ (ξ k ω) (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) +
          γ • metricInv S (B_ξ (ξ k ω) (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) :=
      funext (stochX_succ S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k)
    rw [hstep]
    exact ((hy_m.mono (hAssump.filtration_le_half k)).sub
      (((metricInv S).continuous.comp_stronglyMeasurable hBy_m).const_smul γ)).add
      (((metricInv S).continuous.comp_stronglyMeasurable hBw_m).const_smul γ)
  have hg_m : StronglyMeasurable[ℱ_half k]
      (fun ω ↦ metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
        stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2) :=
    ((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
      (hxk1_m_half.sub (hw_m.mono (hAssump.filtration_le_half k)))
  have hg_int : Integrable
      (fun ω ↦ metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
        stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2) P :=
    integrable_metricNorm_sq S
      ((memLp_stochX hAssump lam x₀ w₀ u₀ (k + 1)).sub (memLp_stochW hAssump lam x₀ w₀ u₀ k))
  have hite : (fun ω ↦ metricNorm S
        (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
          stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω) ^ 2) =
      fun ω ↦ if δ k ω then (0 : ℝ)
      else metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
        stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 := by
    ext ω
    rw [stochW_succ]
    split_ifs <;> simp
  have hhalf : P[fun ω ↦ metricNorm S
        (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
          stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω) ^ 2 | ℱ_half k] =ᵐ[P]
      fun ω ↦ (1 - p) * metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
          stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 := by
    rw [hite]
    have hzero : P[fun ω ↦ if δ k ω = true then (0 : ℝ)
          else metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 | ℱ_half k] =ᵐ[P]
        fun ω ↦ p * (0 : ℝ) + (1 - p) * metricNorm S
          (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 :=
      hAssump.bernoulli_condExp k (stronglyMeasurable_const : StronglyMeasurable[ℱ_half k] _)
        hg_m (integrable_zero _ ℝ P) hg_int
    filter_upwards [hzero] with ω hω
    simpa only [mul_zero, zero_add] using hω
  refine ⟨hhalf, ?_⟩
  have hle_half : ℱ k ≤ ℱ_half k := hAssump.filtration_le_half k
  have hle_tot : ℱ_half k ≤ mΩ :=
    (hAssump.half_le_filtration_succ k).trans (ℱ.le (k + 1))
  have htower := condExp_condExp_of_le (f := fun ω ↦ metricNorm S
    (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
      stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω) ^ 2) (μ := P) hle_half hle_tot
  have hcong := condExp_congr_ae (μ := P) (m := ℱ k) hhalf
  have hsmul := condExp_smul (1 - p) (fun ω ↦ metricNorm S
    (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
      stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2) (ℱ k) (μ := P)
  filter_upwards [htower, hcong, hsmul] with ω ht hc hs
  rw [← ht, hc]
  exact hs

/-- Conditional variance bound for the stochastic step `x_{k+1} - y_k` (eq. `\label{30}`, L820):
`E_k[‖x_{k+1} - y_k‖_S^2] ≤ᵐ[P] γ^2 θ^2 ‖y_k - ω_k‖_S^2`. -/
theorem condExp_stochX_succ_sub_stochY_sq_le
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ : H) (k : ℕ) :
    P[fun ω ↦ metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
        stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ γ ^ 2 * θ ^ 2 * metricNorm S
        (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
          stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 := by
  have hrew : (fun ω ↦ metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
        stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2) =
      fun ω ↦ γ ^ 2 * metricNorm (metricInv S)
        (B_ξ (ξ k ω) (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
          B_ξ (ξ k ω) (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) ^ 2 :=
    funext (metricNorm_stochX_succ_sub_stochY_sq hAssump.mem_P A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k)
  rw [hrew]
  have hy_m := stronglyAdapted_stochY hAssump lam x₀ w₀ u₀ k
  have hw_m := stronglyAdapted_stochW hAssump lam x₀ w₀ u₀ k
  have hy_L2 := memLp_stochY hAssump lam x₀ w₀ u₀ k
  have hw_L2 := memLp_stochW hAssump lam x₀ w₀ u₀ k
  have hsq := hAssump.oracle_condExp_sq_le k hy_m hw_m hy_L2 hw_L2
  have hsmul := condExp_smul (γ ^ 2) (fun ω ↦ metricNorm (metricInv S)
    (B_ξ (ξ k ω) (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
      B_ξ (ξ k ω) (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) ^ 2) (ℱ k) (μ := P)
  filter_upwards [hsmul, hsq] with ω hs hle
  change P[γ ^ 2 • fun ω' ↦ metricNorm (metricInv S)
      (B_ξ (ξ k ω') (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω') -
        B_ξ (ξ k ω') (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω')) ^ 2 | ℱ k] ω ≤ _
  rw [hs]
  dsimp only [Pi.smul_apply, smul_eq_mul]
  calc
    γ ^ 2 * P[fun ω' ↦ metricNorm (metricInv S)
        (B_ξ (ξ k ω') (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω') -
          B_ξ (ξ k ω') (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω')) ^ 2 | ℱ k] ω
        ≤ γ ^ 2 * (θ ^ 2 * metricNorm S
            (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
              stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2) :=
          mul_le_mul_of_nonneg_left hle (sq_nonneg γ)
    _ = γ ^ 2 * θ ^ 2 * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 := by ring

/-- Conditional unbiasedness identity on iterates (eq. (801), L801):
`E_k[⟨B ω_k - B x* + B_{ξ_k} y_k - B_{ξ_k} ω_k, y_k - x*⟩] =ᵐ[P] ⟨B y_k - B x*, y_k - x*⟩`. -/
theorem condExp_stoch_unbiased_pairing
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (lam : ℝ) (x₀ w₀ u₀ xStar : H) (k : ℕ) :
    P[fun ω ↦ ⟪B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) - B xStar +
          B_ξ (ξ k ω) (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
          B_ξ (ξ k ω) (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω),
        stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar⟫_ℝ | ℱ k] =ᵐ[P]
      fun ω ↦ ⟪B (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) - B xStar,
        stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar⟫_ℝ := by
  have hy_m := stronglyAdapted_stochY hAssump lam x₀ w₀ u₀ k
  have hw_m := stronglyAdapted_stochW hAssump lam x₀ w₀ u₀ k
  have hy_L2 := memLp_stochY hAssump lam x₀ w₀ u₀ k
  have hw_L2 := memLp_stochW hAssump lam x₀ w₀ u₀ k
  have hz_m : StronglyMeasurable[ℱ k]
      (fun ω ↦ stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar) :=
    hy_m.sub stronglyMeasurable_const
  have hz_L2 : MemLp (fun ω ↦ stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar) 2 P :=
    hy_L2.sub (memLp_const xStar)
  have hBy_L2 := hAssump.oracle_memLp k hy_m hy_L2
  have hBw_L2 := hAssump.oracle_memLp k hw_m hw_L2
  obtain ⟨_, hK_B⟩ := hAssump.lipschitz_B.exists_lipschitzWith hAssump.mem_P
  have hBwk_L2 : MemLp (fun ω ↦ B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) 2 P :=
    memLp_two_of_lipschitzWith_comp hK_B hw_L2
  have hdet_m : StronglyMeasurable[ℱ k]
      (fun ω ↦ ⟪B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) - B xStar,
        stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar⟫_ℝ) :=
    @StronglyMeasurable.inner Ω ℝ H _ _ _ (ℱ k) _ _
      ((hK_B.continuous.comp_stronglyMeasurable hw_m).sub stronglyMeasurable_const) hz_m
  have hdet_int : Integrable
      (fun ω ↦ ⟪B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) - B xStar,
        stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar⟫_ℝ) P :=
    (hBwk_L2.sub (memLp_const (B xStar))).integrable_inner hz_L2
  have hBy_int : Integrable
      (fun ω ↦ ⟪B_ξ (ξ k ω) (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω),
        stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar⟫_ℝ) P :=
    hBy_L2.integrable_inner hz_L2
  have hBw_int : Integrable
      (fun ω ↦ ⟪B_ξ (ξ k ω) (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω),
        stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar⟫_ℝ) P :=
    hBw_L2.integrable_inner hz_L2
  have hsplit : (fun ω ↦ ⟪B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) - B xStar +
        B_ξ (ξ k ω) (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
        B_ξ (ξ k ω) (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω),
      stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar⟫_ℝ) =
      (fun ω ↦ ⟪B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) - B xStar,
        stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar⟫_ℝ) +
      ((fun ω ↦ ⟪B_ξ (ξ k ω) (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω),
        stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar⟫_ℝ) -
       (fun ω ↦ ⟪B_ξ (ξ k ω) (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω),
        stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar⟫_ℝ)) := by
    ext ω
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [inner_sub_left, inner_add_left]
    ring
  rw [hsplit]
  have hadd := condExp_add hdet_int (hBy_int.sub hBw_int) (ℱ k) (μ := P)
  have hsub := condExp_sub hBy_int hBw_int (ℱ k) (μ := P)
  have hself := condExp_of_stronglyMeasurable (ℱ.le k) hdet_m hdet_int (μ := P)
  have he1 := hAssump.oracle_condExp_inner k hy_m hz_m hy_L2 hz_L2
  have he2 := hAssump.oracle_condExp_inner k hw_m hz_m hw_L2 hz_L2
  filter_upwards [hadd, hsub, he1, he2] with ω ha hs h1 h2
  rw [ha]
  dsimp only [Pi.add_apply]
  rw [hself, hs]
  dsimp only [Pi.sub_apply]
  rw [h1, h2, ← inner_sub_left, ← inner_add_left]
  congr 1
  abel

end StochasticRegularity

end Papers.arxiv_2510_24489
