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

public import Papers.arxiv_2510_24489.StochasticConvergence

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Counterexamples to Un-Repaired Stochastic Lemma 4.1

Provides genuine-carrier counterexamples on `(H = ℝ, StochSampleSpace 1)` showing why both
repairs in `stochLyapunov_condExp_succ_le` are necessary for eq. `\label{lypunov}`
(`nonlinearFBHF20251028_1_.tex` L724–732):

- `counterexample_unrepaired_lemma_4_1_lam_gt_one`: taking `λ = 2 > 1` (permitted by the paper's
  `λ ≥ 0`) reverses eq. (35) and breaks `E_1[Γ_2(0)] ≤ RHS` with probability `1 - p = 1 / 2`.
- `counterexample_unrepaired_lemma_4_1_lam_in_Icc`: even for `λ = 1 / 4 ∈ [0, 1]`, the paper's
  eq. `\label{lypunov}` fails because proof eqs. (25)–(28) misplaced `B_{ξ_k} x_k` for
  `B_{ξ_k} ω_k` and thus put `-γ L_k θ` on `‖y_k - x_k‖_S^2` instead of `‖y_k - ω_k‖_S^2`.
-/

public section

namespace Papers.arxiv_2510_24489

open Bornology Filter Finset MeasureTheory ProbabilityTheory Set Topology
open MonotoneOperator VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal

section StochasticCounterexamples

private lemma measure_delta_false_pos
    {Ω Ξ_idx H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ ℱ_half : Filtration ℕ mΩ} {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H}
    {B_ξ : Ξ_idx → H → H} {M : ℕ → H → H} {LSeq : ℕ → ℝ} {θ β γ p : ℝ}
    {ξ : ℕ → Ω → Ξ_idx} {δ : ℕ → Ω → Bool}
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    (hp1 : p < 1) (k : ℕ) :
    0 < P {ω | δ k ω = false} := by
  have hmeas : MeasurableSet {ω | δ k ω = false} :=
    ℱ.le (k + 1) _ ((hAssump.measurable_δ k) (measurableSet_singleton false))
  have hind : (fun ω ↦ if δ k ω then (0 : ℝ) else 1) =
      {ω | δ k ω = false}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; cases hδ : δ k ω <;> simp [Set.indicator, hδ]
  have hce := hAssump.bernoulli_condExp k
    (stronglyMeasurable_const : StronglyMeasurable[ℱ_half k] (fun _ : Ω ↦ (0 : ℝ)))
    (stronglyMeasurable_const : StronglyMeasurable[ℱ_half k] (fun _ : Ω ↦ (1 : ℝ)))
    (integrable_const 0) (integrable_const 1)
  have hint_ce := integral_condExp
    (f := fun ω ↦ if δ k ω then (0 : ℝ) else 1) (μ := P)
    ((hAssump.half_le_filtration_succ k).trans (ℱ.le (k + 1)))
  rw [integral_congr_ae hce, integral_const, probReal_univ, one_smul,
    mul_zero, zero_add, mul_one] at hint_ce
  rw [hind, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def] at hint_ce
  by_contra h0
  have h0' : P {ω | δ k ω = false} = 0 :=
    le_antisymm (not_lt.mp (by simpa using h0)) bot_le
  simp [h0'] at hint_ce
  linarith

private lemma integrable_metricNorm_sq_ce {Ω H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (T : H →L[ℝ] H) {Y : Ω → H} (hY : MemLp Y 2 P) :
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

private lemma stochAssumption4_1_pure0 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H} {B_ξ : Fin 1 → H → H}
    {M : ℕ → H → H} {LSeq : ℕ → ℝ} {θ β γ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hAssump_fin : StochAssumption4_1
      (stochProdMeasure (PMF.ofFintype (fun _ : Fin 1 ↦ ENNReal.ofReal (1 : ℝ)) (by simp))
        p hp0 hp1)
      (stochProdFiltration 1) (stochProdHalfFiltration 1) S A
      (fun x ↦ ∑ _ : Fin 1, B x) C (discreteSamplingOracle (fun _ ↦ 1) (fun _ ↦ B))
      M LSeq θ β γ p (stochProdXi 1) (stochProdDelta 1))
    (hBξ : B_ξ = fun _ ↦ B) :
    StochAssumption4_1 (stochProdMeasure (PMF.pure 0) p hp0 hp1)
      (stochProdFiltration 1) (stochProdHalfFiltration 1) S A B C B_ξ
      M LSeq θ β γ p (stochProdXi 1) (stochProdDelta 1) := by
  have hqPMF : (PMF.pure (0 : Fin 1)) =
      PMF.ofFintype (fun _ : Fin 1 ↦ ENNReal.ofReal (1 : ℝ)) (by simp) := by
    ext i; fin_cases i; simp
  have hBξ_eq : B_ξ = discreteSamplingOracle (fun _ ↦ 1) (fun _ ↦ B) := by
    ext i x; rw [hBξ]; simp [discreteSamplingOracle_apply]
  have hB_eq : (fun x : H ↦ ∑ _ : Fin 1, B x) = B := by ext x; simp
  rw [hqPMF, ← hB_eq, hBξ_eq]
  exact hAssump_fin

/-- Counterexample 1 to un-repaired Lemma 4.1 (`\label{lemma2}` / `\label{lypunov}`, L724–732):
allowing `λ > 1` (since L724 states only `λ ≥ 0`) fails eq. `\label{lypunov}` on the canonical
product space over `H = ℝ` with `S = Id`, `A = N_{0}`, `B = 0`, `C = 0`, `M_k = 15 • Id`,
`L_k = 1 / 2`, `γ = 1 / 10`, `λ = 2`, `p = 1 / 2`, and `k = 1`, where eq. (35) fails in reverse
and violates `E_1[Γ_2(0)] ≤ RHS` with strict positive probability `1 - p = 1 / 2`. -/
theorem counterexample_unrepaired_lemma_4_1_lam_gt_one :
    let qPMF : PMF (Fin 1) := PMF.pure 0
    let P := stochProdMeasure qPMF (1 / 2) (by norm_num) (by norm_num)
    let ℱ := stochProdFiltration 1
    let ℱ_half := stochProdHalfFiltration 1
    let S : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let A : ℝ → Set ℝ := convexNormalCone ({(0 : ℝ)})
    let B : ℝ → ℝ := fun _ ↦ 0
    let C : ℝ → ℝ := fun _ ↦ 0
    let B_ξ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    let M : ℕ → ℝ → ℝ := fun _ x ↦ (15 : ℝ) * x
    let LSeq : ℕ → ℝ := fun _ ↦ 1 / 2
    let θ : ℝ := 1
    let β : ℝ := 1 / 100
    let γ : ℝ := 1 / 10
    let p : ℝ := 1 / 2
    let lam : ℝ := 2
    let x₀ : ℝ := 0
    let w₀ : ℝ := 2
    let u₀ : ℝ := 0
    StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p
        (stochProdXi 1) (stochProdDelta 1) ∧
      0 ≤ lam ∧ (0 : ℝ) ∈ zeroSet (threeOpSum A B C) ∧
      ¬ (P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 2 0 | ℱ 1] ≤ᵐ[P]
          fun ω ↦ stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 1 0 ω -
            (lam - LSeq 0 - γ * LSeq 1 * θ - lam * (γ * LSeq 1 * θ + LSeq 1)) *
              metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω -
                stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω) ^ 2 -
            (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - (1 - lam) * (γ * LSeq 1 * θ + LSeq 1)) *
              metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω -
                stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω) ^ 2) := by
  intro qPMF P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p lam x₀ w₀ u₀
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone ⟨0, rfl⟩ isClosed_singleton (convex_singleton 0)
  have hB_i : ∀ _ : Fin 1, IsMonotoneOperator (fun _ : ℝ ↦ (0 : ℝ)) := fun _ _ _ ↦ by simp
  have hB_lip : ∀ _ : Fin 1, IsMetricLipschitz S 0 (fun _ : ℝ ↦ (0 : ℝ)) :=
    fun _ ↦ isMetricLipschitz_iff.mpr ⟨le_rfl, fun _ _ ↦ by simp⟩
  have hC : IsMetricCocoercive S β C :=
    isMetricCocoercive_iff.mpr ⟨by norm_num [β], fun _ _ ↦ by simp [C]⟩
  have hSol : (zeroSet (finiteSumThreeOp (N := 1) A (fun _ _ ↦ (0 : ℝ)) C)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_zeroSet_finiteSumThreeOp_iff]
    simp only [C, Finset.sum_const_zero, add_zero, neg_zero]
    exact ⟨Set.mem_singleton 0, fun _ hy ↦ by simp [Set.mem_singleton_iff.mp hy]⟩
  have hLipK : ∀ k : ℕ, IsMetricLipschitz S (LSeq k) (fun x ↦ γ • M k x - S x) := fun _ ↦
    isMetricLipschitz_iff.mpr ⟨by norm_num [LSeq], fun x y ↦ by
      have hker : ∀ z : ℝ, γ • M 0 z - S z = (1 / 2 : ℝ) * z := fun z ↦ by
        simp [γ, M, S]; ring
      change metricNorm (metricInv S) ((γ • M 0 x - S x) - (γ • M 0 y - S y)) ≤ _
      rw [hker x, hker y]
      simp only [S, LSeq, metricInv_id, metricNorm_id, Real.norm_eq_abs]
      rw [show (1 / 2 : ℝ) * x - (1 / 2 : ℝ) * y = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]⟩
  let q : Fin 1 → ℝ := fun _ ↦ 1
  have hAssump_fin := StochAssumption4_1.of_finiteSum (H := ℝ) (N := 1) (S := S) (A := A)
    (B_i := fun _ _ ↦ (0 : ℝ)) (C := C) (q := q) (M := M) (LSeq := LSeq)
    (θ := θ) (β := β) (γ := γ) (p := p) isStronglyPositiveSelfAdjoint_id hA hB_i
    ⟨fun _ ↦ 0, hB_lip⟩ (fun _ ↦ zero_lt_one) (by simp [q]) (by norm_num [θ])
    (fun u v ↦ by
      simp only [discreteSamplingOracle_apply, smul_zero, sub_self, metricNorm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Finset.sum_const_zero]
      positivity)
    hC hSol hLipK (fun _ ↦ by norm_num [LSeq]) (fun _ ↦ by norm_num [LSeq])
    (by norm_num [γ]) (by norm_num [p]) (by norm_num [p])
  have hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p
      (stochProdXi 1) (stochProdDelta 1) :=
    stochAssumption4_1_pure0 (by norm_num [p]) (by norm_num [p]) hAssump_fin rfl
  refine ⟨hAssump, by norm_num [lam], ?_, ?_⟩
  · rw [mem_zeroSet_threeOpSum_iff]
    simp only [B, C, add_zero, neg_zero]
    exact ⟨Set.mem_singleton 0, fun _ hy ↦ by simp [Set.mem_singleton_iff.mp hy]⟩
  · intro h_ae
    have hy_zero : ∀ k ω,
        stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ k ω = 0 := by
      intro k ω
      have hmem := stochY_inclusion hAssump lam x₀ w₀ u₀ k ω
      dsimp only [A] at hmem
      rw [convexNormalCone_def] at hmem
      exact Set.mem_singleton_iff.mp hmem.1
    have hx_zero : ∀ k ω, k ≥ 1 →
        stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ k ω = 0 := by
      intro k ω hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [stochX_succ, hy_zero]
      simp [B_ξ]
    have hx1 : ∀ ω, stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 1 ω = 0 := fun ω ↦ hx_zero 1 ω le_rfl
    have hx2 : ∀ ω, stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 2 ω = 0 := fun ω ↦ hx_zero 2 ω (by omega)
    have hw_cond := (condExp_stochW_succ_sub_sq hAssump lam x₀ w₀ u₀ 0 1).2
    have hm_x2_sq : P[fun ω' ↦ metricNorm S (stochX S A B C B_ξ M γ lam
          (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] =
        fun _ ↦ (0 : ℝ) := by
      have hfn : (fun ω' ↦ metricNorm S (stochX S A B C B_ξ M γ lam
            (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2) = fun _ ↦ (0 : ℝ) := by
        ext ω'; rw [hx2 ω']; simp [S]
      rw [hfn]
      exact condExp_of_stronglyMeasurable (ℱ.le 1) stronglyMeasurable_const (integrable_const 0)
    have hgam2_eq : stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
          x₀ w₀ u₀ 2 0 =
        fun ω ↦ ((1 - lam) / p) * metricNorm S (stochW S A B C B_ξ M γ lam
            (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0) ^ 2 +
          LSeq 1 * metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 1 ω - stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 1 ω) ^ 2 := by
      ext ω
      rw [stochLyapunov_succ, hx2 ω]
      simp [S]
    have hint_w2 : Integrable (fun ω ↦ ((1 - lam) / p) * metricNorm S (stochW S A B C B_ξ M γ lam
        (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0) ^ 2) P :=
      (integrable_metricNorm_sq_ce S ((memLp_stochW hAssump lam x₀ w₀ u₀ 2).sub
        (memLp_const 0))).const_mul ((1 - lam) / p)
    have hint_yx1 : Integrable (fun ω ↦ LSeq 1 * metricNorm S
        (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω -
          stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
          x₀ w₀ u₀ 1 ω) ^ 2) P :=
      (integrable_metricNorm_sq_ce S ((memLp_stochY hAssump lam x₀ w₀ u₀ 1).sub
        (memLp_stochXBar hAssump lam x₀ w₀ u₀ 1))).const_mul (LSeq 1)
    have hm_yx1 : StronglyMeasurable[ℱ 1] (fun ω ↦ LSeq 1 * metricNorm S
        (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω -
          stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
          x₀ w₀ u₀ 1 ω) ^ 2) :=
      (((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
        ((stronglyAdapted_stochY hAssump lam x₀ w₀ u₀ 1).sub
          (stronglyAdapted_stochXBar hAssump lam x₀ w₀ u₀ 1))).const_mul (LSeq 1)
    have hadd2 := condExp_add hint_w2 hint_yx1 (ℱ 1) (μ := P)
    have hsm_w2 := condExp_smul ((1 - lam) / p) (fun ω ↦ metricNorm S
      (stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0) ^ 2)
      (ℱ 1) (μ := P)
    have hself_yx1 := condExp_of_stronglyMeasurable (ℱ.le 1) hm_yx1 hint_yx1 (μ := P)
    have hpos : 0 < P {ω : StochSampleSpace 1 | stochProdDelta 1 0 ω = false} :=
      measure_delta_false_pos hAssump (by norm_num [p]) 0
    have h_ae_false : ∃ ω : StochSampleSpace 1,
        stochProdDelta 1 0 ω = false ∧
        P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 2 0 | ℱ 1] ω ≤
          stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 1 0 ω -
            (lam - LSeq 0 - γ * LSeq 1 * θ - lam * (γ * LSeq 1 * θ + LSeq 1)) *
              metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω -
                stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω) ^ 2 -
            (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - (1 - lam) * (γ * LSeq 1 * θ + LSeq 1)) *
              metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω -
                stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω) ^ 2 ∧
        P[fun ω' ↦ metricNorm S (stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω =
          p * P[fun ω' ↦ metricNorm S (stochX S A B C B_ξ M γ lam
            (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω +
            (1 - p) * metricNorm S (stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 1 ω - 0) ^ 2 ∧
        P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 2 0 | ℱ 1] ω =
          P[fun ω' ↦ ((1 - lam) / p) * metricNorm S (stochW S A B C B_ξ M γ lam
              (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω +
            LSeq 1 * metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 1 ω - stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 1 ω) ^ 2 ∧
        P[fun ω' ↦ ((1 - lam) / p) * metricNorm S (stochW S A B C B_ξ M γ lam
            (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω =
          ((1 - lam) / p) * P[fun ω' ↦ metricNorm S (stochW S A B C B_ξ M γ lam
            (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω := by
      have hall : ∀ᵐ ω ∂P,
          P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 2 0 | ℱ 1] ω ≤
            stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 1 0 ω -
              (lam - LSeq 0 - γ * LSeq 1 * θ - lam * (γ * LSeq 1 * θ + LSeq 1)) *
                metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                  x₀ w₀ u₀ 1 ω -
                  stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                  x₀ w₀ u₀ 1 ω) ^ 2 -
              (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - (1 - lam) * (γ * LSeq 1 * θ + LSeq 1)) *
                metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                  x₀ w₀ u₀ 1 ω -
                  stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                  x₀ w₀ u₀ 1 ω) ^ 2 ∧
          P[fun ω' ↦ metricNorm S (stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω =
            p * P[fun ω' ↦ metricNorm S (stochX S A B C B_ξ M γ lam
              (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω +
              (1 - p) * metricNorm S (stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω - 0) ^ 2 ∧
          P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 2 0 | ℱ 1] ω =
            P[fun ω' ↦ ((1 - lam) / p) * metricNorm S (stochW S A B C B_ξ M γ lam
                (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω +
              LSeq 1 * metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω - stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω) ^ 2 ∧
          P[fun ω' ↦ ((1 - lam) / p) * metricNorm S (stochW S A B C B_ξ M γ lam
              (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω =
            ((1 - lam) / p) * P[fun ω' ↦ metricNorm S (stochW S A B C B_ξ M γ lam
              (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω := by
        filter_upwards [h_ae, hw_cond, hadd2, hsm_w2] with ω ha hwc hadd hs
        refine ⟨ha, hwc, ?_, hs⟩
        rw [hgam2_eq]
        change P[(fun ω' ↦ ((1 - lam) / p) * metricNorm S (stochW S A B C B_ξ M γ lam
            (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2) +
            fun ω' ↦ LSeq 1 * metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1)
              (stochProdDelta 1) x₀ w₀ u₀ 1 ω' - stochXBar S A B C B_ξ M γ lam (stochProdXi 1)
              (stochProdDelta 1) x₀ w₀ u₀ 1 ω') ^ 2 | ℱ 1] ω = _
        rw [hadd]
        dsimp only [Pi.add_apply]
        rw [hself_yx1]
      by_contra hnone
      push Not at hnone
      have hzero_set : {ω : StochSampleSpace 1 | stochProdDelta 1 0 ω = false} ⊆
          {ω : StochSampleSpace 1 | ¬ (
            P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 2 0 | ℱ 1] ω ≤
              stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 0 ω -
                (lam - LSeq 0 - γ * LSeq 1 * θ - lam * (γ * LSeq 1 * θ + LSeq 1)) *
                  metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                    x₀ w₀ u₀ 1 ω -
                    stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                    x₀ w₀ u₀ 1 ω) ^ 2 -
                (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - (1 - lam) * (γ * LSeq 1 * θ + LSeq 1)) *
                  metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                    x₀ w₀ u₀ 1 ω -
                    stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                    x₀ w₀ u₀ 1 ω) ^ 2 ∧
            P[fun ω' ↦ metricNorm S (stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω =
              p * P[fun ω' ↦ metricNorm S (stochX S A B C B_ξ M γ lam
                (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω +
                (1 - p) * metricNorm S (stochW S A B C B_ξ M γ lam (stochProdXi 1)
                  (stochProdDelta 1) x₀ w₀ u₀ 1 ω - 0) ^ 2 ∧
            P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 2 0 | ℱ 1] ω =
              P[fun ω' ↦ ((1 - lam) / p) * metricNorm S (stochW S A B C B_ξ M γ lam
                  (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω +
                LSeq 1 * metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1)
                  (stochProdDelta 1) x₀ w₀ u₀ 1 ω - stochXBar S A B C B_ξ M γ lam
                  (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω) ^ 2 ∧
            P[fun ω' ↦ ((1 - lam) / p) * metricNorm S (stochW S A B C B_ξ M γ lam
                (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω =
              ((1 - lam) / p) * P[fun ω' ↦ metricNorm S (stochW S A B C B_ξ M γ lam
                (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω)} :=
        fun ω hω hgood ↦ hnone ω hω hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2
      exact hpos.ne' (measure_mono_null hzero_set (ae_iff.mp hall))
    obtain ⟨ω, hδ0, hle_om, hw_om, hgam_om, hs_om⟩ := h_ae_false
    have hw1 : stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω = 2 := by
      rw [stochW_succ, stochW_zero, hδ0]
      rfl
    have hxBar0 : stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 0 ω = -2 := by
      rw [stochXBar_zero]
      dsimp only [lam, x₀, w₀]
      norm_num
    have hxBar1 : stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 1 ω = -2 := by
      rw [stochXBar_def, hx1 ω, hw1]
      dsimp only [lam]
      norm_num
    have hy0 : stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 0 ω = 0 :=
      hy_zero 0 ω
    have hy1 : stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω = 0 :=
      hy_zero 1 ω
    have hLHS_val : P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 2 0 | ℱ 1] ω = -2 := by
      have hs_om' : P[((1 - lam) / p) • fun ω' ↦ metricNorm S (stochW S A B C B_ξ M γ lam
          (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω =
          ((1 - lam) / p) * P[fun ω' ↦ metricNorm S (stochW S A B C B_ξ M γ lam
          (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω := hs_om
      rw [hgam_om]
      change P[((1 - lam) / p) • fun ω' ↦ metricNorm S (stochW S A B C B_ξ M γ lam
          (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω + _ = -2
      rw [hs_om', hw_om, hm_x2_sq, hw1, hy1, hxBar1]
      norm_num [S, lam, p, LSeq]
    have hGamma1_val : stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 1 0 ω = -6 := by
      rw [stochLyapunov_def, Nat.sub_self, hx1 ω, hw1, hy0, hxBar0]
      simp [S, lam, p, LSeq]
      norm_num
    rw [hLHS_val, hGamma1_val, hy1, hx1 ω, hw1] at hle_om
    norm_num [S, lam, LSeq, θ, γ, β] at hle_om

/-- Counterexample 2 to un-repaired Lemma 4.1 (`\label{lemma2}` / `\label{lypunov}`, L724–732):
even when `0 ≤ λ ≤ 1` (`λ = 1 / 4`), the paper's eq. `\label{lypunov}` still fails on `H = ℝ`
with `S = Id`, `A = 0`, `B x = x`, `C = 0`, `θ = 1`, `γ = 1 / 2`, `p = 1 / 2`, `M_0 x = 2 x`
(`L_0 = 0`), `M_{k+1} x = (4 / 3) x` (`L_{k+1} = 1 / 3`), because eqs. (25)–(28) misplaced
`-γ L_k θ` onto `‖y_k - x_k‖_S^2` rather than `‖y_k - ω_k‖_S^2`. -/
theorem counterexample_unrepaired_lemma_4_1_lam_in_Icc :
    let qPMF : PMF (Fin 1) := PMF.pure 0
    let P := stochProdMeasure qPMF (1 / 2) (by norm_num) (by norm_num)
    let ℱ := stochProdFiltration 1
    let ℱ_half := stochProdHalfFiltration 1
    let S : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let A : ℝ → Set ℝ := fun _ ↦ {0}
    let B : ℝ → ℝ := fun x ↦ x
    let C : ℝ → ℝ := fun _ ↦ 0
    let B_ξ : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    let M : ℕ → ℝ → ℝ := fun k x ↦ if k = 0 then (2 : ℝ) * x else (4 / 3 : ℝ) * x
    let LSeq : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1 / 3
    let θ : ℝ := 1
    let β : ℝ := 1 / 100
    let γ : ℝ := 1 / 2
    let p : ℝ := 1 / 2
    let lam : ℝ := 1 / 4
    let x₀ : ℝ := 0
    let w₀ : ℝ := 1
    let u₀ : ℝ := -5 / 4
    StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p
        (stochProdXi 1) (stochProdDelta 1) ∧
      0 ≤ lam ∧ lam ≤ 1 ∧ (0 : ℝ) ∈ zeroSet (threeOpSum A B C) ∧
      ¬ (P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 2 0 | ℱ 1] ≤ᵐ[P]
          fun ω ↦ stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 1 0 ω -
            (lam - LSeq 0 - γ * LSeq 1 * θ - lam * (γ * LSeq 1 * θ + LSeq 1)) *
              metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω -
                stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω) ^ 2 -
            (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - (1 - lam) * (γ * LSeq 1 * θ + LSeq 1)) *
              metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω -
                stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω) ^ 2) := by
  intro qPMF P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p lam x₀ w₀ u₀
  have h_in : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b ↦ by
    rw [RCLike.inner_apply, conj_trivial]; ring
  have hA_eq : A = ofFun (fun _ : ℝ ↦ (0 : ℝ)) := funext fun _ ↦ rfl
  have hA : IsMaximalMonotone A := by
    rw [hA_eq]
    exact isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const
  have hB_i : ∀ _ : Fin 1, IsMonotoneOperator (fun x : ℝ ↦ x) := fun _ x y ↦ by
    change 0 ≤ ⟪x - y, x - y⟫_ℝ
    exact real_inner_self_nonneg
  have hB_lip : ∀ _ : Fin 1, IsMetricLipschitz S 1 (fun x : ℝ ↦ x) :=
    fun _ ↦ isMetricLipschitz_iff.mpr ⟨zero_le_one, fun x y ↦ by
      simp [S, metricInv_id]⟩
  have hC : IsMetricCocoercive S β C :=
    isMetricCocoercive_iff.mpr ⟨by norm_num [β], fun _ _ ↦ by simp [C]⟩
  have hSol : (zeroSet (finiteSumThreeOp (N := 1) A (fun _ x ↦ x) C)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_zeroSet_finiteSumThreeOp_iff]
    simp [A, C]
  have hLipK : ∀ k : ℕ, IsMetricLipschitz S (LSeq k) (fun x ↦ γ • M k x - S x) := fun k ↦
    isMetricLipschitz_iff.mpr ⟨by rcases k with _ | k <;> norm_num [LSeq], fun x y ↦ by
      rcases k with _ | k
      · have hker : ∀ z : ℝ, γ • M 0 z - S z = 0 := fun z ↦ by
          simp [γ, M, S]
        change metricNorm (metricInv S) ((γ • M 0 x - S x) - (γ • M 0 y - S y)) ≤ _
        rw [hker x, hker y]
        simp [S, LSeq]
      · have hker : ∀ z : ℝ, γ • M (k + 1) z - S z = -(1 / 3 : ℝ) * z := fun z ↦ by
          simp [γ, M, S]; ring
        change metricNorm (metricInv S) ((γ • M (k + 1) x - S x) - (γ • M (k + 1) y - S y)) ≤ _
        rw [hker x, hker y]
        simp only [S, LSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          metricInv_id, metricNorm_id, Real.norm_eq_abs]
        rw [show -(1 / 3 : ℝ) * x - -(1 / 3 : ℝ) * y = -(1 / 3 : ℝ) * (x - y) by ring, abs_mul,
          abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]⟩
  let q : Fin 1 → ℝ := fun _ ↦ 1
  have hAssump_fin := StochAssumption4_1.of_finiteSum (H := ℝ) (N := 1) (S := S) (A := A)
    (B_i := fun _ x ↦ x) (C := C) (q := q) (M := M) (LSeq := LSeq)
    (θ := θ) (β := β) (γ := γ) (p := p) isStronglyPositiveSelfAdjoint_id hA hB_i
    ⟨fun _ ↦ 1, hB_lip⟩ (fun _ ↦ zero_lt_one) (by simp [q]) (by norm_num [θ])
    (fun u v ↦ by
      simp only [discreteSamplingOracle_apply, q, inv_one, one_smul, S, metricInv_id,
        metricNorm_id, θ, one_pow, one_mul, Finset.sum_const, Finset.card_fin, le_refl])
    hC hSol hLipK (fun k ↦ by rcases k with _ | k <;> norm_num [LSeq])
    (fun k ↦ by rcases k with _ | k <;> norm_num [LSeq])
    (by norm_num [γ]) (by norm_num [p]) (by norm_num [p])
  have hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p
      (stochProdXi 1) (stochProdDelta 1) :=
    stochAssumption4_1_pure0 (by norm_num [p]) (by norm_num [p]) hAssump_fin rfl
  refine ⟨hAssump, by norm_num [lam], by norm_num [lam], ?_, ?_⟩
  · rw [mem_zeroSet_threeOpSum_iff]
    simp [A, B, C]
  · intro h_ae
    have hY0 : ∀ ω, stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 0 ω = -1 := fun ω ↦ by
      have hmem := stochY_inclusion hAssump lam x₀ w₀ u₀ 0 ω
      dsimp only [A] at hmem
      rw [Set.mem_singleton_iff, stochXBar_zero, stochW_zero, stochU_zero] at hmem
      set y0 := stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 0 ω
      dsimp only [M, B, C, x₀, w₀, u₀, γ, lam] at hmem
      simp only [↓reduceIte, add_zero, smul_eq_mul] at hmem
      linarith
    have hx1 : ∀ ω, stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 1 ω = 0 := fun ω ↦ by
      rw [stochX_succ, hY0 ω, stochW_zero]
      dsimp only [B_ξ, w₀, γ, S]
      simp only [metricInv_id, ContinuousLinearMap.id_apply, smul_eq_mul]
      norm_num
    have hu1 : ∀ ω, stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 1 ω = 0 := fun ω ↦ by
      rw [stochU_succ, hY0 ω, stochXBar_zero]
      dsimp only [M, S, γ, lam, x₀, w₀]
      norm_num
    have hpos : 0 < P {ω : StochSampleSpace 1 | stochProdDelta 1 0 ω = false} :=
      measure_delta_false_pos hAssump (by norm_num [p]) 0
    have hw_cond := (condExp_stochW_succ_sub_sq hAssump lam x₀ w₀ u₀ 0 1).2
    have hgam2_eq : stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
          x₀ w₀ u₀ 2 0 =
        fun ω ↦ (lam * metricNorm S (stochX S A B C B_ξ M γ lam (stochProdXi 1)
            (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0) ^ 2 +
          ((1 - lam) / p) * metricNorm S (stochW S A B C B_ξ M γ lam (stochProdXi 1)
            (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0) ^ 2) +
          (2 * ⟪stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω,
            stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0⟫_ℝ +
          LSeq 1 * metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 1 ω - stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 1 ω) ^ 2) := by
      ext ω
      rw [stochLyapunov_succ]
      ring
    have hx2_L2 : MemLp (fun ω ↦ stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 2 ω - 0) 2 P :=
      (memLp_stochX hAssump lam x₀ w₀ u₀ 2).sub (memLp_const 0)
    have hw2_L2 : MemLp (fun ω ↦ stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 2 ω - 0) 2 P :=
      (memLp_stochW hAssump lam x₀ w₀ u₀ 2).sub (memLp_const 0)
    have hint_x2 : Integrable (fun ω ↦ lam * metricNorm S (stochX S A B C B_ξ M γ lam
        (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0) ^ 2) P :=
      (integrable_metricNorm_sq_ce S hx2_L2).const_mul lam
    have hint_w2 : Integrable (fun ω ↦ ((1 - lam) / p) * metricNorm S (stochW S A B C B_ξ M γ lam
        (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0) ^ 2) P :=
      (integrable_metricNorm_sq_ce S hw2_L2).const_mul ((1 - lam) / p)
    have hint_u2 : Integrable (fun ω ↦ 2 * ⟪stochU S A B C B_ξ M γ lam (stochProdXi 1)
        (stochProdDelta 1) x₀ w₀ u₀ 2 ω,
        stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0⟫_ℝ) P :=
      ((memLp_stochU hAssump lam x₀ w₀ u₀ 2).integrable_inner hx2_L2).const_mul 2
    have hint_yx1 : Integrable (fun ω ↦ LSeq 1 * metricNorm S
        (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω -
          stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
          x₀ w₀ u₀ 1 ω) ^ 2) P :=
      (integrable_metricNorm_sq_ce S ((memLp_stochY hAssump lam x₀ w₀ u₀ 1).sub
        (memLp_stochXBar hAssump lam x₀ w₀ u₀ 1))).const_mul (LSeq 1)
    have hadd_top := condExp_add (hint_x2.add hint_w2) (hint_u2.add hint_yx1) (ℱ 1) (μ := P)
    have hadd_xw := condExp_add hint_x2 hint_w2 (ℱ 1) (μ := P)
    have hadd_uy := condExp_add hint_u2 hint_yx1 (ℱ 1) (μ := P)
    have hsm_x2 := condExp_smul lam (fun ω ↦ metricNorm S (stochX S A B C B_ξ M γ lam
      (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0) ^ 2) (ℱ 1) (μ := P)
    have hsm_w2 := condExp_smul ((1 - lam) / p) (fun ω ↦ metricNorm S (stochW S A B C B_ξ M γ lam
      (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0) ^ 2) (ℱ 1) (μ := P)
    have hm_yx1 : StronglyMeasurable[ℱ 1] (fun ω ↦ LSeq 1 * metricNorm S
        (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω -
          stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
          x₀ w₀ u₀ 1 ω) ^ 2) :=
      (((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
        ((stronglyAdapted_stochY hAssump lam x₀ w₀ u₀ 1).sub
          (stronglyAdapted_stochXBar hAssump lam x₀ w₀ u₀ 1))).const_mul (LSeq 1)
    have hself_yx1 := condExp_of_stronglyMeasurable (ℱ.le 1) hm_yx1 hint_yx1 (μ := P)
    have hw1_all : ∀ ω : StochSampleSpace 1,
        stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω =
          if stochProdDelta 1 0 ω then 0 else 1 := fun ω ↦ by
      rw [stochW_succ, stochW_zero, hx1 ω]
    have hxb1_all : ∀ ω : StochSampleSpace 1,
        stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω =
          if stochProdDelta 1 0 ω then 0 else 3 / 4 := fun ω ↦ by
      rw [stochXBar_def, hx1 ω, hw1_all ω]
      cases hδ : stochProdDelta 1 0 ω <;> norm_num [lam]
    have hy1_all : ∀ ω : StochSampleSpace 1,
        stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω = 0 :=
      fun ω ↦ by
        have hmem := stochY_inclusion hAssump lam x₀ w₀ u₀ 1 ω
        dsimp only [A] at hmem
        rw [Set.mem_singleton_iff, hxb1_all ω, hw1_all ω, hu1 ω] at hmem
        set y1 := stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω
        dsimp only [M, B, C, γ] at hmem
        simp only [Nat.one_ne_zero, ↓reduceIte, smul_zero, add_zero] at hmem
        cases hδ : stochProdDelta 1 0 ω
        · simp only [hδ, Bool.false_eq_true, ↓reduceIte] at hmem; linarith
        · simp only [hδ, ↓reduceIte] at hmem; linarith
    have hconst_x2 : ∀ ω : StochSampleSpace 1,
        stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω =
          if stochProdDelta 1 0 ω then 0 else (1 / 2 : ℝ) := fun ω ↦ by
      rw [stochX_succ, hy1_all ω, hw1_all ω]
      cases hδ : stochProdDelta 1 0 ω <;> simp [S, B_ξ, γ]
    have hconst_u2 : ∀ ω : StochSampleSpace 1,
        stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω =
          if stochProdDelta 1 0 ω then 0 else (1 / 4 : ℝ) := fun ω ↦ by
      rw [stochU_succ, hy1_all ω, hxb1_all ω]
      cases hδ : stochProdDelta 1 0 ω <;> simp [M, S, γ]
      norm_num
    have hm_x2sq : StronglyMeasurable[ℱ 1] (fun ω ↦ metricNorm S (stochX S A B C B_ξ M γ lam
        (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0) ^ 2) := by
      have heq : (fun ω ↦ metricNorm S (stochX S A B C B_ξ M γ lam
          (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0) ^ 2) =
          fun ω ↦ if stochProdDelta 1 0 ω then (0 : ℝ) else 1 / 4 := by
        ext ω; rw [hconst_x2 ω]
        cases hδ : stochProdDelta 1 0 ω
        · simp [S]
          norm_num
        · simp [S]
      rw [heq]
      have hset : MeasurableSet[ℱ 1] {ω : StochSampleSpace 1 | stochProdDelta 1 0 ω = true} :=
        (hAssump.measurable_δ 0) (measurableSet_singleton true)
      have hpc : (fun ω : StochSampleSpace 1 ↦ if stochProdDelta 1 0 ω then (0 : ℝ) else 1 / 4) =
          {ω : StochSampleSpace 1 | stochProdDelta 1 0 ω = true}.piecewise
            (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1 / 4) := by
        ext ω; simp [Set.piecewise]
      rw [hpc]
      exact StronglyMeasurable.piecewise (m := ℱ 1) hset
        stronglyMeasurable_const stronglyMeasurable_const
    have hm_u2in : StronglyMeasurable[ℱ 1] (fun ω ↦ 2 * ⟪stochU S A B C B_ξ M γ lam
        (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω,
        stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0⟫_ℝ) := by
      have heq : (fun ω ↦ 2 * ⟪stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
          x₀ w₀ u₀ 2 ω, stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
          x₀ w₀ u₀ 2 ω - 0⟫_ℝ) =
          fun ω ↦ if stochProdDelta 1 0 ω then (0 : ℝ) else 1 / 4 := by
        ext ω; rw [hconst_u2 ω, hconst_x2 ω]
        cases hδ : stochProdDelta 1 0 ω
        · simp
        · simp
      rw [heq]
      have hset : MeasurableSet[ℱ 1] {ω : StochSampleSpace 1 | stochProdDelta 1 0 ω = true} :=
        (hAssump.measurable_δ 0) (measurableSet_singleton true)
      have hpc : (fun ω : StochSampleSpace 1 ↦ if stochProdDelta 1 0 ω then (0 : ℝ) else 1 / 4) =
          {ω : StochSampleSpace 1 | stochProdDelta 1 0 ω = true}.piecewise
            (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1 / 4) := by
        ext ω; simp [Set.piecewise]
      rw [hpc]
      exact StronglyMeasurable.piecewise (m := ℱ 1) hset
        stronglyMeasurable_const stronglyMeasurable_const
    have hself_x2 := condExp_of_stronglyMeasurable (ℱ.le 1) hm_x2sq
      (integrable_metricNorm_sq_ce S hx2_L2) (μ := P)
    have hself_u2 := condExp_of_stronglyMeasurable (ℱ.le 1) hm_u2in hint_u2 (μ := P)
    have h_ae_false : ∃ ω : StochSampleSpace 1,
        stochProdDelta 1 0 ω = false ∧
        P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 2 0 | ℱ 1] ω ≤
          stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 1 0 ω -
            (lam - LSeq 0 - γ * LSeq 1 * θ - lam * (γ * LSeq 1 * θ + LSeq 1)) *
              metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω -
                stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω) ^ 2 -
            (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - (1 - lam) * (γ * LSeq 1 * θ + LSeq 1)) *
              metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω -
                stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω) ^ 2 ∧
        P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 2 0 | ℱ 1] ω =
          lam * P[fun ω' ↦ metricNorm S (stochX S A B C B_ξ M γ lam (stochProdXi 1)
              (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω +
            ((1 - lam) / p) * (p * P[fun ω' ↦ metricNorm S (stochX S A B C B_ξ M γ lam
                (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω +
              (1 - p) * metricNorm S (stochW S A B C B_ξ M γ lam (stochProdXi 1)
                (stochProdDelta 1) x₀ w₀ u₀ 1 ω - 0) ^ 2) +
            P[fun ω' ↦ 2 * ⟪stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 2 ω', stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 2 ω' - 0⟫_ℝ | ℱ 1] ω +
            LSeq 1 * metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 1 ω - stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 1 ω) ^ 2 := by
      have hall : ∀ᵐ ω ∂P,
          P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 2 0 | ℱ 1] ω ≤
            stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 1 0 ω -
              (lam - LSeq 0 - γ * LSeq 1 * θ - lam * (γ * LSeq 1 * θ + LSeq 1)) *
                metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                  x₀ w₀ u₀ 1 ω -
                  stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                  x₀ w₀ u₀ 1 ω) ^ 2 -
              (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - (1 - lam) * (γ * LSeq 1 * θ + LSeq 1)) *
                metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                  x₀ w₀ u₀ 1 ω -
                  stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                  x₀ w₀ u₀ 1 ω) ^ 2 ∧
          P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 2 0 | ℱ 1] ω =
            lam * P[fun ω' ↦ metricNorm S (stochX S A B C B_ξ M γ lam (stochProdXi 1)
                (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω +
              ((1 - lam) / p) * (p * P[fun ω' ↦ metricNorm S (stochX S A B C B_ξ M γ lam
                  (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω +
                (1 - p) * metricNorm S (stochW S A B C B_ξ M γ lam (stochProdXi 1)
                  (stochProdDelta 1) x₀ w₀ u₀ 1 ω - 0) ^ 2) +
              P[fun ω' ↦ 2 * ⟪stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 2 ω', stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 2 ω' - 0⟫_ℝ | ℱ 1] ω +
              LSeq 1 * metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω - stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 ω) ^ 2 := by
        filter_upwards [h_ae, hw_cond, hadd_top, hadd_xw, hadd_uy, hsm_x2, hsm_w2] with
          ω ha hwc ht hxw huy hsx hsw
        refine ⟨ha, ?_⟩
        rw [hgam2_eq]
        change P[((fun ω' ↦ lam * metricNorm S (stochX S A B C B_ξ M γ lam (stochProdXi 1)
              (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2) +
            fun ω' ↦ ((1 - lam) / p) * metricNorm S (stochW S A B C B_ξ M γ lam (stochProdXi 1)
              (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2) +
            ((fun ω' ↦ 2 * ⟪stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 2 ω', stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 2 ω' - 0⟫_ℝ) +
            fun ω' ↦ LSeq 1 * metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1)
              (stochProdDelta 1) x₀ w₀ u₀ 1 ω' - stochXBar S A B C B_ξ M γ lam (stochProdXi 1)
              (stochProdDelta 1) x₀ w₀ u₀ 1 ω') ^ 2) | ℱ 1] ω = _
        rw [ht]
        dsimp only [Pi.add_apply]
        change P[(fun ω' ↦ lam * metricNorm S (stochX S A B C B_ξ M γ lam (stochProdXi 1)
              (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2) +
            fun ω' ↦ ((1 - lam) / p) * metricNorm S (stochW S A B C B_ξ M γ lam (stochProdXi 1)
              (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω +
            P[(fun ω' ↦ 2 * ⟪stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 2 ω', stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 2 ω' - 0⟫_ℝ) +
            fun ω' ↦ LSeq 1 * metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1)
              (stochProdDelta 1) x₀ w₀ u₀ 1 ω' - stochXBar S A B C B_ξ M γ lam (stochProdXi 1)
              (stochProdDelta 1) x₀ w₀ u₀ 1 ω') ^ 2 | ℱ 1] ω = _
        rw [hxw, huy]
        dsimp only [Pi.add_apply]
        have hsx' : P[lam • fun ω' ↦ metricNorm S (stochX S A B C B_ξ M γ lam (stochProdXi 1)
            (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω =
            lam * P[fun ω' ↦ metricNorm S (stochX S A B C B_ξ M γ lam (stochProdXi 1)
            (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω := hsx
        have hsw' : P[((1 - lam) / p) • fun ω' ↦ metricNorm S (stochW S A B C B_ξ M γ lam
            (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω =
            ((1 - lam) / p) * P[fun ω' ↦ metricNorm S (stochW S A B C B_ξ M γ lam (stochProdXi 1)
            (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω := hsw
        change (P[lam • fun ω' ↦ metricNorm S (stochX S A B C B_ξ M γ lam (stochProdXi 1)
            (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω +
          P[((1 - lam) / p) • fun ω' ↦ metricNorm S (stochW S A B C B_ξ M γ lam (stochProdXi 1)
            (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω) + (_ + _) = _
        rw [hsx', hsw', hwc, hself_yx1]
        ring
      by_contra hnone
      push Not at hnone
      have hzero_set : {ω : StochSampleSpace 1 | stochProdDelta 1 0 ω = false} ⊆
          {ω : StochSampleSpace 1 | ¬ (
            P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 2 0 | ℱ 1] ω ≤
              stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 1 0 ω -
                (lam - LSeq 0 - γ * LSeq 1 * θ - lam * (γ * LSeq 1 * θ + LSeq 1)) *
                  metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                    x₀ w₀ u₀ 1 ω -
                    stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                    x₀ w₀ u₀ 1 ω) ^ 2 -
                (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - (1 - lam) * (γ * LSeq 1 * θ + LSeq 1)) *
                  metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                    x₀ w₀ u₀ 1 ω -
                    stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                    x₀ w₀ u₀ 1 ω) ^ 2 ∧
            P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
                x₀ w₀ u₀ 2 0 | ℱ 1] ω =
              lam * P[fun ω' ↦ metricNorm S (stochX S A B C B_ξ M γ lam (stochProdXi 1)
                  (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω +
                ((1 - lam) / p) * (p * P[fun ω' ↦ metricNorm S (stochX S A B C B_ξ M γ lam
                    (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω' - 0) ^ 2 | ℱ 1] ω +
                  (1 - p) * metricNorm S (stochW S A B C B_ξ M γ lam (stochProdXi 1)
                    (stochProdDelta 1) x₀ w₀ u₀ 1 ω - 0) ^ 2) +
                P[fun ω' ↦ 2 * ⟪stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                  x₀ w₀ u₀ 2 ω', stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                  x₀ w₀ u₀ 2 ω' - 0⟫_ℝ | ℱ 1] ω +
                LSeq 1 * metricNorm S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                  x₀ w₀ u₀ 1 ω - stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
                  x₀ w₀ u₀ 1 ω) ^ 2)} :=
        fun ω hω hgood ↦ hnone ω hω hgood.1 hgood.2
      exact hpos.ne' (measure_mono_null hzero_set (ae_iff.mp hall))
    obtain ⟨ω, hδ0, hle_om, hgam_om⟩ := h_ae_false
    have hw1 : stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω = 1 := by
      rw [stochW_succ, stochW_zero, hδ0]
      rfl
    have hxb0 : stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 0 ω = 3 / 4 := by
      rw [stochXBar_zero]; norm_num [lam, x₀, w₀]
    have hxb1 : stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 1 ω = 3 / 4 := by
      rw [stochXBar_def, hx1 ω, hw1]; norm_num [lam]
    have hy1 : stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 1 ω = 0 := hy1_all ω
    rw [hgam_om, hself_x2, hself_u2] at hle_om
    dsimp only at hle_om
    rw [hconst_x2 ω, hconst_u2 ω, hδ0] at hle_om
    rw [stochLyapunov_def, Nat.sub_self, hx1 ω, hw1, hu1 ω, hY0 ω, hxb0, hxb1, hy1] at hle_om
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, zero_sub] at hle_om
    norm_num [S, lam, p, LSeq, θ, γ, β, h_in] at hle_om


/-! ### Counterexamples to Un-Repaired Theorem 4.2 -/

/-- Counterexample 1 to un-repaired Theorem 4.2 (`\label{linear2}` / `\label{R-linear}`, L928):
missing the `_S` subscript in `(1 - p - L_k) E‖x_{k+1} - x*‖^2 ≤ RHS` fails on `H = ℝ` when
`S = (1 / 10) • Id` (so `‖x‖_S^2 = (1 / 10) ‖x‖^2`), `A = 0`, `B x = x / 100`, `C = 0`,
`p = 1 / 4`, `λ = 3 / 4`, `L_0 = 1 / 100`, `α = 1 / 100`, `L = 2`, `ε_3 = 1`, `γ = 5 / 2`,
`M_k x = (99 / 2500) x`, `x₀ = 1`, `ω₀ = 1`, `u₀ = 0`, `x* = 0` at `k = 1`, where `c > 0`
and all repaired hypotheses hold, yet `(1 - p - L₀) E‖x₂ - x*‖^2 > E[Γ₁(x*)] / (1 + c / (2 L))`. -/
theorem counterexample_unrepaired_thm_4_2_norm :
    let qPMF : PMF (Fin 1) := PMF.pure 0
    let p : ℝ := 1 / 4
    let P := stochProdMeasure qPMF p (by norm_num) (by norm_num)
    let ℱ := stochProdFiltration 1
    let ℱ_half := stochProdHalfFiltration 1
    let S : ℝ →L[ℝ] ℝ := (1 / 10 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let A : ℝ → Set ℝ := fun _ ↦ {0}
    let B : ℝ → ℝ := fun x ↦ (1 / 100 : ℝ) * x
    let C : ℝ → ℝ := fun _ ↦ 0
    let B_ξ : Fin 1 → ℝ → ℝ := fun _ x ↦ (1 / 100 : ℝ) * x
    let θ : ℝ := 1 / 10
    let ρ : ℝ := 1 / 10
    let β : ℝ := 1 / 10
    let lam : ℝ := 1 - p
    let L₀ : ℝ := 1 / 100
    let α : ℝ := 1 / 100
    let L : ℝ := 2
    let ε₃ : ℝ := 1
    let γ : ℝ := min (Real.sqrt p / (2 * θ)) (min (p / β) (α / (L₀ * θ)))
    let M : ℕ → ℝ → ℝ := fun _ x ↦ (99 / 2500 : ℝ) * x
    let LSeq : ℕ → ℝ := fun _ ↦ L₀
    let x₀ : ℝ := 1
    let w₀ : ℝ := 1
    let u₀ : ℝ := 0
    let xStar : ℝ := 0
    let c : ℝ := min (γ * ρ / (1 + L₀ / (2 * L * ε₃)))
      (min (2 * L * (1 - p - L₀ - α - (1 - p) * (α + L₀)) / ((1 - p) * L₀ * (ε₃ + 1)))
        (L * p * (1 - Real.sqrt p - 4 * (L₀ + α)) /
          (2 * (1 - p) * (4 + p) + 2 * p * L₀ * (ε₃ + 1))))
    StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p
        (stochProdXi 1) (stochProdDelta 1) ∧
      IsStronglyMonotoneWrt S ρ (ofFun B) ∧
      xStar ∈ zeroSet (threeOpSum A B C) ∧
      L₀ + α < (1 - Real.sqrt p) / 4 ∧
      0 < c ∧
      (∫ ω, stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
          x₀ w₀ u₀ 1 xStar ω ∂P) / (1 + c / (2 * L)) ^ 1 <
        (1 - p - L₀) * ∫ ω, ‖stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
          x₀ w₀ u₀ 2 ω - xStar‖ ^ 2 ∂P := by
  intro qPMF p P ℱ ℱ_half S A B C B_ξ θ ρ β lam L₀ α L ε₃ γ M LSeq x₀ w₀ u₀ xStar c
  have h_in : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b ↦ by
    rw [RCLike.inner_apply, conj_trivial]; ring
  have hγ_eq : γ = 5 / 2 := by
    have hsqp : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [γ, p, θ, β, α, L₀]
    rw [hsqp]
    norm_num
  have hS : IsStronglyPositiveSelfAdjoint S := by
    refine isStronglyPositiveSelfAdjoint_iff.mpr ⟨fun x y ↦ ?_, 1 / 10, by norm_num, fun x ↦ ?_⟩
    · simp only [S, h_in]
      change ((1 / 10 : ℝ) * x) * y = x * ((1 / 10 : ℝ) * y)
      ring
    · simp only [S, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, h_in, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg x]
  have hinv : ∀ z : ℝ, metricInv S z = 10 * z := fun z ↦ by
    have hSinv := apply_metricInv_self hS z
    simp only [S, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul] at hSinv
    linarith
  have hmS_sq : ∀ z : ℝ, metricNorm S z ^ 2 = (1 / 10 : ℝ) * z ^ 2 := fun z ↦ by
    rw [hS.metricNorm_sq]
    simp only [S, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, h_in]
    ring
  have hmS_norm : ∀ z : ℝ, metricNorm S z = Real.sqrt (1 / 10) * |z| := fun z ↦ by
    rw [← Real.sqrt_sq (metricNorm_nonneg S z), hmS_sq z, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq_eq_abs]
  have hmInv_sq : ∀ z : ℝ, metricNorm (metricInv S) z ^ 2 = 10 * z ^ 2 := fun z ↦ by
    rw [hS.metricInv.metricNorm_sq, hinv z, h_in]
    ring
  have hmInv_norm : ∀ z : ℝ, metricNorm (metricInv S) z = Real.sqrt 10 * |z| := fun z ↦ by
    rw [← Real.sqrt_sq (metricNorm_nonneg (metricInv S) z), hmInv_sq z, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq_eq_abs]
  have hA_eq : A = ofFun (fun _ : ℝ ↦ (0 : ℝ)) := funext fun _ ↦ rfl
  have hA : IsMaximalMonotone A := by
    rw [hA_eq]
    exact isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const
  have hB_i : ∀ _ : Fin 1, IsMonotoneOperator (fun x : ℝ ↦ (1 / 100 : ℝ) * x) := fun _ x y ↦ by
    simp only [h_in]
    nlinarith [sq_nonneg (x - y)]
  have hB_lip : ∀ _ : Fin 1, IsMetricLipschitz S θ (fun x : ℝ ↦ (1 / 100 : ℝ) * x) := fun _ ↦
    isMetricLipschitz_iff.mpr ⟨by norm_num [θ], fun x y ↦ by
      rw [show (1 / 100 : ℝ) * x - (1 / 100 : ℝ) * y = (1 / 100 : ℝ) * (x - y) by ring,
        hmInv_norm, hmS_norm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
      have hrt : Real.sqrt 10 * (1 / 100 : ℝ) = θ * Real.sqrt (1 / 10 : ℝ) := by
        rw [show (1 / 10 : ℝ) = (1 / 10) ^ 2 * 10 by norm_num, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (by norm_num)]
        norm_num [θ]; ring
      rw [← mul_assoc, hrt, mul_assoc]⟩
  have hC : IsMetricCocoercive S β C :=
    isMetricCocoercive_iff.mpr ⟨by norm_num [β], fun _ _ ↦ by simp [C]⟩
  have hSol : (zeroSet (finiteSumThreeOp (N := 1) A (fun _ x ↦ (1 / 100 : ℝ) * x) C)).Nonempty :=
    ⟨0, by rw [mem_zeroSet_finiteSumThreeOp_iff]; simp [A, C]⟩
  have hLipK : ∀ k : ℕ, IsMetricLipschitz S (LSeq k) (fun x ↦ γ • M k x - S x) := fun _ ↦
    isMetricLipschitz_iff.mpr ⟨by norm_num [LSeq, L₀], fun x y ↦ by
      have hker : ∀ z : ℝ, γ • M 0 z - S z = -(1 / 1000 : ℝ) * z := fun z ↦ by
        rw [hγ_eq]; simp [M, S]; ring
      change metricNorm (metricInv S) ((γ • M 0 x - S x) - (γ • M 0 y - S y)) ≤ _
      rw [hker x, hker y, show -(1 / 1000 : ℝ) * x - -(1 / 1000 : ℝ) * y =
          -(1 / 1000 : ℝ) * (x - y) by ring,
        hmInv_norm, hmS_norm, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]
      have hrt : Real.sqrt 10 * (1 / 1000 : ℝ) = L₀ * Real.sqrt (1 / 10 : ℝ) := by
        rw [show (1 / 10 : ℝ) = (1 / 10) ^ 2 * 10 by norm_num, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (by norm_num)]
        norm_num [L₀]; ring
      dsimp only [LSeq]
      rw [← mul_assoc, hrt, mul_assoc]⟩
  let q : Fin 1 → ℝ := fun _ ↦ 1
  have hAssump_fin := StochAssumption4_1.of_finiteSum (H := ℝ) (N := 1) (S := S) (A := A)
    (B_i := fun _ x ↦ (1 / 100 : ℝ) * x) (C := C) (q := q) (M := M) (LSeq := LSeq)
    (θ := θ) (β := β) (γ := γ) (p := p) hS hA hB_i
    ⟨fun _ ↦ θ, hB_lip⟩ (fun _ ↦ zero_lt_one) (by simp [q]) (by norm_num [θ])
    (fun u v ↦ by
      simp only [discreteSamplingOracle_apply, q, inv_one, one_smul, Finset.sum_const,
        Finset.card_fin]
      have hb := (hB_lip 0).bound u v
      have hsq : metricNorm (metricInv S) ((1 / 100 : ℝ) * u - (1 / 100 : ℝ) * v) ^ 2 ≤
          (θ * metricNorm S (u - v)) ^ 2 :=
        pow_le_pow_left₀ (metricNorm_nonneg _ _) hb 2
      simpa only [mul_pow, one_mul] using hsq)
    hC hSol hLipK (fun _ ↦ by norm_num [LSeq, L₀]) (fun _ ↦ by norm_num [LSeq, L₀])
    (by rw [hγ_eq]; norm_num) (by norm_num [p]) (by norm_num [p])
  have hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p
      (stochProdXi 1) (stochProdDelta 1) :=
    stochAssumption4_1_pure0 (by norm_num [p]) (by norm_num [p]) hAssump_fin rfl
  have hB_str : IsStronglyMonotoneWrt S ρ (ofFun B) := by
    refine isStronglyMonotoneWrt_iff.mpr ⟨by norm_num [ρ], ?_⟩
    rintro x y _ _ rfl rfl
    rw [hmS_sq, h_in]
    dsimp only [B, ρ]
    nlinarith [sq_nonneg (x - y)]
  have hxStar : xStar ∈ zeroSet (threeOpSum A B C) := by
    rw [mem_zeroSet_threeOpSum_iff]
    simp [A, B, C, xStar]
  have hcond_lip : L₀ + α < (1 - Real.sqrt p) / 4 := by
    have hsqp : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [p, α, L₀]
    rw [hsqp]
    norm_num
  have hc_pos : 0 < c := by
    have hsqp : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [c]
    rw [hγ_eq]
    dsimp only [p, ρ, L₀, L, ε₃, α]
    rw [hsqp]
    norm_num
  refine ⟨hAssump, hB_str, hxStar, hcond_lip, hc_pos, ?_⟩
  have hxBar0 : ∀ ω, stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 0 ω = 1 := fun ω ↦ by
    rw [stochXBar_zero]
    dsimp only [lam, p, x₀, w₀]
    simp [smul_eq_mul]
  have hY0 : ∀ ω, stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 0 ω = 74 / 99 := fun ω ↦ by
    have hmem := stochY_inclusion hAssump lam x₀ w₀ u₀ 0 ω
    dsimp only [A] at hmem
    rw [Set.mem_singleton_iff, hxBar0 ω, stochW_zero, stochU_zero] at hmem
    set y0 := stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 0 ω
    dsimp only [M, B, C, w₀, u₀] at hmem
    simp only [smul_zero, add_zero] at hmem
    linarith
  have hx1 : ∀ ω, stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 1 ω = 107 / 132 := fun ω ↦ by
    rw [stochX_succ, hY0 ω, stochW_zero, hinv, hinv]
    dsimp only [B_ξ, w₀]
    rw [hγ_eq]
    simp only [smul_eq_mul]
    norm_num
  have hu1 : ∀ ω, stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 1 ω = 1 / 3960 := fun ω ↦ by
    rw [stochU_succ, hY0 ω, hxBar0 ω]
    dsimp only [M, S]
    rw [hγ_eq]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    norm_num
  have hw1 : ∀ ω, stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 1 ω = if stochProdDelta 1 0 ω then 107 / 132 else 1 := fun ω ↦ by
    rw [stochW_succ, hx1 ω, stochW_zero]
  have hxBar1 : ∀ ω, stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 1 ω = if stochProdDelta 1 0 ω then 107 / 132 else 151 / 176 := fun ω ↦ by
    rw [stochXBar_def, hx1 ω, hw1 ω]
    dsimp only [lam, p]
    by_cases hδ : stochProdDelta 1 0 ω
    · simp only [hδ, ↓reduceIte, smul_eq_mul]; norm_num
    · simp only [hδ, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]; norm_num
  have hY1 : ∀ ω, stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 1 ω =
      if stochProdDelta 1 0 ω then 11927 / 19602 else 95341 / 156816 := fun ω ↦ by
    have hmem := stochY_inclusion hAssump lam x₀ w₀ u₀ 1 ω
    dsimp only [A] at hmem
    rw [Set.mem_singleton_iff, hxBar1 ω, hw1 ω, hu1 ω] at hmem
    set y1 := stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω
    dsimp only [M, B, C] at hmem
    rw [hγ_eq] at hmem
    by_cases hδ : stochProdDelta 1 0 ω
    · simp only [hδ, ↓reduceIte, add_zero, smul_eq_mul] at hmem ⊢; linarith
    · simp only [hδ, Bool.false_eq_true, ↓reduceIte, add_zero, smul_eq_mul] at hmem ⊢; linarith
  have hx2 : ∀ ω, stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 2 ω =
      if stochProdDelta 1 0 ω then 34447 / 52272 else 147613 / 209088 := fun ω ↦ by
    rw [stochX_succ, hY1 ω, hw1 ω, hinv, hinv]
    dsimp only [B_ξ]
    rw [hγ_eq]
    by_cases hδ : stochProdDelta 1 0 ω
    · simp only [hδ, ↓reduceIte, smul_eq_mul]; norm_num
    · simp only [hδ, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]; norm_num
  have hgam1 : ∀ ω, stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 1 xStar ω =
      if stochProdDelta 1 0 ω then 144851 / 1254528 else 187871 / 1254528 :=
    fun ω ↦ by
      rw [stochLyapunov_succ, hx1 ω, hw1 ω, hu1 ω, hY0 ω, hxBar0 ω]
      dsimp only [xStar, lam, p, LSeq, L₀]
      rw [hmS_sq, hmS_sq, hmS_sq, h_in]
      by_cases hδ : stochProdDelta 1 0 ω
      · simp only [hδ, ↓reduceIte]; norm_num
      · simp only [hδ, Bool.false_eq_true, ↓reduceIte]; norm_num
  have hint_ite : ∀ (a b : ℝ),
      ∫ ω : StochSampleSpace 1, (if stochProdDelta 1 0 ω then a else b) ∂P =
        p * a + (1 - p) * b := fun a b ↦ by
    have hce := hAssump.bernoulli_condExp 0
      (stronglyMeasurable_const : StronglyMeasurable[ℱ_half 0] (fun _ ↦ a))
      (stronglyMeasurable_const : StronglyMeasurable[ℱ_half 0] (fun _ ↦ b))
      (integrable_const a) (integrable_const b)
    have hint_ce := integral_condExp
      (f := fun ω ↦ if stochProdDelta 1 0 ω then a else b) (μ := P)
      ((hAssump.half_le_filtration_succ 0).trans (ℱ.le 1))
    rw [← hint_ce, integral_congr_ae hce, integral_const, probReal_univ, one_smul]
  have hE_gam1 : ∫ ω, stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 1 xStar ω ∂P =
      p * (144851 / 1254528) + (1 - p) * (187871 / 1254528) := by
    have hfun : (fun ω ↦ stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
          x₀ w₀ u₀ 1 xStar ω) =
        fun ω ↦ if stochProdDelta 1 0 ω then (144851 / 1254528 : ℝ) else
          187871 / 1254528 :=
      funext hgam1
    rw [hfun]
    exact hint_ite _ _
  have hE_x2 : ∫ ω, ‖stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 2 ω - xStar‖ ^ 2 ∂P =
      p * (34447 / 52272 : ℝ) ^ 2 + (1 - p) * (147613 / 209088 : ℝ) ^ 2 := by
    have hfun : (fun ω ↦ ‖stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 2 ω - xStar‖ ^ 2) =
        fun ω ↦ if stochProdDelta 1 0 ω then (34447 / 52272 : ℝ) ^ 2 else
          (147613 / 209088 : ℝ) ^ 2 := by
      ext ω; rw [hx2 ω]; dsimp only [xStar]
      by_cases hδ : stochProdDelta 1 0 ω
      · simp [hδ]
      · simp [hδ]
    rw [hfun]
    exact hint_ite _ _
  have hE_gam1_le : ∫ ω, stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 1 xStar ω ∂P ≤ 1 / 6 := by
    rw [hE_gam1]
    dsimp only [p]
    norm_num
  have hE_gam1_nn : 0 ≤ ∫ ω, stochLyapunov S A B C B_ξ M LSeq γ lam p
      (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 xStar ω ∂P := by
    rw [hE_gam1]
    dsimp only [p]
    norm_num
  have hden : (1 : ℝ) ≤ 1 + c / (2 * L) := by
    have : 0 ≤ c / (2 * L) := div_nonneg hc_pos.le (by norm_num [L])
    linarith
  have hLHS_le : (∫ ω, stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 1 xStar ω ∂P) / (1 + c / (2 * L)) ^ 1 ≤ 1 / 6 := by
    rw [pow_one]
    exact (div_le_self hE_gam1_nn hden).trans hE_gam1_le
  have hRHS_val : (1 - p - L₀) * ∫ ω, ‖stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 2 ω - xStar‖ ^ 2 ∂P > 1 / 3 := by
    rw [hE_x2]
    norm_num [p, L₀]
  linarith

/-- Boundary degeneracy witness for un-repaired Theorem 4.2 (`\label{linear2}`, L924 & L931–936):
genuine probability-space realization on `(H = ℝ, StochSampleSpace 1)` showing:
1. at the upper boundary `L₀ + α = (1 - √p) / 4` (with `StochAssumption4_1`, `B` `1`-strongly
   monotone w.r.t. `S = Id`, `0 < L₀`, `0 < α`, `x₀ = 1`, `x* = 0`), the paper's constant `c`
   vanishes (`c = 0`), so `(1 + c / (2 L))⁻¹ = 1` and the RHS bound `(1 + c / (2 L))⁻¹` fails
   strict `R`-linear contraction `< 1` on nonzero iterates; and
2. at the lower boundary `α = 0`, `γ = min (√p / (2 θ)) (min (p / β) (α / (L₀ θ))) = 0`,
   breaking Assumption 4.1(v) (`γ > 0`) and making Algorithm 4.1 stall (`x_k = x₀ = 1` when
   `A = 0` and `M_k = Id`). -/
theorem counterexample_unrepaired_thm_4_2_rate :
    let qPMF : PMF (Fin 1) := PMF.pure 0
    let p : ℝ := 1 / 4
    let P := stochProdMeasure qPMF p (by norm_num) (by norm_num)
    let ℱ := stochProdFiltration 1
    let ℱ_half := stochProdHalfFiltration 1
    let S : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let A : ℝ → Set ℝ := fun _ ↦ {0}
    let B : ℝ → ℝ := fun x ↦ x
    let C : ℝ → ℝ := fun _ ↦ 0
    let B_ξ : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    let θ : ℝ := 1
    let ρ : ℝ := 1
    let β : ℝ := 1
    let lam : ℝ := 1 - p
    let L₀ : ℝ := 1 / 16
    let α : ℝ := 1 / 16
    let L : ℝ := 2
    let ε₃ : ℝ := 1
    let γ : ℝ := min (Real.sqrt p / (2 * θ)) (min (p / β) (α / (L₀ * θ)))
    let M : ℕ → ℝ → ℝ := fun _ x ↦ ((1 - L₀) / γ : ℝ) * x
    let LSeq : ℕ → ℝ := fun _ ↦ L₀
    let c_bdy : ℝ := min (γ * ρ / (1 + L₀ / (2 * L * ε₃)))
      (min (2 * L * (1 - p - L₀ - α - (1 - p) * (α + L₀)) / ((1 - p) * L₀ * (ε₃ + 1)))
        (L * p * (1 - Real.sqrt p - 4 * (L₀ + α)) /
          (2 * (1 - p) * (4 + p) + 2 * p * L₀ * (ε₃ + 1))))
    (StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p
        (stochProdXi 1) (stochProdDelta 1) ∧
      IsStronglyMonotoneWrt S ρ (ofFun B) ∧
      (0 : ℝ) ∈ zeroSet (threeOpSum A B C) ∧
      L₀ + α = (1 - Real.sqrt p) / 4 ∧
      c_bdy = 0 ∧
      1 / (1 + c_bdy / (2 * L)) = 1 ∧
      0 < ∫ ω, stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
          1 1 0 1 0 ω ∂P) ∧
    (let γ₀ : ℝ := min (Real.sqrt p / (2 * θ)) (min (p / β) ((0 : ℝ) / (L₀ * θ)));
      γ₀ = 0) := by
  intro qPMF p P ℱ ℱ_half S A B C B_ξ θ ρ β lam L₀ α L ε₃ γ M LSeq c_bdy
  have hsqp : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hγ_eq : γ = 1 / 4 := by
    dsimp only [γ, p, θ, β, α, L₀]
    rw [hsqp]
    norm_num
  have h_in : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b ↦ by
    rw [RCLike.inner_apply, conj_trivial]; ring
  have hA_eq : A = ofFun (fun _ : ℝ ↦ (0 : ℝ)) := funext fun _ ↦ rfl
  have hA : IsMaximalMonotone A := by
    rw [hA_eq]
    exact isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const
  have hB_i : ∀ _ : Fin 1, IsMonotoneOperator (fun x : ℝ ↦ x) := fun _ x y ↦ by
    simp only [h_in]
    nlinarith [sq_nonneg (x - y)]
  have hB_lip : ∀ _ : Fin 1, IsMetricLipschitz S θ (fun x : ℝ ↦ x) := fun _ ↦
    isMetricLipschitz_iff.mpr ⟨by norm_num [θ], fun x y ↦ by
      simp [S, θ, metricInv_id, metricNorm_id]⟩
  have hC : IsMetricCocoercive S β C :=
    isMetricCocoercive_iff.mpr ⟨by norm_num [β], fun _ _ ↦ by simp [C]⟩
  have hSol : (zeroSet (finiteSumThreeOp (N := 1) A (fun _ x ↦ x) C)).Nonempty :=
    ⟨0, by rw [mem_zeroSet_finiteSumThreeOp_iff]; simp [A, C]⟩
  have hLipK : ∀ k : ℕ, IsMetricLipschitz S (LSeq k) (fun x ↦ γ • M k x - S x) := fun _ ↦
    isMetricLipschitz_iff.mpr ⟨by norm_num [LSeq, L₀], fun x y ↦ by
      have hker : ∀ z : ℝ, γ • M 0 z - S z = -L₀ * z := fun z ↦ by
        simp only [M, S, smul_eq_mul, ContinuousLinearMap.id_apply]
        rw [hγ_eq]
        norm_num [L₀]
        ring
      change metricNorm (metricInv S) ((γ • M 0 x - S x) - (γ • M 0 y - S y)) ≤ _
      rw [hker x, hker y]
      simp only [S, LSeq, metricInv_id, metricNorm_id, Real.norm_eq_abs]
      rw [show -L₀ * x - -L₀ * y = -L₀ * (x - y) by ring, abs_mul, abs_neg,
        abs_of_pos (by norm_num [L₀] : 0 < L₀)]⟩
  let q : Fin 1 → ℝ := fun _ ↦ 1
  have hAssump_fin := StochAssumption4_1.of_finiteSum (H := ℝ) (N := 1) (S := S) (A := A)
    (B_i := fun _ x ↦ x) (C := C) (q := q) (M := M) (LSeq := LSeq)
    (θ := θ) (β := β) (γ := γ) (p := p) isStronglyPositiveSelfAdjoint_id hA hB_i
    ⟨fun _ ↦ 1, hB_lip⟩ (fun _ ↦ zero_lt_one) (by simp [q]) (by norm_num [θ])
    (fun u v ↦ by
      simp only [discreteSamplingOracle_apply, q, inv_one, one_smul, S, metricInv_id,
        metricNorm_id, θ, one_pow, one_mul, Finset.sum_const, Finset.card_fin, le_refl])
    hC hSol hLipK (fun _ ↦ by norm_num [LSeq, L₀]) (fun _ ↦ by norm_num [LSeq, L₀])
    (by rw [hγ_eq]; norm_num) (by norm_num [p]) (by norm_num [p])
  have hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p
      (stochProdXi 1) (stochProdDelta 1) :=
    stochAssumption4_1_pure0 (by norm_num [p]) (by norm_num [p]) hAssump_fin rfl
  have hB_str : IsStronglyMonotoneWrt S ρ (ofFun B) := by
    refine isStronglyMonotoneWrt_iff.mpr ⟨by norm_num [ρ], fun x y u v hu hv ↦ ?_⟩
    rw [mem_ofFun_iff] at hu hv
    rw [hu, hv, h_in, metricNorm_id, Real.norm_eq_abs, sq_abs]
    dsimp only [B, ρ]
    nlinarith [sq_nonneg (x - y)]
  have hx0 : (0 : ℝ) ∈ zeroSet (threeOpSum A B C) := by
    rw [mem_zeroSet_threeOpSum_iff]
    simp [A, B, C]
  have hbd : L₀ + α = (1 - Real.sqrt p) / 4 := by
    dsimp only [p, L₀, α]; rw [hsqp]; norm_num
  have hc0 : c_bdy = 0 := by
    dsimp only [c_bdy]
    rw [hγ_eq]
    dsimp only [p, ρ, L₀, L, ε₃, α]
    rw [hsqp]
    norm_num
  have hrate1 : 1 / (1 + c_bdy / (2 * L)) = 1 := by rw [hc0]; norm_num
  have hY0 : ∀ ω, stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      1 1 0 0 ω = 11 / 15 := fun ω ↦ by
    have hmem := stochY_inclusion hAssump lam 1 1 0 0 ω
    dsimp only [A] at hmem
    rw [Set.mem_singleton_iff, stochXBar_zero, stochW_zero, stochU_zero] at hmem
    set y0 := stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) 1 1 0 0 ω
    dsimp only [M, B, C, lam] at hmem
    rw [hγ_eq] at hmem
    simp only [smul_eq_mul, add_zero] at hmem
    linarith [show (1 - L₀) / (1 / 4 : ℝ) = 15 / 4 by norm_num [L₀]]
  have hx1 : ∀ ω, stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      1 1 0 1 ω = 4 / 5 := fun ω ↦ by
    rw [stochX_succ, hY0 ω, stochW_zero]
    dsimp only [B_ξ, S]
    rw [hγ_eq]
    simp [metricInv_id]
    norm_num
  have hw1 : ∀ ω, stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      1 1 0 1 ω = if stochProdDelta 1 0 ω then 4 / 5 else 1 := fun ω ↦ by
    rw [stochW_succ, hx1 ω, stochW_zero]
  have hu1 : ∀ ω, stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      1 1 0 1 ω = 1 / 60 := fun ω ↦ by
    rw [stochU_succ, hY0 ω, stochXBar_zero]
    dsimp only [M, S, lam, L₀]
    rw [hγ_eq]
    simp [smul_eq_mul]
    norm_num
  have hgam1_pt : ∀ ω, (1 / 4 : ℝ) ≤ stochLyapunov S A B C B_ξ M LSeq γ lam p
      (stochProdXi 1) (stochProdDelta 1) 1 1 0 1 0 ω := fun ω ↦ by
    rw [stochLyapunov_succ, hx1 ω, hw1 ω, hu1 ω, hY0 ω, stochXBar_zero]
    dsimp only [lam, p, LSeq, L₀]
    simp only [S, metricNorm_id, Real.norm_eq_abs, h_in, sub_zero, smul_eq_mul]
    by_cases hδ : stochProdDelta 1 0 ω
    · simp only [hδ, ↓reduceIte]; norm_num
    · simp only [hδ, Bool.false_eq_true, ↓reduceIte]; norm_num
  have hE_gam1_pos : 0 < ∫ ω, stochLyapunov S A B C B_ξ M LSeq γ lam p
      (stochProdXi 1) (stochProdDelta 1) 1 1 0 1 0 ω ∂P := by
    have hint := integrable_stochLyapunov hAssump lam 1 1 0 0 1
    have hmon := integral_mono (integrable_const (1 / 4 : ℝ)) hint hgam1_pt
    simp only [integral_const, probReal_univ, one_smul] at hmon
    exact lt_of_lt_of_le (by norm_num) hmon
  refine ⟨⟨hAssump, hB_str, hx0, hbd, hc0, hrate1, hE_gam1_pos⟩, ?_⟩
  dsimp only [p, θ, β, L₀]
  rw [hsqp]
  norm_num

end StochasticCounterexamples

end Papers.arxiv_2510_24489
