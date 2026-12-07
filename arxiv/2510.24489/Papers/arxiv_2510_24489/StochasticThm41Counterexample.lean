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
# Counterexample to Un-Repaired Theorem 4.1 (`\label{theorem2}`, eq. `\eqref{assumption3}`)

Provides a genuine-carrier counterexample on `(H = WithLp 2 (ℝ × ℝ), StochSampleSpace 1)`
showing that under the source paper's un-repaired step-size hypotheses `\eqref{assumption3}`,
the Lyapunov function `Γ_k(x*)` violates conditional supermartingale descent
`E_1[Γ_2(0)] ≤ Γ_1(0)` strictly with positive probability `1 - p = 1 / 2`.
-/

public section

namespace Papers.arxiv_2510_24489

open Bornology Filter Finset MeasureTheory ProbabilityTheory Set Topology
open MonotoneOperator VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal

section StochasticThm41Counterexample

private lemma measure_delta_false_pos_thm41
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

private lemma integrable_metricNorm_sq_ce_thm41 {Ω H : Type*} [NormedAddCommGroup H]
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

/-- Counterexample to un-repaired Theorem 4.1 (`\label{theorem2}`, eq. `\eqref{assumption3}`,
L875–905): even when **every** hypothesis of Theorem 4.1 holds — `StochAssumption4_1` with
`p = 1 / 2`, `0 ≤ λ ≤ 1` (`λ = 6 / 25`), `S = Id`, `0 ∈ zer(A + B + C)`, and the exact
paper step-size conditions `\eqref{assumption3}` with `ε = 1 / 100 > 0`
(`c₁_paper(k) ≥ 241 / 12500 ≥ 1 / 100` and `c₂_paper(k) = 791 / 50000 ≥ 1 / 100` for all
`k ≥ 1`) — the paper's Lyapunov descent claim `E_1[Γ_2(0)] ≤ᵐ[P] Γ_1(0)` (invoked at L905 from
Lemma 4.1 and `\eqref{assumption3}`) fails strictly (`E_1[Γ_2(0)] > Γ_1(0)`) with probability
`1 - p = 1 / 2` on `H = WithLp 2 (ℝ × ℝ)` with `A = N_K` (half-space), `B = (39 / 50) J`,
`C = 0`, `M_0 = Id`, and `M_{k+1} = Id - (1 / 10) J` (`L_0 = 0, L_{k+1} = 1 / 10`). -/
theorem counterexample_unrepaired_thm_4_1_lyapunov :
    let qPMF : PMF (Fin 1) := PMF.pure 0
    let p : ℝ := 1 / 2
    let P := stochProdMeasure qPMF p (by norm_num) (by norm_num)
    let ℱ := stochProdFiltration 1
    let ℱ_half := stochProdHalfFiltration 1
    let H₂ := WithLp 2 (ℝ × ℝ)
    let S : H₂ →L[ℝ] H₂ := ContinuousLinearMap.id ℝ H₂
    let v₁ : H₂ := WithLp.toLp 2 ((-893 / 6250 : ℝ), (-893 / 3125 : ℝ))
    let K : Set H₂ := {z : H₂ | ⟪z, v₁⟫_ℝ ≤ 0}
    let A : H₂ → Set H₂ := convexNormalCone K
    let θ : ℝ := 39 / 50
    let B : H₂ → H₂ := fun z ↦ WithLp.toLp 2 (-θ * z.ofLp.2, θ * z.ofLp.1)
    let C : H₂ → H₂ := fun _ ↦ 0
    let B_ξ : Fin 1 → H₂ → H₂ := fun _ ↦ B
    let M : ℕ → H₂ → H₂ := fun k z ↦
      if k = 0 then z else WithLp.toLp 2 (z.ofLp.1 + (1 / 10 : ℝ) * z.ofLp.2,
        z.ofLp.2 - (1 / 10 : ℝ) * z.ofLp.1)
    let LSeq : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1 / 10
    let β : ℝ := 1 / 1000
    let γ : ℝ := 1
    let lam : ℝ := 6 / 25
    let ε : ℝ := 1 / 100
    let x₀ : H₂ := WithLp.toLp 2 ((667522 / 229197 : ℝ), (652887 / 305596 : ℝ))
    let w₀ : H₂ := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
    let u₀ : H₂ := 0
    StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p
        (stochProdXi 1) (stochProdDelta 1) ∧
      0 ≤ lam ∧ lam ≤ 1 ∧ (0 : H₂) ∈ zeroSet (threeOpSum A B C) ∧
      0 < ε ∧ (∀ k : ℕ, 1 ≤ k →
        ε ≤ lam - LSeq (k - 1) - γ * LSeq k * θ - lam * (γ * LSeq k * θ + LSeq k) ∧
        ε ≤ 1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - (1 - lam) * (γ * LSeq k * θ + LSeq k)) ∧
      ¬ (P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 2 0 | ℱ 1] ≤ᵐ[P]
          stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 1 0) := by
  intro qPMF p P ℱ ℱ_half H₂ S v₁ K A θ B C B_ξ M LSeq β γ lam ε x₀ w₀ u₀
  have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
  have hK_closed : IsClosed K :=
    isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hK_conv : Convex ℝ K := fun x hx y hy a b ha hb _ ↦ by
    change ⟪a • x + b • y, v₁⟫_ℝ ≤ 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone hK_ne hK_closed hK_conv
  have h_fst_add : ∀ u v : H₂, (u + v).ofLp.1 = u.ofLp.1 + v.ofLp.1 := fun _ _ ↦ rfl
  have h_snd_add : ∀ u v : H₂, (u + v).ofLp.2 = u.ofLp.2 + v.ofLp.2 := fun _ _ ↦ rfl
  have h_fst_sub : ∀ u v : H₂, (u - v).ofLp.1 = u.ofLp.1 - v.ofLp.1 := fun _ _ ↦ rfl
  have h_snd_sub : ∀ u v : H₂, (u - v).ofLp.2 = u.ofLp.2 - v.ofLp.2 := fun _ _ ↦ rfl
  have h_fst_smul : ∀ (c : ℝ) (u : H₂), (c • u).ofLp.1 = c * u.ofLp.1 := fun _ _ ↦ rfl
  have h_snd_smul : ∀ (c : ℝ) (u : H₂), (c • u).ofLp.2 = c * u.ofLp.2 := fun _ _ ↦ rfl
  have h_fst_toLp : ∀ a b : ℝ, (WithLp.toLp 2 (a, b) : H₂).ofLp.1 = a := fun _ _ ↦ rfl
  have h_snd_toLp : ∀ a b : ℝ, (WithLp.toLp 2 (a, b) : H₂).ofLp.2 = b := fun _ _ ↦ rfl
  have h_in_lp : ∀ u v : H₂, ⟪u, v⟫_ℝ = u.ofLp.1 * v.ofLp.1 + u.ofLp.2 * v.ofLp.2 := fun u v ↦ by
    rw [WithLp.prod_inner_apply, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
    ring
  have h_norm_sq : ∀ u : H₂, ‖u‖ ^ 2 = u.ofLp.1 ^ 2 + u.ofLp.2 ^ 2 := fun u ↦ by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have hmS_sq : ∀ u : H₂, metricNorm S u ^ 2 = u.ofLp.1 ^ 2 + u.ofLp.2 ^ 2 := fun u ↦ by
    rw [metricNorm_id, h_norm_sq]
  have hmS_norm : ∀ u : H₂, metricNorm S u = ‖u‖ := fun u ↦ metricNorm_id u
  have hmInv_norm : ∀ u : H₂, metricNorm (metricInv S) u = ‖u‖ := fun u ↦ by
    rw [metricInv_id, metricNorm_id]
  have hB_in : ∀ u v : H₂, ⟪B u - B v, u - v⟫_ℝ = 0 := fun u v ↦ by
    rw [h_in_lp]
    simp only [B, h_fst_sub, h_snd_sub]
    rw [h_fst_toLp, h_snd_toLp, h_fst_toLp, h_snd_toLp]
    ring
  have hB_i : ∀ _ : Fin 1, IsMonotoneOperator B := fun _ u v ↦ by
    change 0 ≤ ⟪B u - B v, u - v⟫_ℝ
    rw [hB_in]
  have hB_lip : ∀ _ : Fin 1, IsMetricLipschitz S θ B := fun _ ↦
    isMetricLipschitz_iff.mpr ⟨by norm_num [θ], fun u v ↦ by
      rw [hmInv_norm, hmS_norm]
      have hsq : ‖B u - B v‖ ^ 2 = (θ * ‖u - v‖) ^ 2 := by
        rw [h_norm_sq (B u - B v)]
        conv_rhs => rw [mul_pow, h_norm_sq (u - v)]
        simp only [B, h_fst_sub, h_snd_sub]
        rw [h_fst_toLp, h_snd_toLp, h_fst_toLp, h_snd_toLp]
        ring
      have h1 : 0 ≤ ‖B u - B v‖ := norm_nonneg _
      have h2 : 0 ≤ θ * ‖u - v‖ := mul_nonneg (by norm_num [θ]) (norm_nonneg _)
      nlinarith⟩
  have hC : IsMetricCocoercive S β C :=
    isMetricCocoercive_iff.mpr ⟨by norm_num [β], fun _ _ ↦ by simp [C]⟩
  have h0_K : (0 : H₂) ∈ K := by simp [K]
  have h0_cone : ∀ x : H₂, (0 : H₂) ∈ A x ↔ x ∈ K := fun x ↦ by
    change (0 : H₂) ∈ convexNormalCone K x ↔ x ∈ K
    rw [convexNormalCone_def]
    simp
  have hB0 : B 0 = 0 := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [B]
  have hSol : (zeroSet (finiteSumThreeOp (N := 1) A (fun _ ↦ B) C)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_zeroSet_finiteSumThreeOp_iff]
    simp only [Finset.sum_const, Finset.card_fin, one_smul, hB0, C, add_zero, neg_zero]
    exact (h0_cone 0).mpr h0_K
  have hLipK : ∀ k : ℕ, IsMetricLipschitz S (LSeq k) (fun z ↦ γ • M k z - S z) := fun k ↦
    isMetricLipschitz_iff.mpr ⟨by rcases k with _ | k <;> norm_num [LSeq], fun u v ↦ by
      rcases k with _ | k
      · have hker : ∀ z : H₂, γ • M 0 z - S z = 0 := fun z ↦ by
          apply WithLp.ofLp_injective 2; simp [M, S, γ]
        change metricNorm (metricInv S) ((γ • M 0 u - S u) - (γ • M 0 v - S v)) ≤ _
        rw [hker u, hker v, sub_zero, metricNorm_zero]
        exact mul_nonneg (by norm_num [LSeq]) (metricNorm_nonneg _ _)
      · change metricNorm (metricInv S) ((γ • M (k + 1) u - S u) - (γ • M (k + 1) v - S v)) ≤ _
        rw [hmInv_norm, hmS_norm]
        have hsq : ‖(γ • M (k + 1) u - S u) - (γ • M (k + 1) v - S v)‖ ^ 2 =
            (LSeq (k + 1) * ‖u - v‖) ^ 2 := by
          rw [h_norm_sq ((γ • M (k + 1) u - S u) - (γ • M (k + 1) v - S v))]
          conv_rhs => rw [mul_pow, h_norm_sq (u - v)]
          simp only [M, S, LSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            ContinuousLinearMap.coe_id', id_eq, γ, one_smul, h_fst_sub, h_snd_sub]
          ring
        have h1 : 0 ≤ ‖(γ • M (k + 1) u - S u) - (γ • M (k + 1) v - S v)‖ := norm_nonneg _
        have h2 : 0 ≤ LSeq (k + 1) * ‖u - v‖ :=
          mul_nonneg (by norm_num [LSeq]) (norm_nonneg _)
        nlinarith⟩
  let q : Fin 1 → ℝ := fun _ ↦ 1
  have hAssump_fin := StochAssumption4_1.of_finiteSum (H := H₂) (N := 1) (S := S) (A := A)
    (B_i := fun _ ↦ B) (C := C) (q := q) (M := M) (LSeq := LSeq)
    (θ := θ) (β := β) (γ := γ) (p := p) isStronglyPositiveSelfAdjoint_id hA hB_i
    ⟨fun _ ↦ θ, hB_lip⟩ (fun _ ↦ zero_lt_one) (by simp [q]) (by norm_num [θ])
    (fun u v ↦ by
      simp only [discreteSamplingOracle_apply, q, inv_one, one_smul, Finset.sum_const,
        Finset.card_fin]
      have hb := (hB_lip 0).bound u v
      have hsq : metricNorm (metricInv S) (B u - B v) ^ 2 ≤ (θ * metricNorm S (u - v)) ^ 2 :=
        pow_le_pow_left₀ (metricNorm_nonneg _ _) hb 2
      simpa only [mul_pow, one_mul] using hsq)
    hC hSol hLipK (fun k ↦ by rcases k with _ | k <;> norm_num [LSeq])
    (fun k ↦ by rcases k with _ | k <;> norm_num [LSeq])
    (by norm_num [γ]) (by norm_num [p]) (by norm_num [p])
  have hqPMF_eq : qPMF = PMF.ofFintype (fun i : Fin 1 ↦ ENNReal.ofReal (q i))
      (by simp [q]) := by
    ext i; fin_cases i; simp [qPMF, q]
  have hBξ_eq : B_ξ = discreteSamplingOracle q (fun _ ↦ B) := by
    ext i z; simp [B_ξ, discreteSamplingOracle_apply, q]
  have hB_eq : (fun z : H₂ ↦ ∑ _ : Fin 1, B z) = B := by ext z; simp
  have hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p
      (stochProdXi 1) (stochProdDelta 1) := by
    dsimp only [P, ℱ, ℱ_half]
    rw [hqPMF_eq, ← hB_eq, hBξ_eq]
    exact hAssump_fin
  have h0_sol : (0 : H₂) ∈ zeroSet (threeOpSum A B C) := by
    rw [mem_zeroSet_threeOpSum_iff]
    simp only [hB0, C, add_zero, neg_zero]
    exact (h0_cone 0).mpr h0_K
  have hStep_paper : ∀ k : ℕ, 1 ≤ k →
      ε ≤ lam - LSeq (k - 1) - γ * LSeq k * θ - lam * (γ * LSeq k * θ + LSeq k) ∧
      ε ≤ 1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - (1 - lam) * (γ * LSeq k * θ + LSeq k) := by
    intro k hk
    rcases k with _ | _ | k
    · exact absurd hk (by omega)
    · norm_num [ε, lam, LSeq, γ, θ, β]
    · norm_num [ε, lam, LSeq, γ, θ, β]
  refine ⟨hAssump, by norm_num [lam], by norm_num [lam], h0_sol, by norm_num [ε], hStep_paper, ?_⟩
  intro h_ae
  set y₀_tgt : H₂ := WithLp.toLp 2 ((111465 / 76399 : ℝ), (-20418 / 76399 : ℝ))
  set x₁_tgt : H₂ := WithLp.toLp 2 ((594 / 475 : ℝ), (-297 / 475 : ℝ))
  have hxbar0_all : ∀ ω, stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 0 ω = WithLp.toLp 2 ((111465 / 76399 : ℝ), (1958661 / 3819950 : ℝ)) := fun ω ↦ by
    rw [stochXBar_zero]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (lam • x₀ + (1 - lam) • w₀).ofLp.1 = _
      simp only [h_fst_add, h_fst_smul, x₀, w₀]
      norm_num [lam]
    · change (lam • x₀ + (1 - lam) • w₀).ofLp.2 = _
      simp only [h_snd_add, h_snd_smul, x₀, w₀]
      norm_num [lam]
  have hY0_all : ∀ ω, stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 0 ω = y₀_tgt := fun ω ↦ by
    rw [stochY_def]
    refine ((eq_warpedResolvent_iff hAssump.mem_P hA hAssump.γ_pos (hAssump.L_lt_one 0)
      (hAssump.lipschitz_kernel 0) (y := y₀_tgt)).mpr ?_).symm
    have hz : M 0 (stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 0 ω) -
        (B (stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 0 ω) +
          C (stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 0 ω)) +
        γ⁻¹ • stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 0 ω -
        M 0 y₀_tgt = 0 := by
      rw [hxbar0_all ω, stochW_zero, stochU_zero]
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · simp only [M, B, C, w₀, u₀, γ, θ, ↓reduceIte, add_zero, smul_zero, h_fst_sub, y₀_tgt]
        norm_num
      · simp only [M, B, C, w₀, u₀, γ, θ, ↓reduceIte, add_zero, smul_zero, h_snd_sub, y₀_tgt]
        norm_num
    rw [hz, h0_cone]
    change ⟪y₀_tgt, v₁⟫_ℝ ≤ 0
    rw [h_in_lp]
    simp only [y₀_tgt, v₁]
    norm_num
  have hx1_all : ∀ ω, stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 1 ω = x₁_tgt := fun ω ↦ by
    rw [stochX_succ, hY0_all ω, stochW_zero]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (y₀_tgt - γ • metricInv S (B_ξ (stochProdXi 1 0 ω) y₀_tgt) +
        γ • metricInv S (B_ξ (stochProdXi 1 0 ω) w₀)).ofLp.1 = _
      simp only [B_ξ, B, w₀, γ, θ, S, metricInv_id, ContinuousLinearMap.coe_id', id_eq,
        h_fst_add, h_fst_sub, h_fst_smul, y₀_tgt, x₁_tgt]
      norm_num
    · change (y₀_tgt - γ • metricInv S (B_ξ (stochProdXi 1 0 ω) y₀_tgt) +
        γ • metricInv S (B_ξ (stochProdXi 1 0 ω) w₀)).ofLp.2 = _
      simp only [B_ξ, B, w₀, γ, θ, S, metricInv_id, ContinuousLinearMap.coe_id', id_eq,
        h_snd_add, h_snd_sub, h_snd_smul, y₀_tgt, x₁_tgt]
      norm_num
  have hu1_all : ∀ ω, stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 1 ω = 0 := fun ω ↦ by
    rw [stochU_succ, hY0_all ω, hxbar0_all ω]
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [M, S, γ]
  have hx1_in_v1 : ⟪x₁_tgt, v₁⟫_ℝ = 0 := by
    rw [h_in_lp]
    norm_num [x₁_tgt, v₁]
  have hv1_in_Ax1 : v₁ ∈ A x₁_tgt := by
    rw [show A = convexNormalCone K from rfl, convexNormalCone_def]
    refine ⟨by change ⟪x₁_tgt, v₁⟫_ℝ ≤ 0; linarith, fun z hz ↦ ?_⟩
    have hz_le : ⟪z, v₁⟫_ℝ ≤ 0 := hz
    change ⟪v₁, z - x₁_tgt⟫_ℝ ≤ 0
    rw [real_inner_comm, inner_sub_left, hx1_in_v1, sub_zero]
    exact hz_le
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
    ext ω; rw [stochLyapunov_succ]; ring
  have hx2_L2 : MemLp (fun ω ↦ stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 2 ω - 0) 2 P :=
    (memLp_stochX hAssump lam x₀ w₀ u₀ 2).sub (memLp_const 0)
  have hw2_L2 : MemLp (fun ω ↦ stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
      x₀ w₀ u₀ 2 ω - 0) 2 P :=
    (memLp_stochW hAssump lam x₀ w₀ u₀ 2).sub (memLp_const 0)
  have hint_x2 : Integrable (fun ω ↦ lam * metricNorm S (stochX S A B C B_ξ M γ lam
      (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0) ^ 2) P :=
    (integrable_metricNorm_sq_ce_thm41 S hx2_L2).const_mul lam
  have hint_w2 : Integrable (fun ω ↦ ((1 - lam) / p) * metricNorm S (stochW S A B C B_ξ M γ lam
      (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0) ^ 2) P :=
    (integrable_metricNorm_sq_ce_thm41 S hw2_L2).const_mul ((1 - lam) / p)
  have hint_u2 : Integrable (fun ω ↦ 2 * ⟪stochU S A B C B_ξ M γ lam (stochProdXi 1)
      (stochProdDelta 1) x₀ w₀ u₀ 2 ω,
      stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0⟫_ℝ) P :=
    ((memLp_stochU hAssump lam x₀ w₀ u₀ 2).integrable_inner hx2_L2).const_mul 2
  have hint_yx1 : Integrable (fun ω ↦ LSeq 1 * metricNorm S
      (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω -
        stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 1 ω) ^ 2) P :=
    (integrable_metricNorm_sq_ce_thm41 S ((memLp_stochY hAssump lam x₀ w₀ u₀ 1).sub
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
  have hx2_f1 : StronglyMeasurable[ℱ 1] (fun ω ↦ stochX S A B C B_ξ M γ lam
      (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0) := by
    have hsub : (fun ω ↦ stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
        x₀ w₀ u₀ 2 ω - 0) =
        fun ω ↦ stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω -
          γ • metricInv S (B (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 1 ω)) +
          γ • metricInv S (B (stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
            x₀ w₀ u₀ 1 ω)) - 0 := by
      ext ω; rw [stochX_succ]
    rw [hsub]
    have hy1 := stronglyAdapted_stochY hAssump lam x₀ w₀ u₀ 1
    have hw1 := stronglyAdapted_stochW hAssump lam x₀ w₀ u₀ 1
    have hBcont : Continuous B :=
      ((hB_lip 0).exists_lipschitzWith hAssump.mem_P).choose_spec.continuous
    exact ((hy1.sub (((metricInv S).continuous.comp hBcont).comp_stronglyMeasurable
        hy1 |>.const_smul γ)).add
      (((metricInv S).continuous.comp hBcont).comp_stronglyMeasurable
        hw1 |>.const_smul γ)).sub
      stronglyMeasurable_const
  have hm_x2sq : StronglyMeasurable[ℱ 1] (fun ω ↦ metricNorm S (stochX S A B C B_ξ M γ lam
      (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0) ^ 2) :=
    ((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable hx2_f1
  have hm_u2in : StronglyMeasurable[ℱ 1] (fun ω ↦ 2 * ⟪stochU S A B C B_ξ M γ lam
      (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω,
      stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω - 0⟫_ℝ) := by
    have hu2_f1 : StronglyMeasurable[ℱ 1] (stochU S A B C B_ξ M γ lam
        (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2) := by
      have hsub : stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 =
          fun ω ↦ (γ • M 1 (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 1 ω) - S (stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 1 ω)) -
            (γ • M 1 (stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 1 ω) - S (stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
              x₀ w₀ u₀ 1 ω)) := by
        ext ω; rw [stochU_succ]
      rw [hsub]
      have hKcont : Continuous (fun z : H₂ ↦ γ • M 1 z - S z) :=
        (hAssump.lipschitz_kernel 1).exists_lipschitzWith hAssump.mem_P |>.choose_spec.continuous
      exact (hKcont.comp_stronglyMeasurable (stronglyAdapted_stochY hAssump lam x₀ w₀ u₀ 1)).sub
        (hKcont.comp_stronglyMeasurable (stronglyAdapted_stochXBar hAssump lam x₀ w₀ u₀ 1))
    exact (StronglyMeasurable.inner hu2_f1 hx2_f1).const_mul 2
  have hself_yx1 := condExp_of_stronglyMeasurable (ℱ.le 1) hm_yx1 hint_yx1 (μ := P)
  have hself_x2 := condExp_of_stronglyMeasurable (ℱ.le 1) hm_x2sq
    (integrable_metricNorm_sq_ce_thm41 S hx2_L2) (μ := P)
  have hself_u2 := condExp_of_stronglyMeasurable (ℱ.le 1) hm_u2in hint_u2 (μ := P)
  have hpos : 0 < P {ω : StochSampleSpace 1 | stochProdDelta 1 0 ω = false} :=
    measure_delta_false_pos_thm41 hAssump (by norm_num [p]) 0
  have h_ae_false : ∃ ω : StochSampleSpace 1,
      stochProdDelta 1 0 ω = false ∧
      P[stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
          x₀ w₀ u₀ 2 0 | ℱ 1] ω ≤
        stochLyapunov S A B C B_ξ M LSeq γ lam p (stochProdXi 1) (stochProdDelta 1)
          x₀ w₀ u₀ 1 0 ω ∧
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
            x₀ w₀ u₀ 1 0 ω ∧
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
              x₀ w₀ u₀ 1 0 ω ∧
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
  have hw1 : stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω = w₀ := by
    rw [stochW_succ, stochW_zero, hδ0]
    rfl
  have hxb1 : stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω =
      lam • x₁_tgt + (1 - lam) • w₀ := by
    rw [stochXBar_def, hx1_all ω, hw1]
  have hy1 : stochY S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω =
      x₁_tgt := by
    rw [stochY_def]
    refine ((eq_warpedResolvent_iff hAssump.mem_P hA hAssump.γ_pos (hAssump.L_lt_one 1)
      (hAssump.lipschitz_kernel 1) (y := x₁_tgt)).mpr ?_).symm
    have hdiff : M 1 (stochXBar S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1)
          x₀ w₀ u₀ 1 ω) -
        (B (stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω) +
          C (stochW S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω)) +
        γ⁻¹ • stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 1 ω -
        M 1 x₁_tgt = v₁ := by
      rw [hxb1, hw1, hu1_all ω]
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · simp only [M, B, C, w₀, γ, θ, Nat.one_ne_zero, ↓reduceIte, add_zero, smul_zero,
          inv_one, h_fst_sub, h_fst_add, h_fst_smul, h_snd_add, h_snd_smul, x₁_tgt, v₁]
        norm_num [lam]
      · simp only [M, B, C, w₀, γ, θ, Nat.one_ne_zero, ↓reduceIte, add_zero, smul_zero,
          inv_one, h_snd_sub, h_snd_add, h_snd_smul, h_fst_add, h_fst_smul, x₁_tgt, v₁]
        norm_num [lam]
    rw [hdiff]
    exact hv1_in_Ax1
  have hx2 : stochX S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω =
      WithLp.toLp 2 ((18117 / 23750 : ℝ), (-19491 / 23750 : ℝ)) := by
    rw [stochX_succ, hy1, hw1]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp only [B_ξ, B, w₀, γ, θ, S, metricInv_id, ContinuousLinearMap.coe_id', id_eq,
        h_fst_add, h_fst_sub, h_fst_smul, x₁_tgt]
      norm_num
    · simp only [B_ξ, B, w₀, γ, θ, S, metricInv_id, ContinuousLinearMap.coe_id', id_eq,
        h_snd_add, h_snd_sub, h_snd_smul, x₁_tgt]
      norm_num
  have hu2 : stochU S A B C B_ξ M γ lam (stochProdXi 1) (stochProdDelta 1) x₀ w₀ u₀ 2 ω =
      WithLp.toLp 2 ((-297 / 6250 : ℝ), (-119 / 6250 : ℝ)) := by
    rw [stochU_succ, hy1, hxb1]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (γ • M 1 x₁_tgt - S x₁_tgt - (γ • M 1 (lam • x₁_tgt + (1 - lam) • w₀) -
        S (lam • x₁_tgt + (1 - lam) • w₀))).ofLp.1 = _
      simp only [M, S, γ, Nat.one_ne_zero, ↓reduceIte, one_smul, ContinuousLinearMap.coe_id',
        id_eq, h_fst_sub, h_fst_add, h_fst_smul, h_snd_add, h_snd_smul, x₁_tgt, w₀]
      norm_num [lam]
    · change (γ • M 1 x₁_tgt - S x₁_tgt - (γ • M 1 (lam • x₁_tgt + (1 - lam) • w₀) -
        S (lam • x₁_tgt + (1 - lam) • w₀))).ofLp.2 = _
      simp only [M, S, γ, Nat.one_ne_zero, ↓reduceIte, one_smul, ContinuousLinearMap.coe_id',
        id_eq, h_snd_sub, h_snd_add, h_snd_smul, h_fst_add, h_fst_smul, x₁_tgt, w₀]
      norm_num [lam]
  rw [hgam_om, hself_x2, hself_u2] at hle_om
  dsimp only at hle_om
  rw [stochLyapunov_def, Nat.sub_self, hx1_all ω, hw1, hu1_all ω, hY0_all ω, hxbar0_all ω,
    hy1, hxb1, hx2, hu2] at hle_om
  simp only [sub_zero, LSeq, ↓reduceIte, Nat.one_ne_zero] at hle_om
  rw [hmS_sq, hmS_sq, hmS_sq, hmS_sq, hmS_sq, h_in_lp, h_in_lp] at hle_om
  simp only [h_fst_sub, h_snd_sub, h_fst_add, h_snd_add, h_fst_smul, h_snd_smul,
    x₁_tgt, w₀, y₀_tgt] at hle_om
  norm_num [lam, p] at hle_om

end StochasticThm41Counterexample

end Papers.arxiv_2510_24489
