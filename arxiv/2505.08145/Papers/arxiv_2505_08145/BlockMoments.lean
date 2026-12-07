module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Carlo
   Fischione, "A Generalized Hierarchical Federated Learning Framework with Theoretical
   Guarantees", arXiv:2505.08145 (v2), https://arxiv.org/abs/2505.08145v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2505_08145.LoopMartingale

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional Mean Blocks, Drift Aggregation, and Inner-Product Identities for QMLHFL

This module defines the conditional-mean increment `meanBlock` and aggregated conditional drift
`driftAgg`, establishes `L^2` closure, orthogonal second-moment splitting, step-wise martingale
orthogonality at device and server layers, the exact inner-product conditional expectation identity
for all layers `k < N`, and Jensen/Cauchy-Schwarz squared-norm bounds for `arXiv:2505.08145v2`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.meanBlock`, `meanBlock_def`, `driftAgg`, `driftAgg_def`,
  `memLp_meanBlock_comp`, `memLp_driftAgg_comp`: conditional-mean increment and aggregated drift
  with `L^2` closure.
* `Papers.arxiv_2505_08145.integral_prod_norm_blockStep_sub_sq_eq`, `horth_aggStep`,
  `horth_localStep`, `integral_prod_inner_blockStep_sub_eq`: orthogonal variance decomposition,
  inter-layer conditional orthogonality, and exact inner-product identity across all layers `k < N`.
* `Papers.arxiv_2505_08145.meanBlock_eq`, `norm_meanBlock_sq_le`, `norm_driftAgg_sq_le`: exact
  expected gradient-sum identity and Jensen/Cauchy-Schwarz squared-norm bounds.

## Source correspondence

* Appendix A (`Proof of Theorem 1`, `QMLHFL_Revised2.tex:912–937`):
  `meanBlock_eq`, `integral_prod_inner_blockStep_sub_eq`, `norm_meanBlock_sq_le`,
  `norm_driftAgg_sq_le`.
-/

public section

namespace Papers.arxiv_2505_08145

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace

universe u v

/-! ### Algebraic Summation Primitives and Conditional Mean Blocks -/

section BlockMoments

noncomputable section

/-- Weighted Cauchy-Schwarz inequality `(∑ a_i)^2 ≤ (∑ w_i) * ∑ a_i^2 / w_i` for `w_i > 0`. -/
theorem sq_sum_le_sum_mul_sum_div_pos {ι : Type*} (S : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) : (∑ i ∈ S, a i) ^ 2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, a i ^ 2 / w i := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i ↦ Real.sqrt (w i))
    (fun i ↦ a i / Real.sqrt (w i))
  have h1 : (∑ i ∈ S, Real.sqrt (w i) * (a i / Real.sqrt (w i))) = ∑ i ∈ S, a i :=
    Finset.sum_congr rfl fun i hi ↦ mul_div_cancel₀ (a i) (Real.sqrt_pos.mpr (hw i hi)).ne'
  have h2 : (∑ i ∈ S, Real.sqrt (w i) ^ 2) = ∑ i ∈ S, w i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw i hi).le
  have h3 : (∑ i ∈ S, (a i / Real.sqrt (w i)) ^ 2) = ∑ i ∈ S, a i ^ 2 / w i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [div_pow, Real.sq_sqrt (hw i hi).le]
  rwa [h1, h2, h3] at hcs

/-- Norm-squared Cauchy-Schwarz bound `‖∑ s : Fin m, f s‖ ^ 2 ≤ m * ∑ s : Fin m, ‖f s‖ ^ 2`. -/
theorem norm_sum_fin_sq_le {m : ℕ} {E : Type*} [SeminormedAddCommGroup E] (f : Fin m → E) :
    ‖∑ s : Fin m, f s‖ ^ 2 ≤ (m : ℝ) * ∑ s : Fin m, ‖f s‖ ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ ↦ (1 : ℝ)) (fun s ↦ ‖f s‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ f) 2).trans hcs

/-- The device-count weights `(H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)` over children of `u`
sum to `1`. -/
theorem sum_children_deviceCount_div {N : ℕ} (H : Hierarchy.{u} N) (k : Fin N) (u : H.Node k.succ) :
    (∑ v ∈ H.children k u, (H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) = 1 := by
  rw [← Finset.sum_div, ← Nat.cast_sum, ← H.deviceCount_succ_eq_sum_children k u,
    div_self (H.cast_deviceCount_ne_zero u)]

variable {N d : ℕ} (H : Hierarchy.{u} N) (τ : Fin N → ℕ) (μ : ℝ)
  {R_g : Type u} [MeasurableSpace R_g] {R_q : Fin N → Type u} [∀ n, MeasurableSpace (R_q n)]
  (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
  (Q : ∀ n : Fin N, R_q n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))

/-- Pointwise conditional mean increment `E[blockStep ω x₀ - x₀]` of `m ≤ τ k` steps at layer `k`
and node `u`. -/
def meanBlock (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ)
    (hm : m ≤ τ ⟨k, hk⟩) (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ ω, (blockStep H τ μ g_loc Q k hk u m hm ω x₀ - x₀) ∂(blockNoiseMeasure H τ μ_g μ_q k hk)

theorem meanBlock_def (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ)
    (hm : m ≤ τ ⟨k, hk⟩) (x₀ : EuclideanSpace ℝ (Fin d)) :
    meanBlock H τ μ g_loc Q μ_g μ_q k hk u m hm x₀ =
      ∫ ω, (blockStep H τ μ g_loc Q k hk u m hm ω x₀ - x₀)
        ∂(blockNoiseMeasure H τ μ_g μ_q k hk) := (rfl)

/-- Conditional aggregated drift vector of one `aggStep` at layer `k` and server `u`. -/
def driftAgg (k : Fin N) (u : H.Node k.succ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ v ∈ H.children k u,
    ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) •
      meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl w

theorem driftAgg_def (k : Fin N) (u : H.Node k.succ) (w : EuclideanSpace ℝ (Fin d)) :
    driftAgg H τ μ g_loc Q μ_g μ_q k u w =
      ∑ v ∈ H.children k u,
        ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) •
          meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl w := (rfl)

section MomentAssumptions

variable [IsProbabilityMeasure μ_g] [∀ n, IsProbabilityMeasure (μ_q n)]
  {L σ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q : Fin N → ℝ}
  (hF : TauCeti.HasLipschitzGrad L F gradF)
  (hg_meas : ∀ i, StronglyMeasurable (Function.uncurry (g_loc i)))
  (hg_mem : ∀ i w, MemLp (g_loc i w) 2 μ_g)
  (hg_var : ∀ i w, ∫ r, ‖g_loc i w r - gradF w‖ ^ 2 ∂μ_g ≤ σ ^ 2)
  (hQ_meas : ∀ n, StronglyMeasurable (Function.uncurry (Q n)))
  (hQ_comp : ∀ n, Optimization.IsUnbiasedCompressor (Q n) (μ_q n) (q n))

include hF hg_meas hg_mem hg_var hQ_meas hQ_comp

/-- `L^2` closure for `ω₀ ↦ meanBlock ... (x ω₀)` whenever `x ∈ L^2(P₀)`. -/
theorem memLp_meanBlock_comp {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
    (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩) {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    MemLp (fun ω₀ ↦ meanBlock H τ μ g_loc Q μ_g μ_q k hk u m hm (x ω₀)) 2 P₀ :=
  memLp_cond_mean ((memLp_blockStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k hk u
    m hm hx).sub (hx.comp_fst _))

/-- Exact orthogonal second-moment decomposition `E[‖Δ‖^2] = E[‖mΔ‖^2] + E[‖Δ - mΔ‖^2]` for
`blockStep`. -/
theorem integral_prod_norm_blockStep_sub_sq_eq {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
    (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩) {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
        ‖blockStep H τ μ g_loc Q k hk u m hm p.2 (x p.1) - x p.1‖ ^ 2
      ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) =
      ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
        ‖meanBlock H τ μ g_loc Q μ_g μ_q k hk u m hm (x p.1)‖ ^ 2
        ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) +
      ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
        ‖(blockStep H τ μ g_loc Q k hk u m hm p.2 (x p.1) - x p.1) -
          meanBlock H τ μ g_loc Q μ_g μ_q k hk u m hm (x p.1)‖ ^ 2
        ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) := by
  have hmem := (memLp_blockStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k hk u m hm
    hx).sub (hx.comp_fst _)
  simpa only [Pi.sub_apply, sub_zero, meanBlock_def] using
    integral_prod_norm_sub_sq_eq_add_var hmem (memLp_const (0 : EuclideanSpace ℝ (Fin d)))

/-- `L^2` closure for `ω₀ ↦ driftAgg ... (x ω₀)` whenever `x ∈ L^2(P₀)`. -/
theorem memLp_driftAgg_comp {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (k : Fin N) (u : H.Node k.succ)
    {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    MemLp (fun ω₀ ↦ driftAgg H τ μ g_loc Q μ_g μ_q k u (x ω₀)) 2 P₀ := by
  refine memLp_finsetSum (H.children k u) fun v _ ↦ ?_
  simpa only [Pi.smul_def] using
    (memLp_meanBlock_comp H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k.val
      k.isLt v (τ k) le_rfl hx).const_smul ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ))

/-- Conditional orthogonality of `aggStep - y - driftAgg y` against any `P₁`-`L^2` vector `w`. -/
theorem horth_aggStep (k : Fin N) (u : H.Node k.succ) {Ω₁ : Type*} [MeasurableSpace Ω₁]
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] {w y : Ω₁ → EuclideanSpace ℝ (Fin d)}
    (hw : MemLp w 2 P₁) (hy : MemLp y 2 P₁) :
    ∫ q : Ω₁ × StepNoise H τ R_g R_q k,
        ⟪w q.1, (aggStep H τ μ g_loc Q k u q.2 (y q.1) - y q.1) -
          driftAgg H τ μ g_loc Q μ_g μ_q k u (y q.1)⟫_ℝ
      ∂(P₁.prod (stepNoiseMeasure H τ μ_g μ_q k)) = 0 := by
  let P_c := Measure.pi fun _ : H.Node k.castSucc ↦ blockNoiseMeasure H τ μ_g μ_q k.val k.isLt
  let P_q := Measure.pi fun _ : H.Node k.castSucc ↦ μ_q k
  let wt : H.Node k.castSucc → ℝ := fun v ↦ (H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)
  let Vv (v : H.Node k.castSucc)
      (q : Ω₁ × (H.Node k.castSucc → BlockNoise H τ R_g R_q k.val k.isLt)) :=
    nodeBlock H τ μ g_loc Q k.val k.isLt v (q.2 v) (y q.1) - y q.1
  have hVv : ∀ v ∈ H.children k u, MemLp (Vv v) 2 (P₁.prod P_c) := fun v _ ↦
    ((memLp_nodeBlock H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k.val k.isLt v
      hy).comp_measurePreserving (mp_prod_pi_eval P₁ (fun _ : H.Node k.castSucc ↦
        blockNoiseMeasure H τ μ_g μ_q k.val k.isLt) v)).sub (hy.comp_fst P_c)
  let qErr (p : (Ω₁ × (H.Node k.castSucc → BlockNoise H τ R_g R_q k.val k.isLt)) ×
      (H.Node k.castSucc → R_q k)) :=
    ∑ v ∈ H.children k u, wt v • (Q k (p.2 v) (Vv v p.1) - Vv v p.1)
  let cErr (q : Ω₁ × (H.Node k.castSucc → BlockNoise H τ R_g R_q k.val k.isLt)) :=
    ∑ v ∈ H.children k u,
      wt v • (Vv v q - meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y q.1))
  have hqErr : MemLp qErr 2 ((P₁.prod P_c).prod P_q) :=
    IsUnbiasedCompressor.memLp_prod_pi_sum_smul_sub (hQ_comp k) (hQ_meas k) (H.children k u) wt hVv
  have hcErr : MemLp cErr 2 (P₁.prod P_c) := memLp_finsetSum (H.children k u) fun v hv ↦
    ((hVv v hv).sub ((memLp_meanBlock_comp H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas
      hQ_comp k.val k.isLt v (τ k) le_rfl hy).comp_fst P_c)).const_smul (wt v)
  have hmem_rhs : MemLp (fun p : (Ω₁ × (H.Node k.castSucc → BlockNoise H τ R_g R_q k.val k.isLt)) ×
      (H.Node k.castSucc → R_q k) ↦ qErr p + cErr p.1) 2 ((P₁.prod P_c).prod P_q) :=
    hqErr.add (hcErr.comp_fst P_q)
  have hmp := mp_prod_stepNoiseEquiv H τ P₁ μ_g μ_q k
  have hpt : ∀ q : Ω₁ × StepNoise H τ R_g R_q k,
      (aggStep H τ μ g_loc Q k u q.2 (y q.1) - y q.1) -
          driftAgg H τ μ g_loc Q μ_g μ_q k u (y q.1) =
        qErr ((q.1, (stepNoiseEquiv H τ R_g R_q k q.2).1), (stepNoiseEquiv H τ R_g R_q k q.2).2) +
          cErr (q.1, (stepNoiseEquiv H τ R_g R_q k q.2).1) := fun q ↦ by
    rw [aggStep_apply, add_sub_cancel_left]
    dsimp only [qErr, cErr, driftAgg, Vv, wt]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [← smul_sub, ← smul_add]; congr 1; abel
  simp_rw [hpt]
  have hint_tot : Integrable (fun p : (Ω₁ ×
      (H.Node k.castSucc → BlockNoise H τ R_g R_q k.val k.isLt)) × (H.Node k.castSucc → R_q k) ↦
      ⟪w p.1.1, qErr p + cErr p.1⟫_ℝ) ((P₁.prod P_c).prod P_q) :=
    integrable_inner_two ((hw.comp_fst P_c).comp_fst P_q) hmem_rhs
  rw [mp_integral_comp hmp hint_tot.aestronglyMeasurable]
  simp_rw [inner_add_right]
  have hint1 : Integrable (fun p ↦ ⟪w p.1.1, qErr p⟫_ℝ) ((P₁.prod P_c).prod P_q) :=
    integrable_inner_two ((hw.comp_fst P_c).comp_fst P_q) hqErr
  have hint2 : Integrable (fun p ↦ ⟪w p.1.1, cErr p.1⟫_ℝ) ((P₁.prod P_c).prod P_q) :=
    integrable_inner_two ((hw.comp_fst P_c).comp_fst P_q) (hcErr.comp_fst P_q)
  rw [integral_add hint1 hint2,
    IsUnbiasedCompressor.integral_prod_pi_inner_sum_smul_sub_eq_zero (hQ_comp k) (hQ_meas k)
      (H.children k u) wt (hw.comp_fst P_c) hVv, zero_add,
    integral_fun_fst (fun q ↦ ⟪w q.1, cErr q⟫_ℝ), probReal_univ, one_smul]
  have hcex : ∀ q, ⟪w q.1, cErr q⟫_ℝ = ∑ v ∈ H.children k u, wt v *
      ⟪w q.1, Vv v q - meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y q.1)⟫_ℝ :=
    fun q ↦ by
      dsimp only [cErr]; rw [inner_sum]
      exact Finset.sum_congr rfl fun v _ ↦ inner_smul_right _ _ _
  simp_rw [hcex]
  have hint_c : ∀ v ∈ H.children k u,
      Integrable (fun q : Ω₁ × (H.Node k.castSucc → BlockNoise H τ R_g R_q k.val k.isLt) ↦
        wt v * ⟪w q.1, Vv v q - meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl
          (y q.1)⟫_ℝ) (P₁.prod P_c) := fun v hv ↦
    (integrable_inner_two (hw.comp_fst P_c) ((hVv v hv).sub
      ((memLp_meanBlock_comp H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
        k.val k.isLt v (τ k) le_rfl hy).comp_fst P_c))).const_mul (wt v)
  rw [integral_finsetSum (H.children k u) hint_c]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [integral_const_mul]
  have hsub_mem : MemLp (fun q : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt ↦
      blockStep H τ μ g_loc Q k.val k.isLt v (τ k) le_rfl q.2 (y q.1) - y q.1) 2
      (P₁.prod (blockNoiseMeasure H τ μ_g μ_q k.val k.isLt)) :=
    (memLp_blockStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k.val k.isLt v (τ k)
      le_rfl hy).sub (hy.comp_fst _)
  have hint_v : Integrable (fun q : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt ↦
      ⟪w q.1, (nodeBlock H τ μ g_loc Q k.val k.isLt v q.2 (y q.1) - y q.1) -
        meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y q.1)⟫_ℝ)
      (P₁.prod (blockNoiseMeasure H τ μ_g μ_q k.val k.isLt)) := by
    simp_rw [← blockStep_top]
    exact integrable_inner_two (hw.comp_fst _)
      (hsub_mem.sub ((memLp_cond_mean hsub_mem).comp_fst _))
  rw [mp_integral_comp (mp_prod_pi_eval P₁ (fun _ : H.Node k.castSucc ↦
    blockNoiseMeasure H τ μ_g μ_q k.val k.isLt) v) hint_v.aestronglyMeasurable]
  simp_rw [← blockStep_top, meanBlock_def]
  rw [integral_prod_inner_sub_cond_mean_eq_zero hsub_mem hw, mul_zero]

omit [∀ n, IsProbabilityMeasure (μ_q n)] hQ_meas hQ_comp in
/-- Conditional orthogonality of `localStep - y - (-μ) • gradF y` against any `P₁`-`L^2` vector
`w`. -/
theorem horth_localStep (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w)
    (i : H.Node 0) {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    {w y : Ω₁ → EuclideanSpace ℝ (Fin d)} (hw : MemLp w 2 P₁) (hy : MemLp y 2 P₁) :
    ∫ q : Ω₁ × R_g,
        ⟪w q.1, (localStep H μ g_loc i q.2 (y q.1) - y q.1) - (-μ • gradF (y q.1))⟫_ℝ
      ∂(P₁.prod μ_g) = 0 := by
  have hg_mem' := memLp_prod_g_loc H g_loc hF i (hg_meas i) (hg_mem i) (hg_var i) hy
  have hsub : MemLp (fun q : Ω₁ × R_g ↦
      (localStep H μ g_loc i q.2 (y q.1) - y q.1) - (-μ • gradF (y q.1))) 2 (P₁.prod μ_g) := by
    have heq : (fun q : Ω₁ × R_g ↦
        (localStep H μ g_loc i q.2 (y q.1) - y q.1) - (-μ • gradF (y q.1))) =
        fun q ↦ (-μ) • (g_loc i (y q.1) q.2 - gradF (y q.1)) := by
      funext q; rw [localStep_apply]; module
    rw [heq]; exact (hg_mem'.sub ((memLp_grad_comp hF hy).comp_fst μ_g)).const_smul (-μ)
  rw [integral_prod _ (integrable_inner_two (hw.comp_fst μ_g) hsub)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ω₁ ↦ ?_)
  have heq : ∀ r : R_g,
      ⟪w ω₁, (localStep H μ g_loc i r (y ω₁) - y ω₁) - (-μ • gradF (y ω₁))⟫_ℝ =
        (-μ) * ⟪w ω₁, g_loc i (y ω₁) r - gradF (y ω₁)⟫_ℝ := fun r ↦ by
    rw [localStep_apply, ← inner_smul_right]; congr 1; module
  simp_rw [heq]
  have hg_diff : Integrable (fun r : R_g ↦ g_loc i (y ω₁) r - gradF (y ω₁)) μ_g :=
    ((hg_mem i (y ω₁)).integrable one_le_two).sub (integrable_const _)
  rw [integral_const_mul, integral_inner hg_diff (w ω₁),
    integral_sub (f := g_loc i (y ω₁)) (g := fun _ ↦ gradF (y ω₁))
      ((hg_mem i (y ω₁)).integrable one_le_two) (integrable_const _),
    hg_unbiased i (y ω₁), integral_const, probReal_univ, one_smul, sub_self, inner_zero_right,
    mul_zero]
  rfl

private theorem integral_prod_inner_blockStep_sub_eq_max
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
      {Ω₀ : Type (max u v)} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      {x z : Ω₀ → EuclideanSpace ℝ (Fin d)}, MemLp x 2 P₀ → MemLp z 2 P₀ →
      ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
          ⟪z p.1, blockStep H τ μ g_loc Q k hk u m hm p.2 (x p.1) - x p.1⟫_ℝ
        ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) =
        -(μ / (H.deviceCount u : ℝ)) * ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
          ⟪z p.1, blockGradVec H τ μ g_loc Q gradF k hk u m hm p.2 (x p.1)⟫_ℝ
          ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk))
  | 0, h0, i, m, hm, Ω₀, _, P₀, _, x, z, hx, hz => by
    let i₀ : H.Node 0 := i
    change ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
        ⟪z p.1, blockStep H τ μ g_loc Q 0 h0 i₀ m hm p.2 (x p.1) - x p.1⟫_ℝ
      ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q 0 h0)) =
      -(μ / (H.deviceCount i₀ : ℝ)) * ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
        ⟪z p.1, blockGradVec H τ μ g_loc Q gradF 0 h0 i₀ m hm p.2 (x p.1)⟫_ℝ
        ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q 0 h0))
    have hmp := (MeasurePreserving.id P₀).prod
      (measurePreserving_blockNoiseZeroEquiv H τ μ_g μ_q h0)
    have hstep : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
        [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)}, MemLp y 2 P₁ →
        MemLp (fun q : Ω₁ × R_g ↦ localStep H μ g_loc i₀ q.2 (y q.1)) 2 (P₁.prod μ_g) := by
      intro _ _ P₁ _ y hy; simp only [localStep_apply]
      exact (hy.comp_fst μ_g).sub
        ((memLp_prod_g_loc H g_loc hF i₀ (hg_meas i₀) (hg_mem i₀) (hg_var i₀) hy).const_smul μ)
    have hdrift : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
        [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)}, MemLp y 2 P₁ →
        MemLp (fun ω₁ ↦ (-μ) • gradF (y ω₁)) 2 P₁ := by
      intro _ _ _ _ _ hy; exact (memLp_grad_comp hF hy).const_smul (-μ)
    have hlhs_mem := (memLp_prod_loopIntermediate μ_g (localStep H μ g_loc i₀) hstep m hm P₀
      hx).sub (hx.comp_fst _)
    have h1 := mp_integral_comp hmp
      (integrable_inner_two (hz.comp_fst _) hlhs_mem).aestronglyMeasurable
    have hloop := integral_prod_inner_loopIntermediate_sub_eq μ_g (localStep H μ g_loc i₀)
      (fun w ↦ (-μ) • gradF w) hstep hdrift
      (by intro _ _ P₁ _ _ _ hw hy
          exact horth_localStep H μ g_loc μ_g hF hg_meas hg_mem hg_var hg_unbiased i₀ P₁ hw hy)
      m hm P₀ hx hz
    have h2 : ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
          ⟪z p.1, blockStep H τ μ g_loc Q 0 h0 i₀ m hm p.2 (x p.1) - x p.1⟫_ℝ
        ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q 0 h0)) =
        ∑ s : Fin m, ∫ p : Ω₀ × LoopSample R_g (τ ⟨0, h0⟩),
          ⟪z p.1, (-μ) • gradF (loopIntermediate (localStep H μ g_loc i₀) s.val
            (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))⟫_ℝ
          ∂(P₀.prod (loopSampleMeasure μ_g (τ ⟨0, h0⟩))) := by
      simpa only [blockStep_zero, Prod.map_fst, Prod.map_snd, id_eq, Pi.sub_apply] using
        h1.trans hloop
    rw [h2, H.deviceCount_zero, Nat.cast_one, div_one]
    have hrhs_mem : ∀ s : Fin m, MemLp (fun p : Ω₀ × LoopSample R_g (τ ⟨0, h0⟩) ↦
        gradF (loopIntermediate (localStep H μ g_loc i₀) s.val
          (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))) 2
        (P₀.prod (loopSampleMeasure μ_g (τ ⟨0, h0⟩))) := fun s ↦
      memLp_grad_comp hF
        (memLp_prod_loopIntermediate μ_g (localStep H μ g_loc i₀) hstep s.val _ P₀ hx)
    have h3 : ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
          ⟪z p.1, blockGradVec H τ μ g_loc Q gradF 0 h0 i₀ m hm p.2 (x p.1)⟫_ℝ
        ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q 0 h0)) =
        ∑ s : Fin m, ∫ p : Ω₀ × LoopSample R_g (τ ⟨0, h0⟩),
          ⟪z p.1, gradF (loopIntermediate (localStep H μ g_loc i₀) s.val
            (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))⟫_ℝ
          ∂(P₀.prod (loopSampleMeasure μ_g (τ ⟨0, h0⟩))) := by
      have hm_sum := memLp_finsetSum Finset.univ fun s _ ↦ hrhs_mem s
      have hcomp := mp_integral_comp hmp
        (integrable_inner_two (hz.comp_fst _) hm_sum).aestronglyMeasurable
      have hbg : ∀ (ω : BlockNoise H τ R_g R_q 0 h0) (w : EuclideanSpace ℝ (Fin d)),
          blockGradVec H τ μ g_loc Q gradF 0 h0 i₀ m hm ω w =
            ∑ s : Fin m, gradF (loopIntermediate (localStep H μ g_loc i₀) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
              (blockNoiseZeroEquiv H τ R_g R_q h0 ω) w) :=
        fun ω w ↦ blockGradVec_zero H τ μ g_loc Q gradF h0 i₀ m hm ω w
      simp only [Prod.map_fst, Prod.map_snd, id_eq] at hcomp
      simp_rw [hbg, inner_sum] at hcomp ⊢
      rw [hcomp, integral_finsetSum Finset.univ
        fun s _ ↦ integrable_inner_two (hz.comp_fst _) (hrhs_mem s)]
    rw [h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [inner_smul_right, integral_const_mul]
  | k + 1, hk, u, m, hm, Ω₀, _, P₀, _, x, z, hx, hz => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    let νk := stepNoiseMeasure H τ μ_g μ_q k'
    have hmp := (MeasurePreserving.id P₀).prod
      (measurePreserving_blockNoiseSuccEquiv H τ μ_g μ_q hk)
    have hstep : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
        [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)}, MemLp y 2 P₁ →
        MemLp (fun q : Ω₁ × StepNoise H τ R_g R_q k' ↦ aggStep H τ μ g_loc Q k' u q.2 (y q.1)) 2
          (P₁.prod νk) := by
      intro _ _ _ _ _ hy
      exact memLp_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k' u hy
    have hdrift : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
        [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)}, MemLp y 2 P₁ →
        MemLp (fun ω₁ ↦ driftAgg H τ μ g_loc Q μ_g μ_q k' u (y ω₁)) 2 P₁ := by
      intro _ _ _ _ _ hy
      exact memLp_driftAgg_comp H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
        k' u hy
    have hlhs_mem := (memLp_prod_loopIntermediate νk (aggStep H τ μ g_loc Q k' u) hstep m hm P₀
      hx).sub (hx.comp_fst _)
    have h1 := mp_integral_comp hmp
      (integrable_inner_two (hz.comp_fst _) hlhs_mem).aestronglyMeasurable
    have hloop := integral_prod_inner_loopIntermediate_sub_eq νk (aggStep H τ μ g_loc Q k' u)
      (driftAgg H τ μ g_loc Q μ_g μ_q k' u) hstep hdrift
      (by intro _ _ P₁ _ _ _ hw hy
          exact horth_aggStep H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k'
            u P₁ hw hy)
      m hm P₀ hx hz
    have h2 : ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
          ⟪z p.1, blockStep H τ μ g_loc Q (k + 1) hk u m hm p.2 (x p.1) - x p.1⟫_ℝ
        ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q (k + 1) hk)) =
        ∑ s : Fin m, ∫ p : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') (τ ⟨k + 1, hk⟩),
          ⟪z p.1, driftAgg H τ μ g_loc Q μ_g μ_q k' u
            (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))⟫_ℝ
          ∂(P₀.prod (loopSampleMeasure νk (τ ⟨k + 1, hk⟩))) := by
      simpa only [blockStep_succ, Prod.map_fst, Prod.map_snd, id_eq, Pi.sub_apply, k'] using
        h1.trans hloop
    rw [h2]
    have hrhs_s : ∀ s : Fin m,
        ∫ p : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') (τ ⟨k + 1, hk⟩),
            ⟪z p.1, driftAgg H τ μ g_loc Q μ_g μ_q k' u
              (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
                (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))⟫_ℝ
          ∂(P₀.prod (loopSampleMeasure νk (τ ⟨k + 1, hk⟩))) =
        -(μ / (H.deviceCount u : ℝ)) * ∑ v ∈ H.children k' u,
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
            ⟪z p.1, blockGradVec H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl
              ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm)
                (blockNoiseSuccEquiv H τ R_g R_q hk p.2))).1 v)
              (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
                (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
                (blockNoiseSuccEquiv H τ R_g R_q hk p.2) (x p.1))⟫_ℝ
            ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q (k + 1) hk)) := by
      intro s
      have hy_s := memLp_prod_loopIntermediate νk (aggStep H τ μ g_loc Q k' u) hstep
        (M := τ ⟨k + 1, hk⟩) s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) P₀ hx
      have hprev := memLp_runLoopSteps_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas
        hQ_comp (k := k') u s.val P₀ hx
      have hda : ∀ p : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') (τ ⟨k + 1, hk⟩),
          ⟪z p.1, driftAgg H τ μ g_loc Q μ_g μ_q k' u
            (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))⟫_ℝ =
          ∑ v ∈ H.children k' u, ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) *
            ⟪z p.1, meanBlock H τ μ g_loc Q μ_g μ_q k k'.isLt v (τ k') le_rfl
              (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
                (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))⟫_ℝ := fun p ↦ by
        dsimp only [driftAgg]; rw [inner_sum]
        exact Finset.sum_congr rfl fun v _ ↦ inner_smul_right _ _ _
      simp_rw [hda]
      rw [integral_finsetSum (H.children k' u) fun v _ ↦ (integrable_inner_two (hz.comp_fst _)
        (memLp_meanBlock_comp H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k
          k'.isLt v (τ k') le_rfl hy_s)).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [integral_const_mul]
      have hpref_mp := (MeasurePreserving.id P₀).prod
        (measurePreserving_loopSamplePrefix νk (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)))
      have hint_m : Integrable (fun q : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val ↦
          ⟪z q.1, meanBlock H τ μ g_loc Q μ_g μ_q k k'.isLt v (τ k') le_rfl
            (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q.2 (x q.1))⟫_ℝ)
          (P₀.prod (loopSampleMeasure νk s.val)) :=
        integrable_inner_two (hz.comp_fst _) (memLp_meanBlock_comp H τ μ g_loc Q μ_g μ_q hF hg_meas
          hg_mem hg_var hQ_meas hQ_comp k k'.isLt v (τ k') le_rfl hprev)
      have hpref_eq : ∫ p, ⟪z p.1, meanBlock H τ μ g_loc Q μ_g μ_q k k'.isLt v (τ k') le_rfl
            (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))⟫_ℝ
          ∂(P₀.prod (loopSampleMeasure νk (τ ⟨k + 1, hk⟩))) =
          ∫ q, ⟪z q.1, meanBlock H τ μ g_loc Q μ_g μ_q k k'.isLt v (τ k') le_rfl
            (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q.2 (x q.1))⟫_ℝ
          ∂(P₀.prod (loopSampleMeasure νk s.val)) :=
        mp_integral_comp_eq hpref_mp hint_m.aestronglyMeasurable fun p ↦ by
          rw [loopIntermediate_def]; rfl
      have hmb_eq : ∫ q, ⟪z q.1, meanBlock H τ μ g_loc Q μ_g μ_q k k'.isLt v (τ k') le_rfl
            (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q.2 (x q.1))⟫_ℝ
          ∂(P₀.prod (loopSampleMeasure νk s.val)) =
          ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
              BlockNoise H τ R_g R_q k k'.isLt,
            ⟪z r.1.1, blockStep H τ μ g_loc Q k k'.isLt v (τ k') le_rfl r.2
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1)) -
              runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1)⟫_ℝ
          ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
            (blockNoiseMeasure H τ μ_g μ_q k k'.isLt)) := by
        have hsub_m : MemLp (fun r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
            BlockNoise H τ R_g R_q k k'.isLt ↦
            blockStep H τ μ g_loc Q k k'.isLt v (τ k') le_rfl r.2
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1)) -
              runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1)) 2
            ((P₀.prod (loopSampleMeasure νk s.val)).prod
              (blockNoiseMeasure H τ μ_g μ_q k k'.isLt)) :=
          (memLp_blockStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k k'.isLt v
            (τ k') le_rfl hprev).sub (hprev.comp_fst _)
        have hzero :
            ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
                BlockNoise H τ R_g R_q k k'.isLt,
              ⟪z r.1.1, (blockStep H τ μ g_loc Q k k'.isLt v (τ k') le_rfl r.2
                (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1)) -
                runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1)) -
                meanBlock H τ μ g_loc Q μ_g μ_q k k'.isLt v (τ k') le_rfl
                  (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))⟫_ℝ
            ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
              (blockNoiseMeasure H τ μ_g μ_q k k'.isLt)) = 0 := by
          simpa only [meanBlock_def] using
            integral_prod_inner_sub_cond_mean_eq_zero hsub_m (hz.comp_fst _)
        have hsub_in : ∀ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
            BlockNoise H τ R_g R_q k k'.isLt,
            ⟪z r.1.1, (blockStep H τ μ g_loc Q k k'.isLt v (τ k') le_rfl r.2
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1)) -
              runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1)) -
              meanBlock H τ μ g_loc Q μ_g μ_q k k'.isLt v (τ k') le_rfl
                (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))⟫_ℝ =
            ⟪z r.1.1, blockStep H τ μ g_loc Q k k'.isLt v (τ k') le_rfl r.2
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1)) -
              runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1)⟫_ℝ -
            ⟪z r.1.1, meanBlock H τ μ g_loc Q μ_g μ_q k k'.isLt v (τ k') le_rfl
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))⟫_ℝ :=
          fun _ ↦ inner_sub_right _ _ _
        simp_rw [hsub_in] at hzero
        rw [integral_sub (integrable_inner_two ((hz.comp_fst _).comp_fst _) hsub_m)
          (integrable_inner_two ((hz.comp_fst _).comp_fst _)
            ((memLp_meanBlock_comp H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
              k k'.isLt v (τ k') le_rfl hprev).comp_fst _)),
          integral_fun_fst (fun q : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val ↦
            ⟪z q.1, meanBlock H τ μ g_loc Q μ_g μ_q k k'.isLt v (τ k') le_rfl
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q.2 (x q.1))⟫_ℝ),
          probReal_univ, one_smul] at hzero
        linarith
      have hih := integral_prod_inner_blockStep_sub_eq_max hg_unbiased k k'.isLt v (τ k') le_rfl _
        hprev (hz.comp_fst _)
      have hlift := mp_integral_comp (mp_blockSucc_step_child H τ P₀ μ_g μ_q hk
        (lt_of_lt_of_le s.isLt hm) v) (integrable_inner_two ((hz.comp_fst _).comp_fst _)
        (memLp_blockGradVec H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k k'.isLt v
          (τ k') le_rfl hprev)).aestronglyMeasurable
      rw [hpref_eq, hmb_eq, hih, ← hlift]
      have hd_ne : (H.deviceCount v : ℝ) ≠ 0 := (H.cast_deviceCount_pos v).ne'
      simp only [loopIntermediate_def]; dsimp only [k']
      field_simp [hd_ne]
    simp_rw [hrhs_s, ← Finset.mul_sum]
    congr 1
    simp_rw [blockGradVec_succ, inner_sum]
    have hint_sv : ∀ s : Fin m, ∀ v ∈ H.children k' u,
        Integrable (fun p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk ↦
          ⟪z p.1, blockGradVec H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl
            ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm)
              (blockNoiseSuccEquiv H τ R_g R_q hk p.2))).1 v)
            (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
              (blockNoiseSuccEquiv H τ R_g R_q hk p.2) (x p.1))⟫_ℝ)
          (P₀.prod (blockNoiseMeasure H τ μ_g μ_q (k + 1) hk)) := fun s v _ ↦
      integrable_inner_two (hz.comp_fst _)
        ((memLp_blockGradVec H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k k'.isLt v
          (τ k') le_rfl (memLp_runLoopSteps_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas
            hQ_comp (k := k') u s.val P₀ hx)).comp_measurePreserving
          (mp_blockSucc_step_child H τ P₀ μ_g μ_q hk (lt_of_lt_of_le s.isLt hm) v))
    rw [integral_finsetSum Finset.univ
      fun s _ ↦ integrable_finsetSum (H.children k' u) (hint_sv s)]
    exact Finset.sum_congr rfl
      fun s _ ↦ (integral_finsetSum (H.children k' u) (hint_sv s)).symm

/-- Exact inner-product conditional expectation identity for any layer `k < N` and partial step
count `m ≤ τ k`. -/
theorem integral_prod_inner_blockStep_sub_eq
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w)
    {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
    {x z : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) (hz : MemLp z 2 P₀) :
    ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
        ⟪z p.1, blockStep H τ μ g_loc Q k hk u m hm p.2 (x p.1) - x p.1⟫_ℝ
      ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) =
      -(μ / (H.deviceCount u : ℝ)) * ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
        ⟪z p.1, blockGradVec H τ μ g_loc Q gradF k hk u m hm p.2 (x p.1)⟫_ℝ
        ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) := by
  have := isProb_uliftMeasure.{u, v} P₀
  rw [integral_prod_ulift_eq P₀, integral_prod_ulift_eq P₀]
  exact integral_prod_inner_blockStep_sub_eq_max H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var
    hQ_meas hQ_comp hg_unbiased k hk u m hm (uliftMeasure.{u, v} P₀)
    (hx.comp_measurePreserving (mp_ulift_down.{u, v} P₀))
    (hz.comp_measurePreserving (mp_ulift_down.{u, v} P₀))

/-- Exact vector identity `meanBlock ... x₀ = -(μ / H.deviceCount u) • E[blockGradVec ... x₀]`. -/
theorem meanBlock_eq (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w)
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    meanBlock H τ μ g_loc Q μ_g μ_q k hk u m hm x₀ =
      -(μ / (H.deviceCount u : ℝ)) • ∫ ω,
        blockGradVec H τ μ g_loc Q gradF k hk u m hm ω x₀
        ∂(blockNoiseMeasure H τ μ_g μ_q k hk) := by
  let ν := blockNoiseMeasure H τ μ_g μ_q k hk
  let P₀ : Measure PUnit.{1} := Measure.dirac PUnit.unit
  let lhs := meanBlock H τ μ g_loc Q μ_g μ_q k hk u m hm x₀
  let rhs := -(μ / (H.deviceCount u : ℝ)) •
    ∫ ω, blockGradVec H τ μ g_loc Q gradF k hk u m hm ω x₀ ∂ν
  have h1 := memLp_blockStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k hk u m hm
    (P₀ := P₀) (memLp_const x₀)
  have h2 := memLp_blockGradVec H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k hk u m hm
    (P₀ := P₀) (memLp_const x₀)
  have hinner := integral_prod_inner_blockStep_sub_eq H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem
    hg_var hQ_meas hQ_comp hg_unbiased (P₀ := P₀) k hk u m hm (memLp_const x₀)
    (memLp_const (lhs - rhs))
  have hint_l : Integrable (fun p : PUnit.{1} × BlockNoise H τ R_g R_q k hk ↦
      ⟪lhs - rhs, blockStep H τ μ g_loc Q k hk u m hm p.2 x₀ - x₀⟫_ℝ) (P₀.prod ν) :=
    integrable_inner_two (memLp_const _) (h1.sub (memLp_const _))
  have hint_r : Integrable (fun p : PUnit.{1} × BlockNoise H τ R_g R_q k hk ↦
      ⟪lhs - rhs, blockGradVec H τ μ g_loc Q gradF k hk u m hm p.2 x₀⟫_ℝ) (P₀.prod ν) :=
    integrable_inner_two (memLp_const _) h2
  rw [integral_prod _ hint_l, integral_prod _ hint_r, integral_dirac, integral_dirac] at hinner
  have h1' : Integrable (fun ω ↦ blockStep H τ μ g_loc Q k hk u m hm ω x₀ - x₀) ν := by
    have := ((h1.sub (memLp_const x₀)).integrable one_le_two).prod_right_ae
    simpa [P₀, ae_dirac_iff] using this
  have h2' : Integrable (fun ω ↦ blockGradVec H τ μ g_loc Q gradF k hk u m hm ω x₀) ν := by
    have := (h2.integrable one_le_two).prod_right_ae
    simpa [P₀, ae_dirac_iff] using this
  rw [integral_inner h1', integral_inner h2', ← inner_smul_right] at hinner
  change ⟪lhs - rhs, lhs⟫_ℝ = ⟪lhs - rhs, rhs⟫_ℝ at hinner
  have hzero : ⟪lhs - rhs, lhs - rhs⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Pointwise squared-norm bound on `meanBlock ... x₀` via Jensen and Cauchy-Schwarz. -/
theorem norm_meanBlock_sq_le (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w)
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖meanBlock H τ μ g_loc Q μ_g μ_q k hk u m hm x₀‖ ^ 2 ≤
      (meanGradCoeff τ k m / (H.deviceCount u : ℝ)) * μ ^ 2 *
        ∫ ω, blockGradSq H τ μ g_loc Q gradF k hk u m hm ω x₀
          ∂(blockNoiseMeasure H τ μ_g μ_q k hk) := by
  let ν := blockNoiseMeasure H τ μ_g μ_q k hk
  let P₀ : Measure PUnit.{1} := Measure.dirac PUnit.unit
  rw [meanBlock_eq H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp hg_unbiased,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hgv : MemLp (fun ω ↦ blockGradVec H τ μ g_loc Q gradF k hk u m hm ω x₀) 2 ν := by
    have := memLp_prod_right_ae (memLp_blockGradVec H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas
      hQ_comp k hk u m hm (P₀ := P₀) (memLp_const x₀))
    simpa [P₀, ae_dirac_iff] using this
  have hgs : Integrable (fun ω ↦ blockGradSq H τ μ g_loc Q gradF k hk u m hm ω x₀) ν := by
    have := (integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k hk u m
      hm (P₀ := P₀) (memLp_const x₀)).prod_right_ae
    simpa [P₀, ae_dirac_iff] using this
  have hj := norm_integral_sq_le_integral_norm_sq hgv
  have hcs := integral_mono ((memLp_two_iff_integrable_sq_norm hgv.aestronglyMeasurable).mp hgv)
    (hgs.const_mul ((m * prefixSteps τ k * H.deviceCount u : ℕ) : ℝ))
    (fun ω ↦ norm_blockGradVec_sq_le H τ μ g_loc Q gradF k hk u m hm ω x₀)
  rw [integral_const_mul] at hcs
  have hle := mul_le_mul_of_nonneg_left (hj.trans hcs) (sq_nonneg (-(μ / (H.deviceCount u : ℝ))))
  refine hle.trans_eq ?_
  have hd_ne : (H.deviceCount u : ℝ) ≠ 0 := (H.cast_deviceCount_pos u).ne'
  dsimp only [ν]
  rw [meanGradCoeff_def, Nat.cast_mul, Nat.cast_mul]; field_simp [hd_ne]

/-- Pointwise squared-norm bound on `driftAgg ... x₀` via weighted Cauchy-Schwarz over
children `v ∈ H.children k u`. -/
theorem norm_driftAgg_sq_le (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w)
    (k : Fin N) (u : H.Node k.succ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖driftAgg H τ μ g_loc Q μ_g μ_q k u x₀‖ ^ 2 ≤
      ((prefixSteps τ (k.val + 1) : ℝ) / (H.deviceCount u : ℝ)) * μ ^ 2 *
        ∑ v ∈ H.children k u, ∫ ω,
          blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl ω x₀
            ∂(blockNoiseMeasure H τ μ_g μ_q k.val k.isLt) := by
  let wt : H.Node k.castSucc → ℝ := fun v ↦ (H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)
  have hwt_pos : ∀ v ∈ H.children k u, 0 < wt v := fun v _ ↦
    div_pos (H.cast_deviceCount_pos v) (H.cast_deviceCount_pos u)
  have htri : ‖driftAgg H τ μ g_loc Q μ_g μ_q k u x₀‖ ≤
      ∑ v ∈ H.children k u,
        wt v * ‖meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl x₀‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hwt_pos v hv).le])
  have hcs := sq_sum_le_sum_mul_sum_div_pos (H.children k u) wt
    (fun v ↦ wt v * ‖meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl x₀‖) hwt_pos
  have hsum_wt : ∑ v ∈ H.children k u, wt v = 1 := sum_children_deviceCount_div H k u
  rw [hsum_wt, one_mul] at hcs
  have hdiv : ∀ v ∈ H.children k u,
      (wt v * ‖meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl x₀‖) ^ 2 / wt v ≤
        ((prefixSteps τ (k.val + 1) : ℝ) / (H.deviceCount u : ℝ)) * μ ^ 2 *
          ∫ ω, blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl ω x₀
            ∂(blockNoiseMeasure H τ μ_g μ_q k.val k.isLt) := by
    intro v hv
    have hwt_ne := (hwt_pos v hv).ne'
    have hmb := norm_meanBlock_sq_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas
      hQ_comp hg_unbiased k.val k.isLt v (τ k) le_rfl x₀
    have hsq : (wt v * ‖meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl x₀‖) ^ 2 /
        wt v = wt v * ‖meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl x₀‖ ^ 2 := by
      rw [mul_pow, sq (wt v), mul_assoc, mul_div_cancel_left₀ _ hwt_ne]
    rw [hsq]
    refine (mul_le_mul_of_nonneg_left hmb (hwt_pos v hv).le).trans_eq ?_
    have hv_ne : (H.deviceCount v : ℝ) ≠ 0 := (H.cast_deviceCount_ne_zero v)
    rw [meanGradCoeff_tau_eq_prefixSteps]; dsimp only [wt]; field_simp [hv_ne]
  exact ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs).trans
    ((Finset.sum_le_sum hdiv).trans_eq (Finset.mul_sum _ _ _).symm)

end MomentAssumptions

end

end BlockMoments

end Papers.arxiv_2505_08145
