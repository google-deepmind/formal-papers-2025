module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Christian Fiedler,
   "Fuk-Nagaev inequality in smooth Banach spaces: Optimum bounds for distributions of
   heavy-tailed martingales", arXiv:2512.10012v2, https://arxiv.org/abs/2512.10012v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import PaperLib.Analysis.NormedSpace.TwoSmooth
public import Papers.arxiv_2512_10012.ChernoffOptimization

import Mathlib.Analysis.MeanInequalities
import Papers.arxiv_2512_10012.PinelisMGF
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Rio's Truncated Moment Bounds and Cumulant Generating Function Bound (arXiv:2512.10012v2)

Formalization of Lemma 4.2 and equation (4.7) of Section 4.3 of Mollenhauer–Fiedler (2025),
*"Fuk–Nagaev inequality
in smooth Banach spaces: Optimum bounds for distributions of heavy-tailed martingales"*
(`arXiv:2512.10012v2`):

1. **Rio's truncated moment interpolation (`2 ≤ k ≤ q`)**:
   `sum_condExp_norm_rpow_le_of_le_q` establishes
   `∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ k | ℱ i] ≤ᵐ[μ] σ ^ (2 * (q - k) / (q - 2))`
   under predictable quadratic variation `≤ σ ^ 2` and predictable `q`-variation `≤ 1`.
2. **Rio's truncated moment domination (`q ≤ k`)**:
   `sum_condExp_norm_rpow_le_of_ge_q` establishes
   `∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ k | ℱ i] ≤ᵐ[μ] L ^ (k - q)`
   under `‖ξ (i + 1) ω‖ ≤ L` a.s. and predictable `q`-variation `≤ 1`.
3. **Cumulant generating function bounds**:
   `log_half_integral_exp_norm_le_cgf` and its linear-`D` drift generalization
   `log_half_integral_exp_norm_le_cgf_drift` combine the Taylor series of
   `exp (t * ‖ξ‖) - 1 - t * ‖ξ‖`, Rio's truncated moment bounds, and Pinelis's exponential
   supermartingale MGF bounds to establish
   `Real.log ((1 / 2) * ∫ ω, Real.exp (t * ‖M n ω‖) ∂μ) ≤
     D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)` for martingales and
   `Real.log ((1 / 2) * ∫ ω, Real.exp (t * ‖M n ω‖) ∂μ) ≤
     t * c + D * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t)` for arbitrary adapted processes
   with predictable drift sum `≤ c`.

## Main declarations

* `Papers.arxiv_2512_10012.sum_condExp_norm_rpow_le_of_le_q`
* `Papers.arxiv_2512_10012.sum_condExp_norm_rpow_le_of_ge_q`
* `Papers.arxiv_2512_10012.log_half_integral_exp_norm_le_cgf`
* `Papers.arxiv_2512_10012.log_half_integral_exp_norm_le_cgf_drift`

## Source correspondence

* `main.tex` (Section 4.3, lines 900–992; Lemma 4.2, lines 925–945; Eq. (4.7), line 950).
-/

public section

namespace Papers.arxiv_2512_10012

open Filter Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal Nat Topology

/-- **Lemma 4.2, part 1**: for `2 < q`, `k ∈ [2, q]`, and
increments satisfying $\sum_{i=0}^{n-1} \mathbb{E}_i[\|\xi_{i+1}\|^2] \le \sigma^2$ a.s. and
$\sum_{i=0}^{n-1} \mathbb{E}_i[\|\xi_{i+1}\|^q] \le 1$ a.s.,
$\sum_{i=0}^{n-1} \mathbb{E}_i[\|\xi_{i+1}\|^k] \le \sigma^{2(q - k)/(q - 2)}$ a.s. -/
theorem sum_condExp_norm_rpow_le_of_le_q
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω}
    {ℱ : Filtration ℕ m0}
    [SeminormedAddCommGroup E]
    {q σ k : ℝ} (hq : 2 < q) (hσ : 0 ≤ σ) (hk2 : 2 ≤ k) (hkq : k ≤ q)
    {ξ : ℕ → Ω → E} {n : ℕ}
    (hξ2_int : ∀ i < n, Integrable (fun ω ↦ ‖ξ (i + 1) ω‖ ^ (2 : ℝ)) μ)
    (hξq_int : ∀ i < n, Integrable (fun ω ↦ ‖ξ (i + 1) ω‖ ^ q) μ)
    (hξk_int : ∀ i < n, Integrable (fun ω ↦ ‖ξ (i + 1) ω‖ ^ k) μ)
    (hsum2 : (fun ω ↦ ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (2 : ℝ) | ℱ i] ω) ≤ᵐ[μ]
      fun _ ↦ σ ^ 2)
    (hsumq : (fun ω ↦ ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q | ℱ i] ω) ≤ᵐ[μ]
      fun _ ↦ 1) :
    (fun ω ↦ ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ k | ℱ i] ω) ≤ᵐ[μ]
      fun _ ↦ σ ^ (2 * (q - k) / (q - 2)) := by
  have hq_sub : 0 < q - 2 := by linarith
  have hk_pos : 0 < k := by linarith
  rcases hk2.eq_or_lt with rfl | hk2_lt
  · have hexp : 2 * (q - 2) / (q - 2) = 2 := by field_simp [hq_sub.ne']
    rw [hexp, Real.rpow_two]
    exact hsum2
  rcases hkq.eq_or_lt with rfl | hkq_lt
  · have hexp : 2 * (k - k) / (k - 2) = 0 := by simp
    rw [hexp, Real.rpow_zero]
    exact hsumq
  set θ : ℝ := (q - k) / (q - 2)
  have hθ_pos : 0 < θ := div_pos (by linarith) hq_sub
  have h1θ_eq : 1 - θ = (k - 2) / (q - 2) := by
    dsimp [θ]; field_simp [hq_sub.ne']; ring
  have h1θ_pos : 0 < 1 - θ := by rw [h1θ_eq]; exact div_pos (by linarith) hq_sub
  have hexp_id : 2 * θ + q * (1 - θ) = k := by
    rw [h1θ_eq]; dsimp [θ]; field_simp [hq_sub.ne']; ring
  have h_young_alpha : ∀ {α : ℝ}, 0 < α →
      (fun ω ↦ ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ k | ℱ i] ω) ≤ᵐ[μ]
        fun _ ↦ θ * α * σ ^ 2 + (1 - θ) * α ^ (-θ / (1 - θ)) := by
    intro α hα
    set β : ℝ := α ^ (-θ / (1 - θ))
    have hβ_pos : 0 < β := Real.rpow_pos_of_pos hα _
    have hpt_young : ∀ (x : ℝ), 0 ≤ x →
        x ^ k ≤ (θ * α) * x ^ (2 : ℝ) + ((1 - θ) * β) * x ^ q := by
      intro x hx
      have hgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := α * x ^ (2 : ℝ))
        (p₂ := β * x ^ q) (w₁ := θ) (w₂ := 1 - θ) hθ_pos.le h1θ_pos.le
        (mul_nonneg hα.le (Real.rpow_nonneg hx 2))
        (mul_nonneg hβ_pos.le (Real.rpow_nonneg hx q)) (by ring)
      have hlhs : (α * x ^ (2 : ℝ)) ^ θ * (β * x ^ q) ^ (1 - θ) = x ^ k := by
        rw [Real.mul_rpow hα.le (Real.rpow_nonneg hx 2),
          Real.mul_rpow hβ_pos.le (Real.rpow_nonneg hx q)]
        have hαβ : α ^ θ * β ^ (1 - θ) = 1 := by
          dsimp [β]
          rw [← Real.rpow_mul hα.le,
            show (-θ / (1 - θ)) * (1 - θ) = -θ by field_simp [h1θ_pos.ne'],
            ← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero]
        have hx_pow : (x ^ (2 : ℝ)) ^ θ * (x ^ q) ^ (1 - θ) = x ^ k := by
          rcases hx.eq_or_lt with rfl | hx_pos
          · rw [Real.zero_rpow (by norm_num), Real.zero_rpow hθ_pos.ne', zero_mul,
              Real.zero_rpow hk_pos.ne']
          · rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos,
              hexp_id]
        calc (α ^ θ * (x ^ (2 : ℝ)) ^ θ) * (β ^ (1 - θ) * (x ^ q) ^ (1 - θ))
            = (α ^ θ * β ^ (1 - θ)) * ((x ^ (2 : ℝ)) ^ θ * (x ^ q) ^ (1 - θ)) := by ring
          _ = 1 * x ^ k := by rw [hαβ, hx_pow]
          _ = x ^ k := one_mul _
      linarith
    have hce_i : ∀ i < n,
        μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ k | ℱ i] ≤ᵐ[μ]
          fun ω ↦ (θ * α) * μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (2 : ℝ) | ℱ i] ω +
            ((1 - θ) * β) * μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q | ℱ i] ω := by
      intro i hin
      have hdom_int : Integrable (fun ω' ↦
          (θ * α) * ‖ξ (i + 1) ω'‖ ^ (2 : ℝ) + ((1 - θ) * β) * ‖ξ (i + 1) ω'‖ ^ q) μ :=
        ((hξ2_int i hin).const_mul (θ * α)).add ((hξq_int i hin).const_mul ((1 - θ) * β))
      have hmono := condExp_mono (m := ℱ i) (hξk_int i hin) hdom_int
        (Eventually.of_forall fun ω' ↦ hpt_young ‖ξ (i + 1) ω'‖ (norm_nonneg _))
      have hadd := condExp_add ((hξ2_int i hin).smul (θ * α))
        ((hξq_int i hin).smul ((1 - θ) * β)) (ℱ i)
      have hsm1 := condExp_smul (μ := μ) (θ * α) (fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (2 : ℝ)) (ℱ i)
      have hsm2 := condExp_smul (μ := μ) ((1 - θ) * β) (fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q) (ℱ i)
      filter_upwards [hmono, hadd, hsm1, hsm2] with ω hm ha hs1 hs2
      have hm' : μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ k | ℱ i] ω ≤
          μ[((θ * α) • fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (2 : ℝ)) +
            ((1 - θ) * β) • fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q | ℱ i] ω := hm
      rw [ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul] at hm'
      exact hm'
    have hall_i : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range n,
        μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ k | ℱ i] ω ≤
          (θ * α) * μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (2 : ℝ) | ℱ i] ω +
            ((1 - θ) * β) * μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q | ℱ i] ω :=
      ae_all_iff.mpr fun i ↦ by
        by_cases hi : i < n
        · exact (hce_i i hi).mono fun ω hω _ ↦ hω
        · exact Eventually.of_forall fun _ hmem ↦ absurd (Finset.mem_range.mp hmem) hi
    filter_upwards [hall_i, hsum2, hsumq] with ω hi hs2 hs1
    calc ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ k | ℱ i] ω
        ≤ ∑ i ∈ Finset.range n,
            ((θ * α) * μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (2 : ℝ) | ℱ i] ω +
              ((1 - θ) * β) * μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q | ℱ i] ω) :=
          Finset.sum_le_sum fun i hmem ↦ hi i hmem
      _ = (θ * α) * (∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (2 : ℝ) | ℱ i] ω) +
            ((1 - θ) * β) * (∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q | ℱ i] ω) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (θ * α) * σ ^ 2 + ((1 - θ) * β) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hs2 (by positivity))
            (mul_le_mul_of_nonneg_left hs1 (by positivity))
      _ = θ * α * σ ^ 2 + (1 - θ) * α ^ (-θ / (1 - θ)) := by dsimp [β]; ring
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have hzero_exp : 2 * (q - k) / (q - 2) ≠ 0 := (div_pos (by linarith) hq_sub).ne'
    rw [Real.zero_rpow hzero_exp]
    have hseq : ∀ m : ℕ,
        (fun ω ↦ ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ k | ℱ i] ω) ≤ᵐ[μ]
          fun _ ↦ (1 - θ) / ((m : ℝ) + 1) := by
      intro m
      set cm : ℝ := (m : ℝ) + 1
      have hcm_pos : 0 < cm := by positivity
      set αm : ℝ := cm ^ ((1 - θ) / θ)
      have hαm_pos : 0 < αm := Real.rpow_pos_of_pos hcm_pos _
      filter_upwards [h_young_alpha hαm_pos] with ω hω
      have hpow_m : αm ^ (-θ / (1 - θ)) = cm⁻¹ := by
        dsimp [αm]
        rw [← Real.rpow_mul hcm_pos.le,
          show (1 - θ) / θ * (-θ / (1 - θ)) = -1 by field_simp [hθ_pos.ne', h1θ_pos.ne'],
          Real.rpow_neg_one]
      rw [hpow_m] at hω
      linarith [show θ * αm * (0 : ℝ) ^ 2 + (1 - θ) * cm⁻¹ = (1 - θ) / ((m : ℝ) + 1) by
        dsimp [cm]; ring]
    have hlim : Tendsto (fun m : ℕ ↦ (1 - θ) / ((m : ℝ) + 1)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := 1 - θ)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ae_all_iff.mpr hseq] with ω hω
    exact ge_of_tendsto' hlim fun m ↦ hω m
  · set α : ℝ := σ ^ (-2 * (1 - θ))
    have hα_pos : 0 < α := Real.rpow_pos_of_pos hσ_pos _
    filter_upwards [h_young_alpha hα_pos] with ω hω
    have h1 : α * σ ^ 2 = σ ^ (2 * (q - k) / (q - 2)) := by
      dsimp [α, θ]
      rw [← Real.rpow_natCast σ 2, ← Real.rpow_add hσ_pos]
      congr 1; push_cast; ring
    have h2 : α ^ (-θ / (1 - θ)) = σ ^ (2 * (q - k) / (q - 2)) := by
      dsimp [α]
      rw [← Real.rpow_mul hσ_pos.le]
      congr 1; dsimp [θ]
      have hk_sub : k - 2 ≠ 0 := by linarith
      field_simp [h1θ_pos.ne', hq_sub.ne', hk_sub]
    have h3 : θ * α * σ ^ 2 + (1 - θ) * α ^ (-θ / (1 - θ)) =
        σ ^ (2 * (q - k) / (q - 2)) := by
      calc θ * α * σ ^ 2 + (1 - θ) * α ^ (-θ / (1 - θ))
          = θ * (α * σ ^ 2) + (1 - θ) * α ^ (-θ / (1 - θ)) := by ring
        _ = θ * σ ^ (2 * (q - k) / (q - 2)) + (1 - θ) * σ ^ (2 * (q - k) / (q - 2)) := by
            rw [h1, h2]
        _ = σ ^ (2 * (q - k) / (q - 2)) := by ring
    linarith

/-- **Lemma 4.2, part 2**: for `2 ≤ q`, `0 ≤ L`, `q ≤ k`,
increments bounded a.s. by `L`, and $\sum_{i=0}^{n-1} \mathbb{E}_i[\|\xi_{i+1}\|^q] \le 1$ a.s.,
$\sum_{i=0}^{n-1} \mathbb{E}_i[\|\xi_{i+1}\|^k] \le L^{k - q}$ a.s. -/
theorem sum_condExp_norm_rpow_le_of_ge_q
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω}
    {ℱ : Filtration ℕ m0}
    [SeminormedAddCommGroup E]
    {q L k : ℝ} (hq : 2 ≤ q) (hL : 0 ≤ L) (hqk : q ≤ k)
    {ξ : ℕ → Ω → E} {n : ℕ}
    (hξq_int : ∀ i < n, Integrable (fun ω ↦ ‖ξ (i + 1) ω‖ ^ q) μ)
    (hξk_int : ∀ i < n, Integrable (fun ω ↦ ‖ξ (i + 1) ω‖ ^ k) μ)
    (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L)
    (hsumq : (fun ω ↦ ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q | ℱ i] ω) ≤ᵐ[μ]
      fun _ ↦ 1) :
    (fun ω ↦ ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ k | ℱ i] ω) ≤ᵐ[μ]
      fun _ ↦ L ^ (k - q) := by
  have hk_pos : 0 < k := by linarith
  have hce_i : ∀ i < n,
      μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ k | ℱ i] ≤ᵐ[μ]
        fun ω ↦ L ^ (k - q) * μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q | ℱ i] ω := by
    intro i hin
    have hae_pt : (fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ k) ≤ᵐ[μ]
        fun ω' ↦ L ^ (k - q) * ‖ξ (i + 1) ω'‖ ^ q := by
      filter_upwards [hξ_bdd i hin] with ω' hω'
      rcases (norm_nonneg (ξ (i + 1) ω')).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hk_pos.ne']
        exact mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg le_rfl _)
      · have hsplit : ‖ξ (i + 1) ω'‖ ^ k = ‖ξ (i + 1) ω'‖ ^ q * ‖ξ (i + 1) ω'‖ ^ (k - q) := by
          rw [← Real.rpow_add hpos]; congr 1; ring
        rw [hsplit, mul_comm (L ^ (k - q))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hω' (sub_nonneg.mpr hqk))
          (Real.rpow_nonneg (norm_nonneg _) _)
    have hmono := condExp_mono (m := ℱ i) (hξk_int i hin)
      ((hξq_int i hin).const_mul (L ^ (k - q))) hae_pt
    have hsm := condExp_smul (μ := μ) (L ^ (k - q)) (fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q) (ℱ i)
    filter_upwards [hmono, hsm] with ω hm hs
    have hm' : μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ k | ℱ i] ω ≤
        μ[L ^ (k - q) • fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q | ℱ i] ω := hm
    rw [hs, Pi.smul_apply, smul_eq_mul] at hm'
    exact hm'
  have hall_i : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range n,
      μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ k | ℱ i] ω ≤
        L ^ (k - q) * μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q | ℱ i] ω :=
    ae_all_iff.mpr fun i ↦ by
      by_cases hi : i < n
      · exact (hce_i i hi).mono fun ω hω _ ↦ hω
      · exact Eventually.of_forall fun _ hmem ↦ absurd (Finset.mem_range.mp hmem) hi
  filter_upwards [hall_i, hsumq] with ω hi hq1
  calc ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ k | ℱ i] ω
      ≤ ∑ i ∈ Finset.range n, L ^ (k - q) * μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q | ℱ i] ω :=
        Finset.sum_le_sum fun i hmem ↦ hi i hmem
    _ = L ^ (k - q) * ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q | ℱ i] ω := by
        rw [← Finset.mul_sum]
    _ ≤ L ^ (k - q) * 1 :=
        mul_le_mul_of_nonneg_left hq1 (Real.rpow_nonneg hL _)
    _ = L ^ (k - q) := mul_one _

private lemma sum_condExp_exp_sub_one_sub_le_cgf
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    [SeminormedAddCommGroup E]
    {q σ L t : ℝ} (hq : 2 < q) (hσ : 0 ≤ σ) (hL : 0 < L) (ht : 0 < t)
    {ξ : ℕ → Ω → E} {n : ℕ}
    (hξ_sm : ∀ i < n, StronglyMeasurable (ξ (i + 1)))
    (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L)
    (hξ2_int : ∀ i < n, Integrable (fun ω ↦ ‖ξ (i + 1) ω‖ ^ (2 : ℝ)) μ)
    (hξq_int : ∀ i < n, Integrable (fun ω ↦ ‖ξ (i + 1) ω‖ ^ q) μ)
    (hsum2 : (fun ω ↦ ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (2 : ℝ) | ℱ i] ω) ≤ᵐ[μ]
      fun _ ↦ σ ^ 2)
    (hsumq : (fun ω ↦ ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q | ℱ i] ω) ≤ᵐ[μ]
      fun _ ↦ 1) :
    (fun ω ↦ ∑ i ∈ Finset.range n,
      μ[fun ω' ↦ Real.exp (t * ‖ξ (i + 1) ω'‖) - 1 - t * ‖ξ (i + 1) ω'‖ | ℱ i] ω) ≤ᵐ[μ]
      fun _ ↦ fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t := by
  have hξr_int : ∀ (i : ℕ) (hi : i < n) (k : ℕ), 2 ≤ k →
      Integrable (fun ω ↦ ‖ξ (i + 1) ω‖ ^ (k : ℝ)) μ := by
    intro i hin k _
    refine Integrable.mono' (integrable_const (L ^ (k : ℝ))) ?_ ?_
    · exact ((Real.continuous_rpow_const (Nat.cast_nonneg k)).comp_aestronglyMeasurable
        (hξ_sm i hin).norm.aestronglyMeasurable)
    · filter_upwards [hξ_bdd i hin] with ω hω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hω (Nat.cast_nonneg k)
  let gTerm : ℕ → ℕ → Ω → ℝ := fun i k ω ↦
    if 2 ≤ k then (t * ‖ξ (i + 1) ω‖) ^ k / (k ! : ℝ) else 0
  have hexp_series : ∀ (i : ℕ) (ω : Ω),
      Real.exp (t * ‖ξ (i + 1) ω‖) - 1 - t * ‖ξ (i + 1) ω‖ = ∑' k : ℕ, gTerm i k ω := by
    intro i ω
    set x : ℝ := t * ‖ξ (i + 1) ω‖
    have hsum_full : Summable (fun k : ℕ ↦ x ^ k / (k ! : ℝ)) :=
      Real.summable_pow_div_factorial x
    have hsum_g : Summable (gTerm i · ω) :=
      hsum_full.of_nonneg_of_le (fun k ↦ by dsimp [gTerm]; split_ifs <;> positivity)
        (fun k ↦ by dsimp [gTerm]; split_ifs <;> [exact le_rfl; positivity])
    have hexp_eq : Real.exp x = ∑' k : ℕ, x ^ k / (k ! : ℝ) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq.symm
    have hsplit_full := hsum_full.sum_add_tsum_nat_add 2
    have hsplit_g := hsum_g.sum_add_tsum_nat_add 2
    have hhead_full : ∑ k ∈ Finset.range 2, x ^ k / (k ! : ℝ) = 1 + x := by
      simp [Finset.sum_range_succ, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one]
    have hhead_g : ∑ k ∈ Finset.range 2, gTerm i k ω = 0 := by
      simp [Finset.sum_range_succ, gTerm]
    have htail_eq : (∑' m : ℕ, gTerm i (m + 2) ω) = ∑' m : ℕ, x ^ (m + 2) / ((m + 2)! : ℝ) := by
      refine tsum_congr fun m ↦ ?_
      dsimp [gTerm]
    rw [hexp_eq, ← hsplit_full, hhead_full, ← hsplit_g, hhead_g, zero_add, htail_eq]
    ring
  have hcond_series : ∀ i < n,
      μ[fun ω' ↦ Real.exp (t * ‖ξ (i + 1) ω'‖) - 1 - t * ‖ξ (i + 1) ω'‖ | ℱ i] =ᵐ[μ]
        fun ω ↦ ∑' k : ℕ, μ[gTerm i k | ℱ i] ω := by
    intro i hin
    have hsm_k : ∀ k : ℕ, AEStronglyMeasurable (gTerm i k) μ := by
      intro k
      dsimp [gTerm]
      by_cases hk : 2 ≤ k
      · simp only [hk, ↓reduceIte, div_eq_mul_inv]
        exact ((((hξ_sm i hin).norm.const_mul t).pow k).mul_const _).aestronglyMeasurable
      · simp only [hk, ↓reduceIte]
        exact aestronglyMeasurable_const
    have hlint_finite : ∑' k : ℕ, ∫⁻ ω, ‖gTerm i k ω‖ₑ ∂μ ≠ ∞ := by
      have hterm_le : ∀ k : ℕ,
          ∫⁻ ω, ‖gTerm i k ω‖ₑ ∂μ ≤ ENNReal.ofReal ((t * L) ^ k / (k ! : ℝ)) := by
        intro k
        have hae_k : (fun ω ↦ ‖gTerm i k ω‖ₑ) ≤ᵐ[μ]
            fun _ ↦ ENNReal.ofReal ((t * L) ^ k / (k ! : ℝ)) := by
          filter_upwards [hξ_bdd i hin] with ω hω
          dsimp [gTerm]
          split_ifs with hk
          · rw [Real.eNorm_of_nonneg (by positivity)]
            exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hω ht.le) k)
              (Nat.cast_nonneg _))
          · simp
        exact (lintegral_mono_ae hae_k).trans_eq (by
          simp [lintegral_const, measure_univ])
      have hsum_tl : Summable (fun k : ℕ ↦ (t * L) ^ k / (k ! : ℝ)) :=
        Real.summable_pow_div_factorial (t * L)
      have htsum_le : ∑' k : ℕ, ∫⁻ ω, ‖gTerm i k ω‖ₑ ∂μ ≤
          ∑' k : ℕ, ENNReal.ofReal ((t * L) ^ k / (k ! : ℝ)) :=
        tsum_le_tsum hterm_le
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_tl] at htsum_le
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
    have hts := condExp_tsum (m := ℱ i) hsm_k hlint_finite
    have hcongr : μ[fun ω' ↦ Real.exp (t * ‖ξ (i + 1) ω'‖) - 1 - t * ‖ξ (i + 1) ω'‖ | ℱ i] =
        μ[fun ω' ↦ ∑' k : ℕ, gTerm i k ω' | ℱ i] := by
      congr 1; ext ω'; exact hexp_series i ω'
    rw [hcongr]
    exact hts
  let bSeries : ℕ → ℝ := fun k ↦
    if k < 2 then 0
    else if (k : ℝ) < q then σ ^ (2 * (q - (k : ℝ)) / (q - 2)) * (t ^ k / (k ! : ℝ))
    else L ^ (-q) * ((L * t) ^ k / (k ! : ℝ))
  let s0 : ℕ → ℝ := fun k ↦ if k = 2 then σ ^ 2 * t ^ 2 / 2 else 0
  let s1 : ℕ → ℝ := fun k ↦ if 2 < (k : ℝ) ∧ (k : ℝ) < q then
    σ ^ (2 * (q - (k : ℝ)) / (q - 2)) * (t ^ k / (k ! : ℝ)) else 0
  let s2 : ℕ → ℝ := fun k ↦ L ^ (-q) * (if q ≤ (k : ℝ) then (L * t) ^ k / (k ! : ℝ) else 0)
  have hs0_sum : Summable s0 := summable_of_ne_finset_zero (s := {2}) fun k hk ↦ by
    dsimp [s0]; rw [ite_eq_right (Finset.mem_singleton.not.mp hk)]
  have hs1_sum : Summable s1 :=
    summable_of_ne_finset_zero (s := Finset.range (Nat.ceil q + 1)) fun k hk ↦ by
      dsimp [s1]; rw [ite_eq_right]; rintro ⟨_, hkq⟩
      have hk_ceil : k ≤ Nat.ceil q := by exact_mod_cast (hkq.le.trans (Nat.le_ceil q))
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_ceil)) hk
  have hs2_sum : Summable s2 :=
    ((Real.summable_pow_div_factorial (L * t)).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> [exact le_rfl; positivity])).mul_left (L ^ (-q))
  have hbSeries_pt_eq : bSeries = fun k ↦ s0 k + s1 k + s2 k := by
    ext k
    dsimp [bSeries, s0, s1, s2]
    by_cases hk2 : k < 2
    · have hk_ne2 : k ≠ 2 := by omega
      have hk_lt_q : (k : ℝ) < q := by
        have : (k : ℝ) < 2 := by exact_mod_cast hk2
        linarith
      have hnot2 : ¬ (2 < (k : ℝ) ∧ (k : ℝ) < q) := by
        have : (k : ℝ) < 2 := by exact_mod_cast hk2
        rintro ⟨h1, _⟩; linarith
      rw [ite_eq_left hk2, ite_eq_right hk_ne2, ite_eq_right hnot2,
        ite_eq_right (not_le.mpr hk_lt_q)]
      ring
    · rw [ite_eq_right hk2]
      by_cases hkeq2 : k = 2
      · subst hkeq2
        have hq_sub : 0 < q - 2 := by linarith
        have h2_lt_q : ((2 : ℕ) : ℝ) < q := by norm_num; exact hq
        have hexp2 : 2 * (q - ((2 : ℕ) : ℝ)) / (q - 2) = 2 := by
          push_cast; field_simp [hq_sub.ne']
        rw [ite_eq_left h2_lt_q, ite_eq_left rfl,
          ite_eq_right (by norm_num : ¬ (2 < ((2 : ℕ) : ℝ) ∧ ((2 : ℕ) : ℝ) < q)),
          ite_eq_right (not_le.mpr h2_lt_q), hexp2, Real.rpow_two]
        have hfac2 : ((2 : ℕ)! : ℝ) = 2 := by norm_num
        rw [hfac2]; ring
      · have hk_gt2 : 2 < (k : ℝ) := by
          have : 2 < k := by omega
          exact_mod_cast this
        rw [ite_eq_right hkeq2]
        by_cases hkq : (k : ℝ) < q
        · rw [ite_eq_left hkq, ite_eq_left ⟨hk_gt2, hkq⟩, ite_eq_right (not_le.mpr hkq)]
          ring
        · rw [ite_eq_right hkq, ite_eq_right (fun h ↦ hkq h.2), ite_eq_left (not_lt.mp hkq)]
          ring
  have hbSeries_summable : Summable bSeries := by
    rw [hbSeries_pt_eq]
    exact (hs0_sum.add hs1_sum).add hs2_sum
  have hbSeries_sum : ∑' k : ℕ, bSeries k = fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t := by
    have hs0_val : ∑' k : ℕ, s0 k = fnEll0 σ t := by
      rw [tsum_eq_single 2 (fun k hk ↦ by dsimp [s0]; rw [ite_eq_right hk])]
      dsimp [s0]; rw [fnEll0_def]
    have hs1_val : ∑' k : ℕ, s1 k = fnEll1 σ q t := rfl
    have hs2_val : ∑' k : ℕ, s2 k = fnEll2 q L t := by
      dsimp [s2]; rw [tsum_mul_left, fnEll2_def, fnPsiQ_def]
    rw [hbSeries_pt_eq, (hs0_sum.add hs1_sum).tsum_add hs2_sum, hs0_sum.tsum_add hs1_sum,
      hs0_val, hs1_val, hs2_val]
  have hk_bound : ∀ k : ℕ,
      (fun ω ↦ ∑ i ∈ Finset.range n, μ[gTerm i k | ℱ i] ω) ≤ᵐ[μ] fun _ ↦ bSeries k := by
    intro k
    by_cases hk2 : k < 2
    · have hzero_i : ∀ i < n, μ[gTerm i k | ℱ i] =ᵐ[μ] 0 := by
        intro i _
        have hg0 : gTerm i k = 0 := by ext ω; dsimp [gTerm]; rw [ite_eq_right (by omega)]
        rw [hg0, condExp_zero]
      have hall_i : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range n, μ[gTerm i k | ℱ i] ω = 0 :=
        ae_all_iff.mpr fun i ↦ by
          by_cases hi : i < n
          · exact (hzero_i i hi).mono fun ω hω _ ↦ hω
          · exact Eventually.of_forall fun _ hmem ↦ absurd (Finset.mem_range.mp hmem) hi
      filter_upwards [hall_i] with ω hi
      dsimp [bSeries]; rw [ite_eq_left hk2]
      exact (Finset.sum_eq_zero fun i hmem ↦ hi i hmem).le
    · have hk2_ge : 2 ≤ k := by omega
      have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2_ge
      set ck : ℝ := t ^ k / (k ! : ℝ)
      have hck_nn : 0 ≤ ck := by positivity
      have hg_rew : ∀ i < n,
          μ[gTerm i k | ℱ i] =ᵐ[μ] fun ω ↦ ck * μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (k : ℝ) | ℱ i] ω := by
        intro i _
        have heq_fn : gTerm i k = fun ω' ↦ ck * ‖ξ (i + 1) ω'‖ ^ (k : ℝ) := by
          ext ω'; dsimp [gTerm, ck]
          rw [ite_eq_left hk2_ge, mul_pow, Real.rpow_natCast]; ring
        rw [heq_fn]
        exact (condExp_smul ck (fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (k : ℝ)) (ℱ i)).mono fun ω hω ↦ hω
      have hall_rew : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range n,
          μ[gTerm i k | ℱ i] ω = ck * μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (k : ℝ) | ℱ i] ω :=
        ae_all_iff.mpr fun i ↦ by
          by_cases hi : i < n
          · exact (hg_rew i hi).mono fun ω hω _ ↦ hω
          · exact Eventually.of_forall fun _ hmem ↦ absurd (Finset.mem_range.mp hmem) hi
      by_cases hkq : (k : ℝ) < q
      · have hrio1 := sum_condExp_norm_rpow_le_of_le_q (ℱ := ℱ) (ξ := ξ) hq hσ hk2_real hkq.le
          hξ2_int hξq_int (fun i hin ↦ hξr_int i hin k hk2_ge) hsum2 hsumq
        filter_upwards [hall_rew, hrio1] with ω hrew hr1
        dsimp [bSeries]; rw [ite_eq_right hk2, ite_eq_left hkq]
        calc ∑ i ∈ Finset.range n, μ[gTerm i k | ℱ i] ω
            = ∑ i ∈ Finset.range n, ck * μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (k : ℝ) | ℱ i] ω :=
              Finset.sum_congr rfl fun i hmem ↦ hrew i hmem
          _ = ck * ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (k : ℝ) | ℱ i] ω := by
              rw [← Finset.mul_sum]
          _ ≤ ck * σ ^ (2 * (q - (k : ℝ)) / (q - 2)) :=
              mul_le_mul_of_nonneg_left hr1 hck_nn
          _ = σ ^ (2 * (q - (k : ℝ)) / (q - 2)) * (t ^ k / (k ! : ℝ)) := by dsimp [ck]; ring
      · have hkq_ge : q ≤ (k : ℝ) := not_lt.mp hkq
        have hrio2 := sum_condExp_norm_rpow_le_of_ge_q (ℱ := ℱ) (ξ := ξ) hq.le hL.le hkq_ge
          hξq_int (fun i hin ↦ hξr_int i hin k hk2_ge) hξ_bdd hsumq
        filter_upwards [hall_rew, hrio2] with ω hrew hr2
        dsimp [bSeries]; rw [ite_eq_right hk2, ite_eq_right hkq]
        have hL_pow : L ^ ((k : ℝ) - q) = L ^ (-q) * L ^ k := by
          rw [← Real.rpow_natCast L k, ← Real.rpow_add hL]; congr 1; ring
        calc ∑ i ∈ Finset.range n, μ[gTerm i k | ℱ i] ω
            = ∑ i ∈ Finset.range n, ck * μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (k : ℝ) | ℱ i] ω :=
              Finset.sum_congr rfl fun i hmem ↦ hrew i hmem
          _ = ck * ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (k : ℝ) | ℱ i] ω := by
              rw [← Finset.mul_sum]
          _ ≤ ck * L ^ ((k : ℝ) - q) := mul_le_mul_of_nonneg_left hr2 hck_nn
          _ = L ^ (-q) * ((L * t) ^ k / (k ! : ℝ)) := by
              rw [hL_pow]; dsimp [ck]; rw [mul_pow]; ring
  have hall_ik_nn : ∀ᵐ ω ∂μ, ∀ (i : ℕ) (k : ℕ), 0 ≤ μ[gTerm i k | ℱ i] ω :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦
      condExp_nonneg (m := ℱ i) (Eventually.of_forall fun ω ↦ by
        dsimp [gTerm]; split_ifs <;> positivity)
  have hall_cond_series : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range n,
      μ[fun ω' ↦ Real.exp (t * ‖ξ (i + 1) ω'‖) - 1 - t * ‖ξ (i + 1) ω'‖ | ℱ i] ω =
        ∑' k : ℕ, μ[gTerm i k | ℱ i] ω :=
    ae_all_iff.mpr fun i ↦ by
      by_cases hi : i < n
      · exact (hcond_series i hi).mono fun ω hω _ ↦ hω
      · exact Eventually.of_forall fun _ hmem ↦ absurd (Finset.mem_range.mp hmem) hi
  filter_upwards [hall_cond_series, ae_all_iff.mpr hk_bound, hall_ik_nn] with ω hcs hkb hnn
  have hsumm_i : ∀ i ∈ Finset.range n, Summable (fun k : ℕ ↦ μ[gTerm i k | ℱ i] ω) := by
    intro i hi
    exact hbSeries_summable.of_nonneg_of_le (fun k ↦ hnn i k) fun k ↦
      (Finset.single_le_sum (fun j _ ↦ hnn j k) hi).trans (hkb k)
  have hsumm_sum : Summable (fun k : ℕ ↦ ∑ i ∈ Finset.range n, μ[gTerm i k | ℱ i] ω) :=
    hbSeries_summable.of_nonneg_of_le
      (fun k ↦ Finset.sum_nonneg fun i _ ↦ hnn i k) (fun k ↦ hkb k)
  have hexch : ∑ i ∈ Finset.range n, ∑' k : ℕ, μ[gTerm i k | ℱ i] ω =
      ∑' k : ℕ, ∑ i ∈ Finset.range n, μ[gTerm i k | ℱ i] ω :=
    (Summable.tsum_finsetSum (s := Finset.range n) hsumm_i).symm
  calc ∑ i ∈ Finset.range n,
        μ[fun ω' ↦ Real.exp (t * ‖ξ (i + 1) ω'‖) - 1 - t * ‖ξ (i + 1) ω'‖ | ℱ i] ω
      = ∑ i ∈ Finset.range n, ∑' k : ℕ, μ[gTerm i k | ℱ i] ω :=
        Finset.sum_congr rfl fun i hi ↦ hcs i hi
    _ = ∑' k : ℕ, ∑ i ∈ Finset.range n, μ[gTerm i k | ℱ i] ω := hexch
    _ ≤ fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t :=
        (hsumm_sum.tsum_le_tsum (fun k ↦ hkb k) hbSeries_summable).trans_eq hbSeries_sum

private lemma log_half_integral_exp_norm_le_of_integral_le
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    [NormedAddCommGroup E]
    {L t B : ℝ} (ht : 0 ≤ t)
    {M ξ : ℕ → Ω → E}
    (hM_adapt : StronglyAdapted ℱ M)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ}
    (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L)
    (hexp_le : ∫ ω, Real.exp (t * ‖M n ω‖) ∂μ ≤ 2 * Real.exp B) :
    Real.log ((1 / 2) * ∫ ω, Real.exp (t * ‖M n ω‖) ∂μ) ≤ B := by
  have hM_bdd : ∀ k ≤ n, ∀ᵐ ω ∂μ, ‖M k ω‖ ≤ (k : ℝ) * L := by
    intro k
    induction k with
    | zero => intro _; filter_upwards with ω; simp [hM_zero]
    | succ k ih =>
      intro hkn
      filter_upwards [ih (Nat.le_of_succ_le hkn), hξ_bdd k (Nat.lt_of_succ_le hkn)] with
        ω h1 h2
      rw [hM_step k, Pi.add_apply]
      calc ‖M k ω + ξ (k + 1) ω‖ ≤ ‖M k ω‖ + ‖ξ (k + 1) ω‖ := norm_add_le _ _
        _ ≤ (k : ℝ) * L + L := add_le_add h1 h2
        _ = ((k + 1 : ℕ) : ℝ) * L := by push_cast; ring
  have hexp_int : Integrable (fun ω ↦ Real.exp (t * ‖M n ω‖)) μ := by
    refine Integrable.mono' (integrable_const (Real.exp (t * ((n : ℝ) * L)))) ?_ ?_
    · exact (Real.continuous_exp.comp_aestronglyMeasurable
        ((hM_adapt n).mono (ℱ.le n) |>.norm.aestronglyMeasurable.const_mul t))
    · filter_upwards [hM_bdd n le_rfl] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht)
  have hint_ge_one : 1 ≤ ∫ ω, Real.exp (t * ‖M n ω‖) ∂μ := by
    have h1 : ∫ _ : Ω, (1 : ℝ) ∂μ ≤ ∫ ω, Real.exp (t * ‖M n ω‖) ∂μ :=
      integral_mono (integrable_const 1) hexp_int fun ω ↦ Real.one_le_exp (by positivity)
    simpa [integral_const, probReal_univ] using h1
  have hhalf_pos : 0 < (1 / 2) * ∫ ω, Real.exp (t * ‖M n ω‖) ∂μ := by linarith
  have hhalf_le : (1 / 2) * ∫ ω, Real.exp (t * ‖M n ω‖) ∂μ ≤ Real.exp B := by linarith
  exact (Real.log_le_log hhalf_pos hhalf_le).trans_eq (Real.log_exp _)

/-- **Equation (4.7)**: in a `(2, D)`-smooth Banach space, if `2 < q`,
`0 ≤ σ`, `0 < L`, `0 < t`, and the bounded martingale increments satisfy
$\sum_{i=0}^{n-1} \mathbb{E}_i[\|\xi_{i+1}\|^2] \le \sigma^2$ a.s. and
$\sum_{i=0}^{n-1} \mathbb{E}_i[\|\xi_{i+1}\|^q] \le 1$ a.s., then
$\log\!\left(\frac{1}{2}\mathbb{E}[\exp(t \|M_n\|)]\right) \le
D^2(\ell_0(t) + \ell_1(t) + \ell_2(t))$. -/
theorem log_half_integral_exp_norm_le_cgf
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {q σ L t : ℝ} (hq : 2 < q) (hσ : 0 ≤ σ) (hL : 0 < L) (ht : 0 < t)
    {M ξ : ℕ → Ω → E}
    (hM_mart : Martingale M ℱ μ)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ}
    (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L)
    (hξ2_int : ∀ i < n, Integrable (fun ω ↦ ‖ξ (i + 1) ω‖ ^ (2 : ℝ)) μ)
    (hξq_int : ∀ i < n, Integrable (fun ω ↦ ‖ξ (i + 1) ω‖ ^ q) μ)
    (hsum2 : (fun ω ↦ ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (2 : ℝ) | ℱ i] ω) ≤ᵐ[μ]
      fun _ ↦ σ ^ 2)
    (hsumq : (fun ω ↦ ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q | ℱ i] ω) ≤ᵐ[μ]
      fun _ ↦ 1) :
    Real.log ((1 / 2) * ∫ ω, Real.exp (t * ‖M n ω‖) ∂μ) ≤
      D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t) := by
  have hξ_sm : ∀ i < n, StronglyMeasurable (ξ (i + 1)) := by
    intro i _
    have heq : ξ (i + 1) = M (i + 1) - M i := by
      ext ω; rw [hM_step i]; simp
    rw [heq]
    exact ((hM_mart.stronglyMeasurable (i + 1)).mono (ℱ.le (i + 1))).sub
      ((hM_mart.stronglyMeasurable i).mono (ℱ.le i))
  have hsum_exp_le := sum_condExp_exp_sub_one_sub_le_cgf (ℱ := ℱ) (ξ := ξ) hq hσ hL ht
    hξ_sm hξ_bdd hξ2_int hξq_int hsum2 hsumq
  have hsum_inc_le :
      (fun ω ↦ ∑ i ∈ Finset.range n, pinelisExpIncrement μ ℱ D t ξ i ω) ≤ᵐ[μ]
        fun _ ↦ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t) := by
    filter_upwards [hsum_exp_le] with ω hω
    calc ∑ i ∈ Finset.range n, pinelisExpIncrement μ ℱ D t ξ i ω
        = D ^ 2 * ∑ i ∈ Finset.range n,
            μ[fun ω' ↦ Real.exp (t * ‖ξ (i + 1) ω'‖) - 1 - t * ‖ξ (i + 1) ω'‖ | ℱ i] ω := by
          simp only [pinelisExpIncrement_def, ← Finset.mul_sum]
      _ ≤ D ^ 2 * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t) :=
          mul_le_mul_of_nonneg_left hω (sq_nonneg D)
  have hexp_le := integral_exp_norm_le_two_mul_exp_of_sum_le (D := D) ht.le hL.le
    hM_mart hM_zero hM_step hξ_bdd hsum_inc_le
  exact log_half_integral_exp_norm_le_of_integral_le ht.le hM_mart.stronglyAdapted
    hM_zero hM_step hξ_bdd hexp_le

/-- **Linear-`D` drift cumulant generating function bound**: in a `(2, D)`-smooth Banach space,
for any `ℱ`-adapted process `(M_k)` starting at `M 0 = 0` with bounded increments
`‖ξ (i + 1)‖ ≤ L` a.s. (`M (i + 1) = M i + ξ (i + 1)`), if `2 < q`, `0 ≤ σ`, `0 < L`, `0 < t`,
$\sum_{i=0}^{n-1} \mathbb{E}_i[\|\xi_{i+1}\|^2] \le \sigma^2$ a.s.,
$\sum_{i=0}^{n-1} \mathbb{E}_i[\|\xi_{i+1}\|^q] \le 1$ a.s., and
$\sum_{i=0}^{n-1} \|\mathbb{E}_i[\xi_{i+1}]\| \le c$ a.s., then
$\log\!\left(\frac{1}{2}\mathbb{E}[\exp(t \|M_n\|)]\right) \le
t c + D(\ell_0(t) + \ell_1(t) + \ell_2(t))$. -/
theorem log_half_integral_exp_norm_le_cgf_drift
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ} [IsTwoSmoothWith E D]
    {q σ L t c : ℝ} (hq : 2 < q) (hσ : 0 ≤ σ) (hL : 0 < L) (ht : 0 < t)
    {M ξ : ℕ → Ω → E}
    (hM_adapt : StronglyAdapted ℱ M)
    (hM_zero : M 0 = 0)
    (hM_step : ∀ i, M (i + 1) = M i + ξ (i + 1))
    {n : ℕ}
    (hξ_bdd : ∀ i < n, ∀ᵐ ω ∂μ, ‖ξ (i + 1) ω‖ ≤ L)
    (hξ2_int : ∀ i < n, Integrable (fun ω ↦ ‖ξ (i + 1) ω‖ ^ (2 : ℝ)) μ)
    (hξq_int : ∀ i < n, Integrable (fun ω ↦ ‖ξ (i + 1) ω‖ ^ q) μ)
    (hsum2 : (fun ω ↦ ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ (2 : ℝ) | ℱ i] ω) ≤ᵐ[μ]
      fun _ ↦ σ ^ 2)
    (hsumq : (fun ω ↦ ∑ i ∈ Finset.range n, μ[fun ω' ↦ ‖ξ (i + 1) ω'‖ ^ q | ℱ i] ω) ≤ᵐ[μ]
      fun _ ↦ 1)
    (hdrift : (fun ω ↦ ∑ i ∈ Finset.range n, ‖μ[ξ (i + 1) | ℱ i] ω‖) ≤ᵐ[μ] fun _ ↦ c) :
    Real.log ((1 / 2) * ∫ ω, Real.exp (t * ‖M n ω‖) ∂μ) ≤
      t * c + D * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t) := by
  have hD_nn : 0 ≤ D := zero_le_one.trans (IsTwoSmoothWith.one_le_const (E := E) (D := D))
  have hξ_sm : ∀ i < n, StronglyMeasurable (ξ (i + 1)) := by
    intro i _
    have heq : ξ (i + 1) = M (i + 1) - M i := by
      ext ω; rw [hM_step i]; simp
    rw [heq]
    exact ((hM_adapt (i + 1)).mono (ℱ.le (i + 1))).sub ((hM_adapt i).mono (ℱ.le i))
  have hsum_exp_le := sum_condExp_exp_sub_one_sub_le_cgf (ℱ := ℱ) (ξ := ξ) hq hσ hL ht
    hξ_sm hξ_bdd hξ2_int hξq_int hsum2 hsumq
  have hsum_drift_le :
      (fun ω ↦ ∑ i ∈ Finset.range n, pinelisDriftIncrement μ ℱ D t ξ i ω) ≤ᵐ[μ]
        fun _ ↦ t * c + D * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t) := by
    filter_upwards [hdrift, hsum_exp_le] with ω hd he
    calc ∑ i ∈ Finset.range n, pinelisDriftIncrement μ ℱ D t ξ i ω
        = t * (∑ i ∈ Finset.range n, ‖μ[ξ (i + 1) | ℱ i] ω‖) +
            D * (∑ i ∈ Finset.range n,
              μ[fun ω' ↦ Real.exp (t * ‖ξ (i + 1) ω'‖) - 1 - t * ‖ξ (i + 1) ω'‖ | ℱ i] ω) := by
          simp only [pinelisDriftIncrement_def, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ t * c + D * (fnEll0 σ t + fnEll1 σ q t + fnEll2 q L t) :=
          add_le_add (mul_le_mul_of_nonneg_left hd ht.le) (mul_le_mul_of_nonneg_left he hD_nn)
  have hexp_le := integral_exp_norm_le_two_mul_exp_of_sum_drift_le (D := D) ht.le hL.le
    hM_adapt hM_zero hM_step hξ_bdd hsum_drift_le
  exact log_half_integral_exp_norm_le_of_integral_le ht.le hM_adapt
    hM_zero hM_step hξ_bdd hexp_le

end Papers.arxiv_2512_10012
