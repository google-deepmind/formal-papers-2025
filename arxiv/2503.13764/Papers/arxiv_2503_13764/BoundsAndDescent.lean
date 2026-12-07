module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Partohaghighi, Roummel Marcia,
   YangQuan Chen, "Effective Dimension Aware Fractional-Order Stochastic Gradient Descent for
   Convex Optimization Problems", arXiv:2503.13764 (v2), https://arxiv.org/abs/2503.13764.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalExpectation
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2503_13764.CaputoAndAlgorithm
public import Papers.arxiv_2503_13764.FisherAnd2SED

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Step-Size Bounds, Iterate Bounds, 2SED Upper Bound, and Descent Lemma

Formalization of Section 4.1–4.2 (`root.tex:343–507`) of `arXiv:2503.13764v2`:

- **Step-size schedule bounds (Assumption 7, `root.tex:343–345`)**: Upper and lower square-root
  partial sum bounds $2\mu_0(\sqrt{T} - 1) \le \sum_{t=1}^T \mu_t \le \mu_0(2\sqrt{T} - 1)$
  and the logarithmic squared step-size bound $\sum_{t=1}^T \mu_t^2 \le \mu_0^2(1 + \log T)$.
- **Proposition 1 (`root.tex:348–369`)**: Uniform bound
  $\|\theta^j_t - \theta^j_{t-1}\| \le \mu_0 (C_\Delta / c_\Gamma)(G + \sigma)$ for all $t \ge 1$.
- **Lemma 1 (`root.tex:371–456`)**: Exponential-moving-average Fisher matrix trace bound and
  uniform upper bound $d^j_\zeta(\varepsilon) \le d_{\max,\mathrm{finite}}$ across all layers and
  iterations.
- **Lemma 2 (`root.tex:460–507`)**: One-step conditional and total-expectation descent inequalities
  for $L_{\mathrm{sm}}$-smooth objectives under layerwise 2SEDFOSGD updates (both the sharp
  unconditioned $(1, L_{\mathrm{sm}}/2)$ forms and the paper-rescaled forms under the
  compatibility conditions `c_Γ ≤ 2 * C_Δ` and `L_sm * c_Γ ^ 2 ≤ 2 * C_Δ ^ 2`).

## Main declarations

- `Papers.arxiv_2503_13764.sum_baseStepSize_le`,
  `Papers.arxiv_2503_13764.sum_baseStepSize_ge`,
  `Papers.arxiv_2503_13764.sum_baseStepSize_sq_le`: Assumption 7 step-size schedule bounds.
- `Papers.arxiv_2503_13764.bounded_iterates`: Proposition 1 (`root.tex:348–369`).
- `Papers.arxiv_2503_13764.emaFisherMatrix`,
  `Papers.arxiv_2503_13764.expected_trace_emaFisherMatrix_le`,
  `Papers.arxiv_2503_13764.twoSed_measure_bound`: Lemma 1 (`root.tex:371–456`).
- `Papers.arxiv_2503_13764.one_step_smooth_layer_bound`,
  `Papers.arxiv_2503_13764.condExp_descent_lemma_sharp`,
  `Papers.arxiv_2503_13764.expected_descent_lemma_sharp`,
  `Papers.arxiv_2503_13764.condExp_descent_lemma`,
  `Papers.arxiv_2503_13764.expected_descent_lemma`: Lemma 2 (`root.tex:460–507`).

## Source correspondence

- `root.tex`, Section 4.1–4.2: Assumption 7 (`lines 343–345`),
  Proposition 1 (`lines 348–369`), Lemma 1 (`lines 371–456`), and Lemma 2 (`lines 460–507`).
-/

public section

open Filter MeasureTheory Matrix BigOperators Finset
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2503_13764

/-! ### Step-size schedule partial sum bounds (Assumption 7) -/

private lemma finset_Icc_one_succ (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- **Assumption 7 (upper sum bound)**: for `0 ≤ μ₀` and `1 ≤ T`,
$\sum_{t=1}^T \mu_t \le \mu_0 (2\sqrt{T} - 1)$. -/
theorem sum_baseStepSize_le {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, baseStepSize μ₀ t ≤ μ₀ * (2 * Real.sqrt (T : ℝ) - 1) := by
  induction T, hT using Nat.le_induction with
  | base =>
    simp
    linarith
  | succ k hk ih =>
    rw [finset_Icc_one_succ, Finset.sum_insert (by simp)]
    have hk_pos : 0 < k := by omega
    have hstep : baseStepSize μ₀ (k + 1) = μ₀ / Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      baseStepSize_of_pos μ₀ (by omega)
    have hsqrt_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by positivity)
    have hnum : (1 : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
        (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hprod_le : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) + 1 / 2 := by
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        push_cast
        nlinarith
      nlinarith
    have hdiv : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      rw [div_le_iff₀ hsqrt_pos]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv hμ₀
    rw [hstep]
    linarith [show μ₀ * (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) =
      μ₀ / Real.sqrt ((k + 1 : ℕ) : ℝ) by ring]

private lemma sum_baseStepSize_ge_sqrt_succ {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) {T : ℕ} (hT : 1 ≤ T) :
    2 * μ₀ * (Real.sqrt ((T + 1 : ℕ) : ℝ) - 1) ≤
      ∑ t ∈ Finset.Icc 1 T, baseStepSize μ₀ t := by
  induction T, hT using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, baseStepSize_of_pos μ₀ zero_lt_one,
      Nat.cast_one, Real.sqrt_one, div_one]
    have hsqrt2 : Real.sqrt (2 : ℝ) ≤ 3 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    push_cast
    nlinarith
  | succ k hk ih =>
    rw [finset_Icc_one_succ, Finset.sum_insert (by simp)]
    have hstep : baseStepSize μ₀ (k + 1) = μ₀ / Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      baseStepSize_of_pos μ₀ (by omega)
    have hsqrt_k1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have hsq2 : Real.sqrt ((k + 2 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 2 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have hprod_ge : (k : ℝ) + 1 ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      push_cast
      nlinarith
    have hnum : 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) *
        (Real.sqrt ((k + 2 : ℕ) : ℝ) - Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
      nlinarith
    have hdiv : 2 * (Real.sqrt ((k + 2 : ℕ) : ℝ) - Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
        1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hsqrt_k1]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv hμ₀
    rw [hstep]
    linarith [show μ₀ * (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) =
      μ₀ / Real.sqrt ((k + 1 : ℕ) : ℝ) by ring]

/-- **Assumption 7 (lower sum bound)**: for `0 ≤ μ₀` and `1 ≤ T`,
$2\mu_0(\sqrt{T} - 1) \le \sum_{t=1}^T \mu_t$. -/
theorem sum_baseStepSize_ge {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) {T : ℕ} (hT : 1 ≤ T) :
    2 * μ₀ * (Real.sqrt (T : ℝ) - 1) ≤ ∑ t ∈ Finset.Icc 1 T, baseStepSize μ₀ t := by
  have hle : Real.sqrt (T : ℝ) ≤ Real.sqrt ((T + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ T)
  have h1 : 2 * μ₀ * (Real.sqrt (T : ℝ) - 1) ≤ 2 * μ₀ * (Real.sqrt ((T + 1 : ℕ) : ℝ) - 1) := by
    nlinarith
  exact h1.trans (sum_baseStepSize_ge_sqrt_succ hμ₀ hT)

private lemma sum_Icc_one_inv_eq (m : ℕ) :
    ∑ t ∈ Finset.Icc 1 (m + 1), (1 / (t : ℝ)) =
      1 + ∑ t ∈ Finset.Icc 1 m, 1 / ((t : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [finset_Icc_one_succ (k + 1), Finset.sum_insert (by simp), ih,
      finset_Icc_one_succ k, Finset.sum_insert (by simp)]
    push_cast
    ring

/-- **Assumption 7 (squared sum bound)**: for `1 ≤ T`,
$\sum_{t=1}^T \mu_t^2 \le \mu_0^2 (1 + \log T)$. -/
theorem sum_baseStepSize_sq_le (μ₀ : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (baseStepSize μ₀ t) ^ 2 ≤ μ₀ ^ 2 * (1 + Real.log (T : ℝ)) := by
  have hterm : ∀ t ∈ Finset.Icc 1 T, (baseStepSize μ₀ t) ^ 2 = μ₀ ^ 2 * (1 / (t : ℝ)) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [baseStepSize_of_pos μ₀ (by omega), div_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg μ₀)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  rw [sum_Icc_one_inv_eq m]
  have hlog := Optimization.sum_inv_succ_le_log m
  push_cast at hlog ⊢
  linarith

/-! ### Proposition 1: Bounded iterates (`root.tex:348–369`) -/

/-- **Proposition 1 (`root.tex:348–369`)**: Under Algorithm 1 with `0 ≤ μ₀`, `0 < δ`,
`α t j ∈ (0, 1]`, bounded stochastic gradients `‖(g t (θ t)).ofLp j‖ ≤ G + σ`, and effective
step-size bound `η t j ≤ baseStepSize μ₀ t * (C_Δ / c_Γ)` with `1 ≤ C_Δ / c_Γ`, every iterate
increment satisfies `‖(θ t).ofLp j - (θ (t - 1)).ofLp j‖ ≤ μ₀ * (C_Δ / c_Γ) * (G + σ)` for
all `t ≥ 1`. -/
theorem bounded_iterates {L : ℕ} {d : Fin L → ℕ}
    {θ : ℕ → LayerParamSpace d}
    {g : ℕ → LayerParamSpace d → LayerParamSpace d}
    {α : ℕ → Fin L → ℝ} {μ₀ δ c_Γ C_Δ G σ : ℝ}
    (htraj : IsTwoSedFosgdTrajectory θ g α μ₀ δ)
    (hμ₀ : 0 ≤ μ₀) (hδ : 0 < δ) (hratio : 1 ≤ C_Δ / c_Γ) (hGσ : 0 ≤ G + σ)
    (hα : ∀ t : ℕ, ∀ j : Fin L, 0 < α t j ∧ α t j ≤ 1)
    (hgrad : ∀ t : ℕ, ∀ j : Fin L, ‖(g t (θ t)).ofLp j‖ ≤ G + σ)
    (heta : ∀ t : ℕ, 1 ≤ t → ∀ j : Fin L,
      effectiveLayerStepSize (baseStepSize μ₀ t) (α t j)
        ‖(θ t).ofLp j - (θ (t - 1)).ofLp j‖ δ ≤ baseStepSize μ₀ t * (C_Δ / c_Γ))
    {t : ℕ} (ht : 1 ≤ t) (j : Fin L) :
    ‖(θ t).ofLp j - (θ (t - 1)).ofLp j‖ ≤ μ₀ * (C_Δ / c_Γ) * (G + σ) := by
  rcases Nat.eq_or_lt_of_le ht with rfl | ht2
  · simp only [Nat.sub_self, htraj.init_step, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hμ₀]
    have h1 : μ₀ * ‖(g 0 (θ 0)).ofLp j‖ ≤ μ₀ * (G + σ) :=
      mul_le_mul_of_nonneg_left (hgrad 0 j) hμ₀
    have h2 : μ₀ * (G + σ) ≤ μ₀ * (C_Δ / c_Γ) * (G + σ) := by
      have : 1 * (G + σ) ≤ (C_Δ / c_Γ) * (G + σ) :=
        mul_le_mul_of_nonneg_right hratio hGσ
      nlinarith
    exact h1.trans h2
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
    have hk1 : 1 ≤ k + 1 := by omega
    have hsub : k + 2 - 1 = k + 1 := by omega
    have hsub2 : k + 1 - 1 = k := by omega
    simp only [hsub]
    rw [htraj.recurrence (k + 1) hk1 j]
    simp only [hsub2, sub_sub_cancel_left, norm_neg, norm_smul]
    have hΓ := gamma_two_sub_alpha_bounds (hα (k + 1) j).1 (hα (k + 1) j).2
    have heta_nonneg : 0 ≤ effectiveLayerStepSize (baseStepSize μ₀ (k + 1)) (α (k + 1) j)
        ‖(θ (k + 1)).ofLp j - (θ k).ofLp j‖ δ := by
      rw [effectiveLayerStepSize_def]
      exact mul_nonneg (div_nonneg (baseStepSize_nonneg hμ₀ (k + 1)) (by linarith [hΓ.1]))
        (Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_of_nonneg heta_nonneg]
    have h1 : effectiveLayerStepSize (baseStepSize μ₀ (k + 1)) (α (k + 1) j)
          ‖(θ (k + 1)).ofLp j - (θ k).ofLp j‖ δ * ‖(g (k + 1) (θ (k + 1))).ofLp j‖ ≤
        (baseStepSize μ₀ (k + 1) * (C_Δ / c_Γ)) * (G + σ) := by
      have hh := heta (k + 1) hk1 j
      simp only [hsub2] at hh
      exact mul_le_mul hh (hgrad (k + 1) j) (norm_nonneg _)
        (mul_nonneg (baseStepSize_nonneg hμ₀ (k + 1)) (by linarith))
    have h2 : baseStepSize μ₀ (k + 1) * (C_Δ / c_Γ) * (G + σ) ≤
        μ₀ * (C_Δ / c_Γ) * (G + σ) := by
      refine mul_le_mul_of_nonneg_right ?_ hGσ
      exact mul_le_mul_of_nonneg_right (baseStepSize_le_init hμ₀ (k + 1)) (by linarith)
    exact h1.trans h2

/-! ### Lemma 1: Exponential-moving-average Fisher matrix and 2SED bound (`root.tex:371–456`) -/

/-- Exponential moving average (EMA) Fisher block approximation at step `t` with decay `γ`:
$\widehat{F}_j(\theta^t) = \sum_{s=0}^{t-1} \gamma (1 - \gamma)^s
g^j(\theta^{t-s}) g^j(\theta^{t-s})^\top$. -/
@[expose] noncomputable def emaFisherMatrix {d_j : ℕ} (γ : ℝ)
    (gSeq : ℕ → EuclideanSpace ℝ (Fin d_j)) (t : ℕ) : Matrix (Fin d_j) (Fin d_j) ℝ :=
  ∑ s ∈ Finset.range t, (γ * (1 - γ) ^ s) • outerProductVec (gSeq (t - s))

/-- Definitional unfolding of `emaFisherMatrix`. -/
lemma emaFisherMatrix_def {d_j : ℕ} (γ : ℝ)
    (gSeq : ℕ → EuclideanSpace ℝ (Fin d_j)) (t : ℕ) :
    emaFisherMatrix γ gSeq t =
      ∑ s ∈ Finset.range t, (γ * (1 - γ) ^ s) • outerProductVec (gSeq (t - s)) := rfl

/-- `emaFisherMatrix` is positive semidefinite for `γ ∈ [0, 1]`. -/
lemma posSemidef_emaFisherMatrix {d_j : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (gSeq : ℕ → EuclideanSpace ℝ (Fin d_j)) (t : ℕ) :
    (emaFisherMatrix γ gSeq t).PosSemidef := by
  classical
  refine Finset.sum_induction _ (fun M : Matrix (Fin d_j) (Fin d_j) ℝ ↦ M.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun s _ ↦ ?_
  have hw : 0 ≤ γ * (1 - γ) ^ s := mul_nonneg hγ0 (pow_nonneg (by linarith) s)
  exact (posSemidef_outerProductVec (gSeq (t - s))).smul hw

/-- Trace bound on `emaFisherMatrix`: for `γ ∈ (0, 1)` and `‖gSeq k‖ ≤ G + σ`,
$\mathrm{Tr}(\widehat{F}_j(\theta^t)) \le (G + \sigma)^2$. -/
theorem trace_emaFisherMatrix_le {d_j : ℕ} {γ G σ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hGσ : 0 ≤ G + σ)
    {gSeq : ℕ → EuclideanSpace ℝ (Fin d_j)} (hg : ∀ k, ‖gSeq k‖ ≤ G + σ) (t : ℕ) :
    (emaFisherMatrix γ gSeq t).trace ≤ (G + σ) ^ 2 := by
  simp only [emaFisherMatrix, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    trace_outerProductVec_eq_norm_sq]
  have hsum_le : ∑ s ∈ Finset.range t, (γ * (1 - γ) ^ s) * ‖gSeq (t - s)‖ ^ 2 ≤
      ∑ s ∈ Finset.range t, (γ * (1 - γ) ^ s) * (G + σ) ^ 2 := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hw : 0 ≤ γ * (1 - γ) ^ s := mul_nonneg hγ0.le (pow_nonneg (by linarith) s)
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hGσ]; exact hg _)) hw
  rw [← Finset.sum_mul] at hsum_le
  have hgeom : ∑ s ∈ Finset.range t, γ * (1 - γ) ^ s ≤ 1 := by
    rw [← Finset.mul_sum, geom_sum_eq (by linarith : 1 - γ ≠ 1)]
    have hsub : 1 - γ - 1 = -γ := by ring
    rw [hsub]
    have heq : γ * (((1 - γ) ^ t - 1) / -γ) = 1 - (1 - γ) ^ t := by
      field_simp [hγ0.ne']
      ring
    rw [heq]
    have hpow : 0 ≤ (1 - γ) ^ t := pow_nonneg (by linarith) t
    linarith
  exact hsum_le.trans (mul_le_of_le_one_left (sq_nonneg _) hgeom)

private lemma integrable_finset_sum_descent {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun z ↦ ∑ a ∈ s, f a z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma finset_sum_integral_descent {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    ∑ a ∈ s, ∫ z, f a z ∂μ = ∫ z, ∑ a ∈ s, f a z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun z ↦ ∑ b ∈ s, f b z) μ :=
      integrable_finset_sum_descent s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]
    rw [ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)), ← integral_add ha_int hs_int]

/-- Expected trace bound on `emaFisherMatrix` (`root.tex:387–395`): for `γ ∈ (0, 1)` and
`𝔼[‖gSeq k‖^2] ≤ G^2 + σ^2`, `𝔼[Tr(Fhat_j(θ^t))] ≤ G^2 + σ^2`. -/
theorem expected_trace_emaFisherMatrix_le {d_j : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ G σ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {gSeq : ℕ → Ω → EuclideanSpace ℝ (Fin d_j)}
    (hint : ∀ k, Integrable (fun ω ↦ ‖gSeq k ω‖ ^ 2) P)
    (hmom : ∀ k, ∫ ω, ‖gSeq k ω‖ ^ 2 ∂P ≤ G ^ 2 + σ ^ 2) (t : ℕ) :
    ∫ ω, (emaFisherMatrix γ (fun k ↦ gSeq k ω) t).trace ∂P ≤ G ^ 2 + σ ^ 2 := by
  have htr_eq : (fun ω ↦ (emaFisherMatrix γ (fun k ↦ gSeq k ω) t).trace) =
      fun ω ↦ ∑ s ∈ Finset.range t, (γ * (1 - γ) ^ s) * ‖gSeq (t - s) ω‖ ^ 2 := by
    ext ω
    simp [emaFisherMatrix, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      trace_outerProductVec_eq_norm_sq]
  rw [htr_eq, ← finset_sum_integral_descent _ _ fun s _ ↦ (hint (t - s)).const_mul _]
  have hsum_le : ∑ s ∈ Finset.range t, ∫ ω, (γ * (1 - γ) ^ s) * ‖gSeq (t - s) ω‖ ^ 2 ∂P ≤
      ∑ s ∈ Finset.range t, (γ * (1 - γ) ^ s) * (G ^ 2 + σ ^ 2) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [integral_const_mul]
    have hw : 0 ≤ γ * (1 - γ) ^ s := mul_nonneg hγ0.le (pow_nonneg (by linarith) s)
    exact mul_le_mul_of_nonneg_left (hmom (t - s)) hw
  rw [← Finset.sum_mul] at hsum_le
  have hgeom : ∑ s ∈ Finset.range t, γ * (1 - γ) ^ s ≤ 1 := by
    rw [← Finset.mul_sum, geom_sum_eq (by linarith : 1 - γ ≠ 1)]
    have hsub : 1 - γ - 1 = -γ := by ring
    rw [hsub]
    have heq : γ * (((1 - γ) ^ t - 1) / -γ) = 1 - (1 - γ) ^ t := by
      field_simp [hγ0.ne']
      ring
    rw [heq]
    have hpow : 0 ≤ (1 - γ) ^ t := pow_nonneg (by linarith) t
    linarith
  exact hsum_le.trans (mul_le_of_le_one_left (by positivity) hgeom)

/-- **Lemma 1 (`root.tex:371–456`)**: For a probability measure `ν` on `Ω`, `ε ∈ (0, 1)`,
`ζ < 1`, `ξ > 0`, and layerwise positive semidefinite matrices `Fhat j ω` satisfying
`(Fhat j ω).trace ≤ (G + σ) ^ 2`, every layer's 2SED is uniformly bounded by
$d_{\max,\mathrm{finite}} = \sup_j \left(\zeta d_j +
(1 - \zeta) \frac{d_j \log(1 + \varepsilon^{-\xi}(G + \sigma))}{\xi \log(1/\varepsilon)}\right)$. -/
theorem twoSed_measure_bound {L : ℕ} {d : Fin L → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {ζ ε ξ G σ : ℝ} (hζ1 : ζ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ) (hGσ : 0 ≤ G + σ)
    (Fhat : ∀ j : Fin L, Ω → Matrix (Fin (d j)) (Fin (d j)) ℝ)
    (hFhat_psd : ∀ j ω, (Fhat j ω).PosSemidef)
    (hFhat_int : ∀ j, Integrable (fun ω ↦ (1 + ε ^ (-ξ) • psdMatrixSqrt (hFhat_psd j ω)).det) ν)
    (htr : ∀ j ω, (Fhat j ω).trace ≤ (G + σ) ^ 2)
    (j : Fin L) :
    ζ * (d j : ℝ) + (1 - ζ) *
      (Real.log (∫ ω, (1 + ε ^ (-ξ) • psdMatrixSqrt (hFhat_psd j ω)).det ∂ν) /
        |Real.log (ε ^ ξ)|) ≤
      Finset.sup' Finset.univ ⟨j, Finset.mem_univ j⟩ fun k : Fin L ↦
        ζ * (d k : ℝ) + (1 - ζ) *
          ((d k : ℝ) * Real.log (1 + ε ^ (-ξ) * (G + σ)) / (ξ * Real.log (1 / ε))) := by
  have hc_nonneg : 0 ≤ ε ^ (-ξ) := Real.rpow_nonneg hε0.le _
  have hdet_ge1 : ∀ ω, 1 ≤ (1 + ε ^ (-ξ) • psdMatrixSqrt (hFhat_psd j ω)).det :=
    fun ω ↦ one_le_det_one_add_smul_psdMatrixSqrt (hFhat_psd j ω) hc_nonneg
  have hdet_le : ∀ ω, (1 + ε ^ (-ξ) • psdMatrixSqrt (hFhat_psd j ω)).det ≤
      (1 + ε ^ (-ξ) * (G + σ)) ^ (d j) := by
    intro ω
    have h1 := det_one_add_smul_psdMatrixSqrt_le_pow (hFhat_psd j ω) hc_nonneg (htr j ω)
    rwa [Real.sqrt_sq hGσ] at h1
  have hint_ge1 : 1 ≤ ∫ ω, (1 + ε ^ (-ξ) • psdMatrixSqrt (hFhat_psd j ω)).det ∂ν := by
    have hconst : ∫ _ω : Ω, (1 : ℝ) ∂ν = 1 := by simp
    rw [← hconst]
    exact integral_mono (integrable_const 1) (hFhat_int j) hdet_ge1
  have hint_le : ∫ ω, (1 + ε ^ (-ξ) • psdMatrixSqrt (hFhat_psd j ω)).det ∂ν ≤
      (1 + ε ^ (-ξ) * (G + σ)) ^ (d j) := by
    have hconst : ∫ _ω : Ω, (1 + ε ^ (-ξ) * (G + σ)) ^ (d j) ∂ν =
        (1 + ε ^ (-ξ) * (G + σ)) ^ (d j) := by simp
    rw [← hconst]
    exact integral_mono (hFhat_int j) (integrable_const _) hdet_le
  have hlog_le : Real.log (∫ ω, (1 + ε ^ (-ξ) • psdMatrixSqrt (hFhat_psd j ω)).det ∂ν) ≤
      (d j : ℝ) * Real.log (1 + ε ^ (-ξ) * (G + σ)) := by
    have h1 := Real.log_le_log (zero_lt_one.trans_le hint_ge1) hint_le
    rwa [Real.log_pow] at h1
  have hdenom_eq : |Real.log (ε ^ ξ)| = ξ * Real.log (1 / ε) := by
    rw [Real.log_rpow hε0, abs_mul, abs_of_pos hξ]
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
    rw [abs_of_neg hlog_neg, Real.log_div one_ne_zero hε0.ne', Real.log_one]
    ring
  have hdenom_pos : 0 < ξ * Real.log (1 / ε) :=
    mul_pos hξ (Real.log_pos (one_lt_one_div hε0 hε1))
  have hdiv_le : Real.log (∫ ω, (1 + ε ^ (-ξ) • psdMatrixSqrt (hFhat_psd j ω)).det ∂ν) /
      |Real.log (ε ^ ξ)| ≤
      (d j : ℝ) * Real.log (1 + ε ^ (-ξ) * (G + σ)) / (ξ * Real.log (1 / ε)) := by
    rw [hdenom_eq]
    exact div_le_div_of_nonneg_right hlog_le hdenom_pos.le
  have hlayer_le : ζ * (d j : ℝ) + (1 - ζ) *
      (Real.log (∫ ω, (1 + ε ^ (-ξ) • psdMatrixSqrt (hFhat_psd j ω)).det ∂ν) /
        |Real.log (ε ^ ξ)|) ≤
      ζ * (d j : ℝ) + (1 - ζ) *
        ((d j : ℝ) * Real.log (1 + ε ^ (-ξ) * (G + σ)) / (ξ * Real.log (1 / ε))) := by
    nlinarith [sub_pos.mpr hζ1]
  exact hlayer_le.trans (Finset.le_sup' (fun k : Fin L ↦
    ζ * (d k : ℝ) + (1 - ζ) *
      ((d k : ℝ) * Real.log (1 + ε ^ (-ξ) * (G + σ)) / (ξ * Real.log (1 / ε))))
    (Finset.mem_univ j))

/-! ### Lemma 2: Smoothness quadratic descent lemma (`root.tex:460–507`) -/

/-- Layerwise quadratic descent inequality for an `L_sm`-smooth objective
`TauCeti.HasLipschitzGrad L_sm f grad_f` on `LayerParamSpace d`: if
`(θ_next).ofLp j = (θ_curr).ofLp j - η j • g_curr.ofLp j`, then
$f(\theta_{\mathrm{next}}) \le f(\theta_{\mathrm{curr}}) -
\sum_j \eta_j \langle (\nabla f(\theta_{\mathrm{curr}})).\mathrm{ofLp}\,j,
g_{\mathrm{curr}}.\mathrm{ofLp}\,j \rangle +
\frac{L_{\mathrm{sm}}}{2} \sum_j \eta_j^2 \|g_{\mathrm{curr}}.\mathrm{ofLp}\,j\|^2$. -/
theorem one_step_smooth_layer_bound {L : ℕ} {d : Fin L → ℕ}
    {L_sm : ℝ} {f : LayerParamSpace d → ℝ} {grad_f : LayerParamSpace d → LayerParamSpace d}
    (hsmooth : TauCeti.HasLipschitzGrad L_sm f grad_f)
    (θ_curr θ_next g_curr : LayerParamSpace d) (η : Fin L → ℝ)
    (hstep : ∀ j : Fin L, θ_next.ofLp j = θ_curr.ofLp j - η j • g_curr.ofLp j) :
    f θ_next ≤ f θ_curr -
      ∑ j : Fin L, η j * inner ℝ ((grad_f θ_curr).ofLp j) (g_curr.ofLp j) +
      (L_sm / 2) * ∑ j : Fin L, (η j) ^ 2 * ‖g_curr.ofLp j‖ ^ 2 := by
  have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq θ_curr θ_next
  have hdiff : ∀ j : Fin L, (θ_next - θ_curr).ofLp j = -(η j • g_curr.ofLp j) := by
    intro j
    simp [hstep j]
  have hinner : inner ℝ (grad_f θ_curr) (θ_next - θ_curr) =
      -∑ j : Fin L, η j * inner ℝ ((grad_f θ_curr).ofLp j) (g_curr.ofLp j) := by
    rw [PiLp.inner_apply]
    simp_rw [hdiff, inner_neg_right, inner_smul_right, Finset.sum_neg_distrib]
  have hnorm_sq : ‖θ_next - θ_curr‖ ^ 2 =
      ∑ j : Fin L, (η j) ^ 2 * ‖g_curr.ofLp j‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hdiff j, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hinner, hnorm_sq] at hquad
  linarith

private lemma condExp_finset_sum_aux {Ω ι : Type*} {m m0 : MeasurableSpace Ω}
    {P : Measure[m0] Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[P] ∑ i ∈ s, P[f i | m] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (fun _ : Ω ↦ (0 : ℝ)) = (0 : Ω → ℝ) from rfl, condExp_zero]
  | insert a s ha ih =>
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) P :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum_descent s f hs_int
    have hadd := condExp_add ha_int hsum_int m
    filter_upwards [hadd, ih hs_int] with ω h1 h2
    simp only [Finset.sum_insert ha, Pi.add_apply, Finset.sum_apply] at h1 h2 ⊢
    exact h1.trans (congrArg _ h2)

/-- **Lemma 2 (`root.tex:460–507`), sharp conditional expectation form**: Without rescaling by
`c_Γ / (2 * C_Δ)` or `C_Δ ^ 2 / c_Γ ^ 2` (and hence without side conditions on `L_sm`, `c_Γ`,
`C_Δ`), $L_{\mathrm{sm}}$-smoothness yields:
$P[f(\theta_{\mathrm{next}}) \mid m] \le_{\mathrm{a.e.}} f(\theta_{\mathrm{curr}}) -
\sum_j \eta_j \|\nabla^j f(\theta_{\mathrm{curr}})\|^2 +
\frac{L_{\mathrm{sm}}}{2} \sum_j \eta_j^2 (G^2 + \sigma^2)$. -/
theorem condExp_descent_lemma_sharp {L : ℕ} {d : Fin L → ℕ}
    {Ω : Type*} {m m0 : MeasurableSpace Ω}
    (hm : m ≤ m0) {P : Measure[m0] Ω} [SigmaFinite (P.trim hm)]
    {L_sm G σ : ℝ} {f : LayerParamSpace d → ℝ}
    {grad_f : LayerParamSpace d → LayerParamSpace d}
    (hsmooth : TauCeti.HasLipschitzGrad L_sm f grad_f)
    (θ_curr θ_next g_curr : Ω → LayerParamSpace d)
    (η : Fin L → Ω → ℝ)
    (hstep : ∀ ω, ∀ j : Fin L, (θ_next ω).ofLp j = (θ_curr ω).ofLp j - η j ω • (g_curr ω).ofLp j)
    (hf0_meas : StronglyMeasurable[m] (fun ω ↦ f (θ_curr ω)))
    (hint_f0 : Integrable (fun ω ↦ f (θ_curr ω)) P)
    (hint_f1 : Integrable (fun ω ↦ f (θ_next ω)) P)
    (hint_cross : ∀ j, Integrable (fun ω ↦ η j ω *
      inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j)) P)
    (hint_g2 : ∀ j, Integrable (fun ω ↦ (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2) P)
    (hunbiased_ce : ∀ j : Fin L,
      P[fun ω ↦ η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j) | m] =ᵐ[P]
        fun ω ↦ η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2)
    (hmoment_ce : ∀ j : Fin L,
      P[fun ω ↦ (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2 | m] ≤ᵐ[P]
        fun ω ↦ (η j ω) ^ 2 * (G ^ 2 + σ ^ 2)) :
    P[fun ω ↦ f (θ_next ω) | m] ≤ᵐ[P]
      fun ω ↦ f (θ_curr ω) -
        ∑ j : Fin L, η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 +
        (L_sm / 2) * ∑ j : Fin L, (η j ω) ^ 2 * (G ^ 2 + σ ^ 2) := by
  have hpt : ∀ ω, f (θ_next ω) ≤ f (θ_curr ω) -
      ∑ j : Fin L, η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j) +
      (L_sm / 2) * ∑ j : Fin L, (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2 :=
    fun ω ↦ one_step_smooth_layer_bound hsmooth (θ_curr ω) (θ_next ω) (g_curr ω)
      (fun j ↦ η j ω) (hstep ω)
  have hint_sum1 : Integrable (fun ω ↦ ∑ j : Fin L,
      η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j)) P :=
    integrable_finset_sum_descent _ _ fun j _ ↦ hint_cross j
  have hint_sum2 : Integrable (fun ω ↦
      (L_sm / 2) * ∑ j : Fin L, (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2) P :=
    (integrable_finset_sum_descent _ _ fun j _ ↦ hint_g2 j).const_mul _
  have hce_mono := condExp_mono (m := m) hint_f1 ((hint_f0.sub hint_sum1).add hint_sum2)
    (ae_of_all _ hpt)
  have hce_add := condExp_add (hint_f0.sub hint_sum1) hint_sum2 m
  have hce_sub := condExp_sub hint_f0 hint_sum1 m
  have hce_f0 : P[fun ω ↦ f (θ_curr ω) | m] = fun ω ↦ f (θ_curr ω) :=
    condExp_of_stronglyMeasurable hm hf0_meas hint_f0
  have hce_s1 : P[fun ω ↦ ∑ j : Fin L,
      η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j) | m] =ᵐ[P]
      fun ω ↦ ∑ j : Fin L, η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 := by
    calc
      P[fun ω ↦ ∑ j : Fin L,
          η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j) | m]
        =ᵐ[P] ∑ j : Fin L, P[fun ω ↦ η j ω *
            inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j) | m] :=
          condExp_finset_sum_aux Finset.univ fun j _ ↦ hint_cross j
      _ =ᵐ[P] fun ω ↦ ∑ j : Fin L, η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 := by
          have hall : ∀ j ∈ (Finset.univ : Finset (Fin L)),
              P[fun ω ↦ η j ω *
                  inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j) | m] =ᵐ[P]
                fun ω ↦ η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 := fun j _ ↦ hunbiased_ce j
          filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hall] with ω hω
          simp [Finset.sum_apply, hω]
  have hce_s2 : P[fun ω ↦ (L_sm / 2) * ∑ j : Fin L,
      (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2 | m] ≤ᵐ[P]
      fun ω ↦ (L_sm / 2) * ∑ j : Fin L, (η j ω) ^ 2 * (G ^ 2 + σ ^ 2) := by
    have hsmul := condExp_smul (μ := P) (L_sm / 2)
      (fun ω ↦ ∑ j : Fin L, (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2) m
    have hsum := condExp_finset_sum_aux (m := m) Finset.univ fun j _ ↦ hint_g2 j
    have hall : ∀ j ∈ (Finset.univ : Finset (Fin L)),
        P[fun ω ↦ (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2 | m] ≤ᵐ[P]
          fun ω ↦ (η j ω) ^ 2 * (G ^ 2 + σ ^ 2) := fun j _ ↦ hmoment_ce j
    filter_upwards [hsmul, hsum, (ae_ball_iff (Finset.countable_toSet _)).mpr hall]
      with ω h1 h2 h3
    have h1' : P[fun ω ↦ (L_sm / 2) * ∑ j : Fin L, (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2 | m] ω =
        (L_sm / 2) * P[fun ω ↦ ∑ j : Fin L, (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2 | m] ω := h1
    rw [h1', h2, Finset.sum_apply]
    have hL_nonneg : 0 ≤ L_sm / 2 := div_nonneg hsmooth.nonneg (by norm_num)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ h3 j hj) hL_nonneg
  filter_upwards [hce_mono, hce_add, hce_sub, hce_s1, hce_s2] with ω h1 h2 h3 h4 h5
  rw [h2, Pi.add_apply, h3, Pi.sub_apply, hce_f0, h4] at h1
  linarith

/-- **Lemma 2 (`root.tex:460–507`), conditional expectation form with paper constants**: With
respect to a sub-σ-algebra `m ≤ m0`, assuming the compatibility conditions `c_Γ ≤ 2 * C_Δ` and
`L_sm * c_Γ ^ 2 ≤ 2 * C_Δ ^ 2` required for the paper's rescaled constants `c_Γ / (2 * C_Δ)` and
`C_Δ ^ 2 / c_Γ ^ 2` (see `condExp_descent_lemma_sharp` for the unconditioned `(1, L_sm / 2)` form):
$P[f(\theta_{\mathrm{next}}) \mid m] \le_{\mathrm{a.e.}} f(\theta_{\mathrm{curr}}) -
\sum_j \eta_j \frac{c_\Gamma}{2 C_\Delta} \|\nabla^j f(\theta_{\mathrm{curr}})\|^2 +
\sum_j \eta_j^2 \frac{C_\Delta^2}{c_\Gamma^2}(G^2 + \sigma^2)$. -/
theorem condExp_descent_lemma {L : ℕ} {d : Fin L → ℕ} {Ω : Type*} {m m0 : MeasurableSpace Ω}
    (hm : m ≤ m0) {P : Measure[m0] Ω} [SigmaFinite (P.trim hm)]
    {L_sm c_Γ C_Δ G σ : ℝ} {f : LayerParamSpace d → ℝ}
    {grad_f : LayerParamSpace d → LayerParamSpace d}
    (hsmooth : TauCeti.HasLipschitzGrad L_sm f grad_f)
    (θ_curr θ_next g_curr : Ω → LayerParamSpace d)
    (η : Fin L → Ω → ℝ)
    (hstep : ∀ ω, ∀ j : Fin L, (θ_next ω).ofLp j = (θ_curr ω).ofLp j - η j ω • (g_curr ω).ofLp j)
    (hη_nonneg : ∀ j ω, 0 ≤ η j ω)
    (hcΓ : 0 < c_Γ) (hCΔ : 0 < C_Δ) (hcoeff1 : c_Γ ≤ 2 * C_Δ)
    (hcoeff2 : L_sm * c_Γ ^ 2 ≤ 2 * C_Δ ^ 2)
    (hf0_meas : StronglyMeasurable[m] (fun ω ↦ f (θ_curr ω)))
    (hint_f0 : Integrable (fun ω ↦ f (θ_curr ω)) P)
    (hint_f1 : Integrable (fun ω ↦ f (θ_next ω)) P)
    (hint_cross : ∀ j, Integrable (fun ω ↦ η j ω *
      inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j)) P)
    (hint_g2 : ∀ j, Integrable (fun ω ↦ (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2) P)
    (hunbiased_ce : ∀ j : Fin L,
      P[fun ω ↦ η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j) | m] =ᵐ[P]
        fun ω ↦ η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2)
    (hmoment_ce : ∀ j : Fin L,
      P[fun ω ↦ (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2 | m] ≤ᵐ[P]
        fun ω ↦ (η j ω) ^ 2 * (G ^ 2 + σ ^ 2)) :
    P[fun ω ↦ f (θ_next ω) | m] ≤ᵐ[P]
      fun ω ↦ f (θ_curr ω) -
        ∑ j : Fin L, η j ω * (c_Γ / (2 * C_Δ)) * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 +
        ∑ j : Fin L, (η j ω) ^ 2 * (C_Δ ^ 2 / c_Γ ^ 2) * (G ^ 2 + σ ^ 2) := by
  have hsharp := condExp_descent_lemma_sharp hm hsmooth θ_curr θ_next g_curr η hstep
    hf0_meas hint_f0 hint_f1 hint_cross hint_g2 hunbiased_ce hmoment_ce
  filter_upwards [hsharp] with ω hω
  have hterm1 : ∑ j : Fin L, η j ω * (c_Γ / (2 * C_Δ)) * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 ≤
      ∑ j : Fin L, η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hfac : c_Γ / (2 * C_Δ) ≤ 1 := (div_le_one (by positivity)).mpr hcoeff1
    have hnn : 0 ≤ η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 :=
      mul_nonneg (hη_nonneg j ω) (sq_nonneg _)
    nlinarith
  have hterm2 : (L_sm / 2) * ∑ j : Fin L, (η j ω) ^ 2 * (G ^ 2 + σ ^ 2) ≤
      ∑ j : Fin L, (η j ω) ^ 2 * (C_Δ ^ 2 / c_Γ ^ 2) * (G ^ 2 + σ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hfac : L_sm / 2 ≤ C_Δ ^ 2 / c_Γ ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hcΓ)]
      linarith
    have hnn : 0 ≤ (η j ω) ^ 2 * (G ^ 2 + σ ^ 2) := by
      have : 0 ≤ G ^ 2 + σ ^ 2 := by positivity
      exact mul_nonneg (sq_nonneg _) this
    nlinarith
  linarith

/-- **Lemma 2 (`root.tex:460–507`), sharp unconditional expectation form**: Without rescaling by
`c_Γ / (2 * C_Δ)` or `C_Δ ^ 2 / c_Γ ^ 2` (and hence without `hcoeff1`/`hcoeff2`), taking total
expectation gives the exact $L_{\mathrm{sm}}$-smoothness descent bound:
$\mathbb{E}[f(\theta_{\mathrm{next}})] \le \mathbb{E}[f(\theta_{\mathrm{curr}})] -
\mathbb{E}[\sum_j \eta_j \|\nabla^j f(\theta_{\mathrm{curr}})\|^2] +
\frac{L_{\mathrm{sm}}}{2}\mathbb{E}[\sum_j \eta_j^2 (G^2 + \sigma^2)]$. -/
theorem expected_descent_lemma_sharp {L : ℕ} {d : Fin L → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {L_sm G σ : ℝ} {f : LayerParamSpace d → ℝ}
    {grad_f : LayerParamSpace d → LayerParamSpace d}
    (hsmooth : TauCeti.HasLipschitzGrad L_sm f grad_f)
    (θ_curr θ_next g_curr : Ω → LayerParamSpace d)
    (η : Fin L → Ω → ℝ)
    (hstep : ∀ ω, ∀ j : Fin L, (θ_next ω).ofLp j = (θ_curr ω).ofLp j - η j ω • (g_curr ω).ofLp j)
    (hunbiased : ∀ j : Fin L,
      ∫ ω, η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j) ∂P =
        ∫ ω, η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 ∂P)
    (hmoment : ∀ j : Fin L,
      ∫ ω, (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2 ∂P ≤
        ∫ ω, (η j ω) ^ 2 * (G ^ 2 + σ ^ 2) ∂P)
    (hint_f0 : Integrable (fun ω ↦ f (θ_curr ω)) P)
    (hint_f1 : Integrable (fun ω ↦ f (θ_next ω)) P)
    (hint_cross : ∀ j, Integrable (fun ω ↦ η j ω *
      inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j)) P)
    (hint_g2 : ∀ j, Integrable (fun ω ↦ (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2) P)
    (hint_grad_j : ∀ j, Integrable (fun ω ↦ η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2) P)
    (hint_eta2_j : ∀ j, Integrable (fun ω ↦ (η j ω) ^ 2) P) :
    ∫ ω, f (θ_next ω) ∂P ≤
      ∫ ω, f (θ_curr ω) ∂P -
        ∫ ω, ∑ j : Fin L, η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 ∂P +
        ∫ ω, ∑ j : Fin L, (η j ω) ^ 2 * (L_sm / 2) * (G ^ 2 + σ ^ 2) ∂P := by
  have hpt : ∀ ω, f (θ_next ω) ≤ f (θ_curr ω) -
      ∑ j : Fin L, η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j) +
      (L_sm / 2) * ∑ j : Fin L, (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2 :=
    fun ω ↦ one_step_smooth_layer_bound hsmooth (θ_curr ω) (θ_next ω) (g_curr ω)
      (fun j ↦ η j ω) (hstep ω)
  have hint_sum1 : Integrable (fun ω ↦ ∑ j : Fin L,
      η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j)) P :=
    integrable_finset_sum_descent _ _ fun j _ ↦ hint_cross j
  have hint_sum2 : Integrable (fun ω ↦
      (L_sm / 2) * ∑ j : Fin L, (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2) P :=
    (integrable_finset_sum_descent _ _ fun j _ ↦ hint_g2 j).const_mul _
  have hint_rhs : Integrable (fun ω ↦ f (θ_curr ω) -
      ∑ j : Fin L, η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j) +
      (L_sm / 2) * ∑ j : Fin L, (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2) P :=
    (hint_f0.sub hint_sum1).add hint_sum2
  have hint_ineq := integral_mono hint_f1 hint_rhs hpt
  have hrhs_eq : ∫ ω, (f (θ_curr ω) -
      ∑ j : Fin L, η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j) +
      (L_sm / 2) * ∑ j : Fin L, (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2) ∂P =
      ∫ ω, f (θ_curr ω) ∂P -
        ∑ j : Fin L, ∫ ω, η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j) ∂P +
        (L_sm / 2) * ∑ j : Fin L, ∫ ω, (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2 ∂P := by
    rw [integral_add (f := fun ω ↦ f (θ_curr ω) -
          ∑ j : Fin L, η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j))
          (g := fun ω ↦ (L_sm / 2) * ∑ j : Fin L, (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2)
          (hint_f0.sub hint_sum1) hint_sum2,
        integral_sub (f := fun ω ↦ f (θ_curr ω))
          (g := fun ω ↦ ∑ j : Fin L,
            η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j))
          hint_f0 hint_sum1,
        integral_const_mul,
        ← finset_sum_integral_descent _ _ fun j _ ↦ hint_cross j,
        ← finset_sum_integral_descent _ _ fun j _ ↦ hint_g2 j]
  rw [hrhs_eq] at hint_ineq
  simp_rw [hunbiased] at hint_ineq
  rw [finset_sum_integral_descent _ _ fun j _ ↦ hint_grad_j j] at hint_ineq
  have hL_nonneg : 0 ≤ L_sm / 2 := div_nonneg hsmooth.nonneg (by norm_num)
  have hstep1 : (L_sm / 2) * ∑ j : Fin L, ∫ ω, (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2 ∂P ≤
      (L_sm / 2) * ∑ j : Fin L, ∫ ω, (η j ω) ^ 2 * (G ^ 2 + σ ^ 2) ∂P :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hmoment j) hL_nonneg
  have hstep2 : (L_sm / 2) * ∑ j : Fin L, ∫ ω, (η j ω) ^ 2 * (G ^ 2 + σ ^ 2) ∂P =
      ∫ ω, ∑ j : Fin L, (η j ω) ^ 2 * (L_sm / 2) * (G ^ 2 + σ ^ 2) ∂P := by
    rw [finset_sum_integral_descent _ _ fun j _ ↦ (hint_eta2_j j).mul_const (G ^ 2 + σ ^ 2),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- **Lemma 2 (`root.tex:460–507`), unconditional expectation form with paper constants**: Taking
total expectation under `c_Γ ≤ 2 * C_Δ` and `L_sm * c_Γ ^ 2 ≤ 2 * C_Δ ^ 2` gives the one-step
expected objective decrease bound with the paper's rescaled constants `c_Γ / (2 * C_Δ)` and
`C_Δ ^ 2 / c_Γ ^ 2` used to telescope Theorem 3 (`root.tex:510–593`). -/
theorem expected_descent_lemma {L : ℕ} {d : Fin L → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {L_sm c_Γ C_Δ G σ : ℝ} {f : LayerParamSpace d → ℝ}
    {grad_f : LayerParamSpace d → LayerParamSpace d}
    (hsmooth : TauCeti.HasLipschitzGrad L_sm f grad_f)
    (θ_curr θ_next g_curr : Ω → LayerParamSpace d)
    (η : Fin L → Ω → ℝ)
    (hstep : ∀ ω, ∀ j : Fin L, (θ_next ω).ofLp j = (θ_curr ω).ofLp j - η j ω • (g_curr ω).ofLp j)
    (hη_nonneg : ∀ j ω, 0 ≤ η j ω)
    (hcΓ : 0 < c_Γ) (hCΔ : 0 < C_Δ) (hcoeff1 : c_Γ ≤ 2 * C_Δ)
    (hcoeff2 : L_sm * c_Γ ^ 2 ≤ 2 * C_Δ ^ 2)
    (hunbiased : ∀ j : Fin L,
      ∫ ω, η j ω * inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j) ∂P =
        ∫ ω, η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 ∂P)
    (hmoment : ∀ j : Fin L,
      ∫ ω, (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2 ∂P ≤
        ∫ ω, (η j ω) ^ 2 * (G ^ 2 + σ ^ 2) ∂P)
    (hint_f0 : Integrable (fun ω ↦ f (θ_curr ω)) P)
    (hint_f1 : Integrable (fun ω ↦ f (θ_next ω)) P)
    (hint_cross : ∀ j, Integrable (fun ω ↦ η j ω *
      inner ℝ ((grad_f (θ_curr ω)).ofLp j) ((g_curr ω).ofLp j)) P)
    (hint_g2 : ∀ j, Integrable (fun ω ↦ (η j ω) ^ 2 * ‖(g_curr ω).ofLp j‖ ^ 2) P)
    (hint_grad_j : ∀ j, Integrable (fun ω ↦ η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2) P)
    (hint_eta2_j : ∀ j, Integrable (fun ω ↦ (η j ω) ^ 2) P) :
    ∫ ω, f (θ_next ω) ∂P ≤
      ∫ ω, f (θ_curr ω) ∂P -
        ∫ ω, ∑ j : Fin L, η j ω * (c_Γ / (2 * C_Δ)) * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 ∂P +
        ∫ ω, ∑ j : Fin L, (η j ω) ^ 2 * (C_Δ ^ 2 / c_Γ ^ 2) * (G ^ 2 + σ ^ 2) ∂P := by
  have hsharp := expected_descent_lemma_sharp hsmooth θ_curr θ_next g_curr η hstep hunbiased
    hmoment hint_f0 hint_f1 hint_cross hint_g2 hint_grad_j hint_eta2_j
  have hint_grad_scaled : Integrable (fun ω ↦ ∑ j : Fin L,
      η j ω * (c_Γ / (2 * C_Δ)) * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2) P := by
    refine integrable_finset_sum_descent _ _ fun j _ ↦ ?_
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (hint_grad_j j).mul_const (c_Γ / (2 * C_Δ))
  have hint_grad_unscaled : Integrable (fun ω ↦ ∑ j : Fin L,
      η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2) P :=
    integrable_finset_sum_descent _ _ fun j _ ↦ hint_grad_j j
  have hgrad_scale : ∫ ω, ∑ j : Fin L,
      η j ω * (c_Γ / (2 * C_Δ)) * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 ∂P ≤
      ∫ ω, ∑ j : Fin L, η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 ∂P := by
    refine integral_mono hint_grad_scaled hint_grad_unscaled fun ω ↦ ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hfac : c_Γ / (2 * C_Δ) ≤ 1 := (div_le_one (by positivity)).mpr hcoeff1
    have hnn : 0 ≤ η j ω * ‖(grad_f (θ_curr ω)).ofLp j‖ ^ 2 :=
      mul_nonneg (hη_nonneg j ω) (sq_nonneg _)
    nlinarith
  have hint_step_sharp : Integrable (fun ω ↦ ∑ j : Fin L,
      (η j ω) ^ 2 * (L_sm / 2) * (G ^ 2 + σ ^ 2)) P := by
    refine integrable_finset_sum_descent _ _ fun j _ ↦ ?_
    simpa [mul_assoc] using (hint_eta2_j j).mul_const ((L_sm / 2) * (G ^ 2 + σ ^ 2))
  have hint_step_scaled : Integrable (fun ω ↦ ∑ j : Fin L,
      (η j ω) ^ 2 * (C_Δ ^ 2 / c_Γ ^ 2) * (G ^ 2 + σ ^ 2)) P := by
    refine integrable_finset_sum_descent _ _ fun j _ ↦ ?_
    simpa [mul_assoc] using (hint_eta2_j j).mul_const ((C_Δ ^ 2 / c_Γ ^ 2) * (G ^ 2 + σ ^ 2))
  have hstep_scale : ∫ ω, ∑ j : Fin L, (η j ω) ^ 2 * (L_sm / 2) * (G ^ 2 + σ ^ 2) ∂P ≤
      ∫ ω, ∑ j : Fin L, (η j ω) ^ 2 * (C_Δ ^ 2 / c_Γ ^ 2) * (G ^ 2 + σ ^ 2) ∂P := by
    refine integral_mono hint_step_sharp hint_step_scaled fun ω ↦ ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hfac : L_sm / 2 ≤ C_Δ ^ 2 / c_Γ ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hcΓ)]
      linarith
    have hnn : 0 ≤ (η j ω) ^ 2 * (G ^ 2 + σ ^ 2) := by
      have : 0 ≤ G ^ 2 + σ ^ 2 := by positivity
      exact mul_nonneg (sq_nonneg _) this
    nlinarith
  linarith

end Papers.arxiv_2503_13764
