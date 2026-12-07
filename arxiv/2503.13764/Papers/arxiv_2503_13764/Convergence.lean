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

public import Papers.arxiv_2503_13764.BoundsAndDescent

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convergence Analysis of 2SEDFOSGD in the Convex and Polyak–Łojasiewicz Settings

Formalization of Section 4.3 (`root.tex:508–593`) of `arXiv:2503.13764v2`:

- **Telescoped Weighted Gradient-Norm Bound (`weighted_grad_norm_sq_sum_bound`)**: Summing the
  one-step descent inequality (Lemma 2) from $t = 1$ to $T$ yields
  $C_1 \sum_{t=1}^T \mathbb{E}[\sum_j \eta_t^j \|\nabla^j f(\theta^t)\|^2] \le
  \mathbb{E}[f(\theta^1) - f_\star] + C_2 L (C_\Delta / c_\Gamma)^2 \mu_0^2 (1 + \log T)$.
- **Repaired Theorem 3 (`root.tex:510–593`) — Stationarity Rate
  (`min_expected_grad_norm_sq_bound`, `min_expected_grad_norm_sq_bound_of_smooth`)**: Combining
  the weighted sum with $\eta_t^j \ge \mu_t (c_\Delta / C_\Gamma)$ and
  $\sum_{t=1}^T \mu_t \ge 2\mu_0(\sqrt{T} - 1)$ proves
  $\min_{1 \le s \le T} \mathbb{E}[\|\nabla f(\theta^s)\|^2] =
  \mathcal{O}((1 + \log T) / \sqrt{T})$.
- **Repaired Theorem 3 (`root.tex:510–593`) — Function-Value Gap Under Polyak–Łojasiewicz /
  Strong Convexity (`min_expected_suboptimality_pl`, `min_expected_suboptimality_pl_of_smooth`)**:
  Under the error bound
  $\frac{1}{2}\|\nabla f(\theta)\|^2 \ge \mu_{\mathrm{PL}}(f(\theta) - f_\star)$,
  $\min_{1 \le s \le T} \mathbb{E}[f(\theta^s) - f_\star] = \mathcal{O}((1 + \log T) / \sqrt{T})$.
- **Repaired Theorem 3 (`root.tex:510–593`) — General Convex Function-Value Gap Under Uniform
  Layer Steps (`min_expected_suboptimality_uniform_lyapunov`)**: For general convex $f$ with uniform
  layer step sizes $\eta_t^j = \eta_t$ and bounded initial distance
  $\mathbb{E}[\|\theta^1 - \theta_\star\|^2]$, Lyapunov telescoping around $\theta_\star$ gives
  $\min_{1 \le s \le T} \mathbb{E}[f(\theta^s) - f_\star] = \mathcal{O}((1 + \log T) / \sqrt{T})$.
- **Asymptotic Vanishing (`tendsto_const_add_log_div_sqrt_sub_one_zero`)**: Proof that
  $(A + B(1 + \log T)) / (C(\sqrt{T} - 1)) \to 0$ as $T \to \infty$.

## Main declarations

- `Papers.arxiv_2503_13764.weighted_grad_norm_sq_sum_bound`
- `Papers.arxiv_2503_13764.min_expected_grad_norm_sq_bound`
- `Papers.arxiv_2503_13764.min_expected_grad_norm_sq_bound_of_smooth`
- `Papers.arxiv_2503_13764.min_expected_suboptimality_pl`
- `Papers.arxiv_2503_13764.min_expected_suboptimality_pl_of_smooth`
- `Papers.arxiv_2503_13764.min_expected_suboptimality_uniform_lyapunov`
- `Papers.arxiv_2503_13764.tendsto_const_add_log_div_sqrt_sub_one_zero`

## Source correspondence

- `root.tex`, Section 4.3, Theorem 3 (`lines 510–593`).
-/

public section

open Filter MeasureTheory BigOperators Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2503_13764

/-! ### Telescoping helpers and weighted gradient-norm sum bound -/

private lemma finset_Icc_one_succ_conv (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma telescope_Icc_one {u a b : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hstep : ∀ t ∈ Finset.Icc 1 T, u (t + 1) ≤ u t - a t + b t) :
    u (T + 1) + ∑ t ∈ Finset.Icc 1 T, a t ≤ u 1 + ∑ t ∈ Finset.Icc 1 T, b t := by
  induction T, hT using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have h1 := hstep 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    linarith
  | succ k hk ih =>
    rw [finset_Icc_one_succ_conv, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have ih' := ih fun t ht ↦ hstep t (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans (Nat.le_succ k)⟩)
    have hlast := hstep (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    linarith

private lemma inf'_mul_sum_le_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {w a : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) :
    (s.inf' hs a) * ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i * a i := by
  rw [mul_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le a hi) (hw i hi)

/-- **Telescoped Weighted Gradient-Norm Sum (`root.tex:545–557`)**: Summing the one-step
descent inequality (Lemma 2) from `t = 1` to `T` under `f_star ≤ f x` and step-size bracket
`η t j ω ≤ baseStepSize μ₀ t * (C_Δ / c_Γ)` gives:
$C_1 \sum_{t=1}^T \mathbb{E}[\sum_j \eta_t^j \|\nabla^j f(\theta^t)\|^2] \le
\mathbb{E}[f(\theta^1) - f_\star] + C_2 L (C_\Delta / c_\Gamma)^2 \mu_0^2 (1 + \log T)$. -/
theorem weighted_grad_norm_sq_sum_bound {L : ℕ} {d : Fin L → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : LayerParamSpace d → ℝ} {grad_f : LayerParamSpace d → LayerParamSpace d}
    (θ : ℕ → Ω → LayerParamSpace d) (η : ℕ → Fin L → Ω → ℝ)
    {f_star C₁ C₂ μ₀ c_Γ C_Δ : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hC₂ : 0 ≤ C₂) (hcΓ : 0 < c_Γ) (hCΔ : 0 < C_Δ)
    (hf_min : ∀ x, f_star ≤ f x)
    (hη_nonneg : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L, ∀ ω, 0 ≤ η t j ω)
    (hη_hi : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L, ∀ ω,
      η t j ω ≤ baseStepSize μ₀ t * (C_Δ / c_Γ))
    (hint_f : ∀ t ∈ Finset.Icc 1 (T + 1), Integrable (fun ω ↦ f (θ t ω)) P)
    (hint_s : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ∑ j : Fin L, (η t j ω) ^ 2 * C₂) P)
    (hdescent : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, f (θ (t + 1) ω) ∂P ≤
        ∫ ω, f (θ t ω) ∂P -
          ∫ ω, ∑ j : Fin L, η t j ω * C₁ * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P +
          ∫ ω, ∑ j : Fin L, (η t j ω) ^ 2 * C₂ ∂P) :
    C₁ * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ∑ j : Fin L, η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P ≤
      ∫ ω, (f (θ 1 ω) - f_star) ∂P +
        C₂ * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * μ₀ ^ 2 * (1 + Real.log (T : ℝ)) := by
  have hstep_sub : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, (f (θ (t + 1) ω) - f_star) ∂P ≤
        ∫ ω, (f (θ t ω) - f_star) ∂P -
          C₁ * ∫ ω, ∑ j : Fin L, η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P +
          ∫ ω, ∑ j : Fin L, (η t j ω) ^ 2 * C₂ ∂P := by
    intro t ht
    have ht1 : t ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans (Nat.le_succ T)⟩
    have ht2 : t + 1 ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨by omega, Nat.add_le_add_right (Finset.mem_Icc.mp ht).2 1⟩
    rw [integral_sub (hint_f (t + 1) ht2) (integrable_const f_star),
      integral_sub (hint_f t ht1) (integrable_const f_star)]
    have hd := hdescent t ht
    have hpull : ∫ ω, ∑ j : Fin L, η t j ω * C₁ * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P =
        C₁ * ∫ ω, ∑ j : Fin L, η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have htel := telescope_Icc_one (u := fun t ↦ ∫ ω, (f (θ t ω) - f_star) ∂P) hT hstep_sub
  have hfinal_nonneg : 0 ≤ ∫ ω, (f (θ (T + 1) ω) - f_star) ∂P :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hf_min _)
  have herr_sum : ∑ t ∈ Finset.Icc 1 T, ∫ ω, ∑ j : Fin L, (η t j ω) ^ 2 * C₂ ∂P ≤
      C₂ * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * μ₀ ^ 2 * (1 + Real.log (T : ℝ)) := by
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        ∫ ω, ∑ j : Fin L, (η t j ω) ^ 2 * C₂ ∂P ≤
          C₂ * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * (baseStepSize μ₀ t) ^ 2 := by
      intro t ht
      have hpt : ∀ ω, ∑ j : Fin L, (η t j ω) ^ 2 * C₂ ≤
          C₂ * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * (baseStepSize μ₀ t) ^ 2 := by
        intro ω
        have hsum_le : ∑ j : Fin L, (η t j ω) ^ 2 * C₂ ≤
            ∑ _j : Fin L, (baseStepSize μ₀ t * (C_Δ / c_Γ)) ^ 2 * C₂ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hsq : (η t j ω) ^ 2 ≤ (baseStepSize μ₀ t * (C_Δ / c_Γ)) ^ 2 :=
            pow_le_pow_left₀ (hη_nonneg t ht j ω) (hη_hi t ht j ω) 2
          exact mul_le_mul_of_nonneg_right hsq hC₂
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
        linarith [show (L : ℝ) * ((baseStepSize μ₀ t * (C_Δ / c_Γ)) ^ 2 * C₂) =
          C₂ * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * (baseStepSize μ₀ t) ^ 2 by ring]
      have hconst : ∫ _ω : Ω, C₂ * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * (baseStepSize μ₀ t) ^ 2 ∂P =
          C₂ * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * (baseStepSize μ₀ t) ^ 2 := by simp
      rw [← hconst]
      exact integral_mono (hint_s t ht) (integrable_const _) hpt
    calc
      ∑ t ∈ Finset.Icc 1 T, ∫ ω, ∑ j : Fin L, (η t j ω) ^ 2 * C₂ ∂P
        ≤ ∑ t ∈ Finset.Icc 1 T, C₂ * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * (baseStepSize μ₀ t) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = C₂ * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * ∑ t ∈ Finset.Icc 1 T, (baseStepSize μ₀ t) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ C₂ * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * (μ₀ ^ 2 * (1 + Real.log (T : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_baseStepSize_sq_le μ₀ hT) (by positivity)
      _ = C₂ * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * μ₀ ^ 2 * (1 + Real.log (T : ℝ)) := by ring
  rw [← Finset.mul_sum] at htel
  linarith

/-- **Repaired Theorem 3 — Stationarity Rate (`root.tex:510–593`)**: Under the lower step-size
bracket `baseStepSize μ₀ t * (c_Δ / C_Γ) ≤ η t j ω`, for every `T ≥ 2`:
$\min_{1 \le s \le T} \mathbb{E}[\|\nabla f(\theta^s)\|^2] \le
\frac{\mathbb{E}[f(\theta^1) - f_\star] + C_2 L (C_\Delta / c_\Gamma)^2 \mu_0^2 (1 + \log T)}
{2 C_1 \mu_0 (c_\Delta / C_\Gamma) (\sqrt{T} - 1)}$. -/
theorem min_expected_grad_norm_sq_bound {L : ℕ} {d : Fin L → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : LayerParamSpace d → ℝ} {grad_f : LayerParamSpace d → LayerParamSpace d}
    (θ : ℕ → Ω → LayerParamSpace d) (η : ℕ → Fin L → Ω → ℝ)
    {f_star C₁ C₂ μ₀ c_Γ C_Γ c_Δ C_Δ : ℝ} {T : ℕ} (hT : 2 ≤ T)
    (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hμ₀ : 0 < μ₀)
    (hcΓ : 0 < c_Γ) (hCΓ : 0 < C_Γ) (hcΔ : 0 < c_Δ) (hCΔ : 0 < C_Δ)
    (hf_min : ∀ x, f_star ≤ f x)
    (hη_lo : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L, ∀ ω,
      baseStepSize μ₀ t * (c_Δ / C_Γ) ≤ η t j ω)
    (hη_hi : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L, ∀ ω,
      η t j ω ≤ baseStepSize μ₀ t * (C_Δ / c_Γ))
    (hint_f : ∀ t ∈ Finset.Icc 1 (T + 1), Integrable (fun ω ↦ f (θ t ω)) P)
    (hint_grad_norm : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖grad_f (θ t ω)‖ ^ 2) P)
    (hint_g : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ∑ j : Fin L, η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2) P)
    (hint_s : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ∑ j : Fin L, (η t j ω) ^ 2 * C₂) P)
    (hdescent : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, f (θ (t + 1) ω) ∂P ≤
        ∫ ω, f (θ t ω) ∂P -
          ∫ ω, ∑ j : Fin L, η t j ω * C₁ * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P +
          ∫ ω, ∑ j : Fin L, (η t j ω) ^ 2 * C₂ ∂P) :
    (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun s ↦ ∫ ω, ‖grad_f (θ s ω)‖ ^ 2 ∂P) ≤
      (∫ ω, (f (θ 1 ω) - f_star) ∂P +
        C₂ * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * μ₀ ^ 2 * (1 + Real.log (T : ℝ))) /
        (2 * C₁ * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1)) := by
  have hT1 : 1 ≤ T := by omega
  have hη_nonneg : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L, ∀ ω, 0 ≤ η t j ω := by
    intro t ht j ω
    have h1 := hη_lo t ht j ω
    have h2 : 0 ≤ baseStepSize μ₀ t * (c_Δ / C_Γ) :=
      mul_nonneg (baseStepSize_nonneg hμ₀.le t) (by positivity)
    linarith
  have htel := weighted_grad_norm_sq_sum_bound θ η hT1 hC₂ hcΓ hCΔ hf_min
    hη_nonneg hη_hi hint_f hint_s hdescent
  have hlow_sum : 2 * C₁ * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1) *
      (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
        (fun s ↦ ∫ ω, ‖grad_f (θ s ω)‖ ^ 2 ∂P) ≤
      C₁ * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ∑ j : Fin L, η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P := by
    have hstep_low : ∀ t ∈ Finset.Icc 1 T,
        (baseStepSize μ₀ t * (c_Δ / C_Γ)) * ∫ ω, ‖grad_f (θ t ω)‖ ^ 2 ∂P ≤
          ∫ ω, ∑ j : Fin L, η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P := by
      intro t ht
      rw [← integral_const_mul]
      refine integral_mono ((hint_grad_norm t ht).const_mul _) (hint_g t ht) fun ω ↦ ?_
      have hnorm_sq : ‖grad_f (θ t ω)‖ ^ 2 =
          ∑ j : Fin L, ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
      rw [hnorm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hη_lo t ht j ω) (sq_nonneg _)
    have hsum1 : ∑ t ∈ Finset.Icc 1 T,
        (baseStepSize μ₀ t * (c_Δ / C_Γ)) * ∫ ω, ‖grad_f (θ t ω)‖ ^ 2 ∂P ≤
        ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ∑ j : Fin L, η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P :=
      Finset.sum_le_sum hstep_low
    have hinf := inf'_mul_sum_le_sum (Finset.Icc 1 T)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
      (w := fun t ↦ baseStepSize μ₀ t * (c_Δ / C_Γ))
      (a := fun s ↦ ∫ ω, ‖grad_f (θ s ω)‖ ^ 2 ∂P)
      (fun t _ ↦ mul_nonneg (baseStepSize_nonneg hμ₀.le t) (by positivity))
    have hmu_ge : 2 * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1) ≤
        ∑ t ∈ Finset.Icc 1 T, baseStepSize μ₀ t * (c_Δ / C_Γ) := by
      rw [← Finset.sum_mul]
      have h1 := sum_baseStepSize_ge hμ₀.le hT1
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ c_Δ / C_Γ by positivity)
      linarith [show 2 * μ₀ * (Real.sqrt (T : ℝ) - 1) * (c_Δ / C_Γ) =
        2 * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1) by ring]
    have hinf_nonneg : 0 ≤ (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
        (fun s ↦ ∫ ω, ‖grad_f (θ s ω)‖ ^ 2 ∂P) := by
      refine Finset.le_inf' _ _ fun s _ ↦ ?_
      exact integral_nonneg fun ω ↦ sq_nonneg _
    have hprod1 : (2 * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1)) *
        (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
          (fun s ↦ ∫ ω, ‖grad_f (θ s ω)‖ ^ 2 ∂P) ≤
        (∑ t ∈ Finset.Icc 1 T, baseStepSize μ₀ t * (c_Δ / C_Γ)) *
          (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
            (fun s ↦ ∫ ω, ‖grad_f (θ s ω)‖ ^ 2 ∂P) :=
      mul_le_mul_of_nonneg_right hmu_ge hinf_nonneg
    have hcombined : (2 * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1)) *
        (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
          (fun s ↦ ∫ ω, ‖grad_f (θ s ω)‖ ^ 2 ∂P) ≤
        ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ∑ j : Fin L, η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P :=
      hprod1.trans ((mul_comm _ _).le.trans (hinf.trans hsum1))
    have hscaled := mul_le_mul_of_nonneg_left hcombined hC₁.le
    linarith [show C₁ * ((2 * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1)) *
        (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
          (fun s ↦ ∫ ω, ‖grad_f (θ s ω)‖ ^ 2 ∂P)) =
      2 * C₁ * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1) *
        (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
          (fun s ↦ ∫ ω, ‖grad_f (θ s ω)‖ ^ 2 ∂P) by ring]
  have hsqrt_gt1 : 1 < Real.sqrt (T : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hdenom_pos : 0 < 2 * C₁ * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1) := by
    have : 0 < Real.sqrt (T : ℝ) - 1 := by linarith
    positivity
  rw [le_div_iff₀ hdenom_pos]
  linarith

private lemma integrable_finset_sum_conv {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) (φ : α → Ω → ℝ) (hφ : ∀ a ∈ s, Integrable (φ a) P) :
    Integrable (fun ω ↦ ∑ a ∈ s, φ a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))

/-- **Repaired Theorem 3 — End-to-End Stationarity Rate (`root.tex:510–593`)**: Combines
`expected_descent_lemma_sharp` directly with `min_expected_grad_norm_sq_bound` (no `hcoeff1` or
`hcoeff2` side conditions required):
$\min_{1 \le s \le T} \mathbb{E}[\|\nabla f(\theta^s)\|^2] \le
\frac{\mathbb{E}[f(\theta^1) - f_\star] +
\frac{L_{\mathrm{sm}}}{2}(G^2 + \sigma^2) L (C_\Delta / c_\Gamma)^2 \mu_0^2 (1 + \log T)}
{2 \mu_0 (c_\Delta / C_\Gamma) (\sqrt{T} - 1)}$. -/
theorem min_expected_grad_norm_sq_bound_of_smooth {L : ℕ} {d : Fin L → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L_sm : ℝ} {f : LayerParamSpace d → ℝ} {grad_f : LayerParamSpace d → LayerParamSpace d}
    (hsmooth : TauCeti.HasLipschitzGrad L_sm f grad_f)
    (θ g_seq : ℕ → Ω → LayerParamSpace d) (η : ℕ → Fin L → Ω → ℝ)
    {f_star G σ μ₀ c_Γ C_Γ c_Δ C_Δ : ℝ} {T : ℕ} (hT : 2 ≤ T)
    (hμ₀ : 0 < μ₀) (hcΓ : 0 < c_Γ) (hCΓ : 0 < C_Γ) (hcΔ : 0 < c_Δ) (hCΔ : 0 < C_Δ)
    (hf_min : ∀ x, f_star ≤ f x)
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ∀ j : Fin L,
      (θ (t + 1) ω).ofLp j = (θ t ω).ofLp j - η t j ω • (g_seq t ω).ofLp j)
    (hη_lo : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L, ∀ ω,
      baseStepSize μ₀ t * (c_Δ / C_Γ) ≤ η t j ω)
    (hη_hi : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L, ∀ ω,
      η t j ω ≤ baseStepSize μ₀ t * (C_Δ / c_Γ))
    (hunbiased : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L,
      ∫ ω, η t j ω * inner ℝ ((grad_f (θ t ω)).ofLp j) ((g_seq t ω).ofLp j) ∂P =
        ∫ ω, η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P)
    (hmoment : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L,
      ∫ ω, (η t j ω) ^ 2 * ‖(g_seq t ω).ofLp j‖ ^ 2 ∂P ≤
        ∫ ω, (η t j ω) ^ 2 * (G ^ 2 + σ ^ 2) ∂P)
    (hint_f : ∀ t ∈ Finset.Icc 1 (T + 1), Integrable (fun ω ↦ f (θ t ω)) P)
    (hint_grad_norm : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖grad_f (θ t ω)‖ ^ 2) P)
    (hint_cross : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L, Integrable (fun ω ↦ η t j ω *
      inner ℝ ((grad_f (θ t ω)).ofLp j) ((g_seq t ω).ofLp j)) P)
    (hint_g2 : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L,
      Integrable (fun ω ↦ (η t j ω) ^ 2 * ‖(g_seq t ω).ofLp j‖ ^ 2) P)
    (hint_grad_j : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L,
      Integrable (fun ω ↦ η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2) P)
    (hint_eta2_j : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L, Integrable (fun ω ↦ (η t j ω) ^ 2) P) :
    (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun s ↦ ∫ ω, ‖grad_f (θ s ω)‖ ^ 2 ∂P) ≤
      (∫ ω, (f (θ 1 ω) - f_star) ∂P +
        ((L_sm / 2) * (G ^ 2 + σ ^ 2)) * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * μ₀ ^ 2 *
          (1 + Real.log (T : ℝ))) /
        (2 * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1)) := by
  have hC₂ : 0 ≤ (L_sm / 2) * (G ^ 2 + σ ^ 2) :=
    mul_nonneg (div_nonneg hsmooth.nonneg (by norm_num)) (by positivity)
  have hbound := min_expected_grad_norm_sq_bound θ η hT zero_lt_one hC₂ hμ₀ hcΓ hCΓ hcΔ hCΔ
    hf_min hη_lo hη_hi hint_f hint_grad_norm
    (fun t ht ↦ integrable_finset_sum_conv Finset.univ
      (fun j ω ↦ η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2) fun j _ ↦ hint_grad_j t ht j)
    (fun t ht ↦ integrable_finset_sum_conv Finset.univ
      (fun j ω ↦ (η t j ω) ^ 2 * ((L_sm / 2) * (G ^ 2 + σ ^ 2))) fun j _ ↦ by
        simpa [mul_assoc] using (hint_eta2_j t ht j).mul_const ((L_sm / 2) * (G ^ 2 + σ ^ 2)))
    (fun t ht ↦ by
      have ht1 : t ∈ Finset.Icc 1 (T + 1) :=
        Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans (Nat.le_succ T)⟩
      have ht2 : t + 1 ∈ Finset.Icc 1 (T + 1) :=
        Finset.mem_Icc.mpr ⟨by omega, Nat.add_le_add_right (Finset.mem_Icc.mp ht).2 1⟩
      have hd := expected_descent_lemma_sharp hsmooth (θ t) (θ (t + 1)) (g_seq t) (η t)
        (hstep t ht) (hunbiased t ht) (hmoment t ht) (hint_f t ht1) (hint_f (t + 1) ht2)
        (hint_cross t ht) (hint_g2 t ht) (hint_grad_j t ht) (hint_eta2_j t ht)
      simpa [mul_one, mul_assoc] using hd)
  simpa [mul_one] using hbound

/-- **Repaired Theorem 3 — Polyak–Łojasiewicz / Strong-Convexity Function-Value Gap Rate
(`root.tex:510–593`)**: Under the Polyak–Łojasiewicz error bound
`2 * μ_pl * (f x - f_star) ≤ ‖grad_f x‖ ^ 2` (`0 < μ_pl`, implied by strong convexity),
for every `T ≥ 2`:
$\min_{1 \le s \le T} \mathbb{E}[f(\theta^s) - f_\star] \le
\frac{\mathbb{E}[f(\theta^1) - f_\star] + C_2 L (C_\Delta / c_\Gamma)^2 \mu_0^2 (1 + \log T)}
{4 \mu_{\mathrm{PL}} C_1 \mu_0 (c_\Delta / C_\Gamma) (\sqrt{T} - 1)}$. -/
theorem min_expected_suboptimality_pl {L : ℕ} {d : Fin L → ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : LayerParamSpace d → ℝ} {grad_f : LayerParamSpace d → LayerParamSpace d}
    (θ : ℕ → Ω → LayerParamSpace d) (η : ℕ → Fin L → Ω → ℝ)
    {f_star μ_pl C₁ C₂ μ₀ c_Γ C_Γ c_Δ C_Δ : ℝ} {T : ℕ} (hT : 2 ≤ T)
    (hpl : 0 < μ_pl)
    (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hμ₀ : 0 < μ₀)
    (hcΓ : 0 < c_Γ) (hCΓ : 0 < C_Γ) (hcΔ : 0 < c_Δ) (hCΔ : 0 < C_Δ)
    (hf_min : ∀ x, f_star ≤ f x)
    (hpl_ineq : ∀ x, 2 * μ_pl * (f x - f_star) ≤ ‖grad_f x‖ ^ 2)
    (hη_lo : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L, ∀ ω,
      baseStepSize μ₀ t * (c_Δ / C_Γ) ≤ η t j ω)
    (hη_hi : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L, ∀ ω,
      η t j ω ≤ baseStepSize μ₀ t * (C_Δ / c_Γ))
    (hint_f : ∀ t ∈ Finset.Icc 1 (T + 1), Integrable (fun ω ↦ f (θ t ω)) P)
    (hint_grad_norm : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖grad_f (θ t ω)‖ ^ 2) P)
    (hint_g : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ∑ j : Fin L, η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2) P)
    (hint_s : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ∑ j : Fin L, (η t j ω) ^ 2 * C₂) P)
    (hdescent : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, f (θ (t + 1) ω) ∂P ≤
        ∫ ω, f (θ t ω) ∂P -
          ∫ ω, ∑ j : Fin L, η t j ω * C₁ * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P +
          ∫ ω, ∑ j : Fin L, (η t j ω) ^ 2 * C₂ ∂P) :
    (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun s ↦ ∫ ω, (f (θ s ω) - f_star) ∂P) ≤
      (∫ ω, (f (θ 1 ω) - f_star) ∂P +
        C₂ * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * μ₀ ^ 2 * (1 + Real.log (T : ℝ))) /
        (4 * μ_pl * C₁ * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1)) := by
  have hT1 : 1 ≤ T := by omega
  have hstat := min_expected_grad_norm_sq_bound θ η hT hC₁ hC₂ hμ₀ hcΓ hCΓ hcΔ hCΔ
    hf_min hη_lo hη_hi hint_f hint_grad_norm hint_g hint_s hdescent
  have hinf_le : 2 * μ_pl *
      (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
        (fun s ↦ ∫ ω, (f (θ s ω) - f_star) ∂P) ≤
      (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
        (fun s ↦ ∫ ω, ‖grad_f (θ s ω)‖ ^ 2 ∂P) := by
    refine Finset.le_inf' _ _ fun s hs ↦ ?_
    have hs1 : s ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans (Nat.le_succ T)⟩
    have h1 : 2 * μ_pl *
        (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
          (fun r ↦ ∫ ω, (f (θ r ω) - f_star) ∂P) ≤
        2 * μ_pl * ∫ ω, (f (θ s ω) - f_star) ∂P :=
      mul_le_mul_of_nonneg_left (Finset.inf'_le _ hs) (by positivity)
    have h2 : 2 * μ_pl * ∫ ω, (f (θ s ω) - f_star) ∂P ≤ ∫ ω, ‖grad_f (θ s ω)‖ ^ 2 ∂P := by
      rw [← integral_const_mul]
      exact integral_mono ((hint_f s hs1).sub (integrable_const f_star) |>.const_mul _)
        (hint_grad_norm s hs) (fun ω ↦ hpl_ineq (θ s ω))
    exact h1.trans h2
  have hsqrt_gt1 : 1 < Real.sqrt (T : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hd1 : 0 < 2 * C₁ * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1) := by
    have : 0 < Real.sqrt (T : ℝ) - 1 := by linarith
    positivity
  have hd2 : 0 < 4 * μ_pl * C₁ * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1) := by
    have : 0 < Real.sqrt (T : ℝ) - 1 := by linarith
    positivity
  rw [le_div_iff₀ hd2]
  rw [le_div_iff₀ hd1] at hstat
  nlinarith

/-- **Repaired Theorem 3 — End-to-End Polyak–Łojasiewicz Rate (`root.tex:510–593`)**: Combines
`expected_descent_lemma_sharp` directly with `min_expected_suboptimality_pl` (without `hcoeff1`
or `hcoeff2` side conditions). -/
theorem min_expected_suboptimality_pl_of_smooth {L : ℕ} {d : Fin L → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L_sm : ℝ} {f : LayerParamSpace d → ℝ} {grad_f : LayerParamSpace d → LayerParamSpace d}
    (hsmooth : TauCeti.HasLipschitzGrad L_sm f grad_f)
    (θ g_seq : ℕ → Ω → LayerParamSpace d) (η : ℕ → Fin L → Ω → ℝ)
    {f_star μ_pl G σ μ₀ c_Γ C_Γ c_Δ C_Δ : ℝ} {T : ℕ} (hT : 2 ≤ T)
    (hpl : 0 < μ_pl) (hμ₀ : 0 < μ₀)
    (hcΓ : 0 < c_Γ) (hCΓ : 0 < C_Γ) (hcΔ : 0 < c_Δ) (hCΔ : 0 < C_Δ)
    (hf_min : ∀ x, f_star ≤ f x)
    (hpl_ineq : ∀ x, 2 * μ_pl * (f x - f_star) ≤ ‖grad_f x‖ ^ 2)
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ∀ j : Fin L,
      (θ (t + 1) ω).ofLp j = (θ t ω).ofLp j - η t j ω • (g_seq t ω).ofLp j)
    (hη_lo : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L, ∀ ω,
      baseStepSize μ₀ t * (c_Δ / C_Γ) ≤ η t j ω)
    (hη_hi : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L, ∀ ω,
      η t j ω ≤ baseStepSize μ₀ t * (C_Δ / c_Γ))
    (hunbiased : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L,
      ∫ ω, η t j ω * inner ℝ ((grad_f (θ t ω)).ofLp j) ((g_seq t ω).ofLp j) ∂P =
        ∫ ω, η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2 ∂P)
    (hmoment : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L,
      ∫ ω, (η t j ω) ^ 2 * ‖(g_seq t ω).ofLp j‖ ^ 2 ∂P ≤
        ∫ ω, (η t j ω) ^ 2 * (G ^ 2 + σ ^ 2) ∂P)
    (hint_f : ∀ t ∈ Finset.Icc 1 (T + 1), Integrable (fun ω ↦ f (θ t ω)) P)
    (hint_grad_norm : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖grad_f (θ t ω)‖ ^ 2) P)
    (hint_cross : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L, Integrable (fun ω ↦ η t j ω *
      inner ℝ ((grad_f (θ t ω)).ofLp j) ((g_seq t ω).ofLp j)) P)
    (hint_g2 : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L,
      Integrable (fun ω ↦ (η t j ω) ^ 2 * ‖(g_seq t ω).ofLp j‖ ^ 2) P)
    (hint_grad_j : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L,
      Integrable (fun ω ↦ η t j ω * ‖(grad_f (θ t ω)).ofLp j‖ ^ 2) P)
    (hint_eta2_j : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin L, Integrable (fun ω ↦ (η t j ω) ^ 2) P) :
    (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun s ↦ ∫ ω, (f (θ s ω) - f_star) ∂P) ≤
      (∫ ω, (f (θ 1 ω) - f_star) ∂P +
        ((L_sm / 2) * (G ^ 2 + σ ^ 2)) * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * μ₀ ^ 2 *
          (1 + Real.log (T : ℝ))) /
        (4 * μ_pl * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1)) := by
  have hT1 : 1 ≤ T := by omega
  have hstat := min_expected_grad_norm_sq_bound_of_smooth hsmooth θ g_seq η hT hμ₀ hcΓ hCΓ hcΔ hCΔ
    hf_min hstep hη_lo hη_hi hunbiased hmoment hint_f hint_grad_norm hint_cross hint_g2
    hint_grad_j hint_eta2_j
  have hinf_le : 2 * μ_pl *
      (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
        (fun s ↦ ∫ ω, (f (θ s ω) - f_star) ∂P) ≤
      (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
        (fun s ↦ ∫ ω, ‖grad_f (θ s ω)‖ ^ 2 ∂P) := by
    refine Finset.le_inf' _ _ fun s hs ↦ ?_
    have hs1 : s ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans (Nat.le_succ T)⟩
    have h1 : 2 * μ_pl *
        (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
          (fun r ↦ ∫ ω, (f (θ r ω) - f_star) ∂P) ≤
        2 * μ_pl * ∫ ω, (f (θ s ω) - f_star) ∂P :=
      mul_le_mul_of_nonneg_left (Finset.inf'_le _ hs) (by positivity)
    have h2 : 2 * μ_pl * ∫ ω, (f (θ s ω) - f_star) ∂P ≤ ∫ ω, ‖grad_f (θ s ω)‖ ^ 2 ∂P := by
      rw [← integral_const_mul]
      exact integral_mono ((hint_f s hs1).sub (integrable_const f_star) |>.const_mul _)
        (hint_grad_norm s hs) (fun ω ↦ hpl_ineq (θ s ω))
    exact h1.trans h2
  have hsqrt_gt1 : 1 < Real.sqrt (T : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hd1 : 0 < 2 * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1) := by
    have : 0 < Real.sqrt (T : ℝ) - 1 := by linarith
    positivity
  have hd2 : 0 < 4 * μ_pl * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1) := by
    have : 0 < Real.sqrt (T : ℝ) - 1 := by linarith
    positivity
  rw [le_div_iff₀ hd2]
  rw [le_div_iff₀ hd1] at hstat
  nlinarith

/-! ### Repaired Theorem 3 (`root.tex:510–593`) — General convex Lyapunov bound under
uniform step sizes -/

/-- One-step Euclidean Lyapunov identity for a convex differentiable objective
`ConvexOn ℝ Set.univ f` with `∀ x, HasFDerivAt f (innerSL ℝ (grad_f x)) x` and uniform step size
`η_u : ℝ` (`0 ≤ η_u`):
$\|\theta_{\mathrm{next}} - \theta_\star\|^2 \le \|\theta_{\mathrm{curr}} - \theta_\star\|^2 -
2\eta_u (f(\theta_{\mathrm{curr}}) - f(\theta_\star)) -
2\eta_u \langle g_{\mathrm{curr}} - \nabla f(\theta_{\mathrm{curr}}),
\theta_{\mathrm{curr}} - \theta_\star \rangle + \eta_u^2 \|g_{\mathrm{curr}}\|^2$. -/
theorem one_step_convex_lyapunov_bound {L : ℕ} {d : Fin L → ℕ}
    {f : LayerParamSpace d → ℝ} {grad_f : LayerParamSpace d → LayerParamSpace d}
    (hconv : ConvexOn ℝ Set.univ f)
    (hfderiv : ∀ x, HasFDerivAt f (innerSL ℝ (grad_f x)) x)
    (θ_curr θ_next g_curr θ_star : LayerParamSpace d) {η_u : ℝ} (hη : 0 ≤ η_u)
    (hstep : ∀ j : Fin L, θ_next.ofLp j = θ_curr.ofLp j - η_u • g_curr.ofLp j) :
    ‖θ_next - θ_star‖ ^ 2 ≤
      ‖θ_curr - θ_star‖ ^ 2 - 2 * η_u * (f θ_curr - f θ_star) -
        2 * η_u * inner ℝ (g_curr - grad_f θ_curr) (θ_curr - θ_star) +
        η_u ^ 2 * ‖g_curr‖ ^ 2 := by
  have hvec : θ_next - θ_star = (θ_curr - θ_star) - η_u • g_curr := by
    ext j
    simp [hstep j, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  rw [hvec, norm_sub_sq_real]
  have hconv_ineq : f θ_curr - f θ_star ≤ inner ℝ (grad_f θ_curr) (θ_curr - θ_star) := by
    have h := hconv.add_inner_le_of_hasFDerivAt (hfderiv θ_curr) θ_star
    have hneg : inner ℝ (grad_f θ_curr) (θ_star - θ_curr) =
        -inner ℝ (grad_f θ_curr) (θ_curr - θ_star) := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hinner_split : inner ℝ (θ_curr - θ_star) (η_u • g_curr) =
      η_u * inner ℝ (grad_f θ_curr) (θ_curr - θ_star) +
        η_u * inner ℝ (g_curr - grad_f θ_curr) (θ_curr - θ_star) := by
    rw [inner_smul_right]
    have hcomm : inner ℝ (θ_curr - θ_star) g_curr = inner ℝ g_curr (θ_curr - θ_star) :=
      real_inner_comm _ _
    have hdecomp : g_curr = grad_f θ_curr + (g_curr - grad_f θ_curr) := by abel
    have hlin : inner ℝ (grad_f θ_curr + (g_curr - grad_f θ_curr)) (θ_curr - θ_star) =
        inner ℝ (grad_f θ_curr) (θ_curr - θ_star) +
          inner ℝ (g_curr - grad_f θ_curr) (θ_curr - θ_star) :=
      inner_add_left _ _ _
    rw [← hdecomp] at hlin
    nlinarith
  have hnorm_smul : ‖η_u • g_curr‖ ^ 2 = η_u ^ 2 * ‖g_curr‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg hη]
  rw [hinner_split, hnorm_smul]
  nlinarith

/-- **Repaired Theorem 3 — General Convex Function-Value Gap Under Uniform Layer Steps
(`root.tex:510–593`)**: For any convex differentiable objective `f` with global minimizer
`θ_star`,
uniform layer step sizes `η t j ω = η_u t ω ∈ [μ_t c_Δ / C_Γ, μ_t C_Δ / c_Γ]`, unbiased
stochastic gradients, and second-moment bound `𝔼[η_u(t)^2 ‖g_t‖^2] ≤ L (G^2 + σ^2) 𝔼[η_u(t)^2]`,
for every `T ≥ 2`:
$\min_{1 \le s \le T} \mathbb{E}[f(\theta^s) - f(\theta_\star)] \le
\frac{\mathbb{E}[\|\theta^1 - \theta_\star\|^2] +
(G^2 + \sigma^2) L (C_\Delta / c_\Gamma)^2 \mu_0^2 (1 + \log T)}
{4 \mu_0 (c_\Delta / C_\Gamma) (\sqrt{T} - 1)}$.
-/
theorem min_expected_suboptimality_uniform_lyapunov {L : ℕ} {d : Fin L → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : LayerParamSpace d → ℝ} {grad_f : LayerParamSpace d → LayerParamSpace d}
    (hconv : ConvexOn ℝ Set.univ f)
    (hfderiv : ∀ x, HasFDerivAt f (innerSL ℝ (grad_f x)) x)
    (θ g_seq : ℕ → Ω → LayerParamSpace d) (η_u : ℕ → Ω → ℝ)
    (θ_star : LayerParamSpace d) {G σ μ₀ c_Γ C_Γ c_Δ C_Δ : ℝ} {T : ℕ} (hT : 2 ≤ T)
    (hμ₀ : 0 < μ₀)
    (hcΓ : 0 < c_Γ) (hCΓ : 0 < C_Γ) (hcΔ : 0 < c_Δ) (hCΔ : 0 < C_Δ)
    (hf_min : ∀ x, f θ_star ≤ f x)
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ∀ j : Fin L,
      (θ (t + 1) ω).ofLp j = (θ t ω).ofLp j - η_u t ω • (g_seq t ω).ofLp j)
    (hη_lo : ∀ t ∈ Finset.Icc 1 T, ∀ ω, baseStepSize μ₀ t * (c_Δ / C_Γ) ≤ η_u t ω)
    (hη_hi : ∀ t ∈ Finset.Icc 1 T, ∀ ω, η_u t ω ≤ baseStepSize μ₀ t * (C_Δ / c_Γ))
    (hunbiased : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, η_u t ω * inner ℝ (g_seq t ω - grad_f (θ t ω)) (θ t ω - θ_star) ∂P = 0)
    (hmoment : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, (η_u t ω) ^ 2 * ‖g_seq t ω‖ ^ 2 ∂P ≤
        (L : ℝ) * (G ^ 2 + σ ^ 2) * ∫ ω, (η_u t ω) ^ 2 ∂P)
    (hint_dist : ∀ t ∈ Finset.Icc 1 (T + 1), Integrable (fun ω ↦ ‖θ t ω - θ_star‖ ^ 2) P)
    (hint_f : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ f (θ t ω)) P)
    (hint_eta_f : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ η_u t ω * (f (θ t ω) - f θ_star)) P)
    (hint_noise : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ η_u t ω * inner ℝ (g_seq t ω - grad_f (θ t ω)) (θ t ω - θ_star)) P)
    (hint_g2 : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ (η_u t ω) ^ 2 * ‖g_seq t ω‖ ^ 2) P)
    (hint_eta2 : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ (η_u t ω) ^ 2) P) :
    (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun s ↦ ∫ ω, (f (θ s ω) - f θ_star) ∂P) ≤
      (∫ ω, ‖θ 1 ω - θ_star‖ ^ 2 ∂P +
        (G ^ 2 + σ ^ 2) * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * μ₀ ^ 2 * (1 + Real.log (T : ℝ))) /
        (4 * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1)) := by
  have hT1 : 1 ≤ T := by omega
  have hη_nonneg : ∀ t ∈ Finset.Icc 1 T, ∀ ω, 0 ≤ η_u t ω := by
    intro t ht ω
    have h1 := hη_lo t ht ω
    have h2 : 0 ≤ baseStepSize μ₀ t * (c_Δ / C_Γ) :=
      mul_nonneg (baseStepSize_nonneg hμ₀.le t) (by positivity)
    linarith
  have hstep_dist : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖θ (t + 1) ω - θ_star‖ ^ 2 ∂P ≤
        ∫ ω, ‖θ t ω - θ_star‖ ^ 2 ∂P -
          2 * ∫ ω, η_u t ω * (f (θ t ω) - f θ_star) ∂P +
          ∫ ω, (η_u t ω) ^ 2 * ‖g_seq t ω‖ ^ 2 ∂P := by
    intro t ht
    have ht1 : t ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans (Nat.le_succ T)⟩
    have ht2 : t + 1 ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨by omega, Nat.add_le_add_right (Finset.mem_Icc.mp ht).2 1⟩
    have hpt : ∀ ω, ‖θ (t + 1) ω - θ_star‖ ^ 2 ≤
        ‖θ t ω - θ_star‖ ^ 2 - 2 * (η_u t ω * (f (θ t ω) - f θ_star)) -
          2 * (η_u t ω * inner ℝ (g_seq t ω - grad_f (θ t ω)) (θ t ω - θ_star)) +
          (η_u t ω) ^ 2 * ‖g_seq t ω‖ ^ 2 := by
      intro ω
      have h1 := one_step_convex_lyapunov_bound hconv hfderiv (θ t ω) (θ (t + 1) ω)
        (g_seq t ω) θ_star (hη_nonneg t ht ω) (hstep t ht ω)
      linarith
    have hint12 : Integrable (fun ω ↦
        ‖θ t ω - θ_star‖ ^ 2 - 2 * (η_u t ω * (f (θ t ω) - f θ_star))) P :=
      (hint_dist t ht1).sub ((hint_eta_f t ht).const_mul 2)
    have hint123 : Integrable (fun ω ↦
        ‖θ t ω - θ_star‖ ^ 2 - 2 * (η_u t ω * (f (θ t ω) - f θ_star)) -
          2 * (η_u t ω * inner ℝ (g_seq t ω - grad_f (θ t ω)) (θ t ω - θ_star))) P :=
      hint12.sub ((hint_noise t ht).const_mul 2)
    have hmono := integral_mono (hint_dist (t + 1) ht2) (hint123.add (hint_g2 t ht)) hpt
    change ∫ ω, ‖θ (t + 1) ω - θ_star‖ ^ 2 ∂P ≤
      ∫ ω, (‖θ t ω - θ_star‖ ^ 2 - 2 * (η_u t ω * (f (θ t ω) - f θ_star)) -
        2 * (η_u t ω * inner ℝ (g_seq t ω - grad_f (θ t ω)) (θ t ω - θ_star)) +
        (η_u t ω) ^ 2 * ‖g_seq t ω‖ ^ 2) ∂P at hmono
    have hadd_eq : ∫ ω,
        (‖θ t ω - θ_star‖ ^ 2 - 2 * (η_u t ω * (f (θ t ω) - f θ_star)) -
          2 * (η_u t ω * inner ℝ (g_seq t ω - grad_f (θ t ω)) (θ t ω - θ_star)) +
          (η_u t ω) ^ 2 * ‖g_seq t ω‖ ^ 2) ∂P =
        ∫ ω, (‖θ t ω - θ_star‖ ^ 2 - 2 * (η_u t ω * (f (θ t ω) - f θ_star)) -
          2 * (η_u t ω * inner ℝ (g_seq t ω - grad_f (θ t ω)) (θ t ω - θ_star))) ∂P +
          ∫ ω, (η_u t ω) ^ 2 * ‖g_seq t ω‖ ^ 2 ∂P :=
      integral_add hint123 (hint_g2 t ht)
    have hsub1_eq : ∫ ω,
        (‖θ t ω - θ_star‖ ^ 2 - 2 * (η_u t ω * (f (θ t ω) - f θ_star)) -
          2 * (η_u t ω * inner ℝ (g_seq t ω - grad_f (θ t ω)) (θ t ω - θ_star))) ∂P =
        ∫ ω, (‖θ t ω - θ_star‖ ^ 2 - 2 * (η_u t ω * (f (θ t ω) - f θ_star))) ∂P -
          ∫ ω, 2 * (η_u t ω * inner ℝ (g_seq t ω - grad_f (θ t ω)) (θ t ω - θ_star)) ∂P :=
      integral_sub hint12 ((hint_noise t ht).const_mul 2)
    have hsub2_eq : ∫ ω, (‖θ t ω - θ_star‖ ^ 2 - 2 * (η_u t ω * (f (θ t ω) - f θ_star))) ∂P =
        ∫ ω, ‖θ t ω - θ_star‖ ^ 2 ∂P -
          ∫ ω, 2 * (η_u t ω * (f (θ t ω) - f θ_star)) ∂P :=
      integral_sub (hint_dist t ht1) ((hint_eta_f t ht).const_mul 2)
    have hmul1 : ∫ ω, 2 * (η_u t ω * (f (θ t ω) - f θ_star)) ∂P =
        2 * ∫ ω, η_u t ω * (f (θ t ω) - f θ_star) ∂P :=
      integral_const_mul 2 _
    have hmul2 : ∫ ω, 2 * (η_u t ω * inner ℝ (g_seq t ω - grad_f (θ t ω)) (θ t ω - θ_star)) ∂P =
        2 * ∫ ω, η_u t ω * inner ℝ (g_seq t ω - grad_f (θ t ω)) (θ t ω - θ_star) ∂P :=
      integral_const_mul 2 _
    rw [hadd_eq, hsub1_eq, hsub2_eq, hmul1, hmul2, hunbiased t ht] at hmono
    linarith
  have htel := telescope_Icc_one (u := fun t ↦ ∫ ω, ‖θ t ω - θ_star‖ ^ 2 ∂P) hT1 hstep_dist
  have hfinal_nonneg : 0 ≤ ∫ ω, ‖θ (T + 1) ω - θ_star‖ ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have herr_sum : ∑ t ∈ Finset.Icc 1 T, ∫ ω, (η_u t ω) ^ 2 * ‖g_seq t ω‖ ^ 2 ∂P ≤
      (G ^ 2 + σ ^ 2) * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * μ₀ ^ 2 * (1 + Real.log (T : ℝ)) := by
    have hterm : ∀ t ∈ Finset.Icc 1 T,
        ∫ ω, (η_u t ω) ^ 2 * ‖g_seq t ω‖ ^ 2 ∂P ≤
          (G ^ 2 + σ ^ 2) * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * (baseStepSize μ₀ t) ^ 2 := by
      intro t ht
      have h1 := hmoment t ht
      have h2 : ∫ ω, (η_u t ω) ^ 2 ∂P ≤
          (C_Δ / c_Γ) ^ 2 * (baseStepSize μ₀ t) ^ 2 := by
        have hconst : ∫ _ω : Ω, (C_Δ / c_Γ) ^ 2 * (baseStepSize μ₀ t) ^ 2 ∂P =
            (C_Δ / c_Γ) ^ 2 * (baseStepSize μ₀ t) ^ 2 := by simp
        rw [← hconst]
        refine integral_mono (hint_eta2 t ht) (integrable_const _) fun ω ↦ ?_
        have hsq : (η_u t ω) ^ 2 ≤ (baseStepSize μ₀ t * (C_Δ / c_Γ)) ^ 2 :=
          pow_le_pow_left₀ (hη_nonneg t ht ω) (hη_hi t ht ω) 2
        linarith [show (baseStepSize μ₀ t * (C_Δ / c_Γ)) ^ 2 =
          (C_Δ / c_Γ) ^ 2 * (baseStepSize μ₀ t) ^ 2 by ring]
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (L : ℝ) * (G ^ 2 + σ ^ 2) by positivity)
      linarith [show (L : ℝ) * (G ^ 2 + σ ^ 2) * ((C_Δ / c_Γ) ^ 2 * (baseStepSize μ₀ t) ^ 2) =
        (G ^ 2 + σ ^ 2) * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * (baseStepSize μ₀ t) ^ 2 by ring]
    calc
      ∑ t ∈ Finset.Icc 1 T, ∫ ω, (η_u t ω) ^ 2 * ‖g_seq t ω‖ ^ 2 ∂P
        ≤ ∑ t ∈ Finset.Icc 1 T,
            (G ^ 2 + σ ^ 2) * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * (baseStepSize μ₀ t) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = (G ^ 2 + σ ^ 2) * (L : ℝ) * (C_Δ / c_Γ) ^ 2 *
            ∑ t ∈ Finset.Icc 1 T, (baseStepSize μ₀ t) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (G ^ 2 + σ ^ 2) * (L : ℝ) * (C_Δ / c_Γ) ^ 2 *
            (μ₀ ^ 2 * (1 + Real.log (T : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_baseStepSize_sq_le μ₀ hT1) (by positivity)
      _ = (G ^ 2 + σ ^ 2) * (L : ℝ) * (C_Δ / c_Γ) ^ 2 * μ₀ ^ 2 *
            (1 + Real.log (T : ℝ)) := by ring
  have hlow_sum : 4 * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1) *
      (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
        (fun s ↦ ∫ ω, (f (θ s ω) - f θ_star) ∂P) ≤
      ∑ t ∈ Finset.Icc 1 T, 2 * ∫ ω, η_u t ω * (f (θ t ω) - f θ_star) ∂P := by
    have hstep_low : ∀ t ∈ Finset.Icc 1 T,
        (baseStepSize μ₀ t * (c_Δ / C_Γ)) * ∫ ω, (f (θ t ω) - f θ_star) ∂P ≤
          ∫ ω, η_u t ω * (f (θ t ω) - f θ_star) ∂P := by
      intro t ht
      rw [← integral_const_mul]
      refine integral_mono (((hint_f t ht).sub (integrable_const _)).const_mul _)
        (hint_eta_f t ht) fun ω ↦ ?_
      exact mul_le_mul_of_nonneg_right (hη_lo t ht ω) (sub_nonneg.mpr (hf_min (θ t ω)))
    have hsum1 : ∑ t ∈ Finset.Icc 1 T,
        (baseStepSize μ₀ t * (c_Δ / C_Γ)) * ∫ ω, (f (θ t ω) - f θ_star) ∂P ≤
        ∑ t ∈ Finset.Icc 1 T, ∫ ω, η_u t ω * (f (θ t ω) - f θ_star) ∂P :=
      Finset.sum_le_sum hstep_low
    have hinf := inf'_mul_sum_le_sum (Finset.Icc 1 T)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
      (w := fun t ↦ baseStepSize μ₀ t * (c_Δ / C_Γ))
      (a := fun s ↦ ∫ ω, (f (θ s ω) - f θ_star) ∂P)
      (fun t _ ↦ mul_nonneg (baseStepSize_nonneg hμ₀.le t) (by positivity))
    have hmu_ge : 2 * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1) ≤
        ∑ t ∈ Finset.Icc 1 T, baseStepSize μ₀ t * (c_Δ / C_Γ) := by
      rw [← Finset.sum_mul]
      have h1 := sum_baseStepSize_ge hμ₀.le hT1
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ c_Δ / C_Γ by positivity)
      linarith [show 2 * μ₀ * (Real.sqrt (T : ℝ) - 1) * (c_Δ / C_Γ) =
        2 * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1) by ring]
    have hinf_nonneg : 0 ≤ (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩
        (fun s ↦ ∫ ω, (f (θ s ω) - f θ_star) ∂P) := by
      refine Finset.le_inf' _ _ fun s _ ↦ ?_
      exact integral_nonneg fun ω ↦ sub_nonneg.mpr (hf_min (θ s ω))
    have hprod1 := mul_le_mul_of_nonneg_right hmu_ge hinf_nonneg
    have hcombined := hprod1.trans ((mul_comm _ _).le.trans (hinf.trans hsum1))
    rw [← Finset.mul_sum]
    linarith
  have hsqrt_gt1 : 1 < Real.sqrt (T : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hdenom_pos : 0 < 4 * μ₀ * (c_Δ / C_Γ) * (Real.sqrt (T : ℝ) - 1) := by
    have : 0 < Real.sqrt (T : ℝ) - 1 := by linarith
    positivity
  rw [le_div_iff₀ hdenom_pos]
  linarith

/-! ### Asymptotic vanishing of `(A + B (1 + log T)) / (C (√T - 1))` (`root.tex:591`) -/

/-- Asymptotic convergence rate (`root.tex:591`): for any `A B : ℝ` and `C > 0`,
$(A + B (1 + \log T)) / (C (\sqrt{T} - 1)) \to 0$ as $T \to \infty$. -/
theorem tendsto_const_add_log_div_sqrt_sub_one_zero (A B : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun T : ℕ ↦ (A + B * (1 + Real.log (T : ℝ))) / (C * (Real.sqrt (T : ℝ) - 1)))
      atTop (nhds 0) := by
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (nhds 0) := by
      have h_eq : (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) =ᶠ[atTop]
          (fun x : ℝ ↦ (Real.log (x ^ (1 / 2 : ℝ)) ^ 1 /
            (1 * x ^ (1 / 2 : ℝ) + 0)) * 2) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Real.log_rpow hx]
        ring
      rw [tendsto_congr' h_eq]
      have hcomp : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num)
      simpa using (h1.comp hcomp).mul_const 2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.sqrt_eq_rpow]
  have hsqrt_top : Tendsto (fun x : ℝ ↦ Real.sqrt x) atTop atTop := by
    simpa [Real.sqrt_eq_rpow] using tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hinv_sqrt : Tendsto (fun x : ℝ ↦ 1 / Real.sqrt x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  have hsub_div : Tendsto (fun x : ℝ ↦ (Real.sqrt x - 1) / Real.sqrt x) atTop (nhds 1) := by
    have h_eq : (fun x : ℝ ↦ (Real.sqrt x - 1) / Real.sqrt x) =ᶠ[atTop]
        (fun x : ℝ ↦ 1 - 1 / Real.sqrt x) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      field_simp [hs]
    rw [tendsto_congr' h_eq]
    simpa using tendsto_const_nhds.sub hinv_sqrt
  have hreal : Tendsto
      (fun x : ℝ ↦ (A + B * (1 + Real.log x)) / (C * (Real.sqrt x - 1))) atTop (nhds 0) := by
    have hnum : Tendsto (fun x : ℝ ↦ A * (1 / Real.sqrt x) + B * (1 / Real.sqrt x) +
        B * (Real.log x / Real.sqrt x)) atTop (nhds 0) := by
      have ha : Tendsto (fun x : ℝ ↦ A * (1 / Real.sqrt x)) atTop (nhds 0) := by
        simpa using hinv_sqrt.const_mul A
      have hb1 : Tendsto (fun x : ℝ ↦ B * (1 / Real.sqrt x)) atTop (nhds 0) := by
        simpa using hinv_sqrt.const_mul B
      have hb2 : Tendsto (fun x : ℝ ↦ B * (Real.log x / Real.sqrt x)) atTop (nhds 0) := by
        simpa using hlog_div.const_mul B
      simpa using (ha.add hb1).add hb2
    have hden : Tendsto (fun x : ℝ ↦ C * ((Real.sqrt x - 1) / Real.sqrt x)) atTop (nhds C) := by
      simpa using hsub_div.const_mul C
    have hdiv := hnum.div hden hC.ne'
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    dsimp only [Pi.div_apply]
    have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hsub : Real.sqrt x - 1 ≠ 0 := by
      have hgt : 1 < Real.sqrt x := by
        rw [Real.lt_sqrt (by norm_num)]
        linarith
      linarith
    field_simp [hs, hC.ne', hsub]
    ring
  exact hreal.comp tendsto_natCast_atTop_atTop

end Papers.arxiv_2503_13764
