/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Iannelli, "Adaptive control
   mechanisms in gradient descent algorithms", arXiv:2508.19100,
   https://arxiv.org/abs/2508.19100. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19100.AFFGD
public import Papers.arxiv_2508_19100.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Robustness of Adaptive Feedback-Feedforward Gradient Descent

Section 3.3 and Appendix proof of Lemma 3 of Andrea
Iannelli, "Adaptive control mechanisms in gradient descent algorithms" (`arXiv:2508.19100v1`),
under standard Lean axioms:

1. **Small perturbation regime** ($a_k \in (\gamma_k, 1)$): scaled parameter sequence
   $\tilde{\gamma}_k = \gamma_k / a_k \in (\gamma_k, 1)$, tightened growth bound
   $\tilde{\alpha}_k^{(2)}$, equivalence with `IsAFFGDStepSeq` under $(\tilde{\gamma}_k)$, and
   full convergence transfer (optimality-gap monotonicity and rate, Lyapunov decrease,
   gradient-norm and iterate convergence).
2. **Large perturbation regime** ($a_k \in (0, \gamma_k]$): Lemma 3 establishing the one-step
   inequality for `lyapunovPerturbed` in any real Hilbert space, together with Lyapunov
   monotonicity and uniform iterate boundedness under the stepsize growth restriction
   Eq. `(23)` (`main.tex:380`) even when $L_k \alpha_k > 1$.
3. **Joint non-vacuity witnesses** on $\mathbb{R}$ for both the small-perturbation and
   large-perturbation ($L_k \alpha_k > 1$ for all $k$) regimes.

## Source correspondence (`main.tex`)

* `main.tex:335-349`: `scaledGamma`, `perturbedBound1`, `perturbedBound2`,
  `IsPerturbedSmallAFFGD`, `scaledGamma_mem_Ioo_gamma`, `scaledGamma_mem_Ioo`,
  `isPerturbedSmallAFFGD_iff_isAFFGDStepSeq`, `IsPerturbedSmallAFFGD.isAFFGDStepSeq`,
  `optGap_antitone_of_perturbed_bounds`, `lyapunovAFFGD_sub_le_of_scaledGamma`,
  `optGap_le_affgd_sharp_of_scaledGamma`, `optGap_le_affgd_of_scaledGamma`,
  `optGap_le_affgd_of_perturbed_bounds`, `liminf_scaledGamma_ne_zero_of_liminf_ne_zero`,
  `affgd_step_ge_of_scaledGamma`, `optGap_affgd_linear_rate_of_scaledGamma`,
  `tendsto_optGap_affgd_zero_of_scaledGamma`,
  `tendsto_norm_gradient_affgd_zero_of_scaledGamma`,
  `tendsto_norm_gradient_affgd_zero_of_perturbed_bounds`,
  `tendsto_affgd_minimizer_of_scaledGamma`, `affgd_step_ge_of_scaledGamma_of_liminf`,
  `optGap_affgd_linear_rate_of_scaledGamma_of_liminf`,
  `tendsto_optGap_affgd_zero_of_scaledGamma_of_liminf`,
  `tendsto_norm_gradient_affgd_zero_of_scaledGamma_of_liminf`,
  `tendsto_affgd_minimizer_of_scaledGamma_of_liminf`.
* `main.tex:351-385, 718-731`: `lyapunovPerturbed_sub_le_of_le`,
  `lyapunovPerturbed_sub_le`, `lyapunovPerturbed_succ_le_of_growth_bound`,
  `lyapunovPerturbed_antitone_of_growth_bound`, `norm_sub_minimizer_le_perturbed_of_growth_bound`,
  `summable_alpha_mul_optGap_succ_of_growth_bound`,
  `tendsto_optGap_zero_of_perturbation_growth_bound`.

## Formalization Notes

In Lemma 3 Eq. `(21)` (`main.tex:369-370`), the candidate Lyapunov function
$V^{\mathrm{p}}_k(x^\star)$ is written with first-power ratio $\alpha_{k-1}/\alpha_k$, whereas
`main.tex:724` requires the squared ratio $\alpha_{k-1}^2/\alpha_k^2$ (`lyapunovPerturbed` in
`Defs.lean`). The literal statement in Eq. `(22)` (`main.tex:374`) holds
for `lyapunovPerturbed`.
-/

public section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped RealInnerProductSpace

namespace Papers.arxiv_2508_19100

section SmallPerturbationDefs

/-- Scaled tuning sequence $\tilde{\gamma}_k \coloneqq \gamma_k / a_k$ for perturbed AFFGD
(`main.tex:342`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def scaledGamma (γ a : ℕ → ℝ) (k : ℕ) : ℝ :=
  γ k / a k

/-- Defining equality for `scaledGamma`. -/
theorem scaledGamma_def (γ a : ℕ → ℝ) (k : ℕ) :
    scaledGamma γ a k = γ k / a k := rfl

/-- Evaluation lemma for `scaledGamma`. -/
@[simp, grind =]
theorem scaledGamma_apply (γ a : ℕ → ℝ) (k : ℕ) :
    scaledGamma γ a k = γ k / a k := rfl

/-- Relationship between `prevGamma` of `scaledGamma` and ratio of `prevGamma` sequences. -/
theorem prevGamma_scaledGamma (γ_init a_init : ℝ) (γ a : ℕ → ℝ) (k : ℕ) :
    prevGamma (γ_init / a_init) (scaledGamma γ a) k =
      prevGamma γ_init γ k / prevGamma a_init a k := by
  cases k <;> simp [prevGamma_zero, prevGamma_succ, scaledGamma_apply]

private lemma div_mem_Ioo_self_of_mem_Ioo {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo u 1) : u / v ∈ Ioo u 1 := by
  have hv_pos : 0 < v := hu.1.trans hv.1
  exact ⟨(lt_div_iff₀ hv_pos).mpr (mul_lt_of_lt_one_right hu.1 hv.2),
    (div_lt_one hv_pos).mpr hv.1⟩

/-- If `γ k ∈ (0, 1)` and `a k ∈ (γ k, 1)`, then `scaledGamma γ a k ∈ (γ k, 1)`. -/
theorem scaledGamma_mem_Ioo_gamma {γ a : ℕ → ℝ} {k : ℕ} (hγ : γ k ∈ Ioo (0 : ℝ) 1)
    (ha : a k ∈ Ioo (γ k) 1) : scaledGamma γ a k ∈ Ioo (γ k) 1 := by
  rw [scaledGamma_apply]
  exact div_mem_Ioo_self_of_mem_Ioo hγ ha

/-- If `γ k ∈ (0, 1)` and `a k ∈ (γ k, 1)`, then `scaledGamma γ a k ∈ (0, 1)`. -/
theorem scaledGamma_mem_Ioo {γ a : ℕ → ℝ} {k : ℕ} (hγ : γ k ∈ Ioo (0 : ℝ) 1)
    (ha : a k ∈ Ioo (γ k) 1) : scaledGamma γ a k ∈ Ioo (0 : ℝ) 1 :=
  have hmem := scaledGamma_mem_Ioo_gamma hγ ha
  ⟨hγ.1.trans hmem.1, hmem.2⟩

/-- Perturbed first upper bound $\tilde{\alpha}_k^{(1)} \coloneqq \gamma_k / (a_k L_k)$
(`main.tex:338`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def perturbedBound1 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : ℕ → E) (γ a : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  γ k / (a k * seqLocalSmoothness f x k)

/-- Defining equality for `perturbedBound1`. -/
theorem perturbedBound1_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : ℕ → E) (γ a : ℕ → ℝ) (k : ℕ) :
    perturbedBound1 f x γ a k = γ k / (a k * seqLocalSmoothness f x k) := rfl

/-- Evaluation lemma for `perturbedBound1`. -/
@[simp, grind =]
theorem perturbedBound1_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : ℕ → E) (γ a : ℕ → ℝ) (k : ℕ) :
    perturbedBound1 f x γ a k = γ k / (a k * seqLocalSmoothness f x k) := rfl

/-- Identification $\tilde{\alpha}_k^{(1)} = \alpha_k^{(1)}(\tilde{\gamma})$. -/
theorem perturbedBound1_eq_affgdBound1 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : ℕ → E) (γ a : ℕ → ℝ) (k : ℕ) :
    perturbedBound1 f x γ a k = affgdBound1 f x (scaledGamma γ a) k := by
  rw [perturbedBound1_apply, affgdBound1_apply, scaledGamma_apply, div_div]

/-- Tightened perturbed growth bound
$\tilde{\alpha}_k^{(2)} \coloneqq \frac{\alpha_{k-1}}{\tilde{\gamma}_k^2}
\frac{1 - \tilde{\gamma}_k^2}{1 - \tilde{\gamma}_{k-1}^2}$ (`main.tex:345`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def perturbedBound2 (α_init γ_init a_init : ℝ) (α γ a : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  affgdBound2 α_init (γ_init / a_init) α (scaledGamma γ a) k

/-- Defining equality for `perturbedBound2`. -/
theorem perturbedBound2_def (α_init γ_init a_init : ℝ) (α γ a : ℕ → ℝ) (k : ℕ) :
    perturbedBound2 α_init γ_init a_init α γ a k =
      affgdBound2 α_init (γ_init / a_init) α (scaledGamma γ a) k := rfl

/-- Scaled-parameter expansion for `perturbedBound2`. -/
theorem perturbedBound2_eq_scaledGamma (α_init γ_init a_init : ℝ) (α γ a : ℕ → ℝ) (k : ℕ) :
    perturbedBound2 α_init γ_init a_init α γ a k =
      (prevAlpha α_init α k / (scaledGamma γ a k) ^ 2) *
        ((1 - (scaledGamma γ a k) ^ 2) /
          (1 - (prevGamma (γ_init / a_init) (scaledGamma γ a) k) ^ 2)) := by
  rw [perturbedBound2_def, affgdBound2_apply]

/-- Explicit rational formula for `perturbedBound2`. -/
@[simp, grind =]
theorem perturbedBound2_apply (α_init γ_init a_init : ℝ) (α γ a : ℕ → ℝ) (k : ℕ) :
    perturbedBound2 α_init γ_init a_init α γ a k =
      (prevAlpha α_init α k / (γ k / a k) ^ 2) *
        ((1 - (γ k / a k) ^ 2) /
          (1 - (prevGamma γ_init γ k / prevGamma a_init a k) ^ 2)) := by
  rw [perturbedBound2_eq_scaledGamma, scaledGamma_apply, prevGamma_scaledGamma]

/-- Small-perturbation AFFGD stepsize law (`main.tex:338-347`): `0 < α_init`, `γ_init ∈ (0, 1)`,
`a_init ∈ (γ_init, 1)`, and at each iteration `k`, `γ k ∈ (0, 1)`, `a k ∈ (γ k, 1)`, and
$\alpha_k = \min\{\tilde{\alpha}_k^{(1)}, \tilde{\alpha}_k^{(2)}\}$ when $L_k > 0$ (or
$\tilde{\alpha}_k^{(2)}$ when $L_k = 0$). -/
@[expose, nolint defsWithUnderscore]
def IsPerturbedSmallAFFGD {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : ℕ → E) (α_init γ_init a_init : ℝ)
    (α γ a : ℕ → ℝ) : Prop :=
  0 < α_init ∧ γ_init ∈ Ioo (0 : ℝ) 1 ∧ a_init ∈ Ioo γ_init 1 ∧
    ∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1 ∧ a k ∈ Ioo (γ k) 1 ∧
      α k = if seqLocalSmoothness f x k = 0 then perturbedBound2 α_init γ_init a_init α γ a k
        else min (perturbedBound1 f x γ a k) (perturbedBound2 α_init γ_init a_init α γ a k)

/-- Defining equality for `IsPerturbedSmallAFFGD`. -/
theorem isPerturbedSmallAFFGD_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : ℕ → E) (α_init γ_init a_init : ℝ) (α γ a : ℕ → ℝ) :
    IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a =
      (0 < α_init ∧ γ_init ∈ Ioo (0 : ℝ) 1 ∧ a_init ∈ Ioo γ_init 1 ∧
        ∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1 ∧ a k ∈ Ioo (γ k) 1 ∧
          α k = if seqLocalSmoothness f x k = 0 then perturbedBound2 α_init γ_init a_init α γ a k
            else min (perturbedBound1 f x γ a k)
              (perturbedBound2 α_init γ_init a_init α γ a k)) := rfl

/-- Characterization of `IsPerturbedSmallAFFGD`. -/
@[simp, grind =]
theorem isPerturbedSmallAFFGD_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : ℕ → E} {α_init γ_init a_init : ℝ} {α γ a : ℕ → ℝ} :
    IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a ↔
      0 < α_init ∧ γ_init ∈ Ioo (0 : ℝ) 1 ∧ a_init ∈ Ioo γ_init 1 ∧
        ∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1 ∧ a k ∈ Ioo (γ k) 1 ∧
          α k = if seqLocalSmoothness f x k = 0 then perturbedBound2 α_init γ_init a_init α γ a k
            else min (perturbedBound1 f x γ a k)
              (perturbedBound2 α_init γ_init a_init α γ a k) := Iff.rfl

/-- Equivalence between `IsPerturbedSmallAFFGD` and `IsAFFGDStepSeq` for `scaledGamma` under
the small-perturbation parameter range assumptions. -/
theorem isPerturbedSmallAFFGD_iff_isAFFGDStepSeq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : ℕ → E}
    {α_init γ_init a_init : ℝ} {α γ a : ℕ → ℝ} (hγ_init : γ_init ∈ Ioo (0 : ℝ) 1)
    (ha_init : a_init ∈ Ioo γ_init 1) (hγ : ∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1)
    (ha : ∀ k : ℕ, a k ∈ Ioo (γ k) 1) :
    IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a ↔
      IsAFFGDStepSeq f x α_init (γ_init / a_init) α (scaledGamma γ a) := by
  have hγ_scaled_init : γ_init / a_init ∈ Ioo (0 : ℝ) 1 :=
    have hmem := div_mem_Ioo_self_of_mem_Ioo hγ_init ha_init
    ⟨hγ_init.1.trans hmem.1, hmem.2⟩
  have hγ_scaled : ∀ k : ℕ, scaledGamma γ a k ∈ Ioo (0 : ℝ) 1 :=
    fun k ↦ scaledGamma_mem_Ioo (hγ k) (ha k)
  rw [isPerturbedSmallAFFGD_iff, isAFFGDStepSeq_iff]
  constructor
  · rintro ⟨hα, _, _, hk⟩
    refine ⟨hα, hγ_scaled_init, fun k ↦ ⟨hγ_scaled k, ?_⟩⟩
    rw [(hk k).2.2, perturbedBound1_eq_affgdBound1, perturbedBound2_def]
  · rintro ⟨hα, _, hk⟩
    refine ⟨hα, hγ_init, ha_init, fun k ↦ ⟨hγ k, ha k, ?_⟩⟩
    rw [(hk k).2, perturbedBound1_eq_affgdBound1, perturbedBound2_def]

/-- Direct projection from `IsPerturbedSmallAFFGD` to `IsAFFGDStepSeq` with `scaledGamma`. -/
theorem IsPerturbedSmallAFFGD.isAFFGDStepSeq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : ℕ → E}
    {α_init γ_init a_init : ℝ} {α γ a : ℕ → ℝ}
    (hpert : IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a) :
    IsAFFGDStepSeq f x α_init (γ_init / a_init) α (scaledGamma γ a) := by
  rcases isPerturbedSmallAFFGD_iff.mp hpert with ⟨_, hγ0, ha0, hk⟩
  exact (isPerturbedSmallAFFGD_iff_isAFFGDStepSeq hγ0 ha0 (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1)).mp hpert

end SmallPerturbationDefs

section SmallPerturbationTransfer

section ArbitraryHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Monotonicity of the optimality gap under relaxed perturbed stepsize bounds
$0 \le \alpha_k$ and $L_k \alpha_k \le \tilde{\gamma}_k$. -/
theorem optGap_antitone_of_perturbed_bounds {f : E → ℝ} {α γ a : ℕ → ℝ} {x : ℕ → E}
    (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f) (hgd : IsGDSeq f α x)
    (hγ : ∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1) (ha : ∀ k : ℕ, a k ∈ Ioo (γ k) 1)
    (hα_nonneg : ∀ k : ℕ, 0 ≤ α k)
    (hα_L : ∀ k : ℕ, seqLocalSmoothness f x k * α k ≤ scaledGamma γ a k) :
    Antitone (optGap f x) :=
  optGap_antitone_of_bounds hf hdiff hgd (fun k ↦ scaledGamma_mem_Ioo (hγ k) (ha k))
    hα_nonneg hα_L

/-- Monotonicity of the optimality gap along small-perturbation AFFGD. -/
theorem perturbedSmallAFFGD_optGap_antitone {f : E → ℝ} {α_init γ_init a_init : ℝ}
    {α γ a : ℕ → ℝ} {x : ℕ → E} (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hgd : IsGDSeq f α x) (hpert : IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a) :
    Antitone (optGap f x) :=
  affgd_optGap_antitone hf hdiff hgd hpert.isAFFGDStepSeq

/-- **Sharp last-iterate optimality-gap bound ($k \ge 1$)** for small-perturbation AFFGD in any
real Hilbert space. -/
theorem optGap_le_affgd_sharp_of_scaledGamma {f : E → ℝ} {α_init γ_init a_init : ℝ}
    {α γ a : ℕ → ℝ} {x : ℕ → E} {xstar : E} (hsa : IsStandingAssumption f)
    (hgd : IsGDSeq f α x) (hpert : IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a)
    (hxstar : xstar ∈ minimizerSet f) {k : ℕ} (hk : 1 ≤ k) :
    optGap f x k ≤
      (‖x 0 - xstar‖ ^ 2 +
        2 * α 0 * ((scaledGamma γ a 0) ^ 2 / (1 - (scaledGamma γ a 0) ^ 2)) * optGap f x 0) /
        (2 * α 0 / (1 - (scaledGamma γ a 0) ^ 2) + 2 * ∑ i ∈ Finset.Ico 1 k, α i) :=
  optGap_le_affgd_sharp hsa hgd hpert.isAFFGDStepSeq hxstar hk

/-- **Last-iterate optimality-gap bound ($k \ge 2$)** for small-perturbation AFFGD in any real
Hilbert space. -/
theorem optGap_le_affgd_of_scaledGamma {f : E → ℝ} {α_init γ_init a_init : ℝ}
    {α γ a : ℕ → ℝ} {x : ℕ → E} {xstar : E} (hsa : IsStandingAssumption f)
    (hgd : IsGDSeq f α x) (hpert : IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a)
    (hxstar : xstar ∈ minimizerSet f) {k : ℕ} (hk : 2 ≤ k) :
    optGap f x k ≤
      (‖x 0 - xstar‖ ^ 2 +
        2 * α 0 * ((scaledGamma γ a 0) ^ 2 / (1 - (scaledGamma γ a 0) ^ 2)) * optGap f x 0) /
        (2 * ∑ i ∈ Finset.Ico 1 k, α i) :=
  optGap_le_affgd hsa hgd hpert.isAFFGDStepSeq hxstar hk

/-- **Last-iterate optimality-gap bound ($k \ge 2$)** for arbitrary stepsizes satisfying
$0 < \alpha_k$, $L_k \alpha_k \le \gamma_k / a_k$, and $\alpha_k \le \tilde{\alpha}_k^{(2)}$
(`main.tex:338, 343-347`). -/
theorem optGap_le_affgd_of_perturbed_bounds {f : E → ℝ} {α_init γ_init a_init : ℝ}
    {α γ a : ℕ → ℝ} {x : ℕ → E} {xstar : E} (hf : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x)
    (hγ : ∀ j : ℕ, γ j ∈ Ioo (0 : ℝ) 1) (ha : ∀ j : ℕ, a j ∈ Ioo (γ j) 1)
    (hα_pos : ∀ j : ℕ, 0 < α j)
    (hα_L : ∀ j : ℕ, seqLocalSmoothness f x j * α j ≤ γ j / a j)
    (hα_b2 : ∀ j : ℕ, α j ≤ perturbedBound2 α_init γ_init a_init α γ a j) {k : ℕ}
    (hk : 2 ≤ k) :
    optGap f x k ≤
      (‖x 0 - xstar‖ ^ 2 +
        2 * α 0 * ((scaledGamma γ a 0) ^ 2 / (1 - (scaledGamma γ a 0) ^ 2)) * optGap f x 0) /
        (2 * ∑ i ∈ Finset.Ico 1 k, α i) :=
  optGap_le_affgd_of_bounds hf hdiff hxstar hgd (fun j ↦ scaledGamma_mem_Ioo (hγ j) (ha j))
    hα_pos (fun j ↦ by simpa only [scaledGamma_apply] using hα_L j) hα_b2 hk

end ArbitraryHilbert

/-- Under `a k ∈ (γ k, 1)` and `γ k ∈ (0, 1)`, `Filter.liminf γ atTop ≠ 0` implies
`Filter.liminf (scaledGamma γ a) atTop ≠ 0` because `γ k < scaledGamma γ a k`. -/
theorem liminf_scaledGamma_ne_zero_of_liminf_ne_zero {γ a : ℕ → ℝ}
    (hγ : ∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1) (ha : ∀ k : ℕ, a k ∈ Ioo (γ k) 1)
    (hliminf : Filter.liminf γ atTop ≠ 0) :
    Filter.liminf (scaledGamma γ a) atTop ≠ 0 := by
  have h_ub_γ : ∀ᶠ y in Filter.map γ atTop, y ≤ 1 :=
    eventually_map.mpr (Eventually.of_forall fun k ↦ (hγ k).2.le)
  have h_ub_sc : ∀ᶠ y in Filter.map (scaledGamma γ a) atTop, y ≤ 1 :=
    eventually_map.mpr (Eventually.of_forall fun k ↦ (scaledGamma_mem_Ioo (hγ k) (ha k)).2.le)
  have hcobdd_γ : IsCoboundedUnder (· ≥ ·) atTop γ :=
    ⟨1, fun b hb ↦ let ⟨_, hy1, hy2⟩ := (hb.and h_ub_γ).exists; hy1.trans hy2⟩
  have hcobdd_sc : IsCoboundedUnder (· ≥ ·) atTop (scaledGamma γ a) :=
    ⟨1, fun b hb ↦ let ⟨_, hy1, hy2⟩ := (hb.and h_ub_sc).exists; hy1.trans hy2⟩
  have hbdd_γ : IsBoundedUnder (· ≥ ·) atTop γ :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦ (hγ k).1.le)⟩
  have h0_lt : 0 < Filter.liminf γ atTop :=
    lt_of_le_of_ne (le_liminf_of_le hcobdd_γ (Eventually.of_forall fun k ↦ (hγ k).1.le))
      (Ne.symm hliminf)
  have hle : Filter.liminf γ atTop ≤ Filter.liminf (scaledGamma γ a) atTop :=
    liminf_le_liminf
      (Eventually.of_forall fun k ↦ (scaledGamma_mem_Ioo_gamma (hγ k) (ha k)).1.le)
      hbdd_γ hcobdd_sc
  exact (h0_lt.trans_le hle).ne'

section ProperSpaceTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [ProperSpace E]

/-- **One-step adaptive Lyapunov decrease** for small-perturbation AFFGD via `scaledGamma`. -/
theorem lyapunovAFFGD_sub_le_of_scaledGamma {f : E → ℝ} {α_init γ_init a_init : ℝ}
    {α γ a : ℕ → ℝ} {x : ℕ → E} {xstar : E} (hsa : IsStandingAssumption f)
    (hgd : IsGDSeq f α x) (hpert : IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a)
    (hxstar : xstar ∈ minimizerSet f) (k : ℕ) :
    ∃ D_k : Set E, ∃ L_Dk : ℝ,
      x k ∈ D_k ∧ xstar ∈ D_k ∧ Convex ℝ D_k ∧ IsCompact D_k ∧ 0 < L_Dk ∧
        (∀ u ∈ D_k, ∀ v ∈ D_k, ‖gradient f v - gradient f u‖ ≤ L_Dk * ‖v - u‖) ∧
        lyapunovAFFGD f x α_init (γ_init / a_init) α (scaledGamma γ a) xstar (k + 1) -
          lyapunovAFFGD f x α_init (γ_init / a_init) α (scaledGamma γ a) xstar k ≤
            -(2 * (scaledGamma γ a k) ^ 2 / (1 - (scaledGamma γ a k) ^ 2)) *
              (perturbedBound2 α_init γ_init a_init α γ a k - α k) * optGap f x k -
              affgdDissipation f x α (scaledGamma γ a) L_Dk k := by
  simpa only [← perturbedBound2_def] using
    lyapunovAFFGD_sub_le hsa hgd hpert.isAFFGDStepSeq hxstar k

/-- **Uniform positive lower bound on stepsizes** for small-perturbation AFFGD under
`limsup (scaledGamma γ a) ≠ 1` and `liminf (scaledGamma γ a) ≠ 0`. -/
theorem affgd_step_ge_of_scaledGamma {f : E → ℝ} {α_init γ_init a_init : ℝ} {α γ a : ℕ → ℝ}
    {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hpert : IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a)
    (hlimsup : Filter.limsup (scaledGamma γ a) atTop ≠ 1)
    (hliminf : Filter.liminf (scaledGamma γ a) atTop ≠ 0) :
    ∃ α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, α_min ≤ α k :=
  affgd_step_ge_of_limsup_liminf hsa hgd hpert.isAFFGDStepSeq hlimsup hliminf

/-- $\mathcal{O}(1/k)$ optimality-gap rate for small-perturbation AFFGD. -/
theorem optGap_affgd_linear_rate_of_scaledGamma {f : E → ℝ} {α_init γ_init a_init : ℝ}
    {α γ a : ℕ → ℝ} {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hpert : IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a)
    (hlimsup : Filter.limsup (scaledGamma γ a) atTop ≠ 1)
    (hliminf : Filter.liminf (scaledGamma γ a) atTop ≠ 0) :
    ∃ C α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, 2 ≤ k →
      optGap f x k ≤ C / (2 * α_min * ((k : ℝ) - 1)) :=
  optGap_affgd_linear_rate_of_limsup_liminf hsa hgd hpert.isAFFGDStepSeq hlimsup hliminf

/-- Asymptotic optimality-gap convergence $F_k \to 0$ for small-perturbation AFFGD. -/
theorem tendsto_optGap_affgd_zero_of_scaledGamma {f : E → ℝ} {α_init γ_init a_init : ℝ}
    {α γ a : ℕ → ℝ} {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hpert : IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a)
    (hlimsup : Filter.limsup (scaledGamma γ a) atTop ≠ 1)
    (hliminf : Filter.liminf (scaledGamma γ a) atTop ≠ 0) :
    Tendsto (optGap f x) atTop (𝓝 0) :=
  tendsto_optGap_affgd_zero_of_limsup_liminf hsa hgd hpert.isAFFGDStepSeq hlimsup hliminf

/-- Gradient-norm convergence $\|\nabla f(x_k)\| \to 0$ for small-perturbation AFFGD. -/
theorem tendsto_norm_gradient_affgd_zero_of_scaledGamma {f : E → ℝ} {α_init γ_init a_init : ℝ}
    {α γ a : ℕ → ℝ} {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hpert : IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a)
    (hlimsup : Filter.limsup (scaledGamma γ a) atTop ≠ 1)
    (hliminf : Filter.liminf (scaledGamma γ a) atTop ≠ 0) :
    Tendsto (fun k : ℕ ↦ ‖gradient f (x k)‖) atTop (𝓝 0) :=
  tendsto_norm_gradient_affgd_zero_of_limsup_liminf hsa hgd hpert.isAFFGDStepSeq hlimsup hliminf

/-- Gradient-norm convergence $\|\nabla f(x_k)\| \to 0$ for arbitrary stepsizes satisfying
$\alpha_{\min} \le \alpha_k$, $L_k \alpha_k \le \gamma_k / a_k$, and
$\alpha_k \le \tilde{\alpha}_k^{(2)}$ (`main.tex:338, 343-347`). -/
theorem tendsto_norm_gradient_affgd_zero_of_perturbed_bounds {f : E → ℝ}
    {α_init γ_init a_init : ℝ} {α γ a : ℕ → ℝ} {x : ℕ → E}
    (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x) (hα_init : 0 < α_init)
    (hγ_init : γ_init ∈ Ioo (0 : ℝ) 1) (ha_init : a_init ∈ Ioo γ_init 1)
    (hγ : ∀ j : ℕ, γ j ∈ Ioo (0 : ℝ) 1) (ha : ∀ j : ℕ, a j ∈ Ioo (γ j) 1)
    (hα_lb : ∃ α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, α_min ≤ α k)
    (hα_L : ∀ j : ℕ, seqLocalSmoothness f x j * α j ≤ γ j / a j)
    (hα_b2 : ∀ j : ℕ, α j ≤ perturbedBound2 α_init γ_init a_init α γ a j) :
    Tendsto (fun k : ℕ ↦ ‖gradient f (x k)‖) atTop (𝓝 0) :=
  have hγ0_mem := div_mem_Ioo_self_of_mem_Ioo hγ_init ha_init
  tendsto_norm_gradient_affgd_zero_of_bounds hsa hgd hα_init
    ⟨hγ_init.1.trans hγ0_mem.1, hγ0_mem.2⟩ (fun j ↦ scaledGamma_mem_Ioo (hγ j) (ha j)) hα_lb
    (fun j ↦ by simpa only [scaledGamma_apply] using hα_L j) hα_b2

/-- Global iterate convergence $x_k \to x_\infty \in X^\star$ for small-perturbation AFFGD. -/
theorem tendsto_affgd_minimizer_of_scaledGamma {f : E → ℝ} {α_init γ_init a_init : ℝ}
    {α γ a : ℕ → ℝ} {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hpert : IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a)
    (hlimsup : Filter.limsup (scaledGamma γ a) atTop ≠ 1)
    (hliminf : Filter.liminf (scaledGamma γ a) atTop ≠ 0) :
    ∃ x_inf ∈ minimizerSet f, Tendsto x atTop (𝓝 x_inf) :=
  tendsto_affgd_minimizer hsa hgd hpert.isAFFGDStepSeq hlimsup hliminf

/-- **Uniform positive lower bound on stepsizes** for small-perturbation AFFGD under
`limsup (scaledGamma γ a) ≠ 1` and `liminf γ ≠ 0`. -/
theorem affgd_step_ge_of_scaledGamma_of_liminf {f : E → ℝ} {α_init γ_init a_init : ℝ}
    {α γ a : ℕ → ℝ} {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hpert : IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a)
    (hlimsup : Filter.limsup (scaledGamma γ a) atTop ≠ 1)
    (hliminf : Filter.liminf γ atTop ≠ 0) :
    ∃ α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, α_min ≤ α k :=
  affgd_step_ge_of_scaledGamma hsa hgd hpert hlimsup
    (liminf_scaledGamma_ne_zero_of_liminf_ne_zero
      (fun k ↦ ((isPerturbedSmallAFFGD_iff.mp hpert).2.2.2 k).1)
      (fun k ↦ ((isPerturbedSmallAFFGD_iff.mp hpert).2.2.2 k).2.1) hliminf)

/-- $\mathcal{O}(1/k)$ optimality-gap rate for small-perturbation AFFGD under
`limsup (scaledGamma γ a) ≠ 1` and `liminf γ ≠ 0`. -/
theorem optGap_affgd_linear_rate_of_scaledGamma_of_liminf {f : E → ℝ} {α_init γ_init a_init : ℝ}
    {α γ a : ℕ → ℝ} {x : ℕ → E} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hpert : IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a)
    (hlimsup : Filter.limsup (scaledGamma γ a) atTop ≠ 1)
    (hliminf : Filter.liminf γ atTop ≠ 0) :
    ∃ C α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, 2 ≤ k →
      optGap f x k ≤ C / (2 * α_min * ((k : ℝ) - 1)) :=
  optGap_affgd_linear_rate_of_scaledGamma hsa hgd hpert hlimsup
    (liminf_scaledGamma_ne_zero_of_liminf_ne_zero
      (fun k ↦ ((isPerturbedSmallAFFGD_iff.mp hpert).2.2.2 k).1)
      (fun k ↦ ((isPerturbedSmallAFFGD_iff.mp hpert).2.2.2 k).2.1) hliminf)

/-- Asymptotic optimality-gap convergence $F_k \to 0$ for small-perturbation AFFGD under
`limsup (scaledGamma γ a) ≠ 1` and `liminf γ ≠ 0`. -/
theorem tendsto_optGap_affgd_zero_of_scaledGamma_of_liminf {f : E → ℝ}
    {α_init γ_init a_init : ℝ} {α γ a : ℕ → ℝ} {x : ℕ → E} (hsa : IsStandingAssumption f)
    (hgd : IsGDSeq f α x) (hpert : IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a)
    (hlimsup : Filter.limsup (scaledGamma γ a) atTop ≠ 1)
    (hliminf : Filter.liminf γ atTop ≠ 0) :
    Tendsto (optGap f x) atTop (𝓝 0) :=
  tendsto_optGap_affgd_zero_of_scaledGamma hsa hgd hpert hlimsup
    (liminf_scaledGamma_ne_zero_of_liminf_ne_zero
      (fun k ↦ ((isPerturbedSmallAFFGD_iff.mp hpert).2.2.2 k).1)
      (fun k ↦ ((isPerturbedSmallAFFGD_iff.mp hpert).2.2.2 k).2.1) hliminf)

/-- Gradient-norm convergence $\|\nabla f(x_k)\| \to 0$ for small-perturbation AFFGD under
`limsup (scaledGamma γ a) ≠ 1` and `liminf γ ≠ 0`. -/
theorem tendsto_norm_gradient_affgd_zero_of_scaledGamma_of_liminf {f : E → ℝ}
    {α_init γ_init a_init : ℝ} {α γ a : ℕ → ℝ} {x : ℕ → E} (hsa : IsStandingAssumption f)
    (hgd : IsGDSeq f α x) (hpert : IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a)
    (hlimsup : Filter.limsup (scaledGamma γ a) atTop ≠ 1)
    (hliminf : Filter.liminf γ atTop ≠ 0) :
    Tendsto (fun k : ℕ ↦ ‖gradient f (x k)‖) atTop (𝓝 0) :=
  tendsto_norm_gradient_affgd_zero_of_scaledGamma hsa hgd hpert hlimsup
    (liminf_scaledGamma_ne_zero_of_liminf_ne_zero
      (fun k ↦ ((isPerturbedSmallAFFGD_iff.mp hpert).2.2.2 k).1)
      (fun k ↦ ((isPerturbedSmallAFFGD_iff.mp hpert).2.2.2 k).2.1) hliminf)

/-- Global iterate convergence $x_k \to x_\infty \in X^\star$ for small-perturbation AFFGD
under `limsup (scaledGamma γ a) ≠ 1` and `liminf γ ≠ 0`. -/
theorem tendsto_affgd_minimizer_of_scaledGamma_of_liminf {f : E → ℝ}
    {α_init γ_init a_init : ℝ} {α γ a : ℕ → ℝ} {x : ℕ → E} (hsa : IsStandingAssumption f)
    (hgd : IsGDSeq f α x) (hpert : IsPerturbedSmallAFFGD f x α_init γ_init a_init α γ a)
    (hlimsup : Filter.limsup (scaledGamma γ a) atTop ≠ 1)
    (hliminf : Filter.liminf γ atTop ≠ 0) :
    ∃ x_inf ∈ minimizerSet f, Tendsto x atTop (𝓝 x_inf) :=
  tendsto_affgd_minimizer_of_scaledGamma hsa hgd hpert hlimsup
    (liminf_scaledGamma_ne_zero_of_liminf_ne_zero
      (fun k ↦ ((isPerturbedSmallAFFGD_iff.mp hpert).2.2.2 k).1)
      (fun k ↦ ((isPerturbedSmallAFFGD_iff.mp hpert).2.2.2 k).2.1) hliminf)

end ProperSpaceTransfer

end SmallPerturbationTransfer

section LargePerturbationRegime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **One-step perturbation Lyapunov inequality** in relaxed form, valid in any real Hilbert
space `E` for
convex differentiable `f : E → ℝ`, `xstar ∈ minimizerSet f`, `IsGDSeq f α x`, `0 ≤ α k`, and
`seqLocalSmoothness f x k * α k ≤ γ k / a k` (with no finite-dimensionality or nondegeneracy
assumptions on `L_k` or `α (k + 1)`):
$V^{\mathrm{p}}_{k+1}(x^\star) - V^{\mathrm{p}}_k(x^\star) \le
-(\alpha_{k-1}^2 / \alpha_k^2 - \gamma_k^2 / a_k^2) \|x_{k+1} - x_k\|^2 - 2\alpha_k F_{k+1}$. -/
theorem lyapunovPerturbed_sub_le_of_le {f : E → ℝ} {α_init : ℝ} {α γ a : ℕ → ℝ}
    {x : ℕ → E} {xstar : E} {k : ℕ} (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x) (hα_nonneg : 0 ≤ α k)
    (hα_L : seqLocalSmoothness f x k * α k ≤ γ k / a k) :
    lyapunovPerturbed x α_init α xstar (k + 1) - lyapunovPerturbed x α_init α xstar k ≤
      -((prevAlpha α_init α k) ^ 2 / (α k) ^ 2 - (γ k) ^ 2 / (a k) ^ 2) *
        ‖x (k + 1) - x k‖ ^ 2 - 2 * α k * optGap f x (k + 1) := by
  have hdiff_x : x k - x (k + 1) = α k • gradient f (x k) := by
    rw [isGDSeq_iff.mp hgd k]; abel
  have hnorm_step : ‖x (k + 1) - x k‖ ^ 2 = (α k) ^ 2 * ‖gradient f (x k)‖ ^ 2 := by
    rw [← norm_neg, neg_sub, hdiff_x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_next :
      ‖x (k + 2) - x (k + 1)‖ ^ 2 = (α (k + 1)) ^ 2 * ‖gradient f (x (k + 1))‖ ^ 2 := by
    rw [show x (k + 2) - x (k + 1) = -(α (k + 1) • gradient f (x (k + 1))) by
        rw [isGDSeq_iff.mp hgd (k + 1)]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnext_le : (α k / α (k + 1)) ^ 2 * ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤
      (α k) ^ 2 * ‖gradient f (x (k + 1))‖ ^ 2 := by
    rw [hnorm_next]
    by_cases hα1 : α (k + 1) = 0
    · simp only [hα1, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, mul_zero]
      positivity
    · have heq : (α k / α (k + 1)) ^ 2 * ((α (k + 1)) ^ 2 * ‖gradient f (x (k + 1))‖ ^ 2) =
          (α k) ^ 2 * ‖gradient f (x (k + 1))‖ ^ 2 := by
        field_simp [hα1]
      exact heq.le
  have hpyth1 : ‖x (k + 1) - xstar‖ ^ 2 - ‖x k - xstar‖ ^ 2 =
      -2 * α k * ⟪gradient f (x k), x k - xstar⟫ + (α k) ^ 2 * ‖gradient f (x k)‖ ^ 2 := by
    rw [show x (k + 1) - xstar = (x k - xstar) - α k • gradient f (x k) by
        rw [isGDSeq_iff.mp hgd k]; abel,
      norm_sub_sq_real, inner_smul_right, real_inner_comm (x k - xstar),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hdiff z).hasGradientAt)).mp hf
  have hconv_star := htan (x k) (mem_univ _) xstar (mem_univ _)
  rw [show xstar - x k = -(x k - xstar) by abel, inner_neg_right] at hconv_star
  have hgap_k : optGap f x k ≤ ⟪gradient f (x k), x k - xstar⟫ := by
    rw [optGap_eq_sub_of_mem_minimizerSet hxstar]; linarith
  have hmul_gap : 2 * α k * optGap f x k ≤ 2 * α k * ⟪gradient f (x k), x k - xstar⟫ :=
    mul_le_mul_of_nonneg_left hgap_k (by positivity)
  have hid : (α k) ^ 2 * ‖gradient f (x k)‖ ^ 2 =
      (α k) ^ 2 * ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2 -
        (α k) ^ 2 * ‖gradient f (x (k + 1))‖ ^ 2 +
        2 * α k * ⟪gradient f (x (k + 1)), x k - x (k + 1)⟫ := by
    rw [hdiff_x, inner_smul_right, norm_sub_sq_real]; ring
  have hgrad_diff : ‖gradient f (x (k + 1)) - gradient f (x k)‖ =
      seqLocalSmoothness f x k * ‖x (k + 1) - x k‖ := by
    by_cases heq : x (k + 1) = x k
    · simp [heq]
    · rw [seqLocalSmoothness_apply, localSmoothnessEst_apply,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq))]
  have hL_sq : (α k) ^ 2 * ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2 ≤
      ((γ k) ^ 2 / (a k) ^ 2) * ‖x (k + 1) - x k‖ ^ 2 := by
    rw [show (α k) ^ 2 * ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2 =
        (seqLocalSmoothness f x k * α k) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 by
      rw [hgrad_diff, mul_pow]; ring]
    have hnn : 0 ≤ seqLocalSmoothness f x k * α k :=
      mul_nonneg (seqLocalSmoothness_nonneg f x k) hα_nonneg
    have hsq_le : (seqLocalSmoothness f x k * α k) ^ 2 ≤ (γ k) ^ 2 / (a k) ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ hnn hα_L 2
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  have hconv_step := htan (x (k + 1)) (mem_univ _) (x k) (mem_univ _)
  have hconv_mul : 2 * α k * ⟪gradient f (x (k + 1)), x k - x (k + 1)⟫ ≤
      2 * α k * (optGap f x k - optGap f x (k + 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [optGap_apply, optGap_apply]
    linarith
  have hdiv_prev : (prevAlpha α_init α k / α k) ^ 2 = (prevAlpha α_init α k) ^ 2 / (α k) ^ 2 :=
    div_pow _ _ _
  rw [lyapunovPerturbed_apply, lyapunovPerturbed_apply, prevAlpha_succ, hdiv_prev]
  linarith

/-- **One-step perturbation Lyapunov inequality** on any real Hilbert space `E`: under
`IsStandingAssumption f`, `IsGDSeq f α x`, `xstar ∈ minimizerSet f`, `γ k ∈ (0, 1)`,
`a k ∈ (0, γ k]`, and $\alpha_k = \gamma_k / (a_k L_k)$, the perturbation Lyapunov function
satisfies
$V^{\mathrm{p}}_{k+1}(x^\star) - V^{\mathrm{p}}_k(x^\star) \le
-(\alpha_{k-1}^2 / \alpha_k^2 - \gamma_k^2 / a_k^2) \|x_{k+1} - x_k\|^2 - 2\alpha_k F_{k+1}$. -/
theorem lyapunovPerturbed_sub_le {f : E → ℝ} {α_init : ℝ} {α γ a : ℕ → ℝ} {x : ℕ → E}
    {xstar : E} {k : ℕ} (hsa : IsStandingAssumption f) (hgd : IsGDSeq f α x)
    (hxstar : xstar ∈ minimizerSet f) (hγk : γ k ∈ Ioo (0 : ℝ) 1)
    (hak : a k ∈ Ioc (0 : ℝ) (γ k)) (hαk : α k = γ k / (a k * seqLocalSmoothness f x k)) :
    lyapunovPerturbed x α_init α xstar (k + 1) - lyapunovPerturbed x α_init α xstar k ≤
      -((prevAlpha α_init α k) ^ 2 / (α k) ^ 2 - (γ k) ^ 2 / (a k) ^ 2) *
        ‖x (k + 1) - x k‖ ^ 2 - 2 * α k * optGap f x (k + 1) := by
  have hα_nonneg : 0 ≤ α k := by
    rw [hαk]
    have hL_nn := seqLocalSmoothness_nonneg f x k
    have hγ_pos := hγk.1
    have ha_pos := hak.1
    positivity
  have hα_L : seqLocalSmoothness f x k * α k ≤ γ k / a k := by
    rw [hαk]
    by_cases hL0 : seqLocalSmoothness f x k = 0
    · simp only [hL0, mul_zero, div_zero]
      exact (div_pos hγk.1 hak.1).le
    · have heq : seqLocalSmoothness f x k * (γ k / (a k * seqLocalSmoothness f x k)) =
          γ k / a k := by
        field_simp [hak.1.ne', hL0]
      exact heq.le
  exact lyapunovPerturbed_sub_le_of_le hsa.2.1 hsa.1.1 hxstar hgd hα_nonneg hα_L

/-- **One-step decrease of $V^{\mathrm{p}}_k(x^\star)$ under the stepsize growth bound**: if
$\alpha_k \le \frac{a_k}{\gamma_k} \alpha_{k-1}$ and $L_k \alpha_k \le \gamma_k / a_k$, then
$V^{\mathrm{p}}_{k+1}(x^\star) \le V^{\mathrm{p}}_k(x^\star)$, even when $L_k \alpha_k > 1$. -/
theorem lyapunovPerturbed_succ_le_of_growth_bound {f : E → ℝ} {α_init : ℝ} {α γ a : ℕ → ℝ}
    {x : ℕ → E} {xstar : E} {k : ℕ} (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x) (hα_nonneg : 0 ≤ α k)
    (hγk : 0 < γ k) (hak : 0 < a k) (hα_L : seqLocalSmoothness f x k * α k ≤ γ k / a k)
    (hgrowth : α k ≤ (a k / γ k) * prevAlpha α_init α k) :
    lyapunovPerturbed x α_init α xstar (k + 1) ≤ lyapunovPerturbed x α_init α xstar k := by
  have hsub := lyapunovPerturbed_sub_le_of_le (α_init := α_init) hf hdiff hxstar hgd hα_nonneg
    hα_L
  have hdiss1 : 0 ≤ ((prevAlpha α_init α k) ^ 2 / (α k) ^ 2 - (γ k) ^ 2 / (a k) ^ 2) *
      ‖x (k + 1) - x k‖ ^ 2 := by
    by_cases hα0 : α k = 0
    · have hx_eq : x (k + 1) = x k := by simp [isGDSeq_iff.mp hgd k, hα0]
      simp [hx_eq]
    · have hα_pos : 0 < α k := lt_of_le_of_ne hα_nonneg (Ne.symm hα0)
      have hratio : γ k / a k ≤ prevAlpha α_init α k / α k := by
        rw [div_le_div_iff₀ hak hα_pos]
        have hmul := mul_le_mul_of_nonneg_left hgrowth hγk.le
        have hsimp : γ k * ((a k / γ k) * prevAlpha α_init α k) = a k * prevAlpha α_init α k := by
          field_simp [hγk.ne']
        linarith
      have hsq : (γ k) ^ 2 / (a k) ^ 2 ≤ (prevAlpha α_init α k) ^ 2 / (α k) ^ 2 := by
        rw [← div_pow, ← div_pow]
        exact pow_le_pow_left₀ (div_nonneg hγk.le hak.le) hratio 2
      exact mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg _)
  have hdiss2 : 0 ≤ 2 * α k * optGap f x (k + 1) :=
    mul_nonneg (mul_nonneg two_pos.le hα_nonneg) (optGap_nonneg ⟨xstar, hxstar⟩ x (k + 1))
  linarith

/-- Antitonicity of the perturbation Lyapunov sequence $V^{\mathrm{p}}_k(x^\star)$ under the
growth bound $\alpha_k \le \frac{a_k}{\gamma_k}\alpha_{k-1}$ (`main.tex:381`). -/
theorem lyapunovPerturbed_antitone_of_growth_bound {f : E → ℝ} {α_init : ℝ} {α γ a : ℕ → ℝ}
    {x : ℕ → E} {xstar : E} (hf : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f)
    (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x)
    (hα_nonneg : ∀ k : ℕ, 0 ≤ α k) (hγ : ∀ k : ℕ, 0 < γ k) (ha : ∀ k : ℕ, 0 < a k)
    (hα_L : ∀ k : ℕ, seqLocalSmoothness f x k * α k ≤ γ k / a k)
    (hgrowth : ∀ k : ℕ, α k ≤ (a k / γ k) * prevAlpha α_init α k) :
    Antitone (lyapunovPerturbed x α_init α xstar) :=
  antitone_nat_of_succ_le fun k ↦
    lyapunovPerturbed_succ_le_of_growth_bound hf hdiff hxstar hgd (hα_nonneg k) (hγ k) (ha k)
      (hα_L k) (hgrowth k)

/-- Uniform iterate distance bound $\|x_k - x^\star\| \le \sqrt{V^{\mathrm{p}}_0(x^\star)}$
under the perturbation growth bound (`main.tex:381`). -/
theorem norm_sub_minimizer_le_perturbed_of_growth_bound {f : E → ℝ} {α_init : ℝ}
    {α γ a : ℕ → ℝ} {x : ℕ → E} {xstar : E} (hf : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x)
    (hα_nonneg : ∀ k : ℕ, 0 ≤ α k) (hγ : ∀ k : ℕ, 0 < γ k) (ha : ∀ k : ℕ, 0 < a k)
    (hα_L : ∀ k : ℕ, seqLocalSmoothness f x k * α k ≤ γ k / a k)
    (hgrowth : ∀ k : ℕ, α k ≤ (a k / γ k) * prevAlpha α_init α k) (k : ℕ) :
    ‖x k - xstar‖ ≤ Real.sqrt (lyapunovPerturbed x α_init α xstar 0) := by
  have hle := lyapunovPerturbed_antitone_of_growth_bound hf hdiff hxstar hgd hα_nonneg
    hγ ha hα_L hgrowth (Nat.zero_le k)
  rw [← Real.sqrt_sq (norm_nonneg (x k - xstar))]
  refine Real.sqrt_le_sqrt ?_
  rw [lyapunovPerturbed_apply] at hle
  have hnn : 0 ≤ (prevAlpha α_init α k / α k) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by positivity
  linarith

/-- Summability of $\alpha_k F_{k+1}$ under the perturbation growth bound (`main.tex:381`). -/
theorem summable_alpha_mul_optGap_succ_of_growth_bound {f : E → ℝ} {α_init : ℝ}
    {α γ a : ℕ → ℝ} {x : ℕ → E} {xstar : E} (hf : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x)
    (hα_nonneg : ∀ k : ℕ, 0 ≤ α k) (hγ : ∀ k : ℕ, 0 < γ k) (ha : ∀ k : ℕ, 0 < a k)
    (hα_L : ∀ k : ℕ, seqLocalSmoothness f x k * α k ≤ γ k / a k)
    (hgrowth : ∀ k : ℕ, α k ≤ (a k / γ k) * prevAlpha α_init α k) :
    Summable (fun k : ℕ ↦ α k * optGap f x (k + 1)) := by
  have hstep : ∀ k : ℕ, 2 * α k * optGap f x (k + 1) ≤
      lyapunovPerturbed x α_init α xstar k - lyapunovPerturbed x α_init α xstar (k + 1) := by
    intro k
    have hsub := lyapunovPerturbed_sub_le_of_le (α_init := α_init) hf hdiff hxstar hgd
      (hα_nonneg k) (hα_L k)
    have hdiss1 : 0 ≤ ((prevAlpha α_init α k) ^ 2 / (α k) ^ 2 - (γ k) ^ 2 / (a k) ^ 2) *
        ‖x (k + 1) - x k‖ ^ 2 := by
      by_cases hα0 : α k = 0
      · have hx_eq : x (k + 1) = x k := by simp [isGDSeq_iff.mp hgd k, hα0]
        simp [hx_eq]
      · have hα_pos : 0 < α k := lt_of_le_of_ne (hα_nonneg k) (Ne.symm hα0)
        have hratio : γ k / a k ≤ prevAlpha α_init α k / α k := by
          rw [div_le_div_iff₀ (ha k) hα_pos]
          have hmul := mul_le_mul_of_nonneg_left (hgrowth k) (hγ k).le
          have hsimp : γ k * ((a k / γ k) * prevAlpha α_init α k) = a k * prevAlpha α_init α k := by
            field_simp [(hγ k).ne']
          linarith
        have hsq : (γ k) ^ 2 / (a k) ^ 2 ≤ (prevAlpha α_init α k) ^ 2 / (α k) ^ 2 := by
          rw [← div_pow, ← div_pow]
          exact pow_le_pow_left₀ (div_nonneg (hγ k).le (ha k).le) hratio 2
        exact mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg _)
    linarith
  have hsumm_two : Summable (fun k : ℕ ↦ 2 * α k * optGap f x (k + 1)) :=
    summable_of_sum_range_le
      (fun k ↦ mul_nonneg (mul_nonneg two_pos.le (hα_nonneg k))
        (optGap_nonneg ⟨xstar, hxstar⟩ x (k + 1)))
      (show ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 * α k * optGap f x (k + 1) ≤
          lyapunovPerturbed x α_init α xstar 0 from fun n ↦ by
        have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ hstep k
        rw [Finset.sum_range_sub' (fun k ↦ lyapunovPerturbed x α_init α xstar k) n] at hsum
        have hVn_nn : 0 ≤ lyapunovPerturbed x α_init α xstar n := by
          rw [lyapunovPerturbed_apply]
          positivity
        linarith)
  have hsumm_half := Summable.mul_left (1 / 2) hsumm_two
  convert hsumm_half using 2
  ring

/-- Asymptotic optimality-gap convergence $F_k \to 0$ under the perturbation growth bound when
stepsizes are uniformly bounded below by $\alpha_{\min} > 0$ (`main.tex:381`). -/
theorem tendsto_optGap_zero_of_perturbation_growth_bound {f : E → ℝ} {α_init : ℝ}
    {α γ a : ℕ → ℝ} {x : ℕ → E} {xstar : E} (hf : ConvexOn ℝ univ f)
    (hdiff : Differentiable ℝ f) (hxstar : xstar ∈ minimizerSet f) (hgd : IsGDSeq f α x)
    (hα_nonneg : ∀ k : ℕ, 0 ≤ α k) (hγ : ∀ k : ℕ, 0 < γ k) (ha : ∀ k : ℕ, 0 < a k)
    (hα_L : ∀ k : ℕ, seqLocalSmoothness f x k * α k ≤ γ k / a k)
    (hgrowth : ∀ k : ℕ, α k ≤ (a k / γ k) * prevAlpha α_init α k)
    (hα_lb : ∃ α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, α_min ≤ α k) :
    Tendsto (optGap f x) atTop (𝓝 0) := by
  obtain ⟨α_min, hα_min_pos, hα_min⟩ := hα_lb
  have htend_prod :=
    (summable_alpha_mul_optGap_succ_of_growth_bound hf hdiff hxstar hgd hα_nonneg hγ ha hα_L
      hgrowth).tendsto_atTop_zero
  have htend_scaled : Tendsto (fun k : ℕ ↦ α_min * optGap f x (k + 1)) atTop (𝓝 0) :=
    squeeze_zero'
      (Eventually.of_forall fun k ↦ mul_nonneg hα_min_pos.le
        (optGap_nonneg ⟨xstar, hxstar⟩ x (k + 1)))
      (Eventually.of_forall fun k ↦
        mul_le_mul_of_nonneg_right (hα_min k) (optGap_nonneg ⟨xstar, hxstar⟩ x (k + 1)))
      htend_prod
  have htend_succ : Tendsto (fun k : ℕ ↦ optGap f x (k + 1)) atTop (𝓝 0) := by
    have hmul := htend_scaled.const_mul (1 / α_min)
    rw [show (fun k : ℕ ↦ (1 / α_min) * (α_min * optGap f x (k + 1))) =
        fun k : ℕ ↦ optGap f x (k + 1) by
      ext k; field_simp [hα_min_pos.ne'], mul_zero] at hmul
    exact hmul
  exact (tendsto_add_atTop_iff_nat 1).mp htend_succ

end LargePerturbationRegime

section RobustnessNonVacuity

private lemma half_sq_gradient (t : ℝ) :
    gradient (fun s : ℝ ↦ s ^ 2 / 2) t = t := by
  have hf_eq : (fun s : ℝ ↦ s ^ 2 / 2) = fun s : ℝ ↦ ‖s‖ ^ 2 / 2 := by
    ext s; simp [Real.norm_eq_abs, sq_abs]
  have hbase : TauCeti.HasLipschitzGrad 1 (fun s : ℝ ↦ s ^ 2 / 2) id := by
    rw [hf_eq]; exact TauCeti.hasLipschitzGrad_half_norm_sq
  exact ((hbase.hasFDerivAt t).hasGradientAt.gradient).trans
    ((InnerProductSpace.toDual ℝ ℝ).symm_apply_apply t)

private lemma half_sq_zero_mem_minimizerSet :
    (0 : ℝ) ∈ minimizerSet (fun t : ℝ ↦ t ^ 2 / 2) := by
  rw [mem_minimizerSet_iff]
  intro y _
  norm_num
  positivity

private lemma half_sq_isStandingAssumption :
    IsStandingAssumption (fun t : ℝ ↦ t ^ 2 / 2) := by
  have hf_eq : (fun t : ℝ ↦ t ^ 2 / 2) = fun t : ℝ ↦ ‖t‖ ^ 2 / 2 := by
    ext t; simp [Real.norm_eq_abs, sq_abs]
  have hbase : TauCeti.HasLipschitzGrad 1 (fun t : ℝ ↦ t ^ 2 / 2) id := by
    rw [hf_eq]; exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hsmooth :
      TauCeti.HasLipschitzGrad 1 (fun t : ℝ ↦ t ^ 2 / 2)
        (gradient (fun t : ℝ ↦ t ^ 2 / 2)) := by
    refine ⟨hbase.nonneg, fun t ↦ ?_, fun t₁ t₂ ↦ ?_⟩
    · rw [half_sq_gradient t]; exact hbase.hasFDerivAt t
    · rw [half_sq_gradient t₁, half_sq_gradient t₂]; exact hbase.lipschitz t₁ t₂
  have hconv : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2 / 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  exact ⟨isLocallySmooth_of_hasLipschitzGrad one_pos hsmooth, hconv,
    ⟨0, half_sq_zero_mem_minimizerSet⟩⟩

private lemma half_sq_localSmoothnessEst_eq_one {y x : ℝ} (hyx : y ≠ x) :
    localSmoothnessEst (fun t : ℝ ↦ t ^ 2 / 2) y x = 1 := by
  rw [localSmoothnessEst_apply, half_sq_gradient y, half_sq_gradient x]
  exact div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx))

/-- **Joint non-vacuity witness** for the small-perturbation AFFGD regime (`main.tex:335-349`)
on `ℝ` with $f(t) = t^2 / 2$, $\gamma_k = 1/3$, $a_k = 2/3$, $\tilde{\gamma}_k = 1/2$,
$\alpha_{\mathrm{init}} = 1/2$, $\alpha_k = 1/2$, and $x_k = (1/2)^k$. -/
theorem robustness_smallPerturbation_nonvacuous :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let γ : ℕ → ℝ := fun _ ↦ 1 / 3
    let a : ℕ → ℝ := fun _ ↦ 2 / 3
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    IsStandingAssumption f ∧ (0 : ℝ) ∈ minimizerSet f ∧ x 0 = 1 ∧
      IsGDSeq f α x ∧ IsPerturbedSmallAFFGD f x (1 / 2) (1 / 3) (2 / 3) α γ a ∧
      (∀ k : ℕ, scaledGamma γ a k = 1 / 2) ∧
      Filter.limsup (scaledGamma γ a) atTop ≠ 1 ∧
      Filter.liminf (scaledGamma γ a) atTop ≠ 0 := by
  intro f γ a α x
  have hgd : IsGDSeq f α x := by
    intro k
    simp only [f, α, x, half_sq_gradient, smul_eq_mul]
    rw [pow_succ']
    ring
  have hL : ∀ k : ℕ, seqLocalSmoothness f x k = 1 := fun k ↦ by
    rw [seqLocalSmoothness_apply]
    refine half_sq_localSmoothnessEst_eq_one ?_
    simp only [x]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    rw [pow_succ']
    linarith
  have hpert : IsPerturbedSmallAFFGD f x (1 / 2) (1 / 3) (2 / 3) α γ a := by
    rw [isPerturbedSmallAFFGD_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun k ↦ ⟨by norm_num, by norm_num, ?_⟩⟩
    have hLk : seqLocalSmoothness f x k = 1 := hL k
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by rw [hLk]; exact one_ne_zero))]
    have hb1 : perturbedBound1 f x γ a k = 1 / 2 := by
      rw [perturbedBound1_apply, hLk]
      norm_num [γ, a]
    have hb2 : perturbedBound2 (1 / 2) (1 / 3) (2 / 3) α γ a k = 2 := by
      rw [perturbedBound2_apply]
      cases k <;>
        norm_num [prevAlpha_zero, prevAlpha_succ, prevGamma_zero, prevGamma_succ, α, γ, a]
    rw [hb1, hb2]
    norm_num [α]
  have hscaled : ∀ k : ℕ, scaledGamma γ a k = 1 / 2 := fun k ↦ by
    rw [scaledGamma_apply]
    norm_num [γ, a]
  refine ⟨half_sq_isStandingAssumption, half_sq_zero_mem_minimizerSet, by norm_num [x], hgd,
    hpert, hscaled, ?_, ?_⟩
  · have hfn : scaledGamma γ a = fun _ ↦ (1 / 2 : ℝ) := funext hscaled
    rw [hfn, Filter.limsup_const]
    norm_num
  · have hfn : scaledGamma γ a = fun _ ↦ (1 / 2 : ℝ) := funext hscaled
    rw [hfn, Filter.liminf_const]
    norm_num

/-- **Joint non-vacuity witness** on `ℝ` for the large-perturbation Lyapunov inequality and the
stepsize growth bound with $f(t) = t^2 / 2$, $x_0 = 1$,
$\alpha_{\mathrm{init}} = 3$, $\gamma_k = 1/2$, $\alpha_k = 1 + (1/4)^{k+1}$, and
$a_k = \frac{1/2}{1 + (1/4)^{k+1}}$, realizing strict $1 < L_k \alpha_k$ and decreasing
$V^{\mathrm{p}}_k(0)$ for all $k \in \mathbb{N}$. -/
theorem robustness_largePerturbation_nonvacuous :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let γ : ℕ → ℝ := fun _ ↦ 1 / 2
    let α : ℕ → ℝ := fun k ↦ 1 + (1 / 4 : ℝ) ^ (k + 1)
    let a : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) / (1 + (1 / 4 : ℝ) ^ (k + 1))
    let x : ℕ → ℝ := Nat.rec 1 fun k xk ↦ xk - α k * xk
    IsStandingAssumption f ∧ (0 : ℝ) ∈ minimizerSet f ∧ x 0 = 1 ∧
      (∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1) ∧ (∀ k : ℕ, a k ∈ Ioc (0 : ℝ) (γ k)) ∧
      IsGDSeq f α x ∧
      (∀ k : ℕ, α k = γ k / (a k * seqLocalSmoothness f x k)) ∧
      (∀ k : ℕ, α k ≤ (a k / γ k) * prevAlpha 3 α k) ∧
      (∀ k : ℕ, 1 < seqLocalSmoothness f x k * α k) ∧
      Antitone (lyapunovPerturbed x 3 α 0) := by
  intro f γ α a x
  have hx_ne : ∀ k : ℕ, x k ≠ 0 := fun k ↦ by
    induction k with
    | zero => simp [x]
    | succ m ih =>
      dsimp only [x]
      have hfactor : x m - α m * x m = -((1 / 4 : ℝ) ^ (m + 1)) * x m := by
        dsimp only [α]; ring
      rw [hfactor]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) ih
  have hgd : IsGDSeq f α x := fun k ↦ by
    dsimp only [x]
    simp only [f, half_sq_gradient, smul_eq_mul]
  have hα_pos : ∀ k : ℕ, 0 < α k := fun k ↦ by
    dsimp only [α]; positivity
  have hL : ∀ k : ℕ, seqLocalSmoothness f x k = 1 := fun k ↦ by
    rw [seqLocalSmoothness_apply]
    refine half_sq_localSmoothnessEst_eq_one ?_
    have hsub : x (k + 1) - x k = -(α k * x k) := by
      rw [isGDSeq_iff.mp hgd k, half_sq_gradient, smul_eq_mul]; abel
    exact sub_ne_zero.mp
      (by rw [hsub]; exact neg_ne_zero.mpr (mul_ne_zero (hα_pos k).ne' (hx_ne k)))
  have hγ_mem : ∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1 := fun _ ↦ by norm_num [γ]
  have ha_mem : ∀ k : ℕ, a k ∈ Ioc (0 : ℝ) (γ k) := fun k ↦ by
    have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 1) := by positivity
    have hden_gt : (1 : ℝ) < 1 + (1 / 4 : ℝ) ^ (k + 1) := by linarith
    refine ⟨div_pos (by norm_num) (zero_lt_one.trans hden_gt), ?_⟩
    dsimp only [a, γ]
    exact (div_le_iff₀ (zero_lt_one.trans hden_gt)).mpr (by linarith)
  have hα_law : ∀ k : ℕ, α k = γ k / (a k * seqLocalSmoothness f x k) := fun k ↦ by
    rw [hL k]
    have hden : 1 + (1 / 4 : ℝ) ^ (k + 1) ≠ 0 := (hα_pos k).ne'
    dsimp only [α, γ, a]
    field_simp [hden]
  have hgrowth : ∀ k : ℕ, α k ≤ (a k / γ k) * prevAlpha 3 α k := fun k ↦ by
    have hratio : a k / γ k = 1 / α k := by
      dsimp only [a, γ, α]
      have hden : 1 + (1 / 4 : ℝ) ^ (k + 1) ≠ 0 := (hα_pos k).ne'
      field_simp [hden]
    rw [hratio, one_div_mul_eq_div, le_div_iff₀ (hα_pos k)]
    cases k with
    | zero =>
      dsimp only [α]
      rw [prevAlpha_zero]
      norm_num
    | succ m =>
      rw [prevAlpha_succ]
      set t : ℝ := (1 / 4 : ℝ) ^ (m + 1)
      have ht_pos : 0 < t := by positivity
      have ht_le : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hα_succ : α (m + 1) = 1 + t / 4 := by
        dsimp only [α, t]
        rw [pow_succ']
        ring
      have hα_m : α m = 1 + t := rfl
      rw [hα_succ, hα_m]
      nlinarith
  have hstrict : ∀ k : ℕ, 1 < seqLocalSmoothness f x k * α k := fun k ↦ by
    rw [hL k, one_mul]
    have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 1) := by positivity
    dsimp only [α]
    linarith
  have hanti : Antitone (lyapunovPerturbed x 3 α 0) :=
    lyapunovPerturbed_antitone_of_growth_bound half_sq_isStandingAssumption.2.1
      half_sq_isStandingAssumption.1.1 half_sq_zero_mem_minimizerSet hgd
      (fun k ↦ (hα_pos k).le) (fun k ↦ (hγ_mem k).1) (fun k ↦ (ha_mem k).1)
      (fun k ↦ by
        have heq : seqLocalSmoothness f x k * α k = γ k / a k := by
          rw [hα_law k, hL k]
          dsimp only [γ, a]
          have hden : 1 + (1 / 4 : ℝ) ^ (k + 1) ≠ 0 := (hα_pos k).ne'
          field_simp [hden]
        exact heq.le)
      hgrowth
  exact ⟨half_sq_isStandingAssumption, half_sq_zero_mem_minimizerSet, rfl, hγ_mem, ha_mem,
    hgd, hα_law, hgrowth, hstrict, hanti⟩

end RobustnessNonVacuity

end Papers.arxiv_2508_19100
