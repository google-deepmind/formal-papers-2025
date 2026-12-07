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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Caputo Fractional Derivative, 2SED Exponent Adaptation, and 2SEDFOSGD Iteration

Formalization of Section 3.1–3.3 (`root.tex:255–303`) and Section 4.1, Assumption 5
(`root.tex:336–339`) of `arXiv:2503.13764v2`:

- **Definition 5 (`root.tex:260–267`)**: Caputo fractional derivative $D_t^\alpha f(t)$ for
  $n - 1 < \alpha < n$, together with vanishing on constant functions ($D_t^\alpha c = 0$).
- **2SED Adaptive Fractional Order (Section 3.2, `root.tex:274–278`)**: Layerwise exponent
  $\alpha_t^{(j)} = \alpha_0 - \beta (d_\zeta^{(j)}(\varepsilon)|_t / d_{\max})$ and range
  preservation $\alpha_t^{(j)} \in [\alpha_0 - \beta, \alpha_0] \subseteq (0, 1]$.
- **Gamma and Fractional Offset Power Bounds (Section 4.1, Assumption 5, `root.tex:336–339`)**:
  Positive two-sided bounds on $\Gamma(2 - \alpha_t^{(j)})$ for $\alpha_t^{(j)} \in (0, 1]$ and
  on $(\|\theta^j_t - \theta^j_{t-1}\| + \delta)^{1 - \alpha_t^{(j)}}$, yielding the effective
  layerwise step-size bracket $\eta_t^j \in [\mu_t c_\Delta / C_\Gamma, \mu_t C_\Delta / c_\Gamma]$.
- **Layer-Decomposed Parameter Space & 2SEDFOSGD Iteration (Algorithm 1, `root.tex:280–303`)**:
  Canonical Hilbert-space carrier
  `LayerParamSpace d := WithLp 2 (∀ j : Fin L, EuclideanSpace ℝ (Fin (d j)))`
  and the recursive parameter update rule.

## Main declarations

- `Papers.arxiv_2503_13764.caputoDeriv`: Definition 5 (`root.tex:260–267`).
- `Papers.arxiv_2503_13764.caputoDeriv_const`: vanishing of the Caputo derivative on constants.
- `Papers.arxiv_2503_13764.adaptiveFractionalOrder`: 2SED-modulated fractional exponent.
- `Papers.arxiv_2503_13764.baseStepSize`: schedule $\mu_t = \mu_0 / \sqrt{t}$.
- `Papers.arxiv_2503_13764.effectiveLayerStepSize`: layerwise effective step size $\eta_t^j$.
- `Papers.arxiv_2503_13764.gamma_two_sub_alpha_bounds`,
  `Papers.arxiv_2503_13764.fractional_offset_power_bounds`: repaired Assumption 5 bounds.
- `Papers.arxiv_2503_13764.LayerParamSpace`,
  `Papers.arxiv_2503_13764.IsTwoSedFosgdTrajectory`: Algorithm 1 (`root.tex:280–303`).

## Source correspondence

- `root.tex`, Section 3.1–3.3 (`lines 255–303`) and Section 4.1, Assumption 5 (`lines 336–339`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2503_13764

/-! ### Caputo fractional derivative (Definition 5) -/

/-- **Definition 5 (`root.tex:260–267`)**: Caputo fractional derivative of order `α`
(`n - 1 < α < n`) for a real function `f : ℝ → ℝ` at `t : ℝ`. -/
@[expose] noncomputable def caputoDeriv (α : ℝ) (n : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma ((n : ℝ) - α))⁻¹ *
    ∫ τ in (0 : ℝ)..t, iteratedDeriv n f τ / (t - τ) ^ (α - (n : ℝ) + 1)

/-- Definitional unfolding of `caputoDeriv`. -/
lemma caputoDeriv_def (α : ℝ) (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    caputoDeriv α n f t =
      (Real.Gamma ((n : ℝ) - α))⁻¹ *
        ∫ τ in (0 : ℝ)..t, iteratedDeriv n f τ / (t - τ) ^ (α - (n : ℝ) + 1) := rfl

private lemma iteratedDeriv_succ_const (c : ℝ) (m : ℕ) :
    iteratedDeriv (m + 1) (fun _ : ℝ ↦ c) = 0 := by
  induction m with
  | zero =>
    ext x
    simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    simp

/-- The Caputo fractional derivative of a constant function vanishes for every order `n ≥ 1`. -/
theorem caputoDeriv_const (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (c t : ℝ) :
    caputoDeriv α n (fun _ ↦ c) t = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp [caputoDeriv, iteratedDeriv_succ_const]

/-- Non-collapse evaluation of `caputoDeriv`: for `f x = x`, `n = 1`, `α = 1 / 2`, and `t = 1`,
$D_t^{1/2} x \big|_{t=1} = 2 / \Gamma(1/2)$. -/
theorem caputoDeriv_id_half_eq :
    caputoDeriv (1 / 2) 1 (fun x : ℝ ↦ x) 1 = 2 / Real.Gamma (1 / 2) := by
  rw [caputoDeriv_def]
  have hGamma : ((1 : ℕ) : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hexp : (1 / 2 : ℝ) - (1 : ℕ) + 1 = 1 / 2 := by norm_num
  have hderiv : ∀ τ : ℝ, iteratedDeriv 1 (fun x : ℝ ↦ x) τ = 1 := by
    intro τ; simp
  simp_rw [hGamma, hexp, hderiv, one_div]
  have heq : ∀ᵐ τ : ℝ ∂volume, τ ∈ Set.uIoc (0 : ℝ) 1 →
      ((1 - τ) ^ (2⁻¹ : ℝ))⁻¹ = (1 - τ) ^ (-(1 / 2 : ℝ)) := by
    refine ae_of_all _ fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hτ
    rw [Real.rpow_neg (by linarith [hτ.1, hτ.2])]
    norm_num
  rw [intervalIntegral.integral_congr_ae heq,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) 1]
  norm_num
  have hint := integral_rpow (a := (0 : ℝ)) (b := 1) (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
  rw [hint]
  norm_num
  ring

/-- Non-collapse positivity witness `0 < caputoDeriv (1 / 2) 1 (fun x ↦ x) 1`. -/
theorem caputoDeriv_id_half_pos :
    0 < caputoDeriv (1 / 2) 1 (fun x : ℝ ↦ x) 1 := by
  rw [caputoDeriv_id_half_eq]
  exact div_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num))

/-! ### 2SED adaptive fractional exponent and step-size bounds -/

/-- 2SED-modulated layerwise fractional order
$\alpha_t^{(j)} = \alpha_0 - \beta \cdot (d_{\mathrm{val}} / d_{\max})$. -/
@[expose] noncomputable def adaptiveFractionalOrder (α₀ β dVal dMax : ℝ) : ℝ :=
  α₀ - β * (dVal / dMax)

/-- Definitional unfolding of `adaptiveFractionalOrder`. -/
lemma adaptiveFractionalOrder_def (α₀ β dVal dMax : ℝ) :
    adaptiveFractionalOrder α₀ β dVal dMax = α₀ - β * (dVal / dMax) := rfl

/-- When `0 < β < α₀ ≤ 1`, `0 < dMax`, and `0 ≤ dVal ≤ dMax`, the adapted fractional exponent lies
in `[α₀ - β, α₀] ⊆ (0, 1]`. -/
theorem adaptiveFractionalOrder_mem_Icc {α₀ β dVal dMax : ℝ}
    (hβ : 0 < β) (hβα : β < α₀) (hα₀ : α₀ ≤ 1)
    (hdMax : 0 < dMax) (hd0 : 0 ≤ dVal) (hd1 : dVal ≤ dMax) :
    adaptiveFractionalOrder α₀ β dVal dMax ∈ Icc (α₀ - β) α₀ ∧
      adaptiveFractionalOrder α₀ β dVal dMax ∈ Ioc 0 1 := by
  have hq0 : 0 ≤ dVal / dMax := div_nonneg hd0 hdMax.le
  have hq1 : dVal / dMax ≤ 1 := (div_le_one hdMax).mpr hd1
  have hmul0 : 0 ≤ β * (dVal / dMax) := mul_nonneg hβ.le hq0
  have hmul1 : β * (dVal / dMax) ≤ β := mul_le_of_le_one_right hβ.le hq1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [adaptiveFractionalOrder] <;> linarith

/-- Base learning rate schedule $\mu_t = \mu_0 / \sqrt{t}$ for $t \ge 1$ and $\mu_0$ at $t = 0$. -/
@[expose] noncomputable def baseStepSize (μ₀ : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then μ₀ else μ₀ / Real.sqrt (t : ℝ)

@[simp]
lemma baseStepSize_zero (μ₀ : ℝ) : baseStepSize μ₀ 0 = μ₀ := rfl

@[simp]
lemma baseStepSize_one (μ₀ : ℝ) : baseStepSize μ₀ 1 = μ₀ := by
  simp [baseStepSize]

lemma baseStepSize_of_pos (μ₀ : ℝ) {t : ℕ} (ht : 0 < t) :
    baseStepSize μ₀ t = μ₀ / Real.sqrt (t : ℝ) := by
  simp [baseStepSize, ht.ne']

/-- Nonnegativity of `baseStepSize μ₀ t` when `0 ≤ μ₀`. -/
lemma baseStepSize_nonneg {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) (t : ℕ) :
    0 ≤ baseStepSize μ₀ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact hμ₀
  · rw [baseStepSize_of_pos μ₀ ht]
    exact div_nonneg hμ₀ (Real.sqrt_nonneg _)

/-- Positivity of `baseStepSize μ₀ t` when `0 < μ₀`. -/
lemma baseStepSize_pos {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (t : ℕ) :
    0 < baseStepSize μ₀ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact hμ₀
  · rw [baseStepSize_of_pos μ₀ ht]
    exact div_pos hμ₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht))

/-- Monotonicity `baseStepSize μ₀ t ≤ μ₀` for all `t : ℕ` when `0 ≤ μ₀`. -/
lemma baseStepSize_le_init {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) (t : ℕ) :
    baseStepSize μ₀ t ≤ μ₀ := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact le_rfl
  · rw [baseStepSize_of_pos μ₀ ht]
    have h1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      simpa using Real.sqrt_le_sqrt ht1
    exact div_le_self hμ₀ h1

/-- Effective layerwise step size
$\eta_t^j = \frac{\mu_t}{\Gamma(2 - \alpha_t^{(j)})}
(\|\theta^j_t - \theta^j_{t-1}\| + \delta)^{1 - \alpha_t^{(j)}}$. -/
@[expose] noncomputable def effectiveLayerStepSize (μ_t α_tj diffNorm δ : ℝ) : ℝ :=
  μ_t / Real.Gamma (2 - α_tj) * (diffNorm + δ) ^ (1 - α_tj)

/-- Definitional unfolding of `effectiveLayerStepSize`. -/
lemma effectiveLayerStepSize_def (μ_t α_tj diffNorm δ : ℝ) :
    effectiveLayerStepSize μ_t α_tj diffNorm δ =
      μ_t / Real.Gamma (2 - α_tj) * (diffNorm + δ) ^ (1 - α_tj) := rfl

/-- Two-sided bounds on `Real.Gamma (2 - α)` for `α ∈ (0, 1]`: `1 / 2 ≤ Real.Gamma (2 - α) ≤ 1`.
(Sharpness note: the minimum of `Real.Gamma` on `[1, 2]` is `≈ 0.8856 < 1`, so `1 / 2` is a
valid positive lower bound while `1` is the exact upper bound attained at the endpoints.) -/
theorem gamma_two_sub_alpha_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (1 / 2 : ℝ) ≤ Real.Gamma (2 - α) ∧ Real.Gamma (2 - α) ≤ 1 := by
  have hx1 : 1 ≤ 2 - α := by linarith
  have hx2 : 2 - α ≤ 2 := by linarith
  have hx_pos : 0 < 2 - α := by linarith
  refine ⟨?_, ?_⟩
  · have hrec : Real.Gamma (2 - α + 1) = (2 - α) * Real.Gamma (2 - α) :=
      Real.Gamma_add_one hx_pos.ne'
    have hge1 : 1 ≤ Real.Gamma (2 - α + 1) := by
      have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn
        (show (2 : ℝ) ∈ Ici 2 by exact le_rfl)
        (show 2 - α + 1 ∈ Ici 2 by simp only [mem_Ici]; linarith)
        (by linarith)
      rwa [Real.Gamma_two] at hmono
    nlinarith
  · have ht0 : 0 ≤ 2 - α - 1 := by linarith
    have ht1 : 0 ≤ α := hα0.le
    have hsum : α + (2 - α - 1) = 1 := by ring
    have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
      (show (2 : ℝ) ∈ Ioi 0 by norm_num) ht1 ht0 hsum
    have hcomb : α • (1 : ℝ) + (2 - α - 1) • (2 : ℝ) = 2 - α := by
      simp [smul_eq_mul]; ring
    rw [hcomb, Real.Gamma_one, Real.Gamma_two] at hconv
    simp only [smul_eq_mul] at hconv
    linarith

/-- Two-sided positive bounds on `(r + δ) ^ (1 - α)` for `0 < δ`, `0 ≤ r ≤ R_Δ`, and
`α ∈ (0, 1]`: `min 1 δ ≤ (r + δ) ^ (1 - α) ≤ max 1 (δ + R_Δ)`. -/
theorem fractional_offset_power_bounds {r R_Δ δ α : ℝ}
    (hδ : 0 < δ) (hr0 : 0 ≤ r) (hr1 : r ≤ R_Δ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    min 1 δ ≤ (r + δ) ^ (1 - α) ∧ (r + δ) ^ (1 - α) ≤ max 1 (δ + R_Δ) := by
  have hexp0 : 0 ≤ 1 - α := by linarith
  have hexp1 : 1 - α ≤ 1 := by linarith
  have hbase_pos : 0 < r + δ := by linarith
  have hbase_ge : δ ≤ r + δ := by linarith
  have hbase_le : r + δ ≤ δ + R_Δ := by linarith
  refine ⟨?_, ?_⟩
  · have hstep1 : δ ^ (1 - α) ≤ (r + δ) ^ (1 - α) := Real.rpow_le_rpow hδ.le hbase_ge hexp0
    by_cases hδ1 : 1 ≤ δ
    · have h1 : (1 : ℝ) ≤ δ ^ (1 - α) := Real.one_le_rpow hδ1 hexp0
      exact (min_le_left 1 δ).trans (h1.trans hstep1)
    · push Not at hδ1
      have h1 : δ ≤ δ ^ (1 - α) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le hexp1
      exact (min_le_right 1 δ).trans (h1.trans hstep1)
  · have hstep1 : (r + δ) ^ (1 - α) ≤ (δ + R_Δ) ^ (1 - α) :=
      Real.rpow_le_rpow hbase_pos.le hbase_le hexp0
    have hsum_pos : 0 < δ + R_Δ := by linarith
    by_cases hsum1 : 1 ≤ δ + R_Δ
    · have h1 : (δ + R_Δ) ^ (1 - α) ≤ δ + R_Δ := by
        simpa using Real.rpow_le_rpow_of_exponent_le hsum1 hexp1
      exact hstep1.trans (h1.trans (le_max_right 1 (δ + R_Δ)))
    · push Not at hsum1
      have h1 : (δ + R_Δ) ^ (1 - α) ≤ 1 := Real.rpow_le_one hsum_pos.le hsum1.le hexp0
      exact hstep1.trans (h1.trans (le_max_left 1 (δ + R_Δ)))

/-- Effective layerwise step-size bracket `μ_t * (c_Δ / C_Γ) ≤ η_t^j ≤ μ_t * (C_Δ / c_Γ)`
assuming `0 < c_Γ ≤ Real.Gamma (2 - α_tj) ≤ C_Γ` and
`0 ≤ c_Δ ≤ (diffNorm + δ) ^ (1 - α_tj) ≤ C_Δ`. -/
theorem effectiveLayerStepSize_mem_Icc {μ_t α_tj diffNorm δ c_Γ C_Γ c_Δ C_Δ : ℝ}
    (hμ : 0 ≤ μ_t) (hcΓ : 0 < c_Γ) (hΓ_lo : c_Γ ≤ Real.Gamma (2 - α_tj))
    (hΓ_hi : Real.Gamma (2 - α_tj) ≤ C_Γ)
    (hcΔ : 0 ≤ c_Δ) (hΔ_lo : c_Δ ≤ (diffNorm + δ) ^ (1 - α_tj))
    (hΔ_hi : (diffNorm + δ) ^ (1 - α_tj) ≤ C_Δ) :
    μ_t * (c_Δ / C_Γ) ≤ effectiveLayerStepSize μ_t α_tj diffNorm δ ∧
      effectiveLayerStepSize μ_t α_tj diffNorm δ ≤ μ_t * (C_Δ / c_Γ) := by
  have hΓ_pos : 0 < Real.Gamma (2 - α_tj) := lt_of_lt_of_le hcΓ hΓ_lo
  have hCΓ_pos : 0 < C_Γ := lt_of_lt_of_le hΓ_pos hΓ_hi
  rw [effectiveLayerStepSize]
  refine ⟨?_, ?_⟩
  · have hdiv : μ_t / C_Γ ≤ μ_t / Real.Gamma (2 - α_tj) :=
      div_le_div_of_nonneg_left hμ hΓ_pos hΓ_hi
    have hmul : (μ_t / C_Γ) * c_Δ ≤ (μ_t / Real.Gamma (2 - α_tj)) * (diffNorm + δ) ^ (1 - α_tj) :=
      mul_le_mul hdiv hΔ_lo hcΔ (div_nonneg hμ (le_of_lt hΓ_pos))
    linarith [show μ_t * (c_Δ / C_Γ) = (μ_t / C_Γ) * c_Δ by ring]
  · have hdiv : μ_t / Real.Gamma (2 - α_tj) ≤ μ_t / c_Γ :=
      div_le_div_of_nonneg_left hμ hcΓ hΓ_lo
    have hmul : (μ_t / Real.Gamma (2 - α_tj)) * (diffNorm + δ) ^ (1 - α_tj) ≤ (μ_t / c_Γ) * C_Δ :=
      mul_le_mul hdiv hΔ_hi (le_trans hcΔ hΔ_lo) (div_nonneg hμ (le_of_lt hcΓ))
    linarith [show μ_t * (C_Δ / c_Γ) = (μ_t / c_Γ) * C_Δ by ring]

/-! ### Layer-decomposed parameter space and 2SEDFOSGD trajectory (Algorithm 1) -/

/-- Canonical Hilbert space of neural-network parameters partitioned across `L` layers, where
layer `j : Fin L` has dimension `d j`. Using `WithLp 2` gives exact orthogonal block
decomposition `‖θ‖ ^ 2 = ∑ j, ‖θ.ofLp j‖ ^ 2`. -/
abbrev LayerParamSpace {L : ℕ} (d : Fin L → ℕ) : Type :=
  WithLp 2 (∀ j : Fin L, EuclideanSpace ℝ (Fin (d j)))

/-- **Algorithm 1 (`root.tex:280–303`)**: Predicate stating that a sequence of parameter
iterates `θ : ℕ → LayerParamSpace d` follows the 2SEDFOSGD recurrence with initialization
`θ 1 = θ 0 - μ₀ • g 0 (θ 0)` and layerwise updates for `t ≥ 1`:
`θ (t + 1) j = θ t j - η t j • (g t (θ t)).ofLp j` where
`η t j = effectiveLayerStepSize (baseStepSize μ₀ t) (α t j)
‖(θ t).ofLp j - (θ (t - 1)).ofLp j‖ δ`. -/
structure IsTwoSedFosgdTrajectory {L : ℕ} {d : Fin L → ℕ}
    (θ : ℕ → LayerParamSpace d)
    (g : ℕ → LayerParamSpace d → LayerParamSpace d)
    (α : ℕ → Fin L → ℝ) (μ₀ δ : ℝ) : Prop where
  /-- Classical SGD warm-start step at `t = 0`: `θ^1 = θ^0 - μ_0 g^0(θ^0)`. -/
  init_step : ∀ j : Fin L, (θ 1).ofLp j = (θ 0).ofLp j - μ₀ • (g 0 (θ 0)).ofLp j
  /-- 2SEDFOSGD fractional update for every iteration `t ≥ 1` and layer `j : Fin L`. -/
  recurrence : ∀ t : ℕ, 1 ≤ t → ∀ j : Fin L,
    (θ (t + 1)).ofLp j =
      (θ t).ofLp j -
        effectiveLayerStepSize (baseStepSize μ₀ t) (α t j)
          ‖(θ t).ofLp j - (θ (t - 1)).ofLp j‖ δ • (g t (θ t)).ofLp j

end Papers.arxiv_2503_13764
