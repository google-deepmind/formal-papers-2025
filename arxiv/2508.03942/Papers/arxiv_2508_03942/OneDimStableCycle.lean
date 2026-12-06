module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kowalczyk, Jan Sieber, "Dynamics of
   singularly perturbed sliding flow in Filippov systems", arXiv:2508.03942,
   https://arxiv.org/abs/2508.03942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03942.OneDimFast
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Derivative of the 1D Return Map, Stable Period-1 Cycle & Numerical Examples

Formalizes the remainder of Section 6.2 (Eqs. (76)–(78) and Theorem 6.1) and Section 7
(Examples 1 and 2) of `arXiv:2508.03942` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Multiplier function `psi(t)`**: positivity `0 < psi t`, strict contraction bound `psi t < 1`
   for all `t > 0`, asymptotic decay `psi t → 0` as `t → +∞`, and local Taylor limit
   `psi t → 1` as `t → 0^+`.
2. **Exact derivative of the 1D Poincaré return map (Eq. (76))**:
   differentiability and exact derivative formulas for the half-return travel times `t₁`, `t₂`
   and half-return maps `y₁`, `y₂`, yielding
   `deriv D.returnMap1D y₀ = psi (D.t₁ y₀) * psi (D.t₂ (D.y₁ y₀)) ∈ (0, 1)` on `(T_-, ∞)`.
3. **Theorem 6.1 (`thm_stable_fixed_point`, `existsUnique_stable_fixed_point`) & endpoint note**:
   strict monotonicity and injectivity of `returnMap1D` on `(T_-, ∞)`, asymptotic decay
   `deriv D.returnMap1D y₀ → 0` as `y₀ → +∞`, continuous extension to `y₀ = T_-`, disproof
   `counterexample_endpoint_deriv_limit` showing `deriv D.returnMap1D y₀ → psi (D.t₂ D.TMinus) < 1`
   as `y₀ → T_-^+` for fixed parameters, and existence and uniqueness of a linearly stable
   period-1 fixed point `y^* ∈ (T_+, y_{sl,+})` with `0 < deriv D.returnMap1D y^* < 1`.
4. **Section 7 Numerical Examples**: exact constructions and parameter verification for Example 1
   (`α_{rd}^0 = 2/5`, repelling sliding, unique stable period-1 cycle) and Example 2
   (`α_{rd}^0 = 5/13`, degenerate boundary `T_- = T_+ = 0` and repelling sliding perturbations).

## Main declarations

* `Papers.arxiv_2508_03942.psi`, `psi_pos`, `psi_lt_one`, `tendsto_psi_atTop`,
  `tendsto_psi_nhdsGT_zero`.
* `Papers.arxiv_2508_03942.OneDimFastData.hasDerivAt_t₁`,
  `OneDimFastData.hasDerivAt_y₁`, `OneDimFastData.hasDerivAt_t₂`,
  `OneDimFastData.hasDerivAt_y₂`, `OneDimFastData.hasDerivAt_returnMap1D`,
  `OneDimFastData.deriv_returnMap1D_eq_formula`,
  `OneDimFastData.deriv_returnMap1D_pos`, `OneDimFastData.deriv_returnMap1D_lt_one`.
* `Papers.arxiv_2508_03942.OneDimFastData.strictMonoOn_returnMap1D`,
  `OneDimFastData.injOn_returnMap1D`, `OneDimFastData.tendsto_t₁_atTop`,
  `OneDimFastData.tendsto_deriv_returnMap1D_atTop`,
  `OneDimFastData.tendsto_returnMap1D_nhdsGT_TMinus`,
  `OneDimFastData.hasDerivWithinAt_returnMap1D_Ici_TMinus`,
  `OneDimFastData.hasDerivWithinAt_returnMap1D_Iic_yslPlus`,
  `Papers.arxiv_2508_03942.OneDimFastData.counterexample_endpoint_deriv_limit`,
  `OneDimFastData.existsUnique_stable_fixed_point`, `OneDimFastData.thm_stable_fixed_point`.
* `Papers.arxiv_2508_03942.example1Linearized`, `Papers.arxiv_2508_03942.example1Data`,
  `Papers.arxiv_2508_03942.example2Linearized`, `Papers.arxiv_2508_03942.example2PerturbedData`,
  `Papers.arxiv_2508_03942.example2Data`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2508.03942`), Section 6.2
  (Eqs. (76)–(78), Theorem 6.1) and Section 7 (Examples 1 and 2).

## Formalization notes

- In `main.tex:1122` (Theorem 6.1) and `main.tex:1149`, it is stated
  that `dy₂/dy₀ ↓ 1` as `y₀ ↓ T_-` (`ε_± ↓ 0`) for a fixed system. In fact, `t₁(y₀) → 0^+` as
  `y₀ ↓ T_-`, whereas `y₁(y₀) → T_- < T_+` so `t₂(y₁(y₀)) → t₂(T_-) > 0` remains bounded away
  from zero, and hence `dy₂/dy₀ → psi(t₂(T_-)) < 1` (`counterexample_endpoint_deriv_limit`).
  See `Papers/arxiv_2508_03942/README.md`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2508_03942

/-! ### 1. Half-Return Contraction Multiplier `psi` -/

/-- Half-return derivative multiplier `ψ(t) = (e^{-t}(t - 1) + e^{-2t}) / (1 - e^{-t}(1 + t))`
factoring `dy₁/dy₀ = -ψ(t₁(y₀))` and `dy₂/dy₁ = -ψ(t₂(y₁))` (Eq. (76)). -/
noncomputable def psi (t : ℝ) : ℝ :=
  (Real.exp (-t) * (t - 1) + Real.exp (-2 * t)) / (1 - Real.exp (-t) * (1 + t))

theorem psi_def (t : ℝ) :
    psi t = (Real.exp (-t) * (t - 1) + Real.exp (-2 * t)) / (1 - Real.exp (-t) * (1 + t)) := by
  dsimp [psi]

theorem one_sub_exp_mul_one_add_pos {t : ℝ} (ht : 0 < t) :
    0 < 1 - Real.exp (-t) * (1 + t) := by
  have h1 : t + 1 < Real.exp t := Real.add_one_lt_exp ht.ne'
  have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-t))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith

theorem exp_mul_sub_one_add_exp_pos {t : ℝ} (ht : 0 < t) :
    0 < Real.exp (-t) * (t - 1) + Real.exp (-2 * t) := by
  have h1 : -t + 1 < Real.exp (-t) := Real.add_one_lt_exp (neg_ne_zero.2 ht.ne')
  have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-t))
  have hexp : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp] at h2; linarith

theorem psi_pos {t : ℝ} (ht : 0 < t) : 0 < psi t :=
  div_pos (exp_mul_sub_one_add_exp_pos ht) (one_sub_exp_mul_one_add_pos ht)

theorem psi_lt_one {t : ℝ} (ht : 0 < t) : psi t < 1 := by
  rw [psi_def, div_lt_one (one_sub_exp_mul_one_add_pos ht)]
  let g : ℝ → ℝ := fun s ↦ 1 - 2 * s * Real.exp (-s) - Real.exp (-2 * s)
  let g' : ℝ → ℝ := fun s ↦ 2 * Real.exp (-s) * (s - 1 + Real.exp (-s))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * r * Real.exp (-r))
        (2 * Real.exp (-s) + 2 * s * (-Real.exp (-s))) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).fun_mul (hasDerivAt_neg s).exp
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * s)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -2 * r) (-2) s := by
        simpa using (hasDerivAt_id s).const_mul (-2)
      simpa [mul_comm] using hlin.exp
    have hexp : Real.exp (-2 * s) = Real.exp (-s) * Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    exact (((hasDerivAt_const s (1 : ℝ)).fun_sub h1).fun_sub h2).congr_deriv (by
      dsimp [g']; rw [hexp]; ring)
  obtain ⟨c, hc, hgc⟩ := exists_hasDerivAt_eq_slope g g' ht
    (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hg_deriv s)
  have hc_pos : 0 < g' c := by
    have h1 : -c + 1 < Real.exp (-c) := Real.add_one_lt_exp (neg_ne_zero.2 hc.1.ne')
    dsimp [g']; exact mul_pos (mul_pos zero_lt_two (Real.exp_pos (-c))) (by linarith)
  have hg0 : g 0 = 0 := by dsimp [g]; norm_num
  have hgt : 0 < g t := by rw [hg0, sub_zero, sub_zero, eq_div_iff ht.ne'] at hgc; nlinarith
  dsimp [g] at hgt; linarith

theorem tendsto_psi_atTop : Tendsto psi atTop (𝓝 0) := by
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hexp2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have htmul : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hnum : Tendsto (fun t : ℝ ↦ Real.exp (-t) * (t - 1) + Real.exp (-2 * t)) atTop (𝓝 0) := by
    have heq : (fun t : ℝ ↦ Real.exp (-t) * (t - 1) + Real.exp (-2 * t)) =
        fun t ↦ t * Real.exp (-t) - Real.exp (-t) + Real.exp (-2 * t) := by ext t; ring
    rw [heq]; simpa using (htmul.sub hexp1).add hexp2
  have hden : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t) * (1 + t)) atTop (𝓝 1) := by
    have heq : (fun t : ℝ ↦ 1 - Real.exp (-t) * (1 + t)) =
        fun t ↦ 1 - (Real.exp (-t) + t * Real.exp (-t)) := by ext t; ring
    rw [heq]; simpa using tendsto_const_nhds.sub (hexp1.add htmul)
  have hdiv := hnum.div hden one_ne_zero; rw [zero_div] at hdiv; exact hdiv

private lemma nonneg_on_Ici_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf' : ∀ x : ℝ, 0 < x → 0 ≤ f' x)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(hf x).deriv]; exact hf' x (by simpa [interior_Ici] using hx))
  exact hf0.trans (hmono self_mem_Ici ht ht)

private lemma exp_neg_taylor_bounds {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have step : ∀ {f f' : ℝ → ℝ}, 0 ≤ f 0 → (∀ x, HasDerivAt f (f' x) x) →
      (∀ x, 0 < x → 0 ≤ f' x) → ∀ s, 0 ≤ s → 0 ≤ f s :=
    fun hf0 hf hf' _ hs ↦ nonneg_on_Ici_of_hasDerivAt_nonneg hf0 hf hf' hs
  have h1 := step (f := fun r : ℝ ↦ Real.exp (-r) - (1 - r))
    (f' := fun r : ℝ ↦ 1 - Real.exp (-r)) (by norm_num)
    (fun r ↦ ((hasDerivAt_neg r).exp.fun_sub
      ((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r))).congr_deriv (by ring))
    (fun r _ ↦ by have : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith); linarith)
  have h2 := step (f := fun r : ℝ ↦ (1 - r + r ^ 2 / 2) - Real.exp (-r))
    (f' := fun r : ℝ ↦ Real.exp (-r) - (1 - r)) (by norm_num)
    (fun r ↦ ((((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)).fun_add
      ((hasDerivAt_pow 2 r).div_const 2)).fun_sub (hasDerivAt_neg r).exp).congr_deriv (by ring))
    (fun r hr ↦ by linarith [h1 r hr.le])
  have h3 := step (f := fun r : ℝ ↦ Real.exp (-r) - (1 - r + r ^ 2 / 2 - r ^ 3 / 6))
    (f' := fun r : ℝ ↦ (1 - r + r ^ 2 / 2) - Real.exp (-r)) (by norm_num)
    (fun r ↦ ((hasDerivAt_neg r).exp.fun_sub
      ((((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)).fun_add
        ((hasDerivAt_pow 2 r).div_const 2)).fun_sub
          ((hasDerivAt_pow 3 r).div_const 6))).congr_deriv (by ring))
    (fun r hr ↦ by linarith [h2 r hr.le]) t ht
  exact ⟨by linarith, by linarith [h2 t ht]⟩

private lemma tendsto_quad_nhdsGT_zero (a b : ℝ) :
    Tendsto (fun t : ℝ ↦ 1 + a * t + b * t ^ 2) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun t : ℝ ↦ 1 + a * t + b * t ^ 2) := by fun_prop
  simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

theorem tendsto_psi_nhdsGT_zero : Tendsto psi (𝓝[>] 0) (𝓝 1) := by
  let numS : ℝ → ℝ := fun t ↦ (Real.exp (-t) * (t - 1) + Real.exp (-2 * t)) / (t ^ 2 / 2)
  let denS : ℝ → ℝ := fun t ↦ (1 - Real.exp (-t) * (1 + t)) / (t ^ 2 / 2)
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hnum_bounds : ∀ t ∈ Ioo (0 : ℝ) 1,
      1 + (-4 / 3) * t + (1 / 3) * t ^ 2 ≤ numS t ∧
        numS t ≤ 1 + (-1) * t + (1 / 2) * t ^ 2 := by
    intro t ⟨ht0, ht1⟩
    obtain ⟨hlow, hhigh⟩ := exp_neg_taylor_bounds ht0.le
    have ht2 : 0 < t ^ 2 / 2 := by positivity
    have hexp2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hnum_eq : Real.exp (-t) * (t - 1) + Real.exp (-2 * t) =
        Real.exp (-t) * (t - 1 + Real.exp (-t)) := by rw [hexp2]; ring
    have h1 : 1 - t ≤ Real.exp (-t) := by
      linarith [show 0 ≤ t ^ 2 / 2 - t ^ 3 / 6 by nlinarith]
    have h2 : t ^ 2 / 2 - t ^ 3 / 6 ≤ t - 1 + Real.exp (-t) := by linarith
    have h3 : t - 1 + Real.exp (-t) ≤ t ^ 2 / 2 := by linarith
    dsimp [numS]; rw [hnum_eq, le_div_iff₀ ht2, div_le_iff₀ ht2]
    exact ⟨by nlinarith, by nlinarith [Real.exp_pos (-t)]⟩
  have hden_bounds : ∀ t ∈ Ioo (0 : ℝ) 1,
      1 + (-1) * t + 0 * t ^ 2 ≤ denS t ∧
        denS t ≤ 1 + (-2 / 3) * t + (1 / 3) * t ^ 2 := by
    intro t ⟨ht0, _⟩
    obtain ⟨hlow, hhigh⟩ := exp_neg_taylor_bounds ht0.le
    have ht2 : 0 < t ^ 2 / 2 := by positivity
    have hm1 := mul_le_mul_of_nonneg_right hhigh (show 0 ≤ 1 + t by linarith)
    have hm2 := mul_le_mul_of_nonneg_right hlow (show 0 ≤ 1 + t by linarith)
    dsimp [denS]; rw [le_div_iff₀ ht2, div_le_iff₀ ht2]
    exact ⟨by nlinarith, by nlinarith⟩
  have hnum_lim : Tendsto numS (𝓝[>] 0) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_quad_nhdsGT_zero (-4 / 3) (1 / 3))
      (tendsto_quad_nhdsGT_zero (-1) (1 / 2))
      (mem_of_superset hmem fun t ht ↦ (hnum_bounds t ht).1)
      (mem_of_superset hmem fun t ht ↦ (hnum_bounds t ht).2)
  have hden_lim : Tendsto denS (𝓝[>] 0) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_quad_nhdsGT_zero (-1) 0)
      (tendsto_quad_nhdsGT_zero (-2 / 3) (1 / 3))
      (mem_of_superset hmem fun t ht ↦ (hden_bounds t ht).1)
      (mem_of_superset hmem fun t ht ↦ (hden_bounds t ht).2)
  have hdiv := hnum_lim.div hden_lim one_ne_zero; rw [div_one] at hdiv
  refine hdiv.congr' (mem_of_superset hmem fun t ht ↦ ?_)
  have ht0 : 0 < t := ht.1
  dsimp [numS, denS, psi]; rw [div_div_div_cancel_right₀ (by positivity)]

private lemma continuousAt_psi {t : ℝ} (ht : 0 < t) : ContinuousAt psi t :=
  ContinuousAt.div (by fun_prop) (by fun_prop) (ne_of_gt (one_sub_exp_mul_one_add_pos ht))

/-! ### 2. Differentiability & Exact Derivative of `returnMap1D` (Eq. (76)) -/

namespace OneDimFastData

section DerivativeAndStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def invTimeMinus (D : OneDimFastData E) (t : ℝ) : ℝ :=
  D.yslMinus + (D.TMinus - D.yslMinus) * t / (1 - Real.exp (-t))

private noncomputable def invTimePlus (D : OneDimFastData E) (t : ℝ) : ℝ :=
  D.yslPlus + (D.TPlus - D.yslPlus) * t / (1 - Real.exp (-t))

private lemma one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-t) :=
  sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))

private lemma one_lt_div_one_sub_exp_neg {t : ℝ} (ht : 0 < t) : 1 < t / (1 - Real.exp (-t)) := by
  have h1 : 1 - t < Real.exp (-t) := by have := Real.add_one_lt_exp (neg_ne_zero.2 ht.ne'); linarith
  exact (one_lt_div (one_sub_exp_neg_pos ht)).2 (by linarith)

private lemma invTimeMinus_gt_TMinus (D : OneDimFastData E) {t : ℝ} (ht : 0 < t) :
    D.TMinus < D.invTimeMinus t := by
  have hgt := one_lt_div_one_sub_exp_neg ht
  have hΔ : 0 < D.TMinus - D.yslMinus := sub_pos.2 D.yslMinus_lt_TMinus
  dsimp [invTimeMinus]; rw [mul_div_assoc]; nlinarith

private lemma invTimePlus_lt_TPlus (D : OneDimFastData E) {t : ℝ} (ht : 0 < t) :
    D.invTimePlus t < D.TPlus := by
  have hgt := one_lt_div_one_sub_exp_neg ht
  have hΔ : D.TPlus - D.yslPlus < 0 := sub_neg.2 D.TPlus_lt_yslPlus
  dsimp [invTimePlus]; rw [mul_div_assoc]; nlinarith

private lemma invTime_eq_iff {ysl T y t : ℝ} (ht : 0 < t) :
    ysl + (T - ysl) * t / (1 - Real.exp (-t)) = y ↔
      (T - ysl) * t - (y - ysl) * (1 - Real.exp (-t)) = 0 := by
  have hden : 1 - Real.exp (-t) ≠ 0 := ne_of_gt (one_sub_exp_neg_pos ht)
  constructor <;> intro h
  · have := (div_eq_iff hden).1 (show (T - ysl) * t / (1 - Real.exp (-t)) = y - ysl by linarith)
    linarith
  · have := (div_eq_iff hden).2 (show (T - ysl) * t = (y - ysl) * (1 - Real.exp (-t)) by linarith)
    linarith

private lemma invTimeMinus_t₁ (D : OneDimFastData E) {y₀ : ℝ} (hy₀ : D.TMinus < y₀) :
    D.invTimeMinus (D.t₁ y₀) = y₀ := by
  have h := D.phiMinus_t₁_eq_zero hy₀; rw [phiMinus_def] at h
  exact (invTime_eq_iff (D.t₁_pos hy₀)).2 (by linarith)

private lemma invTimePlus_t₂ (D : OneDimFastData E) {y₁ : ℝ} (hy₁ : y₁ < D.TPlus) :
    D.invTimePlus (D.t₂ y₁) = y₁ := by
  have h := D.phiPlus_t₂_eq_zero hy₁; rw [phiPlus_def] at h
  exact (invTime_eq_iff (D.t₂_pos hy₁)).2 (by linarith)

private lemma hasDerivAt_invTime (y₀ Δ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ y₀ + Δ * s / (1 - Real.exp (-s)))
      (Δ * (1 - Real.exp (-t) * (1 + t)) / (1 - Real.exp (-t)) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Δ * s) Δ t := by simpa using (hasDerivAt_id t).const_mul Δ
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_neg t).exp).congr_deriv (by ring)
  exact ((h1.div h2 (ne_of_gt (one_sub_exp_neg_pos ht))).const_add y₀).congr_deriv (by ring)

private lemma strictMonoOn_invTimeMinus (D : OneDimFastData E) :
    StrictMonoOn D.invTimeMinus (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ ht ↦ (hasDerivAt_invTime _ _ ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ioi] at ht
      change 0 < deriv
        (fun s : ℝ ↦ D.yslMinus + (D.TMinus - D.yslMinus) * s / (1 - Real.exp (-s))) t
      rw [(hasDerivAt_invTime D.yslMinus (D.TMinus - D.yslMinus) ht).deriv]
      exact div_pos (mul_pos (sub_pos.2 D.yslMinus_lt_TMinus) (one_sub_exp_mul_one_add_pos ht))
        (sq_pos_of_pos (one_sub_exp_neg_pos ht)))

private lemma strictAntiOn_invTimePlus (D : OneDimFastData E) :
    StrictAntiOn D.invTimePlus (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ ht ↦ (hasDerivAt_invTime _ _ ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ioi] at ht
      change deriv
        (fun s : ℝ ↦ D.yslPlus + (D.TPlus - D.yslPlus) * s / (1 - Real.exp (-s))) t < 0
      rw [(hasDerivAt_invTime D.yslPlus (D.TPlus - D.yslPlus) ht).deriv]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (sub_neg.2 D.TPlus_lt_yslPlus) (one_sub_exp_mul_one_add_pos ht))
        (sq_pos_of_pos (one_sub_exp_neg_pos ht)))

private lemma continuousAt_of_strictMono_inv {τ g : ℝ → ℝ} {y₀ : ℝ}
    (hτ_mono : StrictMonoOn τ (Ioi 0)) (hg_pos : ∀ᶠ y in 𝓝 y₀, 0 < g y)
    (hτg : ∀ᶠ y in 𝓝 y₀, τ (g y) = y) (hg₀ : 0 < g y₀) : ContinuousAt g y₀ := by
  rw [Metric.continuousAt_iff]; intro ε hε
  let t₀ := g y₀; let a := max (t₀ / 2) (t₀ - ε / 2); let b := t₀ + ε / 2
  have ha0 : 0 < a := lt_max_of_lt_left (half_pos hg₀)
  have hab₁ : a < t₀ := max_lt (half_lt_self hg₀) (by linarith)
  have hab₂ : t₀ < b := by dsimp [b]; linarith
  have hτa : τ a < y₀ := by rw [← hτg.self_of_nhds]; exact hτ_mono ha0 hg₀ hab₁
  have hτb : y₀ < τ b := by
    rw [← hτg.self_of_nhds]; exact hτ_mono hg₀ (ha0.trans (hab₁.trans hab₂)) hab₂
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.eventually_nhds_iff.1 hg_pos
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.eventually_nhds_iff.1 hτg
  refine ⟨min (min (y₀ - τ a) (τ b - y₀)) (min δ₁ δ₂),
    lt_min (lt_min (sub_pos.2 hτa) (sub_pos.2 hτb)) (lt_min hδ₁ hδ₂), fun y hy ↦ ?_⟩
  have hm := lt_min_iff.1 hy; have hm1 := lt_min_iff.1 hm.1; have hm2 := lt_min_iff.1 hm.2
  have hgy_pos : 0 < g y := hsub₁ hm2.1; have hτgy : τ (g y) = y := hsub₂ hm2.2
  rw [Real.dist_eq, abs_lt, abs_lt] at hm1
  have h1 : a < g y := by
    by_contra hle
    have := hτ_mono.monotoneOn hgy_pos ha0 (not_lt.1 hle); rw [hτgy] at this; linarith
  have h2 : g y < b := by
    by_contra hle
    have := hτ_mono.monotoneOn (ha0.trans (hab₁.trans hab₂)) hgy_pos (not_lt.1 hle)
    rw [hτgy] at this; linarith
  have ha_ge : t₀ - ε / 2 ≤ a := le_max_right _ _
  rw [Real.dist_eq, abs_lt]
  exact ⟨by dsimp [t₀] at ha_ge ⊢; linarith, by dsimp [b, t₀] at h2 ⊢; linarith⟩

private lemma continuousAt_of_strictAnti_inv {τ g : ℝ → ℝ} {y₁ : ℝ}
    (hτ_anti : StrictAntiOn τ (Ioi 0)) (hg_pos : ∀ᶠ y in 𝓝 y₁, 0 < g y)
    (hτg : ∀ᶠ y in 𝓝 y₁, τ (g y) = y) (hg₁ : 0 < g y₁) : ContinuousAt g y₁ := by
  have hneg : ContinuousAt (fun y : ℝ ↦ -y) (-y₁) := continuousAt_neg
  have h1 := continuousAt_of_strictMono_inv (τ := fun t ↦ -τ t) (g := fun y ↦ g (-y)) (y₀ := -y₁)
    (fun _ ha _ hb hab ↦ neg_lt_neg (hτ_anti ha hb hab))
    (hneg.tendsto.eventually (by simpa using hg_pos))
    ((hneg.tendsto.eventually (by simpa using hτg)).mono fun y hy ↦ by rw [hy, neg_neg])
    (by simpa using hg₁)
  have h2 : (fun y : ℝ ↦ g (-(-y))) = g := by ext y; rw [neg_neg]
  rw [← h2]; exact h1.comp (continuousAt_neg (x := y₁))

private lemma continuousAt_t₁ (D : OneDimFastData E) {y₀ : ℝ} (hy₀ : D.TMinus < y₀) :
    ContinuousAt D.t₁ y₀ :=
  continuousAt_of_strictMono_inv D.strictMonoOn_invTimeMinus
    (eventually_of_mem (Ioi_mem_nhds hy₀) fun _ hy ↦ D.t₁_pos hy)
    (eventually_of_mem (Ioi_mem_nhds hy₀) fun _ hy ↦ D.invTimeMinus_t₁ hy) (D.t₁_pos hy₀)

private lemma continuousAt_t₂ (D : OneDimFastData E) {y₁ : ℝ} (hy₁ : y₁ < D.TPlus) :
    ContinuousAt D.t₂ y₁ :=
  continuousAt_of_strictAnti_inv D.strictAntiOn_invTimePlus
    (eventually_of_mem (Iio_mem_nhds hy₁) fun _ hy ↦ D.t₂_pos hy)
    (eventually_of_mem (Iio_mem_nhds hy₁) fun _ hy ↦ D.invTimePlus_t₂ hy) (D.t₂_pos hy₁)

private lemma sub_exp_mul_ne_zero {Δ δy t : ℝ} (ht : 0 < t) (hΔ : Δ ≠ 0)
    (hmul : Δ * t = δy * (1 - Real.exp (-t))) : Δ - Real.exp (-t) * δy ≠ 0 := by
  have hp : 1 - Real.exp (-t) * (1 + t) ≠ 0 := ne_of_gt (one_sub_exp_mul_one_add_pos ht)
  generalize he_def : Real.exp (-t) = e at *
  intro h0
  have h1 : (Δ - e * δy) * (1 - e) = 0 := by rw [h0, zero_mul]
  have h2 : Δ * (1 - e * (1 + t)) = 0 := by linear_combination h1 - e * hmul
  exact mul_ne_zero hΔ hp h2

private lemma inv_deriv_time_eq {Δ δy t : ℝ} (ht : 0 < t) (hΔ : Δ ≠ 0)
    (hmul : Δ * t = δy * (1 - Real.exp (-t))) :
    (Δ * (1 - Real.exp (-t) * (1 + t)) / (1 - Real.exp (-t)) ^ 2)⁻¹ =
      (1 - Real.exp (-t)) / (Δ - Real.exp (-t) * δy) := by
  have hp : 1 - Real.exp (-t) * (1 + t) ≠ 0 := ne_of_gt (one_sub_exp_mul_one_add_pos ht)
  have hden := sub_exp_mul_ne_zero ht hΔ hmul
  generalize he_def : Real.exp (-t) = e at *
  rw [inv_div, div_eq_div_iff (mul_ne_zero hΔ hp) hden]
  linear_combination e * (1 - e) * hmul

private lemma exp_mul_one_sub_ratio_eq_neg_psi {Δ δy t : ℝ} (ht : 0 < t) (hΔ : Δ ≠ 0)
    (hmul : Δ * t = δy * (1 - Real.exp (-t))) :
    Real.exp (-t) * (1 - δy * ((1 - Real.exp (-t)) / (Δ - Real.exp (-t) * δy))) =
      -psi t := by
  have hp : 1 - Real.exp (-t) * (1 + t) ≠ 0 := ne_of_gt (one_sub_exp_mul_one_add_pos ht)
  have hden := sub_exp_mul_ne_zero ht hΔ hmul
  have hexp2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [psi_def, hexp2]
  generalize he_def : Real.exp (-t) = e at *
  field_simp; linear_combination e * (1 - e) * hmul

private lemma hasDerivAt_halfReturn_aux {τ : ℝ → ℝ} {y ysl dt : ℝ} (hτ : HasDerivAt τ dt y) :
    HasDerivAt (fun s : ℝ ↦ ysl + Real.exp (-τ s) * (s - ysl))
      (Real.exp (-τ y) * (1 - (y - ysl) * dt)) y := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-τ s)) (-Real.exp (-τ y) * dt) y := by
    simpa [mul_comm] using hτ.neg.exp
  have hlin : HasDerivAt (fun s : ℝ ↦ s - ysl) 1 y :=
    ((hasDerivAt_id y).fun_sub (hasDerivAt_const y ysl)).congr_deriv (by ring)
  exact ((hexp.fun_mul hlin).const_add ysl).congr_deriv (by ring)

private lemma hmulMinus_of_pos (D : OneDimFastData E) {y₀ : ℝ} (hy₀ : D.TMinus < y₀) :
    (D.TMinus - D.yslMinus) * D.t₁ y₀ = (y₀ - D.yslMinus) * (1 - Real.exp (-D.t₁ y₀)) := by
  have h := D.phiMinus_t₁_eq_zero hy₀; rw [phiMinus_def] at h; linarith

private lemma hmulPlus_of_lt (D : OneDimFastData E) {y₁ : ℝ} (hy₁ : y₁ < D.TPlus) :
    (D.TPlus - D.yslPlus) * D.t₂ y₁ = (y₁ - D.yslPlus) * (1 - Real.exp (-D.t₂ y₁)) := by
  have h := D.phiPlus_t₂_eq_zero hy₁; rw [phiPlus_def] at h; linarith

/-- Exact derivative of the first-excursion travel time `t₁(y₀)` on `(T_-, ∞)`
(Eq. (76), `main.tex:1079`). -/
theorem hasDerivAt_t₁ (D : OneDimFastData E) {y₀ : ℝ} (hy₀ : D.TMinus < y₀) :
    HasDerivAt D.t₁
      ((1 - Real.exp (-D.t₁ y₀)) /
        ((D.TMinus - D.yslMinus) - Real.exp (-D.t₁ y₀) * (y₀ - D.yslMinus))) y₀ := by
  let t := D.t₁ y₀
  have ht := D.t₁_pos hy₀
  have hf'_ne :
      (D.TMinus - D.yslMinus) * (1 - Real.exp (-t) * (1 + t)) / (1 - Real.exp (-t)) ^ 2 ≠ 0 :=
    (div_pos (mul_pos (sub_pos.2 D.yslMinus_lt_TMinus) (one_sub_exp_mul_one_add_pos ht))
      (sq_pos_of_pos (one_sub_exp_neg_pos ht))).ne'
  have hinv := (hasDerivAt_invTime D.yslMinus (D.TMinus - D.yslMinus) ht).of_local_left_inverse
    (D.continuousAt_t₁ hy₀) hf'_ne
    (eventually_of_mem (Ioi_mem_nhds hy₀) fun y hy ↦ D.invTimeMinus_t₁ hy)
  rwa [inv_deriv_time_eq ht (ne_of_gt (sub_pos.2 D.yslMinus_lt_TMinus))
    (D.hmulMinus_of_pos hy₀)] at hinv

/-- Exact derivative `dy₁/dy₀ = -ψ(t₁(y₀))` of the first-switch fast coordinate on `(T_-, ∞)`
(Eq. (76)). -/
theorem hasDerivAt_y₁ (D : OneDimFastData E) {y₀ : ℝ} (hy₀ : D.TMinus < y₀) :
    HasDerivAt D.y₁ (-psi (D.t₁ y₀)) y₀ := by
  have hy₁ := hasDerivAt_halfReturn_aux (ysl := D.yslMinus) (D.hasDerivAt_t₁ hy₀)
  have heq : (fun y : ℝ ↦ D.yslMinus + Real.exp (-D.t₁ y) * (y - D.yslMinus)) = D.y₁ := by
    ext y; rw [y₁_def]
  rw [heq] at hy₁
  rwa [exp_mul_one_sub_ratio_eq_neg_psi (D.t₁_pos hy₀)
    (ne_of_gt (sub_pos.2 D.yslMinus_lt_TMinus)) (D.hmulMinus_of_pos hy₀)] at hy₁

/-- Exact derivative of the second-excursion travel time `t₂(y₁)` on `(-∞, T_+)`
(Eq. (76), `main.tex:1080`). -/
theorem hasDerivAt_t₂ (D : OneDimFastData E) {y₁ : ℝ} (hy₁ : y₁ < D.TPlus) :
    HasDerivAt D.t₂
      ((1 - Real.exp (-D.t₂ y₁)) /
        ((D.TPlus - D.yslPlus) - Real.exp (-D.t₂ y₁) * (y₁ - D.yslPlus))) y₁ := by
  let t := D.t₂ y₁
  have ht := D.t₂_pos hy₁
  have hf'_ne :
      (D.TPlus - D.yslPlus) * (1 - Real.exp (-t) * (1 + t)) / (1 - Real.exp (-t)) ^ 2 ≠ 0 :=
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.2 D.TPlus_lt_yslPlus)
      (one_sub_exp_mul_one_add_pos ht)) (sq_pos_of_pos (one_sub_exp_neg_pos ht))).ne
  have hinv := (hasDerivAt_invTime D.yslPlus (D.TPlus - D.yslPlus) ht).of_local_left_inverse
    (D.continuousAt_t₂ hy₁) hf'_ne
    (eventually_of_mem (Iio_mem_nhds hy₁) fun y hy ↦ D.invTimePlus_t₂ hy)
  rwa [inv_deriv_time_eq ht (ne_of_lt (sub_neg.2 D.TPlus_lt_yslPlus))
    (D.hmulPlus_of_lt hy₁)] at hinv

/-- Exact derivative `dy₂/dy₁ = -ψ(t₂(y₁))` of the second-switch fast coordinate on `(-∞, T_+)`
(Eq. (76)). -/
theorem hasDerivAt_y₂ (D : OneDimFastData E) {y₁ : ℝ} (hy₁ : y₁ < D.TPlus) :
    HasDerivAt D.y₂ (-psi (D.t₂ y₁)) y₁ := by
  have hy₂ := hasDerivAt_halfReturn_aux (ysl := D.yslPlus) (D.hasDerivAt_t₂ hy₁)
  have heq : (fun y : ℝ ↦ D.yslPlus + Real.exp (-D.t₂ y) * (y - D.yslPlus)) = D.y₂ := by
    ext y; rw [y₂_def]
  rw [heq] at hy₂
  rwa [exp_mul_one_sub_ratio_eq_neg_psi (D.t₂_pos hy₁)
    (ne_of_lt (sub_neg.2 D.TPlus_lt_yslPlus)) (D.hmulPlus_of_lt hy₁)] at hy₂

/-- Chain-rule derivative `dR/dy₀ = ψ(t₁(y₀)) ψ(t₂(y₁(y₀)))` of the 1D Poincaré return map on
`(T_-, ∞)` (Eq. (76)). -/
theorem hasDerivAt_returnMap1D (D : OneDimFastData E) {y₀ : ℝ} (hy₀ : D.TMinus < y₀) :
    HasDerivAt D.returnMap1D (psi (D.t₁ y₀) * psi (D.t₂ (D.y₁ y₀))) y₀ := by
  have hc := (D.hasDerivAt_y₂ (D.y₁_lt_TPlus hy₀)).comp y₀ (D.hasDerivAt_y₁ hy₀)
  have heq : D.y₂ ∘ D.y₁ = D.returnMap1D := by ext y; rw [Function.comp_apply, returnMap1D_def]
  rw [heq] at hc; exact hc.congr_deriv (by ring)

/-- Exact expanded derivative formula Eq. (76) (`main.tex:1078–1081`). -/
theorem deriv_returnMap1D_eq_formula (D : OneDimFastData E) {y₀ : ℝ} (hy₀ : D.TMinus < y₀) :
    deriv D.returnMap1D y₀ =
      Real.exp (-(D.t₁ y₀ + D.t₂ (D.y₁ y₀))) *
        (1 - (y₀ - D.yslMinus) * ((1 - Real.exp (-D.t₁ y₀)) /
          ((D.TMinus - D.yslMinus) - Real.exp (-D.t₁ y₀) * (y₀ - D.yslMinus)))) *
        (1 - (D.y₁ y₀ - D.yslPlus) * ((1 - Real.exp (-D.t₂ (D.y₁ y₀))) /
          ((D.TPlus - D.yslPlus) -
            Real.exp (-D.t₂ (D.y₁ y₀)) * (D.y₁ y₀ - D.yslPlus)))) := by
  rw [(D.hasDerivAt_returnMap1D hy₀).deriv]
  have hf₁ := exp_mul_one_sub_ratio_eq_neg_psi (D.t₁_pos hy₀)
    (ne_of_gt (sub_pos.2 D.yslMinus_lt_TMinus)) (D.hmulMinus_of_pos hy₀)
  have hf₂ := exp_mul_one_sub_ratio_eq_neg_psi (D.t₂_pos (D.y₁_lt_TPlus hy₀))
    (ne_of_lt (sub_neg.2 D.TPlus_lt_yslPlus)) (D.hmulPlus_of_lt (D.y₁_lt_TPlus hy₀))
  have he₁₂ : Real.exp (-(D.t₁ y₀ + D.t₂ (D.y₁ y₀))) =
      Real.exp (-D.t₁ y₀) * Real.exp (-D.t₂ (D.y₁ y₀)) := by rw [← Real.exp_add]; congr 1; ring
  calc
    psi (D.t₁ y₀) * psi (D.t₂ (D.y₁ y₀))
        = (-psi (D.t₁ y₀)) * (-psi (D.t₂ (D.y₁ y₀))) := by ring
    _ = _ := by rw [← hf₁, ← hf₂, he₁₂]; ring

theorem deriv_returnMap1D_pos (D : OneDimFastData E) {y₀ : ℝ} (hy₀ : D.TMinus < y₀) :
    0 < deriv D.returnMap1D y₀ := by
  rw [(D.hasDerivAt_returnMap1D hy₀).deriv]
  exact mul_pos (psi_pos (D.t₁_pos hy₀)) (psi_pos (D.t₂_pos (D.y₁_lt_TPlus hy₀)))

theorem deriv_returnMap1D_lt_one (D : OneDimFastData E) {y₀ : ℝ} (hy₀ : D.TMinus < y₀) :
    deriv D.returnMap1D y₀ < 1 := by
  rw [(D.hasDerivAt_returnMap1D hy₀).deriv]
  have h1 := psi_pos (D.t₁_pos hy₀)
  have h2 := psi_lt_one (D.t₁_pos hy₀)
  have h3 := psi_pos (D.t₂_pos (D.y₁_lt_TPlus hy₀))
  have h4 := psi_lt_one (D.t₂_pos (D.y₁_lt_TPlus hy₀))
  nlinarith

/-! ### 3. Theorem 6.1 (`thm_stable_fixed_point`) & Endpoint Derivative Erratum -/

theorem strictMonoOn_returnMap1D (D : OneDimFastData E) :
    StrictMonoOn D.returnMap1D (Ioi D.TMinus) :=
  strictMonoOn_of_deriv_pos (convex_Ioi D.TMinus)
    (fun y₀ hy₀ ↦ (D.hasDerivAt_returnMap1D hy₀).continuousAt.continuousWithinAt)
    (fun y₀ hy₀ ↦ by rw [interior_Ioi] at hy₀; exact D.deriv_returnMap1D_pos hy₀)

theorem injOn_returnMap1D (D : OneDimFastData E) :
    InjOn D.returnMap1D (Ioi D.TMinus) :=
  D.strictMonoOn_returnMap1D.injOn

theorem tendsto_t₁_atTop (D : OneDimFastData E) :
    Tendsto D.t₁ atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  let tM := max M 1
  have htM : 0 < tM := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨D.invTimeMinus tM + 1, fun y₀ hy₀ ↦ ?_⟩
  have hy_gt : D.TMinus < y₀ := (D.invTimeMinus_gt_TMinus htM).trans (by linarith)
  have hle : tM ≤ D.t₁ y₀ := by
    by_contra hlt
    have := D.strictMonoOn_invTimeMinus.monotoneOn (D.t₁_pos hy_gt) htM (le_of_not_ge hlt)
    rw [D.invTimeMinus_t₁ hy_gt] at this; linarith
  exact (le_max_left M 1).trans hle

theorem tendsto_deriv_returnMap1D_atTop (D : OneDimFastData E) :
    Tendsto (deriv D.returnMap1D) atTop (𝓝 0) := by
  have hhi : Tendsto (fun y₀ : ℝ ↦ psi (D.t₁ y₀)) atTop (𝓝 0) :=
    tendsto_psi_atTop.comp D.tendsto_t₁_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop D.TMinus] with y₀ hy₀
    exact le_of_lt (D.deriv_returnMap1D_pos hy₀)
  · filter_upwards [eventually_gt_atTop D.TMinus] with y₀ hy₀
    rw [(D.hasDerivAt_returnMap1D hy₀).deriv]
    have h1 := psi_pos (D.t₁_pos hy₀); have h2 := psi_lt_one (D.t₂_pos (D.y₁_lt_TPlus hy₀))
    nlinarith

theorem tendsto_t₁_nhdsGT_TMinus (D : OneDimFastData E) :
    Tendsto D.t₁ (𝓝[>] D.TMinus) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  refine ⟨D.invTimeMinus ε - D.TMinus, sub_pos.2 (D.invTimeMinus_gt_TMinus hε),
    fun y₀ hy₀ hdist ↦ ?_⟩
  have hy_gt : D.TMinus < y₀ := hy₀
  rw [Real.dist_eq, abs_of_pos (sub_pos.2 hy_gt)] at hdist
  have ht₁ := D.t₁_pos hy_gt
  have hlt : D.t₁ y₀ < ε := by
    by_contra hle
    have := D.strictMonoOn_invTimeMinus.monotoneOn hε ht₁ (not_lt.1 hle)
    rw [D.invTimeMinus_t₁ hy_gt] at this; linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos ht₁]; exact hlt

theorem tendsto_y₁_nhdsGT_TMinus (D : OneDimFastData E) :
    Tendsto D.y₁ (𝓝[>] D.TMinus) (𝓝 D.TMinus) := by
  have hneg : Tendsto (fun y₀ : ℝ ↦ -D.t₁ y₀) (𝓝[>] D.TMinus) (𝓝 0) := by
    simpa using D.tendsto_t₁_nhdsGT_TMinus.neg
  have hexp : Tendsto (fun y₀ : ℝ ↦ Real.exp (-D.t₁ y₀)) (𝓝[>] D.TMinus) (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hneg; rw [Real.exp_zero] at h; exact h
  have hlin : Tendsto (fun y₀ : ℝ ↦ y₀ - D.yslMinus) (𝓝[>] D.TMinus) (𝓝 (D.TMinus - D.yslMinus)) :=
    (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have hcomb : Tendsto (fun y₀ : ℝ ↦ D.yslMinus + Real.exp (-D.t₁ y₀) * (y₀ - D.yslMinus))
      (𝓝[>] D.TMinus) (𝓝 (D.yslMinus + 1 * (D.TMinus - D.yslMinus))) :=
    tendsto_const_nhds.add (hexp.mul hlin)
  have heq : (fun y₀ : ℝ ↦ D.yslMinus + Real.exp (-D.t₁ y₀) * (y₀ - D.yslMinus)) = D.y₁ := by
    ext y₀; rw [y₁_def]
  rw [heq] at hcomb; simpa using hcomb

theorem tendsto_returnMap1D_nhdsGT_TMinus (D : OneDimFastData E) :
    Tendsto D.returnMap1D (𝓝[>] D.TMinus) (𝓝 (D.y₂ D.TMinus)) := by
  have heq : D.y₂ ∘ D.y₁ = D.returnMap1D := by ext y₀; rw [Function.comp_apply, returnMap1D_def]
  rw [← heq]
  exact (D.hasDerivAt_y₂ D.TMinus_lt_TPlus).continuousAt.tendsto.comp D.tendsto_y₁_nhdsGT_TMinus

/-- Exact right-hand limit `lim_{y₀ ↓ T_-} dR/dy₀ = ψ(t₂(T_-))` (`main.tex:1122`). -/
theorem tendsto_deriv_returnMap1D_nhdsGT_TMinus (D : OneDimFastData E) :
    Tendsto (deriv D.returnMap1D) (𝓝[>] D.TMinus) (𝓝 (psi (D.t₂ D.TMinus))) := by
  have ht₁_gt : Tendsto D.t₁ (𝓝[>] D.TMinus) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ D.tendsto_t₁_nhdsGT_TMinus
      (eventually_of_mem self_mem_nhdsWithin fun _ hy₀ ↦ D.t₁_pos hy₀)
  have hpsi₂ : Tendsto (fun y₀ : ℝ ↦ psi (D.t₂ (D.y₁ y₀)))
      (𝓝[>] D.TMinus) (𝓝 (psi (D.t₂ D.TMinus))) :=
    ((continuousAt_psi (D.t₂_pos D.TMinus_lt_TPlus)).comp
      (D.continuousAt_t₂ D.TMinus_lt_TPlus)).tendsto.comp D.tendsto_y₁_nhdsGT_TMinus
  have hprod := (tendsto_psi_nhdsGT_zero.comp ht₁_gt).mul hpsi₂
  rw [one_mul] at hprod
  exact hprod.congr' (eventually_of_mem self_mem_nhdsWithin fun y₀ hy₀ ↦
    ((D.hasDerivAt_returnMap1D hy₀).deriv).symm)

/-- Disproof of the paper's endpoint derivative limit claim `dy₂/dy₀ ↓ 1` as `y₀ ↓ T_-`
(`main.tex:1122, 1149`): for any fixed system in `OneDimFastData`, `t₂(T_-) > 0` because
`T_- < T_+`, so `lim_{y₀ ↓ T_-} dR/dy₀ = ψ(t₂(T_-)) < 1`. -/
theorem counterexample_endpoint_deriv_limit (D : OneDimFastData E) :
    Tendsto (deriv D.returnMap1D) (𝓝[>] D.TMinus) (𝓝 (psi (D.t₂ D.TMinus))) ∧
      psi (D.t₂ D.TMinus) < 1 :=
  ⟨D.tendsto_deriv_returnMap1D_nhdsGT_TMinus, psi_lt_one (D.t₂_pos D.TMinus_lt_TPlus)⟩

/-- Negation of the literal endpoint derivative limit claim `dy₂/dy₀ ↓ 1` as `y₀ ↓ T_-`
(`main.tex:1122, 1149`). -/
theorem not_tendsto_deriv_returnMap1D_one (D : OneDimFastData E) :
    ¬ Tendsto (deriv D.returnMap1D) (𝓝[>] D.TMinus) (𝓝 1) := by
  intro h1
  have heq : psi (D.t₂ D.TMinus) = 1 :=
    tendsto_nhds_unique D.tendsto_deriv_returnMap1D_nhdsGT_TMinus h1
  exact (psi_lt_one (D.t₂_pos D.TMinus_lt_TPlus)).ne heq

/-- Right-differentiability of the continuous extension of `returnMap1D` at `y₀ = T_-` with
exact right derivative `ψ(t₂(T_-)) < 1` (Theorem 6.1, `main.tex:1122`). -/
theorem hasDerivWithinAt_returnMap1D_Ici_TMinus (D : OneDimFastData E) :
    HasDerivWithinAt (fun y : ℝ ↦ if y ≤ D.TMinus then D.y₂ D.TMinus else D.returnMap1D y)
      (psi (D.t₂ D.TMinus)) (Ici D.TMinus) D.TMinus := by
  let Rext : ℝ → ℝ := fun y ↦ if y ≤ D.TMinus then D.y₂ D.TMinus else D.returnMap1D y
  change HasDerivWithinAt Rext (psi (D.t₂ D.TMinus)) (Ici D.TMinus) D.TMinus
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.tendsto_nhdsWithin_nhds.1 D.tendsto_deriv_returnMap1D_nhdsGT_TMinus ε hε
  refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
  have hy_gt : D.TMinus < y := lt_of_le_of_ne hy.1 (Ne.symm hy.2)
  have hRext_gt : ∀ z : ℝ, D.TMinus < z → HasDerivAt Rext (deriv D.returnMap1D z) z := by
    intro z hz
    have hd := (D.hasDerivAt_returnMap1D hz)
    have hderiv_eq : deriv D.returnMap1D z = psi (D.t₁ z) * psi (D.t₂ (D.y₁ z)) := hd.deriv
    rw [hderiv_eq]
    refine hd.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hz) fun w hw ↦ ?_)
    dsimp [Rext]
    exact ite_eq_right_iff.mpr fun hle ↦ (not_le.2 hw hle).elim
  have hcont : ContinuousOn Rext (Icc D.TMinus y) := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hz_gt
    · have hunion : Icc D.TMinus y ⊆ {D.TMinus} ∪ Ioi D.TMinus := fun w hw ↦
        (eq_or_lt_of_le hw.1).imp Eq.symm id
      refine (continuousWithinAt_union.2 ⟨by simp [Rext, continuousWithinAt_singleton], ?_⟩).mono
        hunion
      rw [ContinuousWithinAt, show Rext D.TMinus = D.y₂ D.TMinus by simp [Rext]]
      exact D.tendsto_returnMap1D_nhdsGT_TMinus.congr'
        (eventually_of_mem self_mem_nhdsWithin fun w hw ↦ by
          dsimp [Rext]; exact (ite_eq_right_iff.mpr fun hle ↦ (not_le.2 hw hle).elim).symm)
    · exact (hRext_gt z hz_gt).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hslope⟩ := exists_hasDerivAt_eq_slope Rext (deriv D.returnMap1D) hy_gt hcont
    fun z hz ↦ hRext_gt z hz.1
  have hdist_c : dist c D.TMinus < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hc_mem.1)]
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hy_gt)] at hdist
    linarith [hc_mem.2]
  have hslope_eq : slope Rext D.TMinus y = deriv D.returnMap1D c := by
    rw [slope_def_field, hslope]
  rw [hslope_eq]
  exact hball hc_mem.1 hdist_c

/-- Left-differentiability of `returnMap1D` at the right endpoint `y₀ = y_{sl,+}`
(Theorem 6.1, `main.tex:1122`). -/
theorem hasDerivWithinAt_returnMap1D_Iic_yslPlus (D : OneDimFastData E) :
    HasDerivWithinAt D.returnMap1D
      (psi (D.t₁ D.yslPlus) * psi (D.t₂ (D.y₁ D.yslPlus)))
      (Iic D.yslPlus) D.yslPlus :=
  (D.hasDerivAt_returnMap1D D.TMinus_lt_yslPlus).hasDerivWithinAt

/-- Existence and uniqueness of a linearly stable fixed point `y^* ∈ (T_-, y_{sl,+}]` of
`returnMap1D` (Theorem 6.1, `main.tex:1119–1123`). -/
theorem existsUnique_stable_fixed_point (D : OneDimFastData E) :
    ∃! yStar : ℝ, yStar ∈ Ioc D.TMinus D.yslPlus ∧
      D.returnMap1D yStar = yStar ∧
      0 < deriv D.returnMap1D yStar ∧ deriv D.returnMap1D yStar < 1 := by
  let Rext : ℝ → ℝ := fun y ↦ if y ≤ D.TMinus then D.y₂ D.TMinus else D.returnMap1D y
  have hRext_cont : ContinuousOn Rext (Icc D.TMinus D.yslPlus) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hgt
    · have hunion : Icc D.TMinus D.yslPlus ⊆ {D.TMinus} ∪ Ioi D.TMinus := fun z hz ↦
        (eq_or_lt_of_le hz.1).imp Eq.symm id
      refine (continuousWithinAt_union.2 ⟨by simp [Rext, continuousWithinAt_singleton], ?_⟩).mono
        hunion
      rw [ContinuousWithinAt, show Rext D.TMinus = D.y₂ D.TMinus by simp [Rext]]
      exact D.tendsto_returnMap1D_nhdsGT_TMinus.congr'
        (eventually_of_mem self_mem_nhdsWithin fun z hz ↦ by
          dsimp [Rext]; exact (ite_eq_right_iff.mpr fun hle ↦ (not_le.2 hz hle).elim).symm)
    · have hc := (D.hasDerivAt_returnMap1D hgt).continuousAt
      refine (hc.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      dsimp [Rext]; exact ite_eq_right_iff.mpr fun hle ↦ (not_le.2 hz hle).elim
  have hg_left : 0 < Rext D.TMinus - D.TMinus := by
    dsimp [Rext]; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot le_rfl).elim]
    have hy₂ := (D.y₂_mem_Ioo D.TMinus_lt_TPlus).1; linarith [D.TMinus_lt_TPlus]
  have hg_right : Rext D.yslPlus - D.yslPlus < 0 := by
    dsimp [Rext]; rw [ite_eq_right_iff.mpr fun hle ↦ (not_le.2 D.TMinus_lt_yslPlus hle).elim]
    have hy₂ := (D.returnMap1D_mem_Ioo D.TMinus_lt_yslPlus).2; linarith
  obtain ⟨yStar, hyStar_mem, hyStar_zero⟩ :=
    intermediate_value_Icc' (le_of_lt D.TMinus_lt_yslPlus) (hRext_cont.sub continuousOn_id)
      ⟨le_of_lt hg_right, le_of_lt hg_left⟩
  have hyStar_gt : D.TMinus < yStar := by
    by_contra hle
    have heq := le_antisymm (not_lt.1 hle) hyStar_mem.1
    rw [heq] at hyStar_zero; dsimp [Pi.sub_apply, id_eq] at hyStar_zero; linarith
  have hfix : D.returnMap1D yStar = yStar := by
    dsimp [Rext, Pi.sub_apply, id_eq] at hyStar_zero
    rw [ite_eq_right_iff.mpr fun hle ↦ (not_le.2 hyStar_gt hle).elim] at hyStar_zero; linarith
  refine ⟨yStar, ⟨⟨hyStar_gt, hyStar_mem.2⟩, hfix, D.deriv_returnMap1D_pos hyStar_gt,
    D.deriv_returnMap1D_lt_one hyStar_gt⟩, fun y' ⟨hy'_mem, hy'_fix, _, _⟩ ↦ ?_⟩
  have h_no_lt : ∀ {a b : ℝ}, D.TMinus < a →
      D.returnMap1D a = a → D.returnMap1D b = b → ¬ a < b := by
    intro a b ha hfa hfb hlt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope D.returnMap1D (deriv D.returnMap1D) hlt
      (fun z hz ↦ (D.hasDerivAt_returnMap1D (lt_of_lt_of_le ha hz.1)).continuousAt
        |>.continuousWithinAt)
      (fun z hz ↦ (D.hasDerivAt_returnMap1D (ha.trans hz.1)).differentiableAt.hasDerivAt)
    rw [hfb, hfa, div_self (sub_ne_zero.2 hlt.ne')] at hslope
    linarith [D.deriv_returnMap1D_lt_one (ha.trans hc.1)]
  rcases lt_trichotomy y' yStar with hlt | rfl | hgt
  · exact (h_no_lt hy'_mem.1 hy'_fix hfix hlt).elim
  · rfl
  · exact (h_no_lt hyStar_gt hfix hy'_fix hgt).elim

/-- Theorem 6.1 (`main.tex:1119–1123`): on
`I₀ = (T_-, y_{sl,+}]`, `returnMap1D` is strictly increasing and injective into
`I₂ = (T_+, y_{sl,+})`, its derivative tends to `0` as `y₀ → +∞` and to `ψ(t₂(T_-)) < 1` as
`y₀ ↓ T_-`, and it admits a unique linearly stable fixed point `y^* ∈ (T_+, y_{sl,+})` with
`0 < dR/dy₀(y^*) < 1`. -/
theorem thm_stable_fixed_point (D : OneDimFastData E) :
    StrictMonoOn D.returnMap1D (Ioi D.TMinus) ∧
      InjOn D.returnMap1D (Ioi D.TMinus) ∧
      MapsTo D.returnMap1D (Ioc D.TMinus D.yslPlus) (Ioo D.TPlus D.yslPlus) ∧
      Tendsto (deriv D.returnMap1D) atTop (𝓝 0) ∧
      Tendsto (deriv D.returnMap1D) (𝓝[>] D.TMinus) (𝓝 (psi (D.t₂ D.TMinus))) ∧
      ∃ yStar ∈ Ioo D.TPlus D.yslPlus,
        D.returnMap1D yStar = yStar ∧
        0 < deriv D.returnMap1D yStar ∧ deriv D.returnMap1D yStar < 1 := by
  obtain ⟨yStar, ⟨hyStar_mem, hfix, hpos, hlt1⟩, _⟩ := D.existsUnique_stable_fixed_point
  have hyStar_Ioo : yStar ∈ Ioo D.TPlus D.yslPlus := by
    rw [← hfix]; exact D.returnMap1D_mem_Ioo hyStar_mem.1
  exact ⟨D.strictMonoOn_returnMap1D, D.injOn_returnMap1D, D.mapsTo_returnMap1D,
    D.tendsto_deriv_returnMap1D_atTop, D.tendsto_deriv_returnMap1D_nhdsGT_TMinus,
    yStar, hyStar_Ioo, hfix, hpos, hlt1⟩

end DerivativeAndStability

end OneDimFastData

/-! ### 4. Section 7 Numerical Examples (`main.tex:1166–1187`) -/

section NumericalExamples

private noncomputable def coord2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1

private lemma coord2_vec2_zero (a b : ℝ) : coord2 0 (vec2 a b) = a := by
  simp [coord2, vec2, show (0 : Fin 2) ≠ 1 by decide]

private lemma coord2_vec2_one (a b : ℝ) : coord2 1 (vec2 a b) = b := by
  simp [coord2, vec2, show (1 : Fin 2) ≠ 0 by decide]

private lemma isHurwitzStable_neg_two_id :
    ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).IsHurwitzStable := by
  rw [ContinuousLinearMap.isHurwitzStable_iff]; intro z hz
  change ((-2 : ℝ) • (1 : ℝ →ₗ[ℝ] ℝ)).charpoly.aeval z = 0 at hz
  let b := Module.Basis.singleton (Fin 1) ℝ
  rw [← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly, Matrix.det_fin_one] at hz
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply_eq, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C] at hz
  rw [show LinearMap.toMatrix b b ((-2 : ℝ) • (1 : ℝ →ₗ[ℝ] ℝ)) 0 0 = -2 by
    simp [b, LinearMap.toMatrix_apply]] at hz
  rw [sub_eq_zero.1 hz]; norm_num

private lemma gyInv_neg_two_id (h : ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).IsHurwitzStable)
    (y : ℝ) :
    (gyInvEquiv ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) h).symm y = (-1 / 2 : ℝ) * y := by
  have h1 : (gyInvEquiv ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) h) ((-1 / 2 : ℝ) * y) = y := by
    rw [gyInvEquiv_apply]; change (-2 : ℝ) * ((-1 / 2 : ℝ) * y) = y; ring
  exact (congrArg (gyInvEquiv ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) h).symm h1).symm.trans
    ((gyInvEquiv ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) h).symm_apply_apply _)

private lemma toLinearized_alphaRd_of_values {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (D : OneDimFastData E)
    {a b : ℝ} (ha : D.hrdx₀ D.fPlus₀ = a) (hb : D.hrdx₀ D.fMinus₀ = b) :
    D.toLinearized.alphaRd = -a / (b - a) := by
  have hsw : D.hrdx₀ ((-a) • D.fMinus₀ + b • D.fPlus₀) = 0 := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha, hb]; ring
  rw [← D.periodOne_time_ratio_eq_alphaRd (neg_pos.2 (ha ▸ D.hrdx₀_fPlus₀_neg))
    (hb ▸ D.hrdx₀_fMinus₀_pos) hsw]; ring

private noncomputable def mkExampleLinearized (g1 g2 h1 h2 : ℝ)
    (hplus : (h1 + g1 / 2) * (-1) + (h2 + g2 / 2) * (-1 / 2) < 0)
    (hminus : 0 < (h1 + g1 / 2) * (3 / 2) + (h2 + g2 / 2) * 1) :
    LinearizedSlowFast (EuclideanSpace ℝ (Fin 2)) ℝ where
  fPlus₀ := vec2 (-1) (-1 / 2)
  fMinus₀ := vec2 (3 / 2) 1
  gx₀ := g1 • coord2 0 + g2 • coord2 1
  gy₀ := (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  hx₀ := h1 • coord2 0 + h2 • coord2 1
  hy₀ := ContinuousLinearMap.id ℝ ℝ
  gy₀_hurwitz := isHurwitzStable_neg_two_id
  reduced_sliding := by
    rw [ODE.isFilippovAttracting_iff]
    have hred : ∀ x : EuclideanSpace ℝ (Fin 2),
        ((h1 • coord2 0 + h2 • coord2 1) - (ContinuousLinearMap.id ℝ ℝ).comp
          ((gyInvEquiv ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
            isHurwitzStable_neg_two_id).symm.toContinuousLinearMap.comp
            (g1 • coord2 0 + g2 • coord2 1))).toLinearMap x =
          (h1 + g1 / 2) * coord2 0 x + (h2 + g2 / 2) * coord2 1 x := by
      intro x
      change (h1 * coord2 0 x + h2 * coord2 1 x) -
        (gyInvEquiv ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) isHurwitzStable_neg_two_id).symm
          (g1 * coord2 0 x + g2 * coord2 1 x) = _
      rw [gyInv_neg_two_id]; ring
    rw [hred, hred, coord2_vec2_zero, coord2_vec2_one, coord2_vec2_zero, coord2_vec2_one]
    exact ⟨hplus, hminus⟩

private lemma mkExampleLinearized_gyInv (g1 g2 h1 h2 : ℝ) (hp hm) (y : ℝ) :
    (mkExampleLinearized g1 g2 h1 h2 hp hm).gyInv y = (-1 / 2 : ℝ) * y := by
  have h1' := (mkExampleLinearized g1 g2 h1 h2 hp hm).gy₀_gyInv y
  change (-2 : ℝ) * (mkExampleLinearized g1 g2 h1 h2 hp hm).gyInv y = y at h1'; linarith

private lemma mkExampleLinearized_levels (g1 g2 h1 h2 : ℝ) (hp hm) :
    (mkExampleLinearized g1 g2 h1 h2 hp hm).SMinus = g1 * (-3 / 4) + g2 * (-1 / 2) ∧
      (mkExampleLinearized g1 g2 h1 h2 hp hm).TMinus = h1 * (3 / 2) + h2 ∧
      (mkExampleLinearized g1 g2 h1 h2 hp hm).TPlus = -h1 + h2 * (-1 / 2) ∧
      (mkExampleLinearized g1 g2 h1 h2 hp hm).SPlus = g1 * (1 / 2) + g2 * (1 / 4) := by
  rw [LinearizedSlowFast.SMinus_def, LinearizedSlowFast.yslMinus_def,
    LinearizedSlowFast.TMinus_def, LinearizedSlowFast.TPlus_def,
    LinearizedSlowFast.SPlus_def, LinearizedSlowFast.yslPlus_def]
  rw [mkExampleLinearized_gyInv, mkExampleLinearized_gyInv]; dsimp [mkExampleLinearized]
  simp only [add_apply, smul_apply, smul_eq_mul, coord2_vec2_zero, coord2_vec2_one]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma mkExampleLinearized_alphaRd (g1 g2 h1 h2 : ℝ) (hp hm) :
    (mkExampleLinearized g1 g2 h1 h2 hp hm).alphaRd =
      -((h1 + g1 / 2) * (-1) + (h2 + g2 / 2) * (-1 / 2)) /
        ((h1 + g1 / 2) * (5 / 2) + (h2 + g2 / 2) * (3 / 2)) := by
  rw [LinearizedSlowFast.alphaRd_eq, map_sub, LinearizedSlowFast.hrdx₀_apply,
    LinearizedSlowFast.hrdx₀_apply]
  rw [mkExampleLinearized_gyInv, mkExampleLinearized_gyInv]; dsimp [mkExampleLinearized]
  simp only [add_apply, smul_apply, smul_eq_mul, coord2_vec2_zero, coord2_vec2_one]; ring

/-- Example 1 (`main.tex:1167–1176`): linearized 3D slow-fast Filippov system on `ℝ² × ℝ` with
`h_{rd,x}^0 = [1, 0]`, `f_-^0 = [1.5, 1]^T`, `f_+^0 = [-1, -0.5]^T`,
`[g_y^0]^{-1} g_x^0 = [-1, -1.5]`, `g_y^0 = -2`, `h_y^0 = 1`. -/
noncomputable def example1Linearized : LinearizedSlowFast (EuclideanSpace ℝ (Fin 2)) ℝ :=
  mkExampleLinearized 2 3 0 (-3 / 2) (by norm_num) (by norm_num)

theorem example1Linearized_levels :
    example1Linearized.SMinus = -3 ∧ example1Linearized.TMinus = -3 / 2 ∧
      example1Linearized.TPlus = 3 / 4 ∧ example1Linearized.SPlus = 7 / 4 := by
  rw [example1Linearized]; simp only [mkExampleLinearized_levels]; norm_num

theorem example1Linearized_isRepellingSlidingCase :
    example1Linearized.IsRepellingSlidingCase := by
  obtain ⟨h1, h2, h3, h4⟩ := example1Linearized_levels
  rw [LinearizedSlowFast.isRepellingSlidingCase_def, h1, h2, h3, h4]; norm_num

theorem example1Linearized_alphaRd : example1Linearized.alphaRd = 2 / 5 := by
  rw [example1Linearized, mkExampleLinearized_alphaRd]; norm_num

/-- Time-rescaled (`a = 2 ↦ 1`) 1D-fast data for Example 1 (`main.tex:1167–1176`), with
`f_+^0 = (-1/2, -1/4)`, `f_-^0 = (3/4, 1/2)`, `-g_x^0 = (-1, -3/2)`, and `h_{rd,x}^0 = (1, 0)`. -/
noncomputable def example1Data : OneDimFastData (EuclideanSpace ℝ (Fin 2)) where
  fPlus₀ := vec2 (-1 / 2) (-1 / 4)
  fMinus₀ := vec2 (3 / 4) (1 / 2)
  gx₀ := (1 : ℝ) • coord2 0 + (3 / 2 : ℝ) • coord2 1
  hrdx₀ := coord2 0
  repelling_sliding := by
    simp only [add_apply, smul_apply, smul_eq_mul, coord2_vec2_zero, coord2_vec2_one]; norm_num

theorem example1Data_alphaRd : example1Data.toLinearized.alphaRd = 2 / 5 := by
  rw [toLinearized_alphaRd_of_values example1Data (coord2_vec2_zero _ _) (coord2_vec2_zero _ _)]
  norm_num

theorem example1Data_existsUnique_stable_fixed_point :
    ∃! yStar : ℝ, yStar ∈ Ioc example1Data.TMinus example1Data.yslPlus ∧
      example1Data.returnMap1D yStar = yStar ∧
      0 < deriv example1Data.returnMap1D yStar ∧ deriv example1Data.returnMap1D yStar < 1 :=
  example1Data.existsUnique_stable_fixed_point

/-- Example 2 (`main.tex:1178–1187`): linearized 3D slow-fast Filippov system on `ℝ² × ℝ` with
`h_{rd,x}^0 = [1, 0.5]`, `f_+^0 = [-1, -0.5]^T`, `f_-^0 = [1.5, 1]^T`,
`[g_y^0]^{-1} g_x^0 = [-1, -0.5]`, `g_y^0 = -2`, `h_y^0 = 1`. -/
noncomputable def example2Linearized : LinearizedSlowFast (EuclideanSpace ℝ (Fin 2)) ℝ :=
  mkExampleLinearized 2 1 0 0 (by norm_num) (by norm_num)

theorem example2Linearized_levels :
    example2Linearized.SMinus = -2 ∧ example2Linearized.TMinus = 0 ∧
      example2Linearized.TPlus = 0 ∧ example2Linearized.SPlus = 5 / 4 := by
  rw [example2Linearized]; simp only [mkExampleLinearized_levels]; norm_num

theorem example2Linearized_alphaRd : example2Linearized.alphaRd = 5 / 13 := by
  rw [example2Linearized, mkExampleLinearized_alphaRd]; norm_num

/-- Time-rescaled (`a = 2 ↦ 1`) 1D-fast family for Example 2 (`main.tex:1178–1187`) with small
sliding-width perturbation `δ > 0` (`T_- = -δ < T_+ = δ / 2`) preserving `α_{rd}^0 = 5/13`. -/
noncomputable def example2PerturbedData (δ : ℝ) (hδ0 : 0 < δ) :
    OneDimFastData (EuclideanSpace ℝ (Fin 2)) where
  fPlus₀ := vec2 (-1 / 2) (-1 / 4)
  fMinus₀ := vec2 (3 / 4) (1 / 2)
  gx₀ := (1 : ℝ) • coord2 0 + (1 / 2 + 2 * δ) • coord2 1
  hrdx₀ := coord2 0 + (1 / 2 : ℝ) • coord2 1
  repelling_sliding := by
    simp only [add_apply, smul_apply, smul_eq_mul, coord2_vec2_zero, coord2_vec2_one]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Concrete repelling-sliding realization of Example 2 (`δ = 1/10`). -/
noncomputable def example2Data : OneDimFastData (EuclideanSpace ℝ (Fin 2)) :=
  example2PerturbedData (1 / 10) (by norm_num)

theorem example2Data_isRepellingSlidingCase :
    example2Data.toLinearized.IsRepellingSlidingCase :=
  example2Data.toLinearized_isRepellingSlidingCase

theorem example2Data_alphaRd : example2Data.toLinearized.alphaRd = 5 / 13 := by
  have ha : example2Data.hrdx₀ example2Data.fPlus₀ = -5 / 8 := by
    simp [example2Data, example2PerturbedData, coord2_vec2_zero, coord2_vec2_one]; norm_num
  have hb : example2Data.hrdx₀ example2Data.fMinus₀ = 1 := by
    simp [example2Data, example2PerturbedData, coord2_vec2_zero, coord2_vec2_one]; norm_num
  rw [toLinearized_alphaRd_of_values example2Data ha hb]; norm_num

theorem example2Data_existsUnique_stable_fixed_point :
    ∃! yStar : ℝ, yStar ∈ Ioc example2Data.TMinus example2Data.yslPlus ∧
      example2Data.returnMap1D yStar = yStar ∧
      0 < deriv example2Data.returnMap1D yStar ∧ deriv example2Data.returnMap1D yStar < 1 :=
  example2Data.existsUnique_stable_fixed_point
end NumericalExamples
end Papers.arxiv_2508_03942
