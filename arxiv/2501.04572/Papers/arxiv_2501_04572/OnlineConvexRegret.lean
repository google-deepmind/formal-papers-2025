module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Travis E. Gibson, Sawal Acharya, "Regret
   Analysis: a control perspective", arXiv:2501.04572 (v3), https://arxiv.org/abs/2501.04572v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04572.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.Convex.SublevelCoercivity
import PaperLib.Optimization.TrustRegion.ProjectedGradient
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Online Convex Optimization Regret Bounds for Projected Gradient Descent

Formalization of the online convex optimization regret analysis from Section 2 of Gibson and
Acharya (`arXiv:2501.04572v3`), proved under standard Lean axioms:

1. **Square-root harmonic sum bound**: inductive upper bound
   $\sum_{t=1}^T t^{-1/2} \le 2\sqrt{T}$ (`sum_Icc_one_div_sqrt_le`).
2. **Supporting hyperplane inequality for convex functions**: first-order subgradient inequality
   $f(x) - f(y) \le \langle g, x - y \rangle$ on arbitrary convex subsets of complete real inner
   product spaces without interiority assumptions (`convexOn_hasGradientAt_sub_le`).
3. **Sublinear regret of online projected gradient descent**: step-size schedule
   $\eta_t = D / (G \sqrt{t})$ (`projGdRegretStepRate`), comparator-wise regret bound
   $\mathrm{Reg}_{\bar{\theta}}(T) \le \frac{3}{2} G D \sqrt{T}$ (`projGd_regretAgainst_le`),
   worst-case static regret bound $\mathrm{Reg}(T) \le \frac{3}{2} G D \sqrt{T}$
   (`projGd_regret_le`), and asymptotic $O(\sqrt{T})$ rates (`projGd_regret_isBigO` and
   `projGd_regret_isBigO_of_nonneg`).
4. **Adaptive partial-sum inequality**: McMahan–Streeter sum bound
   $\sum_{t=1}^T b_t / \sqrt{\sum_{\tau=1}^t b_\tau} \le 2\sqrt{\sum_{t=1}^T b_t}$ for
   nonnegative sequences (`sum_Icc_div_sqrt_partialSum_le`) and its bounded-sequence specialization
   (`sum_Icc_sq_div_sqrt_partialSum_le` and `sum_Icc_norm_sq_div_sqrt_partialSum_le`).
5. **Intended-domain non-vacuity witness**: explicit 2-dimensional unit-ball projected gradient
   descent trajectory (`witnessLinearLoss`, `witnessProjGdTraj`, `projGd_regret_witness`)
   verifying joint satisfiability of all hypotheses and nontrivial projection dynamics.

## Main declarations

- `Papers.arxiv_2501_04572.sum_Icc_one_div_sqrt_le`,
  `Papers.arxiv_2501_04572.convexOn_hasGradientAt_sub_le`.
- `Papers.arxiv_2501_04572.projGdRegretStepRate`,
  `Papers.arxiv_2501_04572.projGdRegretStepRate_def`,
  `Papers.arxiv_2501_04572.projGdRegretStepRate_pos`,
  `Papers.arxiv_2501_04572.projGdRegretStepRate_nonneg`,
  `Papers.arxiv_2501_04572.projGd_regretAgainst_le`,
  `Papers.arxiv_2501_04572.projGd_regret_le`,
  `Papers.arxiv_2501_04572.projGd_regret_isBigO`,
  `Papers.arxiv_2501_04572.projGd_regret_isBigO_of_nonneg`.
- `Papers.arxiv_2501_04572.sum_Icc_div_sqrt_partialSum_le`,
  `Papers.arxiv_2501_04572.sum_Icc_sq_div_sqrt_partialSum_le`,
  `Papers.arxiv_2501_04572.sum_Icc_norm_sq_div_sqrt_partialSum_le`.
- `Papers.arxiv_2501_04572.witnessLinearLoss`,
  `Papers.arxiv_2501_04572.witnessLinearLoss_def`,
  `Papers.arxiv_2501_04572.witnessProjGdTraj`,
  `Papers.arxiv_2501_04572.projGd_regret_witness`.

## Source correspondence

- Section 2, Technical Lemma 1 (`main.tex`, lines 179–185): `sum_Icc_one_div_sqrt_le`.
- Section 2, Theorem 1 (lines 187–206): `convexOn_hasGradientAt_sub_le`,
  `projGdRegretStepRate`, `projGdRegretStepRate_def`, `projGdRegretStepRate_pos`,
  `projGdRegretStepRate_nonneg`, `projGd_regretAgainst_le`, `projGd_regret_le`,
  `projGd_regret_isBigO`, `projGd_regret_isBigO_of_nonneg`.
- Section 2, Technical Lemma 2 (lines 209–211) and Corollary 1 (lines 219–222):
  `sum_Icc_div_sqrt_partialSum_le`, `sum_Icc_sq_div_sqrt_partialSum_le`,
  `sum_Icc_norm_sq_div_sqrt_partialSum_le`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2501_04572

/-! ### Square-root harmonic sum and convex gradient inequality -/

section PreliminaryInequalities

/-- Upper bound $\sum_{t=1}^T t^{-1/2} \le 2\sqrt{T}$ on discrete reciprocal square roots. -/
theorem sum_Icc_one_div_sqrt_le (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (t : ℝ)) ≤ 2 * Real.sqrt (T : ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_Icc_one_succ]
    have hsqrt_T : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg T)
    have hpos : 0 < Real.sqrt ((T + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_succ : Real.sqrt ((T + 1 : ℕ) : ℝ) ^ 2 = (T : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, Real.sq_sqrt (by positivity)]
    have hsq : 0 ≤ (Real.sqrt ((T + 1 : ℕ) : ℝ) - Real.sqrt (T : ℝ)) ^ 2 := sq_nonneg _
    have hmul : 1 ≤ 2 * (Real.sqrt ((T + 1 : ℕ) : ℝ) - Real.sqrt (T : ℝ)) *
        Real.sqrt ((T + 1 : ℕ) : ℝ) := by nlinarith
    have hstep : 1 / Real.sqrt ((T + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((T + 1 : ℕ) : ℝ) - Real.sqrt (T : ℝ)) :=
      (div_le_iff₀ hpos).mpr hmul
    linarith

/-- First-order convexity inequality $f(x) - f(y) \le \langle g, x - y \rangle_{\mathbb{R}}$ for a
convex function on an arbitrary convex subset `Θ` of a complete real inner product space, without
requiring interiority of `x`. -/
theorem convexOn_hasGradientAt_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Θ : Set E} (hconv_set : Convex ℝ Θ) {f : E → ℝ} (hf : ConvexOn ℝ Θ f)
    {x y g : E} (hx : x ∈ Θ) (hy : y ∈ Θ) (hg : HasGradientAt f g x) :
    f x - f y ≤ ⟪g, x - y⟫_ℝ := by
  have hf' : ConvexOn ℝ Θ f := ⟨hconv_set, hf.2⟩
  have hle := hf'.add_apply_sub_le_of_hasFDerivAt hx (hasGradientAt_iff_hasFDerivAt.mp hg) hy
  rw [InnerProductSpace.toDual_apply_apply, ← neg_sub, inner_neg_right] at hle
  linarith

end PreliminaryInequalities

/-! ### Online projected gradient descent regret bound -/

section ProjectedGradientRegret

/-- Vanishing step-size schedule $\eta_t = D / (G \sqrt{t})$ for online projected gradient descent
on a convex set of diameter `D` with gradient norm bound `G`. -/
noncomputable def projGdRegretStepRate (D G : ℝ) (t : ℕ) : ℝ :=
  D / (G * Real.sqrt (t : ℝ))

/-- Definitional unfolding of `projGdRegretStepRate`. -/
theorem projGdRegretStepRate_def (D G : ℝ) (t : ℕ) :
    projGdRegretStepRate D G t = D / (G * Real.sqrt (t : ℝ)) := by rfl

/-- Strict positivity of `projGdRegretStepRate D G t` for `0 < D`, `0 < G`, and `1 ≤ t`. -/
theorem projGdRegretStepRate_pos {D G : ℝ} (hD : 0 < D) (hG : 0 < G) {t : ℕ} (ht : 1 ≤ t) :
    0 < projGdRegretStepRate D G t := by
  rw [projGdRegretStepRate_def]
  exact div_pos hD (mul_pos hG (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)))

/-- Non-negativity of `projGdRegretStepRate D G t` whenever `0 ≤ D` and `0 ≤ G`. -/
theorem projGdRegretStepRate_nonneg {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) (t : ℕ) :
    0 ≤ projGdRegretStepRate D G t := by
  rw [projGdRegretStepRate_def]
  exact div_nonneg hD (mul_nonneg hG (Real.sqrt_nonneg _))

private lemma telescoping_inv_step_sum (a d : ℕ → ℝ) (ha0 : a 0 = 0) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (a t * d t - a t * d (t + 1)) =
      (∑ t ∈ Finset.Icc 1 T, (a t - a (t - 1)) * d t) - a T * d (T + 1) := by
  induction T with
  | zero => simp [ha0]
  | succ T ih =>
    rw [sum_Icc_one_succ, sum_Icc_one_succ, ih, Nat.add_sub_cancel]
    ring

private lemma telescoping_diff_sum (a : ℕ → ℝ) (ha0 : a 0 = 0) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (a t - a (t - 1)) = a T := by
  induction T with
  | zero => simp [ha0]
  | succ T ih =>
    rw [sum_Icc_one_succ, ih, Nat.add_sub_cancel]
    ring

private lemma telescoping_weighted_bound (a d : ℕ → ℝ) (D : ℝ) (T : ℕ)
    (ha0 : a 0 = 0) (ha_mono : ∀ t : ℕ, a t ≤ a (t + 1))
    (hd_nonneg : 0 ≤ d (T + 1)) (hd_le : ∀ t ∈ Finset.Icc 1 T, d t ≤ D ^ 2) :
    ∑ t ∈ Finset.Icc 1 T, (a t * d t - a t * d (t + 1)) ≤ D ^ 2 * a T := by
  rw [telescoping_inv_step_sum a d ha0 T]
  have ha_step : ∀ t ∈ Finset.Icc 1 T, 0 ≤ a t - a (t - 1) := by
    intro t ht
    have hpred : t = (t - 1) + 1 := (Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1).symm
    rw [hpred]
    exact sub_nonneg.mpr (ha_mono (t - 1))
  have ha_nonneg : 0 ≤ a T := by
    rw [← telescoping_diff_sum a ha0 T]
    exact Finset.sum_nonneg ha_step
  have hsum : ∑ t ∈ Finset.Icc 1 T, (a t - a (t - 1)) * d t ≤
      ∑ t ∈ Finset.Icc 1 T, (a t - a (t - 1)) * D ^ 2 :=
    Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hd_le t ht) (ha_step t ht)
  rw [← Finset.sum_mul, telescoping_diff_sum a ha0 T] at hsum
  have htail : 0 ≤ a T * d (T + 1) := mul_nonneg ha_nonneg hd_nonneg
  linarith

private lemma projGd_one_step_inner_bound {n : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Θ.Nonempty) (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} {η : ℝ} (hη : 0 < η)
    {θ θ_next θbar : EuclideanSpace ℝ (Fin n)} (hθbar : θbar ∈ Θ)
    (hstep : θ_next = projGdStep Θ ℓ η θ) :
    2 * ⟪gradient ℓ θ, θ - θbar⟫_ℝ ≤
      (1 / η) * ‖θ - θbar‖ ^ 2 - (1 / η) * ‖θ_next - θbar‖ ^ 2 + η * ‖gradient ℓ θ‖ ^ 2 := by
  set g := gradient ℓ θ
  have hproj_step : θ_next = Optimization.metricProj Θ (θ - η • g) := by
    rwa [projGdStep_def] at hstep
  have hvi : ⟪(θ - η • g) - θ_next, θbar - θ_next⟫_ℝ ≤ 0 := by
    rw [hproj_step]
    exact Optimization.inner_sub_metricProj_le_zero hne hclosed hconv (θ - η • g) hθbar
  have hsq : ‖θ_next - θbar‖ ^ 2 ≤ ‖(θ - θbar) - η • g‖ ^ 2 := by
    have hdecomp : (θ - θbar) - η • g = ((θ - η • g) - θ_next) + (θ_next - θbar) := by abel
    have hexp : ‖(θ - θbar) - η • g‖ ^ 2 =
        ‖(θ - η • g) - θ_next‖ ^ 2 + 2 * ⟪(θ - η • g) - θ_next, θ_next - θbar⟫_ℝ +
          ‖θ_next - θbar‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real]
    have hinner_nonneg : 0 ≤ ⟪(θ - η • g) - θ_next, θ_next - θbar⟫_ℝ := by
      rw [← neg_sub θ_next θbar, inner_neg_right] at hvi
      linarith
    linarith [sq_nonneg ‖(θ - η • g) - θ_next‖]
  rw [norm_sub_sq_real (θ - θbar) (η • g), inner_smul_right, real_inner_comm g (θ - θbar),
    norm_smul, Real.norm_of_nonneg hη.le, mul_pow] at hsq
  have hrhs : ((1 / η) * ‖θ - θbar‖ ^ 2 - (1 / η) * ‖θ_next - θbar‖ ^ 2 + η * ‖g‖ ^ 2) * η =
      ‖θ - θbar‖ ^ 2 - ‖θ_next - θbar‖ ^ 2 + η ^ 2 * ‖g‖ ^ 2 := by
    field_simp [hη.ne']
  exact le_of_mul_le_mul_right (by linarith) hη

/-- Regret bound against any fixed comparator `θbar ∈ Θ` for online projected gradient descent
with vanishing step size `projGdRegretStepRate D G`:
$\mathrm{Reg}_{\bar{\theta}}(T) \le \frac{3}{2} G D \sqrt{T}$. -/
theorem projGd_regretAgainst_le {n T : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Θ.Nonempty) (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) (hdiam : ∀ u ∈ Θ, ∀ v ∈ Θ, ‖u - v‖ ≤ D)
    {ℓ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {θhat : ℕ → EuclideanSpace ℝ (Fin n)}
    (hℓ_conv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Θ (ℓ t))
    (hℓ_diff : ∀ t ∈ Finset.Icc 1 T, DifferentiableAt ℝ (ℓ t) (θhat t))
    (hℓ_grad : ∀ t ∈ Finset.Icc 1 T, ‖gradient (ℓ t) (θhat t)‖ ≤ G)
    (hθ1 : θhat 1 ∈ Θ)
    (htraj : IsProjGdTraj Θ ℓ (projGdRegretStepRate D G) θhat)
    {θbar : EuclideanSpace ℝ (Fin n)} (hθbar : θbar ∈ Θ) :
    regretAgainst ℓ θhat θbar T ≤ (3 / 2 : ℝ) * G * D * Real.sqrt (T : ℝ) := by
  have hθ_mem : ∀ t : ℕ, 1 ≤ t → θhat t ∈ Θ := htraj.mem_of_one_le hclosed hconv hθ1
  rcases eq_or_lt_of_le hD with rfl | hDpos
  · rw [regretAgainst_def]
    have hsum_eq : ∑ t ∈ Finset.Icc 1 T, ℓ t (θhat t) = ∑ t ∈ Finset.Icc 1 T, ℓ t θbar := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hnorm : ‖θhat t - θbar‖ ≤ 0 := hdiam (θhat t) (hθ_mem t (Finset.mem_Icc.mp ht).1)
        θbar hθbar
      have heq : θhat t = θbar := sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
      rw [heq]
    linarith
  rcases eq_or_lt_of_le hG with rfl | hGpos
  · rw [regretAgainst_def, ← Finset.sum_sub_distrib]
    have hsum_le : ∑ t ∈ Finset.Icc 1 T, (ℓ t (θhat t) - ℓ t θbar) ≤ 0 := by
      refine Finset.sum_nonpos fun t ht ↦ ?_
      have hg0 : gradient (ℓ t) (θhat t) = 0 := norm_le_zero_iff.mp (hℓ_grad t ht)
      have hgrad : HasGradientAt (ℓ t) 0 (θhat t) := by
        simpa only [hg0] using (hℓ_diff t ht).hasGradientAt
      have hle := convexOn_hasGradientAt_sub_le hconv (hℓ_conv t ht)
        (hθ_mem t (Finset.mem_Icc.mp ht).1) hθbar hgrad
      simpa only [inner_zero_left] using hle
    linarith
  set η := projGdRegretStepRate D G
  have ha_eq : ∀ t : ℕ, 1 / η t = (G * Real.sqrt (t : ℝ)) / D := by
    intro t
    dsimp only [η]
    rw [projGdRegretStepRate_def, one_div, inv_div]
  have ha0 : 1 / η 0 = 0 := by rw [ha_eq 0]; simp
  have ha_mono : ∀ t : ℕ, 1 / η t ≤ 1 / η (t + 1) := by
    intro t
    rw [ha_eq t, ha_eq (t + 1)]
    refine div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hGpos.le) hDpos.le
    exact_mod_cast Nat.le_succ t
  have hstep_ineq : ∀ t ∈ Finset.Icc 1 T,
      2 * (ℓ t (θhat t) - ℓ t θbar) ≤
        ((1 / η t) * ‖θhat t - θbar‖ ^ 2 - (1 / η t) * ‖θhat (t + 1) - θbar‖ ^ 2) +
          η t * G ^ 2 := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hη_pos : 0 < η t := projGdRegretStepRate_pos hDpos hGpos ht1
    have hinner := projGd_one_step_inner_bound hne hclosed hconv hη_pos hθbar
      (isProjGdTraj_iff.mp htraj t ht1)
    have hconv_step := convexOn_hasGradientAt_sub_le hconv (hℓ_conv t ht)
      (hθ_mem t ht1) hθbar (hℓ_diff t ht).hasGradientAt
    have hgrad_sq : η t * ‖gradient (ℓ t) (θhat t)‖ ^ 2 ≤ η t * G ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hℓ_grad t ht) 2) hη_pos.le
    linarith
  have hsum_step : ∑ t ∈ Finset.Icc 1 T, 2 * (ℓ t (θhat t) - ℓ t θbar) ≤
      (∑ t ∈ Finset.Icc 1 T,
        ((1 / η t) * ‖θhat t - θbar‖ ^ 2 - (1 / η t) * ‖θhat (t + 1) - θbar‖ ^ 2)) +
      ∑ t ∈ Finset.Icc 1 T, η t * G ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hstep_ineq
  have htel : ∑ t ∈ Finset.Icc 1 T,
      ((1 / η t) * ‖θhat t - θbar‖ ^ 2 - (1 / η t) * ‖θhat (t + 1) - θbar‖ ^ 2) ≤
      D ^ 2 * (1 / η T) := by
    refine telescoping_weighted_bound (fun t ↦ 1 / η t) (fun t ↦ ‖θhat t - θbar‖ ^ 2) D T
      ha0 ha_mono (sq_nonneg _) fun t ht ↦ ?_
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hdiam (θhat t) (hθ_mem t (Finset.mem_Icc.mp ht).1) θbar hθbar) 2
  have hfirst : D ^ 2 * (1 / η T) = G * D * Real.sqrt (T : ℝ) := by
    rw [ha_eq T]
    field_simp [hDpos.ne']
  have hsecond : ∑ t ∈ Finset.Icc 1 T, η t * G ^ 2 ≤ 2 * G * D * Real.sqrt (T : ℝ) := by
    have hrew : ∑ t ∈ Finset.Icc 1 T, η t * G ^ 2 =
        G * D * ∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (t : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hsqrt_pos : 0 < Real.sqrt (t : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1)
      dsimp only [η]
      rw [projGdRegretStepRate_def]
      field_simp [hGpos.ne', hsqrt_pos.ne']
    rw [hrew]
    have htl := mul_le_mul_of_nonneg_left (sum_Icc_one_div_sqrt_le T)
      (mul_nonneg hGpos.le hDpos.le)
    linarith
  have hreg_eq : ∑ t ∈ Finset.Icc 1 T, 2 * (ℓ t (θhat t) - ℓ t θbar) =
      2 * regretAgainst ℓ θhat θbar T := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, regretAgainst_def]
  linarith

/-- Worst-case static comparator regret bound $\mathrm{Reg}(T) \le \frac{3}{2} G D \sqrt{T}$
for online projected gradient descent with vanishing step size `projGdRegretStepRate D G`. -/
theorem projGd_regret_le {n T : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Θ.Nonempty) (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) (hdiam : ∀ u ∈ Θ, ∀ v ∈ Θ, ‖u - v‖ ≤ D)
    {ℓ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {θhat : ℕ → EuclideanSpace ℝ (Fin n)}
    (hℓ_conv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Θ (ℓ t))
    (hℓ_diff : ∀ t ∈ Finset.Icc 1 T, DifferentiableAt ℝ (ℓ t) (θhat t))
    (hℓ_grad : ∀ t ∈ Finset.Icc 1 T, ‖gradient (ℓ t) (θhat t)‖ ≤ G)
    (hθ1 : θhat 1 ∈ Θ)
    (htraj : IsProjGdTraj Θ ℓ (projGdRegretStepRate D G) θhat) :
    regret ℓ Θ θhat T ≤ (3 / 2 : ℝ) * G * D * Real.sqrt (T : ℝ) := by
  rw [regret_def]
  have hcs : ∑ t ∈ Finset.Icc 1 T, ℓ t (θhat t) - (3 / 2 : ℝ) * G * D * Real.sqrt (T : ℝ) ≤
      sInf ((fun θ ↦ ∑ t ∈ Finset.Icc 1 T, ℓ t θ) '' Θ) := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨θbar, hθbar, rfl⟩
    have hbound := projGd_regretAgainst_le hne hclosed hconv hD hG hdiam hℓ_conv hℓ_diff hℓ_grad
      hθ1 htraj hθbar
    rw [regretAgainst_def] at hbound
    linarith
  linarith

/-- One-sided asymptotic $O(\sqrt{T})$ regret bound for online projected gradient descent,
expressed via the positive part `max (regret ℓ Θ θhat T) 0` (since online regret against the best
fixed comparator in hindsight can take negative values on switching loss sequences). -/
theorem projGd_regret_isBigO {n : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Θ.Nonempty) (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) (hdiam : ∀ u ∈ Θ, ∀ v ∈ Θ, ‖u - v‖ ≤ D)
    {ℓ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {θhat : ℕ → EuclideanSpace ℝ (Fin n)}
    (hℓ_conv : ∀ t : ℕ, 1 ≤ t → ConvexOn ℝ Θ (ℓ t))
    (hℓ_diff : ∀ t : ℕ, 1 ≤ t → DifferentiableAt ℝ (ℓ t) (θhat t))
    (hℓ_grad : ∀ t : ℕ, 1 ≤ t → ‖gradient (ℓ t) (θhat t)‖ ≤ G)
    (hθ1 : θhat 1 ∈ Θ)
    (htraj : IsProjGdTraj Θ ℓ (projGdRegretStepRate D G) θhat) :
    Asymptotics.IsBigO Filter.atTop (fun T ↦ max (regret ℓ Θ θhat T) 0)
      (fun T : ℕ ↦ Real.sqrt (T : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound ((3 / 2 : ℝ) * G * D) (Filter.Eventually.of_forall fun T ↦ ?_)
  have hle : regret ℓ Θ θhat T ≤ (3 / 2 : ℝ) * G * D * Real.sqrt (T : ℝ) :=
    projGd_regret_le hne hclosed hconv hD hG hdiam
      (fun t ht ↦ hℓ_conv t (Finset.mem_Icc.mp ht).1)
      (fun t ht ↦ hℓ_diff t (Finset.mem_Icc.mp ht).1)
      (fun t ht ↦ hℓ_grad t (Finset.mem_Icc.mp ht).1) hθ1 htraj
  rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact max_le hle (by positivity)

/-- Two-sided asymptotic $O(\sqrt{T})$ regret bound `Asymptotics.IsBigO` when `regret ℓ Θ θhat T`
is eventually nonnegative. -/
theorem projGd_regret_isBigO_of_nonneg {n : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Θ.Nonempty) (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) (hdiam : ∀ u ∈ Θ, ∀ v ∈ Θ, ‖u - v‖ ≤ D)
    {ℓ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {θhat : ℕ → EuclideanSpace ℝ (Fin n)}
    (hℓ_conv : ∀ t : ℕ, 1 ≤ t → ConvexOn ℝ Θ (ℓ t))
    (hℓ_diff : ∀ t : ℕ, 1 ≤ t → DifferentiableAt ℝ (ℓ t) (θhat t))
    (hℓ_grad : ∀ t : ℕ, 1 ≤ t → ‖gradient (ℓ t) (θhat t)‖ ≤ G)
    (hθ1 : θhat 1 ∈ Θ)
    (htraj : IsProjGdTraj Θ ℓ (projGdRegretStepRate D G) θhat)
    (hnonneg : ∀ᶠ T in Filter.atTop, 0 ≤ regret ℓ Θ θhat T) :
    Asymptotics.IsBigO Filter.atTop (regret ℓ Θ θhat) (fun T : ℕ ↦ Real.sqrt (T : ℝ)) :=
  (projGd_regret_isBigO hne hclosed hconv hD hG hdiam hℓ_conv hℓ_diff hℓ_grad hθ1 htraj).congr'
    (hnonneg.mono fun _ hT ↦ max_eq_left hT) Filter.EventuallyEq.rfl

end ProjectedGradientRegret

/-! ### Adaptive partial-sum bounds -/

section AdaptivePartialSums

/-- McMahan–Streeter adaptive sum inequality
$\sum_{t=1}^T \frac{b_t}{\sqrt{\sum_{\tau=1}^t b_\tau}} \le 2\sqrt{\sum_{t=1}^T b_t}$
for nonnegative real sequences `b`. -/
theorem sum_Icc_div_sqrt_partialSum_le (b : ℕ → ℝ) (T : ℕ)
    (hb : ∀ t ∈ Finset.Icc 1 T, 0 ≤ b t) :
    ∑ t ∈ Finset.Icc 1 T, b t / Real.sqrt (∑ τ ∈ Finset.Icc 1 t, b τ) ≤
      2 * Real.sqrt (∑ t ∈ Finset.Icc 1 T, b t) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hbT : ∀ t ∈ Finset.Icc 1 T, 0 ≤ b t := fun t ht ↦
      hb t (Finset.Icc_subset_Icc_right (Nat.le_succ T) ht)
    have hb_succ : 0 ≤ b (T + 1) := hb (T + 1) (Finset.right_mem_Icc.mpr (by omega))
    rw [sum_Icc_one_succ, sum_Icc_one_succ]
    set S := ∑ t ∈ Finset.Icc 1 T, b t
    set S' := S + b (T + 1)
    have hS : 0 ≤ S := Finset.sum_nonneg hbT
    have hS' : 0 ≤ S' := add_nonneg hS hb_succ
    have hih := ih hbT
    rcases eq_or_lt_of_le hS' with hS'0 | hS'pos
    · have hb0 : b (T + 1) = 0 := by linarith
      have hS0 : S = 0 := by linarith
      rw [← hS'0, hb0]
      simp only [zero_div, add_zero, Real.sqrt_zero, mul_zero]
      rw [hS0] at hih
      simpa only [Real.sqrt_zero, mul_zero] using hih
    · set r := Real.sqrt S
      set r' := Real.sqrt S'
      have hr'_pos : 0 < r' := Real.sqrt_pos.mpr hS'pos
      have hmul : b (T + 1) ≤ 2 * (r' - r) * r' := by
        nlinarith [sq_nonneg (r' - r), Real.sq_sqrt hS, Real.sq_sqrt hS']
      have hstep : b (T + 1) / r' ≤ 2 * (r' - r) := (div_le_iff₀ hr'_pos).mpr hmul
      linarith

/-- Adaptive partial-sum bound for bounded scalar sequences: if `|a t| ≤ D` with `0 ≤ D`, then
$\sum_{t=1}^T \frac{a_t^2}{\sqrt{\sum_{\tau=1}^t a_\tau^2}} \le 2 D \sqrt{T}$. -/
theorem sum_Icc_sq_div_sqrt_partialSum_le (a : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D) (T : ℕ)
    (ha : ∀ t ∈ Finset.Icc 1 T, |a t| ≤ D) :
    ∑ t ∈ Finset.Icc 1 T, (a t) ^ 2 / Real.sqrt (∑ τ ∈ Finset.Icc 1 t, (a τ) ^ 2) ≤
      2 * D * Real.sqrt (T : ℝ) := by
  have h1 := sum_Icc_div_sqrt_partialSum_le (fun t ↦ (a t) ^ 2) T (fun _ _ ↦ sq_nonneg _)
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, (a t) ^ 2 ≤ (T : ℝ) * D ^ 2 := by
    have hle : ∑ t ∈ Finset.Icc 1 T, (a t) ^ 2 ≤ ∑ _t ∈ Finset.Icc 1 T, D ^ 2 := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ha t ht) 2
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hle
    exact hle
  have hsqrt : Real.sqrt (∑ t ∈ Finset.Icc 1 T, (a t) ^ 2) ≤ D * Real.sqrt (T : ℝ) := by
    calc Real.sqrt (∑ t ∈ Finset.Icc 1 T, (a t) ^ 2)
      _ ≤ Real.sqrt ((T : ℝ) * D ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt (T : ℝ) * Real.sqrt (D ^ 2) := Real.sqrt_mul (Nat.cast_nonneg T) _
      _ = Real.sqrt (T : ℝ) * D := by rw [Real.sqrt_sq hD]
      _ = D * Real.sqrt (T : ℝ) := mul_comm _ _
  linarith

/-- Adaptive partial-sum bound for bounded vector sequences (such as gradients `∇ ℓ_t`): if
`‖g t‖ ≤ G` with `0 ≤ G`, then
$\sum_{t=1}^T \frac{\|g_t\|^2}{\sqrt{\sum_{\tau=1}^t \|g_\tau\|^2}} \le 2 G \sqrt{T}$. -/
theorem sum_Icc_norm_sq_div_sqrt_partialSum_le {E : Type*} [SeminormedAddCommGroup E]
    (g : ℕ → E) {G : ℝ} (hG : 0 ≤ G) (T : ℕ) (hg : ∀ t ∈ Finset.Icc 1 T, ‖g t‖ ≤ G) :
    ∑ t ∈ Finset.Icc 1 T, ‖g t‖ ^ 2 / Real.sqrt (∑ τ ∈ Finset.Icc 1 t, ‖g τ‖ ^ 2) ≤
      2 * G * Real.sqrt (T : ℝ) :=
  sum_Icc_sq_div_sqrt_partialSum_le (fun t ↦ ‖g t‖) hG T
    (fun t ht ↦ by simpa [abs_norm] using hg t ht)

end AdaptivePartialSums

/-! ### Intended-domain non-vacuity witness -/

section NonVacuityWitness

/-- Concrete 2-dimensional linear loss `θ ↦ ⟪EuclideanSpace.single 0 1, θ⟫_ℝ` for the
intended-domain non-vacuity witness of online projected gradient descent. -/
noncomputable def witnessLinearLoss (_ : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪EuclideanSpace.single 0 1, θ⟫_ℝ

/-- Definitional unfolding of `witnessLinearLoss`. -/
theorem witnessLinearLoss_def (t : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) :
    witnessLinearLoss t θ = ⟪EuclideanSpace.single 0 1, θ⟫_ℝ := by rfl

/-- Concrete 2-dimensional projected gradient descent trajectory on `Metric.closedBall 0 1`
initialized at `0` with step size `projGdRegretStepRate 2 1` and loss `witnessLinearLoss`. -/
noncomputable def witnessProjGdTraj : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => 0
  | t + 2 => projGdStep (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (witnessLinearLoss (t + 1)) (projGdRegretStepRate 2 1 (t + 1)) (witnessProjGdTraj (t + 1))

/-- Definitional unfolding of `witnessProjGdTraj`. -/
theorem witnessProjGdTraj_def (t : ℕ) :
    witnessProjGdTraj t = match t with
      | 0 => 0
      | 1 => 0
      | k + 2 => projGdStep (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (witnessLinearLoss (k + 1)) (projGdRegretStepRate 2 1 (k + 1))
          (witnessProjGdTraj (k + 1)) := by
  cases t with
  | zero => rfl
  | succ k => cases k with | zero => rfl | succ m => rfl

private lemma hasGradientAt_witnessLinearLoss (t : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (witnessLinearLoss t) (EuclideanSpace.single 0 1) θ := by
  have hfun : witnessLinearLoss t = innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    ext w
    rfl
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  rw [hdual]
  exact (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).hasFDerivAt

private lemma witnessProjGdTraj_two :
    witnessProjGdTraj 2 = EuclideanSpace.single (0 : Fin 2) (-1 : ℝ) := by
  let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hne : Θ.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hclosed : IsClosed Θ := Metric.isClosed_closedBall
  have hconv : Convex ℝ Θ := convex_closedBall 0 1
  change projGdStep Θ (witnessLinearLoss 1) (projGdRegretStepRate 2 1 1) 0 =
    EuclideanSpace.single (0 : Fin 2) (-1 : ℝ)
  rw [projGdStep_def, (hasGradientAt_witnessLinearLoss 1 0).gradient, projGdRegretStepRate_def]
  have hrate : (2 : ℝ) / ((1 : ℝ) * Real.sqrt ((1 : ℕ) : ℝ)) = 2 := by simp
  rw [hrate]
  symm
  rw [Optimization.eq_metricProj_iff hne hclosed hconv]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single]
    norm_num
  · have hy_norm : ‖y‖ ≤ 1 := by simpa [Θ, Metric.mem_closedBall, dist_zero_right] using hy
    have hy0 : -1 ≤ y 0 := (abs_le.mp (by simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le y (0 : Fin 2)).trans hy_norm)).1
    have hdiff : (0 : EuclideanSpace ℝ (Fin 2)) - (2 : ℝ) • EuclideanSpace.single 0 1 -
        EuclideanSpace.single 0 (-1 : ℝ) = EuclideanSpace.single 0 (-1 : ℝ) := by
      ext i
      fin_cases i <;> simp
      norm_num
    rw [hdiff, inner_sub_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
      PiLp.single_apply]
    simp only [RCLike.conj_to_real, ↓reduceIte]
    linarith

/-- Joint intended-domain non-vacuity witness for `projGd_regret_le`: on the unit Euclidean ball
`Θ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` with diameter `D = 2`, gradient bound
`G = 1`, linear losses `witnessLinearLoss`, and trajectory `witnessProjGdTraj`, all hypotheses of
`projGd_regret_le` are jointly satisfied for every horizon `T : ℕ`, the first projected step moves
nontrivially to the boundary (`witnessProjGdTraj 1 ≠ witnessProjGdTraj 2`), and the sublinear
regret bound `regret witnessLinearLoss Θ witnessProjGdTraj T ≤ (3 / 2) * 1 * 2 * √T` holds. -/
theorem projGd_regret_witness (T : ℕ) :
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    Θ.Nonempty ∧ IsClosed Θ ∧ Convex ℝ Θ ∧
      (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 1 ∧ (∀ u ∈ Θ, ∀ v ∈ Θ, ‖u - v‖ ≤ 2) ∧
      (∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Θ (witnessLinearLoss t)) ∧
      (∀ t ∈ Finset.Icc 1 T, DifferentiableAt ℝ (witnessLinearLoss t) (witnessProjGdTraj t)) ∧
      (∀ t ∈ Finset.Icc 1 T, ‖gradient (witnessLinearLoss t) (witnessProjGdTraj t)‖ ≤ 1) ∧
      witnessProjGdTraj 1 ∈ Θ ∧
      IsProjGdTraj Θ witnessLinearLoss (projGdRegretStepRate 2 1) witnessProjGdTraj ∧
      witnessProjGdTraj 1 ≠ witnessProjGdTraj 2 ∧
      regret witnessLinearLoss Θ witnessProjGdTraj T ≤ (3 / 2 : ℝ) * 1 * 2 * Real.sqrt (T : ℝ) := by
  dsimp only
  let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hne : Θ.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hclosed : IsClosed Θ := Metric.isClosed_closedBall
  have hconv : Convex ℝ Θ := convex_closedBall 0 1
  have hD : (0 : ℝ) ≤ 2 := by norm_num
  have hG : (0 : ℝ) ≤ 1 := by norm_num
  have hdiam : ∀ u ∈ Θ, ∀ v ∈ Θ, ‖u - v‖ ≤ 2 := by
    intro u hu v hv
    have hu1 : ‖u‖ ≤ 1 := by simpa [Θ, Metric.mem_closedBall, dist_zero_right] using hu
    have hv1 : ‖v‖ ≤ 1 := by simpa [Θ, Metric.mem_closedBall, dist_zero_right] using hv
    linarith [norm_sub_le u v]
  have hℓ_conv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Θ (witnessLinearLoss t) := by
    intro t _
    refine ⟨hconv, fun u _ v _ a b _ _ _ ↦ ?_⟩
    simp only [witnessLinearLoss_def, inner_add_right, inner_smul_right, smul_eq_mul, le_refl]
  have hℓ_diff : ∀ t ∈ Finset.Icc 1 T,
      DifferentiableAt ℝ (witnessLinearLoss t) (witnessProjGdTraj t) :=
    fun t _ ↦ (hasGradientAt_witnessLinearLoss t (witnessProjGdTraj t)).differentiableAt
  have hℓ_grad : ∀ t ∈ Finset.Icc 1 T,
      ‖gradient (witnessLinearLoss t) (witnessProjGdTraj t)‖ ≤ 1 := by
    intro t _
    rw [(hasGradientAt_witnessLinearLoss t (witnessProjGdTraj t)).gradient, PiLp.norm_single]
    norm_num
  have hθ1 : witnessProjGdTraj 1 ∈ Θ := Metric.mem_closedBall_self zero_le_one
  have htraj : IsProjGdTraj Θ witnessLinearLoss (projGdRegretStepRate 2 1) witnessProjGdTraj := by
    rw [isProjGdTraj_iff]
    intro t ht
    rcases t with _ | k
    · omega
    · rfl
  have hmove : witnessProjGdTraj 1 ≠ witnessProjGdTraj 2 := by
    rw [witnessProjGdTraj_two]
    intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) (0 : Fin 2)
    change (0 : ℝ) = -1 at h0
    norm_num at h0
  exact ⟨hne, hclosed, hconv, hD, hG, hdiam, hℓ_conv, hℓ_diff, hℓ_grad, hθ1, htraj, hmove,
    projGd_regret_le hne hclosed hconv hD hG hdiam hℓ_conv hℓ_diff hℓ_grad hθ1 htraj⟩

end NonVacuityWitness

end Papers.arxiv_2501_04572
