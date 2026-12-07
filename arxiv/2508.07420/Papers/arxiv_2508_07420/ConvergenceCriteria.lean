module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayesha Javed, Koondanibha Mitra, Iuliu
   Sorin Pop, "Robust, fast, and adaptive splitting schemes for nonlinear doubly-degenerate
   diffusion equations", arXiv:2508.07420 (v1), https://arxiv.org/abs/2508.07420v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2508_07420.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Generic Convergence Criterion and L-Scheme Convergence (`arXiv:2508.07420`, §§3–3.2)

This module formalizes the error variational identity, inner-product decomposition, advective flux
estimate, energy-inequality coefficients $G_1^i, G_2^i, G_3^i$, main energy inequality, generic
convergence criterion (Lemma 3.6), and global and single-degenerate linear convergence of the
double-splitting L-scheme (Theorem 3.1 and Remark 3.2) from Section 3 of Javed, Mitra, and Pop
(`arXiv:2508.07420v1`) under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2508_07420.coeffG1`, `coeffG2`, `coeffG3`: energy-inequality coefficients.
* `Papers.arxiv_2508_07420.error_variational_identity`, `inner_error_u_w_eq`,
  `advection_flux_estimate`, `main_energy_ineq`, `energy_step_of_ae_bounds`: Section 3.1 estimates.
* `Papers.arxiv_2508_07420.tendsto_of_convergence_criteria`: Lemma 3.6 convergence criterion.
* `Papers.arxiv_2508_07420.lScheme_convergence`, `lScheme_linear_step_bound`,
  `lScheme_linear_convergence`, `lScheme_iterated_contraction`: Theorem 3.1 and Remark 3.2.

## Source correspondence

* `main.tex:658-677, 733-913` in `arXiv:2508.07420v1`.

## Formalization Notes

* `tendsto_of_convergence_criteria` (Lemma 3.6) and global `lScheme_convergence` (Theorem 3.1)
  replace global `StrictMono B` on $\mathbb{R}$ with `(hΦ : IsDiffusionPhi ω Φ)` and
  `(hz_nonneg : 0 ≤ᵐ[DomainMeasure Ω] zS z)` (discharged unconditionally for nonnegative data by
  `ae_nonneg_of_isTimeDiscreteWeakSolution`), using `IsSplittingPair.strictMonoOn_B_nonneg` on
  $[0, \infty)$ together with $L^2$-weak/$L^1$-integral control of the negative part. Thus both
  results apply directly to constant-$0$ negative extensions such as
  `(paperToySmallB, paperToyCapB)`. An auxiliary `tendsto_of_convergence_criteria_of_strictMono` is
  retained for general sign-changing solutions when `StrictMono B` holds (used by
  `mScheme_convergence_decomp`). The single-degenerate bounds (`lScheme_linear_*`,
  `lScheme_iterated_contraction`) assume $\ell_B \le B'$, which already implies strict
  monotonicity.
-/

public section

namespace Papers.arxiv_2508_07420

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 3.1: Energy-Inequality Coefficients and Main Energy Inequality -/

section EnergyInequality

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ω : EReal} {Φ b B : ℝ → ℝ}
  {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F c_b M_b c_B M_B τ : ℝ} {f : HMinusOneSpace Ω}
  {uPrev sPrev : L2Space Ω} {L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ} {z zi : ZSpace Ω}

/-- First energy-inequality coefficient $G_1^i(x)$ (`eq:G-coeff`, `main.tex:799`). -/
noncomputable def coeffG1 (b B : ℝ → ℝ) (L_b L_B sPrev sExact : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  diffQuot b (sPrev x) (sExact x) * L_B x + L_b x * diffQuot B (sPrev x) (sExact x)
@[simp] theorem coeffG1_apply (b B : ℝ → ℝ) (L_b L_B sPrev sExact : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : coeffG1 b B L_b L_B sPrev sExact x =
      diffQuot b (sPrev x) (sExact x) * L_B x + L_b x * diffQuot B (sPrev x) (sExact x) := by
  unfold coeffG1; rfl

/-- Second energy-inequality coefficient $G_2^i(x)$ (`eq:G-coeff`, `main.tex:800`). -/
noncomputable def coeffG2 (b B : ℝ → ℝ) (L_b L_B sPrev sExact : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := 2 * L_B x * L_b x -
  (diffQuot b (sPrev x) (sExact x) * L_B x + L_b x * diffQuot B (sPrev x) (sExact x))
@[simp] theorem coeffG2_apply (b B : ℝ → ℝ) (L_b L_B sPrev sExact : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : coeffG2 b B L_b L_B sPrev sExact x = 2 * L_B x * L_b x -
      (diffQuot b (sPrev x) (sExact x) * L_B x + L_b x * diffQuot B (sPrev x) (sExact x)) := by
  unfold coeffG2; rfl

/-- Third energy-inequality coefficient $G_3^i(x)$ (`eq:G-coeff`, `main.tex:801`). -/
noncomputable def coeffG3 (b B : ℝ → ℝ) (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ L_F : ℝ)
    (sPrev sExact : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  diffQuot b (sPrev x) (sExact x) * L_B x + L_b x * diffQuot B (sPrev x) (sExact x) -
    (2 - τ * L_F) * diffQuot b (sPrev x) (sExact x) * diffQuot B (sPrev x) (sExact x)
@[simp] theorem coeffG3_apply (b B : ℝ → ℝ) (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ L_F : ℝ)
    (sPrev sExact : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coeffG3 b B L_b L_B τ L_F sPrev sExact x =
      diffQuot b (sPrev x) (sExact x) * L_B x + L_b x * diffQuot B (sPrev x) (sExact x) -
        (2 - τ * L_F) * diffQuot b (sPrev x) (sExact x) * diffQuot B (sPrev x) (sExact x) := by
  unfold coeffG3; rfl

private lemma norm_sq_eq_integral_sq (u : L2Space Ω) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂DomainMeasure Ω := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
private lemma norm_vec_sq_eq_integral_norm_sq (v : L2VecSpace Ω) :
    ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂DomainMeasure Ω := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (v x))
private lemma integrable_l2_sq (u : L2Space Ω) : Integrable (fun x ↦ (u x) ^ 2) (DomainMeasure Ω) :=
  (L2.integrable_inner (𝕜 := ℝ) u u).congr (Eventually.of_forall fun x ↦ by
    dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
private lemma integrable_l2Vec_norm_sq (v : L2VecSpace Ω) :
    Integrable (fun x ↦ ‖v x‖ ^ 2) (DomainMeasure Ω) :=
  (L2.integrable_inner (𝕜 := ℝ) v v).congr (Eventually.of_forall fun x ↦
    real_inner_self_eq_norm_sq (v x))
private lemma aestronglyMeasurable_diffQuot {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (s₁ s₂ : L2Space Ω) :
    AEStronglyMeasurable (fun x ↦ diffQuot ρ (s₁ x) (s₂ x)) (DomainMeasure Ω) := by
  have hm : Measurable (fun q : ℝ × ℝ ↦ diffQuot ρ q.1 q.2) := by
    rw [show (fun q : ℝ × ℝ ↦ diffQuot ρ q.1 q.2) =
        fun q ↦ if q.1 = q.2 then deriv ρ q.1 else (ρ q.1 - ρ q.2) / (q.1 - q.2) from
      funext fun q ↦ diffQuot_def ρ q.1 q.2]
    exact Measurable.ite (isClosed_eq continuous_fst continuous_snd).measurableSet
      ((hρ.continuous_deriv le_rfl).measurable.comp measurable_fst)
      (((hρ.continuous.measurable.comp measurable_fst).sub
        (hρ.continuous.measurable.comp measurable_snd)).div (measurable_fst.sub measurable_snd))
  exact (hm.comp_aemeasurable ((Lp.aestronglyMeasurable s₁).aemeasurable.prodMk
    (Lp.aestronglyMeasurable s₂).aemeasurable)).aestronglyMeasurable
private lemma integrable_nonneg_prod_sq {w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ} {K₁ K₂ : ℝ}
    (hm₁ : AEStronglyMeasurable w₁ (DomainMeasure Ω))
    (hm₂ : AEStronglyMeasurable w₂ (DomainMeasure Ω))
    (hb₁ : ∀ᵐ x ∂DomainMeasure Ω, w₁ x ∈ Icc 0 K₁)
    (hb₂ : ∀ᵐ x ∂DomainMeasure Ω, w₂ x ∈ Icc 0 K₂) (u₁ u₂ : L2Space Ω) :
    Integrable (fun x ↦ w₁ x * w₂ x * (u₁ x - u₂ x) ^ 2) (DomainMeasure Ω) := by
  refine ((integrable_l2_sq (u₁ - u₂)).bdd_mul (c := K₁ * K₂) (hm₁.mul hm₂) ?_).congr
    (by filter_upwards [Lp.coeFn_sub u₁ u₂] with x hx; rw [hx, Pi.sub_apply, Pi.mul_apply])
  filter_upwards [hb₁, hb₂] with x h1 h2
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
  exact mul_le_mul h1.2 h2.2 h2.1 (h1.1.trans h1.2)
private lemma integrable_diffQuot_prod_sq (hsplit : IsSplittingPair ω Φ b B)
    (s₁ s₂ u₁ u₂ : L2Space Ω) : Integrable (fun x ↦ diffQuot b (s₁ x) (s₂ x) *
      diffQuot B (s₁ x) (s₂ x) * (u₁ x - u₂ x) ^ 2) (DomainMeasure Ω) :=
  integrable_nonneg_prod_sq (aestronglyMeasurable_diffQuot hsplit.contDiff_b s₁ s₂)
    (aestronglyMeasurable_diffQuot hsplit.contDiff_B s₁ s₂)
    (Eventually.of_forall fun x ↦ hsplit.diffQuot_b_mem_Icc (s₁ x) (s₂ x))
    (Eventually.of_forall fun x ↦ hsplit.diffQuot_B_mem_Icc (s₁ x) (s₂ x)) u₁ u₂
private lemma integrable_comb_sq (hsplit : IsSplittingPair ω Φ b B)
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    (k₁ k₂ k₃ : ℝ) (s₁ s₂ u₁ u₂ : L2Space Ω) :
    Integrable (fun x ↦ (k₁ * L_B x * L_b x + k₂ * coeffG1 b B L_b L_B s₁ s₂ x +
      k₃ * diffQuot b (s₁ x) (s₂ x) * diffQuot B (s₁ x) (s₂ x)) *
      (u₁ x - u₂ x) ^ 2) (DomainMeasure Ω) := by
  have hbL : ∀ᵐ x ∂DomainMeasure Ω, L_b x ∈ Icc 0 M_b :=
    hLb.ae_mem_Icc.mono fun _ h ↦ ⟨hLb.c_pos.le.trans h.1, h.2⟩
  have hBL : ∀ᵐ x ∂DomainMeasure Ω, L_B x ∈ Icc 0 M_B :=
    hLB.ae_mem_Icc.mono fun _ h ↦ ⟨hLB.c_pos.le.trans h.1, h.2⟩
  have hp := integrable_nonneg_prod_sq hLB.aestronglyMeasurable hLb.aestronglyMeasurable hBL hbL
    u₁ u₂
  have hg1a := integrable_nonneg_prod_sq (aestronglyMeasurable_diffQuot hsplit.contDiff_b s₁ s₂)
    hLB.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ hsplit.diffQuot_b_mem_Icc (s₁ x) (s₂ x)) hBL u₁ u₂
  have hg1b := integrable_nonneg_prod_sq hLb.aestronglyMeasurable
    (aestronglyMeasurable_diffQuot hsplit.contDiff_B s₁ s₂) hbL
    (Eventually.of_forall fun x ↦ hsplit.diffQuot_B_mem_Icc (s₁ x) (s₂ x)) u₁ u₂
  exact (((hp.const_mul k₁).add ((hg1a.add hg1b).const_mul k₂)).add
    ((integrable_diffQuot_prod_sq hsplit s₁ s₂ u₁ u₂).const_mul k₃)).congr
    (Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply, coeffG1_apply]; ring)
private lemma integrable_coeffG1_sq (hsplit : IsSplittingPair ω Φ b B)
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    (s₁ s₂ u₁ u₂ : L2Space Ω) :
    Integrable (fun x ↦ coeffG1 b B L_b L_B s₁ s₂ x * (u₁ x - u₂ x) ^ 2) (DomainMeasure Ω) :=
  (integrable_comb_sq hsplit hLb hLB 0 1 0 s₁ s₂ u₁ u₂).congr
    (Eventually.of_forall fun _ ↦ by dsimp only; ring)
private lemma integrable_coeffG2_sq (hsplit : IsSplittingPair ω Φ b B)
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    (s₁ s₂ u₁ u₂ : L2Space Ω) :
    Integrable (fun x ↦ coeffG2 b B L_b L_B s₁ s₂ x * (u₁ x - u₂ x) ^ 2) (DomainMeasure Ω) :=
  (integrable_comb_sq hsplit hLb hLB 2 (-1) 0 s₁ s₂ u₁ u₂).congr
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [coeffG2_apply, coeffG1_apply]; ring)
private lemma coeFn_linearized_error_ae {ρ : ℝ → ℝ} (hLip : LipschitzWith 1 ρ) (h0 : ρ 0 = 0)
    {c M : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ} (hL : IsPosBoundedWeight Ω c M L)
    (s₁ s₂ s₃ : L2Space Ω) :
    (((liftL2Scalar ρ s₁ - liftL2Scalar ρ s₂) + mulWeightL2 L (s₃ - s₁) : L2Space Ω) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ diffQuot ρ (s₁ x) (s₂ x) * (s₁ x - s₂ x) + L x * (s₃ x - s₁ x) := by
  filter_upwards [Lp.coeFn_add (liftL2Scalar ρ s₁ - liftL2Scalar ρ s₂) (mulWeightL2 L (s₃ - s₁)),
    Lp.coeFn_sub (liftL2Scalar ρ s₁) (liftL2Scalar ρ s₂),
    coeFn_liftL2Scalar_of_lipschitz_zero hLip h0 s₁,
    coeFn_liftL2Scalar_of_lipschitz_zero hLip h0 s₂,
    coeFn_mulWeightL2 hL (s₃ - s₁), Lp.coeFn_sub s₃ s₁] with x ha hs h1 h2 hl hd
  rw [ha, Pi.add_apply, hs, Pi.sub_apply, h1, h2, hl, hd, Pi.sub_apply, diffQuot_mul_sub]

/-- Error variational identity tested with $\varphi = w_n^i - w_n \in H^1_0(\Omega)$ (`eq:sort`). -/
theorem error_variational_identity (hτ : 0 < τ) (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hzi : IsLinearizedWeakSolution b B F f uPrev sPrev L_b L_B τ zi) :
    ⟪zU zi - zU z, h10Value (zW zi - zW z)⟫_ℝ + τ * ‖h10Grad (zW zi - zW z)‖ ^ 2 =
      τ * ⟪liftL2Vec (fun r ↦ F (b r)) sPrev - liftL2Vec (fun r ↦ F (b r)) (zS z),
        h10Grad (zW zi - zW z)⟫_ℝ := by
  set ew : H10Space Ω := zW zi - zW z
  have eq_z := ((isTimeDiscreteWeakSolution_iff b B F f uPrev τ z).mp hz).1 ew
  have eq_zi := ((isLinearizedWeakSolution_iff b B F f uPrev sPrev L_b L_B τ zi).mp hzi).1 ew
  have hsub : ⟪(1 / τ : ℝ) • (zU zi - uPrev), h10Value ew⟫_ℝ -
        ⟪(1 / τ : ℝ) • (zU z - uPrev), h10Value ew⟫_ℝ +
        (⟪h10Grad (zW zi), h10Grad ew⟫_ℝ - ⟪h10Grad (zW z), h10Grad ew⟫_ℝ) =
      ⟪liftL2Vec (fun r ↦ F (b r)) sPrev, h10Grad ew⟫_ℝ -
        ⟪liftL2Vec (fun r ↦ F (b r)) (zS z), h10Grad ew⟫_ℝ := by linarith
  rw [← inner_sub_left, show (1 / τ : ℝ) • (zU zi - uPrev) - (1 / τ : ℝ) • (zU z - uPrev) =
      (1 / τ : ℝ) • (zU zi - zU z) by rw [← smul_sub, sub_sub_sub_cancel_right],
    real_inner_smul_left, ← inner_sub_left, ← h10Grad_sub, real_inner_self_eq_norm_sq,
    ← inner_sub_left] at hsub
  have hmul := congrArg (τ * ·) hsub; field_simp [hτ.ne'] at hmul ⊢; linarith

/-- Inner-product decomposition of $\langle u_n^i - u_n, w_n^i - w_n \rangle_{L^2(\Omega)}$
(`eq:b0`, `eq:b1`, `eq:big`, `main.tex:764-779`). -/
theorem inner_error_u_w_eq (hsplit : IsSplittingPair ω Φ b B)
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hzi : IsLinearizedWeakSolution b B F f uPrev sPrev L_b L_B τ zi) :
    ⟪zU zi - zU z, h10Value (zW zi - zW z)⟫_ℝ =
      (1 / 2 : ℝ) * (∫ x, coeffG1 b B L_b L_B sPrev (zS z) x *
          (zS zi x - zS z x) ^ 2 ∂DomainMeasure Ω) -
        (1 / 2 : ℝ) * (∫ x, (coeffG1 b B L_b L_B sPrev (zS z) x -
            2 * diffQuot b (sPrev x) (zS z x) * diffQuot B (sPrev x) (zS z x)) *
          (sPrev x - zS z x) ^ 2 ∂DomainMeasure Ω) +
        (1 / 2 : ℝ) * (∫ x, coeffG2 b B L_b L_B sPrev (zS z) x *
          (zS zi x - sPrev x) ^ 2 ∂DomainMeasure Ω) := by
  have hu_eq : zU zi - zU z =
      (liftL2Scalar b sPrev - liftL2Scalar b (zS z)) + mulWeightL2 L_b (zS zi - sPrev) := by
    rw [hz.zU_eq, ← hzi.zU_sub_eq, add_comm, sub_add_sub_cancel]
  have hw_eq : h10Value (zW zi - zW z) =
      (liftL2Scalar B sPrev - liftL2Scalar B (zS z)) + mulWeightL2 L_B (zS zi - sPrev) := by
    rw [h10Value_sub, hz.zW_value_eq, ← hzi.zW_sub_eq, add_comm, sub_add_sub_cancel]
  have hint1 :=
    (integrable_coeffG1_sq hsplit hLb hLB sPrev (zS z) (zS zi) (zS z)).const_mul (1 / 2 : ℝ)
  have hint2 : Integrable (fun x ↦ (1 / 2 : ℝ) * ((coeffG1 b B L_b L_B sPrev (zS z) x -
      2 * diffQuot b (sPrev x) (zS z x) * diffQuot B (sPrev x) (zS z x)) *
      (sPrev x - zS z x) ^ 2)) (DomainMeasure Ω) :=
    ((integrable_comb_sq hsplit hLb hLB 0 1 (-2) sPrev (zS z) sPrev (zS z)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)).const_mul _
  have hint3 :=
    (integrable_coeffG2_sq hsplit hLb hLB sPrev (zS z) (zS zi) sPrev).const_mul (1 / 2 : ℝ)
  rw [L2.inner_def, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hint1 hint2]
  refine (integral_congr_ae ?_).trans (integral_add (hint1.sub hint2) hint3)
  filter_upwards [
    hu_eq ▸ coeFn_linearized_error_ae hsplit.lipschitzWith_b hsplit.b_zero hLb sPrev (zS z) (zS zi),
    hw_eq ▸ coeFn_linearized_error_ae hsplit.lipschitzWith_B hsplit.B_zero hLB sPrev (zS z) (zS zi)]
    with x eu_val ew_val
  change (h10Value (zW zi - zW z) : L2Space Ω) x * (zU zi - zU z : L2Space Ω) x = _
  rw [eu_val, ew_val, coeffG1_apply, coeffG2_apply,
    show zS zi x - sPrev x = (zS zi x - zS z x) - (sPrev x - zS z x) by ring]
  linear_combination (diffQuot b (sPrev x) (zS z x) * L_B x +
    L_b x * diffQuot B (sPrev x) (zS z x)) * sub_mul_right_eq_half (zS zi x - zS z x)
      (sPrev x - zS z x)

/-- Advective flux inner-product estimate (`eq:F-manipulation`, `main.tex:786-789`). -/
theorem advection_flux_estimate (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) (hF : IsAdvectionFlux ω Φ b B F L_F)
    (sPrev : L2Space Ω) (hτ : 0 ≤ τ) (z zi : ZSpace Ω) :
    τ * ⟪liftL2Vec (fun r ↦ F (b r)) sPrev - liftL2Vec (fun r ↦ F (b r)) (zS z),
        h10Grad (zW zi - zW z)⟫_ℝ ≤
      (τ * L_F / 2) * (∫ x, diffQuot b (sPrev x) (zS z x) * diffQuot B (sPrev x) (zS z x) *
          (sPrev x - zS z x) ^ 2 ∂DomainMeasure Ω) + (τ / 2) * ‖h10Grad (zW zi - zW z)‖ ^ 2 := by
  set dF : L2VecSpace Ω := liftL2Vec (fun r ↦ F (b r)) sPrev - liftL2Vec (fun r ↦ F (b r)) (zS z)
  set gW : L2VecSpace Ω := h10Grad (zW zi - zW z)
  have hyoung : ⟪dF, gW⟫_ℝ ≤ (1 / 2 : ℝ) * ‖dF‖ ^ 2 + (1 / 2 : ℝ) * ‖gW‖ ^ 2 :=
    (real_inner_le_norm dF gW).trans (by simpa using mul_le_weighted_sq_half one_pos ‖dF‖ ‖gW‖)
  have hLip := hF.lipschitzWith_comp_b hsplit
  have hdF_le : ‖dF‖ ^ 2 ≤ L_F * ∫ x, diffQuot b (sPrev x) (zS z x) *
      diffQuot B (sPrev x) (zS z x) * (sPrev x - zS z x) ^ 2 ∂DomainMeasure Ω := by
    rw [norm_vec_sq_eq_integral_norm_sq, ← integral_const_mul]
    refine integral_mono_ae (integrable_l2Vec_norm_sq dF)
      ((integrable_diffQuot_prod_sq (Ω := Ω) hsplit sPrev (zS z) sPrev (zS z)).const_mul L_F) ?_
    filter_upwards [
      Lp.coeFn_sub (liftL2Vec (fun r ↦ F (b r)) sPrev) (liftL2Vec (fun r ↦ F (b r)) (zS z)),
      coeFn_liftL2Vec_of_lipschitz_bdd hΩ_bdd hLip sPrev,
      coeFn_liftL2Vec_of_lipschitz_bdd hΩ_bdd hLip (zS z)] with x hsub h1 h2
    rw [show dF x = F (b (sPrev x)) - F (b (zS z x)) by rw [hsub, Pi.sub_apply, h1, h2]]
    refine (hF.norm_comp_b_sub_sq_le (sPrev x) (zS z x)).trans ?_
    rw [← diffQuot_mul_sub b (sPrev x) (zS z x), ← diffQuot_mul_sub B (sPrev x) (zS z x),
      abs_mul, abs_mul, abs_of_nonneg (hsplit.diffQuot_b_mem_Icc (sPrev x) (zS z x)).1,
      abs_of_nonneg (hsplit.diffQuot_B_mem_Icc (sPrev x) (zS z x)).1]
    exact le_of_eq (by rw [← sq_abs (sPrev x - zS z x)]; ring)
  linarith [mul_le_mul_of_nonneg_left hyoung hτ,
    mul_le_mul_of_nonneg_left hdF_le (div_nonneg hτ zero_le_two)]

/-- **Main Energy Inequality** for one step (`eq:main-ineq`, `main.tex:806-807`). -/
theorem main_energy_ineq (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) (hF : IsAdvectionFlux ω Φ b B F L_F)
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    (hτ : 0 < τ) (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hzi : IsLinearizedWeakSolution b B F f uPrev sPrev L_b L_B τ zi) :
    (∫ x, coeffG1 b B L_b L_B sPrev (zS z) x * (zS zi x - zS z x) ^ 2 ∂DomainMeasure Ω) +
      τ * ‖h10Grad (zW zi - zW z)‖ ^ 2 +
      (∫ x, coeffG2 b B L_b L_B sPrev (zS z) x * (zS zi x - sPrev x) ^ 2 ∂DomainMeasure Ω) ≤
      ∫ x, coeffG3 b B L_b L_B τ L_F sPrev (zS z) x * (sPrev x - zS z x) ^ 2 ∂DomainMeasure Ω := by
  have hsort := error_variational_identity hτ hz hzi
  have hbig := inner_error_u_w_eq hsplit hLb hLB hz hzi
  have hflux := advection_flux_estimate hΩ_bdd hsplit hF sPrev hτ.le z zi
  have hint_mid : Integrable (fun x ↦ (coeffG1 b B L_b L_B sPrev (zS z) x -
      2 * diffQuot b (sPrev x) (zS z x) * diffQuot B (sPrev x) (zS z x)) *
      (sPrev x - zS z x) ^ 2) (DomainMeasure Ω) :=
    (integrable_comb_sq hsplit hLb hLB 0 1 (-2) sPrev (zS z) sPrev (zS z)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hint_prod := integrable_diffQuot_prod_sq (Ω := Ω) hsplit sPrev (zS z) sPrev (zS z)
  have hrhs_eq : (∫ x, (coeffG1 b B L_b L_B sPrev (zS z) x -
        2 * diffQuot b (sPrev x) (zS z x) * diffQuot B (sPrev x) (zS z x)) *
      (sPrev x - zS z x) ^ 2 ∂DomainMeasure Ω) +
      τ * L_F * (∫ x, diffQuot b (sPrev x) (zS z x) * diffQuot B (sPrev x) (zS z x) *
        (sPrev x - zS z x) ^ 2 ∂DomainMeasure Ω) =
      ∫ x, coeffG3 b B L_b L_B τ L_F sPrev (zS z) x * (sPrev x - zS z x) ^ 2 ∂DomainMeasure Ω := by
    rw [← integral_const_mul, ← integral_add hint_mid (hint_prod.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [coeffG3_apply, coeffG1_apply]; ring)
  linarith

/-- Norm-level step estimate from uniform a.e. bounds on $G_1^i, G_2^i, G_3^i$ (`main.tex:823`). -/
theorem energy_step_of_ae_bounds (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) (hF : IsAdvectionFlux ω Φ b B F L_F)
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    (hτ : 0 < τ) (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hzi : IsLinearizedWeakSolution b B F f uPrev sPrev L_b L_B τ zi) {C₁ ξ C₃ : ℝ}
    (hG1 : ∀ᵐ x ∂DomainMeasure Ω, C₁ ≤ coeffG1 b B L_b L_B sPrev (zS z) x)
    (hG2 : ∀ᵐ x ∂DomainMeasure Ω, ξ ≤ coeffG2 b B L_b L_B sPrev (zS z) x)
    (hG3 : ∀ᵐ x ∂DomainMeasure Ω, coeffG3 b B L_b L_B τ L_F sPrev (zS z) x ≤ C₃) :
    C₁ * ‖zS zi - zS z‖ ^ 2 + τ * ‖h10Grad (zW zi - zW z)‖ ^ 2 +
      ξ * ‖zS zi - sPrev‖ ^ 2 ≤ C₃ * ‖sPrev - zS z‖ ^ 2 := by
  have hmain := main_energy_ineq hΩ_bdd hsplit hF hLb hLB hτ hz hzi
  have hmono {c : ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ} (u₁ u₂ : L2Space Ω)
      (hw : Integrable (fun x ↦ w x * (u₁ x - u₂ x) ^ 2) (DomainMeasure Ω))
      (hc : ∀ᵐ x ∂DomainMeasure Ω, c ≤ w x) :
      c * ‖u₁ - u₂‖ ^ 2 ≤ ∫ x, w x * (u₁ x - u₂ x) ^ 2 ∂DomainMeasure Ω := by
    rw [norm_sq_eq_integral_sq, ← integral_const_mul]
    refine integral_mono_ae ((integrable_l2_sq (u₁ - u₂)).const_mul c) hw ?_
    filter_upwards [hc, Lp.coeFn_sub u₁ u₂] with x hx hs
    rw [hs, Pi.sub_apply]; exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hint1 := hmono (zS zi) (zS z)
    (integrable_coeffG1_sq hsplit hLb hLB sPrev (zS z) (zS zi) (zS z)) hG1
  have hint2 := hmono (zS zi) sPrev
    (integrable_coeffG2_sq hsplit hLb hLB sPrev (zS z) (zS zi) sPrev) hG2
  have hint3 : (∫ x, coeffG3 b B L_b L_B τ L_F sPrev (zS z) x *
        (sPrev x - zS z x) ^ 2 ∂DomainMeasure Ω) ≤ C₃ * ‖sPrev - zS z‖ ^ 2 := by
    rw [norm_sq_eq_integral_sq, ← integral_const_mul]; refine integral_mono_ae
      ((integrable_comb_sq hsplit hLb hLB 0 1 (-(2 - τ * L_F)) sPrev (zS z) sPrev (zS z)).congr
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [coeffG3_apply, coeffG1_apply]; ring))
      ((integrable_l2_sq (sPrev - zS z)).const_mul C₃) ?_
    filter_upwards [hG3, Lp.coeFn_sub sPrev (zS z)] with x hx hs
    rw [hs, Pi.sub_apply]; exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  linarith

end EnergyInequality

/-! ### Section 3.1: Generic Convergence Criterion (Lemma 3.6) -/

section ConvergenceCriteria

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ω : EReal} {Φ b B : ℝ → ℝ}
  {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F τ L C ξ : ℝ} {f : HMinusOneSpace Ω}
  {uPrev : L2Space Ω} {z : ZSpace Ω} {zSeq : ℕ → ZSpace Ω}

private lemma tendsto_of_tendsto_comp_strictMono (hB : StrictMono B) {u : ℕ → ℝ} {r : ℝ}
    (h : Tendsto (fun m ↦ B (u m)) atTop (nhds (B r))) : Tendsto u atTop (nhds r) := by
  rw [Metric.tendsto_atTop] at h ⊢; intro η hη
  obtain ⟨M, hM⟩ := h (min (B r - B (r - η)) (B (r + η) - B r))
    (lt_min (sub_pos.mpr (hB (by linarith))) (sub_pos.mpr (hB (by linarith))))
  refine ⟨M, fun m hm ↦ ?_⟩; have hmδ := hM m hm; rw [Real.dist_eq, abs_lt] at hmδ ⊢
  exact ⟨by linarith [hB.lt_iff_lt.mp (show B (r - η) < B (u m) by
      linarith [min_le_left (B r - B (r - η)) (B (r + η) - B r)])],
    by linarith [hB.lt_iff_lt.mp (show B (u m) < B (r + η) by
      linarith [min_le_right (B r - B (r - η)) (B (r + η) - B r)])]⟩
private lemma abs_le_min_add_sq_div (y : ℝ) {R : ℝ} (hR : 0 < R) :
    |y| ≤ min |y| R + y ^ 2 / R := by
  rcases le_or_gt |y| R with h | h
  · rw [min_eq_left h]; linarith [div_nonneg (sq_nonneg y) hR.le]
  · rw [min_eq_right h.le]; have hid : R + y ^ 2 / R - |y| = (|y| * (|y| - R) + R ^ 2) / R := by
      rw [← sq_abs y]; field_simp; ring
    linarith [div_nonneg (add_nonneg (mul_pos (hR.trans h) (sub_pos.mpr h)).le (sq_nonneg R)) hR.le]
private lemma exists_strictMono_subseq_ge {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hnot : ¬ Tendsto a atTop (nhds 0)) :
    ∃ ε > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ε ≤ a (φ k) := by
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot; obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∀ N, ∃ n ≥ N, ε ≤ a n := fun N ↦
    let ⟨n, hn, hd⟩ := hfreq N; ⟨n, hn, by simpa [Real.dist_eq, abs_of_nonneg (ha n)] using hd⟩
  let φ : ℕ → ℕ := fun k ↦ Nat.recOn k (Classical.choose (hfreq' 0))
    (fun _ prev ↦ Classical.choose (hfreq' (prev + 1)))
  refine ⟨ε, hε, φ,
    strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hfreq' (φ k + 1))).1, ?_⟩
  rintro (_ | k); · exact (Classical.choose_spec (hfreq' 0)).2
  exact (Classical.choose_spec (hfreq' (φ k + 1))).2
private lemma tendsto_zero_of_sq_summable {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    {B₀ : ℝ} (hsum : ∀ k, ∑ i ∈ Finset.range k, g i ^ 2 ≤ B₀) : Tendsto g atTop (nhds 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum).tendsto_atTop_zero
  simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun i ↦ Real.sqrt_sq (hg i)
private lemma norm_h10_le_mul_norm_grad [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (w : H10Space Ω) :
    ‖w‖ ≤ Real.sqrt (domainDiam Ω ^ 2 + 1) * ‖h10Grad w‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_h10_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _)
    (norm_h10Value_le_domainDiam_mul_norm_h10Grad hΩ_bdd w) 2]
private lemma integrable_abs_l2 (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : L2Space Ω) : Integrable (fun x ↦ |u x|) (DomainMeasure Ω) :=
  (L1.integrable_coeFn (toL1 hΩ_bdd u)).norm.congr (by
    filter_upwards [coeFn_toL1 hΩ_bdd u] with x hx; rw [hx, Real.norm_eq_abs])

/-- Strong $L^2(\Omega)$ convergence of $B(s_i) \to B(s)$ for strictly increasing Lipschitz $B$
with $B(0) = 0$ and bounded $\|s_i - s\|_{L^2}$ implies $s_i \to s$ in $L^1(\Omega)$. -/
theorem tendsto_toL1_of_tendsto_liftL2Scalar_strictMono
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {K : ℝ≥0}
    (hB_lip : LipschitzWith K B) (hB0 : B 0 = 0) (hB_mono : StrictMono B)
    {sSeq : ℕ → L2Space Ω} {s : L2Space Ω}
    (hB_conv : Tendsto (fun i ↦ liftL2Scalar B (sSeq i)) atTop (nhds (liftL2Scalar B s)))
    {M₀ : ℝ} (hbdd : ∀ i, ‖sSeq i - s‖ ≤ M₀) :
    Tendsto (fun i ↦ ‖toL1 hΩ_bdd (sSeq i - s)‖) atTop (nhds 0) := by
  let _ : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd; by_contra hnot
  obtain ⟨ε, hε, φ, hφ_mono, hφ_ge⟩ := exists_strictMono_subseq_ge (fun _ ↦ norm_nonneg _) hnot
  obtain ⟨ψ, -, hae_B⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hB_conv.comp hφ_mono.tendsto_atTop)).exists_seq_tendsto_ae
  let idx : ℕ → ℕ := fun m ↦ φ (ψ m)
  have hae_s : ∀ᵐ x ∂DomainMeasure Ω,
      Tendsto (fun m ↦ |(sSeq (idx m) - s : L2Space Ω) x|) atTop (nhds 0) := by
    filter_upwards [hae_B,
      ae_all_iff.mpr fun m ↦ coeFn_liftL2Scalar_of_lipschitz_zero hB_lip hB0 (sSeq (idx m)),
      coeFn_liftL2Scalar_of_lipschitz_zero hB_lip hB0 s,
      ae_all_iff.mpr fun m ↦ Lp.coeFn_sub (sSeq (idx m)) s] with x hBx hseq hlim hsubx
    have hBx' := (hBx.congr' (Eventually.of_forall fun m ↦ hseq m)).trans (by rw [hlim])
    have hdiff : Tendsto (fun m ↦ |sSeq (idx m) x - s x|) atTop (nhds 0) := by
      simpa using ((tendsto_of_tendsto_comp_strictMono hB_mono hBx').sub_const (s x)).abs
    exact hdiff.congr fun m ↦ by rw [hsubx m, Pi.sub_apply]
  let R : ℝ := 2 * M₀ ^ 2 / ε + 1; have hR_pos : 0 < R := by positivity
  have hM₀_div : M₀ ^ 2 / R ≤ ε / 2 := by
    rw [div_le_div_iff₀ hR_pos zero_lt_two]
    have hR_mul : ε * R = 2 * M₀ ^ 2 + ε := by dsimp [R]; field_simp
    nlinarith
  let F_trunc : ℕ → _ → ℝ := fun m x ↦ min |(sSeq (idx m) - s : L2Space Ω) x| R
  have hF_meas : ∀ m, AEStronglyMeasurable (F_trunc m) (DomainMeasure Ω) := fun m ↦
    (continuous_abs.min continuous_const).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (sSeq (idx m) - s))
  have hF_bound : ∀ m, ∀ᵐ x ∂DomainMeasure Ω, ‖F_trunc m x‖ ≤ R := fun m ↦
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hR_pos.le)]; exact min_le_right _ _
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ ↦ R) hF_meas (integrable_const R)
    hF_bound <| by filter_upwards [hae_s] with x hx
                   simpa [F_trunc, min_eq_left hR_pos.le] using
                     hx.min (tendsto_const_nhds (x := R))
  simp only [integral_zero] at hDCT
  obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp hDCT) (ε / 2) (half_pos hε)
  have hlt := hm₀ m₀ le_rfl; rw [Real.dist_eq, sub_zero] at hlt; set gm := sSeq (idx m₀) - s
  have hint_trunc := (integrable_const R).mono' (hF_meas m₀) (hF_bound m₀)
  have hint_sq : Integrable (fun x ↦ (gm x) ^ 2 / R) (DomainMeasure Ω) := by
    simpa [div_eq_mul_inv] using (integrable_l2_sq gm).mul_const R⁻¹
  have hle_int : (∫ x, |gm x| ∂DomainMeasure Ω) ≤
      (∫ x, F_trunc m₀ x ∂DomainMeasure Ω) + ∫ x, (gm x) ^ 2 / R ∂DomainMeasure Ω := by
    rw [← integral_add hint_trunc hint_sq]
    exact integral_mono_ae (integrable_abs_l2 hΩ_bdd gm) (hint_trunc.add hint_sq)
      (Eventually.of_forall fun x ↦ abs_le_min_add_sq_div (gm x) hR_pos)
  have hsq_int : (∫ x, (gm x) ^ 2 / R ∂DomainMeasure Ω) ≤ M₀ ^ 2 / R := by
    simp_rw [div_eq_mul_inv]; rw [integral_mul_const, ← norm_sq_eq_integral_sq, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg gm) (hbdd (idx m₀)) 2) hR_pos.le
  have hge : ε ≤ ∫ x, |gm x| ∂DomainMeasure Ω := by
    rw [← norm_toL1_eq_integral_abs hΩ_bdd gm]; exact hφ_ge (ψ m₀)
  linarith [(le_abs_self (∫ x, F_trunc m₀ x ∂DomainMeasure Ω)).trans_lt hlt]

/-- Strong $L^2(\Omega)$ convergence of $B(s_i) \to B(s)$ for nonnegative $L^2(\Omega)$ functions
when $B$ is strictly increasing on $[0, \infty)$, Lipschitz, and $B(0) = 0$, with bounded
$\|s_i - s\|_{L^2}$, implies $s_i \to s$ in $L^1(\Omega)$. -/
theorem tendsto_toL1_of_tendsto_liftL2Scalar_strictMonoOn_nonneg
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {K : ℝ≥0}
    (hB_lip : LipschitzWith K B) (hB0 : B 0 = 0) (hB_mono : StrictMonoOn B (Ici 0))
    {sSeq : ℕ → L2Space Ω} {s : L2Space Ω}
    (hsSeq_nonneg : ∀ i, 0 ≤ᵐ[DomainMeasure Ω] sSeq i)
    (hs_nonneg : 0 ≤ᵐ[DomainMeasure Ω] s)
    (hB_conv : Tendsto (fun i ↦ liftL2Scalar B (sSeq i)) atTop (nhds (liftL2Scalar B s)))
    {M₀ : ℝ} (hbdd : ∀ i, ‖sSeq i - s‖ ≤ M₀) :
    Tendsto (fun i ↦ ‖toL1 hΩ_bdd (sSeq i - s)‖) atTop (nhds 0) := by
  let Bext : ℝ → ℝ := fun r ↦ if 0 ≤ r then B r else B 0 + r
  have hBext0 : Bext 0 = 0 := by simp [Bext, hB0]
  have hBext_mono : StrictMono Bext := by
    intro x y hxy
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · simpa [Bext, hx, hy] using hB_mono hx hy hxy
    · linarith
    · simp only [Bext, hx.not_ge, hy, ↓reduceIte]
      calc B 0 + x < B 0 := by linarith
        _ ≤ B y := by
          rcases eq_or_lt_of_le hy with rfl | hy_pos
          · exact le_rfl
          · exact (hB_mono le_rfl hy hy_pos).le
    · simp only [Bext, hx.not_ge, hy.not_ge, ↓reduceIte]; linarith
  have hBext_lip : LipschitzWith (max K 1) Bext := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hBext_eq (r : ℝ) : Bext r = B (max r 0) + min r 0 := by
      rcases le_or_gt 0 r with hr | hr
      · simp [Bext, hr]
      · simp [Bext, hr.not_ge, max_eq_right hr.le, min_eq_left hr.le]
    have hsplit_abs : |max x 0 - max y 0| + |min x 0 - min y 0| = |x - y| := by
      rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
      · simp [hx, hy]
      · rw [max_eq_left hx, max_eq_right hy, min_eq_right hx, min_eq_left hy, sub_zero, zero_sub,
          abs_neg, abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (by linarith)]; ring
      · rw [max_eq_right hx, max_eq_left hy, min_eq_left hx, min_eq_right hy, zero_sub, sub_zero,
          abs_neg, abs_of_nonneg hy, abs_of_nonpos hx, abs_of_nonpos (by linarith)]; ring
      · simp [hx, hy]
    rw [Real.dist_eq, Real.dist_eq, hBext_eq x, hBext_eq y,
      show B (max x 0) + min x 0 - (B (max y 0) + min y 0) =
        (B (max x 0) - B (max y 0)) + (min x 0 - min y 0) by ring]
    have hB_xy := hB_lip.dist_le_mul (max x 0) (max y 0)
    rw [Real.dist_eq, Real.dist_eq] at hB_xy
    have hK : (K : ℝ) ≤ ((max K 1 : ℝ≥0) : ℝ) := le_max_left _ _
    have h1 : (1 : ℝ) ≤ ((max K 1 : ℝ≥0) : ℝ) := le_max_right _ _
    calc |(B (max x 0) - B (max y 0)) + (min x 0 - min y 0)|
        ≤ |B (max x 0) - B (max y 0)| + |min x 0 - min y 0| := abs_add_le _ _
      _ ≤ (K : ℝ) * |max x 0 - max y 0| + 1 * |min x 0 - min y 0| := by linarith
      _ ≤ ((max K 1 : ℝ≥0) : ℝ) * (|max x 0 - max y 0| + |min x 0 - min y 0|) := by
          nlinarith [abs_nonneg (max x 0 - max y 0), abs_nonneg (min x 0 - min y 0)]
      _ = ((max K 1 : ℝ≥0) : ℝ) * |x - y| := by rw [hsplit_abs]
  have hExt_eq {u : L2Space Ω} (hu : 0 ≤ᵐ[DomainMeasure Ω] u) :
      liftL2Scalar Bext u = liftL2Scalar B u := by
    ext1
    filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero hBext_lip hBext0 u,
      coeFn_liftL2Scalar_of_lipschitz_zero hB_lip hB0 u, hu] with x h1 h2 hx
    change 0 ≤ u x at hx; rw [h1, h2]; simp [Bext, hx]
  have hBext_conv : Tendsto (fun i ↦ liftL2Scalar Bext (sSeq i)) atTop
      (nhds (liftL2Scalar Bext s)) := by
    rw [hExt_eq hs_nonneg]
    exact hB_conv.congr fun i ↦ (hExt_eq (hsSeq_nonneg i)).symm
  exact tendsto_toL1_of_tendsto_liftL2Scalar_strictMono hΩ_bdd hBext_lip hBext0 hBext_mono
    hBext_conv hbdd

private lemma norm_toL1_liftL2Scalar_sub_le
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hb_lip : LipschitzWith 1 b) (hb0 : b 0 = 0) (s₁ s₂ : L2Space Ω) :
    ‖toL1 hΩ_bdd (liftL2Scalar b s₁ - liftL2Scalar b s₂)‖ ≤ ‖toL1 hΩ_bdd (s₂ - s₁)‖ := by
  rw [norm_toL1_eq_integral_abs, norm_toL1_eq_integral_abs]
  refine integral_mono_ae (integrable_abs_l2 hΩ_bdd _) (integrable_abs_l2 hΩ_bdd _) ?_
  filter_upwards [Lp.coeFn_sub (liftL2Scalar b s₁) (liftL2Scalar b s₂),
    coeFn_liftL2Scalar_of_lipschitz_zero hb_lip hb0 s₁,
    coeFn_liftL2Scalar_of_lipschitz_zero hb_lip hb0 s₂, Lp.coeFn_sub s₂ s₁] with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, abs_sub_comm]
  simpa [Real.dist_eq] using hb_lip.dist_le_mul (s₂ x) (s₁ x)

/-- Auxiliary strict-monotonicity variant of Lemma 3.6 (`lemma:criteria`, `eq:conv-criteria`) for
general sign-changing data when `B` is globally strictly monotone. -/
theorem tendsto_of_convergence_criteria_of_strictMono [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) (hB_mono : StrictMono B)
    (hF : IsAdvectionFlux ω Φ b B F L_F) (hτ : 0 < τ)
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    {c_b c_B : ℕ → ℝ} {L_b L_B : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hLb : ∀ i, IsPosBoundedWeight Ω (c_b i) L (L_b i))
    (hLB : ∀ i, IsPosBoundedWeight Ω (c_B i) L (L_B i))
    (hzi : ∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i)) (L_b i) (L_B i) τ
      (zSeq (i + 1))) (hC : 0 < C) (hξ : 0 < ξ)
    (hG3 : ∀ i, ∀ᵐ x ∂DomainMeasure Ω,
      coeffG3 b B (L_b i) (L_B i) τ L_F (zS (zSeq i)) (zS z) x ≤ C)
    (hG1 : ∀ i, ∀ᵐ x ∂DomainMeasure Ω, C ≤ coeffG1 b B (L_b i) (L_B i) (zS (zSeq i)) (zS z) x)
    (hG2 : ∀ i, ∀ᵐ x ∂DomainMeasure Ω, ξ ≤ coeffG2 b B (L_b i) (L_B i) (zS (zSeq i)) (zS z) x) :
    Tendsto (fun i ↦ ‖toL1 hΩ_bdd (zS (zSeq i) - zS z)‖ +
        ‖toL1 hΩ_bdd (zU (zSeq i) - zU z)‖ + ‖zW (zSeq i) - zW z‖) atTop (nhds 0) := by
  let eSq i := ‖zS (zSeq i) - zS z‖ ^ 2; let dSq i := ‖zS (zSeq (i + 1)) - zS (zSeq i)‖ ^ 2
  let gSq i := ‖h10Grad (zW (zSeq (i + 1)) - zW z)‖ ^ 2
  have hstep : ∀ i, C * eSq (i + 1) + τ * gSq i + ξ * dSq i ≤ C * eSq i := fun i ↦
    energy_step_of_ae_bounds hΩ_bdd hsplit hF (hLb i) (hLB i) hτ hz (hzi i) (hG1 i) (hG2 i) (hG3 i)
  have htele : ∀ k, C * eSq k + ξ * (∑ i ∈ Finset.range k, dSq i) +
      τ * (∑ i ∈ Finset.range k, gSq i) ≤ C * eSq 0 := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith [hstep k]
  have hd_sum (k : ℕ) : 0 ≤ ∑ i ∈ Finset.range k, dSq i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg_sum (k : ℕ) : 0 ≤ ∑ i ∈ Finset.range k, gSq i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_bdd : ∀ k, ‖zS (zSeq k) - zS z‖ ≤ ‖zS (zSeq 0) - zS z‖ := fun k ↦
    le_of_sq_le_sq (le_of_mul_le_mul_left
      (by linarith [htele k, mul_nonneg hξ.le (hd_sum k), mul_nonneg hτ.le (hg_sum k)]) hC)
      (norm_nonneg _)
  have hdiff_tendsto : Tendsto (fun i ↦ ‖zS (zSeq (i + 1)) - zS (zSeq i)‖) atTop (nhds 0) :=
    tendsto_zero_of_sq_summable (fun _ ↦ norm_nonneg _) (B₀ := C * eSq 0 / ξ) fun k ↦ by
      rw [le_div_iff₀ hξ]; change (∑ i ∈ Finset.range k, dSq i) * ξ ≤ C * eSq 0
      linarith [htele k, mul_nonneg hC.le (sq_nonneg ‖zS (zSeq k) - zS z‖),
        mul_nonneg hτ.le (hg_sum k)]
  have hgrad_tendsto : Tendsto (fun i ↦ ‖h10Grad (zW (zSeq (i + 1)) - zW z)‖) atTop (nhds 0) :=
    tendsto_zero_of_sq_summable (fun _ ↦ norm_nonneg _) (B₀ := C * eSq 0 / τ) fun k ↦ by
      rw [le_div_iff₀ hτ]; change (∑ i ∈ Finset.range k, gSq i) * τ ≤ C * eSq 0
      linarith [htele k, mul_nonneg hC.le (sq_nonneg ‖zS (zSeq k) - zS z‖),
        mul_nonneg hξ.le (hd_sum k)]
  have hw_succ : Tendsto (fun i ↦ ‖zW (zSeq (i + 1)) - zW z‖) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [mul_zero] using hgrad_tendsto.const_mul (Real.sqrt (domainDiam Ω ^ 2 + 1)))
      (fun _ ↦ norm_nonneg _) fun i ↦ norm_h10_le_mul_norm_grad hΩ_bdd (zW (zSeq (i + 1)) - zW z)
  have hB_tendsto : Tendsto (fun i ↦ liftL2Scalar B (zS (zSeq i))) atTop
      (nhds (liftL2Scalar B (zS z))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using (hdiff_tendsto.const_mul L).add hw_succ)
      (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    rw [show liftL2Scalar B (zS (zSeq i)) - liftL2Scalar B (zS z) =
        -mulWeightL2 (L_B i) (zS (zSeq (i + 1)) - zS (zSeq i)) +
          h10Value (zW (zSeq (i + 1)) - zW z) by
      rw [h10Value_sub, ← (hzi i).zW_sub_eq, ← hz.zW_value_eq, neg_sub, sub_add_sub_cancel]]
    exact (norm_add_le _ _).trans (by
      rw [norm_neg]; exact add_le_add (norm_mulWeightL2_le (hLB i) _) (norm_h10Value_le _))
  have hs_l1 := tendsto_toL1_of_tendsto_liftL2Scalar_strictMono hΩ_bdd hsplit.lipschitzWith_B
    hsplit.B_zero hB_mono hB_tendsto hs_bdd
  have hu_succ : Tendsto (fun i ↦ ‖toL1 hΩ_bdd (zU (zSeq (i + 1)) - zU z)‖) atTop (nhds 0) := by
    let cMeas : ℝ := ((DomainMeasure Ω Set.univ).toReal) ^ (1 / 2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hdiff_tendsto.const_mul (cMeas * L)).add hs_l1)
      (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    rw [show zU (zSeq (i + 1)) - zU z = mulWeightL2 (L_b i) (zS (zSeq (i + 1)) - zS (zSeq i)) -
        (liftL2Scalar b (zS z) - liftL2Scalar b (zS (zSeq i))) by
      rw [← (hzi i).zU_sub_eq, hz.zU_eq, sub_sub_sub_cancel_right], toL1_sub]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_toL1_le_mul_norm hΩ_bdd _).trans ?_)
      (norm_toL1_liftL2Scalar_sub_le hΩ_bdd hsplit.lipschitzWith_b hsplit.b_zero _ _))
    exact (mul_le_mul_of_nonneg_left (norm_mulWeightL2_le (hLb i) _)
      (by positivity)).trans_eq (by ring)
  have hu := (tendsto_add_atTop_iff_nat (f := fun i ↦ ‖toL1 hΩ_bdd (zU (zSeq i) - zU z)‖) 1).mp
    hu_succ
  simpa using (hs_l1.add hu).add
    ((tendsto_add_atTop_iff_nat (f := fun i ↦ ‖zW (zSeq i) - zW z‖) 1).mp hw_succ)

private lemma lipschitzWith_max_zero : LipschitzWith 1 (fun r : ℝ ↦ max r 0) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa [Real.dist_eq] using abs_max_sub_max_le_abs a b 0

private lemma lipschitzWith_min_zero : LipschitzWith 1 (fun r : ℝ ↦ min r 0) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, sub_zero, abs_of_nonpos ha, abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_left hb, zero_sub, abs_neg, abs_of_nonpos hb,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _

private lemma norm_le_of_ae_abs_le {u v : L2Space Ω}
    (h : ∀ᵐ x ∂DomainMeasure Ω, |u x| ≤ |v x|) : ‖u‖ ≤ ‖v‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable u) ?_)
  filter_upwards [h] with x hx; simpa [Real.norm_eq_abs] using hx

private lemma tendsto_flux_of_tendsto_B
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) (hF : IsAdvectionFlux ω Φ b B F L_F)
    {sSeq : ℕ → L2Space Ω} {s : L2Space Ω} {M₀ : ℝ} (hs_bdd : ∀ i, ‖sSeq i - s‖ ≤ M₀)
    (hB_norm_zero : Tendsto (fun i ↦ ‖liftL2Scalar B (sSeq i) - liftL2Scalar B s‖)
      atTop (nhds 0)) :
    Tendsto (fun i ↦ ‖liftL2Vec (fun r ↦ F (b r)) (sSeq i) -
      liftL2Vec (fun r ↦ F (b r)) s‖) atTop (nhds 0) := by
  have : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  have hLipF := hF.lipschitzWith_comp_b hsplit
  have hsq_tendsto : Tendsto (fun i ↦ ‖liftL2Vec (fun r ↦ F (b r)) (sSeq i) -
      liftL2Vec (fun r ↦ F (b r)) s‖ ^ 2) atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
      (by simpa [mul_zero] using hB_norm_zero.const_mul (L_F * M₀))
    let db := liftL2Scalar b (sSeq i) - liftL2Scalar b s
    let dB := liftL2Scalar B (sSeq i) - liftL2Scalar B s
    let dF := liftL2Vec (fun r ↦ F (b r)) (sSeq i) - liftL2Vec (fun r ↦ F (b r)) s
    have hle_int : ‖dF‖ ^ 2 ≤ L_F * ⟪db, dB⟫_ℝ := by
      rw [norm_vec_sq_eq_integral_norm_sq, L2.inner_def, ← integral_const_mul]
      refine integral_mono_ae (integrable_l2Vec_norm_sq dF)
        ((L2.integrable_inner (𝕜 := ℝ) db dB).const_mul L_F) ?_
      filter_upwards [Lp.coeFn_sub (liftL2Vec (fun r ↦ F (b r)) (sSeq i))
          (liftL2Vec (fun r ↦ F (b r)) s),
        coeFn_liftL2Vec_of_lipschitz_bdd hΩ_bdd hLipF (sSeq i),
        coeFn_liftL2Vec_of_lipschitz_bdd hΩ_bdd hLipF s,
        Lp.coeFn_sub (liftL2Scalar b (sSeq i)) (liftL2Scalar b s),
        coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero (sSeq i),
        coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero s,
        Lp.coeFn_sub (liftL2Scalar B (sSeq i)) (liftL2Scalar B s),
        coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero (sSeq i),
        coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero s]
        with x hsubF hF1 hF2 hsubb hb1 hb2 hsubB hB1 hB2
      rw [show dF x = F (b (sSeq i x)) - F (b (s x)) by rw [hsubF, Pi.sub_apply, hF1, hF2],
        RCLike.inner_apply, conj_trivial,
        show dB x = B (sSeq i x) - B (s x) by rw [hsubB, Pi.sub_apply, hB1, hB2],
        show db x = b (sSeq i x) - b (s x) by rw [hsubb, Pi.sub_apply, hb1, hb2]]
      have hsign : |b (sSeq i x) - b (s x)| * |B (sSeq i x) - B (s x)| =
          (B (sSeq i x) - B (s x)) * (b (sSeq i x) - b (s x)) := by
        rcases le_or_gt (sSeq i x) (s x) with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr (hsplit.monotone_b h)),
            abs_of_nonpos (sub_nonpos.mpr (hsplit.monotone_B h))]; ring
        · rw [abs_of_nonneg (sub_nonneg.mpr (hsplit.monotone_b h.le)),
            abs_of_nonneg (sub_nonneg.mpr (hsplit.monotone_B h.le))]; ring
      exact (hF.norm_comp_b_sub_sq_le _ _).trans_eq (by rw [mul_assoc, hsign])
    have hdb_bdd : ‖db‖ ≤ M₀ :=
      (norm_liftL2Scalar_sub_le hsplit.lipschitzWith_b hsplit.b_zero _ _).trans
        (by simpa using hs_bdd i)
    have hcs : L_F * ⟪db, dB⟫_ℝ ≤ L_F * M₀ * ‖dB‖ := by
      have h1 := real_inner_le_norm db dB
      nlinarith [hF.L_F_pos, norm_nonneg dB, mul_le_mul_of_nonneg_right hdb_bdd (norm_nonneg dB)]
    exact hle_int.trans hcs
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto

private lemma tendsto_b_weak_of_convergence_data
    (hτ : 0 < τ) (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    {c_b : ℕ → ℝ} {L_b L_B : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hLb : ∀ i, IsPosBoundedWeight Ω (c_b i) L (L_b i))
    (hzi : ∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i)) (L_b i) (L_B i) τ
      (zSeq (i + 1)))
    (hdiff_tendsto : Tendsto (fun i ↦ ‖zS (zSeq (i + 1)) - zS (zSeq i)‖) atTop (nhds 0))
    (hgrad_tendsto : Tendsto (fun i ↦ ‖h10Grad (zW (zSeq (i + 1)) - zW z)‖) atTop (nhds 0))
    (hF_tendsto : Tendsto (fun i ↦ ‖liftL2Vec (fun r ↦ F (b r)) (zS (zSeq i)) -
      liftL2Vec (fun r ↦ F (b r)) (zS z)‖) atTop (nhds 0))
    (φ : H10Space Ω) :
    Tendsto (fun i ↦ ⟪liftL2Scalar b (zS (zSeq i)) - liftL2Scalar b (zS z), h10Value φ⟫_ℝ)
      atTop (nhds 0) := by
  have hU_succ_weak : Tendsto (fun i ↦ ⟪zU (zSeq (i + 1)) - zU z, h10Value φ⟫_ℝ)
      atTop (nhds 0) := by
    have hident (i : ℕ) : ⟪zU (zSeq (i + 1)) - zU z, h10Value φ⟫_ℝ =
        τ * (-⟪h10Grad (zW (zSeq (i + 1)) - zW z), h10Grad φ⟫_ℝ +
          ⟪liftL2Vec (fun r ↦ F (b r)) (zS (zSeq i)) - liftL2Vec (fun r ↦ F (b r)) (zS z),
            h10Grad φ⟫_ℝ) := by
      have e1 := ((isLinearizedWeakSolution_iff _ _ _ _ _ _ _ _ _ _).mp (hzi i)).1 φ
      have e2 := ((isTimeDiscreteWeakSolution_iff _ _ _ _ _ _ _).mp hz).1 φ
      have hs1 : ⟪(1 / τ : ℝ) • (zU (zSeq (i + 1)) - uPrev), h10Value φ⟫_ℝ -
          ⟪(1 / τ : ℝ) • (zU z - uPrev), h10Value φ⟫_ℝ =
          (1 / τ) * ⟪zU (zSeq (i + 1)) - zU z, h10Value φ⟫_ℝ := by
        rw [← inner_sub_left, ← smul_sub, sub_sub_sub_cancel_right, real_inner_smul_left]
      have hg1 : ⟪h10Grad (zW (zSeq (i + 1)) - zW z), h10Grad φ⟫_ℝ =
          ⟪h10Grad (zW (zSeq (i + 1))), h10Grad φ⟫_ℝ - ⟪h10Grad (zW z), h10Grad φ⟫_ℝ := by
        rw [h10Grad_sub, inner_sub_left]
      have hf1 : ⟪liftL2Vec (fun r ↦ F (b r)) (zS (zSeq i)) -
            liftL2Vec (fun r ↦ F (b r)) (zS z), h10Grad φ⟫_ℝ =
          ⟪liftL2Vec (fun r ↦ F (b r)) (zS (zSeq i)), h10Grad φ⟫_ℝ -
            ⟪liftL2Vec (fun r ↦ F (b r)) (zS z), h10Grad φ⟫_ℝ :=
        inner_sub_left _ _ _
      have h1 : (1 / τ) * ⟪zU (zSeq (i + 1)) - zU z, h10Value φ⟫_ℝ =
          -⟪h10Grad (zW (zSeq (i + 1)) - zW z), h10Grad φ⟫_ℝ +
            ⟪liftL2Vec (fun r ↦ F (b r)) (zS (zSeq i)) - liftL2Vec (fun r ↦ F (b r)) (zS z),
              h10Grad φ⟫_ℝ := by
        linarith [e1, e2, hs1, hg1, hf1]
      have h2 := congrArg (τ * ·) h1
      rw [← mul_assoc, mul_one_div_cancel hτ.ne', one_mul] at h2
      exact h2
    have hterm1 : Tendsto (fun i ↦ -⟪h10Grad (zW (zSeq (i + 1)) - zW z), h10Grad φ⟫_ℝ)
        atTop (nhds 0) := by
      have h0 : Tendsto (fun i ↦ ⟪h10Grad (zW (zSeq (i + 1)) - zW z), h10Grad φ⟫_ℝ)
          atTop (nhds 0) := by
        refine squeeze_zero_norm (fun i ↦ ?_)
          (by simpa only [zero_mul] using hgrad_tendsto.mul_const ‖h10Grad φ‖)
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      simpa only [neg_zero] using h0.neg
    have hterm2 : Tendsto (fun i ↦ ⟪liftL2Vec (fun r ↦ F (b r)) (zS (zSeq i)) -
        liftL2Vec (fun r ↦ F (b r)) (zS z), h10Grad φ⟫_ℝ) atTop (nhds 0) := by
      refine squeeze_zero_norm (fun i ↦ ?_)
        (by simpa [zero_mul] using hF_tendsto.mul_const ‖h10Grad φ‖)
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
    simpa [hident, mul_zero] using (hterm1.add hterm2).const_mul τ
  have hU_diff : Tendsto (fun i ↦
      ⟪zU (zSeq (i + 1)) - liftL2Scalar b (zS (zSeq i)), h10Value φ⟫_ℝ) atTop (nhds 0) := by
    refine squeeze_zero_norm (fun i ↦ ?_)
      (by simpa [zero_mul] using ((hdiff_tendsto.const_mul L).mul_const ‖h10Value φ‖))
    rw [Real.norm_eq_abs, (hzi i).zU_sub_eq]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mulWeightL2_le (hLb i) _) (norm_nonneg _))
  simpa only [sub_self] using (hU_succ_weak.sub hU_diff).congr fun i ↦ by
    rw [← inner_sub_left, sub_sub_sub_cancel_left, hz.zU_eq]

private lemma tendsto_sNeg_toL1_zero
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) {sSeq : ℕ → L2Space Ω} {s : L2Space Ω} {M₀ : ℝ}
    (hs_bdd : ∀ i, ‖sSeq i - s‖ ≤ M₀)
    (hsPos_l1 : Tendsto (fun i ↦
      ‖toL1 hΩ_bdd (liftL2Scalar (fun r ↦ max r 0) (sSeq i) - s)‖) atTop (nhds 0))
    (hBsNeg_zero : Tendsto (fun i ↦
      ‖liftL2Scalar B (liftL2Scalar (fun r ↦ min r 0) (sSeq i))‖) atTop (nhds 0))
    (hb_weak : ∀ φ : H10Space Ω,
      Tendsto (fun i ↦ ⟪liftL2Scalar b (sSeq i) - liftL2Scalar b s, h10Value φ⟫_ℝ)
        atTop (nhds 0)) :
    Tendsto (fun i ↦ ‖toL1 hΩ_bdd (liftL2Scalar (fun r ↦ min r 0) (sSeq i))‖) atTop (nhds 0) := by
  have : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  let sPos : ℕ → L2Space Ω := fun i ↦ liftL2Scalar (fun r ↦ max r 0) (sSeq i)
  let sNeg : ℕ → L2Space Ω := fun i ↦ liftL2Scalar (fun r ↦ min r 0) (sSeq i)
  have hsNeg_np (i : ℕ) : ∀ᵐ x ∂DomainMeasure Ω, sNeg i x ≤ 0 := by
    filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero lipschitzWith_min_zero (by simp)
      (sSeq i)] with x hx
    rw [hx]; exact min_le_right _ _
  have hb_int_zero : Tendsto (fun i ↦ ∫ x, (b (sSeq i x) - b (s x)) ∂DomainMeasure Ω)
      atTop (nhds 0) := by
    have hweak_one := tendsto_inner_of_norm_le_of_forall_h10Value
      (bSeq := fun i ↦ liftL2Scalar b (sSeq i) - liftL2Scalar b s)
      (fun i ↦ (norm_liftL2Scalar_sub_le hsplit.lipschitzWith_b hsplit.b_zero _ _).trans
        (by simpa using hs_bdd i))
      hb_weak (Lp.const 2 (DomainMeasure Ω) (1 : ℝ))
    refine hweak_one.congr fun i ↦ ?_
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (liftL2Scalar b (sSeq i)) (liftL2Scalar b s),
      coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero (sSeq i),
      coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero s,
      Lp.coeFn_const 2 (DomainMeasure Ω) (1 : ℝ)] with x hsub h1 h2 hc
    rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, h1, h2, hc,
      Function.const_apply, one_mul]
  have hbPos_int_zero : Tendsto (fun i ↦ ∫ x, (b (sPos i x) - b (s x)) ∂DomainMeasure Ω)
      atTop (nhds 0) := by
    have htoL1 : Tendsto (fun i ↦ ‖toL1 hΩ_bdd (liftL2Scalar b (sPos i) - liftL2Scalar b s)‖)
        atTop (nhds 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun i ↦ by
          refine (norm_toL1_liftL2Scalar_sub_le hΩ_bdd hsplit.lipschitzWith_b hsplit.b_zero
            (sPos i) s).trans_eq ?_
          rw [toL1_sub, norm_sub_rev, ← toL1_sub])
        hsPos_l1
    refine squeeze_zero_norm (fun i ↦ ?_) htoL1
    rw [Real.norm_eq_abs, norm_toL1_eq_integral_abs]
    refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae ?_))
    filter_upwards [Lp.coeFn_sub (liftL2Scalar b (sPos i)) (liftL2Scalar b s),
      coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero (sPos i),
      coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero s]
      with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have hbNeg_int_zero : Tendsto (fun i ↦ ∫ x, (-b (sNeg i x)) ∂DomainMeasure Ω)
      atTop (nhds 0) := by
    refine (hbPos_int_zero.sub hb_int_zero).congr' (Eventually.of_forall fun i ↦ ?_) |>.trans
      (by simp)
    have hint1 : Integrable (fun x ↦ b (sPos i x) - b (s x)) (DomainMeasure Ω) := by
      refine ((Lp.memLp (liftL2Scalar b (sPos i) - liftL2Scalar b s)).integrable
        one_le_two).congr ?_
      filter_upwards [Lp.coeFn_sub (liftL2Scalar b (sPos i)) (liftL2Scalar b s),
        coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero (sPos i),
        coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero s]
        with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    have hint2 : Integrable (fun x ↦ b (sSeq i x) - b (s x)) (DomainMeasure Ω) := by
      refine ((Lp.memLp (liftL2Scalar b (sSeq i) - liftL2Scalar b s)).integrable
        one_le_two).congr ?_
      filter_upwards [Lp.coeFn_sub (liftL2Scalar b (sSeq i)) (liftL2Scalar b s),
        coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero (sSeq i),
        coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero s]
        with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero lipschitzWith_max_zero (by simp) (sSeq i),
      coeFn_liftL2Scalar_of_lipschitz_zero lipschitzWith_min_zero (by simp) (sSeq i)]
      with x hp hn
    rw [hp, hn]
    rcases le_or_gt 0 (sSeq i x) with h | h
    · rw [max_eq_left h, min_eq_right h, hsplit.b_zero]; ring
    · rw [max_eq_right h.le, min_eq_left h.le, hsplit.b_zero]; ring
  have hBNeg_int_zero :
      Tendsto (fun i ↦ ∫ x, (-B (sNeg i x)) ∂DomainMeasure Ω) atTop (nhds 0) := by
    let cMeas : ℝ := ((DomainMeasure Ω Set.univ).toReal) ^ (1 / 2 : ℝ)
    refine squeeze_zero_norm (fun i ↦ ?_)
      (by simpa [mul_zero] using hBsNeg_zero.const_mul cMeas)
    rw [integral_neg, norm_neg]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ x, ‖B (sNeg i x)‖ ∂DomainMeasure Ω
        = ‖toL1 hΩ_bdd (liftL2Scalar B (sNeg i))‖ := by
          rw [norm_toL1_eq_integral_abs]
          exact integral_congr_ae ((coeFn_liftL2Scalar_of_lipschitz_zero
            hsplit.lipschitzWith_B hsplit.B_zero (sNeg i)).mono fun x hx ↦ by
              dsimp only; rw [Real.norm_eq_abs, hx])
      _ ≤ cMeas * ‖liftL2Scalar B (sNeg i)‖ := norm_toL1_le_mul_norm hΩ_bdd _
  have hnorm_bB := hbNeg_int_zero.add hBNeg_int_zero
  rw [add_zero] at hnorm_bB
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hnorm_bB
  rw [norm_toL1_eq_integral_abs]
  have hintb : Integrable (fun x ↦ -b (sNeg i x)) (DomainMeasure Ω) := by
    refine ((Lp.memLp (liftL2Scalar b (sNeg i))).integrable one_le_two).neg.congr ?_
    filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_b hsplit.b_zero
      (sNeg i)] with x hx
    rw [Pi.neg_apply, hx]
  have hintB : Integrable (fun x ↦ -B (sNeg i x)) (DomainMeasure Ω) := by
    refine ((Lp.memLp (liftL2Scalar B (sNeg i))).integrable one_le_two).neg.congr ?_
    filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero
      (sNeg i)] with x hx
    rw [Pi.neg_apply, hx]
  rw [← integral_add hintb hintB]
  refine integral_mono_ae (integrable_abs_l2 hΩ_bdd (sNeg i)) (hintb.add hintB) ?_
  filter_upwards [hsNeg_np i] with x hx_le
  rw [abs_of_nonpos hx_le]
  rcases eq_or_lt_of_le hx_le with h0' | hlt
  · simp [h0', hsplit.b_zero, hsplit.B_zero]
  · have hq := hsplit.one_le_diffQuot_b_add_diffQuot_B (sNeg i x) 0
    rw [diffQuot_of_ne b hlt.ne, diffQuot_of_ne B hlt.ne, hsplit.b_zero, hsplit.B_zero] at hq
    have hmul := mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ -sNeg i x)
    have hl : (b (sNeg i x) - 0) / (sNeg i x - 0) * -sNeg i x = -b (sNeg i x) := by
      field_simp [hlt.ne]; ring
    have hr : (B (sNeg i x) - 0) / (sNeg i x - 0) * -sNeg i x = -B (sNeg i x) := by
      field_simp [hlt.ne]; ring
    linarith [hq, hmul, hl, hr]

/-- **Sufficient condition for convergence of double-splitting schemes** (`lemma:criteria`,
`eq:conv-criteria`, `main.tex:810-820`), without assuming global strict monotonicity of $B$ on
$(-\infty, 0]$. -/
theorem tendsto_of_convergence_criteria [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΦ : IsDiffusionPhi ω Φ) (hsplit : IsSplittingPair ω Φ b B)
    (hF : IsAdvectionFlux ω Φ b B F L_F) (hτ : 0 < τ)
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hz_nonneg : 0 ≤ᵐ[DomainMeasure Ω] zS z)
    {c_b c_B : ℕ → ℝ} {L_b L_B : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hLb : ∀ i, IsPosBoundedWeight Ω (c_b i) L (L_b i))
    (hLB : ∀ i, IsPosBoundedWeight Ω (c_B i) L (L_B i))
    (hzi : ∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i)) (L_b i) (L_B i) τ
      (zSeq (i + 1))) (hC : 0 < C) (hξ : 0 < ξ)
    (hG3 : ∀ i, ∀ᵐ x ∂DomainMeasure Ω,
      coeffG3 b B (L_b i) (L_B i) τ L_F (zS (zSeq i)) (zS z) x ≤ C)
    (hG1 : ∀ i, ∀ᵐ x ∂DomainMeasure Ω, C ≤ coeffG1 b B (L_b i) (L_B i) (zS (zSeq i)) (zS z) x)
    (hG2 : ∀ i, ∀ᵐ x ∂DomainMeasure Ω, ξ ≤ coeffG2 b B (L_b i) (L_B i) (zS (zSeq i)) (zS z) x) :
    Tendsto (fun i ↦ ‖toL1 hΩ_bdd (zS (zSeq i) - zS z)‖ +
        ‖toL1 hΩ_bdd (zU (zSeq i) - zU z)‖ + ‖zW (zSeq i) - zW z‖) atTop (nhds 0) := by
  have : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  let eSq i := ‖zS (zSeq i) - zS z‖ ^ 2; let dSq i := ‖zS (zSeq (i + 1)) - zS (zSeq i)‖ ^ 2
  let gSq i := ‖h10Grad (zW (zSeq (i + 1)) - zW z)‖ ^ 2
  have hstep : ∀ i, C * eSq (i + 1) + τ * gSq i + ξ * dSq i ≤ C * eSq i := fun i ↦
    energy_step_of_ae_bounds hΩ_bdd hsplit hF (hLb i) (hLB i) hτ hz (hzi i) (hG1 i) (hG2 i) (hG3 i)
  have htele : ∀ k, C * eSq k + ξ * (∑ i ∈ Finset.range k, dSq i) +
      τ * (∑ i ∈ Finset.range k, gSq i) ≤ C * eSq 0 := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith [hstep k]
  have hd_sum (k : ℕ) : 0 ≤ ∑ i ∈ Finset.range k, dSq i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg_sum (k : ℕ) : 0 ≤ ∑ i ∈ Finset.range k, gSq i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_bdd : ∀ k, ‖zS (zSeq k) - zS z‖ ≤ ‖zS (zSeq 0) - zS z‖ := fun k ↦
    le_of_sq_le_sq (le_of_mul_le_mul_left
      (by linarith [htele k, mul_nonneg hξ.le (hd_sum k), mul_nonneg hτ.le (hg_sum k)]) hC)
      (norm_nonneg _)
  have hdiff_tendsto : Tendsto (fun i ↦ ‖zS (zSeq (i + 1)) - zS (zSeq i)‖) atTop (nhds 0) :=
    tendsto_zero_of_sq_summable (fun _ ↦ norm_nonneg _) (B₀ := C * eSq 0 / ξ) fun k ↦ by
      rw [le_div_iff₀ hξ]; change (∑ i ∈ Finset.range k, dSq i) * ξ ≤ C * eSq 0
      linarith [htele k, mul_nonneg hC.le (sq_nonneg ‖zS (zSeq k) - zS z‖),
        mul_nonneg hτ.le (hg_sum k)]
  have hgrad_tendsto : Tendsto (fun i ↦ ‖h10Grad (zW (zSeq (i + 1)) - zW z)‖) atTop (nhds 0) :=
    tendsto_zero_of_sq_summable (fun _ ↦ norm_nonneg _) (B₀ := C * eSq 0 / τ) fun k ↦ by
      rw [le_div_iff₀ hτ]; change (∑ i ∈ Finset.range k, gSq i) * τ ≤ C * eSq 0
      linarith [htele k, mul_nonneg hC.le (sq_nonneg ‖zS (zSeq k) - zS z‖),
        mul_nonneg hξ.le (hd_sum k)]
  have hw_succ : Tendsto (fun i ↦ ‖zW (zSeq (i + 1)) - zW z‖) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [mul_zero] using hgrad_tendsto.const_mul (Real.sqrt (domainDiam Ω ^ 2 + 1)))
      (fun _ ↦ norm_nonneg _) fun i ↦ norm_h10_le_mul_norm_grad hΩ_bdd (zW (zSeq (i + 1)) - zW z)
  have hB_tendsto : Tendsto (fun i ↦ liftL2Scalar B (zS (zSeq i))) atTop
      (nhds (liftL2Scalar B (zS z))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using (hdiff_tendsto.const_mul L).add hw_succ)
      (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    rw [show liftL2Scalar B (zS (zSeq i)) - liftL2Scalar B (zS z) =
        -mulWeightL2 (L_B i) (zS (zSeq (i + 1)) - zS (zSeq i)) +
          h10Value (zW (zSeq (i + 1)) - zW z) by
      rw [h10Value_sub, ← (hzi i).zW_sub_eq, ← hz.zW_value_eq, neg_sub, sub_add_sub_cancel]]
    exact (norm_add_le _ _).trans (by
      rw [norm_neg]; exact add_le_add (norm_mulWeightL2_le (hLB i) _) (norm_h10Value_le _))
  let sPos : ℕ → L2Space Ω := fun i ↦ liftL2Scalar (fun r ↦ max r 0) (zS (zSeq i))
  let sNeg : ℕ → L2Space Ω := fun i ↦ liftL2Scalar (fun r ↦ min r 0) (zS (zSeq i))
  have hs_split (i : ℕ) : zS (zSeq i) = sPos i + sNeg i := by
    ext1
    filter_upwards [Lp.coeFn_add (sPos i) (sNeg i),
      coeFn_liftL2Scalar_of_lipschitz_zero lipschitzWith_max_zero (by simp) (zS (zSeq i)),
      coeFn_liftL2Scalar_of_lipschitz_zero lipschitzWith_min_zero (by simp) (zS (zSeq i))]
      with x ha hp hn
    rw [ha, Pi.add_apply, hp, hn]; linarith [max_add_min (zS (zSeq i) x) (0 : ℝ)]
  have hsPos_nn (i : ℕ) : 0 ≤ᵐ[DomainMeasure Ω] sPos i := by
    filter_upwards [coeFn_liftL2Scalar_of_lipschitz_zero lipschitzWith_max_zero (by simp)
      (zS (zSeq i))] with x hx
    change 0 ≤ sPos i x; rw [hx]; exact le_max_right _ _
  have hsPos_bdd (i : ℕ) : ‖sPos i - zS z‖ ≤ ‖zS (zSeq 0) - zS z‖ := by
    refine (norm_le_of_ae_abs_le ?_).trans (hs_bdd i)
    filter_upwards [Lp.coeFn_sub (sPos i) (zS z), Lp.coeFn_sub (zS (zSeq i)) (zS z),
      coeFn_liftL2Scalar_of_lipschitz_zero lipschitzWith_max_zero (by simp) (zS (zSeq i)),
      hz_nonneg] with x hsub1 hsub2 hp hz0
    change 0 ≤ zS z x at hz0; rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hp]
    rcases le_or_gt 0 (zS (zSeq i) x) with hr | hr
    · rw [max_eq_left hr]
    · rw [max_eq_right hr.le, zero_sub, abs_neg, abs_of_nonneg hz0, abs_of_nonpos (by linarith)]
      linarith
  have hB_norm_zero : Tendsto (fun i ↦ ‖liftL2Scalar B (zS (zSeq i)) - liftL2Scalar B (zS z)‖)
      atTop (nhds 0) := tendsto_iff_norm_sub_tendsto_zero.mp hB_tendsto
  have hBsPos_tendsto : Tendsto (fun i ↦ liftL2Scalar B (sPos i)) atTop
      (nhds (liftL2Scalar B (zS z))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ norm_le_of_ae_abs_le ?_) hB_norm_zero
    filter_upwards [Lp.coeFn_sub (liftL2Scalar B (sPos i)) (liftL2Scalar B (zS z)),
      Lp.coeFn_sub (liftL2Scalar B (zS (zSeq i))) (liftL2Scalar B (zS z)),
      coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero (sPos i),
      coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero (zS (zSeq i)),
      coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero (zS z),
      coeFn_liftL2Scalar_of_lipschitz_zero lipschitzWith_max_zero (by simp) (zS (zSeq i)),
      hz_nonneg] with x h1 h2 hB1 hB2 hBz hp hz0
    change 0 ≤ zS z x at hz0; rw [h1, Pi.sub_apply, h2, Pi.sub_apply, hB1, hB2, hBz, hp]
    rcases le_or_gt 0 (zS (zSeq i) x) with hr | hr
    · rw [max_eq_left hr]
    · have hB_le : B (zS (zSeq i) x) ≤ B 0 := hsplit.monotone_B hr.le
      have hBz_ge : B 0 ≤ B (zS z x) := hsplit.monotone_B hz0
      rw [max_eq_right hr.le, abs_sub_comm, abs_sub_comm (B (zS (zSeq i) x)),
        abs_of_nonneg (sub_nonneg.mpr hBz_ge), abs_of_nonneg (sub_nonneg.mpr (hB_le.trans hBz_ge))]
      linarith
  have hsPos_l1 : Tendsto (fun i ↦ ‖toL1 hΩ_bdd (sPos i - zS z)‖) atTop (nhds 0) :=
    tendsto_toL1_of_tendsto_liftL2Scalar_strictMonoOn_nonneg hΩ_bdd hsplit.lipschitzWith_B
      hsplit.B_zero (hsplit.strictMonoOn_B_nonneg hΦ) hsPos_nn hz_nonneg hBsPos_tendsto hsPos_bdd
  have hBsNeg_zero : Tendsto (fun i ↦ ‖liftL2Scalar B (sNeg i)‖) atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ norm_le_of_ae_abs_le ?_) hB_norm_zero
    filter_upwards [Lp.coeFn_sub (liftL2Scalar B (zS (zSeq i))) (liftL2Scalar B (zS z)),
      coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero (sNeg i),
      coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero (zS (zSeq i)),
      coeFn_liftL2Scalar_of_lipschitz_zero hsplit.lipschitzWith_B hsplit.B_zero (zS z),
      coeFn_liftL2Scalar_of_lipschitz_zero lipschitzWith_min_zero (by simp) (zS (zSeq i)),
      hz_nonneg] with x h1 hBn hB2 hBz hn hz0
    change 0 ≤ zS z x at hz0; rw [h1, Pi.sub_apply, hBn, hB2, hBz, hn]
    rcases le_or_gt 0 (zS (zSeq i) x) with hr | hr
    · rw [min_eq_right hr, hsplit.B_zero, abs_zero]; exact abs_nonneg _
    · have hB_le : B (zS (zSeq i) x) ≤ B 0 := hsplit.monotone_B hr.le
      have hBz_ge : B 0 ≤ B (zS z x) := hsplit.monotone_B hz0
      rw [min_eq_left hr.le, abs_of_nonpos (hsplit.B_zero ▸ hB_le), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hB_le.trans hBz_ge))]
      linarith [hsplit.B_zero]
  have hF_tendsto := tendsto_flux_of_tendsto_B hΩ_bdd hsplit hF hs_bdd hB_norm_zero
  have hb_weak := tendsto_b_weak_of_convergence_data hτ hz hLb hzi
    hdiff_tendsto hgrad_tendsto hF_tendsto
  have hsNeg_l1 := tendsto_sNeg_toL1_zero hΩ_bdd hsplit hs_bdd hsPos_l1 hBsNeg_zero hb_weak
  have hs_l1 : Tendsto (fun i ↦ ‖toL1 hΩ_bdd (zS (zSeq i) - zS z)‖) atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (by simpa using hsPos_l1.add hsNeg_l1)
    have hadd : toL1 hΩ_bdd (sPos i - zS z + sNeg i) =
        toL1 hΩ_bdd (sPos i - zS z) + toL1 hΩ_bdd (sNeg i) := by
      ext1
      filter_upwards [coeFn_toL1 hΩ_bdd (sPos i - zS z + sNeg i),
        Lp.coeFn_add (sPos i - zS z) (sNeg i),
        Lp.coeFn_add (toL1 hΩ_bdd (sPos i - zS z)) (toL1 hΩ_bdd (sNeg i)),
        coeFn_toL1 hΩ_bdd (sPos i - zS z), coeFn_toL1 hΩ_bdd (sNeg i)] with x h1 h2 h3 h4 h5
      rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5]
    calc ‖toL1 hΩ_bdd (zS (zSeq i) - zS z)‖
        = ‖toL1 hΩ_bdd (sPos i - zS z) + toL1 hΩ_bdd (sNeg i)‖ := by
          rw [hs_split i, add_sub_right_comm, hadd]
      _ ≤ ‖toL1 hΩ_bdd (sPos i - zS z)‖ + ‖toL1 hΩ_bdd (sNeg i)‖ := norm_add_le _ _
  have hu_succ : Tendsto (fun i ↦ ‖toL1 hΩ_bdd (zU (zSeq (i + 1)) - zU z)‖) atTop (nhds 0) := by
    let cMeas : ℝ := ((DomainMeasure Ω Set.univ).toReal) ^ (1 / 2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hdiff_tendsto.const_mul (cMeas * L)).add hs_l1)
      (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    rw [show zU (zSeq (i + 1)) - zU z = mulWeightL2 (L_b i) (zS (zSeq (i + 1)) - zS (zSeq i)) -
        (liftL2Scalar b (zS z) - liftL2Scalar b (zS (zSeq i))) by
      rw [← (hzi i).zU_sub_eq, hz.zU_eq, sub_sub_sub_cancel_right], toL1_sub]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_toL1_le_mul_norm hΩ_bdd _).trans ?_)
      (norm_toL1_liftL2Scalar_sub_le hΩ_bdd hsplit.lipschitzWith_b hsplit.b_zero _ _))
    exact (mul_le_mul_of_nonneg_left (norm_mulWeightL2_le (hLb i) _)
      (by positivity)).trans_eq (by ring)
  have hu := (tendsto_add_atTop_iff_nat (f := fun i ↦ ‖toL1 hΩ_bdd (zU (zSeq i) - zU z)‖) 1).mp
    hu_succ
  simpa using (hs_l1.add hu).add
    ((tendsto_add_atTop_iff_nat (f := fun i ↦ ‖zW (zSeq i) - zW z‖) 1).mp hw_succ)

end ConvergenceCriteria

/-! ### Section 3.2: Convergence Proof for the L-Scheme (Theorem 3.1 & Remark 3.2) -/

section LScheme

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ω : EReal} {Φ b B : ℝ → ℝ}
  {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F τ ε ℓ_B : ℝ} {f : HMinusOneSpace Ω}
  {uPrev sPrev : L2Space Ω} {z zi : ZSpace Ω}

/-- Pointwise lower bound $G_1^i(x) \ge 1 + \epsilon$ for the L-scheme (`eq:G_LS`). -/
theorem lScheme_coeffG1_ge (hsplit : IsSplittingPair ω Φ b B) (hε : -1 ≤ ε)
    (s₁ s₂ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    1 + ε ≤ coeffG1 b B (lSchemeWeight ε) (lSchemeWeight ε) s₁ s₂ x := by
  rw [coeffG1_apply, lSchemeWeight_apply]
  nlinarith [hsplit.one_le_diffQuot_b_add_diffQuot_B (s₁ x) (s₂ x)]

/-- Pointwise lower bound $G_2^i(x) \ge 2\epsilon(1 + \epsilon)$ for the L-scheme (`eq:G_LS`). -/
theorem lScheme_coeffG2_ge (hsplit : IsSplittingPair ω Φ b B) (hε : -1 ≤ ε)
    (s₁ s₂ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    2 * ε * (1 + ε) ≤ coeffG2 b B (lSchemeWeight ε) (lSchemeWeight ε) s₁ s₂ x := by
  rw [coeffG2_apply, lSchemeWeight_apply]; nlinarith [(hsplit.diffQuot_b_mem_Icc (s₁ x) (s₂ x)).2,
    (hsplit.diffQuot_B_mem_Icc (s₁ x) (s₂ x)).2]

/-- Pointwise upper bound $G_3^i(x) \le 1 + \epsilon$ for the L-scheme (`eq:G3i_LS`). -/
theorem lScheme_coeffG3_le (hsplit : IsSplittingPair ω Φ b B) (hε0 : -1 ≤ ε)
    (hε : ε ≤ 1 - τ * L_F) (s₁ s₂ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coeffG3 b B (lSchemeWeight ε) (lSchemeWeight ε) τ L_F s₁ s₂ x ≤ 1 + ε := by
  rw [coeffG3_apply, lSchemeWeight_apply]
  set qb := diffQuot b (s₁ x) (s₂ x); set qB := diffQuot B (s₁ x) (s₂ x)
  have hqb := hsplit.diffQuot_b_mem_Icc (s₁ x) (s₂ x)
  have hqB := hsplit.diffQuot_B_mem_Icc (s₁ x) (s₂ x)
  rw [show qb * (1 + ε) + (1 + ε) * qB - (2 - τ * L_F) * qb * qB =
    (1 + ε) + (τ * L_F - (1 - ε)) * (qb * qB) - (1 + ε) * ((1 - qb) * (1 - qB)) by ring]
  nlinarith [mul_nonneg hqb.1 hqB.1,
    mul_nonneg (by linarith [hqb.2] : 0 ≤ 1 - qb) (by linarith [hqB.2] : 0 ≤ 1 - qB)]
private lemma isPosBoundedWeight_lSchemeWeight (h1ε : 0 < 1 + ε) :
    IsPosBoundedWeight Ω (1 + ε) (1 + ε) (lSchemeWeight ε) := by
  rw [show (lSchemeWeight ε : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ 1 + ε from
    funext (lSchemeWeight_apply ε)]; exact isPosBoundedWeight_const h1ε

/-- **Global convergence of the double-splitting L-scheme** (`theo:LS`, `eq:conv-LS`), without
assuming global strict monotonicity of $B$ on $(-\infty, 0]$. -/
theorem lScheme_convergence [NeZero d] (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΦ : IsDiffusionPhi ω Φ) (hsplit : IsSplittingPair ω Φ b B)
    (hF : IsAdvectionFlux ω Φ b B F L_F) (hτ : 0 < τ) (hε_pos : 0 < ε) (hε_lt : ε < 1 - τ * L_F)
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hz_nonneg : 0 ≤ᵐ[DomainMeasure Ω] zS z) {zSeq : ℕ → ZSpace Ω}
    (hzi : ∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i))
      (lSchemeWeight ε) (lSchemeWeight ε) τ (zSeq (i + 1))) :
    Tendsto (fun i ↦ ‖toL1 hΩ_bdd (zS (zSeq i) - zS z)‖ +
        ‖toL1 hΩ_bdd (zU (zSeq i) - zU z)‖ + ‖zW (zSeq i) - zW z‖) atTop (nhds 0) := by
  have h1ε : 0 < 1 + ε := by linarith
  have hw := isPosBoundedWeight_lSchemeWeight (Ω := Ω) h1ε
  exact tendsto_of_convergence_criteria hΩ_bdd hΦ hsplit hF hτ hz hz_nonneg
    (fun _ ↦ hw) (fun _ ↦ hw)
    hzi h1ε (by positivity : 0 < 2 * ε * (1 + ε))
    (fun _ ↦ Eventually.of_forall fun x ↦ lScheme_coeffG3_le hsplit (by linarith) hε_lt.le _ _ x)
    (fun _ ↦ Eventually.of_forall fun x ↦ lScheme_coeffG1_ge hsplit (by linarith) _ _ x)
    (fun _ ↦ Eventually.of_forall fun x ↦ lScheme_coeffG2_ge hsplit (by linarith) _ _ x)

/-- Contraction parameter $\theta = (2(2 h_\Omega^2 + L_F^{-1}))^{-1} > 0$ (`main.tex:912`). -/
noncomputable def lSchemeTheta (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L_F : ℝ) : ℝ :=
  (2 * (2 * domainDiam Ω ^ 2 + L_F⁻¹))⁻¹
theorem lSchemeTheta_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L_F : ℝ) :
    lSchemeTheta Ω L_F = (2 * (2 * domainDiam Ω ^ 2 + L_F⁻¹))⁻¹ := by unfold lSchemeTheta; rfl
theorem lSchemeTheta_pos (hLF : 0 < L_F) : 0 < lSchemeTheta Ω L_F := by
  rw [lSchemeTheta_def]; positivity

/-- Companion dissipation constant $\vartheta = \theta h_\Omega^2 > 0$ (`main.tex:912`). -/
noncomputable def lSchemeVartheta (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L_F : ℝ) : ℝ :=
  lSchemeTheta Ω L_F * domainDiam Ω ^ 2
theorem lSchemeVartheta_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (L_F : ℝ) :
    lSchemeVartheta Ω L_F = lSchemeTheta Ω L_F * domainDiam Ω ^ 2 := by unfold lSchemeVartheta; rfl
theorem lSchemeVartheta_pos [NeZero d] (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (hLF : 0 < L_F) :
    0 < lSchemeVartheta Ω L_F := by
  rw [lSchemeVartheta_def]; have hd := domainDiam_pos hΩ_bdd hΩ_ne
  have hθ := lSchemeTheta_pos (Ω := Ω) hLF; positivity

/-- Strictly positive contraction factor $1 - \tau \ell_B^2 \theta \in (0, 1)$ (`remark:LS`). -/
theorem lScheme_contraction_factor_mem_Ioo [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hLF : 0 < L_F) (hτ_pos : 0 < τ) (hτ_lt : τ < L_F⁻¹) (hℓ_pos : 0 < ℓ_B) (hℓ_le_one : ℓ_B ≤ 1) :
    1 - τ * ℓ_B ^ 2 * lSchemeTheta Ω L_F ∈ Ioo (0 : ℝ) 1 := by
  have hd := domainDiam_pos hΩ_bdd hΩ_ne; have hθ := lSchemeTheta_pos (Ω := Ω) hLF
  refine ⟨?_, by linarith [show 0 < τ * ℓ_B ^ 2 * lSchemeTheta Ω L_F by positivity]⟩
  rw [lSchemeTheta_def, ← div_eq_mul_inv]
  have : τ * ℓ_B ^ 2 / (2 * (2 * domainDiam Ω ^ 2 + L_F⁻¹)) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos hd, show ℓ_B ^ 2 ≤ 1 by nlinarith]
  linarith

private lemma lScheme_single_deg_bridge [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsplit : IsSplittingPair ω Φ b B) (hℓ_pos : 0 < ℓ_B) (hℓ_le : ∀ s, ℓ_B ≤ deriv B s)
    (hε_pos : 0 < ε) (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hzi : IsLinearizedWeakSolution b B F f uPrev sPrev (lSchemeWeight ε) (lSchemeWeight ε) τ zi) :
    (1 + ε) * ‖zS zi - zS z‖ ^ 2 - (1 + ε - ℓ_B) * ‖sPrev - zS z‖ ^ 2 ≤
      (domainDiam Ω ^ 2 / ℓ_B) * ‖h10Grad (zW zi - zW z)‖ ^ 2 := by
  have hw := isPosBoundedWeight_lSchemeWeight (Ω := Ω) (by linarith : 0 < 1 + ε)
  set es_i : L2Space Ω := zS zi - zS z; set es_prev : L2Space Ω := sPrev - zS z
  set ew_val : L2Space Ω := h10Value (zW zi - zW z)
  have hw_eq : ew_val = (liftL2Scalar B sPrev - liftL2Scalar B (zS z)) +
      mulWeightL2 (lSchemeWeight ε) (zS zi - sPrev) := by
    dsimp [ew_val]; rw [h10Value_sub, hz.zW_value_eq, ← hzi.zW_sub_eq, add_comm, sub_add_sub_cancel]
  have hi := (integrable_l2_sq es_i).const_mul (1 + ε)
  have hp := (integrable_l2_sq es_prev).const_mul (1 + ε - ℓ_B)
  have hbridge_int : (1 + ε) * ‖es_i‖ ^ 2 - (1 + ε - ℓ_B) * ‖es_prev‖ ^ 2 ≤
      (1 / ℓ_B) * ‖ew_val‖ ^ 2 := by
    rw [norm_sq_eq_integral_sq es_i, norm_sq_eq_integral_sq es_prev, norm_sq_eq_integral_sq ew_val,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub hi hp]
    refine integral_mono_ae (hi.sub hp) ((integrable_l2_sq ew_val).const_mul _) ?_
    filter_upwards [hw_eq ▸ coeFn_linearized_error_ae hsplit.lipschitzWith_B hsplit.B_zero hw
      sPrev (zS z) (zS zi), Lp.coeFn_sub (zS zi) (zS z), Lp.coeFn_sub sPrev (zS z)]
      with x hwx hsi hsp
    simp only [Pi.sub_apply] at hsi hsp ⊢; rw [hsi, hsp]
    set a := zS zi x - zS z x; set b0 := sPrev x - zS z x; set q := diffQuot B (sPrev x) (zS z x)
    have hq_mem := diffQuot_mem_Icc_of_deriv_mem_Icc hsplit.contDiff_B hℓ_le
      hsplit.deriv_B_le_one (sPrev x) (zS z x)
    have hwx_eq : ew_val x = q * b0 + (1 + ε) * (a - b0) := by
      rw [hwx, lSchemeWeight_apply, show zS zi x - sPrev x = a - b0 by ring]
    have hyoung2 : 2 * (ew_val x * a) ≤ (1 / ℓ_B) * (ew_val x) ^ 2 + ℓ_B * a ^ 2 := by
      linarith [mul_le_weighted_sq_half hℓ_pos (ew_val x) a,
        show 2 * (1 / (2 * ℓ_B) * (ew_val x) ^ 2 + ℓ_B / 2 * a ^ 2) =
          (1 / ℓ_B) * (ew_val x) ^ 2 + ℓ_B * a ^ 2 by ring]
    have hid : 2 * ((q * b0 + (1 + ε) * (a - b0)) * a) =
        (1 + ε + q) * a ^ 2 - (1 + ε - q) * b0 ^ 2 + (1 + ε - q) * (a - b0) ^ 2 := by ring
    rw [hwx_eq] at hyoung2 ⊢
    linarith [mul_nonneg (by linarith [hq_mem.2] : 0 ≤ 1 + ε - q) (sq_nonneg (a - b0)),
      mul_le_mul_of_nonneg_right hq_mem.1 (sq_nonneg a),
      mul_le_mul_of_nonneg_right (by linarith [hq_mem.1] : 1 + ε - q ≤ 1 + ε - ℓ_B) (sq_nonneg b0)]
  have hpoin_sq : ‖ew_val‖ ^ 2 ≤ domainDiam Ω ^ 2 * ‖h10Grad (zW zi - zW z)‖ ^ 2 := by
    simpa [ew_val, mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (norm_h10Value_le_domainDiam_mul_norm_h10Grad hΩ_bdd (zW zi - zW z)) 2
  exact hbridge_int.trans ((mul_le_mul_of_nonneg_left hpoin_sq (by positivity)).trans_eq (by ring))
private lemma lScheme_linear_real_bound {A G S P h : ℝ}
    (hG : 0 ≤ G) (hS : 0 ≤ S) (hP : 0 ≤ P) (hh : 0 < h) (hLF : 0 < L_F)
    (hτ_pos : 0 < τ) (hτ_lt : τ < L_F⁻¹) (hε_pos : 0 < ε) (hε_lt : ε < 1 - τ * L_F)
    (hℓ_pos : 0 < ℓ_B) (hℓ_le_one : ℓ_B ≤ 1)
    (hbase : (1 + ε) * A + τ * G + 2 * ε * (1 + ε) * S ≤ (1 + ε) * P)
    (hbridge : (1 + ε) * A - (1 + ε - ℓ_B) * P ≤ (h ^ 2 / ℓ_B) * G) :
    let θ := (2 * (2 * h ^ 2 + L_F⁻¹))⁻¹; let ϑ := θ * h ^ 2
    A + τ * ϑ * G + ε * ϑ * S ≤ (1 - τ * ℓ_B ^ 2 * θ) * P := by
  intro θ ϑ; let α : ℝ := τ * ℓ_B / (2 * h ^ 2); let D : ℝ := (1 + ε) * (1 + α)
  have hscaled := mul_le_mul_of_nonneg_left hbridge (by positivity : 0 ≤ α)
  rw [← mul_assoc, show α * (h ^ 2 / ℓ_B) = τ / 2 by dsimp [α]; field_simp [hh.ne', hℓ_pos.ne']]
    at hscaled
  have hcomb : D * A + (τ / 2) * G + 2 * ε * (1 + ε) * S ≤ (D - α * ℓ_B) * P := by
    dsimp [D]; nlinarith
  have ⟨hε1, hτℓ⟩ : ε < 1 ∧ τ * ℓ_B < L_F⁻¹ := ⟨by linarith [mul_pos hτ_pos hLF], by nlinarith⟩
  have h2ϑD_lt : 2 * ϑ * D < 1 := by
    rw [show 2 * ϑ * D = θ * ((1 + ε) * (2 * h ^ 2 + τ * ℓ_B)) by
      dsimp [ϑ, D, α]; field_simp [hh.ne']]
    have hlt : (1 + ε) * (2 * h ^ 2 + τ * ℓ_B) < 2 * (2 * h ^ 2 + L_F⁻¹) := by
      nlinarith [sq_pos_of_pos hh, inv_pos.mpr hLF]
    exact (mul_lt_mul_of_pos_left hlt (by dsimp [θ]; positivity)).trans_eq
      (inv_mul_cancel₀ (by positivity))
  have hgap : τ * ℓ_B ^ 2 * θ * D ≤ α * ℓ_B := by
    rw [show τ * ℓ_B ^ 2 * θ * D = (α * ℓ_B) * (2 * ϑ * D) by dsimp [α, ϑ]; field_simp [hh.ne']]
    exact (mul_le_mul_of_nonneg_left h2ϑD_lt.le (by positivity)).trans_eq (mul_one _)
  have hmul : D * (A + τ * ϑ * G + ε * ϑ * S) ≤ D * ((1 - τ * ℓ_B ^ 2 * θ) * P) := by
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : τ * ϑ * D ≤ τ / 2) hG,
      mul_le_mul_of_nonneg_right (by nlinarith : ε * ϑ * D ≤ 2 * ε * (1 + ε)) hS,
      mul_le_mul_of_nonneg_right (by linarith : D - α * ℓ_B ≤ D - τ * ℓ_B ^ 2 * θ * D) hP]
  exact le_of_mul_le_mul_left hmul (by positivity : 0 < D)

/-- Explicit single-step linear contraction inequality for the L-scheme (`eq:linear-conv-LS`). -/
theorem lScheme_linear_step_bound [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (hsplit : IsSplittingPair ω Φ b B)
    (hF : IsAdvectionFlux ω Φ b B F L_F) (hℓ_pos : 0 < ℓ_B) (hℓ_le : ∀ s, ℓ_B ≤ deriv B s)
    (hτ_pos : 0 < τ) (hτ_lt : τ < L_F⁻¹) (hε_pos : 0 < ε) (hε_lt : ε < 1 - τ * L_F)
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hzi : IsLinearizedWeakSolution b B F f uPrev sPrev (lSchemeWeight ε) (lSchemeWeight ε) τ zi) :
    ‖zS zi - zS z‖ ^ 2 + τ * lSchemeVartheta Ω L_F * ‖h10Grad (zW zi - zW z)‖ ^ 2 +
      ε * lSchemeVartheta Ω L_F * ‖zS zi - sPrev‖ ^ 2 ≤
      (1 - τ * ℓ_B ^ 2 * lSchemeTheta Ω L_F) * ‖sPrev - zS z‖ ^ 2 := by
  have hw := isPosBoundedWeight_lSchemeWeight (Ω := Ω) (by linarith : 0 < 1 + ε)
  have hbase := energy_step_of_ae_bounds hΩ_bdd hsplit hF hw hw hτ_pos hz hzi
    (Eventually.of_forall fun x ↦ lScheme_coeffG1_ge hsplit (by linarith) _ _ x)
    (Eventually.of_forall fun x ↦ lScheme_coeffG2_ge hsplit (by linarith) _ _ x)
    (Eventually.of_forall fun x ↦ lScheme_coeffG3_le hsplit (by linarith) hε_lt.le _ _ x)
  rw [lSchemeVartheta_def, lSchemeTheta_def]
  exact lScheme_linear_real_bound (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (domainDiam_pos hΩ_bdd hΩ_ne) hF.L_F_pos hτ_pos hτ_lt hε_pos hε_lt hℓ_pos
    ((hℓ_le 0).trans (hsplit.deriv_B_le_one 0)) hbase
    (lScheme_single_deg_bridge hΩ_bdd hsplit hℓ_pos hℓ_le hε_pos hz hzi)

/-- **Single-degenerate linear convergence of the L-scheme** (`theo:LS`, `eq:linear-conv-LS`). -/
theorem lScheme_linear_convergence [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (hLF : 0 < L_F) :
    ∃ θ > 0, ∃ ϑ > 0, ∀ {ω : EReal} {Φ b B : ℝ → ℝ}, IsSplittingPair ω Φ b B →
      ∀ {F : ℝ → EuclideanSpace ℝ (Fin d)}, IsAdvectionFlux ω Φ b B F L_F →
      ∀ {ℓ_B : ℝ}, 0 < ℓ_B → (∀ s, ℓ_B ≤ deriv B s) →
      ∀ {f : HMinusOneSpace Ω} {uPrev : L2Space Ω} {τ ε : ℝ},
        0 < τ → τ < L_F⁻¹ → 0 < ε → ε < 1 - τ * L_F →
      ∀ {z : ZSpace Ω}, IsTimeDiscreteWeakSolution b B F f uPrev τ z → ∀ {zSeq : ℕ → ZSpace Ω},
        (∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i)) (lSchemeWeight ε)
          (lSchemeWeight ε) τ (zSeq (i + 1))) → ∀ i : ℕ,
        ‖zS (zSeq (i + 1)) - zS z‖ ^ 2 + τ * ϑ * ‖h10Grad (zW (zSeq (i + 1)) - zW z)‖ ^ 2 +
          ε * ϑ * ‖zS (zSeq (i + 1)) - zS (zSeq i)‖ ^ 2 ≤
          (1 - τ * ℓ_B ^ 2 * θ) * ‖zS (zSeq i) - zS z‖ ^ 2 := by
  refine ⟨lSchemeTheta Ω L_F, lSchemeTheta_pos hLF, lSchemeVartheta Ω L_F,
    lSchemeVartheta_pos hΩ_bdd hΩ_ne hLF, ?_⟩
  intro ω Φ b B hsplit F hF ℓ_B hℓ_pos hℓ_le f uPrev τ ε hτ_pos hτ_lt hε_pos hε_lt z hz zSeq hzi i
  exact lScheme_linear_step_bound hΩ_bdd hΩ_ne hsplit hF hℓ_pos hℓ_le hτ_pos hτ_lt hε_pos hε_lt
    hz (hzi i)

/-- Infimum formulation $\ell_B := \inf B' > 0$ of the single-degenerate L-scheme step bound. -/
theorem lScheme_linear_step_bound_sInf [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (hsplit : IsSplittingPair ω Φ b B)
    (hF : IsAdvectionFlux ω Φ b B F L_F) (hℓ_pos : 0 < sInf (Set.range (deriv B)))
    (hτ_pos : 0 < τ) (hτ_lt : τ < L_F⁻¹) (hε_pos : 0 < ε) (hε_lt : ε < 1 - τ * L_F)
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z)
    (hzi : IsLinearizedWeakSolution b B F f uPrev sPrev (lSchemeWeight ε) (lSchemeWeight ε) τ zi) :
    ‖zS zi - zS z‖ ^ 2 + τ * lSchemeVartheta Ω L_F * ‖h10Grad (zW zi - zW z)‖ ^ 2 +
      ε * lSchemeVartheta Ω L_F * ‖zS zi - sPrev‖ ^ 2 ≤
      (1 - τ * (sInf (Set.range (deriv B))) ^ 2 * lSchemeTheta Ω L_F) * ‖sPrev - zS z‖ ^ 2 :=
  lScheme_linear_step_bound hΩ_bdd hΩ_ne hsplit hF hℓ_pos
    (fun s ↦ csInf_le ⟨0, forall_mem_range.mpr hsplit.deriv_B_nonneg⟩ (mem_range_self s))
    hτ_pos hτ_lt hε_pos hε_lt hz hzi

/-- **Iterated geometric contraction of the single-degenerate L-scheme** (`remark:LS`). -/
theorem lScheme_iterated_contraction [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (hsplit : IsSplittingPair ω Φ b B)
    (hF : IsAdvectionFlux ω Φ b B F L_F) (hℓ_pos : 0 < ℓ_B) (hℓ_le : ∀ s, ℓ_B ≤ deriv B s)
    (hτ_pos : 0 < τ) (hτ_lt : τ < L_F⁻¹) (hε_pos : 0 < ε) (hε_lt : ε < 1 - τ * L_F)
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z) {zSeq : ℕ → ZSpace Ω}
    (hzi : ∀ i, IsLinearizedWeakSolution b B F f uPrev (zS (zSeq i))
      (lSchemeWeight ε) (lSchemeWeight ε) τ (zSeq (i + 1))) :
    let α := Real.sqrt (1 - τ * ℓ_B ^ 2 * lSchemeTheta Ω L_F)
    α ∈ Ioo (0 : ℝ) 1 ∧ ∀ i : ℕ, ‖zS (zSeq i) - zS z‖ ≤ α ^ i * ‖zS (zSeq 0) - zS z‖ := by
  have hmem := lScheme_contraction_factor_mem_Ioo hΩ_bdd hΩ_ne hF.L_F_pos hτ_pos hτ_lt
    hℓ_pos ((hℓ_le 0).trans (hsplit.deriv_B_le_one 0))
  let q := 1 - τ * ℓ_B ^ 2 * lSchemeTheta Ω L_F; let α := Real.sqrt q
  refine ⟨⟨Real.sqrt_pos.mpr hmem.1, by simpa using Real.sqrt_lt_sqrt hmem.1.le hmem.2⟩, fun i ↦ ?_⟩
  have hϑ_pos := lSchemeVartheta_pos hΩ_bdd hΩ_ne hF.L_F_pos
  have hsq_ind : ‖zS (zSeq i) - zS z‖ ^ 2 ≤ q ^ i * ‖zS (zSeq 0) - zS z‖ ^ 2 := by
    induction i with | zero => simp | succ i ih =>
      have hstep := lScheme_linear_step_bound hΩ_bdd hΩ_ne hsplit hF hℓ_pos hℓ_le
        hτ_pos hτ_lt hε_pos hε_lt hz (hzi i)
      have hdrop : ‖zS (zSeq (i + 1)) - zS z‖ ^ 2 ≤ q * ‖zS (zSeq i) - zS z‖ ^ 2 := by
        dsimp [q]; linarith [
          show 0 ≤ τ * lSchemeVartheta Ω L_F * ‖h10Grad (zW (zSeq (i + 1)) - zW z)‖ ^ 2 by
            positivity,
          show 0 ≤ ε * lSchemeVartheta Ω L_F * ‖zS (zSeq (i + 1)) - zS (zSeq i)‖ ^ 2 by positivity]
      exact hdrop.trans ((mul_le_mul_of_nonneg_left ih hmem.1.le).trans_eq (by ring))
  rw [show q ^ i * ‖zS (zSeq 0) - zS z‖ ^ 2 = (α ^ i * ‖zS (zSeq 0) - zS z‖) ^ 2 by
    rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul, Real.sq_sqrt hmem.1.le]] at hsq_ind
  exact le_of_sq_le_sq hsq_ind (by positivity)

end LScheme

end Papers.arxiv_2508_07420
