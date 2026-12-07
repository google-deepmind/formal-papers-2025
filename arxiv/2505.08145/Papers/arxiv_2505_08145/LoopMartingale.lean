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

public import PaperLib.Optimization.Compression.LayerSmooth
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_08145.MomentL2

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Finite-Product Independence and Sequential-Loop Martingale Bounds

This module provides reusable finite-product variance factorization identities, measure-preserving
integral transport helpers, sequential-loop telescoping decompositions, martingale-difference
orthogonality, and Young-split conditional variance bounds along `loopIntermediate` for
`arXiv:2505.08145v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.integral_pi_norm_sum_smul_sub_mean_sq_eq`,
  `integral_prod_pi_norm_sum_smul_sub_mean_sq_eq`: variance factorization for finite-product
  weighted sums of independent centered `L^2` variables.
* `Papers.arxiv_2505_08145.loopIntermediate_sub_eq_sum_stepFn`, `mp_integral_comp`,
  `mp_integral_comp_eq`: sequential-loop increment telescoping and measure-preserving integral
  pushforward identities.
* `Papers.arxiv_2505_08145.integral_prod_inner_loopIntermediate_sub_eq`,
  `integral_prod_norm_loopIntermediate_sub_mean_sq_le`: conditional-mean inner-product identity
  and martingale-difference Young-split conditional variance inequality along `loopIntermediate`.

## Source correspondence

* Appendix A (`Proof of Theorem 1`, `QMLHFL_Revised2.tex:941–982`): product-space variance
  factorization and martingale-difference decomposition across multi-step loops.

## Formalization notes

* Replaces invalid direct multi-step variance additivity (`appendixA_step_a_counterexample`) with
  the Young-split martingale inequality `integral_prod_norm_loopIntermediate_sub_mean_sq_le`.
-/

public section

namespace Papers.arxiv_2505_08145

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace

universe u v

/-! ### Finite-Product Independence and Sequential-Loop Martingale Helpers -/

section LoopMartingale

/-- Variance of a weighted finite sum of independent centered `L^2(ν)` random vectors on `ν^ι`
equals the weighted sum of coordinate variances. -/
theorem integral_pi_norm_sum_smul_sub_mean_sq_eq {R ι E : Type*} [MeasurableSpace R]
    [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ν : Measure R} [IsProbabilityMeasure ν] (S : Finset ι) (wt : ι → ℝ) {g : ι → R → E}
    (hg : ∀ i ∈ S, MemLp (g i) 2 ν) :
    ∫ ξ : ι → R, ‖∑ i ∈ S, wt i • (g i (ξ i) - ∫ r, g i r ∂ν)‖ ^ 2 ∂(Measure.pi fun _ : ι ↦ ν) =
      ∑ i ∈ S, wt i ^ 2 * ∫ r, ‖g i r - ∫ r', g i r' ∂ν‖ ^ 2 ∂ν := by
  let P_pi : Measure (ι → R) := Measure.pi fun _ : ι ↦ ν
  let c : ι → E := fun i ↦ ∫ r, g i r ∂ν
  have hmem : ∀ i ∈ S, MemLp (fun ξ : ι → R ↦ g i (ξ i) - c i) 2 P_pi := fun i hi ↦
    ((hg i hi).sub (memLp_const (c i))).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ ν) i)
  have hint : ∀ i ∈ S, ∀ j ∈ S,
      Integrable (fun ξ : ι → R ↦ (wt i * wt j) * ⟪g i (ξ i) - c i, g j (ξ j) - c j⟫_ℝ) P_pi :=
    fun i hi j hj ↦ (integrable_inner_two (hmem i hi) (hmem j hj)).const_mul (wt i * wt j)
  have hzero : ∀ i ∈ S, ∫ ξ : ι → R, (g i (ξ i) - c i) ∂P_pi = 0 := fun i hi ↦ by
    rw [integral_comp_eval (X := fun _ : ι ↦ R) (f := fun r ↦ g i r - c i)
      ((hg i hi).sub (memLp_const (c i))).aestronglyMeasurable,
      integral_sub ((hg i hi).integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hnorm : ∀ ξ : ι → R, ‖∑ i ∈ S, wt i • (g i (ξ i) - c i)‖ ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, (wt i * wt j) * ⟪g i (ξ i) - c i, g j (ξ j) - c j⟫_ℝ := fun ξ ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, mul_assoc]
  change ∫ ξ : ι → R, ‖∑ i ∈ S, wt i • (g i (ξ i) - c i)‖ ^ 2 ∂P_pi = _
  simp_rw [hnorm]
  rw [integral_finsetSum S fun i hi ↦ integrable_finsetSum S fun j hj ↦ hint i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum S fun j hj ↦ hint i hi j hj, Finset.sum_eq_single_of_mem i hi]
  · rw [integral_const_mul, ← sq]; simp_rw [real_inner_self_eq_norm_sq]; congr 1
    exact integral_comp_eval (X := fun _ : ι ↦ R) (f := fun r ↦ ‖g i r - c i‖ ^ 2)
      (((hg i hi).sub (memLp_const (c i))).aestronglyMeasurable.norm.pow 2)
  · intro j hj hji
    rw [integral_const_mul]
    have hind : (fun ξ : ι → R ↦ ξ i) ⟂ᵢ[P_pi] (fun ξ ↦ ξ j) :=
      (iIndepFun_pi (μ := fun _ : ι ↦ ν) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).indepFun
        hji.symm
    have hmap : ∀ k ∈ S, Integrable (fun r ↦ g k r - c k) (P_pi.map (Function.eval k)) :=
      fun k hk ↦ by
        rw [(measurePreserving_eval (fun _ : ι ↦ ν) k).map_eq]
        exact ((hg k hk).sub (memLp_const (c k))).integrable one_le_two
    have hb := hind.integral_bilin_comp_comp (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable (hmap i hi) (hmap j hj)
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
    simp only [innerSL_apply_apply ℝ] at hb
    rw [hb, hzero i hi, hzero j hj, inner_zero_left, mul_zero]

/-- Conditional variance factorization on `P₀ ⊗ ν^ι` for a finite weighted sum of independent
centered `L^2` fields. -/
theorem integral_prod_pi_norm_sum_smul_sub_mean_sq_eq {Ω₀ R ι E : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace R] [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {P₀ : Measure Ω₀} {ν : Measure R}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure ν] (S : Finset ι) (wt : ι → ℝ)
    {f : ι → Ω₀ × R → E} (hf : ∀ i ∈ S, MemLp (f i) 2 (P₀.prod ν)) :
    ∫ p : Ω₀ × (ι → R),
        ‖∑ i ∈ S, wt i • (f i (p.1, p.2 i) - ∫ r, f i (p.1, r) ∂ν)‖ ^ 2
      ∂(P₀.prod (Measure.pi fun _ : ι ↦ ν)) =
      ∑ i ∈ S, wt i ^ 2 * ∫ q : Ω₀ × R, ‖f i q - ∫ r, f i (q.1, r) ∂ν‖ ^ 2 ∂(P₀.prod ν) := by
  let P_pi : Measure (ι → R) := Measure.pi fun _ : ι ↦ ν
  let m : ι → Ω₀ → E := fun i ω₀ ↦ ∫ r, f i (ω₀, r) ∂ν
  have hsum_mem : MemLp (fun p : Ω₀ × (ι → R) ↦
      ∑ i ∈ S, wt i • (f i (p.1, p.2 i) - m i p.1)) 2 (P₀.prod P_pi) :=
    memLp_finsetSum S fun i hi ↦ (((hf i hi).comp_measurePreserving
      (mp_prod_pi_eval P₀ (fun _ : ι ↦ ν) i)).sub ((memLp_cond_mean (hf i hi)).comp_fst
        P_pi)).const_smul (wt i)
  rw [integral_prod _
    ((memLp_two_iff_integrable_sq_norm hsum_mem.aestronglyMeasurable).mp hsum_mem)]
  have hae : ∀ᵐ ω₀ ∂P₀, ∀ i ∈ S, MemLp (fun r ↦ f i (ω₀, r)) 2 ν :=
    (ae_ball_iff S.countable_toSet).mpr fun i hi ↦ memLp_prod_right_ae (hf i hi)
  have hcongr : ∫ ω₀, (∫ ξ : ι → R,
        ‖∑ i ∈ S, wt i • (f i (ω₀, ξ i) - m i ω₀)‖ ^ 2 ∂P_pi) ∂P₀ =
      ∫ ω₀, (∑ i ∈ S, wt i ^ 2 * ∫ r, ‖f i (ω₀, r) - m i ω₀‖ ^ 2 ∂ν) ∂P₀ :=
    integral_congr_ae (hae.mono fun ω₀ hω₀ ↦
      integral_pi_norm_sum_smul_sub_mean_sq_eq S wt hω₀)
  rw [hcongr]
  have hint_i : ∀ i ∈ S, Integrable (fun q : Ω₀ × R ↦ ‖f i q - m i q.1‖ ^ 2) (P₀.prod ν) :=
    fun i hi ↦ by
      have hsub := (hf i hi).sub ((memLp_cond_mean (hf i hi)).comp_fst ν)
      exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  rw [integral_finsetSum S (f := fun i ω₀ ↦ wt i ^ 2 * ∫ r, ‖f i (ω₀, r) - m i ω₀‖ ^ 2 ∂ν)
    fun i hi ↦ (hint_i i hi).integral_prod_left.const_mul (wt i ^ 2)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_const_mul, ← integral_prod _ (hint_i i hi)]

/-- Telescoping increment decomposition `loopIntermediate stepFn m hm ω x₀ - x₀` for any transition
function `stepFn`. -/
theorem loopIntermediate_sub_eq_sum_stepFn {R : Type u} {E : Type*} [AddCommGroup E]
    (stepFn : R → E → E) {M : ℕ} (m : ℕ) (hm : m ≤ M) (ω : LoopSample R M) (x₀ : E) :
    loopIntermediate stepFn m hm ω x₀ - x₀ =
      ∑ s : Fin m,
        (stepFn (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm) ω)
            (loopIntermediate stepFn s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) ω x₀) -
          loopIntermediate stepFn s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) ω x₀) := by
  have heq : (fun r state ↦ state + (stepFn r state - state)) = stepFn := by
    funext r state; exact add_sub_cancel state (stepFn r state)
  simpa only [heq] using
    loopIntermediate_sub_eq_sum (fun r state ↦ stepFn r state - state) m hm ω x₀

/-- Bochner integral transport along a measure-preserving map `f : α → β`. -/
theorem mp_integral_comp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hmp : MeasurePreserving f μ ν) {g : β → E} (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hmp.map_eq] at hg ⊢; exact (integral_map hmp.measurable.aemeasurable hg).symm

/-- Bochner integral transport along `f` with pointwise congruence `h a = g (f a)`. -/
theorem mp_integral_comp_eq {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hmp : MeasurePreserving f μ ν) {g : β → E} {h : α → E}
    (hg : AEStronglyMeasurable g ν) (hfg : ∀ a, h a = g (f a)) :
    ∫ a, h a ∂μ = ∫ b, g b ∂ν := by
  simp_rw [hfg]; exact mp_integral_comp hmp hg

/-- Exact inner-product identity along `loopIntermediate` when each step increment has conditional
drift `drift y`. -/
theorem integral_prod_inner_loopIntermediate_sub_eq {d : ℕ} {R : Type u} [MeasurableSpace R]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (stepFn : R → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (drift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hstep : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
      [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)},
      MemLp y 2 P₁ → MemLp (fun q : Ω₁ × R ↦ stepFn q.2 (y q.1)) 2 (P₁.prod ν))
    (hdrift : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
      [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)},
      MemLp y 2 P₁ → MemLp (fun ω₁ ↦ drift (y ω₁)) 2 P₁)
    (horth : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
      [IsProbabilityMeasure P₁] {w y : Ω₁ → EuclideanSpace ℝ (Fin d)},
      MemLp w 2 P₁ → MemLp y 2 P₁ →
      ∫ q : Ω₁ × R, ⟪w q.1, (stepFn q.2 (y q.1) - y q.1) - drift (y q.1)⟫_ℝ ∂(P₁.prod ν) = 0)
    {M : ℕ} (m : ℕ) (hm : m ≤ M) {Ω₀ : Type (max u v)} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {x z : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hx : MemLp x 2 P₀) (hz : MemLp z 2 P₀) :
    ∫ p : Ω₀ × LoopSample R M,
        ⟪z p.1, loopIntermediate stepFn m hm p.2 (x p.1) - x p.1⟫_ℝ
      ∂(P₀.prod (loopSampleMeasure ν M)) =
      ∑ s : Fin m, ∫ p : Ω₀ × LoopSample R M,
        ⟪z p.1, drift (loopIntermediate stepFn s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
          p.2 (x p.1))⟫_ℝ ∂(P₀.prod (loopSampleMeasure ν M)) := by
  let P := P₀.prod (loopSampleMeasure ν M)
  let y (s : Fin m) (p : Ω₀ × LoopSample R M) :=
    loopIntermediate stepFn s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1)
  let e (s : Fin m) (p : Ω₀ × LoopSample R M) :=
    (stepFn (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm) p.2) (y s p) - y s p) - drift (y s p)
  have hy_mem : ∀ s : Fin m, MemLp (y s) 2 P := fun s ↦
    memLp_prod_loopIntermediate ν stepFn hstep s.val _ P₀ hx
  have hprev : ∀ s : Fin m, MemLp (fun q : Ω₀ × LoopSample R s.val ↦
      runLoopSteps stepFn s.val q.2 (x q.1)) 2 (P₀.prod (loopSampleMeasure ν s.val)) := fun s ↦ by
    simpa only [loopIntermediate_top] using
      memLp_prod_loopIntermediate ν stepFn hstep s.val le_rfl P₀ hx
  have he_mem : ∀ s : Fin m, MemLp (e s) 2 P := fun s ↦
    (((hstep _ (hprev s)).comp_measurePreserving
      (mp_prod_prefix_stepAt P₀ ν (lt_of_lt_of_le s.isLt hm))).sub (hy_mem s)).sub
        (hdrift P (hy_mem s))
  have hdecomp : ∀ p : Ω₀ × LoopSample R M,
      ⟪z p.1, loopIntermediate stepFn m hm p.2 (x p.1) - x p.1⟫_ℝ =
        ∑ s : Fin m, (⟪z p.1, drift (y s p)⟫_ℝ + ⟪z p.1, e s p⟫_ℝ) := fun p ↦ by
    rw [loopIntermediate_sub_eq_sum_stepFn, inner_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← inner_add_right]; congr 1; dsimp only [e]; abel
  simp_rw [hdecomp]
  rw [integral_finsetSum Finset.univ (f := fun s p ↦ ⟪z p.1, drift (y s p)⟫_ℝ + ⟪z p.1, e s p⟫_ℝ)
    fun s _ ↦ (integrable_inner_two (hz.comp_fst _) (hdrift P (hy_mem s))).add
      (integrable_inner_two (hz.comp_fst _) (he_mem s))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_add (integrable_inner_two (hz.comp_fst _) (hdrift P (hy_mem s)))
    (integrable_inner_two (hz.comp_fst _) (he_mem s))]
  have hmp := mp_prod_prefix_stepAt P₀ ν (lt_of_lt_of_le s.isLt hm)
  have hint_q : Integrable (fun q : (Ω₀ × LoopSample R s.val) × R ↦
      ⟪z q.1.1, (stepFn q.2 (runLoopSteps stepFn s.val q.1.2 (x q.1.1)) -
        runLoopSteps stepFn s.val q.1.2 (x q.1.1)) -
        drift (runLoopSteps stepFn s.val q.1.2 (x q.1.1))⟫_ℝ)
      ((P₀.prod (loopSampleMeasure ν s.val)).prod ν) :=
    integrable_inner_two ((hz.comp_fst (loopSampleMeasure ν s.val)).comp_fst ν)
      (((hstep _ (hprev s)).sub ((hprev s).comp_fst ν)).sub ((hdrift _ (hprev s)).comp_fst ν))
  have hcomp : ∫ p, ⟪z p.1, e s p⟫_ℝ ∂P = ∫ q : (Ω₀ × LoopSample R s.val) × R,
      ⟪z q.1.1, (stepFn q.2 (runLoopSteps stepFn s.val q.1.2 (x q.1.1)) -
        runLoopSteps stepFn s.val q.1.2 (x q.1.1)) -
        drift (runLoopSteps stepFn s.val q.1.2 (x q.1.1))⟫_ℝ
      ∂((P₀.prod (loopSampleMeasure ν s.val)).prod ν) :=
    mp_integral_comp_eq hmp hint_q.aestronglyMeasurable fun p ↦ by
      simp only [e, y, loopIntermediate_def]
  have hzero : ∫ p, ⟪z p.1, e s p⟫_ℝ ∂P = 0 :=
    hcomp.trans (horth (P₀.prod (loopSampleMeasure ν s.val)) (w := fun q ↦ z q.1)
      (y := fun q ↦ runLoopSteps stepFn s.val q.2 (x q.1)) (hz.comp_fst _) (hprev s))
  rw [hzero, add_zero]

/-- Conditional variance bound along `loopIntermediate` using martingale-difference orthogonality
for `m ≤ 1` and Young splitting `(1 + ζ, 1 + ζ⁻¹)` for `m > 1`. -/
theorem integral_prod_norm_loopIntermediate_sub_mean_sq_le {d : ℕ} {R : Type u}
    [MeasurableSpace R] (ν : Measure R) [IsProbabilityMeasure ν]
    (stepFn : R → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (drift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hstep : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
      [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)},
      MemLp y 2 P₁ → MemLp (fun q : Ω₁ × R ↦ stepFn q.2 (y q.1)) 2 (P₁.prod ν))
    (hdrift : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
      [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)},
      MemLp y 2 P₁ → MemLp (fun ω₁ ↦ drift (y ω₁)) 2 P₁)
    (horth : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
      [IsProbabilityMeasure P₁] {w y : Ω₁ → EuclideanSpace ℝ (Fin d)},
      MemLp w 2 P₁ → MemLp y 2 P₁ →
      ∫ q : Ω₁ × R, ⟪w q.1, (stepFn q.2 (y q.1) - y q.1) - drift (y q.1)⟫_ℝ ∂(P₁.prod ν) = 0)
    {M : ℕ} (m : ℕ) (hm : m ≤ M) {ζ : ℝ} (hζ : 0 < ζ)
    {Ω₀ : Type (max u v)} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    ∫ p : Ω₀ × LoopSample R M,
        ‖(loopIntermediate stepFn m hm p.2 (x p.1) - x p.1) -
          ∫ ω, (loopIntermediate stepFn m hm ω (x p.1) - x p.1) ∂(loopSampleMeasure ν M)‖ ^ 2
      ∂(P₀.prod (loopSampleMeasure ν M)) ≤
      (if m ≤ 1 then 1 else 1 + ζ) *
        (∑ s : Fin m, ∫ q : (Ω₀ × LoopSample R s.val) × R,
          ‖(stepFn q.2 (runLoopSteps stepFn s.val q.1.2 (x q.1.1)) -
              runLoopSteps stepFn s.val q.1.2 (x q.1.1)) -
            drift (runLoopSteps stepFn s.val q.1.2 (x q.1.1))‖ ^ 2
          ∂((P₀.prod (loopSampleMeasure ν s.val)).prod ν)) +
      if m ≤ 1 then 0 else (1 + ζ⁻¹) * ∫ p : Ω₀ × LoopSample R M,
        ‖∑ s : Fin m, drift (loopIntermediate stepFn s.val
          (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))‖ ^ 2
        ∂(P₀.prod (loopSampleMeasure ν M)) := by
  let P := P₀.prod (loopSampleMeasure ν M)
  let Δ (p : Ω₀ × LoopSample R M) := loopIntermediate stepFn m hm p.2 (x p.1) - x p.1
  let y (s : Fin m) (p : Ω₀ × LoopSample R M) :=
    loopIntermediate stepFn s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1)
  let e (s : Fin m) (p : Ω₀ × LoopSample R M) :=
    (stepFn (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm) p.2) (y s p) - y s p) - drift (y s p)
  let D (p : Ω₀ × LoopSample R M) := ∑ s : Fin m, drift (y s p)
  let Esum (p : Ω₀ × LoopSample R M) := ∑ s : Fin m, e s p
  have hΔ_mem : MemLp Δ 2 P :=
    (memLp_prod_loopIntermediate ν stepFn hstep m hm P₀ hx).sub (hx.comp_fst _)
  have hy_mem : ∀ s : Fin m, MemLp (y s) 2 P := fun s ↦
    memLp_prod_loopIntermediate ν stepFn hstep s.val _ P₀ hx
  have hprev_mem : ∀ s : Fin m, MemLp (fun q : Ω₀ × LoopSample R s.val ↦
      runLoopSteps stepFn s.val q.2 (x q.1)) 2 (P₀.prod (loopSampleMeasure ν s.val)) := fun s ↦ by
    simpa only [loopIntermediate_top] using
      memLp_prod_loopIntermediate ν stepFn hstep s.val le_rfl P₀ hx
  have he_mem : ∀ s : Fin m, MemLp (e s) 2 P := fun s ↦
    (((hstep _ (hprev_mem s)).comp_measurePreserving
      (mp_prod_prefix_stepAt P₀ ν (lt_of_lt_of_le s.isLt hm))).sub (hy_mem s)).sub
        (hdrift P (hy_mem s))
  have hD_mem : MemLp D 2 P := memLp_finsetSum Finset.univ fun s _ ↦ hdrift P (hy_mem s)
  have hE_mem : MemLp Esum 2 P := memLp_finsetSum Finset.univ fun s _ ↦ he_mem s
  have hΔ_eq : ∀ p, Δ p = Esum p + D p := fun p ↦ by
    dsimp only [Δ, Esum, D, e]; rw [loopIntermediate_sub_eq_sum_stepFn, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by abel
  have hmart : ∫ p, ‖Esum p‖ ^ 2 ∂P = ∑ s : Fin m, ∫ q : (Ω₀ × LoopSample R s.val) × R,
      ‖(stepFn q.2 (runLoopSteps stepFn s.val q.1.2 (x q.1.1)) -
          runLoopSteps stepFn s.val q.1.2 (x q.1.1)) -
        drift (runLoopSteps stepFn s.val q.1.2 (x q.1.1))‖ ^ 2
      ∂((P₀.prod (loopSampleMeasure ν s.val)).prod ν) := by
    have hexp : ∀ p, ‖Esum p‖ ^ 2 = ∑ s : Fin m, ∑ t : Fin m, ⟪e s p, e t p⟫_ℝ := fun p ↦ by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun s _ ↦ inner_sum _ _ _
    simp_rw [hexp]
    rw [integral_finsetSum Finset.univ fun s _ ↦
      integrable_finsetSum Finset.univ fun t _ ↦ integrable_inner_two (he_mem s) (he_mem t)]
    have hlt_zero : ∀ s t : Fin m, s.val < t.val → ∫ p, ⟪e s p, e t p⟫_ℝ ∂P = 0 := by
      intro s t hst
      let Pt := P₀.prod (loopSampleMeasure ν t.val)
      let ys_t (q : Ω₀ × LoopSample R t.val) :=
        loopIntermediate stepFn s.val (Nat.le_of_lt hst) q.2 (x q.1)
      let ws (q : Ω₀ × LoopSample R t.val) :=
        (stepFn (loopSampleStepAt s.val hst q.2) (ys_t q) - ys_t q) - drift (ys_t q)
      have hws_mem : MemLp ws 2 Pt := by
        have hys := memLp_prod_loopIntermediate ν stepFn hstep s.val (Nat.le_of_lt hst) P₀ hx
        exact (((hstep _ (hprev_mem s)).comp_measurePreserving
          (mp_prod_prefix_stepAt P₀ ν hst)).sub hys).sub (hdrift Pt hys)
      have hmp := mp_prod_prefix_stepAt P₀ ν (lt_of_lt_of_le t.isLt hm)
      have hint_qt : Integrable (fun q : (Ω₀ × LoopSample R t.val) × R ↦
          ⟪ws q.1, (stepFn q.2 (runLoopSteps stepFn t.val q.1.2 (x q.1.1)) -
            runLoopSteps stepFn t.val q.1.2 (x q.1.1)) -
            drift (runLoopSteps stepFn t.val q.1.2 (x q.1.1))⟫_ℝ) (Pt.prod ν) :=
        integrable_inner_two (hws_mem.comp_fst ν)
          (((hstep _ (hprev_mem t)).sub ((hprev_mem t).comp_fst ν)).sub
            ((hdrift _ (hprev_mem t)).comp_fst ν))
      have hcomp : ∫ p, ⟪e s p, e t p⟫_ℝ ∂P = ∫ q : (Ω₀ × LoopSample R t.val) × R,
          ⟪ws q.1, (stepFn q.2 (runLoopSteps stepFn t.val q.1.2 (x q.1.1)) -
            runLoopSteps stepFn t.val q.1.2 (x q.1.1)) -
            drift (runLoopSteps stepFn t.val q.1.2 (x q.1.1))⟫_ℝ ∂(Pt.prod ν) := by
        refine mp_integral_comp_eq hmp hint_qt.aestronglyMeasurable fun p ↦ ?_
        have hys_eq : ys_t (p.1, loopSamplePrefix (Nat.le_of_lt (lt_of_lt_of_le t.isLt hm)) p.2) =
            y s p := by
          dsimp only [ys_t, y]
          rw [loopIntermediate_def, loopIntermediate_def, loopSamplePrefix_trans]
        have hstep_eq : loopSampleStepAt s.val hst
            (loopSamplePrefix (Nat.le_of_lt (lt_of_lt_of_le t.isLt hm)) p.2) =
            loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm) p.2 :=
          loopSampleStepAt_loopSamplePrefix hst _ p.2
        have hws_eq : ws (p.1, loopSamplePrefix (Nat.le_of_lt (lt_of_lt_of_le t.isLt hm)) p.2) =
            e s p := by dsimp only [ws, e]; rw [hys_eq, hstep_eq]
        dsimp only; rw [hws_eq]; simp only [e, y, loopIntermediate_def]
      rw [hcomp]
      exact horth (P₀.prod (loopSampleMeasure ν t.val)) (w := ws)
        (y := fun q ↦ runLoopSteps stepFn t.val q.2 (x q.1)) hws_mem (hprev_mem t)
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun t _ ↦ integrable_inner_two (he_mem s) (he_mem t),
      Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
    · simp_rw [real_inner_self_eq_norm_sq]
      have hes_mem : MemLp (fun q : (Ω₀ × LoopSample R s.val) × R ↦
          (stepFn q.2 (runLoopSteps stepFn s.val q.1.2 (x q.1.1)) -
            runLoopSteps stepFn s.val q.1.2 (x q.1.1)) -
            drift (runLoopSteps stepFn s.val q.1.2 (x q.1.1))) 2
          ((P₀.prod (loopSampleMeasure ν s.val)).prod ν) :=
        ((hstep _ (hprev_mem s)).sub ((hprev_mem s).comp_fst ν)).sub
          ((hdrift _ (hprev_mem s)).comp_fst ν)
      exact mp_integral_comp_eq (mp_prod_prefix_stepAt P₀ ν (lt_of_lt_of_le s.isLt hm))
        (hes_mem.aestronglyMeasurable.norm.pow 2) fun _ ↦ by simp only [e, y, loopIntermediate_def]
    · intro t _ hts
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hts.symm) with hlt | hgt
      · exact hlt_zero s t hlt
      · have hcomm : (fun p ↦ ⟪e s p, e t p⟫_ℝ) = fun p ↦ ⟪e t p, e s p⟫_ℝ :=
          funext fun p ↦ real_inner_comm (e t p) (e s p)
        rw [hcomm]
        exact hlt_zero t s hgt
  split_ifs with hm1
  · rw [one_mul, add_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl
    · simp [loopIntermediate_zero]
    · have hD1 : ∀ p : Ω₀ × LoopSample R M, D p = drift (x p.1) := fun p ↦ by
        simp [D, y, loopIntermediate_zero]
      have hle := integral_prod_norm_sub_cond_mean_sq_le hΔ_mem (hdrift P₀ hx)
      have heq : ∀ p, Δ p - drift (x p.1) = Esum p := fun p ↦ by
        rw [hΔ_eq, hD1, add_sub_cancel_right]
      simp_rw [heq] at hle; exact hle.trans_eq hmart
  · let mD (ω₀ : Ω₀) := ∫ ω, D (ω₀, ω) ∂(loopSampleMeasure ν M)
    have hle1 := integral_prod_norm_sub_cond_mean_sq_le hΔ_mem (memLp_cond_mean hD_mem)
    have hDsub := hD_mem.sub ((memLp_cond_mean hD_mem).comp_fst _)
    have hE2 : Integrable (fun p ↦ ‖Esum p‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hE_mem.aestronglyMeasurable).mp hE_mem
    have hD2 : Integrable (fun p ↦ ‖D p - mD p.1‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hDsub.aestronglyMeasurable).mp hDsub
    have hle2 : ∫ p, ‖Δ p - mD p.1‖ ^ 2 ∂P ≤
        (1 + ζ) * ∫ p, ‖Esum p‖ ^ 2 ∂P + (1 + ζ⁻¹) * ∫ p, ‖D p - mD p.1‖ ^ 2 ∂P := by
      have hsub := hΔ_mem.sub ((memLp_cond_mean hD_mem).comp_fst _)
      have hint_l : Integrable (fun p ↦ ‖Δ p - mD p.1‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
      have hE2c : Integrable (fun p ↦ (1 + ζ) * ‖Esum p‖ ^ 2) P := hE2.const_mul _
      have hD2c : Integrable (fun p ↦ (1 + ζ⁻¹) * ‖D p - mD p.1‖ ^ 2) P := hD2.const_mul _
      have hsum_int :
          Integrable (fun p ↦ (1 + ζ) * ‖Esum p‖ ^ 2 + (1 + ζ⁻¹) * ‖D p - mD p.1‖ ^ 2) P :=
        hE2c.add hD2c
      have hpt := integral_mono hint_l hsum_int fun p ↦ by
        have : Δ p - mD p.1 = Esum p + (D p - mD p.1) := by rw [hΔ_eq]; abel
        change ‖Δ p - mD p.1‖ ^ 2 ≤ (1 + ζ) * ‖Esum p‖ ^ 2 + (1 + ζ⁻¹) * ‖D p - mD p.1‖ ^ 2
        rw [this]; exact Optimization.norm_add_sq_le_young (Esum p) (D p - mD p.1) hζ
      rwa [integral_add hE2c hD2c, integral_const_mul, integral_const_mul] at hpt
    have hD_var : ∫ p, ‖D p - mD p.1‖ ^ 2 ∂P ≤ ∫ p, ‖D p‖ ^ 2 ∂P := by
      simpa only [sub_zero] using integral_prod_norm_sub_cond_mean_sq_le hD_mem
        (memLp_const (0 : EuclideanSpace ℝ (Fin d)))
    have hpos : 0 ≤ 1 + ζ⁻¹ := by positivity
    exact (hle1.trans hle2).trans (by rw [hmart]; nlinarith)

end LoopMartingale

end Papers.arxiv_2505_08145
