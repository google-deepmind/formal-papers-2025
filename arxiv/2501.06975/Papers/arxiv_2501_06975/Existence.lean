module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim, Kyeongsik Nam, Jinwon Sohn,
   "Monotone Curve Estimation via Convex Duality", arXiv:2501.06975 (v2),
   https://arxiv.org/abs/2501.06975v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06975.Defs
public import Papers.arxiv_2501_06975.MultiMarginalCharacterization
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Probability.Process.EmpiricalMeasure

import Papers.arxiv_2501_06975.CoveringBound
import Papers.arxiv_2501_06975.MultiMarginalDuality
import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Existence of Minimizers and Measurable Empirical Selection

Formalization of Section 3.1 (`Theorem \ref{existence}`, `MonotoneCurve.tex:628-634`,
`supp_monotone.tex:81-93`), the Task 2 orthogonal extension (`\eqref{problem3d-ortho}` and
`\eqref{problem3d-ortho-1}`), and measurable empirical minimizer selection for
*Monotone Curve Estimation via Convex Duality* (`arXiv:2501.06975v2`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2501_06975.abs_deriv_le_of_mem_admissibleClass`,
  `abs_le_of_mem_admissibleClass`, `continuous_curveFromRealTuple`,
  `continuous_lossIntegrand`, `lossIntegrand_nonneg`, `lossIntegrand_le_quad`,
  `integrable_lossIntegrand`: growth, continuity, quadratic domination, and integrability on
  `admissibleClass`.
- `Papers.arxiv_2501_06975.AdmissibleFn`, `AdmissibleTuple`: compact metric space of
  admissible functions via locally uniform convergence and Arzelà–Ascoli on $(f, f', f'')$.
- `Papers.arxiv_2501_06975.tendsto_proximalMap_of_tendsto`,
  `continuous_lossObjective`, `continuous_orthoLossObjective`, `isClosed_isInDuality`,
  `isClosed_isCConjugate`: continuity of population/empirical objectives and closedness of
  duality and $c$-conjugacy constraints.
- `Papers.arxiv_2501_06975.existence_duality`, `existence_cConj`,
  `exists_orthoDuality_spec`, `exists_orthoCConj_spec`: existence of minimizers
  (`Theorem \ref{existence}`) and Task 2 orthogonal minimizers.
- `Papers.arxiv_2501_06975.empiricalSampleMeasure`,
  `exists_measurable_cConj_empirical_minimizer`, `measurable_curveFromRealTuple_comp`:
  measurable empirical $c$-conjugate minimizer selection via Kuratowski–Ryll-Nardzewski.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_06975

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace InnerProductSpace Matrix

/-! ### Part 1: Growth, continuity, and quadratic domination on `admissibleClass` -/

section GrowthAndIntegrability

private lemma nonneg_params_of_mem_admissibleClass {m₀ m₁ m₂ m₃ : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ admissibleClass m₀ m₁ m₂ m₃) : 0 ≤ m₀ ∧ 0 ≤ m₁ ∧ 0 ≤ m₂ := by
  have hmem := (mem_admissibleClass_iff).mp hf
  exact ⟨(abs_nonneg _).trans hmem.2.1, (abs_nonneg _).trans hmem.2.2.1,
    (hmem.2.2.2.1 0).1.trans (hmem.2.2.2.1 0).2⟩

/-- For `f ∈ admissibleClass m₀ m₁ m₂ m₃` and `t : ℝ`, `|deriv f t| ≤ m₁ + m₂ * |t|`. -/
theorem abs_deriv_le_of_mem_admissibleClass {m₀ m₁ m₂ m₃ : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ admissibleClass m₀ m₁ m₂ m₃) (t : ℝ) :
    |deriv f t| ≤ m₁ + m₂ * |t| := by
  have hmem := (mem_admissibleClass_iff).mp hf
  have hbound : ∀ x : ℝ, ‖deriv (deriv f) x‖ ≤ m₂ := fun x ↦ by
    have hd2 : iteratedDeriv 2 f x = deriv (deriv f) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [Real.norm_eq_abs, ← hd2, abs_of_nonneg (hmem.2.2.2.1 x).1]
    exact (hmem.2.2.2.1 x).2
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ hmem.1.differentiable_deriv_two x) (fun x _ ↦ hbound x) convex_univ (Set.mem_univ 0)
    (Set.mem_univ t)
  simp only [Real.norm_eq_abs, sub_zero] at hlip
  have htri := abs_sub_le (deriv f t) (deriv f 0) 0
  simp only [sub_zero] at htri
  linarith [hmem.2.2.1]

/-- For `f ∈ admissibleClass m₀ m₁ m₂ m₃` and `t : ℝ`, `|f t| ≤ m₀ + m₁ * |t| + m₂ * t ^ 2`. -/
theorem abs_le_of_mem_admissibleClass {m₀ m₁ m₂ m₃ : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ admissibleClass m₀ m₁ m₂ m₃) (t : ℝ) :
    |f t| ≤ m₀ + m₁ * |t| + m₂ * t ^ 2 := by
  have hmem := (mem_admissibleClass_iff).mp hf
  have hm₂ : 0 ≤ m₂ := (nonneg_params_of_mem_admissibleClass hf).2.2
  have hbound : ∀ u ∈ Metric.closedBall (0 : ℝ) |t|, ‖deriv f u‖ ≤ m₁ + m₂ * |t| := by
    intro u hu
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hu
    rw [Real.norm_eq_abs]
    linarith [abs_deriv_le_of_mem_admissibleClass hf u, mul_le_mul_of_nonneg_left hu hm₂]
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ hmem.1.differentiable (by decide) u) hbound (convex_closedBall 0 |t|)
    (Metric.mem_closedBall_self (abs_nonneg t))
    (Metric.mem_closedBall.mpr (by rw [Real.dist_eq, sub_zero]))
  simp only [Real.norm_eq_abs, sub_zero] at hlip
  have hsq : (m₁ + m₂ * |t|) * |t| = m₁ * |t| + m₂ * t ^ 2 := by
    calc (m₁ + m₂ * |t|) * |t| = m₁ * |t| + m₂ * (|t| * |t|) := by ring
      _ = m₁ * |t| + m₂ * t ^ 2 := by rw [← sq, sq_abs]
  have htri := abs_sub_le (f t) (f 0) 0
  simp only [sub_zero] at htri
  linarith [hmem.2.1]

/-- The proximal curve `curveFromRealTuple f` is continuous whenever every coordinate
`f i` belongs to `admissibleClass m₀ m₁ m₂ m₃`. -/
theorem continuous_curveFromRealTuple {k : ℕ} {m₀ m₁ m₂ m₃ : ℝ} {f : Fin k → ℝ → ℝ}
    (hf : ∀ i, f i ∈ admissibleClass m₀ m₁ m₂ m₃) :
    Continuous (curveFromRealTuple f) := by
  have heq : curveFromRealTuple f = fun s ↦
      WithLp.toLp 2 fun i ↦ TauCeti.proximalMap (fun t ↦ (f i t : EReal)) 1 s := by
    ext s i
    rw [curveFromRealTuple_apply_ofLp,
      show coeTuple f i = fun t ↦ (f i t : EReal) from funext (coeTuple_apply f i)]
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp
    (continuous_pi fun i ↦ (lipschitzWith_one_proximalMap (hf i)).continuous)

/-- The pointwise loss integrand `lossIntegrand lam f` is continuous whenever every coordinate
`f i` belongs to `admissibleClass m₀ m₁ m₂ m₃`. -/
theorem continuous_lossIntegrand {k : ℕ} {m₀ m₁ m₂ m₃ : ℝ} (lam : ℝ)
    {f : Fin k → ℝ → ℝ} (hf : ∀ i, f i ∈ admissibleClass m₀ m₁ m₂ m₃) :
    Continuous (lossIntegrand lam f) := by
  have hloss : Continuous (lossHReal f) := by
    rw [show lossHReal f = fun x ↦ (∑ i : Fin k, f i (EuclideanSpace.proj i x)) - multiCost x by
      ext x; simp [lossHReal_apply]]
    exact (continuous_finsetSum _ fun i _ ↦
      ((mem_admissibleClass_iff).mp (hf i)).1.continuous.comp
        (EuclideanSpace.proj i).continuous).sub (continuous_multiCost k)
  rw [show lossIntegrand lam f = fun x ↦
      lossHReal f x + lam * ‖x - curveFromRealTuple f (diagSum x)‖ ^ 2 by
    ext x; rw [lossIntegrand_apply]]
  exact hloss.add (continuous_const.mul
    ((continuous_id.sub
      ((continuous_curveFromRealTuple hf).comp (continuous_diagSum k))).norm.pow 2))

/-- When `0 ≤ lam` and `IsInDuality (coeTuple f)`, the pointwise loss integrand is
everywhere nonnegative. -/
theorem lossIntegrand_nonneg {k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {f : Fin k → ℝ → ℝ} (hf : IsInDuality (coeTuple f)) (x : EuclideanSpace ℝ (Fin k)) :
    0 ≤ lossIntegrand lam f x := by
  have h0 := ((isInDuality_def (coeTuple f)).mp hf).2 x
  rw [lossH_coeTuple, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
  rw [lossIntegrand_apply]
  exact add_nonneg h0 (mul_nonneg hlam (sq_nonneg _))

private lemma norm_sq_eq_sum_sq {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    ∑ i : Fin k, (x.ofLp i) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma sq_sum_le_card_mul_sum_sq' {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    (diagSum x) ^ 2 ≤ (k : ℝ) * ‖x‖ ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∑ i : Fin k, ∑ j : Fin k, (x.ofLp i - x.ofLp j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : ∑ i : Fin k, ∑ j : Fin k, (x.ofLp i - x.ofLp j) ^ 2 =
      2 * ((k : ℝ) * ∑ i : Fin k, (x.ofLp i) ^ 2) - 2 * (diagSum x) ^ 2 := by
    have h1 : ∀ i j : Fin k,
        (x.ofLp i - x.ofLp j) ^ 2 = (x.ofLp i) ^ 2 - 2 * (x.ofLp i * x.ofLp j) + (x.ofLp j) ^ 2 :=
      fun i j ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      ← sq, diagSum_def]
    ring
  rw [norm_sq_eq_sum_sq] at hexp
  linarith

private lemma lossIntegrand_eq_zero_of_fin_zero (lam : ℝ) (f : Fin 0 → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 0)) : lossIntegrand lam f x = 0 := by
  have hx : x = 0 := Subsingleton.elim x 0
  subst hx
  simp only [lossIntegrand_apply, lossHReal_apply, multiCost_apply, Finset.univ_eq_empty,
    Finset.sum_empty, sub_zero]
  have hd : (0 : EuclideanSpace ℝ (Fin 0)) -
      curveFromRealTuple f (diagSum (0 : EuclideanSpace ℝ (Fin 0))) = 0 := Subsingleton.elim _ 0
  rw [hd, norm_zero, sq, mul_zero, mul_zero, add_zero]

private lemma abs_lossIntegrand_le_quad_explicit {k : ℕ} {m₀ m₁ m₂ m₃ : ℝ}
    (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (lam : ℝ)
    {f : Fin k → ℝ → ℝ} (hf : ∀ i, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (x : EuclideanSpace ℝ (Fin k)) :
    |lossIntegrand lam f x| ≤
      ((k : ℝ) * (m₀ + m₁) + |lam| * (4 * (k : ℝ) * m₁ ^ 2) +
        (m₁ + m₂ + ((k : ℝ) + 1) / 2 + |lam| * (2 + 4 * (k : ℝ) ^ 2))) * (1 + ‖x‖ ^ 2) := by
  have hnorm_sq := norm_sq_eq_sum_sq x
  have hsum_abs_f : ∑ i : Fin k, |f i (x.ofLp i)| ≤
      (k : ℝ) * (m₀ + m₁) + (m₁ + m₂) * ‖x‖ ^ 2 := by
    calc ∑ i : Fin k, |f i (x.ofLp i)|
        ≤ ∑ i : Fin k, ((m₀ + m₁) + (m₁ + m₂) * (x.ofLp i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by
            have h1 := abs_le_of_mem_admissibleClass (hf i) (x.ofLp i)
            have h2 : |x.ofLp i| ≤ 1 + (x.ofLp i) ^ 2 := by
              nlinarith [sq_abs (x.ofLp i), sq_nonneg (|x.ofLp i| - 1)]
            nlinarith
      _ = (k : ℝ) * (m₀ + m₁) + (m₁ + m₂) * ‖x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, hnorm_sq]
  have hcost_abs : |multiCost x| ≤ ((k : ℝ) + 1) / 2 * ‖x‖ ^ 2 := by
    have h2c := two_mul_multiCost_eq x
    rw [hnorm_sq] at h2c
    have hds := sq_sum_le_card_mul_sum_sq' x
    have h2 : |2 * multiCost x| ≤ ((k : ℝ) + 1) * ‖x‖ ^ 2 := by
      rw [h2c]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      linarith
    rw [abs_mul, abs_of_pos two_pos] at h2
    linarith
  have hloss_abs : |lossHReal f x| ≤
      (k : ℝ) * (m₀ + m₁) + (m₁ + m₂ + ((k : ℝ) + 1) / 2) * ‖x‖ ^ 2 := by
    rw [lossHReal_apply]
    have h1 := (abs_sub (∑ i : Fin k, f i (x.ofLp i)) (multiCost x)).trans
      (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
    linarith
  have hcurve_sq : ‖curveFromRealTuple f (diagSum x)‖ ^ 2 ≤
      2 * (k : ℝ) * m₁ ^ 2 + 2 * (k : ℝ) ^ 2 * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hds := sq_sum_le_card_mul_sum_sq' x
    calc ∑ i : Fin k, ‖(curveFromRealTuple f (diagSum x)).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin k, (2 * m₁ ^ 2 + 2 * (k : ℝ) * ‖x‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, curveFromRealTuple_apply_ofLp,
              show coeTuple f i = fun t ↦ (f i t : EReal) from funext (coeTuple_apply f i)]
            have hp := abs_proximalMap_le_of_mem_admissibleClass (hf i) (diagSum x)
            have hp_sq : |TauCeti.proximalMap (fun t ↦ (f i t : EReal)) 1 (diagSum x)| ^ 2 ≤
                (m₁ + |diagSum x|) ^ 2 := by
              nlinarith [abs_nonneg (TauCeti.proximalMap (fun t ↦ (f i t : EReal)) 1 (diagSum x))]
            have hquad : (m₁ + |diagSum x|) ^ 2 ≤ 2 * m₁ ^ 2 + 2 * (diagSum x) ^ 2 := by
              rw [← sq_abs (diagSum x)]; nlinarith [sq_nonneg (m₁ - |diagSum x|)]
            linarith
      _ = 2 * (k : ℝ) * m₁ ^ 2 + 2 * (k : ℝ) ^ 2 * ‖x‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdiff_sq : ‖x - curveFromRealTuple f (diagSum x)‖ ^ 2 ≤
      4 * (k : ℝ) * m₁ ^ 2 + (2 + 4 * (k : ℝ) ^ 2) * ‖x‖ ^ 2 := by
    have htri := norm_sub_le x (curveFromRealTuple f (diagSum x))
    have hsq1 : ‖x - curveFromRealTuple f (diagSum x)‖ ^ 2 ≤
        (‖x‖ + ‖curveFromRealTuple f (diagSum x)‖) ^ 2 := by
      nlinarith [norm_nonneg (x - curveFromRealTuple f (diagSum x))]
    have hsq2 : (‖x‖ + ‖curveFromRealTuple f (diagSum x)‖) ^ 2 ≤
        2 * ‖x‖ ^ 2 + 2 * ‖curveFromRealTuple f (diagSum x)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x‖ - ‖curveFromRealTuple f (diagSum x)‖)]
    linarith
  set A : ℝ := (k : ℝ) * (m₀ + m₁) + |lam| * (4 * (k : ℝ) * m₁ ^ 2)
  set B : ℝ := m₁ + m₂ + ((k : ℝ) + 1) / 2 + |lam| * (2 + 4 * (k : ℝ) ^ 2)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have htot : |lossIntegrand lam f x| ≤ A + B * ‖x‖ ^ 2 := by
    rw [lossIntegrand_apply]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x - curveFromRealTuple f (diagSum x)‖)]
    have hmul := mul_le_mul_of_nonneg_left hdiff_sq (abs_nonneg lam)
    dsimp [A, B]
    linarith
  have h1 : A ≤ (A + B) * 1 := by linarith
  have h2 : B * ‖x‖ ^ 2 ≤ (A + B) * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- Uniform quadratic domination of `lossIntegrand lam f` over `admissibleClass m₀ m₁ m₂ m₃`. -/
theorem lossIntegrand_le_quad {k : ℕ} {m₀ m₁ m₂ m₃ lam : ℝ}
    (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (_hlam : 0 ≤ lam) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : Fin k → ℝ → ℝ), (∀ i, f i ∈ admissibleClass m₀ m₁ m₂ m₃) →
        ∀ x : EuclideanSpace ℝ (Fin k), lossIntegrand lam f x ≤ C * (1 + ‖x‖ ^ 2) :=
  ⟨(k : ℝ) * (m₀ + m₁) + |lam| * (4 * (k : ℝ) * m₁ ^ 2) +
    (m₁ + m₂ + ((k : ℝ) + 1) / 2 + |lam| * (2 + 4 * (k : ℝ) ^ 2)), by positivity,
    fun f hf x ↦ (le_abs_self _).trans (abs_lossIntegrand_le_quad_explicit hm₀ hm₁ hm₂ lam hf x)⟩

/-- Under a finite measure `μ` with finite second moment `∫ ‖x‖^2 dμ < ∞`, `lossIntegrand lam f`
is `μ`-integrable whenever every coordinate `f i` belongs to `admissibleClass m₀ m₁ m₂ m₃`. -/
theorem integrable_lossIntegrand {k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin k))}
    [IsFiniteMeasure μ] {m₀ m₁ m₂ m₃ : ℝ} (lam : ℝ) {f : Fin k → ℝ → ℝ}
    (hf : ∀ i, f i ∈ admissibleClass m₀ m₁ m₂ m₃)
    (hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2) μ) :
    Integrable (lossIntegrand lam f) μ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show lossIntegrand lam f = fun _ ↦ 0 from
      funext (lossIntegrand_eq_zero_of_fin_zero lam f)]
    exact integrable_zero _ _ μ
  · obtain ⟨hm₀, hm₁, hm₂⟩ := nonneg_params_of_mem_admissibleClass (hf ⟨0, hk⟩)
    set C : ℝ := (k : ℝ) * (m₀ + m₁) + |lam| * (4 * (k : ℝ) * m₁ ^ 2) +
      (m₁ + m₂ + ((k : ℝ) + 1) / 2 + |lam| * (2 + 4 * (k : ℝ) ^ 2))
    refine Integrable.mono' (((integrable_const (1 : ℝ)).add hint_sq).const_mul C)
      (continuous_lossIntegrand lam hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_lossIntegrand_le_quad_explicit hm₀ hm₁ hm₂ lam hf x

end GrowthAndIntegrability

/-! ### Part 2: Compact metric spaces `AdmissibleFn`, `AdmissibleTuple`, and `O(k)` -/

section Compactness

open scoped PiCountable

private abbrev IccDom (N : ℕ) : Type := Set.Icc (-(N + 1 : ℝ)) (N + 1)

private def natIdx (x : ℝ) : ℕ := Nat.floor |x|

private lemma mem_IccDom_natIdx (x : ℝ) : x ∈ Set.Icc (-(natIdx x + 1 : ℝ)) (natIdx x + 1) :=
  abs_le.mp (Nat.lt_floor_add_one |x|).le

private lemma mem_Ioo_succ_natIdx (x : ℝ) :
    x ∈ Set.Ioo (-((natIdx x + 1 : ℕ) + 1 : ℝ)) (((natIdx x + 1 : ℕ) : ℝ) + 1) := by
  have hlt : |x| < (natIdx x : ℝ) + 1 := Nat.lt_floor_add_one |x|
  push_cast
  exact abs_lt.mp (by linarith)

private def restrictIcc (N : ℕ) (h : ℝ → ℝ) (hh : Continuous h) : IccDom N →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ h x.1, hh.comp continuous_subtype_val⟩

/-- The type of admissible $C^2$ convex functions `f ∈ admissibleClass m₀ m₁ m₂ m₃`. -/
structure AdmissibleFn (m₀ m₁ m₂ m₃ : ℝ) : Type where
  /-- Underlying real-valued function in `admissibleClass m₀ m₁ m₂ m₃`. -/
  val : ℝ → ℝ
  property : val ∈ admissibleClass m₀ m₁ m₂ m₃

@[ext]
theorem AdmissibleFn.ext {m₀ m₁ m₂ m₃ : ℝ} {f g : AdmissibleFn m₀ m₁ m₂ m₃}
    (h : ∀ x : ℝ, f.1 x = g.1 x) : f = g := by
  cases f; cases g; congr 1; exact funext h

private def toBcfSeq (m₀ m₁ m₂ m₃ : ℝ) (f : AdmissibleFn m₀ m₁ m₂ m₃) :
    ∀ N : ℕ, IccDom N →ᵇ ℝ :=
  fun N ↦ restrictIcc N f.1 ((mem_admissibleClass_iff).mp f.2).1.continuous

private lemma toBcfSeq_injective (m₀ m₁ m₂ m₃ : ℝ) :
    Function.Injective (toBcfSeq m₀ m₁ m₂ m₃) := by
  intro f g hfg
  ext x
  have hN := congrFun hfg (natIdx x)
  have hx := congrArg (fun φ : IccDom (natIdx x) →ᵇ ℝ ↦ φ ⟨x, mem_IccDom_natIdx x⟩) hN
  simpa [toBcfSeq, restrictIcc] using hx

/-- Metric space structure on `AdmissibleFn m₀ m₁ m₂ m₃` induced by locally uniform convergence on
`[-((N + 1) : ℝ), N + 1]` for `N : ℕ`. -/
@[no_expose] instance instMetricSpaceAdmissibleFn (m₀ m₁ m₂ m₃ : ℝ) :
    MetricSpace (AdmissibleFn m₀ m₁ m₂ m₃) :=
  MetricSpace.induced (toBcfSeq m₀ m₁ m₂ m₃) (toBcfSeq_injective m₀ m₁ m₂ m₃)
    PiCountable.metricSpace

private lemma tendsto_iff_forall_tendsto_restrictIcc {m₀ m₁ m₂ m₃ : ℝ}
    {f : ℕ → AdmissibleFn m₀ m₁ m₂ m₃} {f₀ : AdmissibleFn m₀ m₁ m₂ m₃} :
    Tendsto f atTop (𝓝 f₀) ↔
      ∀ N : ℕ, Tendsto
        (fun n ↦ restrictIcc N (f n).1 ((mem_admissibleClass_iff).mp (f n).2).1.continuous)
        atTop (𝓝 (restrictIcc N f₀.1 ((mem_admissibleClass_iff).mp f₀.2).1.continuous)) := by
  let : MetricSpace (∀ N : ℕ, IccDom N →ᵇ ℝ) := PiCountable.metricSpace
  have hind : IsInducing (toBcfSeq m₀ m₁ m₂ m₃) :=
    (MetricSpace.isometry_induced (toBcfSeq m₀ m₁ m₂ m₃)
      (toBcfSeq_injective m₀ m₁ m₂ m₃)).isUniformInducing.isInducing
  rw [hind.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

private lemma tendsto_apply_of_tendsto_admissibleFn {m₀ m₁ m₂ m₃ : ℝ}
    {f : ℕ → AdmissibleFn m₀ m₁ m₂ m₃} {f₀ : AdmissibleFn m₀ m₁ m₂ m₃}
    (hf : Tendsto f atTop (𝓝 f₀)) (x : ℝ) :
    Tendsto (fun n ↦ (f n).1 x) atTop (𝓝 (f₀.1 x)) :=
  (continuous_eval_const (⟨x, mem_IccDom_natIdx x⟩ : IccDom (natIdx x))).tendsto _ |>.comp
    ((tendsto_iff_forall_tendsto_restrictIcc.mp hf) (natIdx x))

private lemma isCompact_closure_of_bound_lipschitz (N : ℕ) (M L : ℝ)
    (A : Set (IccDom N →ᵇ ℝ))
    (hbdd : ∀ φ ∈ A, ∀ x : IccDom N, φ x ∈ Set.Icc (-M) M)
    (hlip : ∀ φ ∈ A, ∀ x y : IccDom N, |φ x - φ y| ≤ L * |x.1 - y.1|) :
    IsCompact (closure A) := by
  refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc A
    (fun φ x hφ ↦ hbdd φ hφ x) fun x₀ ↦ ?_
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  set L' : ℝ := max L 1
  have hL' : 0 < L' := by positivity
  refine ⟨ε / L', div_pos hε hL', fun x hx φ ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hx
  rw [Real.dist_eq, abs_sub_comm (φ.1 x₀) (φ.1 x)]
  have h1 := hlip φ.1 φ.2 x x₀
  have h2 : L * |x.1 - x₀.1| ≤ L' * |x.1 - x₀.1| :=
    mul_le_mul_of_nonneg_right (le_max_left L 1) (abs_nonneg _)
  have h3 : L' * |x.1 - x₀.1| < L' * (ε / L') := mul_lt_mul_of_pos_left hx hL'
  rw [mul_div_cancel₀ ε hL'.ne'] at h3
  linarith

private lemma continuous_of_eqOn_Icc (h : ℝ → ℝ)
    (hagree : ∀ N : ℕ, ∃ ψ : IccDom N →ᵇ ℝ, ∀ x : IccDom N, h x.1 = ψ x) :
    Continuous h := by
  rw [continuous_iff_continuousAt]
  intro x
  set N : ℕ := natIdx x + 1
  obtain ⟨ψ, hψ⟩ := hagree N
  let clamp : ℝ → IccDom N := fun y ↦
    ⟨max (-(N + 1 : ℝ)) (min (N + 1 : ℝ) y), le_max_left _ _,
      max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_cont : Continuous (fun y ↦ ψ (clamp y)) :=
    ψ.continuous.comp ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)
  have hev : (fun y ↦ ψ (clamp y)) =ᶠ[𝓝 x] h := by
    refine Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds (mem_Ioo_succ_natIdx x)) fun y hy ↦ ?_
    have hyIcc : y ∈ Set.Icc (-(N + 1 : ℝ)) (N + 1) := Set.Ioo_subset_Icc_self hy
    have hclamp_eq : clamp y = ⟨y, hyIcc⟩ := by
      ext; dsimp [clamp]; rw [min_eq_right hyIcc.2, max_eq_right hyIcc.1]
    rw [hclamp_eq, ← hψ ⟨y, hyIcc⟩]
  exact hclamp_cont.continuousAt.congr hev

private lemma tendsto_intervalIntegral_of_dominated_convergence
    (h : ℕ → ℝ → ℝ) (h₀ : ℝ → ℝ) (M a b : ℝ)
    (hcont : ∀ n, Continuous (h n))
    (hbdd : ∀ n, ∀ t ∈ Set.uIcc a b, |h n t| ≤ M)
    (hlim : ∀ t ∈ Set.uIcc a b, Tendsto (fun n ↦ h n t) atTop (𝓝 (h₀ t))) :
    Tendsto (fun n ↦ ∫ t in a..b, h n t) atTop (𝓝 (∫ t in a..b, h₀ t)) := by
  have hle : ∀ u v : ℝ, u ≤ v →
      (∀ n, ∀ t ∈ Set.Icc u v, |h n t| ≤ M) →
      (∀ t ∈ Set.Icc u v, Tendsto (fun n ↦ h n t) atTop (𝓝 (h₀ t))) →
      Tendsto (fun n ↦ ∫ t in u..v, h n t) atTop (𝓝 (∫ t in u..v, h₀ t)) := by
    intro u v huv hb hl
    simp_rw [intervalIntegral.integral_of_le huv]
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc u v)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (hcont n).aestronglyMeasurable) (integrable_const M)
      (fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        rw [Real.norm_eq_abs]; exact hb n t (Set.Ioc_subset_Icc_self ht))
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hl t (Set.Ioc_subset_Icc_self ht))
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hbdd hlim
    exact hle a b hab hbdd hlim
  · rw [Set.uIcc_of_ge hba] at hbdd hlim
    simp_rw [intervalIntegral.integral_symm b a]
    exact (hle b a hba hbdd hlim).neg

/-- `AdmissibleFn m₀ m₁ m₂ m₃` is a compact metric space for all parameters `m₀, m₁, m₂, m₃`. -/
instance instCompactSpaceAdmissibleFn (m₀ m₁ m₂ m₃ : ℝ) :
    CompactSpace (AdmissibleFn m₀ m₁ m₂ m₃) := by
  rw [← isCompact_univ_iff, isCompact_iff_isSeqCompact]
  intro f _
  let Z : ℕ → Type := fun N ↦ (IccDom N →ᵇ ℝ) × (IccDom N →ᵇ ℝ) × (IccDom N →ᵇ ℝ)
  let K₀ : ∀ N : ℕ, Set (IccDom N →ᵇ ℝ) := fun N ↦
    closure {φ | ∃ g : AdmissibleFn m₀ m₁ m₂ m₃,
      φ = restrictIcc N g.1 ((mem_admissibleClass_iff).mp g.2).1.continuous}
  let K₁ : ∀ N : ℕ, Set (IccDom N →ᵇ ℝ) := fun N ↦
    closure {φ | ∃ g : AdmissibleFn m₀ m₁ m₂ m₃,
      φ = restrictIcc N (deriv g.1)
        (((mem_admissibleClass_iff).mp g.2).1.continuous_deriv (by decide))}
  let K₂ : ∀ N : ℕ, Set (IccDom N →ᵇ ℝ) := fun N ↦
    closure {φ | ∃ g : AdmissibleFn m₀ m₁ m₂ m₃,
      φ = restrictIcc N (iteratedDeriv 2 g.1)
        (((mem_admissibleClass_iff).mp g.2).1.continuous_iteratedDeriv' 2)}
  have hK₀ : ∀ N : ℕ, IsCompact (K₀ N) := fun N ↦ by
    refine isCompact_closure_of_bound_lipschitz N
      (m₀ + m₁ * (N + 1) + m₂ * (N + 1) ^ 2) (m₁ + m₂ * (N + 1)) _ ?_ ?_
    · rintro φ ⟨g, rfl⟩ x
      have hm := nonneg_params_of_mem_admissibleClass g.2
      have hx : |x.1| ≤ (N : ℝ) + 1 := abs_le.mpr x.2
      have hsq : x.1 ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg x.1]) hx
      have h1 := abs_le_of_mem_admissibleClass g.2 x.1
      have hm1 : m₁ * |x.1| ≤ m₁ * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left hx hm.2.1
      have hm2 : m₂ * x.1 ^ 2 ≤ m₂ * ((N : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hsq hm.2.2
      exact abs_le.mp (by dsimp [restrictIcc]; linarith)
    · rintro φ ⟨g, rfl⟩ x y
      have hm := nonneg_params_of_mem_admissibleClass g.2
      have hdiff1 := ((mem_admissibleClass_iff).mp g.2).1.differentiable (by decide)
      have hbound : ∀ u ∈ Set.Icc (-(N + 1 : ℝ)) (N + 1),
          ‖deriv g.1 u‖ ≤ m₁ + m₂ * (N + 1) := fun u hu ↦ by
        rw [Real.norm_eq_abs]
        linarith [abs_deriv_le_of_mem_admissibleClass g.2 u,
          mul_le_mul_of_nonneg_left (abs_le.mpr hu) hm.2.2]
      simpa [restrictIcc, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun u _ ↦ hdiff1 u) hbound (convex_Icc _ _) y.2 x.2
  have hK₁ : ∀ N : ℕ, IsCompact (K₁ N) := fun N ↦ by
    refine isCompact_closure_of_bound_lipschitz N (m₁ + m₂ * (N + 1)) m₂ _ ?_ ?_
    · rintro φ ⟨g, rfl⟩ x
      have hm := nonneg_params_of_mem_admissibleClass g.2
      have h1 := abs_deriv_le_of_mem_admissibleClass g.2 x.1
      have hm2 : m₂ * |x.1| ≤ m₂ * ((N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (abs_le.mpr x.2) hm.2.2
      exact abs_le.mp (by dsimp [restrictIcc]; linarith)
    · rintro φ ⟨g, rfl⟩ x y
      have hmem := (mem_admissibleClass_iff).mp g.2
      have hbound : ∀ u ∈ Set.Icc (-(N + 1 : ℝ)) (N + 1), ‖deriv (deriv g.1) u‖ ≤ m₂ :=
        fun u _ ↦ by
          have hd2 : iteratedDeriv 2 g.1 u = deriv (deriv g.1) u := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [Real.norm_eq_abs, ← hd2, abs_of_nonneg (hmem.2.2.2.1 u).1]
          exact (hmem.2.2.2.1 u).2
      simpa [restrictIcc, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun u _ ↦ hmem.1.differentiable_deriv_two u) hbound (convex_Icc _ _) y.2 x.2
  have hK₂ : ∀ N : ℕ, IsCompact (K₂ N) := fun N ↦ by
    refine isCompact_closure_of_bound_lipschitz N m₂ (max m₃ 0) _ ?_ ?_
    · rintro φ ⟨g, rfl⟩ x
      have hmem := (mem_admissibleClass_iff).mp g.2
      have hm := nonneg_params_of_mem_admissibleClass g.2
      dsimp [restrictIcc]
      exact ⟨by linarith [(hmem.2.2.2.1 x.1).1], (hmem.2.2.2.1 x.1).2⟩
    · rintro φ ⟨g, rfl⟩ x y
      exact (((mem_admissibleClass_iff).mp g.2).2.2.2.2 x.1 y.1).trans
        (mul_le_mul_of_nonneg_right (le_max_left m₃ 0) (abs_nonneg _))
  have hP_seq : IsSeqCompact (Set.pi Set.univ fun N ↦ K₀ N ×ˢ (K₁ N ×ˢ K₂ N)) :=
    (isCompact_univ_pi fun N ↦ (hK₀ N).prod ((hK₁ N).prod (hK₂ N))).isSeqCompact
  let Φ : ℕ → ∀ N : ℕ, Z N := fun n N ↦
    (restrictIcc N (f n).1 ((mem_admissibleClass_iff).mp (f n).2).1.continuous,
     restrictIcc N (deriv (f n).1)
       (((mem_admissibleClass_iff).mp (f n).2).1.continuous_deriv (by decide)),
     restrictIcc N (iteratedDeriv 2 (f n).1)
       (((mem_admissibleClass_iff).mp (f n).2).1.continuous_iteratedDeriv' 2))
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := hP_seq (x := Φ) fun n N _ ↦
    ⟨subset_closure ⟨f n, rfl⟩, subset_closure ⟨f n, rfl⟩, subset_closure ⟨f n, rfl⟩⟩
  have hlim_N : ∀ N : ℕ,
      Tendsto (fun n ↦ (Φ (φ n) N).1) atTop (𝓝 (L N).1) ∧
      Tendsto (fun n ↦ (Φ (φ n) N).2.1) atTop (𝓝 (L N).2.1) ∧
      Tendsto (fun n ↦ (Φ (φ n) N).2.2) atTop (𝓝 (L N).2.2) := fun N ↦ by
    have hN := (tendsto_pi_nhds.mp hφ_lim) N
    exact ⟨continuous_fst.tendsto _ |>.comp hN,
      continuous_fst.tendsto _ |>.comp (continuous_snd.tendsto _ |>.comp hN),
      continuous_snd.tendsto _ |>.comp (continuous_snd.tendsto _ |>.comp hN)⟩
  let g₀ : ℝ → ℝ := fun x ↦ (L (natIdx x)).1 ⟨x, mem_IccDom_natIdx x⟩
  let g₁ : ℝ → ℝ := fun x ↦ (L (natIdx x)).2.1 ⟨x, mem_IccDom_natIdx x⟩
  let g₂ : ℝ → ℝ := fun x ↦ (L (natIdx x)).2.2 ⟨x, mem_IccDom_natIdx x⟩
  have hpt₀ : ∀ x : ℝ, Tendsto (fun n ↦ (f (φ n)).1 x) atTop (𝓝 (g₀ x)) := fun x ↦
    (continuous_eval_const (⟨x, mem_IccDom_natIdx x⟩ : IccDom (natIdx x))).tendsto _ |>.comp
      (hlim_N (natIdx x)).1
  have hpt₁ : ∀ x : ℝ, Tendsto (fun n ↦ deriv (f (φ n)).1 x) atTop (𝓝 (g₁ x)) := fun x ↦
    (continuous_eval_const (⟨x, mem_IccDom_natIdx x⟩ : IccDom (natIdx x))).tendsto _ |>.comp
      (hlim_N (natIdx x)).2.1
  have hpt₂ : ∀ x : ℝ, Tendsto (fun n ↦ iteratedDeriv 2 (f (φ n)).1 x) atTop (𝓝 (g₂ x)) :=
    fun x ↦
      (continuous_eval_const (⟨x, mem_IccDom_natIdx x⟩ : IccDom (natIdx x))).tendsto _ |>.comp
        (hlim_N (natIdx x)).2.2
  have hagree₀ : ∀ N : ℕ, ∀ x : IccDom N, g₀ x.1 = (L N).1 x := fun N x ↦
    tendsto_nhds_unique (hpt₀ x.1) ((continuous_eval_const x).tendsto _ |>.comp (hlim_N N).1)
  have hagree₁ : ∀ N : ℕ, ∀ x : IccDom N, g₁ x.1 = (L N).2.1 x := fun N x ↦
    tendsto_nhds_unique (hpt₁ x.1) ((continuous_eval_const x).tendsto _ |>.comp (hlim_N N).2.1)
  have hagree₂ : ∀ N : ℕ, ∀ x : IccDom N, g₂ x.1 = (L N).2.2 x := fun N x ↦
    tendsto_nhds_unique (hpt₂ x.1) ((continuous_eval_const x).tendsto _ |>.comp (hlim_N N).2.2)
  have hg₀_cont : Continuous g₀ := continuous_of_eqOn_Icc g₀ fun N ↦ ⟨(L N).1, hagree₀ N⟩
  have hg₁_cont : Continuous g₁ := continuous_of_eqOn_Icc g₁ fun N ↦ ⟨(L N).2.1, hagree₁ N⟩
  have hg₂_cont : Continuous g₂ := continuous_of_eqOn_Icc g₂ fun N ↦ ⟨(L N).2.2, hagree₂ N⟩
  have hm := nonneg_params_of_mem_admissibleClass (f 0).2
  have hftc₁ : ∀ x : ℝ, g₁ x - g₁ 0 = ∫ u in (0 : ℝ)..x, g₂ u := fun x ↦ by
    have hint_n : ∀ n : ℕ,
        ∫ u in (0 : ℝ)..x, iteratedDeriv 2 (f (φ n)).1 u =
          deriv (f (φ n)).1 x - deriv (f (φ n)).1 0 := fun n ↦ by
      have hmem := (mem_admissibleClass_iff).mp (f (φ n)).2
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
                      exact (hmem.1.differentiable_deriv_two u).hasDerivAt)
        ((hmem.1.continuous_iteratedDeriv' 2).intervalIntegrable 0 x)
    have hlim_int : Tendsto (fun n ↦ ∫ u in (0 : ℝ)..x, iteratedDeriv 2 (f (φ n)).1 u)
        atTop (𝓝 (∫ u in (0 : ℝ)..x, g₂ u)) := by
      refine tendsto_intervalIntegral_of_dominated_convergence
        (fun n ↦ iteratedDeriv 2 (f (φ n)).1) g₂ m₂ 0 x
        (fun n ↦ ((mem_admissibleClass_iff).mp (f (φ n)).2).1.continuous_iteratedDeriv' 2)
        (fun n u _ ↦ ?_) (fun u _ ↦ hpt₂ u)
      have hmem := (mem_admissibleClass_iff).mp (f (φ n)).2
      rw [abs_of_nonneg (hmem.2.2.2.1 u).1]
      exact (hmem.2.2.2.1 u).2
    simp_rw [hint_n] at hlim_int
    exact tendsto_nhds_unique ((hpt₁ x).sub (hpt₁ 0)) hlim_int
  have hftc₀ : ∀ x : ℝ, g₀ x - g₀ 0 = ∫ u in (0 : ℝ)..x, g₁ u := fun x ↦ by
    have hint_n : ∀ n : ℕ,
        ∫ u in (0 : ℝ)..x, deriv (f (φ n)).1 u = (f (φ n)).1 x - (f (φ n)).1 0 := fun n ↦ by
      have hmem := (mem_admissibleClass_iff).mp (f (φ n)).2
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hmem.1.differentiable (by decide) u).hasDerivAt)
        ((hmem.1.continuous_deriv (by decide)).intervalIntegrable 0 x)
    have hN_bdd : ∀ u ∈ Set.uIcc 0 x, |u| ≤ (natIdx x : ℝ) + 1 := fun u hu ↦
      abs_le.mpr (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ (mem_IccDom_natIdx x) hu)
    have hlim_int : Tendsto (fun n ↦ ∫ u in (0 : ℝ)..x, deriv (f (φ n)).1 u)
        atTop (𝓝 (∫ u in (0 : ℝ)..x, g₁ u)) := by
      refine tendsto_intervalIntegral_of_dominated_convergence
        (fun n ↦ deriv (f (φ n)).1) g₁ (m₁ + m₂ * ((natIdx x : ℝ) + 1)) 0 x
        (fun n ↦ ((mem_admissibleClass_iff).mp (f (φ n)).2).1.continuous_deriv (by decide))
        (fun n u hu ↦ ?_) (fun u _ ↦ hpt₁ u)
      linarith [abs_deriv_le_of_mem_admissibleClass (f (φ n)).2 u,
        mul_le_mul_of_nonneg_left (hN_bdd u hu) hm.2.2]
    simp_rw [hint_n] at hlim_int
    exact tendsto_nhds_unique ((hpt₀ x).sub (hpt₀ 0)) hlim_int
  have hg₀_deriv : ∀ x : ℝ, HasDerivAt g₀ (g₁ x) x := fun x ↦ by
    rw [show g₀ = fun t ↦ g₀ 0 + ∫ u in (0 : ℝ)..t, g₁ u by ext t; linarith [hftc₀ t]]
    simpa using (intervalIntegral.integral_hasDerivAt_right (hg₁_cont.intervalIntegrable 0 x)
      hg₁_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg₁_cont.continuousAt).const_add (g₀ 0)
  have hg₁_deriv : ∀ x : ℝ, HasDerivAt g₁ (g₂ x) x := fun x ↦ by
    rw [show g₁ = fun t ↦ g₁ 0 + ∫ u in (0 : ℝ)..t, g₂ u by ext t; linarith [hftc₁ t]]
    simpa using (intervalIntegral.integral_hasDerivAt_right (hg₂_cont.intervalIntegrable 0 x)
      hg₂_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg₂_cont.continuousAt).const_add (g₁ 0)
  have hderiv_g₀ : deriv g₀ = g₁ := funext fun x ↦ (hg₀_deriv x).deriv
  have hderiv2_g₀ : iteratedDeriv 2 g₀ = g₂ := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_g₀]; exact (hg₁_deriv x).deriv
  have hg₀_c2 : ContDiff ℝ 2 g₀ := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hg₀_deriv x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [hderiv_g₀, contDiff_one_iff_deriv]
    exact ⟨fun x ↦ (hg₁_deriv x).differentiableAt, by
      rw [show deriv g₁ = g₂ from funext fun x ↦ (hg₁_deriv x).deriv]; exact hg₂_cont⟩
  have hg₀_mem : g₀ ∈ admissibleClass m₀ m₁ m₂ m₃ := by
    rw [mem_admissibleClass_iff]
    refine ⟨hg₀_c2,
      le_of_tendsto' (hpt₀ 0).abs (fun n ↦
        ((mem_admissibleClass_iff).mp (f (φ n)).2).2.1), ?_, ?_, ?_⟩
    · rw [hderiv_g₀]
      exact le_of_tendsto' (hpt₁ 0).abs (fun n ↦
        ((mem_admissibleClass_iff).mp (f (φ n)).2).2.2.1)
    · intro x; rw [hderiv2_g₀]
      exact ⟨ge_of_tendsto' (hpt₂ x) (fun n ↦
        (((mem_admissibleClass_iff).mp (f (φ n)).2).2.2.2.1 x).1),
        le_of_tendsto' (hpt₂ x) (fun n ↦
        (((mem_admissibleClass_iff).mp (f (φ n)).2).2.2.2.1 x).2)⟩
    · intro x y; rw [hderiv2_g₀]
      exact le_of_tendsto' ((hpt₂ x).sub (hpt₂ y)).abs (fun n ↦
        ((mem_admissibleClass_iff).mp (f (φ n)).2).2.2.2.2 x y)
  refine ⟨(⟨g₀, hg₀_mem⟩ : AdmissibleFn m₀ m₁ m₂ m₃), Set.mem_univ _, φ, hφ_mono, ?_⟩
  rw [tendsto_iff_forall_tendsto_restrictIcc]
  intro N
  have hLN : restrictIcc N g₀ hg₀_c2.continuous = (L N).1 := by
    ext x; exact hagree₀ N x
  rw [hLN]
  exact (hlim_N N).1

/-- Product type `Fin k → AdmissibleFn m₀ m₁ m₂ m₃` of `k`-tuples of admissible functions,
equipped with the product metric and compact topology. -/
abbrev AdmissibleTuple (k : ℕ) (m₀ m₁ m₂ m₃ : ℝ) : Type :=
  Fin k → AdmissibleFn m₀ m₁ m₂ m₃

/-- The orthogonal group `Matrix.orthogonalGroup (Fin k) ℝ` is compact. -/
theorem compactSpace_orthogonalGroup (k : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin k) ℝ) := by
  rw [← isCompact_univ_iff]
  have hS_closed : IsClosed
      (Matrix.orthogonalGroup (Fin k) ℝ : Set (Matrix (Fin k) (Fin k) ℝ)) := by
    have heq : (Matrix.orthogonalGroup (Fin k) ℝ : Set (Matrix (Fin k) (Fin k) ℝ)) =
        {U : Matrix (Fin k) (Fin k) ℝ | U * Uᵀ = 1} := by
      ext U; exact SetLike.mem_coe.trans (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ)
    rw [heq]
    exact isClosed_singleton.preimage (continuous_id.matrix_mul continuous_id.matrix_transpose)
  let B : Set (Matrix (Fin k) (Fin k) ℝ) :=
    Set.pi Set.univ fun _ : Fin k ↦ Set.pi Set.univ fun _ : Fin k ↦ Metric.closedBall (0 : ℝ) 1
  have hB_comp : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have hSB : (Matrix.orthogonalGroup (Fin k) ℝ : Set (Matrix (Fin k) (Fin k) ℝ)) ⊆ B := by
    intro U hU i _ j _
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    simpa [Real.norm_eq_abs] using entry_norm_bound_of_unitary hU i j
  have hcomp : IsCompact (Matrix.orthogonalGroup (Fin k) ℝ : Set (Matrix (Fin k) (Fin k) ℝ)) :=
    IsCompact.of_isClosed_subset hB_comp hS_closed hSB
  exact isCompact_iff_compactSpace.mp hcomp |>.isCompact_univ

end Compactness

/-! ### Part 3: Convergence of proximal maps, continuity of objectives, and closedness -/

section ContinuityAndClosedness

private lemma deriv_add_proximalMap_eq' {m₀ m₁ m₂ m₃ : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ admissibleClass m₀ m₁ m₂ m₃) (s : ℝ) :
    deriv f (TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 s) +
      TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 s = s := by
  have hplc := isProperLscConvex_coe_of_mem_admissibleClass hf
  set p := TauCeti.proximalMap (fun t ↦ (f t : EReal)) 1 s
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hplc.isProper hplc.convex_epigraph
    hplc.lowerSemicontinuous one_pos s
  simp only [NNReal.coe_one, inv_one, one_smul] at hsub
  have hineq : ∀ t : ℝ, f p + (t - p) * (s - p) ≤ f t := fun t ↦ by
    have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ ℝ) f).mp hsub t
    change f p + inner ℝ (t - p) (s - p) ≤ f t at h1
    rw [RCLike.inner_apply, conj_trivial] at h1
    linarith
  have hmin : IsLocalMin (fun t : ℝ ↦ f t - (s - p) * t) p :=
    Filter.Eventually.of_forall fun t ↦ by dsimp only; linarith [hineq t]
  have hdiff : DifferentiableAt ℝ f p :=
    ((mem_admissibleClass_iff.mp hf).1.differentiable (by decide)) p
  have hd : HasDerivAt (fun t : ℝ ↦ f t - (s - p) * t) (deriv f p - (s - p)) p := by
    simpa using hdiff.hasDerivAt.fun_sub ((hasDerivAt_id p).const_mul (s - p))
  linarith [hmin.hasDerivAt_eq_zero hd]

private lemma diff_quot_sub_deriv_le {m₀ m₁ m₂ m₃ : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ admissibleClass m₀ m₁ m₂ m₃) (p h : ℝ) (hh : 0 < h) :
    |(f (p + h) - f p) / h - deriv f p| ≤ m₂ * h := by
  have hmem := (mem_admissibleClass_iff).mp hf
  have hm₂ : 0 ≤ m₂ := (nonneg_params_of_mem_admissibleClass hf).2.2
  have hdiff1 : Differentiable ℝ f := hmem.1.differentiable (by decide)
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f (by linarith : p < p + h)
    hdiff1.continuous.continuousOn (fun x _ ↦ (hdiff1 x).differentiableWithinAt)
  rw [show p + h - p = h by ring] at hslope
  rw [← hslope]
  have hbound : ∀ u ∈ Set.univ, ‖deriv (deriv f) u‖ ≤ m₂ := fun u _ ↦ by
    have hd2 : iteratedDeriv 2 f u = deriv (deriv f) u := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [Real.norm_eq_abs, ← hd2, abs_of_nonneg (hmem.2.2.2.1 u).1]
    exact (hmem.2.2.2.1 u).2
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ hmem.1.differentiable_deriv_two u) hbound convex_univ
    (Set.mem_univ p) (Set.mem_univ ξ)
  simp only [Real.norm_eq_abs] at hlip
  have hξ_abs : |ξ - p| ≤ h := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  exact hlip.trans (mul_le_mul_of_nonneg_left hξ_abs hm₂)

private lemma tendsto_deriv_apply_of_tendsto {m₀ m₁ m₂ m₃ : ℝ}
    {f : ℕ → AdmissibleFn m₀ m₁ m₂ m₃} {f₀ : AdmissibleFn m₀ m₁ m₂ m₃}
    (hf : Tendsto f atTop (𝓝 f₀)) (p : ℝ) :
    Tendsto (fun n ↦ deriv (f n).1 p) atTop (𝓝 (deriv f₀.1 p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hm₂ : 0 ≤ m₂ := (nonneg_params_of_mem_admissibleClass f₀.2).2.2
  set h : ℝ := ε / (3 * (m₂ + 1))
  have hh : 0 < h := by positivity
  have hm₂h : m₂ * h ≤ ε / 3 := by
    have h1 : m₂ ≤ m₂ + 1 := by linarith
    have h2 : m₂ * ε ≤ (m₂ + 1) * ε := mul_le_mul_of_nonneg_right h1 hε.le
    dsimp [h]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_apply_of_tendsto_admissibleFn hf (p + h)) (h * (ε / 6)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_apply_of_tendsto_admissibleFn hf p) (h * (ε / 6)) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  obtain ⟨h1a, h1b⟩ := abs_le.mp (diff_quot_sub_deriv_le (f n).2 p h hh)
  obtain ⟨h2a, h2b⟩ := abs_le.mp (diff_quot_sub_deriv_le f₀.2 p h hh)
  have hq1 := hN₁ n ((le_max_left N₁ N₂).trans hn)
  have hq2 := hN₂ n ((le_max_right N₁ N₂).trans hn)
  rw [Real.dist_eq] at hq1 hq2
  have hdiff_q : |((f n).1 (p + h) - (f n).1 p) / h - (f₀.1 (p + h) - f₀.1 p) / h| < ε / 3 := by
    rw [show ((f n).1 (p + h) - (f n).1 p) / h - (f₀.1 (p + h) - f₀.1 p) / h =
        (((f n).1 (p + h) - f₀.1 (p + h)) - ((f n).1 p - f₀.1 p)) / h by ring,
      abs_div, abs_of_pos hh, div_lt_iff₀ hh]
    have htri := abs_sub ((f n).1 (p + h) - f₀.1 (p + h)) ((f n).1 p - f₀.1 p)
    linarith
  obtain ⟨hqa, hqb⟩ := abs_lt.mp hdiff_q
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Pointwise convergence of the proximal map `TauCeti.proximalMap (fun t ↦ (fₙ t : EReal)) 1 s`
under convergence `fₙ → f₀` in `AdmissibleFn m₀ m₁ m₂ m₃`. -/
theorem tendsto_proximalMap_of_tendsto {m₀ m₁ m₂ m₃ : ℝ}
    {f : ℕ → AdmissibleFn m₀ m₁ m₂ m₃} {f₀ : AdmissibleFn m₀ m₁ m₂ m₃}
    (hf : Tendsto f atTop (𝓝 f₀)) (s : ℝ) :
    Tendsto (fun n ↦ TauCeti.proximalMap (fun t ↦ ((f n).1 t : EReal)) 1 s) atTop
      (𝓝 (TauCeti.proximalMap (fun t ↦ (f₀.1 t : EReal)) 1 s)) := by
  set p := TauCeti.proximalMap (fun t ↦ (f₀.1 t : EReal)) 1 s
  have hp₀ := deriv_add_proximalMap_eq' f₀.2 s
  have hle : ∀ n : ℕ,
      |TauCeti.proximalMap (fun t ↦ ((f n).1 t : EReal)) 1 s - p| ≤
        |deriv (f n).1 p - deriv f₀.1 p| := fun n ↦ by
    set pₙ := TauCeti.proximalMap (fun t ↦ ((f n).1 t : EReal)) 1 s
    have hpₙ := deriv_add_proximalMap_eq' (f n).2 s
    have hmem := (mem_admissibleClass_iff).mp (f n).2
    have hmono : Monotone (deriv (f n).1) :=
      monotone_of_deriv_nonneg hmem.1.differentiable_deriv_two fun x ↦ by
        have hd2 : iteratedDeriv 2 (f n).1 x = deriv (deriv (f n).1) x := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [← hd2]
        exact (hmem.2.2.2.1 x).1
    rcases le_total p pₙ with hle_p | hge_p
    · have hd : deriv (f n).1 p ≤ deriv (f n).1 pₙ := hmono hle_p
      rw [abs_of_nonneg (sub_nonneg.mpr hle_p)]
      exact (by linarith : pₙ - p ≤ deriv f₀.1 p - deriv (f n).1 p).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)
    · have hd : deriv (f n).1 pₙ ≤ deriv (f n).1 p := hmono hge_p
      rw [abs_of_nonpos (sub_nonpos.mpr hge_p)]
      exact (by linarith : -(pₙ - p) ≤ deriv (f n).1 p - deriv f₀.1 p).trans (le_abs_self _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_deriv_apply_of_tendsto hf p))
  simp [Real.norm_eq_abs, hle n]

private lemma tendsto_curveFromRealTuple_of_tendsto {k : ℕ} {m₀ m₁ m₂ m₃ : ℝ}
    {f : ℕ → AdmissibleTuple k m₀ m₁ m₂ m₃} {f₀ : AdmissibleTuple k m₀ m₁ m₂ m₃}
    (hf : Tendsto f atTop (𝓝 f₀)) {s : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun n ↦ curveFromRealTuple (fun i ↦ (f n i).1) (s n)) atTop
      (𝓝 (curveFromRealTuple (fun i ↦ (f₀ i).1) s₀)) := by
  have heq1 : (fun n ↦ curveFromRealTuple (fun i ↦ (f n i).1) (s n)) =
      fun n ↦ WithLp.toLp 2 fun i ↦
        TauCeti.proximalMap (fun t ↦ ((f n i).1 t : EReal)) 1 (s n) := by
    ext n i
    rw [curveFromRealTuple_apply_ofLp,
      show coeTuple (fun j ↦ (f n j).1) i = fun t ↦ ((f n i).1 t : EReal) from
        funext (coeTuple_apply _ i)]
  have heq2 : curveFromRealTuple (fun i ↦ (f₀ i).1) s₀ =
      WithLp.toLp 2 fun i ↦
        TauCeti.proximalMap (fun t ↦ ((f₀ i).1 t : EReal)) 1 s₀ := by
    ext i
    rw [curveFromRealTuple_apply_ofLp,
      show coeTuple (fun j ↦ (f₀ j).1) i = fun t ↦ ((f₀ i).1 t : EReal) from
        funext (coeTuple_apply _ i)]
  rw [heq1, heq2]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).tendsto _ |>.comp
    (tendsto_pi_nhds.mpr fun i ↦ ?_)
  have hfi : Tendsto (fun n ↦ f n i) atTop (𝓝 (f₀ i)) := (tendsto_pi_nhds.mp hf) i
  have hp0 := tendsto_proximalMap_of_tendsto hfi s₀
  have hle : ∀ n : ℕ,
      |TauCeti.proximalMap (fun t ↦ ((f n i).1 t : EReal)) 1 (s n) -
        TauCeti.proximalMap (fun t ↦ ((f₀ i).1 t : EReal)) 1 s₀| ≤
        |s n - s₀| +
          |TauCeti.proximalMap (fun t ↦ ((f n i).1 t : EReal)) 1 s₀ -
            TauCeti.proximalMap (fun t ↦ ((f₀ i).1 t : EReal)) 1 s₀| := fun n ↦ by
    have hlip := (lipschitzWith_one_proximalMap (f n i).2).dist_le_mul (s n) s₀
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hlip
    have htri := abs_sub_le
      (TauCeti.proximalMap (fun t ↦ ((f n i).1 t : EReal)) 1 (s n))
      (TauCeti.proximalMap (fun t ↦ ((f n i).1 t : EReal)) 1 s₀)
      (TauCeti.proximalMap (fun t ↦ ((f₀ i).1 t : EReal)) 1 s₀)
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun n ↦ |s n - s₀| +
      |TauCeti.proximalMap (fun t ↦ ((f n i).1 t : EReal)) 1 s₀ -
        TauCeti.proximalMap (fun t ↦ ((f₀ i).1 t : EReal)) 1 s₀|) atTop (𝓝 (0 + 0)) :=
    Tendsto.add (by simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hs)
      (by simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hp0)
  rw [add_zero] at hzero
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
  simpa [Real.norm_eq_abs] using hle n

private lemma tendsto_apply_tuple_of_tendsto {k : ℕ} {m₀ m₁ m₂ m₃ : ℝ}
    {f : ℕ → AdmissibleTuple k m₀ m₁ m₂ m₃} {f₀ : AdmissibleTuple k m₀ m₁ m₂ m₃}
    (hf : Tendsto f atTop (𝓝 f₀)) (i : Fin k) {x : ℕ → ℝ} {x₀ : ℝ}
    (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ (f n i).1 (x n)) atTop (𝓝 ((f₀ i).1 x₀)) := by
  have hfi : Tendsto (fun n ↦ f n i) atTop (𝓝 (f₀ i)) := (tendsto_pi_nhds.mp hf) i
  have hm := nonneg_params_of_mem_admissibleClass (f₀ i).2
  have hx0 := tendsto_apply_of_tendsto_admissibleFn hfi x₀
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hx 1 one_pos
  set L : ℝ := m₁ + m₂ * (|x₀| + 1)
  have hL : 0 ≤ L := add_nonneg hm.2.1 (mul_nonneg hm.2.2 (by positivity))
  have hL1 : 0 < L + 1 := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx (ε / (2 * (L + 1))) (div_pos hε (by positivity))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hx0 (ε / 2) (half_pos hε)
  refine ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hn0 : |x n - x₀| < 1 := by
    simpa [Real.dist_eq] using hN₀ n ((le_max_left N₀ _).trans hn)
  have hn1 : |x n - x₀| < ε / (2 * (L + 1)) := by
    simpa [Real.dist_eq] using hN₁ n ((le_max_right N₀ _ |>.trans' (le_max_left N₁ N₂)).trans hn)
  have hn2 : |(f n i).1 x₀ - (f₀ i).1 x₀| < ε / 2 := by
    simpa [Real.dist_eq] using hN₂ n ((le_max_right N₀ _ |>.trans' (le_max_right N₁ N₂)).trans hn)
  have hdiff := ((mem_admissibleClass_iff).mp (f n i).2).1.differentiable (by decide)
  have hbound : ∀ u ∈ Metric.closedBall x₀ 1, ‖deriv (f n i).1 u‖ ≤ L := fun u hu ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq] at hu
    rw [Real.norm_eq_abs]
    obtain ⟨ha, hb⟩ := abs_le.mp hu
    have hu_abs : |u| ≤ |x₀| + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le x₀], by linarith [le_abs_self x₀]⟩
    linarith [abs_deriv_le_of_mem_admissibleClass (f n i).2 u,
      mul_le_mul_of_nonneg_left hu_abs hm.2.2]
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ hdiff u) hbound
    (convex_closedBall x₀ 1) (Metric.mem_closedBall_self zero_le_one)
    (Metric.mem_closedBall.mpr (by simpa [Real.dist_eq] using hn0.le))
  simp only [Real.norm_eq_abs] at hlip
  have hstep1 : |(f n i).1 (x n) - (f n i).1 x₀| < ε / 2 := by
    have h1 : L * |x n - x₀| ≤ (L + 1) * |x n - x₀| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h2 : (L + 1) * |x n - x₀| < (L + 1) * (ε / (2 * (L + 1))) :=
      mul_lt_mul_of_pos_left hn1 hL1
    have h3 : (L + 1) * (ε / (2 * (L + 1))) = ε / 2 := by
      field_simp [hL1.ne']
    linarith
  have htri := abs_sub_le ((f n i).1 (x n)) ((f n i).1 x₀) ((f₀ i).1 x₀)
  linarith

private lemma tendsto_lossHReal_of_tendsto {k : ℕ} {m₀ m₁ m₂ m₃ : ℝ}
    {f : ℕ → AdmissibleTuple k m₀ m₁ m₂ m₃} {f₀ : AdmissibleTuple k m₀ m₁ m₂ m₃}
    (hf : Tendsto f atTop (𝓝 f₀))
    {x : ℕ → EuclideanSpace ℝ (Fin k)} {x₀ : EuclideanSpace ℝ (Fin k)}
    (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ lossHReal (fun i ↦ (f n i).1) (x n)) atTop
      (𝓝 (lossHReal (fun i ↦ (f₀ i).1) x₀)) := by
  simp only [lossHReal_apply]
  have hsum_cont : Continuous (fun v : Fin k → ℝ ↦ ∑ i : Fin k, v i) :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i
  have hsum := hsum_cont.tendsto _ |>.comp (tendsto_pi_nhds.mpr fun i ↦
    tendsto_apply_tuple_of_tendsto hf i
      ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).tendsto x₀ |>.comp hx))
  exact hsum.sub ((continuous_multiCost k).tendsto x₀ |>.comp hx)

private lemma tendsto_lossIntegrand_of_tendsto {k : ℕ} {m₀ m₁ m₂ m₃ : ℝ} (lam : ℝ)
    {f : ℕ → AdmissibleTuple k m₀ m₁ m₂ m₃} {f₀ : AdmissibleTuple k m₀ m₁ m₂ m₃}
    (hf : Tendsto f atTop (𝓝 f₀))
    {x : ℕ → EuclideanSpace ℝ (Fin k)} {x₀ : EuclideanSpace ℝ (Fin k)}
    (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ lossIntegrand lam (fun i ↦ (f n i).1) (x n)) atTop
      (𝓝 (lossIntegrand lam (fun i ↦ (f₀ i).1) x₀)) := by
  simp only [lossIntegrand_apply]
  refine (tendsto_lossHReal_of_tendsto hf hx).add (Tendsto.const_mul lam ?_)
  have hcurve := tendsto_curveFromRealTuple_of_tendsto hf
    ((continuous_diagSum k).tendsto x₀ |>.comp hx)
  exact ((hx.sub hcurve).norm).pow 2

/-- Continuity of the population/empirical objective `f ↦ lossObjective μ lam (fun i ↦ (f i).1)`
on `AdmissibleTuple k m₀ m₁ m₂ m₃`. -/
theorem continuous_lossObjective {k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin k))}
    [IsFiniteMeasure μ] (m₀ m₁ m₂ m₃ lam : ℝ)
    (hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2) μ) :
    Continuous (fun f : AdmissibleTuple k m₀ m₁ m₂ m₃ ↦
      lossObjective μ lam (fun i ↦ (f i).1)) := by
  rw [continuous_iff_seqContinuous]
  intro f f₀ hf
  simp_rw [lossObjective_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp_rw [lossIntegrand_eq_zero_of_fin_zero, integral_zero]
    exact tendsto_const_nhds
  · obtain ⟨hm₀, hm₁, hm₂⟩ := nonneg_params_of_mem_admissibleClass (f₀ ⟨0, hk⟩).2
    set C : ℝ := (k : ℝ) * (m₀ + m₁) + |lam| * (4 * (k : ℝ) * m₁ ^ 2) +
      (m₁ + m₂ + ((k : ℝ) + 1) / 2 + |lam| * (2 + 4 * (k : ℝ) ^ 2))
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x ↦ C * (1 + ‖x‖ ^ 2))
      (fun n ↦ (continuous_lossIntegrand lam fun i ↦ (f n i).2).aestronglyMeasurable)
      (((integrable_const (1 : ℝ)).add hint_sq).const_mul C)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs]
      exact abs_lossIntegrand_le_quad_explicit hm₀ hm₁ hm₂ lam (fun i ↦ (f n i).2) x
    · exact tendsto_lossIntegrand_of_tendsto lam hf tendsto_const_nhds

/-- Continuity of the Task 2 orthogonal objective
`(U, f) ↦ orthoLossObjective μ lam U (fun i ↦ (f i).1)` on
`Matrix.orthogonalGroup (Fin k) ℝ × AdmissibleTuple k m₀ m₁ m₂ m₃`. -/
theorem continuous_orthoLossObjective {k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin k))}
    [IsFiniteMeasure μ] (m₀ m₁ m₂ m₃ lam : ℝ)
    (hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2) μ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin k) ℝ × AdmissibleTuple k m₀ m₁ m₂ m₃ ↦
      orthoLossObjective μ lam p.1 (fun i ↦ (p.2 i).1)) := by
  have hfcM : FirstCountableTopology (Matrix (Fin k) (Fin k) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin k → Fin k → ℝ))
  have hfcO : FirstCountableTopology (Matrix.orthogonalGroup (Fin k) ℝ) :=
    @TopologicalSpace.firstCountableTopology_induced _ (Matrix (Fin k) (Fin k) ℝ) _ _ Subtype.val
  rw [continuous_iff_seqContinuous]
  intro p p₀ hp
  simp_rw [orthoLossObjective_def]
  have hU : Tendsto (fun n ↦ (p n).1) atTop (𝓝 p₀.1) := continuous_fst.tendsto _ |>.comp hp
  have hf : Tendsto (fun n ↦ (p n).2) atTop (𝓝 p₀.2) := continuous_snd.tendsto _ |>.comp hp
  have hortho : ∀ x : EuclideanSpace ℝ (Fin k),
      Tendsto (fun n ↦ orthoAct (p n).1 x) atTop (𝓝 (orthoAct p₀.1 x)) := fun x ↦ by
    rw [show (fun n ↦ orthoAct (p n).1 x) =
        fun n ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin k, (p n).1.1 i j * x.ofLp j by
      ext n i; rw [orthoAct_apply_ofLp]]
    rw [show orthoAct p₀.1 x =
        WithLp.toLp 2 fun i ↦ ∑ j : Fin k, p₀.1.1 i j * x.ofLp j by
      ext i; rw [orthoAct_apply_ofLp]]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).tendsto _ |>.comp
      (tendsto_pi_nhds.mpr fun i ↦ ?_)
    have hsum_cont : Continuous (fun v : Fin k → ℝ ↦ ∑ j : Fin k, v j * x.ofLp j) :=
      continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).mul continuous_const
    have hmat : Tendsto (fun n ↦ (p n).1.1) atTop (𝓝 p₀.1.1) :=
      continuous_subtype_val.tendsto _ |>.comp hU
    exact hsum_cont.tendsto _ |>.comp ((tendsto_pi_nhds.mp hmat) i)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp_rw [lossIntegrand_eq_zero_of_fin_zero, integral_zero]
    exact tendsto_const_nhds
  · obtain ⟨hm₀, hm₁, hm₂⟩ := nonneg_params_of_mem_admissibleClass (p₀.2 ⟨0, hk⟩).2
    set C : ℝ := (k : ℝ) * (m₀ + m₁) + |lam| * (4 * (k : ℝ) * m₁ ^ 2) +
      (m₁ + m₂ + ((k : ℝ) + 1) / 2 + |lam| * (2 + 4 * (k : ℝ) ^ 2))
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x ↦ C * (1 + ‖x‖ ^ 2))
      (fun n ↦ ((continuous_lossIntegrand lam fun i ↦ ((p n).2 i).2).comp
        (continuous_orthoAct (p n).1)).aestronglyMeasurable)
      (((integrable_const (1 : ℝ)).add hint_sq).const_mul C)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs]
      have h1 := abs_lossIntegrand_le_quad_explicit hm₀ hm₁ hm₂ lam
        (fun i ↦ ((p n).2 i).2) (orthoAct (p n).1 x)
      rwa [norm_orthoAct] at h1
    · exact tendsto_lossIntegrand_of_tendsto lam hf (hortho x)

/-- The duality constraint
`{f : AdmissibleTuple k m₀ m₁ m₂ m₃ | IsInDuality (coeTuple fun i ↦ (f i).1)}`
is closed in `AdmissibleTuple k m₀ m₁ m₂ m₃`. -/
theorem isClosed_isInDuality (k : ℕ) (m₀ m₁ m₂ m₃ : ℝ) :
    IsClosed {f : AdmissibleTuple k m₀ m₁ m₂ m₃ | IsInDuality (coeTuple fun i ↦ (f i).1)} := by
  have heq : {f : AdmissibleTuple k m₀ m₁ m₂ m₃ | IsInDuality (coeTuple fun i ↦ (f i).1)} =
      ⋂ x : EuclideanSpace ℝ (Fin k),
        {f : AdmissibleTuple k m₀ m₁ m₂ m₃ | 0 ≤ lossHReal (fun i ↦ (f i).1) x} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, isInDuality_def, lossH_coeTuple,
      ← EReal.coe_zero, EReal.coe_le_coe_iff]
    refine and_iff_right fun i ↦ ?_
    rw [show coeTuple (fun j ↦ (f j).1) i = fun t ↦ ((f i).1 t : EReal) from
      funext (coeTuple_apply _ i)]
    exact isProperLscConvex_coe_of_mem_admissibleClass (f i).2
  rw [heq]
  refine isClosed_iInter fun x ↦ ?_
  have hcont : Continuous (fun f : AdmissibleTuple k m₀ m₁ m₂ m₃ ↦
      lossHReal (fun i ↦ (f i).1) x) := by
    rw [continuous_iff_seqContinuous]
    intro f f₀ hf
    exact tendsto_lossHReal_of_tendsto hf tendsto_const_nhds
  exact isClosed_Ici.preimage hcont

/-- The $c$-conjugacy constraint
`{f : AdmissibleTuple k m₀ m₁ m₂ m₃ | IsCConjugate (coeTuple fun i ↦ (f i).1)}` is closed in
`AdmissibleTuple k m₀ m₁ m₂ m₃`. -/
theorem isClosed_isCConjugate (k : ℕ) (m₀ m₁ m₂ m₃ : ℝ) :
    IsClosed {f : AdmissibleTuple k m₀ m₁ m₂ m₃ | IsCConjugate (coeTuple fun i ↦ (f i).1)} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have huniv : {f : AdmissibleTuple 0 m₀ m₁ m₂ m₃ |
        IsCConjugate (coeTuple fun i ↦ (f i).1)} = Set.univ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, isCConjugate_def]
      exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    rw [huniv]
    exact isClosed_univ
  · rw [← isSeqClosed_iff_isClosed]
    intro f f₀ hf_mem hf_lim
    have hdual₀ : IsInDuality (coeTuple fun i ↦ (f₀ i).1) :=
      (isClosed_isInDuality k m₀ m₁ m₂ m₃).isSeqClosed (fun n ↦ (hf_mem n).isInDuality) hf_lim
    have hid₀ : ∀ s : ℝ, diagSum (curveFromTuple (coeTuple fun i ↦ (f₀ i).1) s) = s := by
      intro s
      have hid_n : ∀ n : ℕ, diagSum (curveFromRealTuple (fun i ↦ (f n i).1) s) = s := fun n ↦ by
        rw [curveFromRealTuple_def]
        exact diagSum_curveFromTuple_eq_of_isCConjugate hk (hf_mem n) s
      have hcurve := tendsto_curveFromRealTuple_of_tendsto hf_lim (tendsto_const_nhds (x := s))
      have hdiag : Tendsto (fun n ↦ diagSum (curveFromRealTuple (fun i ↦ (f n i).1) s))
          atTop (𝓝 (diagSum (curveFromRealTuple (fun i ↦ (f₀ i).1) s))) :=
        (continuous_diagSum k).tendsto _ |>.comp hcurve
      simp_rw [hid_n] at hdiag
      rw [← curveFromRealTuple_def]
      exact tendsto_nhds_unique hdiag tendsto_const_nhds
    have hne₀ : (zeroSetGamma (coeTuple fun i ↦ (f₀ i).1)).Nonempty := by
      refine ⟨curveFromRealTuple (fun i ↦ (f₀ i).1) 0, ?_⟩
      rw [mem_zeroSetGamma_iff, lossH_coeTuple, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
      have hzero_n : ∀ n : ℕ,
          lossHReal (fun i ↦ (f n i).1) (curveFromRealTuple (fun i ↦ (f n i).1) 0) = 0 :=
        fun n ↦ by
          have hmem := curveFromTuple_mem_zeroSetGamma_of_isCConjugate hk (hf_mem n) 0
          rw [mem_zeroSetGamma_iff, ← curveFromRealTuple_def, lossH_coeTuple, ← EReal.coe_zero,
            EReal.coe_eq_coe_iff] at hmem
          exact hmem
      have hcurve := tendsto_curveFromRealTuple_of_tendsto hf_lim (tendsto_const_nhds (x :=
        (0 : ℝ)))
      have hlim := tendsto_lossHReal_of_tendsto hf_lim hcurve
      simp_rw [hzero_n] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    exact isCConjugate_of_diagSum_curveFromTuple_and_nonempty hk hdual₀ hid₀ hne₀

end ContinuityAndClosedness

/-! ### Part 4: Existence of minimizers (`Theorem \ref{existence}`) and Task 2 extension -/

section ExistenceTheorems

private def refQuadTuple (k : ℕ) : Fin k → ℝ → ℝ :=
  fun _ t ↦ ((k : ℝ) - 1) * (t ^ 2 / 2)

private lemma refQuadTuple_mem_admissibleClass {k : ℕ} (hk : 1 ≤ k) {m₀ m₁ m₂ m₃ : ℝ}
    (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (hm₂ : (k : ℝ) - 1 ≤ m₂) (hm₃ : 0 ≤ m₃) (i : Fin k) :
    refQuadTuple k i ∈ admissibleClass m₀ m₁ m₂ m₃ := by
  have hk_ge : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  have hc2 : ContDiff ℝ 2 (refQuadTuple k i) :=
    ContDiff.mul contDiff_const ((contDiff_id.pow 2).div_const 2)
  have hd1 : deriv (refQuadTuple k i) = fun t ↦ ((k : ℝ) - 1) * t := by
    ext t
    have hhas : HasDerivAt (refQuadTuple k i) (((k : ℝ) - 1) * t) t := by
      rw [show refQuadTuple k i = fun u : ℝ ↦ ((k : ℝ) - 1) * (u ^ 2 / 2) from rfl]
      convert ((hasDerivAt_pow 2 t).div_const 2).const_mul ((k : ℝ) - 1) using 1
      ring
    exact hhas.deriv
  have hd2 : iteratedDeriv 2 (refQuadTuple k i) = fun _ ↦ (k : ℝ) - 1 := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    simp
  rw [mem_admissibleClass_iff]
  refine ⟨hc2, by simp [refQuadTuple, hm₀], by simp [hd1, hm₁],
    fun x ↦ by rw [hd2]; exact ⟨hk_ge, hm₂⟩,
    fun x y ↦ by rw [hd2]; simp only [sub_self, abs_zero]; positivity⟩

private lemma refQuadTuple_isCConjugate {k : ℕ} (hk : 1 ≤ k) :
    IsCConjugate (coeTuple (refQuadTuple k)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_ref : ∀ i : Fin k, refQuadTuple k i ∈ admissibleClass 0 0 ((k : ℝ) - 1) 0 :=
    fun i ↦ refQuadTuple_mem_admissibleClass hk le_rfl le_rfl le_rfl le_rfl i
  have hdual : IsInDuality (coeTuple (refQuadTuple k)) := by
    rw [isInDuality_def]
    refine ⟨fun i ↦ ?_, fun x ↦ ?_⟩
    · rw [show coeTuple (refQuadTuple k) i = fun t ↦ (refQuadTuple k i t : EReal) from
        funext (coeTuple_apply _ i)]
      exact isProperLscConvex_coe_of_mem_admissibleClass (hm_ref i)
    · rw [lossH_coeTuple, ← EReal.coe_zero, EReal.coe_le_coe_iff, lossHReal_apply]
      have hsum : ∑ i : Fin k, refQuadTuple k i (x.ofLp i) =
          ((k : ℝ) - 1) / 2 * ∑ i : Fin k, (x.ofLp i) ^ 2 := by
        dsimp only [refQuadTuple]
        rw [← Finset.mul_sum, ← Finset.sum_div]
        ring
      have h2c := two_mul_multiCost_eq x
      have hcs := sq_sum_le_card_mul_sum_sq' x
      rw [← norm_sq_eq_sum_sq] at hcs
      linarith
  have hid : ∀ s : ℝ, diagSum (curveFromTuple (coeTuple (refQuadTuple k)) s) = s := by
    intro s
    have hprox : ∀ i : Fin k,
        TauCeti.proximalMap (coeTuple (refQuadTuple k) i) 1 s = s / (k : ℝ) := fun i ↦ by
      rw [show coeTuple (refQuadTuple k) i = fun t ↦ (refQuadTuple k i t : EReal) from
        funext (coeTuple_apply _ i)]
      have hderiv_eq := deriv_add_proximalMap_eq' (hm_ref i) s
      set p := TauCeti.proximalMap (fun t ↦ (refQuadTuple k i t : EReal)) 1 s
      have hd : deriv (refQuadTuple k i) p = ((k : ℝ) - 1) * p := by
        have hhas : HasDerivAt (refQuadTuple k i) (((k : ℝ) - 1) * p) p := by
          rw [show refQuadTuple k i = fun u : ℝ ↦ ((k : ℝ) - 1) * (u ^ 2 / 2) from rfl]
          convert ((hasDerivAt_pow 2 p).div_const 2).const_mul ((k : ℝ) - 1) using 1
          ring
        exact hhas.deriv
      rw [hd] at hderiv_eq
      exact eq_div_of_mul_eq hk_pos.ne' (by linarith : p * (k : ℝ) = s)
    rw [diagSum_def]
    simp only [curveFromTuple_apply_ofLp, hprox, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ s hk_pos.ne'
  have hne : (zeroSetGamma (coeTuple (refQuadTuple k))).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_zeroSetGamma_iff, lossH_coeTuple, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
      lossHReal_apply]
    simp [refQuadTuple, multiCost_apply]
  exact isCConjugate_of_diagSum_curveFromTuple_and_nonempty hk hdual hid hne

private lemma nonempty_cConj_admissibleTuple {k : ℕ} {m₀ m₁ m₂ m₃ : ℝ}
    (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (hm₂ : (k : ℝ) - 1 ≤ m₂) (hm₃ : 0 ≤ m₃) :
    ({f : AdmissibleTuple k m₀ m₁ m₂ m₃ |
      IsCConjugate (coeTuple fun i ↦ (f i).1)}).Nonempty := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun i ↦ i.elim0, ?_⟩
    rw [Set.mem_ofPred_eq, isCConjugate_def]
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  · exact ⟨fun i ↦ ⟨refQuadTuple k i,
      refQuadTuple_mem_admissibleClass hk hm₀ hm₁ hm₂ hm₃ i⟩, refQuadTuple_isCConjugate hk⟩

private lemma nonempty_inDuality_admissibleTuple {k : ℕ} {m₀ m₁ m₂ m₃ : ℝ}
    (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (hm₂ : (k : ℝ) - 1 ≤ m₂) (hm₃ : 0 ≤ m₃) :
    ({f : AdmissibleTuple k m₀ m₁ m₂ m₃ |
      IsInDuality (coeTuple fun i ↦ (f i).1)}).Nonempty := by
  obtain ⟨f, hf⟩ := nonempty_cConj_admissibleTuple hm₀ hm₁ hm₂ hm₃
  exact ⟨f, hf.isInDuality⟩

/-- **Theorem `existence` (duality problem `\eqref{problem3d}`)** (`MonotoneCurve.tex:628-634`):
for any finite measure `μ` with finite second moment and `m₂ ≥ k - 1`, there exists a minimizer
of `lossObjective μ lam` over tuples in `admissibleClass m₀ m₁ m₂ m₃` in duality position. -/
theorem existence_duality {k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin k))} [IsFiniteMeasure μ]
    {m₀ m₁ m₂ m₃ lam : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (_hm₂_nn : 0 ≤ m₂)
    (hm₂ : (k : ℝ) - 1 ≤ m₂) (hm₃ : 0 ≤ m₃) (_hlam : 0 ≤ lam)
    (hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2) μ) :
    ∃ f : Fin k → ℝ → ℝ, IsDualityMinimizer μ lam (admissibleClass m₀ m₁ m₂ m₃) f := by
  set S : Set (AdmissibleTuple k m₀ m₁ m₂ m₃) :=
    {f | IsInDuality (coeTuple fun i ↦ (f i).1)}
  obtain ⟨f, hf_mem, hf_min⟩ := (isClosed_isInDuality k m₀ m₁ m₂ m₃).isCompact.exists_isMinOn
    (nonempty_inDuality_admissibleTuple hm₀ hm₁ hm₂ hm₃)
    (continuous_lossObjective m₀ m₁ m₂ m₃ lam hint_sq).continuousOn
  refine ⟨fun i ↦ (f i).1, ?_⟩
  rw [isDualityMinimizer_def]
  exact ⟨fun i ↦ (f i).2, hf_mem, fun h hh_adm hh_dual ↦
    hf_min (show (fun i ↦ ⟨h i, hh_adm i⟩) ∈ S from hh_dual)⟩

/-- **Theorem `existence` ($c$-conjugate problem `\eqref{problem3d-1}`)**
(`MonotoneCurve.tex:628-634`): for any finite measure `μ` with finite second moment and
`m₂ ≥ k - 1`, there exists a minimizer of `lossObjective μ lam` over $c$-conjugate tuples in
`admissibleClass m₀ m₁ m₂ m₃`. -/
theorem existence_cConj {k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin k))} [IsFiniteMeasure μ]
    {m₀ m₁ m₂ m₃ lam : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (_hm₂_nn : 0 ≤ m₂)
    (hm₂ : (k : ℝ) - 1 ≤ m₂) (hm₃ : 0 ≤ m₃) (_hlam : 0 ≤ lam)
    (hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2) μ) :
    ∃ f : Fin k → ℝ → ℝ, IsCConjMinimizer μ lam (admissibleClass m₀ m₁ m₂ m₃) f := by
  set S : Set (AdmissibleTuple k m₀ m₁ m₂ m₃) :=
    {f | IsCConjugate (coeTuple fun i ↦ (f i).1)}
  obtain ⟨f, hf_mem, hf_min⟩ := (isClosed_isCConjugate k m₀ m₁ m₂ m₃).isCompact.exists_isMinOn
    (nonempty_cConj_admissibleTuple hm₀ hm₁ hm₂ hm₃)
    (continuous_lossObjective m₀ m₁ m₂ m₃ lam hint_sq).continuousOn
  refine ⟨fun i ↦ (f i).1, ?_⟩
  rw [isCConjMinimizer_def]
  exact ⟨fun i ↦ (f i).2, hf_mem, fun h hh_adm hh_cconj ↦
    hf_min (show (fun i ↦ ⟨h i, hh_adm i⟩) ∈ S from hh_cconj)⟩

/-- Existence of a minimizer for the Task 2 orthogonal duality problem
`\eqref{problem3d-ortho}` over `U ∈ O(k)` and `f ∈ admissibleClass m₀ m₁ m₂ m₃` in duality. -/
theorem exists_orthoDuality_spec {k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin k))}
    [IsFiniteMeasure μ] {m₀ m₁ m₂ m₃ lam : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (_hm₂_nn : 0 ≤ m₂) (hm₂ : (k : ℝ) - 1 ≤ m₂) (hm₃ : 0 ≤ m₃) (_hlam : 0 ≤ lam)
    (hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2) μ) :
    ∃ (U : Matrix.orthogonalGroup (Fin k) ℝ) (f : Fin k → ℝ → ℝ),
      IsOrthoDualityMinimizer μ lam (admissibleClass m₀ m₁ m₂ m₃) U f := by
  have := compactSpace_orthogonalGroup k
  set S : Set (Matrix.orthogonalGroup (Fin k) ℝ × AdmissibleTuple k m₀ m₁ m₂ m₃) :=
    Set.univ ×ˢ {f : AdmissibleTuple k m₀ m₁ m₂ m₃ | IsInDuality (coeTuple fun i ↦ (f i).1)}
  obtain ⟨fRef, hfRef⟩ := nonempty_inDuality_admissibleTuple hm₀ hm₁ hm₂ hm₃
  obtain ⟨⟨U, f⟩, ⟨_, hf_mem⟩, hmin⟩ :=
    (isClosed_univ.prod (isClosed_isInDuality k m₀ m₁ m₂ m₃)).isCompact.exists_isMinOn
      ⟨(1, fRef), Set.mem_univ 1, hfRef⟩
      (continuous_orthoLossObjective m₀ m₁ m₂ m₃ lam hint_sq).continuousOn
  refine ⟨U, fun i ↦ (f i).1, ?_⟩
  rw [isOrthoDualityMinimizer_def]
  exact ⟨fun i ↦ (f i).2, hf_mem, fun V h hh_adm hh_dual ↦
    hmin (show (V, fun i ↦ ⟨h i, hh_adm i⟩) ∈ S from ⟨Set.mem_univ V, hh_dual⟩)⟩

/-- Existence of a minimizer for the Task 2 orthogonal $c$-conjugate problem
`\eqref{problem3d-ortho-1}` over `U ∈ O(k)` and $c$-conjugate `f ∈ admissibleClass m₀ m₁ m₂ m₃`. -/
theorem exists_orthoCConj_spec {k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin k))}
    [IsFiniteMeasure μ] {m₀ m₁ m₂ m₃ lam : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (_hm₂_nn : 0 ≤ m₂) (hm₂ : (k : ℝ) - 1 ≤ m₂) (hm₃ : 0 ≤ m₃) (_hlam : 0 ≤ lam)
    (hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2) μ) :
    ∃ (U : Matrix.orthogonalGroup (Fin k) ℝ) (f : Fin k → ℝ → ℝ),
      IsOrthoCConjMinimizer μ lam (admissibleClass m₀ m₁ m₂ m₃) U f := by
  have := compactSpace_orthogonalGroup k
  set S : Set (Matrix.orthogonalGroup (Fin k) ℝ × AdmissibleTuple k m₀ m₁ m₂ m₃) :=
    Set.univ ×ˢ {f : AdmissibleTuple k m₀ m₁ m₂ m₃ | IsCConjugate (coeTuple fun i ↦ (f i).1)}
  obtain ⟨fRef, hfRef⟩ := nonempty_cConj_admissibleTuple hm₀ hm₁ hm₂ hm₃
  obtain ⟨⟨U, f⟩, ⟨_, hf_mem⟩, hmin⟩ :=
    (isClosed_univ.prod (isClosed_isCConjugate k m₀ m₁ m₂ m₃)).isCompact.exists_isMinOn
      ⟨(1, fRef), Set.mem_univ 1, hfRef⟩
      (continuous_orthoLossObjective m₀ m₁ m₂ m₃ lam hint_sq).continuousOn
  refine ⟨U, fun i ↦ (f i).1, ?_⟩
  rw [isOrthoCConjMinimizer_def]
  exact ⟨fun i ↦ (f i).2, hf_mem, fun V h hh_adm hh_cconj ↦
    hmin (show (V, fun i ↦ ⟨h i, hh_adm i⟩) ∈ S from ⟨Set.mem_univ V, hh_cconj⟩)⟩

end ExistenceTheorems

/-! ### Part 5: Measurable empirical minimizer selection -/

section MeasurableEmpiricalSelection

/-- Borel measurable space on `AdmissibleFn m₀ m₁ m₂ m₃`. -/
instance instMeasurableSpaceAdmissibleFn (m₀ m₁ m₂ m₃ : ℝ) :
    MeasurableSpace (AdmissibleFn m₀ m₁ m₂ m₃) :=
  borel _

/-- `AdmissibleFn m₀ m₁ m₂ m₃` is a Borel space. -/
instance instBorelSpaceAdmissibleFn (m₀ m₁ m₂ m₃ : ℝ) :
    BorelSpace (AdmissibleFn m₀ m₁ m₂ m₃) :=
  ⟨rfl⟩

/-- The empirical probability measure `(1 / n) ∑_{m=1}^n δ_{x_m}` associated to a finite sample
`x : Fin n → EuclideanSpace ℝ (Fin k)`. -/
def empiricalSampleMeasure {k n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin k)) :
    Measure (EuclideanSpace ℝ (Fin k)) :=
  (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ (Fin k)))

theorem empiricalSampleMeasure_def {k n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin k)) :
    empiricalSampleMeasure x =
      (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ (Fin k))) :=
  (rfl)

private instance instIsFiniteMeasureEmpiricalSampleMeasure {k n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin k)) :
    IsFiniteMeasure (empiricalSampleMeasure x) := by
  rw [empiricalSampleMeasure_def]
  infer_instance

private lemma lossObjective_empiricalSampleMeasure {k n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin k)) {m₀ m₁ m₂ m₃ : ℝ} (lam : ℝ)
    (f : AdmissibleTuple k m₀ m₁ m₂ m₃) :
    lossObjective (empiricalSampleMeasure x) lam (fun i ↦ (f i).1) =
      (n : ℝ)⁻¹ * ∑ m : Fin n, lossIntegrand lam (fun i ↦ (f i).1) (x m) := by
  rw [lossObjective_def, empiricalSampleMeasure_def]
  have hsm : StronglyMeasurable (lossIntegrand lam (fun i ↦ (f i).1)) :=
    (continuous_lossIntegrand lam fun i ↦ (f i).2).stronglyMeasurable
  rw [TauCeti.Probability.integral_empiricalFiniteMeasure hsm, Fintype.card_fin, smul_eq_mul]

private lemma integrable_norm_sq_empiricalSampleMeasure {k n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin k)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin k) ↦ ‖y‖ ^ 2) (empiricalSampleMeasure x) := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin k) ↦ ‖y‖ ^ 2) := continuous_norm.pow 2
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, empiricalSampleMeasure_def,
    TauCeti.Probability.lintegral_empiricalFiniteMeasure hcont.eNorm.measurable, Fintype.card_fin]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr hn))
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top)

/-- Measurable empirical minimizer selection: given measurable sample maps
`X : Fin n → Ω → EuclideanSpace ℝ (Fin k)` (`n ≥ 1`), there exists a measurable map
`fHat : Ω → AdmissibleTuple k m₀ m₁ m₂ m₃` selecting a $c$-conjugate empirical minimizer
at every `ω : Ω`. -/
theorem exists_measurable_cConj_empirical_minimizer {Ω : Type*} [MeasurableSpace Ω]
    {k n : ℕ} (hn : 0 < n) (X : Fin n → Ω → EuclideanSpace ℝ (Fin k))
    (hX : ∀ m, Measurable (X m)) {m₀ m₁ m₂ m₃ lam : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (_hm₂_nn : 0 ≤ m₂) (hm₂ : (k : ℝ) - 1 ≤ m₂) (hm₃ : 0 ≤ m₃) (_hlam : 0 ≤ lam) :
    ∃ fHat : Ω → AdmissibleTuple k m₀ m₁ m₂ m₃, Measurable fHat ∧
      ∀ ω : Ω, IsCConjMinimizer (empiricalSampleMeasure (fun m ↦ X m ω)) lam
        (admissibleClass m₀ m₁ m₂ m₃) (fun i ↦ (fHat ω i).1) := by
  let Y := AdmissibleTuple k m₀ m₁ m₂ m₃
  let S : Set Y := {f : Y | IsCConjugate (coeTuple fun i ↦ (f i).1)}
  have hS_closed : IsClosed S := isClosed_isCConjugate k m₀ m₁ m₂ m₃
  have hS_comp : IsCompact S := hS_closed.isCompact
  have hS_ne : S.Nonempty := nonempty_cConj_admissibleTuple hm₀ hm₁ hm₂ hm₃
  have hY_ne : Nonempty Y := ⟨hS_ne.some⟩
  let L : Ω → Y → ℝ := fun ω f ↦
    lossObjective (empiricalSampleMeasure (fun m ↦ X m ω)) lam (fun i ↦ (f i).1)
  have hL_cont : ∀ ω : Ω, Continuous (L ω) := fun ω ↦
    continuous_lossObjective m₀ m₁ m₂ m₃ lam
      (integrable_norm_sq_empiricalSampleMeasure hn (fun m ↦ X m ω))
  have hL_meas : ∀ f : Y, Measurable (fun ω ↦ L ω f) := fun f ↦ by
    have heq : (fun ω ↦ L ω f) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ m : Fin n, lossIntegrand lam (fun i ↦ (f i).1) (X m ω) := by
      ext ω; exact lossObjective_empiricalSampleMeasure (fun m ↦ X m ω) lam f
    rw [heq]
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun m _ ↦ ?_) _
    exact (continuous_lossIntegrand lam fun i ↦ (f i).2).measurable.comp (hX m)
  let Φ : Ω → Set Y := fun ω ↦ {f ∈ S | ∀ g ∈ S, L ω f ≤ L ω g}
  have hΦ_ne : ∀ ω : Ω, (Φ ω).Nonempty := fun ω ↦
    hS_comp.exists_isMinOn hS_ne (hL_cont ω).continuousOn
  have hΦ_closed : ∀ ω : Ω, IsClosed (Φ ω) := fun ω ↦ by
    rw [show Φ ω = S ∩ ⋂ g ∈ S, {f : Y | L ω f ≤ L ω g} by ext f; simp [Φ]]
    exact hS_closed.inter (isClosed_biInter fun g _ ↦ isClosed_Iic.preimage (hL_cont ω))
  have hΦ_meas : IsEffrosMeasurable Φ := by
    intro U hU
    obtain ⟨y, hy⟩ := TopologicalSpace.exists_dense_seq Y
    have hS_sub_ne : Nonempty S := hS_ne.coe_sort
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq S
    let D : ℕ → Y := fun m ↦ (d m).1
    have hD_mem : ∀ m : ℕ, D m ∈ S := fun m ↦ (d m).2
    have hD_min : ∀ (ω : Ω) (f : Y), (∀ g ∈ S, L ω f ≤ L ω g) ↔ ∀ m : ℕ, L ω f ≤ L ω (D m) := by
      intro ω f
      refine ⟨fun h m ↦ h (D m) (hD_mem m), fun hm g hg ↦ ?_⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp ((hL_cont ω).continuousAt (x := g)) ε hε
      obtain ⟨m, hm_dist⟩ := Metric.mem_closure_range_iff.mp (hd ⟨g, hg⟩) δ hδ
      have hdist_y : dist (d m).1 g < δ := by
        simpa [Subtype.dist_eq, dist_comm] using hm_dist
      have hL_lt := hball hdist_y
      rw [Real.dist_eq] at hL_lt
      linarith [(abs_lt.mp hL_lt).2, hm m]
    let B : ℕ × ℕ → Set Y := fun p ↦ Metric.closedBall (y p.1) ((1 / 2 : ℝ) ^ p.2)
    have hU_eq : U = ⋃ p ∈ {p : ℕ × ℕ | B p ⊆ U}, B p := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨fun hz ↦ ?_, fun ⟨p, hpU, hzp⟩ ↦ hpU hzp⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
      obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (half_pos hε) one_half_lt_one
      obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.mp (hy z) ((1 / 2 : ℝ) ^ q) (by positivity)
      refine ⟨(j, q), fun w hw ↦ hball ?_, ?_⟩
      · rw [Metric.mem_closedBall] at hw; dsimp only at hw
        rw [Metric.mem_ball]; rw [dist_comm] at hj; linarith [dist_triangle w (y j) z]
      · simpa [B, dist_comm] using hj.le
    have hB_meas : ∀ p : ℕ × ℕ, MeasurableSet {ω : Ω | (Φ ω ∩ B p).Nonempty} := by
      intro p
      let K : Set Y := S ∩ B p
      have hK_comp : IsCompact K := (hS_closed.inter Metric.isClosed_closedBall).isCompact
      by_cases hK_ne : K.Nonempty
      · have hK_sub_ne : Nonempty K := hK_ne.coe_sort
        obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq K
        let C : ℕ → Y := fun j ↦ (c j).1
        have hC_mem : ∀ j : ℕ, C j ∈ K := fun j ↦ (c j).2
        have hset_eq : {ω : Ω | (Φ ω ∩ B p).Nonempty} =
            ⋂ (m : ℕ) (q : ℕ), ⋃ (j : ℕ),
              {ω : Ω | L ω (C j) < L ω (D m) + (1 / 2 : ℝ) ^ q} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
          constructor
          · rintro ⟨f, hfΦ, hfB⟩ m q
            have hlt : L ω f < L ω (D m) + (1 / 2 : ℝ) ^ q := by
              linarith [hfΦ.2 (D m) (hD_mem m), (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ q)]
            have hopen : IsOpen {g : Y | L ω g < L ω (D m) + (1 / 2 : ℝ) ^ q} :=
              isOpen_Iio.preimage (hL_cont ω)
            exact DenseRange.exists_mem_open hc (hopen.preimage continuous_subtype_val)
              ⟨⟨f, ⟨hfΦ.1, hfB⟩⟩, hlt⟩
          · intro hmq
            obtain ⟨f, hfK, hf_min⟩ := hK_comp.exists_isMinOn hK_ne (hL_cont ω).continuousOn
            refine ⟨f, ⟨hfK.1, (hD_min ω f).mpr fun m ↦ ?_⟩, hfK.2⟩
            refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
            obtain ⟨j, hj⟩ := hmq m q
            have hle : L ω f ≤ L ω (C j) := hf_min (hC_mem j)
            linarith
        rw [hset_eq]
        exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun q ↦
          MeasurableSet.iUnion fun j ↦ measurableSet_lt (hL_meas (C j))
            ((hL_meas (D m)).add_const _)
      · have hempty : {ω : Ω | (Φ ω ∩ B p).Nonempty} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨f, hfΦ, hfB⟩; exact hK_ne ⟨f, hfΦ.1, hfB⟩
        rw [hempty]; exact MeasurableSet.empty
    have hpre_eq : SetValuedMap.preimage Φ U =
        ⋃ p ∈ {p : ℕ × ℕ | B p ⊆ U}, {ω : Ω | (Φ ω ∩ B p).Nonempty} := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨fun ⟨f, hfΦ, hfU⟩ ↦ ?_, fun ⟨p, hpU, f, hfΦ, hfB⟩ ↦ ⟨f, hfΦ, hpU hfB⟩⟩
      rw [hU_eq] at hfU
      obtain ⟨p, hpU, hfB⟩ := Set.mem_iUnion₂.mp hfU
      exact ⟨p, hpU, f, hfΦ, hfB⟩
    rw [hpre_eq]
    exact MeasurableSet.biUnion (Set.to_countable _) fun p _ ↦ hB_meas p
  let fHat := MeasureTheory.measurableSelection hΦ_ne hΦ_closed hΦ_meas
  refine ⟨fHat, MeasureTheory.measurable_measurableSelection hΦ_ne hΦ_closed hΦ_meas, fun ω ↦ ?_⟩
  have hmem := MeasureTheory.measurableSelection_mem hΦ_ne hΦ_closed hΦ_meas ω
  rw [isCConjMinimizer_def]
  exact ⟨fun i ↦ (fHat ω i).2, hmem.1, fun h hh_adm hh_cconj ↦
    hmem.2 (fun i ↦ ⟨h i, hh_adm i⟩) hh_cconj⟩

/-- Joint continuity of `(f, s) ↦ curveFromRealTuple (fun i ↦ (f i).1) s` on
`AdmissibleTuple k m₀ m₁ m₂ m₃ × ℝ`. -/
theorem continuous_curveFromRealTuple_eval {k : ℕ} {m₀ m₁ m₂ m₃ : ℝ} :
    Continuous (fun p : AdmissibleTuple k m₀ m₁ m₂ m₃ × ℝ ↦
      curveFromRealTuple (fun i ↦ (p.1 i).1) p.2) := by
  rw [continuous_iff_seqContinuous]
  intro p p₀ hp
  exact tendsto_curveFromRealTuple_of_tendsto
    (continuous_fst.tendsto _ |>.comp hp) (continuous_snd.tendsto _ |>.comp hp)

/-- Composition of `curveFromRealTuple` with a measurable selector
`fHat : Ω → AdmissibleTuple k m₀ m₁ m₂ m₃` and `diagSum ∘ Z` is measurable. -/
theorem measurable_curveFromRealTuple_comp {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {m₀ m₁ m₂ m₃ : ℝ} (fHat : Ω → AdmissibleTuple k m₀ m₁ m₂ m₃) (hfHat : Measurable fHat)
    (Z : Ω → EuclideanSpace ℝ (Fin k)) (hZ : Measurable Z) :
    Measurable fun ω ↦ curveFromRealTuple (fun i ↦ (fHat ω i).1) (diagSum (Z ω)) :=
  continuous_curveFromRealTuple_eval.measurable.comp (hfHat.prodMk ((measurable_diagSum k).comp hZ))

end MeasurableEmpiricalSelection

/-- Non-degenerate joint-hypothesis witness for `existence_duality`, `existence_cConj`,
`exists_orthoDuality_spec`, and `exists_orthoCConj_spec` in dimension `k = 2` on a non-zero
Dirac measure. -/
theorem existence_nonvacuity :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsFiniteMeasure μ)
      (m₀ m₁ m₂ m₃ lam : ℝ),
      0 ≤ m₀ ∧ 0 ≤ m₁ ∧ 0 ≤ m₂ ∧ ((2 : ℕ) : ℝ) - 1 ≤ m₂ ∧ 0 ≤ m₃ ∧ 0 ≤ lam ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ ∧
      (∃ f, IsDualityMinimizer μ lam (admissibleClass m₀ m₁ m₂ m₃) f) ∧
      (∃ f, IsCConjMinimizer μ lam (admissibleClass m₀ m₁ m₂ m₃) f) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac x₀
  have hfin : IsFiniteMeasure μ := inferInstance
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ :=
    integrable_dirac (by simp)
  refine ⟨μ, hfin, 1, 1, 2, 1, 1, zero_le_one, zero_le_one, by norm_num, by norm_num,
    zero_le_one, zero_le_one, hint,
    existence_duality zero_le_one zero_le_one (by norm_num) (by norm_num) zero_le_one
      zero_le_one hint,
    existence_cConj zero_le_one zero_le_one (by norm_num) (by norm_num) zero_le_one
      zero_le_one hint⟩

end Papers.arxiv_2501_06975

end
end
