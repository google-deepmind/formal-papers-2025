module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanan Zhao, Qiaoli Dong, Yufei Zhao,
   Chunlin Wu, "A fast iterative thresholding and support-and-scale shrinking algorithm (fits3)
   for non-lipschitz group sparse optimization (i): the case of least-squares fidelity",
   arXiv:2501.04491v1, https://arxiv.org/abs/2501.04491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Abstract Inertial Kurdyka–Łojasiewicz Convergence

This module develops the Ochs–Chen–Brox–Pock abstract inertial Kurdyka–Łojasiewicz (`KL`)
finite-length global convergence framework on finite-dimensional real normed product spaces
`E × E` and on their Euclidean `L²`-product counterpart `WithLp 2 (E × E)`:

1. **Product `L²` equivalence and dual norm bounds**: `prodWithLpEquiv`,
   `isSubdiffKLFun_withLp_iff`, `pairDual`, `norm_pairDual_le`, `norm_pairDual_le_sqrt_two`, and
   `norm_innerSL_withLp_pair`.
2. **Finite-length step helpers**: `summable_norm_sub_pred_iff` and
   `cauchySeq_and_tendsto_of_summable_norm_sub`.
3. **Abstract inertial KL global convergence**:
   `summable_norm_sub_and_tendsto_of_inertial_kl_descent` on `E × E` and its `WithLp 2 (E × E)`
   corollary `summable_norm_sub_and_tendsto_of_inertial_kl_descent_withLp`.

## Main declarations

* `Papers.arxiv_2501_04491.prodWithLpEquiv`,
  `Papers.arxiv_2501_04491.prodWithLpEquiv_def`,
  `Papers.arxiv_2501_04491.prodWithLpEquiv_apply`,
  `Papers.arxiv_2501_04491.prodWithLpEquiv_symm_apply`.
* `Papers.arxiv_2501_04491.isSubdiffKLFun_withLp_iff`,
  `Papers.arxiv_2501_04491.mem_limitingSubdiff_withLp_iff`.
* `Papers.arxiv_2501_04491.pairDual`, `Papers.arxiv_2501_04491.pairDual_def`,
  `Papers.arxiv_2501_04491.pairDual_apply`, `Papers.arxiv_2501_04491.norm_pairDual_le`,
  `Papers.arxiv_2501_04491.norm_pairDual_le_sqrt_two`,
  `Papers.arxiv_2501_04491.innerSL_withLp_pair_comp_prodWithLpEquiv`,
  `Papers.arxiv_2501_04491.norm_innerSL_withLp_pair`.
* `Papers.arxiv_2501_04491.summable_norm_sub_pred_iff`,
  `Papers.arxiv_2501_04491.cauchySeq_and_tendsto_of_summable_norm_sub`.
* `Papers.arxiv_2501_04491.summable_norm_sub_and_tendsto_of_inertial_kl_descent`,
  `Papers.arxiv_2501_04491.summable_norm_sub_and_tendsto_of_inertial_kl_descent_withLp`.

## Source correspondence

Anchored to `FITS3-group.tex` (`arXiv:2501.04491v1`, submitted
2025-01-08):

* Theorem 2 (`FITS3-group.tex`, lines 1668–1674; abstract inertial KL convergence engine of
  Ochs–Chen–Brox–Pock applied to the Lyapunov potential `H(x^{k+1}, x^k)`):
  `summable_norm_sub_and_tendsto_of_inertial_kl_descent`,
  `summable_norm_sub_and_tendsto_of_inertial_kl_descent_withLp`,
  `summable_norm_sub_pred_iff`, `cauchySeq_and_tendsto_of_summable_norm_sub`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2501_04491

/-! ### Product `L²` Equivalence and Dual Norm Bounds -/

section ProductEquiv

/-- Canonical continuous linear equivalence from the sup-norm product `E × E` to the `L²`-norm
product `WithLp 2 (E × E)`. -/
def prodWithLpEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × E) ≃L[ℝ] WithLp 2 (E × E) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm

/-- Definitional unfolding of `prodWithLpEquiv`. -/
theorem prodWithLpEquiv_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    prodWithLpEquiv E = (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm := by rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation formula for `prodWithLpEquiv`. -/
@[simp, grind =]
theorem prodWithLpEquiv_apply (p : E × E) :
    prodWithLpEquiv E p = WithLp.toLp 2 p := by rfl

/-- Inverse evaluation formula for `prodWithLpEquiv`. -/
@[simp, grind =]
theorem prodWithLpEquiv_symm_apply (p : WithLp 2 (E × E)) :
    (prodWithLpEquiv E).symm p = WithLp.ofLp p := by rfl

/-- Invariance of `VariationalAnalysis.IsSubdiffKLFun` between `E × E` and `WithLp 2 (E × E)`. -/
theorem isSubdiffKLFun_withLp_iff {φ : E × E → EReal} :
    VariationalAnalysis.IsSubdiffKLFun (fun p : WithLp 2 (E × E) ↦ φ (WithLp.ofLp p)) ↔
      VariationalAnalysis.IsSubdiffKLFun φ :=
  VariationalAnalysis.isSubdiffKLFun_comp_continuousLinearEquiv
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E)

/-- Exact pullback of `VariationalAnalysis.limitingSubdiff` from `WithLp 2 (E × E)` to `E × E`. -/
theorem mem_limitingSubdiff_withLp_iff {φ : WithLp 2 (E × E) → EReal} {p : E × E}
    {ξ : WithLp 2 (E × E) →L[ℝ] ℝ} :
    ξ.comp (prodWithLpEquiv E : E × E →L[ℝ] WithLp 2 (E × E)) ∈
        VariationalAnalysis.limitingSubdiff (fun q : E × E ↦ φ (WithLp.toLp 2 q)) p ↔
      ξ ∈ VariationalAnalysis.limitingSubdiff φ (WithLp.toLp 2 p) :=
  VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv (prodWithLpEquiv E)

end ProductEquiv

section PairDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Continuous linear functional on `E × E` pairing `(x₁, x₂)` with `(v₁, v₂)` via
`⟪v₁, x₁⟫ + ⟪v₂, x₂⟫`. -/
def pairDual (v₁ v₂ : E) : E × E →L[ℝ] ℝ :=
  (innerSL ℝ v₁).comp (.fst ℝ E E) + (innerSL ℝ v₂).comp (.snd ℝ E E)

/-- Definitional unfolding of `pairDual`. -/
theorem pairDual_def (v₁ v₂ : E) :
    pairDual v₁ v₂ = (innerSL ℝ v₁).comp (.fst ℝ E E) + (innerSL ℝ v₂).comp (.snd ℝ E E) := by rfl

/-- Evaluation formula for `pairDual`. -/
@[simp, grind =]
theorem pairDual_apply (v₁ v₂ : E) (p : E × E) :
    pairDual v₁ v₂ p = ⟪v₁, p.1⟫ + ⟪v₂, p.2⟫ := by rfl

/-- Operator norm bound `‖pairDual v₁ v₂‖ ≤ ‖v₁‖ + ‖v₂‖` on the sup-norm product `E × E`. -/
theorem norm_pairDual_le (v₁ v₂ : E) : ‖pairDual v₁ v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    fun p ↦ ?_
  rw [pairDual_apply, Real.norm_eq_abs]
  have h1 : |⟪v₁, p.1⟫| ≤ ‖v₁‖ * ‖p.1‖ := abs_real_inner_le_norm v₁ p.1
  have h2 : |⟪v₂, p.2⟫| ≤ ‖v₂‖ * ‖p.2‖ := abs_real_inner_le_norm v₂ p.2
  have hp1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
  have hp2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
  calc |⟪v₁, p.1⟫ + ⟪v₂, p.2⟫|
      ≤ |⟪v₁, p.1⟫| + |⟪v₂, p.2⟫| := abs_add_le _ _
    _ ≤ ‖v₁‖ * ‖p.1‖ + ‖v₂‖ * ‖p.2‖ := add_le_add h1 h2
    _ ≤ ‖v₁‖ * ‖p‖ + ‖v₂‖ * ‖p‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hp1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hp2 (norm_nonneg _))
    _ = (‖v₁‖ + ‖v₂‖) * ‖p‖ := by ring

/-- Euclidean-norm comparison `‖pairDual v₁ v₂‖ ≤ √2 * √(‖v₁‖² + ‖v₂‖²)`. -/
theorem norm_pairDual_le_sqrt_two (v₁ v₂ : E) :
    ‖pairDual v₁ v₂‖ ≤ Real.sqrt 2 * Real.sqrt (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by
  refine (norm_pairDual_le v₁ v₂).trans ?_
  have hnn : 0 ≤ Real.sqrt 2 * Real.sqrt (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by positivity
  have hsq : (‖v₁‖ + ‖v₂‖) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [sq_nonneg (‖v₁‖ - ‖v₂‖)]
  nlinarith [norm_nonneg v₁, norm_nonneg v₂]

/-- Pulling back `innerSL ℝ (WithLp.toLp 2 (v₁, v₂))` along `prodWithLpEquiv E` yields
`pairDual v₁ v₂`. -/
theorem innerSL_withLp_pair_comp_prodWithLpEquiv (v₁ v₂ : E) :
    (innerSL ℝ (WithLp.toLp 2 (v₁, v₂))).comp (prodWithLpEquiv E : E × E →L[ℝ] WithLp 2 (E × E)) =
      pairDual v₁ v₂ :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- Exact operator norm of the `L²`-product Riesz functional
`innerSL ℝ (WithLp.toLp 2 (v₁, v₂))`. -/
theorem norm_innerSL_withLp_pair (v₁ v₂ : E) :
    ‖innerSL ℝ (WithLp.toLp 2 (v₁, v₂))‖ = Real.sqrt (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by
  rw [innerSL_apply_norm]
  have hsq : ‖WithLp.toLp 2 (v₁, v₂)‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (v₁, v₂))
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

end PairDual

/-! ### Finite-Length Step Helpers -/

section StepHelpers

/-- With the convention `x⁻¹ = x⁰` (modeled in `ℕ` by `k - 1`), summability of
`‖x k - x (k - 1)‖` is equivalent to summability of `‖x (k + 1) - x k‖`. -/
theorem summable_norm_sub_pred_iff {E : Type*} [SeminormedAddCommGroup E] (x : ℕ → E) :
    Summable (fun k ↦ ‖x k - x (k - 1)‖) ↔ Summable (fun k ↦ ‖x (k + 1) - x k‖) := by
  rw [← summable_nat_add_iff (k := 1) (f := fun k ↦ ‖x k - x (k - 1)‖)]
  simp

/-- A sequence with summable consecutive step lengths `‖x (k + 1) - x k‖` in a complete normed
space is Cauchy and converges to a limit. -/
theorem cauchySeq_and_tendsto_of_summable_norm_sub {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {x : ℕ → E} (h : Summable (fun k ↦ ‖x (k + 1) - x k‖)) :
    CauchySeq x ∧ ∃ x_star : E, Tendsto x atTop (𝓝 x_star) := by
  have hcauchy : CauchySeq x := cauchySeq_of_summable_dist (by
    simpa [dist_eq_norm, norm_sub_rev] using h)
  exact ⟨hcauchy, cauchySeq_tendsto_of_complete hcauchy⟩

end StepHelpers

/-! ### Abstract Inertial Kurdyka–Łojasiewicz Convergence -/

section AbstractInertialKL

private lemma isBounded_range_pair_succ {E : Type*} [NormedAddCommGroup E] {x : ℕ → E}
    (hbdd : Bornology.IsBounded (Set.range x)) :
    Bornology.IsBounded (Set.range fun k ↦ (x (k + 1), x k)) := by
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
  rw [Metric.isBounded_iff_subset_closedBall (0 : E × E)]
  refine ⟨C, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖x (k + 1)‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (mem_range_self (k + 1))
  have h2 : ‖x k‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (mem_range_self k)
  exact max_le h1 h2

private lemma sum_range_sub_succ (f : ℕ → ℝ) (k₀ N : ℕ) :
    ∑ j ∈ Finset.range N, (f (k₀ + j) - f (k₀ + j + 1)) = f k₀ - f (k₀ + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hidx : k₀ + N + 1 = k₀ + (N + 1) := by omega
    rw [hidx]
    ring

private lemma inertial_kl_step_bound {a b d_prev d_curr Δ : ℝ}
    (ha_pos : 0 < a) (hb_pos : 0 < b)
    (hd_prev : 0 ≤ d_prev) (hd_curr : 0 ≤ d_curr) (hΔ : 0 ≤ Δ)
    (hquad : a * d_curr ^ 2 ≤ b * (d_curr + d_prev) * Δ) :
    (1 / 2 : ℝ) * d_curr ≤ (b / a) * Δ + (1 / 4 : ℝ) * (d_prev - d_curr) := by
  set u : ℝ := (b / a) * Δ
  set v : ℝ := d_curr + d_prev
  have hu : 0 ≤ u := mul_nonneg (div_pos hb_pos ha_pos).le hΔ
  have hv : 0 ≤ v := add_nonneg hd_curr hd_prev
  have huv : d_curr ^ 2 ≤ u * v := by
    have heq : u * v = (b * (d_curr + d_prev) * Δ) / a := by
      dsimp only [u, v]; ring
    rw [heq]
    exact (le_div_iff₀ ha_pos).2 (by linarith)
  have hsq : d_curr ^ 2 ≤ (u + v / 4) ^ 2 := by
    nlinarith [sq_nonneg (u - v / 4)]
  have hlin : d_curr ≤ u + v / 4 := by
    nlinarith
  dsimp only [u, v] at hlin
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma summable_norm_sub_of_inertial_kl_strict
    {H : E × E → ℝ} {x : ℕ → E} {K₀ : ℕ} {a b ζ : ℝ}
    (ha_pos : 0 < a) (hb_pos : 0 < b)
    (hkl : VariationalAnalysis.IsSubdiffKLFun (fun p : E × E ↦ (H p : EReal)))
    (hbdd_z : Bornology.IsBounded (Set.range fun k ↦ (x (k + 1), x k)))
    (hΩ_ne : (PaperLib.Optimization.omegaLimitSet (fun k ↦ (x (k + 1), x k))).Nonempty)
    (hΩ_comp : IsCompact (PaperLib.Optimization.omegaLimitSet (fun k ↦ (x (k + 1), x k))))
    (hΩ_const : ∀ p ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ (x (k + 1), x k)), H p = ζ)
    (hΩ_crit : ∀ p ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ (x (k + 1), x k)),
      (0 : E × E →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (fun q : E × E ↦ (H q : EReal)) p)
    (hdesc : ∀ k ≥ K₀,
      H (x (k + 2), x (k + 1)) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ H (x (k + 1), x k))
    (hrel : ∀ k ≥ K₀,
      ∃ γ ∈ VariationalAnalysis.limitingSubdiff (fun p : E × E ↦ (H p : EReal))
        (x (k + 2), x (k + 1)),
        ‖γ‖ ≤ b * (‖x (k + 2) - x (k + 1)‖ + ‖x (k + 1) - x k‖))
    (he_anti : ∀ {k₁ k₂ : ℕ}, K₀ ≤ k₁ → k₁ ≤ k₂ →
      H (x (k₂ + 1), x k₂) ≤ H (x (k₁ + 1), x k₁))
    (he_lim : Tendsto (fun k ↦ H (x (k + 1), x k)) atTop (𝓝 ζ))
    (he_gt : ∀ k ≥ K₀, ζ < H (x (k + 1), x k)) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) := by
  let φ : E × E → EReal := fun p ↦ (H p : EReal)
  let z : ℕ → E × E := fun k ↦ (x (k + 1), x k)
  let e : ℕ → ℝ := fun k ↦ H (z k)
  let d : ℕ → ℝ := fun k ↦ ‖x (k + 1) - x k‖
  have hΩ_φ : ∀ p ∈ PaperLib.Optimization.omegaLimitSet z, φ p = (ζ : EReal) := fun p hp ↦ by
    simp [φ, hΩ_const p hp]
  obtain ⟨ε, hε_pos, η, ψ, hKL⟩ := VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact
    hΩ_comp hΩ_ne hΩ_φ (fun p hp ↦ hkl p ⟨0, hΩ_crit p hp⟩)
  have hdist_ev : ∀ᶠ k in atTop, Metric.infDist (z k) (PaperLib.Optimization.omegaLimitSet z) < ε :=
    (PaperLib.Optimization.tendsto_infDist_omegaLimitSet_of_isBounded hbdd_z).eventually
      (Iio_mem_nhds hε_pos)
  have he_ev : ∀ᶠ k in atTop, e k < ζ + η :=
    he_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right ζ hKL.1.eta_pos))
  obtain ⟨K₁', hK₁'⟩ := eventually_atTop.1 (hdist_ev.and he_ev)
  let K₁ : ℕ := max K₀ K₁'
  have hK₀_le_K₁ : K₀ ≤ K₁ := le_max_left _ _
  have hK₁ : ∀ k ≥ K₁,
      Metric.infDist (z k) (PaperLib.Optimization.omegaLimitSet z) < ε ∧ e k < ζ + η :=
    fun k hk ↦ hK₁' k ((le_max_right K₀ K₁').trans hk)
  let Δ : ℕ → ℝ := fun k ↦ ψ (e k - ζ) - ψ (e (k + 1) - ζ)
  have hstep_ineq : ∀ m ≥ K₁,
      (1 / 2 : ℝ) * d (m + 1) ≤ (b / a) * Δ (m + 1) + (1 / 4 : ℝ) * (d m - d (m + 1)) := by
    intro m hm
    have hm_K₀ : K₀ ≤ m := hK₀_le_K₁.trans hm
    have hm1_K₀ : K₀ ≤ m + 1 := hm_K₀.trans (Nat.le_succ m)
    obtain ⟨hdist_m1, he_m1⟩ := hK₁ (m + 1) (hm.trans (Nat.le_succ m))
    obtain ⟨γ, hγ_mem, hγ_norm⟩ := hrel m hm_K₀
    have he_mem : (φ (z (m + 1))).toReal ∈ Set.Ioo ζ (ζ + η) := by
      simpa [φ, e, EReal.toReal_coe] using And.intro (he_gt (m + 1) hm1_K₀) he_m1
    have hkl_m1 := hKL.2 (z (m + 1)) hdist_m1 (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      he_mem γ hγ_mem
    rw [show (φ (z (m + 1))).toReal = e (m + 1) by simp [φ, e]] at hkl_m1
    have hderiv_pos : 0 < deriv ψ (e (m + 1) - ζ) :=
      hKL.1.deriv_pos ⟨sub_pos.2 (he_gt (m + 1) hm1_K₀), by linarith⟩
    have h1_le : 1 ≤ deriv ψ (e (m + 1) - ζ) * (b * (d (m + 1) + d m)) :=
      hkl_m1.trans (mul_le_mul_of_nonneg_left hγ_norm hderiv_pos.le)
    have he_m2_le : e (m + 2) ≤ e (m + 1) := he_anti hm1_K₀ (Nat.le_succ (m + 1))
    have htan : deriv ψ (e (m + 1) - ζ) * (e (m + 1) - e (m + 2)) ≤ Δ (m + 1) := by
      have h := hKL.1.mul_sub_le_sub
        (sub_nonneg.2 (he_gt (m + 2) (hm1_K₀.trans (Nat.le_succ (m + 1)))).le)
        (sub_le_sub_right he_m2_le ζ) (by linarith) (sub_pos.2 (he_gt (m + 1) hm1_K₀))
      simpa [Δ, sub_sub_sub_cancel_right] using h
    have hΔ_nn : 0 ≤ Δ (m + 1) :=
      (mul_nonneg hderiv_pos.le (sub_nonneg.2 he_m2_le)).trans htan
    have ha_d : a * d (m + 1) ^ 2 ≤ e (m + 1) - e (m + 2) := by
      linarith [hdesc (m + 1) hm1_K₀]
    have hbd_nn : 0 ≤ b * (d (m + 1) + d m) :=
      mul_nonneg hb_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hmul : a * d (m + 1) ^ 2 ≤
        (deriv ψ (e (m + 1) - ζ) * (b * (d (m + 1) + d m))) * (e (m + 1) - e (m + 2)) := by
      simpa only [one_mul] using
        mul_le_mul h1_le ha_d (mul_nonneg ha_pos.le (sq_nonneg _))
          (mul_nonneg hderiv_pos.le hbd_nn)
    have hquad : a * d (m + 1) ^ 2 ≤ b * (d (m + 1) + d m) * Δ (m + 1) :=
      calc a * d (m + 1) ^ 2
          ≤ b * (d (m + 1) + d m) * (deriv ψ (e (m + 1) - ζ) * (e (m + 1) - e (m + 2))) := by
            linarith
        _ ≤ b * (d (m + 1) + d m) * Δ (m + 1) := mul_le_mul_of_nonneg_left htan hbd_nn
    exact inertial_kl_step_bound ha_pos hb_pos (norm_nonneg _) (norm_nonneg _) hΔ_nn hquad
  have hpartial : ∀ N : ℕ, ∑ j ∈ Finset.range N, d (K₁ + 1 + j) ≤
      2 * (b / a) * ψ (e (K₁ + 1) - ζ) + (1 / 2 : ℝ) * d K₁ := fun N ↦ by
    have hsum_ineq : (1 / 2 : ℝ) * ∑ j ∈ Finset.range N, d (K₁ + 1 + j) ≤
        (b / a) * ∑ j ∈ Finset.range N, Δ (K₁ + 1 + j) +
          (1 / 4 : ℝ) * ∑ j ∈ Finset.range N, (d (K₁ + j) - d (K₁ + j + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hidx : K₁ + j + 1 = K₁ + 1 + j := by omega
      simpa only [hidx] using hstep_ineq (K₁ + j) (Nat.le_add_right K₁ j)
    have htel_Δ := sum_range_sub_succ (fun k ↦ ψ (e k - ζ)) (K₁ + 1) N
    have htel_d := sum_range_sub_succ d K₁ N
    have hψ_nn : 0 ≤ ψ (e (K₁ + 1 + N) - ζ) :=
      hKL.1.nonneg ⟨sub_nonneg.2 (he_gt (K₁ + 1 + N) (by omega)).le, by
        linarith [(hK₁ (K₁ + 1 + N) (by omega)).2]⟩
    have hba_nn : 0 ≤ b / a := (div_pos hb_pos ha_pos).le
    have hdN_nn : 0 ≤ d (K₁ + N) := norm_nonneg _
    change (1 / 2 : ℝ) * _ ≤ (b / a) * (∑ j ∈ Finset.range N,
      (ψ (e (K₁ + 1 + j) - ζ) - ψ (e (K₁ + 1 + j + 1) - ζ))) + _ at hsum_ineq
    rw [htel_Δ, htel_d] at hsum_ineq
    nlinarith
  have hsumm_shift : Summable (fun j ↦ d (j + (K₁ + 1))) :=
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _) fun N ↦ by
      convert hpartial N using 1
      exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
  exact (summable_nat_add_iff (K₁ + 1)).1 hsumm_shift

/-- **Abstract inertial Kurdyka–Łojasiewicz finite-length convergence theorem**
(Ochs–Chen–Brox–Pock). Let `H : E × E → ℝ` be continuous on the product of a finite-dimensional
real normed space `E` with itself, such that `fun p ↦ (H p : EReal)` is a subdifferential KL
function (`VariationalAnalysis.IsSubdiffKLFun`). If a bounded sequence `x : ℕ → E` satisfies,
from some index `K₀`:
- inertial sufficient decrease: `∃ a > 0, ∀ k ≥ K₀,
  H (x (k + 2), x (k + 1)) + a * ‖x (k + 1) - x k‖² ≤ H (x (k + 1), x k)`, and
- two-step relative error: `∃ b > 0, ∀ k ≥ K₀, ∃ γ ∈ limitingSubdiff (fun p ↦ (H p : EReal))
  (x (k + 2), x (k + 1)), ‖γ‖ ≤ b * (‖x (k + 2) - x (k + 1)‖ + ‖x (k + 1) - x k‖)`,
then:
1. `‖x (k + 1) - x k‖ → 0`,
2. `H (x (k + 1), x k) → ζ` for a finite limit `ζ` with `H ≡ ζ` on the ω-limit set of
   `(x (k + 1), x k)`,
3. every cluster point `p` of `(x (k + 1), x k)` is critical (`0 ∈ limitingSubdiff H p`),
4. `x` has finite length `Summable (fun k ↦ ‖x (k + 1) - x k‖)`, and
5. `x` converges to a point `x_star : E` with `0 ∈ limitingSubdiff H (x_star, x_star)`. -/
theorem summable_norm_sub_and_tendsto_of_inertial_kl_descent
    {H : E × E → ℝ} {x : ℕ → E} {K₀ : ℕ}
    (hH_cont : Continuous H)
    (hkl : VariationalAnalysis.IsSubdiffKLFun (fun p : E × E ↦ (H p : EReal)))
    (hbdd : Bornology.IsBounded (Set.range x))
    (hH1 : ∃ a > (0 : ℝ), ∀ k ≥ K₀,
      H (x (k + 2), x (k + 1)) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ H (x (k + 1), x k))
    (hH2 : ∃ b > (0 : ℝ), ∀ k ≥ K₀,
      ∃ γ ∈ VariationalAnalysis.limitingSubdiff (fun p : E × E ↦ (H p : EReal))
        (x (k + 2), x (k + 1)),
        ‖γ‖ ≤ b * (‖x (k + 2) - x (k + 1)‖ + ‖x (k + 1) - x k‖)) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
      (∃ ζ : ℝ, Tendsto (fun k ↦ H (x (k + 1), x k)) atTop (𝓝 ζ) ∧
        ∀ p ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ (x (k + 1), x k)), H p = ζ) ∧
      (∀ p ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ (x (k + 1), x k)),
        (0 : E × E →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (fun q : E × E ↦ (H q : EReal)) p) ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ∃ x_star : E, Tendsto x atTop (𝓝 x_star) ∧
        (0 : E × E →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (fun q : E × E ↦ (H q : EReal)) (x_star, x_star) := by
  rcases hH1 with ⟨a, ha_pos, hdesc⟩
  rcases hH2 with ⟨b, hb_pos, hrel⟩
  let φ : E × E → EReal := fun p ↦ (H p : EReal)
  let z : ℕ → E × E := fun k ↦ (x (k + 1), x k)
  let e : ℕ → ℝ := fun k ↦ H (z k)
  let d : ℕ → ℝ := fun k ↦ ‖x (k + 1) - x k‖
  have hbdd_z : Bornology.IsBounded (Set.range z) := isBounded_range_pair_succ hbdd
  have hΩ_ne : (PaperLib.Optimization.omegaLimitSet z).Nonempty :=
    PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded hbdd_z
  have hΩ_comp : IsCompact (PaperLib.Optimization.omegaLimitSet z) :=
    PaperLib.Optimization.isCompact_omegaLimitSet_of_isBounded hbdd_z
  have he_shift_anti : Antitone (fun j ↦ e (j + K₀)) :=
    antitone_nat_of_succ_le fun j ↦ by
      have hk := hdesc (j + K₀) (Nat.le_add_left K₀ j)
      have hidx : j + 1 + K₀ = j + K₀ + 1 := by omega
      dsimp only [e, z]
      rw [hidx]
      linarith [mul_nonneg ha_pos.le (sq_nonneg (d (j + K₀)))]
  have he_anti : ∀ {k₁ k₂ : ℕ}, K₀ ≤ k₁ → k₁ ≤ k₂ → e k₂ ≤ e k₁ := by
    intro k₁ k₂ hk₁ hle
    have h1 : k₁ - K₀ ≤ k₂ - K₀ := Nat.sub_le_sub_right hle K₀
    have h2 := he_shift_anti h1
    simpa [Nat.sub_add_cancel hk₁, Nat.sub_add_cancel (hk₁.trans hle)] using h2
  obtain ⟨p₀, hp₀Ω⟩ := hΩ_ne
  obtain ⟨σ₀, hσ₀_mono, hσ₀_lim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hp₀Ω
  have hσ₀_val : Tendsto (fun j ↦ e (σ₀ j)) atTop (𝓝 (H p₀)) :=
    (hH_cont.tendsto p₀).comp hσ₀_lim
  let ζ : ℝ := H p₀
  have hζ_le : ∀ k ≥ K₀, ζ ≤ e k := fun k hk ↦ by
    refine le_of_tendsto hσ₀_val ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    exact he_anti hk (hj.trans (hσ₀_mono.id_le j))
  have he_lim : Tendsto e atTop (𝓝 ζ) := by
    have hbdd_e : BddBelow (Set.range fun j ↦ e (j + K₀)) :=
      ⟨ζ, by rintro _ ⟨j, rfl⟩; exact hζ_le (j + K₀) (Nat.le_add_left K₀ j)⟩
    have hconv_shift := tendsto_atTop_ciInf he_shift_anti hbdd_e
    have hconv : Tendsto e atTop (𝓝 (⨅ j, e (j + K₀))) :=
      (tendsto_add_atTop_iff_nat K₀).1 hconv_shift
    have heq : (⨅ j, e (j + K₀)) = ζ :=
      tendsto_nhds_unique (hconv.comp hσ₀_mono.tendsto_atTop) hσ₀_val
    rwa [heq] at hconv
  have hΩ_const : ∀ p ∈ PaperLib.Optimization.omegaLimitSet z, H p = ζ := by
    intro p hp
    obtain ⟨σ, hσ_mono, hσ_lim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hp
    exact tendsto_nhds_unique ((hH_cont.tendsto p).comp hσ_lim)
      (he_lim.comp hσ_mono.tendsto_atTop)
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    have hsum_sq : Summable (fun j ↦ a * d (K₀ + j) ^ 2) := by
      refine summable_of_sum_range_le (c := e K₀ - ζ)
        (fun _ ↦ mul_nonneg ha_pos.le (sq_nonneg _)) fun N ↦ ?_
      calc ∑ j ∈ Finset.range N, a * d (K₀ + j) ^ 2
          ≤ ∑ j ∈ Finset.range N, (e (K₀ + j) - e (K₀ + j + 1)) :=
            Finset.sum_le_sum fun j _ ↦ by linarith [hdesc (K₀ + j) (Nat.le_add_right K₀ j)]
        _ = e K₀ - e (K₀ + N) := sum_range_sub_succ e K₀ N
        _ ≤ e K₀ - ζ := by linarith [hζ_le (K₀ + N) (Nat.le_add_right K₀ N)]
    have hsq_shift : Tendsto (fun j ↦ d (j + K₀) ^ 2) atTop (𝓝 0) := by
      have h1 := hsum_sq.tendsto_atTop_zero.const_mul a⁻¹
      have h2 : Tendsto (fun j ↦ d (K₀ + j) ^ 2) atTop (𝓝 0) := by
        simpa [inv_mul_cancel_left₀ ha_pos.ne'] using h1
      exact h2.congr fun j ↦ by simp [Nat.add_comm]
    have hsq0 : Tendsto (fun k ↦ d k ^ 2) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat K₀).1 hsq_shift
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hΩ_crit : ∀ p ∈ PaperLib.Optimization.omegaLimitSet z,
      (0 : E × E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ p := by
    intro p hp
    obtain ⟨σ, hσ_mono, hσ_lim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hp
    let m : ℕ → ℕ := fun j ↦ σ (j + (K₀ + 1)) - 1
    have hm_ge : ∀ j, K₀ ≤ m j := fun j ↦ by
      have h1 : j + (K₀ + 1) ≤ σ (j + (K₀ + 1)) := hσ_mono.id_le _
      dsimp only [m]; omega
    have hm_succ : ∀ j, m j + 1 = σ (j + (K₀ + 1)) := fun j ↦ by
      have h1 : j + (K₀ + 1) ≤ σ (j + (K₀ + 1)) := hσ_mono.id_le _
      dsimp only [m]; omega
    have hm_tendsto : Tendsto m atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      refine ⟨N, fun j hj ↦ ?_⟩
      have h1 : j + (K₀ + 1) ≤ σ (j + (K₀ + 1)) := hσ_mono.id_le _
      dsimp only [m]; omega
    have hrel_m : ∀ j, ∃ γ ∈ VariationalAnalysis.limitingSubdiff φ (z (m j + 1)),
        ‖γ‖ ≤ b * (d (m j + 1) + d (m j)) := fun j ↦ hrel (m j) (hm_ge j)
    choose γ hγ_mem hγ_norm using hrel_m
    have hγ_zero : Tendsto γ atTop (𝓝 (0 : E × E →L[ℝ] ℝ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : Tendsto (fun j ↦ b * (d (m j + 1) + d (m j))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j ↦ d (m j + 1)) atTop (𝓝 0) :=
          hd_lim.comp ((tendsto_add_atTop_nat 1).comp hm_tendsto)
        have h2 : Tendsto (fun j ↦ d (m j)) atTop (𝓝 0) := hd_lim.comp hm_tendsto
        simpa using (h1.add h2).const_mul b
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hγ_norm hbd
    have hu_lim : Tendsto (fun j ↦ z (m j + 1)) atTop (𝓝 p) :=
      (hσ_lim.comp (tendsto_add_atTop_nat (K₀ + 1))).congr fun j ↦ by
        simp only [Function.comp_apply, hm_succ j]
    have hval_lim : Tendsto (fun j ↦ (φ (z (m j + 1))).toReal) atTop (𝓝 (φ p).toReal) := by
      simpa only [φ, EReal.toReal_coe, Function.comp_def] using (hH_cont.tendsto p).comp hu_lim
    exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto (EReal.coe_ne_bot _)
      (EReal.coe_ne_top _) hγ_mem hu_lim hval_lim hγ_zero
  have hsumm : Summable d := by
    by_cases hhit : ∃ k₀ ≥ K₀, e k₀ = ζ
    · rcases hhit with ⟨k₀, hk₀_ge, hk₀_eq⟩
      have hzero : ∀ k ≥ k₀, d k = 0 := fun k hk ↦ by
        have hek : e k = ζ :=
          le_antisymm ((he_anti hk₀_ge hk).trans_eq hk₀_eq) (hζ_le k (hk₀_ge.trans hk))
        have hek1 : e (k + 1) = ζ :=
          le_antisymm ((he_anti hk₀_ge (hk.trans (Nat.le_succ k))).trans_eq hk₀_eq)
            (hζ_le (k + 1) (hk₀_ge.trans (hk.trans (Nat.le_succ k))))
        have hsq : a * d k ^ 2 ≤ 0 := by linarith [hdesc k (hk₀_ge.trans hk)]
        exact sq_eq_zero_iff.1 (le_antisymm (nonpos_of_mul_nonpos_right hsq ha_pos) (sq_nonneg _))
      rw [← summable_nat_add_iff k₀]
      exact (summable_zero (α := ℝ) (β := ℕ)).congr fun k ↦
        (hzero (k + k₀) (Nat.le_add_left k₀ k)).symm
    · push Not at hhit
      have he_gt : ∀ k ≥ K₀, ζ < e k := fun k hk ↦
        lt_of_le_of_ne (hζ_le k hk) (Ne.symm (hhit k hk))
      exact summable_norm_sub_of_inertial_kl_strict ha_pos hb_pos hkl hbdd_z ⟨p₀, hp₀Ω⟩ hΩ_comp
        hΩ_const hΩ_crit hdesc hrel he_anti he_lim he_gt
  obtain ⟨_, x_star, hx_lim⟩ := cauchySeq_and_tendsto_of_summable_norm_sub hsumm
  have hz_lim : Tendsto z atTop (𝓝 (x_star, x_star)) :=
    (hx_lim.comp (tendsto_add_atTop_nat 1)).prodMk_nhds hx_lim
  exact ⟨hd_lim, ⟨ζ, he_lim, hΩ_const⟩, hΩ_crit, hsumm, x_star, hx_lim,
    hΩ_crit (x_star, x_star) (PaperLib.Optimization.mem_omegaLimitSet_of_tendsto hz_lim)⟩

/-- Euclidean `L²`-product corollary of `summable_norm_sub_and_tendsto_of_inertial_kl_descent` for
a continuous KL potential `H : WithLp 2 (E × E) → ℝ`. -/
theorem summable_norm_sub_and_tendsto_of_inertial_kl_descent_withLp
    {H : WithLp 2 (E × E) → ℝ} {x : ℕ → E} {K₀ : ℕ}
    (hH_cont : Continuous H)
    (hkl : VariationalAnalysis.IsSubdiffKLFun (fun p : WithLp 2 (E × E) ↦ (H p : EReal)))
    (hbdd : Bornology.IsBounded (Set.range x))
    (hH1 : ∃ a > (0 : ℝ), ∀ k ≥ K₀,
      H (WithLp.toLp 2 (x (k + 2), x (k + 1))) + a * ‖x (k + 1) - x k‖ ^ 2 ≤
        H (WithLp.toLp 2 (x (k + 1), x k)))
    (hH2 : ∃ b > (0 : ℝ), ∀ k ≥ K₀,
      ∃ γ ∈ VariationalAnalysis.limitingSubdiff (fun p : WithLp 2 (E × E) ↦ (H p : EReal))
        (WithLp.toLp 2 (x (k + 2), x (k + 1))),
        ‖γ‖ ≤ b * (‖x (k + 2) - x (k + 1)‖ + ‖x (k + 1) - x k‖)) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
      (∃ ζ : ℝ, Tendsto (fun k ↦ H (WithLp.toLp 2 (x (k + 1), x k))) atTop (𝓝 ζ) ∧
        ∀ p ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ WithLp.toLp 2 (x (k + 1), x k)),
          H p = ζ) ∧
      (∀ p ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ WithLp.toLp 2 (x (k + 1), x k)),
        (0 : WithLp 2 (E × E) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (fun q : WithLp 2 (E × E) ↦ (H q : EReal)) p) ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ∃ x_star : E, Tendsto x atTop (𝓝 x_star) ∧
        (0 : WithLp 2 (E × E) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (fun q : WithLp 2 (E × E) ↦ (H q : EReal))
            (WithLp.toLp 2 (x_star, x_star)) := by
  let e := prodWithLpEquiv E
  let H' : E × E → ℝ := fun p ↦ H (WithLp.toLp 2 p)
  have hH'_cont : Continuous H' := hH_cont.comp e.continuous
  have hkl' : VariationalAnalysis.IsSubdiffKLFun (fun p : E × E ↦ (H' p : EReal)) :=
    (VariationalAnalysis.isSubdiffKLFun_comp_continuousLinearEquiv e).2 hkl
  have hH2' : ∃ b' > (0 : ℝ), ∀ k ≥ K₀,
      ∃ γ' ∈ VariationalAnalysis.limitingSubdiff (fun p : E × E ↦ (H' p : EReal))
        (x (k + 2), x (k + 1)),
        ‖γ'‖ ≤ b' * (‖x (k + 2) - x (k + 1)‖ + ‖x (k + 1) - x k‖) := by
    rcases hH2 with ⟨b, hb_pos, hrel⟩
    let C : ℝ := ‖(e : E × E →L[ℝ] WithLp 2 (E × E))‖ + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨b * C, mul_pos hb_pos hC_pos, fun k hk ↦ ?_⟩
    obtain ⟨γ, hγ_mem, hγ_norm⟩ := hrel k hk
    refine ⟨γ.comp (e : E × E →L[ℝ] WithLp 2 (E × E)),
      mem_limitingSubdiff_withLp_iff.2 hγ_mem, ?_⟩
    have hnorm1 : ‖γ.comp (e : E × E →L[ℝ] WithLp 2 (E × E))‖ ≤ ‖γ‖ * C :=
      (γ.opNorm_comp_le (e : E × E →L[ℝ] WithLp 2 (E × E))).trans
        (mul_le_mul_of_nonneg_left (by dsimp only [C]; linarith) (norm_nonneg _))
    calc ‖γ.comp (e : E × E →L[ℝ] WithLp 2 (E × E))‖
        ≤ ‖γ‖ * C := hnorm1
      _ ≤ (b * (‖x (k + 2) - x (k + 1)‖ + ‖x (k + 1) - x k‖)) * C :=
          mul_le_mul_of_nonneg_right hγ_norm hC_pos.le
      _ = b * C * (‖x (k + 2) - x (k + 1)‖ + ‖x (k + 1) - x k‖) := by ring
  obtain ⟨hd_lim, ⟨ζ, he_lim, hΩ_const⟩, hΩ_crit, hsumm, x_star, hx_lim, hcrit_star⟩ :=
    summable_norm_sub_and_tendsto_of_inertial_kl_descent hH'_cont hkl' hbdd hH1 hH2'
  have hΩ_pull : ∀ p ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ WithLp.toLp 2 (x (k + 1), x k)),
      WithLp.ofLp p ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ (x (k + 1), x k)) := by
    intro p hp
    obtain ⟨σ, hσ_mono, hσ_lim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hp
    refine PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.2 ⟨σ, hσ_mono, ?_⟩
    exact (e.symm.continuous.tendsto p).comp hσ_lim
  have hcrit_transfer : ∀ q : E × E,
      (0 : E × E →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (fun r : E × E ↦ (H' r : EReal)) q →
      (0 : WithLp 2 (E × E) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (fun r : WithLp 2 (E × E) ↦ (H r : EReal))
            (WithLp.toLp 2 q) := by
    intro q hq
    exact mem_limitingSubdiff_withLp_iff.1 (by simpa using hq)
  refine ⟨hd_lim, ⟨ζ, he_lim, fun p hp ↦ hΩ_const (WithLp.ofLp p) (hΩ_pull p hp)⟩,
    fun p hp ↦ ?_, hsumm, x_star, hx_lim, hcrit_transfer (x_star, x_star) hcrit_star⟩
  exact hcrit_transfer (WithLp.ofLp p) (hΩ_crit (WithLp.ofLp p) (hΩ_pull p hp))

end AbstractInertialKL

end Papers.arxiv_2501_04491
