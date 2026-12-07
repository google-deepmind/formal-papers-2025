module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Alan, Bart De Schutter, "Uniform
   Feasibility For Smoothed Backup Control Barrier Functions", arXiv:2511.13499,
   https://arxiv.org/abs/2511.13499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.SoftMinBarrier

/-!
# Soft-Min Construction and Properties

This module formalizes the pointwise minimum, active/inactive index decomposition,
log-sum-exp (soft-min) smoothing, its gradient and Lie-derivative decomposition, soft-min
sandwich bounds, $\varepsilon$-tube containment, the Mangasarian--Fromovitz constraint
qualification (MFCQ), and the strict Lie boundary condition on finite-dimensional real inner
product spaces, specializing the reusable theory in
`PaperLib.Optimization.Control.SoftMinBarrier`.

## Main declarations

* `Papers.arxiv_2511_13499.pointwiseMin`: pointwise minimum $\hat{h}(x) = \min_{i} h_i(x)$ over
  a nonempty finite index set `Fin N`.
* `Papers.arxiv_2511_13499.activeSet`, `Papers.arxiv_2511_13499.inactiveSet`,
  `Papers.arxiv_2511_13499.gap`: active index set, inactive index set, and constraint gap
  $\delta_j(x) = h_j(x) - \hat{h}(x)$.
* `Papers.arxiv_2511_13499.softMin`, `Papers.arxiv_2511_13499.softMinWeight`:
  log-sum-exp smoothing $\tilde{h}_\theta(x)$ and normalized exponential weights $w_{\theta,i}(x)$.
* `Papers.arxiv_2511_13499.epsTube`, `Papers.arxiv_2511_13499.SatisfiesMFCQ`,
  `Papers.arxiv_2511_13499.StrictLieBoundary`: $\varepsilon$-tube around the boundary,
  Mangasarian--Fromovitz constraint qualification, and strict Lie derivative boundary condition.
* `Papers.arxiv_2511_13499.contDiff_softMin`, `Papers.arxiv_2511_13499.gradient_softMin`,
  `Papers.arxiv_2511_13499.inner_gradient_softMin_decomp`: regularity, gradient formula, and
  active/inactive decomposition of directional derivatives of $\tilde{h}_\theta$.
* `Papers.arxiv_2511_13499.pointwiseMin_sub_log_div_le_softMin`,
  `Papers.arxiv_2511_13499.softMin_le_pointwiseMin`,
  `Papers.arxiv_2511_13499.softMin_conservativeness`,
  `Papers.arxiv_2511_13499.frontier_softMinSet_subset_epsTube`: soft-min bounds,
  conservativeness estimate, and $\varepsilon$-tube inclusion for the smoothed boundary.

## Source correspondence

Formalizes Section III.A (`ECC2025.tex`, lines 330–447: Equations (11)--(19) and Remark 2
lines 437–447; Remark 3 lines 449–453 is a qualitative comparison with `[rabiee2025soft]` whose a
priori $\tilde{\mathcal{S}}_\theta$ feasibility results reside in `CompactSoftMin` and
`UnboundedSoftMin`) and Section III.B (lines 460–486: Equations (20)--(22)) in `arXiv:2511.13499v2`.

## Formalization Notes

See `README.md` (`## Formalization Notes`, item 2) for the Section III.A Eq. (16)
(`ECC2025.tex:398–402`) counterexample and repair formalized in `CompactCounterexamples.lean`
(`counterexample_strictSafety_not_strictLieBoundary`).
-/

public section

namespace Papers.arxiv_2511_13499

open InnerProductSpace

section PointwiseMinBasic

variable {E : Type*} {N : ℕ} [NeZero N]

/-- Pointwise minimum $\hat{h}(x) = \min_{i \in \mathrm{Fin}\,N} h_i(x)$ of a nonempty finite
family of scalar functions. -/
public noncomputable abbrev pointwiseMin := @Dynamics.pointwiseMin

lemma pointwiseMin_def (h : Fin N → E → ℝ) (x : E) :
    pointwiseMin h x = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ h i x) :=
  Dynamics.pointwiseMin_def h x

lemma pointwiseMin_le (h : Fin N → E → ℝ) (x : E) (i : Fin N) :
    pointwiseMin h x ≤ h i x :=
  Dynamics.pointwiseMin_le h x i

lemma le_pointwiseMin_iff (h : Fin N → E → ℝ) (x : E) (c : ℝ) :
    c ≤ pointwiseMin h x ↔ ∀ i : Fin N, c ≤ h i x :=
  Dynamics.le_pointwiseMin_iff h x c

lemma exists_eq_pointwiseMin (h : Fin N → E → ℝ) (x : E) :
    ∃ i : Fin N, h i x = pointwiseMin h x :=
  Dynamics.exists_eq_pointwiseMin h x

/-- Active index set $\mathcal{A}(x) = \{i \in \mathrm{Fin}\,N \mid h_i(x) = \hat{h}(x)\}$. -/
public noncomputable abbrev activeSet := @Dynamics.activeSet

lemma activeSet_def (h : Fin N → E → ℝ) (x : E) :
    activeSet h x =
      @Finset.filter (Fin N) (fun i ↦ h i x = pointwiseMin h x)
        (Classical.decPred _) Finset.univ :=
  Dynamics.activeSet_def h x

/-- Inactive index set $\mathcal{P}(x) = \mathrm{Fin}\,N \setminus \mathcal{A}(x)$. -/
public noncomputable abbrev inactiveSet := @Dynamics.inactiveSet

lemma inactiveSet_def (h : Fin N → E → ℝ) (x : E) :
    inactiveSet h x = Finset.univ \ activeSet h x :=
  Dynamics.inactiveSet_def h x

lemma activeSet_nonempty (h : Fin N → E → ℝ) (x : E) : (activeSet h x).Nonempty :=
  Dynamics.activeSet_nonempty h x

lemma mem_activeSet_iff (h : Fin N → E → ℝ) (x : E) (i : Fin N) :
    i ∈ activeSet h x ↔ h i x = pointwiseMin h x :=
  Dynamics.mem_activeSet_iff h x i

lemma mem_inactiveSet_iff (h : Fin N → E → ℝ) (x : E) (j : Fin N) :
    j ∈ inactiveSet h x ↔ h j x ≠ pointwiseMin h x :=
  Dynamics.mem_inactiveSet_iff h x j

lemma disjoint_activeSet_inactiveSet (h : Fin N → E → ℝ) (x : E) :
    Disjoint (activeSet h x) (inactiveSet h x) :=
  Dynamics.disjoint_activeSet_inactiveSet h x

lemma activeSet_union_inactiveSet (h : Fin N → E → ℝ) (x : E) :
    activeSet h x ∪ inactiveSet h x = Finset.univ :=
  Dynamics.activeSet_union_inactiveSet h x

/-- Constraint gap $\delta_j(x) = h_j(x) - \hat{h}(x)$ relative to the pointwise minimum. -/
public noncomputable abbrev gap := @Dynamics.constraintGap

lemma gap_def (h : Fin N → E → ℝ) (j : Fin N) (x : E) :
    gap h j x = h j x - pointwiseMin h x :=
  Dynamics.constraintGap_def h j x

lemma gap_nonneg (h : Fin N → E → ℝ) (j : Fin N) (x : E) : 0 ≤ gap h j x :=
  Dynamics.constraintGap_nonneg h j x

lemma gap_eq_zero_iff (h : Fin N → E → ℝ) (j : Fin N) (x : E) :
    gap h j x = 0 ↔ j ∈ activeSet h x :=
  Dynamics.constraintGap_eq_zero_iff h j x

lemma gap_pos_iff_mem_inactiveSet (h : Fin N → E → ℝ) (j : Fin N) (x : E) :
    0 < gap h j x ↔ j ∈ inactiveSet h x :=
  Dynamics.constraintGap_pos_iff_mem_inactiveSet h j x

/-- The $\varepsilon$-tube $\{x \mid 0 \le \hat{h}(x) \le \varepsilon\}$ around the boundary of the
pointwise minimum safe set. -/
public noncomputable abbrev epsTube := @Dynamics.epsTube

lemma epsTube_def (h : Fin N → E → ℝ) (ε : ℝ) :
    epsTube h ε = {x | 0 ≤ pointwiseMin h x ∧ pointwiseMin h x ≤ ε} :=
  Dynamics.epsTube_def h ε

lemma mem_epsTube_iff (h : Fin N → E → ℝ) (ε : ℝ) (x : E) :
    x ∈ epsTube h ε ↔ 0 ≤ pointwiseMin h x ∧ pointwiseMin h x ≤ ε :=
  Dynamics.mem_epsTube_iff h ε x

end PointwiseMinBasic

section PointwiseMinTopology

variable {E : Type*} [TopologicalSpace E] {N : ℕ} [NeZero N]

lemma continuous_pointwiseMin {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i)) :
    Continuous (pointwiseMin h) :=
  Dynamics.continuous_pointwiseMin hh

lemma isClosed_pointwiseSafeSet {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i)) :
    IsClosed {x : E | 0 ≤ pointwiseMin h x} :=
  Dynamics.isClosed_pointwiseSafeSet hh

lemma continuous_gap {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i)) (j : Fin N) :
    Continuous (gap h j) :=
  Dynamics.continuous_constraintGap hh j

lemma isClosed_epsTube {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i)) (ε : ℝ) :
    IsClosed (epsTube h ε) :=
  Dynamics.isClosed_epsTube hh ε

lemma isCompact_epsTube {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i))
    (hK : IsCompact {x : E | 0 ≤ pointwiseMin h x}) (ε : ℝ) :
    IsCompact (epsTube h ε) :=
  Dynamics.isCompact_epsTube hh hK ε

end PointwiseMinTopology

section SoftMinBasic

variable {E : Type*} {N : ℕ}

/-- Log-sum-exp (soft-min) smoothing
$\tilde{h}_\theta(x) = -\frac{1}{\theta} \log \sum_{i} \exp(-\theta h_i(x))$. -/
public noncomputable abbrev softMin := @Dynamics.softMin

lemma softMin_eq_finset_softmin (h : Fin N → E → ℝ) (θ : ℝ) (x : E) :
    softMin h θ x = Finset.univ.softmin θ (fun i ↦ h i x) :=
  Dynamics.softMin_eq_finset_softmin h θ x

lemma softMin_def (h : Fin N → E → ℝ) (θ : ℝ) (x : E) :
    softMin h θ x = -(1 / θ) * Real.log (∑ i : Fin N, Real.exp (-θ * h i x)) :=
  Dynamics.softMin_def h θ x

/-- Normalized exponential weight
$w_{\theta,i}(x) = \exp(-\theta h_i(x)) / \sum_{j} \exp(-\theta h_j(x))$. -/
public noncomputable abbrev softMinWeight := @Dynamics.softMinWeight

lemma softMinWeight_eq_finset_softmax (h : Fin N → E → ℝ) (θ : ℝ) (i : Fin N) (x : E) :
    softMinWeight h θ i x = Finset.univ.softmax (fun j ↦ -(θ * h j x)) i :=
  Dynamics.softMinWeight_eq_finset_softmax h θ i x

lemma softMinWeight_def (h : Fin N → E → ℝ) (θ : ℝ) (i : Fin N) (x : E) :
    softMinWeight h θ i x =
      Real.exp (-θ * h i x) / ∑ j : Fin N, Real.exp (-θ * h j x) :=
  Dynamics.softMinWeight_def h θ i x

variable [NeZero N]

lemma softMinWeight_pos (h : Fin N → E → ℝ) (θ : ℝ) (i : Fin N) (x : E) :
    0 < softMinWeight h θ i x :=
  Dynamics.softMinWeight_pos h θ i x

lemma sum_softMinWeight_eq_one (h : Fin N → E → ℝ) (θ : ℝ) (x : E) :
    ∑ i : Fin N, softMinWeight h θ i x = 1 :=
  Dynamics.sum_softMinWeight_eq_one h θ x

omit [NeZero N] in
lemma softMinWeight_lt_one (hN : 2 ≤ N) (h : Fin N → E → ℝ) (θ : ℝ) (i : Fin N) (x : E) :
    softMinWeight h θ i x < 1 := by
  have _ : NeZero N := ⟨by omega⟩
  have hcard : 1 < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, _, hki⟩ := Finset.exists_mem_ne hcard i
  have hsum :
      softMinWeight h θ i x + softMinWeight h θ k x ≤
        ∑ j : Fin N, softMinWeight h θ j x := by
    have hle :=
      Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ softMinWeight h θ j x)
        (Finset.subset_univ ({i, k} : Finset (Fin N)))
        fun j _ _ ↦ (softMinWeight_pos h θ j x).le
    simpa [Finset.sum_pair hki.symm] using hle
  linarith [sum_softMinWeight_eq_one h θ x, softMinWeight_pos h θ k x]

/-- For any `θ : ℝ`, every soft-min weight `softMinWeight h θ j x` is bounded above by
`Real.exp (-θ * gap h j x)`. -/
lemma softMinWeight_le_exp_neg_mul_gap (θ : ℝ) (h : Fin N → E → ℝ) (j : Fin N) (x : E) :
    softMinWeight h θ j x ≤ Real.exp (-θ * gap h j x) :=
  Dynamics.softMinWeight_le_exp_neg_mul_constraintGap θ h j x

/-- Active and inactive soft-min weights sum to `1`:
`∑ i ∈ activeSet h x, softMinWeight h θ i x = 1 - ∑ j ∈ inactiveSet h x, softMinWeight h θ j x`. -/
lemma sum_softMinWeight_activeSet_eq_one_sub (h : Fin N → E → ℝ) (θ : ℝ) (x : E) :
    ∑ i ∈ activeSet h x, softMinWeight h θ i x =
      1 - ∑ j ∈ inactiveSet h x, softMinWeight h θ j x := by
  have hpart :
      ∑ j ∈ inactiveSet h x, softMinWeight h θ j x +
          ∑ i ∈ activeSet h x, softMinWeight h θ i x =
        ∑ i : Fin N, softMinWeight h θ i x := by
    rw [inactiveSet_def]
    exact Finset.sum_sdiff (f := fun i ↦ softMinWeight h θ i x)
      (Finset.subset_univ (activeSet h x))
  linarith [sum_softMinWeight_eq_one h θ x]

/-- For `θ > 0`, the soft-min satisfies the lower bound
`pointwiseMin h x - Real.log N / θ ≤ softMin h θ x`. -/
lemma pointwiseMin_sub_log_div_le_softMin {θ : ℝ} (hθ : 0 < θ) (h : Fin N → E → ℝ) (x : E) :
    pointwiseMin h x - Real.log N / θ ≤ softMin h θ x :=
  Dynamics.pointwiseMin_sub_log_div_le_softMin hθ h x

/-- For `θ > 0`, the soft-min is bounded above by the pointwise minimum:
`softMin h θ x ≤ pointwiseMin h x`. -/
lemma softMin_le_pointwiseMin {θ : ℝ} (hθ : 0 < θ) (h : Fin N → E → ℝ) (x : E) :
    softMin h θ x ≤ pointwiseMin h x :=
  Dynamics.softMin_le_pointwiseMin hθ h x

/-- For `θ > 0`, the soft-min safe set `{x | 0 ≤ softMin h θ x}` is an inner approximation of
the pointwise minimum safe set `{x | 0 ≤ pointwiseMin h x}`. -/
lemma softMinSet_subset_pointwiseSafeSet {θ : ℝ} (hθ : 0 < θ) (h : Fin N → E → ℝ) :
    {x : E | 0 ≤ softMin h θ x} ⊆ {x : E | 0 ≤ pointwiseMin h x} :=
  Dynamics.softMinSet_subset_pointwiseSafeSet hθ h

/-- Two-sided conservativeness bound (`ECC2025.tex`, Remark 2,
lines 437–447): for `θ > 0`, `softMin h θ` satisfies
`pointwiseMin h x - Real.log N / θ ≤ softMin h θ x ≤ pointwiseMin h x` for every `x` (and in
particular on `safeSet (pointwiseMin h)`), and
`{x | 0 ≤ softMin h θ x} ⊆ {x | 0 ≤ pointwiseMin h x}`. -/
lemma softMin_conservativeness {θ : ℝ} (hθ : 0 < θ) (h : Fin N → E → ℝ) :
    {x : E | 0 ≤ softMin h θ x} ⊆ {x : E | 0 ≤ pointwiseMin h x} ∧
      ∀ x ∈ {x : E | 0 ≤ pointwiseMin h x},
        pointwiseMin h x - Real.log N / θ ≤ softMin h θ x ∧ softMin h θ x ≤ pointwiseMin h x :=
  ⟨softMinSet_subset_pointwiseSafeSet hθ h,
    fun x _ ↦ ⟨pointwiseMin_sub_log_div_le_softMin hθ h x, softMin_le_pointwiseMin hθ h x⟩⟩

/-- Any zero-level point of `softMin h θ` lies in the `ε`-tube `epsTube h ε` whenever `ε > 0`,
`θ > 0`, and `Real.log N / ε ≤ θ`. -/
lemma mem_epsTube_of_softMin_eq_zero {h : Fin N → E → ℝ} {ε θ : ℝ} {x : E}
    (hε : 0 < ε) (hθ : 0 < θ) (hθ_lb : Real.log N / ε ≤ θ) (hx : softMin h θ x = 0) :
    x ∈ epsTube h ε :=
  Dynamics.mem_epsTube_of_softMin_eq_zero hε hθ hθ_lb hx

end SoftMinBasic

section SoftMinTopology

variable {E : Type*} [TopologicalSpace E] {N : ℕ} [NeZero N]

lemma continuous_softMin {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i)) (θ : ℝ) :
    Continuous (softMin h θ) :=
  Dynamics.continuous_softMin hh θ

lemma continuous_softMinWeight {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i)) (θ : ℝ)
    (i : Fin N) :
    Continuous (softMinWeight h θ i) :=
  Dynamics.continuous_softMinWeight hh θ i

/-- When each `h i` is continuous, `ε > 0`, `θ > 0`, and `Real.log N / ε ≤ θ`, the frontier
of the soft-min safe set `{x | 0 ≤ softMin h θ x}` is contained in `epsTube h ε`. -/
lemma frontier_softMinSet_subset_epsTube {h : Fin N → E → ℝ} (hh : ∀ i, Continuous (h i))
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (hθ_lb : Real.log N / ε ≤ θ) :
    frontier {x : E | 0 ≤ softMin h θ x} ⊆ epsTube h ε :=
  Dynamics.frontier_softMinSet_subset_epsTube hh hε hθ hθ_lb

end SoftMinTopology

section SoftMinCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} [NeZero N]

/-- Mangasarian--Fromovitz constraint qualification (MFCQ) on the boundary of the pointwise
minimum safe set: at every boundary point, some tangent vector strictly increases all active
constraint functions. -/
public abbrev SatisfiesMFCQ := @Dynamics.SatisfiesMFCQ

lemma satisfiesMFCQ_def (h : Fin N → E → ℝ) :
    SatisfiesMFCQ h ↔
      ∀ x ∈ frontier {y : E | 0 ≤ pointwiseMin h y},
        ∃ v : E, ∀ i ∈ activeSet h x, 0 < ⟪gradient (h i) x, v⟫_ℝ :=
  Dynamics.satisfiesMFCQ_iff h

/-- Strict Lie derivative boundary condition along a vector field `F`: on the boundary of the
pointwise minimum safe set, the directional derivative of every active constraint along `F` is
strictly positive. -/
public abbrev StrictLieBoundary := @Dynamics.StrictLieBoundary

lemma strictLieBoundary_def (h : Fin N → E → ℝ) (F : E → E) :
    StrictLieBoundary h F ↔
      ∀ x ∈ frontier {y : E | 0 ≤ pointwiseMin h y},
        ∀ i ∈ activeSet h x, 0 < ⟪gradient (h i) x, F x⟫_ℝ := by
  simp only [Dynamics.strictLieBoundary_iff, Dynamics.lieDeriv_eq_inner_gradient]
  rfl

/-- For `θ ≠ 0`, the soft-min smoothing `softMin h θ` has gradient
`∑ i, softMinWeight h θ i x • gradient (h i) x` at any point where each `h i` is differentiable. -/
lemma hasGradientAt_softMin {h : Fin N → E → ℝ} {θ : ℝ} (hθ : θ ≠ 0) {x : E}
    (hx : ∀ i : Fin N, DifferentiableAt ℝ (h i) x) :
    HasGradientAt (softMin h θ)
      (∑ i : Fin N, softMinWeight h θ i x • gradient (h i) x) x :=
  Dynamics.hasGradientAt_softMin hθ hx

/-- For `θ ≠ 0`, the soft-min smoothing `softMin h θ` is `C¹` whenever every `h i` is `C¹`. -/
lemma contDiff_softMin {h : Fin N → E → ℝ} (hh : ∀ i, ContDiff ℝ 1 (h i)) {θ : ℝ}
    (hθ : θ ≠ 0) :
    ContDiff ℝ 1 (softMin h θ) :=
  Dynamics.contDiff_softMin hh hθ

/-- Gradient of `softMin h θ` at `x` when `θ ≠ 0` and each `h i` is differentiable at `x`. -/
lemma gradient_softMin {h : Fin N → E → ℝ} {θ : ℝ} (hθ : θ ≠ 0) {x : E}
    (hx : ∀ i : Fin N, DifferentiableAt ℝ (h i) x) :
    gradient (softMin h θ) x = ∑ i : Fin N, softMinWeight h θ i x • gradient (h i) x :=
  Dynamics.gradient_softMin hθ hx

/-- Decomposition of the directional derivative `⟪gradient (softMin h θ) x, v⟫_ℝ` into active
and inactive constraint contributions. -/
lemma inner_gradient_softMin_decomp {h : Fin N → E → ℝ} {θ : ℝ} (hθ : θ ≠ 0) {x : E}
    (hx : ∀ i : Fin N, DifferentiableAt ℝ (h i) x) (v : E) :
    ⟪gradient (softMin h θ) x, v⟫_ℝ =
      ∑ i ∈ activeSet h x, softMinWeight h θ i x * ⟪gradient (h i) x, v⟫_ℝ +
        ∑ j ∈ inactiveSet h x, softMinWeight h θ j x * ⟪gradient (h j) x, v⟫_ℝ :=
  Dynamics.inner_gradient_softMin_decomp hθ hx v

end SoftMinCalculus

end Papers.arxiv_2511_13499
