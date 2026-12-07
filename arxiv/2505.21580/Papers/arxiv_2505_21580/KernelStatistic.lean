module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anum Fatima, Gesine Reinert, "A Pure
   Hypothesis Test for Inhomogeneous Random Graph Models Based on a Kernelised Stein
   Discrepancy", arXiv:2505.21580 (v3), https://arxiv.org/abs/2505.21580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Papers.arxiv_2505_21580.Defs

/-!
# IRG Stein Operators, Kernel Stein Discrepancy, and RKHS IRG-gKSS Statistics

This module formalizes the inhomogeneous random graph (IRG) Glauber Stein operator, general and
kernelised Stein discrepancies, and the reproducing kernel Hilbert space (RKHS) graph kernel Stein
statistic (`IRG-gKSS`, together with its closed-form unit-ball supremum evaluation, its
edge-resampled estimator, its multiplicity-weighted rewrite, and its two-sided Monte Carlo
`p`-value) from Anum Fatima and Gesine Reinert, *A Pure Hypothesis Test for Inhomogeneous Random
Graph Models Based on a Kernelised Stein Discrepancy* (`arXiv:2505.21580v3`).

## Main declarations

- **IRG Stein operator and Stein discrepancies**:
  `irgSiteSteinOp`, `irgSiteSteinOp_eq_sub_indicator_mul_edgeDiff`, `irgSiteSteinOp_eq_add_sub`,
  `irgSteinOp`, `irgSteinOp_eq_sum_add_sub`, `steinDiscrepancy`, `kernelSteinDiscrepancy`,
  `kernelSteinDiscrepancy_eq_steinDiscrepancy`.
- **RKHS IRG-gKSS statistic and unit-ball supremum evaluation**:
  `irgSiteRKHSVec`, `inner_irgSiteRKHSVec`, `irgSiteRKHSVec_inner`,
  `irgSiteRKHSVec_eq_sub_indicator_smul`, `irgSteinKernelMatrix`, `irgSteinKernelMatrix_symm`,
  `irgSteinKernelMatrix_self_nonneg`, `irgSteinKernelMatrix_eq_kernel_eval`, `irgGKSS`,
  `irgGKSSSq`, `irgGKSS_eq_norm`, `sq_irgGKSS_eq_irgGKSSSq`, `irgGKSS_nonneg`, `irgGKSSSq_nonneg`.
- **Edge-resampled IRG-gKSS and two-sided Monte Carlo `p`-value**:
  `resampledIrgSteinOp`, `resampledIrgGKSS`, `resampledIrgGKSSSq`, `resampledIrgGKSS_eq_norm`,
  `sq_resampledIrgGKSS_eq_resampledIrgGKSSSq`, `resampledEdgeCount`, `sum_resampledEdgeCount_eq`,
  `resampledIrgGKSSSq_eq_sum_counts`, `irgGKSSPValue`, `irgGKSSPValue_nonneg`,
  `irgGKSSPValue_lt_two`.

## Source correspondence

`Paper_arXiv.tex` (`arXiv:2505.21580v3`):
- Sections 2.2–2.3 and Sections F.1–F.2 (`\eqref{eq:steindiscr}`, `\eqref{eq:ksd}`):
  `steinDiscrepancy`, `kernelSteinDiscrepancy`,
  `kernelSteinDiscrepancy_eq_steinDiscrepancy`.
- Sections 3.1–3.4, Section 5, and Section E (`\label{sec:gof}`, `\eqref{SE_ermm_op}`,
  `\eqref{GD_Stein_Eq}`, `\eqref{t_stat_s_net}`, `\eqref{t_stat_s_net_resamp}`,
  `\eqref{t.st.resamp}`, `\eqref{SE_irg}`): `irgSiteSteinOp`, `irgSteinOp`, `irgSiteRKHSVec`,
  `irgSteinKernelMatrix`, `irgGKSS`, `irgGKSSSq`, `sq_irgGKSS_eq_irgGKSSSq`,
  `resampledIrgSteinOp`, `resampledIrgGKSS`, `resampledIrgGKSSSq`,
  `sq_resampledIrgGKSS_eq_resampledIrgGKSSSq`, `resampledEdgeCount`,
  `resampledIrgGKSSSq_eq_sum_counts`, `irgGKSSPValue`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_21580

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset InnerProductSpace

section SteinAndRKHS

/-- Single-site Glauber IRG Stein operator
`A_IRG^(s) f(G) = p_s (f(G^(s,1)) - f(G)) + (1 - p_s) (f(G^(s,0)) - f(G))`. -/
def irgSiteSteinOp {V : Type*} (p : Sym2 V → unitInterval) (s : Sym2 V)
    (f : SimpleGraph V → ℝ) (G : SimpleGraph V) : ℝ :=
  (p s : ℝ) * (f (setEdge G s true) - f G) + (1 - (p s : ℝ)) * (f (setEdge G s false) - f G)

/-- Definitional unfolding of `irgSiteSteinOp`. -/
theorem irgSiteSteinOp_def {V : Type*} (p : Sym2 V → unitInterval) (s : Sym2 V)
    (f : SimpleGraph V → ℝ) (G : SimpleGraph V) :
    irgSiteSteinOp p s f G =
      (p s : ℝ) * (f (setEdge G s true) - f G) +
        (1 - (p s : ℝ)) * (f (setEdge G s false) - f G) := rfl

/-- Factored centered-indicator representation of the site Stein operator:
`irgSiteSteinOp p s f G = (p_s - 1_{s ∈ E(G)}) * edgeDiff s f G`. -/
theorem irgSiteSteinOp_eq_sub_indicator_mul_edgeDiff {V : Type*}
    (p : Sym2 V → unitInterval) (s : Sym2 V) (f : SimpleGraph V → ℝ) (G : SimpleGraph V)
    [Decidable (s ∈ G.edgeSet)] :
    irgSiteSteinOp p s f G =
      ((p s : ℝ) - if s ∈ G.edgeSet then 1 else 0) * edgeDiff s f G := by
  by_cases hs : s ∈ G.edgeSet
  · have htrue : setEdge G s true = G := setEdge_eq_self_of_mem hs
    simp only [irgSiteSteinOp, edgeDiff_def, hs, ↓reduceIte]
    rw [htrue]
    ring
  · have hfalse : setEdge G s false = G := setEdge_eq_self_of_notMem hs
    simp only [irgSiteSteinOp, edgeDiff_def, hs, ↓reduceIte]
    rw [hfalse]
    ring

/-- Stein-equation decomposition `irgSiteSteinOp p s f G = p_s * Δ_s f(G) + (f(G^(s,0)) - f(G))`. -/
theorem irgSiteSteinOp_eq_add_sub {V : Type*}
    (p : Sym2 V → unitInterval) (s : Sym2 V) (f : SimpleGraph V → ℝ) (G : SimpleGraph V) :
    irgSiteSteinOp p s f G =
      (p s : ℝ) * edgeDiff s f G + (f (setEdge G s false) - f G) := by
  simp only [irgSiteSteinOp, edgeDiff_def]
  ring

/-- Averaged Glauber IRG Stein operator
`A_IRG f(G) = C(|V|, 2)⁻¹ * ∑_{s ∈ E} A_IRG^(s) f(G)`. -/
noncomputable def irgSteinOp {V : Type*} [Fintype V] (p : Sym2 V → unitInterval)
    (f : SimpleGraph V → ℝ) (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decEq V
  ((Fintype.card V).choose 2 : ℝ)⁻¹ *
    ∑ s ∈ nonDiagSym2Finset V, irgSiteSteinOp p s f G

/-- Definitional sum formula for `irgSteinOp` under `[DecidableEq V]`. -/
theorem irgSteinOp_def {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (f : SimpleGraph V → ℝ) (G : SimpleGraph V) :
    irgSteinOp p f G =
      ((Fintype.card V).choose 2 : ℝ)⁻¹ *
        ∑ s ∈ nonDiagSym2Finset V, irgSiteSteinOp p s f G := by
  unfold irgSteinOp
  dsimp only
  have hset : @nonDiagSym2Finset V _ (Classical.decEq V) = nonDiagSym2Finset V := by
    ext e; simp
  rw [hset]

/-- Stein-equation sum form of `irgSteinOp`. -/
theorem irgSteinOp_eq_sum_add_sub {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (f : SimpleGraph V → ℝ) (G : SimpleGraph V) :
    irgSteinOp p f G =
      ((Fintype.card V).choose 2 : ℝ)⁻¹ *
        ∑ s ∈ nonDiagSym2Finset V,
          ((p s : ℝ) * edgeDiff s f G + (f (setEdge G s false) - f G)) := by
  rw [irgSteinOp_def]
  simp_rw [irgSiteSteinOp_eq_add_sub]

/-- General Stein discrepancy `sup_{f ∈ 𝓕} |∫ A f(x) dq(x)|` induced by an operator `A`, a measure
`q`, and a test-function class `𝓕`. -/
noncomputable def steinDiscrepancy {X : Type*} [MeasurableSpace X]
    (A : (X → ℝ) → X → ℝ) (q : Measure X) (𝓕 : Set (X → ℝ)) : ℝ :=
  sSup ((fun f ↦ |∫ x, A f x ∂q|) '' 𝓕)

/-- Definitional unfolding of `steinDiscrepancy`. -/
theorem steinDiscrepancy_def {X : Type*} [MeasurableSpace X]
    (A : (X → ℝ) → X → ℝ) (q : Measure X) (𝓕 : Set (X → ℝ)) :
    steinDiscrepancy A q 𝓕 = sSup ((fun f ↦ |∫ x, A f x ∂q|) '' 𝓕) := rfl

/-- Kernel Stein Discrepancy (KSD): supremum of `|∫ A f(x) dq(x)|` as `f` ranges over the closed
unit ball of a real-valued reproducing kernel Hilbert space `H` on `X`. -/
noncomputable def kernelSteinDiscrepancy {X : Type*} [MeasurableSpace X]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (A : (X → ℝ) → X → ℝ) (q : Measure X) : ℝ :=
  sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = |∫ x, A f x ∂q|}

/-- Definitional unfolding of `kernelSteinDiscrepancy`. -/
theorem kernelSteinDiscrepancy_def {X : Type*} [MeasurableSpace X]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (A : (X → ℝ) → X → ℝ) (q : Measure X) :
    kernelSteinDiscrepancy H A q = sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = |∫ x, A f x ∂q|} := rfl

/-- `kernelSteinDiscrepancy H A q` is the `steinDiscrepancy` over the image in `X → ℝ` of the
closed unit ball of `H`. -/
theorem kernelSteinDiscrepancy_eq_steinDiscrepancy {X : Type*} [MeasurableSpace X]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
    (A : (X → ℝ) → X → ℝ) (q : Measure X) :
    kernelSteinDiscrepancy H A q =
      steinDiscrepancy A q ((fun f : H ↦ (f : X → ℝ)) '' Metric.closedBall 0 1) := by
  rw [kernelSteinDiscrepancy_def, steinDiscrepancy_def, ← Set.image_comp]
  congr 1
  ext r
  simp [Metric.mem_closedBall, dist_zero_right, eq_comm]

private lemma inner_kerFun_one {X : Type*}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (f : H) (x : X) :
    ⟪f, RKHS.kerFun H x 1⟫_ℝ = f x := by
  rw [RKHS.inner_kerFun]
  simp

private lemma kerFun_one_inner {X : Type*}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (x : X) (f : H) :
    ⟪RKHS.kerFun H x 1, f⟫_ℝ = f x := by
  rw [RKHS.kerFun_inner]
  simp

private lemma inner_kerFun_one_kerFun_one {X : Type*}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (x y : X) :
    ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ = RKHS.kernel H x y 1 := by
  rw [kerFun_one_inner, RKHS.kerFun_apply]

/-- RKHS feature-difference vector `A_IRG^(s) K(G, ·) ∈ H` representing `irgSiteSteinOp p s · G`
via the inner product in `H`. -/
noncomputable def irgSiteRKHSVec {V : Type*}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (s : Sym2 V) (G : SimpleGraph V) : H :=
  (p s : ℝ) • (RKHS.kerFun H (setEdge G s true) 1 - RKHS.kerFun H G 1) +
    (1 - (p s : ℝ)) • (RKHS.kerFun H (setEdge G s false) 1 - RKHS.kerFun H G 1)

/-- Definitional unfolding of `irgSiteRKHSVec`. -/
theorem irgSiteRKHSVec_def {V : Type*}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (s : Sym2 V) (G : SimpleGraph V) :
    irgSiteRKHSVec H p s G =
      (p s : ℝ) • (RKHS.kerFun H (setEdge G s true) 1 - RKHS.kerFun H G 1) +
        (1 - (p s : ℝ)) • (RKHS.kerFun H (setEdge G s false) 1 - RKHS.kerFun H G 1) := rfl

/-- Right reproducing identity `⟪f, irgSiteRKHSVec H p s G⟫_ℝ = irgSiteSteinOp p s f G`. -/
@[simp]
theorem inner_irgSiteRKHSVec {V : Type*}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (s : Sym2 V) (G : SimpleGraph V) (f : H) :
    ⟪f, irgSiteRKHSVec H p s G⟫_ℝ = irgSiteSteinOp p s f G := by
  simp only [irgSiteRKHSVec, irgSiteSteinOp, inner_add_right, inner_smul_right, inner_sub_right,
    inner_kerFun_one]

/-- Left reproducing identity `⟪irgSiteRKHSVec H p s G, f⟫_ℝ = irgSiteSteinOp p s f G`. -/
@[simp]
theorem irgSiteRKHSVec_inner {V : Type*}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (s : Sym2 V) (G : SimpleGraph V) (f : H) :
    ⟪irgSiteRKHSVec H p s G, f⟫_ℝ = irgSiteSteinOp p s f G := by
  rw [real_inner_comm, inner_irgSiteRKHSVec]

/-- Factored form of `irgSiteRKHSVec` as `(p_s - 1_{s ∈ E(G)})` times the single-edge kernel
difference `K(G^(s,1), ·) - K(G^(s,0), ·)`. -/
theorem irgSiteRKHSVec_eq_sub_indicator_smul {V : Type*}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (s : Sym2 V) (G : SimpleGraph V)
    [Decidable (s ∈ G.edgeSet)] :
    irgSiteRKHSVec H p s G =
      ((p s : ℝ) - if s ∈ G.edgeSet then 1 else 0) •
        (RKHS.kerFun H (setEdge G s true) 1 - RKHS.kerFun H (setEdge G s false) 1) := by
  ext G'
  by_cases hs : s ∈ G.edgeSet
  · have htrue : setEdge G s true = G := setEdge_eq_self_of_mem hs
    simp only [irgSiteRKHSVec, hs, ↓reduceIte, RKHS.coe_add, RKHS.coe_smul, RKHS.coe_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [htrue]
    ring
  · have hfalse : setEdge G s false = G := setEdge_eq_self_of_notMem hs
    simp only [irgSiteRKHSVec, hs, ↓reduceIte, RKHS.coe_add, RKHS.coe_smul, RKHS.coe_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hfalse]
    ring

/-- Stein kernel Gram matrix `h_G(s, s') = ⟪irgSiteRKHSVec H p s G, irgSiteRKHSVec H p s' G⟫_ℝ`. -/
noncomputable def irgSteinKernelMatrix {V : Type*}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) (s s' : Sym2 V) : ℝ :=
  ⟪irgSiteRKHSVec H p s G, irgSiteRKHSVec H p s' G⟫_ℝ

/-- Definitional unfolding of `irgSteinKernelMatrix`. -/
theorem irgSteinKernelMatrix_def {V : Type*}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) (s s' : Sym2 V) :
    irgSteinKernelMatrix H p G s s' =
      ⟪irgSiteRKHSVec H p s G, irgSiteRKHSVec H p s' G⟫_ℝ := rfl

/-- `irgSteinKernelMatrix H p G` is symmetric in `s` and `s'`. -/
theorem irgSteinKernelMatrix_symm {V : Type*}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) (s s' : Sym2 V) :
    irgSteinKernelMatrix H p G s s' = irgSteinKernelMatrix H p G s' s :=
  real_inner_comm _ _

/-- Diagonal entries `irgSteinKernelMatrix H p G s s` are nonnegative. -/
theorem irgSteinKernelMatrix_self_nonneg {V : Type*}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) (s : Sym2 V) :
    0 ≤ irgSteinKernelMatrix H p G s s :=
  real_inner_self_nonneg

/-- Explicit four-term scalar-kernel evaluation of `irgSteinKernelMatrix H p G s s'` via
`RKHS.kernel H · · 1`. -/
theorem irgSteinKernelMatrix_eq_kernel_eval {V : Type*}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) (s s' : Sym2 V)
    [Decidable (s ∈ G.edgeSet)] [Decidable (s' ∈ G.edgeSet)] :
    irgSteinKernelMatrix H p G s s' =
      ((p s : ℝ) - if s ∈ G.edgeSet then 1 else 0) *
        ((p s' : ℝ) - if s' ∈ G.edgeSet then 1 else 0) *
        (RKHS.kernel H (setEdge G s true) (setEdge G s' true) 1 -
          RKHS.kernel H (setEdge G s true) (setEdge G s' false) 1 -
          RKHS.kernel H (setEdge G s false) (setEdge G s' true) 1 +
          RKHS.kernel H (setEdge G s false) (setEdge G s' false) 1) := by
  rw [irgSteinKernelMatrix_def, irgSiteRKHSVec_eq_sub_indicator_smul H p s G,
    irgSiteRKHSVec_eq_sub_indicator_smul H p s' G, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [inner_kerFun_one_kerFun_one]
  ring

private lemma sSup_unitBall_abs_inner_eq_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) :
    sSup {r : ℝ | ∃ f : E, ‖f‖ ≤ 1 ∧ r = |⟪f, v⟫_ℝ|} = ‖v‖ := by
  have hub : ∀ r ∈ {r : ℝ | ∃ f : E, ‖f‖ ≤ 1 ∧ r = |⟪f, v⟫_ℝ|}, r ≤ ‖v‖ := by
    rintro _ ⟨f, hf, rfl⟩
    exact (abs_real_inner_le_norm f v).trans
      ((mul_le_mul_of_nonneg_right hf (norm_nonneg v)).trans (one_mul ‖v‖).le)
  have hmem : ‖v‖ ∈ {r : ℝ | ∃ f : E, ‖f‖ ≤ 1 ∧ r = |⟪f, v⟫_ℝ|} := by
    by_cases hv : v = 0
    · exact ⟨0, by simp, by simp [hv]⟩
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hpos.ne',
          abs_of_pos hpos]
  exact le_antisymm (csSup_le ⟨‖v‖, hmem⟩ hub) (le_csSup ⟨‖v‖, hub⟩ hmem)

/-- Empirical IRG graph kernel Stein statistic `IRG-gKSS(p; G)`: the supremum of
`|irgSteinOp p f G|` over `f` in the closed unit ball of `H`. -/
noncomputable def irgGKSS {V : Type*} [Fintype V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) : ℝ :=
  sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = |irgSteinOp p f G|}

/-- Definitional unfolding of `irgGKSS`. -/
theorem irgGKSS_def {V : Type*} [Fintype V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) :
    irgGKSS H p G = sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = |irgSteinOp p f G|} := rfl

/-- Closed-form quadratic statistic `IRG-gKSS²(p; G)` given by the normalized double sum of
`irgSteinKernelMatrix H p G s s'` over all non-diagonal pairs `s, s'`. -/
noncomputable def irgGKSSSq {V : Type*} [Fintype V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decEq V
  (((Fintype.card V).choose 2 : ℝ) ^ 2)⁻¹ *
    ∑ s ∈ nonDiagSym2Finset V, ∑ s' ∈ nonDiagSym2Finset V, irgSteinKernelMatrix H p G s s'

/-- Definitional double-sum formula for `irgGKSSSq` under `[DecidableEq V]`. -/
theorem irgGKSSSq_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) :
    irgGKSSSq H p G =
      (((Fintype.card V).choose 2 : ℝ) ^ 2)⁻¹ *
        ∑ s ∈ nonDiagSym2Finset V, ∑ s' ∈ nonDiagSym2Finset V, irgSteinKernelMatrix H p G s s' := by
  unfold irgGKSSSq
  dsimp only
  have hset : @nonDiagSym2Finset V _ (Classical.decEq V) = nonDiagSym2Finset V := by
    ext e; simp
  rw [hset]

/-- Exact Hilbert-norm evaluation of the unit-ball supremum `irgGKSS H p G`. -/
theorem irgGKSS_eq_norm {V : Type*} [Fintype V] [DecidableEq V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) :
    irgGKSS H p G =
      ‖((Fintype.card V).choose 2 : ℝ)⁻¹ •
        ∑ s ∈ nonDiagSym2Finset V, irgSiteRKHSVec H p s G‖ := by
  rw [irgGKSS_def, ← sSup_unitBall_abs_inner_eq_norm]
  congr 1
  ext r
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  rw [irgSteinOp_def, inner_smul_right, inner_sum]
  simp_rw [inner_irgSiteRKHSVec]

/-- Exact unit-ball supremum identity `(irgGKSS H p G) ^ 2 = irgGKSSSq H p G`. -/
theorem sq_irgGKSS_eq_irgGKSSSq {V : Type*} [Fintype V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) :
    (irgGKSS H p G) ^ 2 = irgGKSSSq H p G := by
  classical
  rw [irgGKSS_eq_norm, irgGKSSSq_def, ← real_inner_self_eq_norm_sq, real_inner_smul_left,
    real_inner_smul_right, sum_inner, ← mul_assoc, ← sq, inv_pow]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_sum]
  rfl

/-- `irgGKSS H p G` is nonnegative. -/
theorem irgGKSS_nonneg {V : Type*} [Fintype V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) :
    0 ≤ irgGKSS H p G := by
  classical
  rw [irgGKSS_eq_norm]
  exact norm_nonneg _

/-- `irgGKSSSq H p G` is nonnegative. -/
theorem irgGKSSSq_nonneg {V : Type*} [Fintype V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) :
    0 ≤ irgGKSSSq H p G := by
  rw [← sq_irgGKSS_eq_irgGKSSSq]
  exact sq_nonneg _

/-- Edge-resampled IRG Stein operator `B⁻¹ * ∑_{b : Fin B} A_IRG^(sample b) f(G)`. -/
noncomputable def resampledIrgSteinOp {V : Type*} {B : ℕ} (p : Sym2 V → unitInterval)
    (sample : Fin B → Sym2 V) (f : SimpleGraph V → ℝ) (G : SimpleGraph V) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B, irgSiteSteinOp p (sample b) f G

/-- Definitional unfolding of `resampledIrgSteinOp`. -/
theorem resampledIrgSteinOp_def {V : Type*} {B : ℕ} (p : Sym2 V → unitInterval)
    (sample : Fin B → Sym2 V) (f : SimpleGraph V → ℝ) (G : SimpleGraph V) :
    resampledIrgSteinOp p sample f G =
      (B : ℝ)⁻¹ * ∑ b : Fin B, irgSiteSteinOp p (sample b) f G := rfl

/-- Edge-resampled IRG-gKSS statistic: supremum of `|resampledIrgSteinOp p sample f G|` over the
closed unit ball of `H`. -/
noncomputable def resampledIrgGKSS {V : Type*} {B : ℕ}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (sample : Fin B → Sym2 V) (G : SimpleGraph V) : ℝ :=
  sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = |resampledIrgSteinOp p sample f G|}

/-- Definitional unfolding of `resampledIrgGKSS`. -/
theorem resampledIrgGKSS_def {V : Type*} {B : ℕ}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (sample : Fin B → Sym2 V) (G : SimpleGraph V) :
    resampledIrgGKSS H p sample G =
      sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = |resampledIrgSteinOp p sample f G|} := rfl

/-- Closed-form quadratic edge-resampled statistic
`B⁻² * ∑_{b, b' : Fin B} irgSteinKernelMatrix H p G (sample b) (sample b')`. -/
noncomputable def resampledIrgGKSSSq {V : Type*} {B : ℕ}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (sample : Fin B → Sym2 V) (G : SimpleGraph V) : ℝ :=
  ((B : ℝ) ^ 2)⁻¹ *
    ∑ b : Fin B, ∑ b' : Fin B, irgSteinKernelMatrix H p G (sample b) (sample b')

/-- Definitional unfolding of `resampledIrgGKSSSq`. -/
theorem resampledIrgGKSSSq_def {V : Type*} {B : ℕ}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (sample : Fin B → Sym2 V) (G : SimpleGraph V) :
    resampledIrgGKSSSq H p sample G =
      ((B : ℝ) ^ 2)⁻¹ *
        ∑ b : Fin B, ∑ b' : Fin B, irgSteinKernelMatrix H p G (sample b) (sample b') := rfl

/-- Exact Hilbert-norm evaluation of the resampled unit-ball supremum `resampledIrgGKSS`. -/
theorem resampledIrgGKSS_eq_norm {V : Type*} {B : ℕ}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (sample : Fin B → Sym2 V) (G : SimpleGraph V) :
    resampledIrgGKSS H p sample G =
      ‖(B : ℝ)⁻¹ • ∑ b : Fin B, irgSiteRKHSVec H p (sample b) G‖ := by
  rw [resampledIrgGKSS_def, ← sSup_unitBall_abs_inner_eq_norm]
  congr 1
  ext r
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  rw [resampledIrgSteinOp_def, inner_smul_right, inner_sum]
  simp_rw [inner_irgSiteRKHSVec]

/-- Exact unit-ball supremum identity `(resampledIrgGKSS H p sample G) ^ 2 =
resampledIrgGKSSSq H p sample G`. -/
theorem sq_resampledIrgGKSS_eq_resampledIrgGKSSSq {V : Type*} {B : ℕ}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (sample : Fin B → Sym2 V) (G : SimpleGraph V) :
    (resampledIrgGKSS H p sample G) ^ 2 = resampledIrgGKSSSq H p sample G := by
  rw [resampledIrgGKSS_eq_norm, resampledIrgGKSSSq_def, ← real_inner_self_eq_norm_sq,
    real_inner_smul_left, real_inner_smul_right, sum_inner, ← mul_assoc, ← sq, inv_pow]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [inner_sum]
  rfl

/-- `resampledIrgGKSS H p sample G` is nonnegative. -/
theorem resampledIrgGKSS_nonneg {V : Type*} {B : ℕ}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (sample : Fin B → Sym2 V) (G : SimpleGraph V) :
    0 ≤ resampledIrgGKSS H p sample G := by
  rw [resampledIrgGKSS_eq_norm]
  exact norm_nonneg _

/-- `resampledIrgGKSSSq H p sample G` is nonnegative. -/
theorem resampledIrgGKSSSq_nonneg {V : Type*} {B : ℕ}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) (sample : Fin B → Sym2 V) (G : SimpleGraph V) :
    0 ≤ resampledIrgGKSSSq H p sample G := by
  rw [← sq_resampledIrgGKSS_eq_resampledIrgGKSSSq]
  exact sq_nonneg _

/-- Multiplicity `k_s` of vertex pair `s` in a resampled sequence `sample : Fin B → Sym2 V`. -/
noncomputable def resampledEdgeCount {V : Type*} {B : ℕ}
    (sample : Fin B → Sym2 V) (s : Sym2 V) : ℕ :=
  let _ := Classical.decEq V
  (Finset.univ.filter fun b : Fin B ↦ sample b = s).card

/-- Definitional filter-cardinality formula for `resampledEdgeCount` under `[DecidableEq V]`. -/
theorem resampledEdgeCount_def {V : Type*} [DecidableEq V] {B : ℕ}
    (sample : Fin B → Sym2 V) (s : Sym2 V) :
    resampledEdgeCount sample s = (Finset.univ.filter fun b : Fin B ↦ sample b = s).card := by
  unfold resampledEdgeCount
  exact congrArg Finset.card (by ext b; simp)

private lemma sum_comp_sample_eq_sum_resampledEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    {B : ℕ} {sample : Fin B → Sym2 V}
    (hsample : ∀ b : Fin B, sample b ∈ nonDiagSym2Finset V) (φ : Sym2 V → ℝ) :
    ∑ b : Fin B, φ (sample b) =
      ∑ s ∈ nonDiagSym2Finset V, (resampledEdgeCount sample s : ℝ) * φ s := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := sample) (t := nonDiagSym2Finset V)
    (fun b _ ↦ hsample b)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcongr : ∀ b ∈ (Finset.univ.filter fun b : Fin B ↦ sample b = s), φ (sample b) = φ s :=
    fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, ← resampledEdgeCount_def, nsmul_eq_mul]

/-- The edge multiplicities `resampledEdgeCount sample s` sum over `nonDiagSym2Finset V` to `B`
whenever all sampled pairs are non-diagonal. -/
theorem sum_resampledEdgeCount_eq {V : Type*} [Fintype V] [DecidableEq V] {B : ℕ}
    {sample : Fin B → Sym2 V} (hsample : ∀ b : Fin B, sample b ∈ nonDiagSym2Finset V) :
    ∑ s ∈ nonDiagSym2Finset V, resampledEdgeCount sample s = B := by
  have h := sum_comp_sample_eq_sum_resampledEdgeCount hsample (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

/-- Multiplicity-weighted rewrite of `resampledIrgGKSSSq`: when every sampled pair belongs to
`nonDiagSym2Finset V`, the double sum over `Fin B` rewrites as the `k_s k_{s'}`-weighted double
sum over `nonDiagSym2Finset V`. -/
theorem resampledIrgGKSSSq_eq_sum_counts {V : Type*} [Fintype V] [DecidableEq V] {B : ℕ}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (p : Sym2 V → unitInterval) {sample : Fin B → Sym2 V}
    (hsample : ∀ b : Fin B, sample b ∈ nonDiagSym2Finset V) (G : SimpleGraph V) :
    resampledIrgGKSSSq H p sample G =
      ((B : ℝ) ^ 2)⁻¹ *
        ∑ s ∈ nonDiagSym2Finset V, ∑ s' ∈ nonDiagSym2Finset V,
          (resampledEdgeCount sample s : ℝ) * (resampledEdgeCount sample s' : ℝ) *
            irgSteinKernelMatrix H p G s s' := by
  rw [resampledIrgGKSSSq_def,
    sum_comp_sample_eq_sum_resampledEdgeCount hsample
      (fun s ↦ ∑ b' : Fin B, irgSteinKernelMatrix H p G s (sample b'))]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sum_comp_sample_eq_sum_resampledEdgeCount hsample
      (fun s' ↦ irgSteinKernelMatrix H p G s s'), Finset.mul_sum]
  exact Finset.sum_congr rfl fun s' _ ↦ (mul_assoc _ _ _).symm

/-- Two-sided Monte Carlo `p`-value
`2 * min (#{i | nullStats i ≤ obsStat} / (M + 1), #{i | obsStat ≤ nullStats i} / (M + 1))`
for the `IRG-gKSS` test from `M` simulated null statistics. -/
noncomputable def irgGKSSPValue {M : ℕ} (nullStats : Fin M → ℝ) (obsStat : ℝ) : ℝ :=
  2 * min
    (((Finset.univ.filter fun i : Fin M ↦ nullStats i ≤ obsStat).card : ℝ) / ((M : ℝ) + 1))
    (((Finset.univ.filter fun i : Fin M ↦ obsStat ≤ nullStats i).card : ℝ) / ((M : ℝ) + 1))

/-- Definitional unfolding of `irgGKSSPValue`. -/
theorem irgGKSSPValue_def {M : ℕ} (nullStats : Fin M → ℝ) (obsStat : ℝ) :
    irgGKSSPValue nullStats obsStat =
      2 * min
        (((Finset.univ.filter fun i : Fin M ↦ nullStats i ≤ obsStat).card : ℝ) / ((M : ℝ) + 1))
        (((Finset.univ.filter fun i : Fin M ↦ obsStat ≤ nullStats i).card : ℝ) / ((M : ℝ) + 1)) :=
  rfl

/-- The two-sided Monte Carlo `p`-value `irgGKSSPValue nullStats obsStat` is nonnegative. -/
theorem irgGKSSPValue_nonneg {M : ℕ} (nullStats : Fin M → ℝ) (obsStat : ℝ) :
    0 ≤ irgGKSSPValue nullStats obsStat := by
  rw [irgGKSSPValue_def]
  positivity

/-- The two-sided Monte Carlo `p`-value `irgGKSSPValue nullStats obsStat` is strictly less than
`2`. -/
theorem irgGKSSPValue_lt_two {M : ℕ} (nullStats : Fin M → ℝ) (obsStat : ℝ) :
    irgGKSSPValue nullStats obsStat < 2 := by
  rw [irgGKSSPValue_def]
  have hcard : ((Finset.univ.filter fun i : Fin M ↦ nullStats i ≤ obsStat).card : ℝ) ≤ M := by
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin M)) _).trans_eq
      (by simp)
  have hdiv : ((Finset.univ.filter fun i : Fin M ↦ nullStats i ≤ obsStat).card : ℝ) /
      ((M : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith [min_le_left
    (((Finset.univ.filter fun i : Fin M ↦ nullStats i ≤ obsStat).card : ℝ) / ((M : ℝ) + 1))
    (((Finset.univ.filter fun i : Fin M ↦ obsStat ≤ nullStats i).card : ℝ) / ((M : ℝ) + 1))]

end SteinAndRKHS

end Papers.arxiv_2505_21580
