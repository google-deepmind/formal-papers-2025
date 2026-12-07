module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "Min-max relations for tuples
   of operators in terms of component spaces", arXiv:2503.10128v2,
   https://arxiv.org/abs/2503.10128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10128.Defs
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Distance Min-Max Relations for Operator Tuples in $\ell_p^d$-Sums ($1 \le p < \infty$)

This module formalizes Section 2 (results for $1 \le p < \infty$, lines 141--268) of Arpita Mal,
*"Min-max relations for tuples of operators in terms of component spaces"* (`arXiv:2503.10128v2`):

* `lp_sum_infDist_apply_le`: unit-ball pointwise lower bound
  `∑ j, infDist (T j x) (span 𝕜 {S j x}) ^ p ≤ infDist (tupleOp p T) (tupleOpSpan 𝕜 p S) ^ p`.
* `prop_04`, `eq_012`: when `X` is reflexive and the best approximation residual
  `compactTupleOp p (T - scalarTuple z₀ S)` is smooth, there exists an extreme point
  `x ∈ M_{\mathcal{T}^0} ∩ E_X` where each component attains `infDist (T j x) (span 𝕜 {S j x})`
  and the `p`-th power of the tuple distance splits as the sum of the `p`-th powers of the
  component pointwise distances.
* `eq_013`: consequent upper bound
  `infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S) ^ p ≤`
  `∑ j, infDist (T j) (span 𝕜 {S j}) ^ p`.
* `lem_02`, `eq_01`: under nonempty common norm attainment `⋂ i, M_{T_i} ≠ ∅`,
  `M_{\mathcal{T}} = ⋂ i, M_{T_i}` and `‖compactTupleOp p T‖ ^ p = ∑ i, ‖T i‖ ^ p`.
* `th_02`, `eq_02`, `eq_07`: when `X` is reflexive, target spaces coincide, and the residual
  operators `T j - z₀ j • S j` share a norm-attaining unit vector, `z₀ j • S j` is a best
  approximation to `T j` for every `j` and the `p`-th power of the tuple distance equals
  `∑ j, infDist (T j) (span 𝕜 {S j}) ^ p`.
* `ex_01_a`, `ex_01_b`: concrete families of compact operator tuples (hyperplane-decomposed
  operators on general Banach spaces and diagonal `c₀`-multipliers on `ℓ^m(ℕ, 𝕜)`) satisfying
  shared norm attainment and the additive `p`-power distance identity.

## Main declarations

* `Papers.arxiv_2503_10128.lp_sum_infDist_apply_le`
* `Papers.arxiv_2503_10128.prop_04`, `Papers.arxiv_2503_10128.eq_012`
* `Papers.arxiv_2503_10128.eq_013`
* `Papers.arxiv_2503_10128.lem_02`, `Papers.arxiv_2503_10128.eq_01`
* `Papers.arxiv_2503_10128.th_02`, `Papers.arxiv_2503_10128.eq_02`,
  `Papers.arxiv_2503_10128.eq_07`
* `Papers.arxiv_2503_10128.ex_01_a`, `Papers.arxiv_2503_10128.ex_01_b`

## Source correspondence

- `Tuple-AFA-r1.tex` (`arXiv:2503.10128v2`):
  - Section 2, line 141: `lp_sum_infDist_apply_le`.
  - Proposition 2.1: `prop_04`, `eq_012`.
  - Equation (2.2): `eq_013`.
  - Lemma 2.2: `lem_02`, `eq_01`.
  - Theorem 2.3: `th_02`, `eq_02`, `eq_07`.
  - Example 2.4: `ex_01_a`, `ex_01_b`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal lp

namespace Papers.arxiv_2503_10128

section Helpers

variable {𝕜 ι : Type*} [Fintype ι] [RCLike 𝕜]

private lemma compactOperator_norm_coe
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (A : compactOperator (RingHom.id 𝕜) E F) :
    ‖(A : E →L[𝕜] F)‖ = ‖A‖ :=
  rfl

private lemma infDist_add_mem_submodule
    {E : Type*} [SeminormedAddCommGroup E] [Module 𝕜 E]
    (u : E) {w : E} (K : Submodule 𝕜 E) (hw : w ∈ K) :
    Metric.infDist (u + w) (K : Set E) = Metric.infDist u (K : Set E) := by
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist ⟨0, K.zero_mem⟩).mpr fun y hy ↦ ?_
    calc
      Metric.infDist (u + w) (K : Set E) ≤ dist (u + w) (y + w) :=
        Metric.infDist_le_dist_of_mem (K.add_mem hy hw)
      _ = dist u y := dist_add_right u y w
  · refine (Metric.le_infDist ⟨0, K.zero_mem⟩).mpr fun y hy ↦ ?_
    calc
      Metric.infDist u (K : Set E) ≤ dist u (y - w) :=
        Metric.infDist_le_dist_of_mem (K.sub_mem hy hw)
      _ = dist (u + w) y := by
        simp [dist_eq_norm, sub_eq_add_neg, add_assoc]

private lemma toReal_pos_of_ne_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp

private lemma piLp_norm_rpow_eq_sum
    {Y : ι → Type*} [∀ i, SeminormedAddCommGroup (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (v : PiLp p Y) :
    ‖v‖ ^ p.toReal = ∑ i : ι, ‖v i‖ ^ p.toReal := by
  have hp0 : 0 < p.toReal := toReal_pos_of_ne_top hp
  rw [PiLp.norm_eq_sum hp0, one_div,
    Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hp0.ne']

private lemma norm_tupleOp_rpow_le_sum
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : ι → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (T : ∀ i : ι, X →L[𝕜] Y i) :
    ‖tupleOp p T‖ ^ p.toReal ≤ ∑ i : ι, ‖T i‖ ^ p.toReal := by
  have hp0 : 0 < p.toReal := toReal_pos_of_ne_top hp
  have hsum_nonneg : 0 ≤ ∑ i : ι, ‖T i‖ ^ p.toReal :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnorm_le : ‖tupleOp p T‖ ≤ (∑ i : ι, ‖T i‖ ^ p.toReal) ^ (1 / p.toReal) := by
    refine (tupleOp p T).opNorm_le_bound (Real.rpow_nonneg hsum_nonneg _) fun x ↦ ?_
    have hx_sum :
        ‖tupleOp p T x‖ ^ p.toReal ≤ (∑ i : ι, ‖T i‖ ^ p.toReal) * ‖x‖ ^ p.toReal := by
      rw [piLp_norm_rpow_eq_sum hp (tupleOp p T x), Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [tupleOp_apply, ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) ((T i).le_opNorm x) hp0.le
    calc
      ‖tupleOp p T x‖ = (‖tupleOp p T x‖ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']
      _ ≤ ((∑ i : ι, ‖T i‖ ^ p.toReal) * ‖x‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (by positivity) hx_sum (by positivity)
      _ = (∑ i : ι, ‖T i‖ ^ p.toReal) ^ (1 / p.toReal) * ‖x‖ := by
        rw [Real.mul_rpow hsum_nonneg (by positivity), one_div,
          Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']
  calc
    ‖tupleOp p T‖ ^ p.toReal ≤ ((∑ i : ι, ‖T i‖ ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp0.le
    _ = ∑ i : ι, ‖T i‖ ^ p.toReal := by
      rw [one_div, Real.rpow_inv_rpow hsum_nonneg hp0.ne']

private lemma norm_compactTupleOp_rpow_le_sum
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : ι → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)) :
    ‖compactTupleOp p T‖ ^ p.toReal ≤ ∑ i : ι, ‖T i‖ ^ p.toReal := by
  have h1 : ‖compactTupleOp p T‖ = ‖tupleOp p (fun i ↦ (T i : X →L[𝕜] Y i))‖ := by
    rw [← compactOperator_norm_coe (compactTupleOp p T), coe_compactTupleOp]
  rw [h1]
  simpa only [compactOperator_norm_coe] using
    norm_tupleOp_rpow_le_sum hp (fun i ↦ (T i : X →L[𝕜] Y i))

private lemma infDist_span_singleton_eq_norm_of_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (u v : E) (z₀ : 𝕜) (hmin : ∀ c : 𝕜, ‖u - z₀ • v‖ ≤ ‖u - z₀ • v + c • v‖) :
    Metric.infDist u (Submodule.span 𝕜 ({v} : Set E)) = ‖u - z₀ • v‖ := by
  refine le_antisymm ?_ ?_
  · have hmem : z₀ • v ∈ Submodule.span 𝕜 ({v} : Set E) :=
      Submodule.mem_span_singleton.mpr ⟨z₀, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hmem).trans_eq (dist_eq_norm u (z₀ • v))
  · refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun w hw ↦ ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [dist_eq_norm]
    have hrewrite : u - a • v = u - z₀ • v + (z₀ - a) • v := by
      rw [sub_smul]
      abel
    rw [hrewrite]
    exact hmin (z₀ - a)

private lemma infDist_tuple_eq_sum_of_common_attaining_annihilator
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    {x : X} (hx_norm : ‖x‖ = 1)
    (hT_att : ∀ j : ι, ‖(T j).1 x‖ = ‖T j‖)
    (hS_zero : ∀ j : ι, (S j).1 x = 0) :
    (∀ j : ι, Metric.infDist (T j) (Submodule.span 𝕜 ({S j} : Set _)) = ‖T j‖) ∧
      (Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal =
        ∑ j : ι, (Metric.infDist (T j) (Submodule.span 𝕜 ({S j} : Set _))) ^ p.toReal := by
  have hp0 : 0 < p.toReal := toReal_pos_of_ne_top hp
  have hsum_nonneg : 0 ≤ ∑ j : ι, ‖T j‖ ^ p.toReal :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hcomp_dist :
      ∀ j : ι, Metric.infDist (T j) (Submodule.span 𝕜 ({S j} : Set _)) = ‖T j‖ := by
    intro j
    refine le_antisymm ?_ ?_
    · exact (Metric.infDist_le_dist_of_mem (Submodule.zero_mem _)).trans_eq (by simp)
    · refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun w hw ↦ ?_
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [dist_eq_norm]
      calc
        ‖T j‖ = ‖(T j).1 x‖ := (hT_att j).symm
        _ = ‖(T j - c • S j).1 x‖ := by simp [hS_zero j]
        _ ≤ ‖(T j - c • S j).1‖ * ‖x‖ := (T j - c • S j).1.le_opNorm x
        _ = ‖T j - c • S j‖ := by rw [compactOperator_norm_coe, hx_norm, mul_one]
  refine ⟨hcomp_dist, ?_⟩
  have hspan_ne :
      (compactTupleOpSpan 𝕜 p S :
        Set (compactOperator (RingHom.id 𝕜) X (PiLp p Y))).Nonempty :=
    ⟨0, Submodule.zero_mem _⟩
  have hinf_le_sum :
      (Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal ≤
        ∑ j : ι, ‖T j‖ ^ p.toReal := by
    have hle0 :
        Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S) ≤
          ‖compactTupleOp p T‖ :=
      (Metric.infDist_le_dist_of_mem (Submodule.zero_mem _)).trans_eq (by simp)
    calc
      (Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal ≤
          ‖compactTupleOp p T‖ ^ p.toReal :=
        Real.rpow_le_rpow Metric.infDist_nonneg hle0 hp0.le
      _ ≤ ∑ j : ι, ‖T j‖ ^ p.toReal := norm_compactTupleOp_rpow_le_sum hp T
  have hsum_le_inf :
      (∑ j : ι, ‖T j‖ ^ p.toReal) ^ (1 / p.toReal) ≤
        Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S) := by
    refine (Metric.le_infDist hspan_ne).mpr fun W hW ↦ ?_
    obtain ⟨z, rfl⟩ := (mem_compactTupleOpSpan_iff p S W).mp hW
    rw [dist_eq_norm, ← compactTupleOp_sub]
    have hsub_pow :
        ∑ j : ι, ‖T j‖ ^ p.toReal ≤ ‖compactTupleOp p (T - scalarTuple z S)‖ ^ p.toReal := by
      calc
        ∑ j : ι, ‖T j‖ ^ p.toReal = ∑ j : ι, ‖(T j).1 x‖ ^ p.toReal := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hT_att j]
        _ = ∑ j : ι, ‖((compactTupleOp p (T - scalarTuple z S)).1 x) j‖ ^ p.toReal := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [hS_zero j]
        _ = ‖(compactTupleOp p (T - scalarTuple z S)).1 x‖ ^ p.toReal :=
          (piLp_norm_rpow_eq_sum hp _).symm
        _ ≤ (‖(compactTupleOp p (T - scalarTuple z S)).1‖ * ‖x‖) ^ p.toReal :=
          Real.rpow_le_rpow (norm_nonneg _)
            ((compactTupleOp p (T - scalarTuple z S)).1.le_opNorm x) hp0.le
        _ = ‖compactTupleOp p (T - scalarTuple z S)‖ ^ p.toReal := by
          rw [compactOperator_norm_coe, hx_norm, mul_one]
    calc
      (∑ j : ι, ‖T j‖ ^ p.toReal) ^ (1 / p.toReal) ≤
          (‖compactTupleOp p (T - scalarTuple z S)‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow hsum_nonneg hsub_pow (by positivity)
      _ = ‖compactTupleOp p (T - scalarTuple z S)‖ := by
        rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']
  have hsum_le_inf_pow :
      ∑ j : ι, ‖T j‖ ^ p.toReal ≤
        (Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal := by
    calc
      ∑ j : ι, ‖T j‖ ^ p.toReal =
          ((∑ j : ι, ‖T j‖ ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal := by
        rw [one_div, Real.rpow_inv_rpow hsum_nonneg hp0.ne']
      _ ≤ (Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal :=
        Real.rpow_le_rpow (Real.rpow_nonneg hsum_nonneg _) hsum_le_inf hp0.le
  rw [le_antisymm hinf_le_sum hsum_le_inf_pow]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hcomp_dist j]

private lemma compactTupleOp_sub_add_smul
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : ι → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (z₀ z : ι → 𝕜) (c : 𝕜) :
    compactTupleOp p (T - scalarTuple z₀ S) + c • compactTupleOp p (scalarTuple z S) =
      compactTupleOp p T - compactTupleOp p (scalarTuple (z₀ - c • z) S) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun u ↦ PiLp.ext fun j ↦ ?_)
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub, add_apply, smul_apply,
    sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, compactTupleOp_apply,
    compactTupleOp_apply, compactTupleOp_apply, compactTupleOp_apply]
  simp only [Submodule.coe_sub, Submodule.coe_smul, sub_apply, smul_apply, Pi.sub_apply,
    Pi.smul_apply, scalarTuple_apply, smul_eq_mul]
  module

private lemma dualLinearIsometryEquiv_symm_mem_extremePoints
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {F : StrongDual 𝕜 (PiLp p (fun _ : ι ↦ Y))}
    (hF : F ∈ (Metric.closedBall (0 : StrongDual 𝕜 (PiLp p (fun _ : ι ↦ Y))) 1).extremePoints ℝ) :
    (PiLp.dualLinearIsometryEquiv 𝕜 (fun _ : ι ↦ Y) p q).symm F ∈
      (Metric.closedBall (0 : PiLp q (fun _ : ι ↦ StrongDual 𝕜 Y)) 1).extremePoints ℝ := by
  let eDual := PiLp.dualLinearIsometryEquiv 𝕜 (fun _ : ι ↦ Y) p q
  rw [mem_extremePoints_iff_left] at hF ⊢
  refine ⟨?_, ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hF.1
  · intro x₁ hx₁ x₂ hx₂ hseg
    have hx₁' : eDual x₁ ∈ Metric.closedBall (0 : StrongDual 𝕜 (PiLp p (fun _ : ι ↦ Y))) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx₁
    have hx₂' : eDual x₂ ∈ Metric.closedBall (0 : StrongDual 𝕜 (PiLp p (fun _ : ι ↦ Y))) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx₂
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hseg' : F ∈ openSegment ℝ (eDual x₁) (eDual x₂) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have hmap := congrArg eDual hcomb
      have h1 : eDual (a • x₁) = a • eDual x₁ := by
        rw [← algebraMap_smul 𝕜 a x₁, map_smul, algebraMap_smul]
      have h2 : eDual (b • x₂) = b • eDual x₂ := by
        rw [← algebraMap_smul 𝕜 b x₂, map_smul, algebraMap_smul]
      rw [map_add, h1, h2] at hmap
      dsimp [eDual] at hmap ⊢
      rw [LinearIsometryEquiv.apply_symm_apply] at hmap
      exact hmap
    have heq := hF.2 (eDual x₁) hx₁' (eDual x₂) hx₂' hseg'
    exact eDual.injective (heq.trans (eDual.apply_symm_apply F).symm)

private lemma smooth_bestApprox_component_bo
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
    [IsScalarTower ℝ 𝕜 X] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    (K : Submodule 𝕜 (compactOperator (RingHom.id 𝕜) X Z)) [FiniteDimensional 𝕜 K]
    (T₀ : compactOperator (RingHom.id 𝕜) X Z) (hT₀_not_mem : T₀ ∉ K)
    (h0_best : (0 : compactOperator (RingHom.id 𝕜) X Z) ∈ NormedSpace.metricProjSet (K : Set _) T₀)
    (hsmooth : NormedSpace.IsSmoothAt 𝕜 T₀) :
    ∃ x ∈ T₀.1.normAttainmentSet ∩ (Metric.closedBall (0 : X) 1).extremePoints ℝ,
      ∀ W ∈ K, NormedSpace.IsBirkhoffOrthogonal 𝕜 (T₀.1 x) (W.1 x) := by
  have hT₀_ne : T₀ ≠ 0 := (NormedSpace.isSmoothAt_def.mp hsmooth).1
  have hT₀_pos : 0 < ‖T₀‖ := norm_pos_iff.mpr hT₀_ne
  obtain ⟨h, f, _, hh_pos, _, hf_ext, _, _, _, hfT₀⟩ :=
    Submodule.exists_extremePoints_of_mem_metricProjSet_finrank K hT₀_not_mem h0_best
  let i₀ : Fin h := ⟨0, hh_pos⟩
  obtain ⟨x, hx_ext, g, hg_ext, hfi₀⟩ :=
    (StrongDual.mem_extremePoints_closedBall_compactOperator_iff hX (f i₀)).mp (hf_ext i₀)
  have hx_ball : ‖x‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using extremePoints_subset hx_ext
  have hg_ball : ‖g‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using extremePoints_subset hg_ext
  have hgT₀x : g (T₀.1 x) = (‖T₀‖ : 𝕜) := by
    have hval := hfT₀ i₀
    rw [sub_zero, hfi₀, StrongDual.rankOneEval_apply] at hval
    exact hval
  have hnorm_chain : ‖T₀‖ ≤ ‖T₀.1 x‖ := by
    calc
      ‖T₀‖ = ‖(‖T₀‖ : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_norm]
      _ = ‖g (T₀.1 x)‖ := by rw [hgT₀x]
      _ ≤ ‖g‖ * ‖T₀.1 x‖ := g.le_opNorm (T₀.1 x)
      _ ≤ 1 * ‖T₀.1 x‖ := mul_le_mul_of_nonneg_right hg_ball (norm_nonneg _)
      _ = ‖T₀.1 x‖ := one_mul _
  have hx_norm : ‖x‖ = 1 := by
    refine le_antisymm hx_ball ?_
    have hle : ‖T₀‖ * 1 ≤ ‖T₀‖ * ‖x‖ := by
      rw [mul_one]
      exact hnorm_chain.trans ((T₀.1.le_opNorm x).trans_eq (by rw [compactOperator_norm_coe]))
    exact le_of_mul_le_mul_left hle hT₀_pos
  have hT₀x_norm : ‖T₀.1 x‖ = ‖T₀‖ :=
    le_antisymm
      ((T₀.1.le_opNorm x).trans_eq (by rw [compactOperator_norm_coe, hx_norm, mul_one]))
      hnorm_chain
  have hx_att : x ∈ T₀.1.normAttainmentSet :=
    (ContinuousLinearMap.mem_normAttainmentSet_iff T₀.1).mpr
      ⟨hx_norm, hT₀x_norm.trans (compactOperator_norm_coe T₀).symm⟩
  refine ⟨x, ⟨hx_att, hx_ext⟩, fun W hW ↦ ?_⟩
  refine IsCompactOperator.isBirkhoffOrthogonal_apply_of_isSmoothAt hsmooth ?_ hx_att
  rw [NormedSpace.isBirkhoffOrthogonal_def]
  intro c
  have hmem : (-c) • W ∈ K := K.smul_mem (-c) hW
  have hdist0 : Metric.infDist T₀ (K : Set _) = ‖T₀‖ := by
    rw [← dist_zero_right]
    exact h0_best.2.symm
  have hrewrite : T₀ + c • W = T₀ - (-c) • W := by module
  rw [hrewrite, ← dist_eq_norm, ← hdist0]
  exact Metric.infDist_le_dist_of_mem hmem

private lemma bestApprox_exists_extreme_representation
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
    [IsScalarTower ℝ 𝕜 X] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    (K : Submodule 𝕜 (compactOperator (RingHom.id 𝕜) X Z)) [FiniteDimensional 𝕜 K]
    (T₀ : compactOperator (RingHom.id 𝕜) X Z) (hT₀_not_mem : T₀ ∉ K)
    (h0_best :
      (0 : compactOperator (RingHom.id 𝕜) X Z) ∈ NormedSpace.metricProjSet (K : Set _) T₀) :
    ∃ (h : ℕ) (x : Fin h → X) (F : Fin h → StrongDual 𝕜 Z) (t : Fin h → ℝ),
      0 < h ∧
      (∀ i : Fin h, x i ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) ∧
      (∀ i : Fin h, F i ∈ (Metric.closedBall (0 : StrongDual 𝕜 Z) 1).extremePoints ℝ) ∧
      (∀ i : Fin h, 0 < t i) ∧
      ∑ i : Fin h, t i = 1 ∧
      (∀ W ∈ K, ∑ i : Fin h, (t i : 𝕜) * F i (W.1 (x i)) = 0) ∧
      (∀ i : Fin h, F i (T₀.1 (x i)) = (‖T₀‖ : 𝕜)) := by
  obtain ⟨h, Φ, t, hh_pos, _, hΦ_ext, ht_pos, ht_sum, hΦ_ann, hΦ_T₀⟩ :=
    Submodule.exists_extremePoints_of_mem_metricProjSet_finrank K hT₀_not_mem h0_best
  have hRS : ∀ i : Fin h,
      ∃ x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ,
      ∃ F ∈ (Metric.closedBall (0 : StrongDual 𝕜 Z) 1).extremePoints ℝ,
        Φ i = StrongDual.rankOneEval F x :=
    fun i ↦ (StrongDual.mem_extremePoints_closedBall_compactOperator_iff hX (Φ i)).mp (hΦ_ext i)
  choose x hx_ext F hF_ext hΦ_eq using hRS
  refine ⟨h, x, F, t, hh_pos, hx_ext, hF_ext, ht_pos, ht_sum, ?_, ?_⟩
  · intro W hW
    have hann := hΦ_ann W hW
    refine Eq.trans ?_ hann
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hΦ_eq i, StrongDual.rankOneEval_apply]
  · intro i
    have hval := hΦ_T₀ i
    rw [sub_zero, hΦ_eq i, StrongDual.rankOneEval_apply] at hval
    exact hval

private lemma th_02_coord_bestApprox
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
    [IsScalarTower ℝ 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) [Fact (1 ≤ q)] [p.HolderConjugate q]
    (T S : ι → compactOperator (RingHom.id 𝕜) X Y) (z₀ : ι → 𝕜)
    {T₀Tuple : compactOperator (RingHom.id 𝕜) X (PiLp p (fun _ : ι ↦ Y))}
    (hT₀Tuple_def : T₀Tuple = compactTupleOp p (fun k ↦ T k - z₀ k • S k))
    (hT₀_pos : 0 < ‖T₀Tuple‖)
    {h : ℕ}
    (t : Fin h → ℝ) (ht_pos : ∀ i : Fin h, 0 < t i) (ht_sum : ∑ i : Fin h, t i = 1)
    (x : Fin h → X) (hx_ext : ∀ i : Fin h, x i ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ)
    (f : Fin h → PiLp q (fun _ : ι ↦ StrongDual 𝕜 Y))
    (hf_ext :
      ∀ i : Fin h,
        f i ∈ (Metric.closedBall (0 : PiLp q (fun _ : ι ↦ StrongDual 𝕜 Y)) 1).extremePoints ℝ)
    (hf_ann :
      ∀ W ∈ compactTupleOpSpan 𝕜 p S,
        ∑ i : Fin h, (t i : 𝕜) * PiLp.dualPairing (f i) (W.1 (x i)) = 0)
    (hfi_norm : ∀ i : Fin h, ‖f i‖ = 1)
    (hTx_att_norm : ∀ i : Fin h, ‖T₀Tuple.1 (x i)‖ = ‖T₀Tuple‖)
    (hpair_eq :
      ∀ i : Fin h,
        PiLp.dualPairing (f i) (T₀Tuple.1 (x i)) = (‖f i‖ * ‖T₀Tuple.1 (x i)‖ : 𝕜))
    (hcomp_att : ∀ (i : Fin h) (j : ι), ‖(T j - z₀ j • S j).1 (x i)‖ = ‖T j - z₀ j • S j‖)
    (hcoord_pair :
      ∀ (i : Fin h) (j : ι),
        f i j ((T j - z₀ j • S j).1 (x i)) = (‖f i j‖ * ‖T j - z₀ j • S j‖ : 𝕜))
    (j : ι) :
    Metric.infDist (T j) (Submodule.span 𝕜 ({S j} : Set _)) = ‖T j - z₀ j • S j‖ := by
  classical
  by_cases hj0 : ‖T j - z₀ j • S j‖ = 0
  · have hTj : T j = z₀ j • S j := sub_eq_zero.mp (norm_eq_zero.mp hj0)
    have hmem : T j ∈ Submodule.span 𝕜 ({S j} : Set _) :=
      Submodule.mem_span_singleton.mpr ⟨z₀ j, hTj.symm⟩
    rw [Metric.infDist_zero_of_mem hmem]
    exact hj0.symm
  · have hj_pos : 0 < ‖T j - z₀ j • S j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hj0)
    have hnorm_and_ext :
        ∃ c : ℝ, 0 < c ∧
          ∀ i : Fin h,
            ‖f i j‖ = c ∧
              (c⁻¹ • f i j) ∈ (Metric.closedBall (0 : StrongDual 𝕜 Y) 1).extremePoints ℝ := by
      rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with hp1 | hp_gt1
      · subst hp1
        have hq_top : q = ⊤ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).mpr rfl
        subst hq_top
        refine ⟨1, zero_lt_one, fun i ↦ ?_⟩
        have hyi_ne : (T₀Tuple.1 (x i)) j ≠ 0 := by
          intro hzero
          have hnorm0 : ‖(T j - z₀ j • S j).1 (x i)‖ = 0 := by
            rw [hT₀Tuple_def, compactTupleOp_apply] at hzero
            exact norm_eq_zero.mpr hzero
          rw [hcomp_att i j] at hnorm0
          exact hj0 hnorm0
        have hfij_norm : ‖f i j‖ = 1 :=
          (PiLp.norm_apply_eq_of_dualPairing_eq_one (hpair_eq i) hyi_ne).trans (hfi_norm i)
        have hfij_ext :
            f i j ∈ (Metric.closedBall (0 : StrongDual 𝕜 Y) 1).extremePoints ℝ :=
          (PiLp.mem_extremePoints_closedBall_infty_iff (f i)).mp (hf_ext i) j
        exact ⟨hfij_norm, by simpa using hfij_ext⟩
      · have hq_gt1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp.lt_top
        have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).mpr hp_gt1.ne'
        have hq0 : 0 < q.toReal := toReal_pos_of_ne_top hq_top
        let c : ℝ :=
          (‖T j - z₀ j • S j‖ ^ p.toReal / ‖T₀Tuple‖ ^ p.toReal) ^ (1 / q.toReal)
        have hc_pos : 0 < c :=
          Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hj_pos _)
            (Real.rpow_pos_of_pos hT₀_pos _)) _
        refine ⟨c, hc_pos, fun i ↦ ?_⟩
        have hratio := PiLp.norm_apply_rpow_eq_of_dualPairing_eq hp_gt1 hp (hpair_eq i) j
        rw [hTx_att_norm i, hfi_norm i, Real.one_rpow, one_mul, hT₀Tuple_def,
          compactTupleOp_apply, hcomp_att i j] at hratio
        have hpow_c :
            ‖f i j‖ ^ q.toReal = ‖T j - z₀ j • S j‖ ^ p.toReal / ‖T₀Tuple‖ ^ p.toReal := by
          rw [← hT₀Tuple_def] at hratio
          rw [eq_div_iff (Real.rpow_pos_of_pos hT₀_pos _).ne']
          exact hratio
        have hfij_norm : ‖f i j‖ = c := by
          calc
            ‖f i j‖ = (‖f i j‖ ^ q.toReal) ^ (1 / q.toReal) := by
              rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hq0.ne']
            _ = c := by rw [hpow_c]
        have hfij_ne : f i j ≠ 0 := by
          intro hzero
          rw [hzero, norm_zero] at hfij_norm
          exact hc_pos.ne' hfij_norm.symm
        have hfij_ext :
            (c⁻¹ • f i j) ∈ (Metric.closedBall (0 : StrongDual 𝕜 Y) 1).extremePoints ℝ := by
          rw [← hfij_norm]
          exact ((PiLp.mem_extremePoints_closedBall_iff_of_one_lt_or_subsingleton hq_gt1 hq_top
            (f i)).mp (hf_ext i)).2 j hfij_ne
        exact ⟨hfij_norm, hfij_ext⟩
    obtain ⟨c, hc_pos, hc_prop⟩ := hnorm_and_ext
    let ψ : Fin h → StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y) := fun i ↦
      StrongDual.rankOneEval (c⁻¹ • f i j) (x i)
    have hψ_ext :
        ∀ i : Fin h,
          ψ i ∈ (Metric.closedBall
            (0 : StrongDual 𝕜 (compactOperator (RingHom.id 𝕜) X Y)) 1).extremePoints ℝ :=
      fun i ↦ (StrongDual.mem_extremePoints_closedBall_compactOperator_iff hX (ψ i)).mpr
        ⟨x i, hx_ext i, c⁻¹ • f i j, (hc_prop i).2, rfl⟩
    have hψ_ann_Sj : ∑ i : Fin h, (t i : 𝕜) * ψ i (S j) = 0 := by
      have hmem_span :
          compactTupleOp p (scalarTuple (Pi.single j (1 : 𝕜)) S) ∈ compactTupleOpSpan 𝕜 p S :=
        (mem_compactTupleOpSpan_iff p S _).mpr ⟨Pi.single j (1 : 𝕜), rfl⟩
      have hann0 := hf_ann _ hmem_span
      have hsum_single : ∑ i : Fin h, (t i : 𝕜) * f i j ((S j).1 (x i)) = 0 := by
        have hexp :
            ∑ i : Fin h, (t i : 𝕜) *
              PiLp.dualPairing (f i)
                ((compactTupleOp p (scalarTuple (Pi.single j (1 : 𝕜)) S)).1 (x i)) =
            ∑ i : Fin h, (t i : 𝕜) * f i j ((S j).1 (x i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [PiLp.dualPairing_def, Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            simp [hkj]
          · intro hj
            exact (hj (Finset.mem_univ j)).elim
        rwa [hexp] at hann0
      calc
        ∑ i : Fin h, (t i : 𝕜) * ψ i (S j) =
            (c⁻¹ : 𝕜) * ∑ i : Fin h, (t i : 𝕜) * f i j ((S j).1 (x i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [ψ, StrongDual.rankOneEval_apply, smul_apply, RCLike.real_smul_eq_coe_mul,
            RCLike.ofReal_inv]
          ring
        _ = 0 := by rw [hsum_single, mul_zero]
    have hψ_ann : ∀ W ∈ Submodule.span 𝕜 ({S j} : Set _), ∑ i : Fin h, (t i : 𝕜) * ψ i W = 0 := by
      intro W hW
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hW
      calc
        ∑ i : Fin h, (t i : 𝕜) * ψ i (a • S j) =
            a * ∑ i : Fin h, (t i : 𝕜) * ψ i (S j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [map_smul, smul_eq_mul]
          ring
        _ = 0 := by rw [hψ_ann_Sj, mul_zero]
    have hψ_att : ∀ i : Fin h, ψ i (T j - z₀ j • S j) = (‖T j - z₀ j • S j‖ : 𝕜) := by
      intro i
      have hc_ne : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc_pos.ne'
      simp only [ψ, StrongDual.rankOneEval_apply, smul_apply, RCLike.real_smul_eq_coe_mul,
        hcoord_pair i j, (hc_prop i).1]
      simp [inv_mul_cancel_left₀ hc_ne]
    have hbest :=
      Submodule.mem_metricProjSet_of_exists_extremePoints
        (Submodule.span 𝕜 ({S j} : Set _))
        (Submodule.mem_span_singleton.mpr ⟨z₀ j, rfl⟩)
        hψ_ext (fun i ↦ (ht_pos i).le) ht_sum hψ_ann hψ_att
    rw [← dist_eq_norm]
    exact hbest.2.symm

end Helpers

/-! ### Section 2: Distance bounds and best approximations for $1 \le p < \infty$ -/

section Section2

variable {𝕜 ι : Type*} [Fintype ι] [RCLike 𝕜]
  {X : Type*} {Y : ι → Type*}

/-- For `1 ≤ p < ∞`, bounded operator tuples `T, S : ∀ i : ι, X →L[𝕜] Y i`, and any `x : X`
with `‖x‖ ≤ 1`, the sum of `p`-th powers of componentwise distances
`Metric.infDist (T j x) (Submodule.span 𝕜 {S j x})` is bounded above by
`(Metric.infDist (tupleOp p T) (tupleOpSpan 𝕜 p S)) ^ p.toReal`. -/
theorem lp_sum_infDist_apply_le
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T S : ∀ i : ι, X →L[𝕜] Y i) {x : X} (hx : ‖x‖ ≤ 1) :
    ∑ j : ι, (Metric.infDist (T j x) (Submodule.span 𝕜 ({S j x} : Set (Y j)))) ^ p.toReal ≤
      (Metric.infDist (tupleOp p T) (tupleOpSpan 𝕜 p S)) ^ p.toReal := by
  have hp0 : 0 < p.toReal := toReal_pos_of_ne_top hp
  have hspan_ne : (tupleOpSpan 𝕜 p S : Set (X →L[𝕜] PiLp p Y)).Nonempty :=
    ⟨0, Submodule.zero_mem _⟩
  let d : ℝ := Metric.infDist (tupleOp p T) (tupleOpSpan 𝕜 p S)
  have hbound : ∀ z : ι → 𝕜,
      ∑ j : ι, (Metric.infDist (T j x) (Submodule.span 𝕜 ({S j x} : Set (Y j)))) ^ p.toReal ≤
        (dist (tupleOp p T) (tupleOp p (scalarTuple z S))) ^ p.toReal := by
    intro z
    calc
      ∑ j : ι, (Metric.infDist (T j x) (Submodule.span 𝕜 ({S j x} : Set (Y j)))) ^ p.toReal ≤
          ∑ j : ι, ‖T j x - z j • S j x‖ ^ p.toReal := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hmem : z j • S j x ∈ Submodule.span 𝕜 ({S j x} : Set (Y j)) :=
          Submodule.mem_span_singleton.mpr ⟨z j, rfl⟩
        have hle :
            Metric.infDist (T j x) (Submodule.span 𝕜 ({S j x} : Set (Y j))) ≤
              ‖T j x - z j • S j x‖ :=
          (Metric.infDist_le_dist_of_mem hmem).trans_eq (dist_eq_norm _ _)
        exact Real.rpow_le_rpow Metric.infDist_nonneg hle hp0.le
      _ = ∑ j : ι, ‖(tupleOp p (T - scalarTuple z S) x) j‖ ^ p.toReal := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      _ = ‖tupleOp p (T - scalarTuple z S) x‖ ^ p.toReal :=
        (piLp_norm_rpow_eq_sum hp _).symm
      _ ≤ (‖tupleOp p (T - scalarTuple z S)‖ * ‖x‖) ^ p.toReal :=
        Real.rpow_le_rpow (norm_nonneg _) ((tupleOp p (T - scalarTuple z S)).le_opNorm x) hp0.le
      _ ≤ (‖tupleOp p (T - scalarTuple z S)‖ * 1) ^ p.toReal :=
        Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) hp0.le
      _ = (dist (tupleOp p T) (tupleOp p (scalarTuple z S))) ^ p.toReal := by
        rw [mul_one, dist_eq_norm, ← tupleOp_sub]
  have hcont : ContinuousAt (fun t : ℝ ↦ (d + t) ^ p.toReal) 0 :=
    ((continuous_const.add continuous_id).rpow_const (fun _ ↦ Or.inr hp0.le)).continuousAt
  have hlim : Tendsto (fun t : ℝ ↦ (d + t) ^ p.toReal) (𝓝[>] 0) (𝓝 (d ^ p.toReal)) := by
    simpa using hcont.continuousWithinAt.tendsto
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  obtain ⟨U, hU, hU_lt⟩ := (Metric.infDist_lt_iff hspan_ne).mp (lt_add_of_pos_right d ht0)
  obtain ⟨z, rfl⟩ := (mem_tupleOpSpan_iff p S U).mp hU
  exact (hbound z).trans (Real.rpow_le_rpow dist_nonneg hU_lt.le hp0.le)

/-- **Proposition 2.1**: if `X` is reflexive, `1 ≤ p < ∞`, `T, S` are tuples of compact
operators with `compactTupleOp p T ∉ compactTupleOpSpan 𝕜 p S`, `z₀ : ι → 𝕜` realizes the distance
to `compactTupleOpSpan 𝕜 p S`, and `compactTupleOp p (T - scalarTuple z₀ S)` is smooth, then
there exists an extreme point `x` of `Metric.closedBall (0 : X) 1` attaining the norm of
`compactTupleOp p (T - scalarTuple z₀ S)` such that `‖(T j - z₀ j • S j).1 x‖` realizes
`Metric.infDist ((T j).1 x) (Submodule.span 𝕜 {(S j).1 x})` for every `j` and the `p`-th power
of the tuple distance equals
`∑ j, (Metric.infDist ((T j).1 x) (Submodule.span 𝕜 {(S j).1 x})) ^ p`. -/
theorem prop_04
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (hT_not_mem : compactTupleOp p T ∉ compactTupleOpSpan 𝕜 p S)
    (z₀ : ι → 𝕜)
    (hdist : Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S) =
      ‖compactTupleOp p (T - scalarTuple z₀ S)‖)
    (hsmooth : NormedSpace.IsSmoothAt 𝕜 (compactTupleOp p (T - scalarTuple z₀ S))) :
    ∃ x ∈ (compactTupleOp p (T - scalarTuple z₀ S)).1.normAttainmentSet ∩
        (Metric.closedBall (0 : X) 1).extremePoints ℝ,
      (∀ j : ι, Metric.infDist ((T j).1 x) (Submodule.span 𝕜 {((S j).1 x)}) =
        ‖(T j - z₀ j • S j).1 x‖) ∧
      (Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal =
        ∑ j : ι, (Metric.infDist ((T j).1 x) (Submodule.span 𝕜 {((S j).1 x)})) ^ p.toReal := by
  classical
  let T₀ : compactOperator (RingHom.id 𝕜) X (PiLp p Y) :=
    compactTupleOp p (T - scalarTuple z₀ S)
  have hT_eq : T₀ + compactTupleOp p (scalarTuple z₀ S) = compactTupleOp p T := by
    dsimp only [T₀]
    rw [compactTupleOp_sub, sub_add_cancel]
  have hT₀_not_mem : T₀ ∉ compactTupleOpSpan 𝕜 p S := by
    intro hmem
    apply hT_not_mem
    have hsum_mem : T₀ + compactTupleOp p (scalarTuple z₀ S) ∈ compactTupleOpSpan 𝕜 p S :=
      (compactTupleOpSpan 𝕜 p S).add_mem hmem
        ((mem_compactTupleOpSpan_iff p S _).mpr ⟨z₀, rfl⟩)
    rwa [hT_eq] at hsum_mem
  have h0_best :
      (0 : compactOperator (RingHom.id 𝕜) X (PiLp p Y)) ∈
        NormedSpace.metricProjSet
          (compactTupleOpSpan 𝕜 p S : Set (compactOperator (RingHom.id 𝕜) X (PiLp p Y)))
          T₀ := by
    refine ⟨Submodule.zero_mem _, ?_⟩
    rw [dist_zero_right, ← infDist_add_mem_submodule T₀ (compactTupleOpSpan 𝕜 p S)
      ((mem_compactTupleOpSpan_iff p S _).mpr ⟨z₀, rfl⟩), hT_eq, hdist]
  obtain ⟨x, ⟨hx_att, hx_ext⟩, hBO_K⟩ :=
    smooth_bestApprox_component_bo hX (compactTupleOpSpan 𝕜 p S) T₀ hT₀_not_mem h0_best hsmooth
  have hT₀x_norm : ‖T₀.1 x‖ = ‖T₀‖ :=
    (((ContinuousLinearMap.mem_normAttainmentSet_iff T₀.1).mp hx_att).2).trans
      (compactOperator_norm_coe T₀)
  have hp0 : 0 < p.toReal := toReal_pos_of_ne_top hp
  have hcomp_eq :
      ∀ j : ι, Metric.infDist ((T j).1 x) (Submodule.span 𝕜 {((S j).1 x)}) =
        ‖(T j - z₀ j • S j).1 x‖ := by
    intro j
    refine infDist_span_singleton_eq_norm_of_le ((T j).1 x) ((S j).1 x) (z₀ j) fun c ↦ ?_
    have hBO_c := hBO_K (compactTupleOp p (scalarTuple (Pi.single j c) S))
      ((mem_compactTupleOpSpan_iff p S _).mpr ⟨Pi.single j c, rfl⟩)
    have hvec := (NormedSpace.isBirkhoffOrthogonal_def).mp hBO_c 1
    rw [one_smul] at hvec
    have hpow :
        ‖T₀.1 x‖ ^ p.toReal ≤
          ‖T₀.1 x + (compactTupleOp p (scalarTuple (Pi.single j c) S)).1 x‖ ^ p.toReal :=
      Real.rpow_le_rpow (norm_nonneg _) hvec hp0.le
    rw [piLp_norm_rpow_eq_sum hp (T₀.1 x),
      piLp_norm_rpow_eq_sum hp (T₀.1 x + (compactTupleOp p (scalarTuple (Pi.single j c) S)).1 x)]
      at hpow
    have hsingle_pow :
        ‖(T j - z₀ j • S j).1 x‖ ^ p.toReal ≤
          ‖(T j - z₀ j • S j).1 x + c • (S j).1 x‖ ^ p.toReal := by
      have hdiff :
          0 ≤ ∑ i : ι,
            (‖(T₀.1 x + (compactTupleOp p (scalarTuple (Pi.single j c) S)).1 x) i‖ ^ p.toReal -
              ‖(T₀.1 x) i‖ ^ p.toReal) := by
        rw [Finset.sum_sub_distrib]
        exact sub_nonneg.mpr hpow
      have hsplit :
          ∑ i : ι,
            (‖(T₀.1 x + (compactTupleOp p (scalarTuple (Pi.single j c) S)).1 x) i‖ ^ p.toReal -
              ‖(T₀.1 x) i‖ ^ p.toReal) =
          ‖(T j - z₀ j • S j).1 x + c • (S j).1 x‖ ^ p.toReal -
            ‖(T j - z₀ j • S j).1 x‖ ^ p.toReal := by
        rw [Finset.sum_eq_single j]
        · rw [PiLp.add_apply]
          dsimp only [T₀]
          simp only [compactTupleOp_apply, Pi.sub_apply, scalarTuple_apply, Pi.single_eq_same,
            Submodule.coe_smul, smul_apply]
        · intro i _ hij
          rw [PiLp.add_apply]
          dsimp only [T₀]
          simp only [compactTupleOp_apply, Pi.sub_apply, scalarTuple_apply,
            Pi.single_eq_of_ne hij, zero_smul, Submodule.coe_zero, zero_apply,
            add_zero, sub_self]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      rw [hsplit] at hdiff
      exact sub_nonneg.mp hdiff
    calc
      ‖(T j - z₀ j • S j).1 x‖ =
          (‖(T j - z₀ j • S j).1 x‖ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']
      _ ≤ (‖(T j - z₀ j • S j).1 x + c • (S j).1 x‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (by positivity) hsingle_pow (by positivity)
      _ = ‖(T j - z₀ j • S j).1 x + c • (S j).1 x‖ := by
        rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']
  refine ⟨x, ⟨hx_att, hx_ext⟩, hcomp_eq, ?_⟩
  calc
    (Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal =
        ‖T₀‖ ^ p.toReal := by rw [hdist]
    _ = ‖T₀.1 x‖ ^ p.toReal := by rw [hT₀x_norm]
    _ = ∑ j : ι, ‖(T j - z₀ j • S j).1 x‖ ^ p.toReal := by
        rw [piLp_norm_rpow_eq_sum hp (T₀.1 x)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [T₀]
        simp only [compactTupleOp_apply, Pi.sub_apply, scalarTuple_apply]
    _ = ∑ j : ι, (Metric.infDist ((T j).1 x) (Submodule.span 𝕜 {((S j).1 x)})) ^ p.toReal := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hcomp_eq j]

/-- **Equation (2.1)**: existence of a norm-attaining extreme point `x`
splitting `(Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal` into the
sum of componentwise pointwise distance powers under the hypotheses of `prop_04`. -/
theorem eq_012
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (hT_not_mem : compactTupleOp p T ∉ compactTupleOpSpan 𝕜 p S)
    (z₀ : ι → 𝕜)
    (hdist : Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S) =
      ‖compactTupleOp p (T - scalarTuple z₀ S)‖)
    (hsmooth : NormedSpace.IsSmoothAt 𝕜 (compactTupleOp p (T - scalarTuple z₀ S))) :
    ∃ x ∈ (compactTupleOp p (T - scalarTuple z₀ S)).1.normAttainmentSet ∩
        (Metric.closedBall (0 : X) 1).extremePoints ℝ,
      (Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal =
        ∑ j : ι, (Metric.infDist ((T j).1 x) (Submodule.span 𝕜 {((S j).1 x)})) ^ p.toReal := by
  obtain ⟨x, hx, _, hsum⟩ := prop_04 hX hp T S hT_not_mem z₀ hdist hsmooth
  exact ⟨x, hx, hsum⟩

/-- **Equation (2.2)**: under the smoothness and reflexivity hypotheses of
`prop_04`, `(Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal` is at
most `∑ j, (Metric.infDist (T j) (Submodule.span 𝕜 {S j})) ^ p.toReal`. -/
theorem eq_013
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (hT_not_mem : compactTupleOp p T ∉ compactTupleOpSpan 𝕜 p S)
    (z₀ : ι → 𝕜)
    (hdist : Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S) =
      ‖compactTupleOp p (T - scalarTuple z₀ S)‖)
    (hsmooth : NormedSpace.IsSmoothAt 𝕜 (compactTupleOp p (T - scalarTuple z₀ S))) :
    (Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal ≤
      ∑ j : ι, (Metric.infDist (T j) (Submodule.span 𝕜 {S j})) ^ p.toReal := by
  have hp0 : 0 < p.toReal := toReal_pos_of_ne_top hp
  obtain ⟨x, hx, hsum⟩ := eq_012 hX hp T S hT_not_mem z₀ hdist hsmooth
  have hx_norm : ‖x‖ = 1 :=
    ((ContinuousLinearMap.mem_normAttainmentSet_iff _).mp hx.1).1
  rw [hsum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hle :
      Metric.infDist ((T j).1 x) (Submodule.span 𝕜 {((S j).1 x)}) ≤
        Metric.infDist (T j) (Submodule.span 𝕜 {S j}) := by
    refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun W hW ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hW
    have hmem : c • (S j).1 x ∈ Submodule.span 𝕜 {((S j).1 x)} :=
      Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    calc
      Metric.infDist ((T j).1 x) (Submodule.span 𝕜 {((S j).1 x)}) ≤
          dist ((T j).1 x) (c • (S j).1 x) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖(T j - c • S j).1 x‖ := by rw [dist_eq_norm]; rfl
      _ ≤ ‖(T j - c • S j).1‖ * ‖x‖ := (T j - c • S j).1.le_opNorm x
      _ = dist (T j) (c • S j) := by
          rw [compactOperator_norm_coe, hx_norm, mul_one, dist_eq_norm]
  exact Real.rpow_le_rpow Metric.infDist_nonneg hle hp0.le

/-- **Lemma 2.2**: for `1 ≤ p < ∞` and a nonempty finite tuple `T` of compact operators whose
norm-attainment sets have a common element, the norm-attainment set of `compactTupleOp p T`
coincides with `⋂ i, (T i).1.normAttainmentSet` and
`‖compactTupleOp p T‖ ^ p.toReal = ∑ i, ‖T i‖ ^ p.toReal`. -/
theorem lem_02 [Nonempty ι]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (h : (⋂ i : ι, (T i).1.normAttainmentSet).Nonempty) :
    (compactTupleOp p T).1.normAttainmentSet = (⋂ i : ι, (T i).1.normAttainmentSet) ∧
      ‖compactTupleOp p T‖ ^ p.toReal = ∑ i : ι, ‖T i‖ ^ p.toReal := by
  have hp0 : 0 < p.toReal := toReal_pos_of_ne_top hp
  obtain ⟨x₀, hx₀⟩ := h
  rw [Set.mem_iInter] at hx₀
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hx₀_norm : ‖x₀‖ = 1 :=
    ((ContinuousLinearMap.mem_normAttainmentSet_iff (T i₀).1).mp (hx₀ i₀)).1
  have hsum_le : ‖compactTupleOp p T‖ ^ p.toReal ≤ ∑ i : ι, ‖T i‖ ^ p.toReal :=
    norm_compactTupleOp_rpow_le_sum hp T
  have hsum_ge : ∑ i : ι, ‖T i‖ ^ p.toReal ≤ ‖compactTupleOp p T‖ ^ p.toReal := by
    calc
      ∑ i : ι, ‖T i‖ ^ p.toReal = ∑ i : ι, ‖(T i).1 x₀‖ ^ p.toReal := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [((ContinuousLinearMap.mem_normAttainmentSet_iff (T i).1).mp (hx₀ i)).2,
          compactOperator_norm_coe]
      _ = ∑ i : ι, ‖((compactTupleOp p T).1 x₀) i‖ ^ p.toReal := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [compactTupleOp_apply]
      _ = ‖(compactTupleOp p T).1 x₀‖ ^ p.toReal :=
        (piLp_norm_rpow_eq_sum hp ((compactTupleOp p T).1 x₀)).symm
      _ ≤ (‖(compactTupleOp p T).1‖ * ‖x₀‖) ^ p.toReal :=
        Real.rpow_le_rpow (norm_nonneg _) ((compactTupleOp p T).1.le_opNorm x₀) hp0.le
      _ = ‖compactTupleOp p T‖ ^ p.toReal := by
        rw [compactOperator_norm_coe, hx₀_norm, mul_one]
  have hnorm_eq : ‖compactTupleOp p T‖ ^ p.toReal = ∑ i : ι, ‖T i‖ ^ p.toReal :=
    le_antisymm hsum_le hsum_ge
  refine ⟨?_, hnorm_eq⟩
  rw [Set.ext_iff]
  intro x
  rw [Set.mem_iInter, ContinuousLinearMap.mem_normAttainmentSet_iff]
  have hiff_all :
      (∀ i : ι, x ∈ (T i).1.normAttainmentSet) ↔
        ∀ i : ι, ‖x‖ = 1 ∧ ‖(T i).1 x‖ = ‖(T i).1‖ :=
    forall_congr' fun i ↦ ContinuousLinearMap.mem_normAttainmentSet_iff (T i).1
  rw [hiff_all]
  constructor
  · rintro ⟨hx_norm, hTx_norm⟩
    have hsum_x : ∑ i : ι, ‖(T i).1 x‖ ^ p.toReal = ∑ i : ι, ‖T i‖ ^ p.toReal := by
      have h1 :
          ∑ i : ι, ‖(T i).1 x‖ ^ p.toReal = ∑ i : ι, ‖((compactTupleOp p T).1 x) i‖ ^ p.toReal :=
        Finset.sum_congr rfl fun i _ ↦ by rw [compactTupleOp_apply]
      rw [h1, ← piLp_norm_rpow_eq_sum hp ((compactTupleOp p T).1 x), hTx_norm,
        compactOperator_norm_coe, hnorm_eq]
    have hle_i : ∀ i ∈ (Finset.univ : Finset ι), ‖(T i).1 x‖ ^ p.toReal ≤ ‖T i‖ ^ p.toReal :=
      fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _)
        (((T i).1.le_opNorm x).trans_eq (by rw [compactOperator_norm_coe, hx_norm, mul_one]))
        hp0.le
    have hpt := (Finset.sum_eq_sum_iff_of_le hle_i).mp hsum_x
    intro i
    refine ⟨hx_norm, ?_⟩
    have hi_pow := hpt i (Finset.mem_univ i)
    calc
      ‖(T i).1 x‖ = (‖(T i).1 x‖ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']
      _ = (‖T i‖ ^ p.toReal) ^ (1 / p.toReal) := by rw [hi_pow]
      _ = ‖(T i).1‖ := by
        rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne', compactOperator_norm_coe]
  · intro hx_all
    have hx_norm : ‖x‖ = 1 := (hx_all i₀).1
    refine ⟨hx_norm, ?_⟩
    have hTx_pow :
        ‖(compactTupleOp p T).1 x‖ ^ p.toReal = ‖(compactTupleOp p T).1‖ ^ p.toReal := by
      rw [piLp_norm_rpow_eq_sum hp ((compactTupleOp p T).1 x), compactOperator_norm_coe, hnorm_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [compactTupleOp_apply, (hx_all i).2, compactOperator_norm_coe]
    calc
      ‖(compactTupleOp p T).1 x‖ =
          (‖(compactTupleOp p T).1 x‖ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']
      _ = (‖(compactTupleOp p T).1‖ ^ p.toReal) ^ (1 / p.toReal) := by rw [hTx_pow]
      _ = ‖(compactTupleOp p T).1‖ := by
        rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']

/-- **Equation (2.3)**: under the common norm-attainment hypothesis of
`lem_02`, `‖compactTupleOp p T‖ ^ p.toReal = ∑ i : ι, ‖T i‖ ^ p.toReal`. -/
theorem eq_01 [Nonempty ι]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (h : (⋂ i : ι, (T i).1.normAttainmentSet).Nonempty) :
    ‖compactTupleOp p T‖ ^ p.toReal = ∑ i : ι, ‖T i‖ ^ p.toReal :=
  (lem_02 hp T h).2

/-- **Theorem 2.3**: if `X` is reflexive, `1 ≤ p < ∞`,
`T, S : ι → compactOperator (RingHom.id 𝕜) X Y` satisfy
`compactTupleOp p T ∉ compactTupleOpSpan 𝕜 p S`, `z₀ : ι → 𝕜` realizes the tuple distance, and
the residual operators `T j - z₀ j • S j` share a common norm-attaining unit vector, then
`Metric.infDist (T j) (Submodule.span 𝕜 {S j}) = ‖T j - z₀ j • S j‖` for every `j` and
`(Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal` equals
`∑ j : ι, (Metric.infDist (T j) (Submodule.span 𝕜 {S j})) ^ p.toReal`. -/
theorem th_02
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T S : ι → compactOperator (RingHom.id 𝕜) X Y)
    (hT_not_mem : compactTupleOp p T ∉ compactTupleOpSpan 𝕜 p S)
    (z₀ : ι → 𝕜)
    (hdist : Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S) =
      ‖compactTupleOp p (T - scalarTuple z₀ S)‖)
    (hM : (⋂ j : ι, (T j - z₀ j • S j).1.normAttainmentSet).Nonempty) :
    (∀ j : ι, Metric.infDist (T j) (Submodule.span 𝕜 {S j}) = ‖T j - z₀ j • S j‖) ∧
      (Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal =
        ∑ j : ι, (Metric.infDist (T j) (Submodule.span 𝕜 {S j})) ^ p.toReal := by
  classical
  have : Nonempty ι := by
    by_contra hmt
    rw [not_nonempty_iff] at hmt
    apply hT_not_mem
    refine (mem_compactTupleOpSpan_iff p S _).mpr ⟨0, ?_⟩
    refine Subtype.ext (ContinuousLinearMap.ext fun x ↦ PiLp.ext fun i ↦ ?_)
    exact (hmt.false i).elim
  let T₀ : ι → compactOperator (RingHom.id 𝕜) X Y := fun j ↦ T j - z₀ j • S j
  have hT₀_eq : T₀ = T - scalarTuple z₀ S :=
    funext fun j ↦ by simp [T₀]
  obtain ⟨T₀Tuple, hT₀Tuple_def⟩ :
      ∃ U : compactOperator (RingHom.id 𝕜) X (PiLp p (fun _ : ι ↦ Y)),
        U = compactTupleOp p T₀ := ⟨_, rfl⟩
  have hT₀_ne : T₀Tuple ≠ 0 := by
    intro hzero
    apply hT_not_mem
    refine (mem_compactTupleOpSpan_iff p S _).mpr ⟨z₀, ?_⟩
    have hsub0 : compactTupleOp p T - compactTupleOp p (scalarTuple z₀ S) = 0 := by
      rw [← compactTupleOp_sub, ← hT₀_eq, ← hT₀Tuple_def]
      exact hzero
    exact sub_eq_zero.mp hsub0
  have hT₀_pos : 0 < ‖T₀Tuple‖ := norm_pos_iff.mpr hT₀_ne
  obtain ⟨hM_eq, hT₀_norm_sum⟩ := lem_02 hp T₀ hM
  have hT_eq : T₀Tuple + compactTupleOp p (scalarTuple z₀ S) = compactTupleOp p T := by
    rw [hT₀Tuple_def, hT₀_eq, compactTupleOp_sub, sub_add_cancel]
  have hT₀_not_mem : T₀Tuple ∉ compactTupleOpSpan 𝕜 p S := by
    intro hmem
    apply hT_not_mem
    have hsum_mem : T₀Tuple + compactTupleOp p (scalarTuple z₀ S) ∈ compactTupleOpSpan 𝕜 p S :=
      (compactTupleOpSpan 𝕜 p S).add_mem hmem
        ((mem_compactTupleOpSpan_iff p S _).mpr ⟨z₀, rfl⟩)
    rwa [hT_eq] at hsum_mem
  have h0_best :
      (0 : compactOperator (RingHom.id 𝕜) X (PiLp p (fun _ : ι ↦ Y))) ∈
        NormedSpace.metricProjSet
          (compactTupleOpSpan 𝕜 p S :
            Set (compactOperator (RingHom.id 𝕜) X (PiLp p (fun _ : ι ↦ Y))))
          T₀Tuple := by
    refine ⟨Submodule.zero_mem _, ?_⟩
    rw [dist_zero_right, ← infDist_add_mem_submodule T₀Tuple (compactTupleOpSpan 𝕜 p S)
      ((mem_compactTupleOpSpan_iff p S _).mpr ⟨z₀, rfl⟩), hT_eq, hdist, ← hT₀_eq, ← hT₀Tuple_def]
  obtain ⟨h, x, F, t, _, hx_ext, hF_ext, ht_pos, ht_sum, hF_ann, hF_T₀⟩ :=
    bestApprox_exists_extreme_representation hX (compactTupleOpSpan 𝕜 p S) T₀Tuple
      hT₀_not_mem h0_best
  let q : ℝ≥0∞ := p.conjExponent
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  let eDual :
      PiLp q (fun _ : ι ↦ StrongDual 𝕜 Y) ≃ₗᵢ[𝕜]
        StrongDual 𝕜 (PiLp p (fun _ : ι ↦ Y)) :=
    PiLp.dualLinearIsometryEquiv 𝕜 (fun _ : ι ↦ Y) p q
  let f : Fin h → PiLp q (fun _ : ι ↦ StrongDual 𝕜 Y) := fun i ↦ eDual.symm (F i)
  have hf_ext :
      ∀ i : Fin h,
        f i ∈ (Metric.closedBall (0 : PiLp q (fun _ : ι ↦ StrongDual 𝕜 Y)) 1).extremePoints ℝ :=
    fun i ↦ dualLinearIsometryEquiv_symm_mem_extremePoints (hF_ext i)
  have hf_ball : ∀ i : Fin h, ‖f i‖ ≤ 1 := fun i ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using extremePoints_subset (hf_ext i)
  have hx_ball : ∀ i : Fin h, ‖x i‖ ≤ 1 := fun i ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using extremePoints_subset (hx_ext i)
  have hf_ann :
      ∀ W ∈ compactTupleOpSpan 𝕜 p S,
        ∑ i : Fin h, (t i : 𝕜) * PiLp.dualPairing (f i) (W.1 (x i)) = 0 := by
    intro W hW
    have hann := hF_ann W hW
    refine Eq.trans ?_ hann
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hF_eq : F i = eDual (f i) := (eDual.apply_symm_apply (F i)).symm
    rw [hF_eq, PiLp.dualLinearIsometryEquiv_apply, ← PiLp.dualPairing_def]
  have hpair_val : ∀ i : Fin h, PiLp.dualPairing (f i) (T₀Tuple.1 (x i)) = (‖T₀Tuple‖ : 𝕜) := by
    intro i
    have h1 := hF_T₀ i
    have hF_eq : F i = eDual (f i) := (eDual.apply_symm_apply (F i)).symm
    rw [hF_eq, PiLp.dualLinearIsometryEquiv_apply, ← PiLp.dualPairing_def] at h1
    exact h1
  have hx_att : ∀ i : Fin h, x i ∈ T₀Tuple.1.normAttainmentSet := by
    intro i
    have hle_chain : ‖T₀Tuple‖ ≤ ‖T₀Tuple.1 (x i)‖ := by
      calc
        ‖T₀Tuple‖ = ‖(‖T₀Tuple‖ : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_norm]
        _ = ‖PiLp.dualPairing (f i) (T₀Tuple.1 (x i))‖ := by rw [hpair_val i]
        _ ≤ ‖f i‖ * ‖T₀Tuple.1 (x i)‖ := PiLp.norm_dualPairing_le (f i) _
        _ ≤ 1 * ‖T₀Tuple.1 (x i)‖ := mul_le_mul_of_nonneg_right (hf_ball i) (norm_nonneg _)
        _ = ‖T₀Tuple.1 (x i)‖ := one_mul _
    have hxi_norm : ‖x i‖ = 1 := by
      refine le_antisymm (hx_ball i) ?_
      have hle : ‖T₀Tuple‖ * 1 ≤ ‖T₀Tuple‖ * ‖x i‖ := by
        rw [mul_one]
        exact hle_chain.trans
          ((T₀Tuple.1.le_opNorm (x i)).trans_eq (by rw [compactOperator_norm_coe]))
      exact le_of_mul_le_mul_left hle hT₀_pos
    have hTx_norm : ‖T₀Tuple.1 (x i)‖ = ‖T₀Tuple‖ :=
      le_antisymm
        ((T₀Tuple.1.le_opNorm (x i)).trans_eq
          (by rw [compactOperator_norm_coe, hxi_norm, mul_one]))
        hle_chain
    exact (ContinuousLinearMap.mem_normAttainmentSet_iff T₀Tuple.1).mpr
      ⟨hxi_norm, hTx_norm.trans (compactOperator_norm_coe T₀Tuple).symm⟩
  have hTx_att_norm : ∀ i : Fin h, ‖T₀Tuple.1 (x i)‖ = ‖T₀Tuple‖ := fun i ↦
    (((ContinuousLinearMap.mem_normAttainmentSet_iff T₀Tuple.1).mp
      (hx_att i)).2).trans (compactOperator_norm_coe T₀Tuple)
  have hcomp_att : ∀ (i : Fin h) (j : ι), ‖(T₀ j).1 (x i)‖ = ‖T₀ j‖ := by
    intro i j
    have hmem : x i ∈ ⋂ k : ι, (T₀ k).1.normAttainmentSet := by
      rw [← hM_eq, ← hT₀Tuple_def]
      exact hx_att i
    exact (((ContinuousLinearMap.mem_normAttainmentSet_iff (T₀ j).1).mp
      (Set.mem_iInter.mp hmem j)).2).trans (compactOperator_norm_coe (T₀ j))
  have hfi_norm : ∀ i : Fin h, ‖f i‖ = 1 := by
    intro i
    refine le_antisymm (hf_ball i) ?_
    have hle : ‖T₀Tuple‖ * 1 ≤ ‖T₀Tuple‖ * ‖f i‖ := by
      calc
        ‖T₀Tuple‖ * 1 = ‖(‖T₀Tuple‖ : 𝕜)‖ := by rw [mul_one, RCLike.norm_ofReal, abs_norm]
        _ = ‖PiLp.dualPairing (f i) (T₀Tuple.1 (x i))‖ := by rw [hpair_val i]
        _ ≤ ‖f i‖ * ‖T₀Tuple.1 (x i)‖ := PiLp.norm_dualPairing_le (f i) _
        _ = ‖T₀Tuple‖ * ‖f i‖ := by rw [hTx_att_norm i, mul_comm]
    exact le_of_mul_le_mul_left hle hT₀_pos
  have hpair_eq : ∀ i : Fin h,
      PiLp.dualPairing (f i) (T₀Tuple.1 (x i)) =
        (‖f i‖ * ‖T₀Tuple.1 (x i)‖ : 𝕜) := fun i ↦ by
    rw [hpair_val i, hfi_norm i, RCLike.ofReal_one, one_mul, hTx_att_norm i]
  have hcoord_pair : ∀ (i : Fin h) (j : ι),
      f i j ((T₀ j).1 (x i)) = (‖f i j‖ * ‖T₀ j‖ : 𝕜) := by
    intro i j
    have h := PiLp.apply_eq_norm_mul_norm_of_dualPairing_eq (hpair_eq i) j
    rw [hT₀Tuple_def, compactTupleOp_apply, hcomp_att i j] at h
    exact h
  have hcomp_dist :
      ∀ j : ι, Metric.infDist (T j) (Submodule.span 𝕜 ({S j} : Set _)) = ‖T j - z₀ j • S j‖ :=
    fun j ↦ th_02_coord_bestApprox hX hp T S z₀ hT₀Tuple_def hT₀_pos t ht_pos ht_sum
      x hx_ext f hf_ext hf_ann hfi_norm hTx_att_norm hpair_eq hcomp_att hcoord_pair j
  refine ⟨hcomp_dist, ?_⟩
  calc
    (Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal =
        ‖T₀Tuple‖ ^ p.toReal := by rw [hdist, ← hT₀_eq, ← hT₀Tuple_def]
    _ = ∑ j : ι, ‖T₀ j‖ ^ p.toReal := by
        rw [hT₀Tuple_def]
        exact hT₀_norm_sum
    _ = ∑ j : ι, (Metric.infDist (T j) (Submodule.span 𝕜 {S j})) ^ p.toReal := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcomp_dist j]

/-- **Equation (2.4)**: componentwise best-approximation distance
`Metric.infDist (T j) (Submodule.span 𝕜 {S j}) = ‖T j - z₀ j • S j‖` under the hypotheses of
`th_02`. -/
theorem eq_02
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T S : ι → compactOperator (RingHom.id 𝕜) X Y)
    (hT_not_mem : compactTupleOp p T ∉ compactTupleOpSpan 𝕜 p S)
    (z₀ : ι → 𝕜)
    (hdist : Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S) =
      ‖compactTupleOp p (T - scalarTuple z₀ S)‖)
    (hM : (⋂ j : ι, (T j - z₀ j • S j).1.normAttainmentSet).Nonempty) :
    ∀ j : ι, Metric.infDist (T j) (Submodule.span 𝕜 {S j}) = ‖T j - z₀ j • S j‖ :=
  (th_02 hX hp T S hT_not_mem z₀ hdist hM).1

/-- **Equation (2.5)**: additive `p`-power distance decomposition
`(Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal` equals
`∑ j, (Metric.infDist (T j) (Submodule.span 𝕜 {S j})) ^ p.toReal` under the hypotheses of
`th_02`. -/
theorem eq_07
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T S : ι → compactOperator (RingHom.id 𝕜) X Y)
    (hT_not_mem : compactTupleOp p T ∉ compactTupleOpSpan 𝕜 p S)
    (z₀ : ι → 𝕜)
    (hdist : Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S) =
      ‖compactTupleOp p (T - scalarTuple z₀ S)‖)
    (hM : (⋂ j : ι, (T j - z₀ j • S j).1.normAttainmentSet).Nonempty) :
    (Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal =
      ∑ j : ι, (Metric.infDist (T j) (Submodule.span 𝕜 {S j})) ^ p.toReal :=
  (th_02 hX hp T S hT_not_mem z₀ hdist hM).2

/-! ### Example 2.4: Concrete operator tuples satisfying the min-max equality -/

/-- **Example 2.4(a)**: given a compact operator `A` attaining its norm at `x` and a closed
hyperplane `LinearMap.ker g` with `‖g‖ = 1` and `g x = 1` (so `x ⊥_B ker g`), the compact
operators `T j u = g u • A.1 x + (1 / (j.1 + 2)) • A.1 (u - g u • x)` and
`S j u = (B j).1 (u - g u • x)` (corresponding to `1 / (i + 1)` for 1-based `1 ≤ i ≤ d`)
satisfy `‖T j‖ = ‖A‖`, `x ∈ ⋂ j, (T j).1.normAttainmentSet`, and
`(Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal =`
`∑ j, (Metric.infDist (T j) (Submodule.span 𝕜 {S j})) ^ p.toReal`. -/
theorem ex_01_a
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (A : compactOperator (RingHom.id 𝕜) X Y)
    (B : Fin d → compactOperator (RingHom.id 𝕜) X Y)
    {x : X} (hx : x ∈ A.1.normAttainmentSet)
    {g : StrongDual 𝕜 X} (hg_norm : ‖g‖ = 1) (hgx : g x = 1) :
    ∃ T S : Fin d → compactOperator (RingHom.id 𝕜) X Y,
      (∀ j : Fin d, ∀ u : X,
        (T j).1 u = g u • A.1 x + ((1 : 𝕜) / ((j.1 : 𝕜) + 2)) • A.1 (u - g u • x) ∧
          (S j).1 u = (B j).1 (u - g u • x)) ∧
      (∀ j : Fin d, ‖T j‖ = ‖A‖) ∧
      x ∈ (⋂ j : Fin d, (T j).1.normAttainmentSet) ∧
      (Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal =
        ∑ j : Fin d, (Metric.infDist (T j) (Submodule.span 𝕜 {S j})) ^ p.toReal := by
  let T : Fin d → compactOperator (RingHom.id 𝕜) X Y := fun j ↦
    ((1 : 𝕜) / ((j.1 : 𝕜) + 2)) • A +
      (1 - (1 : 𝕜) / ((j.1 : 𝕜) + 2)) • ContinuousLinearMap.rankOneCompact g (A.1 x)
  let S : Fin d → compactOperator (RingHom.id 𝕜) X Y := fun j ↦
    B j - ContinuousLinearMap.rankOneCompact g ((B j).1 x)
  refine ⟨T, S, ?_⟩
  obtain ⟨hx_norm, hAx_norm⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff A.1).mp hx
  have hpointwise :
      ∀ j : Fin d, ∀ u : X,
        (T j).1 u = g u • A.1 x + ((1 : 𝕜) / ((j.1 : 𝕜) + 2)) • A.1 (u - g u • x) ∧
          (S j).1 u = (B j).1 (u - g u • x) := by
    intro j u
    refine ⟨?_, ?_⟩
    · simp only [T, Submodule.coe_add, Submodule.coe_smul, add_apply, smul_apply,
        ContinuousLinearMap.rankOneCompact_apply, map_sub, map_smul, smul_sub, smul_smul]
      module
    · simp only [S, Submodule.coe_sub, sub_apply, ContinuousLinearMap.rankOneCompact_apply,
        map_sub, map_smul]
  have hT_att : ∀ j : Fin d, ‖(T j).1 x‖ = ‖T j‖ := by
    intro j
    have hTx : (T j).1 x = A.1 x := by
      rw [(hpointwise j x).1, hgx, one_smul, one_smul, sub_self, map_zero, smul_zero, add_zero]
    have hTx_norm : ‖(T j).1 x‖ = ‖A‖ := by
      rw [hTx, hAx_norm, compactOperator_norm_coe]
    have hTj_le : ‖T j‖ ≤ ‖A‖ := by
      rw [← compactOperator_norm_coe (T j), ← compactOperator_norm_coe A]
      refine (T j).1.opNorm_le_bound (norm_nonneg _) fun u ↦ ?_
      let c : ℝ := 1 / ((j.1 : ℝ) + 2)
      have hc0 : 0 ≤ c := by positivity
      have hc1 : c ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) j.1]
      have hck : ((1 : 𝕜) / ((j.1 : 𝕜) + 2)) = (c : 𝕜) := by
        dsimp [c]
        push_cast
        rfl
      have hgu_le : ‖g u‖ ≤ ‖u‖ := by
        simpa [hg_norm] using g.le_opNorm u
      have hTu_eq :
          (T j).1 u = (c : 𝕜) • A.1 u + ((1 - c : ℝ) : 𝕜) • (g u • A.1 x) := by
        simp only [T, Submodule.coe_add, Submodule.coe_smul, add_apply, smul_apply,
          ContinuousLinearMap.rankOneCompact_apply, hck, RCLike.ofReal_sub, RCLike.ofReal_one]
      calc
        ‖(T j).1 u‖ =
            ‖(c : 𝕜) • A.1 u + ((1 - c : ℝ) : 𝕜) • (g u • A.1 x)‖ := by rw [hTu_eq]
        _ ≤ ‖(c : 𝕜) • A.1 u‖ + ‖((1 - c : ℝ) : 𝕜) • (g u • A.1 x)‖ := norm_add_le _ _
        _ = c * ‖A.1 u‖ + (1 - c) * (‖g u‖ * ‖A.1 x‖) := by
          rw [norm_smul, norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg hc0, abs_of_nonneg (sub_nonneg.mpr hc1)]
        _ ≤ c * (‖A.1‖ * ‖u‖) + (1 - c) * (‖u‖ * ‖A.1‖) := by
          rw [hAx_norm]
          gcongr
          exact A.1.le_opNorm u
        _ = ‖A.1‖ * ‖u‖ := by ring
    have hTj_ge : ‖A‖ ≤ ‖T j‖ := by
      rw [← compactOperator_norm_coe (T j)]
      calc
        ‖A‖ = ‖(T j).1 x‖ := hTx_norm.symm
        _ ≤ ‖(T j).1‖ * ‖x‖ := (T j).1.le_opNorm x
        _ = ‖(T j).1‖ := by rw [hx_norm, mul_one]
    exact hTx_norm.trans (le_antisymm hTj_le hTj_ge).symm
  have hT_norm : ∀ j : Fin d, ‖T j‖ = ‖A‖ := by
    intro j
    rw [← hT_att j, (hpointwise j x).1, hgx, one_smul, one_smul, sub_self, map_zero, smul_zero,
      add_zero, hAx_norm, compactOperator_norm_coe]
  have hS_zero : ∀ j : Fin d, (S j).1 x = 0 := by
    intro j
    rw [(hpointwise j x).2, hgx, one_smul, sub_self, map_zero]
  have hdist_eq :=
    infDist_tuple_eq_sum_of_common_attaining_annihilator hp T S hx_norm hT_att hS_zero
  refine ⟨hpointwise, hT_norm, ?_, hdist_eq.2⟩
  rw [Set.mem_iInter]
  intro j
  exact (ContinuousLinearMap.mem_normAttainmentSet_iff (T j).1).mpr
    ⟨hx_norm, (hT_att j).trans (compactOperator_norm_coe (T j)).symm⟩

/-- **Example 2.4(b)**: for `1 ≤ m ≤ ∞` and bounded `c₀` sequences
`Λ : Fin d → lp (fun _ : ℕ ↦ 𝕜) ⊤` with `Λ j 0 = 1` and `‖Λ j k‖ ≤ 1`, the diagonal compact
operators `T j` with multiplier `Λ j` and `S j` with multiplier `Λ j - lp.single ⊤ 0 1` on
`lp (fun _ : ℕ ↦ 𝕜) m` satisfy `‖T j‖ = 1`,
`lp.single m 0 1 ∈ ⋂ j, (T j).1.normAttainmentSet`, and
`(Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal =`
`∑ j, (Metric.infDist (T j) (Submodule.span 𝕜 {S j})) ^ p.toReal`. -/
theorem ex_01_b
    {d : ℕ} {p m : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) [Fact (1 ≤ m)]
    (Λ : Fin d → lp (fun _ : ℕ ↦ 𝕜) ⊤)
    (hΛ0 : ∀ j : Fin d, Λ j 0 = 1)
    (hΛ_norm : ∀ (j : Fin d) (k : ℕ), ‖Λ j k‖ ≤ 1)
    (hΛ_tendsto : ∀ j : Fin d,
      Filter.Tendsto (fun k : ℕ ↦ ‖Λ j k‖) Filter.cofinite (nhds 0)) :
    ∃ (T S : Fin d → compactOperator (RingHom.id 𝕜)
        (lp (fun _ : ℕ ↦ 𝕜) m) (lp (fun _ : ℕ ↦ 𝕜) m)),
      (∀ (j : Fin d) (u : lp (fun _ : ℕ ↦ 𝕜) m) (k : ℕ),
        (T j).1 u k = Λ j k * u k ∧
          (S j).1 u k = if k = 0 then 0 else Λ j k * u k) ∧
      (∀ j : Fin d, ‖T j‖ = 1) ∧
      lp.single m 0 (1 : 𝕜) ∈ (⋂ j : Fin d, (T j).1.normAttainmentSet) ∧
      (Metric.infDist (compactTupleOp p T) (compactTupleOpSpan 𝕜 p S)) ^ p.toReal =
        ∑ j : Fin d, (Metric.infDist (T j) (Submodule.span 𝕜 {S j})) ^ p.toReal := by
  have hm_pos : 0 < m := zero_lt_one.trans_le Fact.out
  let ΛS : Fin d → lp (fun _ : ℕ ↦ 𝕜) ⊤ := fun j ↦ Λ j - lp.single ⊤ 0 (1 : 𝕜)
  have hΛS_tendsto : ∀ j : Fin d,
      Filter.Tendsto (fun k : ℕ ↦ ‖ΛS j k‖) Filter.cofinite (nhds 0) := by
    intro j
    refine (hΛ_tendsto j).congr' ?_
    have hev : ∀ᶠ k : ℕ in Filter.cofinite, k ≠ 0 := by
      simp [Filter.eventually_cofinite]
    filter_upwards [hev] with k hk
    simp [ΛS, lp.single_apply, hk]
  let T : Fin d → compactOperator (RingHom.id 𝕜)
      (lp (fun _ : ℕ ↦ 𝕜) m) (lp (fun _ : ℕ ↦ 𝕜) m) := fun j ↦
    ⟨lp.diagonalCLM (p := m) (Λ j), lp.isCompactOperator_diagonalCLM (p := m) (Λ j) (hΛ_tendsto j)⟩
  let S : Fin d → compactOperator (RingHom.id 𝕜)
      (lp (fun _ : ℕ ↦ 𝕜) m) (lp (fun _ : ℕ ↦ 𝕜) m) := fun j ↦
    ⟨lp.diagonalCLM (p := m) (ΛS j),
      lp.isCompactOperator_diagonalCLM (p := m) (ΛS j) (hΛS_tendsto j)⟩
  let e₀ : lp (fun _ : ℕ ↦ 𝕜) m := lp.single m 0 (1 : 𝕜)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [lp.norm_single hm_pos, norm_one]
  have hT_norm : ∀ j : Fin d, ‖T j‖ = 1 := by
    intro j
    change ‖lp.diagonalCLM (p := m) (Λ j)‖ = 1
    rw [lp.norm_diagonalCLM]
    refine le_antisymm (lp.norm_le_of_forall_le zero_le_one (hΛ_norm j)) ?_
    have h0 := lp.norm_apply_le_norm ENNReal.top_ne_zero (Λ j) 0
    rw [hΛ0 j, norm_one] at h0
    exact h0
  have hT_att : ∀ j : Fin d, ‖(T j).1 e₀‖ = ‖T j‖ := by
    intro j
    have hTe₀ : (T j).1 e₀ = e₀ := by
      change lp.diagonalCLM (p := m) (Λ j) (lp.single m 0 1) = lp.single m 0 1
      rw [lp.diagonalCLM_single, hΛ0 j, one_mul]
    rw [hTe₀, he₀_norm, hT_norm j]
  have hS_zero : ∀ j : Fin d, (S j).1 e₀ = 0 := by
    intro j
    change lp.diagonalCLM (p := m) (ΛS j) (lp.single m 0 1) = 0
    rw [lp.diagonalCLM_single]
    simp [ΛS, hΛ0 j]
  have hdist_eq :=
    infDist_tuple_eq_sum_of_common_attaining_annihilator hp T S he₀_norm hT_att hS_zero
  refine ⟨T, S, fun j u k ↦ ?_, hT_norm, ?_, hdist_eq.2⟩
  · refine ⟨?_, ?_⟩
    · simp [T]
    · by_cases hk : k = 0
      · subst hk
        simp [S, ΛS, hΛ0 j]
      · simp [S, ΛS, hk]
  · rw [Set.mem_iInter]
    intro j
    exact (ContinuousLinearMap.mem_normAttainmentSet_iff (T j).1).mpr
      ⟨he₀_norm, (hT_att j).trans (compactOperator_norm_coe (T j)).symm⟩

end Section2

end Papers.arxiv_2503_10128
