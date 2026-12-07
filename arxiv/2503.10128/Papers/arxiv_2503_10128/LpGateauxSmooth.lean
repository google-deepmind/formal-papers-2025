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
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# One-Sided Gâteaux Derivatives, Smoothness, and Birkhoff--James Orthogonality for $\ell_p^d$-Tuples

Formalization of Section 2 (`1 ≤ p < ∞`) of Arpita Mal, *"Min-max relations for tuples of
operators in terms of component spaces"* (`arXiv:2503.10128v2`,
`Tuple-AFA-r1.tex`, lines 273–353):

* `th_07_weighted`, `th_07_unweighted_p1`, `th_07_unweighted_counterexample`: Theorem 2.5
  (lines 274–289) — weighted two-sided inequality with weights
  `(‖T i‖ / ‖compactTupleOp p T‖) ^ (p.toReal - 1)` (`1 ≤ p < ∞`), unweighted specialization at
  `p = 1`, and counterexample at `p = 2, d = 2, 𝕜 = ℝ, X = Y = ℝ` refuting the unweighted bound
  omitted by the paper when `1 < p < ∞`.
* `cor_03`: Corollary 2.6 (lines 293–298) — componentwise smoothness implies tuple
  smoothness when `(⋂ i, (T i).1.normAttainmentSet).Nonempty`.
* `ex01Operator`, `rem_ex_01_smooth`: Remark (L300–302) — smoothness of Example 2.4(a) tuples on
  strictly convex `X` and smooth `Y`.
* `ex28Op`, `ex_2_8_component_smooth_iff`, `ex_2_8_tuple_smooth`: Example 2.8 (L306–315) —
  component `ex28Op 𝕜 m n` is smooth iff `n = 0` (`n = 1` in 1-based indexing, disclosing the
  paper's oversight), while for `d ≥ 2` the `d`-tuple `fun i : Fin d ↦ ex28Op 𝕜 m i.succ` on
  `ℓ_m^{d+1}` has all components non-smooth yet `compactTupleOp p T'` is smooth.
* `eq_06`, `cor_01_converse`, `cor_01`: Corollary 2.9 & Equation (2.8)
  (lines 320–333) — equivalence of `compactTupleOp p T ⊥_B 𝔽^d 𝒮` and componentwise
  Birkhoff--James orthogonality `∀ j, T j ⊥_B S j`.
* `ex210T₁`, `ex210T₂`, `ex210S₁`, `ex210S₂`, `ex_2_10`: Example 2.10 (L336–352) — 2-tuple on
  `ℓ_2^2(ℝ)` with `M_{T₁} ∩ M_{T₂} = ∅`, `𝒯 ⊥_B ℝ^2 𝒮`, `¬ (T₁ ⊥_B S₁)`, `¬ (T₂ ⊥_B S₂)`, and
  `dist(𝒯, ℝ^2 𝒮)² = 5 / 4 = 5 / 8 + 5 / 8 = dist(T₁, ℝ S₁)² + dist(T₂, ℝ S₂)²`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2503_10128

/-- Real scalar restriction `NormedSpace ℝ` on compact operators over `𝕜`. -/
noncomputable scoped instance instNormedSpaceRealCompactOperator
    {𝕜 X Y : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    NormedSpace ℝ (compactOperator (RingHom.id 𝕜) X Y) :=
  NormedSpace.restrictScalars ℝ 𝕜 _

/-- Real-to-`𝕜` scalar tower on compact operators over `𝕜`. -/
scoped instance instIsScalarTowerRealCompactOperator
    {𝕜 X Y : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    IsScalarTower ℝ 𝕜 (compactOperator (RingHom.id 𝕜) X Y) :=
  RestrictScalars.isScalarTower ℝ 𝕜 _

section Helpers

private lemma norm_le_norm_compactTupleOp {𝕜 ι X : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)) (i : ι) :
    ‖T i‖ ≤ ‖compactTupleOp p T‖ := by
  change ‖(T i).1‖ ≤ ‖(compactTupleOp p T).1‖
  rw [coe_compactTupleOp]
  exact norm_le_norm_tupleOp p (fun j ↦ (T j).1) i

private lemma norm_compactTupleOp_apply_rpow {𝕜 ι X : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)) (x : X) :
    ‖(compactTupleOp p T).1 x‖ ^ p.toReal = ∑ i : ι, ‖(T i).1 x‖ ^ p.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [PiLp.norm_eq_sum hp0, one_div,
    Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hp0.ne']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [compactTupleOp_apply]

private lemma norm_compactTupleOp_rpow_le_sum {𝕜 ι X : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)) :
    ‖compactTupleOp p T‖ ^ p.toReal ≤ ∑ i : ι, ‖T i‖ ^ p.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hsum_nonneg : 0 ≤ ∑ i : ι, ‖T i‖ ^ p.toReal :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hop : ‖compactTupleOp p T‖ ≤ (∑ i : ι, ‖T i‖ ^ p.toReal) ^ (1 / p.toReal) := by
    refine (compactTupleOp p T).1.opNorm_le_bound (by positivity) fun z ↦ ?_
    have hz_pow : ‖(compactTupleOp p T).1 z‖ ^ p.toReal ≤
        (∑ i : ι, ‖T i‖ ^ p.toReal) * ‖z‖ ^ p.toReal := by
      rw [norm_compactTupleOp_apply_rpow hp T z]
      calc
        ∑ i : ι, ‖(T i).1 z‖ ^ p.toReal
          ≤ ∑ i : ι, (‖T i‖ * ‖z‖) ^ p.toReal :=
            Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _)
              ((T i).1.le_opNorm z) hp0.le
        _ = (∑ i : ι, ‖T i‖ ^ p.toReal) * ‖z‖ ^ p.toReal := by
            simp_rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← Finset.sum_mul]
    calc
      ‖(compactTupleOp p T).1 z‖
        = (‖(compactTupleOp p T).1 z‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']
      _ ≤ ((∑ i : ι, ‖T i‖ ^ p.toReal) * ‖z‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (by positivity) hz_pow (by positivity)
      _ = (∑ i : ι, ‖T i‖ ^ p.toReal) ^ (1 / p.toReal) * ‖z‖ := by
          rw [Real.mul_rpow hsum_nonneg (by positivity), one_div,
            Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']
  calc
    ‖compactTupleOp p T‖ ^ p.toReal
      ≤ ((∑ i : ι, ‖T i‖ ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal :=
        Real.rpow_le_rpow (norm_nonneg _) hop hp0.le
    _ = ∑ i : ι, ‖T i‖ ^ p.toReal := by rw [one_div, Real.rpow_inv_rpow hsum_nonneg hp0.ne']

private lemma norm_compactTupleOp_rpow_eq_sum {𝕜 ι X : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (hne : (⋂ i : ι, (T i).1.normAttainmentSet).Nonempty) :
    ‖compactTupleOp p T‖ ^ p.toReal = ∑ i : ι, ‖T i‖ ^ p.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rcases isEmpty_or_nonempty ι with hEmpty | _
  · have h𝒯0 : compactTupleOp p T = 0 := by ext x i; exact hEmpty.elim i
    simp [h𝒯0, hp0.ne']
  · obtain ⟨x₀, hx₀⟩ := hne
    rw [Set.mem_iInter] at hx₀
    have hx₀_norm : ‖x₀‖ = 1 := ((ContinuousLinearMap.mem_normAttainmentSet_iff (T _).1).mp
      (hx₀ (Classical.arbitrary ι))).1
    refine le_antisymm (norm_compactTupleOp_rpow_le_sum hp T) ?_
    calc
      ∑ i : ι, ‖T i‖ ^ p.toReal
        = ∑ i : ι, ‖(T i).1 x₀‖ ^ p.toReal := Finset.sum_congr rfl fun i _ ↦ by
          rw [((ContinuousLinearMap.mem_normAttainmentSet_iff (T i).1).mp (hx₀ i)).2]; rfl
      _ = ‖(compactTupleOp p T).1 x₀‖ ^ p.toReal := (norm_compactTupleOp_apply_rpow hp T x₀).symm
      _ ≤ ‖compactTupleOp p T‖ ^ p.toReal := Real.rpow_le_rpow (norm_nonneg _)
          (by simpa [hx₀_norm] using (compactTupleOp p T).1.le_opNorm x₀) hp0.le

private lemma mem_normAttainmentSet_of_mem_compactTupleOp {𝕜 ι X : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (hne : (⋂ i : ι, (T i).1.normAttainmentSet).Nonempty)
    {x : X} (hx : x ∈ (compactTupleOp p T).1.normAttainmentSet) (i : ι) :
    x ∈ (T i).1.normAttainmentSet := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  obtain ⟨hx_norm, hTx_norm⟩ :=
    (ContinuousLinearMap.mem_normAttainmentSet_iff (compactTupleOp p T).1).mp hx
  rw [ContinuousLinearMap.mem_normAttainmentSet_iff]
  refine ⟨hx_norm, ?_⟩
  have hle_i : ∀ j : ι, ‖(T j).1 x‖ ^ p.toReal ≤ ‖T j‖ ^ p.toReal := fun j ↦
    Real.rpow_le_rpow (norm_nonneg _) (by simpa [hx_norm] using (T j).1.le_opNorm x) hp0.le
  have hsum : ∑ j : ι, ‖(T j).1 x‖ ^ p.toReal = ∑ j : ι, ‖T j‖ ^ p.toReal := by
    calc
      ∑ j : ι, ‖(T j).1 x‖ ^ p.toReal
        = ‖(compactTupleOp p T).1 x‖ ^ p.toReal := (norm_compactTupleOp_apply_rpow hp T x).symm
      _ = ‖compactTupleOp p T‖ ^ p.toReal := by rw [hTx_norm]; rfl
      _ = ∑ j : ι, ‖T j‖ ^ p.toReal := norm_compactTupleOp_rpow_eq_sum hp T hne
  have hpt : ‖(T i).1 x‖ ^ p.toReal = ‖T i‖ ^ p.toReal :=
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle_i j).mp hsum i (Finset.mem_univ i)
  exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp0.ne').mp hpt

private lemma norm_eq_one_of_rankOneEval_attains {𝕜 X Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {T : compactOperator (RingHom.id 𝕜) X Z} (hT : 0 < ‖T‖)
    {x : X} (hx_le : ‖x‖ ≤ 1) {F : StrongDual 𝕜 Z} (hF_le : ‖F‖ ≤ 1)
    (hFT : F (T.1 x) = (‖T‖ : 𝕜)) :
    ‖x‖ = 1 ∧ ‖F‖ = 1 ∧ ‖T.1 x‖ = ‖T‖ := by
  have hFT_norm : ‖T‖ ≤ ‖F (T.1 x)‖ := by rw [hFT, RCLike.norm_ofReal, abs_norm]
  have hx1 : ‖x‖ = 1 := le_antisymm hx_le <| by
    have h1 : ‖T‖ ≤ 1 * (‖T‖ * ‖x‖) := hFT_norm.trans
      ((F.le_opNorm _).trans (mul_le_mul hF_le (T.1.le_opNorm x) (norm_nonneg _) zero_le_one))
    nlinarith
  have hF1 : ‖F‖ = 1 := le_antisymm hF_le <| by
    have h1 : ‖T‖ ≤ ‖F‖ * ‖T‖ := hFT_norm.trans <|
      (F.le_opNorm _).trans (by
        have := mul_le_mul_of_nonneg_left (T.1.le_opNorm x) (norm_nonneg F)
        rwa [hx1, mul_one] at this)
    nlinarith
  have hTx1 : ‖T.1 x‖ = ‖T‖ := le_antisymm (by simpa [hx1] using T.1.le_opNorm x) <| by
    have h1 := hFT_norm.trans (F.le_opNorm (T.1 x))
    rwa [hF1, one_mul] at h1
  exact ⟨hx1, hF1, hTx1⟩

private lemma rankOneEval_re_le_normTangentPos {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T S : compactOperator (RingHom.id 𝕜) X Y) {x : X} (hx_norm : ‖x‖ = 1)
    {f : StrongDual 𝕜 Y} (hf_norm : ‖f‖ = 1) (hfTx : f (T.1 x) = (‖T‖ : 𝕜)) :
    RCLike.re (f (S.1 x)) ≤ NormedSpace.normTangentPos T S := by
  have hmem : StrongDual.rankOneEval f x ∈ NormedSpace.unitDualitySet 𝕜 T := by
    refine (NormedSpace.mem_unitDualitySet_iff).mpr ⟨?_, ?_⟩
    · rw [StrongDual.norm_rankOneEval, hf_norm, hx_norm, mul_one]
    · rw [StrongDual.rankOneEval_apply]; exact hfTx
  simpa only [StrongDual.rankOneEval_apply] using
    NormedSpace.re_apply_le_normTangentPos_of_mem_unitDualitySet hmem S

private lemma isCompactOperator_of_finiteDimensional {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [FiniteDimensional 𝕜 Y] (T : X →L[𝕜] Y) :
    IsCompactOperator T :=
  LinearMap.HasFiniteRange.isCompactOperator
    (IsNoetherian.noetherian (LinearMap.range (T : X →ₗ[𝕜] Y)))

private lemma surjective_inclusionInDoubleDual_rclike (𝕜 : Type*) [RCLike 𝕜] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 𝕜) := by
  intro Φ
  let idK : StrongDual 𝕜 𝕜 := ContinuousLinearMap.id 𝕜 𝕜
  refine ⟨Φ idK, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf : f = f 1 • idK := by ext; simp [idK, mul_comm]
  rw [hf]
  change (f 1 • idK) (Φ idK) = Φ (f 1 • idK)
  rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
  simp [idK]

private noncomputable def uncurryCompactOp {𝕜 ι X : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (U : compactOperator (RingHom.id 𝕜) X (PiLp p Y)) (i : ι) :
    compactOperator (RingHom.id 𝕜) X (Y i) :=
  let projᵢ : PiLp p Y →L[𝕜] Y i :=
    (ContinuousLinearMap.proj (R := 𝕜) (φ := Y) i).comp
      (PiLp.continuousLinearEquiv p 𝕜 Y).toContinuousLinearMap
  ⟨projᵢ.comp U.1, U.2.continuous_comp projᵢ.continuous⟩

private lemma compactTupleOp_uncurryCompactOp {𝕜 ι X : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (U : compactOperator (RingHom.id 𝕜) X (PiLp p Y)) :
    compactTupleOp p (uncurryCompactOp p U) = U := by
  ext x i
  rw [compactTupleOp_apply]
  rfl

end Helpers

/-! ### One-sided Gâteaux derivatives and smoothness -/

section GateauxAndSmoothness

private lemma normTangentPos_compactTupleOp_le_weighted_aux
    {𝕜 ι X : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ⊤)
    (T S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (hne : (⋂ i : ι, (T i).1.normAttainmentSet).Nonempty)
    (hT : compactTupleOp p T ≠ 0) :
    NormedSpace.normTangentPos (compactTupleOp p T) (compactTupleOp p S) ≤
      ∑ i : ι, ((‖T i‖ / ‖compactTupleOp p T‖) ^ (p.toReal - 1)) *
        NormedSpace.normTangentPos (T i) (S i) := by
  let 𝒯 := compactTupleOp p T
  let 𝒮 := compactTupleOp p S
  have h𝒯_pos : 0 < ‖𝒯‖ := norm_pos_iff.mpr hT
  have h𝒯_ne : ‖𝒯‖ ≠ 0 := h𝒯_pos.ne'
  refine (NormedSpace.isLUB_re_apply_extremePoints_unitDualitySet (𝕜 := 𝕜) hT 𝒮).2 ?_
  rintro _ ⟨φ, hφ_ext, rfl⟩
  have hφ_ball := NormedSpace.extremePoints_unitDualitySet_subset hT hφ_ext
  have hφ_unit := (NormedSpace.mem_unitDualitySet_iff).mp (extremePoints_subset hφ_ext)
  obtain ⟨x, hx_ext, F, hF_ext, rfl⟩ :=
    (StrongDual.mem_extremePoints_closedBall_compactOperator_iff hX φ).mp hφ_ball
  have hFTx : F (𝒯.1 x) = (‖𝒯‖ : 𝕜) := by simpa [𝒯] using hφ_unit.2
  obtain ⟨hx_norm, hF_norm, hTx_norm⟩ := norm_eq_one_of_rankOneEval_attains h𝒯_pos
    (mem_closedBall_zero_iff.mp (extremePoints_subset hx_ext))
    (mem_closedBall_zero_iff.mp (extremePoints_subset hF_ext)) hFTx
  have hx_att : x ∈ 𝒯.1.normAttainmentSet :=
    (ContinuousLinearMap.mem_normAttainmentSet_iff 𝒯.1).mpr ⟨hx_norm, hTx_norm⟩
  have hx_comp : ∀ i : ι, ‖(T i).1 x‖ = ‖T i‖ := fun i ↦
    ((ContinuousLinearMap.mem_normAttainmentSet_iff (T i).1).mp
      (mem_normAttainmentSet_of_mem_compactTupleOp hp T hne hx_att i)).2
  dsimp only
  let w : ι → ℝ := fun i ↦ (‖T i‖ / ‖compactTupleOp p T‖) ^ (p.toReal - 1)
  change RCLike.re (StrongDual.rankOneEval F x 𝒮) ≤
    ∑ i : ι, w i * NormedSpace.normTangentPos (T i) (S i)
  let f : PiLp q (fun i ↦ StrongDual 𝕜 (Y i)) :=
    (PiLp.dualLinearIsometryEquiv 𝕜 Y p q).symm F
  have hf_norm : ‖f‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hF_norm]
  have hf_pair : PiLp.dualPairing f (𝒯.1 x) = (‖f‖ * ‖𝒯.1 x‖ : 𝕜) := by
    have hF_eq : PiLp.dualLinearIsometryEquiv 𝕜 Y p q f = F :=
      LinearIsometryEquiv.apply_symm_apply _ F
    rw [← PiLp.dualLinearIsometryEquiv_apply_eq_pairing, hF_eq, hFTx, hf_norm, hTx_norm,
      RCLike.ofReal_one, one_mul]
  have hcoord_eq := PiLp.apply_eq_norm_mul_norm_of_dualPairing_eq hf_pair
  have hF_apply : RCLike.re (StrongDual.rankOneEval F x 𝒮) =
      ∑ i : ι, RCLike.re (f i ((S i).1 x)) := by
    have hF_eq : F = PiLp.dualLinearIsometryEquiv 𝕜 Y p q f :=
      (LinearIsometryEquiv.apply_symm_apply _ F).symm
    rw [StrongDual.rankOneEval_apply, hF_eq, PiLp.dualLinearIsometryEquiv_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [compactTupleOp_apply]
  rw [hF_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases eq_or_ne p 1 with rfl | hp1
  · obtain rfl : q = ⊤ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).mpr rfl
    have hw1 : w i = 1 := by simp [w]
    rw [hw1, one_mul]
    by_cases hTi0 : ‖T i‖ = 0
    · have hTi_eq0 : T i = 0 := norm_eq_zero.mp hTi0
      rw [hTi_eq0, NormedSpace.normTangentPos_zero_left]
      have hfi_le : ‖f i‖ ≤ 1 := hf_norm ▸ PiLp.norm_apply_le f i
      calc
        RCLike.re (f i ((S i).1 x)) ≤ ‖f i ((S i).1 x)‖ := RCLike.re_le_norm _
        _ ≤ ‖f i‖ * ‖(S i).1 x‖ := (f i).le_opNorm _
        _ ≤ 1 * (‖S i‖ * ‖x‖) :=
          mul_le_mul hfi_le ((S i).1.le_opNorm x) (norm_nonneg _) zero_le_one
        _ = ‖S i‖ := by rw [hx_norm, mul_one, one_mul]
    · have hTix_pos : 0 < ‖(𝒯.1 x) i‖ := by
        rw [compactTupleOp_apply, hx_comp i]
        exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTi0)
      have hfi_norm : ‖f i‖ = 1 :=
        (PiLp.norm_apply_eq_of_dualPairing_eq_one_of_norm_pos hf_pair hTix_pos).trans hf_norm
      have hfi_att : f i ((T i).1 x) = (‖T i‖ : 𝕜) := by
        have hc := hcoord_eq i
        rwa [compactTupleOp_apply, hfi_norm, hx_comp i, RCLike.ofReal_one, one_mul] at hc
      exact rankOneEval_re_le_normTangentPos (T i) (S i) hx_norm hfi_norm hfi_att
  · have hp1' : 1 < p := lt_of_le_of_ne Fact.out (Ne.symm hp1)
    have hTx_ne : ‖𝒯.1 x‖ ≠ 0 := hTx_norm ▸ h𝒯_ne
    have hfi_norm : ‖f i‖ = w i := by
      have h1 := PiLp.norm_apply_eq_of_dualPairing_eq_of_norm_ne_zero hp1' hp hTx_ne hf_pair i
      rwa [hf_norm, one_mul, compactTupleOp_apply, hx_comp i, hTx_norm] at h1
    have hw_nonneg : 0 ≤ w i := Real.rpow_nonneg (div_nonneg (norm_nonneg _) h𝒯_pos.le) _
    by_cases hwi0 : w i = 0
    · have hfi0 : f i = 0 := norm_eq_zero.mp (hfi_norm.trans hwi0)
      simp [hfi0, hwi0]
    · have hwi_pos : 0 < w i := lt_of_le_of_ne hw_nonneg (Ne.symm hwi0)
      let gi : StrongDual 𝕜 (Y i) := ((w i)⁻¹ : 𝕜) • f i
      have hgi_norm : ‖gi‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hwi_pos, hfi_norm,
          inv_mul_cancel₀ hwi_pos.ne']
      have hgi_att : gi ((T i).1 x) = (‖T i‖ : 𝕜) := by
        have hc := hcoord_eq i
        rw [compactTupleOp_apply, hfi_norm, hx_comp i] at hc
        have hinv : ((w i)⁻¹ : 𝕜) * (w i : 𝕜) = 1 :=
          inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr hwi_pos.ne')
        change ((w i)⁻¹ : 𝕜) * f i ((T i).1 x) = (‖T i‖ : 𝕜)
        rw [hc, ← mul_assoc, hinv, one_mul]
      have hle_gi := rankOneEval_re_le_normTangentPos (T i) (S i) hx_norm hgi_norm hgi_att
      have hre_eq : RCLike.re (f i ((S i).1 x)) = w i * RCLike.re (gi ((S i).1 x)) := by
        have hmul_k : f i ((S i).1 x) = (w i : 𝕜) * gi ((S i).1 x) := by
          have hinv : (w i : 𝕜) * ((w i)⁻¹ : 𝕜) = 1 :=
            mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hwi_pos.ne')
          change f i ((S i).1 x) = (w i : 𝕜) * (((w i)⁻¹ : 𝕜) * f i ((S i).1 x))
          rw [← mul_assoc, hinv, one_mul]
        rw [hmul_k, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
      rw [hre_eq]
      exact mul_le_mul_of_nonneg_left hle_gi hw_nonneg

private lemma normTangentPos_compactTupleOp_le_weighted {𝕜 ι X : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (hne : (⋂ i : ι, (T i).1.normAttainmentSet).Nonempty)
    (hT : compactTupleOp p T ≠ 0) :
    NormedSpace.normTangentPos (compactTupleOp p T) (compactTupleOp p S) ≤
      ∑ i : ι, ((‖T i‖ / ‖compactTupleOp p T‖) ^ (p.toReal - 1)) *
        NormedSpace.normTangentPos (T i) (S i) := by
  let q : ℝ≥0∞ := p.conjExponent
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  exact normTangentPos_compactTupleOp_le_weighted_aux (q := q) hX hp T S hne hT

/-- **Theorem 2.5 (repaired weighted form)**: on a reflexive Banach space `X`
for `1 ≤ p < ∞`, if `T` and `S` are tuples of compact operators with common norm attainment
`(⋂ i, (T i).1.normAttainmentSet).Nonempty` and `compactTupleOp p T ≠ 0`, then the one-sided
Gâteaux derivatives of `compactTupleOp p T` in direction `compactTupleOp p S` are bounded by the
`(‖T i‖ / ‖compactTupleOp p T‖) ^ (p.toReal - 1)`-weighted sums of the component one-sided
Gâteaux derivatives. -/
theorem th_07_weighted {𝕜 ι X : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (hne : (⋂ i : ι, (T i).1.normAttainmentSet).Nonempty)
    (hT : compactTupleOp p T ≠ 0) :
    (∑ i : ι,
        (‖T i‖ / ‖compactTupleOp p T‖) ^ (p.toReal - 1) *
          NormedSpace.normTangentNeg (T i) (S i) ≤
        NormedSpace.normTangentNeg (compactTupleOp p T) (compactTupleOp p S)) ∧
      (NormedSpace.normTangentPos (compactTupleOp p T) (compactTupleOp p S) ≤
        ∑ i : ι,
          (‖T i‖ / ‖compactTupleOp p T‖) ^ (p.toReal - 1) *
            NormedSpace.normTangentPos (T i) (S i)) := by
  refine ⟨?_, normTangentPos_compactTupleOp_le_weighted hX hp T S hne hT⟩
  have hneg := normTangentPos_compactTupleOp_le_weighted hX hp T (-S) hne hT
  rw [compactTupleOp_neg] at hneg
  simp only [NormedSpace.normTangentNeg_eq_neg_normTangentPos_neg, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib] at hneg ⊢
  linarith

/-- **Theorem 2.5 (unweighted `p = 1` case)**: when `p = 1`, the scaling weights
equal `1` and the unweighted two-sided Gâteaux derivative bounds hold for all compact tuples `T, S`
with `(⋂ i, (T i).1.normAttainmentSet).Nonempty`. -/
theorem th_07_unweighted_p1 {𝕜 ι X : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    (T S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (hne : (⋂ i : ι, (T i).1.normAttainmentSet).Nonempty) :
    (∑ i : ι, NormedSpace.normTangentNeg (T i) (S i) ≤
        NormedSpace.normTangentNeg (compactTupleOp 1 T) (compactTupleOp 1 S)) ∧
      (NormedSpace.normTangentPos (compactTupleOp 1 T) (compactTupleOp 1 S) ≤
        ∑ i : ι, NormedSpace.normTangentPos (T i) (S i)) := by
  by_cases hT : compactTupleOp 1 T = 0
  · have hTi0 : ∀ i : ι, T i = 0 := fun i ↦ norm_eq_zero.mp <| le_antisymm
      (by simpa [hT] using norm_le_norm_compactTupleOp 1 T i) (norm_nonneg _)
    have hS_le : ‖compactTupleOp 1 S‖ ≤ ∑ i : ι, ‖S i‖ := by
      refine (compactTupleOp 1 S).1.opNorm_le_bound
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun x ↦ ?_
      calc
        ‖(compactTupleOp 1 S).1 x‖ = ∑ i : ι, ‖(S i).1 x‖ := by
          rw [PiLp.norm_eq_of_L1]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [compactTupleOp_apply]
        _ ≤ ∑ i : ι, ‖S i‖ * ‖x‖ := Finset.sum_le_sum fun i _ ↦ (S i).1.le_opNorm x
        _ = (∑ i : ι, ‖S i‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    refine ⟨?_, ?_⟩ <;> simp only [hT, hTi0, NormedSpace.normTangentNeg_zero_left,
      NormedSpace.normTangentPos_zero_left, Finset.sum_neg_distrib, neg_le_neg_iff, hS_le]
  · simpa using th_07_weighted hX (p := 1) ENNReal.one_ne_top T S hne hT

private lemma normTangentPos_self_neg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E) :
    NormedSpace.normTangentPos u (-u) = -‖u‖ := by
  refine le_antisymm ?_ ?_
  · have hle := NormedSpace.normTangentPos_le_div u (-u) (by norm_num : (0 : ℝ) < 1 / 2)
    have h1 : u + (1 / 2 : ℝ) • (-u) = (1 / 2 : ℝ) • u := by module
    rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle
    linarith
  · calc
      -‖u‖ = -‖-u‖ := by rw [norm_neg]
      _ ≤ NormedSpace.normTangentNeg u (-u) := NormedSpace.neg_norm_le_normTangentNeg u (-u)
      _ ≤ NormedSpace.normTangentPos u (-u) := NormedSpace.normTangentNeg_le_normTangentPos u (-u)

/-- **Counterexample to the unweighted statement of Theorem 2.5**: for `p = 2`,
`d = 2`, `𝕜 = ℝ`, `X = Y = ℝ`, `T = (id, id)`, and `S = (-id, -id)`, all hypotheses of
Theorem 2.5 hold (`1 ∈ ⋂ i, M_{T i}`), yet `ρ_+(𝒯, 𝒮) = -√2 > -2 = ∑ i, ρ_+(T i, S i)`. -/
theorem th_07_unweighted_counterexample :
    ∃ T S : Fin 2 → compactOperator (RingHom.id ℝ) ℝ ℝ,
      (∀ i : Fin 2, (T i).1 = ContinuousLinearMap.id ℝ ℝ) ∧
      (∀ i : Fin 2, (S i).1 = -ContinuousLinearMap.id ℝ ℝ) ∧
      (⋂ i : Fin 2, (T i).1.normAttainmentSet).Nonempty ∧
      NormedSpace.normTangentPos (compactTupleOp 2 T) (compactTupleOp 2 S) = -Real.sqrt 2 ∧
      (∑ i : Fin 2, NormedSpace.normTangentPos (T i) (S i)) = -2 ∧
      ¬ (NormedSpace.normTangentPos (compactTupleOp 2 T) (compactTupleOp 2 S) ≤
        ∑ i : Fin 2, NormedSpace.normTangentPos (T i) (S i)) := by
  let idC : compactOperator (RingHom.id ℝ) ℝ ℝ :=
    ⟨ContinuousLinearMap.id ℝ ℝ,
      LinearMap.HasFiniteRange.isCompactOperator (IsNoetherian.noetherian _)⟩
  let T : Fin 2 → compactOperator (RingHom.id ℝ) ℝ ℝ := fun _ ↦ idC
  let S : Fin 2 → compactOperator (RingHom.id ℝ) ℝ ℝ := fun _ ↦ -idC
  have hid_norm : ‖idC‖ = 1 := ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := ℝ)
  have h1_mem : (1 : ℝ) ∈ ⋂ i : Fin 2, (T i).1.normAttainmentSet :=
    Set.mem_iInter.mpr fun _ ↦ (ContinuousLinearMap.mem_normAttainmentSet_iff idC.1).mpr
      ⟨by simp, by change ‖(1 : ℝ)‖ = ‖idC‖; rw [hid_norm]; simp⟩
  have h𝒯_norm : ‖compactTupleOp 2 T‖ = Real.sqrt 2 := by
    refine le_antisymm ?_ ?_
    · refine (compactTupleOp 2 T).1.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, compactTupleOp_apply, compactTupleOp_apply]
      have hsq : ‖(T 0).1 x‖ ^ 2 + ‖(T 1).1 x‖ ^ 2 = (Real.sqrt 2 * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; change ‖x‖ ^ 2 + ‖x‖ ^ 2 = 2 * ‖x‖ ^ 2; ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    · have h1 := (compactTupleOp 2 T).1.le_opNorm (1 : ℝ)
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, compactTupleOp_apply, compactTupleOp_apply] at h1
      simpa [T, idC, one_add_one_eq_two] using h1
  have hcomp_tangent : ∀ i : Fin 2, NormedSpace.normTangentPos (T i) (S i) = -1 := fun _ ↦ by
    change NormedSpace.normTangentPos idC (-idC) = -1
    rw [normTangentPos_self_neg idC, hid_norm]
  have htuple_tangent :
      NormedSpace.normTangentPos (compactTupleOp 2 T) (compactTupleOp 2 S) = -Real.sqrt 2 := by
    have hS : compactTupleOp 2 S = -compactTupleOp 2 T := by
      ext x
      rw [Submodule.coe_neg, neg_apply, PiLp.neg_apply,
        compactTupleOp_apply, compactTupleOp_apply]
      rfl
    rw [hS, normTangentPos_self_neg, h𝒯_norm]
  have hsum_tangent : (∑ i : Fin 2, NormedSpace.normTangentPos (T i) (S i)) = -2 := by
    rw [Fin.sum_univ_two, hcomp_tangent 0]; norm_num
  have hsq : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨T, S, fun _ ↦ rfl, fun _ ↦ rfl, ⟨1, h1_mem⟩, htuple_tangent, hsum_tangent, ?_⟩
  rw [htuple_tangent, hsum_tangent]
  linarith

/-- **Corollary 2.6**: on a reflexive Banach space `X` for `1 ≤ p < ∞`, if
`T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)` (`Nonempty ι`) has common norm attainment
`(⋂ i, (T i).1.normAttainmentSet).Nonempty` and each component `T i` is smooth, then
`compactTupleOp p T` is smooth. -/
theorem cor_03 {𝕜 ι X : Type*} [Fintype ι] [Nonempty ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (hne : (⋂ i : ι, (T i).1.normAttainmentSet).Nonempty)
    (hsmooth : ∀ i : ι, NormedSpace.IsSmoothAt 𝕜 (T i)) :
    NormedSpace.IsSmoothAt 𝕜 (compactTupleOp p T) := by
  have hT_ne : compactTupleOp p T ≠ 0 := fun h0 ↦ by
    let i₀ : ι := Classical.arbitrary ι
    have hTi0 : T i₀ = 0 := norm_eq_zero.mp <| le_antisymm
      (by simpa [h0] using norm_le_norm_compactTupleOp p T i₀) (norm_nonneg _)
    exact ((NormedSpace.isSmoothAt_def.mp (hsmooth i₀)).1) hTi0
  rw [NormedSpace.isSmoothAt_iff_forall_normTangent]
  refine ⟨hT_ne, fun U ↦ ?_⟩
  let S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i) := uncurryCompactOp p U
  rw [← compactTupleOp_uncurryCompactOp p U]
  have hw := th_07_weighted hX hp T S hne hT_ne
  have hsum_eq :
      ∑ i : ι, ((‖T i‖ / ‖compactTupleOp p T‖) ^ (p.toReal - 1)) *
        NormedSpace.normTangentNeg (T i) (S i) =
      ∑ i : ι, ((‖T i‖ / ‖compactTupleOp p T‖) ^ (p.toReal - 1)) *
        NormedSpace.normTangentPos (T i) (S i) := Finset.sum_congr rfl fun i _ ↦ by
    rw [((NormedSpace.isSmoothAt_iff_forall_normTangent).mp (hsmooth i)).2 (S i)]
  exact le_antisymm
    (NormedSpace.normTangentNeg_le_normTangentPos (compactTupleOp p T) (compactTupleOp p S))
    (hw.2.trans (hsum_eq ▸ hw.1))

end GateauxAndSmoothness

/-! ### Smoothness Remark (Example 2.4(a)) and Example 2.8 -/

section SmoothnessExamples

/-- The compact operator `T_j u = g u • A x + (1 / (j + 1)) • A (u - g u • x)` from Example 2.4(a)
(`Tuple-AFA-r1.tex`, lines 239–243, 300–302), expressed as a linear
combination of `A` and the rank-one operator `u ↦ g u • A x`. -/
noncomputable def ex01Operator {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A : compactOperator (RingHom.id 𝕜) X Y) (x : X) (g : StrongDual 𝕜 X) (j : ℕ) :
    compactOperator (RingHom.id 𝕜) X Y :=
  ((1 / (j + 1 : 𝕜)) • A) +
    ((1 - 1 / (j + 1 : 𝕜)) • ContinuousLinearMap.rankOneCompact g (A.1 x))

/-- Pointwise evaluation formula for `ex01Operator`. -/
theorem ex01Operator_apply {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A : compactOperator (RingHom.id 𝕜) X Y) (x : X) (g : StrongDual 𝕜 X) (j : ℕ) (u : X) :
    (ex01Operator A x g j).1 u =
      g u • A.1 x + (1 / (j + 1 : 𝕜)) • A.1 (u - g u • x) := by
  simp only [ex01Operator, Submodule.coe_add, Submodule.coe_smul, add_apply, smul_apply,
    ContinuousLinearMap.rankOneCompact_apply, map_sub, map_smul, smul_sub]
  module

private lemma norm_ex01Operator_apply_le {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (A : compactOperator (RingHom.id 𝕜) X Y) (x : X) (g : StrongDual 𝕜 X) (j : ℕ) (u : X) :
    ‖(ex01Operator A x g j).1 u‖ ≤
      (1 / ((j : ℝ) + 1)) * ‖A.1 u‖ + (1 - 1 / ((j : ℝ) + 1)) * (‖g u‖ * ‖A.1 x‖) := by
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h1_nonneg : 0 ≤ 1 - 1 / ((j : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hj1_pos]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hcoeff_norm : ‖(1 / (j + 1 : 𝕜))‖ = 1 / ((j : ℝ) + 1) := by
    have hcast : (j + 1 : 𝕜) = (((j : ℝ) + 1 : ℝ) : 𝕜) := by push_cast; rfl
    rw [one_div, norm_inv, hcast, RCLike.norm_ofReal, abs_of_pos hj1_pos, one_div]
  have hrem_norm : ‖(1 - 1 / (j + 1 : 𝕜))‖ = 1 - 1 / ((j : ℝ) + 1) := by
    have hcast : (1 - 1 / (j + 1 : 𝕜)) = ((1 - 1 / ((j : ℝ) + 1) : ℝ) : 𝕜) := by push_cast; rfl
    rw [hcast, RCLike.norm_ofReal, abs_of_nonneg h1_nonneg]
  calc
    ‖(ex01Operator A x g j).1 u‖
      = ‖(1 / (j + 1 : 𝕜)) • A.1 u + (1 - 1 / (j + 1 : 𝕜)) • (g u • A.1 x)‖ := by
        simp only [ex01Operator, Submodule.coe_add, Submodule.coe_smul, add_apply, smul_apply,
          ContinuousLinearMap.rankOneCompact_apply]
    _ ≤ ‖(1 / (j + 1 : 𝕜)) • A.1 u‖ + ‖(1 - 1 / (j + 1 : 𝕜)) • (g u • A.1 x)‖ :=
        norm_add_le _ _
    _ = (1 / ((j : ℝ) + 1)) * ‖A.1 u‖ + (1 - 1 / ((j : ℝ) + 1)) * (‖g u‖ * ‖A.1 x‖) := by
        rw [norm_smul, norm_smul, norm_smul, hcoeff_norm, hrem_norm]

private lemma norm_ex01Operator_eq {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {A : compactOperator (RingHom.id 𝕜) X Y} {x : X}
    (hxA : x ∈ A.1.normAttainmentSet) {g : StrongDual 𝕜 X} (hg_norm : ‖g‖ = 1) (hgx : g x = 1)
    (j : ℕ) :
    ‖ex01Operator A x g j‖ = ‖A‖ := by
  obtain ⟨hx_norm, hAx_norm⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff A.1).mp hxA
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h1_nonneg : 0 ≤ 1 - 1 / ((j : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hj1_pos]; linarith [Nat.cast_nonneg (α := ℝ) j]
  refine le_antisymm ?_ ?_
  · refine (ex01Operator A x g j).1.opNorm_le_bound (norm_nonneg A) fun u ↦ ?_
    have hgu_le : ‖g u‖ ≤ ‖u‖ := by simpa [hg_norm] using g.le_opNorm u
    have hAu : ‖A.1 u‖ ≤ ‖A‖ * ‖u‖ := A.1.le_opNorm u
    have hAx : ‖A.1 x‖ = ‖A‖ := hAx_norm
    calc
      ‖(ex01Operator A x g j).1 u‖
        ≤ (1 / ((j : ℝ) + 1)) * ‖A.1 u‖ + (1 - 1 / ((j : ℝ) + 1)) * (‖g u‖ * ‖A.1 x‖) :=
          norm_ex01Operator_apply_le A x g j u
      _ ≤ (1 / ((j : ℝ) + 1)) * (‖A‖ * ‖u‖) + (1 - 1 / ((j : ℝ) + 1)) * (‖u‖ * ‖A‖) := by
          rw [hAx]; gcongr
      _ = ‖A‖ * ‖u‖ := by ring
  · have hx_val : (ex01Operator A x g j).1 x = A.1 x := by simp [ex01Operator_apply, hgx]
    have hle := (ex01Operator A x g j).1.le_opNorm x
    rwa [hx_val, hAx_norm, hx_norm, mul_one] at hle

private lemma normAttainmentSet_ex01Operator_of_pos {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
    [StrictConvexSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {A : compactOperator (RingHom.id 𝕜) X Y} (hA : A ≠ 0) {x : X}
    (hxA : x ∈ A.1.normAttainmentSet) {g : StrongDual 𝕜 X} (hg_norm : ‖g‖ = 1) (hgx : g x = 1)
    {j : ℕ} (hj : 1 ≤ j) :
    (ex01Operator A x g j).1.normAttainmentSet =
      {y : X | ∃ c : 𝕜, ‖c‖ = 1 ∧ y = c • x} := by
  obtain ⟨hx_norm, hAx_norm⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff A.1).mp hxA
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hTj_norm : ‖ex01Operator A x g j‖ = ‖A‖ := norm_ex01Operator_eq hxA hg_norm hgx j
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h1_pos : 0 < 1 - 1 / ((j : ℝ) + 1) := by
    have : 1 - 1 / ((j : ℝ) + 1) = (j : ℝ) / ((j : ℝ) + 1) := by field_simp; ring
    rw [this]; positivity
  ext z
  simp only [ContinuousLinearMap.mem_normAttainmentSet_iff, Set.mem_ofPred_eq]
  change (‖z‖ = 1 ∧ ‖(ex01Operator A x g j).1 z‖ = ‖ex01Operator A x g j‖) ↔ _
  rw [hTj_norm]
  constructor
  · rintro ⟨hz_norm, hTz_norm⟩
    have hAz_le : ‖A.1 z‖ ≤ ‖A‖ := by simpa [hz_norm] using A.1.le_opNorm z
    have hgz_le : ‖g z‖ ≤ 1 := by simpa [hg_norm, hz_norm] using g.le_opNorm z
    have hchain : ‖A‖ ≤ (1 / ((j : ℝ) + 1)) * ‖A.1 z‖ +
        (1 - 1 / ((j : ℝ) + 1)) * (‖g z‖ * ‖A‖) :=
      (hTz_norm ▸ norm_ex01Operator_apply_le A x g j z).trans_eq (by rw [hAx_norm]; rfl)
    have hgz_eq : ‖g z‖ = 1 := by
      by_contra hne1
      have h1 : (1 / ((j : ℝ) + 1)) * ‖A.1 z‖ ≤ (1 / ((j : ℝ) + 1)) * ‖A‖ := by gcongr
      have h2 : (1 - 1 / ((j : ℝ) + 1)) * (‖g z‖ * ‖A‖) <
          (1 - 1 / ((j : ℝ) + 1)) * (1 * ‖A‖) := mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_right (lt_of_le_of_ne hgz_le hne1) hA_pos) h1_pos
      linarith
    let c : 𝕜 := g z
    have hcx_norm : ‖c • x‖ = 1 := by rw [norm_smul, hgz_eq, hx_norm, one_mul]
    have hsum_norm : ‖z + c • x‖ = 2 := le_antisymm
      ((norm_add_le _ _).trans (by rw [hz_norm, hcx_norm]; norm_num))
      (by
        have hg_sum : g (z + c • x) = (2 : 𝕜) * c := by
          rw [map_add, map_smul, smul_eq_mul, hgx, mul_one]; dsimp [c]; ring
        calc
          2 = ‖(2 : 𝕜) * c‖ := by rw [norm_mul, RCLike.norm_ofNat, hgz_eq, mul_one]
          _ = ‖g (z + c • x)‖ := by rw [hg_sum]
          _ ≤ ‖g‖ * ‖z + c • x‖ := g.le_opNorm _
          _ = ‖z + c • x‖ := by rw [hg_norm, one_mul])
    exact ⟨c, hgz_eq, eq_of_norm_eq_of_norm_add_eq (hz_norm.trans hcx_norm.symm)
      (by rw [hsum_norm, hz_norm, hcx_norm]; norm_num)⟩
  · rintro ⟨c, hc_norm, rfl⟩
    refine ⟨by rw [norm_smul, hc_norm, hx_norm, one_mul], ?_⟩
    have hx_val : (ex01Operator A x g j).1 x = A.1 x := by simp [ex01Operator_apply, hgx]
    rw [map_smul, norm_smul, hc_norm, one_mul, hx_val, hAx_norm]
    rfl

/-- **Remark (`Tuple-AFA-r1.tex`, lines 300–302)**:
in Example 2.4(a), for indices `f i ≥ 1` (`1 / (f i + 1) ≤ 1 / 2`, corresponding to `j = 1, ..., d`
in the paper's 1-based indexing), if `A ≠ 0`, `X` is reflexive and strictly convex, and `Y` has a
smooth norm, then `⋂ i, M_{T_{f i}} = {c • x | ‖c‖ = 1}`, each component `T_{f i}` is smooth, and
the tuple `compactTupleOp p (fun i ↦ ex01Operator A x g (f i))` (`1 ≤ p < ∞`) is smooth by
Corollary 2.6. -/
theorem rem_ex_01_smooth {𝕜 ι X Y : Type*} [Fintype ι] [Nonempty ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [StrictConvexSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] [NormedSpace.IsSmoothNorm Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {A : compactOperator (RingHom.id 𝕜) X Y} (hA : A ≠ 0) {x : X}
    (hxA : x ∈ A.1.normAttainmentSet) {g : StrongDual 𝕜 X} (hg_norm : ‖g‖ = 1) (hgx : g x = 1)
    (f : ι → ℕ) (hf : ∀ i : ι, 1 ≤ f i) :
    (⋂ i : ι, (ex01Operator A x g (f i)).1.normAttainmentSet) =
        {y : X | ∃ c : 𝕜, ‖c‖ = 1 ∧ y = c • x} ∧
      (∀ i : ι, NormedSpace.IsSmoothAt 𝕜 (ex01Operator A x g (f i))) ∧
      NormedSpace.IsSmoothAt 𝕜 (compactTupleOp p (fun i ↦ ex01Operator A x g (f i))) := by
  let T : ∀ _ : ι, compactOperator (RingHom.id 𝕜) X Y := fun i ↦ ex01Operator A x g (f i)
  obtain ⟨hx_norm, hAx_norm⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff A.1).mp hxA
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hAx_ne : A.1 x ≠ 0 := norm_ne_zero_iff.mp (hAx_norm ▸ hA_pos.ne')
  have hAx_sm : NormedSpace.IsSmoothAt 𝕜 (A.1 x) :=
    (NormedSpace.isSmoothAt_iff_real).mpr (NormedSpace.IsSmoothNorm.isSmoothAt (𝕜 := ℝ) hAx_ne)
  have hMi : ∀ i : ι, (T i).1.normAttainmentSet = {y : X | ∃ c : 𝕜, ‖c‖ = 1 ∧ y = c • x} :=
    fun i ↦ normAttainmentSet_ex01Operator_of_pos hA hxA hg_norm hgx (hf i)
  have hM_inter :
      (⋂ i : ι, (T i).1.normAttainmentSet) = {y : X | ∃ c : 𝕜, ‖c‖ = 1 ∧ y = c • x} := by
    ext z; simp only [Set.mem_iInter, hMi]
    exact ⟨fun h ↦ h (Classical.arbitrary ι), fun hz _ ↦ hz⟩
  have hsmooth_i : ∀ i : ι, NormedSpace.IsSmoothAt 𝕜 (T i) := fun _i ↦ by
    rw [IsCompactOperator.isSmoothAt_iff_of_reflexive hX]
    have hx_val : (T _i).1 x = A.1 x := by simp [T, ex01Operator_apply, hgx]
    exact ⟨x, hx_norm, hMi _i, hx_val ▸ hAx_sm⟩
  have hne : (⋂ i : ι, (T i).1.normAttainmentSet).Nonempty := by
    rw [hM_inter]; exact ⟨x, 1, by simp, (one_smul 𝕜 x).symm⟩
  exact ⟨hM_inter, hsmooth_i, cor_03 hX hp T hne hsmooth_i⟩

private lemma ex28Op_coord_norm_le (𝕜 : Type*) [RCLike 𝕜] {D : ℕ} [NeZero D] (m : ℝ≥0∞)
    (n : Fin D) (x : PiLp m (fun _ : Fin D ↦ 𝕜)) (k : Fin D) :
    ‖if k = 0 ∨ k = n then x k else (1 / (n.1 + 2 : 𝕜)) • x k‖ ≤ ‖x k‖ := by
  by_cases hk : k = 0 ∨ k = n
  · simp [hk]
  · simp only [hk, ↓reduceIte, norm_smul]
    have hden_pos : (0 : ℝ) < (n.1 : ℝ) + 2 := by positivity
    have hcast : (n.1 + 2 : 𝕜) = (((n.1 : ℝ) + 2 : ℝ) : 𝕜) := by push_cast; rfl
    have hc_le : ‖(1 / (n.1 + 2 : 𝕜))‖ ≤ 1 := by
      rw [one_div, norm_inv, hcast, RCLike.norm_ofReal, abs_of_pos hden_pos, inv_le_one_iff₀]
      exact Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) n.1])
    exact mul_le_of_le_one_left (norm_nonneg _) hc_le

/-- The diagonal scaling operator `T_n` on `PiLp m (fun _ : Fin D ↦ 𝕜)` from Example 2.8
(`Tuple-AFA-r1.tex`, lines 306–315), with 0-based index
`n : Fin D`: `(T_n x)_k = x_k` if `k = 0 ∨ k = n`, and `(1 / (n + 2)) • x_k` otherwise. -/
noncomputable def ex28Op (𝕜 : Type*) [RCLike 𝕜] {D : ℕ} [NeZero D] (m : ℝ≥0∞) [Fact (1 ≤ m)]
    (n : Fin D) :
    compactOperator (RingHom.id 𝕜)
      (PiLp m (fun _ : Fin D ↦ 𝕜)) (PiLp m (fun _ : Fin D ↦ 𝕜)) :=
  ⟨LinearMap.mkContinuous
      { toFun := fun x ↦ WithLp.toLp m fun k : Fin D ↦
          if k = 0 ∨ k = n then x k else (1 / (n.1 + 2 : 𝕜)) • x k
        map_add' := fun x y ↦ by
          ext k; by_cases hk : k = 0 ∨ k = n <;> simp [hk]; ring
        map_smul' := fun c x ↦ by
          ext k; by_cases hk : k = 0 ∨ k = n <;> simp [hk]; ring }
      1
      (fun x ↦ by
        rw [one_mul]
        rcases eq_or_ne m ⊤ with rfl | hm_top
        · rw [PiLp.norm_eq_ciSup]
          exact ciSup_le fun k ↦
            le_trans (by simpa using ex28Op_coord_norm_le 𝕜 ⊤ n x k) (PiLp.norm_apply_le x k)
        · have hm0 : 0 < m.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hm_top
          rw [PiLp.norm_eq_sum hm0, PiLp.norm_eq_sum hm0]
          exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (norm_nonneg _)
              (by simpa using ex28Op_coord_norm_le 𝕜 m n x k) hm0.le)
            (by positivity)),
    isCompactOperator_of_finiteDimensional _⟩

/-- Coordinatewise evaluation of `ex28Op`. -/
@[simp]
theorem ex28Op_apply (𝕜 : Type*) [RCLike 𝕜] {D : ℕ} [NeZero D] (m : ℝ≥0∞) [Fact (1 ≤ m)]
    (n : Fin D) (x : PiLp m (fun _ : Fin D ↦ 𝕜)) (k : Fin D) :
    ((ex28Op 𝕜 m n).1 x) k = if k = 0 ∨ k = n then x k else (1 / (n.1 + 2 : 𝕜)) • x k := by
  rfl

private lemma ex28Op_single_eq (𝕜 : Type*) [RCLike 𝕜] {D : ℕ} [NeZero D] (m : ℝ≥0∞)
    [Fact (1 ≤ m)] (n j : Fin D) (hj : j = 0 ∨ j = n) :
    (ex28Op 𝕜 m n).1 (PiLp.single m j (1 : 𝕜)) = PiLp.single m j (1 : 𝕜) := by
  ext k
  rw [ex28Op_apply]
  by_cases hkj : k = j
  · subst hkj; simp [hj]
  · rw [PiLp.ofLp_single, Pi.single_eq_of_ne hkj]
    by_cases hk : k = 0 ∨ k = n <;> simp [hk]

/-- Every operator `ex28Op 𝕜 m n` has operator norm `1`. -/
theorem norm_ex28Op_eq_one (𝕜 : Type*) [RCLike 𝕜] {D : ℕ} [NeZero D] (m : ℝ≥0∞) [Fact (1 ≤ m)]
    (n : Fin D) :
    ‖ex28Op 𝕜 m n‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine (ex28Op 𝕜 m n).1.opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [one_mul]
    rcases eq_or_ne m ⊤ with rfl | hm_top
    · rw [PiLp.norm_eq_ciSup]
      exact ciSup_le fun k ↦ le_trans (ex28Op_coord_norm_le 𝕜 ⊤ n x k) (PiLp.norm_apply_le x k)
    · have hm0 : 0 < m.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hm_top
      rw [PiLp.norm_eq_sum hm0, PiLp.norm_eq_sum hm0]
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.sum_le_sum fun k _ ↦
          Real.rpow_le_rpow (norm_nonneg _) (ex28Op_coord_norm_le 𝕜 m n x k) hm0.le)
        (by positivity)
  · let e₀ : PiLp m (fun _ : Fin D ↦ 𝕜) := PiLp.single m 0 (1 : 𝕜)
    have he₀_norm : ‖e₀‖ = 1 := by dsimp [e₀]; rw [PiLp.norm_single, norm_one]
    have hle := (ex28Op 𝕜 m n).1.le_opNorm e₀
    rwa [ex28Op_single_eq 𝕜 m n 0 (Or.inl rfl), he₀_norm, mul_one] at hle

private lemma normAttainmentSet_ex28Op_zero (𝕜 : Type*) [RCLike 𝕜] {D : ℕ} [NeZero D]
    {m : ℝ≥0∞} [Fact (1 ≤ m)] (hm_top : m ≠ ⊤) :
    (ex28Op 𝕜 m (0 : Fin D)).1.normAttainmentSet =
      {y : PiLp m (fun _ : Fin D ↦ 𝕜) |
        ∃ c : 𝕜, ‖c‖ = 1 ∧ y = c • PiLp.single m (0 : Fin D) (1 : 𝕜)} := by
  have hm0 : 0 < m.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hm_top
  have hnorm1 : ‖ex28Op 𝕜 m (0 : Fin D)‖ = 1 := norm_ex28Op_eq_one 𝕜 m 0
  ext x
  rw [ContinuousLinearMap.mem_normAttainmentSet_iff, Set.mem_ofPred_eq]
  change (‖x‖ = 1 ∧ ‖(ex28Op 𝕜 m (0 : Fin D)).1 x‖ = ‖ex28Op 𝕜 m (0 : Fin D)‖) ↔ _
  rw [hnorm1]
  constructor
  · rintro ⟨hx_norm, hTx_norm⟩
    have hsum_eq : ∑ k : Fin D, ‖((ex28Op 𝕜 m (0 : Fin D)).1 x) k‖ ^ m.toReal =
        ∑ k : Fin D, ‖x k‖ ^ m.toReal := by
      have h1 : ‖(ex28Op 𝕜 m (0 : Fin D)).1 x‖ ^ m.toReal = 1 := by rw [hTx_norm, Real.one_rpow]
      have h2 : ‖x‖ ^ m.toReal = 1 := by rw [hx_norm, Real.one_rpow]
      rw [PiLp.norm_eq_sum hm0, one_div,
        Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hm0.ne'] at h1 h2
      exact h1.trans h2.symm
    have hle_k : ∀ k : Fin D,
        ‖((ex28Op 𝕜 m (0 : Fin D)).1 x) k‖ ^ m.toReal ≤ ‖x k‖ ^ m.toReal := fun k ↦ by
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hm0.le
      rw [ex28Op_apply]
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte, or_self, Fin.val_zero, Nat.cast_zero, zero_add, one_div]
        rw [norm_smul, norm_inv, RCLike.norm_ofNat]
        nlinarith [norm_nonneg (x k)]
    have hx_rest : ∀ k : Fin D, k ≠ 0 → x k = 0 := fun k hk0 ↦ by
      have hpt := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle_k j).mp hsum_eq k (Finset.mem_univ k)
      have hnot : ¬ (k = 0 ∨ k = (0 : Fin D)) := by simp [hk0]
      rw [ex28Op_apply] at hpt
      simp only [hnot, ↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_add, one_div] at hpt
      rw [norm_smul, norm_inv, RCLike.norm_ofNat] at hpt
      have hlin : (2 : ℝ)⁻¹ * ‖x k‖ = ‖x k‖ :=
        (Real.rpow_left_inj (by positivity) (norm_nonneg _) hm0.ne').mp hpt
      exact norm_eq_zero.mp (by linarith)
    have hx_eq : x = x 0 • PiLp.single m (0 : Fin D) (1 : 𝕜) := by
      ext k; rw [PiLp.smul_apply, PiLp.ofLp_single]
      by_cases hk : k = 0 <;> simp [hk, hx_rest]
    have hx0_norm : ‖x 0‖ = 1 := by
      have h1 : ‖x‖ = ‖x 0 • PiLp.single m (0 : Fin D) (1 : 𝕜)‖ := congrArg norm hx_eq
      rwa [hx_norm, norm_smul, PiLp.norm_single, norm_one, mul_one, eq_comm] at h1
    exact ⟨x 0, hx0_norm, hx_eq⟩
  · rintro ⟨c, hc_norm, rfl⟩
    exact ⟨by rw [norm_smul, hc_norm, PiLp.norm_single, norm_one, mul_one],
      by rw [map_smul, norm_smul, hc_norm, one_mul,
        ex28Op_single_eq 𝕜 m 0 0 (Or.inl rfl), PiLp.norm_single, norm_one]⟩

/-- **Component smoothness classification in Example 2.8
(`Tuple-AFA-r1.tex`, lines 306–315)**: for `1 < m < ∞` and `0 < D`,
the component operator `ex28Op 𝕜 m n` (`n : Fin D`) is smooth if and only if `n = 0` (the first
component `n = 1` in the paper's 1-based indexing, correcting the paper's claim that all
`1 ≤ n ≤ d` are non-smooth). -/
theorem ex_2_8_component_smooth_iff (𝕜 : Type*) [RCLike 𝕜] {D : ℕ} [NeZero D]
    {m : ℝ≥0∞} [Fact (1 ≤ m)] (hm1 : 1 < m) (hm_top : m ≠ ⊤) (n : Fin D) :
    NormedSpace.IsSmoothAt 𝕜 (ex28Op 𝕜 m n) ↔ n = 0 := by
  let E := PiLp m (fun _ : Fin D ↦ 𝕜)
  have hE_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E) :=
    PiLp.surjective_inclusionInDoubleDual fun _ ↦ surjective_inclusionInDoubleDual_rclike 𝕜
  have hE_sm : NormedSpace.IsSmoothNorm E := PiLp.isSmoothNorm_of_one_lt hm1 hm_top
  rw [IsCompactOperator.isSmoothAt_iff_of_reflexive hE_refl]
  constructor
  · rintro ⟨x, hx_norm, hM, _⟩
    by_contra hn0
    let e₀ : E := PiLp.single m (0 : Fin D) (1 : 𝕜)
    let eₙ : E := PiLp.single m n (1 : 𝕜)
    have he₀_norm : ‖e₀‖ = 1 := by dsimp [e₀]; rw [PiLp.norm_single, norm_one]
    have heₙ_norm : ‖eₙ‖ = 1 := by dsimp [eₙ]; rw [PiLp.norm_single, norm_one]
    have he₀_mem : e₀ ∈ (ex28Op 𝕜 m n).1.normAttainmentSet := by
      rw [ContinuousLinearMap.mem_normAttainmentSet_iff]
      change ‖e₀‖ = 1 ∧ ‖(ex28Op 𝕜 m n).1 e₀‖ = ‖ex28Op 𝕜 m n‖
      rw [norm_ex28Op_eq_one 𝕜 m n, ex28Op_single_eq 𝕜 m n 0 (Or.inl rfl)]
      exact ⟨he₀_norm, he₀_norm⟩
    have heₙ_mem : eₙ ∈ (ex28Op 𝕜 m n).1.normAttainmentSet := by
      rw [ContinuousLinearMap.mem_normAttainmentSet_iff]
      change ‖eₙ‖ = 1 ∧ ‖(ex28Op 𝕜 m n).1 eₙ‖ = ‖ex28Op 𝕜 m n‖
      rw [norm_ex28Op_eq_one 𝕜 m n, ex28Op_single_eq 𝕜 m n n (Or.inr rfl)]
      exact ⟨heₙ_norm, heₙ_norm⟩
    rw [hM] at he₀_mem heₙ_mem
    obtain ⟨c₀, hc₀_norm, hc₀_eq⟩ := he₀_mem
    obtain ⟨cₙ, _, hcₙ_eq⟩ := heₙ_mem
    have hc₀_ne : c₀ ≠ 0 := norm_ne_zero_iff.mp (hc₀_norm ▸ one_ne_zero)
    have hx_eq : x = c₀⁻¹ • e₀ := by
      calc
        x = (1 : 𝕜) • x := (one_smul 𝕜 x).symm
        _ = (c₀⁻¹ * c₀) • x := by rw [inv_mul_cancel₀ hc₀_ne]
        _ = c₀⁻¹ • (c₀ • x) := mul_smul _ _ _
        _ = c₀⁻¹ • e₀ := by rw [← hc₀_eq]
    have heₙ_coord := congrArg (fun v : E ↦ v n) (hcₙ_eq.trans (congrArg (cₙ • ·) hx_eq))
    have hL : eₙ n = 1 := by simp [eₙ]
    have hR : (cₙ • c₀⁻¹ • e₀) n = 0 := by
      dsimp [e₀]
      rw [PiLp.smul_apply, PiLp.smul_apply, PiLp.ofLp_single, Pi.single_eq_of_ne hn0,
        smul_zero, smul_zero]
    exact one_ne_zero (hL.symm.trans (heₙ_coord.trans hR))
  · rintro rfl
    let e₀ : E := PiLp.single m (0 : Fin D) (1 : 𝕜)
    have he₀_norm : ‖e₀‖ = 1 := by dsimp [e₀]; rw [PiLp.norm_single, norm_one]
    refine ⟨e₀, he₀_norm, normAttainmentSet_ex28Op_zero 𝕜 hm_top, ?_⟩
    rw [ex28Op_single_eq 𝕜 m 0 0 (Or.inl rfl)]
    exact hE_sm.isSmoothAt (norm_ne_zero_iff.mp (he₀_norm ▸ one_ne_zero))

private lemma piLp_coord_unitDuality_scale {𝕜 ι E : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ⊤)
    {y₀ : PiLp p (fun _ : ι ↦ E)} (hy₀_ne : y₀ ≠ 0)
    {e₀ : E} (he₀_norm : ‖e₀‖ = 1) (hi_coord : ∀ i : ι, y₀ i = e₀)
    {ψ : StrongDual 𝕜 (PiLp p (fun _ : ι ↦ E))} (hψ : ψ ∈ NormedSpace.unitDualitySet 𝕜 y₀)
    (i : ι) :
    ∃ ui ∈ NormedSpace.unitDualitySet 𝕜 e₀,
      ((PiLp.dualLinearIsometryEquiv 𝕜 (fun _ : ι ↦ E) p q).symm ψ) i =
        (((1 : ℝ) / ‖y₀‖) ^ (p.toReal - 1)) • ui := by
  obtain ⟨hψ_norm, hψy₀⟩ := (NormedSpace.mem_unitDualitySet_iff).mp hψ
  let eDual := PiLp.dualLinearIsometryEquiv 𝕜 (fun _ : ι ↦ E) p q
  let φ := eDual.symm ψ
  have hφ_norm : ‖φ‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hψ_norm]
  have hpair : PiLp.dualPairing φ y₀ = ‖φ‖ * ‖y₀‖ := by
    have h1 : eDual φ y₀ = ψ y₀ := congrArg (fun ξ ↦ ξ y₀) (eDual.apply_symm_apply ψ)
    rw [PiLp.dualLinearIsometryEquiv_apply_eq_pairing] at h1
    rw [h1, hψy₀, hφ_norm]; simp
  have hφi_val : φ i e₀ = (‖φ i‖ * ‖e₀‖ : 𝕜) := by
    rw [← hi_coord i]; exact PiLp.apply_eq_norm_mul_norm_of_dualPairing_eq hpair i
  have hφi_norm : ‖φ i‖ = ((1 : ℝ) / ‖y₀‖) ^ (p.toReal - 1) := by
    rcases eq_or_ne p 1 with rfl | hp1
    · obtain rfl : q = ⊤ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).mpr rfl
      have hy₀_pos : 0 < ‖y₀ i‖ := by rw [hi_coord i, he₀_norm]; positivity
      have hn := PiLp.norm_apply_eq_of_dualPairing_eq_one_of_norm_pos
        (φ := φ) (y := y₀) hpair hy₀_pos
      simp [hn, hφ_norm]
    · have hp1' : 1 < p := lt_of_le_of_ne Fact.out (Ne.symm hp1)
      have hy₀_norm_ne : ‖y₀‖ ≠ 0 := norm_ne_zero_iff.mpr hy₀_ne
      have hn := PiLp.norm_apply_eq_of_dualPairing_eq_of_norm_ne_zero hp1' hp hy₀_norm_ne hpair i
      rwa [hφ_norm, one_mul, hi_coord i, he₀_norm] at hn
  have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀_ne
  have hφi_pos : 0 < ‖φ i‖ := hφi_norm ▸ Real.rpow_pos_of_pos (one_div_pos.mpr hy₀_pos) _
  let ui : StrongDual 𝕜 E := ‖φ i‖⁻¹ • φ i
  have hui_mem : ui ∈ NormedSpace.unitDualitySet 𝕜 e₀ := by
    refine (NormedSpace.mem_unitDualitySet_iff).mpr ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφi_pos.le), inv_mul_cancel₀ hφi_pos.ne']
    · simp only [ui, smul_apply, RCLike.real_smul_eq_coe_mul, hφi_val]
      have hinv : (‖φ i‖⁻¹ : 𝕜) * (‖φ i‖ : 𝕜) = 1 :=
        inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr hφi_pos.ne')
      rw [← mul_assoc]; simp [hinv]
  exact ⟨ui, hui_mem, by dsimp [ui]; rw [← hφi_norm, smul_smul, mul_inv_cancel₀ hφi_pos.ne',
    one_smul]⟩

/-- **Example 2.8 (`Tuple-AFA-r1.tex`, lines 306–315)**: for `d ≥ 2`,
`1 < m < ∞`, and `1 ≤ p < ∞`, on `E = PiLp m (fun _ : Fin (d + 1) ↦ 𝕜)`, the `d`-tuple
`T' i := ex28Op 𝕜 m i.succ` (`i : Fin d`, indices `2, ..., d + 1` in 1-based numbering) consists
entirely of **non-smooth** compact operators (`∀ i, ¬ IsSmoothAt 𝕜 (T' i)`), has nonempty common
norm attainment set `⋂ i, M_{T' i} = {c • e₀ | ‖c‖ = 1}`, and yet `compactTupleOp p T'` **is**
smooth (`NormedSpace.IsSmoothAt 𝕜 (compactTupleOp p T')`). -/
theorem ex_2_8_tuple_smooth (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 2 ≤ d)
    {m : ℝ≥0∞} [Fact (1 ≤ m)] (hm1 : 1 < m) (hm_top : m ≠ ⊤)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    (∀ i : Fin d, ¬ NormedSpace.IsSmoothAt 𝕜 (ex28Op 𝕜 m i.succ)) ∧
      (⋂ i : Fin d, (ex28Op 𝕜 m i.succ).1.normAttainmentSet) =
        {y : PiLp m (fun _ : Fin (d + 1) ↦ 𝕜) |
          ∃ c : 𝕜, ‖c‖ = 1 ∧ y = c • PiLp.single m (0 : Fin (d + 1)) (1 : 𝕜)} ∧
      NormedSpace.IsSmoothAt 𝕜 (compactTupleOp p (fun i : Fin d ↦ ex28Op 𝕜 m i.succ)) := by
  let E := PiLp m (fun _ : Fin (d + 1) ↦ 𝕜)
  let T' : Fin d → compactOperator (RingHom.id 𝕜) E E := fun i ↦ ex28Op 𝕜 m i.succ
  have hd_pos : 0 < d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have hm0 : 0 < m.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hm_top
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  let e₀ : E := PiLp.single m (0 : Fin (d + 1)) (1 : 𝕜)
  have he₀_norm : ‖e₀‖ = 1 := by dsimp [e₀]; rw [PiLp.norm_single, norm_one]
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (he₀_norm ▸ one_ne_zero)
  have hnonsmooth : ∀ i : Fin d, ¬ NormedSpace.IsSmoothAt 𝕜 (T' i) := fun i ↦ by
    rw [ex_2_8_component_smooth_iff 𝕜 hm1 hm_top]; exact Fin.succ_ne_zero i
  have he₀_att : ∀ i : Fin d, e₀ ∈ (T' i).1.normAttainmentSet := fun i ↦ by
    rw [ContinuousLinearMap.mem_normAttainmentSet_iff]
    change ‖e₀‖ = 1 ∧ ‖(ex28Op 𝕜 m i.succ).1 e₀‖ = ‖ex28Op 𝕜 m i.succ‖
    rw [norm_ex28Op_eq_one 𝕜 m i.succ, ex28Op_single_eq 𝕜 m i.succ 0 (Or.inl rfl)]
    exact ⟨he₀_norm, he₀_norm⟩
  have hM_inter :
      (⋂ i : Fin d, (T' i).1.normAttainmentSet) =
        {y : E | ∃ c : 𝕜, ‖c‖ = 1 ∧ y = c • e₀} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hall
      obtain ⟨hx_norm, _⟩ :=
        (ContinuousLinearMap.mem_normAttainmentSet_iff (T' ⟨0, hd_pos⟩).1).mp (hall ⟨0, hd_pos⟩)
      have hx_rest : ∀ k : Fin (d + 1), k ≠ 0 → x k = 0 := fun k hk0 ↦ by
        obtain ⟨i, hik⟩ : ∃ i : Fin d, i.succ ≠ k := by
          by_cases hk1 : k.1 = 1
          · exact ⟨⟨1, hd⟩, fun h ↦ by have hval := congrArg Fin.val h; simp [hk1] at hval⟩
          · exact ⟨⟨0, hd_pos⟩, fun h ↦
              hk1 (by have hval := congrArg Fin.val h; simp at hval; exact hval.symm)⟩
        obtain ⟨_, hTix_norm⟩ :=
          (ContinuousLinearMap.mem_normAttainmentSet_iff (T' i).1).mp (hall i)
        change ‖(ex28Op 𝕜 m i.succ).1 x‖ = ‖ex28Op 𝕜 m i.succ‖ at hTix_norm
        rw [norm_ex28Op_eq_one 𝕜 m i.succ] at hTix_norm
        have hc_lt : ‖(1 / (i.succ.1 + 2 : 𝕜))‖ < 1 := by
          have hden_pos : (0 : ℝ) < (i.succ.1 : ℝ) + 2 := by positivity
          have hcast : (i.succ.1 + 2 : 𝕜) = (((i.succ.1 : ℝ) + 2 : ℝ) : 𝕜) := by push_cast; rfl
          rw [one_div, norm_inv, hcast, RCLike.norm_ofReal, abs_of_pos hden_pos, inv_lt_one_iff₀]
          exact Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) i.succ.1])
        have hsum_eq : ∑ j : Fin (d + 1), ‖((T' i).1 x) j‖ ^ m.toReal =
            ∑ j : Fin (d + 1), ‖x j‖ ^ m.toReal := by
          have h1 : ‖(T' i).1 x‖ ^ m.toReal = 1 := by
            change ‖(ex28Op 𝕜 m i.succ).1 x‖ ^ m.toReal = 1; rw [hTix_norm, Real.one_rpow]
          have h2 : ‖x‖ ^ m.toReal = 1 := by rw [hx_norm, Real.one_rpow]
          rw [PiLp.norm_eq_sum hm0, one_div,
            Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hm0.ne'] at h1 h2
          exact h1.trans h2.symm
        have hle_j : ∀ j : Fin (d + 1), ‖((T' i).1 x) j‖ ^ m.toReal ≤ ‖x j‖ ^ m.toReal :=
          fun j ↦ Real.rpow_le_rpow (norm_nonneg _) (by
            dsimp [T']; rw [ex28Op_apply]
            by_cases hj : j = 0 ∨ j = i.succ
            · simp [hj]
            · simp only [hj, ↓reduceIte, norm_smul]
              exact mul_le_of_le_one_left (norm_nonneg _) hc_lt.le) hm0.le
        have hpt := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle_j j).mp hsum_eq k (Finset.mem_univ k)
        have hnot : ¬ (k = 0 ∨ k = i.succ) := by simp [hk0, hik.symm]
        dsimp [T'] at hpt
        rw [ex28Op_apply] at hpt
        simp only [hnot, ↓reduceIte, norm_smul] at hpt
        have hlin : ‖(1 / (i.succ.1 + 2 : 𝕜))‖ * ‖x k‖ = ‖x k‖ :=
          (Real.rpow_left_inj (by positivity) (norm_nonneg _) hm0.ne').mp hpt
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (x k)])
      have hx_eq : x = x 0 • e₀ := by
        ext k; rw [PiLp.smul_apply, PiLp.ofLp_single]
        by_cases hk : k = 0 <;> simp [hk, hx_rest]
      have hx0_norm : ‖x 0‖ = 1 := by
        have h1 : ‖x‖ = ‖x 0 • e₀‖ := congrArg norm hx_eq
        rwa [hx_norm, norm_smul, he₀_norm, mul_one, eq_comm] at h1
      exact ⟨x 0, hx0_norm, hx_eq⟩
    · rintro ⟨c, hc_norm, rfl⟩ i
      rw [ContinuousLinearMap.mem_normAttainmentSet_iff]
      obtain ⟨_, hTe₀⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff (T' i).1).mp (he₀_att i)
      exact ⟨by rw [norm_smul, hc_norm, he₀_norm, one_mul],
        by rw [map_smul, norm_smul, hc_norm, one_mul, hTe₀]⟩
  have hne : (⋂ i : Fin d, (T' i).1.normAttainmentSet).Nonempty := ⟨e₀, Set.mem_iInter.mpr he₀_att⟩
  have h𝒯_norm_pow : ‖compactTupleOp p T'‖ ^ p.toReal = (d : ℝ) := by
    rw [norm_compactTupleOp_rpow_eq_sum hp T' hne]
    calc
      ∑ i : Fin d, ‖T' i‖ ^ p.toReal = ∑ _ : Fin d, (1 : ℝ) ^ p.toReal :=
        Finset.sum_congr rfl fun i _ ↦ by
          change ‖ex28Op 𝕜 m i.succ‖ ^ p.toReal = 1 ^ p.toReal; rw [norm_ex28Op_eq_one]
      _ = d := by simp
  have h𝒯_pos : 0 < ‖compactTupleOp p T'‖ := by
    by_contra hle
    have h0 : ‖compactTupleOp p T'‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, Real.zero_rpow hp0.ne'] at h𝒯_norm_pow
    have hd_cast : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    linarith
  have hM_𝒯 :
      (compactTupleOp p T').1.normAttainmentSet = {y : E | ∃ c : 𝕜, ‖c‖ = 1 ∧ y = c • e₀} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      have hmem_inter : x ∈ ⋂ i : Fin d, (T' i).1.normAttainmentSet :=
        Set.mem_iInter.mpr fun i ↦ mem_normAttainmentSet_of_mem_compactTupleOp hp T' hne hx i
      rwa [hM_inter] at hmem_inter
    · rintro ⟨c, hc_norm, rfl⟩
      rw [ContinuousLinearMap.mem_normAttainmentSet_iff]
      refine ⟨by rw [norm_smul, hc_norm, he₀_norm, one_mul], ?_⟩
      have hpow : ‖(compactTupleOp p T').1 (c • e₀)‖ ^ p.toReal =
          ‖compactTupleOp p T'‖ ^ p.toReal := by
        rw [map_smul, norm_smul, hc_norm, one_mul, norm_compactTupleOp_apply_rpow hp T' e₀,
          h𝒯_norm_pow]
        calc
          ∑ i : Fin d, ‖(T' i).1 e₀‖ ^ p.toReal = ∑ _ : Fin d, (1 : ℝ) ^ p.toReal :=
            Finset.sum_congr rfl fun i _ ↦ by
              change ‖(ex28Op 𝕜 m i.succ).1 e₀‖ ^ p.toReal = 1 ^ p.toReal
              rw [ex28Op_single_eq 𝕜 m i.succ 0 (Or.inl rfl), he₀_norm]
          _ = d := by simp
      exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp0.ne').mp hpow
  have hE_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E) :=
    PiLp.surjective_inclusionInDoubleDual fun _ ↦ surjective_inclusionInDoubleDual_rclike 𝕜
  have hE_sm : NormedSpace.IsSmoothNorm E := PiLp.isSmoothNorm_of_one_lt hm1 hm_top
  have hy₀_sm : NormedSpace.IsSmoothAt 𝕜 ((compactTupleOp p T').1 e₀) := by
    let y₀ : PiLp p (fun _ : Fin d ↦ E) := (compactTupleOp p T').1 e₀
    have hy₀_norm : ‖y₀‖ = ‖compactTupleOp p T'‖ := by
      have he₀_𝒯 : e₀ ∈ (compactTupleOp p T').1.normAttainmentSet := by
        rw [hM_𝒯]; exact ⟨1, by simp, (one_smul 𝕜 e₀).symm⟩
      exact ((ContinuousLinearMap.mem_normAttainmentSet_iff (compactTupleOp p T').1).mp he₀_𝒯).2
    have hy₀_ne : y₀ ≠ 0 := norm_ne_zero_iff.mp (hy₀_norm ▸ h𝒯_pos.ne')
    rw [NormedSpace.isSmoothAt_iff_unitDualitySet_subsingleton]
    refine ⟨hy₀_ne, fun Ψ₁ hΨ₁ Ψ₂ hΨ₂ ↦ ?_⟩
    let q : ℝ≥0∞ := p.conjExponent
    let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    let eDual := PiLp.dualLinearIsometryEquiv 𝕜 (fun _ : Fin d ↦ E) p q
    have hi_coord : ∀ i : Fin d, y₀ i = e₀ := fun i ↦ by
      dsimp [y₀, T', e₀]
      rw [compactTupleOp_apply]
      exact ex28Op_single_eq 𝕜 m i.succ 0 (Or.inl rfl)
    refine eDual.symm.injective (PiLp.ext fun i ↦ ?_)
    obtain ⟨u₁, hu₁, h1⟩ :=
      piLp_coord_unitDuality_scale (q := q) hp hy₀_ne he₀_norm hi_coord hΨ₁ i
    obtain ⟨u₂, hu₂, h2⟩ :=
      piLp_coord_unitDuality_scale (q := q) hp hy₀_ne he₀_norm hi_coord hΨ₂ i
    have hu_eq : u₁ = u₂ :=
      ((NormedSpace.isSmoothAt_iff_unitDualitySet_subsingleton).mp (hE_sm.isSmoothAt he₀_ne)).2
        hu₁ hu₂
    rw [h1, h2, hu_eq]
  refine ⟨hnonsmooth, hM_inter, ?_⟩
  rw [IsCompactOperator.isSmoothAt_iff_of_reflexive hE_refl]
  exact ⟨e₀, he₀_norm, hM_𝒯, hy₀_sm⟩

end SmoothnessExamples

/-! ### Birkhoff--James Orthogonality Equivalence (Corollary 2.9, Equation (2.8)) and Example 2.10
-/

section BirkhoffJamesTuple

/-- **Equation (2.8) (forward direction of Corollary 2.9)**: for `1 ≤ p < ∞`,
if `T, S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)` have common norm attainment
`(⋂ i, (T i).1.normAttainmentSet).Nonempty` and `compactTupleOp p T ⊥_B 𝔽^d 𝒮`, then
`T j ⊥_B S j` for every `j : ι`. -/
theorem eq_06 {𝕜 ι X : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (hne : (⋂ i : ι, (T i).1.normAttainmentSet).Nonempty)
    (hbj : ∀ U ∈ compactTupleOpSpan 𝕜 p S,
      NormedSpace.IsBirkhoffOrthogonal 𝕜 (compactTupleOp p T) U) (j : ι) :
    NormedSpace.IsBirkhoffOrthogonal 𝕜 (T j) (S j) := by
  classical
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [NormedSpace.isBirkhoffOrthogonal_def]
  intro c
  let z : ι → 𝕜 := Pi.single j (-c)
  let U := compactTupleOp p (scalarTuple z S)
  have hU_bj : ‖compactTupleOp p T‖ ≤ ‖compactTupleOp p T + (-1 : 𝕜) • U‖ :=
    (NormedSpace.isBirkhoffOrthogonal_def.mp
      (hbj U ((mem_compactTupleOpSpan_iff p S U).mpr ⟨z, rfl⟩))) (-1)
  let R : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i) :=
    fun i ↦ if hij : i = j then hij ▸ (T j + c • S j) else T i
  have hUR_eq : compactTupleOp p T + (-1 : 𝕜) • U = compactTupleOp p R := by
    ext x i
    rw [Submodule.coe_add, Submodule.coe_smul, add_apply, smul_apply, PiLp.add_apply,
      PiLp.smul_apply, compactTupleOp_apply, compactTupleOp_apply, compactTupleOp_apply,
      scalarTuple_apply]
    by_cases hij : i = j
    · subst hij; simp [R, z, Submodule.coe_add, add_apply, smul_apply]
    · simp [R, z, hij]
  rw [hUR_eq] at hU_bj
  have hsum_le : ∑ i : ι, ‖T i‖ ^ p.toReal ≤ ∑ i : ι, ‖R i‖ ^ p.toReal :=
    (norm_compactTupleOp_rpow_eq_sum hp T hne).symm.trans_le <|
      (Real.rpow_le_rpow (norm_nonneg _) hU_bj hp0.le).trans
        (norm_compactTupleOp_rpow_le_sum hp R)
  have hsplit_T := (Finset.add_sum_erase Finset.univ (fun i ↦ ‖T i‖ ^ p.toReal)
    (Finset.mem_univ j)).symm
  have hsplit_R : ∑ i : ι, ‖R i‖ ^ p.toReal =
      ‖T j + c • S j‖ ^ p.toReal + ∑ i ∈ Finset.univ.erase j, ‖T i‖ ^ p.toReal := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ‖R i‖ ^ p.toReal) (Finset.mem_univ j)]
    have hRj : R j = T j + c • S j := by simp [R]
    rw [hRj]
    exact congrArg (‖T j + c • S j‖ ^ p.toReal + ·) <| Finset.sum_congr rfl fun i hi ↦ by
      simp [R, (Finset.mem_erase.mp hi).1]
  rw [hsplit_T, hsplit_R] at hsum_le
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp0).mp (by linarith)

/-- **Converse of Corollary 2.9**: for `1 ≤ p < ∞`, if
`T, S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)` (`Nonempty ι`) satisfy
`(⋂ i, (T i).1.normAttainmentSet).Nonempty`, every `T j` is smooth, and `T j ⊥_B S j` for all
`j : ι`, then `compactTupleOp p T ⊥_B 𝔽^d 𝒮`. -/
theorem cor_01_converse {𝕜 ι X : Type*} [Fintype ι] [Nonempty ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (hne : (⋂ i : ι, (T i).1.normAttainmentSet).Nonempty)
    (hsmooth : ∀ j : ι, NormedSpace.IsSmoothAt 𝕜 (T j))
    (hbj : ∀ j : ι, NormedSpace.IsBirkhoffOrthogonal 𝕜 (T j) (S j)) :
    ∀ U ∈ compactTupleOpSpan 𝕜 p S,
      NormedSpace.IsBirkhoffOrthogonal 𝕜 (compactTupleOp p T) U := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  obtain ⟨x₀, hx₀⟩ := hne
  rw [Set.mem_iInter] at hx₀
  have hx₀_norm : ‖x₀‖ = 1 :=
    ((ContinuousLinearMap.mem_normAttainmentSet_iff (T _).1).mp (hx₀ (Classical.arbitrary ι))).1
  have hbj_x₀ : ∀ j : ι, NormedSpace.IsBirkhoffOrthogonal 𝕜 ((T j).1 x₀) ((S j).1 x₀) :=
    fun j ↦ IsCompactOperator.isBirkhoffOrthogonal_apply_of_isSmoothAt (hsmooth j) (hbj j) (hx₀ j)
  intro U hU
  obtain ⟨z, rfl⟩ := (mem_compactTupleOpSpan_iff p S U).mp hU
  rw [NormedSpace.isBirkhoffOrthogonal_def]
  intro c
  have hsum_le : ‖compactTupleOp p T‖ ^ p.toReal ≤
      ‖compactTupleOp p T + c • compactTupleOp p (scalarTuple z S)‖ ^ p.toReal := by
    calc
      ‖compactTupleOp p T‖ ^ p.toReal
        = ∑ j : ι, ‖T j‖ ^ p.toReal :=
          norm_compactTupleOp_rpow_eq_sum hp T ⟨x₀, Set.mem_iInter.mpr hx₀⟩
      _ = ∑ j : ι, ‖(T j).1 x₀‖ ^ p.toReal := Finset.sum_congr rfl fun j _ ↦ by
          rw [((ContinuousLinearMap.mem_normAttainmentSet_iff (T j).1).mp (hx₀ j)).2]; rfl
      _ ≤ ∑ j : ι, ‖(T j).1 x₀ + (c * z j) • (S j).1 x₀‖ ^ p.toReal :=
          Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (norm_nonneg _)
            ((NormedSpace.isBirkhoffOrthogonal_def.mp (hbj_x₀ j)) (c * z j)) hp0.le
      _ = ∑ j : ι, ‖((T + c • scalarTuple z S) j).1 x₀‖ ^ p.toReal :=
          Finset.sum_congr rfl fun j _ ↦ by
            simp [Submodule.coe_add, add_apply, smul_apply, scalarTuple_apply, mul_smul]
      _ = ‖(compactTupleOp p (T + c • scalarTuple z S)).1 x₀‖ ^ p.toReal :=
          (norm_compactTupleOp_apply_rpow hp (T + c • scalarTuple z S) x₀).symm
      _ = ‖(compactTupleOp p T + c • compactTupleOp p (scalarTuple z S)).1 x₀‖ ^ p.toReal := by
          rw [compactTupleOp_add, compactTupleOp_smul]
      _ ≤ ‖compactTupleOp p T + c • compactTupleOp p (scalarTuple z S)‖ ^ p.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) (by
            simpa [hx₀_norm] using
              (compactTupleOp p T + c • compactTupleOp p (scalarTuple z S)).1.le_opNorm x₀) hp0.le
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp0).mp hsum_le

/-- **Corollary 2.9**: for `1 ≤ p < ∞`, if
`T, S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)` have common norm attainment
`(⋂ i, (T i).1.normAttainmentSet).Nonempty` and every `T j` is smooth, then
`compactTupleOp p T ⊥_B 𝔽^d 𝒮 ↔ ∀ j, T j ⊥_B S j`. -/
theorem cor_01 {𝕜 ι X : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (hne : (⋂ i : ι, (T i).1.normAttainmentSet).Nonempty)
    (hsmooth : ∀ j : ι, NormedSpace.IsSmoothAt 𝕜 (T j)) :
    (∀ U ∈ compactTupleOpSpan 𝕜 p S,
      NormedSpace.IsBirkhoffOrthogonal 𝕜 (compactTupleOp p T) U) ↔
      ∀ j : ι, NormedSpace.IsBirkhoffOrthogonal 𝕜 (T j) (S j) := by
  refine ⟨eq_06 hp T S hne, ?_⟩
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · intro _ U hU
    have hT0 : compactTupleOp p T = 0 := by ext x i; exact hEmpty.elim i
    rw [hT0]; exact NormedSpace.isBirkhoffOrthogonal_zero_left U
  · exact cor_01_converse hp T S hne hsmooth

private noncomputable def ex210LinearMap
    (f : PiLp 2 (fun _ : Fin 2 ↦ ℝ) →ₗ[ℝ] PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    compactOperator (RingHom.id ℝ)
      (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :=
  ⟨f.toContinuousLinearMap, isCompactOperator_of_finiteDimensional _⟩

/-- Operator `T₁(a, b) = (a / 2, b)` on `ℓ₂²` from Example 2.10
(`Tuple-AFA-r1.tex`, lines 336–352). -/
noncomputable def ex210T₁ :
    compactOperator (RingHom.id ℝ)
      (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :=
  ex210LinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 / 2, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_div]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_div_assoc] }

/-- Operator `T₂(a, b) = (a, b / 2)` on `ℓ₂²` from Example 2.10
(`Tuple-AFA-r1.tex`, lines 336–352). -/
noncomputable def ex210T₂ :
    compactOperator (RingHom.id ℝ)
      (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :=
  ex210LinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1 / 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_div]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_div_assoc] }

/-- Operator `S₁(a, b) = ((a - b) / 2, (a - b) / 2)` on `ℓ₂²` from Example 2.10
(`Tuple-AFA-r1.tex`, lines 336–352). -/
noncomputable def ex210S₁ :
    compactOperator (RingHom.id ℝ)
      (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :=
  ex210LinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![(x 0 - x 1) / 2, (x 0 - x 1) / 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Operator `S₂ = -S₁` on `ℓ₂²` from Example 2.10
(`Tuple-AFA-r1.tex`, lines 336–352). -/
noncomputable def ex210S₂ :
    compactOperator (RingHom.id ℝ)
      (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :=
  -ex210S₁

/-- Coordinatewise evaluation of `ex210T₁`. -/
@[simp]
theorem ex210T₁_apply (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    ex210T₁.1 x = WithLp.toLp 2 ![x 0 / 2, x 1] := by simp [ex210T₁, ex210LinearMap]

/-- Coordinatewise evaluation of `ex210T₂`. -/
@[simp]
theorem ex210T₂_apply (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    ex210T₂.1 x = WithLp.toLp 2 ![x 0, x 1 / 2] := by simp [ex210T₂, ex210LinearMap]

/-- Coordinatewise evaluation of `ex210S₁`. -/
@[simp]
theorem ex210S₁_apply (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    ex210S₁.1 x = WithLp.toLp 2 ![(x 0 - x 1) / 2, (x 0 - x 1) / 2] := by
  simp [ex210S₁, ex210LinearMap]

/-- Coordinatewise evaluation of `ex210S₂`. -/
@[simp]
theorem ex210S₂_apply (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    ex210S₂.1 x = -WithLp.toLp 2 ![(x 0 - x 1) / 2, (x 0 - x 1) / 2] := by
  simp [ex210S₂, ex210S₁, ex210LinearMap]

private lemma piLp2_norm_sq (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  by_contra hlt; push Not at hlt
  have : 0 < (a - b) * (a + b) := mul_pos (by linarith) (by linarith)
  linarith

private lemma eq_of_sq_eq_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b :=
  le_antisymm (le_of_sq_le_sq_of_nonneg ha hb h.le) (le_of_sq_le_sq_of_nonneg hb ha h.symm.le)

private lemma norm_ex210T₁ : ‖ex210T₁‖ = 1 := by
  refine le_antisymm (ex210T₁.1.opNorm_le_bound zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul]; refine le_of_sq_le_sq_of_nonneg (norm_nonneg _) (norm_nonneg _) ?_
    rw [piLp2_norm_sq, piLp2_norm_sq, ex210T₁_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (x 0)]
  · let e₁ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![(0 : ℝ), (1 : ℝ)]
    have he₁ : ‖e₁‖ = 1 := eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) zero_le_one
      (by rw [piLp2_norm_sq]; simp [e₁])
    have hTe₁ : ‖ex210T₁.1 e₁‖ = 1 := eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) zero_le_one
      (by rw [piLp2_norm_sq]; simp [e₁])
    have hle := ex210T₁.1.le_opNorm e₁; rwa [he₁, hTe₁, mul_one] at hle

private lemma norm_ex210T₂ : ‖ex210T₂‖ = 1 := by
  refine le_antisymm (ex210T₂.1.opNorm_le_bound zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul]; refine le_of_sq_le_sq_of_nonneg (norm_nonneg _) (norm_nonneg _) ?_
    rw [piLp2_norm_sq, piLp2_norm_sq, ex210T₂_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (x 1)]
  · let e₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![(1 : ℝ), (0 : ℝ)]
    have he₀ : ‖e₀‖ = 1 := eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) zero_le_one
      (by rw [piLp2_norm_sq]; simp [e₀])
    have hTe₀ : ‖ex210T₂.1 e₀‖ = 1 := eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) zero_le_one
      (by rw [piLp2_norm_sq]; simp [e₀])
    have hle := ex210T₂.1.le_opNorm e₀; rwa [he₀, hTe₀, mul_one] at hle

private lemma ex210_half_step_props
    {Ti Si : compactOperator (RingHom.id ℝ)
      (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (PiLp 2 (fun _ : Fin 2 ↦ ℝ))}
    {u₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ)} (hu₀_norm : ‖u₀‖ = 1)
    (hTi_norm : ‖Ti‖ = 1) (hSi_u₀ : Si.1 u₀ = 0)
    (hTi_u₀_sq : ‖Ti.1 u₀‖ ^ 2 = 5 / 8)
    (hmid_sq : ∀ x : PiLp 2 (fun _ : Fin 2 ↦ ℝ),
      ‖(Ti + (1 / 2 : ℝ) • Si).1 x‖ ^ 2 = (5 / 8) * ‖x‖ ^ 2) :
    ¬ NormedSpace.IsBirkhoffOrthogonal ℝ Ti Si ∧
      (Metric.infDist Ti (Submodule.span ℝ ({Si} : Set _) : Set _)) ^ 2 = 5 / 8 := by
  have h58 : Real.sqrt (5 / 8) ^ 2 = 5 / 8 := Real.sq_sqrt (by norm_num)
  have hmid_u₀ : ‖(Ti + (1 / 2 : ℝ) • Si).1 u₀‖ = Real.sqrt (5 / 8) :=
    eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) (Real.sqrt_nonneg _) (by
      rw [Submodule.coe_add, Submodule.coe_smul, add_apply, smul_apply, hSi_u₀, smul_zero,
        add_zero, hTi_u₀_sq, h58])
  have hmid : ‖Ti + (1 / 2 : ℝ) • Si‖ = Real.sqrt (5 / 8) := by
    refine le_antisymm ?_ ?_
    · refine (Ti + (1 / 2 : ℝ) • Si).1.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦
        le_of_sq_le_sq_of_nonneg (norm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)) (by rw [hmid_sq x, mul_pow, h58])
    · have hle := (Ti + (1 / 2 : ℝ) • Si).1.le_opNorm u₀
      rwa [hmid_u₀, hu₀_norm, mul_one] at hle
  have hsqrt58_lt : Real.sqrt (5 / 8) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnot_bj : ¬ NormedSpace.IsBirkhoffOrthogonal ℝ Ti Si := fun h ↦ by
    have hle := (NormedSpace.isBirkhoffOrthogonal_def.mp h) (1 / 2)
    rw [hTi_norm, hmid] at hle; linarith
  have hdist : Metric.infDist Ti (Submodule.span ℝ ({Si} : Set _) : Set _) =
      Real.sqrt (5 / 8) := by
    refine le_antisymm ?_ ?_
    · have hmem : (-1 / 2 : ℝ) • Si ∈ (Submodule.span ℝ ({Si} : Set _) : Set _) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      calc
        Metric.infDist Ti (Submodule.span ℝ ({Si} : Set _) : Set _)
          ≤ dist Ti ((-1 / 2 : ℝ) • Si) := Metric.infDist_le_dist_of_mem hmem
        _ = ‖Ti + (1 / 2 : ℝ) • Si‖ := by
            rw [dist_eq_norm, sub_eq_add_neg, ← neg_smul]; congr 2; norm_num
        _ = Real.sqrt (5 / 8) := hmid
    · refine (Metric.le_infDist ⟨0, (Submodule.span ℝ ({Si} : Set _)).zero_mem⟩).mpr
          fun V hV ↦ ?_
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hV
      have heval : (Ti - r • Si).1 u₀ = (Ti + (1 / 2 : ℝ) • Si).1 u₀ := by
        simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, sub_apply, add_apply,
          smul_apply, hSi_u₀, smul_zero, sub_zero, add_zero]
      have hle := (Ti - r • Si).1.le_opNorm u₀
      rw [heval, hu₀_norm, mul_one, hmid_u₀] at hle; rw [dist_eq_norm]; exact hle
  exact ⟨hnot_bj, by rw [hdist, h58]⟩

/-- **Example 2.10 (`Tuple-AFA-r1.tex`, lines 336–352)**:
for `T = ![ex210T₁, ex210T₂]` and `S = ![ex210S₁, ex210S₂]` on `ℓ₂²`:
1. `M_{T₁} ∩ M_{T₂} = ∅`;
2. `compactTupleOp 2 T ⊥_B ℝ² 𝒮` (`∀ U ∈ compactTupleOpSpan ℝ 2 S,
   IsBirkhoffOrthogonal ℝ (compactTupleOp 2 T) U`);
3. `¬ IsBirkhoffOrthogonal ℝ ex210T₁ ex210S₁` and `¬ IsBirkhoffOrthogonal ℝ ex210T₂ ex210S₂`
   (so (2.8) fails);
4. `dist(𝒯, ℝ² 𝒮)² = 5 / 4 = 5 / 8 + 5 / 8 = dist(T₁, ℝ S₁)² + dist(T₂, ℝ S₂)²`
   (so (2.5) holds). -/
theorem ex_2_10 :
    (ex210T₁.1.normAttainmentSet ∩ ex210T₂.1.normAttainmentSet = ∅) ∧
      (∀ U ∈ compactTupleOpSpan ℝ 2 ![ex210S₁, ex210S₂],
        NormedSpace.IsBirkhoffOrthogonal ℝ (compactTupleOp 2 ![ex210T₁, ex210T₂]) U) ∧
      ¬ NormedSpace.IsBirkhoffOrthogonal ℝ ex210T₁ ex210S₁ ∧
      ¬ NormedSpace.IsBirkhoffOrthogonal ℝ ex210T₂ ex210S₂ ∧
      (Metric.infDist (compactTupleOp 2 ![ex210T₁, ex210T₂])
        (compactTupleOpSpan ℝ 2 ![ex210S₁, ex210S₂] : Set _)) ^ 2 = 5 / 4 ∧
      (Metric.infDist ex210T₁ (Submodule.span ℝ ({ex210S₁} : Set _) : Set _)) ^ 2 = 5 / 8 ∧
      (Metric.infDist ex210T₂ (Submodule.span ℝ ({ex210S₂} : Set _) : Set _)) ^ 2 = 5 / 8 ∧
      (Metric.infDist (compactTupleOp 2 ![ex210T₁, ex210T₂])
        (compactTupleOpSpan ℝ 2 ![ex210S₁, ex210S₂] : Set _)) ^ 2 =
        (Metric.infDist ex210T₁ (Submodule.span ℝ ({ex210S₁} : Set _) : Set _)) ^ 2 +
          (Metric.infDist ex210T₂ (Submodule.span ℝ ({ex210S₂} : Set _) : Set _)) ^ 2 := by
  let H₂ := PiLp 2 (fun _ : Fin 2 ↦ ℝ)
  let T : Fin 2 → compactOperator (RingHom.id ℝ) H₂ H₂ := ![ex210T₁, ex210T₂]
  let S : Fin 2 → compactOperator (RingHom.id ℝ) H₂ H₂ := ![ex210S₁, ex210S₂]
  have hdisj : ex210T₁.1.normAttainmentSet ∩ ex210T₂.1.normAttainmentSet = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx1, hx2⟩
    obtain ⟨hx_norm, hT1x⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff ex210T₁.1).mp hx1
    obtain ⟨_, hT2x⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff ex210T₂.1).mp hx2
    change ‖ex210T₁.1 x‖ = ‖ex210T₁‖ at hT1x
    change ‖ex210T₂.1 x‖ = ‖ex210T₂‖ at hT2x
    rw [norm_ex210T₁] at hT1x; rw [norm_ex210T₂] at hT2x
    have h0 : ‖x‖ ^ 2 = 1 := by rw [hx_norm, one_pow]
    have h1 : ‖ex210T₁.1 x‖ ^ 2 = 1 := by rw [hT1x, one_pow]
    have h2 : ‖ex210T₂.1 x‖ ^ 2 = 1 := by rw [hT2x, one_pow]
    rw [piLp2_norm_sq] at h0 h1 h2
    simp only [ex210T₁_apply, ex210T₂_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  let u₀ : H₂ := WithLp.toLp 2 ![Real.sqrt 2 / 2, Real.sqrt 2 / 2]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hu₀_norm : ‖u₀‖ = 1 := eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) zero_le_one (by
    rw [piLp2_norm_sq]
    simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (1 / 2 : ℝ) * h2)
  have hS1_u₀ : ex210S₁.1 u₀ = 0 := by ext i; fin_cases i <;> simp [u₀]
  have hS2_u₀ : ex210S₂.1 u₀ = 0 := by ext i; fin_cases i <;> simp [ex210S₂, u₀]
  have hTu₀_val : ‖(compactTupleOp 2 T).1 u₀‖ = Real.sqrt 5 / 2 :=
    eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) (by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.sq_sqrt (by positivity),
        compactTupleOp_apply, compactTupleOp_apply]
      simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [ex210T₁_apply, ex210T₂_apply, piLp2_norm_sq, piLp2_norm_sq]
      simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (5 / 8 : ℝ) * h2 - (1 / 4 : ℝ) * h5)
  have h𝒯_norm : ‖compactTupleOp 2 T‖ = Real.sqrt 5 / 2 := by
    refine le_antisymm ?_ ?_
    · refine (compactTupleOp 2 T).1.opNorm_le_bound
        (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) fun x ↦
        le_of_sq_le_sq_of_nonneg (norm_nonneg _)
          (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) (norm_nonneg x)) ?_
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.sq_sqrt (by positivity),
        compactTupleOp_apply, compactTupleOp_apply]
      simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [ex210T₁_apply, ex210T₂_apply, piLp2_norm_sq, piLp2_norm_sq, mul_pow, piLp2_norm_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination -((1 / 4 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2)) * h5
    · have hle := (compactTupleOp 2 T).1.le_opNorm u₀
      rwa [hTu₀_val, hu₀_norm, mul_one] at hle
  have h𝒯_bj : ∀ U ∈ compactTupleOpSpan ℝ 2 S,
      NormedSpace.IsBirkhoffOrthogonal ℝ (compactTupleOp 2 T) U := by
    intro U hU
    obtain ⟨z, rfl⟩ := (mem_compactTupleOpSpan_iff 2 S U).mp hU
    rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro c
    have hU_u₀ : (compactTupleOp 2 (scalarTuple z S)).1 u₀ = 0 := by
      refine PiLp.ext fun i ↦ ?_
      rw [compactTupleOp_apply, scalarTuple_apply, Submodule.coe_smul, smul_apply, PiLp.zero_apply]
      fin_cases i <;> simp [S, hS1_u₀, hS2_u₀]
    have heval : (compactTupleOp 2 T + c • compactTupleOp 2 (scalarTuple z S)).1 u₀ =
        (compactTupleOp 2 T).1 u₀ := by
      simp only [Submodule.coe_add, Submodule.coe_smul, add_apply, smul_apply, hU_u₀, smul_zero,
        add_zero]
    have hle := (compactTupleOp 2 T + c • compactTupleOp 2 (scalarTuple z S)).1.le_opNorm u₀
    rwa [heval, hu₀_norm, mul_one, hTu₀_val, ← h𝒯_norm] at hle
  obtain ⟨hnot_bj1, hsq1⟩ := ex210_half_step_props hu₀_norm norm_ex210T₁ hS1_u₀
    (by
      rw [piLp2_norm_sq, ex210T₁_apply]
      simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (5 / 16 : ℝ) * h2)
    (fun x ↦ by
      rw [Submodule.coe_add, Submodule.coe_smul, add_apply, smul_apply, piLp2_norm_sq,
        piLp2_norm_sq]
      simp only [PiLp.add_apply, PiLp.smul_apply, ex210T₁_apply, ex210S₁_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      ring)
  obtain ⟨hnot_bj2, hsq2⟩ := ex210_half_step_props hu₀_norm norm_ex210T₂ hS2_u₀
    (by
      rw [piLp2_norm_sq, ex210T₂_apply]
      simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (5 / 16 : ℝ) * h2)
    (fun x ↦ by
      rw [Submodule.coe_add, Submodule.coe_smul, add_apply, smul_apply, piLp2_norm_sq,
        piLp2_norm_sq]
      simp only [PiLp.add_apply, PiLp.smul_apply, ex210T₂_apply, ex210S₂_apply, PiLp.neg_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      ring)
  have hdist_𝒯 : Metric.infDist (compactTupleOp 2 T) (compactTupleOpSpan ℝ 2 S : Set _) =
      Real.sqrt 5 / 2 := by
    refine le_antisymm ?_ ?_
    · calc
        Metric.infDist (compactTupleOp 2 T) (compactTupleOpSpan ℝ 2 S : Set _)
          ≤ dist (compactTupleOp 2 T) 0 :=
            Metric.infDist_le_dist_of_mem (compactTupleOpSpan ℝ 2 S).zero_mem
        _ = ‖compactTupleOp 2 T‖ := dist_zero_right _
        _ = Real.sqrt 5 / 2 := h𝒯_norm
    · refine (Metric.le_infDist ⟨0, (compactTupleOpSpan ℝ 2 S).zero_mem⟩).mpr fun U hU ↦ ?_
      have hle := (NormedSpace.isBirkhoffOrthogonal_def.mp
        (h𝒯_bj (-U) ((compactTupleOpSpan ℝ 2 S).neg_mem hU))) 1
      rwa [one_smul, ← sub_eq_add_neg, ← dist_eq_norm, h𝒯_norm] at hle
  have hsq_𝒯 : (Metric.infDist (compactTupleOp 2 T) (compactTupleOpSpan ℝ 2 S : Set _)) ^ 2 =
      5 / 4 := by rw [hdist_𝒯, div_pow, h5]; norm_num
  refine ⟨hdisj, h𝒯_bj, hnot_bj1, hnot_bj2, hsq_𝒯, hsq1, hsq2, ?_⟩
  rw [hsq_𝒯, hsq1, hsq2]; norm_num

end BirkhoffJamesTuple

end Papers.arxiv_2503_10128
