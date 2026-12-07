module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J. S. Isneri, Josias V. Baca, Lucas
   M. Fernandes, "Norms and Non-Equivalence in Infinite-Dimensional Banach Spaces",
   arXiv:2508.15686, https://arxiv.org/abs/2508.15686. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15686.ReflexivityInvariants

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Cardinality

/-!
# Necessity of Infinite-Dimensionality Hypotheses and Non-Vacuity Witnesses

This module provides compiling genuine-carrier counterexamples showing that the
infinite-dimensionality hypotheses omitted in three compiled statements of Section 3
(`Ren-Jos-Luc__2025_.tex`) of Isneri, Baca, and Fernandes (*Norms and
Non-Equivalence in Infinite-Dimensional Banach Spaces*, `arXiv:2508.15686`) are mathematically
necessary, together with an unconditional joint non-vacuity witness on `ℓ²(ℕ, ℝ)` and
`ℓ^∞(ℕ, ℝ)`:

1. **Corollary 3.7 (`Ren-Jos-Luc__2025_.tex:444-446`)**: without assuming
   `¬ FiniteDimensional 𝕜 E`, `E = ℝ` is a separable real Banach space for which every norm
   `ν₂ : VectorNorm ℝ ℝ` has a separable unit sphere `{x : ℝ | ν₂ x = 1}`
   (`erratum_unitSphere_counterexample`).
2. **Theorem 1.5 (`Ren-Jos-Luc__2025_.tex:196-198` and `487-493`)**:
   - Taking `E = ℝ` and `F = ℓ^∞(ℕ, ℝ)` with `P = IsReflexiveNorm ℝ` satisfies all hypotheses of
     Theorem 1.5 except `¬ FiniteDimensional ℝ E`, yet every norm on `ℝ` is equivalent to `|·|`
     and reflexive (`erratum_theorem1_5_finiteDimE_counterexample`).
   - Taking `E = ℓ²(ℕ, ℝ)`, `F = ℝ`, and `P = (¬ ProperSpace ·)` satisfies all hypotheses of
     Theorem 1.5 (including both linear and metric isometry invariance) except
     `¬ FiniteDimensional ℝ F`, yet every norm on `E` fails `ProperSpace`
     (`erratum_theorem1_5_finiteDimF_counterexample`).
3. **Corollary 3.8 (`Ren-Jos-Luc__2025_.tex:495-497`)**: without assuming
   `¬ FiniteDimensional 𝕜 E`, `E = ℝ` is a reflexive real Banach space of cardinality `𝔠` on
   which every norm is equivalent to `|·|` and reflexive (`erratum_corollary3_counterexample`).
4. **Joint Non-Vacuity Witness**: `E = ℓ²(ℕ, ℝ)` and `F = ℓ^∞(ℕ, ℝ)` unconditionally satisfy
   all joint hypotheses of `theorem1_3`, `corollary3_1`, `corollary3_3`, `theorem1_4`,
   `unitSphere_separable_and_nonSeparable`, `theorem1_5`, and
   `reflexive_continuum_nonReflexive_norm` (`nonvacuous_banach_invariants_lp2`).

See `Papers/arxiv_2508_15686/README.md` (`## Formalization Notes`) for further discussion.
-/

public section

namespace Papers.arxiv_2508_15686

open scoped Topology NNReal ENNReal

section RealNormsRigidity

/-- Every norm `ν : VectorNorm ℝ ℝ` is of the form `ν x = |x| * ν 1` with `0 < ν 1`. -/
private theorem real_vectorNorm_eq_mul (ν : VectorNorm ℝ ℝ) :
    0 < ν 1 ∧ ∀ x : ℝ, ν x = |x| * ν 1 := by
  have h1_pos : 0 < ν 1 := by
    by_contra hle
    push Not at hle
    have h0 : ν 1 = 0 := le_antisymm hle (ν.nonneg 1)
    exact one_ne_zero (ν.eq_zero_of_map_eq_zero' 1 h0)
  refine ⟨h1_pos, fun x ↦ ?_⟩
  have hx : x = x • (1 : ℝ) := by simp
  conv_lhs => rw [hx]
  rw [ν.map_smul', Real.norm_eq_abs]

/-- Every norm `ν : VectorNorm ℝ ℝ` is equivalent to the standard absolute-value norm. -/
private theorem real_vectorNorm_equiv_std (ν : VectorNorm ℝ ℝ) :
    NormsEquivalent (VectorNorm.ofNormedSpace ℝ ℝ) ν := by
  obtain ⟨h1_pos, hform⟩ := real_vectorNorm_eq_mul ν
  rw [normsEquivalent_iff]
  refine ⟨ν 1, ν 1, h1_pos, h1_pos, fun x ↦ ?_⟩
  change ν 1 * ‖x‖ ≤ ν x ∧ ν x ≤ ν 1 * ‖x‖
  rw [Real.norm_eq_abs, hform x, mul_comm]
  exact ⟨le_rfl, le_rfl⟩

/-- Every norm `ν : VectorNorm ℝ ℝ` makes `(ℝ, ν)` a reflexive Banach space. -/
private theorem real_vectorNorm_reflexive (ν : VectorNorm ℝ ℝ) :
    IsReflexiveNorm ℝ ℝ ν := by
  obtain ⟨h1_pos, hform⟩ := real_vectorNorm_eq_mul ν
  let nGrp := ν.toNormedAddCommGroup
  let nSpc := ν.toNormedSpace
  let eval1 : @StrongDual ℝ _ _ ℝ nGrp.toUniformSpace.toTopologicalSpace _ nSpc.toModule :=
    @LinearMap.mkContinuous ℝ ℝ ℝ ℝ _ _
      nGrp.toSeminormedAddCommGroup Real.normedAddCommGroup.toSeminormedAddCommGroup
      nSpc.toModule _ _ (LinearMap.id (R := ℝ) (M := ℝ)) (ν 1)⁻¹
      (fun x ↦ by
        change ‖x‖ ≤ (ν 1)⁻¹ * ν x
        rw [Real.norm_eq_abs, hform x, mul_comm |x|, inv_mul_cancel_left₀ h1_pos.ne'])
  refine ⟨fun x y hxy ↦ ?_, fun Φ ↦ ?_⟩
  · have h1 := congr_arg (fun Ψ ↦ Ψ eval1) hxy
    simpa [NormedSpace.dual_def, eval1] using h1
  refine ⟨Φ eval1, ?_⟩
  ext f
  cases f with
  | mk flin hcont =>
    have hf :
        @ContinuousLinearMap.mk ℝ ℝ _ _ (RingHom.id ℝ) ℝ
          nGrp.toUniformSpace.toTopologicalSpace nGrp.toAddCommGroup.toAddCommMonoid ℝ
          _ _ nSpc.toModule _ flin hcont = flin (1 : ℝ) • eval1 := by
      congr 1
      refine LinearMap.ext fun x ↦ ?_
      have hx : x = x • (1 : ℝ) := by simp
      conv_lhs => rw [hx]
      rw [flin.map_smul]
      change x * flin (1 : ℝ) = flin (1 : ℝ) * x
      ring
    conv_rhs => rw [hf]
    rw [map_smul, smul_eq_mul, NormedSpace.dual_def]
    have hΦ : Φ eval1 = (Φ eval1) • (1 : ℝ) := by simp
    conv_lhs => rw [hΦ]
    change flin ((Φ eval1) • (1 : ℝ)) = flin (1 : ℝ) * Φ eval1
    rw [flin.map_smul]
    change (Φ eval1) * flin (1 : ℝ) = flin (1 : ℝ) * Φ eval1
    ring

end RealNormsRigidity

section Lp2Helpers

private abbrev Lp2Real : Type := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def lp2Single (n : ℕ) (x : ℝ) : Lp2Real :=
  lp.single (E := fun _ : ℕ ↦ ℝ) 2 n x

private theorem lp2_not_finiteDimensional : ¬ FiniteDimensional ℝ Lp2Real := by
  intro hfin
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp2Single n 1) := by
    rw [linearIndependent_iff']
    intro s g hg n hn
    have hval := congr_arg (fun f : Lp2Real ↦ f n) hg
    have hsum : ∀ t : Finset ℕ, (∑ i ∈ t, g i • lp2Single i 1) n =
        ∑ i ∈ t, (if i = n then g i else 0) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih,
          lp.coeFn_smul, Pi.smul_apply, lp2Single, lp.single_apply, smul_eq_mul]
        by_cases han : a = n <;> simp [han]
    rw [hsum s, lp.coeFn_zero, Pi.zero_apply, Finset.sum_ite_eq'] at hval
    simpa [hn] using hval
  have hcard := hli.cardinal_le_rank
  have hrank : Module.rank ℝ Lp2Real < Cardinal.aleph0 := Module.rank_lt_aleph0 ℝ Lp2Real
  simp only [Cardinal.mk_nat] at hcard
  exact not_lt_of_ge hcard hrank

private noncomputable def lp2RatApprox (l : List (ℕ × ℚ)) : Lp2Real :=
  (l.map fun p ↦ lp2Single p.1 (p.2 : ℝ)).sum

private theorem lp2_rat_sum_dist_lt (f : Lp2Real) (s : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ → ℚ,
      dist (∑ i ∈ s, lp2Single i (q i : ℝ)) (∑ i ∈ s, lp2Single i (f i)) < ε := by
  have hq : ∀ i : ℕ, ∃ q : ℚ, |(q : ℝ) - f i| < ε / ((s.card : ℝ) + 1) := by
    intro i
    obtain ⟨q, hdist⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (f i)
      (ε / ((s.card : ℝ) + 1)) (by positivity)
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact ⟨q, hdist⟩
  choose q hq_bound using hq
  refine ⟨q, ?_⟩
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  have hnorm_le :
      ‖∑ i ∈ s, (lp2Single i (q i : ℝ) - lp2Single i (f i))‖ ≤
        ∑ i ∈ s, |(q i : ℝ) - f i| := by
    calc ‖∑ i ∈ s, (lp2Single i (q i : ℝ) - lp2Single i (f i))‖
      _ ≤ ∑ i ∈ s, ‖lp2Single i (q i : ℝ) - lp2Single i (f i)‖ := norm_sum_le s _
      _ = ∑ i ∈ s, |(q i : ℝ) - f i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [lp2Single, lp2Single, ← lp.single_sub, lp.norm_single (by norm_num), Real.norm_eq_abs]
  by_cases hne : s.Nonempty
  · have hsum_lt : ∑ i ∈ s, |(q i : ℝ) - f i| < ∑ _i ∈ s, ε / ((s.card : ℝ) + 1) :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hq_bound i
    have hconst_le : ∑ _i ∈ s, ε / ((s.card : ℝ) + 1) ≤ ε := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (s.card : ℝ) + 1 := by positivity
      calc (s.card : ℝ) * (ε / ((s.card : ℝ) + 1))
        _ ≤ ((s.card : ℝ) + 1) * (ε / ((s.card : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε hpos.ne'
    exact (hnorm_le.trans_lt hsum_lt).trans_le hconst_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simpa using hε

private theorem lp2_separable : TopologicalSpace.SeparableSpace Lp2Real := by
  have hdense : DenseRange lp2RatApprox := by
    rw [Metric.denseRange_iff]
    intro f ε hε
    have hsum : HasSum (fun i : ℕ ↦ lp2Single i (f i)) f :=
      lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) f
    rw [HasSum, Metric.tendsto_nhds] at hsum
    obtain ⟨s, hs⟩ := (hsum (ε / 2) (half_pos hε)).exists
    obtain ⟨q, hdiff⟩ := lp2_rat_sum_dist_lt f s (half_pos hε)
    refine ⟨s.toList.map (fun i ↦ (i, q i)), ?_⟩
    have happrox_eq : lp2RatApprox (s.toList.map (fun i ↦ (i, q i))) =
        ∑ i ∈ s, lp2Single i (q i : ℝ) := by
      simp only [lp2RatApprox, List.map_map, Function.comp_def]
      exact Finset.sum_map_toList s (fun i ↦ lp2Single i (q i : ℝ))
    rw [happrox_eq, dist_comm]
    calc dist (∑ i ∈ s, lp2Single i (q i : ℝ)) f
      _ ≤ dist (∑ i ∈ s, lp2Single i (q i : ℝ)) (∑ i ∈ s, lp2Single i (f i)) +
          dist (∑ i ∈ s, lp2Single i (f i)) f := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdiff hs
      _ = ε := add_halves ε
  exact ⟨⟨Set.range lp2RatApprox, Set.countable_range lp2RatApprox, hdense⟩⟩

private theorem lp2_reflexive :
    IsReflexiveNorm ℝ Lp2Real (VectorNorm.ofNormedSpace ℝ Lp2Real) := by
  rw [isReflexiveNorm_ofNormedSpace_iff ℝ Lp2Real]
  let toDual : Lp2Real ≃ₗᵢ[ℝ] StrongDual ℝ Lp2Real := InnerProductSpace.toDual ℝ Lp2Real
  refine ⟨fun x y hxy ↦ ?_, fun Φ ↦ ?_⟩
  · have h := congr_arg
      (fun Ψ : StrongDual ℝ (StrongDual ℝ Lp2Real) ↦ Ψ (toDual (x - y))) hxy
    change (toDual (x - y)) x = (toDual (x - y)) y at h
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      ← sub_eq_zero, ← inner_sub_right] at h
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h)
  · let ψ : StrongDual ℝ Lp2Real := Φ.comp toDual.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨toDual.symm ψ, ?_⟩
    ext f
    let y : Lp2Real := toDual.symm f
    have hy : toDual y = f := toDual.apply_symm_apply f
    calc NormedSpace.inclusionInDoubleDual ℝ Lp2Real (toDual.symm ψ) f
      _ = f (toDual.symm ψ) := rfl
      _ = (toDual y) (toDual.symm ψ) := by rw [hy]
      _ = inner ℝ y (toDual.symm ψ) := InnerProductSpace.toDual_apply_apply
      _ = inner ℝ (toDual.symm ψ) y := real_inner_comm _ _
      _ = (toDual (toDual.symm ψ)) y := (InnerProductSpace.toDual_apply_apply).symm
      _ = ψ y := by rw [toDual.apply_symm_apply]
      _ = Φ (toDual y) := rfl
      _ = Φ f := by rw [hy]

private theorem properSpace_of_normsEquivalent {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ν₁ ν₂ : VectorNorm ℝ X} (heq : NormsEquivalent ν₁ ν₂)
    (hp₁ : @ProperSpace X ν₁.toNormedAddCommGroup.toPseudoMetricSpace) :
    @ProperSpace X ν₂.toNormedAddCommGroup.toPseudoMetricSpace := by
  obtain ⟨c₁, _, hc₁, _, hb⟩ := (normsEquivalent_iff ν₁ ν₂).mp heq
  obtain ⟨hcont12, _⟩ := (normsEquivalent_iff_continuous_id ν₁ ν₂).mp heq
  let m₁ := ν₁.toNormedAddCommGroup.toPseudoMetricSpace
  let m₂ := ν₂.toNormedAddCommGroup.toPseudoMetricSpace
  refine @ProperSpace.mk X m₂ fun x r ↦ ?_
  have hcomp₁ : @IsCompact X m₁.toUniformSpace.toTopologicalSpace
      (@Metric.closedBall X m₁ x (r / c₁)) :=
    @isCompact_closedBall X m₁ hp₁ x (r / c₁)
  have hcomp₂ : @IsCompact X m₂.toUniformSpace.toTopologicalSpace
      (@Metric.closedBall X m₁ x (r / c₁)) := by
    simpa only [Set.image_id] using
      @IsCompact.image X X m₁.toUniformSpace.toTopologicalSpace
        m₂.toUniformSpace.toTopologicalSpace
        (@Metric.closedBall X m₁ x (r / c₁)) id hcomp₁ hcont12
  have hsub : @Metric.closedBall X m₂ x r ⊆ @Metric.closedBall X m₁ x (r / c₁) := by
    intro y hy
    change ν₂ (y - x) ≤ r at hy
    change ν₁ (y - x) ≤ r / c₁
    rw [le_div_iff₀ hc₁, mul_comm]
    exact (hb (y - x)).1.trans hy
  have hclosed : @IsClosed X m₂.toUniformSpace.toTopologicalSpace
      (@Metric.closedBall X m₂ x r) :=
    @Metric.isClosed_closedBall X m₂ x r
  exact @IsCompact.of_isClosed_subset X m₂.toUniformSpace.toTopologicalSpace
    _ _ hcomp₂ hclosed hsub

private theorem properSpace_of_isometryEquiv {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {ν_X : VectorNorm ℝ X} {ν_Y : VectorNorm ℝ Y}
    (e : @IsometryEquiv X Y ν_X.toNormedAddCommGroup.toPseudoEMetricSpace
      ν_Y.toNormedAddCommGroup.toPseudoEMetricSpace)
    (hpY : @ProperSpace Y ν_Y.toNormedAddCommGroup.toPseudoMetricSpace) :
    @ProperSpace X ν_X.toNormedAddCommGroup.toPseudoMetricSpace := by
  let _ : PseudoMetricSpace X := ν_X.toNormedAddCommGroup.toPseudoMetricSpace
  let _ : PseudoMetricSpace Y := ν_Y.toNormedAddCommGroup.toPseudoMetricSpace
  refine ⟨fun x r ↦ ?_⟩
  have hcompX : IsCompact (e.symm '' Metric.closedBall (e x) r) :=
    (isCompact_closedBall (e x) r).image e.symm.continuous
  have himg : (e.symm '' Metric.closedBall (e x) r) = Metric.closedBall x r := by
    ext z
    simp only [Set.mem_image, Metric.mem_closedBall]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← e.dist_eq (e.symm w) x, e.apply_symm_apply]
      exact hw
    · intro hz
      refine ⟨e z, ?_, e.symm_apply_apply z⟩
      rw [e.dist_eq z x]
      exact hz
  rwa [himg] at hcompX

end Lp2Helpers

section Counterexamples

/-- **Counterexample to Section 3 Corollary (`Ren-Jos-Luc__2025_.tex`, lines 444–446)**: `E = ℝ`
is a separable real Banach space, yet for every norm `ν₂ : VectorNorm ℝ ℝ`, the unit sphere
`{x : ℝ | ν₂ x = 1}` is separable. -/
theorem erratum_unitSphere_counterexample :
    TopologicalSpace.SeparableSpace ℝ ∧ CompleteSpace ℝ ∧
    ∀ ν₂ : VectorNorm ℝ ℝ,
      @TopologicalSpace.SeparableSpace {x : ℝ | ν₂ x = 1}
        (@instTopologicalSpaceSubtype ℝ (fun x : ℝ ↦ ν₂ x = 1)
          ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace) := by
  refine ⟨inferInstance, inferInstance, fun ν₂ ↦ ?_⟩
  obtain ⟨_, hform⟩ := real_vectorNorm_eq_mul ν₂
  have hsub : {x : ℝ | ν₂ x = 1} ⊆ ({(ν₂ 1)⁻¹, -(ν₂ 1)⁻¹} : Set ℝ) := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    rw [hform x] at hx
    have habs : |x| = (ν₂ 1)⁻¹ := eq_inv_of_mul_eq_one_left hx
    rcases abs_cases x with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · left
      rw [hpos] at habs
      linarith
    · right
      rw [Set.mem_singleton_iff]
      rw [hneg] at habs
      linarith
  have hfin : Finite {x : ℝ | ν₂ x = 1} :=
    Set.Finite.subset (Set.toFinite _) hsub
  have hcount : Countable {x : ℝ | ν₂ x = 1} := Finite.to_countable
  let instTop : TopologicalSpace {x : ℝ | ν₂ x = 1} :=
    @instTopologicalSpaceSubtype ℝ (fun x : ℝ ↦ ν₂ x = 1)
      ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
  exact @TopologicalSpace.SeparableSpace.mk _ instTop
    ⟨Set.univ, @Set.countable_univ {x : ℝ | ν₂ x = 1} hcount, @dense_univ _ instTop⟩

/-- **Counterexample to Theorem 1.5 when `E` is finite-dimensional**:
taking `E = ℝ` and `F = ℓ^∞(ℕ, ℝ)` with `P = IsReflexiveNorm ℝ` satisfies all hypotheses of
unguarded Theorem 1.5 (including equivalent-norm, linear-isometry, and metric-isometry invariance)
except `¬ FiniteDimensional ℝ E`, yet every norm `ν₂ : VectorNorm ℝ ℝ` is equivalent to
`VectorNorm.ofNormedSpace ℝ ℝ` and reflexive. -/
theorem erratum_theorem1_5_finiteDimE_counterexample :
    let F := lp (fun _ : ℕ ↦ ℝ) ⊤
    let ν₁ := VectorNorm.ofNormedSpace ℝ ℝ
    let ν_F := VectorNorm.ofNormedSpace ℝ F
    @CompleteSpace ℝ ν₁.toNormedAddCommGroup.toUniformSpace ∧
    @CompleteSpace F ν_F.toNormedAddCommGroup.toUniformSpace ∧
    Cardinal.mk ℝ = Cardinal.mk F ∧
    PreservedUnderEquivNorms ℝ (IsReflexiveNorm ℝ) ∧
    PreservedUnderLinearIsometries ℝ (IsReflexiveNorm ℝ) ∧
    PreservedUnderIsometries ℝ (IsReflexiveNorm ℝ) ∧
    IsReflexiveNorm ℝ ℝ ν₁ ∧
    ¬ IsReflexiveNorm ℝ F ν_F ∧
    ∀ ν₂ : VectorNorm ℝ ℝ, NormsEquivalent ν₁ ν₂ ∧ IsReflexiveNorm ℝ ℝ ν₂ := by
  refine ⟨VectorNorm.completeSpace_ofNormedSpace, VectorNorm.completeSpace_ofNormedSpace,
    Cardinal.mk_real.trans (lp.card_top_eq_continuum ℝ).symm,
    isReflexiveNorm_preservedUnderEquivNorms ℝ,
    isReflexiveNorm_preservedUnderLinearIsometries ℝ,
    isReflexiveNorm_preservedUnderIsometries_real,
    real_vectorNorm_reflexive (VectorNorm.ofNormedSpace ℝ ℝ),
    lp_infty_not_reflexive ℝ,
    fun ν₂ ↦ ⟨real_vectorNorm_equiv_std ν₂, real_vectorNorm_reflexive ν₂⟩⟩

/-- **Counterexample to Theorem 1.5 when `F` is finite-dimensional**:
taking `E = ℓ²(ℕ, ℝ)`, `F = ℝ`, and `P X _ _ ν := ¬ ProperSpace (X, ν)`, all hypotheses of
unguarded Theorem 1.5 (including both equivalent-norm and `IsometryEquiv` invariance) hold except
`¬ FiniteDimensional ℝ F`, yet `P E ν₂` holds for every norm `ν₂ : VectorNorm ℝ E`. -/
theorem erratum_theorem1_5_finiteDimF_counterexample :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let ν₁ := VectorNorm.ofNormedSpace ℝ E
    let ν_F := VectorNorm.ofNormedSpace ℝ ℝ
    let P : ∀ (X : Type) [AddCommGroup X] [Module ℝ X], VectorNorm ℝ X → Prop :=
      fun X _ _ ν ↦ ¬ @ProperSpace X ν.toNormedAddCommGroup.toPseudoMetricSpace
    @CompleteSpace E ν₁.toNormedAddCommGroup.toUniformSpace ∧
    @CompleteSpace ℝ ν_F.toNormedAddCommGroup.toUniformSpace ∧
    Cardinal.mk E = Cardinal.mk ℝ ∧
    PreservedUnderEquivNorms ℝ P ∧
    PreservedUnderIsometries ℝ P ∧
    P E ν₁ ∧
    ¬ P ℝ ν_F ∧
    ∀ ν₂ : VectorNorm ℝ E, P E ν₂ := by
  intro E ν₁ ν_F P
  have hP_equiv : PreservedUnderEquivNorms ℝ P := by
    intro X _ _ νa νb heq
    exact not_congr
      ⟨properSpace_of_normsEquivalent heq,
        properSpace_of_normsEquivalent (normsEquivalent_symm heq)⟩
  have hP_isom : PreservedUnderIsometries ℝ P := by
    intro X Y _ _ _ _ ν_X ν_Y ⟨e⟩ hPX hpY
    exact hPX (properSpace_of_isometryEquiv e hpY)
  have hP_all : ∀ ν₂ : VectorNorm ℝ E, P E ν₂ := by
    intro ν₂ hp₂
    apply lp2_not_finiteDimensional
    let _ := ν₂.toNormedAddCommGroup
    let _ := ν₂.toNormedSpace
    exact FiniteDimensional.of_isCompact_closedBall ℝ zero_lt_one
      (isCompact_closedBall (0 : E) 1)
  have hnotP_F : ¬ P ℝ ν_F := by
    intro hpF
    apply hpF
    let _ := ν_F.toNormedAddCommGroup
    let _ := ν_F.toNormedSpace
    exact FiniteDimensional.proper ℝ ℝ
  have : TopologicalSpace.SeparableSpace Lp2Real := lp2_separable
  exact ⟨VectorNorm.completeSpace_ofNormedSpace, VectorNorm.completeSpace_ofNormedSpace,
    (card_eq_continuum_of_separable lp2_not_finiteDimensional).trans Cardinal.mk_real.symm,
    hP_equiv, hP_isom, hP_all ν₁, hnotP_F, hP_all⟩

/-- **Counterexample to Section 3 Corollary (`Ren-Jos-Luc__2025_.tex`, lines 495–497)**: `E = ℝ`
is a reflexive real Banach space of cardinality `𝔠`, yet every norm `ν₂ : VectorNorm ℝ ℝ` is
equivalent to `VectorNorm.ofNormedSpace ℝ ℝ` and reflexive. -/
theorem erratum_corollary3_counterexample :
    let ν₁ := VectorNorm.ofNormedSpace ℝ ℝ
    @CompleteSpace ℝ ν₁.toNormedAddCommGroup.toUniformSpace ∧
    Cardinal.mk ℝ = Cardinal.continuum ∧
    IsReflexiveNorm ℝ ℝ ν₁ ∧
    ∀ ν₂ : VectorNorm ℝ ℝ,
      NormsEquivalent ν₁ ν₂ ∧ IsReflexiveNorm ℝ ℝ ν₂ :=
  ⟨VectorNorm.completeSpace_ofNormedSpace, Cardinal.mk_real,
    real_vectorNorm_reflexive (VectorNorm.ofNormedSpace ℝ ℝ),
    fun ν₂ ↦ ⟨real_vectorNorm_equiv_std ν₂, real_vectorNorm_reflexive ν₂⟩⟩

/-- **Joint Non-Vacuity Witness**: `E = ℓ²(ℕ, ℝ)` and `F = ℓ^∞(ℕ, ℝ)` unconditionally satisfy
all joint hypotheses of `theorem1_3`, `corollary3_1`, `corollary3_3`, `theorem1_4`,
`unitSphere_separable_and_nonSeparable`, `theorem1_5`, `theorem1_5_of_isometries` (with
`P = IsReflexiveNorm ℝ`), and `reflexive_continuum_nonReflexive_norm`. -/
theorem nonvacuous_banach_invariants_lp2 :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let F := lp (fun _ : ℕ ↦ ℝ) ⊤
    let ν₁ := VectorNorm.ofNormedSpace ℝ E
    let ν_F := VectorNorm.ofNormedSpace ℝ F
    Nonempty (InnerProductSpace ℝ E) ∧
    CompleteSpace E ∧
    @CompleteSpace E ν₁.toNormedAddCommGroup.toUniformSpace ∧
    @CompleteSpace F ν_F.toNormedAddCommGroup.toUniformSpace ∧
    @TopologicalSpace.SeparableSpace E
      ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace ∧
    ¬ FiniteDimensional ℝ E ∧
    ¬ FiniteDimensional ℝ F ∧
    Cardinal.mk E = Cardinal.continuum ∧
    Cardinal.mk E = Cardinal.mk F ∧
    PreservedUnderEquivNorms ℝ (IsReflexiveNorm ℝ) ∧
    PreservedUnderLinearIsometries ℝ (IsReflexiveNorm ℝ) ∧
    PreservedUnderIsometries ℝ (IsReflexiveNorm ℝ) ∧
    IsReflexiveNorm ℝ E ν₁ ∧
    ¬ IsReflexiveNorm ℝ F ν_F := by
  have : TopologicalSpace.SeparableSpace Lp2Real := lp2_separable
  exact ⟨⟨inferInstance⟩, inferInstance,
    VectorNorm.completeSpace_ofNormedSpace,
    VectorNorm.completeSpace_ofNormedSpace,
    VectorNorm.separableSpace_ofNormedSpace (𝕜 := ℝ) (E := Lp2Real) (hsep := lp2_separable),
    lp2_not_finiteDimensional,
    lp.not_finiteDimensional_top ℝ,
    card_eq_continuum_of_separable lp2_not_finiteDimensional,
    (card_eq_continuum_of_separable lp2_not_finiteDimensional).trans
      (lp.card_top_eq_continuum ℝ).symm,
    isReflexiveNorm_preservedUnderEquivNorms ℝ,
    isReflexiveNorm_preservedUnderLinearIsometries ℝ,
    isReflexiveNorm_preservedUnderIsometries_real,
    lp2_reflexive,
    lp_infty_not_reflexive ℝ⟩

end Counterexamples

end Papers.arxiv_2508_15686
