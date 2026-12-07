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

public import PaperLib.Analysis.Normed.BanachBasisCardinality
public import Papers.arxiv_2508_15686.NormEquivalenceCore

/-!
# Separability, Non-Equivalent Banach Norms, and Preserved Properties

This module formalizes the Section 1 isometric-embedding discontinuity remark, the cardinality
and Hamel-basis recalls, Theorem 1.4, its corollaries on Hilbert spaces and unit spheres, and
Theorem 1.5 of Isneri, Baca, and Fernandes (*Norms and Non-Equivalence in Infinite-Dimensional
Banach Spaces*, `arXiv:2508.15686`):
- Cardinality of infinite-dimensional separable normed spaces (`card_eq_continuum_of_separable`)
  and of Hamel bases of infinite-dimensional Banach spaces (`continuum_le_card_basis_of_complete`,
  `card_basis_eq_card_of_complete`, `linearEquivOfCardEqOfComplete`), recalled from
  `PaperLib.Analysis.Normed.BanachBasisCardinality`.
- **Section 1 Remark** (`discontinuous_isometric_embedding_of_not_equiv`): if `T : (E, ν₁) → F`
  is a linear isometry into a normed space `F` and `ν₂` is a non-equivalent complete norm on
  `E` (with `(E, ν₁)` also complete), then `T : (E, ν₂) → F` is not continuous.
- **Theorem 1.4** (`Ren-Jos-Luc__2025_.tex:188-190`, `theorem1_4`): every infinite-dimensional
  separable Banach space `(E, ‖·‖₁)` admits a non-equivalent norm `‖·‖₂` making `(E, ‖·‖₂)` a
  non-separable Banach space.
- **Remark 3.5** (`Ren-Jos-Luc__2025_.tex:419-421`, `theorem1_4_operator_discontinuous`): any linear
  bijection `T : E ≃ₗ[𝕜] ℓ^∞` fails to be a homeomorphism when `E` is separable.
- **Corollary 3.6** (`Ren-Jos-Luc__2025_.tex:425-427`,
  `separable_hilbert_nonInner_nonSeparable_norm`): every separable infinite-dimensional Hilbert
  space admits a non-equivalent complete norm that is non-separable and not induced by any inner
  product (violating the parallelogram identity).
- **Corollary 3.7** (`Ren-Jos-Luc__2025_.tex:444-446`, `unitSphere_separable_and_nonSeparable`): an
  infinite-dimensional separable Banach space admits both a norm whose unit sphere is separable
  and a norm whose unit sphere is non-separable.
- **Theorem 1.5** (`Ren-Jos-Luc__2025_.tex:196-198`, `theorem1_5`, `theorem1_5_of_isometries`): if
  `(E, ‖·‖₁)` and `(F, ‖·‖_F)` are infinite-dimensional Banach spaces of the same cardinality
  and `P` is a property preserved under equivalent norms and (linear or metric) isometries with
  `P E ‖·‖₁` and `¬ P F ‖·‖_F`, then there exists a norm `‖·‖₂` on `E` not equivalent to
  `‖·‖₁` such that `(E, ‖·‖₂)` is a Banach space and `¬ P E ‖·‖₂`.

## Main declarations

- `card_eq_continuum_of_separable`, `continuum_le_card_basis_of_complete`,
  `card_basis_eq_card_of_complete`, `linearEquivOfCardEqOfComplete`: cardinality and Hamel
  basis recalls from `PaperLib.Analysis.Normed.BanachBasisCardinality`.
- `discontinuous_isometric_embedding_of_not_equiv`: Section 1 Remark
  (`Ren-Jos-Luc__2025_.tex:182-185`).
- `theorem1_4`: Theorem 1.4 (`Ren-Jos-Luc__2025_.tex:188-190`).
- `theorem1_4_operator_discontinuous`: Remark 3.5 (`Ren-Jos-Luc__2025_.tex:419-421`).
- `separable_hilbert_nonInner_nonSeparable_norm`: Corollary 3.6 (`Ren-Jos-Luc__2025_.tex:425-427`).
- `unitSphere_separable_and_nonSeparable`: Corollary 3.7 (`Ren-Jos-Luc__2025_.tex:444-446`).
- `theorem1_5`, `theorem1_5_of_isometries`: Theorem 1.5 (`Ren-Jos-Luc__2025_.tex:196-198`).

## Formalization Notes

- Corollary 3.7 (`Ren-Jos-Luc__2025_.tex:444-446`) and Theorem 1.5
  (`Ren-Jos-Luc__2025_.tex:196-198`) implicitly assume the Banach spaces under consideration are
  infinite-dimensional; explicit `¬ FiniteDimensional` hypotheses are included here (see
  `README.md ## Formalization Notes` and `Papers/arxiv_2508_15686/ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2508_15686

open scoped Topology NNReal ENNReal

universe u v w

section CardinalityRecalls

/-- Every separable infinite-dimensional normed space over `𝕜` (`ℝ` or `ℂ`) has cardinality `𝔠`. -/
theorem card_eq_continuum_of_separable {𝕜 : Type*} [RCLike 𝕜] {E : Type u}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace.SeparableSpace E]
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    Cardinal.mk E = Cardinal.continuum.{u} :=
  NormedSpace.card_eq_continuum_of_separable hinf

/-- Every Hamel basis of an infinite-dimensional Banach space over `𝕜` (`ℝ` or `ℂ`) has cardinality
at least `𝔠`. -/
theorem continuum_le_card_basis_of_complete {𝕜 : Type*} [RCLike 𝕜] {E : Type u}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional 𝕜 E) {ι : Type v} (b : Module.Basis ι 𝕜 E) :
    Cardinal.continuum.{v} ≤ Cardinal.mk ι :=
  NormedSpace.continuum_le_card_basis_of_complete hinf b

/-- Any Hamel basis of an infinite-dimensional Banach space over `𝕜` (`ℝ` or `ℂ`) has the same
cardinality as the space itself (Halbeisen–Hungerbühler Theorem 3.5). -/
theorem card_basis_eq_card_of_complete {𝕜 : Type w} [RCLike 𝕜] {E : Type u}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional 𝕜 E) {ι : Type v} (b : Module.Basis ι 𝕜 E) :
    Cardinal.lift.{u} (Cardinal.mk ι) = Cardinal.lift.{v} (Cardinal.mk E) :=
  NormedSpace.card_basis_eq_card_of_complete hinf b

/-- Any two infinite-dimensional Banach spaces `E` and `F` over `𝕜` (`ℝ` or `ℂ`) with the same
cardinality admit a linear bijection `E ≃ₗ[𝕜] F`. -/
noncomputable def linearEquivOfCardEqOfComplete {𝕜 : Type*} [RCLike 𝕜]
    {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (hE : ¬ FiniteDimensional 𝕜 E) (hF : ¬ FiniteDimensional 𝕜 F)
    (hcard : Cardinal.lift.{v} (Cardinal.mk E) = Cardinal.lift.{u} (Cardinal.mk F)) :
    E ≃ₗ[𝕜] F :=
  NormedSpace.linearEquivOfCardEqOfComplete hE hF hcard

end CardinalityRecalls

section Theorem14AndCorollaries

private theorem nontrivial_of_not_finiteDimensional {𝕜 : Type*} [DivisionRing 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) : Nontrivial E := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  exact hinf inferInstance

private theorem separableSpace_of_continuous_id {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] (ν₁ ν₂ : VectorNorm 𝕜 E)
    (hsep₁ : @TopologicalSpace.SeparableSpace E
      ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace)
    (hcont : @Continuous E E
      ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace id) :
    @TopologicalSpace.SeparableSpace E
      ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace := by
  obtain ⟨D, hDc, hDd⟩ := @TopologicalSpace.exists_countable_dense E
    ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace hsep₁
  refine @TopologicalSpace.SeparableSpace.mk E
    ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace ⟨D, hDc, ?_⟩
  rw [@Metric.dense_iff E ν₂.toNormedAddCommGroup.toPseudoMetricSpace]
  intro x ε hε
  let B := @Metric.ball E ν₂.toNormedAddCommGroup.toPseudoMetricSpace x ε
  have hopen : @IsOpen E ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace B :=
    @Continuous.isOpen_preimage E E
      ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      id hcont B (@Metric.isOpen_ball E ν₂.toNormedAddCommGroup.toPseudoMetricSpace x ε)
  have hxB : x ∈ B := @Metric.mem_ball_self E ν₂.toNormedAddCommGroup.toPseudoMetricSpace x ε hε
  obtain ⟨d, hdB, hdD⟩ := @Dense.inter_open_nonempty E
    ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace D hDd B hopen ⟨x, hxB⟩
  exact ⟨d, hdB, hdD⟩

/-- **Section 1 Remark** (lines 182–185): If `(E, ν₁)` and `(E, ν₂)` are Banach spaces with
`¬ NormsEquivalent ν₁ ν₂`, and `T : E →ₗ[𝕜] F` is a linear isometry from `(E, ν₁)` into a
normed space `F`, then `T : (E, ν₂) → F` is not continuous. -/
theorem discontinuous_isometric_embedding_of_not_equiv
    {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}
    [AddCommGroup E] [Module 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (ν₁ ν₂ : VectorNorm 𝕜 E)
    (hc₁ : @CompleteSpace E ν₁.toNormedAddCommGroup.toUniformSpace)
    (hc₂ : @CompleteSpace E ν₂.toNormedAddCommGroup.toUniformSpace)
    (hneq : ¬ NormsEquivalent ν₁ ν₂)
    (T : E →ₗ[𝕜] F) (hisom : ∀ u : E, ‖T u‖ = ν₁ u) :
    ¬ @Continuous E F ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace _ T := by
  intro hcont
  obtain ⟨c, hc_pos, hbound⟩ :=
    (@linearMap_continuous_iff_bound 𝕜 _ E F
      ν₂.toNormedAddCommGroup ν₂.toNormedSpace inferInstance inferInstance T).mp hcont
  exact hneq (normsEquivalent_of_le ν₁ ν₂ hc₁ hc₂ hc_pos fun u ↦ (hisom u) ▸ hbound u)

/-- **Theorem 1.4**: For every real or complex separable Banach space
`(E, ‖·‖₁)` of infinite dimension, there exists another norm `‖·‖₂` on `E` such that `(E, ‖·‖₂)`
is a non-separable Banach space and `‖·‖₁ ≁ ‖·‖₂`. -/
theorem theorem1_4 {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]
    (ν₁ : VectorNorm 𝕜 E)
    (hc₁ : @CompleteSpace E ν₁.toNormedAddCommGroup.toUniformSpace)
    (hsep₁ : @TopologicalSpace.SeparableSpace E
      ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace)
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ ν₂ : VectorNorm 𝕜 E,
      @CompleteSpace E ν₂.toNormedAddCommGroup.toUniformSpace ∧
      ¬ @TopologicalSpace.SeparableSpace E
        ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace ∧
      ¬ NormsEquivalent ν₁ ν₂ := by
  have hcardE : Cardinal.mk E = Cardinal.continuum.{v} :=
    @card_eq_continuum_of_separable 𝕜 _ E ν₁.toNormedAddCommGroup ν₁.toNormedSpace hsep₁ hinf
  have hcardL : Cardinal.mk (lp (fun _ : ℕ ↦ 𝕜) ⊤) = Cardinal.continuum.{u} :=
    lp.card_top_eq_continuum 𝕜
  have hcard : Cardinal.lift.{u} (Cardinal.mk E) =
      Cardinal.lift.{v} (Cardinal.mk (lp (fun _ : ℕ ↦ 𝕜) ⊤)) := by
    rw [hcardE, hcardL, Cardinal.lift_continuum, Cardinal.lift_continuum]
  let T : E ≃ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ⊤ :=
    @linearEquivOfCardEqOfComplete 𝕜 _ E (lp (fun _ : ℕ ↦ 𝕜) ⊤)
      ν₁.toNormedAddCommGroup ν₁.toNormedSpace hc₁ inferInstance inferInstance inferInstance
      hinf (lp.not_finiteDimensional_top 𝕜) hcard
  refine ⟨VectorNorm.induced T, lemma3_1_c T, lemma3_1_d (lp.not_separableSpace_top 𝕜) T, ?_⟩
  intro heq
  obtain ⟨hcont12, _⟩ := (normsEquivalent_iff_continuous_id ν₁ (VectorNorm.induced T)).mp heq
  exact lemma3_1_d (lp.not_separableSpace_top 𝕜) T
    (separableSpace_of_continuous_id ν₁ (VectorNorm.induced T) hsep₁ hcont12)

/-- **Section 3 Remark** (p. 8): For any linear bijection `T : E ≃ₗ[𝕜] ℓ^∞` on a separable
normed space `(E, ‖·‖₁)`, either `T` or `T⁻¹` fails to be continuous. -/
theorem theorem1_4_operator_discontinuous {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] (ν₁ : VectorNorm 𝕜 E)
    (hsep₁ : @TopologicalSpace.SeparableSpace E
      ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace)
    (T : E ≃ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ⊤) :
    ¬ @Continuous E (lp (fun _ : ℕ ↦ 𝕜) ⊤)
      ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace _ T ∨
    ¬ @Continuous (lp (fun _ : ℕ ↦ 𝕜) ⊤) E
      _ ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace T.symm := by
  rw [← lemma3_1_g ν₁ T]
  intro heq
  obtain ⟨hcont12, _⟩ := (normsEquivalent_iff_continuous_id ν₁ (VectorNorm.induced T)).mp heq
  exact lemma3_1_d (lp.not_separableSpace_top 𝕜) T
    (separableSpace_of_continuous_id ν₁ (VectorNorm.induced T) hsep₁ hcont12)

/-- **Corollary 3.6** (`Ren-Jos-Luc__2025_.tex:425-427`): For every separable infinite-dimensional
Hilbert space `(E, ‖·‖₁)`, there exists another norm `‖·‖₂` on `E` that is not induced by any
inner product (in particular violating the parallelogram identity) such that `(E, ‖·‖₂)` is a
non-separable Banach space and `‖·‖₁ ≁ ‖·‖₂`. -/
theorem separable_hilbert_nonInner_nonSeparable_norm {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ ν₂ : VectorNorm 𝕜 E,
      (∀ _ : @InnerProductSpace 𝕜 E _
        ν₂.toNormedAddCommGroup.toSeminormedAddCommGroup, False) ∧
      (∃ u v : E, ν₂ (u + v) ^ 2 + ν₂ (u - v) ^ 2 ≠ 2 * (ν₂ u ^ 2 + ν₂ v ^ 2)) ∧
      @CompleteSpace E ν₂.toNormedAddCommGroup.toUniformSpace ∧
      ¬ @TopologicalSpace.SeparableSpace E
        ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace ∧
      ¬ NormsEquivalent (VectorNorm.ofNormedSpace 𝕜 E) ν₂ := by
  have hcardE : Cardinal.mk E = Cardinal.continuum.{v} := card_eq_continuum_of_separable hinf
  have hcardL : Cardinal.mk (lp (fun _ : ℕ ↦ 𝕜) ⊤) = Cardinal.continuum.{u} :=
    lp.card_top_eq_continuum 𝕜
  have hcard : Cardinal.lift.{u} (Cardinal.mk E) =
      Cardinal.lift.{v} (Cardinal.mk (lp (fun _ : ℕ ↦ 𝕜) ⊤)) := by
    rw [hcardE, hcardL, Cardinal.lift_continuum, Cardinal.lift_continuum]
  let T : E ≃ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ⊤ :=
    linearEquivOfCardEqOfComplete hinf (lp.not_finiteDimensional_top 𝕜) hcard
  let ν₂ : VectorNorm 𝕜 E := VectorNorm.induced T
  let e₀ : lp (fun _ : ℕ ↦ 𝕜) ⊤ := lp.single (⊤ : ℝ≥0∞) (0 : ℕ) (1 : 𝕜)
  let e₁ : lp (fun _ : ℕ ↦ 𝕜) ⊤ := lp.single (⊤ : ℝ≥0∞) (1 : ℕ) (1 : 𝕜)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, lp.norm_single]
  have he_add : ‖e₀ + e₁‖ = 1 := by
    apply le_antisymm
    · rw [lp.norm_eq_ciSup]
      refine ciSup_le fun n ↦ ?_
      rcases n with _ | _ | n <;> simp [e₀, e₁, lp.single_apply]
    · have hle := lp.norm_apply_le_norm (p := (⊤ : ℝ≥0∞)) ENNReal.top_ne_zero (e₀ + e₁) 0
      simpa [e₀, e₁, lp.single_apply] using hle
  have he_sub : ‖e₀ - e₁‖ = 1 := by
    apply le_antisymm
    · rw [lp.norm_eq_ciSup]
      refine ciSup_le fun n ↦ ?_
      rcases n with _ | _ | n <;> simp [e₀, e₁, lp.single_apply]
    · have hle := lp.norm_apply_le_norm (p := (⊤ : ℝ≥0∞)) ENNReal.top_ne_zero (e₀ - e₁) 0
      simpa [e₀, e₁, lp.single_apply] using hle
  have hpara : ∃ u v : E, ν₂ (u + v) ^ 2 + ν₂ (u - v) ^ 2 ≠ 2 * (ν₂ u ^ 2 + ν₂ v ^ 2) := by
    refine ⟨T.symm e₀, T.symm e₁, ?_⟩
    simp only [ν₂, VectorNorm.induced_apply, map_add, map_sub, T.apply_symm_apply,
      he_add, he_sub, he₀, he₁]
    norm_num
  have hno_inner :
      ∀ _ : @InnerProductSpace 𝕜 E _
        ν₂.toNormedAddCommGroup.toSeminormedAddCommGroup, False := by
    intro inst
    obtain ⟨u, v, huv⟩ := hpara
    have hlaw := @parallelogram_law_with_norm 𝕜 E _
      ν₂.toNormedAddCommGroup.toSeminormedAddCommGroup inst u v
    exact huv hlaw
  refine ⟨ν₂, hno_inner, hpara, lemma3_1_c T, lemma3_1_d (lp.not_separableSpace_top 𝕜) T, ?_⟩
  intro heq
  obtain ⟨hcont12, _⟩ := (normsEquivalent_iff_continuous_id
    (VectorNorm.ofNormedSpace 𝕜 E) ν₂).mp heq
  exact lemma3_1_d (lp.not_separableSpace_top 𝕜) T
    (separableSpace_of_continuous_id (VectorNorm.ofNormedSpace 𝕜 E) ν₂
      VectorNorm.separableSpace_ofNormedSpace hcont12)

private noncomputable def unitVec {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (ν : VectorNorm 𝕜 E) {x : E} (hx : x ≠ 0) : {u : E | ν u = 1} :=
  ⟨((ν x : 𝕜)⁻¹) • x, by
    have hpos : 0 < ν x :=
      lt_of_le_of_ne (ν.nonneg x) (fun h ↦ hx (ν.eq_zero_of_map_eq_zero' x h.symm))
    change ν (((ν x : 𝕜)⁻¹) • x) = 1
    rw [ν.map_smul', norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩

/-- **Corollary 3.7** (`Ren-Jos-Luc__2025_.tex:444-446`): Let `(E, ‖·‖₁)` be an
infinite-dimensional separable Banach space. Among the norms on `E`, there exist norms whose unit
spheres are separable and non-separable, respectively. -/
theorem unitSphere_separable_and_nonSeparable {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] (ν₁ : VectorNorm 𝕜 E)
    (hc₁ : @CompleteSpace E ν₁.toNormedAddCommGroup.toUniformSpace)
    (hsep₁ : @TopologicalSpace.SeparableSpace E
      ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace)
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ ν₁' ν₂' : VectorNorm 𝕜 E,
      @TopologicalSpace.SeparableSpace {x : E | ν₁' x = 1}
        (@instTopologicalSpaceSubtype E (fun x ↦ ν₁' x = 1)
          ν₁'.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace) ∧
      ¬ @TopologicalSpace.SeparableSpace {x : E | ν₂' x = 1}
        (@instTopologicalSpaceSubtype E (fun x ↦ ν₂' x = 1)
          ν₂'.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace) := by
  obtain ⟨ν₂, _, hnonsep₂, _⟩ := theorem1_4 ν₁ hc₁ hsep₁ hinf
  have hnt : Nontrivial E := nontrivial_of_not_finiteDimensional hinf
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨ν₁, ν₂, ?_, ?_⟩
  · classical
    let _ := ν₁.toNormedAddCommGroup
    let _ := ν₁.toNormedSpace
    let S₁ := {x : E | ν₁ x = 1}
    obtain ⟨D, hD_count, hD_dense⟩ := @TopologicalSpace.exists_countable_dense E
      ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace hsep₁
    have hcountD : Countable D := hD_count.to_subtype
    let pick : D × ℕ → S₁ := fun p ↦
      if h : ∃ y : S₁, ν₁ (y.1 - p.1.1) < 1 / ((p.2 + 1 : ℕ) : ℝ) then
        Classical.choose h
      else unitVec ν₁ hv
    refine @TopologicalSpace.SeparableSpace.mk S₁
      (@instTopologicalSpaceSubtype E (fun x ↦ ν₁ x = 1)
        ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace)
      ⟨Set.range pick, Set.countable_range pick, ?_⟩
    rw [Metric.dense_iff]
    intro y ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; exact Nat.cast_add_one_pos n
    have hinv_lt : 1 / ((n + 1 : ℕ) : ℝ) < ε / 2 := by
      have hn' : 2 / ε < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [div_lt_div_iff₀ hn_pos zero_lt_two]
      have h2 : 2 < ε * ((n + 1 : ℕ) : ℝ) := by
        calc (2 : ℝ) = ε * (2 / ε) := (mul_div_cancel₀ 2 hε.ne').symm
          _ < ε * ((n + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_left hn' hε
      linarith
    obtain ⟨d, hdy, hdD⟩ := Metric.dense_iff.mp hD_dense y.1 (1 / ((n + 1 : ℕ) : ℝ))
      (one_div_pos.mpr hn_pos)
    have hdy' : ν₁ (d - y.1) < 1 / ((n + 1 : ℕ) : ℝ) := hdy
    have hyd : ν₁ (y.1 - d) < 1 / ((n + 1 : ℕ) : ℝ) := by
      have hsub : y.1 - d = -(d - y.1) := (neg_sub d y.1).symm
      rw [hsub, ν₁.neg']; exact hdy'
    have hex : ∃ z : S₁, ν₁ (z.1 - d) < 1 / ((n + 1 : ℕ) : ℝ) := ⟨y, hyd⟩
    let z : S₁ := pick (⟨d, hdD⟩, n)
    have hz_eq : z = Classical.choose hex := dite_eq_left_of_eq_true (eq_true hex)
    have hzd : ν₁ (z.1 - d) < 1 / ((n + 1 : ℕ) : ℝ) := hz_eq ▸ Classical.choose_spec hex
    refine ⟨z, ?_, ⟨(⟨d, hdD⟩, n), rfl⟩⟩
    rw [Metric.mem_ball]; change ν₁ (z.1 - y.1) < ε
    have htri : ν₁ (z.1 - y.1) ≤ ν₁ (z.1 - d) + ν₁ (d - y.1) := by
      have hsub : z.1 - y.1 = (z.1 - d) + (d - y.1) := by abel
      rw [hsub]; exact ν₁.add_le' _ _
    linarith
  · intro hsepS₂
    apply hnonsep₂
    let _ := ν₂.toNormedAddCommGroup
    let _ := ν₂.toNormedSpace
    let S₂ := {x : E | ν₂ x = 1}
    obtain ⟨A, hA_count, hA_dense⟩ := @TopologicalSpace.exists_countable_dense S₂
      (@instTopologicalSpaceSubtype E (fun x ↦ ν₂ x = 1)
        ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace) hsepS₂
    have hcountA : Countable A := hA_count.to_subtype
    refine ⟨⟨Set.range (fun p : ℚ × A ↦ ((p.1 : ℝ) : 𝕜) • (p.2.1 : E)),
      Set.countable_range _, ?_⟩⟩
    rw [Metric.dense_iff]
    intro x ε hε
    by_cases hx0 : x = 0
    · obtain ⟨a, _, haA⟩ := Metric.dense_iff.mp hA_dense (unitVec ν₂ hv) 1 zero_lt_one
      refine ⟨((0 : ℝ) : 𝕜) • (a : E), ?_, ⟨(0, ⟨a, haA⟩), by simp⟩⟩
      rw [hx0, RCLike.ofReal_zero, zero_smul, Metric.mem_ball, dist_self]; exact hε
    · let r : ℝ := ν₂ x
      have hr : 0 < r := norm_pos_iff.mpr hx0
      let u : S₂ := unitVec ν₂ hx0
      obtain ⟨a, hau, haA⟩ := Metric.dense_iff.mp hA_dense u (ε / (2 * r)) (by positivity)
      obtain ⟨q, hqr⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast r (ε / 2) (by positivity)
      let y : E := ((q : ℝ) : 𝕜) • (a : E)
      refine ⟨y, ?_, ⟨(q, ⟨a, haA⟩), rfl⟩⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hdecomp : y - x =
          (((q : ℝ) - r : ℝ) : 𝕜) • (a : E) + (r : 𝕜) • ((a : E) - (u : E)) := by
        have hru : (r : 𝕜) • (u : E) = x := by
          dsimp only [u, unitVec, r]
          rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hr.ne'), one_smul]
        rw [RCLike.ofReal_sub, sub_smul, smul_sub, hru]; abel
      have htri : ν₂ (y - x) ≤ |(q : ℝ) - r| * ν₂ (a : E) + r * ν₂ ((a : E) - (u : E)) := by
        calc ν₂ (y - x)
          _ ≤ ν₂ ((((q : ℝ) - r : ℝ) : 𝕜) • (a : E)) + ν₂ ((r : 𝕜) • ((a : E) - (u : E))) := by
            rw [hdecomp]; exact ν₂.add_le' _ _
          _ = |(q : ℝ) - r| * ν₂ (a : E) + r * ν₂ ((a : E) - (u : E)) := by
            rw [ν₂.map_smul', ν₂.map_smul', RCLike.norm_ofReal, RCLike.norm_ofReal,
              abs_of_pos hr]
      have h1 : |(q : ℝ) - r| * ν₂ (a : E) < ε / 2 := by
        rw [a.2, mul_one, ← Real.dist_eq, dist_comm]; exact hqr
      have h2 : r * ν₂ ((a : E) - (u : E)) < ε / 2 := by
        have hau' : ν₂ ((a : E) - (u : E)) < ε / (2 * r) := hau
        calc r * ν₂ ((a : E) - (u : E))
          _ < r * (ε / (2 * r)) := mul_lt_mul_of_pos_left hau' hr
          _ = ε / 2 := by field_simp [hr.ne']
      change ν₂ (y - x) < ε; linarith

end Theorem14AndCorollaries

section Theorem15

/-- **Theorem 1.5** (`Ren-Jos-Luc__2025_.tex:196-198`): Let `(E, ‖·‖₁)` and `(F, ‖·‖_F)` be
infinite-dimensional Banach spaces of the same cardinality, and let `P` be a property preserved
under equivalent norms and bijective linear isometries. If `(E, ‖·‖₁)` satisfies `P` and
`(F, ‖·‖_F)` does not satisfy `P`, then there exists a norm `‖·‖₂` on `E` making `(E, ‖·‖₂)` a
Banach space such that `‖·‖₁ ≁ ‖·‖₂` and `(E, ‖·‖₂)` does not satisfy `P`. -/
theorem theorem1_5 {𝕜 : Type*} [RCLike 𝕜] {E F : Type u}
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (ν₁ : VectorNorm 𝕜 E) (ν_F : VectorNorm 𝕜 F)
    (hcE : @CompleteSpace E ν₁.toNormedAddCommGroup.toUniformSpace)
    (hcF : @CompleteSpace F ν_F.toNormedAddCommGroup.toUniformSpace)
    (hinfE : ¬ FiniteDimensional 𝕜 E)
    (hinfF : ¬ FiniteDimensional 𝕜 F)
    (hcard : Cardinal.mk E = Cardinal.mk F)
    (P : ∀ (X : Type u) [AddCommGroup X] [Module 𝕜 X], VectorNorm 𝕜 X → Prop)
    (hP_equiv : PreservedUnderEquivNorms 𝕜 P)
    (hP_isom : PreservedUnderLinearIsometries 𝕜 P)
    (hPE : P E ν₁) (hPF : ¬ P F ν_F) :
    ∃ ν₂ : VectorNorm 𝕜 E,
      @CompleteSpace E ν₂.toNormedAddCommGroup.toUniformSpace ∧
      ¬ NormsEquivalent ν₁ ν₂ ∧
      ¬ P E ν₂ := by
  have hcard' : Cardinal.lift.{u} (Cardinal.mk E) = Cardinal.lift.{u} (Cardinal.mk F) := by
    rw [hcard]
  let T : E ≃ₗ[𝕜] F :=
    @linearEquivOfCardEqOfComplete 𝕜 _ E F
      ν₁.toNormedAddCommGroup ν₁.toNormedSpace hcE
      ν_F.toNormedAddCommGroup ν_F.toNormedSpace hcF
      hinfE hinfF hcard'
  let ν₂ : VectorNorm 𝕜 E :=
    @VectorNorm.induced 𝕜 _ E _ _ F ν_F.toNormedAddCommGroup ν_F.toNormedSpace T
  have hc₂ : @CompleteSpace E ν₂.toNormedAddCommGroup.toUniformSpace :=
    @lemma3_1_c 𝕜 _ E _ _ F ν_F.toNormedAddCommGroup ν_F.toNormedSpace hcF T
  have hnotP₂ : ¬ P E ν₂ := by
    intro hP₂
    exact hPF (hP_isom E F ν₂ ν_F T (fun _ ↦ rfl) hP₂)
  refine ⟨ν₂, hc₂, ?_, hnotP₂⟩
  intro heq
  exact hnotP₂ ((hP_equiv E ν₁ ν₂ heq).mp hPE)

/-- Version of **Theorem 1.5** for properties `P` preserved under
surjective metric isometries `IsometryEquiv`. -/
theorem theorem1_5_of_isometries {𝕜 : Type*} [RCLike 𝕜] {E F : Type u}
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (ν₁ : VectorNorm 𝕜 E) (ν_F : VectorNorm 𝕜 F)
    (hcE : @CompleteSpace E ν₁.toNormedAddCommGroup.toUniformSpace)
    (hcF : @CompleteSpace F ν_F.toNormedAddCommGroup.toUniformSpace)
    (hinfE : ¬ FiniteDimensional 𝕜 E)
    (hinfF : ¬ FiniteDimensional 𝕜 F)
    (hcard : Cardinal.mk E = Cardinal.mk F)
    (P : ∀ (X : Type u) [AddCommGroup X] [Module 𝕜 X], VectorNorm 𝕜 X → Prop)
    (hP_equiv : PreservedUnderEquivNorms 𝕜 P)
    (hP_isom : PreservedUnderIsometries 𝕜 P)
    (hPE : P E ν₁) (hPF : ¬ P F ν_F) :
    ∃ ν₂ : VectorNorm 𝕜 E,
      @CompleteSpace E ν₂.toNormedAddCommGroup.toUniformSpace ∧
      ¬ NormsEquivalent ν₁ ν₂ ∧
      ¬ P E ν₂ :=
  theorem1_5 ν₁ ν_F hcE hcF hinfE hinfF hcard P hP_equiv
    (PreservedUnderIsometries.toLinear hP_isom) hPE hPF

end Theorem15

end Papers.arxiv_2508_15686
