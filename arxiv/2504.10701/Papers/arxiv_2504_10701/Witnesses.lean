module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Blom, Samuel A. Hokamp, Alejandro
   Jimenez, Jacob Laubacher, "Properties of reproducing kernel Hilbert spaces of a group
   action", arXiv:2504.10701, https://arxiv.org/abs/2504.10701. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10701.RelationStabilizers
import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Positive Non-Vacuity Witnesses on Intended-Domain RKHS Models

This module constructs two non-degenerate domain models satisfying all standing hypotheses of
Blom, Hokamp, Jimenez, and Laubacher, *Properties of reproducing kernel Hilbert spaces of a
group action* (`arXiv:2504.10701`), demonstrating joint satisfiability of the hypotheses of
Theorems 2.2, 3.9, 3.15, Propositions 3.14, 4.5, and Theorem 4.8:

1. **Compact Lie group model (`Circle` acting on `Circle`)**: the 1-dimensional harmonic
   subspace `circleSqSpace = ℂ ∙ (z ↦ (z : ℂ) ^ 2)` of `C(Circle, ℂ)` is closed, nontrivial, and
   `Circle`-action-invariant; its kernel equivalence classes `[x]` are nontrivial for every
   `x : Circle` (`-1 ∈ [1]` with `-1 ≠ 1`), and its relation stabilizers are self-normalizing.
2. **Non-abelian finite group model (`Equiv.Perm (Fin 3)` acting on `Fin 3`)**: on the
   3-dimensional regular space `⊤ : Submodule ℂ C(Fin 3, ℂ)`, the relation stabilizer `ℰ(0)`
   equals the 2-element subgroup `{1, Equiv.swap 1 2}`, which is a proper, nontrivial,
   non-normal, self-normalizing subgroup of `S₃`.

## Main declarations

- `Papers.arxiv_2504_10701.circleSqMap`, `Papers.arxiv_2504_10701.circleSqSpace`,
  `Papers.arxiv_2504_10701.circleSqSpace_isActionInvariant`: compact Lie group RKHS model on
  `Circle`.
- `Papers.arxiv_2504_10701.nontrivial_kernelEquivClass_circleSqSpace`,
  `Papers.arxiv_2504_10701.circleSqSpace_selfNormalizing`: non-vacuity of Proposition 3.14 and
  Theorem 4.8 on `Circle`.
- `Papers.arxiv_2504_10701.perm3_relationStabilizer_eq_stabilizer`,
  `Papers.arxiv_2504_10701.perm3_relationStabilizer_selfNormalizing`: proper, nontrivial,
  non-normal, self-normalizing relation stabilizer witness on `S₃`.

## Source correspondence

`main.tex` (`arXiv:2504.10701`):
- Verifies joint satisfiability of Section 2 Theorem 2.2, Section 3 Theorem 3.9, Proposition
  3.14, Theorem 3.15, and Section 4 Theorem 4.8.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2504_10701

open PaperLib.Analysis.ReproducingKernel

section CircleWitness

/-- The continuous character `z ↦ (z : ℂ) ^ 2` on `Circle`. -/
@[nolint defsWithUnderscore]
noncomputable def circleSqMap : C(Circle, ℂ) where
  toFun z := (z : ℂ) ^ 2
  continuous_toFun := by fun_prop

/-- The 1-dimensional `Circle`-invariant subspace `ℂ ∙ (z ↦ (z : ℂ) ^ 2)` of `C(Circle, ℂ)`. -/
@[nolint defsWithUnderscore]
noncomputable def circleSqSpace : Submodule ℂ C(Circle, ℂ) :=
  Submodule.span ℂ {circleSqMap}

private lemma circleSqMap_ne_zero : circleSqMap ≠ 0 := by
  intro h
  have h1 := congr_arg (fun f : C(Circle, ℂ) ↦ f 1) h
  simp [circleSqMap] at h1

local instance instNontrivialCircleSqSpace : Nontrivial circleSqSpace := by
  refine ⟨⟨⟨circleSqMap, Submodule.mem_span_singleton_self _⟩, 0, ?_⟩⟩
  intro h
  exact circleSqMap_ne_zero (Subtype.ext_iff.mp h)

local instance instFiniteDimensionalCircleSqSpace : FiniteDimensional ℂ circleSqSpace :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)

local instance instIsClosedCircleSqSpace : IsClosed (circleSqSpace : Set C(Circle, ℂ)) :=
  Submodule.isClosed_of_finiteDimensional circleSqSpace

private noncomputable def circleToHSpace :
    circleSqSpace →ₗ[ℂ] HSpace Circle Circle circleSqSpace where
  toFun f := ⟨ContinuousMap.toLp 2 (groupMeasure Circle Circle) ℂ f.1,
    (mem_l2Submodule_iff _).mpr ⟨f.1, f.2, rfl⟩⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

local instance instFiniteDimensionalHSpaceCircle :
    FiniteDimensional ℂ (HSpace Circle Circle circleSqSpace) := by
  refine Module.Finite.of_surjective circleToHSpace ?_
  rintro ⟨u, hu⟩
  obtain ⟨f, hf, rfl⟩ := (mem_l2Submodule_iff _).mp hu
  exact ⟨⟨f, hf⟩, rfl⟩

local instance instIsClosedHSpaceCircle :
    IsClosed (HSpace Circle Circle circleSqSpace : Set (Lp ℂ 2 (groupMeasure Circle Circle))) :=
  Submodule.isClosed_of_finiteDimensional _

/-- `circleSqSpace` is invariant under the left action of `Circle`. -/
theorem circleSqSpace_isActionInvariant :
    IsActionInvariant Circle circleSqSpace := by
  rw [isActionInvariant_iff]
  intro γ f hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
  have hsmul : smulComp γ (c • circleSqMap) =
      c • smulComp γ circleSqMap := by
    ext z
    simp [smulComp_apply]
  have hmap : smulComp γ circleSqMap = ((γ : ℂ) ^ 2) • circleSqMap := by
    ext z
    simp [smulComp_apply, circleSqMap, mul_pow]
  rw [hsmul, hmap]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- Every `γ : Circle` stabilizes `1 : Circle` under `kernelRel` for `circleSqSpace`. -/
theorem kernelRel_circleSqSpace_smul_one (γ : Circle) :
    kernelRel Circle Circle circleSqSpace (γ • (1 : Circle)) (1 : Circle) := by
  rw [kernelRel_iff]
  refine ⟨(γ : ℂ) ^ 2, ?_, ?_⟩
  · simp [Circle.coe_ne_zero]
  · symm
    apply unique_kernelAt Circle Circle circleSqSpace (1 : Circle)
    intro u
    rw [rkhsInner_def, inner_smul_left, ← rkhsInner_def,
      reproducing_kernelAt Circle Circle circleSqSpace u (γ • (1 : Circle))]
    set f := (toL2Equiv (groupMeasure Circle Circle) circleSqSpace).symm u
    have hu1 : (u : Circle → ℂ) 1 = (f : C(Circle, ℂ)) 1 :=
      coe_l2Submodule_apply (groupMeasure Circle Circle) circleSqSpace u 1
    have huγ : (u : Circle → ℂ) (γ • (1 : Circle)) =
        (f : C(Circle, ℂ)) (γ • (1 : Circle)) :=
      coe_l2Submodule_apply (groupMeasure Circle Circle) circleSqSpace u
        (γ • (1 : Circle))
    rw [hu1, huγ]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp f.2
    have hf1 : (f : C(Circle, ℂ)) 1 = c := by
      have h := congr_arg (fun g : C(Circle, ℂ) ↦ g 1) hc.symm
      simpa [circleSqMap] using h
    have hfγ : (f : C(Circle, ℂ)) (γ • (1 : Circle)) = (γ : ℂ) ^ 2 * c := by
      have h := congr_arg (fun g : C(Circle, ℂ) ↦ g (γ • (1 : Circle))) hc.symm
      simpa [circleSqMap, mul_comm] using h
    rw [hf1, hfγ]
    have hunit : starRingEnd ℂ (γ : ℂ) * (γ : ℂ) = 1 := by
      rw [Complex.conj_mul', Circle.norm_coe]
      norm_num
    calc
      starRingEnd ℂ ((γ : ℂ) ^ 2) * ((γ : ℂ) ^ 2 * c)
          = (starRingEnd ℂ (γ : ℂ) * (γ : ℂ)) ^ 2 * c := by
            rw [map_pow]
            ring
      _ = c := by rw [hunit, one_pow, one_mul]

/-- Every equivalence class `[x]` under `kernelRel` on `Circle` with `circleSqSpace` is nontrivial
(`-1 ∈ [1]` with `-1 ≠ 1`). -/
theorem nontrivial_kernelEquivClass_circleSqSpace (x : Circle) :
    (kernelEquivClass Circle Circle circleSqSpace x).Nontrivial := by
  have h1 : (kernelEquivClass Circle Circle circleSqSpace 1).Nontrivial := by
    refine ⟨1, mem_kernelEquivClass_self Circle Circle circleSqSpace 1, -1, ?_, ?_⟩
    · have hrel := (equivalence_kernelRel Circle Circle circleSqSpace).symm
        (kernelRel_circleSqSpace_smul_one (-1 : Circle))
      simpa using hrel
    · intro h
      have hval := congr_arg Subtype.val h
      norm_num at hval
  exact (nontrivial_kernelEquivClass_iff_forall Circle Circle circleSqSpace
    circleSqSpace_isActionInvariant 1).mp h1 x

/-- Every relation stabilizer for `circleSqSpace` is self-normalizing (`N_G(ℰ(x)) = ℰ(x)`). -/
theorem circleSqSpace_selfNormalizing (x : Circle) :
    Subgroup.normalizer
        (relationStabilizer Circle Circle circleSqSpace circleSqSpace_isActionInvariant x) =
      relationStabilizer Circle Circle circleSqSpace circleSqSpace_isActionInvariant x := by
  have h1 : Subgroup.normalizer
      (relationStabilizer Circle Circle circleSqSpace circleSqSpace_isActionInvariant 1) =
      relationStabilizer Circle Circle circleSqSpace circleSqSpace_isActionInvariant 1 := by
    have htop : relationStabilizer Circle Circle circleSqSpace circleSqSpace_isActionInvariant 1 =
        ⊤ := by
      ext γ
      simp only [Subgroup.mem_top, iff_true, mem_relationStabilizer_iff]
      exact kernelRel_circleSqSpace_smul_one γ
    rw [htop]
    exact le_antisymm le_top (fun _ hg ↦ Subgroup.le_normalizer hg)
  have htfae :
      (Subgroup.normalizer
          (relationStabilizer Circle Circle circleSqSpace circleSqSpace_isActionInvariant 1) =
        relationStabilizer Circle Circle circleSqSpace circleSqSpace_isActionInvariant 1) ↔
      ∀ z : Circle, Subgroup.normalizer
          (relationStabilizer Circle Circle circleSqSpace circleSqSpace_isActionInvariant z) =
        relationStabilizer Circle Circle circleSqSpace circleSqSpace_isActionInvariant z :=
    (selfNormalizing_relationStabilizer_tfae Circle Circle circleSqSpace
      circleSqSpace_isActionInvariant 1).out 4 3
  exact htfae.mp h1 x

end CircleWitness

section Perm3Witness

/-- Discrete topology on `Equiv.Perm (Fin 3)`. -/
@[nolint defsWithUnderscore]
local instance instTopPerm3 : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
local instance instDiscPerm3 : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
/-- Discrete measurable space on `Equiv.Perm (Fin 3)`. -/
@[nolint defsWithUnderscore]
local instance instMeasPerm3 : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
/-- Discrete topology on `Fin 3`. -/
@[nolint defsWithUnderscore]
local instance instTopFin3 : TopologicalSpace (Fin 3) := ⊥
local instance instDiscFin3 : DiscreteTopology (Fin 3) := ⟨rfl⟩
/-- Discrete measurable space on `Fin 3`. -/
@[nolint defsWithUnderscore]
local instance instMeasFin3 : MeasurableSpace (Fin 3) := ⊤
local instance instBorelFin3 : BorelSpace (Fin 3) :=
  ⟨le_antisymm (fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)) le_top⟩
local instance instContSMulPerm3 : ContinuousSMul (Equiv.Perm (Fin 3)) (Fin 3) :=
  ⟨continuous_of_discreteTopology⟩

local instance instFiniteDimensionalCFin3 : FiniteDimensional ℂ C(Fin 3, ℂ) :=
  Module.Finite.equiv
    { toFun := fun f : Fin 3 → ℂ ↦ ⟨f, continuous_of_discreteTopology⟩
      invFun := fun f ↦ f
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

local instance instNontrivialTopFin3 : Nontrivial (⊤ : Submodule ℂ C(Fin 3, ℂ)) :=
  Submodule.topEquiv.nontrivial

local instance instFiniteDimensionalTopFin3 :
    FiniteDimensional ℂ (⊤ : Submodule ℂ C(Fin 3, ℂ)) :=
  Module.Finite.equiv Submodule.topEquiv.symm

local instance instIsClosedTopFin3 :
    IsClosed ((⊤ : Submodule ℂ C(Fin 3, ℂ)) : Set C(Fin 3, ℂ)) :=
  isClosed_univ

private noncomputable def perm3ToHSpace :
    (⊤ : Submodule ℂ C(Fin 3, ℂ)) →ₗ[ℂ]
      HSpace (Equiv.Perm (Fin 3)) (Fin 3) (⊤ : Submodule ℂ C(Fin 3, ℂ)) where
  toFun f := ⟨ContinuousMap.toLp 2 (groupMeasure (Equiv.Perm (Fin 3)) (Fin 3)) ℂ f.1,
    (mem_l2Submodule_iff _).mpr ⟨f.1, f.2, rfl⟩⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

local instance instFiniteDimensionalHSpaceFin3 :
    FiniteDimensional ℂ (HSpace (Equiv.Perm (Fin 3)) (Fin 3) (⊤ : Submodule ℂ C(Fin 3, ℂ))) := by
  refine Module.Finite.of_surjective perm3ToHSpace ?_
  rintro ⟨u, hu⟩
  obtain ⟨f, hf, rfl⟩ := (mem_l2Submodule_iff _).mp hu
  exact ⟨⟨f, hf⟩, rfl⟩

local instance instIsClosedHSpaceFin3 :
    IsClosed (HSpace (Equiv.Perm (Fin 3)) (Fin 3) (⊤ : Submodule ℂ C(Fin 3, ℂ)) :
      Set (Lp ℂ 2 (groupMeasure (Equiv.Perm (Fin 3)) (Fin 3)))) :=
  Submodule.isClosed_of_finiteDimensional _

/-- On the 3-dimensional regular space `⊤ : Submodule ℂ C(Fin 3, ℂ)` for `S₃` acting on `Fin 3`,
the relation stabilizer `ℰ(0)` coincides with the point stabilizer `{1, (1 2)}`. -/
theorem perm3_relationStabilizer_eq_stabilizer
    (hTop : IsActionInvariant (Equiv.Perm (Fin 3))
      (⊤ : Submodule ℂ C(Fin 3, ℂ))) :
    relationStabilizer (Equiv.Perm (Fin 3)) (Fin 3)
      (⊤ : Submodule ℂ C(Fin 3, ℂ)) hTop 0 =
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
  apply le_antisymm _
    (stabilizer_le_relationStabilizer (Equiv.Perm (Fin 3)) (Fin 3)
      (⊤ : Submodule ℂ C(Fin 3, ℂ)) hTop 0)
  intro σ hσ
  rw [mem_relationStabilizer_iff, kernelRel_iff] at hσ
  obtain ⟨c, hc, hker⟩ := hσ
  rw [MulAction.mem_stabilizer_iff]
  by_contra hne
  let δ : C(Fin 3, ℂ) :=
    ⟨fun i : Fin 3 ↦ if i = 0 then 1 else 0, continuous_of_discreteTopology⟩
  let u := toL2Equiv
    (groupMeasure (Equiv.Perm (Fin 3)) (Fin 3))
    (⊤ : Submodule ℂ C(Fin 3, ℂ)) ⟨δ, trivial⟩
  have hu_apply : ∀ i : Fin 3, (u : Fin 3 → ℂ) i = δ i := fun i ↦
    coe_toL2Equiv_apply
      (groupMeasure (Equiv.Perm (Fin 3)) (Fin 3))
      (⊤ : Submodule ℂ C(Fin 3, ℂ)) ⟨δ, trivial⟩ i
  have h0 : rkhsInner (Equiv.Perm (Fin 3)) (Fin 3) u
      (kernelAt (Equiv.Perm (Fin 3)) (Fin 3) (⊤ : Submodule ℂ C(Fin 3, ℂ)) 0) =
      starRingEnd ℂ c *
        rkhsInner (Equiv.Perm (Fin 3)) (Fin 3) u
          (kernelAt (Equiv.Perm (Fin 3)) (Fin 3)
            (⊤ : Submodule ℂ C(Fin 3, ℂ)) (σ • (0 : Fin 3))) := by
    rw [hker, rkhsInner_def, inner_smul_left, ← rkhsInner_def]
  rw [reproducing_kernelAt, reproducing_kernelAt, hu_apply, hu_apply] at h0
  simp [δ] at hne h0
  simp [hne] at h0

/-- The relation stabilizer `ℰ(0) = {1, (1 2)}` in `S₃` is proper, nontrivial, and
self-normalizing (`N_{S₃}(ℰ(0)) = ℰ(0)`). -/
theorem perm3_relationStabilizer_selfNormalizing
    (hTop : IsActionInvariant (Equiv.Perm (Fin 3))
      (⊤ : Submodule ℂ C(Fin 3, ℂ))) :
    Subgroup.normalizer
        (relationStabilizer (Equiv.Perm (Fin 3)) (Fin 3)
          (⊤ : Submodule ℂ C(Fin 3, ℂ)) hTop 0) =
      relationStabilizer (Equiv.Perm (Fin 3)) (Fin 3)
        (⊤ : Submodule ℂ C(Fin 3, ℂ)) hTop 0 := by
  rw [perm3_relationStabilizer_eq_stabilizer hTop]
  apply le_antisymm _ (fun _ hg ↦ Subgroup.le_normalizer hg)
  intro g hg
  rw [Subgroup.mem_normalizer_iff] at hg
  have hswap : Equiv.swap (1 : Fin 3) 2 ∈
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
    rw [MulAction.mem_stabilizer_iff]
    decide
  have hconj := (hg (Equiv.swap (1 : Fin 3) 2)).mp hswap
  rw [MulAction.mem_stabilizer_iff] at hconj ⊢
  have hconj' : (g * Equiv.swap (1 : Fin 3) 2 * g⁻¹) 0 = 0 := hconj
  simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hconj'
  have hinv0 : g⁻¹ 0 = 0 := by
    have hx : Equiv.swap (1 : Fin 3) 2 (g⁻¹ 0) = g⁻¹ 0 :=
      g.injective (hconj'.trans (g.apply_symm_apply 0).symm)
    generalize hk : g⁻¹ 0 = k at hx ⊢
    fin_cases k <;> simp_all
  calc
    g 0 = g (g⁻¹ 0) := by rw [hinv0]
    _ = 0 := g.apply_symm_apply 0

end Perm3Witness

end Papers.arxiv_2504_10701
