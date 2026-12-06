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

public import Papers.arxiv_2504_10701.Witnesses
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Counterexamples for Compiled Errata in `arXiv:2504.10701`

This module constructs compiling counterexamples on genuine intended-domain RKHS models under
all standing assumptions of Blom, Hokamp, Jimenez, and Laubacher, *Properties of reproducing
kernel Hilbert spaces of a group action* (`arXiv:2504.10701`), documenting the three statements
logged in `README.md#formalization-notes`:

1. **Lemma 3.13 (`main.tex:379-386`)**: for `G = Equiv.Perm (Fin 3)` acting
   on `X = Fin 3` with `H = ⊤ : Submodule ℂ C(Fin 3, ℂ)`, `ℰ(0) = {1, (1 2)}` is nontrivial
   (`|ℰ(0)| = 2 > 1`), yet `[0] = {0}` has cardinality `1` (`¬ [0].Nontrivial`), refuting
   `|ℰ(x)| > 1 → |[x]| > 1` when the action is not free.
2. **Theorem 4.8 (`main.tex:581-595`)**: for `G = DihedralGroup 4` acting on
   `X = DihedralGroup 4` and the 4-dimensional subspace `dihedral4ReflectionSubspace` of
   functions invariant under right multiplication by `sr 0`, at `x = 1` and `y = r 1`, we have
   `ℰ(1) = {1, sr 0} ≠ {1, sr 2} = ℰ(r 1)`, so `(ℰ(1) = ℰ(r 1) → 1 ~ r 1)` holds vacuously,
   whereas `r 2 ∈ N_G(ℰ(1)) \ ℰ(1)` so `ℰ(1)` is not self-normalizing.
3. **Section 2 Theorem 2.3 addendum (`main.tex:153-155`)**: on `ℂ`, `x = 1` and `y = 0` satisfy
   `‖⟪y, x⟫_ℂ‖ = ‖x‖ * ‖y‖` while `x ≠ c • y` for every `c : ℂ`.

## Main declarations

- `Papers.arxiv_2504_10701.lemclass_converse_counterexample`: counterexample to the converse
  of Lemma 3.13 for non-free actions.
- `Papers.arxiv_2504_10701.dihedral4ReflectionSubspace`,
  `Papers.arxiv_2504_10701.dihedral4ReflectionSubspace_isActionInvariant`,
  `Papers.arxiv_2504_10701.tfaecon_unquantified_counterexample`: counterexample to the
  unquantified statement `(a) → (c)` of Theorem 4.8.
- `Papers.arxiv_2504_10701.cauchy_schwarz_eq_zero_vector_counterexample`: counterexample to
  the unguarded equality clause of Theorem 2.3 (`main.tex:153-155`).

## Source correspondence

`main.tex` (`arXiv:2504.10701`):
- Section 2 Theorem 2.3 (`main.tex:153-155`): `cauchy_schwarz_eq_zero_vector_counterexample`.
- Section 3 Lemma 3.13 (`main.tex:379-386`):
  `lemclass_converse_counterexample`.
- Section 4 Theorem 4.8 (`main.tex:581-595`):
  `tfaecon_unquantified_counterexample`.
-/

public section

open scoped InnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2504_10701

open PaperLib.Analysis.ReproducingKernel

section CauchySchwarzCounterexample

/-- Section 2 Theorem 2.3 (`main.tex:153-155`) counterexample when `y = 0`:
`x = (1 : ℂ)` and `y = (0 : ℂ)` satisfy `‖⟪y, x⟫_ℂ‖ = ‖x‖ * ‖y‖` with `¬ ∃ c : ℂ, x = c • y`. -/
theorem cauchy_schwarz_eq_zero_vector_counterexample :
    ∃ x y : ℂ, ‖⟪y, x⟫_ℂ‖ = ‖x‖ * ‖y‖ ∧ ¬ ∃ c : ℂ, x = c • y := by
  refine ⟨1, 0, by simp, ?_⟩
  rintro ⟨c, hc⟩
  simp at hc

end CauchySchwarzCounterexample

section LemclassCounterexample

/-- Discrete topology on `Equiv.Perm (Fin 3)`. -/
@[nolint defsWithUnderscore]
local instance instTopPerm3Err : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
local instance instDiscPerm3Err : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
/-- Discrete measurable space on `Equiv.Perm (Fin 3)`. -/
@[nolint defsWithUnderscore]
local instance instMeasPerm3Err : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
/-- Discrete topology on `Fin 3`. -/
@[nolint defsWithUnderscore]
local instance instTopFin3Err : TopologicalSpace (Fin 3) := ⊥
local instance instDiscFin3Err : DiscreteTopology (Fin 3) := ⟨rfl⟩
/-- Discrete measurable space on `Fin 3`. -/
@[nolint defsWithUnderscore]
local instance instMeasFin3Err : MeasurableSpace (Fin 3) := ⊤
local instance instBorelFin3Err : BorelSpace (Fin 3) :=
  ⟨le_antisymm (fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)) le_top⟩
local instance instContSMulPerm3Err : ContinuousSMul (Equiv.Perm (Fin 3)) (Fin 3) :=
  ⟨continuous_of_discreteTopology⟩

local instance instFiniteDimensionalCFin3Err : FiniteDimensional ℂ C(Fin 3, ℂ) :=
  Module.Finite.equiv
    { toFun := fun f : Fin 3 → ℂ ↦ ⟨f, continuous_of_discreteTopology⟩
      invFun := fun f ↦ f
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

local instance instNontrivialTopFin3Err : Nontrivial (⊤ : Submodule ℂ C(Fin 3, ℂ)) :=
  Submodule.topEquiv.nontrivial

local instance instFiniteDimensionalTopFin3Err :
    FiniteDimensional ℂ (⊤ : Submodule ℂ C(Fin 3, ℂ)) :=
  Module.Finite.equiv Submodule.topEquiv.symm

local instance instIsClosedTopFin3Err :
    IsClosed ((⊤ : Submodule ℂ C(Fin 3, ℂ)) : Set C(Fin 3, ℂ)) :=
  isClosed_univ

private noncomputable def perm3ToHSpaceErr :
    (⊤ : Submodule ℂ C(Fin 3, ℂ)) →ₗ[ℂ]
      HSpace (Equiv.Perm (Fin 3)) (Fin 3) (⊤ : Submodule ℂ C(Fin 3, ℂ)) where
  toFun f := ⟨ContinuousMap.toLp 2 (groupMeasure (Equiv.Perm (Fin 3)) (Fin 3)) ℂ f.1,
    (mem_l2Submodule_iff _).mpr ⟨f.1, f.2, rfl⟩⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

local instance instFiniteDimensionalHSpaceFin3Err :
    FiniteDimensional ℂ (HSpace (Equiv.Perm (Fin 3)) (Fin 3) (⊤ : Submodule ℂ C(Fin 3, ℂ))) := by
  refine Module.Finite.of_surjective perm3ToHSpaceErr ?_
  rintro ⟨u, hu⟩
  obtain ⟨f, hf, rfl⟩ := (mem_l2Submodule_iff _).mp hu
  exact ⟨⟨f, hf⟩, rfl⟩

local instance instIsClosedHSpaceFin3Err :
    IsClosed (HSpace (Equiv.Perm (Fin 3)) (Fin 3) (⊤ : Submodule ℂ C(Fin 3, ℂ)) :
      Set (Lp ℂ 2 (groupMeasure (Equiv.Perm (Fin 3)) (Fin 3)))) :=
  Submodule.isClosed_of_finiteDimensional _

/-- Counterexample to the converse of Lemma 3.13 (`main.tex:379-386`):
for `S₃` acting on `Fin 3` with `H = ⊤`, `ℰ(0)` is nontrivial (`|ℰ(0)| = 2 > 1`), while
`[0] = {0}` is trivial (`¬ [0].Nontrivial`). -/
theorem lemclass_converse_counterexample
    (hTop : IsActionInvariant (Equiv.Perm (Fin 3))
      (⊤ : Submodule ℂ C(Fin 3, ℂ))) :
    Nontrivial (relationStabilizer (Equiv.Perm (Fin 3)) (Fin 3)
      (⊤ : Submodule ℂ C(Fin 3, ℂ)) hTop 0) ∧
    ¬ (kernelEquivClass (Equiv.Perm (Fin 3)) (Fin 3)
      (⊤ : Submodule ℂ C(Fin 3, ℂ)) 0).Nontrivial := by
  constructor
  · rw [perm3_relationStabilizer_eq_stabilizer hTop]
    refine ⟨⟨⟨Equiv.swap 1 2, by rw [MulAction.mem_stabilizer_iff]; decide⟩, 1, ?_⟩⟩
    intro h
    have hval : Equiv.swap (1 : Fin 3) 2 = 1 := Subtype.ext_iff.mp h
    exact absurd (congr_arg (fun σ : Equiv.Perm (Fin 3) ↦ σ 1) hval) (by decide)
  · rw [nontrivial_kernelEquivClass_iff_stabilizer_lt (Equiv.Perm (Fin 3)) (Fin 3)
        (⊤ : Submodule ℂ C(Fin 3, ℂ)) hTop,
      perm3_relationStabilizer_eq_stabilizer hTop]
    exact lt_irrefl _

end LemclassCounterexample

section TfaeconCounterexample

/-- Discrete topology on `DihedralGroup 4`. -/
@[nolint defsWithUnderscore]
local instance instTopDihedral4 : TopologicalSpace (DihedralGroup 4) := ⊥
local instance instDiscDihedral4 : DiscreteTopology (DihedralGroup 4) := ⟨rfl⟩
/-- Discrete measurable space on `DihedralGroup 4`. -/
@[nolint defsWithUnderscore]
local instance instMeasDihedral4 : MeasurableSpace (DihedralGroup 4) := ⊤
local instance instBorelDihedral4 : BorelSpace (DihedralGroup 4) :=
  ⟨le_antisymm (fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)) le_top⟩
local instance instContSMulDihedral4 : ContinuousSMul (DihedralGroup 4) (DihedralGroup 4) :=
  ⟨continuous_of_discreteTopology⟩

local instance instFiniteDimensionalCDihedral4 :
    FiniteDimensional ℂ C(DihedralGroup 4, ℂ) :=
  Module.Finite.equiv
    { toFun := fun f : DihedralGroup 4 → ℂ ↦ ⟨f, continuous_of_discreteTopology⟩
      invFun := fun f ↦ f
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The 4-dimensional subspace of `C(DihedralGroup 4, ℂ)` consisting of functions invariant
under right multiplication by the reflection `DihedralGroup.sr 0`. -/
@[nolint defsWithUnderscore]
def dihedral4ReflectionSubspace : Submodule ℂ C(DihedralGroup 4, ℂ) where
  carrier := {f : C(DihedralGroup 4, ℂ) | ∀ g : DihedralGroup 4, f (g * DihedralGroup.sr 0) = f g}
  zero_mem' g := by simp
  add_mem' {f₁ f₂} hf₁ hf₂ g := by simp [hf₁ g, hf₂ g]
  smul_mem' c {f} hf g := by simp [hf g]

local instance instNontrivialDihedral4Subspace :
    Nontrivial dihedral4ReflectionSubspace := by
  let oneFn : C(DihedralGroup 4, ℂ) := ⟨fun _ ↦ 1, continuous_const⟩
  have hone : oneFn ∈ dihedral4ReflectionSubspace := fun _ ↦ rfl
  refine ⟨⟨⟨oneFn, hone⟩, 0, ?_⟩⟩
  intro h
  have hval : oneFn = 0 := Subtype.ext_iff.mp h
  have h0 := congr_arg (fun f : C(DihedralGroup 4, ℂ) ↦ f 1) hval
  simp [oneFn] at h0

local instance instFiniteDimensionalDihedral4Subspace :
    FiniteDimensional ℂ dihedral4ReflectionSubspace :=
  Submodule.finiteDimensional_of_le (le_top : dihedral4ReflectionSubspace ≤ ⊤)

local instance instIsClosedDihedral4Subspace :
    IsClosed (dihedral4ReflectionSubspace : Set C(DihedralGroup 4, ℂ)) :=
  Submodule.isClosed_of_finiteDimensional _

private noncomputable def dihedral4ToHSpace :
    dihedral4ReflectionSubspace →ₗ[ℂ]
      HSpace (DihedralGroup 4) (DihedralGroup 4) dihedral4ReflectionSubspace where
  toFun f := ⟨ContinuousMap.toLp 2 (groupMeasure (DihedralGroup 4) (DihedralGroup 4)) ℂ f.1,
    (mem_l2Submodule_iff _).mpr ⟨f.1, f.2, rfl⟩⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

local instance instFiniteDimensionalHSpaceDihedral4 :
    FiniteDimensional ℂ
      (HSpace (DihedralGroup 4) (DihedralGroup 4) dihedral4ReflectionSubspace) := by
  refine Module.Finite.of_surjective dihedral4ToHSpace ?_
  rintro ⟨u, hu⟩
  obtain ⟨f, hf, rfl⟩ := (mem_l2Submodule_iff _).mp hu
  exact ⟨⟨f, hf⟩, rfl⟩

local instance instIsClosedHSpaceDihedral4 :
    IsClosed (HSpace (DihedralGroup 4) (DihedralGroup 4) dihedral4ReflectionSubspace :
      Set (Lp ℂ 2 (groupMeasure (DihedralGroup 4) (DihedralGroup 4)))) :=
  Submodule.isClosed_of_finiteDimensional _

/-- `dihedral4ReflectionSubspace` is invariant under the left regular action of
`DihedralGroup 4`. -/
theorem dihedral4ReflectionSubspace_isActionInvariant :
    IsActionInvariant (DihedralGroup 4) dihedral4ReflectionSubspace := by
  rw [isActionInvariant_iff]
  intro γ f hf g
  simp only [smulComp_apply, smul_eq_mul]
  rw [← mul_assoc]
  exact hf (γ * g)

/-- On `dihedral4ReflectionSubspace`, two elements `u, v : DihedralGroup 4` satisfy `u ~ v`
if and only if `v = u` or `v = u * sr 0`. -/
theorem kernelRel_dihedral4ReflectionSubspace_iff (u v : DihedralGroup 4) :
    kernelRel (DihedralGroup 4) (DihedralGroup 4) dihedral4ReflectionSubspace u v ↔
      v = u ∨ v = u * DihedralGroup.sr 0 := by
  rw [kernelRel_iff]
  constructor
  · rintro ⟨c, hc, hker⟩
    let φ : C(DihedralGroup 4, ℂ) :=
      ⟨fun g : DihedralGroup 4 ↦ if g = u ∨ g = u * DihedralGroup.sr 0 then 1 else 0,
        continuous_of_discreteTopology⟩
    have hφ : φ ∈ dihedral4ReflectionSubspace := by
      intro g
      have hs : DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.sr 0 = 1 := by decide
      have hiff : (g * DihedralGroup.sr 0 = u ∨
          g * DihedralGroup.sr 0 = u * DihedralGroup.sr 0) ↔
          (g = u ∨ g = u * DihedralGroup.sr 0) := by
        constructor
        · rintro (h1 | h2)
          · right
            calc
              g = g * (DihedralGroup.sr 0 * DihedralGroup.sr 0) := by rw [hs, mul_one]
              _ = (g * DihedralGroup.sr 0) * DihedralGroup.sr 0 := (mul_assoc _ _ _).symm
              _ = u * DihedralGroup.sr 0 := by rw [h1]
          · left
            exact mul_right_cancel h2
        · rintro (rfl | rfl)
          · right; rfl
          · left; rw [mul_assoc, hs, mul_one]
      simp only [φ, ContinuousMap.coe_mk, hiff]
    let w := toL2Equiv
      (groupMeasure (DihedralGroup 4) (DihedralGroup 4))
      dihedral4ReflectionSubspace ⟨φ, hφ⟩
    have hw_apply : ∀ g : DihedralGroup 4, (w : DihedralGroup 4 → ℂ) g = φ g := fun g ↦
      coe_toL2Equiv_apply
        (groupMeasure (DihedralGroup 4) (DihedralGroup 4))
        dihedral4ReflectionSubspace ⟨φ, hφ⟩ g
    have h0 : rkhsInner (DihedralGroup 4) (DihedralGroup 4) w
        (kernelAt (DihedralGroup 4) (DihedralGroup 4) dihedral4ReflectionSubspace v) =
        starRingEnd ℂ c *
          rkhsInner (DihedralGroup 4) (DihedralGroup 4) w
            (kernelAt (DihedralGroup 4) (DihedralGroup 4) dihedral4ReflectionSubspace u) := by
      rw [hker, rkhsInner_def, inner_smul_left, ← rkhsInner_def]
    rw [reproducing_kernelAt, reproducing_kernelAt, hw_apply, hw_apply] at h0
    by_contra hnot
    simp [φ, hnot] at h0
    exact absurd h0.symm ((map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hc)
  · rintro (rfl | rfl)
    · exact ⟨1, one_ne_zero, by simp⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [one_smul]
      apply unique_kernelAt (DihedralGroup 4) (DihedralGroup 4) dihedral4ReflectionSubspace u
      intro w
      rw [reproducing_kernelAt, coe_l2Submodule_apply,
        coe_l2Submodule_apply]
      exact ((toL2Equiv
        (groupMeasure (DihedralGroup 4) (DihedralGroup 4))
        dihedral4ReflectionSubspace).symm w).2 u

/-- Counterexample to the unquantified statement `(a) → (c)` of Theorem 4.8
(`main.tex:581-595`): for `DihedralGroup 4` and `dihedral4ReflectionSubspace`, at `x = 1` and
`y = r 1`, `(ℰ(1) = ℰ(r 1) → 1 ~ r 1)` holds vacuously while `N_G(ℰ(1)) ≠ ℰ(1)`. -/
theorem tfaecon_unquantified_counterexample :
    (relationStabilizer (DihedralGroup 4) (DihedralGroup 4)
        dihedral4ReflectionSubspace dihedral4ReflectionSubspace_isActionInvariant 1 =
      relationStabilizer (DihedralGroup 4) (DihedralGroup 4)
        dihedral4ReflectionSubspace dihedral4ReflectionSubspace_isActionInvariant
        (DihedralGroup.r 1) →
      kernelRel (DihedralGroup 4) (DihedralGroup 4)
        dihedral4ReflectionSubspace 1 (DihedralGroup.r 1)) ∧
    Subgroup.normalizer
        (relationStabilizer (DihedralGroup 4) (DihedralGroup 4)
          dihedral4ReflectionSubspace dihedral4ReflectionSubspace_isActionInvariant 1) ≠
      relationStabilizer (DihedralGroup 4) (DihedralGroup 4)
        dihedral4ReflectionSubspace dihedral4ReflectionSubspace_isActionInvariant 1 := by
  have hmem_one : ∀ γ : DihedralGroup 4,
      γ ∈ relationStabilizer (DihedralGroup 4) (DihedralGroup 4)
        dihedral4ReflectionSubspace dihedral4ReflectionSubspace_isActionInvariant 1 ↔
        γ = 1 ∨ γ = DihedralGroup.sr 0 := by
    intro γ
    rw [mem_relationStabilizer_iff, kernelRel_dihedral4ReflectionSubspace_iff]
    simp only [smul_eq_mul]
    revert γ
    decide
  have hmem_r1 : ∀ γ : DihedralGroup 4,
      γ ∈ relationStabilizer (DihedralGroup 4) (DihedralGroup 4)
        dihedral4ReflectionSubspace dihedral4ReflectionSubspace_isActionInvariant
        (DihedralGroup.r 1) ↔
        γ = 1 ∨ γ = DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ := by
    intro γ
    rw [mem_relationStabilizer_iff, kernelRel_dihedral4ReflectionSubspace_iff]
    simp only [smul_eq_mul]
    revert γ
    decide
  constructor
  · intro heq
    have hsr0 : DihedralGroup.sr (0 : ZMod 4) ∈
        relationStabilizer (DihedralGroup 4) (DihedralGroup 4)
          dihedral4ReflectionSubspace dihedral4ReflectionSubspace_isActionInvariant 1 :=
      (hmem_one _).mpr (Or.inr rfl)
    rw [heq, hmem_r1] at hsr0
    exfalso
    revert hsr0
    decide
  · intro hnorm_eq
    have hr2_norm : DihedralGroup.r (2 : ZMod 4) ∈
        Subgroup.normalizer
          (relationStabilizer (DihedralGroup 4) (DihedralGroup 4)
            dihedral4ReflectionSubspace dihedral4ReflectionSubspace_isActionInvariant 1) := by
      rw [Subgroup.mem_normalizer_iff]
      intro g
      rw [hmem_one, hmem_one]
      revert g
      decide
    rw [hnorm_eq, hmem_one] at hr2_norm
    exfalso
    revert hr2_norm
    decide

end TfaeconCounterexample

end Papers.arxiv_2504_10701
