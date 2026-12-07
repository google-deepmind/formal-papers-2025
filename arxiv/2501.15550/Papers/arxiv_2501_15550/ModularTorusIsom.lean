module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fisac, "Markov's conjecture on
   integral necklaces", arXiv:2501.15550, https://arxiv.org/abs/2501.15550v3, DOI:
   https://doi.org/10.1112/blms.70178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.GeodesicReflection
public import PaperLib.Geometry.Hyperbolic.NECIsometry
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2501_15550.ModularTorus
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Reflection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

/-!
# The Order-12 Isometry Group of the Modular Torus

Building on `ModularTorus`, this module formalizes the maximal order-12 isometry group
`ModularTorusIsom := DihedralGroup 6` of the modular torus `ℳ = ℍ / Γ_ℳ`:
1. The lifted `PGL(2, ℝ)` action `isomToPGL`, the conjugation automorphism `isomConjGroup` of
   `modularTorusGroup`, and the faithful `MulAction` of `ModularTorusIsom` on `ModularTorus`.
2. The induced `MulAction` `isomActCurve` on `ClosedCurve`, together with invariance of
   `geodesicLength` and `IsSimpleClosedGeodesic`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise

public section

/-! ### The order-12 isometry group `ModularTorusIsom` -/

/-- Reflection of `ℍ` across the imaginary axis `z ↦ -conj z`. -/
noncomputable def reflH : ℍ ≃ᵢ ℍ := TauCeti.UpperHalfPlane.imaginaryAxisReflection

/-- Defining equation for `reflH`. -/
theorem reflH_def : reflH = TauCeti.UpperHalfPlane.imaginaryAxisReflection := by rfl

/-- Evaluation of `reflH` in coordinates. -/
@[simp]
theorem reflH_apply_re (z : ℍ) : (reflH z).re = -z.re :=
  TauCeti.UpperHalfPlane.imaginaryAxisReflection_re z

/-- Evaluation of `reflH` in imaginary coordinates. -/
@[simp]
theorem reflH_apply_im (z : ℍ) : (reflH z).im = z.im :=
  TauCeti.UpperHalfPlane.imaginaryAxisReflection_im z

/-- The order-12 isometry group `Isom(ℳ) ≅ D_6` of the modular torus `ModularTorus`,
realized via `DihedralGroup 6` where `r i` corresponds to `T ^ i` (`i ∈ ZMod 6`) and
`sr i` corresponds to `J * T ^ i`. -/
abbrev ModularTorusIsom : Type := DihedralGroup 6

/-- `ModularTorusIsom` has order `12`. -/
theorem card_modularTorusIsom : Fintype.card ModularTorusIsom = 12 := by
  rw [DihedralGroup.card]

/-- Lift of an element of `ModularTorusIsom` to a hyperbolic isometry in `PGL(2, ℝ)`. -/
noncomputable def isomToPGL : ModularTorusIsom → PGL(2, ℝ)
  | .r i => ProjectiveSpecialLinearGroup.toPGL
      (psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ)))
  | .sr i => ProjGenLinGroup.mk UpperHalfPlane.J *
      ProjectiveSpecialLinearGroup.toPGL
        (psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ)))

/-- Evaluation of `isomToPGL` on rotations `.r i`. -/
theorem isomToPGL_r (i : ZMod 6) :
    isomToPGL (.r i) = ProjectiveSpecialLinearGroup.toPGL
      (psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ))) := by rfl

/-- Evaluation of `isomToPGL` on reflections `.sr i`. -/
theorem isomToPGL_sr (i : ZMod 6) :
    isomToPGL (.sr i) = ProjGenLinGroup.mk UpperHalfPlane.J *
      ProjectiveSpecialLinearGroup.toPGL
        (psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ))) := by rfl

/-- `isomToPGL` maps `1` to `1`. -/
@[simp]
theorem isomToPGL_one : isomToPGL 1 = 1 := by
  rw [DihedralGroup.one_def, isomToPGL_r, ZMod.val_zero, Nat.cast_zero, zpow_zero, map_one,
    map_one]

/-- Each lifted symmetry `isomToPGL d` acts on `ℍ` as a hyperbolic isometry. -/
theorem isometry_isomToPGL_smul (d : ModularTorusIsom) :
    Isometry (fun z : ℍ ↦ isomToPGL d • z) :=
  isometry_smul ℍ (isomToPGL d)

private theorem mk_J_smul (z : ℍ) : ProjGenLinGroup.mk UpperHalfPlane.J • z = reflH z := by
  have h := TauCeti.UpperHalfPlane.geodesicReflection_apply_eq_smul 1 z
  rw [TauCeti.UpperHalfPlane.geodesicReflection_one, map_one, one_mul, inv_one, mul_one] at h
  rw [reflH_def]; exact h.symm

/-- Action of `isomToPGL (.r i)` on `ℍ`. -/
theorem isomToPGL_r_smul (i : ZMod 6) (z : ℍ) :
    isomToPGL (.r i) • z = ((ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ)) • z := by
  rw [isomToPGL_r, UpperHalfPlane.toPGL_smul, UpperHalfPlane.psl2zToPSL2R_smul]

/-- Action of `isomToPGL (.sr i)` on `ℍ`. -/
theorem isomToPGL_sr_smul (i : ZMod 6) (z : ℍ) :
    isomToPGL (.sr i) • z = reflH (((ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ)) • z) := by
  rw [isomToPGL_sr, mul_smul, mk_J_smul, UpperHalfPlane.toPGL_smul,
    UpperHalfPlane.psl2zToPSL2R_smul]

private noncomputable def isomConjPslZ : ModularTorusIsom → (PSL(2, ℤ) ≃* PSL(2, ℤ))
  | .r i => MulAut.conj ((ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ))
  | .sr i => (MulAut.conj ((ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ))).trans pslConjJℤ

private theorem isomConjPslZ_mem_iff {d : ModularTorusIsom} {g : PSL(2, ℤ)} :
    isomConjPslZ d g ∈ modularTorusSubgroupZ ↔ g ∈ modularTorusSubgroupZ := by
  have hnorm : ∀ (i : ZMod 6),
      (ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ) * g *
        ((ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ))⁻¹ ∈ modularTorusSubgroupZ ↔
        g ∈ modularTorusSubgroupZ := fun i ↦ by
    rw [← psl2zToZMod6_ker, MonoidHom.mem_ker, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
      mul_comm (psl2zToZMod6 _), mul_assoc, mul_inv_cancel, mul_one]
  cases d with
  | r i => exact hnorm i
  | sr i => exact (pslConjJℤ_mem_modularTorusSubgroupZ_iff _).trans (hnorm i)

private theorem toPGL_isomConj_eq (d : ModularTorusIsom) (g : PSL(2, ℤ)) :
    isomToPGL d * ProjectiveSpecialLinearGroup.toPGL (psl2zToPSL2R g) * (isomToPGL d)⁻¹ =
      ProjectiveSpecialLinearGroup.toPGL (psl2zToPSL2R (isomConjPslZ d g)) := by
  cases d with
  | r i => simp only [isomToPGL, isomConjPslZ, MulAut.conj_apply, map_mul, map_inv]
  | sr i =>
    simp only [isomToPGL, isomConjPslZ, MulEquiv.trans_apply, MulAut.conj_apply,
      psl2zToPSL2R_pslConjJℤ]
    rw [← ProjGenLinGroup.mk_J_mul_toPGL_mul_mk_J_inv]
    simp only [map_mul, map_inv]; group

private theorem isomToPGL_mul (d₁ d₂ : ModularTorusIsom) :
    ∃ γ : modularTorusGroup,
      isomToPGL d₁ * isomToPGL d₂ =
        isomToPGL (d₁ * d₂) * ProjectiveSpecialLinearGroup.toPGL (γ : PSL(2, ℝ)) := by
  let f (a : ℤ) : PGL(2, ℝ) :=
    ProjectiveSpecialLinearGroup.toPGL (psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ a))
  let jPGL : PGL(2, ℝ) := ProjGenLinGroup.mk UpperHalfPlane.J
  have hf_add : ∀ a b : ℤ, f a * f b = f (a + b) := fun a b ↦ by
    simp only [f, ← map_mul, ← _root_.zpow_add]
  have hT_zpow : ∀ m : ℤ, ∃ γ : modularTorusGroup,
      f m = f ((m : ZMod 6).val : ℤ) * ProjectiveSpecialLinearGroup.toPGL (γ : PSL(2, ℝ)) := by
    intro m
    have hdvd : (6 : ℤ) ∣ m - ((m : ZMod 6).val : ℤ) := by
      rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
        Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
    have hmem := (mem_modularTorusSubgroupZ_T_zpow_iff _).mpr hdvd
    refine ⟨⟨psl2zToPSL2R _, mem_modularTorusGroup_iff.mpr ⟨_, hmem, rfl⟩⟩, ?_⟩
    change f m = f ((m : ZMod 6).val : ℤ) * f (m - ((m : ZMod 6).val : ℤ))
    rw [hf_add, add_sub_cancel]
  have hJ_sq : jPGL * jPGL = 1 := by
    dsimp [jPGL]; rw [← map_mul, ← sq, UpperHalfPlane.J_sq, map_one]
  have hJ_T : ∀ a : ℤ, f a * jPGL = jPGL * f (-a) := fun a ↦ by
    have hconj := ProjGenLinGroup.mk_J_mul_toPGL_mul_mk_J_inv
      (psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ (-a)))
    rw [← psl2zToPSL2R_pslConjJℤ, map_zpow pslConjJℤ, pslConjJℤ_T, _root_.inv_zpow,
      _root_.zpow_neg, inv_inv] at hconj
    change f a * jPGL = jPGL * f (-a); dsimp [f, jPGL]
    have h1 : ProjectiveSpecialLinearGroup.toPGL
          (psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ a)) *
          ProjGenLinGroup.mk UpperHalfPlane.J =
        ProjGenLinGroup.mk UpperHalfPlane.J *
          ProjectiveSpecialLinearGroup.toPGL
            (psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ (-a))) := by
      have hconj' : ProjGenLinGroup.mk UpperHalfPlane.J *
          ProjectiveSpecialLinearGroup.toPGL (psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ (-a))) *
          (ProjGenLinGroup.mk UpperHalfPlane.J)⁻¹ =
          ProjectiveSpecialLinearGroup.toPGL (psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ a)) := by
        simpa [← _root_.zpow_neg] using hconj
      rw [← hconj', inv_mul_cancel_right]
    exact h1
  cases d₁ with
  | r i =>
    cases d₂ with
    | r j =>
      obtain ⟨γ, hγ⟩ := hT_zpow ((i.val : ℤ) + (j.val : ℤ))
      have hc : (((i.val : ℤ) + (j.val : ℤ) : ℤ) : ZMod 6) = i + j := by simp
      exact ⟨γ, by rw [DihedralGroup.r_mul_r]; change f _ * f _ = f _ * _; rw [hf_add, hγ, hc]⟩
    | sr j =>
      obtain ⟨γ, hγ⟩ := hT_zpow (-(i.val : ℤ) + (j.val : ℤ))
      have hc : ((-(i.val : ℤ) + (j.val : ℤ) : ℤ) : ZMod 6) = j - i := by simp [sub_eq_neg_add]
      exact ⟨γ, by
        rw [DihedralGroup.r_mul_sr]; change f _ * (jPGL * f _) = (jPGL * f _) * _
        rw [← mul_assoc, hJ_T, mul_assoc, hf_add, hγ, hc, mul_assoc]⟩
  | sr i =>
    cases d₂ with
    | r j =>
      obtain ⟨γ, hγ⟩ := hT_zpow ((i.val : ℤ) + (j.val : ℤ))
      have hc : (((i.val : ℤ) + (j.val : ℤ) : ℤ) : ZMod 6) = i + j := by simp
      exact ⟨γ, by
        rw [DihedralGroup.sr_mul_r]; change (jPGL * f _) * f _ = (jPGL * f _) * _
        rw [mul_assoc, hf_add, hγ, hc, mul_assoc]⟩
    | sr j =>
      obtain ⟨γ, hγ⟩ := hT_zpow (-(i.val : ℤ) + (j.val : ℤ))
      have hc : ((-(i.val : ℤ) + (j.val : ℤ) : ℤ) : ZMod 6) = j - i := by simp [sub_eq_neg_add]
      refine ⟨γ, ?_⟩
      rw [DihedralGroup.sr_mul_sr]; change (jPGL * f _) * (jPGL * f _) = f _ * _
      rw [show (jPGL * f (i.val : ℤ)) * (jPGL * f (j.val : ℤ)) =
          jPGL * (f (i.val : ℤ) * jPGL) * f (j.val : ℤ) by group, hJ_T,
        show jPGL * (jPGL * f (-(i.val : ℤ))) * f (j.val : ℤ) =
          (jPGL * jPGL) * (f (-(i.val : ℤ)) * f (j.val : ℤ)) by group,
        hJ_sq, one_mul, hf_add, hγ, hc]

private noncomputable def modularTorusSubgroupZEquiv :
    modularTorusSubgroupZ ≃* modularTorusGroup :=
  freeGroupEquivModularTorusZ.symm.trans freeGroupEquivModularTorus

private theorem modularTorusSubgroupZEquiv_coe (g : modularTorusSubgroupZ) :
    (modularTorusSubgroupZEquiv g : PSL(2, ℝ)) = psl2zToPSL2R g.1 := by
  change (freeGroupEquivModularTorus (freeGroupEquivModularTorusZ.symm g) : PSL(2, ℝ)) = _
  rw [freeGroupEquivModularTorus_coe, MulEquiv.apply_symm_apply]

private noncomputable def isomConjSubgroupZ (d : ModularTorusIsom) :
    modularTorusSubgroupZ ≃* modularTorusSubgroupZ where
  toFun g := ⟨isomConjPslZ d g.1, isomConjPslZ_mem_iff.mpr g.2⟩
  invFun g := ⟨(isomConjPslZ d).symm g.1, isomConjPslZ_mem_iff (d := d) |>.mp (by simp)⟩
  left_inv g := Subtype.ext ((isomConjPslZ d).symm_apply_apply g.1)
  right_inv g := Subtype.ext ((isomConjPslZ d).apply_symm_apply g.1)
  map_mul' g h := Subtype.ext (map_mul (isomConjPslZ d) g.1 h.1)

/-- The automorphism of `modularTorusGroup` induced by conjugation by `isomToPGL d`. -/
noncomputable def isomConjGroup (d : ModularTorusIsom) :
    modularTorusGroup ≃* modularTorusGroup :=
  modularTorusSubgroupZEquiv.symm.trans ((isomConjSubgroupZ d).trans modularTorusSubgroupZEquiv)

/-- Characterization of `isomConjGroup d` via conjugation by `isomToPGL d` in `PGL(2, ℝ)`. -/
theorem toPGL_isomConjGroup (d : ModularTorusIsom) (γ : modularTorusGroup) :
    ProjectiveSpecialLinearGroup.toPGL ((isomConjGroup d γ : modularTorusGroup) : PSL(2, ℝ)) =
      isomToPGL d * ProjectiveSpecialLinearGroup.toPGL (γ : PSL(2, ℝ)) * (isomToPGL d)⁻¹ := by
  let g := modularTorusSubgroupZEquiv.symm γ
  have hg : (γ : PSL(2, ℝ)) = psl2zToPSL2R g.1 := by
    rw [← modularTorusSubgroupZEquiv_coe g, MulEquiv.apply_symm_apply]
  have hg' : ((isomConjGroup d γ : modularTorusGroup) : PSL(2, ℝ)) =
      psl2zToPSL2R (isomConjPslZ d g.1) := by
    change (modularTorusSubgroupZEquiv (isomConjSubgroupZ d g) : PSL(2, ℝ)) = _
    rw [modularTorusSubgroupZEquiv_coe]; rfl
  rw [hg', hg, toPGL_isomConj_eq]

/-- Explicit `PSL(2, ℝ)` formula for `isomConjGroup (.r i)`. -/
theorem isomConjGroup_coe_r (i : ZMod 6) (γ : modularTorusGroup) :
    ((isomConjGroup (.r i) γ : modularTorusGroup) : PSL(2, ℝ)) =
      psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ)) * (γ : PSL(2, ℝ)) *
        (psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ)))⁻¹ := by
  apply ProjectiveSpecialLinearGroup.toPGL_injective
  rw [toPGL_isomConjGroup, isomToPGL_r, map_mul, map_mul, map_inv]

/-- Explicit `PSL(2, ℝ)` formula for `isomConjGroup (.sr i)`. -/
theorem isomConjGroup_coe_sr (i : ZMod 6) (γ : modularTorusGroup) :
    ((isomConjGroup (.sr i) γ : modularTorusGroup) : PSL(2, ℝ)) =
      TauCeti.UpperHalfPlane.pslConjJ
        (psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ)) * (γ : PSL(2, ℝ)) *
          (psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ)))⁻¹) := by
  apply ProjectiveSpecialLinearGroup.toPGL_injective
  rw [toPGL_isomConjGroup, isomToPGL_sr, ← ProjGenLinGroup.mk_J_mul_toPGL_mul_mk_J_inv]
  simp only [map_mul, map_inv]; group

/-- `isomConjGroup 1` is the identity automorphism. -/
@[simp]
theorem isomConjGroup_one (γ : modularTorusGroup) : isomConjGroup 1 γ = γ := by
  apply Subtype.ext; apply ProjectiveSpecialLinearGroup.toPGL_injective
  rw [toPGL_isomConjGroup, isomToPGL_one, one_mul, inv_one, mul_one]

/-- Composition of `isomConjGroup` agrees with multiplication in `ModularTorusIsom` up to
conjugation in `modularTorusGroup`. -/
theorem isomConjGroup_mul_isConj (d₁ d₂ : ModularTorusIsom) (γ : modularTorusGroup) :
    IsConj (isomConjGroup (d₁ * d₂) γ) (isomConjGroup d₁ (isomConjGroup d₂ γ)) := by
  obtain ⟨δ, hδ⟩ := isomToPGL_mul d₁ d₂
  rw [isConj_iff]; refine ⟨isomConjGroup (d₁ * d₂) δ, ?_⟩
  apply Subtype.ext; apply ProjectiveSpecialLinearGroup.toPGL_injective
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, toPGL_isomConjGroup]
  have hmul : isomToPGL d₁ * (isomToPGL d₂ *
        ProjectiveSpecialLinearGroup.toPGL (γ : PSL(2, ℝ)) * (isomToPGL d₂)⁻¹) *
        (isomToPGL d₁)⁻¹ =
      (isomToPGL d₁ * isomToPGL d₂) * ProjectiveSpecialLinearGroup.toPGL (γ : PSL(2, ℝ)) *
        (isomToPGL d₁ * isomToPGL d₂)⁻¹ := by group
  rw [hmul, hδ]; group

/-- Conjugation by `T` (`.r 1`) maps generator `a` to `b⁻¹`. -/
theorem isomConjGroup_r_one_genA :
    isomConjGroup (.r 1) (freeGroupEquivModularTorus (FreeGroup.of 0)) =
      (freeGroupEquivModularTorus (FreeGroup.of 1))⁻¹ := by
  apply Subtype.ext
  rw [isomConjGroup_coe_r, freeGroupEquivModularTorus_of_zero, Subgroup.coe_inv,
    freeGroupEquivModularTorus_of_one, show ((1 : ZMod 6).val : ℤ) = 1 by decide, zpow_one,
    ← map_inv, ← map_mul, ← map_mul, psl_T_conj_pslGenA, map_inv]

/-- Conjugation by `T` (`.r 1`) maps generator `b` to `a * b`. -/
theorem isomConjGroup_r_one_genB :
    isomConjGroup (.r 1) (freeGroupEquivModularTorus (FreeGroup.of 1)) =
      freeGroupEquivModularTorus (FreeGroup.of 0) *
        freeGroupEquivModularTorus (FreeGroup.of 1) := by
  apply Subtype.ext
  rw [isomConjGroup_coe_r, freeGroupEquivModularTorus_of_one, Subgroup.coe_mul,
    freeGroupEquivModularTorus_of_zero, freeGroupEquivModularTorus_of_one,
    show ((1 : ZMod 6).val : ℤ) = 1 by decide, zpow_one, ← map_inv, ← map_mul, ← map_mul,
    psl_T_conj_pslGenB, map_mul]

/-- Conjugation by `J` (`.sr 0`) maps generator `a` to `b`. -/
theorem isomConjGroup_sr_zero_genA :
    isomConjGroup (.sr 0) (freeGroupEquivModularTorus (FreeGroup.of 0)) =
      freeGroupEquivModularTorus (FreeGroup.of 1) := by
  apply Subtype.ext
  rw [isomConjGroup_coe_sr, freeGroupEquivModularTorus_of_zero, freeGroupEquivModularTorus_of_one,
    ZMod.val_zero, Nat.cast_zero, zpow_zero, map_one, one_mul, inv_one, mul_one,
    ← psl2zToPSL2R_pslConjJℤ, pslConjJℤ_pslGenA]

/-- Conjugation by `J` (`.sr 0`) maps generator `b` to `a`. -/
theorem isomConjGroup_sr_zero_genB :
    isomConjGroup (.sr 0) (freeGroupEquivModularTorus (FreeGroup.of 1)) =
      freeGroupEquivModularTorus (FreeGroup.of 0) := by
  apply Subtype.ext
  rw [isomConjGroup_coe_sr, freeGroupEquivModularTorus_of_one, freeGroupEquivModularTorus_of_zero,
    ZMod.val_zero, Nat.cast_zero, zpow_zero, map_one, one_mul, inv_one, mul_one,
    ← psl2zToPSL2R_pslConjJℤ, pslConjJℤ_pslGenB]

/-- Equivariance of the `PGL(2, ℝ)` lift with the `modularTorusGroup` deck action on `ℍ`. -/
theorem isomToPGL_smul_smul (d : ModularTorusIsom) (γ : modularTorusGroup) (z : ℍ) :
    isomToPGL d • ((γ : PSL(2, ℝ)) • z) =
      ((isomConjGroup d γ : modularTorusGroup) : PSL(2, ℝ)) • (isomToPGL d • z) := by
  rw [← UpperHalfPlane.toPGL_smul, ← UpperHalfPlane.toPGL_smul, ← mul_smul, ← mul_smul,
    toPGL_isomConjGroup, inv_mul_cancel_right]

/-- Action of `ModularTorusIsom` on the modular torus `ModularTorus = ℍ / Γ_ℳ`. -/
noncomputable def modularTorusIsomAct (d : ModularTorusIsom) : ModularTorus → ModularTorus :=
  modularTorusLift (fun z : ℍ ↦ modularTorusProj (isomToPGL d • z)) fun γ z ↦ by
    change modularTorusProj (isomToPGL d • ((γ : PSL(2, ℝ)) • z)) = _
    rw [isomToPGL_smul_smul]
    exact modularTorusProj_smul (isomConjGroup d γ) (isomToPGL d • z)

/-- Action of `modularTorusIsomAct` on a projected point `modularTorusProj z`. -/
@[simp]
theorem modularTorusIsomAct_mk (d : ModularTorusIsom) (z : ℍ) :
    modularTorusIsomAct d (modularTorusProj z) = modularTorusProj (isomToPGL d • z) :=
  modularTorusLift_mk _ _ z

/-- The identity element of `ModularTorusIsom` acts trivially on `ModularTorus`. -/
@[simp]
theorem modularTorusIsomAct_one (x : ModularTorus) : modularTorusIsomAct 1 x = x := by
  obtain ⟨z, rfl⟩ := modularTorusProj_surjective x
  rw [modularTorusIsomAct_mk, isomToPGL_one, one_smul]

/-- `modularTorusIsomAct` satisfies the group action multiplication law. -/
theorem modularTorusIsomAct_mul (d₁ d₂ : ModularTorusIsom) (x : ModularTorus) :
    modularTorusIsomAct (d₁ * d₂) x = modularTorusIsomAct d₁ (modularTorusIsomAct d₂ x) := by
  obtain ⟨z, rfl⟩ := modularTorusProj_surjective x
  obtain ⟨γ, hγ⟩ := isomToPGL_mul d₁ d₂
  rw [modularTorusIsomAct_mk, modularTorusIsomAct_mk, modularTorusIsomAct_mk, ← mul_smul, hγ,
    mul_smul, UpperHalfPlane.toPGL_smul, isomToPGL_smul_smul]
  exact (modularTorusProj_smul (isomConjGroup (d₁ * d₂) γ) (isomToPGL (d₁ * d₂) • z)).symm

/-- `MulAction` of `ModularTorusIsom` on `ModularTorus`. -/
noncomputable instance instMulActionModularTorusIsom :
    MulAction ModularTorusIsom ModularTorus where
  smul := modularTorusIsomAct
  one_smul := modularTorusIsomAct_one
  mul_smul := modularTorusIsomAct_mul

/-- Scalar multiplication by `ModularTorusIsom` on `ModularTorus` is `modularTorusIsomAct`. -/
@[simp]
theorem modularTorusIsom_smul_eq (d : ModularTorusIsom) (x : ModularTorus) :
    d • x = modularTorusIsomAct d x := by rfl

/-- Each `d : ModularTorusIsom` acts bijectively on `ModularTorus`. -/
theorem modularTorusIsomAct_bijective (d : ModularTorusIsom) :
    Function.Bijective (modularTorusIsomAct d) :=
  MulAction.bijective d

/-- Action of `.r 1` on `ModularTorus` is induced by `T : z ↦ z + 1`. -/
theorem modularTorusIsomAct_r_one_mk (z : ℍ) :
    modularTorusIsomAct (.r 1) (modularTorusProj z) =
      modularTorusProj ((ModularGroup.T : PSL(2, ℤ)) • z) := by
  rw [modularTorusIsomAct_mk, isomToPGL_r_smul, show ((1 : ZMod 6).val : ℤ) = 1 by decide,
    zpow_one]

/-- Action of `.sr 0` on `ModularTorus` is induced by imaginary-axis reflection `reflH`. -/
theorem modularTorusIsomAct_sr_zero_mk (z : ℍ) :
    modularTorusIsomAct (.sr 0) (modularTorusProj z) = modularTorusProj (reflH z) := by
  rw [modularTorusIsomAct_mk, isomToPGL_sr_smul, ZMod.val_zero, Nat.cast_zero, zpow_zero, one_smul]

/-- The order-12 group `ModularTorusIsom` acts faithfully on `ModularTorus`. -/
instance instFaithfulSMulModularTorusIsom : FaithfulSMul ModularTorusIsom ModularTorus := by
  refine ⟨fun {d₁ d₂} h ↦ ?_⟩
  suffices h1 : ∀ d : ModularTorusIsom, (∀ x : ModularTorus, d • x = x) → d = 1 from
    eq_of_inv_mul_eq_one (h1 (d₁⁻¹ * d₂) fun x ↦ by rw [mul_smul, ← h x, inv_smul_smul])
  intro d hd
  let z₀ : ℍ := ⟨(1 / 4 : ℝ) + 2 * Complex.I, by simp⟩
  have hz₀_re : z₀.re = 1 / 4 := by simp [z₀]
  have hz₀_im : z₀.im = 2 := by simp [z₀]
  have hfix := hd (modularTorusProj z₀)
  rw [modularTorusIsom_smul_eq, modularTorusIsomAct_mk, modularTorusProj_eq_iff] at hfix
  obtain ⟨γ, hγ⟩ := hfix
  obtain ⟨g, hg, hgz⟩ := mem_modularTorusGroup_iff.mp γ.2
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  have hAz : A • z₀ = isomToPGL d • z₀ := by
    rw [← pslMk_smul, ← UpperHalfPlane.psl2zToPSL2R_smul, hgz]; exact hγ
  have him_d : (isomToPGL d • z₀).im = 2 := by
    cases d with
    | r i =>
      rw [isomToPGL_r_smul, ← QuotientGroup.mk_zpow, pslMk_smul,
        UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im, hz₀_im]
    | sr i =>
      rw [isomToPGL_sr_smul, reflH_apply_im, ← QuotientGroup.mk_zpow, pslMk_smul,
        UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im, hz₀_im]
  have hc0 : A 1 0 = 0 := by
    by_contra hne
    have hge1 : (1 : ℝ) ≤ ((A 1 0 : ℤ) : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ (A 1 0) ^ 2 := by rw [← sq_abs]; nlinarith [Int.one_le_abs hne]
      exact_mod_cast this
    let M : GL (Fin 2) ℝ :=
      SpecialLinearGroup.mapGL ℝ (SpecialLinearGroup.map (Int.castRingHom ℝ) A)
    have himA := UpperHalfPlane.im_smul_eq_div_normSq M z₀
    have hdet : |(Matrix.GeneralLinearGroup.det M : ℝ)| = 1 := by simp [M]
    have hden_im : (UpperHalfPlane.denom M (z₀ : ℂ)).im = ((A 1 0 : ℤ) : ℝ) * 2 := by
      simp [M, UpperHalfPlane.denom, SpecialLinearGroup.mapGL_coe_matrix, hz₀_im]
    have hden_ge : 4 ≤ Complex.normSq (UpperHalfPlane.denom M (z₀ : ℂ)) := by
      rw [Complex.normSq_apply, hden_im]; nlinarith [sq_nonneg (UpperHalfPlane.denom M (z₀ : ℂ)).re]
    rw [show M • z₀ = A • z₀ from rfl, hAz, him_d, hz₀_im, hdet, one_mul,
      eq_div_iff (by linarith)] at himA
    linarith
  have hdetA : A 0 0 * A 1 1 = 1 := by
    have hd1 := A.prop; rw [Matrix.det_fin_two, hc0, mul_zero, sub_zero] at hd1; exact hd1
  have hA_T : (A : PSL(2, ℤ)) = (ModularGroup.T : PSL(2, ℤ)) ^ (A 0 0 * A 0 1) := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdetA with h1 | hm1
    · have hd1 : A 1 1 = 1 := by nlinarith
      have hA_eq : A = ModularGroup.T ^ (A 0 1) := Subtype.ext (by
        rw [ModularGroup.coe_T_zpow]; ext r c; fin_cases r <;> fin_cases c <;> simp [h1, hd1, hc0])
      conv_lhs => rw [hA_eq]
      rw [h1, one_mul, QuotientGroup.mk_zpow]
    · have hd1 : A 1 1 = -1 := by nlinarith
      have hA_eq : -A = ModularGroup.T ^ (-A 0 1) := Subtype.ext (by
        rw [ModularGroup.coe_T_zpow, SpecialLinearGroup.coe_neg]
        ext r c; fin_cases r <;> fin_cases c <;> simp [hm1, hd1, hc0])
      conv_lhs => rw [← ProjectiveSpecialLinearGroup.mk_neg, hA_eq]
      rw [hm1, neg_one_mul, QuotientGroup.mk_zpow]
  obtain ⟨m, hm⟩ := (mem_modularTorusSubgroupZ_T_zpow_iff _).mp (hA_T ▸ hg)
  have hreA : (A • z₀).re = 1 / 4 + 6 * (m : ℝ) := by
    rw [← pslMk_smul, hA_T, hm, ← QuotientGroup.mk_zpow, pslMk_smul,
      UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_re, hz₀_re]; push_cast; ring
  cases d with
  | r i =>
    have hred : (isomToPGL (.r i) • z₀).re = 1 / 4 + (i.val : ℝ) := by
      rw [isomToPGL_r_smul, ← QuotientGroup.mk_zpow, pslMk_smul,
        UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_re, hz₀_re]; push_cast; ring
    have heqR : ((i.val : ℤ) : ℝ) = ((6 * m : ℤ) : ℝ) := by
      push_cast; linarith [congrArg UpperHalfPlane.re hAz]
    have heqZ : (i.val : ℤ) = 6 * m := by exact_mod_cast heqR
    have hi0 : i.val = 0 := by have := ZMod.val_lt i; omega
    rw [show i = 0 by rw [← ZMod.natCast_zmod_val i, hi0, Nat.cast_zero], ← DihedralGroup.one_def]
  | sr i =>
    have hred : (isomToPGL (.sr i) • z₀).re = -(1 / 4 + (i.val : ℝ)) := by
      rw [isomToPGL_sr_smul, reflH_apply_re, ← QuotientGroup.mk_zpow, pslMk_smul,
        UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_re, hz₀_re]; push_cast; ring
    have heqR : ((2 * (i.val : ℤ) + 12 * m : ℤ) : ℝ) = (-1 : ℤ) := by
      push_cast; linarith [congrArg UpperHalfPlane.re hAz]
    have heqZ : 2 * (i.val : ℤ) + 12 * m = -1 := by exact_mod_cast heqR
    omega

/-- Induced action of `ModularTorusIsom` on `ClosedCurve = ConjClasses modularTorusGroup`. -/
noncomputable def isomActCurve (d : ModularTorusIsom) : ClosedCurve → ClosedCurve :=
  ConjClasses.map (isomConjGroup d).toMonoidHom

/-- Evaluation of `isomActCurve` on `ConjClasses.mk γ`. -/
@[simp] theorem isomActCurve_mk (d : ModularTorusIsom) (γ : modularTorusGroup) :
    isomActCurve d (ConjClasses.mk γ) = ConjClasses.mk (isomConjGroup d γ) := by
  rw [isomActCurve, ← ConjClasses.quot_mk_eq_mk]; rfl

/-- The identity element of `ModularTorusIsom` fixes every closed curve. -/
@[simp] theorem isomActCurve_one (c : ClosedCurve) : isomActCurve 1 c = c := by
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c; rw [isomActCurve_mk, isomConjGroup_one]

/-- `isomActCurve` satisfies the group action multiplication law on `ClosedCurve`. -/
theorem isomActCurve_mul (d₁ d₂ : ModularTorusIsom) (c : ClosedCurve) :
    isomActCurve (d₁ * d₂) c = isomActCurve d₁ (isomActCurve d₂ c) := by
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  rw [isomActCurve_mk, isomActCurve_mk, isomActCurve_mk, ConjClasses.mk_eq_mk_iff_isConj]
  exact isomConjGroup_mul_isConj d₁ d₂ γ

/-- `MulAction` of `ModularTorusIsom` on `ClosedCurve`. -/
noncomputable instance instMulActionModularTorusIsomClosedCurve :
    MulAction ModularTorusIsom ClosedCurve where
  smul := isomActCurve
  one_smul := isomActCurve_one
  mul_smul := isomActCurve_mul

/-- Scalar multiplication by `ModularTorusIsom` on `ClosedCurve` is `isomActCurve`. -/
@[simp] theorem modularTorusIsom_smul_curve_eq (d : ModularTorusIsom) (c : ClosedCurve) :
    d • c = isomActCurve d c := by rfl

private theorem isHyperbolic_pslConjJ_iff (g : PSL(2, ℝ)) :
    TauCeti.UpperHalfPlane.IsHyperbolic (TauCeti.UpperHalfPlane.pslConjJ g) ↔
      TauCeti.UpperHalfPlane.IsHyperbolic g := by
  have fwd : ∀ x : PSL(2, ℝ), TauCeti.UpperHalfPlane.IsHyperbolic x →
      TauCeti.UpperHalfPlane.IsHyperbolic (TauCeti.UpperHalfPlane.pslConjJ x) := fun x hx ↦ by
    rw [TauCeti.UpperHalfPlane.isHyperbolic_def] at hx ⊢
    obtain ⟨σ, s, hs, rfl⟩ := hx
    exact ⟨TauCeti.UpperHalfPlane.pslConjJ σ, s, hs, by
      rw [map_mul, map_mul, map_inv, TauCeti.UpperHalfPlane.pslConjJ_dilation]⟩
  exact ⟨fun h ↦ by simpa [TauCeti.UpperHalfPlane.pslConjJ_pslConjJ] using fwd _ h, fwd g⟩

private theorem translationLength_pslConjJ (g : PSL(2, ℝ)) :
    ProjectiveSpecialLinearGroup.translationLength (TauCeti.UpperHalfPlane.pslConjJ g) =
      ProjectiveSpecialLinearGroup.translationLength g := by
  by_cases hg : TauCeti.UpperHalfPlane.IsHyperbolic g
  · rw [TauCeti.UpperHalfPlane.eq_conj_dilation_translationLength hg, map_mul, map_mul, map_inv,
      TauCeti.UpperHalfPlane.pslConjJ_dilation,
      ProjectiveSpecialLinearGroup.translationLength_conj_dilation,
      ProjectiveSpecialLinearGroup.translationLength_conj_dilation]
  · rw [TauCeti.UpperHalfPlane.translationLength_eq_zero_of_not_isHyperbolic hg,
      TauCeti.UpperHalfPlane.translationLength_eq_zero_of_not_isHyperbolic
        ((isHyperbolic_pslConjJ_iff g).not.mpr hg)]

/-- Every symmetry in `ModularTorusIsom` preserves `geodesicLength`. -/
theorem geodesicLength_isomActCurve (d : ModularTorusIsom) (c : ClosedCurve) :
    geodesicLength (isomActCurve d c) = geodesicLength c := by
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  rw [isomActCurve_mk, geodesicLength_mk, geodesicLength_mk]
  cases d with
  | r i => rw [isomConjGroup_coe_r, ProjectiveSpecialLinearGroup.translationLength_conj]
  | sr i =>
    rw [isomConjGroup_coe_sr, translationLength_pslConjJ,
      ProjectiveSpecialLinearGroup.translationLength_conj]

private theorem isHyperbolic_isomConjGroup_iff (d : ModularTorusIsom) (γ : modularTorusGroup) :
    TauCeti.UpperHalfPlane.IsHyperbolic ((isomConjGroup d γ : modularTorusGroup) : PSL(2, ℝ)) ↔
      TauCeti.UpperHalfPlane.IsHyperbolic (γ : PSL(2, ℝ)) := by
  have hconj : ∀ h x : PSL(2, ℝ), TauCeti.UpperHalfPlane.IsHyperbolic (h * x * h⁻¹) ↔
      TauCeti.UpperHalfPlane.IsHyperbolic x := fun h x ↦
    ⟨fun hx ↦ by simpa [mul_assoc] using TauCeti.UpperHalfPlane.isHyperbolic_conj h⁻¹ hx,
      TauCeti.UpperHalfPlane.isHyperbolic_conj h⟩
  cases d with
  | r i => rw [isomConjGroup_coe_r, hconj]
  | sr i => rw [isomConjGroup_coe_sr, isHyperbolic_pslConjJ_iff, hconj]

private theorem range_geodesicLine_hyperbolicAxis_isomConjGroup (d : ModularTorusIsom)
    {γ : modularTorusGroup} (hγ : TauCeti.UpperHalfPlane.IsHyperbolic (γ : PSL(2, ℝ))) :
    Set.range (TauCeti.UpperHalfPlane.geodesicLine
        (TauCeti.UpperHalfPlane.hyperbolicAxis ((isHyperbolic_isomConjGroup_iff d γ).mpr hγ))) =
      isomToPGL d • Set.range (TauCeti.UpperHalfPlane.geodesicLine
        (TauCeti.UpperHalfPlane.hyperbolicAxis hγ)) := by
  set a := TauCeti.UpperHalfPlane.hyperbolicAxis hγ
  let a' : PSL(2, ℝ) := match d with
    | .r i => psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ)) * a
    | .sr i => TauCeti.UpperHalfPlane.pslConjJ
        (psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ (i.val : ℤ)) * a)
  have hpt : ∀ t : ℝ, TauCeti.UpperHalfPlane.geodesicLine a' t =
      isomToPGL d • TauCeti.UpperHalfPlane.geodesicLine a t := fun t ↦ by
    cases d with
    | r i =>
      dsimp [a']
      rw [isomToPGL_r, UpperHalfPlane.toPGL_smul, TauCeti.UpperHalfPlane.smul_geodesicLine]
    | sr i =>
      dsimp [a']; rw [TauCeti.UpperHalfPlane.geodesicLine_pslConjJ, isomToPGL_sr, mul_smul,
        mk_J_smul, reflH_def, UpperHalfPlane.toPGL_smul, ← TauCeti.UpperHalfPlane.smul_geodesicLine]
  have hrange : Set.range (TauCeti.UpperHalfPlane.geodesicLine a') =
      isomToPGL d • Set.range (TauCeti.UpperHalfPlane.geodesicLine a) := by
    ext z; simp only [Set.mem_smul_set, Set.mem_range]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨_, ⟨t, rfl⟩, (hpt t).symm.trans ht⟩,
      fun ⟨_, ⟨t, rfl⟩, ht⟩ ↦ ⟨t, (hpt t).trans ht⟩⟩
  have hinv : ((isomConjGroup d γ : modularTorusGroup) : PSL(2, ℝ)) •
      Set.range (TauCeti.UpperHalfPlane.geodesicLine a') =
      Set.range (TauCeti.UpperHalfPlane.geodesicLine a') := by
    rw [hrange]
    have hcomm : ∀ S : Set ℍ, ((isomConjGroup d γ : modularTorusGroup) : PSL(2, ℝ)) •
        (isomToPGL d • S) = isomToPGL d • ((γ : PSL(2, ℝ)) • S) := fun S ↦ by
      ext z; simp only [Set.mem_smul_set]
      exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦
          ⟨(γ : PSL(2, ℝ)) • w, ⟨w, hw, rfl⟩, (isomToPGL_smul_smul d γ w).trans h⟩,
        fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦
          ⟨isomToPGL d • w, ⟨w, hw, rfl⟩, (isomToPGL_smul_smul d γ w).symm.trans h⟩⟩
    rw [hcomm, TauCeti.UpperHalfPlane.smul_range_geodesicLine_hyperbolicAxis hγ]
  rw [← TauCeti.UpperHalfPlane.range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq
    ((isHyperbolic_isomConjGroup_iff d γ).mpr hγ) hinv, hrange]

/-- `isomConjGroup d` preserves `IsSimpleHyperbolicElem`. -/
theorem isSimpleHyperbolicElem_isomConjGroup_iff (d : ModularTorusIsom) (γ : modularTorusGroup) :
    IsSimpleHyperbolicElem (isomConjGroup d γ) ↔ IsSimpleHyperbolicElem γ := by
  have fwd : ∀ (e : ModularTorusIsom) (x : modularTorusGroup),
      IsSimpleHyperbolicElem x → IsSimpleHyperbolicElem (isomConjGroup e x) := by
    intro e x hx_simp
    rw [isSimpleHyperbolicElem_def, isPrimitiveElem_def] at hx_simp ⊢
    rcases hx_simp with ⟨⟨h1, hpow⟩, hx, hax⟩
    refine ⟨⟨fun h ↦ h1 ((isomConjGroup e).injective (h.trans (map_one _).symm)),
      fun δ m hm hδ ↦ hpow ((isomConjGroup e).symm δ) m hm
        (by rw [← map_pow, hδ, MulEquiv.symm_apply_apply])⟩,
      (isHyperbolic_isomConjGroup_iff e x).mpr hx, fun g' ⟨z, hz1, hz2⟩ ↦ ?_⟩
    rw [range_geodesicLine_hyperbolicAxis_isomConjGroup e hx] at hz1 hz2
    obtain ⟨_, ⟨w1, hw1, hzw1⟩, h1⟩ := hz1; obtain ⟨w2, hw2, h2⟩ := hz2
    dsimp only at hzw1 h1 h2; subst hzw1
    set g := (isomConjGroup e).symm g'
    have hg' : isomConjGroup e g = g' := (isomConjGroup e).apply_symm_apply g'
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hax g ⟨w2, ⟨w1, hw1,
      MulAction.injective (isomToPGL e) (by
        change isomToPGL e • ((g : PSL(2, ℝ)) • w1) = isomToPGL e • w2
        rw [isomToPGL_smul_smul, hg', h1, h2])⟩, hw2⟩)
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, by rw [← map_zpow, hn, hg']⟩
  refine ⟨fun h ↦ ?_, fwd d γ⟩
  obtain ⟨k, hk⟩ := isConj_iff.mp (isomConjGroup_mul_isConj d⁻¹ d γ)
  rw [inv_mul_cancel, isomConjGroup_one] at hk
  exact (isSimpleHyperbolicElem_conj_iff k γ).mp (hk ▸ fwd d⁻¹ _ h)

/-- Every symmetry in `ModularTorusIsom` preserves `IsSimpleClosedGeodesic`. -/
theorem isSimpleClosedGeodesic_isomActCurve (d : ModularTorusIsom) (c : ClosedCurve) :
    IsSimpleClosedGeodesic (isomActCurve d c) ↔ IsSimpleClosedGeodesic c := by
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective c
  rw [isomActCurve_mk, isSimpleClosedGeodesic_mk, isSimpleClosedGeodesic_mk]
  exact isSimpleHyperbolicElem_isomConjGroup_iff d γ

end

end Papers.arxiv_2501_15550
