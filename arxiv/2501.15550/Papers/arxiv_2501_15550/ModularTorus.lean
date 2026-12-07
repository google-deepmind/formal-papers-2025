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
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Papers.arxiv_2501_15550.ModularTorusGroup
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

import PaperLib.Geometry.Hyperbolic.NECIsometry
import PaperLib.NumberTheory.Modular.LevelTwoDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

/-!
# The Modular Torus and Simple Closed Geodesics

Building on `ModularTorusGroup` (`Γ_ℳ = [PSL(2, ℤ), PSL(2, ℤ)] ≅ F_2`), this module formalizes
the hyperbolic geometry of the modular torus `ℳ = ℍ / Γ_ℳ`:
1. `ModularTorus := MulAction.orbitRel.Quotient modularTorusGroup ℍ`, covered by the ideal
   quadrilateral `fundQuad`, with free action and hyperbolic-vs-parabolic classification
   (`punctureLoop`).
2. `ClosedCurve`, hyperbolic `geodesicLength` (`geodesicLength_eq_theta`), and
   `IsSimpleClosedGeodesic` (equivalent to injectivity of the projected axis on
   `[0, translationLength γ)`).

The order-12 isometry group `ModularTorusIsom` is formalized in `ModularTorusIsom`.
All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise

public section

/-! ### 1. The Modular Torus `ModularTorus`, `fundQuad`, Free Action, and Element Classification -/

/-- The modular torus `ℳ = ℍ / Γ_ℳ` as the orbit-relation quotient of `ℍ` by
`modularTorusGroup`. -/
def ModularTorus : Type := MulAction.orbitRel.Quotient modularTorusGroup ℍ

/-- Topological space instance on `ModularTorus`. -/
instance instTopologicalSpaceModularTorus : TopologicalSpace ModularTorus :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient modularTorusGroup ℍ))

/-- Universal covering projection `ℍ → ModularTorus`. -/
noncomputable def modularTorusProj : ℍ → ModularTorus :=
  Quotient.mk (MulAction.orbitRel modularTorusGroup ℍ)

/-- `modularTorusProj` is invariant under the action of `modularTorusGroup`. -/
@[simp]
theorem modularTorusProj_smul (γ : modularTorusGroup) (z : ℍ) :
    modularTorusProj (γ • z) = modularTorusProj z :=
  Quotient.sound ⟨γ, rfl⟩

/-- Two points of `ℍ` project to the same point of `ModularTorus` iff they lie in the same
`modularTorusGroup`-orbit. -/
theorem modularTorusProj_eq_iff (z w : ℍ) :
    modularTorusProj z = modularTorusProj w ↔ ∃ γ : modularTorusGroup, γ • w = z :=
  Quotient.eq''

/-- `modularTorusProj` is surjective. -/
theorem modularTorusProj_surjective : Function.Surjective modularTorusProj :=
  Quotient.mk_surjective

/-- Descend a `modularTorusGroup`-invariant function `ℍ → α` to `ModularTorus → α`. -/
noncomputable def modularTorusLift {α : Type*} (f : ℍ → α)
    (hf : ∀ (γ : modularTorusGroup) (z : ℍ), f (γ • z) = f z) : ModularTorus → α :=
  Quotient.lift f fun _ z₂ ⟨γ, hγ⟩ ↦ hγ ▸ hf γ z₂

/-- Evaluation of `modularTorusLift` on `modularTorusProj z`. -/
@[simp]
theorem modularTorusLift_mk {α : Type*} (f : ℍ → α)
    (hf : ∀ (γ : modularTorusGroup) (z : ℍ), f (γ • z) = f z) (z : ℍ) :
    modularTorusLift f hf (modularTorusProj z) = f z := by rfl

/-- The closed ideal quadrilateral fundamental domain
`{z ∈ ℍ : -1 ≤ Re z ≤ 1, 1/4 ≤ (Re z - 1/2)² + Im z², 1/4 ≤ (Re z + 1/2)² + Im z²}`
for `modularTorusGroup`. -/
def fundQuad : Set ℍ :=
  {z : ℍ | -1 ≤ z.re ∧ z.re ≤ 1 ∧
    1 / 4 ≤ (z.re - 1 / 2) ^ 2 + z.im ^ 2 ∧
    1 / 4 ≤ (z.re + 1 / 2) ^ 2 + z.im ^ 2}

/-- Defining equation for `fundQuad`. -/
theorem fundQuad_def :
    fundQuad = {z : ℍ | -1 ≤ z.re ∧ z.re ≤ 1 ∧
      1 / 4 ≤ (z.re - 1 / 2) ^ 2 + z.im ^ 2 ∧
      1 / 4 ≤ (z.re + 1 / 2) ^ 2 + z.im ^ 2} := by rfl

/-- Membership characterization for `fundQuad`. -/
@[simp]
theorem mem_fundQuad_iff {z : ℍ} :
    z ∈ fundQuad ↔ -1 ≤ z.re ∧ z.re ≤ 1 ∧
      1 / 4 ≤ (z.re - 1 / 2) ^ 2 + z.im ^ 2 ∧
      1 / 4 ≤ (z.re + 1 / 2) ^ 2 + z.im ^ 2 := Iff.rfl

private theorem mem_fundQuad_iff_mem_fdSix {z : ℍ} : z ∈ fundQuad ↔ z ∈ ModularGroup.fdSix := by
  rw [mem_fundQuad_iff, ModularGroup.mem_fdSix_iff']; tauto

private theorem fd_subset_fdThree : ModularGroup.fd ⊆ ModularGroup.fdThree := fun z hz ↦ by
  rw [ModularGroup.mem_fdThree_iff]
  exact ⟨hz.1, (abs_le.mpr ⟨by linarith [(abs_le.mp hz.2).1], by linarith [(abs_le.mp hz.2).2]⟩)⟩

private theorem S_smul_mem_fundQuad_of_mem_fd {w : ℍ} (hw : w ∈ ModularGroup.fd) :
    (ModularGroup.S : PSL(2, ℤ)) • w ∈ fundQuad := by
  rw [mem_fundQuad_iff_mem_fdSix, pslMk_smul]
  exact ModularGroup.S_smul_mem_fdSix_of_mem_fdThree (fd_subset_fdThree hw)

private theorem T_smul_mem_fundQuad_of_mem_fd_re_nonpos {w : ℍ} (hw : w ∈ ModularGroup.fd)
    (hre : w.re ≤ 0) : (ModularGroup.T : PSL(2, ℤ)) • w ∈ fundQuad := by
  have hw_im : 3 / 4 ≤ w.im ^ 2 := by
    linarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hw]
  have hw_re : -(1 / 2) ≤ w.re := (abs_le.mp hw.2).1
  rw [pslMk_smul, UpperHalfPlane.modular_T_smul, mem_fundQuad_iff, UpperHalfPlane.vadd_re,
    UpperHalfPlane.vadd_im]
  exact ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

private theorem S_T_smul_mem_fundQuad_of_mem_fd_re_nonpos {w : ℍ} (hw : w ∈ ModularGroup.fd)
    (hre : w.re ≤ 0) :
    ((ModularGroup.S : PSL(2, ℤ)) * ModularGroup.T) • w ∈ fundQuad := by
  have hw_re : -(1 / 2) ≤ w.re := (abs_le.mp hw.2).1
  have hw_im : 3 / 4 ≤ w.im ^ 2 := by
    linarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hw]
  have hw1 : (ModularGroup.T • w) ∈ ModularGroup.fdThree := by
    rw [ModularGroup.mem_fdThree_iff', UpperHalfPlane.modular_T_smul, UpperHalfPlane.vadd_re,
      Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, UpperHalfPlane.vadd_re,
      UpperHalfPlane.vadd_im]
    exact ⟨by nlinarith, by linarith, by linarith⟩
  rw [mul_smul, pslMk_smul, pslMk_smul, mem_fundQuad_iff_mem_fdSix]
  exact ModularGroup.S_smul_mem_fdSix_of_mem_fdThree hw1

private theorem S_smul_bd_of_mem_fd {w : ℍ} (hw : w ∈ ModularGroup.fd) (hre : w.re ≤ 0) :
    0 < Complex.normSq (w : ℂ) ∧ 1 ≤ Complex.normSq (w : ℂ) ∧ -(1 / 2) ≤ w.re ∧
    (ModularGroup.S • w).re = -w.re / Complex.normSq (w : ℂ) ∧
    (ModularGroup.S • w).re ^ 2 + (ModularGroup.S • w).im ^ 2 = (Complex.normSq (w : ℂ))⁻¹ ∧
    0 ≤ (ModularGroup.S • w).re ∧ (ModularGroup.S • w).re ≤ 1 / 2 := by
  have h1 : 1 ≤ Complex.normSq (w : ℂ) := hw.1
  have hpos : 0 < Complex.normSq (w : ℂ) := by linarith
  have hw_re : -(1 / 2) ≤ w.re := (abs_le.mp hw.2).1
  have hSre : (ModularGroup.S • w).re = -w.re / Complex.normSq (w : ℂ) :=
    ModularGroup.re_S_smul w
  have hSn : (ModularGroup.S • w).re ^ 2 + (ModularGroup.S • w).im ^ 2 =
      (Complex.normSq (w : ℂ))⁻¹ := by
    have hns : Complex.normSq ((ModularGroup.S • w : ℍ) : ℂ) = (Complex.normSq (w : ℂ))⁻¹ := by
      rw [ModularGroup.coe_S_smul, Complex.normSq_div, Complex.normSq_neg, Complex.normSq_one,
        one_div]
    simpa [Complex.normSq_apply, sq] using hns
  refine ⟨hpos, h1, hw_re, hSre, hSn, ?_, ?_⟩
  · rw [hSre]; exact div_nonneg (by linarith) hpos.le
  · rw [hSre, div_le_iff₀ hpos]; linarith

private theorem T_inv_S_smul_mem_fundQuad_of_mem_fd_re_nonpos {w : ℍ} (hw : w ∈ ModularGroup.fd)
    (hre : w.re ≤ 0) :
    ((ModularGroup.T : PSL(2, ℤ))⁻¹ * ModularGroup.S) • w ∈ fundQuad := by
  obtain ⟨hpos, _, hw_re, hSre, hSn, hS0, hS1⟩ := S_smul_bd_of_mem_fd hw hre
  rw [mul_smul, ← QuotientGroup.mk_inv, pslMk_smul, pslMk_smul,
    show (ModularGroup.T⁻¹ : SL(2, ℤ)) = ModularGroup.T ^ (-1 : ℤ) from
      (_root_.zpow_neg_one _).symm,
    UpperHalfPlane.modular_T_zpow_smul, mem_fundQuad_iff, UpperHalfPlane.vadd_re,
    UpperHalfPlane.vadd_im]
  refine ⟨by push_cast; linarith, by push_cast; linarith, ?_, ?_⟩
  · have : (((-1 : ℤ) : ℝ) + (ModularGroup.S • w).re) - 1 / 2 ≤ -1 := by push_cast; linarith
    nlinarith [sq_nonneg (ModularGroup.S • w).im]
  · have h4 : ((((-1 : ℤ) : ℝ) + (ModularGroup.S • w).re) + 1 / 2) ^ 2 +
        (ModularGroup.S • w).im ^ 2 =
        ((ModularGroup.S • w).re ^ 2 + (ModularGroup.S • w).im ^ 2) -
          (ModularGroup.S • w).re + 1 / 4 := by push_cast; ring
    have hdiff : (Complex.normSq (w : ℂ))⁻¹ - -w.re / Complex.normSq (w : ℂ) =
        (1 + w.re) / Complex.normSq (w : ℂ) := by ring
    rw [h4, hSn, hSre, hdiff]
    linarith [div_nonneg (show 0 ≤ 1 + w.re by linarith) hpos.le]

private theorem S_T_inv_S_smul_mem_fundQuad_of_mem_fd_re_nonpos {w : ℍ} (hw : w ∈ ModularGroup.fd)
    (hre : w.re ≤ 0) :
    ((ModularGroup.S : PSL(2, ℤ)) * (ModularGroup.T : PSL(2, ℤ))⁻¹ * ModularGroup.S) • w ∈
      fundQuad := by
  obtain ⟨hpos, _, hw_re, hSre, hSn, hS0, hS1⟩ := S_smul_bd_of_mem_fd hw hre
  have hTiS : (ModularGroup.T⁻¹ • (ModularGroup.S • w)) ∈ ModularGroup.fdThree := by
    rw [ModularGroup.mem_fdThree_iff',
      show (ModularGroup.T⁻¹ : SL(2, ℤ)) = ModularGroup.T ^ (-1 : ℤ) from
        (_root_.zpow_neg_one _).symm,
      UpperHalfPlane.modular_T_zpow_smul, Complex.normSq_apply, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]
    have hcalc : (((-1 : ℤ) : ℝ) + (ModularGroup.S • w).re) *
          (((-1 : ℤ) : ℝ) + (ModularGroup.S • w).re) +
        (ModularGroup.S • w).im * (ModularGroup.S • w).im =
        ((ModularGroup.S • w).re ^ 2 + (ModularGroup.S • w).im ^ 2) -
          2 * (ModularGroup.S • w).re + 1 := by push_cast; ring
    have hdiff : (Complex.normSq (w : ℂ))⁻¹ - 2 * (-w.re / Complex.normSq (w : ℂ)) + 1 =
        (1 + 2 * w.re) / Complex.normSq (w : ℂ) + 1 := by ring
    refine ⟨?_, by push_cast; linarith, by push_cast; linarith⟩
    rw [hcalc, hSn, hSre, hdiff]
    linarith [div_nonneg (show 0 ≤ 1 + 2 * w.re by linarith) hpos.le]
  rw [mul_assoc, mul_smul, mul_smul, pslMk_smul, ← QuotientGroup.mk_inv, pslMk_smul, pslMk_smul,
    mem_fundQuad_iff_mem_fdSix]
  exact ModularGroup.S_smul_mem_fdSix_of_mem_fdThree hTiS

private theorem reflH_mem_fd {w : ℍ} (hw : w ∈ ModularGroup.fd) :
    TauCeti.UpperHalfPlane.imaginaryAxisReflection w ∈ ModularGroup.fd := by
  have hcoe : (TauCeti.UpperHalfPlane.imaginaryAxisReflection w : ℂ) = -star (w : ℂ) := by
    rw [TauCeti.UpperHalfPlane.imaginaryAxisReflection_apply, UpperHalfPlane.coe_J_smul]; rfl
  refine ⟨?_, ?_⟩
  · simpa [hcoe, Complex.normSq_neg, Complex.normSq_conj] using hw.1
  · simpa [TauCeti.UpperHalfPlane.imaginaryAxisReflection_re, abs_neg] using hw.2

private theorem reflH_mem_fundQuad_iff (w : ℍ) :
    TauCeti.UpperHalfPlane.imaginaryAxisReflection w ∈ fundQuad ↔ w ∈ fundQuad := by
  simp only [mem_fundQuad_iff, TauCeti.UpperHalfPlane.imaginaryAxisReflection_re,
    TauCeti.UpperHalfPlane.imaginaryAxisReflection_im]
  have h1 : (-w.re - 1 / 2) ^ 2 = (w.re + 1 / 2) ^ 2 := by ring
  have h2 : (-w.re + 1 / 2) ^ 2 = (w.re - 1 / 2) ^ 2 := by ring
  constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Congruence-conjugation `A ↦ J A J⁻¹` on `SL(2, ℤ)` (negating off-diagonal entries). -/
def reflSL2 (A : SL(2, ℤ)) : SL(2, ℤ) := Matrix.SpecialLinearGroup.conjJ A

/-- Defining equation for `reflSL2`. -/
theorem reflSL2_def (A : SL(2, ℤ)) : reflSL2 A = Matrix.SpecialLinearGroup.conjJ A := by rfl

/-- `reflSL2` swaps `genA` and `genB`. -/
theorem reflSL2_genA : reflSL2 genA = genB := by
  apply Subtype.ext
  rw [reflSL2_def, SpecialLinearGroup.coe_conjJ, coe_genA, coe_genB]
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `reflSL2` swaps `genB` and `genA`. -/
theorem reflSL2_genB : reflSL2 genB = genA := by
  apply Subtype.ext
  rw [reflSL2_def, SpecialLinearGroup.coe_conjJ, coe_genB, coe_genA]
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem sl2z_coe_mul (A B : SL(2, ℤ)) :
    ((A * B : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      (A : Matrix (Fin 2) (Fin 2) ℤ) * (B : Matrix (Fin 2) (Fin 2) ℤ) :=
  Matrix.SpecialLinearGroup.coe_mul A B

private theorem sl2z_coe_inv (A : SL(2, ℤ)) :
    ((A⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      (A : Matrix (Fin 2) (Fin 2) ℤ).adjugate :=
  Matrix.SpecialLinearGroup.coe_inv A

private theorem exists_coset_smul_mem_fundQuad_of_mem_fd_re_nonpos {w : ℍ}
    (hw : w ∈ ModularGroup.fd) (hre : w.re ≤ 0) (k : Multiplicative (ZMod 6)) :
    ∃ r : PSL(2, ℤ), psl2zToZMod6 r = k ∧ r • w ∈ fundQuad := by
  have hk : k = Multiplicative.ofAdd (Multiplicative.toAdd k) := (ofAdd_toAdd k).symm
  generalize Multiplicative.toAdd k = n at hk
  fin_cases n
  · refine ⟨1, by rw [map_one, hk]; rfl, ?_⟩
    rw [one_smul]
    exact mem_fundQuad_iff_mem_fdSix.mpr (ModularGroup.fdThree_subset_fdSix (fd_subset_fdThree hw))
  · exact ⟨ModularGroup.T, by rw [psl2zToZMod6_coe_T, hk]; rfl,
      T_smul_mem_fundQuad_of_mem_fd_re_nonpos hw hre⟩
  · exact ⟨(ModularGroup.T : PSL(2, ℤ))⁻¹ * ModularGroup.S,
      by rw [map_mul, map_inv, psl2zToZMod6_coe_T, psl2zToZMod6_coe_S, hk]; decide,
      T_inv_S_smul_mem_fundQuad_of_mem_fd_re_nonpos hw hre⟩
  · exact ⟨ModularGroup.S, by rw [psl2zToZMod6_coe_S, hk]; rfl,
      S_smul_mem_fundQuad_of_mem_fd hw⟩
  · exact ⟨(ModularGroup.S : PSL(2, ℤ)) * ModularGroup.T,
      by rw [map_mul, psl2zToZMod6_coe_S, psl2zToZMod6_coe_T, hk]; decide,
      S_T_smul_mem_fundQuad_of_mem_fd_re_nonpos hw hre⟩
  · exact ⟨(ModularGroup.S : PSL(2, ℤ)) * (ModularGroup.T : PSL(2, ℤ))⁻¹ * ModularGroup.S,
      by rw [map_mul, map_mul, map_inv, psl2zToZMod6_coe_S, psl2zToZMod6_coe_T, hk]; decide,
      S_T_inv_S_smul_mem_fundQuad_of_mem_fd_re_nonpos hw hre⟩

private theorem exists_coset_smul_mem_fundQuad_of_mem_fd {w : ℍ} (hw : w ∈ ModularGroup.fd)
    (c : Multiplicative (ZMod 6)) :
    ∃ r : PSL(2, ℤ), psl2zToZMod6 r = c ∧ r • w ∈ fundQuad := by
  rcases le_total w.re 0 with hwL | hwR
  · exact exists_coset_smul_mem_fundQuad_of_mem_fd_re_nonpos hw hwL c
  · let w' := TauCeti.UpperHalfPlane.imaginaryAxisReflection w
    have hw'_re : w'.re ≤ 0 := by
      rw [TauCeti.UpperHalfPlane.imaginaryAxisReflection_re]; linarith
    obtain ⟨r, hr, hrw'⟩ :=
      exists_coset_smul_mem_fundQuad_of_mem_fd_re_nonpos (reflH_mem_fd hw) hw'_re c⁻¹
    refine ⟨pslConjJℤ r, by rw [psl2zToZMod6_pslConjJℤ, hr, inv_inv], ?_⟩
    rw [← reflH_mem_fundQuad_iff]
    have hsmul : TauCeti.UpperHalfPlane.imaginaryAxisReflection (pslConjJℤ r • w) = r • w' := by
      rw [TauCeti.UpperHalfPlane.imaginaryAxisReflection_apply, ← UpperHalfPlane.psl2zToPSL2R_smul,
        TauCeti.UpperHalfPlane.J_smul_smul, psl2zToPSL2R_pslConjJℤ,
        TauCeti.UpperHalfPlane.pslConjJ_pslConjJ, UpperHalfPlane.psl2zToPSL2R_smul,
        ← TauCeti.UpperHalfPlane.imaginaryAxisReflection_apply]
    rwa [hsmul]

/-- Every point of `ℍ` can be moved into the ideal quadrilateral `fundQuad` by an element of
`modularTorusGroup`. -/
theorem exists_smul_mem_fundQuad (z : ℍ) : ∃ γ ∈ modularTorusGroup, γ • z ∈ fundQuad := by
  obtain ⟨g, hgz⟩ := ModularGroup.exists_smul_mem_fd z
  let gp : PSL(2, ℤ) := (g : PSL(2, ℤ))
  have hgpz : gp • z ∈ ModularGroup.fd := by simpa [gp, pslMk_smul] using hgz
  obtain ⟨r, hr, hrw⟩ := exists_coset_smul_mem_fundQuad_of_mem_fd hgpz (psl2zToZMod6 gp⁻¹)
  have hmem : r * gp ∈ modularTorusSubgroupZ := by
    rw [← psl2zToZMod6_ker, MonoidHom.mem_ker, map_mul, hr, map_inv, inv_mul_cancel]
  refine ⟨psl2zToPSL2R (r * gp), mem_modularTorusGroup_iff.mpr ⟨_, hmem, rfl⟩, ?_⟩
  rw [UpperHalfPlane.psl2zToPSL2R_smul, mul_smul]
  exact hrw

private theorem stabilizer_fd_pow_six_eq_one {B : SL(2, ℤ)} {w : ℍ}
    (hw : w ∈ ModularGroup.fd) (hBw : B • w = w) : (B : PSL(2, ℤ)) ^ 6 = 1 := by
  have pow6_of_mem : ∀ C ∈ ({1, -1, ModularGroup.S, -ModularGroup.S,
        ModularGroup.S * ModularGroup.T, -(ModularGroup.S * ModularGroup.T),
        ModularGroup.T⁻¹ * ModularGroup.S, -(ModularGroup.T⁻¹ * ModularGroup.S)} :
      Finset SL(2, ℤ)), (C : PSL(2, ℤ)) ^ 6 = 1 := by
    intro C hC
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
      SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
    fin_cases hC <;> [left; left; right; right; left; left; left; left] <;> decide
  by_cases hwI : w = UpperHalfPlane.I
  · subst hwI
    have hmem := ModularGroup.stabilizer_I.mp hBw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> exact pow6_of_mem _ (by simp)
  · by_cases hwρ : w = UpperHalfPlane.ρ
    · subst hwρ
      have hmem := ModularGroup.stabilizer_ρ.mp hBw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact pow6_of_mem _ (by simp)
    · by_cases hwρ' : w = (1 : ℝ) +ᵥ UpperHalfPlane.ρ
      · have hTB : (ModularGroup.T⁻¹ * B * ModularGroup.T) • UpperHalfPlane.ρ =
            UpperHalfPlane.ρ := by
          have hTρ : ModularGroup.T • UpperHalfPlane.ρ = (1 : ℝ) +ᵥ UpperHalfPlane.ρ :=
            UpperHalfPlane.modular_T_smul UpperHalfPlane.ρ
          rw [mul_smul, mul_smul, hTρ, ← hwρ', hBw, hwρ', ← hTρ, inv_smul_smul]
        have hpow : ((ModularGroup.T⁻¹ * B * ModularGroup.T : SL(2, ℤ)) : PSL(2, ℤ)) ^ 6 = 1 := by
          have hmem := ModularGroup.stabilizer_ρ.mp hTB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h | h | h | h <;> rw [h] <;> exact pow6_of_mem _ (by simp)
        have hconj : ((ModularGroup.T⁻¹ * B * ModularGroup.T : SL(2, ℤ)) : PSL(2, ℤ)) =
            (ModularGroup.T : PSL(2, ℤ))⁻¹ * (B : PSL(2, ℤ)) *
              ((ModularGroup.T : PSL(2, ℤ))⁻¹)⁻¹ := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_inv]
        rw [hconj, conj_pow, inv_inv] at hpow
        simpa [mul_assoc] using congrArg (fun x : PSL(2, ℤ) ↦
          (ModularGroup.T : PSL(2, ℤ)) * x * (ModularGroup.T : PSL(2, ℤ))⁻¹) hpow
      · rcases ModularGroup.stabilizer_of_ne hw hBw hwI hwρ hwρ' with rfl | rfl
        · simp
        · rw [Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one, one_pow]

/-- The action of `modularTorusGroup` on `ℍ` is free. -/
theorem modularTorusGroup_free_action {γ : modularTorusGroup} {z : ℍ}
    (h : (γ : PSL(2, ℝ)) • z = z) : γ = 1 := by
  obtain ⟨g, hg, hgz⟩ := mem_modularTorusGroup_iff.mp γ.2
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨k, hkw⟩ := ModularGroup.exists_smul_mem_fd z
  have hconj : (k * A * k⁻¹) • (k • z) = k • z := by
    rw [mul_smul, mul_smul, inv_smul_smul]
    have hAz : A • z = z := by
      rw [← hgz, UpperHalfPlane.psl2zToPSL2R_smul, pslMk_smul] at h; exact h
    rw [hAz]
  have hpow6 := stabilizer_fd_pow_six_eq_one hkw hconj
  have hA6 : (A : PSL(2, ℤ)) ^ 6 = 1 := by
    have hconj_psl : ((k * A * k⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) =
        (k : PSL(2, ℤ)) * (A : PSL(2, ℤ)) * (k : PSL(2, ℤ))⁻¹ := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [hconj_psl, conj_pow] at hpow6
    simpa [mul_assoc] using congrArg (fun x : PSL(2, ℤ) ↦
      (k : PSL(2, ℤ))⁻¹ * x * (k : PSL(2, ℤ))) hpow6
  have hg1 : (⟨(A : PSL(2, ℤ)), hg⟩ : modularTorusSubgroupZ) = 1 :=
    modularTorusSubgroupZ_torsionFree (by norm_num) (Subtype.ext hA6)
  apply Subtype.ext
  rw [← hgz, show (A : PSL(2, ℤ)) = 1 from congrArg Subtype.val hg1, map_one]; rfl

/-- `IsCancelSMul modularTorusGroup ℍ` instance from free action. -/
instance instIsCancelSMulModularTorusGroup : IsCancelSMul modularTorusGroup ℍ :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun _ _ h ↦ modularTorusGroup_free_action h

/-- The puncture loop `[a⁻¹, b⁻¹] = a⁻¹ b⁻¹ a b` in `modularTorusGroup`, lifting to `-T⁻⁶`. -/
noncomputable def punctureLoop : modularTorusGroup :=
  freeGroupEquivModularTorus
    ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1)

/-- Defining equation for `punctureLoop`. -/
theorem punctureLoop_def :
    punctureLoop = freeGroupEquivModularTorus
      ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1) := by rfl

/-- `punctureLoop` equals `upperRightHom (-6)` in `PSL(2, ℝ)`. -/
theorem punctureLoop_coe :
    (punctureLoop : PSL(2, ℝ)) = Matrix.ProjectiveSpecialLinearGroup.upperRightHom (-6) := by
  have h1 : (punctureLoop : PSL(2, ℝ)) =
      psl2zToPSL2R ((genA⁻¹ * genB⁻¹ * genA * genB : SL(2, ℤ)) : PSL(2, ℤ)) := by
    rw [punctureLoop_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv, Subgroup.coe_mul,
      Subgroup.coe_inv, freeGroupEquivModularTorus_of_zero, freeGroupEquivModularTorus_of_one,
      pslGenA_def, pslGenB_def]
  have hT6 : (genA⁻¹ * genB⁻¹ * genA * genB : SL(2, ℤ)) = -(ModularGroup.T ^ (-6 : ℤ)) := by
    apply Subtype.ext
    rw [genA_inv_mul_genB_inv_mul_genA_mul_genB, SpecialLinearGroup.coe_neg,
      ModularGroup.coe_T_zpow]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [h1, hT6, Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_zpow, map_zpow,
    TauCeti.UpperHalfPlane.psl2zToPSL2R_T, ← AddChar.map_zsmul_eq_zpow]
  simp

/-- Every nonzero power of `punctureLoop` is parabolic in `PSL(2, ℝ)`. -/
theorem isParabolic_punctureLoop_zpow {k : ℤ} (hk : k ≠ 0) :
    Matrix.ProjectiveSpecialLinearGroup.IsParabolic
      ((punctureLoop ^ k : modularTorusGroup) : PSL(2, ℝ)) := by
  rw [Subgroup.coe_zpow, punctureLoop_coe, ← AddChar.map_zsmul_eq_zpow,
    Matrix.ProjectiveSpecialLinearGroup.isParabolic_upperRightHom_iff]
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  simp [hkR]

/-- No power of `punctureLoop` is hyperbolic in `PSL(2, ℝ)`. -/
theorem not_isHyperbolic_punctureLoop_zpow (k : ℤ) :
    ¬ TauCeti.UpperHalfPlane.IsHyperbolic ((punctureLoop ^ k : modularTorusGroup) : PSL(2, ℝ)) := by
  rw [TauCeti.UpperHalfPlane.isHyperbolic_iff_pslIsHyperbolic]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact (isParabolic_punctureLoop_zpow hk).not_isHyperbolic

private theorem sl2z_conj_T_zpow_of_trace_two {A : SL(2, ℤ)}
    (htr : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 2) (hA : (A : PSL(2, ℤ)) ≠ 1) :
    ∃ (P : SL(2, ℤ)) (m : ℤ), m ≠ 0 ∧ A = P * ModularGroup.T ^ m * P⁻¹ := by
  set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  have had : a + d = 2 := by simpa [Matrix.trace_fin_two] using htr
  have hdet : a * d - b * c = 1 := SpecialLinearGroup.fin_two_mul_sub_mul_eq_one A
  have hd_eq : d = 2 - a := by omega
  have hbc : (a - 1) ^ 2 + b * c = 0 := by rw [hd_eq] at hdet; linarith
  by_cases hc0 : c = 0
  · have ha1 : a = 1 := by
      have : (a - 1) ^ 2 = 0 := by rw [hc0, mul_zero, add_zero] at hbc; exact hbc
      nlinarith
    have hd1 : d = 1 := by omega
    have hb0 : b ≠ 0 := fun hb0 ↦ hA (by
      have : A = 1 := Subtype.ext (by
        ext i j; fin_cases i <;> fin_cases j <;> simp_all [a, b, c, d])
      rw [this, QuotientGroup.mk_one])
    refine ⟨1, b, hb0, Subtype.ext ?_⟩
    rw [one_mul, inv_one, mul_one, ModularGroup.coe_T_zpow]
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha1, hc0, hd1]
  · set g : ℕ := Int.gcd (1 - a) c
    have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right (1 - a) hc0
    have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
    obtain ⟨u, hu⟩ := Int.gcd_dvd_left (1 - a) c
    obtain ⟨v, hv⟩ := Int.gcd_dvd_right (1 - a) c
    have hcop : IsCoprime u v := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hgcd : Int.gcd ((g : ℤ) * u) ((g : ℤ) * v) = g := by rw [← hu, ← hv]
      rw [Int.gcd_mul_left, Int.natAbs_natCast] at hgcd
      exact Nat.eq_of_mul_eq_mul_left hg_pos (hgcd.trans (mul_one g).symm)
    obtain ⟨p, q, hpq⟩ := hcop
    have hP_det : (Matrix.of ![![u, q], ![-v, p]]).det = 1 := by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; linarith
    let P : SL(2, ℤ) := ⟨Matrix.of ![![u, q], ![-v, p]], hP_det⟩
    have hAu : a * u + b * (-v) = u := by
      have hg_mul : (g : ℤ) * (a * u + b * (-v) - u) = 0 := by
        calc (g : ℤ) * (a * u + b * (-v) - u)
            = (a - 1) * ((g : ℤ) * u) - b * ((g : ℤ) * v) := by ring
          _ = (a - 1) * (1 - a) - b * c := by rw [← hu, ← hv]
          _ = -((a - 1) ^ 2 + b * c) := by ring
          _ = 0 := by rw [hbc, neg_zero]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hg_mul).resolve_left hg_ne)
    have hAv : c * u + d * (-v) = -v := by
      have hg_mul : (g : ℤ) * (c * u + d * (-v) - (-v)) = 0 := by
        calc (g : ℤ) * (c * u + d * (-v) - (-v))
            = c * ((g : ℤ) * u) - (d - 1) * ((g : ℤ) * v) := by ring
          _ = c * (1 - a) - (1 - a) * c := by rw [← hu, ← hv, hd_eq]; ring
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hg_mul).resolve_left hg_ne)
    let m : ℤ := p * q * (a - d) + p * p * b - q * q * c
    have hconj : P⁻¹ * A * P = ModularGroup.T ^ m := by
      apply Subtype.ext
      rw [sl2z_coe_mul, sl2z_coe_mul, sl2z_coe_inv, ModularGroup.coe_T_zpow]
      have hP00 : (P : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = u := rfl
      have hP01 : (P : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = q := rfl
      have hP10 : (P : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -v := rfl
      have hP11 : (P : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = p := rfl
      dsimp only [a, b, c, d] at had hAu hAv
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          Matrix.adjugate_fin_two, hP00, hP01, hP10, hP11, a, b, c, d, m]
      · linear_combination p * hAu - q * hAv + hpq
      · ring
      · linear_combination v * hAu + u * hAv
      · linear_combination ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
          (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 - 1) * hpq + had - p * hAu + q * hAv
    have hm0 : m ≠ 0 := by
      intro hm
      rw [hm, zpow_zero] at hconj
      apply hA
      have hA1 : A = 1 := by
        calc A = P * (P⁻¹ * A * P) * P⁻¹ := by group
          _ = P * 1 * P⁻¹ := by rw [hconj]
          _ = 1 := by group
      rw [hA1, QuotientGroup.mk_one]
    refine ⟨P, m, hm0, ?_⟩
    calc A = P * (P⁻¹ * A * P) * P⁻¹ := by group
      _ = P * ModularGroup.T ^ m * P⁻¹ := by rw [hconj]

/-- Every nontrivial element of `modularTorusGroup` is either hyperbolic in `PSL(2, ℝ)` or
conjugate inside `modularTorusGroup` to a nonzero power of `punctureLoop`. -/
theorem isHyperbolic_or_conj_zpow_punctureLoop {γ : modularTorusGroup} (hγ : γ ≠ 1) :
    TauCeti.UpperHalfPlane.IsHyperbolic (γ : PSL(2, ℝ)) ∨
      ∃ (h : modularTorusGroup) (k : ℤ), k ≠ 0 ∧ γ = h * punctureLoop ^ k * h⁻¹ := by
  obtain ⟨g, hg, hgz⟩ := mem_modularTorusGroup_iff.mp γ.2
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  have hAne : (A : PSL(2, ℤ)) ≠ 1 := fun h1 ↦ hγ (Subtype.ext (by rw [← hgz, h1, map_one]; rfl))
  rcases lt_or_ge 2 |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| with hgt | hle
  · left
    rw [← hgz, psl2zToPSL2R_mk, sl2zToPSL2R_apply]
    apply TauCeti.UpperHalfPlane.isHyperbolic_of_two_lt_abs_trace
    have htr : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).trace = ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by
      simp [Matrix.trace_fin_two]
    rw [htr]
    exact_mod_cast hgt
  · have htr_sq : (A : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 = 4 := by
      have hne_lt : ¬ |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| < 2 := by
        intro hlt
        let AR : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A
        have hltR : |(AR : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2 := by
          have : (AR : Matrix (Fin 2) (Fin 2) ℝ).trace =
              ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by
            simp [AR, Matrix.trace_fin_two]
          rw [this]; exact_mod_cast hlt
        have hmap : Matrix.SpecialLinearGroup.map (algebraMap ℝ ℝ) AR = AR := by
          ext i j; rfl
        have hell : (Matrix.SpecialLinearGroup.mapGL ℝ AR).IsElliptic := by
          change (Matrix.SpecialLinearGroup.mapGL ℝ AR).val.discr < 0
          rw [Matrix.discr_fin_two, Matrix.SpecialLinearGroup.mapGL_coe_matrix, hmap, AR.prop]
          nlinarith [sq_abs (AR : Matrix (Fin 2) (Fin 2) ℝ).trace,
            abs_nonneg (AR : Matrix (Fin 2) (Fin 2) ℝ).trace]
        have hdet_pos : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ AR).val.det := by
          rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, hmap, AR.prop]; exact zero_lt_one
        set z₀ : ℍ := UpperHalfPlane.fixedPt _ hell
        have hz₀ : (γ : PSL(2, ℝ)) • z₀ = z₀ := by
          rw [← hgz, psl2zToPSL2R_mk, sl2zToPSL2R_apply, pslMk_smul]
          exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hdet_pos hell).2 rfl
        exact hγ (modularTorusGroup_free_action hz₀)
      have habs : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| = 2 := le_antisymm hle (not_lt.mp hne_lt)
      rw [← sq_abs, habs]; norm_num
    have hcases : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 ∨
        (A : Matrix (Fin 2) (Fin 2) ℤ).trace = -2 := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
    let A' : SL(2, ℤ) := if (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 then A else -A
    have hA'_mk : (A' : PSL(2, ℤ)) = (A : PSL(2, ℤ)) := by
      dsimp [A']; split_ifs
      · rfl
      · exact Matrix.ProjectiveSpecialLinearGroup.mk_neg A
    have hA'_tr : (A' : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 := by
      dsimp [A']; split_ifs with h
      · exact h
      · rw [SpecialLinearGroup.coe_neg, Matrix.trace_neg]
        linarith [hcases.resolve_left h]
    obtain ⟨P, m, hm0, hA'_eq⟩ := sl2z_conj_T_zpow_of_trace_two hA'_tr (hA'_mk.symm ▸ hAne)
    have hT_mod : (ModularGroup.T : PSL(2, ℤ)) ^ m ∈ modularTorusSubgroupZ := by
      have hconj_psl : (A : PSL(2, ℤ)) =
          (P : PSL(2, ℤ)) * (ModularGroup.T : PSL(2, ℤ)) ^ m * (P : PSL(2, ℤ))⁻¹ := by
        rw [← hA'_mk, hA'_eq, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          QuotientGroup.mk_zpow]
      have hinv_conj : (P : PSL(2, ℤ))⁻¹ * (A : PSL(2, ℤ)) * (P : PSL(2, ℤ)) =
          (ModularGroup.T : PSL(2, ℤ)) ^ m := by rw [hconj_psl]; group
      rw [← hinv_conj]
      simpa only [inv_inv] using modularTorusSubgroupZ_normal.conj_mem _ hg (P : PSL(2, ℤ))⁻¹
    obtain ⟨k, rfl⟩ := (mem_modularTorusSubgroupZ_T_zpow_iff m).mp hT_mod
    have hk0 : (-k : ℤ) ≠ 0 := by
      intro h; apply hm0; have : k = 0 := by omega
      subst this; ring
    let r : ℤ := (Multiplicative.toAdd (psl2zToZMod6 (P : PSL(2, ℤ)))).val
    have hP_mem : (P : PSL(2, ℤ)) * (ModularGroup.T : PSL(2, ℤ)) ^ (-r : ℤ) ∈
        modularTorusSubgroupZ := by
      rw [← psl2zToZMod6_ker, MonoidHom.mem_ker, map_mul, map_zpow, psl2zToZMod6_coe_T,
        _root_.zpow_neg, zpow_natCast, ofAdd_one_pow_zmod6, ZMod.natCast_zmod_val, ofAdd_toAdd,
        mul_inv_cancel]
    let hZ : modularTorusSubgroupZ := ⟨_, hP_mem⟩
    let h : modularTorusGroup := ⟨psl2zToPSL2R hZ.1, mem_modularTorusGroup_iff.mpr ⟨_, hZ.2, rfl⟩⟩
    have hpunc_coe : (punctureLoop : PSL(2, ℝ)) =
        psl2zToPSL2R ((ModularGroup.T : PSL(2, ℤ)) ^ (-6 : ℤ)) := by
      rw [punctureLoop_coe, map_zpow, TauCeti.UpperHalfPlane.psl2zToPSL2R_T,
        ← AddChar.map_zsmul_eq_zpow]
      simp
    right
    refine ⟨h, -k, hk0, Subtype.ext ?_⟩
    have hpsl_A : (A : PSL(2, ℤ)) = (hZ : PSL(2, ℤ)) *
        ((ModularGroup.T : PSL(2, ℤ)) ^ (-6 : ℤ)) ^ (-k : ℤ) * (hZ : PSL(2, ℤ))⁻¹ := by
      have hcommT : (ModularGroup.T : PSL(2, ℤ)) ^ (-r : ℤ) *
          (ModularGroup.T : PSL(2, ℤ)) ^ (6 * k) *
          ((ModularGroup.T : PSL(2, ℤ)) ^ (-r : ℤ))⁻¹ =
          (ModularGroup.T : PSL(2, ℤ)) ^ (6 * k) := by
        rw [← _root_.zpow_add, add_comm (-r : ℤ), _root_.zpow_add, mul_inv_cancel_right]
      have hconj_psl : (A : PSL(2, ℤ)) =
          (P : PSL(2, ℤ)) * (ModularGroup.T : PSL(2, ℤ)) ^ (6 * k) * (P : PSL(2, ℤ))⁻¹ := by
        rw [← hA'_mk, hA'_eq, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          QuotientGroup.mk_zpow]
      rw [← _root_.zpow_mul, show (-6 : ℤ) * (-k : ℤ) = 6 * k by ring]
      dsimp [hZ]
      calc (A : PSL(2, ℤ)) = (P : PSL(2, ℤ)) * (ModularGroup.T : PSL(2, ℤ)) ^ (6 * k) *
            (P : PSL(2, ℤ))⁻¹ := hconj_psl
        _ = (P : PSL(2, ℤ)) * ((ModularGroup.T : PSL(2, ℤ)) ^ (-r : ℤ) *
              (ModularGroup.T : PSL(2, ℤ)) ^ (6 * k) *
              ((ModularGroup.T : PSL(2, ℤ)) ^ (-r : ℤ))⁻¹) * (P : PSL(2, ℤ))⁻¹ := by
              rw [hcommT]
        _ = ((P : PSL(2, ℤ)) * (ModularGroup.T : PSL(2, ℤ)) ^ (-r : ℤ)) *
              (ModularGroup.T : PSL(2, ℤ)) ^ (6 * k) *
              ((P : PSL(2, ℤ)) * (ModularGroup.T : PSL(2, ℤ)) ^ (-r : ℤ))⁻¹ := by group
    calc (γ : PSL(2, ℝ)) = psl2zToPSL2R (A : PSL(2, ℤ)) := hgz.symm
      _ = psl2zToPSL2R ((hZ : PSL(2, ℤ)) * ((ModularGroup.T : PSL(2, ℤ)) ^ (-6 : ℤ)) ^ (-k : ℤ) *
            (hZ : PSL(2, ℤ))⁻¹) := by rw [hpsl_A]
      _ = (h : PSL(2, ℝ)) * (punctureLoop : PSL(2, ℝ)) ^ (-k : ℤ) * (h : PSL(2, ℝ))⁻¹ := by
          simp only [map_mul, map_inv, map_zpow, hpunc_coe]; rfl
      _ = ((h * punctureLoop ^ (-k : ℤ) * h⁻¹ : modularTorusGroup) : PSL(2, ℝ)) := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow]

/-! ### 2. Closed curves, hyperbolic length, and simple closed geodesics -/

/-- Oriented closed curves on `ModularTorus`, identified with conjugacy classes in
`modularTorusGroup`. -/
abbrev ClosedCurve : Type := ConjClasses modularTorusGroup

/-- The hyperbolic geodesic length `ℓ_ℳ(c)` of a closed curve `c : ClosedCurve`. -/
noncomputable def geodesicLength : ClosedCurve → ℝ :=
  Quotient.lift
    (fun γ : modularTorusGroup ↦
      Matrix.ProjectiveSpecialLinearGroup.translationLength (γ : PSL(2, ℝ)))
    (fun a b hab ↦ by
      obtain ⟨c, rfl⟩ := isConj_iff.mp hab
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      exact (Matrix.ProjectiveSpecialLinearGroup.translationLength_conj
        (c : PSL(2, ℝ)) (a : PSL(2, ℝ))).symm)

/-- Evaluation of `geodesicLength` on `ConjClasses.mk γ`. -/
@[simp]
theorem geodesicLength_mk (γ : modularTorusGroup) :
    geodesicLength (ConjClasses.mk γ) =
      Matrix.ProjectiveSpecialLinearGroup.translationLength (γ : PSL(2, ℝ)) := by
  rw [geodesicLength, ← ConjClasses.quot_mk_eq_mk]

/-- `geodesicLength` coincides with `theta A = 2 arcosh(tr(A) / 2)` for any `SL(2, ℤ)` lift `A`
with `2 < tr(A)`. -/
theorem geodesicLength_eq_theta {γ : modularTorusGroup} {A : SL(2, ℤ)}
    (hA : psl2zToPSL2R (A : PSL(2, ℤ)) = (γ : PSL(2, ℝ)))
    (htr : 2 < (A : Matrix (Fin 2) (Fin 2) ℤ).trace) :
    geodesicLength (ConjClasses.mk γ) = theta A := by
  rw [geodesicLength_mk]
  let AR : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A
  have hAR : (AR : PSL(2, ℝ)) = (γ : PSL(2, ℝ)) := by
    rw [← hA, psl2zToPSL2R_mk, sl2zToPSL2R_apply]
  have htrR : (AR : Matrix (Fin 2) (Fin 2) ℝ).trace =
      ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by
    simp [AR, Matrix.trace_fin_two]
  have h2lt : 2 < |(AR : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    rw [htrR]
    have htr' : (2 : ℝ) < ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by exact_mod_cast htr
    exact htr'.trans_le (le_abs_self _)
  have hhyp : TauCeti.UpperHalfPlane.IsHyperbolic (γ : PSL(2, ℝ)) :=
    hAR ▸ TauCeti.UpperHalfPlane.isHyperbolic_of_two_lt_abs_trace h2lt
  have hcosh := TauCeti.UpperHalfPlane.abs_trace_eq_two_mul_cosh_half_translationLength hhyp hAR
  have hpos : (0 : ℝ) < ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by
    have : (2 : ℝ) < ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by exact_mod_cast htr
    linarith
  rw [htrR, abs_of_pos hpos] at hcosh
  have hhalf : ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) / 2 =
      Real.cosh (Matrix.ProjectiveSpecialLinearGroup.translationLength (γ : PSL(2, ℝ)) / 2) := by
    linarith
  rw [theta_def, hhalf, Real.arcosh_cosh
    (div_nonneg (Matrix.ProjectiveSpecialLinearGroup.translationLength_nonneg _) (by norm_num))]
  ring

/-- The puncture loop has geodesic length `0`. -/
theorem geodesicLength_punctureLoop : geodesicLength (ConjClasses.mk punctureLoop) = 0 := by
  rw [geodesicLength_mk]
  exact TauCeti.UpperHalfPlane.translationLength_eq_zero_of_not_isHyperbolic
    (by simpa using not_isHyperbolic_punctureLoop_zpow 1)

/-- An element `γ` of a group `G` is primitive if `γ ≠ 1` and it is not a proper power `δ ^ m`
(`2 ≤ m`). -/
def IsPrimitiveElem {G : Type*} [Group G] (γ : G) : Prop :=
  γ ≠ 1 ∧ ∀ δ : G, ∀ m : ℕ, 2 ≤ m → δ ^ m ≠ γ

/-- Defining equation for `IsPrimitiveElem`. -/
theorem isPrimitiveElem_def {G : Type*} [Group G] (γ : G) :
    IsPrimitiveElem γ ↔ γ ≠ 1 ∧ ∀ δ : G, ∀ m : ℕ, 2 ≤ m → δ ^ m ≠ γ := Iff.rfl

/-- An element `γ ∈ modularTorusGroup` represents a simple closed geodesic when it is primitive,
hyperbolic, and all translates of its axis in `ℍ` by elements outside `⟨γ⟩` are disjoint from
the axis. -/
def IsSimpleHyperbolicElem (γ : modularTorusGroup) : Prop :=
  IsPrimitiveElem γ ∧
    ∃ hγ : TauCeti.UpperHalfPlane.IsHyperbolic (γ : PSL(2, ℝ)),
      ∀ g : modularTorusGroup,
        ((g : PSL(2, ℝ)) •
          Set.range (TauCeti.UpperHalfPlane.geodesicLine
            (TauCeti.UpperHalfPlane.hyperbolicAxis hγ)) ∩
          Set.range (TauCeti.UpperHalfPlane.geodesicLine
            (TauCeti.UpperHalfPlane.hyperbolicAxis hγ))).Nonempty →
        g ∈ Subgroup.zpowers γ

/-- Defining equation for `IsSimpleHyperbolicElem`. -/
theorem isSimpleHyperbolicElem_def (γ : modularTorusGroup) :
    IsSimpleHyperbolicElem γ ↔
      IsPrimitiveElem γ ∧
        ∃ hγ : TauCeti.UpperHalfPlane.IsHyperbolic (γ : PSL(2, ℝ)),
          ∀ g : modularTorusGroup,
            ((g : PSL(2, ℝ)) •
              Set.range (TauCeti.UpperHalfPlane.geodesicLine
                (TauCeti.UpperHalfPlane.hyperbolicAxis hγ)) ∩
              Set.range (TauCeti.UpperHalfPlane.geodesicLine
                (TauCeti.UpperHalfPlane.hyperbolicAxis hγ))).Nonempty →
            g ∈ Subgroup.zpowers γ := Iff.rfl

private theorem psl_zpow_smul_geodesicLine {g : PSL(2, ℝ)}
    (hg : TauCeti.UpperHalfPlane.IsHyperbolic g) (n : ℤ) (t : ℝ) :
    (g ^ n) • TauCeti.UpperHalfPlane.geodesicLine (TauCeti.UpperHalfPlane.hyperbolicAxis hg) t =
      TauCeti.UpperHalfPlane.geodesicLine (TauCeti.UpperHalfPlane.hyperbolicAxis hg)
        (t + (n : ℝ) * TauCeti.UpperHalfPlane.translationLength hg) := by
  have hc : g = TauCeti.UpperHalfPlane.hyperbolicAxis hg *
      ((dilation (TauCeti.UpperHalfPlane.translationLength hg) : SL(2, ℝ)) : PSL(2, ℝ)) *
      (TauCeti.UpperHalfPlane.hyperbolicAxis hg)⁻¹ :=
    TauCeti.UpperHalfPlane.eq_conj_dilation_translationLength hg
  have hp : g ^ n = TauCeti.UpperHalfPlane.hyperbolicAxis hg *
      ((dilation ((n : ℝ) * TauCeti.UpperHalfPlane.translationLength hg) : SL(2, ℝ)) : PSL(2, ℝ)) *
      (TauCeti.UpperHalfPlane.hyperbolicAxis hg)⁻¹ := by
    conv_lhs => rw [hc]
    rw [conj_zpow, ← QuotientGroup.mk_zpow, Matrix.SpecialLinearGroup.dilation_zpow]
  rw [hp, mul_smul, mul_smul, TauCeti.UpperHalfPlane.smul_geodesicLine, inv_mul_cancel,
    TauCeti.UpperHalfPlane.smul_geodesicLine, mul_one, TauCeti.UpperHalfPlane.smul_geodesicLine,
    TauCeti.UpperHalfPlane.geodesicLine_mul_dilation, add_comm]

private theorem translationLength_eq_hypTranslationLength {g : PSL(2, ℝ)}
    (hg : TauCeti.UpperHalfPlane.IsHyperbolic g) :
    Matrix.ProjectiveSpecialLinearGroup.translationLength g =
      TauCeti.UpperHalfPlane.translationLength hg := by
  conv_lhs => rw [TauCeti.UpperHalfPlane.eq_conj_dilation_translationLength hg]
  rw [Matrix.ProjectiveSpecialLinearGroup.translationLength_conj_dilation,
    abs_of_pos (TauCeti.UpperHalfPlane.translationLength_pos hg)]

/-- `IsSimpleHyperbolicElem γ` holds iff the projected closed geodesic on `ModularTorus` is
injective on the half-open fundamental period `[0, ℓ)`. -/
theorem isSimpleHyperbolicElem_iff_injOn {γ : modularTorusGroup}
    (hγ : TauCeti.UpperHalfPlane.IsHyperbolic (γ : PSL(2, ℝ))) :
    IsSimpleHyperbolicElem γ ↔
      Set.InjOn
        (fun t : ℝ ↦ modularTorusProj
          (TauCeti.UpperHalfPlane.geodesicLine (TauCeti.UpperHalfPlane.hyperbolicAxis hγ) t))
        (Set.Ico 0 (Matrix.ProjectiveSpecialLinearGroup.translationLength (γ : PSL(2, ℝ)))) := by
  set a := TauCeti.UpperHalfPlane.hyperbolicAxis hγ
  set ℓ := TauCeti.UpperHalfPlane.translationLength hγ
  have hℓ_pos : 0 < ℓ := TauCeti.UpperHalfPlane.translationLength_pos hγ
  have hℓ_eq : Matrix.ProjectiveSpecialLinearGroup.translationLength (γ : PSL(2, ℝ)) = ℓ :=
    translationLength_eq_hypTranslationLength hγ
  rw [hℓ_eq, isSimpleHyperbolicElem_def]
  constructor
  · rintro ⟨_, _, haxis⟩ t₁ ht₁ t₂ ht₂ heq
    rw [modularTorusProj_eq_iff] at heq
    obtain ⟨g, hg⟩ := heq
    have hmem_z : g ∈ Subgroup.zpowers γ := haxis g ⟨_,
      ⟨TauCeti.UpperHalfPlane.geodesicLine a t₂, ⟨t₂, rfl⟩, rfl⟩, ⟨t₁, hg.symm⟩⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem_z
    rw [Subgroup.smul_def, Subgroup.coe_zpow, psl_zpow_smul_geodesicLine hγ] at hg
    have hteq : t₂ + (n : ℝ) * ℓ = t₁ := TauCeti.UpperHalfPlane.geodesicLine_injective a hg
    have hn0 : n = 0 := by
      by_contra hne
      have h1 : (n : ℝ) ≤ -1 ∨ 1 ≤ (n : ℝ) := by
        rcases lt_or_gt_of_ne hne with h | h
        · left; exact_mod_cast Int.le_sub_one_of_lt h
        · right; exact_mod_cast Int.add_one_le_of_lt h
      rcases h1 with hn_neg | hn_pos <;> nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    subst hn0; simp at hteq; exact hteq.symm
  · intro hinj
    have hγ1 : γ ≠ 1 := fun h1 ↦ by
      have : TauCeti.UpperHalfPlane.IsHyperbolic (1 : PSL(2, ℝ)) := by simpa [h1] using hγ
      exact (TauCeti.UpperHalfPlane.isHyperbolic_iff_pslIsHyperbolic 1).mp this |>
        Matrix.ProjectiveSpecialLinearGroup.not_isHyperbolic_one
    have haxis : ∀ g : modularTorusGroup,
        ((g : PSL(2, ℝ)) • Set.range (TauCeti.UpperHalfPlane.geodesicLine a) ∩
          Set.range (TauCeti.UpperHalfPlane.geodesicLine a)).Nonempty →
        g ∈ Subgroup.zpowers γ := by
      intro g ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, ⟨s, hs⟩⟩
      let k : ℤ := ⌊t / ℓ⌋
      let t₀ : ℝ := t - (k : ℝ) * ℓ
      have ht₀_mem : t₀ ∈ Set.Ico 0 ℓ := by
        have hfl := Int.floor_le (t / ℓ)
        have hlt := Int.lt_floor_add_one (t / ℓ)
        refine ⟨?_, ?_⟩
        · have : (k : ℝ) * ℓ ≤ t := by
            calc (k : ℝ) * ℓ ≤ (t / ℓ) * ℓ := mul_le_mul_of_nonneg_right hfl hℓ_pos.le
              _ = t := div_mul_cancel₀ t hℓ_pos.ne'
          dsimp [t₀]; linarith
        · have : t < ((k : ℝ) + 1) * ℓ := by
            calc t = (t / ℓ) * ℓ := (div_mul_cancel₀ t hℓ_pos.ne').symm
              _ < ((k : ℝ) + 1) * ℓ := mul_lt_mul_of_pos_right hlt hℓ_pos
          dsimp [t₀]; linarith
      let m : ℤ := ⌊s / ℓ⌋
      let s₀ : ℝ := s - (m : ℝ) * ℓ
      have hs₀_mem : s₀ ∈ Set.Ico 0 ℓ := by
        have hfl := Int.floor_le (s / ℓ)
        have hlt := Int.lt_floor_add_one (s / ℓ)
        refine ⟨?_, ?_⟩
        · have : (m : ℝ) * ℓ ≤ s := by
            calc (m : ℝ) * ℓ ≤ (s / ℓ) * ℓ := mul_le_mul_of_nonneg_right hfl hℓ_pos.le
              _ = s := div_mul_cancel₀ s hℓ_pos.ne'
          dsimp [s₀]; linarith
        · have : s < ((m : ℝ) + 1) * ℓ := by
            calc s = (s / ℓ) * ℓ := (div_mul_cancel₀ s hℓ_pos.ne').symm
              _ < ((m : ℝ) + 1) * ℓ := mul_lt_mul_of_pos_right hlt hℓ_pos
          dsimp [s₀]; linarith
      have hproj_eq : modularTorusProj (TauCeti.UpperHalfPlane.geodesicLine a s₀) =
          modularTorusProj (TauCeti.UpperHalfPlane.geodesicLine a t₀) := by
        rw [modularTorusProj_eq_iff]
        refine ⟨γ ^ (-m) * g * γ ^ k, ?_⟩
        rw [Subgroup.smul_def, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_zpow,
          Subgroup.coe_zpow, mul_smul, mul_smul, psl_zpow_smul_geodesicLine hγ]
        have hadd : t₀ + (k : ℝ) * ℓ = t := by dsimp [t₀]; ring
        dsimp only at hs
        rw [hadd, ← hs, psl_zpow_smul_geodesicLine hγ]
        congr 1; dsimp [s₀]; push_cast; ring
      have hs₀t₀ : s₀ = t₀ := hinj hs₀_mem ht₀_mem hproj_eq
      have hfix : (γ ^ (-m) * g * γ ^ k : modularTorusGroup) = 1 := by
        apply modularTorusGroup_free_action (z := TauCeti.UpperHalfPlane.geodesicLine a t₀)
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow, mul_smul,
          mul_smul, psl_zpow_smul_geodesicLine hγ]
        have hadd : t₀ + (k : ℝ) * ℓ = t := by dsimp [t₀]; ring
        dsimp only at hs
        rw [hadd, ← hs, psl_zpow_smul_geodesicLine hγ]
        congr 1; rw [← hs₀t₀]; dsimp [s₀]; push_cast; ring
      have hg_eq : g = γ ^ (m - k) := by
        calc g = γ ^ m * (γ ^ (-m) * g * γ ^ k) * γ ^ (-k) := by group
          _ = γ ^ m * 1 * γ ^ (-k) := by rw [hfix]
          _ = γ ^ (m - k) := by rw [mul_one, ← _root_.zpow_add, sub_eq_add_neg]
      exact Subgroup.mem_zpowers_iff.mpr ⟨m - k, hg_eq.symm⟩
    refine ⟨⟨hγ1, fun δ m hm hδm ↦ ?_⟩, hγ, haxis⟩
    have hcomm' : δ * γ = γ * δ := by
      calc δ * γ = δ * δ ^ m := by rw [hδm]
        _ = δ ^ m * δ := (Commute.self_pow δ m).eq
        _ = γ * δ := by rw [hδm]
    have hsmul_δ : (δ : PSL(2, ℝ)) • TauCeti.UpperHalfPlane.geodesicLine a 0 ∈
        Set.range (TauCeti.UpperHalfPlane.geodesicLine a) := by
      have hk : (γ : PSL(2, ℝ)) • Set.range (TauCeti.UpperHalfPlane.geodesicLine
            ((δ : PSL(2, ℝ)) * a)) =
          Set.range (TauCeti.UpperHalfPlane.geodesicLine ((δ : PSL(2, ℝ)) * a)) := by
        rw [← TauCeti.UpperHalfPlane.smul_range_geodesicLine, ← mul_smul, ← Subgroup.coe_mul,
          ← hcomm', Subgroup.coe_mul, mul_smul,
          TauCeti.UpperHalfPlane.smul_range_geodesicLine_hyperbolicAxis hγ]
      have hreq :=
        TauCeti.UpperHalfPlane.range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq hγ hk
      rw [← hreq, ← TauCeti.UpperHalfPlane.smul_range_geodesicLine]
      exact ⟨TauCeti.UpperHalfPlane.geodesicLine a 0, ⟨0, rfl⟩, rfl⟩
    have hδz : δ ∈ Subgroup.zpowers γ :=
      haxis δ ⟨_, ⟨TauCeti.UpperHalfPlane.geodesicLine a 0, ⟨0, rfl⟩, rfl⟩, hsmul_δ⟩
    obtain ⟨n, hn_eq⟩ := Subgroup.mem_zpowers_iff.mp hδz
    have hpow_z : γ ^ (n * (m : ℤ)) = γ ^ (1 : ℤ) := by
      calc γ ^ (n * (m : ℤ)) = (γ ^ n) ^ (m : ℤ) := zpow_mul γ n m
        _ = δ ^ m := by rw [hn_eq, zpow_natCast]
        _ = γ ^ (1 : ℤ) := by rw [hδm, zpow_one]
    have hsub1 : γ ^ (n * (m : ℤ) - 1) = 1 := by
      rw [_root_.zpow_sub, hpow_z, zpow_one, mul_inv_cancel]
    have hexp0 : n * (m : ℤ) - 1 = 0 := by
      by_contra hne0
      have hpos : 0 < (n * (m : ℤ) - 1).natAbs := Int.natAbs_pos.mpr hne0
      have hpow_nat : γ ^ (n * (m : ℤ) - 1).natAbs = 1 := by
        rcases Int.natAbs_eq (n * (m : ℤ) - 1) with hpos_eq | hneg_eq
        · have := hsub1; conv_lhs at this => rw [hpos_eq, zpow_natCast]
          exact this
        · have h1 : (γ ^ (n * (m : ℤ) - 1).natAbs)⁻¹ = 1 := by
            have := hsub1; conv_lhs at this => rw [hneg_eq, _root_.zpow_neg, zpow_natCast]
            exact this
          simpa using congrArg Inv.inv h1
      exact hγ1 (modularTorusGroup_torsionFree hpos hpow_nat)
    have hnm1 : n * (m : ℤ) = 1 := by omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hnm1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- `IsSimpleHyperbolicElem` is invariant under conjugation in `modularTorusGroup`. -/
theorem isSimpleHyperbolicElem_conj_iff (c γ : modularTorusGroup) :
    IsSimpleHyperbolicElem (c * γ * c⁻¹) ↔ IsSimpleHyperbolicElem γ := by
  have aux : ∀ k x : modularTorusGroup, IsSimpleHyperbolicElem x →
      IsSimpleHyperbolicElem (k * x * k⁻¹) := by
    intro k x ⟨hx_prim, hx_hyp, hx_ax⟩
    refine ⟨⟨fun h1 ↦ hx_prim.1 (by simpa [mul_assoc] using congrArg (fun u ↦ k⁻¹ * u * k) h1),
      fun δ m hm hδ ↦ ?_⟩, ?_⟩
    · apply hx_prim.2 (k⁻¹ * δ * k) m hm
      have hcp : (k⁻¹ * δ * k) ^ m = k⁻¹ * δ ^ m * k := by
        simpa [inv_inv] using (conj_pow (a := k⁻¹) (b := δ) :
          (k⁻¹ * δ * (k⁻¹)⁻¹) ^ m = k⁻¹ * δ ^ m * (k⁻¹)⁻¹)
      calc (k⁻¹ * δ * k) ^ m = k⁻¹ * δ ^ m * k := hcp
        _ = k⁻¹ * (k * x * k⁻¹) * k := by rw [hδ]
        _ = x := by group
    · have hconj_hyp : TauCeti.UpperHalfPlane.IsHyperbolic ((k * x * k⁻¹ : modularTorusGroup) :
          PSL(2, ℝ)) := by
        simpa [Subgroup.coe_mul, Subgroup.coe_inv] using
          TauCeti.UpperHalfPlane.isHyperbolic_conj (k : PSL(2, ℝ)) hx_hyp
      refine ⟨hconj_hyp, fun g ⟨z, hz1, hz2⟩ ↦ ?_⟩
      have hrange : Set.range (TauCeti.UpperHalfPlane.geodesicLine
            (TauCeti.UpperHalfPlane.hyperbolicAxis hconj_hyp)) =
          (k : PSL(2, ℝ)) • Set.range (TauCeti.UpperHalfPlane.geodesicLine
            (TauCeti.UpperHalfPlane.hyperbolicAxis hx_hyp)) := by
        simpa [Subgroup.coe_mul, Subgroup.coe_inv] using
          TauCeti.UpperHalfPlane.range_geodesicLine_hyperbolicAxis_conj (k : PSL(2, ℝ)) hx_hyp
      rw [hrange] at hz1 hz2
      obtain ⟨w1, hw1, rfl⟩ := hz1
      obtain ⟨w2, hw2, hw2_eq⟩ := hz2
      have hinter : (((k⁻¹ * g * k : modularTorusGroup) : PSL(2, ℝ)) •
          Set.range (TauCeti.UpperHalfPlane.geodesicLine
            (TauCeti.UpperHalfPlane.hyperbolicAxis hx_hyp)) ∩
          Set.range (TauCeti.UpperHalfPlane.geodesicLine
            (TauCeti.UpperHalfPlane.hyperbolicAxis hx_hyp))).Nonempty := by
        obtain ⟨u, hu, rfl⟩ := hw1
        refine ⟨w2, ⟨u, hu, ?_⟩, hw2⟩
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
        have hinv := congrArg ((k : PSL(2, ℝ))⁻¹ • ·) hw2_eq
        simpa [mul_smul, inv_smul_smul] using hinv.symm
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hx_ax (k⁻¹ * g * k) hinter)
      refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
      calc (k * x * k⁻¹) ^ n = k * x ^ n * k⁻¹ := conj_zpow
        _ = k * (k⁻¹ * g * k) * k⁻¹ := by rw [hn]
        _ = g := by group
  constructor
  · intro h
    have heq : c⁻¹ * (c * γ * c⁻¹) * (c⁻¹)⁻¹ = γ := by group
    exact heq ▸ aux c⁻¹ (c * γ * c⁻¹) h
  · exact aux c γ

/-- A closed curve `c : ClosedCurve` is a simple closed geodesic when its representatives satisfy
`IsSimpleHyperbolicElem`. -/
def IsSimpleClosedGeodesic (c : ClosedCurve) : Prop :=
  Quotient.liftOn c IsSimpleHyperbolicElem (fun a b hab ↦ by
    obtain ⟨k, rfl⟩ := isConj_iff.mp hab
    exact propext (isSimpleHyperbolicElem_conj_iff k a).symm)

/-- Characterization of `IsSimpleClosedGeodesic` on `ConjClasses.mk γ`. -/
@[simp]
theorem isSimpleClosedGeodesic_mk (γ : modularTorusGroup) :
    IsSimpleClosedGeodesic (ConjClasses.mk γ) ↔ IsSimpleHyperbolicElem γ := by
  rw [IsSimpleClosedGeodesic, ← ConjClasses.quot_mk_eq_mk]

end

end Papers.arxiv_2501_15550
