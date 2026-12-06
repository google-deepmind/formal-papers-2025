module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "A note on modular
   properties of non-principal and non-coprincipal admissible $C^{(1)}_2$-modules of integer
   level", arXiv:2512.10556, https://arxiv.org/abs/2512.10556. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.Sl2Grading
public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.RootSystem.Base
public import Papers.arxiv_2512_10556.C2AffineRootSystem
public import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
public import TauCeti.Algebra.Lie.Symplectic.Basic
public import TauCeti.Algebra.Lie.Symplectic.Coordinates
public import TauCeti.Algebra.Lie.Symplectic.Killing

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Weights.Basic

/-!
# Concrete $\mathfrak{sp}_4(\mathbb{C})$ Realization of $C_2$ and the Minimal $\mathfrak{sl}_2$

This module realizes $\overline{\mathfrak{g}} = \mathfrak{sp}_4(\mathbb{C})$ on the canonical
carrier `LieAlgebra.Symplectic.sp (Fin 2) ℂ`, constructs its diagonal Cartan subalgebra
`sp4Cartan`, proves the Killing, Cartan, and triangularizability properties, identifies
`sp4Cartan` isometrically with the finite part of `C2Cartan` from `C2AffineRootSystem`, constructs
the minimal $\mathfrak{sl}_2$-triple `(2 • sp4MinX, sp4MinE, sp4MinF)` associated with the highest
root $\theta = 2\alpha_1 + \alpha_2$, builds the explicit root base `sp4Base`, and computes all
graded pieces, root sets, centralizer dimensions, balanced half-root partitions, and quadratic
forms used in Wakimoto's $W$-algebra reduction (`arXiv:2512.10556`).

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_10556

open LieAlgebra LieModule Module Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The symplectic Lie algebra `sp₄(ℂ)`, normalized form, and Cartan subalgebra -/

/-- The finite simple Lie algebra `sp₄(ℂ)` on the canonical symplectic carrier. -/
abbrev Sp4 := LieAlgebra.Symplectic.sp (Fin 2) ℂ

/-- Normalized invariant bilinear form `(X | Y) = tr(XY)` on `sp₄(ℂ)`, equal to `(1/6) κ(X, Y)`. -/
def sp4Inner : LinearMap.BilinForm ℂ Sp4 :=
  LinearMap.mk₂ ℂ
    (fun X Y : Sp4 ↦ (X.val * Y.val).trace)
    (fun X Y Z ↦ by simp [add_mul, Matrix.trace_add])
    (fun c X Y ↦ by simp [Matrix.trace_smul])
    (fun X Y Z ↦ by simp [mul_add, Matrix.trace_add])
    (fun c X Y ↦ by simp [Matrix.trace_smul])

theorem sp4Inner_def (X Y : Sp4) : sp4Inner X Y = (X.val * Y.val).trace := by rfl

@[simp]
theorem sp4Inner_apply (X Y : Sp4) : sp4Inner X Y = (X.val * Y.val).trace := by rfl

/-- The normalized form equals `(1/6)` times the Killing form of `sp₄(ℂ)`. -/
theorem sp4Inner_eq_killingForm (X Y : Sp4) :
    sp4Inner X Y = (1 / 6 : ℂ) * killingForm ℂ Sp4 X Y := by
  rw [LieAlgebra.Symplectic.killingForm_apply, sp4Inner_apply]
  simp only [Fintype.card_fin]; push_cast; ring

/-- `sp₄(ℂ)` has non-degenerate Killing form. -/
theorem isKilling_sp4 : LieAlgebra.IsKilling ℂ Sp4 :=
  (LieAlgebra.hasTrivialRadical_iff_isKilling (R := ℂ) (L := Sp4)).mp inferInstance

attribute [local instance] isKilling_sp4

/-- `sp₄(ℂ)` has complex dimension `10`. -/
theorem finrank_sp4 : Module.finrank ℂ Sp4 = 10 := by
  rw [Module.finrank_eq_card_basis (TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin 2) ℂ)]
  decide

/-- The `i`-th diagonal Cartan generator `E_{i,i} - E_{2+i,2+i}` of `sp₄(ℂ)`. -/
def hEps (i : Fin 2) : Sp4 :=
  ⟨Matrix.single (.inl i) (.inl i) 1 - Matrix.single (.inr i) (.inr i) 1,
    Matrix.single_inl_inl_sub_single_inr_inr_mem_sp i i⟩

theorem hEps_val (i : Fin 2) :
    (hEps i).val = Matrix.single (.inl i) (.inl i) 1 - Matrix.single (.inr i) (.inr i) 1 := by rfl

/-- The diagonal Cartan subalgebra of `sp₄(ℂ)`. -/
def sp4Cartan : LieSubalgebra ℂ Sp4 :=
  (TauCeti.diagonalCartan ℂ (Fin 2 ⊕ Fin 2)).comap Sp4.incl

theorem sp4Cartan_def :
    sp4Cartan = (TauCeti.diagonalCartan ℂ (Fin 2 ⊕ Fin 2)).comap Sp4.incl := by rfl

@[simp]
theorem mem_sp4Cartan_iff {X : Sp4} : X ∈ sp4Cartan ↔ X.val.IsDiag :=
  TauCeti.mem_diagonalCartan_iff_isDiag

private lemma hEps_mem_sp4Cartan (i : Fin 2) : hEps i ∈ sp4Cartan := by
  rw [mem_sp4Cartan_iff, hEps_val]
  intro a b hab
  rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;> fin_cases i <;>
    simp_all

private lemma sp4Cartan_isLieAbelian : IsLieAbelian sp4Cartan where
  trivial X Y := Subtype.ext <| Subtype.ext <| by
    simpa using TauCeti.lie_eq_zero_of_isDiag (mem_sp4Cartan_iff.mp X.2)
      (mem_sp4Cartan_iff.mp Y.2)

attribute [local instance] sp4Cartan_isLieAbelian

/-- The diagonal Cartan subalgebra of `sp₄(ℂ)` is abelian. -/
theorem isLieAbelian_sp4Cartan : IsLieAbelian sp4Cartan := inferInstance

/-- Explicit basis vectors of `sp₄(ℂ)` as simultaneous eigenvectors of `sp4Cartan`. -/
private def rootVec (p : TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin 2)) : Sp4 :=
  TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin 2) ℂ p

private lemma val_lie_of_mem_sp4Cartan (H : sp4Cartan) (Y : Sp4) (a b : Fin 2 ⊕ Fin 2) :
    (⁅(H : Sp4), Y⁆ : Sp4).val a b = (H.val.val a a - H.val.val b b) * Y.val a b := by
  rw [LieSubalgebra.coe_bracket]
  exact TauCeti.lie_apply_of_mem_diagonalCartan
    (TauCeti.mem_diagonalCartan_iff_isDiag.mpr (mem_sp4Cartan_iff.mp H.2)) Y.val a b

private lemma val_inr_inr_of_sp4Cartan (H : sp4Cartan) (i : Fin 2) :
    H.val.val (.inr i) (.inr i) = -H.val.val (.inl i) (.inl i) :=
  ((Matrix.mem_symplecticLieAlgebra_iff H.val.val).mp H.val.2).2.2 i i

/-- Linear coordinate map `sp4Cartan ≃ₗ[ℂ] (Fin 2 → ℂ)` reading upper-left diagonal entries. -/
private def sp4CartanCoordEquiv : sp4Cartan ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun H i := H.val.val (.inl i) (.inl i)
  invFun d :=
    ⟨d 0 • hEps 0 + d 1 • hEps 1,
      sp4Cartan.add_mem (sp4Cartan.smul_mem _ (hEps_mem_sp4Cartan 0))
        (sp4Cartan.smul_mem _ (hEps_mem_sp4Cartan 1))⟩
  left_inv H := by
    apply Subtype.ext; apply Subtype.ext; ext a b
    have hd := mem_sp4Cartan_iff.mp H.2
    by_cases hab : a = b
    · subst hab
      rcases a with i | i <;> fin_cases i <;> simp [hEps_val, val_inr_inr_of_sp4Cartan]
    · rw [hd hab]
      rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
        simp_all [hEps_val]
  right_inv d := by funext i; fin_cases i <;> simp [hEps_val]
  map_add' X Y := by funext i; rfl
  map_smul' c X := by funext i; rfl

/-- The diagonal Cartan subalgebra of `sp₄(ℂ)` has dimension `2`. -/
theorem finrank_sp4Cartan : Module.finrank ℂ sp4Cartan = 2 := by
  rw [LinearEquiv.finrank_eq sp4CartanCoordEquiv, Module.finrank_fin_fun]

private lemma sp4Cartan_eq_expansion (H : sp4Cartan) :
    (H : Sp4) = H.val.val (.inl 0) (.inl 0) • hEps 0 + H.val.val (.inl 1) (.inl 1) • hEps 1 :=
  congrArg Subtype.val (sp4CartanCoordEquiv.left_inv H).symm

/-- Weight functional `H ↦ c₀ H₀₀ + c₁ H₁₁` on `sp4Cartan`. -/
private def diagWeight (c₀ c₁ : ℂ) : sp4Cartan → ℂ :=
  fun H ↦ c₀ * H.val.val (.inl 0) (.inl 0) + c₁ * H.val.val (.inl 1) (.inl 1)

private lemma lie_rootVec_of_eq (p : TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin 2))
    (c₀ c₁ : ℂ)
    (h : ∀ (H : sp4Cartan) (a b : Fin 2 ⊕ Fin 2),
      (H.val.val a a - H.val.val b b) * (rootVec p).val a b =
        diagWeight c₀ c₁ H * (rootVec p).val a b) :
    ∀ H : sp4Cartan, ⁅(H : Sp4), rootVec p⁆ = diagWeight c₀ c₁ H • rootVec p := fun H ↦ by
  apply Subtype.ext; ext a b; rw [val_lie_of_mem_sp4Cartan]; exact h H a b

private lemma diagWeight_rootEntry (p : TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin 2)) :
    ∃ c₀ c₁ : ℂ, ∀ H : sp4Cartan, ⁅(H : Sp4), rootVec p⁆ = diagWeight c₀ c₁ H • rootVec p := by
  rcases p with ⟨i, j⟩ | (q | q)
  · fin_cases i <;> fin_cases j
    · refine ⟨0, 0, lie_rootVec_of_eq _ 0 0 fun H a b ↦ ?_⟩
      rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan]
    · refine ⟨1, -1, lie_rootVec_of_eq _ 1 (-1) fun H a b ↦ ?_⟩
      rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan] <;> ring
    · refine ⟨-1, 1, lie_rootVec_of_eq _ (-1) 1 fun H a b ↦ ?_⟩
      rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan]; ring
    · refine ⟨0, 0, lie_rootVec_of_eq _ 0 0 fun H a b ↦ ?_⟩
      rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan]
  · induction q using Sym2.inductionOn with | _ i j =>
    fin_cases i <;> fin_cases j
    · refine ⟨2, 0, lie_rootVec_of_eq _ 2 0 fun H a b ↦ ?_⟩
      rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan]; ring
    · refine ⟨1, 1, lie_rootVec_of_eq _ 1 1 fun H a b ↦ ?_⟩
      rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan]; ring
    · refine ⟨1, 1, lie_rootVec_of_eq _ 1 1 fun H a b ↦ ?_⟩
      rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan]; ring
    · refine ⟨0, 2, lie_rootVec_of_eq _ 0 2 fun H a b ↦ ?_⟩
      rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan]; ring
  · induction q using Sym2.inductionOn with | _ i j =>
    fin_cases i <;> fin_cases j
    · refine ⟨-2, 0, lie_rootVec_of_eq _ (-2) 0 fun H a b ↦ ?_⟩
      rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan]; ring
    · refine ⟨-1, -1, lie_rootVec_of_eq _ (-1) (-1) fun H a b ↦ ?_⟩
      rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan] <;> ring
    · refine ⟨-1, -1, lie_rootVec_of_eq _ (-1) (-1) fun H a b ↦ ?_⟩
      rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan] <;> ring
    · refine ⟨0, -2, lie_rootVec_of_eq _ 0 (-2) fun H a b ↦ ?_⟩
      rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
        simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan]; ring

/-- `sp4Cartan` is a Cartan subalgebra of `sp₄(ℂ)`. -/
theorem isCartanSubalgebra_sp4Cartan : sp4Cartan.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun X hX ↦ ?_) (LieSubalgebra.le_normalizer _)
    have hdiag (H : sp4Cartan) : (⁅(H : Sp4), X⁆ : Sp4).val.IsDiag :=
      mem_sp4Cartan_iff.mp ((LieSubalgebra.mem_normalizer_iff' sp4Cartan X).mp hX H H.2)
    let D : sp4Cartan := ⟨(2 : ℂ) • hEps 0 + hEps 1,
      sp4Cartan.add_mem (sp4Cartan.smul_mem _ (hEps_mem_sp4Cartan 0)) (hEps_mem_sp4Cartan 1)⟩
    refine mem_sp4Cartan_iff.mpr fun a b hab ↦ ?_
    have hzero : (⁅(D : Sp4), X⁆ : Sp4).val a b = 0 := hdiag D hab
    rw [val_lie_of_mem_sp4Cartan] at hzero
    have hne : D.val.val a a - D.val.val b b ≠ 0 := by
      rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hab | (simp [D, hEps_val]; done) | (simp [D, hEps_val]; norm_num)
    exact (mul_eq_zero.mp hzero).resolve_left hne

attribute [local instance] isCartanSubalgebra_sp4Cartan

/-- `sp4Cartan` is a splitting Cartan subalgebra of `sp₄(ℂ)`. -/
theorem isTriangularizable_sp4Cartan : LieModule.IsTriangularizable ℂ sp4Cartan Sp4 where
  maxGenEigenspace_eq_top H := by
    refine eq_top_iff.mpr fun Y _ ↦ ?_
    rw [← (TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin 2) ℂ).sum_repr Y]
    refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨c₀, c₁, hp⟩ := diagWeight_rootEntry p
    refine Submodule.mem_iSup_of_mem (diagWeight c₀ c₁ H) ?_
    refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, ?_⟩
    simp only [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
      LieSubalgebra.coe_bracket_of_module]
    exact sub_eq_zero.mpr (hp H)

attribute [local instance] isTriangularizable_sp4Cartan

/-! ### Isometric identification with the finite Cartan of `C₂⁽¹⁾` -/

/-- The Cartan element `H_{α₁} = (1/2)(hEps 0 - hEps 1)` corresponding to `α₁`. -/
def sp4CartanH_α₁ : sp4Cartan :=
  ⟨(1 / 2 : ℂ) • (hEps 0 - hEps 1),
    sp4Cartan.smul_mem _ (sp4Cartan.sub_mem (hEps_mem_sp4Cartan 0) (hEps_mem_sp4Cartan 1))⟩

/-- The Cartan element `H_{α₂} = hEps 1` corresponding to `α₂`. -/
def sp4CartanH_α₂ : sp4Cartan := ⟨hEps 1, hEps_mem_sp4Cartan 1⟩

/-- The Cartan element `H_{α₁+α₂} = (1/2)(hEps 0 + hEps 1)` corresponding to `α₁ + α₂`. -/
def sp4CartanH_α₁₂ : sp4Cartan :=
  ⟨(1 / 2 : ℂ) • (hEps 0 + hEps 1),
    sp4Cartan.smul_mem _ (sp4Cartan.add_mem (hEps_mem_sp4Cartan 0) (hEps_mem_sp4Cartan 1))⟩

/-- The Cartan element `H_θ = hEps 0` corresponding to `θ = 2 α₁ + α₂`. -/
def sp4CartanH_θ : sp4Cartan := ⟨hEps 0, hEps_mem_sp4Cartan 0⟩

/-- Linear isometric equivalence `(Fin 2 → ℂ) ≃ₗ[ℂ] sp4Cartan` identifying the finite Cartan
`ℂ · α₁ ⊕ ℂ · (α₁ + α₂)` of `C2Cartan` with `sp4Cartan`. -/
def c2FiniteToSp4Cartan : (Fin 2 → ℂ) ≃ₗ[ℂ] sp4Cartan where
  toFun v := v 0 • sp4CartanH_α₁ + v 1 • sp4CartanH_α₁₂
  invFun H := ![H.val.val (.inl 0) (.inl 0) - H.val.val (.inl 1) (.inl 1),
    H.val.val (.inl 0) (.inl 0) + H.val.val (.inl 1) (.inl 1)]
  left_inv v := by
    funext i; fin_cases i <;> simp [sp4CartanH_α₁, sp4CartanH_α₁₂, hEps_val] <;> ring
  right_inv H := by
    apply Subtype.ext; apply Subtype.ext; ext a b
    have hd := mem_sp4Cartan_iff.mp H.2
    by_cases hab : a = b
    · subst hab
      rcases a with i | i <;> fin_cases i <;>
        simp [sp4CartanH_α₁, sp4CartanH_α₁₂, hEps_val, val_inr_inr_of_sp4Cartan] <;> ring
    · rw [hd hab]
      rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
        simp_all [sp4CartanH_α₁, sp4CartanH_α₁₂, hEps_val]
  map_add' v w := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

private lemma sp4Inner_sp4Cartan (X Y : sp4Cartan) :
    sp4Inner (X : Sp4) (Y : Sp4) =
      2 * (X.val.val (.inl 0) (.inl 0) * Y.val.val (.inl 0) (.inl 0) +
        X.val.val (.inl 1) (.inl 1) * Y.val.val (.inl 1) (.inl 1)) := by
  have hXd := mem_sp4Cartan_iff.mp X.2
  have hzero : ∀ a b : Fin 2 ⊕ Fin 2, a ≠ b → X.val.val a b = 0 := fun _ _ h ↦ hXd h
  rw [sp4Inner_apply, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [hzero (.inl 0) (.inl 1) (by decide), hzero (.inl 0) (.inr 0) (by decide),
    hzero (.inl 0) (.inr 1) (by decide), hzero (.inl 1) (.inl 0) (by decide),
    hzero (.inl 1) (.inr 0) (by decide), hzero (.inl 1) (.inr 1) (by decide),
    hzero (.inr 0) (.inl 0) (by decide), hzero (.inr 0) (.inl 1) (by decide),
    hzero (.inr 0) (.inr 1) (by decide), hzero (.inr 1) (.inl 0) (by decide),
    hzero (.inr 1) (.inl 1) (by decide), hzero (.inr 1) (.inr 0) (by decide),
    zero_mul, add_zero, zero_add, val_inr_inr_of_sp4Cartan]
  ring

/-- `c2FiniteToSp4Cartan` is an isometry between the finite Cartan of `C2Cartan` and `sp4Cartan`. -/
theorem sp4Inner_c2FiniteToSp4Cartan (v w : Fin 2 → ℂ) :
    sp4Inner (c2FiniteToSp4Cartan v : Sp4) (c2FiniteToSp4Cartan w : Sp4) =
      c2Inner (0, v, 0) (0, w, 0) := by
  rw [sp4Inner_sp4Cartan, c2Inner_apply]
  simp [c2FiniteToSp4Cartan, sp4CartanH_α₁, sp4CartanH_α₁₂, hEps_val]
  ring

theorem c2FiniteToSp4Cartan_α₁ : c2FiniteToSp4Cartan α₁.2.1 = sp4CartanH_α₁ := by
  simp [c2FiniteToSp4Cartan, α₁_def]

theorem c2FiniteToSp4Cartan_α₂ : c2FiniteToSp4Cartan α₂.2.1 = sp4CartanH_α₂ := by
  apply Subtype.ext; apply Subtype.ext; ext a b
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [c2FiniteToSp4Cartan, α₂_def, sp4CartanH_α₁, sp4CartanH_α₁₂, sp4CartanH_α₂, hEps_val] <;>
    ring

theorem c2FiniteToSp4Cartan_α₁₂ : c2FiniteToSp4Cartan α₁₂.2.1 = sp4CartanH_α₁₂ := by
  simp [c2FiniteToSp4Cartan, α₁₂_eq]

theorem c2FiniteToSp4Cartan_θ : c2FiniteToSp4Cartan θ.2.1 = sp4CartanH_θ := by
  apply Subtype.ext; apply Subtype.ext; ext a b
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [c2FiniteToSp4Cartan, θ_eq, sp4CartanH_α₁, sp4CartanH_α₁₂, sp4CartanH_θ, hEps_val] <;>
    ring

/-! ### The minimal `sl₂`-triple attached to the highest root `θ` -/

/-- The grading element `x = (1/2) H_θ = (1/2) hEps 0` in `sp4Cartan`. -/
def sp4MinX : sp4Cartan := (1 / 2 : ℂ) • sp4CartanH_θ

/-- The minimal nilpotent raising element `e = E_{0, 2}` (highest root vector `e_θ`). -/
def sp4MinE : Sp4 :=
  ⟨Matrix.single (.inl 0) (.inr 0) 1, Matrix.single_inl_inr_mem_sp 0⟩

/-- The minimal nilpotent lowering element `f = E_{2, 0}` (lowest root vector `e_{-θ}`). -/
def sp4MinF : Sp4 :=
  ⟨Matrix.single (.inr 0) (.inl 0) 1, Matrix.single_inr_inl_mem_sp 0⟩

theorem sp4MinX_val : (sp4MinX : Sp4) = (1 / 2 : ℂ) • hEps 0 := by rfl
theorem sp4MinE_val : sp4MinE.val = Matrix.single (.inl 0) (.inr 0) 1 := by rfl
theorem sp4MinF_val : sp4MinF.val = Matrix.single (.inr 0) (.inl 0) 1 := by rfl

/-- `(2 • sp4MinX, sp4MinE, sp4MinF)` is an `sl₂`-triple in `sp₄(ℂ)`. -/
theorem sp4MinTriple : IsSl2Triple ((2 : ℂ) • (sp4MinX : Sp4)) sp4MinE sp4MinF where
  h_ne_zero := by
    intro h0
    have h := congrArg (fun M : Sp4 ↦ M.val (.inl 0) (.inl 0)) h0
    simp [sp4MinX_val, hEps_val] at h
  lie_e_f := by
    apply Subtype.ext; ext a b
    rw [LieSubalgebra.coe_bracket]
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, sp4MinE_val, sp4MinF_val,
      sp4MinX_val, hEps_val, SetLike.val_smul, Fintype.sum_sum_type, Fin.sum_univ_two]
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;> simp
  lie_h_e_nsmul := by
    apply Subtype.ext; ext a b
    rw [show (2 : ℂ) • (sp4MinX : Sp4) = ((2 : ℂ) • sp4MinX : sp4Cartan) by rfl,
      val_lie_of_mem_sp4Cartan]
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [sp4MinX, sp4CartanH_θ, sp4MinE_val, hEps_val]; norm_num
  lie_h_f_nsmul := by
    apply Subtype.ext; ext a b
    rw [show (2 : ℂ) • (sp4MinX : Sp4) = ((2 : ℂ) • sp4MinX : sp4Cartan) by rfl,
      val_lie_of_mem_sp4Cartan]
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [sp4MinX, sp4CartanH_θ, sp4MinF_val, hEps_val]; norm_num

/-! ### Explicit roots, root base, and `sl₂`-grading of `sp₄(ℂ)` -/

private lemma mk_weight_of_rootVec (c₀ c₁ : ℂ)
    (p : TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin 2))
    (hp : ∀ H : sp4Cartan, ⁅(H : Sp4), rootVec p⁆ = diagWeight c₀ c₁ H • rootVec p) :
    genWeightSpace Sp4 (diagWeight c₀ c₁) ≠ ⊥ := by
  intro hbot
  have hmem : rootVec p ∈ genWeightSpace Sp4 (diagWeight c₀ c₁) :=
    weightSpace_le_genWeightSpace _ _ ((mem_weightSpace _ _).mpr fun H ↦ by
      rw [LieSubalgebra.coe_bracket_of_module]; exact hp H)
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact (TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin 2) ℂ).ne_zero p hmem

private def mkWeight (c₀ c₁ : ℂ) (p : TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin 2))
    (hp : ∀ H : sp4Cartan, ⁅(H : Sp4), rootVec p⁆ = diagWeight c₀ c₁ H • rootVec p) :
    Weight ℂ sp4Cartan Sp4 :=
  ⟨diagWeight c₀ c₁, mk_weight_of_rootVec c₀ c₁ p hp⟩

private lemma lie_rootVec_α₁ (H : sp4Cartan) :
    ⁅(H : Sp4), rootVec (.inl (0, 1))⁆ = diagWeight 1 (-1) H • rootVec (.inl (0, 1)) := by
  apply Subtype.ext; ext a b; rw [val_lie_of_mem_sp4Cartan]
  rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
    simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan] <;> ring

private lemma lie_rootVec_α₂ (H : sp4Cartan) :
    ⁅(H : Sp4), rootVec (.inr (.inl s(1, 1)))⁆ =
      diagWeight 0 2 H • rootVec (.inr (.inl s(1, 1))) := by
  apply Subtype.ext; ext a b; rw [val_lie_of_mem_sp4Cartan]
  rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
    simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan]; ring

private lemma lie_rootVec_α₁₂ (H : sp4Cartan) :
    ⁅(H : Sp4), rootVec (.inr (.inl s(0, 1)))⁆ =
      diagWeight 1 1 H • rootVec (.inr (.inl s(0, 1))) := by
  apply Subtype.ext; ext a b; rw [val_lie_of_mem_sp4Cartan]
  rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
    simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan]; ring

private lemma lie_rootVec_θ (H : sp4Cartan) :
    ⁅(H : Sp4), rootVec (.inr (.inl s(0, 0)))⁆ =
      diagWeight 2 0 H • rootVec (.inr (.inl s(0, 0))) := by
  apply Subtype.ext; ext a b; rw [val_lie_of_mem_sp4Cartan]
  rcases a with r | r <;> rcases b with s | s <;> fin_cases r <;> fin_cases s <;>
    simp [rootVec, diagWeight, val_inr_inr_of_sp4Cartan]; ring

private lemma mkWeight_isNonZero {c₀ c₁ : ℂ}
    {p : TauCeti.LieAlgebra.Symplectic.RootEntryIndex (Fin 2)}
    {hp : ∀ H : sp4Cartan, ⁅(H : Sp4), rootVec p⁆ = diagWeight c₀ c₁ H • rootVec p}
    (h : c₀ ≠ 0 ∨ c₁ ≠ 0) :
    (mkWeight c₀ c₁ p hp).IsNonZero := by
  intro hz
  rcases h with h0 | h1
  · have hval : diagWeight c₀ c₁ sp4CartanH_θ = 0 := congrFun hz sp4CartanH_θ
    have hsimp : c₀ = 0 := by
      simpa [diagWeight, sp4CartanH_θ, hEps_val] using hval
    exact h0 hsimp
  · have hval : diagWeight c₀ c₁ sp4CartanH_α₂ = 0 := congrFun hz sp4CartanH_α₂
    have hsimp : c₁ = 0 := by
      simpa [diagWeight, sp4CartanH_α₂, hEps_val] using hval
    exact h1 hsimp

/-- The short simple root `α₁ = ε₀ - ε₁` as an element of `sp4Cartan.root`. -/
def sp4Root_α₁ : sp4Cartan.root :=
  ⟨mkWeight 1 (-1) (.inl (0, 1)) lie_rootVec_α₁, by
    simpa [LieSubalgebra.root] using
      mkWeight_isNonZero (hp := lie_rootVec_α₁) (Or.inl one_ne_zero)⟩

/-- The long simple root `α₂ = 2 ε₁` as an element of `sp4Cartan.root`. -/
def sp4Root_α₂ : sp4Cartan.root :=
  ⟨mkWeight 0 2 (.inr (.inl s(1, 1))) lie_rootVec_α₂, by
    simpa [LieSubalgebra.root] using
      mkWeight_isNonZero (hp := lie_rootVec_α₂) (Or.inr two_ne_zero)⟩

/-- The short positive root `α₁ + α₂ = ε₀ + ε₁` as an element of `sp4Cartan.root`. -/
def sp4Root_α₁₂ : sp4Cartan.root :=
  ⟨mkWeight 1 1 (.inr (.inl s(0, 1))) lie_rootVec_α₁₂, by
    simpa [LieSubalgebra.root] using
      mkWeight_isNonZero (hp := lie_rootVec_α₁₂) (Or.inl one_ne_zero)⟩

/-- The highest root `θ = 2 α₁ + α₂ = 2 ε₀` as an element of `sp4Cartan.root`. -/
def sp4Root_θ : sp4Cartan.root :=
  ⟨mkWeight 2 0 (.inr (.inl s(0, 0))) lie_rootVec_θ, by
    simpa [LieSubalgebra.root] using
      mkWeight_isNonZero (hp := lie_rootVec_θ) (Or.inl two_ne_zero)⟩

@[simp]
theorem sp4Root_α₁_apply (H : sp4Cartan) :
    sp4Root_α₁.1 H = H.val.val (.inl 0) (.inl 0) - H.val.val (.inl 1) (.inl 1) := by
  simp [sp4Root_α₁, mkWeight, diagWeight]; ring

@[simp]
theorem sp4Root_α₂_apply (H : sp4Cartan) :
    sp4Root_α₂.1 H = 2 * H.val.val (.inl 1) (.inl 1) := by
  simp [sp4Root_α₂, mkWeight, diagWeight]

@[simp]
theorem sp4Root_α₁₂_apply (H : sp4Cartan) :
    sp4Root_α₁₂.1 H = H.val.val (.inl 0) (.inl 0) + H.val.val (.inl 1) (.inl 1) := by
  simp [sp4Root_α₁₂, mkWeight, diagWeight]

@[simp]
theorem sp4Root_θ_apply (H : sp4Cartan) :
    sp4Root_θ.1 H = 2 * H.val.val (.inl 0) (.inl 0) := by
  simp [sp4Root_θ, mkWeight, diagWeight]

private lemma sp4Weight_apply (χ : Weight ℂ sp4Cartan Sp4) (H : sp4Cartan) :
    χ H = H.val.val (.inl 0) (.inl 0) * χ sp4CartanH_θ +
      H.val.val (.inl 1) (.inl 1) * χ sp4CartanH_α₂ := by
  have hH : H = H.val.val (.inl 0) (.inl 0) • sp4CartanH_θ +
      H.val.val (.inl 1) (.inl 1) • sp4CartanH_α₂ :=
    Subtype.ext (sp4Cartan_eq_expansion H)
  conv_lhs => rw [hH]
  rw [← Weight.toLinear_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

private lemma sp4Weight_ext {χ ψ : Weight ℂ sp4Cartan Sp4}
    (h0 : χ sp4CartanH_θ = ψ sp4CartanH_θ) (h1 : χ sp4CartanH_α₂ = ψ sp4CartanH_α₂) :
    χ = ψ :=
  Weight.ext fun H ↦ by rw [sp4Weight_apply χ, sp4Weight_apply ψ, h0, h1]

private lemma sp4Root_ext {α β : sp4Cartan.root}
    (h0 : α.1 sp4CartanH_θ = β.1 sp4CartanH_θ) (h1 : α.1 sp4CartanH_α₂ = β.1 sp4CartanH_α₂) :
    α = β :=
  Subtype.ext (sp4Weight_ext h0 h1)

private lemma sp4Root_eq_cases (α : sp4Cartan.root) :
    α = sp4Root_α₁ ∨ α = sp4Root_α₂ ∨ α = sp4Root_α₁₂ ∨ α = sp4Root_θ ∨
      α = -sp4Root_α₁ ∨ α = -sp4Root_α₂ ∨ α = -sp4Root_α₁₂ ∨ α = -sp4Root_θ := by
  obtain ⟨v, hv, hv0⟩ := α.1.exists_ne_zero
  have h0 : ⁅(sp4CartanH_θ : Sp4), v⁆ = α.1 sp4CartanH_θ • v :=
    IsKilling.lie_eq_smul_of_mem_rootSpace hv sp4CartanH_θ
  have h1 : ⁅(sp4CartanH_α₂ : Sp4), v⁆ = α.1 sp4CartanH_α₂ • v :=
    IsKilling.lie_eq_smul_of_mem_rootSpace hv sp4CartanH_α₂
  have hentry0 (a b : Fin 2 ⊕ Fin 2) :
      α.1 sp4CartanH_θ * v.val a b =
        (sp4CartanH_θ.val.val a a - sp4CartanH_θ.val.val b b) * v.val a b := by
    have := congrArg (fun M : Sp4 ↦ M.val a b) h0
    rw [val_lie_of_mem_sp4Cartan] at this; simpa using this.symm
  have hentry1 (a b : Fin 2 ⊕ Fin 2) :
      α.1 sp4CartanH_α₂ * v.val a b =
        (sp4CartanH_α₂.val.val a a - sp4CartanH_α₂.val.val b b) * v.val a b := by
    have := congrArg (fun M : Sp4 ↦ M.val a b) h1
    rw [val_lie_of_mem_sp4Cartan] at this; simpa using this.symm
  have hne : ∃ a b : Fin 2 ⊕ Fin 2, v.val a b ≠ 0 := by
    by_contra! hall; exact hv0 (Subtype.ext (Matrix.ext hall))
  obtain ⟨a, b, hab⟩ := hne
  have ha0 : α.1 sp4CartanH_θ = sp4CartanH_θ.val.val a a - sp4CartanH_θ.val.val b b :=
    mul_right_cancel₀ hab (hentry0 a b)
  have ha1 : α.1 sp4CartanH_α₂ = sp4CartanH_α₂.val.val a a - sp4CartanH_α₂.val.val b b :=
    mul_right_cancel₀ hab (hentry1 a b)
  have hnot0 : ¬(α.1 sp4CartanH_θ = 0 ∧ α.1 sp4CartanH_α₂ = 0) := fun hzero ↦
    (sp4Cartan.isNonZero_coe_root α) (funext fun H ↦ by
      rw [sp4Weight_apply, hzero.1, hzero.2]; simp)
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j
  · exact absurd ⟨by simpa [sp4CartanH_θ, hEps_val] using ha0,
      by simpa [sp4CartanH_α₂, hEps_val] using ha1⟩ hnot0
  · exact .inl (sp4Root_ext (by simpa [sp4CartanH_θ, hEps_val] using ha0)
      (by simpa [sp4CartanH_α₂, hEps_val] using ha1))
  · exact .inr (.inr (.inr (.inr (.inl (sp4Root_ext
      (by simpa [IsKilling.val_neg_root, sp4CartanH_θ, hEps_val] using ha0)
      (by simpa [IsKilling.val_neg_root, sp4CartanH_α₂, hEps_val] using ha1))))))
  · exact absurd ⟨by simpa [sp4CartanH_θ, hEps_val] using ha0,
      by simpa [sp4CartanH_α₂, hEps_val] using ha1⟩ hnot0
  · exact .inr (.inr (.inr (.inl (sp4Root_ext
      (by
        have h' : α.1 sp4CartanH_θ = 2 := by
          rw [ha0]; simp [sp4CartanH_θ, hEps_val]; norm_num
        simpa [sp4CartanH_θ, hEps_val] using h')
      (by simpa [sp4CartanH_α₂, hEps_val] using ha1)))))
  · exact .inr (.inr (.inl (sp4Root_ext (by simpa [sp4CartanH_θ, hEps_val] using ha0)
      (by simpa [sp4CartanH_α₂, hEps_val] using ha1))))
  · exact .inr (.inr (.inl (sp4Root_ext (by simpa [sp4CartanH_θ, hEps_val] using ha0)
      (by simpa [sp4CartanH_α₂, hEps_val] using ha1))))
  · exact .inr (.inl (sp4Root_ext (by simpa [sp4CartanH_θ, hEps_val] using ha0)
      (by
        have h' : α.1 sp4CartanH_α₂ = 2 := by
          rw [ha1]; simp [sp4CartanH_α₂, hEps_val]; norm_num
        simpa [sp4CartanH_α₂, hEps_val] using h')))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (sp4Root_ext
      (by
        have h' : α.1 sp4CartanH_θ = -2 := by
          rw [ha0]; simp [sp4CartanH_θ, hEps_val]; norm_num
        simpa [IsKilling.val_neg_root, sp4CartanH_θ, hEps_val] using h')
      (by simpa [IsKilling.val_neg_root, sp4CartanH_α₂, hEps_val] using ha1))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (sp4Root_ext
      (by simpa [IsKilling.val_neg_root, sp4CartanH_θ, hEps_val] using ha0)
      (by simpa [IsKilling.val_neg_root, sp4CartanH_α₂, hEps_val] using ha1))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (sp4Root_ext
      (by simpa [IsKilling.val_neg_root, sp4CartanH_θ, hEps_val] using ha0)
      (by simpa [IsKilling.val_neg_root, sp4CartanH_α₂, hEps_val] using ha1))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (sp4Root_ext
      (by simpa [IsKilling.val_neg_root, sp4CartanH_θ, hEps_val] using ha0)
      (by
        have h' : α.1 sp4CartanH_α₂ = -2 := by
          rw [ha1]; simp [sp4CartanH_α₂, hEps_val]; norm_num
        simpa [IsKilling.val_neg_root, sp4CartanH_α₂, hEps_val] using h')))))))
  · exact absurd ⟨by simpa [sp4CartanH_θ, hEps_val] using ha0,
      by simpa [sp4CartanH_α₂, hEps_val] using ha1⟩ hnot0
  · exact .inr (.inr (.inr (.inr (.inl (sp4Root_ext
      (by simpa [IsKilling.val_neg_root, sp4CartanH_θ, hEps_val] using ha0)
      (by simpa [IsKilling.val_neg_root, sp4CartanH_α₂, hEps_val] using ha1))))))
  · exact .inl (sp4Root_ext (by simpa [sp4CartanH_θ, hEps_val] using ha0)
      (by simpa [sp4CartanH_α₂, hEps_val] using ha1))
  · exact absurd ⟨by simpa [sp4CartanH_θ, hEps_val] using ha0,
      by simpa [sp4CartanH_α₂, hEps_val] using ha1⟩ hnot0

private lemma sp4Root_α₁₂_eq_add :
    (IsKilling.rootSystem sp4Cartan).root sp4Root_α₁₂ =
      (IsKilling.rootSystem sp4Cartan).root sp4Root_α₁ +
        (IsKilling.rootSystem sp4Cartan).root sp4Root_α₂ := by
  ext H; simp; ring

private lemma sp4Root_θ_eq_add :
    (IsKilling.rootSystem sp4Cartan).root sp4Root_θ =
      (IsKilling.rootSystem sp4Cartan).root sp4Root_α₁ +
        (IsKilling.rootSystem sp4Cartan).root sp4Root_α₁₂ := by
  ext H; simp; ring

private lemma coroot_eq_of_inner (α : sp4Cartan.root) (h : sp4Cartan) (c : ℂ) (hc : c ≠ 0)
    (hpair : ∀ H : sp4Cartan, α.1 H = c * sp4Inner (h : Sp4) (H : Sp4))
    (h2 : α.1 h = 2) :
    IsKilling.coroot α.1 = h := by
  have hker : h ∈ (LieModule.traceForm ℂ sp4Cartan Sp4).orthogonal α.1.ker := by
    intro x hx
    have hαx : α.1 x = 0 := by simpa using hx
    have hinner : sp4Inner (h : Sp4) (x : Sp4) = 0 := by
      have hmul := hpair x
      rw [hαx] at hmul
      exact (mul_eq_zero.mp hmul.symm).resolve_left hc
    change killingForm ℂ Sp4 (x : Sp4) (h : Sp4) = 0
    rw [LieModule.traceForm_comm]
    have hk := sp4Inner_eq_killingForm (h : Sp4) (x : Sp4)
    rw [hinner] at hk
    linear_combination -6 * hk
  have horth : (LieModule.traceForm ℂ sp4Cartan Sp4).orthogonal α.1.ker =
      ℂ ∙ IsKilling.coroot α.1 := by
    rw [← IsKilling.orthogonal_span_coroot_eq_ker α.1]
    exact LinearMap.BilinForm.orthogonal_orthogonal
      (IsKilling.traceForm_cartan_nondegenerate ℂ Sp4 sp4Cartan)
      (LieModule.traceForm_isSymm ℂ sp4Cartan Sp4).isRefl _
  rw [horth] at hker
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hker
  have ht1 : t = 1 := by
    have := congrArg (fun x : sp4Cartan ↦ α.1 x) ht
    rw [← Weight.toLinear_apply, map_smul, Weight.toLinear_apply, smul_eq_mul,
      IsKilling.root_apply_coroot (sp4Cartan.isNonZero_coe_root α), h2] at this
    linear_combination this / 2
  rw [← ht, ht1, one_smul]

private lemma coroot_sp4Root_α₁ :
    IsKilling.coroot sp4Root_α₁.1 = (2 : ℂ) • sp4CartanH_α₁ := by
  refine coroot_eq_of_inner sp4Root_α₁ ((2 : ℂ) • sp4CartanH_α₁) (1 / 2 : ℂ) (by norm_num)
    (fun H ↦ ?_) ?_
  · rw [sp4Inner_sp4Cartan]; simp [sp4CartanH_α₁, hEps_val]; ring
  · simp [sp4CartanH_α₁, hEps_val]; norm_num

private lemma coroot_sp4Root_α₂ :
    IsKilling.coroot sp4Root_α₂.1 = sp4CartanH_α₂ := by
  refine coroot_eq_of_inner sp4Root_α₂ sp4CartanH_α₂ 1 one_ne_zero (fun H ↦ ?_) ?_
  · rw [sp4Inner_sp4Cartan]; simp [sp4CartanH_α₂, hEps_val]
  · simp [sp4CartanH_α₂, hEps_val]

private lemma coroot_sp4Root_α₁₂ :
    IsKilling.coroot sp4Root_α₁₂.1 = (2 : ℂ) • sp4CartanH_α₁₂ := by
  refine coroot_eq_of_inner sp4Root_α₁₂ ((2 : ℂ) • sp4CartanH_α₁₂) (1 / 2 : ℂ) (by norm_num)
    (fun H ↦ ?_) ?_
  · rw [sp4Inner_sp4Cartan]; simp [sp4CartanH_α₁₂, hEps_val]
  · simp [sp4CartanH_α₁₂, hEps_val]; norm_num

private lemma coroot_sp4Root_θ :
    IsKilling.coroot sp4Root_θ.1 = sp4CartanH_θ := by
  refine coroot_eq_of_inner sp4Root_θ sp4CartanH_θ 1 one_ne_zero (fun H ↦ ?_) ?_
  · rw [sp4Inner_sp4Cartan]; simp [sp4CartanH_θ, hEps_val]
  · simp [sp4CartanH_θ, hEps_val]

private lemma coroot_α₁₂_eq_add :
    (IsKilling.rootSystem sp4Cartan).coroot sp4Root_α₁₂ =
      (IsKilling.rootSystem sp4Cartan).coroot sp4Root_α₁ +
        (2 : ℂ) • (IsKilling.rootSystem sp4Cartan).coroot sp4Root_α₂ := by
  simp only [IsKilling.rootSystem_coroot_apply, coroot_sp4Root_α₁, coroot_sp4Root_α₂,
    coroot_sp4Root_α₁₂]
  apply Subtype.ext; apply Subtype.ext; ext a b
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [sp4CartanH_α₁, sp4CartanH_α₂, sp4CartanH_α₁₂, hEps_val] <;> ring

private lemma coroot_θ_eq_add :
    (IsKilling.rootSystem sp4Cartan).coroot sp4Root_θ =
      (IsKilling.rootSystem sp4Cartan).coroot sp4Root_α₁ +
        (IsKilling.rootSystem sp4Cartan).coroot sp4Root_α₂ := by
  simp only [IsKilling.rootSystem_coroot_apply, coroot_sp4Root_α₁, coroot_sp4Root_α₂,
    coroot_sp4Root_θ]
  apply Subtype.ext; apply Subtype.ext; ext a b
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [sp4CartanH_α₁, sp4CartanH_α₂, sp4CartanH_θ, hEps_val]

private lemma root_neg_eq (r : sp4Cartan.root) :
    (IsKilling.rootSystem sp4Cartan).root (-r) = -(IsKilling.rootSystem sp4Cartan).root r := by
  rw [← IsKilling.rootSystem_reflectionPerm_self_eq_neg, RootPairing.root_reflectionPerm,
    RootPairing.reflection_apply_self]

private lemma coroot_neg_eq (r : sp4Cartan.root) :
    (IsKilling.rootSystem sp4Cartan).coroot (-r) = -(IsKilling.rootSystem sp4Cartan).coroot r := by
  rw [← IsKilling.rootSystem_reflectionPerm_self_eq_neg, RootPairing.coroot_reflectionPerm,
    RootPairing.coreflection_apply_self]

private lemma sp4Root_α₁_ne_α₂ : sp4Root_α₁ ≠ sp4Root_α₂ := by
  intro h
  have := congrArg (fun r : sp4Cartan.root ↦ r.1 sp4CartanH_θ) h
  simp [sp4CartanH_θ, hEps_val] at this

/-- The simple-root support `{sp4Root_α₁, sp4Root_α₂}` as a `Finset sp4Cartan.root`. -/
private def sp4SimpleFinset : Finset sp4Cartan.root := by
  classical
  exact {sp4Root_α₁, sp4Root_α₂}

private lemma coe_sp4SimpleFinset :
    (sp4SimpleFinset : Set sp4Cartan.root) = {sp4Root_α₁, sp4Root_α₂} := by
  classical
  ext α; simp [sp4SimpleFinset]

/-- Explicit simple root base `{sp4Root_α₁, sp4Root_α₂}` of the `C₂` root system of `sp₄(ℂ)`. -/
def sp4Base : (IsKilling.rootSystem sp4Cartan).Base where
  support := sp4SimpleFinset
  linearIndepOn_root := by
    rw [coe_sp4SimpleFinset]
    refine (LinearIndepOn.pair_iff _ sp4Root_α₁_ne_α₂).mpr fun a b hab ↦ ?_
    have h0 := congrArg (fun f : Dual ℂ sp4Cartan ↦ f sp4CartanH_θ) hab
    have h1 := congrArg (fun f : Dual ℂ sp4Cartan ↦ f sp4CartanH_α₂) hab
    have h0' : a = 0 := by simpa [sp4CartanH_θ, hEps_val] using h0
    have h1' : -a + 2 * b = 0 := by
      have h' : a * -1 + b * 2 = 0 := by simpa [sp4CartanH_α₂, hEps_val] using h1
      linear_combination h'
    exact ⟨h0', by linear_combination (h1' + h0') / 2⟩
  linearIndepOn_coroot := by
    rw [coe_sp4SimpleFinset]
    refine (LinearIndepOn.pair_iff _ sp4Root_α₁_ne_α₂).mpr fun a b hab ↦ ?_
    simp only [IsKilling.rootSystem_coroot_apply, coroot_sp4Root_α₁, coroot_sp4Root_α₂] at hab
    have h0 := congrArg (fun X : sp4Cartan ↦ X.val.val (.inl 0) (.inl 0)) hab
    have h1 := congrArg (fun X : sp4Cartan ↦ X.val.val (.inl 1) (.inl 1)) hab
    have h0' : a = 0 := by simpa [sp4CartanH_α₁, sp4CartanH_α₂, hEps_val] using h0
    have h1' : -a + b = 0 := by
      have h' : a * -1 + b = 0 := by simpa [sp4CartanH_α₁, sp4CartanH_α₂, hEps_val] using h1
      linear_combination h'
    exact ⟨h0', by linear_combination h1' + h0'⟩
  root_mem_or_neg_mem α := by
    rw [coe_sp4SimpleFinset]
    let R := (IsKilling.rootSystem sp4Cartan).root
    let S : Set (Dual ℂ sp4Cartan) := R '' ({sp4Root_α₁, sp4Root_α₂} : Set sp4Cartan.root)
    change R α ∈ AddSubmonoid.closure S ∨ -R α ∈ AddSubmonoid.closure S
    have h1 : R sp4Root_α₁ ∈ AddSubmonoid.closure S :=
      AddSubmonoid.subset_closure ⟨sp4Root_α₁, by simp, rfl⟩
    have h2 : R sp4Root_α₂ ∈ AddSubmonoid.closure S :=
      AddSubmonoid.subset_closure ⟨sp4Root_α₂, by simp, rfl⟩
    have h12 : R sp4Root_α₁₂ ∈ AddSubmonoid.closure S := by
      change (IsKilling.rootSystem sp4Cartan).root sp4Root_α₁₂ ∈ _
      rw [sp4Root_α₁₂_eq_add]; exact add_mem h1 h2
    have hθ : R sp4Root_θ ∈ AddSubmonoid.closure S := by
      change (IsKilling.rootSystem sp4Cartan).root sp4Root_θ ∈ _
      rw [sp4Root_θ_eq_add]; exact add_mem h1 h12
    have hneg : ∀ r : sp4Cartan.root, R r ∈ AddSubmonoid.closure S →
        -R (-r) ∈ AddSubmonoid.closure S := fun r hr ↦ by
      change -(IsKilling.rootSystem sp4Cartan).root (-r) ∈ _
      rwa [root_neg_eq, neg_neg]
    rcases sp4Root_eq_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl h1
    · exact .inl h2
    · exact .inl h12
    · exact .inl hθ
    · exact .inr (hneg _ h1)
    · exact .inr (hneg _ h2)
    · exact .inr (hneg _ h12)
    · exact .inr (hneg _ hθ)
  coroot_mem_or_neg_mem α := by
    rw [coe_sp4SimpleFinset]
    let C := (IsKilling.rootSystem sp4Cartan).coroot
    let S : Set sp4Cartan := C '' ({sp4Root_α₁, sp4Root_α₂} : Set sp4Cartan.root)
    change C α ∈ AddSubmonoid.closure S ∨ -C α ∈ AddSubmonoid.closure S
    have h1 : C sp4Root_α₁ ∈ AddSubmonoid.closure S :=
      AddSubmonoid.subset_closure ⟨sp4Root_α₁, by simp, rfl⟩
    have h2 : C sp4Root_α₂ ∈ AddSubmonoid.closure S :=
      AddSubmonoid.subset_closure ⟨sp4Root_α₂, by simp, rfl⟩
    have h12 : C sp4Root_α₁₂ ∈ AddSubmonoid.closure S := by
      change (IsKilling.rootSystem sp4Cartan).coroot sp4Root_α₁₂ ∈ _
      rw [coroot_α₁₂_eq_add, show (2 : ℂ) • C sp4Root_α₂ = C sp4Root_α₂ + C sp4Root_α₂ by
        rw [two_smul]]
      exact add_mem h1 (add_mem h2 h2)
    have hθ : C sp4Root_θ ∈ AddSubmonoid.closure S := by
      change (IsKilling.rootSystem sp4Cartan).coroot sp4Root_θ ∈ _
      rw [coroot_θ_eq_add]; exact add_mem h1 h2
    have hneg : ∀ r : sp4Cartan.root, C r ∈ AddSubmonoid.closure S →
        -C (-r) ∈ AddSubmonoid.closure S := fun r hr ↦ by
      change -(IsKilling.rootSystem sp4Cartan).coroot (-r) ∈ _
      rwa [coroot_neg_eq, neg_neg]
    rcases sp4Root_eq_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl h1
    · exact .inl h2
    · exact .inl h12
    · exact .inl hθ
    · exact .inr (hneg _ h1)
    · exact .inr (hneg _ h2)
    · exact .inr (hneg _ h12)
    · exact .inr (hneg _ hθ)

@[simp]
theorem mem_sp4Base_support_iff (α : sp4Cartan.root) :
    α ∈ sp4Base.support ↔ α = sp4Root_α₁ ∨ α = sp4Root_α₂ := by
  classical
  simp [sp4Base, sp4SimpleFinset]

theorem sp4Base_isPos_α₁ : sp4Base.IsPos sp4Root_α₁ :=
  RootPairing.Base.isPos_of_mem_support (by simp)

theorem sp4Base_isPos_α₂ : sp4Base.IsPos sp4Root_α₂ :=
  RootPairing.Base.isPos_of_mem_support (by simp)

theorem sp4Base_isPos_α₁₂ : sp4Base.IsPos sp4Root_α₁₂ :=
  sp4Base_isPos_α₁.add sp4Base_isPos_α₂ sp4Root_α₁₂_eq_add

theorem sp4Base_isPos_θ : sp4Base.IsPos sp4Root_θ :=
  sp4Base_isPos_α₁.add sp4Base_isPos_α₁₂ sp4Root_θ_eq_add

private lemma sp4Root_eval_sp4MinX :
    sp4Root_α₁.1 sp4MinX = (2⁻¹ : ℂ) ∧ sp4Root_α₂.1 sp4MinX = 0 ∧
      sp4Root_α₁₂.1 sp4MinX = (2⁻¹ : ℂ) ∧ sp4Root_θ.1 sp4MinX = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sp4MinX, sp4CartanH_θ, hEps_val]

/-- The zero-grade positive roots `Δ_0^+ = {α₂}` for the minimal `sl₂`-triple of `sp₄(ℂ)`. -/
theorem sp4Min_zeroPosRoots_eq :
    LieAlgebra.sl2ZeroPosRoots sp4Base sp4MinX = {sp4Root_α₂} := by
  ext α
  simp only [LieAlgebra.mem_sl2ZeroPosRoots_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hpos, hx0⟩
    have ⟨hα₁, hα₂, hα₁₂, hθ⟩ := sp4Root_eval_sp4MinX
    rcases sp4Root_eq_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [hα₁] at hx0
    · rfl
    · norm_num [hα₁₂] at hx0
    · norm_num [hθ] at hx0
    · simp only [IsKilling.val_neg_root, Weight.coe_neg, Pi.neg_apply, hα₁] at hx0
      norm_num at hx0
    · exfalso
      have hnot : ¬ sp4Base.IsPos sp4Root_α₂ :=
        (RootPairing.Base.IsPos.neg_iff_not sp4Base sp4Root_α₂).mp
          (by simpa [IsKilling.rootSystem_reflectionPerm_self_eq_neg] using hpos)
      exact hnot sp4Base_isPos_α₂
    · simp only [IsKilling.val_neg_root, Weight.coe_neg, Pi.neg_apply, hα₁₂] at hx0
      norm_num at hx0
    · simp only [IsKilling.val_neg_root, Weight.coe_neg, Pi.neg_apply, hθ] at hx0
      norm_num at hx0
  · rintro rfl
    exact ⟨sp4Base_isPos_α₂, sp4Root_eval_sp4MinX.2.1⟩

/-- The `1/2`-grade roots `Δ_{1/2} = {α₁, α₁ + α₂}` for the minimal `sl₂`-triple of `sp₄(ℂ)`. -/
theorem sp4Min_halfRoots_eq :
    LieAlgebra.sl2HalfRoots sp4Cartan sp4MinX = {sp4Root_α₁, sp4Root_α₁₂} := by
  ext α
  simp only [LieAlgebra.mem_sl2HalfRoots_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have ⟨hα₁, hα₂, hα₁₂, hθ⟩ := sp4Root_eval_sp4MinX
  constructor
  · intro hx
    rcases sp4Root_eq_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · norm_num [hα₂] at hx
    · exact .inr rfl
    · norm_num [hθ] at hx
    · simp only [IsKilling.val_neg_root, Weight.coe_neg, Pi.neg_apply, hα₁] at hx
      norm_num at hx
    · simp only [IsKilling.val_neg_root, Weight.coe_neg, Pi.neg_apply, hα₂] at hx
      norm_num at hx
    · simp only [IsKilling.val_neg_root, Weight.coe_neg, Pi.neg_apply, hα₁₂] at hx
      norm_num at hx
    · simp only [IsKilling.val_neg_root, Weight.coe_neg, Pi.neg_apply, hθ] at hx
      norm_num at hx
  · rintro (rfl | rfl)
    · exact hα₁
    · exact hα₁₂

theorem sp4Root_α₁_ne_α₁₂ : sp4Root_α₁ ≠ sp4Root_α₁₂ := by
  intro h
  have := congrArg (fun r : sp4Cartan.root ↦ r.1 sp4CartanH_α₂) h
  simp [sp4CartanH_α₂, hEps_val] at this; norm_num at this

/-- `dim 𝔤_0 = 4` for the minimal `sl₂`-grading of `sp₄(ℂ)`. -/
theorem sp4Min_finrank_zero :
    Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule sp4MinX (0 : ℂ)) = 4 := by
  rw [LieAlgebra.sl2Grading_finrank_zero_eq sp4Base sp4MinX, finrank_sp4Cartan,
    sp4Min_zeroPosRoots_eq, Set.ncard_singleton]

/-- `dim 𝔤_{1/2} = 2` for the minimal `sl₂`-grading of `sp₄(ℂ)`. -/
theorem sp4Min_finrank_half :
    Module.finrank ℂ (LieAlgebra.sl2GradeSubmodule sp4MinX (2⁻¹ : ℂ)) = 2 := by
  rw [LieAlgebra.sl2Grading_finrank_half_eq sp4Cartan sp4MinX, sp4Min_halfRoots_eq,
    Set.ncard_pair sp4Root_α₁_ne_α₁₂]

/-- `dim 𝔤^f = 6` for the minimal nilpotent element `f = e_{-θ}` of `sp₄(ℂ)`. -/
theorem sp4Min_finrank_centralizer :
    Module.finrank ℂ (LieAlgebra.centralizerSubmodule ℂ sp4MinF) = 6 := by
  rw [LieAlgebra.sl2Grading_finrank_centralizer sp4MinTriple, sp4Min_finrank_zero,
    sp4Min_finrank_half]

/-! ### Cartan centralizer `𝔥^f`, balanced half-roots, and quadratic forms -/

private lemma sp4CartanH_α₂_mem_cartanCentralizer :
    sp4CartanH_α₂ ∈ LieAlgebra.cartanCentralizer sp4Cartan sp4MinF := by
  rw [LieAlgebra.mem_cartanCentralizer_iff, ← neg_eq_zero, ← lie_skew, neg_neg]
  apply Subtype.ext; ext a b; rw [val_lie_of_mem_sp4Cartan]
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [sp4CartanH_α₂, sp4MinF_val, hEps_val]

/-- The Cartan centralizer `𝔥^f = ℂ · H_{α₂}` of the minimal nilpotent element `f`. -/
theorem sp4Min_cartanCentralizer_eq :
    LieAlgebra.cartanCentralizer sp4Cartan sp4MinF = Submodule.span ℂ {sp4CartanH_α₂} := by
  refine le_antisymm (fun H hH ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr sp4CartanH_α₂_mem_cartanCentralizer)
  rw [LieAlgebra.mem_cartanCentralizer_iff] at hH
  have hlie : ⁅(H : Sp4), sp4MinF⁆ = 0 := by rw [← lie_skew, hH, neg_zero]
  have h00 : H.val.val (.inl 0) (.inl 0) = 0 := by
    have he := congrArg (fun M : Sp4 ↦ M.val (.inr 0) (.inl 0)) hlie
    rw [val_lie_of_mem_sp4Cartan] at he
    simp [sp4MinF_val, val_inr_inr_of_sp4Cartan] at he
    linear_combination -he / 2
  rw [Submodule.mem_span_singleton]
  refine ⟨H.val.val (.inl 1) (.inl 1), ?_⟩
  apply Subtype.ext
  have hexp := sp4Cartan_eq_expansion H
  rw [h00, zero_smul, zero_add] at hexp
  exact hexp.symm

/-- `dim 𝔥^f = 1` for the minimal nilpotent element `f`. -/
theorem sp4Min_finrank_cartanCentralizer :
    Module.finrank ℂ (LieAlgebra.cartanCentralizer sp4Cartan sp4MinF) = 1 := by
  rw [sp4Min_cartanCentralizer_eq, finrank_span_singleton]
  intro h0
  have := congrArg (fun X : sp4Cartan ↦ X.val.val (.inl 1) (.inl 1)) h0
  simp [sp4CartanH_α₂, hEps_val] at this

/-- Explicit parametrization `z ↦ z • H_{α₂}` of `𝔥^f`. -/
def sp4MinCartan (z : ℂ) : LieAlgebra.cartanCentralizer sp4Cartan sp4MinF :=
  z • ⟨sp4CartanH_α₂, sp4CartanH_α₂_mem_cartanCentralizer⟩

@[simp]
theorem sp4MinCartan_val (z : ℂ) : (sp4MinCartan z).1 = z • sp4CartanH_α₂ := by rfl

theorem sp4Root_α₂_sp4MinCartan (z : ℂ) : sp4Root_α₂.1 (sp4MinCartan z).1 = 2 * z := by
  simp [sp4CartanH_α₂, hEps_val]

theorem sp4Root_α₁_sp4MinCartan (z : ℂ) : sp4Root_α₁.1 (sp4MinCartan z).1 = -z := by
  simp [sp4CartanH_α₂, hEps_val]

theorem sp4Root_α₁₂_sp4MinCartan (z : ℂ) : sp4Root_α₁₂.1 (sp4MinCartan z).1 = z := by
  simp [sp4CartanH_α₂, hEps_val]

/-- `{α₁ + α₂}` is a balanced half-root subset of `Δ_{1/2} = {α₁, α₁ + α₂}` via the pairing
involution `α₁ + α₂ ↔ α₁`. -/
theorem sp4Min_balanced_halfRoots :
    ∃ (S : Finset sp4Cartan.root) (σ : sp4Cartan.root → sp4Cartan.root),
      S = {sp4Root_α₁₂} ∧
      σ sp4Root_α₁₂ = sp4Root_α₁ ∧
      (S : Set sp4Cartan.root) ⊆ LieAlgebra.sl2HalfRoots sp4Cartan sp4MinX ∧
      2 * S.card = (LieAlgebra.sl2HalfRoots sp4Cartan sp4MinX).ncard ∧
      (∀ α ∈ S, σ α ∈ LieAlgebra.sl2HalfRoots sp4Cartan sp4MinX ∧ σ α ∉ S) ∧
      Set.InjOn σ (S : Set sp4Cartan.root) ∧
      (∀ α ∈ S, ∀ h' : sp4Cartan, ⁅sp4MinF, (h' : Sp4)⁆ = 0 → (σ α).1 h' = -(α.1 h')) := by
  let σ : sp4Cartan.root → sp4Cartan.root := fun _ ↦ sp4Root_α₁
  refine ⟨{sp4Root_α₁₂}, σ, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.coe_singleton, sp4Min_halfRoots_eq]; simp
  · rw [Finset.card_singleton, sp4Min_halfRoots_eq, Set.ncard_pair sp4Root_α₁_ne_α₁₂]
  · intro α hα
    rw [Finset.mem_singleton.mp hα, sp4Min_halfRoots_eq]
    exact ⟨by simp [σ], by simp [σ, sp4Root_α₁_ne_α₁₂]⟩
  · simp [Set.injOn_singleton]
  · intro α hα h' hh'
    rw [Finset.mem_singleton.mp hα]
    have hmem : h' ∈ Submodule.span ℂ {sp4CartanH_α₂} := by
      rw [← sp4Min_cartanCentralizer_eq, LieAlgebra.mem_cartanCentralizer_iff]; exact hh'
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    simp [σ, sp4CartanH_α₂, hEps_val]

/-- Squared norm of `sp4MinCartan z`: `(z H_{α₂} | z H_{α₂}) = 2 z²`. -/
theorem sp4Inner_sp4MinCartan (z : ℂ) :
    sp4Inner (sp4MinCartan z).1.1 (sp4MinCartan z).1.1 = 2 * z ^ 2 := by
  rw [sp4Inner_sp4Cartan]
  simp [sp4CartanH_α₂, hEps_val]; ring

/-- Squared norm of the grading element: `(x | x) = 1/2`. -/
theorem sp4Inner_sp4MinX : sp4Inner (sp4MinX : Sp4) (sp4MinX : Sp4) = 1 / 2 := by
  rw [sp4Inner_sp4Cartan]
  simp [sp4MinX, sp4CartanH_θ, hEps_val]

/-- The `W`-algebra quadratic form `Q_w(z H_{α₂}) = 5 z²`. -/
theorem sp4Min_quadraticForm (z : ℂ) :
    (∑ α ∈ (Set.toFinite (LieAlgebra.sl2ZeroPosRoots sp4Base sp4MinX)).toFinset,
        (α.1 (sp4MinCartan z).1) ^ 2) +
      (1 / 2 : ℂ) * ∑ α ∈ LieAlgebra.sl2HalfRootsFinset sp4Cartan sp4MinX,
        (α.1 (sp4MinCartan z).1) ^ 2 = 5 * z ^ 2 := by
  classical
  have h0 :
      (Set.toFinite (LieAlgebra.sl2ZeroPosRoots sp4Base sp4MinX)).toFinset = {sp4Root_α₂} := by
    ext α; simp [sp4Min_zeroPosRoots_eq]
  have hhalf : LieAlgebra.sl2HalfRootsFinset sp4Cartan sp4MinX = {sp4Root_α₁, sp4Root_α₁₂} := by
    ext α; simp [sp4Min_halfRoots_eq]
  rw [h0, hhalf, Finset.sum_singleton, Finset.sum_pair sp4Root_α₁_ne_α₁₂,
    sp4Root_α₂_sp4MinCartan, sp4Root_α₁_sp4MinCartan, sp4Root_α₁₂_sp4MinCartan]
  ring

end Papers.arxiv_2512_10556
